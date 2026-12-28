import Conjectures.ArxivProblems.FourHomogeneous.Part26

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- NearTurn -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V} {v : ℕ → V}
  {n i j r : ℕ}

namespace Near
variable (c : G.Near n v) (h : G.LongStage)
include c h

theorem turn_unique (hi : i < n) (hx : x ∈ G.nb (v i))
    (hx' : x ∈ G.nb (v (roll n i))) (hy : y ∈ G.nb (v i))
    (hy' : y ∈ G.nb (v (roll n i))) : x = y :=
  Moore.unique h.four_free (G.ne (c.edge _ hi)).symm hx hy (G.symm hx') (G.symm hy')

theorem turn_third (hi : i ∈ G.turns n v) :
    ∃! x, x ∈ G.nb (v i) ∧ x ∈ G.nb (v (roll n i)) ∧ ∀ k < n, x ≠ v k := by
  obtain ⟨ui,p,hp,hp'⟩ := mem_turns.mp hi
  exact ⟨p,⟨hp,hp',c.turn_out h ui hp hp'⟩,fun _ hy => c.turn_unique h ui hy.1 hy.2.1 hp hp'⟩

theorem turn_distinct (hi : i ∈ G.turns n v) (hj : j ∈ G.turns n v) (hne : i ≠ j)
    (hx : x ∈ G.nb (v i)) (hx' : x ∈ G.nb (v (roll n i))) (hy : y ∈ G.nb (v j))
    (hy' : y ∈ G.nb (v (roll n j))) : x ≠ y := by
  rintro rfl
  have ui := (mem_turns.mp hi).1
  have uj := (mem_turns.mp hj).1
  have ri := roll_lt c.pos i
  have rj := roll_lt c.pos j
  have ne {k l : ℕ} (hk : k < n) (hl : l < n) (e : k ≠ l) : v k ≠ v l :=
    fun he => e (c.inj (mem_range.mpr hk) (mem_range.mpr hl) he)
  have hp := ne ui uj hne
  have hq := ne ri uj (fun e => c.turn_not_next h hi (e.symm ▸ hj))
  have ht := ne ui rj (fun e => c.turn_not_next h hj (e ▸ hi))
  have hr := ne ri rj (by unfold roll; split_ifs <;> omega)
  have he := Board.SmallCore.full (G.symm hx) (G.symm hx') (G.symm hy)
    (G.ne (c.edge i ui)) hp hq
  have hs := G.symm hy'
  rw [he,mem_insert,mem_insert,mem_singleton] at hs
  exact hs.elim ht.symm (fun u => u.elim hr.symm (G.ne (c.edge j uj)).symm)

theorem turn_tips : ∃ p : ℕ → V, Set.InjOn p (↑(G.turns n v) : Set ℕ) ∧
    ∀ i ∈ G.turns n v, p i ∈ G.nb (v i) ∧ p i ∈ G.nb (v (roll n i)) ∧
      ∀ k < n, p i ≠ v k := by
  have ex (i : ℕ) : ∃ x, i ∈ G.turns n v →
      x ∈ G.nb (v i) ∧ x ∈ G.nb (v (roll n i)) ∧ ∀ k < n, x ≠ v k := by
    by_cases hi : i ∈ G.turns n v
    · obtain ⟨x,hx,_⟩ := c.turn_third h hi
      exact ⟨x,fun _ => hx⟩
    exact ⟨v 0,fun e => (hi e).elim⟩
  choose p hp using ex
  refine ⟨p,?_,hp⟩
  intro i hi j hj he
  exact by_contra fun ne => c.turn_distinct h hi hj ne (hp i hi).1 (hp i hi).2.1
    (hp j hj).1 (hp j hj).2.1 he

end Near

/-- Old edge number to new edge number. Edge r becomes edge zero.
In the reflected case the old right endpoint becomes the new left endpoint. -/
def turnShift (n r : ℕ) (flip : Bool) (i : ℕ) :=
  if flip then (if i ≤ r then r-i else n+r-i)
  else (if r ≤ i then i-r else n+i-r)

/-- New edge number to old edge number. -/
def turnEdge (n r : ℕ) (flip : Bool) (i : ℕ) :=
  if flip then turnShift n r true i else turnAt n r i

def turnPoint (n r : ℕ) (flip : Bool) (i : ℕ) :=
  if flip then roll n (turnEdge n r flip i) else turnEdge n r flip i

namespace Near
variable {flip : Bool}

private theorem shift_lt (hr : r < n) (hi : i < n) : turnShift n r flip i < n := by
  unfold turnShift; split_ifs <;> omega

private theorem edge_lt (hr : r < n) (hi : i < n) : turnEdge n r flip i < n := by
  unfold turnEdge
  split
  · exact shift_lt hr hi
  unfold turnAt; split <;> omega

private theorem edge_shift (hr : r < n) (hi : i < n) :
    turnEdge n r flip (turnShift n r flip i) = i := by
  cases flip <;> simp only [turnEdge,turnAt,turnShift,Bool.false_eq_true,
    ↓reduceIte] <;> split_ifs <;> omega

private theorem shift_edge (hr : r < n) (hi : i < n) :
    turnShift n r flip (turnEdge n r flip i) = i := by
  cases flip <;> simp only [turnEdge,turnAt,turnShift,Bool.false_eq_true,
    ↓reduceIte] <;> split_ifs <;> omega

private theorem point_lt (hr : r < n) (hi : i < n) : turnPoint n r flip i < n := by
  unfold turnPoint
  split
  · exact roll_lt (by omega) _
  exact edge_lt hr hi

private theorem point_inj (hr : r < n) :
    Set.InjOn (turnPoint n r flip) (↑(range n) : Set ℕ) := by
  intro i hi j hj eq
  have ui := mem_range.mp hi
  have uj := mem_range.mp hj
  have he : turnEdge n r flip i = turnEdge n r flip j := by
    unfold turnPoint at eq
    split at eq
    · have a := edge_lt (flip := flip) hr ui
      have b := edge_lt (flip := flip) hr uj
      unfold roll at eq
      split_ifs at eq <;> omega
    exact eq
  exact (shift_edge (flip := flip) hr ui).symm.trans
    ((congrArg (turnShift n r flip) he).trans (shift_edge hr uj))

private theorem point_step (hr : r < n) (hi : i < n) :
    (turnPoint n r flip i = turnEdge n r flip i ∧
      turnPoint n r flip (roll n i) = roll n (turnEdge n r flip i)) ∨
    (turnPoint n r flip i = roll n (turnEdge n r flip i) ∧
      turnPoint n r flip (roll n i) = turnEdge n r flip i) := by
  cases flip
  · refine .inl ⟨rfl,?_⟩
    change turnAt n r (roll n i) = roll n (turnAt n r i)
    unfold turnAt roll
    split_ifs <;> omega
  refine .inr ⟨rfl,?_⟩
  change roll n (turnShift n r true (roll n i)) = turnShift n r true i
  simp only [turnShift,↓reduceIte,roll]
  split_ifs <;> omega

variable (c : G.Near n v)
include c

/-- Both orientations preserve the selected circle and transport its
entire set of triangle edges. -/
theorem reindex (hr : r < n) (rev : Bool) :
    let w := fun i => v (turnPoint n r rev i)
    G.Near n w ∧ G.turns n w = (G.turns n v).image (turnShift n r rev) ∧
      (range n).image w = (range n).image v := by
  let w := fun i => v (turnPoint n r rev i)
  have hu := point_inj (flip := rev) hr
  have hm : (range n).image (turnPoint n r rev) = range n := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn hu])
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (point_lt hr (mem_range.mp ha))
  have hv : (range n).image w = (range n).image v := by
    exact (image_image (s := range n) (f := turnPoint n r rev) (g := v)).symm.trans
      (congrArg (fun s => s.image v) hm)
  have d : G.Circuit n w := by
    refine ⟨c.size,?_,?_⟩
    · intro i hi j hj eq
      exact hu hi hj (c.inj (mem_range.mpr (point_lt hr (mem_range.mp hi)))
        (mem_range.mpr (point_lt hr (mem_range.mp hj))) eq)
    intro i hi
    unfold w
    rcases point_step (flip := rev) hr hi with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact c.edge _ (edge_lt hr hi)
    exact G.symm (c.edge _ (edge_lt hr hi))
  have ht : G.Touches n w := by
    obtain ⟨i,hi,ht⟩ := c.hit
    have hh : v i ∈ (range n).image w := hv.symm ▸ mem_image_of_mem v (mem_range.mpr hi)
    obtain ⟨k,hk,eq⟩ := mem_image.mp hh
    exact ⟨k,mem_range.mp hk,eq.symm ▸ ht⟩
  have turn {i : ℕ} (hi : i < n) :
      i ∈ G.turns n w ↔ turnEdge n r rev i ∈ G.turns n v := by
    have hf := edge_lt (flip := rev) hr hi
    simp only [turns,mem_filter,mem_range,hi,hf,true_and,w]
    rcases point_step (flip := rev) hr hi with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    rw [a,b,inter_comm]
  have he : G.turns n w = (G.turns n v).image (turnShift n r rev) := by
    ext i
    constructor
    · intro hi
      have ui := (mem_turns.mp hi).1
      exact mem_image.mpr ⟨_,(turn ui).mp hi,shift_edge hr ui⟩
    intro hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have uk := (mem_turns.mp hk).1
    rw [turn (shift_lt hr uk),edge_shift hr uk]
    exact hk
  have hs : Set.InjOn (turnShift n r rev) (↑(G.turns n v) : Set ℕ) := by
    intro i hi j hj eq
    have e := congrArg (turnEdge n r rev) eq
    rwa [edge_shift hr (mem_turns.mp hi).1,edge_shift hr (mem_turns.mp hj).1] at e
  refine ⟨⟨d,c.big,ht,c.least,?_⟩,he,hv⟩
  intro z dz hz
  rw [he,card_image_of_injOn hs]
  exact c.best z dz hz

theorem rotate (hr : r < n) : G.Near n (fun i => v (turnAt n r i)) :=
  (c.reindex hr false).1

theorem rotate_turns (hr : r < n) :
    G.turns n (fun i => v (turnAt n r i)) = (G.turns n v).image (turnShift n r false) :=
  (c.reindex hr false).2.1

theorem at_zero (hi : i ∈ G.turns n v) :
    0 ∈ G.turns n (fun k => v (turnAt n i k)) := by
  rw [c.rotate_turns (mem_turns.mp hi).1]
  exact mem_image.mpr ⟨i,hi,by simp [turnShift]⟩

theorem at_last (hi : i ∈ G.turns n v) :
    n-1 ∈ G.turns n (fun k => v (turnAt n (roll n i) k)) := by
  have ui := (mem_turns.mp hi).1
  rw [c.rotate_turns (roll_lt c.pos i)]
  refine mem_image.mpr ⟨i,hi,?_⟩
  simp only [turnShift,Bool.false_eq_true,↓reduceIte,roll]
  split_ifs <;> omega

theorem turn_zero (h : G.LongStage) :
    ∃ w, G.Near n w ∧ 0 ∈ G.turns n w ∧ (range n).image w = (range n).image v := by
  obtain ⟨i,hi⟩ := c.turn_nonempty h
  have ui := (mem_turns.mp hi).1
  exact ⟨_,c.rotate ui,c.at_zero hi,(c.reindex ui false).2.2⟩

theorem turn_last (h : G.LongStage) :
    ∃ w, G.Near n w ∧ n-1 ∈ G.turns n w ∧ (range n).image w = (range n).image v := by
  obtain ⟨i,hi⟩ := c.turn_nonempty h
  have hr := roll_lt c.pos i
  exact ⟨_,c.rotate hr,c.at_last hi,(c.reindex hr false).2.2⟩

end Near
end Chroma.Frame
end

/- TriLayout -/
section
namespace Chroma.TriWord
open Finset OS

/-- A script cut just after a triangle. Each three-step ear at distance two
encounters an unaltered IYY or YYI, or else the adjusted YIF. -/
structure Layout {V : Type} [DecidableEq V] (G : Frame V) (n : ℕ) (v : ℕ → V)
    (s : Script) : Prop where
  near : G.Near n v
  size : 9 ≤ n
  total : (script s).length = n
  regular : Regular s
  lastTurn : n-2 ∈ G.turns n v
  last : ∃ a p, s = a ++ [p] ∧ (p = .tip ∨ p = .apex ∨ p = .bend)
  corner : ∀ i < n, (role s i).corner ↔ i ∈ G.turns n v
  pent : ∀ i < n, role s i = .f → G.HasEar n v (i-2) i 3
  three : ∀ i, i+2 < n → G.HasEar n v i (i+2) 3 →
    (role s i = .i ∧ role s (i+1) = .y ∧ role s (i+2) = .y) ∨
    (role s i = .y ∧ role s (i+1) = .y ∧ role s (i+2) = .i) ∨
    (role s i = .y ∧ role s (i+1) = .i ∧ role s (i+2) = .f)

end Chroma.TriWord
end

/- EarTrace -/
section
namespace Chroma
open Finset OS
variable {n i j k l m a b t : ℕ} {P : ℕ → Prop} {f : ℕ → ℕ}

private theorem gap_line (h : i < j) (hj : j < n) (hl : 2*(j-i) < n) (hk : k < n) :
    arcGap n i k + arcGap n k j = j-i ↔ i ≤ k ∧ k ≤ j := by
  unfold arcGap Nat.dist
  omega

private theorem gap_wrap (h : i < j) (hj : j < n) (hl : 2*(n+i-j) < n) (hk : k < n) :
    arcGap n i k + arcGap n k j = n+i-j ↔ j ≤ k ∨ k ≤ i := by
  unfold arcGap Nat.dist
  omega

private theorem gap_ordered (h : i < j) (hj : j < n) :
    ∃ P Q f g, WheelArc n j i (arcGap n i j) P f ∧
      WheelArc n j i (n-arcGap n i j) Q g ∧ (∀ k < n, P k ∨ Q k) ∧
      (2 * arcGap n i j < n → ∀ k < n, (arcGap n i k + arcGap n k j = arcGap n i j ↔ P k)) := by
  by_cases hl : j-i ≤ n+i-j
  · rw [show arcGap n i j = j-i by unfold arcGap Nat.dist; omega,
      show n-(j-i) = n+i-j by omega]
    exact ⟨_,_,_,_,(WheelArc.line h hj).rev,WheelArc.wrap h hj,
      fun _ _ => by omega,fun hs _ hk => gap_line h hj hs hk⟩
  rw [show arcGap n i j = n+i-j by unfold arcGap Nat.dist; omega,
    show n-(n+i-j) = j-i by omega]
  exact ⟨_,_,_,_,WheelArc.wrap h hj,(WheelArc.line h hj).rev,
    fun _ _ => by omega,fun hs _ hk => gap_wrap h hj hs hk⟩

theorem WheelArc.gap_pair (hi : i < n) (hj : j < n) (h : i ≠ j) :
    ∃ P Q f g, WheelArc n j i (arcGap n i j) P f ∧
      WheelArc n j i (n-arcGap n i j) Q g ∧ (∀ k < n, P k ∨ Q k) ∧
      (2 * arcGap n i j < n → ∀ k < n, (arcGap n i k + arcGap n k j = arcGap n i j ↔ P k)) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact gap_ordered h hj
  obtain ⟨P,Q,f,g,hp,hq,hu,he⟩ := gap_ordered h hi
  have comm (x y : ℕ) : arcGap n x y = arcGap n y x := by
    unfold arcGap
    rw [Nat.dist_comm]
  rw [comm i j]
  refine ⟨_,_,_,_,hp.rev,hq.rev,hu,?_⟩
  intro hs k hk
  rw [comm i k,comm k j,Nat.add_comm]
  exact he hs k hk

namespace Frame
variable {V : Type} {G : Frame V} {v w : ℕ → V}

/-- The new circuit contains the ear and meets the old circuit exactly on P. -/
def ArcTrace (G : Frame V) (n : ℕ) (v : ℕ → V) (t : ℕ) (w : ℕ → V)
    (m : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ z, G.Circuit m z ∧ (∀ i ≤ t, ∃ j < m, z j = w i) ∧
    (∀ i < n, (∃ j < m, z j = v i) ↔ P i)

theorem Ear.trace (e : G.Ear n v b a t w) (C : G.Circuit n v)
    (h : WheelArc n a b l P f) (hs : 3 ≤ t+l) : G.ArcTrace n v t w (t+l) P := by
  rw [Nat.add_comm t]
  obtain ⟨z,hz,hl,hr⟩ := C.arc_then h e
  have ht := e.pos
  refine ⟨z,hz.close (by omega) (by rw [hr,e.last,hl _ (Nat.zero_le _),h.first]),?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · exact ⟨0,by omega,by rw [hl _ (Nat.zero_le _),h.first,e.last]⟩
    exact ⟨l+i,by omega,hr i⟩
  intro i hi
  constructor
  · rintro ⟨j,hj,hv⟩
    by_cases hj' : j ≤ l
    · have he := C.inj (mem_range.mpr (h.span _ hj').1) (mem_range.mpr hi)
        ((hl _ hj').symm.trans hv)
      exact he ▸ (h.span _ hj').2
    have he := hr (j-l)
    rw [Nat.add_sub_of_le (by omega : l ≤ j)] at he
    exact (e.outside (j-l) (by omega) (by omega) _ hi (he.symm.trans hv)).elim
  intro hp
  obtain ⟨j,hj,rfl⟩ := h.cover _ hi hp
  exact ⟨j,by omega,hl _ hj⟩

theorem Ear.traces (e : G.Ear n v i j t w) (C : G.Circuit n v) :
    ∃ P Q, G.ArcTrace n v t w (t+arcGap n i j) P ∧
      G.ArcTrace n v t w (t+(n-arcGap n i j)) Q ∧ (∀ k < n, P k ∨ Q k) ∧
      (2 * arcGap n i j < n → ∀ k < n, (arcGap n i k + arcGap n k j = arcGap n i j ↔ P k)) := by
  obtain ⟨P,Q,f,g,hp,hq,hu,he⟩ := WheelArc.gap_pair e.left e.right e.ne
  obtain ⟨⟨_,hs⟩,⟨_,hl⟩⟩ := e.circuits C
  exact ⟨_,_,e.trace C hp hs.size,e.trace C hq hl.size,hu,he⟩

theorem Ear.short_trace (e : G.Ear n v i j t w) (C : G.Circuit n v)
    (h : 2 * arcGap n i j < n) :
    G.ArcTrace n v t w (t+arcGap n i j) (fun k => arcGap n i k + arcGap n k j = arcGap n i j) := by
  obtain ⟨P,_,⟨z,hz,hw,hv⟩,_,_,he⟩ := e.traces C
  exact ⟨z,hz,hw,fun i hi => (hv i hi).trans (he h i hi).symm⟩

end Frame
end Chroma
end

/- TriSpecial -/
section
namespace Chroma.TriWord
open Finset OS
variable {V : Type} [DecidableEq V]

/-- Data common to both final changes to a locked script. -/
structure Special (G : Frame V) (n : ℕ) (v : ℕ → V) (s : Script) : Prop where
  near : G.Near n v
  size : 9 ≤ n
  total : (script s).length = n
  active : Unlocked s
  corner : ∀ i < n, (role s i).corner ↔ i ∈ G.turns n v
  pent : ∀ i < n, role s i = .f → G.HasEar n v (i-2) i 3
  plain : ∀ i < n, ∀ x, Rim G n v i x →
    (role s i = .f ∨ role s i = .s) → ¬ G.HasTri x
  outer : ∀ i < n, ∀ x, Rim G n v i x → role s i = .r → G.HasTri x
  lastTurn : n-2 ∈ G.turns n v
  two : ∀ i < n, ∀ j < n, i ≠ j → 2 ≤ (role s i).depth → 2 ≤ (role s j).depth →
    i+2 = j ∨ j+2 = i
  unique : ∀ i < n, ∀ j < n, role s i = .r → role s j = .r → i = j
  free : ∀ i < n, role s i ≠ .f

namespace Special
variable {G : Frame V} {n : ℕ} {v : ℕ → V} {s : Script}

structure Close (_S : Special G n v s) : Prop where
  three : ∀ i, i+2 < n → G.HasEar n v i (i+2) 3 →
    (role s i).depth + (role s (i+2)).depth ≤ 1
  four : ∀ i, i+3 < n → G.HasEar n v i (i+3) 4 →
    (role s i = .s → role s (i+3) = .i) ∧ (role s (i+3) = .s → role s i = .i)
  five : ∀ i, i+2 < n → G.HasEar n v i (i+2) 5 →
    role s i ≠ .s ∨ role s (i+2) ≠ .s

def before (k : ℕ) : Script := List.replicate k .yy ++ [.bend]

def after (p : Part) : ℕ → Script
  | 0 => [p,.tip]
  | k+1 => [.plain,p] ++ List.replicate k .yy ++ [.apex]

/-- The position j is the first changed position. The k consecutive
four-step ears start there and form a maximal run to the left. -/
structure Text (_S : Special G n v s) (a : Script) (p : Part) (j k : ℕ) : Prop where
  source : Layout G n v (a ++ before k)
  locked : ¬ Unlocked (a ++ before k)
  front : ∀ q ∈ a, q = .yy ∨ q = .bend
  letter : p = .plain ∨ p = .outer
  output : s = a ++ after p k
  start : j = (script a).length + 1
  stop : n = j + 3*k + 3
  block : ∀ r < k, G.HasEar n v (j+3*r) (j+3*r+3) 4
  maximal : ∀ i, i+3 = j → ¬ G.HasEar n v i j 4
  stable : ∀ i < j, role s i = role (a ++ before k) i
  slot : ∀ i < n, role s i = .s → i = j ∨ (i = j+2 ∧ 0 < k)
  next : 0 < k → role s (j+3) = .i

end Special
end Chroma.TriWord
end

/- TriEdit -/
section
namespace Chroma.TriWord.Special
variable {a b : Script} {p : Part} {i j k : ℕ}

theorem cat (a b : Script) : script (a ++ b) = script a ++ script b :=
  List.flatMap_append

theorem cat_length (a b : Script) :
    (script (a ++ b)).length = (script a).length + (script b).length := by
  rw [cat,List.length_append]

theorem cat_left (b : Script) (hi : i < (script a).length) :
    role (a ++ b) i = role a i := by
  rw [role,cat,List.getD_eq_getElem?_getD,List.getElem?_append_left hi,
    role,List.getD_eq_getElem?_getD]

theorem cat_right (b : Script) (hi : (script a).length ≤ i) :
    role (a ++ b) i = role b (i - (script a).length) := by
  rw [role,cat,List.getD_eq_getElem?_getD,List.getElem?_append_right hi,
    role,List.getD_eq_getElem?_getD]

theorem yy_length (k : ℕ) :
    (script (List.replicate k .yy)).length = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,show Part.yy :: List.replicate k .yy =
      [.yy] ++ List.replicate k .yy from rfl,cat_length,ih,
      show (script [.yy]).length = 3 from rfl]
    omega

theorem before_length (k : ℕ) : (script (before k)).length = 3*k + 4 := by
  rw [before,cat_length,yy_length]
  rfl

theorem after_length (hp : p = .plain ∨ p = .outer) (k : ℕ) :
    (script (after p k)).length = 3*k + 4 := by
  cases k with
  | zero => rcases hp with rfl|rfl <;> rfl
  | succ k =>
    rw [after,cat_length,cat_length,yy_length,show (script [.apex]).length = 3 from rfl,
      show (script [.plain,p]).length = 4 from by rcases hp with rfl|rfl <;> rfl]
    omega

theorem before_cons (k : ℕ) : before (k+1) = [.yy] ++ before k := by
  rw [before,List.replicate_succ]
  rfl

theorem before_first (k : ℕ) : role (before k) 0 = .i := by
  cases k with
  | zero => rfl
  | succ k => rw [before_cons]; rfl

theorem after_first (hp : p = .plain ∨ p = .outer) (k : ℕ) :
    role (after p k) 0 = .i := by
  cases k <;> rcases hp with rfl|rfl <;> rfl

theorem stable_first (a : Script) (hp : p = .plain ∨ p = .outer)
    (hi : i < (script a).length + 1) :
    role (a ++ after p k) i = role (a ++ before k) i := by
  by_cases h : i < (script a).length
  · rw [cat_left _ h,cat_left _ h]
  have e : (script a).length ≤ i := by omega
  rw [cat_right _ e,cat_right _ e,show i - (script a).length = 0 by omega,
    after_first hp,before_first]

theorem fresh_in (a : Script) (hp : p = .plain ∨ p = .outer) (hk : 0 < k) :
    role (a ++ after p k) ((script a).length + 1 + 3) = .i := by
  rw [cat_right _ (show (script a).length ≤ (script a).length + 1 + 3 by omega),
    show (script a).length + 1 + 3 - (script a).length = 4 by omega]
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => rcases hp with rfl|rfl <;> rfl
    | succ k => rw [after,List.replicate_succ]; rcases hp with rfl|rfl <;> rfl

private theorem in_part (hi : i < (script a).length) :
    ∃ q ∈ a, role a i ∈ q.letters := by
  rw [role,List.getD_eq_getElem _ _ hi]
  exact List.mem_flatMap.mp (List.getElem_mem hi)

theorem low (ha : ∀ q ∈ a, q = .yy ∨ q = .bend ∨ q = .apex)
    (hi : i < (script a).length) : (role a i).depth ≤ 1 := by
  obtain ⟨q,hq,h⟩ := in_part hi
  generalize role a i = z at h ⊢
  rcases ha _ hq with rfl|rfl|rfl <;>
    simp only [Part.letters,List.mem_cons,List.not_mem_nil,or_false] at h <;>
    rcases h with rfl|rfl|h <;> first | decide | rcases h with rfl|rfl <;> decide

private theorem yy_corner (hi : i < 3*k) :
    ¬ (role (List.replicate k .yy) i).corner := by
  obtain ⟨q,hq,h⟩ := in_part ((yy_length k).symm ▸ hi : i < (script (List.replicate k .yy)).length)
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hq
  generalize role (List.replicate k .yy) i = z at h ⊢
  simp only [Part.letters,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> unfold Letter.corner <;> decide

private theorem old_corner (hi : i < 3*k+4) :
    (role (before k) i).corner ↔ i = 3*k+2 := by
  rw [before]
  by_cases h : i < 3*k
  · rw [cat_left _ (by rw [yy_length]; exact h),iff_false_intro (yy_corner h)]
    simp only [false_iff]; omega
  rw [cat_right _ (by rw [yy_length]; omega),yy_length]
  generalize he : i - 3*k = d
  have hd : d < 4 := by omega
  interval_cases d <;> simp [role,script,Part.letters,Letter.corner] <;> omega

private theorem apex_corner (hi : i < 3*k+3) :
    (role (List.replicate k .yy ++ [.apex]) i).corner ↔ i = 3*k+1 := by
  by_cases h : i < 3*k
  · rw [cat_left _ (by rw [yy_length]; exact h),iff_false_intro (yy_corner h)]
    simp only [false_iff]; omega
  rw [cat_right _ (by rw [yy_length]; omega),yy_length]
  generalize he : i - 3*k = d
  have hd : d < 3 := by omega
  interval_cases d <;> simp [role,script,Part.letters,Letter.corner] <;> omega

private theorem new_corner (hp : p = .plain ∨ p = .outer) (hi : i < 3*k+4) :
    (role (after p k) i).corner ↔ i = 3*k+2 := by
  cases k with
  | zero =>
    have hl : i < 4 := by omega
    rcases hp with rfl|rfl <;> interval_cases i <;> unfold Letter.corner <;> decide
  | succ k =>
    rw [after,List.append_assoc]
    have hq : (script [.plain,p]).length = 4 := by rcases hp with rfl|rfl <;> rfl
    by_cases h : i < 4
    · rw [cat_left _ (by rw [hq]; exact h)]
      have hc : ¬ (role [.plain,p] i).corner := by
        rcases hp with rfl|rfl <;> interval_cases i <;> unfold Letter.corner <;> decide
      rw [iff_false_intro hc]
      simp only [false_iff]; omega
    rw [cat_right _ (by rw [hq]; omega),hq,apex_corner (by omega)]
    omega

theorem fixed_corner (a : Script) (hp : p = .plain ∨ p = .outer)
    (hi : i < (script a).length + (3*k+4)) :
    (role (a ++ after p k) i).corner ↔ (role (a ++ before k) i).corner := by
  by_cases h : i < (script a).length
  · rw [cat_left _ h,cat_left _ h]
  have e : (script a).length ≤ i := by omega
  rw [cat_right _ e,cat_right _ e,new_corner hp (by omega),old_corner (by omega)]

end Chroma.TriWord.Special
end

/- TriOrdinaryPool -/
section
namespace Chroma.TriWord.Ordinary
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}
  {a s : Script} {p : Part}

/-- Only the triangle pattern and length of a layout are used here. -/
structure Cut (G : Frame V) (n : ℕ) (v : ℕ → V) (s : Script) : Prop where
  near : G.Near n v
  size : 9 ≤ n
  total : (script s).length = n
  regular : Regular s
  lastTurn : n-2 ∈ G.turns n v
  corner : ∀ i < n, (role s i).corner ↔ i ∈ G.turns n v

def tri : Part → Bool
  | .tip | .apex | .bend => true
  | _ => false

private def prior (a : Script) : Bool := tri (a.reverse.head?.getD .tip)

private theorem prior_snoc (a : Script) (p : Part) : prior (a ++ [p]) = tri p := by
  simp [prior]

private theorem prior_end (L : Cut G n v s) : prior s = true := by
  cases s using List.reverseRecOn with
  | nil => rfl
  | append_singleton a p =>
    rw [prior_snoc]
    have hh : 2 ≤ (script [p]).length := by cases p <;> decide
    have hn := L.size
    have hc := (L.corner _ (by omega)).mpr L.lastTurn
    rw [← L.total,Special.cat_length,Special.cat_right _ (by omega),
      show (script a).length + (script [p]).length - 2 - (script a).length =
        (script [p]).length - 2 by omega] at hc
    cases p <;> first | rfl | simp [role,script,Part.letters,Letter.corner] at hc

private theorem marked (a : Script) (hp : tri p = true) :
    2 ≤ (script (a ++ [p])).length ∧
      (role (a ++ [p]) ((script (a ++ [p])).length - 2)).corner := by
  have hh : 2 ≤ (script [p]).length := by cases p <;> decide
  rw [Special.cat_length]
  refine ⟨by omega,?_⟩
  rw [Special.cat_right _ (by omega),
    show (script a).length + (script [p]).length - 2 - (script a).length =
      (script [p]).length - 2 by omega]
  cases p <;> first | contradiction | unfold Letter.corner; decide

/-- A tip must start at least one ordinary position after the preceding
triangle. At the initial cut the preceding triangle is the last block. -/
private theorem separated (L : Cut G n v (a ++ .tip :: s)) (H : G.LongStage) :
    prior a ≠ true := by
  intro hc
  have hn := L.size
  have hi : (script a).length < n := by
    have ht := L.total
    change (script (a ++ ([.tip] ++ s))).length = n at ht
    rw [Special.cat_length,Special.cat_length,show (script [.tip]).length = 2 from rfl] at ht
    omega
  have ht : (script a).length ∈ G.turns n v := by
    apply (L.corner _ hi).mp
    rw [Special.cat_right _ le_rfl,Nat.sub_self]
    exact .inl rfl
  cases a using List.reverseRecOn with
  | nil =>
    change 0 ∈ G.turns n v at ht
    have hg := L.near.turn_gap H ht L.lastTurn (by omega)
    unfold arcGap Nat.dist at hg
    omega
  | append_singleton b p =>
    rw [prior_snoc] at hc
    obtain ⟨hb,hc⟩ := marked b hc
    have hu : (script (b ++ [p])).length-2 ∈ G.turns n v := by
      apply (L.corner _ (by omega)).mp
      rw [Special.cat_left _ (by omega)]
      exact hc
    have hg := L.near.turn_gap H hu ht (by omega)
    unfold arcGap Nat.dist at hg
    omega

def alphabet : List Part := [.yy,.five,.tip,.apex,.bend]

/-- Enumerate initial coordinates without any rotation or reflection.
The Boolean records whether the preceding part ended at a triangle. -/
def pool : ℕ → ℕ → Bool → List Script
  | 0, m, b => if m = 0 ∧ b = true then [[]] else []
  | d+1, m, b =>
    if m = 0 then (if b then [[]] else []) else
      alphabet.flatMap fun p =>
        if p.width ≤ m ∧ (b = true → p ≠ .tip) then
          (pool d (m-p.width) (tri p)).map (p :: ·)
        else []

private theorem width (p : Part) : 2 ≤ p.width := by cases p <;> decide

private theorem pool_mem (a s : Script) (L : Cut G n v (a ++ s))
    (H : G.LongStage) (d : ℕ) (hd : (script s).length ≤ 2*d+1) :
    s ∈ pool d (script s).length (prior a) := by
  induction s generalizing a d with
  | nil =>
    rw [List.append_nil] at L
    rw [prior_end L]
    cases d <;> exact List.mem_cons_self
  | cons p s ih =>
    have hp : p ∈ alphabet := by
      have h := L.regular p (List.mem_append_right _ List.mem_cons_self)
      cases p <;> simp [alphabet,Part.ordinary] at h ⊢
    have hq : prior a = true → p ≠ .tip := by
      rintro h rfl
      exact separated L H h
    have he : (script (p :: s)).length = p.width + (script s).length :=
      List.length_append
    have hw := width p
    rw [he] at hd ⊢
    cases d with
    | zero => omega
    | succ d =>
      rw [pool,ite_eq_right (by omega)]
      refine List.mem_flatMap.mpr ⟨p,hp,?_⟩
      rw [ite_eq_left (show p.width ≤ p.width + (script s).length ∧
        (prior a = true → p ≠ .tip) from ⟨by omega,hq⟩),Nat.add_sub_cancel_left]
      have h := ih (a ++ [p]) (by rw [List.append_assoc]; exact L) d (by omega)
      rw [prior_snoc] at h
      exact List.mem_map.mpr ⟨s,h,rfl⟩

def active (n : ℕ) (s : Script) : Bool :=
  n % 2 == 0 || s.any fun p => p == .five || p == .tip || p == .apex

def rows (n : ℕ) := (pool 6 n true).filter (active n)

theorem rows_mem (L : Cut G n v s) (H : G.LongStage) (U : Unlocked s) (hu : n ≤ 12) :
    s ∈ rows n := by
  refine List.mem_filter.mpr ⟨?_,?_⟩
  · have h := pool_mem [] s L H 6 (by rw [L.total]; omega)
    rw [L.total] at h
    exact h
  simpa [active,Unlocked,Part.release,L.total,or_assoc] using U

end Chroma.TriWord.Ordinary
end

/- TriOrdinary -/
section
namespace Chroma.TriWord

/-- All short, ordinary scripts with the chosen cut after a triangle.
The first letter below is the original position zero. -/
def ordinaryTable : ℕ → List Script
  | 9 => [
    [.yy,.yy,.apex],
    [.yy,.tip,.bend],
    [.yy,.apex,.apex],
    [.five,.bend],
    [.apex,.yy,.apex],
    [.apex,.apex,.apex],
    [.bend,.yy,.tip]]
  | 10 => [
    [.yy,.yy,.bend],
    [.yy,.five,.tip],
    [.yy,.tip,.yy,.tip],
    [.yy,.apex,.bend],
    [.yy,.bend,.apex],
    [.five,.yy,.tip],
    [.five,.tip,.apex],
    [.apex,.yy,.bend],
    [.apex,.five,.tip],
    [.apex,.apex,.bend],
    [.apex,.bend,.apex],
    [.bend,.yy,.apex],
    [.bend,.apex,.apex]]
  | 11 => [
    [.yy,.yy,.yy,.tip],
    [.yy,.yy,.tip,.apex],
    [.yy,.five,.apex],
    [.yy,.tip,.yy,.apex],
    [.yy,.tip,.apex,.apex],
    [.yy,.apex,.yy,.tip],
    [.five,.yy,.apex],
    [.five,.tip,.bend],
    [.five,.apex,.apex],
    [.apex,.yy,.yy,.tip],
    [.apex,.yy,.tip,.apex],
    [.apex,.five,.apex],
    [.apex,.apex,.yy,.tip],
    [.apex,.bend,.bend],
    [.bend,.five,.tip],
    [.bend,.apex,.bend],
    [.bend,.bend,.apex]]
  | 12 => [
    [.yy,.yy,.yy,.apex],
    [.yy,.yy,.tip,.bend],
    [.yy,.yy,.apex,.apex],
    [.yy,.five,.bend],
    [.yy,.tip,.yy,.bend],
    [.yy,.tip,.five,.tip],
    [.yy,.tip,.apex,.bend],
    [.yy,.tip,.bend,.apex],
    [.yy,.apex,.yy,.apex],
    [.yy,.apex,.apex,.apex],
    [.yy,.bend,.yy,.tip],
    [.five,.yy,.bend],
    [.five,.five,.tip],
    [.five,.tip,.yy,.tip],
    [.five,.apex,.bend],
    [.five,.bend,.apex],
    [.apex,.yy,.yy,.apex],
    [.apex,.yy,.tip,.bend],
    [.apex,.yy,.apex,.apex],
    [.apex,.five,.bend],
    [.apex,.apex,.yy,.apex],
    [.apex,.apex,.apex,.apex],
    [.apex,.bend,.yy,.tip],
    [.bend,.yy,.yy,.tip],
    [.bend,.yy,.tip,.apex],
    [.bend,.five,.apex],
    [.bend,.apex,.yy,.tip],
    [.bend,.bend,.bend]]
  | _ => []

private theorem pool_nine : Ordinary.rows 9 = ordinaryTable 9 := by decide
private theorem pool_ten : Ordinary.rows 10 = ordinaryTable 10 := by decide
private theorem pool_eleven : Ordinary.rows 11 = ordinaryTable 11 := by decide
private theorem pool_twelve : Ordinary.rows 12 = ordinaryTable 12 := by decide

variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V} {s : Script}

theorem Ordinary.Cut.mem (L : Ordinary.Cut G n v s) (H : G.LongStage)
    (U : Unlocked s) (hu : n ≤ 12) : s ∈ ordinaryTable n := by
  have hn := L.size
  have h : Ordinary.rows n = ordinaryTable n := by
    interval_cases n
    · exact pool_nine
    · exact pool_ten
    · exact pool_eleven
    exact pool_twelve
  rw [← h]
  exact Ordinary.rows_mem L H U hu

theorem Layout.ordinary_mem (L : Layout G n v s) (H : G.LongStage)
    (U : Unlocked s) (hu : n ≤ 12) : s ∈ ordinaryTable n :=
  Ordinary.Cut.mem ⟨L.near,L.size,L.total,L.regular,L.lastTurn,L.corner⟩ H U hu

theorem Plan.ordinary_mem (P : Plan G n v s) (H : G.LongStage)
    (R : Regular s) (ht : n-2 ∈ G.turns n v) (hu : n ≤ 12) : s ∈ ordinaryTable n :=
  Ordinary.Cut.mem ⟨P.near,P.size,P.total,R,ht,P.corner⟩ H P.active hu

end Chroma.TriWord
end

/- CircuitExit -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} {G : Frame V} {m n L i j t : ℕ} {v z w : ℕ → V}

theorem Ear.odd_bound (e : G.Ear m v i j t w) (C : G.Circuit m v)
    (hmin : G.NoEvenBelow L) (ho : m % 2 = 1) : L+1 ≤ t+m := by
  have ha := e.left
  have hb := e.right
  have hd := e.ne
  obtain ⟨hl,hr⟩ := e.both C
  by_contra! h
  by_cases he : (t + Nat.dist i j) % 2 = 0
  · exact hmin _ (by unfold Nat.dist; omega) he hl
  exact hmin _ (by unfold Nat.dist; omega) (by unfold Nat.dist at *; omega) hr

variable [DecidableEq V]

theorem Circuit.turn_at (D : G.Circuit n z) (hi : i < n) :
    ∃ w, G.Circuit n w ∧ w 0 = z i ∧ w 1 = z (roll n i) ∧
      (range n).image w = (range n).image z := by
  let w (k : ℕ) := z (turnAt n i k)
  have hs (k : ℕ) (hk : k < n) : turnAt n i k < n := by unfold turnAt; split <;> omega
  have hw : G.Circuit n w := by
    refine ⟨D.size,?_,?_⟩
    · intro a ha b hb eq
      have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      have he := D.inj (mem_range.mpr (hs _ ha')) (mem_range.mpr (hs _ hb')) eq
      unfold turnAt at he
      split_ifs at he <;> omega
    intro k hk
    have he : turnAt n i (roll n k) = roll n (turnAt n i k) := by
      unfold turnAt roll
      split_ifs <;> omega
    unfold w
    rw [he]
    exact D.edge _ (hs _ hk)
  refine ⟨w,hw,by simp [w,turnAt,hi],congrArg z ?_,?_⟩
  · unfold turnAt roll; split_ifs <;> omega
  refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn D.inj,card_image_of_injOn hw.inj])
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem z (mem_range.mpr (hs _ (mem_range.mp hk)))

/-- A common vertex forces a common edge since a frame is subcubic. -/
theorem Circuit.shared_step (C : G.Circuit m v) (D : G.Circuit n z)
    (hs : ((range m).image v ∩ (range n).image z).Nonempty) :
    ∃ i < m, ({v i,v (roll m i)} : Finset V) ⊆ (range m).image v ∩ (range n).image z := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
  obtain ⟨j,hj,eq⟩ := mem_image.mp h₂
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  obtain ⟨p,hp,he⟩ := roll_prev hi'
  obtain ⟨q,hq,hf⟩ := roll_prev hj'
  by_cases h : v (roll m i) ∈ (range n).image z
  · exact ⟨i,hi',insert_subset hx (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨mem_image_of_mem v (mem_range.mpr (roll_lt C.pos i)),h⟩))⟩
  by_cases h' : v p ∈ (range n).image z
  · refine ⟨p,hp,?_⟩
    rw [he]
    exact insert_subset (mem_inter.mpr ⟨mem_image_of_mem v (mem_range.mpr hp),h'⟩)
      (singleton_subset_iff.mpr hx)
  have hc : ({v (roll m i),v p} : Finset V) ⊆ G.nb (v i) := by
    have := C.edge p hp
    rw [he] at this
    exact insert_subset (C.edge _ hi') (singleton_subset_iff.mpr (G.symm this))
  have hd : ({z (roll n j),z q} : Finset V) ⊆ G.nb (v i) := by
    have := D.edge q hq
    rw [hf] at this
    rw [← eq]
    exact insert_subset (D.edge _ hj') (singleton_subset_iff.mpr (G.symm this))
  have hout : ({z (roll n j),z q} : Finset V) ⊆ (range n).image z :=
    insert_subset (mem_image_of_mem z (mem_range.mpr (roll_lt D.pos j)))
      (singleton_subset_iff.mpr (mem_image_of_mem z (mem_range.mpr hq)))
  have hdis : Disjoint ({v (roll m i),v p} : Finset V) {z (roll n j),z q} := by
    apply disjoint_left.mpr
    intro x a b
    rcases mem_insert.mp a with rfl|a
    · exact h (hout b)
    exact h' ((mem_singleton.mp a) ▸ hout b)
  have h4 := (card_le_card (union_subset hc hd)).trans (G.bound _)
  rw [card_union_of_disjoint hdis,card_pair (C.no_reverse hp hi' (congrArg v he)),
    card_pair (D.no_reverse hq hj' (congrArg z hf))] at h4
  omega

theorem Circuit.leave_set (D : G.Circuit n z) {S : Finset V}
    (hs : 2 ≤ ((range n).image z ∩ S).card) (ho : ¬ (range n).image z ⊆ S) :
    ∃ w, G.Circuit n w ∧ w 0 ∈ S ∧ w 1 ∉ S ∧ (range n).image w = (range n).image z := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < ((range n).image z ∩ S).card)
  obtain ⟨hi₀,hx'⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hi₀
  by_contra he
  have step (j : ℕ) (hj : j < n) (h : z j ∈ S) : z (roll n j) ∈ S := by
    by_contra hh
    obtain ⟨w,hw,ha,hb,hc⟩ := D.turn_at hj
    exact he ⟨w,hw,ha.symm ▸ h,hb.symm ▸ hh,hc⟩
  apply ho
  intro x h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact roll_induct (P := fun i => z i ∈ S) (mem_range.mp hi) hx' step k (mem_range.mp hk)

theorem Circuit.return_time (D : G.Circuit n z) {S : Finset V}
    (hs : 2 ≤ ((range n).image z ∩ S).card) (hb : z 1 ∉ S) :
    ∃ t < n, 2 ≤ t ∧ z t ∈ S ∧ (∀ i, 0 < i → i < t → z i ∉ S) ∧
      t + ((range n).image z ∩ S).card ≤ n+1 := by
  have hex : ∃ t, 0 < t ∧ t < n ∧ z t ∈ S := by
    by_contra he
    have hsub : (range n).image z ∩ S ⊆ {z 0} := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_inter.mp hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      have hk' : k = 0 := by
        by_contra hn
        exact he ⟨k,by omega,mem_range.mp hk,h⟩
      simp [hk']
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  let t := Nat.find hex
  obtain ⟨ht,ht',he⟩ := Nat.find_spec hex
  change z t ∈ S at he
  change 0 < t at ht
  change t < n at ht'
  have ho (i : ℕ) (hi : 0 < i) (hi' : i < t) : z i ∉ S :=
    fun h => Nat.find_min hex hi' ⟨hi,by omega,h⟩
  have hne : t ≠ 1 := fun e => hb (e ▸ he)
  refine ⟨t,ht',by omega,he,ho,?_⟩
  have hsub : ((range t).erase 0).image z ⊆ (range n).image z \ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨mem_image_of_mem z (range_mono ht'.le h₂),ho _ (by omega) (mem_range.mp h₂)⟩
  have hb' := card_le_card hsub
  have hn' := card_sdiff_add_card_inter ((range n).image z) S
  have hi := (erase_subset 0 (range t)).trans (range_mono ht'.le)
  rw [card_image_of_injOn (D.inj.mono (coe_subset.mpr hi)),
    card_erase_of_mem (mem_range.mpr ht),card_range] at hb'
  rw [card_image_of_injOn D.inj,card_range] at hn'
  omega

end Chroma.Frame
end

/- EarSpan -/
section
namespace Chroma
open Finset
variable {n i j a b r : ℕ}

def OnGap (n i j r : ℕ) : Prop :=
  r < n ∧ arcGap n i r + arcGap n r j = arcGap n i j

theorem arcGap_comm (n i j : ℕ) : arcGap n i j = arcGap n j i := by
  unfold arcGap
  rw [Nat.dist_comm]

theorem arcGap_self (n i : ℕ) : arcGap n i i = 0 := by unfold arcGap Nat.dist; omega

theorem OnGap.left (hi : i < n) : OnGap n i j i :=
  ⟨hi,by rw [arcGap_self,zero_add]⟩

theorem OnGap.right (hj : j < n) : OnGap n i j j :=
  ⟨hj,by rw [arcGap_self,add_zero]⟩

theorem OnGap.symm (h : OnGap n i j r) : OnGap n j i r := by
  refine ⟨h.1,?_⟩
  rw [arcGap_comm n j r,arcGap_comm n r i,Nat.add_comm,arcGap_comm n j i]
  exact h.2

theorem OnGap.ordered (h : OnGap n i j r) (hij : i < j) (hj : j < n)
    (hl : 2 * arcGap n i j < n) :
    (arcGap n i j = j-i ∧ i ≤ r ∧ r ≤ j) ∨
    (arcGap n i j = n+i-j ∧ (j ≤ r ∨ r ≤ i)) := by
  unfold OnGap arcGap Nat.dist at h
  unfold arcGap Nat.dist at hl ⊢
  omega

private theorem span_ends_lt (hi : i < j) (hj : j < n)
    (hl : 2 * arcGap n i j < n) (ha : OnGap n i j a) (hb : OnGap n i j b)
    (h : arcGap n i j ≤ arcGap n a b) :
    i = a ∧ j = b ∨ i = b ∧ j = a := by
  have h₁ := ha.ordered hi hj hl
  have h₂ := hb.ordered hi hj hl
  have := ha.1
  have := hb.1
  unfold arcGap Nat.dist at h
  unfold arcGap Nat.dist at hl h₁ h₂
  omega

theorem OnGap.ends (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (hl : 2 * arcGap n i j < n) (ha : OnGap n i j a) (hb : OnGap n i j b)
    (h : arcGap n i j ≤ arcGap n a b) :
    i = a ∧ j = b ∨ i = b ∧ j = a := by
  rcases lt_or_gt_of_ne hne with e|e
  · exact span_ends_lt e hj hl ha hb h
  rw [arcGap_comm n i j] at hl h
  have := span_ends_lt e hi hl ha.symm hb.symm h
  omega

theorem OnGap.same_ends (hi : i < n) (hj : j < n) (ha : a < n) (hb : b < n)
    (hij : i ≠ j) (hab : a ≠ b) (h₁ : 2 * arcGap n i j < n) (h₂ : 2 * arcGap n a b < n)
    (hs : ∀ r, OnGap n i j r ↔ OnGap n a b r) :
    i = a ∧ j = b ∨ i = b ∧ j = a := by
  rcases le_total (arcGap n i j) (arcGap n a b) with h|h
  · exact OnGap.ends hi hj hij h₁ ((hs _).mpr (.left ha)) ((hs _).mpr (.right hb)) h
  have := OnGap.ends ha hb hab h₂ ((hs _).mp (.left hi)) ((hs _).mp (.right hj)) h
  omega

end Chroma
end

/- NearEar -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} {G : Frame V} {v w z : ℕ → V} {n m i j k t : ℕ} {P : ℕ → Prop}

variable [DecidableEq V]

theorem ArcTrace.avoids (h : G.ArcTrace n v t w m P) (N : G.Near n v)
    (h₁ : 4 ≤ m) (h₂ : m < n) :
    (∀ k ≤ t, ¬ G.HasTri (w k)) ∧ (∀ k < n, P k → ¬ G.HasTri (v k)) := by
  obtain ⟨z,hz,he,hv⟩ := h
  have ht := N.least m h₁ h₂ z hz
  constructor
  · intro k hk h
    obtain ⟨j,hj,eq⟩ := he _ hk
    exact ht ⟨j,hj,eq.symm ▸ h⟩
  intro k hk hp h
  obtain ⟨j,hj,eq⟩ := (hv _ hk).mpr hp
  exact ht ⟨j,hj,eq.symm ▸ h⟩

omit [DecidableEq V] in
theorem ArcTrace.three (h : G.ArcTrace n v t w m P) (hm : m = 3) :
    ∀ k ≤ t, G.HasTri (w k) := by
  subst m
  obtain ⟨z,hz,he,_⟩ := h
  intro k hk
  obtain ⟨j,hj,eq⟩ := he _ hk
  exact eq ▸ hz.tri_at hj

/-- Neither resulting circuit can retain a triangle if both are shorter
and nontriangular. If one has length three, the other meets it along the ear. -/
theorem Ear.near_gap (e : G.Ear n v i j t w) (N : G.Near n v) (hn : 5 ≤ n) :
    arcGap n i j ≤ t := by
  by_contra! h
  have ht := e.pos
  have hg : 2 * arcGap n i j ≤ n := by unfold arcGap; omega
  obtain ⟨P,Q,hs,hl,hu,_⟩ := e.traces N.toCircuit
  have hw := hl.avoids N (by omega) (by omega)
  by_cases h₃ : t + arcGap n i j = 3
  · exact hw.1 _ le_rfl (hs.three h₃ _ le_rfl)
  have ha := hs.avoids N (by omega) (by omega)
  obtain ⟨k,hk,hit⟩ := N.hit
  exact (hu k hk).elim (fun hp => ha.2 _ hk hp hit) (fun hq => hw.2 _ hk hq hit)

theorem Ear.near_split (e : G.Ear n v i j t w) (N : G.Near n v) (hn : 5 ≤ n)
    (ht : t + arcGap n i j < n) :
    (t = 2 ∧ arcGap n i j = 1 ∧ ∀ k ≤ t, G.HasTri (w k)) ∨
    (4 ≤ t + arcGap n i j ∧ (∀ k ≤ t, ¬ G.HasTri (w k)) ∧
      ∀ r < n, arcGap n i r + arcGap n r j = arcGap n i j → ¬ G.HasTri (v r)) := by
  have hg := e.near_gap N hn
  have hp : 0 < arcGap n i j := by
    have := e.ne
    have := e.left
    have := e.right
    unfold arcGap Nat.dist
    omega
  have tr := e.short_trace N.toCircuit (by omega)
  by_cases h₃ : t + arcGap n i j = 3
  · exact .inl ⟨by omega,by omega,tr.three h₃⟩
  obtain ⟨_,hz⟩ := (e.circuits N.toCircuit).1
  have := hz.size
  exact .inr ⟨by omega,tr.avoids N (by omega) ht⟩

theorem Ear.near_touched (e : G.Ear n v i j t w) (N : G.Near n v) (hn : 5 ≤ n)
    (ht : t + arcGap n i j < n) (hk : k ≤ t) (hit : G.HasTri (w k)) :
    t = 2 ∧ arcGap n i j = 1 := by
  rcases e.near_split N hn ht with ⟨h,h',_⟩|⟨_,h,_⟩
  · exact ⟨h,h'⟩
  exact (h k hk hit).elim

theorem Ear.near_short (e : G.Ear n v i j t w) (N : G.Near n v) (hn : 11 ≤ n)
    (hmin : G.NoEvenBelow 12) (ht : t ≤ 5) :
    (t = 2 ∧ arcGap n i j = 1 ∧ ∀ k ≤ t, G.HasTri (w k)) ∨
    (((t = 3 ∧ arcGap n i j = 2) ∨ (t = 4 ∧ arcGap n i j = 1) ∨
      (t = 4 ∧ arcGap n i j = 3) ∨ (t = 5 ∧ arcGap n i j = 2) ∨
      (t = 5 ∧ arcGap n i j = 4)) ∧ (∀ k ≤ t, ¬ G.HasTri (w k)) ∧
      ∀ r < n, arcGap n i r + arcGap n r j = arcGap n i j → ¬ G.HasTri (v r)) := by
  have hg := e.near_gap N (by omega)
  rcases e.near_split N (by omega) (by omega) with h|⟨h,hs⟩
  · exact .inl h
  have hp : 0 < arcGap n i j := by
    have := e.ne
    have := e.left
    have := e.right
    unfold arcGap Nat.dist
    omega
  have ho : (t + arcGap n i j) % 2 ≠ 0 :=
    fun h₀ => hmin _ (by omega) h₀ (e.circuits N.toCircuit).1
  exact .inr ⟨by omega,hs⟩

/-- When a triangle lies on the wraparound arc, compare with the linear distance. -/
theorem Ear.near_linear (e : G.Ear n v i j t w) (N : G.Near n v)
    (h : i < j) (hl : 4 ≤ t+(n+i-j)) (hk : k < n) (ha : j ≤ k ∨ k ≤ i)
    (hit : G.HasTri (v k)) : j-i ≤ t := by
  by_contra! he
  have := e.right
  have tr := e.trace N.toCircuit (WheelArc.wrap h e.right) (by omega)
  exact (tr.avoids N hl (by omega)).2 k hk ha hit

end Chroma.Frame
end

/- ShortOverlap -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {m n L : ℕ} {v z : ℕ → V}

/-- A maximal excursion from the first circuit through the second gives an ear.
At least the interior of the ear is missing from the intersection. -/
theorem Circuit.exit_ear (_C : G.Circuit m v) (D : G.Circuit n z)
    (hs : 2 ≤ ((range n).image z ∩ (range m).image v).card)
    (ho : ¬ (range n).image z ⊆ (range m).image v) :
    ∃ i j t, G.HasEar m v i j t ∧ t + ((range n).image z ∩ (range m).image v).card ≤ n+1 := by
  obtain ⟨w,hw,ha,hb,he⟩ := D.leave_set hs ho
  rw [← he] at hs ⊢
  obtain ⟨t,ht,ht',hx,hy,hl⟩ := hw.return_time hs hb
  obtain ⟨i,hi,eq⟩ := mem_image.mp ha
  obtain ⟨j,hj,eq'⟩ := mem_image.mp hx
  refine ⟨i,j,t,⟨w,mem_range.mp hi,mem_range.mp hj,?_,by omega,eq.symm,eq'.symm,
    hw.inj.mono (coe_subset.mpr (range_mono ht)),?_,?_,by omega⟩,hl⟩
  · rintro rfl
    exact (show (0:ℕ) ≠ t by omega) (hw.inj (mem_range.mpr hw.pos) (mem_range.mpr ht)
      (eq.symm.trans eq'))
  · intro i h
    have := hw.edge i (h.trans ht)
    rw [roll, ite_eq_left (by omega)] at this
    exact this
  intro i hi hi' k hk heq
  exact hy _ hi hi' (mem_image.mpr ⟨k,mem_range.mpr hk,heq.symm⟩)

theorem Circuit.odd_inter (C : G.Circuit m v) (D : G.Circuit n z)
    (hmin : G.NoEvenBelow L) (hm : m % 2 = 1) (hn : n % 2 = 1)
    (hs : 2 ≤ ((range m).image v ∩ (range n).image z).card)
    (hne : (range m).image v ≠ (range n).image z) :
    L + ((range m).image v ∩ (range n).image z).card ≤ m+n := by
  by_cases ho : (range m).image v ⊆ (range n).image z
  · rw [inter_comm] at hs ⊢
    obtain ⟨i,j,t,⟨w,e⟩,ht⟩ := C.exit_ear D hs (fun h => hne (Subset.antisymm ho h))
    have := e.odd_bound C hmin hm
    omega
  obtain ⟨i,j,t,⟨w,e⟩,ht⟩ := D.exit_ear C hs ho
  have := e.odd_bound D hmin hn
  omega

/-- Distinct intersecting short odd circuits can only be two seven-circuits
sharing precisely the two ends of one edge. -/
theorem Circuit.short_overlap (C : G.Circuit m v) (D : G.Circuit n z)
    (hmin : G.NoEvenBelow 12) (hm : m = 5 ∨ m = 7) (hn : n = 5 ∨ n = 7)
    (hs : ((range m).image v ∩ (range n).image z).Nonempty) :
    m = n ∧ ((range m).image v = (range n).image z ∨
      (m = 7 ∧ ∃ i < m, (range m).image v ∩ (range n).image z = {v i,v (roll m i)})) := by
  by_cases h : (range m).image v = (range n).image z
  · have he := congrArg card h
    rw [card_image_of_injOn C.inj,card_image_of_injOn D.inj,card_range,card_range] at he
    exact ⟨he,.inl h⟩
  obtain ⟨i,hi,hs'⟩ := C.shared_step D hs
  have hc := card_pair (G.ne (C.edge i hi))
  have hl := card_le_card hs'
  rw [hc] at hl
  have := C.odd_inter D hmin (by omega) (by omega) hl h
  exact ⟨by omega,.inr ⟨by omega,i,hi,(eq_of_subset_of_card_le hs' (by omega)).symm⟩⟩

end Chroma.Frame
end

/- NearConflict -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {v w z : ℕ → V}
  {n m i j a b r t u : ℕ}

theorem Ear.gap_circuit (e : G.Ear n v i j t w) (C : G.Circuit n v)
    (h : 2 * arcGap n i j < n) :
    ∃ x, G.Circuit (t+arcGap n i j) x ∧
      (∀ k ≤ t, w k ∈ (range (t+arcGap n i j)).image x) ∧
      ∀ k < n, v k ∈ (range (t+arcGap n i j)).image x ↔ OnGap n i j k := by
  obtain ⟨x,hx,hw,hv⟩ := e.short_trace C h
  refine ⟨x,hx,fun k hk => ?_,fun k hk => ?_⟩
  · simpa only [mem_image,mem_range] using hw k hk
  simp only [mem_image,mem_range,OnGap,hk,true_and]
  exact hv _ hk

private theorem Near.edge_gap (N : G.Near n v) (H : G.LongStage) (C : G.Circuit m z)
    (ha : a < m) (hi : i < n) (hj : j < n)
    (h₁ : v i ∈ ({z a,z (roll m a)} : Finset V))
    (h₂ : v j ∈ ({z a,z (roll m a)} : Finset V)) : arcGap n i j ≤ 1 := by
  by_cases he : v i = v j
  · have eq := N.inj (mem_range.mpr hi) (mem_range.mpr hj) he
    rw [eq,arcGap_self]
    decide
  have h : v j ∈ G.nb (v i) := by
    simp only [mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂] at he ⊢
    · exact (he rfl).elim
    · exact C.edge _ ha
    · exact G.symm (C.edge _ ha)
    exact (he rfl).elim
  have he' := N.no_chord H hi hj h
  unfold roll at he'
  unfold arcGap Nat.dist
  split_ifs at he' <;> omega

/-- Different short arcs cannot meet when one produces a five-circuit.
For two seven-circuits every common pair of positions is consecutive or equal. -/
theorem Ear.near_conflict (e : G.Ear n v i j t w) (f : G.Ear n v a b u z)
    (N : G.Near n v) (H : G.LongStage) (hn : 11 ≤ n) (hmin : G.NoEvenBelow 12)
    (he : t + arcGap n i j = 5 ∨ t + arcGap n i j = 7)
    (hf : u + arcGap n a b = 5 ∨ u + arcGap n a b = 7)
    (hr : OnGap n i j r) (hr' : OnGap n a b r) :
    (t = u ∧ (i = a ∧ j = b ∨ i = b ∧ j = a)) ∨
    (t + arcGap n i j = 7 ∧ u + arcGap n a b = 7 ∧
      ∀ s, OnGap n i j s → OnGap n a b s → arcGap n r s ≤ 1) := by
  have hl : 2 * arcGap n i j < n := by have := e.near_gap N (by omega); omega
  have hk : 2 * arcGap n a b < n := by have := f.near_gap N (by omega); omega
  obtain ⟨x,hx,_,px⟩ := e.gap_circuit N.toCircuit hl
  obtain ⟨y,hy,_,py⟩ := f.gap_circuit N.toCircuit hk
  have hmem (k : ℕ) (h : OnGap n i j k) (h' : OnGap n a b k) :
      v k ∈ (range (t+arcGap n i j)).image x ∩ (range (u+arcGap n a b)).image y :=
    mem_inter.mpr ⟨(px _ h.1).mpr h,(py _ h'.1).mpr h'⟩
  obtain ⟨hm,hs|⟨h₇,k,ha,hi⟩⟩ := hx.short_overlap hy hmin he hf ⟨_,hmem _ hr hr'⟩
  · have hg := OnGap.same_ends e.left e.right f.left f.right e.ne f.ne hl hk (by
      intro r
      by_cases h : r < n
      · rw [← px r h,← py r h,hs]
      exact ⟨fun p => (h p.1).elim,fun p => (h p.1).elim⟩)
    refine .inl ⟨?_,hg⟩
    rcases hg with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h'] at hm
      omega
    rw [h,h',arcGap_comm n b a] at hm
    omega
  refine .inr ⟨h₇,by omega,?_⟩
  intro s h h'
  exact N.edge_gap H hx ha hr.1 h.1 (hi ▸ hmem _ hr hr') (hi ▸ hmem _ h h')

end Chroma.Frame
end

/- TriGapLetters -/
section
namespace Chroma.TriWord
variable {s : Script} {i j n : ℕ}

/-- Ordinary parts have no isolated or outer place. -/
theorem Regular.excludes (h : Regular s) (i : ℕ) : role s i ≠ .s ∧ role s i ≠ .r := by
  by_cases hi : i < (script s).length
  · have hm : role s i ∈ script s := by
      rw [role,List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem _
    obtain ⟨p,hp,hb⟩ := List.mem_flatMap.mp hm
    have ho := h _ hp
    cases p <;> simp [Part.ordinary,Part.letters] at ho hb <;> grind
  rw [role,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  decide

theorem Letter.deep {d : Letter} (hd : 2 ≤ d.depth) :
    d = .f ∨ d = .t ∨ d = .s ∨ d = .r := by
  cases d <;> first | contradiction | decide

theorem Regular.deep (h : Regular s) (hd : 2 ≤ (role s i).depth) :
    role s i = .f ∨ role s i = .t := by
  have he := h.excludes i
  rcases Letter.deep hd with h|h|h|h
  · exact .inl h
  · exact .inr h
  · exact (he.1 h).elim
  exact (he.2 h).elim

theorem Regular.bound (h : Regular s) (i : ℕ) : (role s i).depth ≤ 2 := by
  by_cases hd : 2 ≤ (role s i).depth
  · rcases h.deep hd with he|he <;> rw [he] <;> decide
  omega

private theorem role_head (s : Script) : role s 0 = .i ∨ role s 0 = .hook := by
  cases s with
  | nil => exact .inl rfl
  | cons p _ => cases p <;> first | exact .inl rfl | exact .inr rfl

private theorem role_inner (p : Part) (s : Script) (hi : i < p.width) :
    role (p :: s) i = p.letters.getD i .i := by
  rw [role,script,List.flatMap_cons,List.getD_append _ _ _ _ hi]

private theorem role_tail (p : Part) (s : Script) (i : ℕ) :
    role (p :: s) (p.width+i) = role s i := by
  rw [Part.width,role,script,List.flatMap_cons,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left]
  rfl

private def PairRule (x z : Letter) : Prop :=
  (x.corner ↔ z = .t ∨ z = .v) ∧ (x ≠ .r → z ≠ .r → x.depth + z.depth ≤ 2)

private instance (x z : Letter) : Decidable (PairRule x z) := by
  unfold PairRule Letter.corner
  infer_instance

private theorem pair_rule (s : Script) (i : ℕ) : PairRule (role s i) (role s (i+1)) := by
  induction s generalizing i with
  | nil =>
    simp only [role,script,List.flatMap_nil,List.getD_eq_getElem?_getD,List.getElem?_nil,
      Option.getD_none]
    decide
  | cons p s ih =>
    by_cases hi : p.width ≤ i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_assoc,role_tail,role_tail]
      exact ih k
    have check (q : Part) : ∀ j : Fin q.width,
        PairRule (q.letters.getD j.val .i) (q.letters.getD (j.val+1) .i) ∧
        PairRule (q.letters.getD j.val .i) (q.letters.getD (j.val+1) .hook) := by
      cases q <;> decide
    have hc := check p ⟨i,by omega⟩
    dsimp only at hc
    rw [role_inner p s (by omega)]
    by_cases hj : i+1 < p.width
    · rw [role_inner p s hj]
      exact hc.1
    have eq : i+1 = p.width+0 := by omega
    rw [eq,role_tail]
    have hx : p.letters.length ≤ i+1 := Nat.le_of_not_lt hj
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none hx,Option.getD_none] at hc
    rcases role_head s with h|h
    · rw [h]
      exact hc.1
    rw [h]
    exact hc.2

theorem role_adjacent (ha : role s i ≠ .r) (hb : role s (i+1) ≠ .r) :
    (role s i).depth + (role s (i+1)).depth ≤ 2 :=
  (pair_rule s i).2 ha hb

theorem role_last (hl : (script s).length = n) (hn : 0 < n) :
    ¬ (role s (n-1)).corner := by
  intro hc
  have he := (pair_rule s _).1.mp hc
  rw [Nat.sub_add_cancel hn,role,List.getD_eq_getElem?_getD,List.getElem?_eq_none hl.le] at he
  simp at he

theorem role_tip (h : role s i = .t) : 0 < i ∧ (role s (i-1)).corner := by
  cases i with
  | zero =>
    rcases role_head s with he|he <;> rw [he] at h <;> contradiction
  | succ i => exact ⟨Nat.succ_pos _,(pair_rule s i).1.mpr (.inl h)⟩

/-- All four positions preceding F lie in its own five-place block. -/
theorem role_five (h : role s i = .f) :
    4 ≤ i ∧ ∀ j, i ≤ j+4 → j < i → (role s j).depth ≤ 1 := by
  induction s generalizing i with
  | nil => simp [role,script,List.getD_eq_getElem?_getD] at h
  | cons p s ih =>
    by_cases hi : p.width ≤ i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [role_tail] at h
      obtain ⟨hk,hb⟩ := ih h
      refine ⟨by omega,?_⟩
      intro j hj h'j
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show p.width ≤ j by omega)
      rw [role_tail]
      exact hb l (by omega) (by omega)
    have check (q : Part) : ∀ j : Fin q.width,
        q.letters.getD j.val .i = .f → q = .five ∧ j.val = 4 := by
      cases q <;> decide
    rw [role_inner p s (by omega)] at h
    have he : p = .five ∧ i = 4 := check p ⟨i,by omega⟩ h
    rcases he with ⟨rfl,rfl⟩
    refine ⟨le_rfl,?_⟩
    intro j _ hj
    rw [role_inner .five s (show j < 5 by omega)]
    interval_cases j <;> decide

end Chroma.TriWord
end

/- TriGapEar -/
section
namespace Chroma.TriWord
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {v w : ℕ → V}
  {s : Script} {n i j t : ℕ} {x y : V}

theorem OpenAt.swap (h : OpenAt s i j t) : OpenAt s j i t := by
  rcases h with h|h|h
  · exact .inl (by rwa [Nat.add_comm (role s j).depth])
  · exact .inr (.inr h)
  exact .inr (.inl h)

/-- The two circle edges leave at most one neighbour off the circle. -/
theorem Rim.eq_on_circuit (hx : Rim G n v i x) (hy : Rim G n v i y)
    (C : G.Circuit n v) (hi : i < n) : x = y := by
  obtain ⟨k,hk,hki⟩ := roll_prev hi
  have h := C.edge _ hk
  rw [hki] at h
  have hr := roll_lt C.pos i
  have hs := Board.SmallCore.full hx.1 (C.edge _ hi) (G.symm h)
    (hx.2 _ hr) (hx.2 _ hk) (C.no_reverse hk hi (congrArg v hki))
  have hu := hy.1
  rw [hs,mem_insert,mem_insert,mem_singleton] at hu
  exact (hu.resolve_right fun hf => hf.elim (hy.2 _ hr) (hy.2 _ hk)).symm

omit [DecidableEq V] in
theorem Rim.first (e : G.Ear n v i j t w) (ht : 2 ≤ t) : Rim G n v i (w 1) := by
  refine ⟨?_,e.outside _ (by decide) ht⟩
  rw [← e.first]
  exact e.edge 0 e.pos

theorem Layout.plain (L : Layout G n v s) (i : ℕ) (hi : i < n) (x : V)
    (hx : Rim G n v i x) (h : role s i = .f ∨ role s i = .s) : ¬ G.HasTri x := by
  have hn := L.size
  obtain ⟨w,e⟩ := L.pent i hi (h.resolve_right (L.regular.excludes _).1)
  have hg := e.swap.near_gap L.near (by omega)
  have hr := hx.eq_on_circuit (Rim.first e.swap (by decide)) L.near.toCircuit hi
  rw [hr]
  rcases e.swap.near_split L.near (by omega) (by omega) with ⟨h,_⟩|⟨_,h,_⟩
  · contradiction
  exact h 1 (by decide)

theorem Layout.outer (L : Layout G n v s) (i : ℕ) (_ : i < n) (x : V)
    (_ : Rim G n v i x) (h : role s i = .r) : G.HasTri x :=
  ((L.regular.excludes _).2 h).elim

/-- A short ear avoiding triangles has neither a tip nor an outer position
at its ends. Only F or S can then have depth two. -/
def ClearEnd (s : Script) (i : ℕ) : Prop := role s i ≠ .t ∧ role s i ≠ .r

theorem ClearEnd.high (h : ClearEnd s i) (hd : 2 ≤ (role s i).depth) :
    role s i = .f ∨ role s i = .s := by
  rcases Letter.deep hd with h'|h'|h'|h'
  · exact .inl h'
  · exact (h.1 h').elim
  · exact .inr h'
  exact (h.2 h').elim

theorem ClearEnd.bound (h : ClearEnd s i) : (role s i).depth ≤ 2 := by
  by_cases hd : 2 ≤ (role s i).depth
  · rcases h.high hd with he|he <;> rw [he] <;> decide
  omega

private theorem clear_end (N : G.Near n v)
    (corn : ∀ k < n, (role s k).corner ↔ k ∈ G.turns n v)
    (outer : ∀ k < n, ∀ x, Rim G n v k x → role s k = .r → G.HasTri x)
    (e : G.Ear n v i j t w) (ht : 2 ≤ t) (ha : ∀ k ≤ t, ¬ G.HasTri (w k)) :
    ClearEnd s i := by
  have hi := e.left
  refine ⟨?_,fun h => ha 1 (by omega) (outer i hi _ (Rim.first e ht) h)⟩
  intro h
  obtain ⟨hp,hc⟩ := role_tip h
  have htri := N.turn_right ((corn (i-1) (by omega)).mp hc)
  rw [show roll n (i-1) = i by unfold roll; split <;> omega,← e.first] at htri
  exact ha 0 (by omega) htri

private theorem triangle_open (hn : 9 ≤ n) (hl : (script s).length = n)
    (corn : ∀ k < n, (role s k).corner ↔ k ∈ G.turns n v)
    (e : G.Ear n v i j 2 w) (hij : i < j) (hg : arcGap n i j = 1) :
    OpenAt s i j 2 := by
  have hi := e.left
  have hj := e.right
  have hx := e.edge 0 (by decide)
  have hy := G.symm (e.edge 1 (by decide))
  change w 1 ∈ G.nb (w 2) at hy
  rw [e.first] at hx
  rw [e.last] at hy
  unfold arcGap Nat.dist at hg
  by_cases h : j = i+1
  · refine .inr (.inl (.inl ⟨rfl,h,(corn i hi).mpr ?_⟩))
    exact Frame.mem_turns.mpr ⟨hi,w 1,hx,by rw [show roll n i = j by unfold roll; split <;> omega]; exact hy⟩
  have ht : j ∈ G.turns n v := Frame.mem_turns.mpr
    ⟨hj,w 1,hy,by rw [show roll n j = i by unfold roll; split <;> omega]; exact hx⟩
  have hc := (corn j hj).mpr ht
  rw [show j = n-1 by omega] at hc
  exact (role_last hl (by omega) hc).elim

/-- The cut at a triangle forces the shorter arc to be linear whenever
the ear and this arc form a shorter nontriangular circuit. -/
theorem clear_ear (N : G.Near n v) (hn : 9 ≤ n) (hl : (script s).length = n)
    (corn : ∀ k < n, (role s k).corner ↔ k ∈ G.turns n v)
    (outer : ∀ k < n, ∀ x, Rim G n v k x → role s k = .r → G.HasTri x)
    (last : n-2 ∈ G.turns n v) (e : G.Ear n v i j t w) (hij : i < j)
    (ht : t + arcGap n i j < n) :
    OpenAt s i j t ∨ (arcGap n i j = j-i ∧ 4 ≤ t+(j-i) ∧ j-i ≤ t ∧
      ClearEnd s i ∧ ClearEnd s j) := by
  have hg := e.near_gap N (by omega)
  rcases e.near_split N (by omega) ht with ⟨rfl,h,_⟩|⟨h,hw,hv⟩
  · exact .inl (triangle_open hn hl corn e hij h)
  have hj := e.right
  have he : arcGap n i j = j-i := by
    by_contra hne
    have hit := N.turn_right last
    rw [show roll n (n-2) = n-1 by unfold roll; split <;> omega] at hit
    apply hv (n-1) (by omega) _ hit
    unfold arcGap Nat.dist at hne ⊢
    omega
  refine .inr ⟨he,by omega,by omega,clear_end N corn outer e (by omega) hw,
    clear_end N corn outer e.swap (by omega) ?_⟩
  exact fun _ _ => hw _ (Nat.sub_le ..)

end Chroma.TriWord
end

/- TriMaxRun -/
section
namespace Chroma.TriWord.Special
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i j k : ℕ} {v : ℕ → V}
  {a s : Script}

def Run (G : Frame V) (n : ℕ) (v : ℕ → V) (j k : ℕ) : Prop :=
  ∀ r < k, G.HasEar n v (j+3*r) (j+3*r+3) 4

def Starts (G : Frame V) (n : ℕ) (v : ℕ → V) (j : ℕ) : Prop :=
  ∀ i, i+3 = j → ¬ G.HasEar n v i j 4

theorem parts (N : Layout G n v s) (hl : ¬ Unlocked s) :
    ∀ q ∈ s, q = .yy ∨ q = .bend := by
  intro q hq
  have ha := N.regular q hq
  have hb : ¬ q.release := fun h => hl (.inr ⟨q,hq,h⟩)
  cases q <;> simp [Part.ordinary,Part.release] at ha hb ⊢

omit [DecidableEq V] in
private theorem run_prepend (he : G.HasEar n v j (j+3) 4) (hr : Run G n v (j+3) k) :
    Run G n v j (k+1) := by
  intro r h
  cases r with
  | zero => exact he
  | succ r =>
    rw [show j + 3*(r+1) = j+3+3*r by omega]
    exact hr r (by omega)

/-- An attempt to extend through a preceding bend would put its
triangle on the short circuit created by the four-step ear. -/
private theorem no_bend (N : Layout G n v (a ++ [.bend] ++ before k)) :
    Starts G n v ((script (a ++ [.bend])).length+1) := by
  rintro i hi ⟨w,e⟩
  rw [cat_length,show (script [.bend]).length = 4 from rfl] at hi
  have h : i = (script a).length+2 := by omega
  have hc : (role (a ++ [.bend] ++ before k) i).corner := by
    rw [List.append_assoc,cat_right _ (by omega),show i-(script a).length = 2 by omega]
    exact .inr (.inr rfl)
  have ht := N.near.turn_left ((N.corner i e.left).mp hc)
  have hn := N.size
  have hg := e.near_gap N.near (by omega)
  have := e.near_touched N.near (by omega) (by omega) (Nat.zero_le 4) (by rwa [e.first])
  omega

private theorem extend (a : Script) (k : ℕ) (N : Layout G n v (a ++ before k))
    (hl : ¬ Unlocked (a ++ before k)) (hr : Run G n v ((script a).length+1) k) :
    ∃ b m, a ++ before k = b ++ before m ∧ Run G n v ((script b).length+1) m ∧
      Starts G n v ((script b).length+1) := by
  induction a using List.reverseRecOn generalizing k with
  | nil =>
    refine ⟨[],k,rfl,hr,?_⟩
    intro i hi
    change i+3 = 0+1 at hi
    omega
  | append_singleton a q ih =>
    by_cases h : Starts G n v ((script (a ++ [q])).length+1)
    · exact ⟨a ++ [q],k,rfl,hr,h⟩
    rcases parts N hl q (by simp) with rfl|rfl
    · unfold Starts at h
      push Not at h
      obtain ⟨i,hi,he⟩ := h
      have hj : (script (a ++ [.yy])).length+1 = (script a).length+1+3 := by
        rw [cat_length,show (script [.yy]).length = 3 from rfl]
      rw [hj] at hr hi he
      rw [show i = (script a).length+1 by omega] at he
      have eq : a ++ [.yy] ++ before k = a ++ before (k+1) := by
        rw [List.append_assoc,before_cons]
      rw [eq] at N hl ⊢
      exact ih (k+1) N hl (run_prepend he hr)
    exact (h (no_bend N)).elim

theorem maximal_run (N : Layout G n v s) (hl : ¬ Unlocked s) :
    ∃ a k, s = a ++ before k ∧ Run G n v ((script a).length+1) k ∧
      Starts G n v ((script a).length+1) := by
  obtain ⟨a,p,rfl,hp⟩ := N.last
  have h := parts N hl p (by simp)
  have he : p = .bend := by
    rcases hp with rfl|rfl|rfl <;> simp at h ⊢
  subst p
  exact extend a 0 N hl (fun _ h => (Nat.not_lt_zero _ h).elim)

end Chroma.TriWord.Special
end

/- TriSpots -/
section
namespace Chroma.TriWord.Special
variable {a : Script} {p : Part} {i j k : ℕ} {d : Letter}

/-- The last S may have to expand to an outer triangle. -/
def tailPos (j k : ℕ) : ℕ := if k = 0 then j else j+2

def Spot (j k : ℕ) (p : Part) (i : ℕ) (d : Letter) : Prop :=
  d.depth ≤ 1 ∨
  (k = 0 ∧ i = j+2 ∧ d = .t) ∨
  (0 < k ∧ i = j ∧ d = .s) ∨
  (i = tailPos j k ∧ ((p = .plain ∧ d = .s) ∨ (p = .outer ∧ d = .r)))

private theorem spot_after (hp : p = .plain ∨ p = .outer) (m : ℕ)
    (hi : i < 3*k + 4) : Spot (m+1) k p (m+i) (role (after p k) i) := by
  cases k with
  | zero =>
    have hl : i < 4 := by omega
    rcases hp with rfl|rfl <;> interval_cases i <;>
      simp [Spot,tailPos,role,script,Part.letters,after,Letter.depth]
  | succ k =>
    rw [after,List.append_assoc]
    have hq : (script [.plain,p]).length = 4 := by rcases hp with rfl|rfl <;> rfl
    by_cases h : i < 4
    · rw [cat_left _ (by rw [hq]; exact h)]
      rcases hp with rfl|rfl <;> interval_cases i <;>
        simp [Spot,tailPos,role,script,Part.letters,Letter.depth]
    rw [cat_right _ (by rw [hq]; omega),hq]
    apply Or.inl
    apply low
    · intro q hq
      simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at hq
      exact hq.elim (fun t => .inl t.2) (fun t => .inr (.inr t))
    rw [cat_length,yy_length,show (script [.apex]).length = 3 from rfl]
    omega

theorem spot (ha : ∀ q ∈ a, q = .yy ∨ q = .bend) (hp : p = .plain ∨ p = .outer)
    (hi : i < (script a).length + (3*k+4)) :
    Spot ((script a).length+1) k p i (role (a ++ after p k) i) := by
  by_cases h : i < (script a).length
  · rw [cat_left _ h]
    exact .inl (low (fun q hq => (ha q hq).imp_right Or.inl) h)
  rw [cat_right _ (by omega)]
  have t := spot_after (k := k) (i := i - (script a).length) hp (script a).length (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at t

theorem Spot.heavy (h : Spot j k p i d) (hd : 2 ≤ d.depth) : i = j ∨ i = j+2 := by
  rcases h with h|⟨_,h,_⟩|⟨_,h,_⟩|⟨h,_⟩
  · omega
  · exact .inr h
  · exact .inl h
  rw [tailPos] at h
  split at h <;> omega

theorem Spot.free (h : Spot j k p i d) : d ≠ .f := by
  rintro rfl
  simp [Spot,Letter.depth] at h

theorem Spot.small (h : Spot j k p i d) (hd : d = .s) :
    (0 < k ∧ i = j) ∨ (i = tailPos j k ∧ p = .plain) := by
  subst d
  simpa [Spot,Letter.depth] using h

theorem Spot.big (h : Spot j k p i d) (hd : d = .r) :
    i = tailPos j k ∧ p = .outer := by
  subst d
  simpa [Spot,Letter.depth] using h

theorem Spot.slot (h : Spot j k p i d) (hd : d = .s) :
    i = j ∨ (i = j+2 ∧ 0 < k) := by
  rcases h.small hd with ⟨_,h⟩|⟨h,_⟩
  · exact .inl h
  rw [tailPos] at h
  split at h <;> omega

theorem released (a : Script) (p : Part) (k : ℕ) : Unlocked (a ++ after p k) := by
  right
  cases k with
  | zero => exact ⟨.tip,by simp [after],.inr (.inl rfl)⟩
  | succ k => exact ⟨.apex,by simp [after],.inr (.inr rfl)⟩

end Chroma.TriWord.Special
end

/- TriSwitch -/
section
namespace Chroma.TriWord
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i j k : ℕ} {v : ℕ → V}
  {a s : Script} {x : V}

namespace Special

/-- With a nonempty run, the first S meets the first short seven-circuit
and cannot require an outer triangle. -/
theorem Run.first (hr : Run G n v j k) (N : G.Near n v) (hn : 9 ≤ n)
    (hk : 0 < k) (hx : Rim G n v j x) : ¬ G.HasTri x := by
  have h : G.HasEar n v j (j+3) 4 := hr 0 hk
  obtain ⟨w,e⟩ := h
  rw [hx.eq_on_circuit (Rim.first e (by decide)) N.toCircuit e.left]
  intro ht
  have hg := e.near_gap N (by omega)
  have := e.near_touched N (by omega) (by omega) (by decide) ht
  omega

private theorem choose (N : G.Near n v) (hi : i < n) :
    ∃ p : Part, (p = .plain ∨ p = .outer) ∧ ∀ x, Rim G n v i x →
      (p = .plain → ¬ G.HasTri x) ∧ (p = .outer → G.HasTri x) := by
  by_cases h : ∃ x, Rim G n v i x ∧ G.HasTri x
  · obtain ⟨y,hy,ht⟩ := h
    exact ⟨.outer,.inr rfl,fun x hx => ⟨by simp,fun _ => (hx.eq_on_circuit hy N.toCircuit hi).symm ▸ ht⟩⟩
  exact ⟨.plain,.inl rfl,fun x hx => ⟨fun _ ht => h ⟨x,hx,ht⟩,by simp⟩⟩

theorem switch (N : Layout G n v (a ++ before k)) (hl : ¬ Unlocked (a ++ before k))
    (hr : Run G n v ((script a).length+1) k) (hm : Starts G n v ((script a).length+1)) :
    ∃ p, ∃ S : Special G n v (a ++ after p k), S.Text a p ((script a).length+1) k := by
  have ha : ∀ q ∈ a, q = .yy ∨ q = .bend :=
    fun q hq => parts N hl q (List.mem_append_left _ hq)
  have hlen := N.total
  rw [cat_length,before_length] at hlen
  have ht : tailPos ((script a).length+1) k < n := by unfold tailPos; split <;> omega
  obtain ⟨p,hp,hw⟩ := choose N.near ht
  have hslot (i : ℕ) (hi : i < n) :
      Spot ((script a).length+1) k p i (role (a ++ after p k) i) :=
    spot ha hp (by omega)
  have S : Special G n v (a ++ after p k) := by
    refine ⟨N.near,N.size,?_,released a p k,?_,?_,?_,?_,N.lastTurn,?_,?_,fun i hi =>
      (hslot i hi).free⟩
    · rw [cat_length,after_length hp,hlen]
    · intro i hi
      rw [fixed_corner a hp (by omega)]
      exact N.corner _ hi
    · intro i hi hf
      exact ((hslot i hi).free hf).elim
    · rintro i hi x hx (hf|hs)
      · exact ((hslot i hi).free hf).elim
      rcases (hslot i hi).small hs with ⟨hk,rfl⟩|⟨rfl,hp⟩
      · exact hr.first N.near N.size hk hx
      exact (hw _ hx).1 hp
    · intro i hi x hx hs
      obtain ⟨rfl,hq⟩ := (hslot i hi).big hs
      exact (hw _ hx).2 hq
    · intro i hi j hj hne hu hv
      have h₁ := (hslot i hi).heavy hu
      have h₂ := (hslot j hj).heavy hv
      omega
    intro i hi j hj hu hv
    exact ((hslot i hi).big hu).1.trans ((hslot j hj).big hv).1.symm
  exact ⟨p,S,N,hl,ha,hp,rfl,rfl,by omega,hr,hm,fun _ => stable_first a hp,
    fun i hi => (hslot i hi).slot,fresh_in a hp⟩

end Special

/-- In a locked layout peel off the maximal run, then choose the last
plain or outer part from the actual neighbour of the circuit. -/
theorem Layout.edit (N : Layout G n v s) (hl : ¬ Unlocked s) :
    ∃ a p k, s = a ++ Special.before k ∧
      ∃ S : Special G n v (a ++ Special.after p k), S.Text a p ((script a).length+1) k := by
  obtain ⟨a,k,rfl,hr,hm⟩ := Special.maximal_run N hl
  obtain ⟨p,S,D⟩ := Special.switch N hl hr hm
  exact ⟨a,p,k,rfl,S,D⟩

end Chroma.TriWord
end

/- ArcTriangleCases -/
section
namespace Chroma.TriWord.Special
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {n j k : ℕ} {v : ℕ → V}
  {a s : Script} {p : Part} {S : Special G n v s}

/-- At length eleven, choose the orientation of the cut so that a
locked script ends in a seven-place interval. -/
def Chosen (G : Frame V) (n : ℕ) (v : ℕ → V) : Prop :=
  n = 11 → 5 ∈ G.turns n v → 2 ∈ G.turns n v

def casesFor (p : Part) : ℕ → List Script
  | 11 => [[.bend,.yy,p,.tip],[.bend,.plain,p,.apex]]
  | 13 => [[.yy,.yy,.yy,p,.tip],[.yy,.yy,.plain,p,.apex],
      [.yy,.plain,p,.yy,.apex],[.plain,p,.yy,.yy,.apex]]
  | _ => []

def table (n : ℕ) : List Script := casesFor .plain n ++ casesFor .outer n

private def prefixes : ℕ → List Script
  | 0 => [[]]
  | d+1 => [] :: (prefixes d).flatMap fun r => [.yy :: r, .bend :: r]

private theorem prefixes_mem (ha : ∀ q ∈ a, q = .yy ∨ q = .bend)
    (d : ℕ) (hd : (script a).length < 3*(d+1)) : a ∈ prefixes d := by
  induction d generalizing a with
  | zero =>
    cases a with
    | nil => exact List.mem_singleton.mpr rfl
    | cons q a =>
      have h := ha _ List.mem_cons_self
      change (q.letters ++ script a).length < _ at hd
      rw [List.length_append] at hd
      rcases h with rfl|rfl <;> simp [Part.letters] at hd
      omega
  | succ d ih =>
    rw [prefixes]
    cases a with
    | nil => exact List.mem_cons_self
    | cons q a =>
      have h := ha _ List.mem_cons_self
      have hq : 3 ≤ q.letters.length := by rcases h with rfl|rfl <;> decide
      change (q.letters ++ script a).length < _ at hd
      rw [List.length_append] at hd
      have hm := ih (a := a) (fun r hr => ha r (List.mem_cons_of_mem q hr)) (by omega)
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,hm,by rcases h with rfl|rfl <;> simp⟩)

private theorem check_eleven :
    ∀ a ∈ prefixes 2, ∀ k ∈ [0,1,2], (script a).length + 3*k + 4 = 11 →
    (a = [.yy,.bend] ∧ k = 0) ∨ (a = [.bend,.yy] ∧ k = 0) ∨
      (a = [.bend] ∧ k = 1) := by decide

private theorem check_thirteen :
    ∀ a ∈ prefixes 3, ∀ k ∈ [0,1,2,3], (script a).length + 3*k + 4 = 13 →
    (a = [.yy,.yy,.yy] ∧ k = 0) ∨ (a = [.yy,.yy] ∧ k = 1) ∨
      (a = [.yy] ∧ k = 2) ∨ (a = [] ∧ k = 3) := by decide

private theorem eleven (D : S.Text a p j k) (hc : Chosen G n v) (hn : n = 11) :
    s ∈ casesFor p n := by
  have hs := D.start
  have he := D.stop
  have hm := prefixes_mem D.front 2 (by omega)
  have hk : k ∈ [0,1,2] := by simp; omega
  rw [D.output,hn]
  rcases check_eleven a hm k hk (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h₅ := (D.source.corner 5 (by omega)).mp (.inr (.inr rfl))
    have h₂ := (D.source.corner 2 (by omega)).mpr (hc hn h₅)
    change Letter.y.corner at h₂
    simp [Letter.corner] at h₂
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem thirteen (D : S.Text a p j k) (hn : n = 13) :
    s ∈ casesFor p n := by
  have hs := D.start
  have he := D.stop
  have hm := prefixes_mem D.front 3 (by omega)
  have hk : k ∈ [0,1,2,3] := by simp; omega
  rw [D.output,hn]
  rcases check_thirteen a hm k hk (by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [after,casesFor]

theorem Text.odd (D : S.Text a p j k) : n % 2 = 1 := by
  have h : n % 2 ≠ 0 := fun he => D.locked (.inl (by rw [D.source.total,he]))
  omega

theorem Text.small (D : S.Text a p j k) (hc : Chosen G n v)
    (hl : 11 ≤ n) (hu : n ≤ 13) : s ∈ table n := by
  have ho := D.odd
  have h : s ∈ casesFor p n := by
    rcases show n = 11 ∨ n = 13 by omega with hn|hn
    · exact eleven D hc hn
    exact thirteen D hn
  rw [table,List.mem_append]
  rcases D.letter with rfl|rfl
  · exact .inl h
  exact .inr h

end Chroma.TriWord.Special
end

/- TriPent -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i j k : ℕ} {v : ℕ → V}

/-- For a linear arc of length two the full five-circuit avoids triangles. -/
theorem HasEar.pent_avoid (e : G.HasEar n v i (i+2) 3) (c : G.Near n v)
    (hn : 9 ≤ n) (hi : i ≤ k) (hk : k ≤ i+2) : ¬ G.HasTri (v k) := by
  obtain ⟨w,e⟩ := e
  have ha : arcGap n i (i+2) = 2 := by unfold arcGap Nat.dist; omega
  have hb := e.right
  rcases e.near_split c (by omega) (by omega) with ⟨h,_⟩|⟨_,_,h⟩
  · omega
  apply h k (by omega)
  unfold arcGap Nat.dist
  omega

theorem HasEar.pent_not_turn (e : G.HasEar n v i (i+2) 3) (c : G.Near n v)
    (hn : 9 ≤ n) (hi : i ≤ k+1) (hk : k ≤ i+2) : k ∉ G.turns n v := by
  intro h
  by_cases hr : i ≤ k
  · exact e.pent_avoid c hn hr hk (c.turn_left h)
  have hb := (Classical.choose_spec e).right
  have hu := c.turn_right h
  rw [show roll n k = i by unfold roll; split <;> omega] at hu
  exact e.pent_avoid c hn le_rfl (by omega) hu

/-- Even with bound ten, overlapping linear five-circuits must start
at the same position. Their vertex sets determine their main arcs. -/
theorem HasEar.pent_unique (e : G.HasEar n v i (i+2) 3) (f : G.HasEar n v j (j+2) 3)
    (c : G.Near n v) (hn : 9 ≤ n) (hf : G.NoEvenBelow 10)
    (hi : i ≤ j+2) (hj : j ≤ i+2) : i = j := by
  obtain ⟨w,e⟩ := e
  obtain ⟨z,f⟩ := f
  have ha : arcGap n i (i+2) = 2 := by unfold arcGap Nat.dist; omega
  have hb : arcGap n j (j+2) = 2 := by unfold arcGap Nat.dist; omega
  have he := e.gap_circuit c.toCircuit (by omega)
  have he' := f.gap_circuit c.toCircuit (by omega)
  rw [ha] at he
  rw [hb] at he'
  obtain ⟨x,hx,_,px⟩ := he
  obtain ⟨y,hy,_,py⟩ := he'
  have hi' := e.right
  have hj' := f.right
  have hs : ((range 5).image x ∩ (range 5).image y).Nonempty := by
    refine ⟨v (max i j),mem_inter.mpr ⟨(px _ (by omega)).mpr ?_,(py _ (by omega)).mpr ?_⟩⟩
    all_goals unfold OnGap arcGap Nat.dist; omega
  have heq : (range 5).image x = (range 5).image y := by
    by_contra h
    obtain ⟨a,ha',hh⟩ := hx.shared_step hy hs
    have hc := card_le_card hh
    rw [card_pair (G.ne (hx.edge _ ha'))] at hc
    have := hx.odd_inter hy hf (by decide) (by decide) hc h
    omega
  have eq := OnGap.same_ends e.left e.right f.left f.right e.ne f.ne
    (by omega) (by omega) (by
      intro r
      by_cases hr : r < n
      · rw [← px _ hr,← py _ hr,heq]
      exact ⟨fun H => (hr H.1).elim,fun H => (hr H.1).elim⟩)
  omega

end Chroma.Frame
end

/- TriShape -/
section
namespace Chroma.TriWord.Special
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {n i j k : ℕ} {v : ℕ → V}
  {a s : Script} {p : Part} {S : Special G n v s}

def high (n : ℕ) (s : Script) := (range n).filter fun i => 2 ≤ (role s i).depth

/-- Structural data for both the finite list and the longer odd layouts. -/
structure Shape (n : ℕ) (s : Script) : Prop where
  size : 11 ≤ n
  odd : n % 2 = 1
  small : n ≤ 13 → s ∈ table n
  last : ∃ a p, s = a ++ [p] ∧ (p = .tip ∨ p = .apex)
  endCorner : (role s (n-2)).corner
  slots : ∃ j, j+2 < n ∧ high n s = {j,j+2}
  two : ∀ i < n, ∀ j < n, i ≠ j → 2 ≤ (role s i).depth → 2 ≤ (role s j).depth →
    i+2 = j ∨ j+2 = i
  unique : ∀ i < n, ∀ j < n, role s i = .r → role s j = .r → i = j
  free : ∀ i < n, role s i ≠ .f

private theorem deep_pair (hp : p = .plain ∨ p = .outer) (k : ℕ) :
    2 ≤ (role (after p k) 1).depth ∧ 2 ≤ (role (after p k) 3).depth := by
  cases k with
  | zero => rcases hp with rfl|rfl <;> decide
  | succ k =>
    have hq : (script [.plain,p]).length = 4 := by rcases hp with rfl|rfl <;> rfl
    rw [after,List.append_assoc,cat_left _ (by rw [hq]; decide),
      cat_left _ (by rw [hq]; decide)]
    rcases hp with rfl|rfl <;> decide

theorem Text.slots (D : S.Text a p j k) : high n s = {j,j+2} := by
  have he := D.stop
  have hj := D.start
  ext i
  rw [high,mem_filter,mem_range,mem_insert,mem_singleton,D.output]
  constructor
  · rintro ⟨hi,hd⟩
    rw [hj]
    exact (spot D.front D.letter (by omega)).heavy hd
  intro h
  refine ⟨by omega,?_⟩
  rw [cat_right _ (by omega)]
  have hp := deep_pair D.letter k
  rcases h with h|h
  · rw [show i-(script a).length = 1 by omega]
    exact hp.1
  rw [show i-(script a).length = 3 by omega]
  exact hp.2

theorem Text.shape (D : S.Text a p j k) (hc : Chosen G n v) (hl : 11 ≤ n) :
    Shape n s := by
  refine ⟨hl,D.odd,D.small hc hl,?_,(S.corner _ (by omega)).mpr S.lastTurn,
    ⟨j,by have := D.stop; omega,D.slots⟩,S.two,S.unique,S.free⟩
  rw [D.output]
  cases k with
  | zero => exact ⟨a ++ [p],.tip,by rw [List.append_assoc]; rfl,.inl rfl⟩
  | succ k =>
    exact ⟨a ++ ([.plain,p] ++ List.replicate k .yy),.apex,
      by rw [List.append_assoc a _ [.apex]]; rfl,.inr rfl⟩

theorem Shape.lastTurn (T : Shape n s) (P : Plan G n v s) : n-2 ∈ G.turns n v :=
  (P.corner _ (by have := T.size; omega)).mp T.endCorner

theorem Shape.count (T : Shape n s) : (high n s).card = 2 := by
  obtain ⟨j,_,h⟩ := T.slots
  rw [h,card_pair (show j ≠ j+2 by omega)]

theorem Shape.distance (T : Shape n s) (hi : i ∈ high n s)
    (hj : j ∈ high n s) (he : i ≠ j) : arcGap n i j = 2 := by
  obtain ⟨r,_,hr⟩ := T.slots
  rw [hr,mem_insert,mem_singleton] at hi hj
  have := T.size
  unfold arcGap Nat.dist
  omega

/-- After moving the cut, the two deep positions are two steps apart
or on opposite sides of the cut with complementary distance two. -/
theorem Shape.rotated (T : Shape n s) (hi : i ∈ high n s) (hj : j ∈ high n s)
    (he : i ≠ j) (r : ℕ) (hr : r < n) (rev : Bool) :
    let d := Nat.dist (Frame.turnShift n r rev i) (Frame.turnShift n r rev j)
    d = 2 ∨ d+2 = n := by
  obtain ⟨z,hz,h⟩ := T.slots
  rw [h,mem_insert,mem_singleton] at hi hj
  dsimp only
  unfold Nat.dist Frame.turnShift
  split_ifs <;> omega

theorem Shape.linear (T : Shape n s) (hn : 15 ≤ n) (hi : i ∈ high n s) (hj : j ∈ high n s)
    (he : i ≠ j) (r : ℕ) (hr : r < n) (rev : Bool) :
    let d := Nat.dist (Frame.turnShift n r rev i) (Frame.turnShift n r rev j)
    d = 2 ∨ 13 ≤ d := by
  have h := T.rotated hi hj he r hr rev
  dsimp only at h ⊢
  omega

end Chroma.TriWord.Special
end

/- TriSpecialClose -/
section
namespace Chroma.TriWord.Special
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i j a b t k : ℕ}
    {v : ℕ → V} {s : Script} {S : Special G n v s}

private theorem close_dist (hn : 11 ≤ n) (h₁ : i ≤ j) (h₂ : j ≤ i+3) :
    arcGap n i j = j-i := by
  unfold arcGap Nat.dist
  omega

private theorem close_line (hn : 11 ≤ n) (hj : j < n) (h : j ≤ i+3)
    (hi : i ≤ a) (ha : a ≤ j) : OnGap n i j a := by
  refine ⟨by omega, ?_⟩
  rw [close_dist hn hi (by omega), close_dist hn ha (by omega), close_dist hn (by omega) h]
  omega

/-- A short ear of at least three steps cannot end at the last triangle. -/
private theorem close_tail (S : Special G n v s) (hn : 11 ≤ n)
    (e : G.HasEar n v i j t) (h₁ : 3 ≤ t) (h₂ : t ≤ 5) : j < n-2 := by
  obtain ⟨w,ew⟩ := e
  have hg := ew.near_gap S.near (by omega)
  have hj := ew.right
  by_contra! h
  have hit : G.HasTri (v j) := by
    rcases show j = n-2 ∨ j = roll n (n-2) by unfold roll; split <;> omega with h|h
    · rw [h]
      exact S.near.turn_left S.lastTurn
    rw [h]
    exact S.near.turn_right S.lastTurn
  have := ew.near_touched S.near (by omega) (by omega) le_rfl (by rw [ew.last]; exact hit)
  omega

/-- A five-circuit from a three-step ear misses every seven-circuit of the run. -/
private theorem close_miss (S : Special G n v s) (H : G.LongStage)
    (E : G.NoEvenBelow 12) (hn : 11 ≤ n) (e : G.HasEar n v i (i+2) 3)
    (f : G.HasEar n v a (a+3) 4) (h₁ : a ≤ i+2) (h₂ : i+2 ≤ a+3) : False := by
  obtain ⟨w,ew⟩ := e
  obtain ⟨z,fz⟩ := f
  have he : 3 + arcGap n i (i+2) = 5 := by rw [close_dist hn (by omega) (by omega)]; omega
  have hf : 4 + arcGap n a (a+3) = 7 := by rw [close_dist hn (by omega) (by omega)]; omega
  have := ew.near_conflict fz S.near H hn E (.inl he) (.inr hf)
    (.right ew.right) (close_line hn fz.right le_rfl h₁ h₂)
  omega

/-- Sharing a two-edge interval with a run member forces the same ear ends. -/
private theorem close_overlap (S : Special G n v s) (H : G.LongStage)
    (E : G.NoEvenBelow 12) (hn : 11 ≤ n) (e : G.HasEar n v i j t)
    (f : G.HasEar n v a (a+3) 4) (h : j ≤ i+3) (hd : t+(j-i) = 7)
    (hb : i ≤ b) (hj : b+2 ≤ j) (ha : a ≤ b) (hh : b+2 ≤ a+3) :
    t = 4 ∧ i = a := by
  obtain ⟨w,ew⟩ := e
  obtain ⟨z,fz⟩ := f
  have he : t + arcGap n i j = 7 := by rw [close_dist hn (by omega) h]; exact hd
  have hf : 4 + arcGap n a (a+3) = 7 := by rw [close_dist hn (by omega) (by omega)]; omega
  rcases ew.near_conflict fz S.near H hn E (.inr he) (.inr hf)
      (close_line hn ew.right h hb (by omega)) (close_line hn fz.right le_rfl ha (by omega))
      with hsame|⟨_,_,hshort⟩
  · omega
  have hgap := hshort (b+2) (close_line hn ew.right h (by omega) hj)
    (close_line hn fz.right le_rfl (by omega) hh)
  rw [close_dist hn (by omega) (by omega)] at hgap
  omega

private theorem bend_end (a : Script) :
    role (a ++ before 0) (script a).length = .i ∧
    role (a ++ before 0) ((script a).length+1) = .y := by
  have hf : script (a ++ before 0) = script a ++ [.i,.y,.b,.v] := by
    rw [script,List.flatMap_append]
    rfl
  unfold role
  rw [hf,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self,
    List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

variable {u : Script} {p : Part}

/-- Every three-step ear ends inside the initial unchanged segment. If the run is
empty, the last original I,Y cannot be the end of any permitted pattern. -/
private theorem close_three (D : S.Text u p j k) (H : G.LongStage)
    (E : G.NoEvenBelow 12) (hn : 11 ≤ n) (hi : i+2 < n)
    (e : G.HasEar n v i (i+2) 3) :
    (role s i).depth + (role s (i+2)).depth ≤ 1 := by
  have shape := D.source.three i hi e
  have htail := close_tail S hn e (by decide) (by decide)
  have hstop := D.stop
  have h₀ : i+2 < j := by
    by_contra! hj
    by_cases hk : k = 0
    · subst k
      have hfirst := D.start
      have h₁ : i+1 = (script u).length := by omega
      have h₂ : i+2 = (script u).length+1 := by omega
      rw [h₁,h₂,(bend_end u).1,(bend_end u).2] at shape
      simp at shape
    let r := min ((i+2-j)/3) (k-1)
    have hr : r < k := by unfold r; omega
    apply close_miss S H E hn e (D.block r hr) <;> unfold r <;> omega
  rw [← D.stable i (by omega),← D.stable (i+2) h₀] at shape
  rcases shape with ⟨hl,_,hr⟩|⟨hl,_,hr⟩|⟨_,_,hr⟩
  · rw [hl,hr]; decide
  · rw [hl,hr]; decide
  exact (S.free _ hi hr).elim

/-- The first S can only point right. A four-step ear at the second S
would overlap the run on the corresponding side by two edges. -/
private theorem close_four (D : S.Text u p j k) (H : G.LongStage)
    (E : G.NoEvenBelow 12) (hn : 11 ≤ n) (hi : i+3 < n)
    (e : G.HasEar n v i (i+3) 4) :
    (role s i = .s → role s (i+3) = .i) ∧ (role s (i+3) = .s → role s i = .i) := by
  have hstop := D.stop
  constructor
  · intro hs
    rcases D.slot i (by omega) hs with h|⟨h,hk⟩
    · rw [h]; exact D.next (by omega)
    have htail := close_tail S hn e (by decide) (by decide)
    have hk' : 1 < k := by omega
    have := close_overlap (b := j+3) S H E hn e (D.block 1 hk') le_rfl
      (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  intro hs
  rcases D.slot _ hi hs with h|⟨h,hk⟩
  · apply (D.maximal i h ?_).elim
    rwa [← h]
  have := close_overlap (b := j) S H E hn e (D.block 0 hk) le_rfl
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

private theorem close_five (D : S.Text u p j k) (H : G.LongStage)
    (E : G.NoEvenBelow 12) (hn : 11 ≤ n) (hi : i+2 < n)
    (e : G.HasEar n v i (i+2) 5) : role s i ≠ .s ∨ role s (i+2) ≠ .s := by
  by_contra! hs
  have h₁ := D.slot i (by omega) hs.1
  have h₂ := D.slot _ hi hs.2
  have hk : 0 < k := by omega
  have := close_overlap (b := j) S H E hn e (D.block 0 hk) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

theorem Text.close (D : S.Text u p j k) (H : G.LongStage)
    (E : G.NoEvenBelow 12) (hn : 11 ≤ n) : S.Close :=
  ⟨fun _ => close_three D H E hn, fun _ => close_four D H E hn,
   fun _ => close_five D H E hn⟩

end Chroma.TriWord.Special
end

/- TriGreedy -/
section
namespace Chroma.TriWord
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i k : ℕ} {v : ℕ → V}
  {s : Script} {p : Part}

private def ReadThree (s : Script) (i : ℕ) : Prop :=
  (role s i = .i ∧ role s (i+1) = .y ∧ role s (i+2) = .y) ∨
  (role s i = .y ∧ role s (i+1) = .y ∧ role s (i+2) = .i) ∨
  (role s i = .y ∧ role s (i+1) = .i ∧ role s (i+2) = .f)

/-- A suffix beginning at k, with letters numbered locally from zero. -/
private structure Tail (G : Frame V) (n : ℕ) (v : ℕ → V) (k : ℕ) (s : Script) : Prop where
  total : k + (script s).length = n
  regular : Regular s
  last : k < n → ∃ a p, s = a ++ [p] ∧ (p = .tip ∨ p = .apex ∨ p = .bend)
  corner : ∀ i, k+i < n → ((role s i).corner ↔ k+i ∈ G.turns n v)
  pent : ∀ i, k+i < n → role s i = .f → G.HasEar n v (k+i-2) (k+i) 3
  three : ∀ i, k+i+2 < n → G.HasEar n v (k+i) (k+i+2) 3 → ReadThree s i

private theorem after_part (p : Part) (s : Script) (i : ℕ) :
    role (p :: s) (p.width+i) = role s i := by
  change (p.letters ++ script s).getD (p.letters.length+i) .i = _
  rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
  rfl

private theorem in_part (p : Part) (s : Script) (i : ℕ) (hi : i < p.width) :
    role (p :: s) i = p.letters.getD i .i :=
  List.getD_append _ _ _ _ hi

private theorem Tail.first (t : Tail G n v k s) (hk : k < n)
    (ht : k ∉ G.turns n v) : role s 0 = .i := by
  cases s with
  | nil => rfl
  | cons p s =>
    cases p <;> first | rfl | exact (ht ((t.corner 0 hk).mp (.inl rfl))).elim

private theorem Tail.cons (t : Tail G n v (k+p.width) s) (ho : p.ordinary)
    (hl : k+p.width = n → p = .tip ∨ p = .apex ∨ p = .bend)
    (hc : ∀ i < p.width, (p.letters.getD i .i).corner ↔ k+i ∈ G.turns n v)
    (hp : ∀ i < p.width, p.letters.getD i .i = .f → G.HasEar n v (k+i-2) (k+i) 3)
    (he : ∀ i < p.width, k+i+2 < n → G.HasEar n v (k+i) (k+i+2) 3 →
      ReadThree (p :: s) i) : Tail G n v k (p :: s) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change k + (p.letters ++ script s).length = n
    rw [List.length_append,← Nat.add_assoc]
    exact t.total
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ho
    exact t.regular _ hu
  · intro _
    by_cases h : k+p.width = n
    · have hsz : (script s).length = 0 := by have := t.total; omega
      cases s with
      | nil => exact ⟨[],p,rfl,hl h⟩
      | cons q s =>
        change (q.letters ++ script s).length = 0 at hsz
        rw [List.length_append] at hsz
        have : 0 < q.letters.length := by cases q <;> decide
        omega
    obtain ⟨a,q,rfl,hq⟩ := t.last (by have := t.total; omega)
    exact ⟨p :: a,q,rfl,hq⟩
  · intro i hi
    by_cases h : i < p.width
    · rw [in_part p s _ h]
      exact hc _ h
    obtain ⟨j,rfl⟩ : ∃ j, i = p.width+j := ⟨i-p.width,by omega⟩
    rw [after_part,← Nat.add_assoc]
    exact t.corner j (by omega)
  · intro i hi
    by_cases h : i < p.width
    · rw [in_part p s _ h]
      exact hp _ h
    obtain ⟨j,rfl⟩ : ∃ j, i = p.width+j := ⟨i-p.width,by omega⟩
    rw [after_part,← Nat.add_assoc]
    exact t.pent j (by omega)
  intro i hi e
  by_cases h : i < p.width
  · exact he i h hi e
  obtain ⟨j,rfl⟩ : ∃ j, i = p.width+j := ⟨i-p.width,by omega⟩
  rw [← Nat.add_assoc] at e
  simp only [ReadThree,Nat.add_assoc,after_part]
  exact t.three j (by omega) e

private theorem Tail.triangle (t : Tail G n v (k+p.width) s) (h : G.LongStage)
    (c : G.Near n v) (hn : 9 ≤ n) (hp : p = .tip ∨ p = .apex ∨ p = .bend)
    (ht : k+(p.width-2) ∈ G.turns n v) : Tail G n v k (p :: s) := by
  have len : 2 ≤ p.width ∧ p.width ≤ 4 := by rcases hp with rfl|rfl|rfl <;> decide
  have hc : ∀ i < p.width, (p.letters.getD i .i).corner ↔ i+2 = p.width := by
    rcases hp with rfl|rfl|rfl <;> unfold Letter.corner <;> decide
  have hf : ∀ i < p.width, p.letters.getD i .i ≠ .f := by
    rcases hp with rfl|rfl|rfl <;> decide
  refine t.cons (by rcases hp with rfl|rfl|rfl <;> unfold Part.ordinary <;> decide)
    (fun _ => hp) ?_ (fun i hi e => (hf _ hi e).elim) ?_
  · intro i hi
    rw [hc _ hi]
    constructor
    · intro e
      rw [show i = p.width-2 by omega]
      exact ht
    intro hi'
    by_contra e
    have hg := c.turn_gap h ht hi' (by omega)
    unfold arcGap Nat.dist at hg
    omega
  intro i hi _ e
  exact (e.pent_not_turn c hn (k := k+(p.width-2)) (by omega) (by omega) ht).elim

private theorem Tail.yy (t : Tail G n v (k+3) s) (c : G.Near n v) (hn : 9 ≤ n)
    (hk : k+3 < n) (ht : ∀ i < 3, k+i ∉ G.turns n v)
    (he : ¬ G.HasEar n v (k+2) (k+4) 3) : Tail G n v k (.yy :: s) := by
  have hc : ∀ i < 3, ¬ (Part.yy.letters.getD i .i).corner := by unfold Letter.corner; decide
  have hf : ∀ i < 3, Part.yy.letters.getD i .i ≠ .f := by decide
  refine Tail.cons (p := .yy) t (by unfold Part.ordinary; decide) (fun e => (hk.ne e).elim)
    (fun i hi => iff_of_false (hc _ hi) (ht _ hi)) (fun i hi e => (hf _ hi e).elim) ?_
  intro i hi _ e
  change i < 3 at hi
  interval_cases i
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl,t.first hk (e.pent_not_turn c hn (by omega) (by omega))⟩)
  exact (he e).elim

private theorem Tail.five (t : Tail G n v (k+5) s) (c : G.Near n v) (hn : 9 ≤ n)
    (hf : G.NoEvenBelow 10) (hk : k+5 < n) (ht : k ∉ G.turns n v)
    (he : G.HasEar n v (k+2) (k+4) 3) : Tail G n v k (.five :: s) := by
  have hc : ∀ i < 5, ¬ (Part.five.letters.getD i .i).corner := by unfold Letter.corner; decide
  have hp : ∀ i < 5, Part.five.letters.getD i .i = .f → i = 4 := by decide
  refine Tail.cons (p := .five) t (by unfold Part.ordinary; decide) (fun e => (hk.ne e).elim)
    ?_ ?_ ?_
  · intro i hi
    change i < 5 at hi
    apply iff_of_false (hc _ hi)
    by_cases h : i = 0
    · subst i
      exact ht
    exact he.pent_not_turn c hn (by omega) (by omega)
  · intro i hi hi'
    rw [hp i hi hi']
    exact he
  intro i hi _ e
  change i < 5 at hi
  have eq := he.pent_unique e c hn hf (by omega) (by omega)
  rw [show i = 2 by omega]
  exact .inr (.inr ⟨rfl,rfl,rfl⟩)

private theorem grow_tail (h : G.LongStage) (c : G.Near n v)
    (hn : 9 ≤ n) (hf : G.NoEvenBelow 10) (ht : n-2 ∈ G.turns n v) (r : ℕ) :
    ∀ k, k+r = n → (k ≤ n-2 ∨ k = n) → ∃ s, Tail G n v k s := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k hr hk
    rcases hk with hk|rfl
    case inr =>
      exact ⟨[],rfl,by simp [Regular],by intros; omega,by intros; omega,by intros; omega,
        by intros; omega⟩
    have next (u : ℕ) (hku : k < u) (hu : u ≤ n-2 ∨ u = n) : ∃ s, Tail G n v u s :=
      ih (n-u) (by omega) u (by omega) hu
    have emit (p : Part) (hp : p = .tip ∨ p = .apex ∨ p = .bend)
        (ht' : k+(p.width-2) ∈ G.turns n v) : ∃ s, Tail G n v k s := by
      have len : 2 ≤ p.width := by rcases hp with rfl|rfl|rfl <;> decide
      have hu : k+p.width ≤ n-2 ∨ k+p.width = n := by
        by_cases e : k+(p.width-2) = n-2
        · omega
        have hg := c.turn_gap h ht' ht e
        have := (Frame.mem_turns.mp ht').1
        unfold arcGap Nat.dist at hg
        omega
      obtain ⟨s,t⟩ := next (k+p.width) (by omega) hu
      exact ⟨p :: s,t.triangle h c hn hp ht'⟩
    by_cases e₀ : k ∈ G.turns n v
    · exact emit .tip (.inl rfl) e₀
    by_cases e₁ : k+1 ∈ G.turns n v
    · exact emit .apex (.inr (.inl rfl)) e₁
    by_cases e₂ : k+2 ∈ G.turns n v
    · exact emit .bend (.inr (.inr rfl)) e₂
    have no : ∀ i < 3, k+i ∉ G.turns n v := by
      intro i hi
      interval_cases i
      · exact e₀
      · exact e₁
      exact e₂
    have hk' : k+3 ≤ n-2 := by
      by_contra! hlt
      apply no (n-2-k) (by omega)
      rw [show k+(n-2-k) = n-2 by omega]
      exact ht
    by_cases e : G.HasEar n v (k+2) (k+4) 3
    · have hu : k+5 ≤ n-2 := by
        by_contra! hlt
        exact e.pent_not_turn c hn (k := n-2) (by omega) (by omega) ht
      obtain ⟨s,t⟩ := next (k+5) (by omega) (.inl hu)
      exact ⟨.five :: s,t.five c hn hf (by omega) e₀ e⟩
    obtain ⟨s,t⟩ := next (k+3) (by omega) (.inl hk')
    exact ⟨.yy :: s,t.yy c hn (by omega) no e⟩

/-- Starting immediately after a marked edge, use at most two ordinary
positions before the next triangle, or restart after a five-circuit. -/
theorem makeLayout (h : G.LongStage) (c : G.Near n v) (hn : 9 ≤ n)
    (hf : G.NoEvenBelow 10) (ht : n-2 ∈ G.turns n v) : ∃ s, Layout G n v s := by
  obtain ⟨s,t⟩ := grow_tail h c hn hf ht n 0 (by omega) (.inl (Nat.zero_le _))
  refine ⟨s,c,hn,by simpa using t.total,t.regular,ht,t.last (by omega),?_,?_,?_⟩
  · simpa only [Nat.zero_add] using t.corner
  · simpa only [Nat.zero_add] using t.pent
  simpa only [Nat.zero_add,ReadThree] using t.three

/-- Rotate a chosen circuit without changing its set of vertices. -/
theorem makeLayoutRot (h : G.LongStage) (c : G.Near n v) (hn : 9 ≤ n)
    (hf : G.NoEvenBelow 10) :
    ∃ w s, Layout G n w s ∧ (range n).image w = (range n).image v := by
  obtain ⟨u,d,hu,eu⟩ := c.turn_zero h
  obtain ⟨a,ha,ea⟩ := d.reindex (show 2 < n by omega) false
  have ht : n-2 ∈ G.turns n (fun i => u (Frame.turnPoint n 2 false i)) := by
    rw [ha]
    exact mem_image.mpr ⟨0,hu,by simp [Frame.turnShift]⟩
  obtain ⟨s,t⟩ := makeLayout h a hn hf ht
  exact ⟨_,s,t,ea.trans eu⟩

end Chroma.TriWord
end

/- TriMiniEar -/
section
namespace Chroma.Frame
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i j k : ℕ} {v w : ℕ → V}

/-- Reversing the numbering about the last triangle sends the short arc
from 2 to 4 to the short arc from 5 to 3. Both arcs cannot give pentagons. -/
private theorem Near.orient_ten (c : G.Near 10 v) (hmin : G.NoEvenBelow 10)
    (ht : 8 ∈ G.turns 10 v) :
    ∃ z, G.Near 10 z ∧ 8 ∈ G.turns 10 z ∧ ¬ G.HasEar 10 z 2 4 3 := by
  by_cases he : G.HasEar 10 v 2 4 3
  · let z (i : ℕ) := v (turnPoint 10 6 true i)
    obtain ⟨hz,hs,hm⟩ := c.reindex (r := 6) (by decide) true
    refine ⟨z,hz,?_,?_⟩
    · unfold z
      rw [hs]
      exact mem_image.mpr ⟨8,ht,rfl⟩
    rintro ⟨w,e⟩
    have f : G.Ear 10 v 5 3 3 w := by
      refine ⟨by decide,by decide,by decide,e.pos,e.first,e.last,e.inj,e.edge,?_,by omega⟩
      intro k hk hl i hi eq
      have hv : v i ∈ (range 10).image v := mem_image_of_mem v (mem_range.mpr hi)
      rw [← hm] at hv
      obtain ⟨a,ha,ea⟩ := mem_image.mp hv
      exact e.outside k hk hl a (mem_range.mp ha) (eq.trans ea.symm)
    have h : 2 = 3 := HasEar.pent_unique (i := 2) (j := 3) he ⟨_,f.swap⟩ c
      (by decide) hmin (by decide) (by decide)
    omega
  exact ⟨v,c,ht,he⟩

theorem Near.mini_direction (c : G.Near n v) (H : G.LongStage) (hmin : G.NoEvenBelow 10)
    (hn : 9 ≤ n) :
    ∃ z, G.Near n z ∧ n-2 ∈ G.turns n z ∧ (n = 10 → ¬ G.HasEar n z 2 4 3) := by
  obtain ⟨w,hw,hz,_⟩ := c.turn_zero H
  have hr : 2 < n := by omega
  have ht : n-2 ∈ G.turns n (fun i => w (turnAt n 2 i)) := by
    rw [hw.rotate_turns hr]
    refine mem_image.mpr ⟨0,hz,?_⟩
    simp [turnShift]
  by_cases he : n = 10
  · subst n
    obtain ⟨z,hz,hz',he⟩ := (hw.rotate hr).orient_ten hmin ht
    exact ⟨z,hz,hz',fun _ => he⟩
  exact ⟨_,hw.rotate hr,ht,fun h => (he h).elim⟩

/-- A seven-cycle obtained from a four-step ear cannot contain the three
consecutive main vertices of a five-cycle. -/
theorem Near.mini_overlap (c : G.Near n v) (hmin : G.NoEvenBelow 10)
    (e : G.HasEar n v i (i+3) 4) (f : G.HasEar n v (i+1) (i+3) 3) : False := by
  obtain ⟨w,e⟩ := e
  obtain ⟨z,f⟩ := f
  have hi := e.right
  have he := e.trace c.toCircuit (WheelArc.line (show i < i+3 by omega) hi).rev (by omega)
  have hf := f.trace c.toCircuit (WheelArc.line (show i+1 < i+3 by omega) hi).rev (by omega)
  rw [show i+3-i = 3 by omega] at he
  rw [show i+3-(i+1) = 2 by omega] at hf
  obtain ⟨x,hx,_,px⟩ := he
  obtain ⟨y,hy,_,py⟩ := hf
  change G.Circuit 7 x at hx
  change G.Circuit 5 y at hy
  let u (k : ℕ) := v (i+1+k)
  have hu : Set.InjOn u (↑(range 3) : Set ℕ) := by
    intro k hk l hl eq
    have hk' := mem_range.mp hk
    have hl' := mem_range.mp hl
    have := c.inj (mem_range.mpr (show i+1+k < n by omega))
      (mem_range.mpr (show i+1+l < n by omega)) eq
    omega
  have hm : (range 3).image u ⊆ (range 7).image x ∩ (range 5).image y := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have hk' := mem_range.mp hk
    simp only [mem_inter,mem_image,mem_range]
    exact ⟨(px (i+1+k) (by omega)).mpr (by omega),(py (i+1+k) (by omega)).mpr (by omega)⟩
  have hs := card_le_card hm
  rw [card_image_of_injOn hu,card_range] at hs
  have hne : (range 7).image x ≠ (range 5).image y := by
    intro eq
    have heq := congrArg card eq
    rw [card_image_of_injOn hx.inj,card_image_of_injOn hy.inj,card_range,card_range] at heq
    omega
  have := hx.odd_inter hy hmin (by decide) (by decide) (by omega) hne
  omega

omit [DecidableEq V] in
/-- Replace the first vertex of a five-step ear by another point of the
main cycle adjacent to its first interior vertex. -/
theorem Ear.mini_shift (e : G.Ear n v i j 5 w) (c : G.Circuit n v) (hk : k < n) (hne : k ≠ j)
    (he : w 1 ∈ G.nb (v k)) : G.HasEar n v k j 5 := by
  let z (a : ℕ) := if a = 0 then v k else w a
  have h (a : ℕ) (ha : 0 < a) (ha' : a ≤ 5) : w a ≠ v k := by
    rcases ha'.eq_or_lt with rfl|ha'
    · rw [e.last]
      exact fun eq => hne (c.inj (mem_range.mpr hk) (mem_range.mpr e.right) eq.symm)
    exact e.outside a ha ha' k hk
  refine ⟨z,hk,e.right,hne,e.pos,rfl,e.last,?_,?_,?_,by omega⟩
  · intro a ha b hb eq
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    unfold z at eq
    split_ifs at eq
    · omega
    · exact (h _ (by omega) (by omega) eq.symm).elim
    · exact (h _ (by omega) (by omega) eq).elim
    exact e.inj ha hb eq
  · intro a ha
    by_cases h : a = 0
    · subst a; exact he
    simpa only [z,Nat.succ_ne_zero,h,↓reduceIte] using e.edge a ha
  intro a ha ha'
  rw [show z a = w a by simp [z,ha.ne']]
  exact e.outside a ha ha'

/-- A four-step ear over a three-edge arc stops strictly before the final
two vertices of the circle, both of which lie in a triangle. -/
theorem Near.mini_four (c : G.Near n v) (hn : 9 ≤ n) (ht : n-2 ∈ G.turns n v)
    (e : G.HasEar n v i (i+3) 4) : i+6 ≤ n := by
  obtain ⟨w,e⟩ := e
  have hi := e.right
  have hgap : arcGap n i (i+3) = 3 := by unfold arcGap Nat.dist; omega
  have ht' : ¬ G.HasTri (v (i+3)) := by
    intro h
    have := e.near_touched c (by omega) (by omega) le_rfl (e.last.symm ▸ h)
    omega
  have hl : i+3 ≠ n-2 := fun eq => ht' (eq.symm ▸ c.turn_left ht)
  have hr : i+3 ≠ roll n (n-2) := fun eq => ht' (eq.symm ▸ c.turn_right ht)
  unfold roll at hr
  split at hr <;> omega

private theorem Ear.five_distance (e : G.Ear n v i j 5 w) (c : G.Near n v)
    (hn : 9 ≤ n) (ht : G.HasTri (v i)) : n ≤ 5 + arcGap n i j := by
  by_contra! h
  have := e.near_touched c (by omega) h (Nat.zero_le _) (e.first.symm ▸ ht)
  omega

/-- Rerouting the first edge across the triangle forces both its endpoints
far from j. This leaves only the forward distance four on a nine-cycle. -/
theorem Ear.mini_forward (e : G.Ear n v i j 5 w) (c : G.Near n v)
    (hn : 9 ≤ n) (hi : 0 < i) (ht : i-1 ∈ G.turns n v)
    (he : w 1 ∈ G.nb (v (i-1))) : n = 9 ∧ (j = i+4 ∨ i = j+5) := by
  have il := e.left
  have jr := e.right
  have hx := c.turn_right ht
  rw [show roll n (i-1) = i by unfold roll; split <;> omega] at hx
  have hd := e.five_distance c hn hx
  have hne : i-1 ≠ j := by unfold arcGap Nat.dist at hd; omega
  obtain ⟨z,f⟩ := e.mini_shift c.toCircuit (by omega) hne he
  have hf := f.five_distance c hn (c.turn_left ht)
  unfold arcGap Nat.dist at hd hf
  omega

end Chroma.Frame
end

/- TriGapBase -/
section
namespace Chroma.TriWord
variable {V : Type} [DecidableEq V] {G : Frame V} {v w : ℕ → V}
  {s : Script} {n i j t : ℕ}

omit [DecidableEq V] in
theorem open_of_ordered (h : ∀ {i j t w}, G.Ear n v i j t w → i < j → OpenAt s i j t) :
    ∀ {i j t}, G.HasEar n v i j t → OpenAt s i j t := by
  rintro i j t ⟨w,e⟩
  rcases lt_or_gt_of_ne e.ne with hi|hi
  · exact h e hi
  exact (h e.swap hi).swap

theorem Layout.open_three (L : Layout G n v s) (hi : i+2 < n)
    (e : G.HasEar n v i (i+2) 3) : OpenAt s i (i+2) 3 := by
  rcases L.three i hi e with ⟨a,_,b⟩|⟨a,_,b⟩|⟨_,_,b⟩
  · exact .inl (by rw [a,b]; decide)
  · exact .inl (by rw [a,b]; decide)
  exact .inr (.inl (.inr ⟨rfl,rfl,b⟩))

private theorem Layout.low (L : Layout G n v s) (h : ClearEnd s i)
    (hf : role s i ≠ .f) : (role s i).depth ≤ 1 := by
  by_contra! hd
  exact (L.regular.deep hd).elim hf h.1

/-- For short main circles only the distance-three four-step ears at F,
and the five-step ears between two deep positions, need extra checks. -/
theorem Layout.plan_of_extra (L : Layout G n v s) (hmin : G.NoEvenBelow 10) (u : Unlocked s)
    (four : ∀ i, i+3 < n → G.HasEar n v i (i+3) 4 → role s i ≠ .f ∧ role s (i+3) ≠ .f)
    (five : ∀ i < n, ∀ j < n, G.HasEar n v i j 5 →
      (role s i).depth < 2 ∨ (role s j).depth < 2) : Plan G n v s := by
  refine ⟨L.near,L.size,L.total,u,L.corner,L.pent,open_of_ordered ?_,L.plain,L.outer⟩
  intro i j t w e hij
  have hn := L.size
  have hi := e.left
  have hj := e.right
  have bi := L.regular.bound i
  have bj := L.regular.bound j
  by_cases ht : t ≤ 4
  · have hg := e.near_gap L.near (by omega)
    rcases clear_ear L.near hn L.total L.corner L.outer L.lastTurn e hij (by omega) with
      h|⟨he,hp,_,ci,cj⟩
    · exact h
    have ho : (t + arcGap n i j) % 2 ≠ 0 :=
      fun h => hmin _ (by omega) h (e.circuits L.near.toCircuit).1
    have cases : (t = 3 ∧ j = i+2) ∨ (t = 4 ∧ j = i+1) ∨ (t = 4 ∧ j = i+3) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact L.open_three hj ⟨w,e⟩
    · have := role_adjacent ci.2 cj.2
      exact .inl (by omega)
    obtain ⟨ha,hb⟩ := four _ hj ⟨w,e⟩
    have := L.low ci ha
    have := L.low cj hb
    exact .inl (by omega)
  by_cases h : t = 5
  · subst t
    have := five _ hi _ hj ⟨w,e⟩
    exact .inl (by omega)
  exact .inl (by omega)

end Chroma.TriWord
end

/- TriGapSpecial -/
section
namespace Chroma.TriWord.Special
variable {V : Type} [DecidableEq V] {G : Frame V} {v w : ℕ → V}
  {s : Script} {n i j t : ℕ}

private theorem deep_outer (x : Letter) : x.depth ≤ 3 ∧ (3 ≤ x.depth → x = .r) := by
  cases x <;> decide

/-- Even for the outer triangle, the only possible conflict beyond
five steps has length six and endpoints two apart. This would be an eight-cycle. -/
private theorem long_open (S : Special G n v s) (E : G.NoEvenBelow 12) (hn : 11 ≤ n)
    (e : G.Ear n v i j t w) (hij : i < j) (ht : 6 ≤ t) : OpenAt s i j t := by
  left
  by_contra! h
  obtain ⟨hi,ri⟩ := deep_outer (role s i)
  obtain ⟨hj,rj⟩ := deep_outer (role s j)
  have hl : t = 6 := by
    by_contra hn'
    exact e.ne (S.unique _ e.left _ e.right (ri (by omega)) (rj (by omega)))
  have he := S.two _ e.left _ e.right e.ne (by omega) (by omega)
  have hg : arcGap n i j = 2 := by unfold arcGap Nat.dist; omega
  exact E _ (by omega) (by omega) (e.circuits S.near.toCircuit).1

private theorem four_open (S : Special G n v s) (C : S.Close)
    (hj : i+3 < n) (e : G.HasEar n v i (i+3) 4)
    (ci : ClearEnd s i) (cj : ClearEnd s (i+3)) : OpenAt s i (i+3) 4 := by
  obtain ⟨ha,hb⟩ := C.four _ hj e
  have bi := ci.bound
  have bj := cj.bound
  left
  by_cases hi : 2 ≤ (role s i).depth
  · rw [ha ((ci.high hi).resolve_left (S.free _ (by omega)))]
    change (role s i).depth + 0 + 2 ≤ 4
    omega
  by_cases hj' : 2 ≤ (role s (i+3)).depth
  · rw [hb ((cj.high hj').resolve_left (S.free _ hj))]
    change 0 + (role s (i+3)).depth + 2 ≤ 4
    omega
  omega

private theorem five_open (S : Special G n v s) (C : S.Close)
    (e : G.Ear n v i j 5 w) (hij : i < j) (ci : ClearEnd s i) (cj : ClearEnd s j) :
    OpenAt s i j 5 := by
  left
  have bi := ci.bound
  have bj := cj.bound
  by_contra! h
  have hi : 2 ≤ (role s i).depth := by omega
  have hj : 2 ≤ (role s j).depth := by omega
  have he := S.two _ e.left _ e.right e.ne hi hj
  have hs : j = i+2 := by omega
  subst j
  exact (C.five _ e.right ⟨w,e⟩).elim
    (fun h => h ((ci.high hi).resolve_left (S.free _ e.left)))
    (fun h => h ((cj.high hj).resolve_left (S.free _ e.right)))

theorem plan (S : Special G n v s) (_H : G.LongStage) (E : G.NoEvenBelow 12)
    (hn : 11 ≤ n) (C : S.Close) : Plan G n v s := by
  refine ⟨S.near,S.size,S.total,S.active,S.corner,S.pent,open_of_ordered ?_,S.plain,S.outer⟩
  intro i j t w e hij
  by_cases ht : 6 ≤ t
  · exact S.long_open E hn e hij ht
  have hg := e.near_gap S.near (by omega)
  rcases clear_ear S.near S.size S.total S.corner S.outer S.lastTurn e hij (by omega) with
    h|⟨he,hp,_,ci,cj⟩
  · exact h
  have ho : (t + arcGap n i j) % 2 ≠ 0 :=
    fun h => E _ (by omega) h (e.circuits S.near.toCircuit).1
  have hj := e.right
  have cases : (t = 3 ∧ j = i+2) ∨ (t = 4 ∧ j = i+1) ∨ (t = 4 ∧ j = i+3) ∨ t = 5 := by
    omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|rfl
  · have := C.three _ hj ⟨w,e⟩
    exact .inl (by omega)
  · have := role_adjacent ci.2 cj.2
    exact .inl (by omega)
  · exact S.four_open C hj ⟨w,e⟩ ci cj
  exact S.five_open C e hij ci cj

end Chroma.TriWord.Special
end

/- TriGap -/
section
namespace Chroma.TriWord
variable {V : Type} [DecidableEq V] {G : Frame V} {v w : ℕ → V}
  {s : Script} {n i j : ℕ}

/-- An F is already on a five-circuit and so cannot lie on the
seven-circuit formed by an ear of length four and a gap of three. -/
private theorem Layout.no_four_at_f (L : Layout G n v s) (H : G.LongStage)
    (hmin : G.NoEvenBelow 12) (hn : 11 ≤ n) (i : ℕ) (hi : i+3 < n)
    (e : G.HasEar n v i (i+3) 4) : role s i ≠ .f ∧ role s (i+3) ≠ .f := by
  obtain ⟨w,e⟩ := e
  have hg : arcGap n i (i+3) = 3 := by unfold arcGap Nat.dist; omega
  have aux (k : ℕ) (hk : k < n) (hr : OnGap n i (i+3) k) : role s k ≠ .f := by
    intro hf
    have hp := (role_five hf).1
    obtain ⟨z,f⟩ := L.pent _ hk hf
    have hd : arcGap n (k-2) k = 2 := by unfold arcGap Nat.dist; omega
    rcases e.near_conflict f L.near H hn hmin (by omega) (by omega) hr (.right hk)
      with ⟨h,_⟩|⟨_,h,_⟩ <;> omega
  exact ⟨aux _ e.left (.left e.left),aux _ hi (.right hi)⟩

/-- If both ends were deep, the right end would be F. The four letters
preceding this F all lie in its five-place block and have depth at most one. -/
private theorem Layout.no_five_deep (L : Layout G n v s) (hmin : G.NoEvenBelow 12)
    (hn : 11 ≤ n) (e : G.Ear n v i j 5 w) (hij : i < j)
    (hi : 2 ≤ (role s i).depth) (hj : 2 ≤ (role s j).depth) : False := by
  have hg := e.near_gap L.near (by omega)
  rcases clear_ear L.near L.size L.total L.corner L.outer L.lastTurn e hij (by omega) with
    h|⟨he,_,_,_,cj⟩
  · simp [OpenAt,Join] at h
    omega
  have ho : (5 + arcGap n i j) % 2 ≠ 0 :=
    fun h => hmin _ (by omega) h (e.circuits L.near.toCircuit).1
  have hf := (L.regular.deep hj).resolve_right cj.1
  have := (role_five hf).2 i (by omega) hij
  omega

/-- All contacts of an unlocked ordinary layout are prescribed. -/
theorem Layout.plan (L : Layout G n v s) (H : G.LongStage) (hmin : G.NoEvenBelow 12)
    (hn : 11 ≤ n) (u : Unlocked s) : Plan G n v s := by
  refine L.plan_of_extra (fun m hm => hmin m (by omega)) u (L.no_four_at_f H hmin hn) ?_
  rintro i _ j _ ⟨w,e⟩
  by_contra! hd
  rcases lt_or_gt_of_ne e.ne with h|h
  · exact L.no_five_deep hmin hn e h hd.1 hd.2
  exact L.no_five_deep hmin hn e.swap h hd.2 hd.1

end Chroma.TriWord
end

/- TriMiniGap -/
section
namespace Chroma.TriWord
open Finset OS
variable {V : Type} [DecidableEq V] {G : Frame V} {n i j : ℕ} {v w : ℕ → V} {s : Script}

private theorem locked_width (hs : Regular s) (h : ∀ p ∈ s, ¬ p.release) :
    ∃ a b : ℕ, (script s).length = 3*a + 4*b := by
  induction s with
  | nil => exact ⟨0,0,rfl⟩
  | cons p s ih =>
    obtain ⟨a,b,hw⟩ := ih (fun q hq => hs _ (List.mem_cons_of_mem p hq))
      (fun q hq => h _ (List.mem_cons_of_mem p hq))
    have hp : p = .yy ∨ p = .bend := by
      have ho := hs p List.mem_cons_self
      have hr := h p List.mem_cons_self
      cases p <;> simp [Part.ordinary,Part.release] at ho hr ⊢
    change ∃ a b : ℕ, (p.letters ++ script s).length = 3*a+4*b
    rw [List.length_append,hw]
    rcases hp with rfl|rfl
    · exact ⟨a+1,b,by change 3+_ = _; omega⟩
    exact ⟨a,b+1,by change 4+_ = _; omega⟩

/-- At nine positions, a locked script would end in a four-place bend,
leaving five positions to fill with parts of width three or four. -/
theorem Layout.mini_unlocked (L : Layout G n v s) (hu : n ≤ 10) : Unlocked s := by
  have hn := L.size
  by_cases he : n = 10
  · exact .inl (by rw [L.total,he])
  right
  by_contra! h
  obtain ⟨a,p,rfl,hp⟩ := L.last
  have ha : Regular a := fun q hq => L.regular _ (List.mem_append_left _ hq)
  obtain ⟨u,b,hw⟩ := locked_width ha (fun q hq => h _ (List.mem_append_left _ hq))
  have hf := h p (by simp)
  rcases hp with rfl|rfl|rfl
  · exact hf (.inr (.inl rfl))
  · exact hf (.inr (.inr rfl))
  have hl := L.total
  rw [script,List.flatMap_append,List.length_append] at hl
  change (script a).length + 4 = n at hl
  omega

theorem Layout.mini_four (L : Layout G n v s) (hmin : G.NoEvenBelow 10)
    (hu : n ≤ 10) (hd : n = 10 → ¬ G.HasEar n v 2 4 3) (i : ℕ) (hi : i+3 < n)
    (e : G.HasEar n v i (i+3) 4) : role s i ≠ .f ∧ role s (i+3) ≠ .f := by
  constructor
  · intro h
    have hl := (role_five h).1
    have hr := L.near.mini_four L.size L.lastTurn e
    have he := L.pent i (by omega) h
    rw [show i = 4 by omega] at he
    exact hd (by omega) he
  intro h
  have he := L.pent _ hi h
  rw [show i+3-2 = i+1 by omega] at he
  exact L.near.mini_overlap hmin e he

private theorem Layout.mini_tip (L : Layout G n v s) (H : G.LongStage)
    (e : G.Ear n v i j 5 w) (h : role s i = .t) :
    n = 9 ∧ (j = i+4 ∨ i = j+5) := by
  obtain ⟨hp,hc⟩ := role_tip h
  have hi := e.left
  have ht := (L.corner (i-1) (by omega)).mp hc
  obtain ⟨x,⟨hx,hy,ho⟩,_⟩ := L.near.turn_third H ht
  rw [show roll n (i-1) = i by unfold roll; split <;> omega] at hy
  have eq : w 1 = x := (Rim.first e (by decide)).eq_on_circuit ⟨hy,ho⟩ L.near.toCircuit hi
  exact e.mini_forward L.near L.size hp ht (eq.symm ▸ hx)

private theorem Layout.mini_tip_end (L : Layout G n v s) (H : G.LongStage)
    (e : G.Ear n v i j 5 w) (h : role s i = .t) : (role s j).depth < 2 := by
  obtain ⟨hn,hd⟩ := L.mini_tip H e h
  by_contra! hj
  rcases L.regular.deep hj with hf|ht
  · obtain ⟨hl,hb⟩ := role_five hf
    have hi := e.left
    have he := hb i (by omega) (by omega)
    rw [h] at he
    exact (show ¬ Letter.t.depth ≤ 1 by decide) he
  have := L.mini_tip H e.swap ht
  omega

private theorem Layout.mini_f_pos (L : Layout G n v s) (hi : i < n)
    (h : role s i = .f) : 4 ≤ i ∧ i+3 ≤ n := by
  have hl := (role_five h).1
  refine ⟨hl,?_⟩
  by_contra! hr
  have e : G.HasEar n v (i-2) (i-2+2) 3 := by
    rw [show i-2+2 = i by omega]
    exact L.pent _ hi h
  exact e.pent_not_turn L.near L.size (k := n-2) (by omega) (by omega) L.lastTurn

theorem Layout.mini_five (L : Layout G n v s) (H : G.LongStage) (hu : n ≤ 10)
    (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (e : G.HasEar n v i j 5) :
    (role s i).depth < 2 ∨ (role s j).depth < 2 := by
  obtain ⟨w,e⟩ := e
  by_contra! hd
  rcases L.regular.deep hd.1 with fi|ti
  case inr => exact (Nat.not_lt_of_ge hd.2) (L.mini_tip_end H e ti)
  rcases L.regular.deep hd.2 with fj|tj
  case inr => exact (Nat.not_lt_of_ge hd.1) (L.mini_tip_end H e.swap tj)
  have hl := L.mini_f_pos hi fi
  have hr := L.mini_f_pos hj fj
  rcases lt_or_gt_of_ne e.ne with he|he
  · have := (role_five fj).2 i (by omega) he
    omega
  have := (role_five fi).2 j (by omega) he
  omega

end Chroma.TriWord
end

/- TriAlter -/
section
namespace Chroma.TriWord
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V} {s : Script}

/-- The alternative layout satisfies the full contact conditions. -/
theorem Layout.specialize (N : Layout G n v s) (H : G.LongStage) (E : G.NoEvenBelow 12)
    (hn : 11 ≤ n) (hl : ¬ Unlocked s) :
    ∃ r, Plan G n v r ∧ ∃ a p j k, s = a ++ Special.before k ∧
      r = a ++ Special.after p k ∧ (p = .plain ∨ p = .outer) ∧ j = (script a).length+1 ∧
      n = j + 3*k + 3 ∧ (∀ q ∈ a, q = .yy ∨ q = .bend) := by
  obtain ⟨a,p,k,he,S,D⟩ := N.edit hl
  exact ⟨_,S.plan H E hn (D.close H E hn),a,p,_,k,he,rfl,D.letter,D.start,D.stop,D.front⟩

end Chroma.TriWord
end

/- TriChosen -/
section
namespace Chroma.TriWord
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V} {s : Script}

/-- If the initial cut on an eleven-circuit would leave only four places
at the end, put that interval first. The selected circuit is unchanged. -/
theorem makeLayoutChosen (h : G.LongStage) (c : G.Near n v) (hn : 9 ≤ n)
    (hf : G.NoEvenBelow 10) :
    ∃ w s, Layout G n w s ∧ Special.Chosen G n w ∧ (range n).image w = (range n).image v := by
  obtain ⟨w,s,L,he⟩ := makeLayoutRot h c hn hf
  by_cases hc : Special.Chosen G n w
  · exact ⟨w,s,L,hc,he⟩
  unfold Special.Chosen at hc
  push Not at hc
  obtain ⟨rfl,h₅,_⟩ := hc
  obtain ⟨D,ht,hw⟩ := L.near.reindex (show 7 < 11 by decide) false
  have h₉ : 9 ∈ G.turns 11 (fun i => w (Frame.turnPoint 11 7 false i)) := by
    rw [ht]
    exact mem_image.mpr ⟨5,h₅,rfl⟩
  obtain ⟨u,T⟩ := makeLayout h D hn hf h₉
  refine ⟨_,u,T,?_,hw.trans he⟩
  intro _ _
  rw [ht]
  exact mem_image.mpr ⟨9,L.lastTurn,rfl⟩

theorem Layout.specialize_chosen (N : Layout G n v s) (H : G.LongStage)
    (E : G.NoEvenBelow 12) (hn : 11 ≤ n) (hl : ¬ Unlocked s)
    (hc : Special.Chosen G n v) : ∃ r, Plan G n v r ∧ Special.Shape n r := by
  obtain ⟨a,p,k,_,S,D⟩ := N.edit hl
  exact ⟨_,S.plan H E hn (D.close H E hn),D.shape hc hn⟩

/-- A longest-stage triangle layout is ordinary or one of the two
changes governed by the maximal run. -/
theorem makeLongPlan (h : G.LongStage) (c : G.Near n v) (hn : 11 ≤ n)
    (hf : G.NoEvenBelow 12) :
    ∃ w s, Plan G n w s ∧ (Layout G n w s ∨ Special.Shape n s) ∧
      (range n).image w = (range n).image v := by
  obtain ⟨w,s,N,hc,hv⟩ := makeLayoutChosen h c (by omega) (fun m hm => hf m (by omega))
  by_cases hl : Unlocked s
  · exact ⟨w,s,N.plan h hf hn hl,.inl N,hv⟩
  obtain ⟨r,P,T⟩ := N.specialize_chosen h hf hn hl hc
  exact ⟨w,r,P,.inr T,hv⟩

end Chroma.TriWord
end

/- TriMini -/
section
namespace Chroma.TriWord
variable {V : Type} [DecidableEq V] {G : Frame V} {n : ℕ} {v : ℕ → V}

/-- The short main circles have a regular plan after choosing the direction
and cutting just after a triangle. Only even cycles below ten are excluded. -/
theorem smallPlan (H : G.LongStage) (hmin : G.NoEvenBelow 10)
    (N : G.Near n v) (hn : 9 ≤ n) (hu : n ≤ 10) :
    ∃ w s, Plan G n w s ∧ Regular s ∧ n-2 ∈ G.turns n w := by
  obtain ⟨w,c,ht,hd⟩ := N.mini_direction H hmin hn
  obtain ⟨s,L⟩ := makeLayout H c hn hmin ht
  exact ⟨w,s,L.plan_of_extra hmin (L.mini_unlocked hu)
    (L.mini_four hmin hu hd) (L.mini_five H hu),L.regular,ht⟩

end Chroma.TriWord
end
