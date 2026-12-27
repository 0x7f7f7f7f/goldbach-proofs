import Mathlib

/-
Counterexample to five-representative voting with linear compression.

Source of the recursive construction and trace-counting strategy:
Steve Hanneke and Amirreza Shaeiri, Proper Sample Compression Requires
Exponential Size, December 2026, https://hexagonmath.org/2612.09236v1 .
The arguments here are finite and self-contained. In particular we count
outcomes using injections, and bound line signatures using monotone chains.

The key for the voting version is to use unions of TWO co-occurring tests
as points. If every positively weighted prediction is a wrong row, every
two predictions are simultaneously wrong on some point of the sample.
This is incompatible with five weights and pointwise error at most 1/4.
The trace estimate is deliberately maintained for larger unions too.

Guide: private_next proves the guessing bound, advance_bound the trace
recursion, build combines the two. The passage to pairs starts at pairView.
The lemmas five_smaller and impossible give the incompatible bounds on
the number of recoverable targets. No outside theorem is assumed.
-/

-- A finite experiment. Each row other than the target fails just one slot.
-- The view of a slot is the set of rows that fail it.
noncomputable section
open Classical Finset
namespace Vote

structure Game (H I O : Type) where
  target : O → H
  test : O → H → Option I
  spec : ∀ o h, test o h = none ↔ h = target o
  good : Finset O

variable {H I O : Type}

def Game.view (g : Game H I O) (o : O) (i : I) : Set H :=
  {h | g.test o h = some i}

def hit (r : Option I) (t : Finset I) : Prop := ∃ i ∈ t, r = some i

def Game.col (g : Game H I O) (k : ℕ) (f : H → Prop) : Prop :=
  ∃ (o : O) (t : Finset I) (b : Prop), t.card ≤ k ∧
    ∀ h, f h ↔ (hit (g.test o h) t ↔ b)

def Game.privateAt (g : Game H I O) [Fintype O] (q j : ℕ) : Prop :=
  ∀ (T : Finset I), T.card < j →
    ∀ A ⊆ g.good, (∀ o ∈ A, ∀ o' ∈ A,
      (∀ i ∈ T, g.view o i = g.view o' i) → g.target o = g.target o') →
      q * A.card ≤ Fintype.card O

def pat {Y : Type} [Fintype Y] (f : Y → H → Prop) (h : H) : Finset Y :=
  univ.filter fun y => f y h

def Game.bound (g : Game H I O) [Fintype H] (k m b : ℕ) : Prop :=
  ∀ f : Fin m → H → Prop, (∀ i, g.col k (f i)) →
    (univ.image (pat f)).card ≤ b

theorem pat_mem {Y : Type} [Fintype Y] {f : Y → H → Prop} {h : H} {y : Y} :
    y ∈ pat f h ↔ f y h := by simp [pat]

theorem hit_map {J : Type} (a : Option I) (t : Finset J) (f : I → J) [Fintype I] :
    hit (a.map f) t ↔ hit a (univ.filter fun i => f i ∈ t) := by
  cases a <;> simp [hit, eq_comm]

end Vote
end

-- Encode colors by marked points on lines made of two strings.
noncomputable section
open Classical Finset
namespace Vote

-- A mark at r reveals the suffix of the first string and the initial segment of the second.
abbrev Track (B : Type) := (B → B) × (B → B)
abbrev Cut (B : Type) := B × Track B
abbrev Tag (I B : Type) := I × Cut B
abbrev Slot (I : Type) := Option (I × Fin 4)

variable {B : Type} [LinearOrder B] [AddCommGroup B]

def cut (p : Track B) (r : B) : Cut B :=
  (r, (fun j => if r ≤ j then p.1 j else 0),
      (fun j => if j ≤ r then p.2 j else 0))

def shade (e : Cut B) : B := e.2.1 e.1 + e.2.2 e.1

theorem shade_cut (p : Track B) (r : B) : shade (cut p r) = p.1 r + p.2 r := by
  simp [shade, cut]

theorem cut_at (p : Track B) (r : B) : (cut p r).1 = r := rfl

def seen (b : B) (p : Track B) : Prop := ∃ r, p.1 r + p.2 r = b

def mark (b : B) (p : Track B) : B :=
  if h : seen b p then Classical.choose h else 0

omit [LinearOrder B] in
theorem marked {b : B} {p : Track B} (hs : seen b p) :
    p.1 (mark b p) + p.2 (mark b p) = b := by
  rw [mark, dite_eq_left hs]
  exact Classical.choose_spec hs

def force (p : Track B) (r b : B) : Track B :=
  (p.1, Function.update p.2 r (b - p.1 r))

theorem forced (p : Track B) (r b : B) : (force p r b).1 r + (force p r b).2 r = b := by
  simp [force]

def drawn (b : B) (p : Track B) : Track B :=
  if seen b p then p else force p (mark b p) b

theorem drawn_good {b : B} {p : Track B} (hs : seen b p) :
    drawn b p = p := ite_eq_left hs

theorem drawn_color (b : B) (p : Track B) :
    shade (cut (drawn b p) (mark b p)) = b := by
  rw [shade_cut, drawn]
  split
  · exact marked ‹_›
  · exact forced ..

def kind (p : Track B) (r : B) (e : Cut B) : Fin 4 :=
  if cut p e.1 = e then
    if e.1 = r then 0 else if e.1 < r then 1 else 2
  else 3

theorem kind_zero {p : Track B} {r : B} {e : Cut B} :
    kind p r e = 0 ↔ e = cut p r := by
  constructor
  · unfold kind
    split_ifs with h g l <;> intro hf <;> try contradiction
    rw [← g]
    exact h.symm
  · rintro rfl
    simp [kind, cut_at]

theorem kind_one {p : Track B} {r : B} {e : Cut B} :
    kind p r e = 1 ↔ e.1 < r ∧ cut p e.1 = e := by
  by_cases h : cut p e.1 = e
  · by_cases q : e.1 = r
    · simp [kind, q, show cut p r = e by rw [← q]; exact h]
    · simp [kind, h, q]
  · simp [kind, h]

theorem kind_two {p : Track B} {r : B} {e : Cut B} :
    kind p r e = 2 ↔ r < e.1 ∧ cut p e.1 = e := by
  unfold kind
  split_ifs with h g l
  · simp [g]
  · simp [not_lt.mpr l.le]
  · simp [h, lt_of_le_of_ne (not_lt.mp l) (Ne.symm g)]
  · simp [h]

theorem kind_three {p : Track B} {r : B} {e : Cut B} :
    kind p r e = 3 ↔ cut p e.1 ≠ e := by
  unfold kind
  split_ifs with h <;> simp [h]

end Vote
end

noncomputable section
open Classical Finset
namespace Vote

variable {B : Type} [LinearOrder B] [AddCommGroup B]

theorem missing_force {b r : B} {p : Track B} (hp : ¬seen b p) (i : B) :
    (force p r b).1 i + (force p r b).2 i = b ↔ i = r := by
  constructor
  · intro h
    by_contra hh
    exact hp ⟨i, by simpa only [force, Function.update_of_ne hh] using h⟩
  · rintro rfl
    exact forced ..

def replaceAt (p : Track B) (r y : B) : Track B :=
  (p.1, Function.update p.2 r y)

theorem undo_force (b : B) (p : Track B) (r : B) :
    replaceAt (force p r b) r (p.2 r) = p := by
  simp [force, replaceAt, Function.update_idem]

variable [Fintype B]

-- Marking a missing symbol embeds the missing tracks times an index in
-- the successful tracks times a letter. Both factors have the same size.
theorem many_seen (b : B) :
    Fintype.card (Track B) ≤ 2 * (univ.filter (seen b)).card := by
  let M := (univ : Finset (Track B)).filter (fun p => ¬ seen b p)
  let Y := (univ : Finset (Track B)).filter (seen b)
  let f : Track B × B → Track B × B := fun t => (force t.1 t.2 b, t.1.2 t.2)
  have hi : (M ×ˢ (univ : Finset B)).card ≤ (Y ×ˢ (univ : Finset B)).card := by
    apply card_le_card_of_injOn f
    · intro t _
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, t.2, forced ..⟩, mem_univ _⟩
    · rintro ⟨p,r⟩ hp ⟨q,s⟩ hq h
      have no : ¬seen b p := (mem_filter.mp (mem_product.mp hp).1).2
      have ht : force p r b = force q s b := congrArg Prod.fst h
      have hv : p.2 r = q.2 s := congrArg Prod.snd h
      have hsr : s = r := (missing_force no s).mp (by rw [ht]; exact forced ..)
      subst s
      have hh : p = q := by
        calc
          p = _ := (undo_force b p r).symm
          _ = _ := by rw [ht, hv]
          _ = q := undo_force b q r
      rw [hh]
  rw [card_product, card_product] at hi
  have hj := Nat.le_of_mul_le_mul_right hi (by rw [card_univ]; exact Fintype.card_pos)
  have ha : Y.card + M.card = Fintype.card (Track B) := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not _
  change _ ≤ 2 * Y.card
  omega

theorem all_seen {I : Type} [Fintype I] (b : I → B) :
    Fintype.card (I → Track B) ≤ 2 ^ Fintype.card I *
      (Fintype.piFinset (fun i => univ.filter (seen (b i)))).card := by
  rw [Fintype.card_piFinset, ← card_univ (α := I), ← prod_const, ← prod_mul_distrib,
    Fintype.card_pi]
  exact prod_le_prod fun i _ => many_seen (b i)

end Vote
end

-- A comparison reveals a segment, not both halves of the color.
noncomputable section
open Classical Finset
namespace Vote

variable {B : Type} [LinearOrder B] [AddCommGroup B]

def panel (j : Fin 4) (p : Track B) (r : B) : Set (Cut B) :=
  {e | kind p r e = j}

def swapLetter (j : Fin 4) (b : B) (p : Track B) (y : B) : Track B × B :=
  if j = 1 then ((p.1, Function.update p.2 (mark b p) y), mark b p)
  else if j = 2 then ((Function.update p.1 (mark b p) y, p.2), mark b p)
  else (p, y)

theorem recoverLetter {j : Fin 4} {b : B} {p q : Track B} {y z : B}
    (hp : seen b p) (hq : seen b q)
    (e : swapLetter j b p y = swapLetter j b q z) : p = q ∧ y = z := by
  have ep := marked hp
  have eq := marked hq
  unfold swapLetter at e
  split_ifs at e
  · rcases Prod.mk.inj e with ⟨h,hmark⟩
    rcases Prod.mk.inj h with ⟨hu,hv⟩
    rw [hmark] at hv ep
    rw [hu] at ep
    have hx := add_left_cancel (ep.trans eq.symm)
    have he : y = z := by simpa using congrFun hv (mark b q)
    have ht : p.2 = q.2 := by
      have w := congrArg (fun u : B → B => Function.update u (mark b q) (p.2 (mark b q))) hv
      simp only [Function.update_idem, Function.update_eq_self] at w
      rwa [hx, Function.update_eq_self] at w
    exact ⟨Prod.ext hu ht, he⟩
  · rcases Prod.mk.inj e with ⟨h,hmark⟩
    rcases Prod.mk.inj h with ⟨hu,hv⟩
    rw [hmark] at hu ep
    rw [hv] at ep
    have hx := add_right_cancel (ep.trans eq.symm)
    have he : y = z := by simpa using congrFun hu (mark b q)
    have ht : p.1 = q.1 := by
      have w := congrArg (fun u : B → B => Function.update u (mark b q) (p.1 (mark b q))) hu
      simp only [Function.update_idem, Function.update_eq_self] at w
      rwa [hx, Function.update_eq_self] at w
    exact ⟨Prod.ext ht hv, he⟩
  · exact Prod.mk.inj e

theorem left_cut (p : Track B) (y : B) {i r : B} (hi : i < r) :
    cut (p.1, Function.update p.2 r y) i = cut p i := by
  unfold cut
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext x
  by_cases h : x ≤ i
  · simp [h, Function.update_of_ne (ne_of_lt (h.trans_lt hi))]
  · simp [h]

theorem right_cut (p : Track B) (y : B) {i r : B} (hi : r < i) :
    cut (Function.update p.1 r y, p.2) i = cut p i := by
  unfold cut
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext x
  by_cases h : i ≤ x
  · simp [h, Function.update_of_ne (ne_of_gt (hi.trans_le h))]
  · simp [h]

theorem same_panel (j : Fin 4) (hj : j ≠ 0) (b : B) (p : Track B) (y : B) :
    panel j (swapLetter j b p y).1 (swapLetter j b p y).2 =
      panel j p (mark b p) := by
  ext e
  change kind _ _ _ = j ↔ kind _ _ _ = j
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · rw [kind_one, kind_one]
    simp only [swapLetter, ↓reduceIte]
    exact and_congr_right fun h => by rw [left_cut p y h]
  · rw [kind_two, kind_two]
    simp only [swapLetter, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
    exact and_congr_right fun h => by rw [right_cut p y h]
  · rw [kind_three, kind_three]
    simp [swapLetter]

end Vote
end

-- A word has one letter per compatible packet of at most k tagged slots.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B : Type} [AddCommGroup B]

def labelOf (c : Set H ≃ B) (e : Tag I B) : Set H := c.symm (shade e.2)

def packet (g : Game H I O) (c : Set H ≃ B) (k : ℕ) (s : Finset (Tag I B)) : Prop :=
  s.card ≤ k ∧ (∃ o, ∀ e ∈ s, labelOf c e = g.view o e.1) ∧
    Set.InjOn (fun e : Tag I B => e.1) (s : Set (Tag I B))

abbrev Frame (g : Game H I O) (c : Set H ≃ B) (k : ℕ) :=
  {s : Finset (Tag I B) // packet g c k s}

abbrev Word (g : Game H I O) (c : Set H ≃ B) (k q : ℕ) :=
  Frame g c k → Fin q

abbrev Rnd (g : Game H I O) (c : Set H ≃ B) (k q : ℕ) :=
  O × (I → Track B) × Word g c k q

variable {g : Game H I O} {c : Set H ≃ B} {k q : ℕ}

theorem frame_unique {e e' : Tag I B} {h : H} (s : Frame g c k)
    (he : e ∈ s.val) (he' : e' ∈ s.val)
    (u : h ∈ labelOf c e) (v : h ∈ labelOf c e') : e = e' := by
  obtain ⟨o, hh⟩ := s.property.2.1
  rw [hh e he] at u
  rw [hh e' he'] at v
  change g.test o h = some e.1 at u
  change g.test o h = some e'.1 at v
  exact s.property.2.2 he he' (Option.some.inj (u.symm.trans v))

def entry (a z : Word g c k q) (h : H) (e : Tag I B) : Prop :=
  h ∈ labelOf c e ∧ ∀ s : Frame g c k, z s ≠ a s → e ∈ s.val

def nominee (a z : Word g c k q) (h : H) : Option (Tag I B) :=
  if h₀ : ∃ e, entry a z h e then some (Classical.choose h₀) else none

theorem nominee_eq {a z : Word g c k q} (haz : z ≠ a) (h : H) (e : Tag I B) :
    nominee a z h = some e ↔ entry a z h e := by
  obtain ⟨s,hsa⟩ := Function.ne_iff.mp haz
  unfold nominee
  split
  · rename_i he
    have hh := Classical.choose_spec he
    constructor
    · intro h'
      rwa [← Option.some.inj h']
    · intro hu
      exact congrArg some (frame_unique s (hh.2 s hsa) (hu.2 s hsa) hh.1 hu.1)
  · rename_i he
    exact iff_of_false (by simp) fun hp => he ⟨e,hp⟩

theorem nominee_at {a z : Word g c k q} (s : Frame g c k) (hs : z s ≠ a s)
    (h : H) {e : Tag I B} (he : nominee a z h = some e) : e ∈ s.val :=
  ((nominee_eq (fun t => hs (congrFun t s)) h e).mp he).2 s hs

variable [LinearOrder B]

def hue (g : Game H I O) (c : Set H ≃ B) (o : O) (i : I) : B :=
  c (g.view o i)

def badge (g : Game H I O) (c : Set H ≃ B) (o : O)
    (p : I → Track B) (i : I) : Tag I B :=
  let b := hue g c o i
  (i, cut (drawn b (p i)) (mark b (p i)))

theorem badge_fst (o : O) (p : I → Track B) (i : I) : (badge g c o p i).1 = i := rfl

theorem badge_color (o : O) (p : I → Track B) (i : I) :
    labelOf c (badge g c o p i) = g.view o i := by
  simp [badge, labelOf, drawn_color, hue]

def packMarks [Fintype B] (g : Game H I O) (c : Set H ≃ B) (k : ℕ) (o : O)
    (p : I → Track B) (T : Finset I) (hT : T.card ≤ k) : Frame g c k :=
  ⟨T.image (badge g c o p), card_image_le.trans hT,
   ⟨o, by
     intro e he
     obtain ⟨i,_,rfl⟩ := mem_image.mp he
     exact badge_color o p i⟩, by
    intro e he f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact fun (h : i = j) => congrArg (badge g c o p) h⟩

end Vote
end

-- Rows and experiments both grow a word. A disagreement has at most one nominee.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B : Type} [AddCommGroup B] [LinearOrder B]
variable {g : Game H I O} {c : Set H ≃ B} {k q : ℕ}

def keep (i : I) : Slot I := some (i, 0)

def send (g : Game H I O) (c : Set H ≃ B) (o : O) (p : I → Track B) (e : Tag I B) :
    Slot I :=
  let b := hue g c o e.1
  some (e.1, kind (drawn b (p e.1)) (mark b (p e.1)) e.2)

theorem send_keep (o : O) (p : I → Track B) (e : Tag I B) (i : I) :
    send g c o p e = keep i ↔ e = badge g c o p i := by
  obtain ⟨j,e⟩ := e
  simp only [send, keep, Option.some.injEq, Prod.mk.injEq, badge, kind_zero]
  exact and_congr_right fun h => by rw [h]

def trial (w : Rnd g c k q) (x : H × Word g c k q) : Option (Slot I) :=
  if x.2 = w.2.2 then
    (g.test w.1 x.1).map keep
  else
    some ((nominee w.2.2 x.2 x.1).elim none (send g c w.1 w.2.1))

theorem trial_none (w : Rnd g c k q) (x : H × Word g c k q) :
    trial w x = none ↔ x = (g.target w.1, w.2.2) := by
  obtain ⟨h,z⟩ := x
  simp only [trial, Prod.mk.injEq]
  split <;> simp_all [g.spec]

def validTracks [Fintype I] [Fintype B] (g : Game H I O) (c : Set H ≃ B) (o : O) :
    Finset (I → Track B) :=
  Fintype.piFinset (fun i => univ.filter (seen (hue g c o i)))

def advance [Fintype I] [Fintype B] (g : Game H I O) (c : Set H ≃ B) (k q : ℕ) :
    Game (H × Word g c k q) (Slot I) (Rnd g c k q) where
  target w := (g.target w.1, w.2.2)
  test := trial
  spec := trial_none
  good := g.good.biUnion fun o => {o} ×ˢ (validTracks g c o ×ˢ univ)

theorem trial_keep (o : O) (p : I → Track B) (a z : Word g c k q) (h : H) (i : I) :
    trial (o, p, a) (h, z) = some (keep i) ↔ entry a z h (badge g c o p i) := by
  by_cases ha : z = a
  · subst z
    simp only [trial, ite_true, entry, badge_color, Game.view, Set.mem_ofPred_eq]
    cases g.test o h <;> simp [keep, eq_comm]
  · simp only [trial, ite_eq_right ha, Option.some.injEq]
    rw [← nominee_eq ha]
    cases nominee a z h with
    | none => simp [keep]
    | some e => simp [send_keep]

theorem trial_default (o : O) (p : I → Track B) (a z : Word g c k q) (h : H) :
    trial (o, p, a) (h, z) = some none ↔ z ≠ a ∧ nominee a z h = none := by
  by_cases ha : z = a
  · simp only [trial, ha, ite_true]
    cases g.test o h <;> simp [keep]
  · simp only [trial, ha, ne_eq, not_false_eq_true, true_and]
    cases nominee a z h <;> simp [send]

theorem trial_compare (o : O) (p : I → Track B) (a z : Word g c k q) (h : H)
    (i : I) (j : Fin 4) (hj : j ≠ 0) :
    trial (o, p, a) (h, z) = some (some (i, j)) ↔
      z ≠ a ∧ ∃ e, nominee a z h = some (i, e) ∧
        e ∈ panel j (drawn (hue g c o i) (p i)) (mark (hue g c o i) (p i)) := by
  by_cases ha : z = a
  · simp only [trial, ha, ite_true]
    cases g.test o h <;> simp [keep, Ne.symm hj]
  · simp only [trial, ha, ne_eq, not_false_eq_true, true_and]
    cases nominee a z h with
    | none => simp
    | some e =>
      obtain ⟨i',e⟩ := e
      by_cases hi : i' = i
      · subst i'
        simp [send, panel]
      · simp [send, hi]

end Vote
end

-- Good outcomes have an alphabet-independent lower density.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B : Type} [AddCommGroup B] [LinearOrder B] [Fintype I] [Fintype B]
variable {g : Game H I O} {c : Set H ≃ B} {k q : ℕ}

theorem in_good {w : Rnd g c k q} :
    w ∈ (advance g c k q).good ↔ w.1 ∈ g.good ∧
      ∀ i, seen (hue g c w.1 i) (w.2.1 i) := by
  obtain ⟨o,p,a⟩ := w
  simp [advance, validTracks, Fintype.mem_piFinset]

theorem dense_advance [Fintype O] (c : Set H ≃ B) (k q d : ℕ)
    (hd : Fintype.card O ≤ d * g.good.card) :
    Fintype.card (Rnd g c k q) ≤
      (d * 2 ^ Fintype.card I) * (advance g c k q).good.card := by
  let F : O → Finset (Rnd g c k q) :=
    fun o => {o} ×ˢ (validTracks g c o ×ˢ univ)
  have pairwise : (↑g.good : Set O).PairwiseDisjoint F := by
    intro x _ y _ hxy
    rw [Function.onFun, disjoint_left]
    intro w hx hy
    exact hxy ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
      (mem_singleton.mp (mem_product.mp hy).1))
  have card : (advance g c k q).good.card = ∑ o ∈ g.good, (F o).card :=
    card_biUnion pairwise
  let m := Fintype.card (I → Track B)
  let l := Fintype.card (Word g c k q)
  have step : ∀ o : O, m * l ≤ (2 ^ Fintype.card I) * (F o).card := by
    intro o
    simp only [F, card_product, card_singleton, one_mul, card_univ]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (all_seen (hue g c o))
  rw [card, mul_assoc, mul_sum]
  rw [Fintype.card_prod, Fintype.card_prod]
  apply (Nat.mul_le_mul_right (m*l) hd).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simpa only [sum_const, smul_eq_mul] using
    sum_le_sum (s := g.good) (fun i _ => step i)

theorem keep_same (o : O) (p : I → Track B) (a z : Word g c k q) (i : I)
    (hs : ∀ s : Frame g c k, badge g c o p i ∉ s.val → a s = z s) :
    (advance g c k q).view (o,p,a) (keep i) =
      (advance g c k q).view (o,p,z) (keep i) := by
  ext x
  obtain ⟨h,y⟩ := x
  change trial _ _ = _ ↔ trial _ _ = _
  rw [trial_keep, trial_keep]
  apply and_congr_right
  intro _
  constructor <;> intro hh s hy <;> by_contra hn
  · exact hn (hh s (by rwa [hs s hn]))
  · exact hn (hh s (by rwa [← hs s hn]))

end Vote
end

noncomputable section
open Classical Finset
namespace Vote

variable {H I O B : Type} [AddCommGroup B] [LinearOrder B] [Fintype I] [Fintype B]
variable {g : Game H I O} {c : Set H ≃ B} {k q : ℕ}

def refs (u : Slot I) : Finset I := (u.map Prod.fst).toFinset

def refsOf (T : Finset (Slot I)) : Finset I := T.biUnion refs

omit [Fintype I] in
theorem refsOf_le (T : Finset (Slot I)) : (refsOf T).card ≤ T.card := by
  rw [← mul_one T.card]
  apply card_biUnion_le_card_mul
  intro u _
  cases u <;> simp [refs]

omit [Fintype I] in
theorem refmem {u : Slot I} {T : Finset (Slot I)} (hu : u ∈ T) :
    refs u ⊆ refsOf T :=
  fun _ hi => mem_biUnion.mpr ⟨u,hu,hi⟩

theorem local_view {o o' : O} {p p' : I → Track B} {a : Word g c k q} {u : Slot I}
    (h : ∀ i ∈ refs u, g.view o i = g.view o' i ∧ p i = p' i) :
    (advance g c k q).view (o,p,a) u = (advance g c k q).view (o',p',a) u := by
  ext x
  obtain ⟨h₀,z⟩ := x
  change trial _ _ = _ ↔ trial _ _ = _
  match u with
  | none => rw [trial_default, trial_default]
  | some (i,j) =>
    obtain ⟨hc,he⟩ := h i (by simp [refs])
    by_cases hj : j = 0
    · subst j
      change trial _ _ = some (keep i) ↔ trial _ _ = some (keep i)
      rw [trial_keep, trial_keep]
      simp only [badge, hue, hc, he]
    · rw [trial_compare _ _ _ _ _ _ _ hj, trial_compare _ _ _ _ _ _ _ hj]
      simp only [hue, hc, he]

def sealedView (c : Set H ≃ B) (i : I) (j : Fin 4) (w : Rnd g c k q) (y : B) :
    (I → Track B) × B × Word g c k q :=
  let z := swapLetter j (hue g c w.1 i) (w.2.1 i) y
  (Function.update w.2.1 i z.1, z.2, w.2.2)

omit [Fintype I] [Fintype B] in
theorem sealedView_at (i : I) (j : Fin 4) {w v : Rnd g c k q} {y z : B}
    (he : sealedView c i j w y = sealedView c i j v z) :
    swapLetter j (hue g c w.1 i) (w.2.1 i) y =
      swapLetter j (hue g c v.1 i) (v.2.1 i) z := by
  apply Prod.ext
  · simpa [sealedView] using congrFun (congrArg Prod.fst he) i
  · exact congrArg (fun u => u.2.1) he

omit [Fintype I] [Fintype B] in
theorem sealedView_out (i : I) (j : Fin 4) {w v : Rnd g c k q} {y z : B}
    (he : sealedView c i j w y = sealedView c i j v z) {t : I} (ht : t ≠ i) :
    w.2.1 t = v.2.1 t := by
  simpa [sealedView, Function.update_of_ne ht] using congrFun (congrArg Prod.fst he) t

theorem sealedView_inj (i : I) (j : Fin 4) {w v : Rnd g c k q} {y z : B}
    (hw : w ∈ (advance g c k q).good) (hv : v ∈ (advance g c k q).good)
    (he : sealedView c i j w y = sealedView c i j v z) (ho : w.1 = v.1) :
    (w,y) = (v,z) := by
  have hx := sealedView_at i j he
  have h1 := (in_good.mp hw).2 i
  rw [ho] at hx h1
  obtain ⟨h,h'⟩ := recoverLetter h1 ((in_good.mp hv).2 i) hx
  refine Prod.ext (Prod.ext ho (Prod.ext ?_ (congrArg (fun u => u.2.2) he))) h'
  funext t
  by_cases ht : t = i
  · subst t; exact h
  · exact sealedView_out i j he ht

theorem sealedView_align (i : I) (j : Fin 4) (hj : j ≠ 0) {w v : Rnd g c k q} {y z : B}
    (hw : w ∈ (advance g c k q).good) (hv : v ∈ (advance g c k q).good)
    (he : sealedView c i j w y = sealedView c i j v z) :
    (advance g c k q).view w (some (i,j)) = (advance g c k q).view v (some (i,j)) := by
  have ha : w.2.2 = v.2.2 := congrArg (fun u => u.2.2) he
  have hp := sealedView_at i j he
  ext x
  obtain ⟨h,f⟩ := x
  change trial (w.1,w.2.1,w.2.2) (h,f) = _ ↔ trial (v.1,v.2.1,v.2.2) (h,f) = _
  rw [trial_compare _ _ _ _ _ _ _ hj, trial_compare _ _ _ _ _ _ _ hj]
  rw [ha, drawn_good ((in_good.mp hw).2 i), drawn_good ((in_good.mp hv).2 i)]
  rw [← same_panel j hj _ _ y, hp, same_panel j hj]

end Vote
end

noncomputable section
open Classical Finset
namespace Vote

variable {H I O U V : Type} [Fintype O] [Fintype V]
variable {g : Game H I O} {q j : ℕ}

-- Sum the secrecy estimate over an auxiliary transcript.
theorem private_slice (pg : g.privateAt q j) (S : Finset I) (hs : S.card < j)
    (A : Finset U) (x : U → O) (z : U → V)
    (hd : ∀ u ∈ A, x u ∈ g.good)
    (hi : ∀ u ∈ A, ∀ v ∈ A, z u = z v → x u = x v → u = v)
    (hm : ∀ u ∈ A, ∀ v ∈ A, z u = z v →
      (∀ i ∈ S, g.view (x u) i = g.view (x v) i) →
      g.target (x u) = g.target (x v)) :
    q * A.card ≤ Fintype.card O * Fintype.card V := by
  have sc (b : V) : q * (A.filter fun t => z t = b).card ≤ Fintype.card O := by
    let E := A.filter fun t => z t = b
    have he : Set.InjOn x E := by
      intro a ha a' ha' h
      obtain ⟨h₀,h₁⟩ := mem_filter.mp ha
      obtain ⟨g₀,g₁⟩ := mem_filter.mp ha'
      exact hi a h₀ a' g₀ (h₁.trans g₁.symm) h
    change q * E.card ≤ _
    rw [← card_image_iff.mpr he]
    refine pg S hs (E.image x) (image_subset_iff.mpr fun a h => hd a (mem_filter.mp h).1) ?_
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨a',ha',rfl⟩ := mem_image.mp hv
    obtain ⟨h₀,h₁⟩ := mem_filter.mp ha
    obtain ⟨g₀,g₁⟩ := mem_filter.mp ha'
    exact hm a h₀ a' g₀ (h₁.trans g₁.symm)
  have e : Set.MapsTo z A (↑(univ : Finset V)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise e, mul_sum]
  simpa only [sum_const, card_univ, smul_eq_mul, Nat.mul_comm (Fintype.card V)]
    using sum_le_sum (s := univ) fun b _ => sc b

variable {B : Type} [AddCommGroup B] [LinearOrder B] [Fintype I] [Fintype B]
variable {c : Set H ≃ B} {k : ℕ}

def resolves (g : Game H I O) (T : Finset I) (A : Finset O) : Prop :=
  ∀ o ∈ A, ∀ o' ∈ A, (∀ i ∈ T, g.view o i = g.view o' i) →
    g.target o = g.target o'

theorem private_plain (pg : g.privateAt q j)
    (T : Finset (Slot I)) (A : Finset (Rnd g c k q))
    (ha : A ⊆ (advance g c k q).good)
    (hr : resolves (advance g c k q) T A)
    (hs : (refsOf T).card < j) :
    q * A.card ≤ Fintype.card (Rnd g c k q) := by
  rw [Fintype.card_prod]
  apply private_slice pg (refsOf T) hs A Prod.fst Prod.snd
  · exact fun w hw => (in_good.mp (ha hw)).1
  · exact fun u _ v _ h e => Prod.ext e h
  · rintro ⟨o,p,a⟩ hu ⟨o',p',a'⟩ hv he hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine congrArg Prod.fst (hr _ hu _ hv ?_)
    intro t ht
    apply local_view
    exact fun i hi => ⟨hm i (refmem ht hi),rfl⟩

end Vote
end

noncomputable section
open Classical Finset
namespace Vote

variable {H I O B : Type} [AddCommGroup B] [LinearOrder B] [Fintype I] [Fintype B] [Fintype O]
variable {g : Game H I O} {c : Set H ≃ B} {k q : ℕ}

-- If only old slots are requested, a whole letter is invisible.
theorem private_old (T : Finset (Slot I)) (hT : T.card ≤ k)
    (ht : ∀ t ∈ T, ∃ i, t = keep i) (A : Finset (Rnd g c k q))
    (hr : resolves (advance g c k q) T A) :
    q * A.card ≤ Fintype.card (Rnd g c k q) := by
  let s (o : O) (p : I → Track B) := packMarks g c k o p (refsOf T) ((refsOf_le T).trans hT)
  let f : Fin q × Rnd g c k q → Rnd g c k q := fun x =>
    (x.2.1,x.2.2.1, Function.update x.2.2.2 (s x.2.1 x.2.2.1) x.1)
  have hin : Set.InjOn f (↑((univ : Finset (Fin q)) ×ˢ A)) := by
    rintro ⟨y,o,p,a⟩ hu ⟨y',o',p',a'⟩ hv he
    change (o,p,Function.update a (s o p) y) =
      (o',p',Function.update a' (s o' p') y') at he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    have hy : y = y' := by simpa using congrFun he (s o p)
    have ha : a = a' := by
      refine congrArg Prod.snd (hr (o,p,a) (mem_product.mp hu).2
        (o,p,a') (mem_product.mp hv).2 ?_)
      intro t h
      obtain ⟨i,rfl⟩ := ht t h
      apply keep_same
      intro l hl
      have ne : l ≠ s o p := by
        intro hh
        apply hl
        rw [hh]
        exact mem_image_of_mem _ (refmem h (by simp [refs, keep] : i ∈ refs (keep i)))
      simpa only [Function.update_of_ne ne] using congrFun he l
    rw [hy, ha]
  have hle : ((univ : Finset (Fin q)) ×ˢ A).card ≤ (univ : Finset (Rnd g c k q)).card :=
    card_le_card_of_injOn f (fun _ _ => mem_univ _) hin
  simpa using hle

theorem private_extra {j : ℕ} (pg : g.privateAt q j) (T : Finset (Slot I))
    (i : I) (d : Fin 4) (hd : d ≠ 0) (A : Finset (Rnd g c k q))
    (ha : A ⊆ (advance g c k q).good)
    (hr : resolves (advance g c k q) T A)
    (hs : (refsOf (T.erase (some (i,d)))).card < j)
    (hi : i ∉ refsOf (T.erase (some (i,d)))) :
    q * A.card ≤ Fintype.card (Rnd g c k q) := by
  have hle : q * (A ×ˢ (univ : Finset B)).card ≤ Fintype.card O *
      Fintype.card ((I → Track B) × B × Word g c k q) := by
    apply private_slice pg _ hs _ (fun u => u.1.1) (fun u => sealedView c i d u.1 u.2)
    · exact fun u hu => (in_good.mp (ha (mem_product.mp hu).1)).1
    · exact fun u hu v hv he ho => sealedView_inj i d
        (ha (mem_product.mp hu).1) (ha (mem_product.mp hv).1) he ho
    · rintro ⟨w,y⟩ hw ⟨v,z⟩ hv he hh
      have hw' := (mem_product.mp hw).1
      have hv' := (mem_product.mp hv).1
      change sealedView c i d w y = sealedView c i d v z at he
      refine congrArg Prod.fst (hr w hw' v hv' ?_)
      intro t ht
      by_cases ht' : t = some (i,d)
      · rw [ht']
        exact sealedView_align i d hd (ha hw') (ha hv') he
      · have eh := refmem (mem_erase.mpr ⟨ht',ht⟩)
        have hwv : w.2.2 = v.2.2 := congrArg (fun a => a.2.2) he
        change (advance g c k q).view (w.1,w.2.1,w.2.2) t =
          (advance g c k q).view (v.1,v.2.1,v.2.2) t
        rw [hwv]
        apply local_view
        intro l hl
        have hl' := eh hl
        have ne : l ≠ i := by intro e; rw [e] at hl'; contradiction
        exact ⟨hh l hl', sealedView_out i d he ne⟩
  rw [card_product, card_univ, ← mul_assoc] at hle
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := B))
  convert hle using 1
  simp only [Fintype.card_prod]
  ring

end Vote
end

-- Remove one slot, reducing secrecy to the previous stage.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B : Type} [AddCommGroup B] [LinearOrder B] [Fintype I] [Fintype B] [Fintype O]
variable {g : Game H I O} {c : Set H ≃ B} {k q : ℕ}

theorem private_next {j : ℕ} (pg : g.privateAt q j) (hj : j < k) :
    (advance g c k q).privateAt q (j+1) := by
  intro T ht A ha hr
  by_cases ho : ∀ t ∈ T, ∃ i, t = keep i
  · exact private_old T (by omega) ho A hr
  push Not at ho
  obtain ⟨s,hs,hnew⟩ := ho
  have hrlt : (refsOf (T.erase s)).card < j := by
    apply (refsOf_le _).trans_lt
    have := card_pos.mpr ⟨s,hs⟩
    rw [card_erase_of_mem hs]
    omega
  by_cases hsub : refs s ⊆ refsOf (T.erase s)
  · refine private_plain pg T A ha hr ((card_le_card ?_).trans_lt hrlt)
    intro a he
    obtain ⟨t,h,h'⟩ := mem_biUnion.mp he
    by_cases eq : t = s
    · subst t; exact hsub h'
    · exact refmem (mem_erase.mpr ⟨eq,h⟩) h'
  · match s with
    | none => simp [refs] at hsub
    | some (i,d) =>
      have hd : d ≠ 0 := by
        intro h
        subst d
        exact hnew i rfl
      exact private_extra pg T i d hd A ha hr hrlt (by simpa [refs] using hsub)

end Vote
end

-- On a fixed word, each column restricts to an old column up to complementation.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B : Type} [AddCommGroup B] [LinearOrder B] [Fintype I] [Fintype B]
variable {g : Game H I O} {c : Set H ≃ B} {k q : ℕ}

theorem keep_pre (T : Finset (Slot I)) :
    (univ.filter fun i => keep i ∈ T).card ≤ T.card := by
  apply card_le_card_of_injOn keep
  · exact fun _ hu => (mem_filter.mp hu).2
  · intro i _ j _ ho
    exact congrArg Prod.fst (Option.some.inj ho)

omit [Fintype I] [LinearOrder B] [Fintype B] in
theorem known_slot {s : Frame g c k} (U : Finset (Tag I B)) (hu : U ⊆ s.val) :
    ∃ o, ∀ h, hit (g.test o h) (U.image Prod.fst) ↔
      ∃ e ∈ U, h ∈ labelOf c e := by
  obtain ⟨o,ho⟩ := s.property.2.1
  refine ⟨o, fun h => ?_⟩
  constructor
  · rintro ⟨i,hi,hi'⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact ⟨e, he, by rw [ho e (hu he)]; exact hi'⟩
  · rintro ⟨e,he,he'⟩
    rw [ho e (hu he)] at he'
    exact ⟨_,mem_image_of_mem Prod.fst he,he'⟩

omit [Fintype I] [LinearOrder B] [Fintype B] [AddCommGroup B] in
theorem hit_some (i : I) (T : Finset I) : hit (some i) T ↔ i ∈ T := by
  simp [hit]

omit [Fintype I] [Fintype B] in
theorem trial_nondefault {o : O} {p : I → Track B} {a z : Word g c k q}
    (s : Frame g c k) (hs : z s ≠ a s) (T : Finset (Slot I)) (h : H) :
    (¬ (hit (trial (o,p,a) (h,z)) T ↔ none ∈ T)) ↔
      ∃ e ∈ s.val, (∀ t : Frame g c k, z t ≠ a t → e ∈ t.val) ∧
        (¬ (send g c o p e ∈ T ↔ none ∈ T)) ∧ h ∈ labelOf c e := by
  have ha : z ≠ a := fun e => hs (congrFun e s)
  simp only [trial, ite_eq_right ha]
  cases hn : nominee a z h with
  | none =>
    simp only [Option.elim, hit_some, iff_self, not_true_eq_false,
      false_iff]
    rintro ⟨e, _, hw, _, he⟩
    have hx := (nominee_eq ha h e).mpr ⟨he,hw⟩
    rw [hn] at hx
    contradiction
  | some v =>
    have hv := (nominee_eq ha h v).mp hn
    simp only [Option.elim, hit_some]
    constructor
    · intro hb
      exact ⟨v,hv.2 s hs,hv.2,hb,hv.1⟩
    · rintro ⟨e,_,hw,hb,he⟩
      have hve := Option.some.inj (hn.symm.trans ((nominee_eq ha h e).mpr ⟨he,hw⟩))
      rwa [hve]

theorem col_slice (f : H × Word g c k q → Prop) (z : Word g c k q)
    (hf : (advance g c k q).col k f) :
    g.col k (fun h => f (h,z)) := by
  obtain ⟨⟨o,p,a⟩,T,b,hT,hf⟩ := hf
  by_cases ha : z = a
  · subst z
    refine ⟨o,univ.filter fun i => keep i ∈ T,b,(keep_pre T).trans hT,?_⟩
    intro h
    dsimp only
    rw [hf]
    change (hit (trial (o,p,a) (h,a)) T ↔ b) ↔ _
    simp only [trial, ite_true]
    cases g.test o h <;> simp [hit]
  obtain ⟨s,hs⟩ := Function.ne_iff.mp ha
  let U := s.val.filter fun e =>
    (∀ t : Frame g c k, z t ≠ a t → e ∈ t.val) ∧
      ¬ (send g c o p e ∈ T ↔ none ∈ T)
  obtain ⟨o',ho⟩ := known_slot (s := s) U (filter_subset ..)
  refine ⟨o',U.image Prod.fst, ¬ (none ∈ T ↔ b),
    card_image_le.trans ((card_filter_le ..).trans s.property.1),?_⟩
  intro h
  dsimp only
  rw [hf, ho]
  have hiff : (¬ (hit (trial (o,p,a) (h,z)) T ↔ none ∈ T)) ↔
      ∃ e ∈ U, h ∈ labelOf c e := by
    rw [trial_nondefault s hs]
    simp only [U, mem_filter, and_assoc]
  rw [← hiff]
  change (hit (trial (o,p,a) (h,z)) T ↔ b) ↔ _
  tauto

end Vote
end

-- Counting patterns by small families of witnesses.
noncomputable section
open Classical Finset
namespace Vote

variable {α β γ : Type} {n m : ℕ}

def Few (n : ℕ) (P : α → Prop) : Prop :=
  ∃ S : Finset α, S.card ≤ n ∧ ∀ x, P x → x ∈ S

theorem Few.of_finset (S : Finset α) : Few S.card (fun x => x ∈ S) :=
  ⟨S, le_rfl, fun _ h => h⟩

theorem Few.all [Fintype α] : Few (Fintype.card α) (fun _ : α => True) :=
  ⟨univ, card_univ.le, fun x _ => mem_univ x⟩

variable {P Q : α → Prop} {J : β → Prop}
theorem Few.mono (h : Few n P) (hle : n ≤ m) (hp : ∀ x, Q x → P x) : Few m Q := by
  obtain ⟨S, hS, hs⟩ := h
  exact ⟨S,hS.trans hle,fun x hx => hs x (hp x hx)⟩

theorem Few.cover (h : Few n P) (hp : ∀ x, Q x → P x) : Few n Q := h.mono le_rfl hp

theorem Few.join (h : Few n P) (h' : Few m Q) : Few (n+m) fun x => P x ∨ Q x := by
  obtain ⟨S,hs,hS⟩ := h
  obtain ⟨T,ht,hT⟩ := h'
  refine ⟨S ∪ T, (card_union_le ..).trans (Nat.add_le_add hs ht), fun x hx => ?_⟩
  exact mem_union.mpr (hx.imp (hS x) (hT x))

theorem Few.uniq (h : ∀ x, P x → ∀ y, P y → x = y) : Few 1 P := by
  by_cases he : ∃ x, P x
  · obtain ⟨x,hx⟩ := he
    exact ⟨{x}, (card_singleton x).le, fun y hy => mem_singleton.mpr (h y hy x hx)⟩
  · exact ⟨∅, by simp, fun y hy => (he ⟨y,hy⟩).elim⟩

theorem Few.collect (h : Few n J) (P : β → α → Prop)
    (hp : ∀ i, J i → Few m (P i)) : Few (n*m) (fun x => ∃ i, J i ∧ P i x) := by
  have hw : ∀ i, ∃ S : Finset α, S.card ≤ m ∧ ∀ x, J i → P i x → x ∈ S := by
    intro i
    by_cases hi : J i
    · obtain ⟨S,hs,hS⟩ := hp i hi
      exact ⟨S,hs,fun x _ => hS x⟩
    · exact ⟨∅, by simp, fun _ h => (hi h).elim⟩
  choose S hs hS using hw
  obtain ⟨T,ht,hT⟩ := h
  refine ⟨T.biUnion S,(card_biUnion_le_card_mul T S m fun i _ => hs i).trans
    (Nat.mul_le_mul_right _ ht),?_⟩
  rintro x ⟨i,hi,hx⟩
  exact mem_biUnion.mpr ⟨i,hT i hi,hS i x hi hx⟩

theorem Few.image (h : Few n P) (f : α → β) :
    Few n (fun y => ∃ x, P x ∧ f x = y) := by
  obtain ⟨T,ht,hT⟩ := h
  refine ⟨T.image f, card_image_le.trans ht, ?_⟩
  rintro y ⟨x,hx,rfl⟩
  exact mem_image_of_mem f (hT x hx)

theorem Few.image_univ [Fintype α] (f : α → β) :
    Few (Fintype.card α) (fun y => ∃ x, f x = y) :=
  (Few.all.image f).cover fun _ ⟨x,hx⟩ => ⟨x,trivial,hx⟩

theorem Few.factors {U : γ → Prop} {f : γ → α} {g : γ → β}
    (h : Few n fun x => ∃ z, U z ∧ f z = x)
    (he : ∀ a, U a → ∀ b, U b → f a = f b → g a = g b) :
    Few n fun y => ∃ z, U z ∧ g z = y := by
  let P := fun x y => ∃ z, U z ∧ f z = x ∧ g z = y
  have hf : ∀ x, Few 1 (P x) := by
    intro x
    apply Few.uniq
    rintro _ ⟨a,ha,hx,rfl⟩ _ ⟨b,hb,hx',rfl⟩
    exact he a ha b hb (hx.trans hx'.symm)
  refine (h.collect P (fun x _ => hf x)).mono (mul_one n).le ?_
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,⟨z,hz,rfl⟩,z,hz,rfl,rfl⟩

theorem Few.card {T : Finset α} (h : Few n (fun x => x ∈ T)) : T.card ≤ n := by
  obtain ⟨S,hs,hS⟩ := h
  exact (card_le_card (show T ⊆ S from fun _ hx => hS _ hx)).trans hs

end Vote
end

-- A weighted powerset sum controls sparse traces using only natural numbers.
noncomputable section
open Classical Finset
namespace Vote

variable {Y : Type} {r t : ℕ}

theorem small_exp {n : ℕ} (h : 5*r ≤ n) : 3^n ≤ 2^(n-r)*2^(n-r) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← mul_pow, show 5*r+a-r = 4*r+a by omega, pow_add, pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) r) (Nat.pow_le_pow_left (by decide) a)

theorem thin_choices (S : Finset Y) (h : 5*r ≤ S.card) :
    Few (2^(S.card-r)) fun T => T ⊆ S ∧ T.card ≤ r := by
  let V := S.powerset.filter fun T => T.card ≤ r
  refine ⟨V,?_,fun T ht => mem_filter.mpr ⟨mem_powerset.mpr ht.1,ht.2⟩⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(S.card-r) by positivity)
  apply le_trans _ (small_exp h)
  calc
    V.card * 2^(S.card-r) = ∑ _T ∈ V, 2^(S.card-r) := by simp
    _ ≤ ∑ T ∈ V, 2^(S.card-T.card) := by
      apply sum_le_sum
      intro T ht
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (mem_filter.mp ht).2 _)
    _ ≤ ∑ T ∈ S.powerset, 2^(S.card-T.card) :=
       sum_le_sum_of_subset (filter_subset ..)
    _ = 3^S.card := by
      have hp := prod_add (fun _ : Y => (1:ℕ)) (fun _ => (2:ℕ)) S
      simp only [prod_const, one_pow, one_mul, show 1+2 = 3 by rfl] at hp
      rw [hp]
      refine sum_congr rfl fun T hT => ?_
      rw [card_sdiff_of_subset (mem_powerset.mp hT)]

variable [Fintype Y]

theorem fixed_bits (S U : Finset Y) (h : t ≤ S.card) :
    Few (2^(Fintype.card Y-t)) fun T : Finset Y => T ∩ S = U := by
  refine ((Few.of_finset Sᶜ.powerset).image (fun T => U ∪ T)).mono ?_ ?_
  · rw [card_powerset, card_compl]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left h _)
  intro T he
  refine ⟨T \ S,mem_powerset.mpr ?_,?_⟩
  · intro y hy
    exact mem_compl.mpr (mem_sdiff.mp hy).2
  · rw [← he]
    ext y
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto

theorem thin_bits (S : Finset Y) (h : 5*r ≤ S.card) (hrt : t ≤ r) :
    Few (2^(Fintype.card Y-t)) fun T : Finset Y => (T ∩ S).card ≤ r := by
  have hsr : r ≤ S.card := by omega
  refine ((thin_choices S h).collect (fun U T => T ∩ S = U)
    (fun U _ => fixed_bits S U le_rfl)).mono ?_ ?_
  · have := card_le_univ S
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro T ht
    exact ⟨T ∩ S, ⟨inter_subset_right,ht⟩,rfl⟩

theorem thin_total (h : 5*r ≤ Fintype.card Y) (hrt : t ≤ r) :
    Few (2^(Fintype.card Y-t)) fun T : Finset Y => T.card ≤ r := by
  simpa using thin_bits (Y := Y) univ (by simpa using h) hrt

end Vote
end

-- For all but a few tags, hiding coordinates leaves all distinct words distinct.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B Y : Type} [AddCommGroup B] [Fintype Y]
variable {g : Game H I O} {c : Set H ≃ B} {k q t : ℕ}

def fiber {Z : Type} (f : Y → Z) (z : Z) := univ.filter (fun i => f i = z)

theorem mem_fiber {Z : Type} {f : Y → Z} {z : Z} {i : Y} :
    i ∈ fiber f z ↔ f i = z := by simp [fiber]

theorem few_fiber {Z : Type} (f : Y → Z) :
    Few (1+Fintype.card Y) fun S => ∃ z, fiber f z = S := by
  have h₁ : Few 1 (fun S : Finset Y => S = ∅) := Few.uniq fun _ hx _ hy => hx.trans hy.symm
  refine (h₁.join (Few.image_univ (fun i => fiber f (f i)))).cover ?_
  rintro _ ⟨z,rfl⟩
  by_cases he : fiber f z = ∅
  · exact Or.inl he
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    exact Or.inr ⟨i,by rw [mem_fiber.mp hi]⟩

def elide (e : Tag I B) (a : Word g c k q) :
    {s : Frame g c k // e ∉ s.val} → Fin q :=
  fun s => a s.val

theorem elide_eq {e : Tag I B} {a z : Word g c k q} :
    elide e a = elide e z ↔ ∀ s : Frame g c k, z s ≠ a s → e ∈ s.val := by
  constructor
  · intro he s hs
    by_contra hn
    exact hs (congrFun he ⟨s,hn⟩).symm
  · intro hw
    funext s
    exact (by_contra fun hn => s.property (hw s.val (Ne.symm hn)) : a s.val = z s.val)

def zone (a : Y → Word g c k q) (z : Word g c k q) (e : Tag I B) : Finset Y :=
  univ.filter fun i => z ≠ a i ∧ elide e (a i) = elide e z

theorem mem_zone {a : Y → Word g c k q} {z : Word g c k q} {e : Tag I B} {i : Y} :
    i ∈ zone a z e ↔ z ≠ a i ∧ ∀ s : Frame g c k, z s ≠ a i s → e ∈ s.val := by
  simp [zone, elide_eq]

theorem small_exceptions (a : Y → Word g c k q) :
    ∃ E : Finset (Tag I B), E.card ≤ Fintype.card Y * Fintype.card Y * k ∧
      ∀ e, e ∉ E → ∀ i j, elide e (a i) = elide e (a j) → a i = a j := by
  have hw : ∀ p : Y × Y, ∃ E : Finset (Tag I B), E.card ≤ k ∧
      ∀ e, e ∉ E → elide e (a p.1) = elide e (a p.2) → a p.1 = a p.2 := by
    rintro ⟨i,j⟩
    by_cases h : a i = a j
    · exact ⟨∅,by simp,fun _ _ _ => h⟩
    obtain ⟨s,hs⟩ := Function.ne_iff.mp (Ne.symm h)
    exact ⟨s.val,s.property.1,fun e he h' => (he ((elide_eq.mp h') s hs)).elim⟩
  choose E hE h using hw
  refine ⟨univ.biUnion E, ?_, ?_⟩
  · simpa using card_biUnion_le_card_mul univ E k fun p _ => hE p
  · intro e he i j
    exact h (i,j) e fun hm => he (mem_biUnion.mpr ⟨_,mem_univ _,hm⟩)

def zonesCost (m k : ℕ) := (m + m*m*k*m) * (1+m)

theorem few_zones (a : Y → Word g c k q) :
    Few (zonesCost (Fintype.card Y) k) fun S =>
      S.Nonempty ∧ ∃ z e, zone a z e = S := by
  obtain ⟨E,hE,exc⟩ := small_exceptions a
  let D := fun e i => fiber (fun j => elide e (a j)) (elide e (a i))
  have hD : Few (Fintype.card Y+Fintype.card Y*Fintype.card Y*k*Fintype.card Y)
      fun S => ∃ e i, D e i = S := by
    have hu := (Few.of_finset E).collect (fun e S => ∃ i, D e i = S)
      (fun e _ => Few.image_univ (D e))
    refine ((Few.image_univ (fun i => fiber a (a i))).join hu).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hE) _) ?_
    rintro _ ⟨e,i,rfl⟩
    by_cases he : e ∈ E
    · exact Or.inr ⟨e,he,i,rfl⟩
    left
    refine ⟨i, ?_⟩
    ext j
    simp only [D,mem_fiber]
    exact ⟨fun hj => congrArg (elide e) hj,exc e he j i⟩
  refine (hD.collect (fun T U => ∃ S, (∃ z, fiber a z = S) ∧ T \ S = U)
    (fun T _ => (few_fiber a).image (fun S => T \ S))).cover ?_
  rintro _ ⟨⟨i,hi⟩,z,e,rfl⟩
  have hze : elide e (a i) = elide e z := (mem_filter.mp hi).2.2
  refine ⟨_,⟨e,i,rfl⟩,_,⟨z,rfl⟩,?_⟩
  ext j
  simp only [mem_sdiff,mem_fiber,D,hze,zone,mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨Ne.symm h.2,h.1⟩,fun h => ⟨h.2,Ne.symm h.1⟩⟩

end Vote
end

-- Convex intervals have two monotone boundaries. Count chain elements by rank.
noncomputable section
open Classical Finset
namespace Vote

variable {B Y Z : Type} [LinearOrder B] [Fintype Y]

theorem chain_patterns (f : Y → B → Prop) (g : B → Z)
    (hm : ∀ i x y, x ≤ y → f i x → f i y)
    (hg : ∀ x y, (∀ i, f i x ↔ f i y) → g x = g y) :
    Few (Fintype.card Y+1) fun v => ∃ x, g x = v := by
  have he : ∀ x y, x ≤ y → (pat f x).card = (pat f y).card → pat f x = pat f y := by
    intro x y hxy he
    exact eq_of_subset_of_card_le (fun i hi =>
      pat_mem.mpr (hm i x y hxy (pat_mem.mp hi))) he.ge
  have hu : Few (Fintype.card Y+1) (fun n => ∃ x, True ∧ (pat f x).card = n) := by
    refine ⟨range (Fintype.card Y+1),by simp,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have h := hu.factors (g := g) (f := fun x => (pat f x).card) (by
    intro x _ y _ hc
    apply hg
    have e : pat f x = pat f y := (le_total x y).elim
      (fun hxy => he x y hxy hc) (fun hyx => (he y x hyx hc.symm).symm)
    intro i
    rw [← pat_mem (f := f) (h := x),← pat_mem (f := f) (h := y),e])
  exact h.cover fun _ ⟨x,hx⟩ => ⟨x,trivial,hx⟩

def between (P : B → Prop) := ∀ x y z, x ≤ y → y ≤ z → P x → P z → P y

theorem interval_patterns (f : Y → B → Prop) (g : B → Z)
    (hm : ∀ i, between (f i))
    (hg : ∀ x y, (∀ i, f i x ↔ f i y) → g x = g y) :
    Few (Fintype.card Y * 2 + 1) fun v => ∃ x, g x = v := by
  let d : Y × Bool → B → Prop := fun ib x =>
    if ib.2 then ∃ u, u ≤ x ∧ f ib.1 u else ¬ ∃ v, x ≤ v ∧ f ib.1 v
  have h : ∀ i x, f i x ↔ d (i,true) x ∧ ¬ d (i,false) x := by
    intro i x
    simp only [d, ↓reduceIte, Bool.false_eq_true, not_not]
    constructor
    · intro hf
      exact ⟨⟨x,le_rfl,hf⟩,x,le_rfl,hf⟩
    · rintro ⟨⟨u,hu,hf⟩,v,hv,hg⟩
      exact hm i u x v hu hv hf hg
  rw [← Fintype.card_bool, ← Fintype.card_prod]
  apply chain_patterns d g
  · rintro ⟨i,b⟩ x y hxy
    cases b <;> simp only [d, ↓reduceIte, Bool.false_eq_true]
    · exact fun hn ⟨v,hv,hf⟩ => hn ⟨v,hxy.trans hv,hf⟩
    · exact fun ⟨u,hu,hf⟩ => ⟨u,hu.trans hxy,hf⟩
  · intro x y he
    apply hg
    intro i
    rw [h i x,h i y,he,he]

variable [AddCommGroup B]
theorem cut_interval (p q : Track B) : between fun x => cut p x = cut q x := by
  intro x y z hxy hyz hx hz
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext t
    have hd := congrArg (fun e : Cut B => e.2.1 t) hx
    by_cases h : y ≤ t
    · simpa [cut,h,hxy.trans h] using hd
    · simp [cut,h]
  · funext t
    have hd := congrArg (fun e : Cut B => e.2.2 t) hz
    by_cases h : t ≤ y
    · simpa [cut,h,h.trans hyz] using hd
    · simp [cut,h]

end Vote
end

noncomputable section
open Classical Finset
namespace Vote

variable {B Y : Type} [LinearOrder B] [AddCommGroup B] [Fintype Y]

def indicators (p q : Track B) (r : B) (j : Fin 3) (x : B) : Prop :=
  if j = 0 then cut p x = cut q x else if j = 1 then x = r else x < r

theorem indicator_interval (p q : Track B) (r : B) (j : Fin 3) :
    between (indicators p q r j) := by
  by_cases h : j = 0
  · simpa [indicators,h,between] using cut_interval p q
  by_cases hl : j = 1
  · simp only [between,indicators, hl, ↓reduceIte]
    intro x y z hx hz hxr hzr
    exact le_antisymm (hz.trans hzr.le) (hxr.ge.trans hx)
  · simp only [between,indicators, h,hl, ↓reduceIte]
    exact fun _ _ _ _ hyz _ hzr => hyz.trans_lt hzr

def signatures (p : Y → Track B) (r : Y → B) (e : Cut B) (i : Y) : Fin 4 :=
  kind (p i) (r i) e

def lineCost (m : ℕ) := m*3*2+1

theorem line_signatures (q : Track B) (p : Y → Track B) (r : Y → B) :
    Few (lineCost (Fintype.card Y)) fun v => ∃ x, signatures p r (cut q x) = v := by
  let f := fun ij : Y × Fin 3 => indicators (p ij.1) q (r ij.1) ij.2
  have hg : ∀ x y, (∀ ij, f ij x ↔ f ij y) →
      signatures p r (cut q x) = signatures p r (cut q y) := by
    intro x y he
    funext i
    have h₀ : cut (p i) x = cut q x ↔ cut (p i) y = cut q y := by
      simpa [f,indicators] using he (i,0)
    have h₁ : x = r i ↔ y = r i := by simpa [f,indicators] using he (i,1)
    have h₂ : x < r i ↔ y < r i := by simpa [f,indicators] using he (i,2)
    simp only [signatures,kind,cut_at]
    exact if_congr h₀ (if_congr h₁ rfl (if_congr h₂ rfl rfl)) rfl
  simpa [lineCost] using interval_patterns f (fun x => signatures p r (cut q x))
    (fun ij => indicator_interval (p ij.1) q (r ij.1) ij.2) hg

def signsCost (m : ℕ) := 1+m*lineCost m

theorem few_signatures (p : Y → Track B) (r : Y → B) :
    Few (signsCost (Fintype.card Y)) fun v => ∃ e, signatures p r e = v := by
  have h₀ : Few 1 (fun v : Y → Fin 4 => v = (fun _ => 3)) :=
    Few.uniq fun _ hx _ hy => hx.trans hy.symm
  have h₁ := (Few.all (α := Y)).collect
    (fun i v => ∃ x, signatures p r (cut (p i) x) = v)
    (fun i _ => line_signatures (p i) p r)
  refine (h₀.join h₁).cover ?_
  rintro _ ⟨e,rfl⟩
  by_cases he : ∃ i, cut (p i) e.1 = e
  · obtain ⟨i,hi⟩ := he
    exact Or.inr ⟨i,trivial,e.1,congrArg (signatures p r) hi⟩
  left
  funext i
  exact kind_three.mpr (fun hi => he ⟨i,hi⟩)

end Vote
end

-- Predict bits on zones of columns sharing a nominee.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B Y : Type} [AddCommGroup B] [Fintype Y]
variable {g : Game H I O} {c : Set H ≃ B} {k q t : ℕ}
variable [LinearOrder B]
variable (w : Y → Rnd g c k q) (T : Y → Finset (Slot I))

def forecast (e : Tag I B) : Finset Y :=
  univ.filter fun i => ¬ (send g c (w i).1 (w i).2.1 e ∈ T i ↔ none ∈ T i)

def forecastCost (m k : ℕ) := 1+m*k*signsCost m

theorem few_forecast_slot (d : I) :
    Few (signsCost (Fintype.card Y)) fun v => ∃ e, forecast w T (d,e) = v := by
  let D := fun i => drawn (hue g c (w i).1 d) ((w i).2.1 d)
  let R := fun i => mark (hue g c (w i).1 d) ((w i).2.1 d)
  let F := fun s : Y → Fin 4 =>
    univ.filter fun i => ¬ (some (d,s i) ∈ T i ↔ none ∈ T i)
  refine ((few_signatures D R).image F).cover ?_
  rintro _ ⟨e,rfl⟩
  exact ⟨_,⟨e,rfl⟩,rfl⟩

theorem few_forecasts (hT : ∀ i, (T i).card ≤ k) :
    Few (forecastCost (Fintype.card Y) k) fun v => ∃ e, forecast w T e = v := by
  let L := univ.biUnion fun i => refsOf (T i)
  have hl : L.card ≤ Fintype.card Y * k := by
    simpa using card_biUnion_le_card_mul univ (fun i => refsOf (T i)) k
      (fun i _ => (refsOf_le (T i)).trans (hT i))
  let U := univ.filter fun i => none ∈ T i
  have h₀ : Few 1 (fun v => v = U) := Few.uniq fun _ hx _ hy => hx.trans hy.symm
  have h₁ := (Few.of_finset L).collect
    (fun d v => ∃ e, forecast w T (d,e) = v)
    (fun d _ => few_forecast_slot w T d)
  refine (h₀.join h₁).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _) ?_
  rintro _ ⟨⟨d,e⟩,rfl⟩
  by_cases hd : d ∈ L
  · exact Or.inr ⟨d,hd,e,rfl⟩
  left
  ext i
  have h : send g c (w i).1 (w i).2.1 (d,e) ∉ T i := by
    intro he
    apply hd
    exact mem_biUnion.mpr ⟨i,mem_univ _,refmem he (by simp [send,refs])⟩
  simp [U,forecast,h]

def scripts (i : Y) := (w i).2.2

def dev (i : Y) (x : H × Word g c k q) :=
  ¬ (hit (trial (w i) x) (T i) ↔ none ∈ T i)

def printBits (h : H) (z : Word g c k q) := pat (dev w T) (h,z)

theorem zone_match {e : Tag I B} {h : H} (z : Word g c k q) (he : h ∈ labelOf c e) :
    printBits w T h z ∩ zone (scripts w) z e =
      forecast w T e ∩ zone (scripts w) z e := by
  ext i
  rw [mem_inter,mem_inter]
  apply and_congr_left
  intro hi
  obtain ⟨hne,hw⟩ := mem_zone.mp hi
  change z ≠ (w i).2.2 at hne
  have hn := (nominee_eq hne h e).mpr ⟨he,hw⟩
  simp only [printBits,pat_mem,dev,trial,ite_eq_right hne,hn,Option.elim,hit_some,
    forecast,mem_filter,mem_univ,true_and]

theorem dev_against {h : H} {z : Word g c k q} {i : Y}
    (hi : i ∈ printBits w T h z) {s : Frame g c k} (hs : z s ≠ scripts w i s) :
    ∃ e ∈ s.val, h ∈ labelOf c e ∧ i ∈ zone (scripts w) z e := by
  have hh := pat_mem.mp hi
  obtain ⟨e,he,hw,_,hl⟩ := (trial_nondefault (o := (w i).1) (p := (w i).2.1)
    (a := scripts w i) s hs (T i) h).mp hh
  exact ⟨e,he,hl,mem_zone.mpr ⟨fun h' => hs (congrFun h' s),hw⟩⟩

end Vote
end

-- Outside one possible slice, light traces are sparse on one of two fixed sets.
noncomputable section
open Classical Finset
namespace Vote

variable {Y U V : Type} [Fintype Y]
variable {b t : ℕ}

def freq (a : Y → U → V) (s : U) := fiber (fun i => a i s)

def light (a : Y → U → V) (t : ℕ) (z : U → V) (P : Finset Y) :=
  ∀ s, (P \ freq a s (z s)).card ≤ t

theorem few_light [Nonempty V] (a : Y → U → V) (D : (U → V) → Finset Y → Prop)
    (hD : ∀ z, Few b (D z)) (hm : 64*t ≤ Fintype.card Y) :
    Few (b + 2 * 2^(Fintype.card Y-t))
      fun P => ∃ z, D z P ∧ light a t z P := by
  let n := Fintype.card Y
  have hr : ∀ s u, 8*t ≤ (freq a s u).card →
      Few (2^(n-t)) (fun P => (P ∩ freq a s u).card ≤ t) :=
    fun s u hu => thin_bits _ (by omega : 5*t ≤ (freq a s u).card) le_rfl
  have differ : ∀ z P, light a t z P → ∀ s u, z s ≠ u → (P ∩ freq a s u).card ≤ t := by
    intro z P hv s u hu
    apply le_trans _ (hv s)
    apply card_le_card
    intro i hi
    obtain ⟨hip,hif⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨hip, fun hc => hu (((mem_fiber (f := fun j => a j s)).mp hc).symm.trans ((mem_fiber (f := fun j => a j s)).mp hif))⟩
  by_cases h₂ : ∃ s u v, 8*t ≤ (freq a s u).card ∧ 8*t ≤ (freq a s v).card ∧ u ≠ v
  · obtain ⟨s,u,v,hu,hv,hne⟩ := h₂
    refine ((hr s u hu).join (hr s v hv)).mono ?_ ?_
    · rw [two_mul]
      exact Nat.le_add_left ..
    · rintro P ⟨z,_,hl⟩
      by_cases h : z s = u
      · exact Or.inr (differ z P hl s v (h ▸ hne : z s ≠ v))
      · exact Or.inl (differ z P hl s u h)
  have hs : ∀ s, ∃ w : V, ∀ v, 8*t ≤ (freq a s v).card → w = v := by
    intro s
    by_cases he : ∃ u, 8*t ≤ (freq a s u).card
    · obtain ⟨u,hu⟩ := he
      exact ⟨u,fun v hv => by_contra fun hn => h₂ ⟨s,u,v,hu,hv,hn⟩⟩
    · exact ⟨Classical.arbitrary V,fun v hv => (he ⟨v,hv⟩).elim⟩
  choose w hw using hs
  have ht := thin_total (Y := Y) (by omega : 5*(9*t) ≤ Fintype.card Y) (by omega : t ≤ 9*t)
  refine ((hD w).join ht).mono ?_ ?_
  · rw [two_mul]
    exact Nat.add_le_add_left (Nat.le_add_right ..) b
  rintro P ⟨z,hz,hl⟩
  by_cases he : z = w
  · exact Or.inl (he ▸ hz)
  right
  obtain ⟨s,hs⟩ := Function.ne_iff.mp he
  have hlow : (freq a s (z s)).card < 8*t := lt_of_not_ge fun hu => hs (hw s _ hu).symm
  have hle : P ⊆ P \ freq a s (z s) ∪ freq a s (z s) := by
    intro i hi
    by_cases hf : i ∈ freq a s (z s)
    · exact mem_union.mpr (Or.inr hf)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hi,hf⟩))
  have h₁ := (card_le_card hle).trans (card_union_le ..)
  have h₃ := hl s
  omega

end Vote
end

-- In a heavy zone at least t bits are forced; zone and forecast costs are polynomial.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B Y : Type} [AddCommGroup B] [Fintype Y]
variable {g : Game H I O} {c : Set H ≃ B} {k q t : ℕ}
variable [LinearOrder B]
variable (w : Y → Rnd g c k q) (T : Y → Finset (Slot I))

def heavy (t : ℕ) (h : H) (z : Word g c k q) : Prop :=
  ∃ e, h ∈ labelOf c e ∧ t ≤ (zone (scripts w) z e).card

theorem not_heavy_light {h : H} {z : Word g c k q}
    (hb : ¬ heavy w t h z) :
    light (scripts w) t z (printBits w T h z) := by
  intro s
  let L := printBits w T h z \ freq (scripts w) s (z s)
  have hL : ∀ i ∈ L, ∃ e ∈ s.val, h ∈ labelOf c e ∧ i ∈ zone (scripts w) z e := by
    intro i hi
    obtain ⟨hp,hf⟩ := mem_sdiff.mp hi
    apply dev_against w T hp
    intro hs
    exact hf ((mem_fiber (f := fun j => scripts w j s)).mpr hs.symm)
  by_cases he : L.Nonempty
  · obtain ⟨i,hi⟩ := he
    obtain ⟨e,he,hl,_⟩ := hL i hi
    have hs : L ⊆ zone (scripts w) z e := by
      intro j hj
      obtain ⟨e',he',hl',hz⟩ := hL j hj
      rwa [frame_unique s he he' hl hl']
    exact (card_le_card hs).trans (le_of_not_gt fun hgt => hb ⟨e,hl,hgt.le⟩)
  change L.card ≤ t
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _

def heavyCost (m k : ℕ) := zonesCost m k * forecastCost m k

theorem few_heavy (ht : 0 < t) (hT : ∀ i, (T i).card ≤ k) :
    Few (heavyCost (Fintype.card Y) k * 2^(Fintype.card Y-t)) fun P =>
      ∃ h z, heavy w t h z ∧ printBits w T h z = P := by
  let n := Fintype.card Y
  let u := 2^(n-t)
  let R := fun S P => ∃ F, (∃ e, forecast w T e = F) ∧ P ∩ S = F ∩ S
  let J := fun S : Finset Y => t ≤ S.card ∧ ∃ z e, zone (scripts w) z e = S
  have hJ : Few (zonesCost n k) J :=
    (few_zones (scripts w)).cover fun S h =>
      ⟨card_pos.mp (ht.trans_le h.1),h.2⟩
  have hR : ∀ S, J S → Few (forecastCost n k * u) (R S) := by
    intro S hS
    exact (few_forecasts w T hT).collect (fun F P => P ∩ S = F ∩ S)
      (fun F _ => fixed_bits S (F ∩ S) hS.1)
  unfold heavyCost
  rw [mul_assoc]
  refine (hJ.collect R hR).cover ?_
  rintro _ ⟨h,z,⟨e,he,hc⟩,rfl⟩
  exact ⟨_,⟨hc,z,e,rfl⟩,_,⟨e,rfl⟩,zone_match w T z he⟩

end Vote
end

-- Merge the counts after comparing bits to the default output of each column.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O B Y : Type} [AddCommGroup B] [Fintype Y]
variable {g : Game H I O} {c : Set H ≃ B} {k q t : ℕ}
variable [LinearOrder B]
variable (w : Y → Rnd g c k q) (T : Y → Finset (Slot I))
variable {b m : ℕ}

theorem merge_print [NeZero q] (ht : 0 < t) (hm : 64*t ≤ Fintype.card Y)
    (hT : ∀ i, (T i).card ≤ k)
    (hB : ∀ z, Few b fun P => ∃ h, printBits w T h z = P) :
    Few (b + (2 + heavyCost (Fintype.card Y) k) * 2^(Fintype.card Y-t))
      fun P => ∃ x, True ∧ pat (dev w T) x = P := by
  have hl := few_light (scripts w) (fun z P => ∃ h, printBits w T h z = P) hB hm
  rw [add_mul, ← add_assoc]
  refine (hl.join (few_heavy w T ht hT)).cover ?_
  rintro _ ⟨⟨h,z⟩,_,rfl⟩
  by_cases hb : heavy w t h z
  · exact Or.inr ⟨h,z,hb,rfl⟩
  exact Or.inl ⟨z,⟨h,rfl⟩,not_heavy_light w T hb⟩

variable [Fintype H] [Fintype B] [Fintype I]

theorem slice_print (w : Fin m → Rnd g c k q) (T : Fin m → Finset (Slot I))
    (hT : ∀ i, (T i).card ≤ k) (hB : g.bound k m b) (z : Word g c k q) :
    Few b fun P => ∃ h, printBits w T h z = P := by
  have hdev : ∀ i, (advance g c k q).col k (dev w T i) := by
    intro i
    refine ⟨w i,T i,none ∉ T i,hT i,fun x => ?_⟩
    change (¬ (hit (trial (w i) x) (T i) ↔ none ∈ T i)) ↔
      (hit (trial (w i) x) (T i) ↔ none ∉ T i)
    tauto
  let f := fun i h => dev w T i (h,z)
  have hc : (univ.image (pat f)).card ≤ b := hB f (fun i => col_slice _ z (hdev i))
  refine ⟨_,hc,?_⟩
  rintro _ ⟨h,rfl⟩
  exact mem_image_of_mem (pat f) (mem_univ h)

def extraCost (m k t : ℕ) := (2 + heavyCost m k) * 2^(m-t)

omit [Fintype I] [Fintype B] [Fintype H] in
theorem compare_bits (f : Y → H × Word g c k q → Prop) (v : Y → Prop)
    (hf : ∀ i x, f i x ↔ (hit (trial (w i) x) (T i) ↔ v i)) (x y : H × Word g c k q)
    (he : pat (dev w T) x = pat (dev w T) y) : pat f x = pat f y := by
  ext i
  have h : i ∈ pat (dev w T) x ↔ i ∈ pat (dev w T) y := by rw [he]
  rw [pat_mem,pat_mem,dev,dev] at h
  rw [pat_mem,pat_mem,hf,hf]
  tauto

theorem advance_bound [NeZero q] (c : Set H ≃ B) (ht : 0 < t) (hm : 64*t ≤ m)
    (hB : g.bound k m b) : (advance g c k q).bound k m (b + extraCost m k t) := by
  intro f hf
  unfold Game.col at hf
  choose w T v hT hv using hf
  have hu := merge_print w T ht (by simpa using hm) hT
    (slice_print w T hT hB)
  rw [Fintype.card_fin] at hu
  have hf' : Few (b + extraCost m k t) fun P => ∃ x, True ∧ pat f x = P :=
    hu.factors (fun a _ b _ => compare_bits w T f v hv a b)
  apply Few.card
  refine hf'.cover ?_
  intro P hp
  obtain ⟨x,_,hx⟩ := mem_image.mp hp
  exact ⟨x,trivial,hx⟩

end Vote
end

-- Iterate the construction. Choose the alphabet only after fixing the slot count.
noncomputable section
open Classical Finset
namespace Vote

def slots : ℕ → ℕ
  | 0 => 0
  | j+1 => slots j * 4 + 1

def density : ℕ → ℕ
  | 0 => 1
  | j+1 => density j * 2^(slots j)

def seed : Game Unit Empty Unit where
  target _ := ()
  test _ _ := none
  spec := by simp
  good := univ

theorem seed_bound (k m : ℕ) : seed.bound k m 1 := by
  intro f _
  exact card_image_le.trans (by simp)

def hasGame (t q j k : ℕ) : Prop :=
  ∃ (H I O : Type) (_h : Fintype H) (_i : Fintype I) (_o : Fintype O) (g : Game H I O),
      Nonempty O ∧ Fintype.card I = slots j ∧
      Fintype.card O ≤ density j * g.good.card ∧
      g.privateAt q j ∧ g.bound k (64*t) (1+j*extraCost (64*t) k t)

theorem build_more {H I O B : Type} [Fintype H] [Fintype I] [Fintype O] [Nonempty O]
    [AddCommGroup B] [LinearOrder B] [Fintype B] (c : Set H ≃ B)
    {t q j k : ℕ} [NeZero q] (ht : 0 < t) (hj : j < k) {g : Game H I O}
    (hi : Fintype.card I = slots j) (hd : Fintype.card O ≤ density j * g.good.card)
    (hp : g.privateAt q j) (hb : g.bound k (64*t) (1+j*extraCost (64*t) k t)) :
    hasGame t q (j+1) k := by
  refine ⟨H × Word g c k q,Slot I,Rnd g c k q,
    inferInstance,inferInstance,inferInstance,advance g c k q,
    inferInstance, ?_,?_,private_next (c := c) (k := k) hp hj,?_⟩
  · simp only [Slot,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,hi,slots]
  · rw [density,← hi]
    exact dense_advance c k q _ hd
  · rw [Nat.succ_mul j, ← add_assoc]
    exact advance_bound c ht le_rfl hb

theorem build {t q : ℕ} [NeZero q] (ht : 0 < t) (j k : ℕ) (hj : j ≤ k) :
    hasGame t q j k := by
  induction j with
  | zero =>
    refine ⟨Unit,Empty,Unit,inferInstance,inferInstance,inferInstance,seed,
      inferInstance,rfl,?_,?_,?_⟩
    · simp [seed,density]
    · intro T hT
      omega
    · simpa using seed_bound k (64*t)
  | succ j ih =>
    obtain ⟨H,I,O,instH,instI,instO,g,hne,hi,hd,hp,hb⟩ := ih (by omega)
    let B := Fin (Fintype.card (Set H))
    let _ne : NeZero (Fintype.card (Set H)) := ⟨Fintype.card_pos.ne'⟩
    let c : Set H ≃ B := Fintype.equivFin _
    exact build_more c ht hj hi hd hp hb

end Vote
end

-- The polynomial losses fit inside the exponential savings.
noncomputable section
open Classical Finset
namespace Vote

open Filter

def polySize (f : ℕ → ℕ) : Prop := ∃ C r : ℕ, ∀ n, 1 ≤ n → f n ≤ C*n^r

theorem polySize.id : polySize (fun n => n) :=
  ⟨1,1,by simp⟩

theorem polySize.const (C : ℕ) : polySize (fun _ => C) :=
  ⟨C,0,by simp⟩

variable {f g : ℕ → ℕ}

theorem polySize.add (hf : polySize f) (hg : polySize g) :
    polySize (fun n => f n + g n) := by
  obtain ⟨C,r,hf⟩ := hf
  obtain ⟨D,s,hg⟩ := hg
  refine ⟨C+D,r+s,?_⟩
  intro n hn
  rw [add_mul]
  exact Nat.add_le_add ((hf n hn).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hn (Nat.le_add_right ..))))
    ((hg n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_add_left ..))))

theorem polySize.mul (hf : polySize f) (hg : polySize g) :
    polySize (fun n => f n * g n) := by
  obtain ⟨C,r,hf⟩ := hf
  obtain ⟨D,s,hg⟩ := hg
  refine ⟨C*D,r+s,?_⟩
  intro n hn
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (hf n hn) (hg n hn)

theorem polySize.beaten (hf : polySize f) : ∃ t, 0 < t ∧ f t < 2^t := by
  obtain ⟨C,r,hf⟩ := hf
  have h := (tendsto_pow_const_div_const_pow_of_one_lt r (by norm_num : (1:ℝ) < 2)).const_mul
    (C : ℝ)
  rw [mul_zero] at h
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1)))).exists
  change (C:ℝ) * ((t:ℝ)^r / 2^t) < 1 at he
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at he
  exact ⟨t,ht,(hf t ht).trans_lt (by exact_mod_cast he)⟩

def orderNeeded (A m : ℕ) := 2*(A*m)+2

theorem small_bound (A : ℕ) :
    ∃ t, 0 < t ∧ 1 + orderNeeded A (64*t) *
      extraCost (64*t) (orderNeeded A (64*t)) t < 2^(64*t) := by
  let k := fun t => orderNeeded A (64*t)
  have h : polySize (fun t => 1 + k t * (2 + heavyCost (64*t) (k t))) := by
    unfold heavyCost zonesCost forecastCost signsCost lineCost k orderNeeded
    repeat' first | exact polySize.id | exact polySize.const _ | apply polySize.add |
      apply polySize.mul
  obtain ⟨t,ht,hcost⟩ := h.beaten
  refine ⟨t,ht,?_⟩
  have he : 2^t * 2^(64*t-t) = (2:ℕ)^(64*t) := by
    rw [← pow_add, show t+(64*t-t) = 64*t by omega]
  refine lt_of_le_of_lt ?_ ((Nat.mul_lt_mul_of_pos_right hcost
    (show 0 < 2^(64*t-t) by positivity)).trans_eq he)
  rw [add_mul,one_mul,mul_assoc]
  exact Nat.add_le_add_right (show 0 < 2^(64*t-t) by positivity) _

end Vote
end

-- Use co-occurring pairs as the domain, and use the rows as the concept class.
noncomputable section
open Classical Finset
namespace Vote

variable {H I O : Type} (g : Game H I O)

def pairView (o : O) (p : I × I) : Set H :=
  g.view o p.1 ∪ g.view o p.2

abbrev Point := {x : Set H // ∃ o p, x = pairView g o p}

def probe (o : O) (p : I × I) : Point g := ⟨pairView g o p, o,p,rfl⟩

def code (h : H) (x : Point g) : Bool := decide (h ∈ x.val)

def family : Set (Point g → Bool) := Set.range (code g)

theorem code_iff (h : H) (o : O) (p : I × I) :
    code g h (probe g o p) = true ↔
      g.test o h = some p.1 ∨ g.test o h = some p.2 := by
  simp [code,probe,pairView,Game.view]

theorem code_col {k : ℕ} (hk : 2 ≤ k) (x : Point g) :
    g.col k (fun h => code g h x = true) := by
  obtain ⟨x,o,p,rfl⟩ := x
  refine ⟨o,{p.1,p.2},True,?_,?_⟩
  · exact (card_insert_le ..).trans (by simp;omega)
  · intro h
    change code g h (probe g o p) = true ↔ _
    rw [code_iff]
    simp [hit,or_and_right,exists_or]

theorem identified (o : O) (h : H) (he : code g (g.target o) = code g h) :
    h = g.target o := by
  have h₀ := (g.spec o (g.target o)).mpr rfl
  apply (g.spec o h).mp
  cases ht : g.test o h with
  | none => rfl
  | some i =>
    have hp := (code_iff g h o (i,i)).mpr (Or.inl ht)
    rw [← he,code_iff,h₀] at hp
    simp at hp

def VC (X : Type) (C : Set (X → Bool)) (m : ℕ) :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ C, ∀ x ∈ D, h x = f x) → D.card ≤ m

theorem vc_bound [Fintype H] {m k b : ℕ} (hk : 2 ≤ k) (hB : g.bound k m b)
    (hb : b < 2^m) : VC (Point g) (family g) m := by
  intro D hs
  by_contra! h
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card D by simpa using h.le)
  let x := fun i => (u i).val
  have hx : Function.Injective x := fun _ _ he => u.injective (Subtype.ext he)
  let f := fun i h => code g h (x i) = true
  have hc := hB f (fun i => code_col g hk (x i))
  have hall : univ ⊆ univ.image (pat f) := by
    intro P _
    let l := fun y : Point g => decide (y ∈ P.image x)
    obtain ⟨v,⟨h,rfl⟩,hv⟩ := hs l
    refine mem_image.mpr ⟨h,mem_univ _,?_⟩
    ext i
    rw [pat_mem]
    change code g h (x i) = true ↔ i ∈ P
    rw [hv (x i) (u i).property]
    simp [l,hx.eq_iff]
  have hle := (card_le_card hall).trans hc
  simp only [card_univ,Fintype.card_finset,Fintype.card_fin] at hle
  exact hb.not_ge hle

end Vote
end

-- Pairwise simultaneous errors are incompatible with a vote of this size.
noncomputable section
open Classical Finset
namespace Vote

theorem excess_mass {Y Z : Type} (L : Finset Y) (w : Y → ℝ)
    (e : Z → Y → Bool)
    (h5 : (L.filter fun x => 0 < w x).card ≤ 5)
    (hw : ∀ x ∈ L, 0 ≤ w x) (hs : ∑ x ∈ L, w x = 1)
    (hv : ∀ z, (3:ℝ)/4 ≤ ∑ x ∈ L, if e z x = false then w x else 0)
    (herr : ∀ x ∈ L, 0 < w x → ∀ y ∈ L, 0 < w y → ∃ z, e z x = true ∧ e z y = true) :
    False := by
  let A := L.filter fun x => 0 < w x
  have ht : ∑ x ∈ A, w x = 1 :=
    (sum_filter_of_ne (fun x hx h => lt_of_le_of_ne (hw x hx) (Ne.symm h))).trans hs
  have ha : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨x,hx,hmax⟩ := exists_max_image A w ha
  obtain ⟨hxl,hxp⟩ := mem_filter.mp hx
  let E := fun z => L.filter fun i => ¬ e z i = false
  have hle : ∀ z, ∑ i ∈ E z, w i ≤ 1/4 := by
    intro z
    have h := sum_filter_add_sum_filter_not L (fun i => e z i = false) w
    rw [sum_filter, hs] at h
    unfold E
    linarith [hv z]
  have hn : ∀ z, ∀ i ∈ E z, 0 ≤ w i := fun _ i hi => hw i (mem_filter.mp hi).1
  have hu : w x ≤ 1/4 := by
    obtain ⟨z,hz,_⟩ := herr x hxl hxp x hxl hxp
    exact (single_le_sum (hn z) (show x ∈ E z from
      mem_filter.mpr ⟨hxl,by simp [hz]⟩)).trans (hle z)
  have hb : (1:ℝ)/5 ≤ w x := by
    have h := sum_le_card_nsmul A w (w x) hmax
    rw [ht,nsmul_eq_mul] at h
    have hc : (A.card:ℝ) ≤ 5 := by exact_mod_cast h5
    linarith [mul_le_mul_of_nonneg_right hc hxp.le]
  have hsmall : ∀ y ∈ A.erase x, w y ≤ 1/20 := by
    intro y hy
    obtain ⟨hne,hya⟩ := mem_erase.mp hy
    obtain ⟨hyl,hyp⟩ := mem_filter.mp hya
    obtain ⟨z,hzx,hzy⟩ := herr x hxl hxp y hyl hyp
    have hsub : ({y,x} : Finset Y) ⊆ E z := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_filter.mpr ⟨hyl,by simp [hzy]⟩
      · rw [mem_singleton.mp hi]
        exact mem_filter.mpr ⟨hxl,by simp [hzx]⟩
    have h := (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hn z i hi)).trans (hle z)
    rw [sum_pair hne] at h
    linarith
  have h := sum_le_card_nsmul _ _ _ hsmall
  rw [nsmul_eq_mul] at h
  have hc : ((A.erase x).card:ℝ) ≤ 5 := by exact_mod_cast card_erase_le.trans h5
  rw [← sum_erase_add _ _ hx] at ht
  linarith

end Vote
end

-- The ballot of all negative labels forces exact recovery by one representative.
noncomputable section
open Classical Finset
namespace Vote

def labeled {X : Type} (D P : Finset X) (h : X → Bool) :=
  ∀ x ∈ D, (h x = true ↔ x ∈ P)

def realizes (X : Type) (C : Set (X → Bool)) (S : Finset (X × Bool)) :=
  ∃ h ∈ C, ∀ x b, (x,b) ∈ S → h x = b

def five (X : Type) (C : Set (X → Bool)) (n : ℕ) :=
  ∃ R : Finset X → Finset X → X → Bool,
    (∀ D P, P ⊆ D → (∃ h ∈ C, labeled D P h) → R D P ∈ C ∧ labeled D P (R D P)) ∧
    ∀ S, realizes X C S →
      ∃ K : Finset (X × Bool), K ⊆ S ∧ K.card ≤ n ∧
        let D := K.image Prod.fst
        ∃ w : Finset X → ℝ,
          (D.powerset.filter (fun P => 0 < w P)).card ≤ 5 ∧
          (∀ P ∈ D.powerset, 0 ≤ w P) ∧ (∑ P ∈ D.powerset, w P) = 1 ∧
          (∀ P ∈ D.powerset, 0 < w P → ∃ h ∈ C, labeled D P h) ∧
          ∀ x b, (x,b) ∈ S →
            (3:ℝ)/4 ≤ ∑ P ∈ D.powerset, if R D P x = b then w P else 0

variable {H I O : Type} (g : Game H I O) [Fintype I]

def ballot (o : O) : Finset (Point g × Bool) :=
  univ.image fun p => (probe g o p,false)

theorem ballot_real (o : O) : realizes (Point g) (family g) (ballot g o) := by
  refine ⟨code g (g.target o),⟨_,rfl⟩,?_⟩
  intro x b hx
  obtain ⟨p,_,he⟩ := mem_image.mp hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [Bool.eq_false_iff]
  simp [code_iff, (g.spec o (g.target o)).mpr rfl]

def smaller (n : ℕ) :=
  ∃ R : Finset (Point g) → Finset (Point g) → Point g → Bool,
    ∀ o, ∃ D P, D ⊆ univ.image (probe g o) ∧ D.card ≤ n ∧ P ⊆ D ∧
      R D P = code g (g.target o)

theorem five_smaller {n : ℕ} (hv : five (Point g) (family g) n) : smaller g n := by
  obtain ⟨R,hR,hv⟩ := hv
  refine ⟨R,fun o => ?_⟩
  obtain ⟨K,hK,hkn,w,h5,hw,hs,hr,hm⟩ := hv _ (ballot_real g o)
  let D := @Finset.image _ _ (Classical.typeDecidableEq _) Prod.fst K
  have hD : D ⊆ univ.image (probe g o) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (@mem_image _ _ (Classical.typeDecidableEq _) _ _ _).mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hK hy)
    exact mem_image_of_mem _ hp
  have hd : D.card ≤ n := (@card_image_le _ _ K Prod.fst
    (Classical.typeDecidableEq _)).trans hkn
  by_contra hn
  have hmiss : ∀ P ∈ D.powerset, 0 < w P →
      ∃ i, ∀ p : I × I, (p.1 = i ∨ p.2 = i) → R D P (probe g o p) = true := by
    intro P hp hpos
    have hsub := mem_powerset.mp hp
    obtain ⟨h,hh⟩ := (hR D P hsub (hr P hp hpos)).1
    cases ht : g.test o h with
    | none =>
      have hhe := (g.spec o h).mp ht
      exact (hn ⟨D,P,hD,hd,hsub,by rw [←hh,hhe]⟩).elim
    | some i =>
      refine ⟨i,?_⟩
      intro p hi
      rw [← hh,code_iff,ht]
      simpa [eq_comm] using hi
  apply excess_mass D.powerset w (fun p P => R D P (probe g o p)) h5 hw hs
  · exact fun p => hm _ _ (mem_image.mpr ⟨p,mem_univ _,rfl⟩)
  · intro P hp hpos Q hq hqpos
    obtain ⟨i,hi⟩ := hmiss P hp hpos
    obtain ⟨j,hj⟩ := hmiss Q hq hqpos
    exact ⟨(i,j),hi (i,j) (Or.inl rfl),hj (i,j) (Or.inr rfl)⟩

end Vote
end

-- A compressed sample is described by pairs and a subset of those pairs.
noncomputable section
open Classical Finset
namespace Vote

theorem small_subimage {X Y : Type} [Fintype Y] [DecidableEq X]
    {D : Finset X} {f : Y → X} (h : D ⊆ univ.image f) :
    ∃ S : Finset Y, S.card ≤ D.card ∧ S.image f = D := by
  have he : ∀ d : D, ∃ y : Y, f y = d.val := by
    intro d
    obtain ⟨y,_,hy⟩ := mem_image.mp (h d.property)
    exact ⟨y,hy⟩
  choose v hv using he
  refine ⟨univ.image v,card_image_le.trans (by simp),?_⟩
  rw [image_image]
  ext x
  simp only [mem_image,Function.comp_apply,hv,mem_univ,true_and]
  exact ⟨fun ⟨d,hx⟩ => hx ▸ d.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩

variable {H I O : Type} (g : Game H I O)

abbrev Transcript (I : Type) := Finset (I × I) × Finset (I × I)
abbrev Decoder := Finset (Point g) → Finset (Point g) → Point g → Bool

def supportOf (C : Finset (I × I)) : Finset I := C.image Prod.fst ∪ C.image Prod.snd

theorem supportOf_size (C : Finset (I × I)) : (supportOf C).card ≤ 2*C.card := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

def decoded (R : Decoder g) (p : Transcript I) (o : O) :=
  R (p.1.image (probe g o)) (p.2.image (probe g o))

theorem decoding_eq (R : Decoder g) (p : Transcript I)
    (hp : p.2 ⊆ p.1) (o o' : O) (he : ∀ i ∈ supportOf p.1, g.view o i = g.view o' i) :
    decoded g R p o = decoded g R p o' := by
  have ht : ∀ C ⊆ p.1, C.image (probe g o) = C.image (probe g o') := by
    intro C hC
    apply image_congr
    intro u hu
    apply Subtype.ext
    change pairView g o u = pairView g o' u
    have hv := hC hu
    unfold pairView
    rw [he _ (mem_union.mpr (Or.inl (mem_image_of_mem Prod.fst hv))),
      he _ (mem_union.mpr (Or.inr (mem_image_of_mem Prod.snd hv)))]
  unfold decoded
  rw [ht p.1 (Subset.refl _),ht p.2 hp]

def winners (n : ℕ) (R : Decoder g) (p : Transcript I) : Finset O :=
  g.good.filter (fun o => p.1.card ≤ n ∧ p.2 ⊆ p.1 ∧ decoded g R p o = code g (g.target o))

theorem winners_private [Fintype O] {n j q : ℕ} (hp : g.privateAt q j) (hj : 2*n < j)
    (R : Decoder g) (p : Transcript I) : q * (winners g n R p).card ≤ Fintype.card O := by
  by_cases hc : p.1.card ≤ n
  · refine hp (supportOf p.1) ((supportOf_size _).trans_lt (by omega))
      (winners g n R p) (filter_subset ..) ?_
    intro o ho o' ho' he
    obtain ⟨_,_,hsub,hde⟩ := mem_filter.mp ho
    have hde' := (mem_filter.mp ho').2.2.2
    exact (identified g o _ (hde.symm.trans ((decoding_eq g R p hsub o o' he).trans hde'))).symm
  simp [winners,hc]

theorem winners_cover [Fintype I] {n : ℕ} (hs : smaller g n) :
    ∃ R, g.good ⊆ univ.biUnion (winners g n R) := by
  obtain ⟨R,hR⟩ := hs
  refine ⟨R,?_⟩
  intro o ho
  obtain ⟨D,P,hD,hd,hP,he⟩ := hR o
  obtain ⟨S,hS,hs⟩ := small_subimage hD
  rw [← hs] at hP
  obtain ⟨J,hJ,hj⟩ := subset_image_iff.mp hP
  refine mem_biUnion.mpr ⟨(S,J),mem_univ _,mem_filter.mpr ⟨ho,hS.trans hd,hJ,?_⟩⟩
  change R (S.image (probe g o)) (J.image (probe g o)) = _
  rwa [hs,hj]

end Vote
end

-- Sum the guessing bounds over all possible transcripts.
noncomputable section
open Classical Finset
namespace Vote

def transcripts (m : ℕ) := 2^(m*m) * 2^(m*m)

theorem impossible {H I O : Type} [Fintype I] [Fintype O] [Nonempty O]
    {g : Game H I O} {n j q d : ℕ}
    (hp : g.privateAt q j) (hj : 2*n < j)
    (hd : Fintype.card O ≤ d * g.good.card)
    (hq : transcripts (Fintype.card I) * d < q) : ¬ smaller g n := by
  intro hs
  obtain ⟨R,hR⟩ := winners_cover g hs
  have hc : Fintype.card (Transcript I) = transcripts (Fintype.card I) := by
    simp [Transcript,transcripts]
  have hcount : q * g.good.card ≤ transcripts (Fintype.card I) * Fintype.card O := by
    calc
      _ ≤ q * ∑ p, (winners g n R p).card :=
        Nat.mul_le_mul_left q ((card_le_card hR).trans card_biUnion_le)
      _ = ∑ p, q * (winners g n R p).card := mul_sum ..
      _ ≤ ∑ _p : Transcript I, Fintype.card O :=
        sum_le_sum (fun p _ => winners_private g hp hj R p)
      _ = _ := by simp [hc]
  have hpos : 0 < g.good.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hd)
  apply (Nat.mul_lt_mul_of_pos_right hq hpos).not_ge
  rw [mul_assoc]
  exact hcount.trans (Nat.mul_le_mul_left _ hd)

theorem counterexample (A : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (C : Set (X → Bool)) (m : ℕ),
     0 < m ∧ VC X C m ∧ ¬ five X C (A*m) := by
  obtain ⟨t,ht,hb⟩ := small_bound A
  let m := 64*t
  let k := orderNeeded A m
  let q := transcripts (slots k)*density k+1
  let _hq : NeZero q := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨H,I,O,instH,instI,instO,g,hne,hi,hd,hp,hB⟩ := build (q := q) ht k k le_rfl
  have hk : 2 ≤ k := by unfold k orderNeeded; omega
  refine ⟨Point g,inferInstance,family g,m,by unfold m; positivity,vc_bound g hk hB hb,?_⟩
  intro hv
  refine impossible hp (by unfold k orderNeeded; omega : 2*(A*m) < k) hd ?_
    (five_smaller g hv)
  rw [hi]
  exact Nat.lt_succ_self _

end Vote
end

theorem Conjectures.Cuts.Refute5891509aab1f4cfbd21b5e10 : ¬ (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let label := fun {X : Type} (D P : Finset X) (h : X → Bool) =>
    ∀ x ∈ D, (h x = true ↔ x ∈ P)
  exact ∃ A : ℕ, ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d : ℕ),
    0 < d → vc X H d →
    ∃ R : Finset X → Finset X → X → Bool,
      (∀ D P, P ⊆ D → (∃ h ∈ H, label D P h) → R D P ∈ H ∧ label D P (R D P)) ∧
      ∀ S, real X H S →
        ∃ K : Finset (X × Bool), K ⊆ S ∧ K.card ≤ A*d ∧
          let D := K.image Prod.fst
          ∃ w : Finset X → ℝ,
            (D.powerset.filter (fun P => 0 < w P)).card ≤ 5 ∧
            (∀ P ∈ D.powerset, 0 ≤ w P) ∧ (∑ P ∈ D.powerset, w P) = 1 ∧
            (∀ P ∈ D.powerset, 0 < w P → ∃ h ∈ H, label D P h) ∧
            ∀ x b, (x,b) ∈ S →
              (3:ℝ)/4 ≤ ∑ P ∈ D.powerset, if R D P x = b then w P else 0) := by
  rintro ⟨A,hA⟩
  obtain ⟨X,instX,C,m,hpos,hvc,hnot⟩ := Vote.counterexample A
  exact hnot (hA X C m hpos hvc)
