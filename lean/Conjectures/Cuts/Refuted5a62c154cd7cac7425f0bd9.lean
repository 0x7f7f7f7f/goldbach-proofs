import Mathlib

/-!
Counterexample to two-anchor pair hitting.

The point class answers the lower and upper comparisons on two axes. There are
six copies of each comparison. Boundary rows can distinguish copies, without
shattering triples. A separate, disjoint copy of the class defeats the empty
message. All counting is finite.
-/
namespace TwoAnchorCounter
open Finset

abbrev Point := Bool → ℕ
abbrev Clone := Bool × Fin 3

structure Test (n : ℕ) where
  axis : Bool
  side : Bool
  bound : Fin (n+1)
  deriving DecidableEq, Fintype

abbrev Col (n : ℕ) := Bool × Test n × Clone
abbrev Obs (n : ℕ) := Col n × Bool

variable {n : ℕ}

-- False denotes a lower bound, true denotes an upper bound.
def compareAt (s : Bool) (t x : ℕ) : Bool :=
  if s then decide (x ≤ t) else decide (t ≤ x)

def mask (e : Bool) (i : Fin 3) (c : Clone) : Bool :=
  decide (c.1 ≠ e ∨ c.2 = i)

def corner (a : Test n) (e : Bool) : Point :=
  fun b => if b = a.axis then a.bound.val else if e then n else 0

inductive Row (n : ℕ) where
  | dot (p : Point)
  | aux (a : Test n) (e : Bool) (i : Fin 3)

def pos : Row n → Point
  | .dot p => p
  | .aux a e _ => corner a e

def eval (r : Row n) (a : Test n) (c : Clone) : Bool :=
  match r with
  | .dot p => compareAt a.side a.bound.val (p a.axis)
  | .aux t e i =>
    if a = t then mask e i c else compareAt a.side a.bound.val (corner t e a.axis)

def valid (P : Finset Point) : Row n → Prop
  | .dot p => p ∈ P
  | .aux _ _ _ => True

def row (b : Bool) (r : Row n) (x : Col n) : Bool :=
  if x.1 = b then eval r x.2.1 x.2.2 else false

def family (n : ℕ) (P : Finset Point) : Set (Col n → Bool) :=
  {h | ∃ b r, valid P r ∧ h = row b r}

theorem dot_mem (b : Bool) {P : Finset Point} {p : Point} (hp : p ∈ P) :
    row b (.dot p) ∈ family n P := ⟨b,.dot p,hp,rfl⟩

theorem aux_mem (b : Bool) (P : Finset Point) (a : Test n) (e : Bool) (i : Fin 3) :
    row b (.aux a e i) ∈ family n P := ⟨b,.aux a e i,True.intro,rfl⟩

@[simp] theorem row_eq (b : Bool) (r : Row n) (a : Test n) (c : Clone) :
    row b r (b,a,c) = eval r a c := by simp [row]

theorem tag_eq {b : Bool} {r : Row n} {x : Col n} (h : row b r x = true) :
    x.1 = b := by
  by_contra hne
  simp [row,hne] at h

theorem aux_eq (a : Test n) (e : Bool) (i : Fin 3) (c : Clone) :
    eval (.aux a e i) a c = mask e i c := by simp [eval]

theorem aux_other {a t : Test n} (ha : a ≠ t) (e : Bool) (i : Fin 3) (c : Clone) :
    eval (.aux t e i) a c = compareAt a.side a.bound.val (corner t e a.axis) := by
  simp [eval,ha]

theorem eval_or_eq (r : Row n) (a : Test n) (c : Clone) :
    eval r a c = compareAt a.side a.bound.val (pos r a.axis) ∨
    pos r a.axis = a.bound.val := by
  cases r with
  | dot p => exact Or.inl rfl
  | aux t e i =>
    by_cases h : a = t
    · subst t; right; simp [pos,corner]
    · exact Or.inl (aux_other h e i c)

theorem eval_low (r : Row n) (a : Test n) (c : Clone) (h : eval r a c = a.side) :
    pos r a.axis ≤ a.bound.val := by
  rcases eval_or_eq r a c with he | he
  · rw [he] at h
    cases hs : a.side <;> simp [hs, compareAt] at h <;> omega
  · exact he.le

theorem eval_high (r : Row n) (a : Test n) (c : Clone) (h : eval r a c = (!a.side)) :
    a.bound.val ≤ pos r a.axis := by
  rcases eval_or_eq r a c with he | he
  · rw [he] at h
    cases hs : a.side <;> simp [hs, compareAt] at h <;> omega
  · exact he.ge

-- No two distinct tests on the same axis can realize all four patterns within
-- a component. At coincident thresholds the two opposite tests cannot both fail.
theorem axis_pair (a d : Test n) (c f : Clone) (hx : a.axis = d.axis) (hne : a ≠ d)
    (hall : ∀ u v : Bool, ∃ r : Row n, eval r a c = u ∧ eval r d f = v) : False := by
  rcases lt_trichotomy a.bound.val d.bound.val with hl | he | hr
  · obtain ⟨r,ha,hd⟩ := hall a.side (!d.side)
    have h₁ := eval_low r a c ha
    rw [hx] at h₁
    exact (not_lt_of_ge ((eval_high r d f hd).trans h₁)) hl
  · have hside : a.side ≠ d.side := by
      intro h
      exact hne (by cases a; cases d; simp_all [Fin.ext_iff])
    obtain ⟨r,ha,hd⟩ := hall false false
    have h0 : compareAt a.side a.bound.val (pos r a.axis) = true ∨
        compareAt d.side d.bound.val (pos r d.axis) = true := by
      rw [hx,he]
      cases h₁ : a.side <;> cases h₂ : d.side <;>
        simp [h₁,h₂,compareAt] at hside ⊢ <;> omega
    cases r with
    | dot p => simp [eval,pos] at ha hd h0; simp [ha,hd] at h0
    | aux t e i =>
      by_cases hat : a = t
      · subst t
        rw [aux_other (Ne.symm hne)] at hd
        simp [corner,hx,he,compareAt] at hd
      by_cases hdt : d = t
      · subst t
        rw [aux_other hne] at ha
        simp [corner,hx,he,compareAt] at ha
      rw [aux_other hat] at ha
      rw [aux_other hdt] at hd
      simp [pos,ha,hd] at h0
  · obtain ⟨r,ha,hd⟩ := hall (!a.side) d.side
    have h₁ := eval_high r a c ha
    rw [hx] at h₁
    exact (not_lt_of_ge (h₁.trans (eval_low r d f hd))) hr

theorem split_row {a : Test n} {c f : Clone} {r : Row n}
    (hc : eval r a c = false) (hf : eval r a f = true) :
    ∃ i, r = Row.aux a c.1 i := by
  cases r with
  | dot p => simp [eval] at hc hf; rw [hc] at hf; contradiction
  | aux t e i =>
    by_cases h : a = t
    · subst t
      rw [aux_eq] at hc
      simp [mask] at hc
      exact ⟨i,by rw [hc.1]⟩
    rw [aux_other h] at hc hf
    rw [hc] at hf
    contradiction

def Triple (G : Set (Col n → Bool)) (x y z : Col n) : Prop :=
  ∀ u v w : Bool, ∃ h ∈ G, h x = u ∧ h y = v ∧ h z = w

theorem Triple.rot {G : Set (Col n → Bool)} {x y z : Col n}
    (h : Triple G x y z) : Triple G y z x := by
  intro u v w
  obtain ⟨f,hf,hx,hy,hz⟩ := h w u v
  exact ⟨f,hf,hy,hz,hx⟩

theorem Triple.swap {G : Set (Col n → Bool)} {x y z : Col n}
    (h : Triple G x y z) : Triple G y x z := by
  intro u v w
  obtain ⟨f,hf,hx,hy,hz⟩ := h v u w
  exact ⟨f,hf,hy,hx,hz⟩

theorem same_test {P : Finset Point} {b : Bool} {a d : Test n} {c f g : Clone}
    (h : Triple (family n P) (b,a,c) (b,a,f) (b,d,g)) : False := by
  have get : ∀ v : Bool, ∃ i : Fin 3,
      eval (.aux a c.1 i) a c = false ∧ eval (.aux a c.1 i) a f = true ∧
      eval (.aux a c.1 i) d g = v := by
    intro v
    obtain ⟨_,⟨s,r,_,rfl⟩,hc,hf,hg⟩ := h false true v
    have hs : b = s := tag_eq hf
    subst s
    rw [row_eq] at hc hf hg
    obtain ⟨i,rfl⟩ := split_row hc hf
    exact ⟨i,hc,hf,hg⟩
  obtain ⟨i,_,hi,gi⟩ := get false
  obtain ⟨j,_,hj,gj⟩ := get true
  by_cases he : d = a
  · subst d
    rw [aux_eq] at gi
    simp [mask] at gi
    obtain ⟨_,⟨s,r,_,rfl⟩,hc,hf,hg⟩ := h true false false
    have hs : b = s := tag_eq hc
    subst s
    rw [row_eq] at hc hf hg
    obtain ⟨k,rfl⟩ := split_row hf hc
    rw [aux_eq] at hg
    simp [mask] at hg
    rw [aux_eq] at hi hj gj
    simp [mask,← hg.1,← gi.1] at hi hj gj
    grind
  rw [aux_other he] at gi gj
  rw [gi] at gj
  contradiction

theorem same_axis {P : Finset Point} {b : Bool} {a d t : Test n} {c f g : Clone}
    (hx : a.axis = d.axis)
    (h : Triple (family n P) (b,a,c) (b,d,f) (b,t,g)) : False := by
  by_cases he : a = d
  · subst d; exact same_test h
  apply axis_pair a d c f hx he
  intro u v
  obtain ⟨_,⟨s,r,_,rfl⟩,hh,hi,hj⟩ := h u v true
  have hs : b = s := tag_eq hj
  subst s
  rw [row_eq] at hh hi
  exact ⟨r,hh,hi⟩

theorem no_triple {P : Finset Point} {x y z : Col n}
    (h : Triple (family n P) x y z) : False := by
  obtain ⟨_,⟨s,r,_,rfl⟩,hx,hy,hz⟩ := h true true true
  obtain ⟨b,a,c⟩ := x
  obtain ⟨b',d,f⟩ := y
  obtain ⟨b'',t,g⟩ := z
  have h1 : b = s := tag_eq hx
  have h2 : b' = s := tag_eq hy
  have h3 : b'' = s := tag_eq hz
  subst b b' b''
  by_cases had : a.axis = d.axis
  · exact same_axis had h
  by_cases hdt : d.axis = t.axis
  · exact same_axis hdt h.rot
  exact same_axis (show t.axis = a.axis by
    rw [Bool.eq_not_of_ne had, Bool.eq_not_of_ne hdt, Bool.not_not]) h.rot.rot

theorem vc_bound (n : ℕ) (P : Finset Point) :
    ∀ D : Finset (Col n),
      (∀ f : Col n → Bool, ∃ h ∈ family n P, ∀ x ∈ D, h x = f x) → D.card ≤ 2 := by
  classical
  intro D h
  by_contra! hd
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hd
  refine no_triple (P := P) (x := x) (y := y) (z := z) ?_
  intro u v w
  obtain ⟨g,hg,hf⟩ := h (fun p => if p = x then u else if p = y then v else w)
  exact ⟨g,hg,by simpa using hf x hx,by simpa [hxy.symm] using hf y hy,
    by simpa [hxz.symm,hyz.symm] using hf z hz⟩

end TwoAnchorCounter

namespace TwoAnchorCounter
open Finset

variable {X : Type}

def Fits (h : X → Bool) (U : Finset (X × Bool)) : Prop :=
  ∀ x b, (x,b) ∈ U → h x = b

def Realizable (G : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
  ∃ h ∈ G, Fits h S

def Consistent (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
  ∀ U, Realizable G U → L U ∈ G ∧ Fits (L U) U

def Varies (G : Set (X → Bool)) (K : Finset (X × Bool)) (p : X × Bool) : Prop :=
  ∃ h ∈ G, Fits h K ∧ h p.1 ≠ p.2

def Edge (G : Set (X → Bool)) (K : Finset (X × Bool)) (p q : X × Bool) : Prop :=
  Varies G K p ∧ Varies G K q ∧
  (∃ h ∈ G, h p.1 = p.2 ∧ h q.1 = q.2) ∧
  (∃ h ∈ G, h p.1 ≠ p.2 ∧ h q.1 = q.2) ∧
  (∃ h ∈ G, h p.1 = p.2 ∧ h q.1 ≠ q.2) ∧
  (∃ h ∈ G, h p.1 ≠ p.2 ∧ h q.1 ≠ q.2)

def voteScore (L : Finset (X × Bool) → X → Bool) (K : Finset (X × Bool))
    (w : Finset (X × Bool) → ℝ) (p : X × Bool) : ℝ :=
  ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0

def Wins (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
  ∀ S, Realizable G S → ∃ K ⊆ S, K.card ≤ 2 ∧
    ∃ w : Finset (X × Bool) → ℝ,
      ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
      ∀ p ∈ S, ∀ q ∈ S, Edge G K p q →
        (3:ℝ)/4 ≤ voteScore L K w p ∨ (3:ℝ)/4 ≤ voteScore L K w q

def Hits (G : Set (X → Bool)) (K S : Finset (X × Bool)) (h : X → Bool) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Edge G K p q → h p.1 = p.2 ∨ h q.1 = q.2

theorem Fits.mono {g : X → Bool} {K S : Finset (X × Bool)}
    (h : Fits g S) (hs : K ⊆ S) : Fits g K :=
  fun x b hx => h x b (hs hx)

theorem Realizable.mono {G : Set (X → Bool)} {K S : Finset (X × Bool)}
    (h : Realizable G S) (hs : K ⊆ S) : Realizable G K := by
  obtain ⟨g,hg,hfit⟩ := h
  exact ⟨g,hg,hfit.mono hs⟩

-- Any set of incorrect voters has mass at most 1/4 at a high-scoring point.
theorem mass_le {L : Finset (X × Bool) → X → Bool} {K : Finset (X × Bool)}
    {w : Finset (X × Bool) → ℝ} {p : X × Bool}
    (hpos : ∀ U ∈ K.powerset, 0 ≤ w U) (hn : ∑ U ∈ K.powerset, w U = 1)
    (hs : (3:ℝ)/4 ≤ voteScore L K w p) (T : Finset (Finset (X × Bool)))
    (ht : T ⊆ K.powerset) (hm : ∀ U ∈ T, L U p.1 ≠ p.2) :
    ∑ U ∈ T, w U ≤ 1/4 := by
  classical
  let bad := fun U => if L U p.1 = p.2 then (0:ℝ) else w U
  have h1 : ∑ U ∈ T, w U = ∑ U ∈ T, bad U := by
    apply sum_congr rfl
    intro U hu
    simp [bad,hm U hu]
  have h2 : ∑ U ∈ T, bad U ≤ ∑ U ∈ K.powerset, bad U := by
    apply sum_le_sum_of_subset_of_nonneg ht
    intro U hU _
    dsimp [bad]
    split
    · exact le_rfl
    · exact hpos U hU
  have h3 : (∑ U ∈ K.powerset, bad U) + voteScore L K w p = 1 := by
    unfold voteScore
    rw [← sum_add_distrib,← hn]
    apply sum_congr rfl
    intro U _
    dsimp [bad]
    split <;> simp
  linarith

-- If the empty message is wrong everywhere, four uniformly weighted messages
-- cannot do better than the full message on any required edge.
theorem single_vote {G : Set (X → Bool)} {L : Finset (X × Bool) → X → Bool}
    {S : Finset (X × Bool)} (hw : Wins G L) (hr : Realizable G S)
    (hzero : ∀ p ∈ S, L ∅ p.1 ≠ p.2) :
    ∃ K ⊆ S, K.card ≤ 2 ∧ ∃ U ⊆ K, Hits G K S (L U) := by
  classical
  obtain ⟨K,hKS,hk,w,⟨hpos,hn⟩,hv⟩ := hw S hr
  have choose : ∃ U ⊆ K, ∀ p ∈ S, (3:ℝ)/4 ≤ voteScore L K w p → L U p.1 = p.2 := by
    by_cases hh : ∃ U ∈ K.powerset, 1/4 < w U
    · obtain ⟨U,hU,hbig⟩ := hh
      refine ⟨U,mem_powerset.mp hU,?_⟩
      intro p _ hs
      by_contra h
      have h' := mass_le hpos hn hs {U} (singleton_subset_iff.mpr hU)
        (by simpa)
      exact (not_le.mpr hbig) (by simpa using h')
    push Not at hh
    have hbound : ∑ _U ∈ K.powerset, (1:ℝ)/4 ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,card_powerset]
      have hc : (2:ℕ)^K.card ≤ 4 := Nat.pow_le_pow_right (by decide) hk
      have hc' : ((2^K.card : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hc
      linarith
    have heq : ∀ U ∈ K.powerset, w U = 1/4 := by
      intro U hU
      refine le_antisymm (hh U hU) (le_of_not_gt ?_)
      intro h
      have hs := sum_lt_sum hh (show ∃ V ∈ K.powerset, w V < (1:ℝ)/4 from ⟨U,hU,h⟩)
      linarith
    have hne : K ≠ ∅ := by
      intro h
      subst K
      have h0 := heq ∅ (by simp)
      simp at hn
      linarith
    refine ⟨K,Subset.rfl,?_⟩
    intro p hp hs
    by_contra h
    have hb := mass_le hpos hn hs {K,∅} (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> simp)
      (by simp [h,hzero p hp])
    rw [sum_insert (by simpa using hne),sum_singleton,heq K (by simp),heq ∅ (by simp)] at hb
    norm_num at hb
  obtain ⟨U,hU,hfit⟩ := choose
  refine ⟨K,hKS,hk,U,hU,?_⟩
  intro p hp q hq he
  exact (hv p hp q hq he).imp (hfit p hp) (hfit q hq)

end TwoAnchorCounter

namespace TwoAnchorCounter
open Finset

structure Box (n : ℕ) where
  bd : Bool → Bool → Fin (n+1)
  lo : ∀ a, 0 < (bd a false).val
  hi : ∀ a, (bd a true).val < n
  ord : ∀ a, (bd a false).val ≤ (bd a true).val

abbrev Slot := Bool × Bool × Clone

variable {n : ℕ}

def Box.test (B : Box n) (a s : Bool) : Test n := ⟨a,s,B.bd a s⟩
def label (b : Bool) (B : Box n) (u : Slot) : Obs n :=
  ((b,B.test u.1 u.2.1,u.2.2),true)

def sample (b : Bool) (B : Box n) : Finset (Obs n) :=
  univ.image (label b B)

theorem label_mem (b : Bool) (B : Box n) (u : Slot) : label b B u ∈ sample b B :=
  mem_image.mpr ⟨u,mem_univ _,rfl⟩

theorem label_of_mem {b : Bool} {B : Box n} {p : Obs n} (h : p ∈ sample b B) :
    ∃ u, p = label b B u := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact ⟨u,rfl⟩

def Inside (B : Box n) (p : Point) : Prop :=
  ∀ a, (B.bd a false).val ≤ p a ∧ p a ≤ (B.bd a true).val

theorem real_box {P : Finset Point} {p : Point} {B : Box n}
    (b : Bool) (hp : p ∈ P) (hi : Inside B p) :
    Realizable (family n P) (sample b B) := by
  refine ⟨_,dot_mem b hp,?_⟩
  intro x t ht
  obtain ⟨⟨a,s,c⟩,he⟩ := label_of_mem ht
  simp only [label, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  cases s <;> simp [row,Box.test,eval,compareAt,(hi a).1,(hi a).2]

theorem aux_same (B : Box n) (a s t : Bool) (e : Bool) (c : Clone) :
    eval (.aux (B.test a s) e c.2) (B.test a t) c = true := by
  by_cases h : t = s
  · subst t
    simp [aux_eq,mask]
  have he : B.test a t ≠ B.test a s := fun hh => h (congrArg Test.side hh)
  rw [aux_other he]
  cases t <;> cases s <;> simp_all [corner,compareAt,Box.test,B.ord]

theorem aux_parallel (B : Box n) (a s t : Bool) (ht : t ≠ s) (e : Bool)
    (i : Fin 3) (c : Clone) :
    eval (.aux (B.test a s) e i) (B.test a t) c = true := by
  have he : B.test a t ≠ B.test a s := fun hh => ht (congrArg Test.side hh)
  rw [aux_other he]
  cases t <;> cases s <;> simp_all [corner,compareAt,Box.test,B.ord]

theorem aux_across (B : Box n) (a s d t : Bool) (hd : d ≠ a)
    (i : Fin 3) (c : Clone) :
    eval (.aux (B.test a s) (!t) i) (B.test d t) c = true := by
  have he : B.test d t ≠ B.test a s := fun hh => hd (congrArg Test.axis hh)
  rw [aux_other he]
  have hl := (B.bd d false).isLt
  cases t <;> simp [corner,compareAt,Box.test,hd]
  omega

theorem aux_fails (B : Box n) (t : Test n) (d : Bool) (hd : d ≠ t.axis) (e : Bool)
    (i : Fin 3) (c : Clone) :
    eval (.aux t e i) (B.test d e) c = false := by
  have he : B.test d e ≠ t := fun hh => hd (congrArg Test.axis hh)
  rw [aux_other he]
  have hl := B.lo d
  have hr := B.hi d
  cases e
  · simp only [corner,compareAt,Box.test,ite_eq_right hd, Bool.false_eq_true, ↓reduceIte]
    exact decide_eq_false (not_le.mpr hl)
  · simp only [corner,compareAt,Box.test,ite_eq_right hd, ↓reduceIte]
    exact decide_eq_false (not_le.mpr hr)

theorem other_two (i : Fin 3) : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  revert i
  decide

-- Given two anchors not both on the tested side, a boundary row respects both
-- and misses two copies of that side with the same colour.
theorem miss_two (B : Box n) (a s : Bool) (u v : Slot)
    (hu : u.1 ≠ a ∨ u.2.1 ≠ s) :
    ∃ (t : Test n) (e : Bool) (i : Fin 3) (d : Bool) (j k : Fin 3),
      j ≠ k ∧
      eval (.aux t e i) (B.test u.1 u.2.1) u.2.2 = true ∧
      eval (.aux t e i) (B.test v.1 v.2.1) v.2.2 = true ∧
      eval (.aux t e i) (B.test a s) (d,j) = false ∧
      eval (.aux t e i) (B.test a s) (d,k) = false := by
  obtain ⟨x,l,c⟩ := u
  obtain ⟨y,r,f⟩ := v
  change x ≠ a ∨ l ≠ s at hu
  obtain ⟨j,k,hj,hk,hjk⟩ := other_two f.2
  by_cases hxa : x = a
  · subst x
    refine ⟨B.test a s,!r,f.2,!r,j,k,hjk,
      aux_parallel B a s l (hu.resolve_left (not_not.mpr rfl)) (!r) f.2 c,?_,?_,?_⟩
    · by_cases hya : y = a
      · subst y; exact aux_same B a s r (!r) f
      · exact aux_across B a s y r hya f.2 f
    · simp [aux_eq,mask,hj]
    · simp [aux_eq,mask,hk]
  by_cases hya : y = a
  · subst y
    refine ⟨B.test a s,!l,f.2,!l,j,k,hjk,aux_across B a s x l hxa f.2 c,
      aux_same B a s r (!l) f,?_,?_⟩
    · simp [aux_eq,mask,hj]
    · simp [aux_eq,mask,hk]
  have hyx : y = x := (Bool.eq_not_of_ne hya).trans (Bool.eq_not_of_ne hxa).symm
  subst y
  by_cases hrl : r = l
  · subst r
    refine ⟨B.test a s,!l,f.2,!l,j,k,hjk,aux_across B a s x l hxa f.2 c,
      aux_across B a s x l hxa f.2 f,?_,?_⟩
    · simp [aux_eq,mask,hj]
    · simp [aux_eq,mask,hk]
  exact ⟨B.test x l,s,c.2,false,j,k,hjk,aux_same B x l l s c,
    aux_parallel B x l r hrl s c.2 f,aux_fails B _ a (Ne.symm hxa) s _ _,
    aux_fails B _ a (Ne.symm hxa) s _ _⟩

theorem cross_edge {P : Finset Point} {b : Bool} {B : Box n} {K : Finset (Obs n)}
    (hr : Realizable (family n P) (sample b B)) (a s d : Bool) (j k : Fin 3) (hjk : j ≠ k)
    {r : Row n} (hval : valid P r) (hfit : Fits (row b r) K)
    (hj : eval r (B.test a s) (d,j) = false) (hk : eval r (B.test a s) (d,k) = false) :
    Edge (family n P) K (label b B (a,s,d,j)) (label b B (a,s,d,k)) := by
  have hmem : row b r ∈ family n P := ⟨b,r,hval,rfl⟩
  have h1 : row b r (b,B.test a s,d,j) ≠ true := by simp [hj]
  have h2 : row b r (b,B.test a s,d,k) ≠ true := by simp [hk]
  obtain ⟨g,hg,hgf⟩ := hr
  refine ⟨⟨_,hmem,hfit,h1⟩,⟨_,hmem,hfit,h2⟩,
    ⟨_,hg,hgf _ _ (label_mem b B (a,s,d,j)),hgf _ _ (label_mem b B (a,s,d,k))⟩,
    ⟨_,aux_mem b P (B.test a s) d k,?_⟩,⟨_,aux_mem b P (B.test a s) d j,?_⟩,
    ⟨_,hmem,h1,h2⟩⟩
  · simp [label,aux_eq,mask,hjk]
  · simp [label,aux_eq,mask,hjk.symm]

theorem side_hit {P : Finset Point} {b : Bool} {B : Box n} {K : Finset (Obs n)}
    {h : Col n → Bool} (hr : Realizable (family n P) (sample b B))
    (hh : Hits (family n P) K (sample b B) h)
    (u v : Slot) (hc : K ⊆ {label b B u,label b B v})
    (a s : Bool) (hu : u.1 ≠ a ∨ u.2.1 ≠ s) :
    ∃ c : Clone, h (b,B.test a s,c) = true := by
  obtain ⟨t,e,i,d,j,k,hjk,h1,h2,hj,hk⟩ := miss_two B a s u v hu
  have hfit : Fits (row b (.aux t e i)) K := by
    intro x z hx
    have hx' := hc hx
    simp only [mem_insert,mem_singleton,label,Prod.mk.injEq] at hx'
    rcases hx' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (row_eq ..).trans h1
    · exact (row_eq ..).trans h2
  have he := cross_edge hr a s d j k hjk (r := .aux t e i) True.intro hfit hj hk
  rcases hh _ (label_mem b B (a,s,d,j)) _ (label_mem b B (a,s,d,k)) he with h'|h'
  · exact ⟨(d,j),h'⟩
  · exact ⟨(d,k),h'⟩

theorem cover_two {α : Type} [DecidableEq α] {S K : Finset α}
    (hs : S.Nonempty) (hk : K ⊆ S) (h2 : K.card ≤ 2) :
    ∃ u ∈ S, ∃ v ∈ S, K ⊆ {u,v} := by
  by_cases h : K.card = 2
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
    exact ⟨x,hk (by simp),y,hk (by simp),Subset.rfl⟩
  by_cases h1 : K.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    exact ⟨x,hk (by simp),x,hk (by simp),by simp⟩
  have h0 : K = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨u,hu⟩ := hs
  exact ⟨u,hu,u,hu,by simp [h0]⟩

theorem nonempty_box (b : Bool) (B : Box n) : (sample b B).Nonempty :=
  ⟨_,label_mem b B (false,false,false,0)⟩

theorem hit_all_sides {P : Finset Point} {b : Bool} {B : Box n} {K U : Finset (Obs n)}
    {h : Col n → Bool} (hr : Realizable (family n P) (sample b B))
    (hh : Hits (family n P) K (sample b B) h)
    (hk : K ⊆ sample b B) (h2 : K.card ≤ 2) (hu : U ⊆ K)
    (hf : Fits h U) (hz : U = ∅ → ∀ p ∈ sample b B, h p.1 ≠ p.2) :
    U.Nonempty ∧ ∀ a s, ∃ c : Clone, h (b,B.test a s,c) = true := by
  obtain ⟨p,hp,q,hq,hcov⟩ := cover_two (nonempty_box b B) hk h2
  obtain ⟨u,rfl⟩ := label_of_mem hp
  obtain ⟨v,rfl⟩ := label_of_mem hq
  have hn : U.Nonempty := by
    by_contra h0
    obtain ⟨c,hc⟩ := side_hit hr hh u v hcov (!u.1) false (Or.inl (by simp))
    exact hz (not_nonempty_iff_eq_empty.mp h0) _ (label_mem b B (!u.1,false,c)) hc
  refine ⟨hn,?_⟩
  intro a s
  by_cases h1 : u.1 ≠ a ∨ u.2.1 ≠ s
  · exact side_hit hr hh u v hcov a s h1
  by_cases h3 : v.1 ≠ a ∨ v.2.1 ≠ s
  · exact side_hit hr hh v u (by rwa [pair_comm]) a s h3
  push Not at h1 h3
  obtain ⟨p,hp⟩ := hn
  have hm := hcov (hu hp)
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ⟨u.2.2,by simpa [label,h1] using hf _ _ hp⟩
  · exact ⟨v.2.2,by simpa [label,h3] using hf _ _ hp⟩

theorem inside_of_sides {P : Finset Point} {b : Bool} {B : Box n} {h : Col n → Bool}
    (hg : h ∈ family n P) (hs : ∀ a s, ∃ c : Clone, h (b,B.test a s,c) = true) :
    ∃ p ∈ P, h = row b (.dot p) ∧ Inside B p := by
  obtain ⟨b',r,hv,rfl⟩ := hg
  obtain ⟨_,h0⟩ := hs false false
  have htag : b = b' := tag_eq h0
  subst b'
  cases r with
  | aux t e i =>
    obtain ⟨c,hc⟩ := hs (!t.axis) e
    rw [row_eq,aux_fails B t _ (by simp)] at hc
    contradiction
  | dot p =>
    refine ⟨p,hv,rfl,?_⟩
    intro a
    obtain ⟨_,h1⟩ := hs a false
    obtain ⟨_,h2⟩ := hs a true
    simp [eval,Box.test,compareAt] at h1 h2
    exact ⟨h1,h2⟩

end TwoAnchorCounter

namespace TwoAnchorCounter
open Finset

-- Only the separation of consecutive aspect ratios matters for the count.
structure Scales where
  m : ℕ
  b : ℕ
  M : ℕ
  W : ℕ → ℕ
  H : ℕ → ℕ
  many : 5 * 576 < m
  large : 9 * m^4 ≤ b
  bp : 0 < b
  mp : 0 < M
  area : ∀ k < m, W k * H k = M
  wb : ∀ k < m, b * W k ≤ M
  hb : ∀ k < m, b * H k ≤ M
  sep : ∀ k l, k < l → l < m → b * W k * H l ≤ M

theorem scales_exist : Nonempty Scales := by
  have build : ∀ m b : ℕ, 5 * 576 < m → 9 * m^4 ≤ b → 0 < b → Nonempty Scales := by
    intro m b hm hb hp
    refine ⟨⟨m,b,b^(m+1),(fun k => b^(k+1)),(fun k => b^(m-k)),
      hm,hb,hp,by positivity,?_,?_,?_,?_⟩⟩
    · intro k hk
      rw [← pow_add, show k + 1 + (m-k) = m+1 by omega]
    · intro k hk
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hp (by omega)
    · intro k hk
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hp (by omega)
    · intro k l hkl hl
      rw [← pow_succ',← pow_add]
      exact Nat.pow_le_pow_right hp (by omega)
  exact build 3000 (9 * 3000^4) (by decide) le_rfl (by decide)

namespace Scales
variable (s : Scales)

theorem wp (k : ℕ) (hk : k < s.m) : 0 < s.W k := by
  have h := s.mp
  rw [← s.area k hk] at h
  exact Nat.pos_of_mul_pos_right h

theorem hp (k : ℕ) (hk : k < s.m) : 0 < s.H k := by
  have h := s.mp
  rw [← s.area k hk] at h
  exact Nat.pos_of_mul_pos_left h

theorem wle (k : ℕ) (hk : k < s.m) : s.W k ≤ s.M :=
  (Nat.le_mul_of_pos_left _ s.bp).trans (s.wb k hk)

theorem hle (k : ℕ) (hk : k < s.m) : s.H k ≤ s.M :=
  (Nat.le_mul_of_pos_left _ s.bp).trans (s.hb k hk)

def gridPt (k : ℕ) (z : ℕ × ℕ) : Point :=
  fun a => if a then (z.2 + 1) * s.H k else (z.1 + 1) * s.W k

def grid (k : ℕ) : Finset Point :=
  ((range (s.H k)) ×ˢ (range (s.W k))).image (s.gridPt k)

def cloud : Finset Point := (range s.m).biUnion s.grid

theorem cloud_size : s.cloud.card ≤ s.m * s.M := by
  apply (card_biUnion_le_card_mul (range s.m) s.grid s.M ?_).trans (by simp)
  intro k hk
  refine card_image_le.trans ?_
  rw [card_product,card_range,card_range,mul_comm]
  exact (s.area k (mem_range.mp hk)).le

abbrev Q := ℕ × ℕ × ℕ

def queries : Finset Q := range s.m ×ˢ Icc 1 s.M ×ˢ Icc 1 s.M

theorem query_size : s.queries.card = s.m * (s.M * s.M) := by
  simp [queries,card_product,Nat.card_Icc]

theorem query_iff {q : Q} : q ∈ s.queries ↔
    q.1 < s.m ∧ (1 ≤ q.2.1 ∧ q.2.1 ≤ s.M) ∧ (1 ≤ q.2.2 ∧ q.2.2 ≤ s.M) := by
  simp only [queries,mem_product,mem_range,mem_Icc]

def inRect (q : Q) (p : Point) : Prop :=
  (q.2.1 ≤ p false ∧ p false ≤ q.2.1 + s.W q.1) ∧
  (q.2.2 ≤ p true ∧ p true ≤ q.2.2 + s.H q.1)

theorem query_real (q : Q) (hq : q ∈ s.queries) : ∃ p ∈ s.cloud, s.inRect q p := by
  obtain ⟨k,x,y⟩ := q
  obtain ⟨hk,⟨hx,hxm⟩,hy,hym⟩ := s.query_iff.mp hq
  change k < s.m at hk
  dsimp only at hx hxm hy hym
  have hw := s.wp k hk
  have hh := s.hp k hk
  have hm := s.area k hk
  let i := (x-1) / s.W k
  let j := (y-1) / s.H k
  have hi : i < s.H k := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm,hm]; omega)
  have hj : j < s.W k := (Nat.div_lt_iff_lt_mul hh).mpr (by rw [hm]; omega)
  refine ⟨s.gridPt k (i,j),mem_biUnion.mpr ⟨k,mem_range.mpr hk,
    mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,rfl⟩⟩,?_⟩
  have h1 := Nat.div_mul_le_self (x-1) (s.W k)
  have h2 := Nat.div_mul_le_self (y-1) (s.H k)
  have h3 : x-1 < (i+1)*s.W k := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self i)
  have h4 : y-1 < (j+1)*s.H k := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self j)
  simp only [inRect,gridPt,Bool.false_eq_true,↓reduceIte,add_mul,one_mul]
  change i*s.W k ≤ x-1 at h1
  change j*s.H k ≤ y-1 at h2
  rw [add_mul,one_mul] at h3 h4
  omega

def xb (u : Bool) (k x : ℕ) : ℕ := if u then x + s.W k else x
def yb (u : Bool) (k y : ℕ) : ℕ := if u then y + s.H k else y

def coord (q : Q) (a u : Bool) : ℕ :=
  if a then s.yb u q.1 q.2.2 else s.xb u q.1 q.2.1

theorem coord_range (q : Q) (hq : q ∈ s.queries) (a u : Bool) :
    1 ≤ s.coord q a u ∧ s.coord q a u ≤ 2*s.M := by
  obtain ⟨hk,hx,hy⟩ := s.query_iff.mp hq
  have hw := s.wle q.1 hk
  have hh := s.hle q.1 hk
  cases a <;> cases u <;> simp [coord,xb,yb] <;> omega

def box (q : Q) (hq : q ∈ s.queries) : Box (2*s.M+1) where
  bd a u := ⟨s.coord q a u, by have := s.coord_range q hq a u; omega⟩
  lo a := (s.coord_range q hq a false).1
  hi a := Nat.lt_succ_of_le (s.coord_range q hq a true).2
  ord a := by cases a <;> simp [coord,xb,yb]

theorem inside_iff {q : Q} (hq : q ∈ s.queries) {p : Point} :
    Inside (s.box q hq) p ↔ s.inRect q p := by
  simp [Inside,box,inRect,coord,xb,yb,Bool.forall_bool]

end Scales
end TwoAnchorCounter

namespace TwoAnchorCounter
open Finset

variable {n : ℕ}

theorem two_labels {b : Bool} {B : Box n} {U : Finset (Obs n)}
    (hu : U.Nonempty) (hs : U ⊆ sample b B) (h2 : U.card ≤ 2) :
    ∃ u v : Slot, U = {label b B u,label b B v} := by
  by_cases h : U.card = 2
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
    obtain ⟨u,rfl⟩ := label_of_mem (hs (show x ∈ ({x,y} : Finset _) by simp))
    obtain ⟨v,rfl⟩ := label_of_mem (hs (show y ∈ ({label b B u,y} : Finset _) by simp))
    exact ⟨u,v,rfl⟩
  have h0 := card_pos.mpr hu
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  obtain ⟨u,rfl⟩ := label_of_mem (hs (show x ∈ ({x} : Finset _) by simp))
  exact ⟨u,u,by simp⟩

noncomputable def extract (P : Finset Point) (b : Bool) (h : Col n → Bool) : Point := by
  classical
  exact if he : ∃ p ∈ P, h = row b (.dot p) then Classical.choose he else fun _ => 0

theorem extract_spec {P : Finset Point} {b : Bool} {B : Box n} {h : Col n → Bool}
    (hg : h ∈ family n P) (hs : ∀ a s, ∃ c : Clone, h (b,B.test a s,c) = true) :
    extract P b h ∈ P ∧ Inside B (extract P b h) := by
  classical
  obtain ⟨p,hp,he,_⟩ := inside_of_sides hg hs
  have hex : ∃ q ∈ P, h = row b (.dot q) := ⟨p,hp,he⟩
  unfold extract
  rw [dite_eq_left hex]
  obtain ⟨hm,heq⟩ := Classical.choose_spec hex
  refine ⟨hm,?_⟩
  intro a
  obtain ⟨c,h1⟩ := hs a false
  obtain ⟨d,h2⟩ := hs a true
  rw [heq] at h1 h2
  simp [eval,Box.test,compareAt] at h1 h2
  exact ⟨h1,h2⟩

abbrev Rule := Slot → Slot → ℕ → ℕ → Point

def atValue (n : ℕ) (b : Bool) (u : Slot) (z : ℕ) : Obs n :=
  ((b,⟨u.1,u.2.1,⟨min z n,by omega⟩⟩,u.2.2),true)

theorem at_label (b : Bool) (B : Box n) (u : Slot) :
    atValue n b u (B.bd u.1 u.2.1).val = label b B u := by
  have he := (B.bd u.1 u.2.1).isLt
  simp [atValue,label,Box.test,min_eq_left (Nat.le_of_lt_succ he)]

noncomputable def ruleOf (P : Finset Point) (b : Bool) (L : Finset (Obs n) → Col n → Bool) :
    Rule := fun u v x y => extract P b (L {atValue n b u x,atValue n b v y})

theorem box_decoder (P : Finset Point) (L : Finset (Obs n) → Col n → Bool)
    (hc : Consistent (family n P) L) (hw : Wins (family n P) L) :
    ∃ D : Rule, ∀ B : Box n, (∃ p ∈ P, Inside B p) →
      ∃ u v : Slot, let p := D u v (B.bd u.1 u.2.1).val (B.bd v.1 v.2.1).val; p ∈ P ∧ Inside B p := by
  let t : Test n := ⟨false,false,0⟩
  have hr0 : Realizable (family n P) ∅ :=
    ⟨_,aux_mem false P t false 0,by intro x y hh; simp at hh⟩
  obtain ⟨c,r,_,he⟩ := (hc ∅ hr0).1
  let b := !c
  refine ⟨ruleOf P b L,?_⟩
  intro B hb
  obtain ⟨p,hp,hi⟩ := hb
  have hr := real_box b hp hi
  have hzero : ∀ a ∈ sample b B, L ∅ a.1 ≠ a.2 := by
    intro a ha
    obtain ⟨u,rfl⟩ := label_of_mem ha
    simp [he,row,label,b]
  obtain ⟨K,hk,h2,U,hu,hh⟩ := single_vote hw hr hzero
  have hsub := hu.trans hk
  obtain ⟨hg,hf⟩ := hc U (hr.mono hsub)
  have hz : U = ∅ → ∀ a ∈ sample b B, L U a.1 ≠ a.2 := by
    rintro rfl; exact hzero
  obtain ⟨hn,hs⟩ := hit_all_sides hr hh hk h2 hu hf hz
  obtain ⟨u,v,heq⟩ := two_labels hn hsub ((card_le_card hu).trans h2)
  refine ⟨u,v,?_⟩
  simp only [ruleOf,at_label,← heq]
  exact extract_spec hg hs

namespace Scales

variable (s : Scales)

def reads (D : Rule) (u v : Slot) (q : Q) : Point :=
  D u v (s.coord q u.1 u.2.1) (s.coord q v.1 v.2.1)

def covers (D : Rule) : Prop :=
  ∀ q ∈ s.queries, ∃ u v : Slot, s.reads D u v q ∈ s.cloud ∧ s.inRect q (s.reads D u v q)

theorem learner_covers (L : Finset (Obs (2*s.M+1)) → Col (2*s.M+1) → Bool)
    (hc : Consistent (family (2*s.M+1) s.cloud) L)
    (hw : Wins (family (2*s.M+1) s.cloud) L) : ∃ D : Rule, s.covers D := by
  obtain ⟨D,hD⟩ := box_decoder s.cloud L hc hw
  refine ⟨D,?_⟩
  intro q hq
  obtain ⟨p,hp,hi⟩ := s.query_real q hq
  obtain ⟨u,v,hm,hfit⟩ := hD (s.box q hq) ⟨p,hp,(s.inside_iff hq).mpr hi⟩
  exact ⟨u,v,hm,(s.inside_iff hq).mp hfit⟩

end Scales
end TwoAnchorCounter

namespace TwoAnchorCounter
open Finset

-- Multiplying by the aspect-ratio gap before counting avoids all rounding.
theorem weighted_union {α β : Type} [DecidableEq β] (b : ℕ)
    (A : Finset α) (f : α → Finset β) (N : ℕ)
    (h : ∀ x ∈ A, b * (f x).card ≤ N) :
    b * (A.biUnion f).card ≤ A.card * N := by
  calc
    _ ≤ b * ∑ x ∈ A, (f x).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ x ∈ A, b * (f x).card := mul_sum ..
    _ ≤ ∑ _x ∈ A, N := sum_le_sum h
    _ = _ := by simp

def near (z r : ℕ) : Finset ℕ := Icc (z-r) (z+r)

theorem near_size (z r : ℕ) (h : 0 < r) : (near z r).card ≤ 3*r := by
  rw [near,Nat.card_Icc]
  omega

theorem near_end {z r x : ℕ} (hp : x ≤ z ∧ z ≤ x+r) (u : Bool) :
    (if u then x+r else x) ∈ near z r := by
  rw [near,mem_Icc]
  cases u <;> simp <;> omega

namespace Scales
variable (s : Scales)

theorem bm : 3*s.m ≤ s.b := by
  have h1 : 0 < s.m := by have := s.many; omega
  have h2 : s.m^1 ≤ s.m^4 := Nat.pow_le_pow_right h1 (by decide)
  rw [pow_one] at h2
  have := s.large
  omega

-- If both transmitted bounds concern the same axis, the decoder has no
-- information about the translation on the other axis.
theorem blindY (T : Finset Q) (ht : T ⊆ s.queries)
    (f : ℕ → ℕ → ℕ)
    (hf : ∀ q ∈ T, q.2.2 ≤ f q.1 q.2.1 ∧ f q.1 q.2.1 ≤ q.2.2 + s.H q.1) :
    T.card ≤ s.M * s.M := by
  let A := range s.m ×ˢ Icc 1 s.M
  let F := fun z : ℕ × ℕ =>
    (near (f z.1 z.2) (s.H z.1)).image (fun y => (z.1,z.2,y))
  have sub : T ⊆ A.biUnion F := by
    intro q hq
    obtain ⟨hk,hx,_⟩ := s.query_iff.mp (ht hq)
    exact mem_biUnion.mpr ⟨(q.1,q.2.1),mem_product.mpr ⟨mem_range.mpr hk,mem_Icc.mpr hx⟩,
      mem_image.mpr ⟨q.2.2,near_end (hf q hq) false,rfl⟩⟩
  have bound : ∀ z ∈ A, s.b * (F z).card ≤ 3*s.M := by
    intro z hz
    have hk := mem_range.mp (mem_product.mp hz).1
    have h0 : (F z).card ≤ 3 * s.H z.1 :=
      card_image_le.trans (near_size _ _ (s.hp _ hk))
    calc
      _ ≤ s.b * (3*s.H z.1) := Nat.mul_le_mul_left _ h0
      _ = 3 * (s.b * s.H z.1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (s.hb _ hk)
  have ha : A.card = s.m*s.M := by simp [A,card_product,Nat.card_Icc]
  apply Nat.le_of_mul_le_mul_left _ s.bp
  calc
    _ ≤ s.b * (A.biUnion F).card := Nat.mul_le_mul_left _ (card_le_card sub)
    _ ≤ A.card * (3*s.M) := weighted_union _ _ _ _ bound
    _ = (3*s.m)*(s.M*s.M) := by rw [ha]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ s.bm

theorem blindX (T : Finset Q) (ht : T ⊆ s.queries)
    (f : ℕ → ℕ → ℕ)
    (hf : ∀ q ∈ T, q.2.1 ≤ f q.1 q.2.2 ∧ f q.1 q.2.2 ≤ q.2.1 + s.W q.1) :
    T.card ≤ s.M * s.M := by
  let A := range s.m ×ˢ Icc 1 s.M
  let F := fun z : ℕ × ℕ =>
    (near (f z.1 z.2) (s.W z.1)).image (fun x => (z.1,x,z.2))
  have sub : T ⊆ A.biUnion F := by
    intro q hq
    obtain ⟨hk,_,hy⟩ := s.query_iff.mp (ht hq)
    exact mem_biUnion.mpr ⟨(q.1,q.2.2),mem_product.mpr ⟨mem_range.mpr hk,mem_Icc.mpr hy⟩,
      mem_image.mpr ⟨q.2.1,near_end (hf q hq) false,rfl⟩⟩
  have bound : ∀ z ∈ A, s.b * (F z).card ≤ 3*s.M := by
    intro z hz
    have hk := mem_range.mp (mem_product.mp hz).1
    have h0 : (F z).card ≤ 3 * s.W z.1 :=
      card_image_le.trans (near_size _ _ (s.wp _ hk))
    calc
      _ ≤ s.b * (3*s.W z.1) := Nat.mul_le_mul_left _ h0
      _ = 3 * (s.b * s.W z.1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (s.wb _ hk)
  have ha : A.card = s.m*s.M := by simp [A,card_product,Nat.card_Icc]
  apply Nat.le_of_mul_le_mul_left _ s.bp
  calc
    _ ≤ s.b * (A.biUnion F).card := Nat.mul_le_mul_left _ (card_le_card sub)
    _ ≤ A.card * (3*s.M) := weighted_union _ _ _ _ bound
    _ = (3*s.m)*(s.M*s.M) := by rw [ha]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ s.bm

-- A repeated corner with successful reads at scales k < l lies within
-- W(k) horizontally and H(l) vertically of one and the same cloud point.
def smallBox (k l : ℕ) (p : Point) : Finset (ℕ × ℕ) :=
  near (p false) (s.W k) ×ˢ near (p true) (s.H l)

def exceptional : Finset (ℕ × ℕ) :=
  (range s.m).biUnion fun l =>
    (range l).biUnion fun k => s.cloud.biUnion (s.smallBox k l)

theorem small_size (k l : ℕ) (hkl : k < l) (hl : l < s.m) (p : Point) :
    s.b * (s.smallBox k l p).card ≤ 9*s.M := by
  rw [smallBox,card_product]
  have hw := near_size (p false) _ (s.wp k (hkl.trans hl))
  have hh := near_size (p true) _ (s.hp l hl)
  calc
    _ ≤ s.b * ((3*s.W k)*(3*s.H l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hh)
    _ = 9 * (s.b * s.W k * s.H l) := by ring
    _ ≤ 9*s.M := Nat.mul_le_mul_left _ (s.sep k l hkl hl)

theorem exceptional_size : s.exceptional.card * s.m ≤ s.M * s.M := by
  have perL : ∀ l ∈ range s.m, s.b * ((range l).biUnion
      (fun k => s.cloud.biUnion (s.smallBox k l))).card ≤
      s.m * (s.cloud.card * (9*s.M)) := by
    intro l hl
    apply (weighted_union _ _ _ (s.cloud.card * (9*s.M)) ?_).trans
    · rw [card_range]
      exact Nat.mul_le_mul_right _ (mem_range.mp hl).le
    · intro k hk
      exact weighted_union _ _ _ _ (fun p _ =>
        s.small_size k l (mem_range.mp hk) (mem_range.mp hl) p)
  have h := weighted_union _ _ _ _ perL
  rw [card_range] at h
  have hc := s.cloud_size
  apply Nat.le_of_mul_le_mul_left _ s.bp
  calc
    _ = (s.b*s.exceptional.card)*s.m := by ring
    _ ≤ (s.m*(s.m*(s.cloud.card*(9*s.M))))*s.m := Nat.mul_le_mul_right _ h
    _ ≤ (s.m*(s.m*((s.m*s.M)*(9*s.M))))*s.m := by gcongr
    _ = (9*s.m^4)*(s.M*s.M) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ s.large

def cornerAt (u v : Bool) (q : Q) : ℕ × ℕ :=
  (s.xb u q.1 q.2.1,s.yb v q.1 q.2.2)

theorem corner_inj (u v : Bool) {q r : Q}
    (hk : q.1 = r.1) (he : s.cornerAt u v q = s.cornerAt u v r) : q = r := by
  obtain ⟨k,x,y⟩ := q
  obtain ⟨l,t,z⟩ := r
  change k = l at hk
  subst l
  cases u <;> cases v <;> simpa [cornerAt,xb,yb] using he

theorem collision {u v : Bool} {q r : Q} {p : Point}
    (hl : r ∈ s.queries) (hk : q.1 < r.1)
    (he : s.cornerAt u v q = s.cornerAt u v r)
    (hp : p ∈ s.cloud) (hq : s.inRect q p) (hr : s.inRect r p) :
    s.cornerAt u v q ∈ s.exceptional := by
  have hx : (s.cornerAt u v q).1 ∈ near (p false) (s.W q.1) := near_end hq.1 u
  have hy : (s.cornerAt u v q).2 ∈ near (p true) (s.H r.1) := by
    rw [he]; exact near_end hr.2 v
  exact mem_biUnion.mpr ⟨r.1,mem_range.mpr (s.query_iff.mp hl).1,
    mem_biUnion.mpr ⟨q.1,mem_range.mpr hk,mem_biUnion.mpr
      ⟨p,hp,mem_product.mpr ⟨hx,hy⟩⟩⟩⟩

theorem cross_count (T : Finset Q) (ht : T ⊆ s.queries) (u v : Bool)
    (D : ℕ × ℕ → Point)
    (hf : ∀ q ∈ T, D (s.cornerAt u v q) ∈ s.cloud ∧ s.inRect q (D (s.cornerAt u v q))) :
    T.card ≤ 5 * (s.M*s.M) := by
  classical
  let E := T.filter (fun q => s.cornerAt u v q ∈ s.exceptional)
  let F := T.filter (fun q => s.cornerAt u v q ∉ s.exceptional)
  have he : E.card ≤ s.M*s.M := by
    have h : E.card ≤ (s.exceptional ×ˢ range s.m).card := by
      apply card_le_card_of_injOn (fun q => (s.cornerAt u v q,q.1))
      · intro q hq
        obtain ⟨hq',hmem⟩ := mem_filter.mp hq
        exact mem_product.mpr ⟨hmem,mem_range.mpr (s.query_iff.mp (ht hq')).1⟩
      · intro q _ r _ hqr
        exact s.corner_inj u v (congrArg Prod.snd hqr) (congrArg Prod.fst hqr)
    rw [card_product,card_range] at h
    exact h.trans s.exceptional_size
  have hgood : F.card ≤ (Icc 1 (2*s.M) ×ˢ Icc 1 (2*s.M)).card := by
    apply card_le_card_of_injOn (s.cornerAt u v)
    · intro q hq
      have hq' := ht (mem_filter.mp hq).1
      exact mem_product.mpr ⟨mem_Icc.mpr (s.coord_range q hq' false u),
        mem_Icc.mpr (s.coord_range q hq' true v)⟩
    · intro q hq r hr hqr
      obtain ⟨hq',hnq⟩ := mem_filter.mp hq
      obtain ⟨hr',hnr⟩ := mem_filter.mp hr
      obtain ⟨hm,hi⟩ := hf q hq'
      obtain ⟨hm',hi'⟩ := hf r hr'
      rcases lt_trichotomy q.1 r.1 with hlt|heq|hgt
      · exact (hnq (s.collision (ht hr') hlt hqr hm hi (by rwa [hqr]))).elim
      · exact s.corner_inj u v heq hqr
      · exact (hnr (s.collision (ht hq') hgt hqr.symm hm' hi' (by rwa [← hqr]))).elim
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hgood
  have hsum : E.card + F.card = T.card := card_filter_add_card_filter_not ..
  calc
    _ = E.card + F.card := hsum.symm
    _ ≤ s.M*s.M + (2*s.M)*(2*s.M) := Nat.add_le_add he hgood
    _ = 5*(s.M*s.M) := by ring

end Scales
end TwoAnchorCounter

namespace TwoAnchorCounter
open Finset

namespace Scales
variable (s : Scales)

theorem code_count (D : Rule) (u v : Slot) (T : Finset Q) (ht : T ⊆ s.queries)
    (hf : ∀ q ∈ T, s.reads D u v q ∈ s.cloud ∧ s.inRect q (s.reads D u v q)) :
    T.card ≤ 5*(s.M*s.M) := by
  obtain ⟨a,i,c⟩ := u
  obtain ⟨b,j,d⟩ := v
  have h5 : s.M*s.M ≤ 5*(s.M*s.M) := by omega
  cases a <;> cases b
  · apply le_trans _ h5
    apply s.blindY T ht (fun k x =>
      D (false,i,c) (false,j,d) (s.xb i k x) (s.xb j k x) true)
    exact fun q hq => (hf q hq).2.2
  · apply s.cross_count T ht i j (fun z => D (false,i,c) (true,j,d) z.1 z.2)
    exact hf
  · apply s.cross_count T ht j i (fun z => D (true,i,c) (false,j,d) z.2 z.1)
    exact hf
  · apply le_trans _ h5
    apply s.blindX T ht (fun k y =>
      D (true,i,c) (true,j,d) (s.yb i k y) (s.yb j k y) false)
    exact fun q hq => (hf q hq).2.1

theorem not_covers (D : Rule) : ¬ s.covers D := by
  classical
  intro h
  let T : Slot × Slot → Finset Q := fun c =>
    s.queries.filter fun q =>
      s.reads D c.1 c.2 q ∈ s.cloud ∧ s.inRect q (s.reads D c.1 c.2 q)
  have sub : s.queries ⊆ univ.biUnion T := by
    intro q hq
    obtain ⟨u,v,hm,hi⟩ := h q hq
    exact mem_biUnion.mpr ⟨(u,v),mem_univ _,mem_filter.mpr ⟨hq,hm,hi⟩⟩
  have hb : ∀ c ∈ (univ : Finset (Slot × Slot)), (T c).card ≤ 5*(s.M*s.M) :=
    fun c _ => s.code_count D c.1 c.2 _ (filter_subset _ _)
      (fun _ hq => (mem_filter.mp hq).2)
  have hle := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ hb)
  have hcard : (univ : Finset (Slot × Slot)).card = 576 := by
    simp [Slot,Clone,Fintype.card_prod]
  rw [s.query_size,hcard,← mul_assoc 576 5,mul_comm 576] at hle
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right s.many (Nat.mul_pos s.mp s.mp))) hle

end Scales

theorem impossible (s : Scales) :
    ¬ ∃ L, Consistent (family (2*s.M+1) s.cloud) L ∧
      Wins (family (2*s.M+1) s.cloud) L := by
  rintro ⟨L,hc,hw⟩
  obtain ⟨D,hd⟩ := s.learner_covers L hc hw
  exact s.not_covers D hd

end TwoAnchorCounter

theorem Conjectures.Cuts.Refuted5a62c154cd7cac7425f0bd9 : ¬ (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let score {X : Type} (L : Finset (X × Bool) → X → Bool) (K : Finset (X × Bool))
      (w : Finset (X × Bool) → ℝ) (p : X × Bool) : ℝ :=
    ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0
  let unforced {X : Type} (G : Set (X → Bool)) (K : Finset (X × Bool)) (p : X × Bool) : Prop :=
    ∃ h ∈ G, fits h K ∧ h p.1 ≠ p.2
  let edge {X : Type} (G : Set (X → Bool)) (K : Finset (X × Bool)) (p q : X × Bool) : Prop :=
    unforced G K p ∧ unforced G K q ∧
    (∃ h ∈ G, h p.1 = p.2 ∧ h q.1 = q.2) ∧
    (∃ h ∈ G, h p.1 ≠ p.2 ∧ h q.1 = q.2) ∧
    (∃ h ∈ G, h p.1 = p.2 ∧ h q.1 ≠ q.2) ∧
    (∃ h ∈ G, h p.1 ≠ p.2 ∧ h q.1 ≠ q.2)
  exact ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)), vc X G 2 →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ 2 ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ p ∈ S, ∀ q ∈ S, edge G K p q →
            (3:ℝ)/4 ≤ score L K w p ∨ (3:ℝ)/4 ≤ score L K w q) := by
  intro h
  obtain ⟨s⟩ := TwoAnchorCounter.scales_exist
  exact TwoAnchorCounter.impossible s
    (h _ (by infer_instance) _ (TwoAnchorCounter.vc_bound (2*s.M+1) s.cloud))
