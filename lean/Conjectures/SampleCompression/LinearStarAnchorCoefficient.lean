import Mathlib

/- Generalization of jasperg619's W6-P3 counterexample, Goldbach
   sub_37d4e66e3bc61aed60f6b87ce102a8a6, file Conjectures/Cuts/Refute10a38d8043de01f6820a1da1.lean.
   The original proof uses five copies and threshold two. We use τ+3 copies,
   keep the two-anchor budget and the 3/4 voting target, and allow any
   fixed natural star threshold τ. The field and model may depend on τ.
   No claim is made for more anchors. -/
namespace P6StarBudget

namespace StarCount

abbrev Point (F : Type) := F × F
abbrev Blk (F : Type) := F × F × F
abbrev Target (F : Type) := F × Point F × Point F
abbrev Token (F T R : Type) := ((Blk F) × T) ⊕ (Bool × (Point F) × R)
abbrev Seed (F R : Type) := (Bool × Point F) → R

variable {F T J R : Type} [Field F]

def side (p : Point F × Point F) (a : Bool) : Point F :=
  if a then p.2 else p.1

def intercept (k : F) (p : Point F) : F := p.2 - k * p.1

def block (z : Target F) : Blk F :=
  (z.1, intercept z.1 z.2.1, intercept z.1 z.2.2)

def onLine (b : Blk F) (a : Bool) (p : Point F) : Prop :=
  intercept b.1 p = if a then b.2.2 else b.2.1

def InSample (shift : Blk F → J → Equiv.Perm R) (z : Target F) (s : Seed F R) :
    Token F T R → Prop
  | .inl (b, _) => b = block z
  | .inr (a, i, r) => onLine (block z) a i ∧ i ≠ side z.2 a ∧
      ∃ j : J, r = shift (block z) j (s (a, i))


private def onPt (b : Blk F) (a : Bool) (w : F) : Point F :=
  (w, (if a then b.2.2 else b.2.1) + b.1 * w)

private theorem onPt_eq {b : Blk F} {a : Bool} {p : Point F} (h : onLine b a p) :
    onPt b a p.1 = p := by
  refine Prod.ext rfl ?_
  unfold onLine intercept at h
  simp only [onPt, ← h, sub_add_cancel]

private def liftB (b : Blk F) (u v : F) : Target F :=
  (b.1, onPt b false u, onPt b true v)

private theorem liftB_eq (z : Target F) : liftB (block z) z.2.1.1 z.2.2.1 = z := by
  simp [liftB, onPt, block, intercept]

private def slope (p i : Point F) : F :=
  (i.2 - p.2) / (i.1 - p.1)

private theorem slope_eq {z : Target F} {a : Bool} {i : Point F}
    (h : onLine (block z) a i) (hn : i ≠ side z.2 a) :
    slope (side z.2 a) i = z.1 := by
  have hh : intercept z.1 i = intercept z.1 (side z.2 a) := by
    cases a <;> exact h
  unfold intercept at hh
  have hc : i.1 ≠ (side z.2 a).1 := by
    intro he
    apply hn
    exact Prod.ext he (by rw [he] at hh; exact sub_left_inj.mp hh)
  apply (div_eq_iff (sub_ne_zero.mpr hc)).2
  linear_combination hh

private noncomputable def pickB (P : Blk F → Prop) : Blk F := by
  classical
  exact if h : ∃ b, P b then h.choose else (0,0,0)

private theorem pickB_eq {P : Blk F → Prop} {b : Blk F}
    (hp : P b) (h : ∀ c, P c → c = b) : pickB P = b := by
  classical
  have he : ∃ c, P c := ⟨b,hp⟩
  rw [pickB, dite_eq_left he]
  exact h _ he.choose_spec

private noncomputable def alter (s : Seed F R) (u : Bool × Point F)
    (π : Equiv.Perm R) : Seed F R := by
  classical
  exact fun x => if x = u then π (s x) else s x

omit [Field F] in
private theorem alter_here (s : Seed F R) (u : Bool × Point F) (π : Equiv.Perm R) :
    alter s u π u = π (s u) := by
  simp [alter]

omit [Field F] in
private theorem alter_there (s : Seed F R) {u v : Bool × Point F} (h : u ≠ v)
    (π : Equiv.Perm R) : alter s v π u = s u := by
  simp [alter, h]

omit [Field F] in
private theorem alter_back (s : Seed F R) (u : Bool × Point F) (π : Equiv.Perm R) :
    alter (alter s u π) u π.symm = s := by
  funext x
  by_cases hx : x = u
  · subst x; simp [alter_here]
  · simp [alter, hx]

-- A sample uses five field elements, plus a seed at every labelled endpoint.
-- The six ways a sample can fail to escape can each be described using four
-- field elements, a bounded choice of indices, and the same number of seeds.
private abbrev Kind (T J : Type) :=
  Unit ⊕ (Bool × J) ⊕ (T × T) ⊕ (Bool × T × Bool × J) ⊕ (Bool × J × J) ⊕
    (Bool × J × Bool × J)

private abbrev Message (F T J R : Type) :=
  Kind T J × (F × F × F × F) × Seed F R

private theorem miss_one [Fintype F] [Fintype T] [Fintype J] [Fintype R] [Nonempty R]
    (f : Message F T J R → Target F × Seed F R)
    (hq : 50 * (Fintype.card T + Fintype.card J + 1)^2 < Fintype.card F) :
    ∃ z : Target F, ∃ s : Seed F R, (z,s) ∉ Set.range f := by
  classical
  have hk : Fintype.card (Kind T J) < Fintype.card F := by
    apply lt_of_le_of_lt _ hq
    simp only [Kind, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_unit]
    nlinarith [Nat.zero_le (Fintype.card T), Nat.zero_le (Fintype.card J),
      Nat.zero_le (Fintype.card T * Fintype.card J)]
  have hs : 0 < Fintype.card (Seed F R) := Fintype.card_pos
  have ht : Fintype.card (Message F T J R) < Fintype.card (Target F × Seed F R) := by
    simp only [Message, Target, Point, Fintype.card_prod]
    convert Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right hk (show 0 < Fintype.card F ^ 4 by positivity)) hs using 1 <;>
      ring
  by_contra! hc
  have hsur : Function.Surjective f := by
    rintro ⟨z,s⟩
    exact hc z s
  exact (not_le.mpr ht) (Fintype.card_le_of_surjective f hsur)

private def epToken (shift : Blk F → J → Equiv.Perm R)
    (b : Blk F) (a : Bool) (i : Point F) (j : J) (s : Seed F R) : Token F T R :=
  .inr (a,i,shift b j (s (a,i)))

-- At a single endpoint we transmit the observed seed and undo its permutation
-- after recovering the block. Two different endpoints have separate seeds.
-- For two reads at the same endpoint the block can instead be sent explicitly.
private noncomputable def readMsg (shift : Blk F → J → Equiv.Perm R)
    (dec : Token F T R → Token F T R → Point F × Point F)
    (seen : Option (Token F T R) → Blk F → Prop) :
    Message F T J R → Target F × Seed F R
  | (.inl (), (k, u, v, _), s) =>
    let b := pickB fun c => seen none c ∧ c.1 = k
    (liftB b u v, s)
  | (.inr (.inl (a, j)), (i₁, i₂, u, v), s) =>
    let i := (i₁, i₂)
    let r := s (a,i)
    let b := pickB fun c => onLine c a i ∧ seen (some (.inr (a,i,r))) c
    (liftB b u v, alter s (a,i) (shift b j).symm)
  | (.inr (.inr (.inl (t, t'))), (k, l, r, v), s) =>
    let b := (k, l, r)
    let xy := dec (.inl (b,t)) (.inl (b,t'))
    (liftB b xy.1.1 v, s)
  | (.inr (.inr (.inr (.inl (rev, t, a, j)))), (k, l, r, u), s) =>
    let b := (k, l, r)
    let e : Token F T R := .inl (b,t)
    let x : Token F T R := epToken shift b a (onPt b a u) j s
    let xy := if rev then dec x e else dec e x
    ((k, xy), s)
  | (.inr (.inr (.inr (.inr (.inl (a, j, j'))))), (k, l, r, u), s) =>
    let b := (k, l, r)
    let i := onPt b a u
    ((k,dec (epToken shift b a i j s) (epToken shift b a i j' s)),s)
  | (.inr (.inr (.inr (.inr (.inr (a, j, a', j'))))), (x, u, y, v), s) =>
    let i := (x,u)
    let i' := (y,v)
    let out := dec (.inr (a,i,s (a,i))) (.inr (a',i',s (a',i')))
    let z := (slope (side out a) i, out)
    let b := block z
    (z, alter (alter s (a',i') (shift b j').symm) (a,i) (shift b j).symm)

variable [Fintype F] [Fintype T] [Fintype J] [Fintype R] [Nonempty R]

-- The last clause also rules out recovering just the first coordinate from
-- two labels belonging to the block. This is needed for equal voting weights.
theorem escape (shift : Blk F → J → Equiv.Perm R)
    (dec : Token F T R → Token F T R → Point F × Point F)
    (seen : Option (Token F T R) → Blk F → Prop)
    (hroot : ∀ b c, seen none b → seen none c → b.1 = c.1 → b = c)
    (hsing : ∀ (a : Bool) (i : Point F) (r : R) (b c : Blk F),
      onLine b a i → onLine c a i → seen (some (.inr (a, i, r))) b →
      seen (some (.inr (a, i, r))) c → b = c)
    (hq : 50 * (Fintype.card T + Fintype.card J + 1)^2 < Fintype.card F) :
    ∃ z : Target F, ∃ s : Seed F R,
      ¬ seen none (block z) ∧
      (∀ (a : Bool) (i : Point F) (r : R), InSample (T := T) shift z s (.inr (a, i, r)) →
        ¬ seen (some (.inr (a, i, r))) (block z)) ∧
      (∀ u, InSample (T := T) shift z s u → ∀ v, InSample (T := T) shift z s v →
        dec u v ≠ z.2) ∧
      (∀ t t' : T, (dec (.inl (block z, t)) (.inl (block z, t'))).1 ≠ z.2.1) := by
  obtain ⟨z, s, bad⟩ := miss_one (readMsg shift dec seen) hq
  have hleft (t t' : T) :
      (dec (.inl (block z, t)) (.inl (block z, t'))).1 ≠ z.2.1 := by
    intro he
    apply bad
    refine ⟨(.inr (.inr (.inl (t,t'))), ((block z).1, (block z).2.1,
      (block z).2.2, z.2.2.1), s), ?_⟩
    simp only [readMsg, he]
    exact Prod.ext (liftB_eq z) rfl
  refine ⟨z, s, ?_, ?_, ?_, hleft⟩
  · intro he
    have hp : pickB (fun c => seen none c ∧ c.1 = z.1) = block z :=
      pickB_eq ⟨he, rfl⟩ fun c hc => hroot c _ hc.1 he hc.2
    apply bad
    refine ⟨(.inl (), (z.1, z.2.1.1, z.2.2.1, 0), s), ?_⟩
    simp only [readMsg, hp, liftB_eq]
  · intro a i r hi he
    rcases hi with ⟨hon, _, j, rfl⟩
    have hp : pickB (fun c => onLine c a i ∧
        seen (some (.inr (a,i,shift (block z) j (s (a,i))))) c) = block z :=
      pickB_eq ⟨hon, he⟩ fun c hc => hsing a i _ c _ hc.1 hon hc.2 he
    apply bad
    refine ⟨(.inr (.inl (a,j)), (i.1, i.2, z.2.1.1, z.2.2.1),
      alter s (a,i) (shift (block z) j)), ?_⟩
    simp only [readMsg, alter_here, hp, liftB_eq, alter_back]
  · intro u hu v hv he
    rcases u with ⟨b,t⟩ | ⟨a,i,r⟩ <;> rcases v with ⟨b',t'⟩ | ⟨a',i',r'⟩
    · change b = block z at hu
      change b' = block z at hv
      subst b b'
      exact hleft t t' (congrArg Prod.fst he)
    · change b = block z at hu
      subst b
      rcases hv with ⟨hon, _, j, rfl⟩
      apply bad
      refine ⟨(.inr (.inr (.inr (.inl (false,t,a',j)))),
        ((block z).1,(block z).2.1,(block z).2.2,i'.1),s), ?_⟩
      simp only [readMsg, onPt_eq hon, epToken, Bool.false_eq_true, ite_false, he]
      rfl
    · change b' = block z at hv
      subst b'
      rcases hu with ⟨hon, _, j, rfl⟩
      apply bad
      refine ⟨(.inr (.inr (.inr (.inl (true,t',a,j)))),
        ((block z).1,(block z).2.1,(block z).2.2,i.1),s), ?_⟩
      simp only [readMsg, onPt_eq hon, epToken, ite_true, he]
      rfl
    · rcases hu with ⟨hon, hne, j, rfl⟩
      rcases hv with ⟨hon', _, j', rfl⟩
      apply bad
      by_cases ha : (a,i) = (a',i')
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
        refine ⟨(.inr (.inr (.inr (.inr (.inl (a,j,j'))))),
          ((block z).1,(block z).2.1,(block z).2.2,i.1),s), ?_⟩
        simp only [readMsg, onPt_eq hon, epToken, he]
        rfl
      · refine ⟨(.inr (.inr (.inr (.inr (.inr (a,j,a',j'))))),
          (i.1,i.2,i'.1,i'.2),
          alter (alter s (a,i) (shift (block z) j)) (a',i') (shift (block z) j')), ?_⟩
        have h₁ : alter (alter s (a,i) (shift (block z) j)) (a',i') (shift (block z) j')
            (a,i) = shift (block z) j (s (a,i)) :=
          (alter_there _ ha _).trans (alter_here _ _ _)
        have h₂ : alter (alter s (a,i) (shift (block z) j)) (a',i') (shift (block z) j')
            (a',i') = shift (block z) j' (s (a',i')) := by
          rw [alter_here, alter_there s (Ne.symm ha)]
        simp only [readMsg, Prod.mk.eta, h₁, h₂, he, slope_eq hon hne, alter_back]

end StarCount

namespace StarTree

abbrev Leaf (τ d : ℕ) := Fin d → Fin (τ+3)

variable {τ d : ℕ}

def copy (t : Fin d) (s : Leaf τ d) (j : Fin (τ+3)) : Leaf τ d :=
  fun i => if i = t then s t + j else s i

@[simp] theorem copy_self (t : Fin d) (s : Leaf τ d) (j : Fin (τ+3)) :
    copy t s j t = s t + j := by simp [copy]

theorem copy_other {t i : Fin d} (s : Leaf τ d) (j : Fin (τ+3)) (h : i ≠ t) :
    copy t s j i = s i := by simp [copy, h]

def copyEquiv (t : Fin d) (j : Fin (τ+3)) : Equiv.Perm (Leaf τ d) where
  toFun s := copy t s j
  invFun s := copy t s (-j)
  left_inv s := by
    funext i
    by_cases h : i = t <;> simp [copy, h]
  right_inv s := by
    funext i
    by_cases h : i = t <;> simp [copy, h]

@[simp] theorem copyEquiv_apply (t : Fin d) (j : Fin (τ+3)) (s : Leaf τ d) :
    copyEquiv t j s = copy t s j := rfl

theorem copy_injective (t : Fin d) (s : Leaf τ d) : Function.Injective (copy t s) := by
  intro i j h
  have he := congrFun h t
  rw [copy_self, copy_self] at he
  exact add_left_cancel he

def Before (p q : Leaf τ d) : Prop :=
  ∃ k : Fin d, (∀ i, i < k → p i = q i) ∧ p k < q k

theorem before_or_before_of_ne {p q : Leaf τ d} (h : p ≠ q) : Before p q ∨ Before q p := by
  classical
  let D := Finset.univ.filter fun i : Fin d => p i ≠ q i
  have hn : D.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := D.min' hn
  have hk : p k ≠ q k := (Finset.mem_filter.mp (D.min'_mem hn)).2
  have he (i : Fin d) (hi : i < k) : p i = q i := by
    by_contra hne
    have hmem : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact (not_le_of_gt hi) (D.min'_le i hmem)
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact Or.inl ⟨k, he, hlt⟩
  · exact Or.inr ⟨k, fun i hi => (he i hi).symm, hgt⟩

theorem before_trans {p q r : Leaf τ d} (hpq : Before p q) (hqr : Before q r) :
    Before p r := by
  obtain ⟨a, ha, hp⟩ := hpq
  obtain ⟨b, hb, hq⟩ := hqr
  rcases lt_trichotomy a b with h | h | h
  · exact ⟨a, fun i hi => (ha i hi).trans (hb i (hi.trans h)), hp.trans_eq (hb a h)⟩
  · subst b
    exact ⟨a, fun i hi => (ha i hi).trans (hb i hi), hp.trans hq⟩
  · exact ⟨b, fun i hi => (ha i (hi.trans h)).trans (hb i hi), (ha b h).trans_lt hq⟩

def bad (t : Fin d) (s : Leaf τ d) (j : Fin (τ+3)) (p : Leaf τ d) : Prop :=
  (∃ i : Fin d, i < t ∧ (∀ u, u < i → p u = s u) ∧ s i < p i) ∨
  ((∀ i, i < t → p i = s i) ∧ p t = j)

@[simp] theorem bad_copy (t : Fin d) (s : Leaf τ d) (j k : Fin (τ+3)) :
    bad t s j (copy t s k) ↔ s t + k = j := by
  have he (i : Fin d) (hi : i < t) : copy t s k i = s i := copy_other s k hi.ne
  constructor
  · rintro (⟨i, hi, _, hgt⟩ | ⟨_, hj⟩)
    · exact (hgt.ne (he i hi).symm).elim
    · rwa [copy_self] at hj
  · exact fun h => Or.inr ⟨he, (copy_self t s k).trans h⟩

theorem bad_split {p q : Leaf τ d} {t : Fin d} {s : Leaf τ d} {j : Fin (τ+3)}
    (hpq : Before p q) (hp : bad t s j p) (hq : ¬ bad t s j q) :
    (∀ i, i < t → p i = q i) ∧ p t < q t ∧ p t = j := by
  obtain ⟨k, hk, hlt⟩ := hpq
  rcases hp with ⟨i, hi, hs, hgt⟩ | ⟨hs, hj⟩
  · exfalso
    apply hq
    left
    rcases lt_trichotomy k i with h | h | h
    · exact ⟨k, h.trans hi, fun u hu => (hk u hu).symm.trans (hs u (hu.trans h)),
        (hs k h).symm.trans_lt hlt⟩
    · subst k
      exact ⟨i, hi, fun u hu => (hk u hu).symm.trans (hs u hu), hgt.trans hlt⟩
    · exact ⟨i, hi, fun u hu => (hk u (hu.trans h)).symm.trans (hs u hu),
        hgt.trans_eq (hk i h)⟩
  · rcases lt_trichotomy k t with h | h | h
    · exact (hq (Or.inl ⟨k, h, fun u hu => (hk u hu).symm.trans (hs u (hu.trans h)),
        (hs k h).symm.trans_lt hlt⟩)).elim
    · subst k
      exact ⟨hk, hlt, hj⟩
    · exact (hq (Or.inr ⟨fun u hu => (hk u (hu.trans h)).symm.trans (hs u hu),
        (hk t h).symm.trans hj⟩)).elim

theorem bad_unique {p q : Leaf τ d} {t t' : Fin d} {s s' : Leaf τ d} {j j' : Fin (τ+3)}
    (hpq : Before p q) (hp : bad t s j p) (hq : ¬ bad t s j q)
    (hp' : bad t' s' j' p) (hq' : ¬ bad t' s' j' q) : t = t' ∧ j = j' := by
  obtain ⟨h, hlt, hj⟩ := bad_split hpq hp hq
  obtain ⟨h', hlt', hj'⟩ := bad_split hpq hp' hq'
  have he : t = t' :=
    le_antisymm (le_of_not_gt fun ht => hlt'.ne (h t' ht))
      (le_of_not_gt fun ht => hlt.ne (h' t ht))
  subst t'
  exact ⟨rfl, hj.symm.trans hj'⟩

theorem bad_triple {p q r : Leaf τ d} (hpq : Before p q) (hqr : Before q r) :
    (∀ t s j, ¬ (bad t s j p ∧ ¬ bad t s j q ∧ ¬ bad t s j r)) ∨
    (∀ t s j, ¬ (bad t s j p ∧ bad t s j q ∧ ¬ bad t s j r)) := by
  by_cases h : ∃ t s j, bad t s j p ∧ ¬ bad t s j q ∧ ¬ bad t s j r
  · right
    obtain ⟨t, s, j, hp, hq, hr⟩ := h
    rintro t' s' j' ⟨hp', hq', hr'⟩
    obtain ⟨ht, hj⟩ := bad_unique (before_trans hpq hqr) hp hr hp' hr'
    subst t'
    subst j'
    have hlt := (bad_split hpq hp hq).2.1
    have ep := (bad_split hpq hp hq).2.2
    have eq := (bad_split hqr hq' hr').2.2
    exact hlt.ne (ep.trans eq.symm)
  · exact Or.inl fun t s j hbad => h ⟨t, s, j, hbad⟩

end StarTree

namespace WeightedCounter
open Finset
variable {X : Type}
abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Learner (X : Type) := Sample X → X → Bool

def Fits (h : X → Bool) (U : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ U → h x = b

def Realizable (G : Set (X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ G, Fits h S

def Consistent (G : Set (X → Bool)) (L : Learner X) : Prop :=
  ∀ U, Realizable G U → L U ∈ G ∧ Fits (L U) U

def Star (G : Set (X → Bool)) (K W : Sample X) : Prop :=
  ∀ p ∈ W, ∃ h ∈ G, Fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2

def score (L : Learner X) (K : Sample X) (w : Sample X → ℝ) (p : X × Bool) : ℝ :=
  ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0

def Wins (τ : ℕ) (G : Set (X → Bool)) (L : Learner X) : Prop :=
  ∀ S, Realizable G S → ∃ K ⊆ S, K.card ≤ 2 ∧
    ∃ w : Sample X → ℝ, ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
    ∀ W ⊆ S, Star G K W → τ < W.card → ∃ p ∈ W, (3:ℝ)/4 ≤ score L K w p

def VCtwo (G : Set (X → Bool)) : Prop :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ G, ∀ x ∈ D, h x = f x) → D.card ≤ 2

theorem Fits.mono {g : X → Bool} {K S : Sample X}
    (h : Fits g S) (hs : K ⊆ S) : Fits g K := fun x b hx => h x b (hs hx)

theorem Realizable.mono {G : Set (X → Bool)} {K S : Sample X}
    (h : Realizable G S) (hs : K ⊆ S) : Realizable G K := by
  obtain ⟨g,hg,hfit⟩ := h
  exact ⟨g,hg,hfit.mono hs⟩

theorem mass_le {L : Learner X} {K : Sample X} {w : Sample X → ℝ} {p : X × Bool}
    (hpos : ∀ U ∈ K.powerset, 0 ≤ w U) (hn : ∑ U ∈ K.powerset, w U = 1)
    (hs : (3:ℝ)/4 ≤ score L K w p) (T : Finset (Sample X))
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
  have h3 : (∑ U ∈ K.powerset, bad U) + score L K w p = 1 := by
    unfold score
    rw [← sum_add_distrib,← hn]
    apply sum_congr rfl
    intro U _
    dsimp [bad]
    split <;> simp
  linarith

theorem dichotomy {K : Sample X} {w : Sample X → ℝ}
    (hk : K.card ≤ 2) (hn : ∑ U ∈ K.powerset, w U = 1) :
    (∃ U ∈ K.powerset, 1/4 < w U) ∨
      (K.card = 2 ∧ ∀ U ∈ K.powerset, w U = 1/4) := by
  classical
  by_cases hh : ∃ U ∈ K.powerset, 1/4 < w U
  · exact .inl hh
  right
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
  refine ⟨?_,heq⟩
  rw [sum_congr rfl heq,sum_const,nsmul_eq_mul,card_powerset] at hn
  interval_cases h : K.card <;> first | rfl | norm_num [h] at hn

end WeightedCounter

namespace WeightedCounter
open StarCount StarTree Finset
noncomputable section
abbrev I (τ : ℕ) := Fin (τ+3)
abbrev Cell (τ : ℕ) := (I τ) × (I τ)
abbrev Color (τ : ℕ) := Bool × (I τ)
abbrev BTest (τ : ℕ) := (I τ) ⊕ ((Color τ) × (Cell τ))
abbrev Leaves (τ : ℕ) (F : Type) [Fintype F] := Leaf τ (Fintype.card (Blk F))
abbrev Tok (τ : ℕ) (F : Type) [Fintype F] := Token F (BTest τ) (Leaves τ F)
abbrev Column (τ : ℕ) (F : Type) [Fintype F] := Bool × Tok τ F

variable {τ : ℕ}
variable {F : Type} [Field F] [Fintype F]

def idx (b : Blk F) := Fintype.equivFin (Blk F) b

def shift (b : Blk F) (j : (I τ)) : Equiv.Perm (Leaves τ F) :=
  copyEquiv (idx b) j

def mark (b : Blk F) (j : (I τ)) : Tok τ F := .inl (b,.inl j)
def cell (b : Blk F) (g : (Color τ)) (p : (Cell τ)) : Tok τ F := .inl (b,.inr (g,p))
def endpt (a : Bool) (i : Point F) (r : Leaves τ F) : Tok τ F := .inr (a,i,r)

def line (d : Bool) (p : (Cell τ)) : (I τ) := if d then p.2 else p.1

def belongs (p : Point F × Point F) (b : Blk F) : Prop :=
  onLine b false p.1 ∧ onLine b true p.2

inductive Raw (τ : ℕ) (F : Type) [Fintype F] where
  | pt (p : Point F × Point F)
  | tag (b : Blk F) (j : (I τ))
  | sheet (b : Blk F) (g : (Color τ)) (dir : Bool) (v : (I τ))
  | tip (b : Blk F) (a : Bool) (i : Point F) (s : Leaves τ F) (j : (I τ))

namespace Raw

def seen : Raw τ F → Blk F → Prop
  | pt p, b => belongs p b
  | tag b _, d => b = d
  | sheet b _ _ _, d => b = d
  | tip b _ _ _ _, d => b = d

def marker (b : Blk F) (j : (I τ)) : Raw τ F → Prop
  | pt p => belongs p b
  | tag d k => d = b ∧ k ≠ j
  | sheet d _ _ _ => d = b
  | tip d _ _ _ _ => d = b

def guardAt (b : Blk F) (g : (Color τ)) (p : (Cell τ)) : Raw τ F → Prop
  | pt _ => True
  | tag d k => ¬ (d = b ∧ (false,k) = g ∧ p.1 = 0)
  | sheet d h t v => ¬ (d = b ∧ h = g ∧ line t p = v)
  | tip d _ _ _ k => ¬ (d = b ∧ (true,k) = g ∧ p.1 = 0)

def pointAt (a : Bool) (i : Point F) (r : Leaves τ F) : Raw τ F → Prop
  | pt p => side p a ≠ i
  | tag _ _ => True
  | sheet _ _ _ _ => True
  | tip b c k s j => ¬ (c = a ∧ k = i ∧ bad (idx b) s j r)

def yes (h : Raw τ F) : Tok τ F → Prop
  | .inl (b,.inl j) => marker b j h
  | .inl (b,.inr (g,p)) => guardAt b g p h
  | .inr (a,i,r) => pointAt a i r h

def outside : Tok τ F → Prop
  | .inl _ => False
  | .inr (a,_,_) => a = true

def pick : Raw τ F → Point F × Point F
  | pt p => p
  | _ => (0,0)

theorem marker_seen {h : Raw τ F} {b : Blk F} {j : (I τ)} (hh : marker b j h) :
    h.seen b := by
  cases h <;> simp [marker,seen] at * <;> tauto

theorem seen_slope (h : Raw τ F) (b c : Blk F) (hb : h.seen b) (hc : h.seen c)
    (he : b.1 = c.1) : b = c := by
  cases h with
  | pt p =>
    simp [seen,belongs,onLine] at hb hc
    exact Prod.ext he (Prod.ext (hb.1.symm.trans (by rw [he]; exact hc.1))
      (hb.2.symm.trans (by rw [he]; exact hc.2)))
  | _ => simp [seen] at hb hc; exact hb.symm.trans hc

omit [Fintype F] in
theorem slope_unique {k l : F} {p q : Point F} (hne : p ≠ q)
    (hk : intercept k p = intercept k q) (hl : intercept l p = intercept l q) : k = l := by
  unfold intercept at *
  have hx : p.1 ≠ q.1 := by
    intro he
    apply hne
    exact Prod.ext he (by simpa [he] using hk)
  have hh : (l-k)*(p.1-q.1) = 0 := by linear_combination hk - hl
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hx))).symm

omit [Fintype F] in
theorem point_unique {k l : F} {p q : Point F} (hne : k ≠ l)
    (hk : intercept k p = intercept k q) (hl : intercept l p = intercept l q) :
    p = q := by
  by_contra h
  exact hne (slope_unique h hk hl)

theorem seen_point (h : Raw τ F) (a : Bool) (i : Point F) (r : Leaves τ F)
    (b c : Blk F) (hb : onLine b a i) (hc : onLine c a i)
    (h1 : h.seen b) (h2 : h.seen c) (hh : h.pointAt a i r) : b = c := by
  apply h.seen_slope b c h1 h2
  cases h with
  | pt p =>
    apply slope_unique (p := side p a) (q := i) hh
    · cases a
      · exact h1.1.trans hb.symm
      · exact h1.2.trans hb.symm
    · cases a
      · exact h2.1.trans hc.symm
      · exact h2.2.trans hc.symm
  | _ => simp [seen] at h1 h2; rw [← h1,← h2]

theorem seen_two {h : Raw τ F} {b c : Blk F} (hne : b ≠ c)
    (hb : h.seen b) (hc : h.seen c) :
    ∃ p, h = pt p ∧ belongs p b ∧ belongs p c := by
  cases h with
  | pt p => exact ⟨p,rfl,hb,hc⟩
  | _ => simp [seen] at hb hc; exact (hne (hb.symm.trans hc)).elim

theorem seen_unique {h h' : Raw τ F} {b c : Blk F} (hne : b ≠ c)
    (hb : h.seen b) (hc : h.seen c) (hb' : h'.seen b) (hc' : h'.seen c) :
    h = h' := by
  have hn : b.1 ≠ c.1 := fun he => hne (h.seen_slope b c hb hc he)
  obtain ⟨p,rfl,h1,h2⟩ := seen_two hne hb hc
  obtain ⟨q,rfl,h3,h4⟩ := seen_two hne hb' hc'
  have hp : p = q := Prod.ext (point_unique hn (h1.1.trans h3.1.symm) (h2.1.trans h4.1.symm))
    (point_unique hn (h1.2.trans h3.2.symm) (h2.2.trans h4.2.symm))
  rw [hp]
end Raw

open scoped Classical

def predict (c : Bool) (h : Raw τ F) (x : Column τ F) : Bool :=
  decide (if x.1 = c then h.yes x.2 else Raw.outside x.2)

def model (τ : ℕ) (F : Type) [Field F] [Fintype F] : Set (Column τ F → Bool) :=
  {f | ∃ c h, f = predict c h}

theorem predict_mem (c : Bool) (h : Raw τ F) : predict c h ∈ model τ F :=
  ⟨c,h,rfl⟩

@[simp] theorem predict_in (c : Bool) (h : Raw τ F) (t : Tok τ F) :
    predict c h (c,t) = true ↔ h.yes t := by simp [predict]

theorem predict_out {c d : Bool} (h : Raw τ F) (t : Tok τ F) (hne : c ≠ d) :
    predict d h (c,t) = true ↔ Raw.outside t := by simp [predict,hne]

end
end WeightedCounter

namespace WeightedCounter
open StarCount StarTree
noncomputable section
variable {τ : ℕ}
variable {F : Type} [Field F] [Fintype F]

abbrev View (τ : ℕ) (F : Type) [Fintype F] := Option (Raw τ F)

def holds (r : View τ F) (u : Tok τ F) : Prop :=
  match r with
  | none => Raw.outside u
  | some h => h.yes u

def Full (u v w : Tok τ F) : Prop :=
  ∀ A B C : Prop, ∃ r : View τ F, (holds r u ↔ A) ∧ (holds r v ↔ B) ∧ (holds r w ↔ C)

variable {x y z : Tok τ F}

theorem Full.rot (h : Full x y z) : Full y z x := by
  intro A B C
  obtain ⟨r,hx,hy,hz⟩ := h C A B
  exact ⟨r,hy,hz,hx⟩

theorem Full.swap (h : Full x y z) : Full y x z := by
  intro A B C
  obtain ⟨r,hx,hy,hz⟩ := h B A C
  exact ⟨r,hy,hx,hz⟩

theorem Full.tt (h : Full x y z) :
    ∃ r s, holds r x ∧ holds r y ∧ holds r z ∧ holds s x ∧ holds s y ∧ ¬ holds s z := by
  obtain ⟨r,hu,hv,hw⟩ := h True True True
  obtain ⟨s,ha,hb,hc⟩ := h True True False
  exact ⟨r,s,hu.mpr trivial,hv.mpr trivial,hw.mpr trivial,ha.mpr trivial,hb.mpr trivial,hc.mp⟩

theorem Full.ff (h : Full x y z) :
    ∃ r s, ¬ holds r x ∧ ¬ holds r y ∧ holds r z ∧ ¬ holds s x ∧ ¬ holds s y ∧ ¬ holds s z := by
  obtain ⟨r,hu,hv,hw⟩ := h False False True
  obtain ⟨s,ha,hb,hc⟩ := h False False False
  exact ⟨r,s,hu.mp,hv.mp,hw.mpr trivial,ha.mp,hb.mp,hc.mp⟩

theorem Full.ft (h : Full x y z) :
    ∃ r s, ¬ holds r x ∧ holds r y ∧ holds r z ∧ ¬ holds s x ∧ holds s y ∧ ¬ holds s z := by
  obtain ⟨r,hu,hv,hw⟩ := h False True True
  obtain ⟨s,ha,hb,hc⟩ := h False True False
  exact ⟨r,s,hu.mp,hv.mpr trivial,hw.mpr trivial,ha.mp,hb.mpr trivial,hc.mp⟩

theorem Full.tf (h : Full x y z) :
    ∃ r s, holds r x ∧ ¬ holds r y ∧ holds r z ∧ holds s x ∧ ¬ holds s y ∧ ¬ holds s z := by
  obtain ⟨r,hu,hv,hw⟩ := h True False True
  obtain ⟨s,ha,hb,hc⟩ := h True False False
  exact ⟨r,s,hu.mpr trivial,hv.mp,hw.mpr trivial,ha.mpr trivial,hb.mp,hc.mp⟩

theorem Full.ne (h : Full x y z) : x ≠ y := by
  obtain ⟨_,_,hx,hy,_⟩ := h.ft
  rintro rfl; exact hx hy

theorem Full.not_same (h : Full x y z) (P : View τ F → Prop)
    (hr : ∀ r, ¬ holds r x → ¬ holds r y → P r)
    (hs : ∀ r s, P r → P s → (holds r z ↔ holds s z)) : False := by
  obtain ⟨r,s,hx,hy,hz,ha,hb,hc⟩ := h.ff
  exact hc ((hs r s (hr r hx hy) (hr s ha hb)).mp hz)

theorem diff_mark {b : Blk F} {i j : (I τ)} {r : View τ F}
    (hi : ¬ holds r (mark b i)) (hj : holds r (mark b j)) :
    r = some (.tag b i) := by
  cases r with
  | none => exact False.elim hj
  | some r =>
    cases r with
    | tag d k =>
      change ¬(d = b ∧ k ≠ i) at hi
      change d = b ∧ k ≠ j at hj
      have hk : k = i := by_contra fun h => hi ⟨hj.1,h⟩
      rw [hk,hj.1]
    | _ => exact (hi hj).elim

theorem mark_view {b : Blk F} {j : (I τ)} {r : View τ F} (hh : holds r (mark b j)) :
    ∃ h, r = some h ∧ h.seen b := by
  cases r with
  | none => exact hh.elim
  | some h => exact ⟨h,rfl,Raw.marker_seen (j := j) hh⟩

theorem no_MM (b c : Blk F) (j k : (I τ)) (z : Tok τ F) :
    ¬ Full (mark b j) (mark c k) z := by
  intro h
  by_cases he : b = c
  · subst c
    obtain ⟨r,s,hx,hy,hz,ha,hb,hc⟩ := h.ft
    rw [diff_mark hx hy] at hz
    rw [diff_mark ha hb] at hc
    exact hc hz
  obtain ⟨r,s,hx,hy,hz,ha,hb,hc⟩ := h.tt
  obtain ⟨u,rfl,hu⟩ := mark_view hx
  obtain ⟨v,rfl,hv⟩ := mark_view ha
  have eq := Raw.seen_unique he hu (Raw.marker_seen (j := k) hy) hv
    (Raw.marker_seen (j := k) hb)
  exact hc (eq ▸ hz)

theorem diff_point {a : Bool} {i : Point F} {p q : Leaves τ F} {r : View τ F}
    (hp : ¬ holds r (endpt a i p)) (hq : holds r (endpt a i q)) :
    ∃ b s j, r = some (.tip b a i s j) ∧ bad (idx b) s j p ∧ ¬ bad (idx b) s j q := by
  cases r with
  | none => exact (hp hq).elim
  | some r =>
    cases r with
    | tip b c k s j =>
      change ¬¬(c = a ∧ k = i ∧ bad (idx b) s j p) at hp
      obtain ⟨rfl,rfl,hb⟩ := not_not.mp hp
      exact ⟨b,s,j,rfl,hb,fun h => hq ⟨rfl,rfl,h⟩⟩
    | _ => exact (hp hq).elim

theorem tip_invariant {a : Bool} {i : Point F} {z : Tok τ F} {p q : Leaves τ F}
    (h : Full (endpt a i p) (endpt a i q) z)
    (fixed : ∀ b s s' j, holds (some (.tip b a i s j)) z ↔
      holds (some (.tip b a i s' j)) z) : False := by
  have ordered {p q : Leaves τ F} (h' : Full (endpt a i p) (endpt a i q) z)
      (ho : Before p q) : False := by
    obtain ⟨r,s,hx,hy,hz,ha,hb,hc⟩ := h'.ft
    obtain ⟨b,u,j,rfl,h1,h2⟩ := diff_point hx hy
    obtain ⟨c,v,k,rfl,h3,h4⟩ := diff_point ha hb
    obtain ⟨hbc,rfl⟩ := bad_unique ho h1 h2 h3 h4
    have eq := (Fintype.equivFin (Blk F)).injective hbc
    subst c
    exact hc ((fixed b u v j).mp hz)
  have hn : p ≠ q := by intro e; subst q; exact h.ne rfl
  rcases before_or_before_of_ne hn with h'|h'
  · exact ordered h h'
  · exact ordered h.swap h'

theorem no_same_tree (a : Bool) (i : Point F) (p q r : Leaves τ F) :
    ¬ Full (endpt a i p) (endpt a i q) (endpt a i r) := by
  have ordered {p q r : Leaves τ F} (hpq : Before p q) (hqr : Before q r)
      (h : Full (endpt a i p) (endpt a i q) (endpt a i r)) : False := by
    obtain ⟨u,_,ha,hb,hc,_⟩ := h.ft
    obtain ⟨b,s,j,rfl,hbad,hgood⟩ := diff_point ha hb
    -- The second row needs p,q wrong, r right.
    obtain ⟨_,v',_,_,_,hq,hr,hp⟩ := h.rot.ft
    obtain ⟨b',s',j',rfl,hbad',hgood'⟩ := diff_point hq hr
    rcases bad_triple hpq hqr with h₁|h₂
    · exact h₁ _ _ _ ⟨hbad,hgood,fun h0 => hc ⟨rfl,rfl,h0⟩⟩
    · exact h₂ _ _ _ ⟨(not_not.mp hp).2.2,hbad',hgood'⟩
  have two {p q r : Leaves τ F} (hpq : Before p q)
      (h : Full (endpt a i p) (endpt a i q) (endpt a i r)) : False := by
    have hn : q ≠ r := by intro e; subst r; exact h.rot.ne rfl
    rcases before_or_before_of_ne hn with hqr|hrq
    · exact ordered hpq hqr h
    have hn' : p ≠ r := by intro e; subst r; exact h.rot.rot.ne rfl
    rcases before_or_before_of_ne hn' with hpr|hrp
    · exact ordered hpr hrq h.rot.rot.swap
    · exact ordered hrp hpq h.rot.rot
  intro h
  have hn : p ≠ q := by intro e; subst q; exact h.ne rfl
  rcases before_or_before_of_ne hn with h'|h'
  · exact two h' h
  · exact two h' h.swap

theorem point_pair_eq {a d : Bool} {i k : Point F} {p q : Leaves τ F}
    (hd : (a,i) ≠ (d,k)) :
    ∀ h h' : View τ F, ¬ holds h (endpt a i p) → ¬ holds h (endpt d k q) →
      ¬ holds h' (endpt a i p) → ¬ holds h' (endpt d k q) → h = h' := by
  have classify (r : View τ F) (ha : ¬ holds r (endpt a i p)) (hk : ¬ holds r (endpt d k q)) :
      r = (if a = d then none else some (.pt (if a then (k,i) else (i,k)))) := by
    cases r with
    | none =>
      change ¬ a = true at ha
      change ¬ d = true at hk
      simp [Bool.eq_false_iff.mpr ha,Bool.eq_false_iff.mpr hk]
    | some r =>
      cases r with
      | pt z =>
        have hi : side z a = i := not_not.mp ha
        have hj : side z d = k := not_not.mp hk
        obtain ⟨x,y⟩ := z
        cases a <;> cases d <;> simp [side] at hi hj <;> subst i k <;> simp_all
      | tip b t l s j =>
        have h1 : t = a ∧ l = i ∧ bad (idx b) s j p := not_not.mp ha
        have h2 : t = d ∧ l = k ∧ bad (idx b) s j q := not_not.mp hk
        exact (hd (Prod.ext (h1.1.symm.trans h2.1) (h1.2.1.symm.trans h2.2.1))).elim
      | _ => exact (ha True.intro).elim
  intro h h' h1 h2 h3 h4
  exact (classify h h1 h2).trans (classify h' h3 h4).symm

theorem no_PP (a d : Bool) (i k : Point F) (p q : Leaves τ F) (z : Tok τ F) :
    ¬ Full (endpt a i p) (endpt d k q) z := by
  intro h
  by_cases hd : (a,i) = (d,k)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
    rcases z with ⟨b,j|⟨g,c⟩⟩|⟨t,x,r⟩
    · exact tip_invariant h (fun _ _ _ _ => Iff.rfl)
    · exact tip_invariant h (fun _ _ _ _ => Iff.rfl)
    · by_cases he : (a,i) = (t,x)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact no_same_tree a i p q r h
      apply tip_invariant h
      intro b s s' j
      change (¬ (a = t ∧ i = x ∧ bad (idx b) s j r)) ↔
        (¬ (a = t ∧ i = x ∧ bad (idx b) s' j r))
      simp only [Prod.mk.injEq] at he
      tauto
  obtain ⟨r,s,hx,hy,hz,ha,hb,hc⟩ := h.ff
  have he := point_pair_eq (p := p) (q := q) hd r s hx hy ha hb
  exact hc (he ▸ hz)

end
end WeightedCounter

namespace WeightedCounter
open StarCount StarTree
noncomputable section
variable {τ : ℕ}
variable {F : Type} [Field F] [Fintype F]

omit [Field F] in
theorem fail_guard {r : Raw τ F} {b : Blk F} {g : (Color τ)} {p : (Cell τ)}
    (hp : ¬ r.guardAt b g p) :
    (∃ j, r = .tag b j ∧ g = (false,j) ∧ p.1 = 0) ∨
    (∃ d v, r = .sheet b g d v ∧ line d p = v) ∨
    (∃ a i s j, r = .tip b a i s j ∧ g = (true,j) ∧ p.1 = 0) := by
  cases r with
  | pt _ => exact (hp True.intro).elim
  | tag t j =>
    simp [Raw.guardAt] at hp
    exact Or.inl ⟨j,by rw [hp.1],hp.2.1.symm,hp.2.2⟩
  | sheet t h d v =>
    simp [Raw.guardAt] at hp
    exact Or.inr (Or.inl ⟨d,v,by rw [hp.1,hp.2.1],hp.2.2⟩)
  | tip t a i s j =>
    simp [Raw.guardAt] at hp
    exact Or.inr (Or.inr ⟨a,i,s,j,by rw [hp.1],hp.2.1.symm,hp.2.2⟩)

omit [Field F] in
theorem guard_other {r : Raw τ F} {b c : Blk F} {g h : (Color τ)} {p q : (Cell τ)}
    (hneq : (b,g) ≠ (c,h)) (hp : ¬ r.guardAt b g p) : r.guardAt c h q := by
  rcases fail_guard hp with ⟨j,rfl,rfl,_⟩|⟨d,v,rfl,_⟩|⟨a,i,s,j,rfl,rfl,_⟩ <;>
    exact fun h0 => hneq (Prod.ext h0.1 h0.2.1)

theorem marker_guard {r : View τ F} {b c : Blk F} {j : (I τ)} {g : (Color τ)} {p : (Cell τ)}
    (hm : holds r (mark c j)) (hp : ¬ holds r (cell b g p)) : b = c := by
  obtain ⟨u,rfl,hs⟩ := mark_view hm
  rcases fail_guard (r := u) (b := b) (g := g) (p := p) hp with
    ⟨k,rfl,_,_⟩|⟨d,v,rfl,_⟩|⟨a,i,s,k,rfl,_,_⟩ <;> exact hs

theorem guard_line {b : Blk F} {g : (Color τ)} {p q z : (Cell τ)}
    (h : Full (cell b g p) (cell b g q) (cell b g z)) :
    ∃ d : Bool, line d p = line d q ∧ line d p ≠ line d z := by
  obtain ⟨r,_,hp,hq,hz,_⟩ := h.ff
  cases r with
  | none => exact False.elim hz
  | some r =>
    change ¬ r.guardAt b g p at hp
    change ¬ r.guardAt b g q at hq
    change r.guardAt b g z at hz
    rcases fail_guard hp with ⟨k,rfl,rfl,hp'⟩|⟨d,v,rfl,hp'⟩|⟨a,i,s,k,rfl,rfl,hp'⟩
    · simp [Raw.guardAt] at hq hz
      exact ⟨false,hp'.trans hq.symm,fun he => hz (he.symm.trans hp')⟩
    · simp [Raw.guardAt] at hq hz
      exact ⟨d,hp'.trans hq.symm,fun he => hz (he.symm.trans hp')⟩
    · simp [Raw.guardAt] at hq hz
      exact ⟨false,hp'.trans hq.symm,fun he => hz (he.symm.trans hp')⟩

theorem no_CCC (b : Blk F) (g : (Color τ)) (p q z : (Cell τ)) :
    ¬ Full (cell b g p) (cell b g q) (cell b g z) := by
  intro h
  obtain ⟨a,ha,hna⟩ := guard_line h
  obtain ⟨d,hd,hnd⟩ := guard_line h.rot
  obtain ⟨e,he,hne⟩ := guard_line h.rot.rot
  have had : a ≠ d := by rintro rfl; exact hna (ha.trans hd)
  have hde : d ≠ e := by rintro rfl; exact hnd (hd.trans he)
  have hea : e ≠ a := by rintro rfl; exact hne (he.trans ha)
  exact hea ((Bool.eq_not_of_ne hde.symm).trans (Bool.eq_not_of_ne had).symm)

theorem guard_diff {b : Blk F} {g : (Color τ)} {p q : (Cell τ)} {z : Tok τ F}
    (h : Full (cell b g p) (cell b g q) z)
    (hf : ∀ d v, holds (some (.sheet b g d v)) z) : p.1 = 0 ∧ q.1 ≠ 0 := by
  obtain ⟨_,s,_,_,_,hp,hq,hz⟩ := h.ft
  cases s with
  | none => exact False.elim hq
  | some u =>
    change ¬ u.guardAt b g p at hp
    change u.guardAt b g q at hq
    rcases fail_guard hp with ⟨k,rfl,rfl,hp'⟩|⟨d,v,rfl,_⟩|⟨a,i,s,k,rfl,rfl,hp'⟩
    · exact ⟨hp',fun he => hq ⟨rfl,rfl,he⟩⟩
    · exact (hz (hf d v)).elim
    · exact ⟨hp',fun he => hq ⟨rfl,rfl,he⟩⟩

theorem no_CC (b c : Blk F) (g f : (Color τ)) (p q : (Cell τ)) (z : Tok τ F) :
    ¬ Full (cell b g p) (cell c f q) z := by
  intro h
  by_cases hne : (b,g) ≠ (c,f)
  · have outside (r : View τ F) (ha : ¬ holds r (cell b g p))
        (hb : ¬ holds r (cell c f q)) : r = none := by
      cases r with
      | none => rfl
      | some u => exact (hb (guard_other (r := u) (p := p) (q := q) hne ha)).elim
    obtain ⟨r,s,hp,hq,hz,ha,hb,hc⟩ := h.ff
    rw [outside r hp hq] at hz
    rw [outside s ha hb] at hc
    exact hc hz
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (not_not.mp hne)
  by_cases hf : ∀ d v, holds (some (.sheet b g d v)) z
  · exact (guard_diff h hf).2 (guard_diff h.swap hf).1
  rcases z with ⟨t,j|⟨k,u⟩⟩|⟨a,i,r⟩
  · obtain ⟨s,_,hp,_,hz,_⟩ := h.ft
    have e := marker_guard (c := t) (j := j) (r := s) (b := b) (g := g) (p := p) hz hp
    exact hf (fun _ _ => e)
  · by_cases ht : (b,g) = (t,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
      exact no_CCC b g p q u h
    exact hf (fun _ _ he => ht (Prod.ext he.1 he.2.1))
  · exact hf (fun _ _ => True.intro)

theorem no_MCP (c : Blk F) (j : (I τ)) (b : Blk F) (g : (Color τ)) (p : (Cell τ))
    (a : Bool) (i : Point F) (r : Leaves τ F) :
    ¬ Full (mark c j) (cell b g p) (endpt a i r) := by
  intro h
  obtain ⟨_,s,_,_,_,hm,hp,hx⟩ := h.tf
  have he := marker_guard hm hp
  subst c
  have hg : g.1 = true := by
    cases s with
    | none => exact False.elim hm
    | some u =>
      change ¬ u.guardAt b g p at hp
      rcases fail_guard hp with ⟨k,rfl,_,_⟩|⟨d,v,rfl,_⟩|⟨l,o,t,k,rfl,rfl,_⟩
      · exact (hx True.intro).elim
      · exact (hx True.intro).elim
      · rfl
  have outside (s : View τ F) (hm : ¬ holds s (mark b j)) (hp : ¬ holds s (cell b g p)) :
      s = none := by
    cases s with
    | none => rfl
    | some u =>
      change ¬ u.guardAt b g p at hp
      rcases fail_guard hp with ⟨k,rfl,rfl,_⟩|⟨d,v,rfl,_⟩|⟨l,o,t,k,rfl,_,_⟩
      · contradiction
      · exact (hm rfl).elim
      · exact (hm rfl).elim
  obtain ⟨u,v,h1,h2,h3,h4,h5,h6⟩ := h.ff
  rw [outside u h1 h2] at h3
  rw [outside v h4 h5] at h6
  exact h6 h3

theorem no_full (x y z : Tok τ F) : ¬ Full x y z := by
  intro h
  rcases x with ⟨b,j|⟨g,p⟩⟩|⟨a,i,r⟩ <;>
    rcases y with ⟨b',j'|⟨g',p'⟩⟩|⟨a',i',r'⟩ <;>
    rcases z with ⟨b'',j''|⟨g'',p''⟩⟩|⟨a'',i'',r''⟩ <;>
    first
    | exact no_MM _ _ _ _ _ h
    | exact no_MM _ _ _ _ _ h.rot
    | exact no_MM _ _ _ _ _ h.rot.rot
    | exact no_CC _ _ _ _ _ _ _ h
    | exact no_CC _ _ _ _ _ _ _ h.rot
    | exact no_CC _ _ _ _ _ _ _ h.rot.rot
    | exact no_PP _ _ _ _ _ _ _ h
    | exact no_PP _ _ _ _ _ _ _ h.rot
    | exact no_PP _ _ _ _ _ _ _ h.rot.rot
    | exact no_MCP _ _ _ _ _ _ _ _ h
    | exact no_MCP _ _ _ _ _ _ _ _ h.rot
    | exact no_MCP _ _ _ _ _ _ _ _ h.rot.rot
    | exact no_MCP _ _ _ _ _ _ _ _ h.swap
    | exact no_MCP _ _ _ _ _ _ _ _ h.swap.rot
    | exact no_MCP _ _ _ _ _ _ _ _ h.swap.rot.rot

open scoped Classical

theorem model_vc (F : Type) [Field F] [Fintype F] : VCtwo (model τ F) := by
  intro D hs
  let f : Column τ F → Bool := fun x => decide (¬ Raw.outside x.2)
  obtain ⟨_,⟨c,h,rfl⟩,hh⟩ := hs f
  have same (x : Column τ F) (hx : x ∈ D) : x.1 = c := by
    by_contra hne
    have he := hh x hx
    simp [predict,hne,f] at he
  by_contra! hbad
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp hbad
  obtain ⟨b,u⟩ := x
  obtain ⟨d,v⟩ := y
  obtain ⟨e,w⟩ := z
  have h1 : b = c := same _ hx
  have h2 : d = c := same _ hy
  have h3 : e = c := same _ hz
  subst b d e
  apply no_full u v w
  intro A B C
  obtain ⟨_,⟨t,r,rfl⟩,hf⟩ := hs
    (fun x => if x = (c,u) then decide A else if x = (c,v) then decide B else decide C)
  have hu : predict t r (c,u) = decide A := by simpa using hf _ hx
  have hv : predict t r (c,v) = decide B := by simpa [Ne.symm hxy] using hf _ hy
  have hw : predict t r (c,w) = decide C := by simpa [Ne.symm hxz,Ne.symm hyz] using hf _ hz
  by_cases he : c = t
  · subst t
    refine ⟨some r,?_⟩
    simp only [predict,↓reduceIte,decide_eq_decide] at hu hv hw
    exact ⟨hu,hv,hw⟩
  refine ⟨none,?_⟩
  simp only [predict,ite_eq_right he,decide_eq_decide] at hu hv hw
  exact ⟨hu,hv,hw⟩

end
end WeightedCounter

namespace WeightedCounter
open Finset StarCount StarTree
noncomputable section
open scoped Classical

variable {τ : ℕ}
variable {F : Type} [Field F] [Fintype F]
abbrev Random (τ : ℕ) (F : Type) [Fintype F] := Seed F (Leaves τ F)
abbrev Lit (τ : ℕ) (F : Type) [Fintype F] := Column τ F × Bool

def lit (c : Bool) (u : Tok τ F) : Lit τ F := ((c,u),true)
def presented (z : Target F) (s : Random τ F) (u : Tok τ F) : Prop :=
  InSample shift z s u
def trial (c : Bool) (z : Target F) (s : Random τ F) : Sample (Column τ F) :=
  (univ.filter (presented z s)).image (lit c)

variable {c : Bool} {z : Target F} {s : Random τ F} {K : Sample (Column τ F)}

omit [Field F] in
theorem lit_injective (c : Bool) : Function.Injective (lit (τ := τ) (F := F) c) :=
  fun _ _ he => congrArg (fun p => p.1.2) he

theorem lit_mem {u : Tok τ F} (h : presented z s u) : lit c u ∈ trial c z s :=
  mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem trial_mem {p : Lit τ F} (h : p ∈ trial c z s) :
    ∃ u, presented z s u ∧ p = lit c u := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact ⟨u,(mem_filter.mp hu).2,rfl⟩

theorem pt_fits (c : Bool) (z : Target F) (s : Random τ F) :
    Fits (predict c (.pt z.2)) (trial c z s) := by
  intro x y h
  obtain ⟨u,hu,hxy⟩ := trial_mem h
  change (x,y) = ((c,u),true) at hxy
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
  apply (predict_in ..).mpr
  rcases u with ⟨d,j|⟨g,p⟩⟩|⟨a,i,r⟩
  · change d = block z at hu
    subst d
    exact ⟨rfl,rfl⟩
  · exact True.intro
  · exact Ne.symm hu.2.1

theorem trial_real (c : Bool) (z : Target F) (s : Random τ F) :
    Realizable (model τ F) (trial c z s) :=
  ⟨_,predict_mem c (.pt z.2),pt_fits c z s⟩

structure Anchors (c : Bool) (z : Target F) (s : Random τ F) (K : Sample (Column τ F)) : Prop where
  sub : K ⊆ trial c z s
  small : K.card ≤ 2

-- Any one anchor excludes at most one witness. Of τ+3 candidates
-- at least τ+1 survive and form a private star.
theorem Anchors.build (hk : Anchors c z s K) (f : (I τ) → Tok τ F) (row : (I τ) → Raw τ F)
    (ban : Tok τ F → (I τ))
    (hs : ∀ i, presented z s (f i))
    (hb : ∀ u, presented z s u → ∀ i, ¬ (row i).yes u → ban u = i)
    (he : ∀ i j, (row i).yes (f j) ↔ j ≠ i) :
    ∃ W ⊆ trial c z s, Star (model τ F) K W ∧ τ < W.card ∧
      ∀ p ∈ W, ∃ i, p = lit c (f i) := by
  let A := K.image (fun p => ban p.1.2)
  let D := univ \ A
  have hD : τ < D.card := by
    have hA : A.card ≤ 2 := card_image_le.trans hk.small
    have hu : (univ : Finset (I τ)).card = τ+3 := by simp [I]
    dsimp [D]
    rw [card_sdiff_of_subset (subset_univ A),hu]
    omega
  have hfit (i : (I τ)) (hi : i ∈ D) : Fits (predict c (row i)) K := by
    intro x y hp
    obtain ⟨u,hu,hxy⟩ := trial_mem (hk.sub hp)
    change (x,y) = ((c,u),true) at hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    apply (predict_in ..).mpr
    by_contra hn
    exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨_,hp,hb u hu i hn⟩)
  let g := fun i => lit c (f i)
  have hg : Function.Injective g := by
    intro i j heq
    have h0 := lit_injective c heq
    by_contra hne
    have h1 := (he i j).mpr (Ne.symm hne)
    rw [← h0] at h1
    exact (he i i).mp h1 rfl
  refine ⟨D.image g,?_,?_,by rwa [card_image_of_injective _ hg],?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact lit_mem (hs i)
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine ⟨_,predict_mem c (row i),hfit i hi,?_,?_⟩
    · intro q hq hne
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      exact (predict_in ..).mpr ((he i j).mpr (fun h => hne (congrArg g h)))
    · exact fun h => (he i i).mp ((predict_in ..).mp h) rfl
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨i,rfl⟩

def markBan : Tok τ F → (I τ)
  | .inl (_,.inl k) => k
  | .inl (_,.inr (g,_)) => g.2
  | .inr _ => 0

theorem Anchors.mark_star (hk : Anchors c z s K) :
    ∃ W ⊆ trial c z s, Star (model τ F) K W ∧ τ < W.card ∧
      ∀ p ∈ W, ∃ i, p = lit c (mark (block z) i) := by
  apply hk.build (mark (block z)) (Raw.tag (block z)) markBan
  · exact fun _ => rfl
  · rintro (⟨b,k|⟨g,p⟩⟩|⟨a,o,r⟩) hu j he
    · change b = block z at hu
      exact (not_not.mp (fun h => he ⟨hu.symm,h⟩) : j = k).symm
    · have h : block z = b ∧ (false,j) = g ∧ p.1 = 0 := not_not.mp he
      exact (congrArg Prod.snd h.2.1).symm
    · exact (he True.intro).elim
  · intro i j
    change (block z = block z ∧ i ≠ j) ↔ j ≠ i
    simp [ne_comm]

def cellBan (d : Bool) : Tok τ F → (I τ)
  | .inl (_,.inr (_,p)) => line (!d) p
  | _ => 0

def along (d : Bool) (v i : (I τ)) : (Cell τ) := if d then (i,v) else (v,i)

theorem Anchors.cell_star (hk : Anchors c z s K) (g : (Color τ)) (d : Bool) (v : (I τ)) :
    ∃ W ⊆ trial c z s, Star (model τ F) K W ∧ τ < W.card ∧
      ∀ p ∈ W, ∃ i, p = lit c (cell (block z) g (along d v i)) := by
  apply hk.build (fun i => cell (block z) g (along d v i))
    (Raw.sheet (block z) g (!d)) (cellBan d)
  · exact fun _ => rfl
  · rintro (⟨b,k|⟨g',p⟩⟩|⟨a,o,r⟩) hu j he
    · change b = block z at hu
      exact (he hu.symm).elim
    · have h : block z = b ∧ g = g' ∧ line (!d) p = j := not_not.mp he
      exact h.2.2
    · exact (he True.intro).elim
  · intro i j
    change (¬(block z = block z ∧ g = g ∧ line (!d) (along d v j) = i)) ↔ j ≠ i
    cases d <;> simp [line,along]

def branch (b : Blk F) (u : Leaves τ F) (k : (I τ)) : Leaves τ F :=
  copy (idx b) u (k - u (idx b))

omit [Field F] in
theorem branch_bad (b : Blk F) (u : Leaves τ F) (i j : (I τ)) :
    bad (idx b) u i (branch b u j) ↔ j = i := by
  unfold branch
  rw [bad_copy,add_sub_cancel]

theorem branch_mem (z : Target F) (s : Random τ F) (a : Bool) (p : Point F)
    (hon : onLine (block z) a p) (hne : p ≠ side z.2 a) (j : (I τ)) :
    presented z s (endpt a p (branch (block z) (s (a,p)) j)) :=
  ⟨hon,hne,_,rfl⟩

def tipBan (b : Blk F) : Tok τ F → (I τ)
  | .inl (_,.inr (g,_)) => g.2
  | .inr (_,_,r) => r (idx b)
  | _ => 0

theorem Anchors.end_star (hk : Anchors c z s K) (a : Bool) (p : Point F)
    (hon : onLine (block z) a p) (hne : p ≠ side z.2 a) :
    ∃ W ⊆ trial c z s, Star (model τ F) K W ∧ τ < W.card ∧
      ∀ q ∈ W, ∃ i, q = lit c (endpt a p (branch (block z) (s (a,p)) i)) := by
  apply hk.build (fun i => endpt a p (branch (block z) (s (a,p)) i))
    (Raw.tip (block z) a p (s (a,p))) (tipBan (block z))
  · exact branch_mem z s a p hon hne
  · rintro (⟨b,k|⟨g,t⟩⟩|⟨d,o,r⟩) hu j he
    · change b = block z at hu
      exact (he hu.symm).elim
    · have h : block z = b ∧ (true,j) = g ∧ t.1 = 0 := not_not.mp he
      exact (congrArg Prod.snd h.2.1).symm
    · have h : a = d ∧ p = o ∧ bad (idx (block z)) (s (a,p)) j r := not_not.mp he
      obtain ⟨rfl,rfl,hh⟩ := h
      obtain ⟨_,_,l,rfl⟩ := hu
      change bad _ _ _ (copy _ _ _) at hh
      rw [bad_copy] at hh
      exact (copy_self ..).trans hh
  · intro i j
    change (¬(a = a ∧ p = p ∧ bad (idx (block z)) (s (a,p)) i
      (branch (block z) (s (a,p)) j))) ↔ j ≠ i
    simp [branch_bad]

end
end WeightedCounter

namespace WeightedCounter
open Finset StarCount StarTree
noncomputable section
open scoped Classical
variable {τ : ℕ}
variable {F : Type} [Field F] [Fintype F]
variable {c : Bool} {z : Target F} {s : Random τ F} {K : Sample (Column τ F)}

-- With full = false we test just block questions and the first axis.
-- These are exactly the questions on which an outside component says false.
def Required (full : Bool) (p : Lit τ F) : Prop :=
  ¬ Raw.outside p.1.2 ∨ full = true

def Captures (full : Bool) (K S : Sample (Column τ F)) (f : Column τ F → Bool) : Prop :=
  ∀ W ⊆ S, Star (model τ F) K W → τ < W.card →
    (∀ p ∈ W, Required full p) → ∃ p ∈ W, f p.1 = p.2

variable {full : Bool} {f : Column τ F → Bool}

theorem Captures.mark_true (hc : Captures full K (trial c z s) f)
    (hk : Anchors c z s K) : ∃ j, f (c,mark (block z) j) = true := by
  obtain ⟨W,hs,hw,h3,hp⟩ := hk.mark_star
  have hreq : ∀ p ∈ W, Required full p := by
    intro p h
    obtain ⟨i,rfl⟩ := hp p h
    exact Or.inl (fun h0 => h0)
  obtain ⟨p,h,hf⟩ := hc W hs hw h3 hreq
  obtain ⟨i,rfl⟩ := hp p h
  exact ⟨i,hf⟩

theorem Captures.cell_true (hc : Captures full K (trial c z s) f)
    (hk : Anchors c z s K) (g : (Color τ)) (d : Bool) (v : (I τ)) :
    ∃ i, f (c,cell (block z) g (along d v i)) = true := by
  obtain ⟨W,hs,hw,h3,hp⟩ := hk.cell_star g d v
  have hreq : ∀ p ∈ W, Required full p := by
    intro p h
    obtain ⟨i,rfl⟩ := hp p h
    exact Or.inl (fun h0 => h0)
  obtain ⟨p,h,hf⟩ := hc W hs hw h3 hreq
  obtain ⟨i,rfl⟩ := hp p h
  exact ⟨i,hf⟩

theorem Captures.end_true (hc : Captures full K (trial c z s) f)
    (hk : Anchors c z s K) (a : Bool) (ha : a ≠ true ∨ full = true) (p : Point F)
    (hon : onLine (block z) a p) (hne : p ≠ side z.2 a) :
    ∃ r, f (c,endpt a p r) = true := by
  obtain ⟨W,hs,hw,h3,hp⟩ := hk.end_star a p hon hne
  have hreq : ∀ q ∈ W, Required full q := by
    intro q h
    obtain ⟨i,rfl⟩ := hp q h
    exact ha
  obtain ⟨q,h,hf⟩ := hc W hs hw h3 hreq
  obtain ⟨i,rfl⟩ := hp q h
  exact ⟨_,hf⟩

theorem Captures.read {d : Bool} {r : Raw τ F} (hc : Captures full K (trial c z s) (predict d r))
    (hk : Anchors c z s K) :
    d = c ∧ r.seen (block z) ∧ r.pick.1 = z.2.1 ∧ (full = true → r.pick = z.2) := by
  obtain ⟨j,hj⟩ := hc.mark_true hk
  have hd : c = d := by
    by_contra hne
    exact (predict_out r _ hne).mp hj
  subst d
  have hm := Raw.marker_seen (b := block z) (j := j) ((predict_in ..).mp hj)
  refine ⟨rfl,hm,?_⟩
  cases r with
  | tag b k =>
    change b = block z at hm
    subst b
    obtain ⟨i,hi⟩ := hc.cell_true hk (false,k) false 0
    exact ((predict_in ..).mp hi ⟨rfl,rfl,rfl⟩).elim
  | tip b a o u k =>
    change b = block z at hm
    subst b
    obtain ⟨i,hi⟩ := hc.cell_true hk (true,k) false 0
    exact ((predict_in ..).mp hi ⟨rfl,rfl,rfl⟩).elim
  | sheet b g dir v =>
    change b = block z at hm
    subst b
    obtain ⟨i,hi⟩ := hc.cell_true hk g dir v
    have he : line dir (along dir v i) = v := by cases dir <;> rfl
    exact ((predict_in ..).mp hi ⟨rfl,rfl,he⟩).elim
  | pt p =>
    have he (a : Bool) (ha : a ≠ true ∨ full = true) : side p a = side z.2 a := by
      by_contra hne
      have hon : onLine (block z) a (side p a) := by
        cases a
        · exact hm.1
        · exact hm.2
      obtain ⟨u,hu⟩ := hc.end_true hk a ha (side p a) hon hne
      exact ((predict_in ..).mp hu) rfl
    have hx : p.1 = z.2.1 := he false (Or.inl (by decide))
    exact ⟨hx,fun hf => Prod.ext hx (he true (Or.inr hf))⟩

def readRow (f : Column τ F → Bool) : Bool × Raw τ F :=
  if h : ∃ pair : Bool × Raw τ F, f = predict pair.1 pair.2 then Classical.choose h
  else (false,.pt (0,0))

theorem readRow_spec (hg : f ∈ model τ F) :
    f = predict (readRow f).1 (readRow f).2 := by
  obtain ⟨d,r,hr⟩ := hg
  have hh : ∃ pair : Bool × Raw τ F, f = predict pair.1 pair.2 := ⟨(d,r),hr⟩
  unfold readRow
  rw [dite_eq_left hh]
  exact Classical.choose_spec hh

variable (L : Learner (Column τ F))

def decision (c : Bool) (u v : Tok τ F) : Point F × Point F :=
  (readRow (L {lit c u,lit c v})).2.pick

def recognized (c : Bool) : Option (Tok τ F) → Blk F → Prop
  | none, _ => False
  | some u, b =>
    let result := (readRow (L {lit c u})).2
    result.seen b ∧ result.yes u

theorem recognizes_unique (c a : Bool) (i : Point F) (r : Leaves τ F) (b d : Blk F)
    (hb : onLine b a i) (hd : onLine d a i)
    (h : recognized L c (some (.inr (a,i,r))) b)
    (h' : recognized L c (some (.inr (a,i,r))) d) : b = d :=
  Raw.seen_point _ a i r b d hb hd h.1 h'.1 h.2

structure Miss (c : Bool) (z : Target F) (s : Random τ F) : Prop where
  single : ∀ (a : Bool) (i : Point F) (r : Leaves τ F), presented z s (endpt a i r) →
    ¬ recognized L c (some (endpt a i r)) (block z)
  pair : ∀ u, presented z s u → ∀ v, presented z s v → decision L c u v ≠ z.2
  left : ∀ t t' : (BTest τ),
    (decision L c (.inl (block z,t)) (.inl (block z,t'))).1 ≠ z.2.1

theorem choose_miss (c : Bool)
    (hq : 50 * (Fintype.card (BTest τ) + Fintype.card (I τ) + 1)^2 < Fintype.card F) :
    ∃ z s, Miss L c z s := by
  obtain ⟨z,s,_,hs,hp,hl⟩ := StarCount.escape shift (decision L c) (recognized L c)
    (fun _ _ h => False.elim h) (recognizes_unique L c) hq
  exact ⟨z,s,hs,hp,hl⟩

end
end WeightedCounter

namespace WeightedCounter
open Finset StarCount StarTree
noncomputable section
open scoped Classical

variable {τ : ℕ}
variable {F : Type} [Field F] [Fintype F]
variable {L : Learner (Column τ F)} {c : Bool} {z : Target F} {s : Random τ F}
variable {K U : Sample (Column τ F)}

theorem pair_encode (hu : U.Nonempty) (hsub : U ⊆ trial c z s) (hsize : U.card ≤ 2) :
    ∃ u v : Tok τ F, presented z s u ∧ presented z s v ∧ U = {lit c u,lit c v} := by
  by_cases h : U.card = 2
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp h
    obtain ⟨u,h1,rfl⟩ := trial_mem (hsub (show x ∈ ({x,y} : Finset _) by simp))
    obtain ⟨v,hv,rfl⟩ := trial_mem (hsub (show y ∈ ({lit c u,y} : Finset _) by simp))
    exact ⟨u,v,h1,hv,rfl⟩
  have h0 := card_pos.mpr hu
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  obtain ⟨u,h1,rfl⟩ := trial_mem (hsub (show x ∈ ({x} : Finset _) by simp))
  exact ⟨u,u,h1,h1,by simp⟩

theorem Anchors.outcome (hk : Anchors c z s K) (hc : Consistent (model τ F) L)
    {d : Bool} (hu : U ⊆ K) (hv : Captures d K (trial c z s) (L U)) :
    let r := readRow (L U)
    r.1 = c ∧ r.2.seen (block z) ∧ r.2.pick.1 = z.2.1 ∧
      (d = true → r.2.pick = z.2) := by
  have hr := (trial_real c z s).mono (hu.trans hk.sub)
  have he := readRow_spec (hc _ hr).1
  have hcr := (congrArg (Captures d K (trial c z s)) he).mp hv
  exact hcr.read hk

theorem Miss.reject_full (hm : Miss L c z s) (hk : Anchors c z s K)
    (hc : Consistent (model τ F) L) (hc0 : (readRow (L ∅)).1 ≠ c)
    (hu : U ⊆ K) (hv : Captures true K (trial c z s) (L U)) : False := by
  obtain ⟨he,_,_,hpt⟩ := hk.outcome hc hu hv
  have hn : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at he
    exact hc0 he
  obtain ⟨u,v,h1,h2,eu⟩ := pair_encode hn (hu.trans hk.sub) ((card_le_card hu).trans hk.small)
  apply hm.pair u h1 v h2
  unfold decision
  rw [← eu]
  exact hpt rfl

theorem Miss.reject_half (hm : Miss L c z s) (hk : Anchors c z s K)
    (hc : Consistent (model τ F) L) (h2 : K.card = 2)
    (hv : ∀ U ⊆ K, U ≠ ∅ → Captures false K (trial c z s) (L U)) : False := by
  have only_left (p : Lit τ F) (hp : p ∈ K) :
      ∃ t : (BTest τ), p = lit c (.inl (block z,t)) := by
    obtain ⟨u,hu,rfl⟩ := trial_mem (hk.sub hp)
    rcases u with ⟨b,t⟩|⟨a,i,r⟩
    · change b = block z at hu
      subst b
      exact ⟨t,rfl⟩
    let U : Sample (Column τ F) := {lit c (endpt a i r)}
    have hsub : U ⊆ K := singleton_subset_iff.mpr hp
    obtain ⟨he,hseen,_,_⟩ := hk.outcome hc hsub (hv U hsub (by simp [U]))
    obtain ⟨hg,hfit⟩ := hc U ((trial_real c z s).mono (hsub.trans hk.sub))
    have hval : L U (c,endpt a i r) = true := hfit _ _ (by simp [U,lit])
    rw [readRow_spec hg,he] at hval
    exact (hm.single a i r hu ⟨hseen,(predict_in ..).mp hval⟩).elim
  have hn : K ≠ ∅ := by intro e; simp [e] at h2
  obtain ⟨_,_,hx,_⟩ := hk.outcome hc (U := K) Subset.rfl (hv K Subset.rfl hn)
  obtain ⟨p,q,_,eq⟩ := card_eq_two.mp h2
  obtain ⟨t,ht⟩ := only_left p (by rw [eq]; simp)
  obtain ⟨v,hv'⟩ := only_left q (by rw [eq]; simp)
  apply hm.left t v
  unfold decision
  rw [eq,ht,hv'] at hx
  exact hx

theorem defeat (hm : Miss L c z s) (hc : Consistent (model τ F) L)
    (hc0 : (readRow (L ∅)).1 ≠ c) (hw : Wins τ (model τ F) L) : False := by
  have hr := trial_real c z s
  have hroot : ∀ p ∈ trial c z s, Required false p → L ∅ p.1 ≠ p.2 := by
    intro p hp hd hv
    obtain ⟨u,_,rfl⟩ := trial_mem hp
    have he := readRow_spec (hc ∅ (hr.mono (empty_subset _))).1
    change L ∅ (c,u) = true at hv
    rw [he] at hv
    exact (hd.resolve_right (by decide)) ((predict_out _ u (Ne.symm hc0)).mp hv)
  obtain ⟨K,sub,hsmall,w,⟨hpos,hn⟩,hwin⟩ := hw _ hr
  have hk : Anchors c z s K := ⟨sub,hsmall⟩
  rcases dichotomy hsmall hn with ⟨U,hU,hbig⟩ | ⟨h2,heq⟩
  · apply hm.reject_full hk hc hc0 (mem_powerset.mp hU)
    intro W hsub hW h3 _
    obtain ⟨p,hp,h⟩ := hwin W hsub hW h3
    refine ⟨p,hp,?_⟩
    by_contra hf
    have hle := mass_le hpos hn h {U} (singleton_subset_iff.mpr hU) (by simpa)
    exact (not_le.mpr hbig) (by simpa using hle)
  · apply hm.reject_half hk hc h2
    intro U hu hne W hsub hW h3 hreq
    obtain ⟨p,hp,h⟩ := hwin W hsub hW h3
    refine ⟨p,hp,?_⟩
    by_contra hf
    have h0 := hroot p (hsub hp) (hreq p hp)
    have hle := mass_le hpos hn h {U,∅}
      (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_powerset.mpr hu
        · exact mem_powerset.mpr (empty_subset _)) (by simp [hf,h0])
    rw [sum_insert (by simpa using hne),sum_singleton,heq U (mem_powerset.mpr hu),
      heq ∅ (by simp)] at hle
    norm_num at hle

theorem counter_field (F : Type) [Field F] [Fintype F]
    (hq : 50 * (Fintype.card (BTest τ) + Fintype.card (I τ) + 1)^2 < Fintype.card F) :
    ¬ ∃ L, Consistent (model τ F) L ∧ Wins τ (model τ F) L := by
  rintro ⟨L,hc,hw⟩
  obtain ⟨z,s,h⟩ := choose_miss L (!(readRow (L ∅)).1) hq
  exact defeat h hc (by simp) hw

theorem counter (τ : ℕ) :
    ∃ (X : Type), Finite X ∧ ∃ G : Set (X → Bool), VCtwo G ∧
      ¬ ∃ L, Consistent G L ∧ Wins τ G L := by
  let n := 50 * (Fintype.card (BTest τ) + Fintype.card (I τ) + 1)^2
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (n+1)
  let _ : Fact p.Prime := ⟨prime⟩
  have h : n < Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  exact ⟨Column τ (ZMod p),inferInstance,model τ (ZMod p),model_vc _,counter_field _ h⟩

end
end WeightedCounter

theorem no_two_anchor_threshold (τ : ℕ) : ¬ (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)), vc X G 2 →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ 2 ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → τ < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) := by
  intro h
  obtain ⟨X,hX,G,hvc,hno⟩ := WeightedCounter.counter τ
  exact hno (h X hX G hvc)

end P6StarBudget

namespace P6StarBudget
def Budget (a b : ℕ) : Prop := by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (d : ℕ),
    0 < d → vc X G d →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ a*d ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → b*d < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0

theorem w6_anchor_lower_bound (a b : ℕ) (ok : Budget a b) : 2 ≤ a := by
  by_contra! small
  apply no_two_anchor_threshold (b * 2)
  dsimp only
  intro X fin G vc
  obtain ⟨L,proper,good⟩ := ok X fin G 2 (by decide) vc
  refine ⟨L,proper,?_⟩
  intro S real
  obtain ⟨K,sub,size,vote⟩ := good S real
  exact ⟨K,sub,by omega,vote⟩

end P6StarBudget

theorem Conjectures.SampleCompression.LinearStarAnchorCoefficient : (∀ a b : ℕ, (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (d : ℕ),
    0 < d → vc X G d →
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ a*d ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → b*d < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) → 2 ≤ a) := by
  exact P6StarBudget.w6_anchor_lower_bound
