import Mathlib

/-!
# Prescribing opponent counts in minimal deficits

This theorem is motivated by the sample-compression desk on Goldbach,
especially L-sample-compression-subquadratic-unique-opponent,
L-sample-compression-subquadratic-multiple-opponents and
L-sample-compression-multiple-opponent-core-exclusion. We keep the VC
bound fixed while prescribing the least opposition in every row.

For related deletion facts see the approved PhiCoreInfrastructure.
For related key extension estimates see DeficitUniformEquivalence,
SubquadraticDeficitEquivalence, LinearWeightedUpgrade on the same desk,
and Zhou, Rong and Lin, arXiv:2612.25653, Theorem 6 and equation (9).
This proof is self-contained. The resulting structural transformation
does not assume or prove the general sample compression conjecture.

An address has r positions and t slots for its last position, hence t
full keys. Pair markers force incompatibility without raising the VC
bound. Charging deletions for all colors at once controls keys missing a position.
To avoid counting their payoff more than once we select one omitted
position from the key itself.
-/

namespace ExactOpponent
open Finset
open scoped Classical
noncomputable section

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Rows (X : Type) := Finset (Sample X)
abbrev Table (X : Type) := Sample X → X → Bool

variable {X Y A : Type}

def fits (h : X → Bool) (S : Sample X) : Prop :=
  ∀ x b, (x, b) ∈ S → h x = b

def conflict (S R : Sample X) : Prop :=
  ∃ x a b, (x, a) ∈ S ∧ (x, b) ∈ R ∧ a ≠ b

def vc (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d

def pay (g : Table X) (S : Sample X) (k : ℕ) : ℕ :=
  ∑ T ∈ S.powersetCard k, if fits (g T) S then 1 else 0

def score [Fintype X] [Fintype A] (F : A → Sample X) (k : ℕ) : ℕ :=
  univ.sup fun g : Table X => ∑ a, pay g (F a) k

def liftRow (e : X ↪ Y) (S : Sample X) : Sample Y :=
  S.image fun p => (e p.1, p.2)

def cell (F : Rows X) (T : Sample X) := F.filter fun S => T ⊆ S

def cap [Fintype X] (F : Rows X) (T : Sample X) : ℕ :=
  univ.sup fun f : X → Bool => (F.filter fun S => T ⊆ S ∧ fits f S).card

def total [Fintype X] (F : Rows X) (k : ℕ) : ℕ :=
  ∑ T ∈ (univ : Sample X).powersetCard k, cap F T

def core [Fintype X] (F : Rows X) (k : ℕ) : Prop :=
  (∀ S ∈ F, ∃ h, fits h S) ∧ total F k < F.card ∧ ∀ E ⊂ F, E.card ≤ total E k

def rivals (F : Rows X) (S T : Sample X) :=
  F.filter fun R => T ⊆ R ∧ conflict S R

namespace Lift

abbrev Slot (s t : ℕ) := Fin s ⊕ Fin t
abbrev Pos (s : ℕ) := Option (Fin s)
abbrev Word (A : Type) (s : ℕ) := Pos s → A
abbrev Pattern (t : ℕ) := Fin (t + 1)
abbrev Block (t : ℕ) := Pattern t × Pattern t
abbrev Space (X A : Type) (s t : ℕ) :=
  (Pattern t × X) ⊕ ((Slot s t × A) ⊕ Block t)

variable {s t : ℕ}

def old (A : Type) (s t : ℕ) (c : Pattern t) : X ↪ Space X A s t :=
  ⟨fun x => .inl (c, x), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

def pos : Slot s t → Pos s
  | .inl i => some i
  | .inr _ => none

def name (z : Word A s) (i : Slot s t) : Space X A s t × Bool :=
  (.inr (.inl (i, z (pos i))), false)

def mark (c j : Pattern t) : Space X A s t × Bool :=
  if c < j then (.inr (.inr (c,j)), true) else (.inr (.inr (j,c)), false)

def marks (c : Pattern t) : Sample (Space X A s t) := (univ.erase c).image (mark c)

def pad (z : Word A s) (c : Pattern t) : Sample (Space X A s t) :=
  univ.image (name z) ∪ marks c

def part (z : Word A s) (c : Pattern t) (i : Pos s) : Sample (Space X A s t) :=
  (univ.filter fun j => pos j ≠ i).image (name z) ∪ marks c

def full (z : Word A s) (u : Fin t) : Sample (Space X A s t) :=
  insert (name z (.inr u)) (univ.image fun j : Fin s => name z (.inl j))

def extend (h₀ h : X → Bool) (c : Pattern t) : Space X A s t → Bool
  | .inl (j, x) => if c = j then h x else h₀ x
  | .inr (.inl _) => false
  | .inr (.inr u) => decide (c = u.1)

def policy (H : Set (X → Bool)) (h₀ : X → Bool) (A : Type) (s t : ℕ) :
    Set (Space X A s t → Bool) :=
  {f | ∃ h ∈ H, ∃ c, f = extend h₀ h c}

variable [AddCommGroup A]

def row (F : A → Sample X) (z : Word A s) (c : Pattern t) : Sample (Space X A s t) :=
  liftRow (old A s t c) (F (∑ i, z i)) ∪ pad z c

end Lift

end
end ExactOpponent

namespace ExactOpponent
open Finset
open scoped Classical
noncomputable section

namespace CoreTools

variable {X : Type}

def covered (E : Rows X) (U : Sample X) (f : X → Bool) : Rows X :=
  E.filter fun R => U ⊆ R ∧ fits f R

theorem mem_covered {E : Rows X} {U R : Sample X} {f : X → Bool} :
    R ∈ covered E U f ↔ R ∈ E ∧ U ⊆ R ∧ fits f R :=
  mem_filter

variable [Fintype X]

theorem cap_attained (E : Rows X) (U : Sample X) :
    ∃ f, cap E U = (covered E U f).card := by
  obtain ⟨f, _, hf⟩ := exists_mem_eq_sup univ univ_nonempty (fun f => (covered E U f).card)
  exact ⟨f, hf⟩

theorem covered_le_cap (E : Rows X) (U : Sample X) (f : X → Bool) :
    (covered E U f).card ≤ cap E U :=
  Finset.le_sup (f := fun g => (covered E U g).card) (mem_univ f)

theorem sum_pay {A : Type} [Fintype A] (f : A → Sample X) (hf : Function.Injective f)
    (g : Table X) (k : ℕ) :
    (∑ a, pay g (f a) k) =
      ∑ U ∈ (univ : Sample X).powersetCard k, (covered (univ.image f) U (g U)).card := by
  have expand (S : Sample X) : pay g S k =
      ∑ U ∈ (univ : Sample X).powersetCard k, if U ⊆ S ∧ fits (g U) S then 1 else 0 := by
    have eq : S.powersetCard k =
        ((univ : Sample X).powersetCard k).filter (fun U => U ⊆ S) := by
      ext U
      simp [mem_powersetCard, and_comm]
    rw [pay, eq, sum_filter]
    simp only [ite_and]
  rw [← sum_image (f := fun S => pay g S k) hf.injOn]
  simp_rw [expand]
  rw [sum_comm]
  simp only [covered, card_filter]

theorem cap_mono {D E : Rows X} (h : D ⊆ E) (U : Sample X) : cap D U ≤ cap E U := by
  obtain ⟨f, hf⟩ := cap_attained D U
  rw [hf]
  exact (card_le_card (filter_subset_filter _ h)).trans (covered_le_cap E U f)

/-- The assignment on S can override the old one on its domain without losing
any covered row that is compatible with S. -/
theorem cap_gain {D E : Rows X} {S U : Sample X} (h : D ⊆ E)
    (hs : S ∈ E) (hd : S ∉ D) (hu : U ⊆ S) (hr : ∃ g, fits g S)
    (hc : ∀ R ∈ D, U ⊆ R → ¬ conflict S R) : cap D U + 1 ≤ cap E U := by
  obtain ⟨f, hf⟩ := cap_attained D U
  obtain ⟨g, hg⟩ := hr
  let p := fun x => if ∃ a, (x, a) ∈ S then g x else f x
  have hn : S ∉ covered D U f := fun hm => hd (mem_covered.mp hm).1
  rw [hf, ← card_insert_of_notMem hn]
  refine (card_le_card ?_).trans (covered_le_cap E U p)
  intro R hR
  rcases mem_insert.mp hR with rfl | hR
  · refine mem_covered.mpr ⟨hs, hu, ?_⟩
    intro x b hb
    exact (ite_eq_left (show ∃ a, (x, a) ∈ R from ⟨b, hb⟩)).trans (hg x b hb)
  · obtain ⟨hD, hU, hfit⟩ := mem_covered.mp hR
    refine mem_covered.mpr ⟨h hD, hU, ?_⟩
    intro x b hb
    dsimp [p]
    split
    · next hx =>
        obtain ⟨a, ha⟩ := hx
        exact (hg x a ha).trans (by_contra fun ne => hc R hD hU ⟨x, a, b, ha, hb, ne⟩)
    · exact hfit x b hb

end CoreTools

open CoreTools

/-- A table can optimize each column independently. -/
theorem total_image {A X : Type} [Fintype A] [Fintype X] (f : A → Sample X)
    (hf : Function.Injective f) (k : ℕ) : total (univ.image f) k = score f k := by
  unfold total score
  apply le_antisymm
  · choose g hg using cap_attained (univ.image f)
    refine le_trans ?_ (Finset.le_sup (f := fun p => ∑ a, pay p (f a) k) (mem_univ g))
    rw [sum_pay f hf g k]
    exact le_of_eq (sum_congr rfl fun U _ => hg U)
  · apply Finset.sup_le
    intro g _
    rw [sum_pay f hf g k]
    exact sum_le_sum fun U _ => covered_le_cap _ U (g U)

theorem minimal {X : Type} [Fintype X] {k : ℕ} (F : Rows X)
    (hr : ∀ S ∈ F, ∃ h, fits h S) (bad : total F k < F.card) :
    ∃ E ⊆ F, core E k := by
  let B := F.powerset.filter fun E => total E k < E.card
  have hB : F ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl F), bad⟩
  obtain ⟨E, hE, hmin⟩ := exists_min_image B card ⟨F, hB⟩
  obtain ⟨hp, he⟩ := mem_filter.mp hE
  have sub := mem_powerset.mp hp
  refine ⟨E, sub, fun S hs => hr S (sub hs), he, ?_⟩
  intro D hd
  by_contra! hbad
  exact (card_lt_card hd).not_ge
    (hmin D (mem_filter.mpr ⟨mem_powerset.mpr (hd.1.trans sub), hbad⟩))

/-- Deleting S and its rivals costs at least one unit of capacity in each
column with the same cell as T. Minimality bounds that loss by the rival count. -/
theorem rivals_lb {X : Type} [Fintype X] {k : ℕ} {E : Rows X} (h : core E k)
    {S T : Sample X} (hs : S ∈ E) (ht : T ∈ S.powersetCard k) (W : Rows X)
    (hw : ∀ U ∈ W, U.card = k ∧ cell E U = cell E T) :
    W.card ≤ (rivals E S T).card := by
  let D := E \ insert S (rivals E S T)
  have sub : D ⊆ E := sdiff_subset
  have hd : S ∉ D := fun hm => (mem_sdiff.mp hm).2 (mem_insert_self ..)
  have good := h.2.2 D ((ssubset_iff_of_subset sub).mpr ⟨S, hs, hd⟩)
  have size : D.card + (insert S (rivals E S T)).card = E.card :=
    card_sdiff_add_card_eq_card (insert_subset_iff.mpr ⟨hs, filter_subset _ _⟩)
  have gain (U : Sample X) (hu : U ∈ W) : cap D U + 1 ≤ cap E U := by
    have eq := (hw U hu).2
    have hm : S ∈ cell E U := eq.symm ▸ (show S ∈ cell E T from
      mem_filter.mpr ⟨hs, (mem_powersetCard.mp ht).1⟩)
    refine cap_gain sub hs hd (mem_filter.mp hm).2 (h.1 S hs) ?_
    intro R hr hur hc
    have hR : R ∈ cell E T := eq ▸ (show R ∈ cell E U from mem_filter.mpr ⟨sub hr, hur⟩)
    exact (mem_sdiff.mp hr).2 (mem_insert_of_mem
      (mem_filter.mpr ⟨sub hr, (mem_filter.mp hR).2, hc⟩))
  have hwk : W ⊆ (univ : Sample X).powersetCard k :=
    fun U hu => mem_powersetCard.mpr ⟨subset_univ U, (hw U hu).1⟩
  have loss : total D k + W.card ≤ total E k := by
    have count : W.card = ∑ U ∈ (univ : Sample X).powersetCard k, if U ∈ W then 1 else 0 := by
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hwk]
    rw [count, total, total, ← sum_add_distrib]
    refine sum_le_sum fun U _ => ?_
    by_cases hu : U ∈ W
    · rw [ite_eq_left hu]
      exact gain U hu
    · rw [ite_eq_right hu, add_zero]
      exact cap_mono sub U
  have bad := h.2.1
  have bound := card_insert_le S (rivals E S T)
  omega

end
end ExactOpponent


namespace ExactOpponent
open Finset
open scoped Classical
noncomputable section

namespace ChargeTools

/-- Each column losing capacity uses at least one unit of the deletion budget. -/
theorem strict_keys {X : Type} [Fintype X] {k : ℕ} {D E : Rows X}
    (hc : core E k) (hd : D ⊂ E) (V : Rows X)
    (hv : ∀ T ∈ V, T.card = k ∧ cap D T < cap E T) :
    D.card + V.card < E.card := by
  have sub : V ⊆ (univ : Sample X).powersetCard k :=
    fun T ht => mem_powersetCard.mpr ⟨subset_univ T, (hv T ht).1⟩
  have count : V.card = ∑ T ∈ (univ : Sample X).powersetCard k, if T ∈ V then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
  refine lt_of_le_of_lt ((Nat.add_le_add_right (hc.2.2 D hd) V.card).trans ?_) hc.2.1
  rw [count, total, total, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  by_cases ht : T ∈ V
  · rw [ite_eq_left ht]
    exact (hv T ht).2
  · rw [ite_eq_right ht, add_zero]
    exact CoreTools.cap_mono hd.1 T

variable {X A : Type} {s t : ℕ}

open Lift

theorem pad_fits (z : Word A s) (c : Pattern t) :
    fits (extend (fun _ : X => false) (fun _ => false) c) (pad z c) := by
  intro x b h
  rcases mem_union.mp h with hn | hm
  · obtain ⟨i, _, he⟩ := mem_image.mp hn
    cases he
    rfl
  · obtain ⟨j, hj, he⟩ := mem_image.mp hm
    have hne := (mem_erase.mp hj).1.symm
    unfold mark at he
    split at he <;> cases he <;> simp [extend, hne]

theorem mem_old [AddCommGroup A] (F : A → Sample X) (z : Word A s)
    (c e : Pattern t) (x : X) (b : Bool) :
    (.inl (e,x), b) ∈ row F z c ↔ c = e ∧ (x,b) ∈ F (∑ i, z i) := by
  have hn : (.inl (e,x), b) ∉ pad z c := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨i, _, he⟩ := mem_image.mp h
      cases he
    · obtain ⟨j, _, he⟩ := mem_image.mp h
      unfold mark at he
      split at he <;> cases he
  rw [row, mem_union, or_iff_left hn]
  simp only [liftRow, mem_image]
  constructor
  · intro h
    obtain ⟨⟨y,a⟩, hy, he⟩ := h
    change (Sum.inl (c,y), a) = ((.inl (e,x) : Space X A s t), b) at he
    cases he
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hm⟩
    exact ⟨(x,b), hm, rfl⟩

end ChargeTools

/-- The t distinct losses per bundle leave less than one further loss per bundle. -/
theorem bundle_loss {X I : Type} [Fintype X] {k t : ℕ} {E : Rows X}
    (hc : core E k) (B : Finset I) (D W : Rows X) (U : I → Fin t → Sample X)
    (hd : D ⊂ E) (hsize : E.card ≤ D.card + B.card * (t+1)) (hw : W.card = t+1)
    (hu : ∀ i ∈ B, ∀ j, (U i j).card = k ∧ cap D (U i j) < cap E (U i j))
    (hi : ∀ i ∈ B, ∀ l ∈ B, ∀ j m, U i j = U l m → i = l ∧ j = m)
    (hv : ∀ T ∈ W, T.card = k ∧ cap D T < cap E T)
    (hj : ∀ i ∈ B, ∀ j, U i j ∉ W) : t+1 < B.card := by
  let P := B ×ˢ (univ : Finset (Fin t))
  let g := fun p : I × Fin t => U p.1 p.2
  have inj : Set.InjOn g ↑P := by
    intro p hp q hq he
    obtain ⟨h₁,h₂⟩ := hi p.1 (mem_product.mp hp).1 q.1 (mem_product.mp hq).1 p.2 q.2 he
    exact Prod.ext h₁ h₂
  have disj : Disjoint (P.image g) W := by
    refine disjoint_left.mpr ?_
    intro T hT
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
    exact hj p.1 (mem_product.mp hp).1 p.2
  have loss : D.card + (P.image g ∪ W).card < E.card := by
    apply ChargeTools.strict_keys hc hd
    intro T hT
    rcases mem_union.mp hT with hT | hT
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hT
      exact hu p.1 (mem_product.mp hp).1 p.2
    · exact hv T hT
  rw [card_union_of_disjoint disj, card_image_of_injOn inj, hw] at loss
  unfold P at loss
  rw [card_product, card_univ, Fintype.card_fin] at loss
  rw [Nat.mul_add, Nat.mul_one] at hsize
  omega

namespace Lift

theorem same_color_conflict {X A : Type} [AddCommGroup A] {s t : ℕ}
    (F : A → Sample X) (z w : Word A s) (c d : Pattern t)
    (h : conflict (row F z c) (row F w c)) : conflict (row F z d) (row F w d) := by
  obtain ⟨x, a, b, ha, hb, hne⟩ := h
  rcases x with ⟨e,x⟩ | y
  · refine ⟨.inl (d,x), a, b, ?_, ?_, hne⟩
    · exact (ChargeTools.mem_old ..).mpr ⟨rfl, ((ChargeTools.mem_old ..).mp ha).2⟩
    · exact (ChargeTools.mem_old ..).mpr ⟨rfl, ((ChargeTools.mem_old ..).mp hb).2⟩
  · simp only [row, mem_union, liftRow, mem_image, old,
      Prod.mk.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or] at ha hb
    have h₁ := ChargeTools.pad_fits z c _ _ ha
    have h₂ := ChargeTools.pad_fits w c _ _ hb
    exact (hne (h₁.symm.trans h₂)).elim

end Lift

end
end ExactOpponent


namespace ExactOpponent.Lift
open Finset
open scoped Classical
noncomputable section

namespace RecolorTools

variable {X A : Type} {s t : ℕ}

abbrev Point (X A : Type) (s t : ℕ) := Space X A s t × Bool

def copy (c : Pattern t) (q : X × Bool) : Point X A s t :=
  (old A s t c q.1, q.2)

/-- A marker's label selects its owner from the sorted pair. Names have no owner. -/
def owner : Point X A s t → Option (Pattern t)
  | (.inl (i, _), _) => some i
  | (.inr (.inl _), _) => none
  | (.inr (.inr (i, j)), b) => some (if b then i else j)

/-- Move the owner's copy from c to d. Swapping the other endpoint keeps
the marker indices distinct from the new owner. -/
def paint (c d : Pattern t) : Point X A s t → Point X A s t
  | (.inl (_, x), b) => (.inl (d, x), b)
  | (.inr (.inl u), b) => (.inr (.inl u), b)
  | (.inr (.inr (i, j)), b) => mark d (Equiv.swap c d (if b then j else i))

lemma owner_mark (c j : Pattern t) : owner (X := X) (A := A) (s := s) (mark c j) = some c := by
  unfold mark
  split <;> rfl

lemma paint_mark (c d j : Pattern t) :
    paint (X := X) (A := A) (s := s) c d (mark c j) = mark d (Equiv.swap c d j) := by
  unfold mark
  split <;> rfl

variable [AddCommGroup A] {F : A → Sample X} {z : Word A s} {c d : Pattern t}
    {p : Point X A s t}

lemma membership : p ∈ row F z c ↔
    (∃ q ∈ F (∑ i, z i), copy c q = p) ∨ (∃ i, name z i = p) ∨
    (∃ j, j ≠ c ∧ mark c j = p) := by
  simp only [row, pad, marks, liftRow, copy, mem_union, mem_image, mem_erase, mem_univ,
    true_and, and_true]

lemma owner_eq (hp : p ∈ row F z c) (ho : owner p = some d) : c = d := by
  rcases membership.mp hp with ⟨q, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, _, rfl⟩
  · exact Option.some.inj ho
  · cases ho
  · exact Option.some.inj ((owner_mark c j).symm.trans ho)

lemma paint_mem (d : Pattern t) (hp : p ∈ row F z c) : paint c d p ∈ row F z d := by
  apply membership.mpr
  rcases membership.mp hp with ⟨q, hq, rfl⟩ | ⟨i, rfl⟩ | ⟨j, hj, rfl⟩
  · exact .inl ⟨q, hq, rfl⟩
  · exact .inr (.inl ⟨i, rfl⟩)
  · have ne := (Equiv.swap c d).injective.ne_iff.mpr hj
    rw [Equiv.swap_apply_left] at ne
    exact .inr (.inr ⟨_, ne, (paint_mark c d j).symm⟩)

lemma paint_self (hp : p ∈ row F z c) : paint c c p = p := by
  rcases membership.mp hp with ⟨q, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, _, rfl⟩
  · rfl
  · rfl
  · rw [paint_mark, Equiv.swap_self, Equiv.refl_apply]

lemma undo (d : Pattern t) (hp : p ∈ row F z c) : paint d c (paint c d p) = p := by
  rcases membership.mp hp with ⟨q, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, _, rfl⟩
  · rfl
  · rfl
  · rw [paint_mark, paint_mark, Equiv.swap_comm d c, Equiv.swap_apply_self]

/-- A point shared with a differently colored row must be a name. -/
lemma shared {w : Word A s} {b : Pattern t} (hp : p ∈ row F z c)
    (hq : paint c d p ∈ row F w b) (hne : b ≠ d) : ∀ i, p ∈ row F z i := by
  rcases membership.mp hp with ⟨q, _, rfl⟩ | ⟨i, rfl⟩ | ⟨j, _, rfl⟩
  · exact (hne (owner_eq hq rfl)).elim
  · exact fun _ => membership.mpr (.inr (.inl ⟨i, rfl⟩))
  · rw [paint_mark] at hq
    exact (hne (owner_eq hq (owner_mark _ _))).elim

end RecolorTools

open RecolorTools in
/-- A key that distinguishes colors can be moved to every color while keeping
exactly the same supporting words. -/
theorem recolor {X A : Type} [AddCommGroup A] {s t : ℕ}
    (F : A → Sample X) (z : Word A s) (c : Pattern t) (T : Sample (Space X A s t))
    (ht : T ∈ (row F z c).powersetCard (s + 1)) (hn : ¬ ∀ d, T ⊆ row F z d) :
    ∃ K : Pattern t → Sample (Space X A s t), K c = T ∧ (∀ d, (K d).card = s + 1) ∧
      ∀ d w b, K d ⊆ row F w b ↔ b = d ∧ T ⊆ row F w c := by
  obtain ⟨hT, size⟩ := mem_powersetCard.mp ht
  refine ⟨fun d => T.image (paint c d), ?_, ?_, ?_⟩
  · exact (image_congr (g := id) fun _ hp => paint_self (hT hp)).trans image_id
  · intro d
    have inv : Set.LeftInvOn (paint d c) (paint c d) ↑T := fun _ hp => undo d (hT hp)
    exact (card_image_of_injOn inv.injOn).trans size
  · intro d w b
    constructor
    · intro sub
      have eq : b = d := by
        by_contra ne
        exact hn fun i _ hp => shared (hT hp) (sub (mem_image_of_mem _ hp)) ne i
      subst b
      refine ⟨rfl, fun p hp => ?_⟩
      have h := paint_mem c (sub (mem_image_of_mem _ hp))
      rwa [undo d (hT hp)] at h
    · rintro ⟨rfl, sub⟩ _ hp
      obtain ⟨p, hmem, rfl⟩ := mem_image.mp hp
      exact paint_mem _ (sub hmem)

end
end ExactOpponent.Lift

namespace ExactOpponent.Lift
open Finset
open scoped Classical
noncomputable section

theorem full_card {X A : Type} {s t : ℕ} (z : Word A s) (u : Fin t) :
    (full (X := X) z u).card = s+1 := by
  have hi : Function.Injective (fun j : Fin s => name (X := X) (t := t) z (.inl j)) := by
    intro a b h
    simp [name] at h
    exact h.1
  rw [full, card_insert_of_notMem, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  simp [name]

namespace RivalTools

variable {X A : Type} {s t : ℕ}

theorem full_inj (z : Word A s) : Function.Injective (full (X := X) (t := t) z) := by
  intro a b h
  have hm : name z (.inr a) ∈ full (X := X) z b := h ▸ mem_insert_self ..
  simp [full, name] at hm
  exact hm.1

variable [AddCommGroup A] (F : A → Sample X) (z w : Word A s) (c d : Pattern t)


theorem mem_name (i : Slot s t) : name z i ∈ row F w d ↔ w (pos i) = z (pos i) := by
  have dis (j : Pattern t) : mark (X := X) (A := A) (s := s) d j ≠ name z i := by
    unfold mark
    split <;> simp [name]
  simp [row, liftRow, old, pad, marks, name, show ∀ j, mark (X := X) (A := A) (s := s) d j ≠
    (.inr (.inl (i, z (pos i))), false) from dis]

theorem has_mark (hne : c ≠ d) : mark c d ∈ row F z c :=
  mem_union_right _ (mem_union_right _
    (mem_image_of_mem _ (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)))

theorem color_eq {j : Pattern t} (h : mark c j ∈ row F z d) : c = d := by
  simp only [row, pad, liftRow, mem_union, marks, mem_image] at h
  rcases h with ⟨p, _, e⟩ | ⟨p, _, e⟩ | ⟨p, _, e⟩
  · unfold mark at e
    split at e <;> simp [old] at e
  · unfold mark at e
    split at e <;> simp [name] at e
  unfold mark at e
  split_ifs at e <;> simp at e
  · exact e.1.symm
  · exact e.2.symm

theorem contains_full (u : Fin t) : full z u ⊆ row F w d ↔ w = z := by
  simp only [full, insert_subset_iff, image_subset_iff, mem_name, mem_univ, forall_true_left, pos]
  constructor
  · rintro ⟨hn, hs⟩
    funext i
    cases i with
    | none => exact hn
    | some j => exact hs j
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

end RivalTools

open RivalTools

theorem row_injective {X A : Type} [AddCommGroup A] {s t : ℕ} (ht : 0 < t)
    (F : A → Sample X) :
    Function.Injective (fun u : Word A s × Pattern t => row F u.1 u.2) := by
  rintro ⟨z,c⟩ ⟨w,d⟩ (h : row F z c = row F w d)
  have hw := (contains_full F z w d ⟨0,ht⟩).mp (h ▸ (contains_full F z z c ⟨0,ht⟩).mpr rfl)
  refine Prod.ext hw.symm ?_
  change c = d
  by_contra hne
  exact hne (color_eq F w c d (h ▸ has_mark F z c d hne))

namespace RivalTools
theorem mem_rivals {Y : Type} {E : Rows Y} {S R T : Sample Y} :
    R ∈ rivals E S T ↔ R ∈ E ∧ T ⊆ R ∧ conflict S R := mem_filter
variable {X A : Type} [Fintype X] [Fintype A] [AddCommGroup A] {s t : ℕ}
  (F : A → Sample X) (E : Rows (Space X A s t))
  (he : E ⊆ univ.image (fun u : Word A s × Pattern t => row F u.1 u.2))
  (hc : core E (s+1))

include he hc

theorem full_count (z : Word A s) (c : Pattern t) (hs : row F z c ∈ E) (u : Fin t) :
    (rivals E (row F z c) (full z u)).card = t := by
  have key : full z u ∈ (row F z c).powersetCard (s+1) :=
    mem_powersetCard.mpr ⟨(contains_full F z z c u).mpr rfl, full_card z u⟩
  apply le_antisymm
  · have sub : rivals E (row F z c) (full z u) ⊆
        (univ.erase c).image (row F z) := by
      intro R hR
      obtain ⟨hr, hu, hconf⟩ := mem_rivals.mp hR
      obtain ⟨⟨w,d⟩, _, rfl⟩ := mem_image.mp (he hr)
      obtain rfl := (contains_full F z w d u).mp hu
      have hne : d ≠ c := by
        rintro rfl
        obtain ⟨f, hf⟩ := hc.1 _ hs
        obtain ⟨x, a, b, ha, hb, hne⟩ := hconf
        exact hne ((hf x a ha).symm.trans (hf x b hb))
      exact mem_image.mpr ⟨d, mem_erase.mpr ⟨hne, mem_univ _⟩, rfl⟩
    refine ((card_le_card sub).trans card_image_le).trans ?_
    simp [card_erase_of_mem, Pattern]
  · let W := univ.image (full (X := X) (t := t) z)
    have size : W.card = t := by
      unfold W
      rw [card_image_of_injective _ (full_inj z), card_univ, Fintype.card_fin]
    refine size.ge.trans (rivals_lb hc hs key W ?_)
    intro U hU
    obtain ⟨v, _, rfl⟩ := mem_image.mp hU
    refine ⟨full_card z v, ?_⟩
    ext R
    simp only [cell, mem_filter]
    apply and_congr_right
    intro hr
    obtain ⟨⟨w,d⟩, _, rfl⟩ := mem_image.mp (he hr)
    exact (contains_full F z w d v).trans (contains_full F z w d u).symm

/-- A minimal deficit keeping one row of a word keeps all its colors. -/
theorem retained (ht : 0 < t) (z : Word A s) (c : Pattern t) (hs : row F z c ∈ E)
    (d : Pattern t) : row F z d ∈ E := by
  let u : Fin t := ⟨0, ht⟩
  let R := rivals E (row F z c) (full z u)
  have hn : row F z c ∉ R := by
    intro h
    obtain ⟨f, hf⟩ := hc.1 _ hs
    obtain ⟨x, a, b, ha, hb, hne⟩ := (mem_rivals.mp h).2.2
    exact hne ((hf x a ha).symm.trans (hf x b hb))
  have heq : insert (row F z c) R = univ.image (row F z) := by
    apply eq_of_subset_of_card_le
    · refine insert_subset (mem_image_of_mem _ (mem_univ c)) ?_
      intro P hp
      obtain ⟨hP, hu, _⟩ := mem_rivals.mp hp
      obtain ⟨⟨w,b⟩, _, rfl⟩ := mem_image.mp (he hP)
      obtain rfl := (contains_full F z w b u).mp hu
      exact mem_image_of_mem _ (mem_univ _)
    · rw [card_insert_of_notMem hn, show R.card = t from full_count F E he hc z c hs u]
      exact card_image_le.trans (by simp [Pattern])
  have h : row F z d ∈ insert (row F z c) R := heq.symm ▸ mem_image_of_mem _ (mem_univ d)
  exact insert_subset hs (show R ⊆ E from fun _ hR => (mem_rivals.mp hR).1) h

/-- At a key specific to one color, delete the conflicting words in all
colors at once. The full keys charge t units per deleted word. -/
theorem color_charge (ht : 0 < t) (z : Word A s) (c : Pattern t)
    (T : Sample (Space X A s t)) (hs : row F z c ∈ E) (hts : T ⊆ row F z c)
    (K : Pattern t → Sample (Space X A s t))
    (hsize : ∀ d, (K d).card = s+1)
    (hkey : ∀ d w b, K d ⊆ row F w b ↔ b = d ∧ T ⊆ row F w c) :
    t < (rivals E (row F z c) T).card := by
  let B := univ.filter fun w : Word A s => row F w c ∈ E ∧ T ⊆ row F w c ∧
    (w = z ∨ conflict (row F z c) (row F w c))
  have hz : z ∈ B := mem_filter.mpr ⟨mem_univ _, hs, hts, .inl rfl⟩
  let f := fun u : Word A s × Pattern t => row F u.1 u.2
  have inj : Function.Injective f := row_injective ht F
  let G := (B ×ˢ (univ : Finset (Pattern t))).image f
  let D := E \ G
  have gone (w : Word A s) (hw : w ∈ B) (d : Pattern t) : row F w d ∉ D := by
    intro h
    exact (mem_sdiff.mp h).2
      (mem_image.mpr ⟨(w,d), mem_product.mpr ⟨hw,mem_univ _⟩,rfl⟩)
  have hD : D ⊆ E := sdiff_subset
  have hlt : D ⊂ E := (ssubset_iff_of_subset hD).mpr ⟨_, hs, gone z hz c⟩
  have hcard : E.card ≤ D.card + B.card * (t+1) := by
    have hb : E ⊆ D ∪ G := by
      intro P hP
      by_cases h : P ∈ G
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hP, h⟩)
    refine (card_le_card hb).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_image_le.trans (by simp [card_product, Pattern])
  have hK (b : Pattern t) := (hkey b z b).mpr ⟨rfl, hts⟩
  have hW : (univ.image K).card = t+1 := by
    have hi : Function.Injective K := fun b d e =>
      ((hkey d z b).mp (e ▸ hK b : K d ⊆ row F z b)).1
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  have hsum : t+1 < B.card := by
    refine bundle_loss hc B D (univ.image K) full hlt hcard hW ?_ ?_ ?_ ?_
    · intro w hw j
      have hew := (mem_filter.mp hw).2.1
      refine ⟨full_card w j, CoreTools.cap_gain hD hew (gone w hw c)
        ((contains_full F w w c j).mpr rfl) (hc.1 _ hew) ?_⟩
      intro R hr hu _
      obtain ⟨⟨v,b⟩, _, rfl⟩ := mem_image.mp (he (hD hr))
      obtain rfl := (contains_full F w v b j).mp hu
      exact gone _ hw b hr
    · intro w _ v _ j l e
      have hw : w = v := (contains_full F v w c l).mp
        (e ▸ (contains_full F w w c j).mpr rfl)
      subst v
      exact ⟨rfl, full_inj w e⟩
    · intro U hU
      obtain ⟨b, _, rfl⟩ := mem_image.mp hU
      have hb := retained F E he hc ht z c hs b
      refine ⟨hsize b, CoreTools.cap_gain hD hb (gone z hz b) (hK b) (hc.1 _ hb) ?_⟩
      intro R hr hu conf
      obtain ⟨⟨v,d⟩, _, rfl⟩ := mem_image.mp (he (hD hr))
      obtain ⟨rfl, hv⟩ := (hkey b v d).mp hu
      exact gone v (mem_filter.mpr ⟨mem_univ _, retained F E he hc ht v _ (hD hr) c, hv,
        .inr (same_color_conflict F z v _ c conf)⟩) _ hr
    · intro w _ j hmem
      obtain ⟨b, _, heq⟩ := mem_image.mp hmem
      have all_eq (d : Pattern t) : d = b := ((hkey b w d).mp
        (heq.symm ▸ (contains_full F w w d j).mpr rfl)).1
      have hbad := (all_eq ⟨0,by omega⟩).trans (all_eq ⟨1,by omega⟩).symm
      simpa using congrArg Fin.val hbad
  have hi : Function.Injective (fun w => row F w c) :=
    fun w v h => congrArg Prod.fst (inj (a₁ := (w,c)) (a₂ := (v,c)) h)
  have hsub : B.image (fun w => row F w c) ⊆
      insert (row F z c) (rivals E (row F z c) T) := by
    intro R hR
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hR
    obtain ⟨hew, htw, h⟩ := (mem_filter.mp hw).2
    rcases h with rfl | h
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_rivals.mpr ⟨hew, htw, h⟩)
  have hcount := (card_le_card hsub).trans (card_insert_le ..)
  rw [card_image_of_injective _ hi] at hcount
  omega

end RivalTools
theorem force_rivals {X A : Type} [Fintype X] [Fintype A] [AddCommGroup A] {s t : ℕ}
    (ht : 0 < t) (F : A → Sample X) (E : Rows (Space X A s t))
    (he : E ⊆ univ.image (fun u : Word A s × Pattern t => row F u.1 u.2))
    (hc : core E (s+1)) :
    ∀ S ∈ E, (∀ T ∈ S.powersetCard (s+1), t ≤ (rivals E S T).card) ∧
      ∃ T ∈ S.powersetCard (s+1), (rivals E S T).card = t := by
  intro S hs
  obtain ⟨⟨z,c⟩, _, rfl⟩ := mem_image.mp (he hs)
  let u : Fin t := ⟨0,ht⟩
  have eq := full_count F E he hc z c hs u
  refine ⟨?_, full z u, mem_powersetCard.mpr
    ⟨(contains_full F z z c u).mpr rfl, full_card z u⟩, eq⟩
  intro T hT
  by_cases h : ∀ d, T ⊆ row F z d
  · refine eq.ge.trans (card_le_card ?_)
    intro R hR
    obtain ⟨hr, hu, hconf⟩ := mem_rivals.mp hR
    refine mem_rivals.mpr ⟨hr, ?_, hconf⟩
    obtain ⟨⟨w,d⟩, _, rfl⟩ := mem_image.mp (he hr)
    obtain rfl := (contains_full F z w d u).mp hu
    exact h d
  obtain ⟨K, _, hsize, hkey⟩ := recolor F z c T hT h
  exact (color_charge F E he hc ht z c T hs (mem_powersetCard.mp hT).1 K hsize hkey).le

end
end ExactOpponent.Lift
namespace ExactOpponent
open Finset
open scoped Classical
noncomputable section

namespace Pad

/-- To extend an r-key U inside S, choose the remaining points outside U. -/
lemma extensions {α : Type} {r k : ℕ} {S U : Finset α}
    (hU : U ∈ S.powersetCard r) (hr : r ≤ k) :
    ((S.powersetCard k).filter (U ⊆ ·)).card = (S.card - r).choose (k - r) := by
  obtain ⟨hu, hu'⟩ := mem_powersetCard.mp hU
  rw [← hu', ← card_sdiff_of_subset hu, ← card_powersetCard]
  symm
  refine card_bij (fun V _ => V ∪ U) ?_ ?_ ?_
  · intro V hV
    obtain ⟨hv, hv'⟩ := mem_powersetCard.mp hV
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (hv.trans sdiff_subset) hu, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint (disjoint_of_subset_left hv sdiff_disjoint), hv',
      hu', Nat.sub_add_cancel hr]
  · intro V hV W hW he
    have hd {T : Finset α} (hT : T ∈ (S \ U).powersetCard (k - U.card)) :
        Disjoint T U := disjoint_of_subset_left (mem_powersetCard.mp hT).1 sdiff_disjoint
    simpa only [union_sdiff_cancel_right (hd hV), union_sdiff_cancel_right (hd hW)]
      using congrArg (fun T => T \ U) he
  · intro T hT
    obtain ⟨ht, hut⟩ := mem_filter.mp hT
    obtain ⟨hts, ht'⟩ := mem_powersetCard.mp ht
    refine ⟨T \ U, mem_powersetCard.mpr ⟨?_, ?_⟩, sdiff_union_of_subset hut⟩
    · exact fun x hx => mem_sdiff.mpr ⟨hts (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_of_subset hut, ht']

/-- Sum over flags U ⊆ T ⊆ S, counting each U with its extension multiplicity. -/
lemma flags {α : Type} {r k : ℕ} (S : Finset α) (hr : r ≤ k) (w : Finset α → ℕ) :
    (∑ T ∈ S.powersetCard k, ∑ U ∈ T.powersetCard r, w U) =
      (S.card - r).choose (k - r) * ∑ U ∈ S.powersetCard r, w U := by
  let upper (U : Finset α) := (S.powersetCard k).filter (U ⊆ ·)
  have swap (T U : Finset α) :
      T ∈ S.powersetCard k ∧ U ∈ T.powersetCard r ↔
        T ∈ upper U ∧ U ∈ S.powersetCard r := by
    simp only [upper, mem_filter, mem_powersetCard]
    exact ⟨fun ⟨ht, hu, hc⟩ => ⟨⟨ht, hu⟩, hu.trans ht.1, hc⟩,
      fun ⟨⟨ht, hu⟩, _, hc⟩ => ⟨ht, hu, hc⟩⟩
  rw [sum_comm' swap, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [sum_const, Nat.nsmul_eq_mul, show (upper U).card = _ from extensions hU hr]

variable {A X Y : Type} {m k r : ℕ}

/-- For every k-key, select one predictor maximizing its payoff across indexed rows.
Its payoff dominates the average over predictors read from its r-subkeys. -/
lemma average [Fintype A] [Fintype X] (F : A → Sample X)
    (hf : ∀ a, (F a).card = m) (hr : r ≤ k) (g : Table X) :
    (m - r).choose (k - r) * (∑ a, pay g (F a) r) ≤ k.choose r * score F k := by
  let keys := (univ : Sample X).powersetCard k
  let rows (T : Sample X) := univ.filter fun a => T ∈ (F a).powersetCard k
  have swap (a : A) (T : Sample X) :
      a ∈ univ ∧ T ∈ (F a).powersetCard k ↔ a ∈ rows T ∧ T ∈ keys := by
    simp only [rows, mem_filter, mem_univ, true_and]
    exact ⟨fun ht => ⟨ht, powersetCard_mono (subset_univ _) ht⟩, And.left⟩
  let value (T : Sample X) (f : X → Bool) :=
    ∑ a ∈ rows T, if fits f (F a) then 1 else (0 : ℕ)
  choose h _ hmax using fun T => exists_max_image univ (value T) univ_nonempty
  calc
    _ = ∑ a, ∑ T ∈ (F a).powersetCard k,
          ∑ U ∈ T.powersetCard r, if fits (g U) (F a) then 1 else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [flags (F a) hr (fun U => if fits (g U) (F a) then 1 else 0), hf]
      rfl
    _ ≤ k.choose r * ∑ a, pay h (F a) k := by
      unfold pay
      rw [sum_comm' swap, sum_comm' swap, mul_sum]
      refine sum_le_sum fun T ht => ?_
      rw [sum_comm]
      have hle := sum_le_card_nsmul (T.powersetCard r) (fun U => value T (g U))
        (value T (h T)) (fun U _ => hmax T (g U) (mem_univ _))
      rw [Nat.nsmul_eq_mul, card_powersetCard, (mem_powersetCard.mp ht).2] at hle
      exact hle
    _ ≤ _ := Nat.mul_le_mul_left _ (le_sup (f := fun b : Table X => ∑ a, pay b (F a) k)
      (mem_univ h))

lemma indicator_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then 1 else 0 : ℕ) ≤ (if q then 1 else 0) := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp [hp]

lemma pullback (e : X ↪ Y) (g : Table Y) (S : Sample X) (r : ℕ) :
    pay g (liftRow e S) r ≤ pay (fun T x => g (liftRow e T) (e x)) S r := by
  let f := e.prodMap (Function.Embedding.refl Bool)
  have hl (U : Sample X) : liftRow e U = U.map f := by rw [map_eq_image]; rfl
  unfold pay
  rw [hl, powersetCard_map, sum_map]
  refine sum_le_sum fun T _ => ?_
  simp only [hl]
  exact indicator_mono fun h x b hx => h (e x) b (mem_map.mpr ⟨(x, b), hx, rfl⟩)

lemma pay_zero (g : Table Y) {S R : Sample Y} (h : S ⊆ R) : pay g R 0 ≤ pay g S 0 := by
  simp only [pay, powersetCard_zero, sum_singleton]
  exact indicator_mono fun hf x b hx => hf x b (h hx)

/-- Split the keys according to whether they contain the new padding point. -/
lemma pay_insert (g : Table Y) {p : Y × Bool} {S : Sample Y} (hp : p ∉ S) (r : ℕ) :
    pay g (insert p S) (r + 1) ≤ pay (fun T => g (insert p T)) S r + pay g S (r + 1) := by
  have restrict {h : Y → Bool} (hf : fits h (insert p S)) : fits h S :=
    fun x b hx => hf x b (mem_insert_of_mem hx)
  unfold pay
  simp only [← card_filter]
  rw [powersetCard_succ_insert hp, filter_union, add_comm]
  refine (card_union_le _ _).trans (Nat.add_le_add (card_le_card ?_) ?_)
  · intro T ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, restrict (mem_filter.mp ht).2⟩
  · refine (card_le_card ?_).trans (card_image_le (f := insert p))
    intro T ht
    obtain ⟨hi, hf⟩ := mem_filter.mp ht
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨U, mem_filter.mpr ⟨hu, restrict hf⟩, rfl⟩

end Pad

/-- The maximum score divided by the number of keys per row is nondecreasing. -/
theorem normalized_score_mono {A X : Type} [Fintype A] [Fintype X] {m k r : ℕ}
    (F : A → Sample X) (hf : ∀ a, (F a).card = m) (hr : r ≤ k) (hk : k ≤ m) :
    m.choose k * score F r ≤ m.choose r * score F k := by
  obtain ⟨g, _, hg⟩ := exists_max_image univ (fun g : Table X => ∑ a, pay g (F a) r)
    univ_nonempty
  have hs : score F r ≤ ∑ a, pay g (F a) r := Finset.sup_le hg
  refine (Nat.mul_le_mul_left _ hs).trans ?_
  have h := Nat.mul_le_mul_left (m.choose k) (Pad.average F hf hr g)
  rw [← Nat.mul_assoc (m.choose k) (k.choose r), Nat.choose_mul hr,
    Nat.mul_assoc (m.choose r), Nat.mul_left_comm (m.choose k),
    Nat.mul_left_comm (m.choose r)] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.choose_pos (Nat.sub_le_sub_right hk r))

/-- Embedding the coordinates and adjoining common padding cannot improve the
normalized payoff beyond the best original k-key table. -/
theorem padded_bound {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] {m k r : ℕ}
    (F : A → Sample X) (hf : ∀ a, (F a).card = m) (e : X ↪ Y) (P : Sample Y)
    (disj : ∀ a, Disjoint (liftRow e (F a)) P) (hr : r ≤ k) (hk : k ≤ m) (g : Table Y) :
    m.choose k * (∑ a, pay g (liftRow e (F a) ∪ P) r) ≤ (m + P.card).choose r * score F k := by
  induction P using Finset.induction_on generalizing r g with
  | empty =>
    simp only [union_empty, card_empty, add_zero]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (normalized_score_mono F hf hr hk)
    let h : Table X := fun T x => g (liftRow e T) (e x)
    refine le_trans ?_ (le_sup (f := fun b : Table X => ∑ a, pay b (F a) r) (mem_univ h))
    exact sum_le_sum fun a _ => Pad.pullback e g (F a) r
  | @insert p P hp ih =>
    have hd a := (disjoint_insert_right.mp (disj a)).2
    have fresh (a : A) : p ∉ liftRow e (F a) ∪ P :=
      fun h => (mem_union.mp h).elim (disjoint_insert_right.mp (disj a)).1 hp
    simp only [union_insert, card_insert_of_notMem hp, ← Nat.add_assoc]
    cases r with
    | zero =>
      have h := ih hd hr g
      rw [Nat.choose_zero_right] at h ⊢
      exact le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun a _ =>
        Pad.pay_zero g (subset_insert p (liftRow e (F a) ∪ P)))) h
    | succ r =>
      rw [Nat.choose_succ_succ, Nat.add_mul]
      refine le_trans ?_ (Nat.add_le_add
        (ih hd (Nat.le_of_succ_le hr) (fun T => g (insert p T))) (ih hd hr g))
      rw [← Nat.mul_add, ← sum_add_distrib]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun a _ => Pad.pay_insert g (fresh a) r)

end
end ExactOpponent

namespace ExactOpponent.Lift
open Finset
open scoped Classical

namespace PolicyTools

variable {X A : Type} {s t : ℕ}

/-- Any two new inputs receiving a common positive label must be copies of the same bit. -/
theorem same_block {u v : (Slot s t × A) ⊕ Block t} {h₀ f : X → Bool} {c : Pattern t}
    (hu : extend h₀ f c (.inr u) = true) (hv : extend h₀ f c (.inr v) = true)
    (g : X → Bool) (b : Pattern t) : extend h₀ g b (.inr u) = extend h₀ g b (.inr v) := by
  cases u <;> cases v <;> simp [extend] at hu hv ⊢
  rw [hu.symm.trans hv]

/-- Flipping a baseline bit forces the active color. -/
theorem forced {c j : Pattern t} {f h₀ : X → Bool} {x : X}
    (e : (if c = j then f x else h₀ x) = !(h₀ x)) : j = c := by
  by_contra ne
  rw [ite_eq_right (Ne.symm ne)] at e
  cases hx : h₀ x <;> simp [hx] at e

theorem pad_card (z : Word A s) (c : Pattern t) :
    (pad (X := X) z c).card = s + 2 * t := by
  have hn : Function.Injective (name (X := X) (t := t) z) := by
    intro i j e
    exact congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst e)))
  have hb : Function.Injective (mark (X := X) (A := A) (s := s) c) := by
    intro u v e
    by_cases hu : c < u <;> by_cases hv : c < v <;> simp [mark, hu, hv] at e
    · exact e
    · exact e
  have hd : Disjoint (univ.image (name (X := X) (t := t) z)) (marks c) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, e⟩ := mem_image.mp hq
    unfold mark at e
    split at e <;> simp [name] at e
  rw [pad, card_union_of_disjoint hd, marks, card_image_of_injective _ hn,
    card_image_of_injective _ hb]
  rw [card_erase_of_mem (mem_univ c)]
  simp only [Slot, Pattern, card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

theorem mem_lift {Y : Type} {e : X ↪ Y} {S : Sample X} {p : Y × Bool}
    (hp : p ∈ liftRow e S) : ∃ x b, (x, b) ∈ S ∧ (e x, b) = p := by
  obtain ⟨⟨x, b⟩, h, he⟩ := mem_image.mp hp
  exact ⟨x, b, h, he⟩

theorem card_lift {Y : Type} (e : X ↪ Y) (S : Sample X) :
    (liftRow e S).card = S.card := by
  apply card_image_of_injective
  rintro ⟨x, a⟩ ⟨y, b⟩ he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact Prod.ext (e.injective h₁) h₂

theorem old_pad_disjoint (S : Sample X) (z : Word A s) (c : Pattern t) :
    Disjoint (liftRow (old A s t c) S) (pad z c) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨x, b, _, rfl⟩ := mem_lift hp
  rcases mem_union.mp hq with hn | hm
  · obtain ⟨i, _, e⟩ := mem_image.mp hn
    simp [name, old] at e
  · obtain ⟨j, _, e⟩ := mem_image.mp hm
    unfold mark at e
    split at e <;> simp [old] at e

end PolicyTools

/-- If a shattered set uses an old point, all of it lies in a single copy. -/
theorem policy_vc {X : Type} {H : Set (X → Bool)} {d : ℕ} (h : vc H d)
    (hd : 0 < d) {h₀ : X → Bool} (h0 : h₀ ∈ H) (A : Type) (s t : ℕ) :
    vc (policy H h₀ A s t) d := by
  intro D hD
  rw [← card_toLeft_add_card_toRight]
  obtain ⟨_, ⟨f, _, c, rfl⟩, high⟩ :=
    hD (Sum.elim (fun p => !(h₀ p.2)) (fun _ => true))
  rcases D.toLeft.eq_empty_or_nonempty with he | ⟨⟨j, x⟩, hx⟩
  · rw [he, card_empty, zero_add]
    refine le_trans (card_le_one.mpr ?_) hd
    intro u hu v hv
    replace hu := mem_toRight.mp hu
    replace hv := mem_toRight.mp hv
    obtain ⟨_, ⟨g, _, b, rfl⟩, hone⟩ := hD (fun y => decide (y = .inr v))
    have e := PolicyTools.same_block (high _ hu) (high _ hv) g b
    rw [hone _ hu, hone _ hv] at e
    simpa using e
  · have active : ∀ p ∈ D.toLeft, p.1 = c := by
      rintro ⟨i, y⟩ hy
      exact PolicyTools.forced (f := f) (h₀ := h₀) (x := y) (high _ (mem_toLeft.mp hy))
    have he : D.toRight = ∅ := by
      obtain ⟨_, ⟨g, _, b, rfl⟩, low⟩ :=
        hD (Sum.elim (fun p => !(h₀ p.2)) (fun _ => false))
      have hj : j = b :=
        PolicyTools.forced (f := g) (h₀ := h₀) (x := x) (low _ (mem_toLeft.mp hx))
      have hb : b = c := hj.symm.trans (active _ hx)
      rw [hb] at low
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have p := high _ (mem_toRight.mp hu)
      have q := low _ (mem_toRight.mp hu)
      cases u <;> simp [extend] at p q
      exact q p
    have inj : Set.InjOn Prod.snd (D.toLeft : Set (Pattern t × X)) := by
      intro a ha b hb hab
      exact Prod.ext ((active a ha).trans (active b hb).symm) hab
    rw [he, card_empty, add_zero, ← card_image_of_injOn inj]
    apply h
    intro v
    obtain ⟨_, ⟨g, hg, b, rfl⟩, agree⟩ :=
      hD (Sum.elim (fun p => v p.2) (fun _ => false))
    refine ⟨if b = c then g else h₀, by split <;> assumption, ?_⟩
    intro y hy
    obtain ⟨⟨i, w⟩, hw, rfl⟩ := mem_image.mp hy
    have hi : i = c := active _ hw
    subst i
    have hw' := agree _ (mem_toLeft.mp hw)
    by_cases hb : b = c <;> simpa [extend, hb] using hw'

theorem valid_row {X A : Type} [AddCommGroup A] {s t m : ℕ} {H : Set (X → Bool)}
    (F : A → Sample X) (hf : ∀ a, (∃ h ∈ H, fits h (F a)) ∧ (F a).card = m)
    (h₀ : X → Bool) (z : Word A s) (c : Pattern t) :
    (∃ h ∈ policy H h₀ A s t, fits h (row F z c)) ∧
    (row F z c).card = m + (s + 2 * t) := by
  obtain ⟨⟨f, hfH, hfit⟩, hc⟩ := hf (∑ i, z i)
  constructor
  · refine ⟨extend h₀ f c, ⟨f, hfH, c, rfl⟩, ?_⟩
    intro x b hx
    rcases mem_union.mp hx with hl | hp
    · obtain ⟨y, a, hy, e⟩ := PolicyTools.mem_lift hl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      change (if c = c then f y else h₀ y) = a
      rw [ite_eq_left rfl]
      exact hfit y a hy
    · rcases mem_union.mp hp with hn | hm
      · obtain ⟨i, _, e⟩ := mem_image.mp hn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rfl
      · obtain ⟨j, hj, e⟩ := mem_image.mp hm
        have hne := (mem_erase.mp hj).1
        unfold mark at e
        split at e
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          simp [extend]
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          simp [extend, Ne.symm hne]
  · rw [row, card_union_of_disjoint (PolicyTools.old_pad_disjoint _ _ _),
      PolicyTools.pad_card, PolicyTools.card_lift, hc]

theorem part_bound {X A : Type} {s t : ℕ} (z : Word A s) (c : Pattern t) (i : Pos s) :
    (part (X := X) z c i).card ≤ s + 2 * t := by
  have hsub : part (X := X) z c i ⊆ pad z c :=
    union_subset_union_left (image_subset_image (filter_subset _ _))
  exact (card_le_card hsub).trans (PolicyTools.pad_card z c).le

end ExactOpponent.Lift



namespace ExactOpponent
namespace SmallCost

/-- Padding costs at most a factor of 3/2 for each selected point. -/
theorem padding {m n r : ℕ} (h : 2 * n ≤ 3 * (m + 1 - r)) :
    2 ^ r * n.choose r ≤ 3 ^ r * m.choose r := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos r)
  rw [Nat.mul_left_comm (Nat.factorial r) (2 ^ r), ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_left_comm (Nat.factorial r) (3 ^ r), ← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ 2 ^ r * n ^ r := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n r)
    _ = (2 * n) ^ r := (mul_pow ..).symm
    _ ≤ (3 * (m + 1 - r)) ^ r := Nat.pow_le_pow_left h r
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m r)

/-- A lower bound on one consecutive ratio in Pascal's triangle. -/
theorem step {m i a : ℕ} (h : (a + 1) * (i + 1) ≤ m + 1) :
    a * m.choose i ≤ m.choose (i + 1) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos i)
  rw [Nat.choose_succ_right_eq, Nat.mul_comm a, Nat.mul_assoc]
  rw [Nat.add_mul, Nat.one_mul] at h
  exact Nat.mul_le_mul_left _ (show a * (i + 1) ≤ m - i by omega)

/-- Every step through the first quarter of the row at least triples the coefficient. -/
theorem tripling {m r d : ℕ} (h : 4 * (r + d) ≤ m + 1) :
    3 ^ d * m.choose r ≤ m.choose (r + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Nat.mul_assoc, Nat.add_succ]
    exact (Nat.mul_le_mul_left 3 (ih (by omega))).trans (step (by omega))

theorem prefactor (r : ℕ) : 3 * r ≤ 2 * 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    by_cases h : r = 0
    · subst r
      decide
    omega

end SmallCost

/-- The first r steps from r to 2r absorb the padding and leave a factor of 2^r.
One more step doubles the coefficient, covering the remaining linear cost. -/
theorem small_cost {m k r t : ℕ} (hr : 0 < r) (ht : t ≤ 2)
    (hk : 4 * r ≤ k) (hm : 2 * k ≤ m) :
    r * (t + 1) * (m + (r - 1 + 2 * t)).choose r ≤ m.choose k := by
  have mono : ∀ i ≤ k, m.choose i ≤ m.choose k := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih
  have hpre : r * (t + 1) ≤ 2 * 2 ^ r := by
    rw [Nat.mul_comm r]
    exact (Nat.mul_le_mul_right r (show t + 1 ≤ 3 by omega)).trans (SmallCost.prefactor r)
  calc
    _ ≤ 2 * 2 ^ r * (m + (r - 1 + 2 * t)).choose r := Nat.mul_le_mul_right _ hpre
    _ = 2 * (2 ^ r * (m + (r - 1 + 2 * t)).choose r) := Nat.mul_assoc ..
    _ ≤ 2 * (3 ^ r * m.choose r) := Nat.mul_le_mul_left _ (SmallCost.padding (by omega))
    _ ≤ 2 * m.choose (r + r) := Nat.mul_le_mul_left _ (SmallCost.tripling (by omega))
    _ ≤ m.choose (r + r + 1) := SmallCost.step (by omega)
    _ ≤ m.choose k := mono _ (by omega)

end ExactOpponent
namespace ExactOpponent.Lift
open Finset
open scoped Classical
noncomputable section
namespace Pay

variable {X A : Type} {s t : ℕ}

def silent (T : Sample (Space X A s t)) (i : Pos s) : Prop :=
  ∀ (w : Word A s) (j : Slot s t), pos j = i → name w j ∉ T

def skipPos (T : Sample (Space X A s t)) : Pos s :=
  if h : ∃ i, silent T i then h.choose else none

def share (g : Table (Space X A s t)) (i : Pos s) (S : Sample (Space X A s t)) :=
  ((S.powersetCard (s+1)).filter (fun T => skipPos T = i ∧ fits (g T) S)).card

def thin [AddCommGroup A] (F : A → Sample X) (z : Word A s) (c : Pattern t)
    (i : Pos s) : Sample (Space X A s t) :=
  liftRow (old A s t c) (F (∑ j, z j)) ∪ part z c i

variable [AddCommGroup A] (F : A → Sample X) (z : Word A s) (c : Pattern t)

theorem partial_le (i : Pos s) : thin F z c i ⊆ row F z c := by
  unfold thin row part pad
  exact union_subset_union (Subset.refl _)
    (union_subset_union (image_mono _ (filter_subset _ _)) (Subset.refl _))

/-- Every key is either a full identifier or can be read after forgetting
one of the independent coordinates of the word. -/
theorem cover {T : Sample (Space X A s t)}
    (hT : T ∈ (row F z c).powersetCard (s + 1)) :
    (∃ u : Fin t, T = full z u) ∨ T ⊆ thin F z c (skipPos T) := by
  obtain ⟨hs, hk⟩ := mem_powersetCard.mp hT
  by_cases h : ∀ i, ∃ j : Slot s t, pos j = i ∧ name z j ∈ T
  · obtain ⟨u, hu, hm⟩ := h none
    cases u with
    | inl u => simp [pos] at hu
    | inr u =>
      left
      refine ⟨u, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
      · refine insert_subset hm (image_subset_iff.mpr ?_)
        intro i _
        obtain ⟨j, hj, he⟩ := h (some i)
        cases j with
        | inl j =>
          have e : j = i := by simpa [pos] using hj
          subst i
          exact he
        | inr j => simp [pos] at hj
      · rw [hk, full_card]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hsil : ∃ j, silent T j := by
      refine ⟨i, ?_⟩
      intro w j hj hw
      have he := (RivalTools.mem_name F w z c j).mp (hs hw)
      have he' : name (X := X) w j = name z j := by simp [name, he]
      exact hi j hj (he' ▸ hw)
    have hn : silent T (skipPos T) := by
      rw [skipPos, dite_eq_left hsil]
      exact hsil.choose_spec
    refine Or.inr (fun x hx => ?_)
    rcases mem_union.mp (hs hx) with h' | h'
    · exact mem_union_left _ h'
    apply mem_union_right
    rcases mem_union.mp h' with h' | h'
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h'
      exact mem_union_left _ (mem_image_of_mem _
        (mem_filter.mpr ⟨hj, fun e => hn z j e hx⟩))
    exact mem_union_right _ h'

theorem row_pay (g : Table (Space X A s t)) :
    pay g (row F z c) (s + 1) ≤
      ∑ u : Fin t, (if fits (g (full z u)) (row F z c) then 1 else 0) +
      ∑ i : Pos s, share g i (thin F z c i) := by
  let front := univ.filter fun u : Fin t => fits (g (full z u)) (row F z c)
  let back := fun i : Pos s =>
    ((thin F z c i).powersetCard (s + 1)).filter fun T => skipPos T = i ∧ fits (g T) (thin F z c i)
  have sub : ((row F z c).powersetCard (s+1)).filter (fun T => fits (g T) (row F z c)) ⊆
      front.image (full z) ∪ univ.biUnion back := by
    intro T hT
    obtain ⟨ht, hf⟩ := mem_filter.mp hT
    rcases cover F z c ht with ⟨u, rfl⟩ | hi
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hf⟩))
    refine mem_union_right _ (mem_biUnion.mpr ⟨skipPos T, mem_univ _, mem_filter.mpr ⟨?_, rfl, ?_⟩⟩)
    · exact mem_powersetCard.mpr ⟨hi, (mem_powersetCard.mp ht).2⟩
    exact fun x b hx => hf x b (partial_le F z c (skipPos T) hx)
  have hb : (front.image (full z) ∪ univ.biUnion back).card ≤
      front.card + ∑ i, (back i).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_biUnion_le)
  simpa only [front, back, share, card_filter, pay] using (card_le_card sub).trans hb

/-- The two rows address the same comparison point with opposite labels. -/
theorem pattern_eq {h : Space X A s t → Bool} {b : Pattern t}
    (hc : fits h (row F z c)) (hb : fits h (row F z b)) : c = b := by
  by_contra hn
  have q := RivalTools.has_mark F z c b hn
  have p := RivalTools.has_mark F z b c (Ne.symm hn)
  rcases lt_or_gt_of_ne hn with e | e
  · rw [mark, ite_eq_left e] at q
    rw [mark, ite_eq_right e.not_gt] at p
    exact (by decide : true ≠ false) ((hc _ _ q).symm.trans (hb _ _ p))
  · rw [mark, ite_eq_left e] at p
    rw [mark, ite_eq_right e.not_gt] at q
    exact (by decide : true ≠ false) ((hb _ _ p).symm.trans (hc _ _ q))

theorem full_pay (g : Table (Space X A s t)) :
    ∑ c : Pattern t, ∑ u : Fin t, (if fits (g (full z u)) (row F z c) then 1 else 0) ≤ t := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
  intro u _
  rw [← card_filter]
  exact card_le_one.mpr fun a ha b hb =>
    pattern_eq F z a (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem shifted (i : Pos s) (a : A) :
    thin F (z + Pi.single i a) c i =
      liftRow (old A s t c) (F ((∑ j, z j) + a)) ∪ part z c i := by
  have same : part (X := X) (z + Pi.single i a) c i = part z c i := by
    unfold part
    congr 1
    apply image_congr
    intro j hj
    simp [name, Pi.single_eq_of_ne (mem_filter.mp hj).2]
  have sum : ∑ j, (z + Pi.single i a : Word A s) j = (∑ j, z j) + a := by
    simp [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
  rw [thin, same, sum]

theorem translate {B : Type} [Fintype B] [AddCommGroup B] (v : B → ℕ) (a : B) :
    (∑ w, v (w + a)) = ∑ w, v w :=
  Equiv.sum_comp (Equiv.addRight a) v

variable [Fintype A]

/-- Translate the word in the deleted coordinate. Its sum then ranges
bijectively over the old rows, but the padding is unchanged. -/
theorem average (i : Pos s) (g : Table (Space X A s t)) :
    Fintype.card A * (∑ w : Word A s, share g i (thin F w c i)) =
      ∑ w : Word A s, ∑ a, share g i
        (liftRow (old A s t c) (F a) ∪ part w c i) := by
  let v := fun w : Word A s => share g i (thin F w c i)
  calc
    _ = ∑ a : A, ∑ w : Word A s, v (w + Pi.single i a) := by
      have same (a : A) := translate (B := Word A s) v (Pi.single i a)
      simp only [same, sum_const, card_univ, smul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      simp only [v, shifted]
      exact Equiv.sum_comp (Equiv.addLeft (∑ j, w j)) (fun a =>
        share g i (liftRow (old A s t c) (F a) ∪ part w c i))

omit [AddCommGroup A] [Fintype A] in
theorem pieces (S : Sample X) (g : Table (Space X A s t)) :
    (∑ i, share g i (liftRow (old A s t c) S ∪ part z c i)) ≤
      pay (fun T => extend (fun _ => false) (fun x => g T (old A s t c x)) c)
        (liftRow (old A s t c) S ∪ pad z c) (s+1) := by
  let B := liftRow (old A s t c) S
  let U := fun i => ((B ∪ part z c i).powersetCard (s+1)).filter
    (fun T => skipPos T = i ∧ fits (g T) (B ∪ part z c i))
  have dis : (↑(univ : Finset (Pos s)) : Set (Pos s)).PairwiseDisjoint U := by
    intro i _ j _ hn
    exact disjoint_left.mpr fun _ hi hj =>
      hn ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hj).2.1)
  change (∑ i, (U i).card) ≤ _
  rw [← card_biUnion dis, pay, ← card_filter]
  apply card_le_card
  intro T hT
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hT
  obtain ⟨ht, _, hg⟩ := mem_filter.mp hi
  have sub : part (X := X) z c i ⊆ pad z c :=
    union_subset_union (image_mono _ (filter_subset _ _)) (Subset.refl _)
  refine mem_filter.mpr ⟨powersetCard_mono (union_subset_union (Subset.refl B) sub) ht, ?_⟩
  intro x b hx
  rcases mem_union.mp hx with hl | hp
  · obtain ⟨y, a, hy, e⟩ := PolicyTools.mem_lift hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    change (if c = c then g T (old A s t c y) else false) = a
    rw [ite_eq_left rfl]
    exact hg _ _ (mem_union_left _ hl)
  rcases mem_union.mp hp with hn | hm
  · obtain ⟨j, _, e⟩ := mem_image.mp hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl
  obtain ⟨j, hj, e⟩ := mem_image.mp hm
  have hne := (mem_erase.mp hj).1
  unfold mark at e
  split at e <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj e <;> simp [extend, Ne.symm hne]

variable [Fintype X] {m k : ℕ} (hf : ∀ a, (F a).card = m)
  (hr : s + 1 ≤ k) (hk : k ≤ m)

include hf hr hk in
theorem thin_bound (g : Table (Space X A s t)) :
    (m.choose k * Fintype.card A) * (∑ w : Word A s, ∑ i, share g i (thin F w c i)) ≤
      Fintype.card (Word A s) * ((m + (s + 2*t)).choose (s+1) * score F k) := by
  rw [Nat.mul_assoc, sum_comm, mul_sum]
  simp_rw [average]
  rw [sum_comm, mul_sum]
  refine (sum_le_card_nsmul _ _ _ ?_).trans (by rw [card_univ, smul_eq_mul])
  intro w _
  rw [sum_comm]
  have h := padded_bound F hf (old A s t c) (pad w c)
    (fun a => PolicyTools.old_pad_disjoint _ _ _) hr hk
    (fun T => extend (fun _ => false) (fun x => g T (old A s t c x)) c)
  rw [PolicyTools.pad_card] at h
  refine (Nat.mul_le_mul_left _ (sum_le_sum fun a _ => pieces w c (F a) g)).trans ?_
  convert h using 1
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext
  simp only [mem_union]

include hf hr hk in
theorem below (g : Table (Space X A s t))
    (gap : score F k < Fintype.card A)
    (spare : (t+1) * (m + (s + 2*t)).choose (s+1) ≤ m.choose k) :
    (∑ w : Word A s, ∑ b : Pattern t, ∑ i : Pos s, share g i (thin F w b i)) <
      Fintype.card (Word A s) := by
  let W := Fintype.card (Word A s)
  let C := (m + (s + 2*t)).choose (s+1)
  let h := m.choose k * Fintype.card A
  apply Nat.lt_of_mul_lt_mul_left (a := h)
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Pattern t, W * (C * score F k) := by
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      exact thin_bound F b hf hr hk g
    _ = W * (((t+1)*C) * score F k) := by
      simp only [sum_const, card_univ, Pattern,
        Fintype.card_fin, smul_eq_mul]
      ac_rfl
    _ ≤ W * (m.choose k * score F k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ spare)
    _ < W * h :=
      Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left gap (Nat.choose_pos hk)) (Fintype.card_pos)
    _ = _ := Nat.mul_comm _ _

theorem score_lt {B Y : Type} [Fintype B] [Fintype Y] {k n : ℕ} (f : B → Sample Y)
    (h : ∀ g : Table Y, (∑ b, pay g (f b) k) < n) : score f k < n := by
  unfold score
  obtain ⟨g, _, hg⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun g : Table Y => ∑ b, pay g (f b) k)
  exact hg.trans_lt (h g)

include hf hr hk in
theorem deficit (ht : 0 < t) (gap : score F k < Fintype.card A)
    (spare : (t+1) * (m + (s + 2*t)).choose (s+1) ≤ m.choose k) :
    let f := fun u : Word A s × Pattern t => row F u.1 u.2
    total (univ.image f) (s + 1) < (univ.image f).card := by
  intro f
  have inj : Function.Injective f := row_injective ht F
  have he : total (univ.image f) (s + 1) = score f (s+1) := by
    convert total_image f inj (s+1) using 2
    ext
    simp only [mem_image, mem_univ]
  rw [he, card_image_of_injective _ inj, card_univ, Fintype.card_prod]
  refine score_lt f fun g => ?_
  rw [Fintype.sum_prod_type]
  refine lt_of_le_of_lt (sum_le_sum fun w _ => sum_le_sum fun b _ => row_pay F w b g) ?_
  simp only [sum_add_distrib]
  have h1 := sum_le_sum (s := univ) (fun w (_ : w ∈ (univ : Finset (Word A s))) =>
    full_pay F w g)
  rw [sum_const, card_univ, smul_eq_mul] at h1
  simpa only [Pattern, Fintype.card_fin, Nat.mul_succ] using
    Nat.add_lt_add_of_le_of_lt h1 (below F hf hr hk g gap spare)

end Pay
end
end ExactOpponent.Lift

namespace ExactOpponent
open Finset Lift
open scoped Classical
noncomputable section

def Prescribed (d m r t : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (K : Set (Y → Bool)) (E : Rows Y),
    vc K d ∧ (∀ S ∈ E, (∃ h ∈ K, fits h S) ∧ S.card = m) ∧ core E r ∧
    ∀ S ∈ E, (∀ T ∈ S.powersetCard r, t ≤ (rivals E S T).card) ∧
      ∃ T ∈ S.powersetCard r, (rivals E S T).card = t

variable {X A : Type} [Fintype X] [Fintype A] {H : Set (X → Bool)}
  {d m k r t : ℕ}

theorem transport [AddCommGroup A] (F : A → Sample X) (hv : vc H d) (hd : 0 < d)
    (hf : ∀ a, (∃ h ∈ H, fits h (F a)) ∧ (F a).card = m)
    (gap : score F k < Fintype.card A) (hr : 0 < r) (ht : 0 < t)
    (hk : r ≤ k) (hm : k ≤ m)
    (cost : (t+1) * (m + (r-1+2*t)).choose r ≤ m.choose k) :
    Prescribed d (m + (r-1+2*t)) r t := by
  obtain _ | s := r
  · omega
  obtain ⟨h₀, h0, _⟩ := (hf 0).1
  let f := fun u : Word A s × Pattern t => row F u.1 u.2
  have valid : ∀ S ∈ univ.image f,
      (∃ h ∈ policy H h₀ A s t, fits h S) ∧ S.card = m + (s+2*t) := by
    intro S hS
    obtain ⟨u, _, rfl⟩ := mem_image.mp hS
    exact valid_row F hf h₀ u.1 u.2
  have bad := Pay.deficit (s := s) F (fun a => (hf a).2) hk hm ht gap cost
  have ok : ∀ S ∈ univ.image f, ∃ h, fits h S := by
    intro S hS
    obtain ⟨h, _, hfit⟩ := (valid S hS).1
    exact ⟨h, hfit⟩
  obtain ⟨E, hE, he⟩ := minimal (univ.image f) ok bad
  exact ⟨_, _, _, E, policy_vc hv hd h0 A s t, fun S hs => valid S (hE hs), he,
    force_rivals ht F E hE he⟩

theorem reindex {B : Type} [Fintype B] (e : B ≃ A) (F : A → Sample X) (k : ℕ) :
    score (F ∘ e) k = score F k := by
  unfold score
  refine sup_congr rfl fun g _ => ?_
  exact Equiv.sum_comp e (fun a => pay g (F a) k)

/-- Realizable occurrence deficits transfer to minimal sets with the same
VC bound and a prescribed least number of opponents at every row. -/
theorem spectrum (F : A → Sample X) (hv : vc H d) (hd : 0 < d)
    (hf : ∀ a, (∃ h ∈ H, fits h (F a)) ∧ (F a).card = m)
    (gap : score F k < Fintype.card A) (hr : 0 < r) (ht : 0 < t)
    (hk : r ≤ k) (hm : k ≤ m)
    (cost : (t+1) * (m + (r-1+2*t)).choose r ≤ m.choose k) :
    Prescribed d (m + (r-1+2*t)) r t := by
  let e := (Fintype.equivFin A).symm
  let : NeZero (Fintype.card A) := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) gap)⟩
  apply transport (F ∘ e) hv hd (fun i => hf (e i)) _ hr ht hk hm cost
  simpa only [reindex, Fintype.card_fin]

end
end ExactOpponent

/-- The value of the finite table optimization, independently of the
decision procedure used for pointwise agreement. -/
theorem ExactOpponent.table_score {X A : Type} [Fintype X] [Fintype A]
    (F : A → ExactOpponent.Sample X) (k : ℕ) :
    ExactOpponent.score F k = (by
      classical
      let Row (Y : Type) := Finset (Y × Bool)
      let fits {Y : Type} (h : Y → Bool) (S : Row Y) := ∀ x b, (x,b) ∈ S → h x = b
      exact Finset.univ.sup fun g : Row X → X → Bool =>
        ∑ a, ∑ T ∈ (F a).powersetCard k, if fits (g T) (F a) then 1 else (0 : ℕ)) := by
  unfold ExactOpponent.score ExactOpponent.pay ExactOpponent.fits
  congr 1
  funext g
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun T _ => ?_
  split_ifs <;> rfl

/-- Optimizing separately in each link agrees with the whole-table formulation. -/
theorem ExactOpponent.set_score {X : Type} [Fintype X] (E : ExactOpponent.Rows X)
    (r : ℕ) : ExactOpponent.total E r = ExactOpponent.score (fun a : E => a.val) r := by
  classical
  have h := ExactOpponent.total_image (fun a : E => a.val) Subtype.val_injective r
  simpa using h

theorem Conjectures.SampleCompression.PrescribedOpponentMinimum : (by
  classical
  let Row (X : Type) := Finset (X × Bool)
  let fits {X : Type} (h : X → Bool) (S : Row X) := ∀ x b, (x,b) ∈ S → h x = b
  let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let V {X A : Type} [Fintype X] [Fintype A] (F : A → Row X) (k : ℕ) :=
    Finset.univ.sup fun g : Row X → X → Bool =>
      ∑ a, ∑ T ∈ (F a).powersetCard k, if fits (g T) (F a) then 1 else (0 : ℕ)
  let W {X : Type} [Fintype X] (E : Finset (Row X)) (k : ℕ) :=
    V (fun a : E => a.val) k
  let count {X : Type} (E : Finset (Row X)) (S T : Row X) :=
    (E.filter fun R => T ⊆ R ∧ ∃ x a b, (x,a) ∈ S ∧ (x,b) ∈ R ∧ a ≠ b).card
  exact ∀ (X A : Type) [Fintype X] [Fintype A] (H : Set (X → Bool)) (F : A → Row X)
    (d r t k m : ℕ), 0 < d → 0 < r → 0 < t → r ≤ k → k ≤ m →
    (t+1) * (m + (r-1+2*t)).choose r ≤ m.choose k →
    vc H d → (∀ a, (∃ h ∈ H, fits h (F a)) ∧ (F a).card = m) →
    V F k < Fintype.card A →
    ∃ (Y : Type) (_ : Fintype Y) (K : Set (Y → Bool)) (E : Finset (Row Y)),
      vc K d ∧ (∀ S ∈ E, (∃ h ∈ K, fits h S) ∧ S.card = m + (r-1+2*t)) ∧
      W E r < E.card ∧ (∀ D ⊂ E, D.card ≤ W D r) ∧
      ∀ S ∈ E, (∀ T ∈ S.powersetCard r, t ≤ count E S T) ∧
        ∃ T ∈ S.powersetCard r, count E S T = t) := by
  intro Row fits vc V W count X A _ _ H F d r t k m hd hr ht hk hm cost hv hf gap
  obtain ⟨Y, fy, K, E, hK, valid, hE, hcount⟩ :=
    ExactOpponent.spectrum (H := H) (d := d) (m := m) (k := k) (r := r) (t := t) F hv hd hf ((ExactOpponent.table_score F k).trans_lt gap) hr ht hk hm cost
  have hset (D : Finset (Row Y)) : ExactOpponent.total D r = W D r :=
    (ExactOpponent.set_score D r).trans (ExactOpponent.table_score _ _)
  refine ⟨Y, fy, K, E, hK, valid, (hset E).symm.trans_lt hE.2.1, ?_, hcount⟩
  exact fun D hD => (hE.2.2 D hD).trans_eq (hset D)
