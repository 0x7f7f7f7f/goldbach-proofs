import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Prod.Lex.Basic
import Conjectures.Goldbach.LinkedPoolEndpointQuotas.PartA

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule Cell

variable {α ι : Type*} [DecidableEq ι]
variable {X : Finset α} {K S : Finset ι} {col : α → ι} {a : ι → ℕ}

def countAt (col : α → ι) (X : Finset α) (i : ι) : ℕ :=
  (X.filter fun x => col x = i).card

theorem count_mono {Y : Finset α} (h : X ⊆ Y) (i : ι) :
    countAt col X i ≤ countAt col Y i := card_le_card (filter_subset_filter _ h)

theorem count_sum (h : ∀ x ∈ X, col x ∈ S) :
    ∑ i ∈ S, countAt col X i = X.card := by
  rw [show (∑ i ∈ S, countAt col X i) = (X.filter fun x => col x ∈ S).card from
    sum_card_fiberwise_eq_card_filter _ _ col,filter_eq_self.mpr h]

theorem pigeon (hs : S ⊆ K) (h : ∀ x ∈ X, col x ∈ S)
    (big : (∑ i ∈ K, a i) < X.card + S.card) : ∃ i ∈ S, a i ≤ countAt col X i := by
  by_contra! small
  have h₁ := sum_le_sum (s := S) (fun i hi => Nat.succ_le_of_lt (small i hi))
  have h₂ : (∑ i ∈ S, a i) ≤ ∑ i ∈ K, a i :=
    sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
  change (∑ i ∈ S, (countAt col X i + 1)) ≤ ∑ i ∈ S, a i at h₁
  rw [sum_add_distrib,count_sum h,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h₁
  omega

theorem trim (h : ∀ i ∈ K, a i ≤ countAt col X i) :
    ∃ Z ⊆ X, (∀ x ∈ Z, col x ∈ K) ∧ ∀ i ∈ K, countAt col Z i = a i := by
  classical
  have sel₀ : ∀ i ∈ K, ∃ Y ⊆ X.filter (fun x => col x = i), Y.card = a i := by
    intro i hi
    obtain ⟨Y,_,hy,e⟩ := exists_subsuperset_card_eq
      (empty_subset (X.filter (fun x => col x = i))) (by simp : (∅ : Finset α).card ≤ a i) (h i hi)
    exact ⟨Y,hy,e⟩
  let Y := fun i => if hi : i ∈ K then
      (sel₀ i hi).choose else ∅
  have hy : ∀ i ∈ K, Y i ⊆ X.filter (fun x => col x = i) ∧ (Y i).card = a i := by
    intro i hi
    unfold Y
    rw [dite_eq_left hi]
    exact (sel₀ i hi).choose_spec
  let Z := K.biUnion Y
  have sel : ∀ x ∈ Z, x ∈ X ∧ col x ∈ K ∧ x ∈ Y (col x) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hu,e⟩ := mem_filter.mp ((hy i hi).1 hx)
    rw [e]
    exact ⟨hu,hi,hx⟩
  refine ⟨Z,fun _ hx => (sel _ hx).1,fun _ hx => (sel _ hx).2.1,?_⟩
  intro i hi
  have eq : Z.filter (fun x => col x = i) = Y i := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨hx,rfl⟩
      exact (sel x hx).2.2
    · intro hx
      exact ⟨mem_biUnion.mpr ⟨i,hi,hx⟩,(mem_filter.mp ((hy i hi).1 hx)).2⟩
  rw [countAt,eq,(hy _ hi).2]

variable [LinearOrder α] {R : Rule α} {U : Finset ι → Finset α}

def reaches (R : Rule α) (col : α → ι) (a : ι → ℕ) (C : Finset α) (i : ι) :=
  a i ≤ countAt col (R.live C) i

theorem core {c : Cell α}
    (hc : InDim (U S) (Enough R (∑ i ∈ K, a i)) (S.card-1) c)
    (hs : S ⊆ K) (hne : S.Nonempty) (hcol : ∀ x ∈ U S, col x ∈ S) :
    Uniform (reaches R col a) S c := by
  let J := R.live c.top ∩ c.a
  have small : R.live c.top \ c.a ⊆ c.d :=
    fun _ hx => (mem_union.mp (R.live_sub _ (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have h₁ := card_le_card small
  have h₂ := card_sdiff_add_card_inter (R.live c.top) c.a
  have h₃ : (∑ i ∈ K, a i) ≤ (R.live c.top).card := hc.1.2.2 c.top c.has_top
  have color : ∀ x ∈ J, col x ∈ S := fun x hx => hcol x (hc.1.base (mem_inter.mp hx).2)
  have h₄ := card_pos.mpr hne
  have h₅ := hc.2
  obtain ⟨i,hi,hit⟩ := pigeon (a := a) hs color (by unfold J; omega)
  refine ⟨i,hi,?_⟩
  intro A ha
  apply hit.trans
  apply count_mono
  exact fun _ h => stays ha.2 (mem_inter.mp h).1 (ha.1 (mem_inter.mp h).2)

theorem layered_quota (layers : Layers R K U (∑ i ∈ K, a i)) (hne : K.Nonempty)
    (pos : ∀ i ∈ K, 0 < a i) (hcol : ∀ S ⊆ K, ∀ x ∈ U S, col x ∈ S) :
    ∃ X ⊆ U K, R.Pack X ∧ (∀ x ∈ X, col x ∈ K) ∧ ∀ i ∈ K, countAt col X i = a i := by
  have tgt : Targets K U (Enough R (∑ i ∈ K, a i)) (reaches R col a) := by
    refine ⟨fun S hs h c hc => core hc hs h (hcol S hs),?_⟩
    intro S hs A ha _ i hi hw
    obtain ⟨x,hx⟩ := card_pos.mp ((pos i hi).trans_le hw)
    obtain ⟨hm,hc⟩ := mem_filter.mp hx
    exact hc ▸ hcol S hs x (ha (R.live_sub _ hm))
  obtain ⟨A,ha,_,hw⟩ := layers.deck.realize tgt hne
  obtain ⟨Z,hz,sc,hc⟩ := trim (col := col) (a := a) (K := K) (X := R.live A) hw
  exact ⟨Z,hz.trans ((R.live_sub A).trans ha),(R.live_pack _).sub hz,sc,hc⟩

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule

variable {α β ι : Type*} {R : Rule α}

def Rule.pull (R : Rule α) (f : β → α) : Rule β where
  hit x y := R.hit (f x) (f y)
  same x := R.same (f x)
  rev e := R.rev e
  claw a b c := R.claw a b c

theorem Rule.Pack.pull_inj {f : β → α} {X : Finset β} (h : (R.pull f).Pack X) :
    Set.InjOn f ↑X := by
  intro x hx y hy he
  apply h hx hy
  change R.hit (f x) (f y)
  rw [he]
  exact R.same _

theorem Rule.Pack.project [DecidableEq α] {f : β → α} {X : Finset β}
    (h : (R.pull f).Pack X) : R.Pack (X.image f) := by
  intro a ha b hb e
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact congrArg f (h hx hy e)

theorem Rule.Pack.project_count [DecidableEq α] [DecidableEq ι] {f : β → α} {X : Finset β}
    (h : (R.pull f).Pack X) (col : α → ι) (i : ι) :
    countAt col (X.image f) i = countAt (col ∘ f) X i := by
  rw [countAt,filter_image]
  exact card_image_of_injOn (h.pull_inj.mono (show
    ↑(X.filter fun x => col (f x) = i) ⊆ (↑X : Set β) from fun _ hx => (mem_filter.mp hx).1))

structure Copy (ι α : Type*) where
  tag : Finset ι
  val : α

theorem copy_order (ι α : Type*) :
    ∃ _o : LinearOrder (Copy ι α), ∀ b c : Copy ι α, b.tag.card < c.tag.card → b < c := by
  let base : LinearOrder (Copy ι α) := IsWellOrder.linearOrder WellOrderingRel
  let f := fun z : Copy ι α => toLex (z.tag.card,z)
  have hi : Function.Injective f := by
    intro b c e
    exact congrArg Prod.snd (toLex.injective e)
  refine ⟨LinearOrder.lift' f hi,?_⟩
  intro b c h
  exact (show f b < f c from Prod.Lex.lt_iff.mpr (.inl h))

namespace Copy

variable {K : Finset ι} {E : Finset α} {a : ι → ℕ} {col : α → ι}
variable [DecidableEq ι] [DecidableEq α] [LinearOrder (Copy ι α)]

def layer (F : Finset ι → Finset α) (S : Finset ι) : Finset (Copy ι α) :=
  (F S).image (Copy.mk S)

def pile (F : Finset ι → Finset α) (S : Finset ι) : Finset (Copy ι α) :=
  S.powerset.biUnion (layer F)

variable {F : Finset ι → Finset α} {S V : Finset ι} {b : Copy ι α}

omit [DecidableEq α] [DecidableEq ι] in
theorem in_layer : b ∈ layer F S ↔ b.tag = S ∧ b.val ∈ F S := by
  cases b
  simp [layer,eq_comm,and_comm]

omit [DecidableEq α] [DecidableEq ι] in
theorem in_pile : b ∈ pile F S ↔ b.tag ⊆ S ∧ b.val ∈ F b.tag := by
  constructor
  · intro h
    obtain ⟨V,hv,hb⟩ := mem_biUnion.mp h
    obtain ⟨e,hm⟩ := in_layer.mp hb
    subst V
    exact ⟨mem_powerset.mp hv,hm⟩
  · intro h
    exact mem_biUnion.mpr ⟨b.tag,mem_powerset.mpr h.1,in_layer.mpr ⟨rfl,h.2⟩⟩

omit [DecidableEq α] [DecidableEq ι] in
theorem peak (ho : ∀ b c : Copy ι α, b.tag.card < c.tag.card → b < c) (h : R.Pack (F S)) :
    Peak (R.pull val) (pile F S) (layer F S) := by
  have hp : (R.pull val).Pack (layer F S) := by
    intro b hb c hc e
    obtain ⟨eb,hb⟩ := in_layer.mp hb
    obtain ⟨ec,hc⟩ := in_layer.mp hc
    have he := h hb hc e
    cases b
    cases c
    simp_all only
  refine ⟨?_,hp,?_⟩
  · intro x hx
    obtain ⟨e,hm⟩ := in_layer.mp hx
    exact in_pile.mpr ⟨e.le,by rw [e]; exact hm⟩
  · intro y hy x hx e
    obtain ⟨hs,hm⟩ := in_pile.mp hx
    by_cases eq : x.tag = S
    · exact (hp hy (in_layer.mpr ⟨eq,eq ▸ hm⟩) e).symm.le
    · apply le_of_lt
      apply ho
      rw [(in_layer.mp hy).1]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,eq⟩)

omit [DecidableEq α] in
theorem from_pile (ho : ∀ b c : Copy ι α, b.tag.card < c.tag.card → b < c)
    (hne : K.Nonempty) (pos : ∀ i ∈ K, 0 < a i)
    (color : ∀ S ⊆ K, ∀ x ∈ F S, x ∈ E ∧ col x ∈ S)
    (large : ∀ S ⊆ K, S.Nonempty → R.Pack (F S) ∧ (∑ i ∈ K, a i) + S.card ≤ (F S).card+1) :
    ∃ Z ⊆ E, R.Pack Z ∧ (∀ x ∈ Z, col x ∈ K) ∧ ∀ i ∈ K, countAt col Z i = a i := by
  have lay : Layers (R.pull val) K (pile F) (∑ i ∈ K, a i) := by
    refine ⟨?_,?_⟩
    · intro S _ V hv x hx
      obtain ⟨ht,hm⟩ := in_pile.mp hx
      exact in_pile.mpr ⟨ht.trans hv,hm⟩
    · intro S hs he
      obtain ⟨hp,hc⟩ := large S hs he
      refine ⟨layer F S,peak ho hp,?_⟩
      have hi : Function.Injective (Copy.mk S : α → Copy ι α) :=
        fun _ _ e => congrArg val e
      rwa [layer,card_image_of_injective _ hi]
  have hh : ∀ S ⊆ K, ∀ x ∈ pile F S, x.val ∈ E ∧ col x.val ∈ S := by
    intro S hs x hx
    obtain ⟨ht,hm⟩ := in_pile.mp hx
    have h := color x.tag (ht.trans hs) x.val hm
    exact ⟨h.1,ht h.2⟩
  obtain ⟨X,hx,hp,hc,hq⟩ := layered_quota (col := col ∘ val) lay hne pos
    (fun S hs x h => (hh S hs x h).2)
  refine ⟨X.image val,?_,hp.project,?_,?_⟩
  · intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (hh K Subset.rfl z (hx hz)).1
  · intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hc z hz
  · intro i hi
    rw [hp.project_count,hq i hi]

end Copy

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

open Rule

variable {α ι : Type*} {E : Finset α} {K : Finset ι} {R : Rule α}
variable {a : ι → ℕ} {col : α → ι}

section

variable [DecidableEq ι]

def Assigned (R : Rule α) (E : Finset α) (K : Finset ι) (col : α → ι) (a : ι → ℕ) :=
  ∃ X ⊆ E, R.Pack X ∧ (∀ x ∈ X, col x ∈ K) ∧ ∀ i ∈ K, countAt col X i = a i

theorem quota (pos : ∀ i ∈ K, 0 < a i)
    (avail : ∀ S ⊆ K, S.Nonempty → ∃ Y ⊆ E, R.Pack Y ∧ (∀ x ∈ Y, col x ∈ S) ∧
        (∑ i ∈ K, a i) + S.card ≤ Y.card+1) :
    Assigned R E K col a := by
  rcases K.eq_empty_or_nonempty with e|hne
  · subst K
    exact ⟨∅,empty_subset _,fun _ h => (notMem_empty _ h).elim,by simp,by simp⟩
  let ok := fun S : Finset ι => S ⊆ K ∧ S.Nonempty
  let F := fun S => if h : ok S then (avail S h.1 h.2).choose else ∅
  obtain ⟨ord,ho⟩ := copy_order ι α
  apply Copy.from_pile (F := F) ho hne pos
  · intro S _ x hx
    by_cases h : ok S
    · unfold F at hx
      rw [dite_eq_left h] at hx
      have s := (avail S h.1 h.2).choose_spec
      exact ⟨s.1 hx,s.2.2.1 x hx⟩
    · unfold F at hx
      rw [dite_eq_right h] at hx
      exact (notMem_empty _ hx).elim
  · intro S hs h
    have hp : ok S := ⟨hs,h⟩
    unfold F
    rw [dite_eq_left hp]
    have s := (avail S hs h).choose_spec
    exact ⟨s.2.1,s.2.2.2⟩

theorem from_tables (pos : ∀ i ∈ K, 0 < a i) (T : ι → Finset α)
    (tables : ∀ i ∈ K, T i ⊆ E ∧ R.Pack (T i) ∧ ∀ x ∈ T i, col x = i)
    (large : ∀ S ⊆ K, S.Nonempty → ∃ j ∈ S,
      (∑ i ∈ K, a i) + S.card ≤ (T j).card+1) : Assigned R E K col a := by
  apply quota pos
  intro S hs h
  obtain ⟨j,hj,size⟩ := large S hs h
  obtain ⟨he,hp,hc⟩ := tables j (hs hj)
  exact ⟨T j,he,hp,fun x hx => (hc x hx).symm ▸ hj,size⟩

theorem equal_quota (pos : ∀ i ∈ K, 0 < a i) (T : ι → Finset α)
    (tables : ∀ i ∈ K, T i ⊆ E ∧ R.Pack (T i) ∧ ∀ x ∈ T i, col x = i)
    (size : ∀ j ∈ K, (∑ i ∈ K, a i) + K.card ≤ (T j).card+1) :
    Assigned R E K col a := by
  apply from_tables pos T tables
  intro S hs h
  obtain ⟨j,hj⟩ := h
  exact ⟨j,hj,(Nat.add_le_add_left (card_le_card hs) _).trans (size j (hs hj))⟩

end

section

variable [LinearOrder ι]

theorem ordered_quota (pos : ∀ i ∈ K, 0 < a i) (T : ι → Finset α)
    (tables : ∀ i ∈ K, T i ⊆ E ∧ R.Pack (T i) ∧ ∀ x ∈ T i, col x = i)
    (size : ∀ j ∈ K,
      (∑ i ∈ K, a i) + (K.filter fun i => i ≤ j).card ≤ (T j).card+1) :
    Assigned R E K col a := by
  apply from_tables pos T tables
  intro S hs h
  have sub : S ⊆ K.filter fun i => i ≤ S.max' h :=
    fun i hi => mem_filter.mpr ⟨hs hi,le_max' S i hi⟩
  have hj := max'_mem S h
  exact ⟨S.max' h,hj,(Nat.add_le_add_left (card_le_card sub) _).trans (size _ (hs hj))⟩

end

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace ManyTables

noncomputable section

variable {α β ι : Type*} {E : Finset α} {K : Finset ι}
variable {a : ι → ℕ} {col : α → ι}

def resources (ends : α → Finset β) (pos : ∀ x, (ends x).Nonempty)
    (size : ∀ x, (ends x).card ≤ 2) : Rule α where
  hit x y := ∃ b ∈ ends x, b ∈ ends y
  same x := by
    obtain ⟨b,hb⟩ := pos x
    exact ⟨b,hb,hb⟩
  rev := by
    rintro _ _ ⟨b,hb,hy⟩
    exact ⟨b,hy,hb⟩
  claw := by
    rintro v x y z ⟨i,hi,hx⟩ ⟨j,hj,hy⟩ ⟨k,hk,hz⟩
    by_cases e : i = j
    · subst j
      exact .inl ⟨i,hx,hy⟩
    by_cases g : i = k
    · subst k
      exact .inr (.inl ⟨i,hx,hz⟩)
    by_cases f : j = k
    · subst k
      exact .inr (.inr ⟨j,hy,hz⟩)
    exact ((size v).not_gt (two_lt_card.mpr ⟨i,hi,j,hj,k,hk,e,g,f⟩)).elim

def Free (ends : α → Finset β) (X : Finset α) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ b ∈ ends x, b ∈ ends y → x = y

variable [LinearOrder ι]

theorem pairs (ends : α → Finset β)
    (used : ∀ x, (ends x).Nonempty) (size : ∀ x, (ends x).card ≤ 2)
    (pos : ∀ i ∈ K, 0 < a i) (T : ι → Finset α)
    (tables : ∀ i ∈ K, T i ⊆ E ∧ Free ends (T i) ∧ ∀ x ∈ T i, col x = i)
    (long : ∀ j ∈ K, (∑ i ∈ K, a i) + (K.filter fun i => i ≤ j).card ≤ (T j).card+1) :
    ∃ X ⊆ E, Free ends X ∧ (∀ x ∈ X, col x ∈ K) ∧ ∀ i ∈ K, countAt col X i = a i := by
  let R := resources ends used size
  have input : ∀ i ∈ K, T i ⊆ E ∧ R.Pack (T i) ∧ ∀ x ∈ T i, col x = i := by
    intro i hi
    obtain ⟨he,hp,hc⟩ := tables _ hi
    refine ⟨he,?_,hc⟩
    rintro x hx y hy ⟨b,hb,hyb⟩
    exact hp x hx y hy b hb hyb
  obtain ⟨X,hx,hp,hc,hq⟩ := ordered_quota pos T input long
  exact ⟨X,hx,fun _ h _ h' b h₁ h₂ => hp h h' ⟨b,h₁,h₂⟩,hc,hq⟩

theorem reserve (ends : α → Finset β)
    (used : ∀ x, (ends x).Nonempty) (size : ∀ x, (ends x).card ≤ 2)
    (pos : ∀ i ∈ K, 0 < a i) (T : ι → Finset α)
    (tables : ∀ i ∈ K, T i ⊆ E ∧ Free ends (T i) ∧ ∀ x ∈ T i, col x = i)
    (B : Finset β)
    (long : ∀ j ∈ K,
      (∑ i ∈ K, a i) + (K.filter fun i => i ≤ j).card + B.card ≤ (T j).card+1) :
    ∃ X ⊆ E, Free ends X ∧ (∀ x ∈ X, Disjoint (ends x) B) ∧
      (∀ x ∈ X, col x ∈ K) ∧ ∀ i ∈ K, countAt col X i = a i := by
  classical
  let E' := E.filter fun x => Disjoint (ends x) B
  let T' := fun j => (T j).filter fun x => Disjoint (ends x) B
  have sub : ∀ i ∈ K, T' i ⊆ E' ∧ Free ends (T' i) ∧ ∀ x ∈ T' i, col x = i := by
    intro i hi
    obtain ⟨he,hp,hc⟩ := tables _ hi
    exact ⟨filter_subset_filter _ he,
      fun x hx y hy => hp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1,
      fun x hx => hc x (mem_filter.mp hx).1⟩
  have sz : ∀ j ∈ K,
      (∑ i ∈ K, a i) + (K.filter fun i => i ≤ j).card ≤ (T' j).card+1 := by
    intro j hj
    let D := T j \ T' j
    have lost : ∀ x ∈ D, ∃ b ∈ ends x, b ∈ B := by
      intro x hx
      obtain ⟨ht,hf⟩ := mem_sdiff.mp hx
      exact not_disjoint_iff.mp (fun e => hf (mem_filter.mpr ⟨ht,e⟩))
    have hd : D.card ≤ B.card := by
      by_cases he : B.Nonempty
      · let f := fun x => if h : x ∈ D then (lost x h).choose else he.choose
        have map : ∀ x ∈ D, f x ∈ ends x ∧ f x ∈ B := by
          intro x hx
          unfold f
          rw [dite_eq_left hx]
          exact (lost x hx).choose_spec
        apply card_le_card_of_injOn f (fun x hx => (map x hx).2)
        intro x hx y hy heq
        exact (tables j hj).2.1 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 (f x)
          (map x hx).1 (heq.symm ▸ (map y hy).1)
      · have ed : D = ∅ := eq_empty_of_forall_notMem fun x hx =>
          he ⟨_,(lost x hx).choose_spec.2⟩
        simp [ed]
    have e : D.card + (T' j).card = (T j).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have h := long j hj
    omega
  obtain ⟨X,hx,hp,hc,hq⟩ := pairs ends used size pos T' sub sz
  exact ⟨X,hx.trans (filter_subset _ _),hp,fun _ h => (mem_filter.mp (hx h)).2,hc,hq⟩

end

end ManyTables
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}
open ManyTables
variable {α : Type*} {E : κ → Finset α} {R : Rule α} {col : α → ι}

variable {v : ι → ℕ} {d : ℕ}

def paying (p : ι → ℕ) (S : Finset ι) := S.filter fun i => p i ≠ 0

theorem Budget.part (h : Budget p K v d) (s : S ⊆ K) (sv : ∀ i ∈ S, v i ≠ 0) :
    (∑ i ∈ K, v i) + ((paying p S).card - 1) ≤ d := by
  obtain ⟨H,hc,hb⟩ := h
  let extra := fun i => if v i = 0 ∨ i ∈ H then 0 else p i
  change (∑ i ∈ K, (v i + extra i)) ≤ d at hb
  rw [sum_add_distrib] at hb
  have sub : paying p S \ H ⊆ K := sdiff_subset.trans ((filter_subset _ _).trans s)
  have q : (paying p S \ H).card ≤ ∑ i ∈ K, extra i := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset sub)
    intro i hi
    obtain ⟨a,w⟩ := mem_sdiff.mp hi
    obtain ⟨u,t⟩ := mem_filter.mp a
    have ne : ¬(v i = 0 ∨ i ∈ H) := not_or.mpr ⟨sv i u,w⟩
    rw [show extra i = p i from ite_eq_right ne]
    exact Nat.pos_of_ne_zero t
  have l := card_le_card_sdiff_add_card (s := paying p S) (t := H)
  omega

def Enough (G : ι → κ → Prop) (P : Finset κ) (c : κ → ℕ) (p : ι → ℕ)
    (K : Finset ι) (R : Rule α) (E : κ → Finset α) (col : α → ι) :=
  ∀ j ∈ P, ∀ S ⊆ K, S.Nonempty → (∀ i ∈ S, G i j) → ∃ Y ⊆ E j,
    R.Pack Y ∧ (∀ x ∈ Y, col x ∈ S) ∧
    c j + S.card ≤ Y.card + 1 + ((paying p S).card - 1)

theorem Enough.allocate (e : Enough G P c p K R E col) (hj : j ∈ P)
    (h : Budget p K v (c j)) (s : ∀ i ∈ K, v i ≠ 0 → G i j) :
    ∃ X ⊆ E j, R.Pack X ∧ ∀ i ∈ K, v i ≤ countAt col X i := by
  let A := K.filter fun i => v i ≠ 0
  have u : A ⊆ K := filter_subset _ _
  have pz : ∀ i ∈ A, 0 < v i := fun i hi => Nat.pos_of_ne_zero (mem_filter.mp hi).2
  have sol : Assigned R (E j) A col v := by
    apply quota pz
    intro S hs he
    have pos : ∀ i ∈ S, v i ≠ 0 := fun i w => (mem_filter.mp (hs w)).2
    obtain ⟨Y,y,pack,q,w⟩ := e j hj S (hs.trans u) he (fun i a => s i (u (hs a)) (pos i a))
    refine ⟨Y,y,pack,q,?_⟩
    have z := h.part (hs.trans u) pos
    have k := sum_le_sum_of_subset (f := v) u
    omega
  obtain ⟨X,x,pack,_,r⟩ := sol
  refine ⟨X,x,pack,?_⟩
  intro i hi
  by_cases t : v i = 0
  · exact t ▸ Nat.zero_le _
  · exact le_of_eq (r i (mem_filter.mpr ⟨hi,t⟩)).symm

omit [DecidableEq ι] in

theorem Enough.of_tables (T : ι → κ → Finset α)
    (tables : ∀ i ∈ K, ∀ j ∈ P, G i j →
      T i j ⊆ E j ∧ R.Pack (T i j) ∧ ∀ x ∈ T i j, col x = i)
    (width : ∀ j ∈ P, ∀ S ⊆ K, S.Nonempty → (∀ i ∈ S, G i j) →
      ∃ i ∈ S, c j + S.card ≤ (T i j).card + 1 + ((paying p S).card - 1)) :
    Enough G P c p K R E col := by
  intro j hj S hs hn g
  obtain ⟨i,hi,w⟩ := width j hj S hs hn g
  obtain ⟨h,v,t⟩ := tables i (hs hi) j hj (g i hi)
  exact ⟨T i j,h,v,fun x hx => (t x hx).symm ▸ hi,w⟩

omit [DecidableEq ι] in
theorem Enough.uniform (T : ι → κ → Finset α)
    (tables : ∀ i ∈ K, ∀ j ∈ P, G i j →
      T i j ⊆ E j ∧ R.Pack (T i j) ∧ ∀ x ∈ T i j, col x = i)
    (width : ∀ i ∈ K, ∀ j ∈ P, G i j → c j ≤ (T i j).card) :
    Enough G P c (fun _ => 1) K R E col := by
  apply of_tables T tables
  intro j hj S hs hn g
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,hi,?_⟩
  have w := width i (hs hi) j hj (g i hi)
  have e : paying (fun _ => 1) S = S := by ext; simp [paying]
  rw [e]
  omega

end

end SharedPools
end

section
open Finset
open scoped Classical

namespace SharedPools

noncomputable section

variable {ι κ : Type*} [DecidableEq ι]
variable {K L S T U V : Finset ι} {P Q H : Finset κ}
variable {G : ι → κ → Prop} {a b p : ι → ℕ} {c : κ → ℕ}
variable {i : ι} {j : κ}
open ManyTables
variable {α : Type*} {E : κ → Finset α} {R : Rule α} {col : α → ι}

def Apart (R : Rule α) (P : Finset κ) (E : κ → Finset α) :=
  ∀ j ∈ P, ∀ l ∈ P, j ≠ l → ∀ x ∈ E j, ∀ y ∈ E l, ¬R.hit x y

theorem combine (h : Apart R P E)
    (v : κ → ι → ℕ)
    (u : ∀ j ∈ P, ∃ X ⊆ E j, R.Pack X ∧ ∀ i ∈ K, v j i ≤ countAt col X i)
    (rows : ∀ i ∈ K, a i ≤ ∑ j ∈ P, v j i) {D : Finset α} (sub : ∀ j ∈ P, E j ⊆ D) :
    Assigned R D K col a := by
  classical
  let X := fun j => if m : j ∈ P then (u j m).choose else ∅
  have good : ∀ j ∈ P, X j ⊆ E j ∧ R.Pack (X j) ∧ ∀ i ∈ K, v j i ≤ countAt col (X j) i := by
    intro j m
    unfold X
    rw [dite_eq_left m]
    exact (u j m).choose_spec
  let Z := P.biUnion X
  have dz : Z ⊆ D :=
    biUnion_subset_iff_forall_subset.mpr fun j hj => (good j hj).1.trans (sub j hj)
  have pz : R.Pack Z := by
    intro x hx y hy e
    obtain ⟨j,hj,u⟩ := mem_biUnion.mp hx
    obtain ⟨l,hl,w⟩ := mem_biUnion.mp hy
    by_cases t : j = l
    · subst l
      exact (good j hj).2.1 u w e
    · exact (h j hj l hl t x ((good j hj).1 u) y ((good l hl).1 w) e).elim
  have z : ∀ i ∈ K, a i ≤ countAt col Z i := by
    intro i hi
    have dis : (P : Set κ).PairwiseDisjoint (fun j => (X j).filter fun x => col x = i) := by
      intro j hj l hl e
      apply disjoint_left.mpr
      intro x hx hy
      exact h j hj l hl e x ((good j hj).1 (mem_filter.mp hx).1)
        x ((good l hl).1 (mem_filter.mp hy).1) (R.same x)
    unfold countAt Z
    rw [filter_biUnion,card_biUnion dis]
    exact (rows i hi).trans (sum_le_sum fun j hj => (good j hj).2.2 i hi)
  obtain ⟨Y,s,fc,t⟩ := ManyTables.trim z
  exact ⟨Y,s.trans dz,pz.sub s,fc,t⟩

theorem Solved.select (q : Solved G P a c p K) (e : Enough G P c p K R E col)
    (h : Apart R P E) {D : Finset α} (sub : ∀ j ∈ P, E j ⊆ D) :
    Assigned R D K col a := by
  obtain ⟨x,t,_⟩ := q
  apply combine h (fun j i => x i j) _ t.rows sub
  exact fun j hj => e.allocate hj (t.cols j hj) (fun i _ w => t.allowed i j w)

variable [DecidableEq κ]

theorem pooled (T : ι → κ → Finset α)
    (tables : ∀ i ∈ K, ∀ j ∈ P, G i j →
      T i j ⊆ E j ∧ R.Pack (T i j) ∧ ∀ x ∈ T i j, col x = i)
    (width : ∀ i ∈ K, ∀ j ∈ P, G i j → c j ≤ (T i j).card)
    (h : Apart R P E) {D : Finset α} (sub : ∀ j ∈ P, E j ⊆ D)
    (cuts : ∀ S ⊆ K, S.Nonempty → Linked G P S →
      (∑ i ∈ S, a i) + S.card ≤ (∑ j ∈ near G P S, c j) + 1) :
    Assigned R D K col a := by
  refine (common_supply (G := G) (P := P) (a := a) (c := c) (K := K) 1 ?_).select
    (Enough.uniform T tables width) h sub
  intro S hs he v
  have k := cuts S hs he v
  have hc := card_pos.mpr he
  omega

variable {β : Type*}

theorem pairs (ends : α → Finset β)
    (used : ∀ x, (ends x).Nonempty) (size : ∀ x, (ends x).card ≤ 2)
    (T : ι → κ → Finset α)
    (tables : ∀ i ∈ K, ∀ j ∈ P, G i j →
      T i j ⊆ E j ∧ Free ends (T i j) ∧ ∀ x ∈ T i j, col x = i)
    (width : ∀ i ∈ K, ∀ j ∈ P, G i j → c j ≤ (T i j).card)
    (sep : ∀ j ∈ P, ∀ l ∈ P, j ≠ l → ∀ x ∈ E j, ∀ y ∈ E l, Disjoint (ends x) (ends y))
    {D : Finset α} (sub : ∀ j ∈ P, E j ⊆ D)
    (cuts : ∀ S ⊆ K, S.Nonempty → Linked G P S →
      (∑ i ∈ S, a i) + S.card ≤ (∑ j ∈ near G P S, c j) + 1) :
    ∃ X ⊆ D, Free ends X ∧ (∀ x ∈ X, col x ∈ K) ∧ ∀ i ∈ K, countAt col X i = a i := by
  let R := resources ends used size
  have data : ∀ i ∈ K, ∀ j ∈ P, G i j →
      T i j ⊆ E j ∧ R.Pack (T i j) ∧ ∀ x ∈ T i j, col x = i := by
    intro i hi j hj g
    obtain ⟨u,v,w⟩ := tables i hi j hj g
    refine ⟨u,?_,w⟩
    rintro x hx y hy ⟨b,hb,hyb⟩
    exact v x hx y hy b hb hyb
  have h : Apart R P E := by
    rintro j hj l hl e x hx y hy ⟨b,hb,hyb⟩
    exact disjoint_left.mp (sep j hj l hl e x hx y hy) hb hyb
  obtain ⟨X,hx,hp,k,v⟩ := pooled T data width h sub cuts
  exact ⟨X,hx,fun _ t _ u b w z => hp t u ⟨b,w,z⟩,k,v⟩

end

end SharedPools
end

theorem Conjectures.Goldbach.LinkedPoolEndpointQuotas :
  (by
  classical
  exact ∀ (ι κ α β : Type) [DecidableEq ι] [DecidableEq κ] (K : Finset ι) (P : Finset κ)
    (G : ι → κ → Prop) (a : ι → ℕ) (c : κ → ℕ) (D : Finset α) (E : κ → Finset α)
    (col : α → ι) (ends : α → Finset β) (T : ι → κ → Finset α),
    let free := fun X : Finset α => ∀ x ∈ X, ∀ y ∈ X, ∀ b ∈ ends x, b ∈ ends y → x = y
    let near := fun S : Finset ι => P.filter fun j => ∃ i ∈ S, G i j
    let linked := fun S : Finset ι => ∀ X Y : Finset ι, X ∪ Y = S → Disjoint X Y →
      X.Nonempty → Y.Nonempty → ¬Disjoint (near X) (near Y)
    (∀ x, (ends x).Nonempty) → (∀ x, (ends x).card ≤ 2) →
    (∀ i ∈ K, ∀ j ∈ P, G i j → T i j ⊆ E j ∧ free (T i j) ∧ ∀ x ∈ T i j, col x = i) →
    (∀ i ∈ K, ∀ j ∈ P, G i j → c j ≤ (T i j).card) →
    (∀ j ∈ P, ∀ l ∈ P, j ≠ l → ∀ x ∈ E j, ∀ y ∈ E l, Disjoint (ends x) (ends y)) →
    (∀ j ∈ P, E j ⊆ D) →
    (∀ S ⊆ K, S.Nonempty → linked S →
      (∑ i ∈ S, a i) + S.card ≤ (∑ j ∈ near S, c j) + 1) →
    ∃ X ⊆ D, free X ∧ (∀ x ∈ X, col x ∈ K) ∧
      ∀ i ∈ K, (X.filter fun x => col x = i).card = a i) := by
  classical
  intro ι κ α β _ _ K P G a c D E col ends T free near linked used size tables width sep sub cuts
  exact SharedPools.pairs (K:=K) (P:=P) (G:=G) (a:=a) (c:=c) (col:=col) (E:=E)
    ends used size T tables width sep sub cuts
