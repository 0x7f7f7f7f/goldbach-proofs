import Mathlib

/-!
# Strict half-order domination with local demands

Vertices require zero, one or two neighbours inside the chosen set
when omitted. A positive requirement r needs degree at least 2r+1.
The sharp threshold for constant demand two was established on this
desk in L-paper-problems-strict-two-domination-threshold. Bujtás and
Jaskó, Discrete Applied Mathematics 242 (2018), 4–15, Corollary 1,
give a stronger numerical estimate at minimum degree six. Here the
demands may vary within a component, including demand one at degree
three. For vector domination see Cicalese, Milanič and Vaccaro,
arXiv:1012.1529.

This proof develops the earlier cut idea using a family of pairs.
The case of three opposite neighbours prevents a direct application
of the earlier four-neighbour rigidity argument.
The mixed statement gives a residual condition for the first quartile
conjecture of Written on the Wall II (389a). The two quartile problems
on Goldbach remain open beyond the cases implied by this estimate.

The maximum cut argument for the non-strict half bound is classical.
See Caro and Roditty (1990) and DeLaViña et al. (2011). We keep the
strictness problem separate and work with finite sets throughout.
-/

namespace QuotaDomination
open Finset
open scoped Classical

variable {V : Type*}

/-- Number of neighbours of v in a specified set. -/
noncomputable def near (G : SimpleGraph V) (S : Finset V) (v : V) :=
  (S.filter (G.Adj v)).card

def Covers (G : SimpleGraph V) (q : V → ℕ) (S : Finset V) :=
  ∀ v, v ∉ S → q v ≤ near G S v

variable {G : SimpleGraph V} {A B D X Y : Finset V} {v w : V}

theorem near_sub (G : SimpleGraph V) (h : A ⊆ B) (v : V) :
    near G A v ≤ near G B v :=
  card_le_card (filter_subset_filter _ h)

theorem near_le (G : SimpleGraph V) (A : Finset V) (v : V) :
    near G A v ≤ A.card := card_filter_le ..

theorem near_add (G : SimpleGraph V) (h : Disjoint A B) (v : V) :
    near G (A ∪ B) v = near G A v + near G B v := by
  unfold near
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))]

theorem near_diff (G : SimpleGraph V) (h : X ⊆ A) (v : V) :
    near G (A \ X) v + near G X v = near G A v := by
  rw [← near_add _ sdiff_disjoint, sdiff_union_of_subset h]

theorem near_insert (G : SimpleGraph V) (h : w ∉ A) (v : V) :
    near G (insert w A) v = near G A v + if G.Adj v w then 1 else 0 := by
  unfold near
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [h])]
  · simp

theorem near_erase (G : SimpleGraph V) (h : w ∈ A) (v : V) :
    near G A v = near G (A.erase w) v + if G.Adj v w then 1 else 0 := by
  rw [← near_insert G (notMem_erase w A), insert_erase h]

theorem near_pos : 0 < near G A v ↔ ∃ u ∈ A, G.Adj v u := by
  simp [near, card_pos, Finset.Nonempty]

theorem near_pair (G : SimpleGraph V) (h : v ≠ w) (x : V) :
    near G {v,w} x = (if G.Adj x w then 1 else 0) + (if G.Adj x v then 1 else 0) := by
  rw [near_insert G (by simpa using h : v ∉ ({w} : Finset V))]
  simp only [near, card_filter, sum_singleton]

noncomputable def crossing (G : SimpleGraph V) (A B : Finset V) :=
  ∑ x ∈ A, near G B x

theorem crossing_symm (G : SimpleGraph V) (A B : Finset V) :
    crossing G A B = crossing G B A := by
  simp only [crossing, near, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [G.adj_comm]

theorem crossing_insert (G : SimpleGraph V) (A : Finset V) (h : v ∉ B) :
    crossing G A (insert v B) = crossing G A B + near G A v := by
  rw [crossing_symm, crossing_symm G A B]
  unfold crossing
  rw [sum_insert h, add_comm]

variable [Fintype V]

theorem cut_optimal [DecidableRel G.Adj] (ha : A ∪ B = univ) (hd : Disjoint A B)
    (opt : ∀ S T : Finset V, S ∪ T = univ → Disjoint S T →
      crossing G S T ≤ crossing G A B) (hv : v ∈ A) :
    near G A v ≤ near G B v ∧ near G A v + near G B v = G.degree v := by
  have vn := disjoint_left.mp hd hv
  have next := opt (A.erase v) (insert v B)
    (by rw [← ha]; ext x; simp; grind)
    (by rw [disjoint_insert_right]; exact ⟨notMem_erase v A,hd.mono_left (erase_subset ..)⟩)
  have step : crossing G A B = crossing G (A.erase v) B + near G B v := by
    rw [crossing, crossing, add_comm, add_sum_erase _ _ hv]
  rw [crossing_insert G _ vn, step] at next
  have eq := near_erase G hv v
  simp at eq
  refine ⟨by omega, ?_⟩
  rw [← near_add G hd, ha]
  rw [← G.card_neighborFinset_eq_degree]
  unfold near
  congr 1
  ext x
  simp

variable {q : V → ℕ}

/-- The consequences of an optimal cut needed for the exchanges. -/
structure Good (G : SimpleGraph V) (q : V → ℕ) (A B : Finset V) : Prop where
  two : ∀ v, q v ≤ 2
  full : A ∪ B = univ
  dis : Disjoint A B
  left : ∀ x ∈ A, q x = 0 ∨ q x < near G B x ∧ 2 * q x < near G A x + near G B x
  right : ∀ x ∈ B, q x = 0 ∨ q x < near G A x ∧ 2 * q x < near G B x + near G A x

theorem Good.flip (g : Good G q A B) : Good G q B A :=
  ⟨g.two,(union_comm B A).trans g.full,g.dis.symm,g.right,g.left⟩

theorem Good.other (g : Good G q A B) (h : v ∉ A) : v ∈ B := by
  have e : v ∈ A ∪ B := g.full ▸ mem_univ _
  exact (mem_union.mp e).resolve_left h

theorem Good.covers (g : Good G q A B) : Covers G q A := by
  intro v hv
  have := g.right v (g.other hv)
  omega

theorem good_exists [DecidableRel G.Adj] (hd : ∀ v, q v ≤ 2 ∧ (0 < q v → 2 * q v < G.degree v)) :
    ∃ A B, Good G q A B := by
  let P : Finset V × Finset V → Prop := fun z => z.1 ∪ z.2 = univ ∧ Disjoint z.1 z.2
  let L := univ.filter P
  have hL : L.Nonempty :=
    ⟨(∅,univ),mem_filter.mpr ⟨mem_univ _,by simp [P]⟩⟩
  obtain ⟨⟨A,B⟩,hm,hmax⟩ := L.exists_max_image (fun z => crossing G z.1 z.2) hL
  obtain ⟨ha,hab⟩ := (mem_filter.mp hm).2
  change A ∪ B = univ at ha
  change Disjoint A B at hab
  have opt (S T) (hu : S ∪ T = (univ : Finset V)) (hs : Disjoint S T) :
      crossing G S T ≤ crossing G A B :=
    hmax (S,T) (mem_filter.mpr ⟨mem_univ _,hu,hs⟩)
  refine ⟨A,B,fun v => (hd v).1,ha,hab,?_,?_⟩
  · intro v hv
    have h := cut_optimal ha hab opt hv
    have := hd v
    omega
  · intro v hv
    have opt' (S T) (hu : S ∪ T = (univ : Finset V)) (hs : Disjoint S T) :
        crossing G S T ≤ crossing G B A := by
      rw [crossing_symm G S, crossing_symm G B]
      exact opt T S ((union_comm ..).trans hu) hs.symm
    have h := cut_optimal ((union_comm B A).trans ha) hab.symm opt' hv
    have := hd v
    omega

/-- In an extremal obstruction both sides have the same size. -/
structure Rigid (G : SimpleGraph V) (q : V → ℕ) (A B : Finset V) : Prop extends Good G q A B where
  size : A.card = B.card
  lower : ∀ D : Finset V, Covers G q D → A.card ≤ D.card

theorem rigid_of_no_save (g : Good G q A B)
    (h : ∀ D, Covers G q D → Fintype.card V ≤ 2 * D.card) :
    Rigid G q A B := by
  have e := card_union_of_disjoint g.dis
  rw [g.full, card_univ] at e
  have l := h A g.covers
  have r := h B g.flip.covers
  refine ⟨g,by omega,?_⟩
  intro D hD
  have := h D hD
  omega

theorem Rigid.flip (r : Rigid G q A B) : Rigid G q B A :=
  ⟨r.toGood.flip,r.size.symm,fun D h => r.size ▸ r.lower D h⟩

/-- A strictly profitable exchange contradicts rigidity. -/
theorem Rigid.block (r : Rigid G q A B) (hx : X ⊆ A) (hy : Y ⊆ B)
    (hs : Y.card < X.card)
    (inside : ∀ v ∈ X, q v ≤ near G (A \ X) v + near G Y v)
    (outside : ∀ v ∈ B, v ∉ Y → q v + near G X v ≤ near G A v + near G Y v) :
    False := by
  have hd := r.dis.mono (sdiff_subset (t := X)) hy
  have c : Covers G q (A \ X ∪ Y) := by
    intro v hv
    rw [near_add _ hd]
    by_cases va : v ∈ A
    · exact inside v (by by_contra h; exact hv (mem_union_left _ (mem_sdiff.mpr ⟨va,h⟩)))
    · have t := outside v (r.other va) (fun h => hv (mem_union_right _ h))
      have := near_diff G hx v
      omega
  have h := r.lower _ c
  rw [card_union_of_disjoint hd, card_sdiff_of_subset hx] at h
  have := card_le_card hx
  omega

theorem Rigid.exterior (r : Rigid G q A B) (hv : v ∈ B) :
    q v + 2 ≤ near G A v ∧ 0 < q v ∧ (near G A v = q v + 2 → q v ≤ near G B v + 1) := by
  have h := r.right v hv
  suffices near G B v < q v by omega
  by_contra! hc
  apply r.flip.block (X := {v}) (Y := ∅) (singleton_subset_iff.mpr hv) (empty_subset _) (by simp)
  · intro w hw
    have hw' := mem_singleton.mp hw
    subst w
    have z := near_diff G (singleton_subset_iff.mpr hv) v
    have : near G {v} v = 0 := by simp [near]
    omega
  · intro w hw _
    have := r.left w hw
    have := near_sub G (singleton_subset_iff.mpr hv) w
    have t := near_le G {v} w
    rw [card_singleton] at t
    omega

/-- Two tight vertices sharing an opposite neighbour must be mates. -/
theorem Rigid.mates (r : Rigid G q A B) (hv : v ∈ B) (hw : w ∈ B)
    (hn : v ≠ w) (dv : near G A v = q v + 2) (dw : near G A w = q w + 2)
    {a : V} (ha : a ∈ A) (av : G.Adj a v) (aw : G.Adj a w) : G.Adj v w := by
  by_contra bad
  have sub : ({v,w} : Finset V) ⊆ B := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hv
    · exact hw
  apply r.flip.block sub (singleton_subset_iff.mpr ha) (by simp [hn])
  · intro x hx
    have e := near_diff G sub x
    rw [near_pair _ hn] at e
    rcases mem_insert.mp hx with h|h
    · subst x
      have p := (r.exterior hv).2.2 dv
      have h : near G {a} v = 1 := by simp only [near,card_filter,sum_singleton,ite_eq_left av.symm]
      simp [bad] at e
      omega
    · have h' := mem_singleton.mp h
      subst x
      have p := (r.exterior hw).2.2 dw
      have h : near G {a} w = 1 := by simp only [near,card_filter,sum_singleton,ite_eq_left aw.symm]
      simp [show ¬ G.Adj w v from fun h => bad h.symm] at e
      omega
  · intro x hx _
    have h := (r.flip.exterior hx).1
    have e := near_le G {v,w} x
    rw [card_pair hn] at e
    omega

end QuotaDomination


/-!
# A local deficit for pairs

Rows choose two columns, allowing different rows to choose the same pair.
A minimally deficient set of columns for a specified collection of rows has
exactly one fewer incident row than columns. Each incident pair is internal,
and every nonempty subcollection still contains fewer pairs than columns.
-/
namespace QuotaDomination
open Finset
open scoped Classical
namespace Rows

variable {I J : Type*} {X F : Finset I} {Y U S : Finset J} {e : I → Finset J}

noncomputable def atCol (e : I → Finset J) (X : Finset I) (y : J) : Finset I :=
  X.filter fun x => y ∈ e x

noncomputable def inside (e : I → Finset J) (X : Finset I) (U : Finset J) : Finset I :=
  X.filter fun x => e x ⊆ U

noncomputable def touch (e : I → Finset J) (F : Finset I) (U : Finset J) : Finset I :=
  F.filter fun x => ∃ y ∈ U, y ∈ e x

@[simp] theorem atCol_iff {y : J} {x : I} : x ∈ atCol e X y ↔ x ∈ X ∧ y ∈ e x := mem_filter
@[simp] theorem inside_iff {x : I} : x ∈ inside e X U ↔ x ∈ X ∧ e x ⊆ U := mem_filter
@[simp] theorem touch_iff {x : I} :
    x ∈ touch e X U ↔ x ∈ X ∧ ∃ y ∈ U, y ∈ e x := mem_filter

structure Pairs (e : I → Finset J) (X : Finset I) (Y : Finset J) : Prop where
  sub : ∀ x ∈ X, e x ⊆ Y
  two : ∀ x ∈ X, (e x).card = 2

theorem Pairs.total (h : Pairs e X Y) :
    ∑ y ∈ Y, (atCol e X y).card = 2 * X.card := by
  have t (x) (hx : x ∈ X) : (Y.filter fun y => y ∈ e x) = e x := by
    ext y
    exact mem_filter.trans ⟨And.right,fun a => ⟨h.sub x hx a,a⟩⟩
  simp only [atCol, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ X, 2 := sum_congr rfl fun x hx => by rw [← card_filter, t x hx, h.two _ hx]
    _ = 2 * X.card := by simp [mul_comm]

theorem Pairs.single_col (h : Pairs e X Y) (y : J) :
    (atCol e X y).card + (inside e X (Y.erase y)).card = X.card := by
  have t : inside e X (Y.erase y) = X.filter fun x => y ∉ e x := by
    ext x
    rw [inside_iff,mem_filter]
    refine and_congr_right fun hx => ⟨fun a b => (mem_erase.mp (a b)).1 rfl, ?_⟩
    exact fun a j b => mem_erase.mpr ⟨by rintro rfl; exact a b, h.sub x hx b⟩
  rw [t]
  exact card_filter_add_card_filter_not _

/-- Rows with one more pair than columns, with no such excess on fewer columns. -/
structure Tight (e : I → Finset J) (X : Finset I) (Y : Finset J) : Prop extends Pairs e X Y where
  size : X.card = Y.card + 1
  small : ∀ U ⊆ Y, U.card < Y.card → (inside e X U).card ≤ U.card

theorem Tight.lower (h : Tight e X Y) (y : J) (hy : y ∈ Y) :
    2 ≤ (atCol e X y).card := by
  have u := h.small _ (erase_subset y Y) (card_erase_lt_of_mem hy)
  have b := h.single_col y
  rw [card_erase_of_mem hy] at u
  have := h.size
  have := card_pos.mpr ⟨y,hy⟩
  omega

/-- All but at most two columns have exactly two incident rows. -/
theorem Tight.light (h : Tight e X Y) :
    Y.card ≤ (Y.filter fun y => (atCol e X y).card ≤ 2).card + 2 := by
  have a : (∑ y ∈ Y, (2 + if (atCol e X y).card ≤ 2 then 0 else 1)) ≤
      ∑ y ∈ Y, (atCol e X y).card := by
    apply sum_le_sum
    intro y hy
    have := h.lower y hy
    split <;> omega
  have b : (∑ y ∈ Y, if (atCol e X y).card ≤ 2 then 0 else 1) =
      (Y.filter fun y => ¬(atCol e X y).card ≤ 2).card := by
    rw [card_filter]
    exact sum_congr rfl fun _ _ => by simp only [ite_not]
  rw [sum_add_distrib,b,h.total,h.size,sum_const,smul_eq_mul] at a
  have e0 := card_filter_add_card_filter_not (s := Y) fun y => (atCol e X y).card ≤ 2
  omega

/-- The columns in U meet too few of the rows in F, minimally so. -/
structure Short (e : I → Finset J) (F : Finset I) (U : Finset J) : Prop where
  fail : (touch e F U).card < U.card
  proper : ∀ T ⊆ U, T.card < U.card → T.card ≤ (touch e F T).card

theorem short_exists (e : I → Finset J) (small : F.card < S.card) :
    ∃ U ⊆ S, Short e F U := by
  let L := S.powerset.filter (fun U => (touch e F U).card < U.card)
  have h : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    lt_of_le_of_lt (card_filter_le ..) small⟩
  obtain ⟨U,hU,le⟩ := L.exists_min_image card ⟨S,h⟩
  obtain ⟨hu,short⟩ := mem_filter.mp hU
  have us := mem_powerset.mp hu
  refine ⟨U,us,short,?_⟩
  intro T ht lt
  exact le_of_not_gt fun hf => lt.not_ge (le T (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans ht us),hf⟩))

theorem touch_mono (e : I → Finset J) (F : Finset I) (us : U ⊆ S) :
    touch e F U ⊆ touch e F S := by
  intro x hx
  obtain ⟨a,y,b,c⟩ := touch_iff.mp hx
  exact touch_iff.mpr ⟨a,y,us b,c⟩

theorem Short.complete (h : Short e F U) {y : J} (hy : y ∈ U) :
    touch e F (U.erase y) = touch e F U ∧ (touch e F U).card + 1 = U.card := by
  have b := h.proper _ (erase_subset y U) (card_erase_lt_of_mem hy)
  rw [card_erase_of_mem hy] at b
  have t := touch_mono e F (erase_subset y U)
  have := card_le_card t
  have := h.fail
  exact ⟨eq_of_subset_of_card_le t (by omega), by omega⟩

theorem Short.internal (h : Short e F U) (pf : ∀ x ∈ F, (e x).card = 2) :
    touch e F U ⊆ inside e F U := by
  intro x hx
  obtain ⟨xf,y,yu,hy⟩ := touch_iff.mp hx
  have t : x ∈ touch e F (U.erase y) := (h.complete yu).1.symm ▸ hx
  obtain ⟨_,z,hz,ze⟩ := touch_iff.mp t
  obtain ⟨ne,zu⟩ := mem_erase.mp hz
  have same : ({z,y} : Finset J) = e x := by
    apply eq_of_subset_of_card_le
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ze
      · exact (mem_singleton.mp hu).symm ▸ hy
    · rw [pf _ xf,card_pair ne]
  refine inside_iff.mpr ⟨xf,?_⟩
  rw [← same]
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact zu
  · exact (mem_singleton.mp hu).symm ▸ yu

/-- A nonempty part contains strictly fewer of the specified pairs
than its number of columns. -/
theorem Short.sparse (h : Short e F U) (pf : ∀ x ∈ F, (e x).card = 2)
    (su : S ⊆ U) (pos : S.Nonempty) : (inside e F S).card < S.card := by
  have sub : inside e F S ⊆ touch e F U := by
    intro x hx
    obtain ⟨xf,eS⟩ := inside_iff.mp hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (e x).card by rw [pf _ xf]; decide)
    exact touch_iff.mpr ⟨xf,y,su (eS hy),hy⟩
  have red : touch e F (U \ S) ⊆ touch e F U \ inside e F S := by
    intro x hx
    apply mem_sdiff.mpr
    refine ⟨touch_mono e F sdiff_subset hx,?_⟩
    intro he
    obtain ⟨_,y,yu,hy⟩ := touch_iff.mp hx
    exact (mem_sdiff.mp yu).2 ((inside_iff.mp he).2 hy)
  have a := card_le_card su
  have b := card_pos.mpr pos
  have c := card_le_card sub
  have t := h.fail
  have g := h.proper _ (sdiff_subset (s := U) (t := S)) (by rw [card_sdiff_of_subset su]; omega)
  have z := le_trans g (card_le_card red)
  rw [card_sdiff_of_subset su, card_sdiff_of_subset sub] at z
  omega

/-- A set of columns of degree at most two cannot support a full cycle
of pairs in a minimal excess. This is a counting argument, with no
assumptions on connectedness or on repeated pairs. -/
theorem Tight.light_sparse (h : Tight e X Y) (su : S ⊆ Y) (hs : S.Nonempty)
    (light : ∀ y ∈ S, (atCol e X y).card ≤ 2) :
    (inside e X S).card < S.card := by
  have hi : inside e X S ⊆ X := filter_subset ..
  have ps : Pairs e (inside e X S) S :=
    ⟨fun _ hx => (inside_iff.mp hx).2, fun x hx => h.two x (hi hx)⟩
  by_contra! big
  have eq (y) (hy : y ∈ S) : atCol e (inside e X S) y = atCol e X y := by
    have sub (v) : atCol e (inside e X S) v ⊆ atCol e X v := filter_subset_filter _ hi
    apply eq_of_subset_of_card_le (sub _)
    by_contra! small
    have t := sum_lt_sum (s := S) (fun z _ => card_le_card (sub z)) ⟨y,hy,small⟩
    have u := lt_of_lt_of_le t (sum_le_sum light)
    rw [ps.total,sum_const,smul_eq_mul] at u
    omega
  have next : X \ inside e X S ⊆ inside e X (Y \ S) := by
    intro x hx
    obtain ⟨xm,xo⟩ := mem_sdiff.mp hx
    refine inside_iff.mpr ⟨xm, fun y ye => mem_sdiff.mpr ⟨h.sub x xm ye,?_⟩⟩
    intro hy
    have hx' := atCol_iff.mpr (show x ∈ X ∧ y ∈ e x from ⟨xm,ye⟩)
    rw [← eq y hy] at hx'
    exact xo (atCol_iff.mp hx').1
  have a := card_le_card su
  have b := card_pos.mpr hs
  have sz := h.size
  have j := h.small _ (sdiff_subset (s := Y) (t := S)) (by rw [card_sdiff_of_subset su]; omega)
  have z := (card_le_card next).trans j
  rw [card_sdiff_of_subset hi,card_sdiff_of_subset su] at z
  have := sum_le_sum (s := S) (fun y hy =>
    le_trans (card_le_card (show atCol e (inside e X S) y ⊆ atCol e X y from
      filter_subset_filter _ hi)) (light y hy))
  rw [ps.total,sum_const,smul_eq_mul] at this
  omega

/-- From a subfamily with as many pairs as columns, extract a nonempty
subfamily with two incidences at every column. -/
theorem Tight.cycle (h : Tight e X Y) (su : S ⊆ Y) (size : S.card < Y.card)
    (hs : S.Nonempty) (many : S.card ≤ (inside e X S).card) :
    ∃ T ⊆ S, T.Nonempty ∧ (inside e X T).card = T.card ∧
      ∀ y ∈ T, 2 ≤ (atCol e (inside e X T) y).card := by
  let L := S.powerset.filter fun T => T.Nonempty ∧ T.card ≤ (inside e X T).card
  obtain ⟨T,ht,ho⟩ := L.exists_min_image card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs,many⟩⟩
  obtain ⟨t,tn,tm⟩ := mem_filter.mp ht
  have ts := mem_powerset.mp t
  have eq := le_antisymm (h.small _ (Subset.trans ts su)
    ((card_le_card ts).trans_lt size)) tm
  have sub : inside e X T ⊆ X := filter_subset ..
  have p : Pairs e (inside e X T) T :=
    ⟨fun _ hx => (inside_iff.mp hx).2, fun x hx => h.two x (sub hx)⟩
  obtain ⟨x,hx⟩ := card_pos.mp (eq.symm ▸ card_pos.mpr tn : 0 < (inside e X T).card)
  have tt := card_le_card (p.sub x hx)
  rw [p.two _ hx] at tt
  refine ⟨T,ts,tn,eq,?_⟩
  intro y hy
  have small : (inside e X (T.erase y)).card < (T.erase y).card := by
    by_contra! ge
    have u : T.erase y ∈ L := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset ..) ts),
        card_pos.mp (by rw [card_erase_of_mem hy]; omega),ge⟩
    exact (card_erase_lt_of_mem hy).not_ge (ho _ u)
  have q : inside e (inside e X T) (T.erase y) ⊆ inside e X (T.erase y) :=
    filter_subset_filter _ sub
  have lt := (card_le_card q).trans_lt small
  rw [card_erase_of_mem hy] at lt
  have := p.single_col y
  omega

end Rows
end QuotaDomination

/-!
# Choosing the smallest profitable set of rows

A column is a vertex on the new side of the cut. A row is a vertex
on the old side which could be dropped. First minimize the number
of columns capable of serving more rows than their own number.
For a fixed collection of rows, prefer columns with more incidences,
using tight vertices to break ties.
-/
namespace QuotaDomination
open Finset Rows
open scoped Classical
variable {V : Type*} {q : V → ℕ} {G : SimpleGraph V} {A B X Y T : Finset V} {y z : V}

/-- All rows from A having two or more neighbours in T. -/
noncomputable def ready (G : SimpleGraph V) (A T : Finset V) : Finset V :=
  A.filter fun x => 2 ≤ near G T x

@[simp] theorem ready_iff {x : V} : x ∈ ready G A T ↔ x ∈ A ∧ 2 ≤ near G T x := mem_filter

noncomputable def score (G : SimpleGraph V) (q : V → ℕ) (A X : Finset V) (y : V) : ℕ :=
  2 * near G X y + if near G A y = q y + 2 then 1 else 0

structure Choice (G : SimpleGraph V) (q : V → ℕ) (A B X Y : Finset V) : Prop where
  xa : X ⊆ A
  yb : Y ⊆ B
  more : X.card = Y.card + 1
  ok : ∀ x ∈ X, 2 ≤ near G Y x
  small : ∀ T ⊆ B, T.card < Y.card → (ready G A T).card ≤ T.card
  best : ∀ T ⊆ B, T.card = Y.card → (∀ x ∈ X, 2 ≤ near G T x) →
    ∑ t ∈ T, score G q A X t ≤ ∑ t ∈ Y, score G q A X t

theorem Choice.win (h : Choice G q A B X Y) {U R : Finset V} (ub : U ⊆ B)
    (us : U.card < Y.card) (ra : R ⊆ A) (good : ∀ x ∈ R, 2 ≤ near G U x) :
    R.card ≤ U.card :=
  le_trans (card_le_card (show R ⊆ ready G A U from
    fun x hx => ready_iff.mpr ⟨ra hx,good x hx⟩)) (h.small U ub us)

theorem Choice.positive (h : Choice G q A B X Y) : 2 ≤ Y.card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by rw [h.more]; omega)
  exact le_trans (h.ok x hx) (near_le ..)

theorem Choice.selected (h : Choice G q A B X Y) (hy : y ∈ Y) (hz : z ∈ B) (zu : z ∉ Y)
    (good : ∀ x ∈ X, 2 ≤ near G (insert z (Y.erase y)) x) :
    score G q A X z ≤ score G q A X y := by
  have toB : insert z (Y.erase y) ⊆ B :=
    insert_subset hz (Subset.trans (erase_subset ..) h.yb)
  have zz : z ∉ Y.erase y := fun h => zu (mem_of_mem_erase h)
  have size : (insert z (Y.erase y)).card = Y.card := by
    rw [card_insert_of_notMem zz,card_erase_add_one hy]
  have t := h.best _ toB size good
  rw [sum_insert zz, ← add_sum_erase Y _ hy] at t
  exact Nat.le_of_add_le_add_right t

theorem Choice.form (h : Choice G q A B X Y) :
    ∃ e : V → Finset V, Tight e X Y ∧ ∀ x ∈ X, ∀ y ∈ e x, G.Adj x y := by
  have prep (x) (hx : x ∈ X) := exists_subset_card_eq (h.ok x hx)
  choose! e sub size using prep
  have hsub (x) (hx : x ∈ X) : e x ⊆ Y := Subset.trans (sub x hx) (filter_subset ..)
  refine ⟨e,⟨⟨hsub,size⟩,h.more,?_⟩,fun x hx _ hy => (mem_filter.mp (sub x hx hy)).2⟩
  intro U us sm
  apply h.win (Subset.trans us h.yb) sm (Subset.trans (filter_subset ..) h.xa)
  intro x hx
  obtain ⟨hx,u⟩ := inside_iff.mp hx
  rw [← size _ hx]
  exact card_le_card fun y hy => mem_filter.mpr ⟨u hy,(mem_filter.mp (sub x hx hy)).2⟩

theorem choice_exists [Fintype V] [Nonempty V] (r : Rigid G q A B) :
    ∃ X Y, Choice G q A B X Y := by
  have bp : 0 < B.card := by
    have sz := card_union_of_disjoint r.dis
    rw [r.full,card_univ,r.size] at sz
    have := Fintype.card_pos (α := V)
    omega
  obtain ⟨b,hb⟩ := card_pos.mp bp
  let M := B.powerset.filter fun T => T.card < (ready G A T).card
  have first : B.erase b ∈ M := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (erase_subset ..),?_⟩
    have sub : A ⊆ ready G A (B.erase b) := by
      intro x hx
      have s := r.flip.exterior hx
      have e := near_erase G hb x
      exact ready_iff.mpr ⟨hx,by split at e <;> omega⟩
    have := card_le_card sub
    rw [card_erase_of_mem hb]
    rw [r.size] at this
    omega
  obtain ⟨T,ht,gt⟩ := M.exists_min_image card ⟨B.erase b,first⟩
  obtain ⟨sub,larger⟩ := mem_filter.mp ht
  obtain ⟨X,xr,hx⟩ := exists_subset_card_eq (Nat.succ_le_of_lt larger)
  let W := B.powerset.filter fun Y => Y.card = T.card ∧ ∀ x ∈ X, 2 ≤ near G Y x
  have tp : T ∈ W :=
    mem_filter.mpr ⟨sub,rfl,fun x h => (ready_iff.mp (xr h)).2⟩
  obtain ⟨Y,hy,hy'⟩ := W.exists_max_image (fun U => ∑ y ∈ U, score G q A X y) ⟨T,tp⟩
  obtain ⟨ys,sz,yy⟩ := mem_filter.mp hy
  refine ⟨X,Y,fun x h => (ready_iff.mp (xr h)).1,mem_powerset.mp ys,by omega,yy,?_,?_⟩
  · intro U us sm
    by_contra! big
    have := gt U (mem_filter.mpr ⟨mem_powerset.mpr us,big⟩)
    omega
  · intro U us sm good
    exact hy' U (mem_filter.mpr ⟨mem_powerset.mpr us,sm.trans sz,good⟩)

/-- If a column has four or more actual incidences, all incidences
at that column occur also in the chosen pairs. -/
theorem Choice.high {e : V → Finset V} (h : Choice G q A B X Y)
    (p : Tight e X Y) (a : ∀ x ∈ X, ∀ u ∈ e x, G.Adj x u)
    (hy : y ∈ Y) (high : 4 ≤ near G X y) :
    near G X y ≤ (atCol e X y).card := by
  let R := X.filter fun x => near G Y x = 2
  have rx : R ⊆ X := filter_subset ..
  have crit (v) (hv : v ∈ Y) : 2 ≤ near G R v := by
    have sub : X \ R.filter (G.Adj v) ⊆ ready G A (Y.erase v) := by
      intro x hx
      obtain ⟨xm,xn⟩ := mem_sdiff.mp hx
      refine ready_iff.mpr ⟨h.xa xm,?_⟩
      have g := h.ok x xm
      have t := near_erase G hv x
      by_contra! bad
      split at t
      · rename_i av
        exact xn (mem_filter.mpr ⟨mem_filter.mpr ⟨xm,by omega⟩,av.symm⟩)
      · omega
    have d := (card_le_card sub).trans (h.small _ (Subset.trans (erase_subset ..) h.yb)
      (card_erase_lt_of_mem hv))
    rw [card_sdiff_of_subset (Subset.trans (filter_subset ..) rx),card_erase_of_mem hv] at d
    have := h.more
    have := h.positive
    unfold near
    omega
  have all : R = X := by
    by_contra bad
    have lt : R.card < X.card := lt_of_not_ge fun g => bad (eq_of_subset_of_card_le rx g)
    have u := h.more
    have rsum : crossing G Y R = 2 * R.card := by
      rw [crossing_symm]
      calc
        _ = ∑ _ ∈ R, 2 := sum_congr rfl fun _ h => (mem_filter.mp h).2
        _ = _ := by simp [mul_comm]
    have a : 2 * Y.card ≤ crossing G Y R := by
      simpa [mul_comm,crossing] using (sum_le_sum crit : ∑ _ ∈ Y, 2 ≤ crossing G Y R)
    have v : near G R y ≤ 2 := by
      by_contra! large
      have t : (∑ _ ∈ Y, 2) < crossing G Y R := sum_lt_sum crit ⟨y,hy,large⟩
      rw [sum_const,smul_eq_mul,rsum] at t
      omega
    have c := near_diff G rx y
    have b := near_le G (X \ R) y
    rw [card_sdiff_of_subset rx] at b
    omega
  apply card_le_card
  intro x hx
  obtain ⟨xm,adj⟩ := mem_filter.mp hx
  have xp : x ∈ R := all.symm ▸ xm
  have eq : e x = Y.filter (G.Adj x) := by
    apply eq_of_subset_of_card_le
    · exact fun v hv => mem_filter.mpr ⟨p.sub x xm hv, a x xm v hv⟩
    · rw [p.two _ xm]
      exact le_of_eq (show near G Y x = 2 from (mem_filter.mp xp).2)
  rw [atCol_iff,eq]
  exact ⟨xm,mem_filter.mpr ⟨hy,adj.symm⟩⟩

/-- An outside column that would lose too many neighbours. -/
structure Blocked (G : SimpleGraph V) (q : V → ℕ) (A B X Y : Finset V) (z : V) : Prop where
  zb : z ∈ B
  out : z ∉ Y
  lack : near G A z + near G Y z < q z + near G X z

theorem Blocked.contacts [Fintype V] (b : Blocked G q A B X Y z) (r : Rigid G q A B) :
    3 ≤ near G X z ∧ (near G X z ≤ 3 → near G A z = q z + 2 ∧ near G Y z = 0) := by
  have v := (r.exterior b.zb).1
  have w := b.lack
  omega

theorem Choice.column_change [Fintype V] {e : V → Finset V}
    (h : Choice G q A B X Y) (p : Tight e X Y) (a : ∀ x ∈ X, ∀ u ∈ e x, G.Adj x u)
    (r : Rigid G q A B) (b : Blocked G q A B X Y z)
    (hy : y ∈ Y) (contacts : ∀ x ∈ atCol e X y, G.Adj z x)
    (few : 4 ≤ near G X z → (atCol e X y).card ≤ 2) : False := by
  have d := b.contacts r
  have bound : near G X y ≤ 3 := by
    by_contra! many
    have card := h.high p a hy many
    have sub : atCol e X y ⊆ X.filter (G.Adj z) :=
      fun x hx => mem_filter.mpr ⟨(atCol_iff.mp hx).1, contacts x hx⟩
    have t : (atCol e X y).card ≤ near G X z := card_le_card sub
    omega
  have ok (x) (hx : x ∈ X) : 2 ≤ near G (insert z (Y.erase y)) x := by
    have eq := near_insert G (show z ∉ Y.erase y from fun h => b.out (mem_of_mem_erase h)) x
    rw [eq]
    by_cases yn : y ∈ e x
    · have xz := (contacts x (atCol_iff.mpr ⟨hx,yn⟩)).symm
      rw [ite_eq_left xz]
      have c := near_erase G hy x
      have := h.ok x hx
      split at c <;> omega
    · have sub : e x ⊆ (Y.erase y).filter (G.Adj x) := by
        intro u hu
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact yn hu,p.sub x hx hu⟩,
          a x hx u hu⟩
      have j := card_le_card sub
      rw [p.two _ hx] at j
      unfold near
      exact j.trans (Nat.le_add_right ..)
  have le := h.selected hy b.zb b.out ok
  unfold score at le
  have ze : near G X z = 3 := by split_ifs at le <;> omega
  obtain ⟨zt,z0⟩ := d.2 ze.le
  have yt : near G A y = q y + 2 := by split_ifs at le <;> omega
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (p.lower y hy))
  obtain ⟨xm,yp⟩ := atCol_iff.mp hv
  have adj := r.mates b.zb (h.yb hy) (by rintro rfl; exact b.out hy) zt yt
    (h.xa xm) (contacts v hv).symm (a v xm y yp)
  have : 0 < near G Y z := near_pos.mpr ⟨y,hy,adj⟩
  omega

end QuotaDomination


/-!
# Reversing an exchange at a tight subfamily

At a blocked exterior column discard from consideration every row
adjacent to it. Among the other rows the columns exhibit a minimal
deficiency. The tight case produces an exchange in the reverse
direction across the original cut.
-/
namespace QuotaDomination
open Finset Rows
open scoped Classical
variable {V : Type*} {q : V → ℕ} {G : SimpleGraph V} {A B X Y T U : Finset V} {z : V}
  {e : V → Finset V}

/-- A set of columns supports all rows whose chosen pairs lie in it. -/
theorem from_pairs (a : ∀ x ∈ X, ∀ u ∈ e x, G.Adj x u)
    (p : Tight e X Y) {x : V} (hx : x ∈ inside e X T) : 2 ≤ near G T x := by
  obtain ⟨xm,xs⟩ := inside_iff.mp hx
  rw [← p.two x xm]
  exact card_le_card fun y hy => mem_filter.mpr ⟨xs hy,a x xm y hy⟩

theorem Choice.reverse [Fintype V] (h : Choice G q A B X Y) (p : Tight e X Y)
    (a : ∀ x ∈ X, ∀ u ∈ e x, G.Adj x u) (r : Rigid G q A B)
    (b : Blocked G q A B X Y z) (few : near G X z ≤ 3)
    (ty : T ⊆ Y) (sm : T.card < Y.card)
    (sat : (inside e X T).card = T.card)
    (all : ∀ y ∈ T, 2 ≤ (atCol e (inside e X T) y).card)
    (hit : ∃ x ∈ inside e X T, G.Adj z x) : False := by
  obtain ⟨zt,z0⟩ := (b.contacts r).2 few
  have tb := Subset.trans ty h.yb
  have out : z ∉ T := fun q => b.out (ty q)
  have xa : inside e X T ⊆ A := Subset.trans (filter_subset ..) h.xa
  have full : inside e X T = ready G A T :=
    eq_of_subset_of_card_le
      (fun x hx => ready_iff.mpr ⟨xa hx,from_pairs a p hx⟩)
      (by rw [sat]; exact h.small _ tb sm)
  apply r.flip.block (insert_subset b.zb tb) xa (by rw [card_insert_of_notMem out,sat]; omega)
  · intro v hv
    rcases mem_insert.mp hv with hv|vt
    · subst v
      have dom := (r.exterior b.zb).2.2 zt
      have next := near_diff G (insert_subset b.zb tb) z
      have l := near_sub G ty z
      have adj := near_pos.mpr hit
      rw [near_insert G out] at next
      simp at next
      omega
    · have adj : 2 ≤ near G (inside e X T) v := by
        apply le_trans (all v vt)
        apply card_le_card
        intro x hx
        obtain ⟨xm,xv⟩ := atCol_iff.mp hx
        exact mem_filter.mpr ⟨xm,(a x (inside_iff.mp xm).1 v xv).symm⟩
      have := r.two v
      omega
  · intro v va vn
    have l := (r.flip.exterior va).1
    have m : near G T v < 2 :=
      lt_of_not_ge fun q => vn (full.symm ▸ ready_iff.mpr ⟨va,q⟩)
    rw [near_insert G out]
    split <;> omega

/-- Replacing a deficient set by one new column forces at least
one extra pair to be contained in the removed set. -/
theorem Choice.filled (h : Choice G q A B X Y) (p : Tight e X Y)
    (a : ∀ x ∈ X, ∀ u ∈ e x, G.Adj x u) (b : Blocked G q A B X Y z)
    (uy : U ⊆ Y) (big : 2 ≤ U.card)
    (s : Short e (X.filter fun x => ¬ G.Adj z x) U) :
    U.card ≤ (inside e X U).card := by
  let W := insert z (Y \ U)
  have sub : W ⊆ B := insert_subset b.zb (Subset.trans sdiff_subset h.yb)
  have card : W.card = Y.card - U.card + 1 := by
    unfold W
    rw [card_insert_of_notMem (fun t => b.out (mem_sdiff.mp t).1),
      card_sdiff_of_subset uy]
  have ok (x) (hx : x ∈ X \ inside e X U) : 2 ≤ near G W x := by
    obtain ⟨xm,xi⟩ := mem_sdiff.mp hx
    have notin : ¬ e x ⊆ U := fun m => xi (inside_iff.mpr ⟨xm,m⟩)
    by_cases adj : G.Adj z x
    · obtain ⟨y,ye,yn⟩ := not_subset.mp notin
      have pos : 0 < near G (Y \ U) x := near_pos.mpr
        ⟨y,mem_sdiff.mpr ⟨p.sub x xm ye,yn⟩,a x xm y ye⟩
      unfold W
      rw [near_insert G (show z ∉ Y \ U from fun t => b.out (mem_sdiff.mp t).1),
        ite_eq_left adj.symm]
      omega
    · rw [← p.two x xm]
      apply card_le_card
      intro y ye
      have yn : y ∉ U := by
        intro yu
        have t := s.internal (fun i hi => p.two _ (mem_filter.mp hi).1)
          (touch_iff.mpr ⟨mem_filter.mpr ⟨xm,adj⟩,y,yu,ye⟩)
        exact notin (inside_iff.mp t).2
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨p.sub x xm ye,yn⟩),a x xm y ye⟩
  have u := card_le_card uy
  have small := h.win sub (by omega) (Subset.trans sdiff_subset h.xa) ok
  rw [card_sdiff_of_subset (show inside e X U ⊆ X from filter_subset ..),h.more] at small
  omega

variable [Fintype V]

theorem Choice.unblocked (h : Choice G q A B X Y) (r : Rigid G q A B)
    (b : Blocked G q A B X Y z) : False := by
  obtain ⟨e,p,a⟩ := h.form
  let F := X.filter fun x => ¬ G.Adj z x
  have fs : F.card + near G X z = X.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (G.Adj z)
  have fx : F ⊆ X := filter_subset ..
  have fp : ∀ x ∈ F, (e x).card = 2 := fun x hx => p.two x (fx hx)
  have d := (b.contacts r).1
  have size := h.more
  have pos := h.positive
  obtain ⟨S,sy,small,safe,room⟩ :
      ∃ S ⊆ Y, (near G X z ≤ 3 → S.card < Y.card) ∧
        (4 ≤ near G X z → ∀ y ∈ S, (atCol e X y).card ≤ 2) ∧ F.card < S.card := by
    by_cases few : near G X z ≤ 3
    · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
      exact ⟨Y.erase y,erase_subset ..,fun _ => card_erase_lt_of_mem hy,
        fun big => by omega,by rw [card_erase_of_mem hy]; omega⟩
    · have bound := p.light
      exact ⟨Y.filter (fun y => (atCol e X y).card ≤ 2),filter_subset ..,
        fun t => by omega,fun _ _ hy => (mem_filter.mp hy).2,by omega⟩
  obtain ⟨U,us,sh⟩ := short_exists e room
  have uy := Subset.trans us sy
  have miss := sh.fail
  have ne := card_pos.mp (show 0 < U.card by omega)
  by_cases big : 2 ≤ U.card
  · have full := h.filled p a b uy big sh
    by_cases few : near G X z ≤ 3
    · have lt := (card_le_card us).trans_lt (small few)
      obtain ⟨T,tu,tn,sz,adj⟩ := p.cycle uy lt ne full
      apply h.reverse p a r b few (Subset.trans tu uy) ((card_le_card tu).trans_lt lt) sz adj
      by_contra! none
      have g : inside e X T ⊆ inside e F T := by
        intro x hx
        obtain ⟨xa,xt⟩ := inside_iff.mp hx
        exact inside_iff.mpr ⟨mem_filter.mpr ⟨xa,none x hx⟩,xt⟩
      have := (card_le_card g).trans_lt (sh.sparse fp tu tn)
      omega
    · exact (p.light_sparse uy ne (fun y hy => safe (by omega) y (us hy))).not_ge full
  · obtain ⟨y,hy⟩ := ne
    apply h.column_change p a r b (uy hy) _ (fun large => safe large _ (us hy))
    intro x hx
    by_contra bad
    obtain ⟨xm,ye⟩ := atCol_iff.mp hx
    have m : x ∈ touch e F U := touch_iff.mpr ⟨mem_filter.mpr ⟨xm,bad⟩,y,hy,ye⟩
    have := card_pos.mpr ⟨x,m⟩
    omega

/-- The two sides of a locally optimal cut cannot both be minimum covers. -/
theorem Rigid.impossible [Nonempty V] (r : Rigid G q A B) : False := by
  obtain ⟨X,Y,h⟩ := choice_exists r
  apply r.block h.xa h.yb (by rw [h.more]; omega)
  · exact fun x hx => ((r.two x).trans (h.ok x hx)).trans (Nat.le_add_left ..)
  · intro z zb out
    exact le_of_not_gt (fun lack => h.unblocked r ⟨zb,out,lack⟩)

/-- Any demand of at most two can be met outside a set of strictly
less than half the vertices, provided positive demands are locally
strictly below half the degree. -/
theorem strict_half [Nonempty V] [DecidableRel G.Adj]
    (δ : ∀ v, q v ≤ 2 ∧ (0 < q v → 2 * q v < G.degree v)) :
    ∃ D : Finset V, Covers G q D ∧ 2 * D.card < Fintype.card V := by
  obtain ⟨A,B,g⟩ := good_exists δ
  by_contra! lower
  exact (rigid_of_no_save g lower).impossible

theorem local_demands : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ q : V → ℕ, (∀ v, q v ≤ 2 ∧ (0 < q v → 2 * q v < G.degree v)) →
      ∃ D : Finset V, 2 * D.card < Fintype.card V ∧
        ∀ v, v ∉ D → q v ≤ (D.filter (G.Adj v)).card) := by
  intro W _ _ H _ f δ
  obtain ⟨D,h,d⟩ := strict_half δ
  refine ⟨D,d,fun v hv => ?_⟩
  have l := h v hv
  unfold near at l
  convert l using 2
  ext x
  simp

end QuotaDomination

theorem Conjectures.PaperProblems.StrictVectorDomination : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ q : V → ℕ, (∀ v, q v ≤ 2 ∧ (0 < q v → 2 * q v < G.degree v)) →
      ∃ D : Finset V, 2 * D.card < Fintype.card V ∧
        ∀ v, v ∉ D → q v ≤ (D.filter (G.Adj v)).card) :=
  QuotaDomination.local_demands
