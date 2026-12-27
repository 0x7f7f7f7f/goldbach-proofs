import Conjectures.TriangleLogSaving.Ph05.PH5Foundations
import Conjectures.TriangleLogSaving.Ph05.PH5Packed

/- PH5Outside -/
section
/-!
For at most three affected fixed rows, retain the actual labels of the
affected extra rows. Among three positions some pair must cross, and among
four positions some triple must cross pairwise. The fixed labels may be in
any order. Extra labels are returned in increasing order.
-/
namespace F.PH5Support
open Finset

def EdgeAt (p : Fin 5) (i j : ℕ) :=
  TQuad.adj (atMask p i) (atMask p j) = true

def TriangleAt (p : Fin 5) (i j k : ℕ) :=
  EdgeAt p i j ∧ EdgeAt p i k ∧ EdgeAt p j k

def OneEdge (p : Fin 5) (i j k : ℕ) :=
  EdgeAt p i j ∨ EdgeAt p i k ∨ EdgeAt p j k

def OneTriangle (p : Fin 5) (i j k l : ℕ) :=
  TriangleAt p i j k ∨ TriangleAt p i j l ∨ TriangleAt p i k l ∨ TriangleAt p j k l

inductive Outside1 (p : Fin 5) (q t : Finset ℕ) (i : ℕ) : Prop
  | none (ht : t = ∅)
  | single {x : ℕ} (hx : x ∈ q) (ht : t = {x})
  | pair {x y : ℕ} (hx : x ∈ q) (hy : y ∈ q) (hxy : x < y)
      (ht : t = {x,y}) (cross : OneEdge p i (175+x) (175+y))
  | triple {x y z : ℕ} (hx : x ∈ q) (hy : y ∈ q) (hz : z ∈ q) (hxy : x < y)
      (hyz : y < z) (ht : t = {x,y,z})
      (cross : OneTriangle p i (175+x) (175+y) (175+z))

inductive Outside2 (p : Fin 5) (q t : Finset ℕ) (i j : ℕ) : Prop
  | none (ht : t = ∅)
  | single {x : ℕ} (hx : x ∈ q) (ht : t = {x})
      (cross : OneEdge p i j (175+x))
  | pair {x y : ℕ} (hx : x ∈ q) (hy : y ∈ q) (hxy : x < y)
      (ht : t = {x,y}) (cross : OneTriangle p i j (175+x) (175+y))

inductive Outside3 (p : Fin 5) (q t : Finset ℕ) (i j k : ℕ) : Prop
  | none (ht : t = ∅) (cross : OneEdge p i j k)
  | single {x : ℕ} (hx : x ∈ q) (ht : t = {x})
      (cross : OneTriangle p i j k (175+x))

variable {p : Fin 5} {q s t : Finset ℕ} {i j k l x : ℕ}

theorem Pattern.outside (h : Pattern p q s t) (hn : s.Nonempty) :
    ∃ e ∈ positions s t, ∀ i ∈ (positions s t).erase e, ∀ j ∈ (positions s t).erase e,
      i ≠ j → EdgeAt p i j := by
  obtain ⟨e,he⟩ := h.clique
  obtain ⟨d,hd,hle⟩ : ∃ d ∈ positions s t, (positions s t).erase d ⊆ (positions s t).erase e := by
    by_cases hmem : e ∈ positions s t
    · exact ⟨e,hmem,Subset.rfl⟩
    obtain ⟨a,ha⟩ := hn
    rw [erase_eq_of_notMem hmem]
    exact ⟨a,mem_union_left _ ha,erase_subset _ _⟩
  refine ⟨d,hd,?_⟩
  intro i hi j hj
  obtain ⟨ei,ai⟩ := mem_erase.mp (hle hi)
  obtain ⟨ej,aj⟩ := mem_erase.mp (hle hj)
  exact he _ ai _ aj ei ej

theorem Pattern.edge (h : Pattern p q s t) (hi : i ∈ positions s t)
    (hj : j ∈ positions s t) (hk : k ∈ positions s t)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : OneEdge p i j k := by
  obtain ⟨e,he⟩ := h.clique
  by_cases a : i = e
  · exact .inr (.inr (he _ hj _ hk (by omega) (by omega) hjk))
  by_cases b : j = e
  · exact .inr (.inl (he _ hi _ hk a (by omega) hik))
  exact .inl (he _ hi _ hj a b hij)

theorem Pattern.triangle (h : Pattern p q s t) (hi : i ∈ positions s t)
    (hj : j ∈ positions s t) (hk : k ∈ positions s t) (hl : l ∈ positions s t)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) : OneTriangle p i j k l := by
  obtain ⟨e,he⟩ := h.clique
  by_cases a : i = e
  · exact .inr (.inr (.inr ⟨he _ hj _ hk (by omega) (by omega) hjk,
      he _ hj _ hl (by omega) (by omega) hjl,he _ hk _ hl (by omega) (by omega) hkl⟩))
  by_cases b : j = e
  · exact .inr (.inr (.inl ⟨he _ hi _ hk a (by omega) hik,
      he _ hi _ hl a (by omega) hil,he _ hk _ hl (by omega) (by omega) hkl⟩))
  by_cases c : k = e
  · exact .inr (.inl ⟨he _ hi _ hj a b hij,
      he _ hi _ hl a (by omega) hil,he _ hj _ hl b (by omega) hjl⟩)
  exact .inl ⟨he _ hi _ hj a b hij,he _ hi _ hk a c hik,he _ hj _ hk b c hjk⟩

theorem OneTriangle.edge {p : Fin 5} {i j k l : ℕ} (h : OneTriangle p i j k l) :
    OneEdge p i j k := by
  rcases h with h | h | h | h
  · exact .inl h.1
  · exact .inl h.1
  · exact .inr (.inl h.1)
  exact .inr (.inr h.1)

private theorem ordered_two (ht : t.card = 2) : ∃ x y : ℕ, x < y ∧ t = {x,y} := by
  obtain ⟨x,y,hxy,form⟩ := card_eq_two.mp ht
  rcases lt_or_gt_of_ne hxy with lt | gt
  · exact ⟨x,y,lt,form⟩
  exact ⟨y,x,gt,form.trans (pair_comm _ _)⟩

private theorem ordered_three (ht : t.card = 3) :
    ∃ x y z : ℕ, x < y ∧ y < z ∧ t = {x,y,z} := by
  have ne : t.Nonempty := card_pos.mp (by omega)
  let x := t.min' ne
  have mem : x ∈ t := min'_mem t ne
  obtain ⟨y,z,hyz,form⟩ := ordered_two (show (t.erase x).card = 2 by
    rw [card_erase_of_mem mem,ht])
  have my : y ∈ t.erase x := by rw [form]; exact mem_insert_self _ _
  obtain ⟨n,m⟩ := mem_erase.mp my
  refine ⟨x,y,z,lt_of_le_of_ne (min'_le _ y m) n.symm,hyz,?_⟩
  rw [← form,insert_erase mem]

private theorem pos_fixed (t : Finset ℕ) (hi : i ∈ s) : i ∈ positions s t :=
  mem_union_left _ hi

private theorem pos_extra (s : Finset ℕ) (hx : x ∈ t) : 175+x ∈ positions s t :=
  mem_union_right _ (mem_image_of_mem (fun j => 175+j) hx)

theorem Pattern.outside1 (h : Pattern p q s t) (he : s = {i}) : Outside1 p q t i := by
  have hi : i ∈ s := by simp [he]
  have bi := mem_range.mp (h.fixed hi)
  have b := h.size
  rw [he,card_singleton] at b
  rcases (show t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 by omega) with n|n|n|n
  · exact .none (card_eq_zero.mp n)
  · obtain ⟨x,hx⟩ := card_eq_one.mp n
    exact .single (h.extras (show x ∈ t by simp [hx])) hx
  · obtain ⟨x,y,lt,ht⟩ := ordered_two n
    have hx : x ∈ t := by simp [ht]
    have hy : y ∈ t := by simp [ht]
    exact .pair (h.extras hx) (h.extras hy) lt ht
      (h.edge (pos_fixed _ hi) (pos_extra _ hx) (pos_extra _ hy)
        (by omega) (by omega) (by omega))
  obtain ⟨x,y,z,lt,lt',ht⟩ := ordered_three n
  have hx : x ∈ t := by simp [ht]
  have hy : y ∈ t := by simp [ht]
  have hz : z ∈ t := by simp [ht]
  exact .triple (h.extras hx) (h.extras hy) (h.extras hz) lt lt' ht
    (h.triangle (pos_fixed _ hi) (pos_extra _ hx) (pos_extra _ hy) (pos_extra _ hz)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem Pattern.outside2 (h : Pattern p q s t) (hij : i ≠ j) (he : s = {i,j}) :
    Outside2 p q t i j := by
  have hi : i ∈ s := by simp [he]
  have hj : j ∈ s := by simp [he]
  have bi := mem_range.mp (h.fixed hi)
  have bj := mem_range.mp (h.fixed hj)
  have size := card_eq_two.mpr ⟨i,j,hij,he⟩
  have b := h.size
  rcases (show t.card = 0 ∨ t.card = 1 ∨ t.card = 2 by omega) with n|n|n
  · exact .none (card_eq_zero.mp n)
  · obtain ⟨x,ht⟩ := card_eq_one.mp n
    have hx : x ∈ t := by simp [ht]
    exact .single (h.extras hx) ht
      (h.edge (pos_fixed _ hi) (pos_fixed _ hj) (pos_extra _ hx) hij (by omega) (by omega))
  obtain ⟨x,y,lt,ht⟩ := ordered_two n
  have hx : x ∈ t := by simp [ht]
  have hy : y ∈ t := by simp [ht]
  exact .pair (h.extras hx) (h.extras hy) lt ht
    (h.triangle (pos_fixed _ hi) (pos_fixed _ hj) (pos_extra _ hx) (pos_extra _ hy)
      hij (by omega) (by omega) (by omega) (by omega) (by omega))

theorem Pattern.outside3 (h : Pattern p q s t) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : s = {i,j,k}) : Outside3 p q t i j k := by
  have hi : i ∈ s := by simp [he]
  have hj : j ∈ s := by simp [he]
  have hk : k ∈ s := by simp [he]
  have bi := mem_range.mp (h.fixed hi)
  have bj := mem_range.mp (h.fixed hj)
  have bk := mem_range.mp (h.fixed hk)
  have size := card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,he⟩
  have b := h.size
  rcases (show t.card = 0 ∨ t.card = 1 by omega) with n|n
  · exact .none (card_eq_zero.mp n)
      (h.edge (pos_fixed _ hi) (pos_fixed _ hj) (pos_fixed _ hk) hij hik hjk)
  obtain ⟨x,ht⟩ := card_eq_one.mp n
  have hx : x ∈ t := by simp [ht]
  exact .single (h.extras hx) ht
    (h.triangle (pos_fixed _ hi) (pos_fixed _ hj) (pos_fixed _ hk) (pos_extra _ hx)
      hij hik (by omega) hjk (by omega) (by omega))

end F.PH5Support
end

/- PH5SupportReduce -/
section
/-! Reduction of a sparse residual to signed contrast columns.
    The algebra does not require a particular choice of either pivot. -/
namespace F.PH5Support
open Finset

def rootRows : Finset ℕ := univ.image root
def leafRows : Finset ℕ := univ.biUnion leaves
def bigRows : Finset ℕ := range 26 \ rootRows
def freeRows : Finset ℕ := range 175 \ (range 26 ∪ leafRows)
def bigPart (s : Finset ℕ) := s ∩ bigRows
def blockPart (s : Finset ℕ) := s ∩ (rootRows ∪ leafRows)
def pivot (s : Finset ℕ) : ℕ :=
  if h : (bigPart s).Nonempty then (bigPart s).min' h else 175
def tailIndex (s : Finset ℕ) : ℕ :=
  if h : (s ∩ leafRows).Nonempty then (s ∩ leafRows).max' h else 175

def contrastAt (g l i : ℕ) : Contrast :=
  (i, if i ∈ rootRows then l else 175,
    if i < 26 then g else if i ∈ leafRows then l else 175)
def headsAt (s : Finset ℕ) (g l : ℕ) := (s.erase g).erase l
def reducedAt (s : Finset ℕ) (g l : ℕ) := (headsAt s g l).image (contrastAt g l)
def reduced (s : Finset ℕ) := reducedAt s (pivot s) (tailIndex s)

variable {p : Fin 5} {q s t : Finset ℕ} {y : ℕ → ℝ} {g l i : ℕ}

theorem root_below (hi : i ∈ rootRows) : i < 26 := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mp (data k).2.1

theorem leaf_above (hi : i ∈ leafRows) : 26 ≤ i := by
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hi
  exact (data k).2.2.1 _ hk

theorem leaf_sub : leafRows ⊆ range 175 := by
  intro i hi
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hi
  exact (data k).2.2.2.1 _ (mem_insert_of_mem hk)

theorem roots_sub : rootRows ⊆ range 175 :=
  fun _ hi => mem_range.mpr ((root_below hi).trans (by decide))

theorem root_mem (k : Fin 4) : root k ∈ rootRows := mem_image_of_mem _ (mem_univ k)

theorem leaf_mem {k : Fin 4} (hi : i ∈ leaves k) : i ∈ leafRows :=
  mem_biUnion.mpr ⟨k,mem_univ _,hi⟩

theorem contrast_free (g l : ℕ) (hi : i ∈ freeRows) : contrastAt g l i = (i,175,175) := by
  have hn := (mem_sdiff.mp hi).2
  have ht : ¬ i < 26 := fun h => hn (mem_union_left _ (mem_range.mpr h))
  have hc : i ∉ rootRows := fun h => ht (root_below h)
  have hl : i ∉ leafRows := fun h => hn (mem_union_right _ h)
  simp [contrastAt,hc,ht,hl]

theorem contrast_big (g l : ℕ) (hi : i ∈ bigRows) : contrastAt g l i = (i,175,g) := by
  obtain ⟨ht,hc⟩ := mem_sdiff.mp hi
  simp [contrastAt,hc,mem_range.mp ht]

theorem contrast_leaf (g l : ℕ) (hi : i ∈ leafRows) : contrastAt g l i = (i,175,l) := by
  have ht := (leaf_above hi).not_gt
  have hc : i ∉ rootRows := fun h => ht (root_below h)
  simp [contrastAt,hc,ht,hi]

theorem contrast_root (g l : ℕ) (hi : i ∈ rootRows) : contrastAt g l i = (i,l,g) := by
  simp [contrastAt,hi,root_below hi]

theorem contrast_inj (g l : ℕ) : Function.Injective (contrastAt g l) :=
  fun _ _ e => congrArg Prod.fst e

theorem leaf_total (hy : Residual s y) :
    ∑ i ∈ leafRows, y i = ∑ i ∈ rootRows, y i := by
  have hdis : Set.PairwiseDisjoint (↑(univ : Finset (Fin 4)) : Set (Fin 4)) leaves := by
    intro k _ j _ ne
    apply disjoint_left.mpr
    intro a ha hb
    exact ne ((data k).2.2.2.2 j a (mem_insert_of_mem ha) (mem_insert_of_mem hb))
  have hinj : Function.Injective root := by
    intro k j he
    apply (data k).2.2.2.2 j (root k) (mem_insert_self _ _)
    rw [he]
    exact mem_insert_self _ _
  rw [leafRows, rootRows, sum_biUnion hdis, sum_image hinj.injOn]
  exact sum_congr rfl fun k _ => hy.parts k

private theorem sum_guard {A : Finset ℕ} (h : A ⊆ range 175) (z : ℝ) (y : ℕ → ℝ) :
    (∑ i ∈ range 175, if i ∈ A then z * y i else 0) = z * ∑ i ∈ A, y i := by
  have he : (range 175).filter (fun i => i ∈ A) = A := by
    ext a
    exact mem_filter.trans ⟨fun t => t.2, fun t => ⟨h t,t⟩⟩
  rw [← sum_filter,he,mul_sum]

private theorem eval_term (g l : ℕ) (f : ℕ → ℤ) (y : ℕ → ℝ) (hi : i ∈ range 175) :
    (eval f (contrastAt g l i) : ℝ) * y i =
       (f i : ℝ) * y i + (if i ∈ rootRows then (value f l : ℝ) * y i else 0) -
        (if i ∈ range 26 then (value f g : ℝ) * y i else 0) -
        (if i ∈ leafRows then (value f l : ℝ) * y i else 0) := by
  have hfi : value f i = f i := ite_eq_left (mem_range.mp hi)
  have hz : value f 175 = 0 := by simp [value]
  by_cases ht : i < 26
  · have hl : i ∉ leafRows := fun h => ht.not_ge (leaf_above h)
    by_cases hc : i ∈ rootRows <;>
      simp [eval,contrastAt,ht,hc,hl,hfi,hz,add_mul,sub_mul]
  · have hc : i ∉ rootRows := fun h => ht (root_below h)
    by_cases hl : i ∈ leafRows <;>
      simp [eval,contrastAt,ht,hc,hl,hfi,hz,sub_mul]

theorem eval_total (hy : Residual s y) (g l : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range 175, (f i : ℝ) * y i =
      ∑ i ∈ range 175, (eval f (contrastAt g l i) : ℝ) * y i := by
  rw [sum_congr rfl (fun i hi => eval_term g l f y hi), sum_sub_distrib,
    sum_sub_distrib, sum_add_distrib, sum_guard roots_sub, sum_guard leaf_sub,
    sum_guard (range_mono (by decide : 26 ≤ 175)),hy.large,leaf_total hy]
  simp

theorem heads_subset (s : Finset ℕ) (g l : ℕ) : headsAt s g l ⊆ s :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem reduce_at (hs : s ⊆ range 175) (hy : Residual s y)
    (hg : g = 175 ∨ g ∈ bigRows) (hl : l = 175 ∨ l ∈ leafRows) :
    Reduction y (reducedAt s g l) := by
  refine ⟨fun r => y r.1,?_,?_⟩
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have h := heads_subset s g l hi
    exact (hy.support i (hs h)).mp h
  intro f
  rw [eval_total hy g l f,reducedAt,sum_image (contrast_inj g l).injOn]
  change _ = ∑ i ∈ headsAt s g l, (eval f (contrastAt g l i) : ℝ) * y i
  symm
  apply sum_subset ((heads_subset s g l).trans hs)
  intro i hi hnot
  have hz : value f 175 = 0 := by simp [value]
  by_cases h : i ∈ s
  · by_cases he : i = g
    · subst i
      rcases hg with rfl|hg
      · exact False.elim ((by decide : 175 ∉ range 175) hi)
      rw [contrast_big _ _ hg]
      simp [eval,hz]
    have hel : i = l := by
      by_contra hn
      exact hnot (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨he,h⟩⟩)
    subst i
    rcases hl with rfl|hl
    · exact False.elim ((by decide : 175 ∉ range 175) hi)
    rw [contrast_leaf _ _ hl]
    simp [eval,hz]
  · have hzero : y i = 0 := not_ne_iff.mp (fun hn => h ((hy.support i hi).mpr hn))
    rw [hzero,mul_zero]

theorem pivot_ok (s : Finset ℕ) : pivot s = 175 ∨ pivot s ∈ bigRows := by
  unfold pivot
  split
  next h => exact Or.inr (mem_inter.mp (min'_mem _ h)).2
  next => exact Or.inl rfl

theorem tail_ok (s : Finset ℕ) : tailIndex s = 175 ∨ tailIndex s ∈ leafRows := by
  unfold tailIndex
  split
  next h => exact Or.inr (mem_inter.mp (max'_mem _ h)).2
  next => exact Or.inl rfl

theorem reduce_pattern (h : Pattern p q s t) (hy : Residual s y) :
    Reduction y (reduced s) :=
  reduce_at h.fixed hy (pivot_ok s) (tail_ok s)

end F.PH5Support
end

/- PH5SupportTypes -/
section
/-! Structural alternatives for fixed row labels.  A nonempty block has
    either two leaves or the centre and a leaf.  The centre case also
    requires a noncentral row in the large block. -/
namespace F.PH5Support
open Finset

variable {p : Fin 5} {q s t : Finset ℕ} {y : ℕ → ℝ} {g l i j : ℕ}

theorem blockPart_mem : i ∈ blockPart s ↔ ∃ k, i ∈ block k ∩ s := by
  constructor
  · intro h
    obtain ⟨hi,hb⟩ := mem_inter.mp h
    rcases mem_union.mp hb with hc|hl
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hc
      exact ⟨k,mem_inter.mpr ⟨mem_insert_self _ _,hi⟩⟩
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hl
    exact ⟨k,mem_inter.mpr ⟨mem_insert_of_mem hk,hi⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨hb,hi⟩ := mem_inter.mp h
    refine mem_inter.mpr ⟨hi,mem_union.mpr ?_⟩
    rcases mem_insert.mp hb with rfl|hl
    · exact Or.inl (root_mem k)
    · exact Or.inr (leaf_mem hl)

theorem one_active_block (h : Pattern p q s t) {k : Fin 4} (hi : i ∈ block k ∩ s) :
    blockPart s = block k ∩ s := by
  ext a
  rw [blockPart_mem]
  constructor
  · rintro ⟨j,hj⟩
    exact h.unique j k a hj i hi ▸ hj
  exact fun ha => ⟨k,ha⟩

theorem single_center (h : Pattern p q s t) (hi : i ∈ s ∩ rootRows) :
    s ∩ rootRows = {i} := by
  obtain ⟨his,hic⟩ := mem_inter.mp hi
  obtain ⟨k,_,rfl⟩ := mem_image.mp hic
  ext j
  rw [mem_singleton]
  constructor
  · intro hj
    obtain ⟨hjs,hjc⟩ := mem_inter.mp hj
    obtain ⟨m,_,rfl⟩ := mem_image.mp hjc
    exact congrArg root (h.unique m k _ (mem_inter.mpr ⟨mem_insert_self _ _,hjs⟩)
      _ (mem_inter.mpr ⟨mem_insert_self _ _,his⟩))
  exact fun e => e.symm ▸ hi

theorem large_not_one (hy : Residual s y) : (s ∩ range 26).card ≠ 1 := by
  intro he
  obtain ⟨i,hi⟩ := card_eq_one.mp he
  have his : i ∈ s ∩ range 26 := by rw [hi]; exact mem_singleton_self _
  have hsum : ∑ j ∈ s ∩ range 26, y j = ∑ j ∈ range 26, y j := by
    apply sum_subset inter_subset_right
    intro j hj hn
    have hj' : j ∈ range 175 := range_mono (by decide : 26 ≤ 175) hj
    by_contra hy'
    exact hn (mem_inter.mpr ⟨(hy.support j hj').mpr hy',hj⟩)
  rw [hi,sum_singleton,hy.large] at hsum
  obtain ⟨hs,hl⟩ := mem_inter.mp his
  exact (hy.support i (range_mono (by decide : 26 ≤ 175) hl)).mp hs hsum

theorem center_needs_big (h : Pattern p q s t) (hy : Residual s y)
    (hi : i ∈ s ∩ rootRows) : (bigPart s).Nonempty := by
  by_contra hn
  have he : s ∩ range 26 = s ∩ rootRows := by
    ext j
    simp only [mem_inter]
    constructor
    · rintro ⟨hjs,hj⟩
      refine ⟨hjs,?_⟩
      by_contra hc
      exact hn ⟨j,mem_inter.mpr ⟨hjs,mem_sdiff.mpr ⟨hj,hc⟩⟩⟩
    exact fun h' => ⟨h'.1,mem_range.mpr (root_below h'.2)⟩
  exact large_not_one hy (by rw [he,single_center h hi,card_singleton])

theorem unblocked_type (hi : i ∈ s) (hs : s ⊆ range 175) (hn : i ∉ blockPart s) :
    i ∈ freeRows ∨ i ∈ bigRows := by
  have hx : i ∉ rootRows ∪ leafRows := fun h => hn (mem_inter.mpr ⟨hi,h⟩)
  by_cases hb : i ∈ range 26
  · exact Or.inr (mem_sdiff.mpr ⟨hb,fun hc => hx (mem_union_left _ hc)⟩)
  exact Or.inl (mem_sdiff.mpr ⟨hs hi,fun hm =>
    (mem_union.mp hm).elim hb (fun hl => hx (mem_union_right _ hl))⟩)

theorem tail_of_pair (he : blockPart s = {i,j}) (hlt : i < j)
    (hj : j ∈ leafRows) : tailIndex s = j := by
  have hjs : j ∈ s := (mem_inter.mp (show j ∈ blockPart s by simp [he])).1
  have hmem := mem_inter.mpr ⟨hjs,hj⟩
  have hn : (s ∩ leafRows).Nonempty := ⟨j,hmem⟩
  rw [tailIndex,dite_eq_left hn]
  apply le_antisymm _ (le_max' _ j hmem)
  apply max'_le
  intro k hk
  obtain ⟨hks,hkl⟩ := mem_inter.mp hk
  have hb : k ∈ blockPart s := mem_inter.mpr ⟨hks,mem_union_right _ hkl⟩
  rw [he,mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl
  · exact hlt.le
  · exact le_rfl

theorem support_types (h : Pattern p q s t) (hy : Residual s y) :
    (blockPart s = ∅ ∧ tailIndex s = 175) ∨
    (∃ k : Fin 4, ∃ i ∈ leaves k, ∃ j ∈ leaves k, i < j ∧
      blockPart s = {i,j} ∧ tailIndex s = j) ∨
    (∃ k : Fin 4, ∃ j ∈ leaves k, blockPart s = {root k,j} ∧
      tailIndex s = j ∧ (bigPart s).Nonempty) := by
  by_cases hb : (blockPart s).Nonempty
  · obtain ⟨a,ha⟩ := hb
    obtain ⟨k,hak⟩ := blockPart_mem.mp ha
    have hne := card_pos.mpr (show (block k ∩ s).Nonempty from ⟨a,hak⟩)
    have h2 := (h.counts k).resolve_left hne.ne'
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp h2
    obtain ⟨i,j,hlt,hpair⟩ : ∃ i j : ℕ, i < j ∧ block k ∩ s = {i,j} := by
      rcases lt_or_gt_of_ne hij with hlt|hlt
      · exact ⟨i,j,hlt,he⟩
      · exact ⟨j,i,hlt,he.trans (pair_comm i j)⟩
    have ht := (one_active_block h hak).trans hpair
    have hi : i ∈ block k ∩ s := by simp [hpair]
    have hj : j ∈ block k ∩ s := by simp [hpair]
    obtain ⟨hik,his⟩ := mem_inter.mp hi
    have hjl : j ∈ leaves k := by
      rcases mem_insert.mp (mem_inter.mp hj).1 with heq|hl
      · have hroot := mem_range.mp (data k).2.1
        rcases mem_insert.mp hik with he'|hil
        · omega
        have := (data k).2.2.1 i hil
        omega
      exact hl
    have htail := tail_of_pair ht hlt (leaf_mem hjl)
    rcases mem_insert.mp hik with rfl|hil
    · exact Or.inr (Or.inr ⟨k,j,hjl,ht,htail,
        center_needs_big h hy (mem_inter.mpr ⟨his,root_mem k⟩)⟩)
    · exact Or.inr (Or.inl ⟨k,i,hil,j,hjl,hlt,ht,htail⟩)
  · have hl : ¬ (s ∩ leafRows).Nonempty := by
      rintro ⟨j,hj⟩
      have h' := mem_inter.mp hj
      exact hb ⟨j,mem_inter.mpr ⟨h'.1,mem_union_right _ h'.2⟩⟩
    exact Or.inl ⟨not_nonempty_iff_eq_empty.mp hb,by rw [tailIndex,dite_eq_right hl]⟩

theorem reduced_card (s : Finset ℕ) (g l : ℕ) :
    (reducedAt s g l).card + (if l ∈ s.erase g then 1 else 0) +
      (if g ∈ s then 1 else 0) = s.card := by
  rw [reducedAt,card_image_of_injective _ (contrast_inj g l),headsAt]
  have hstep (a : Finset ℕ) (b : ℕ) :
      (a.erase b).card + (if b ∈ a then 1 else 0) = a.card := by
    by_cases h : b ∈ a
    · rw [ite_eq_left h]
      exact card_erase_add_one h
    · rw [ite_eq_right h,erase_eq_of_notMem h,Nat.add_zero]
  rw [hstep,hstep]

theorem reduction_nonempty {u : Finset Contrast} (hs : s ⊆ range 175)
    (hy : Residual s y) (hne : s.Nonempty) (red : Reduction y u) : u.Nonempty := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨a,_,he⟩ := red
  by_contra hn
  have hh := he (fun j => if i = j then 1 else 0)
  apply (hy.support i (hs hi)).mp hi
  simpa [not_nonempty_iff_eq_empty.mp hn,hs hi] using hh

end F.PH5Support
end

/- PH5FaceTypes -/
section
/-! Four fixed positions after one erasure. The first three cases hand
the exact remaining contrast columns to the minor checker. The last case
has only two columns, together with the un-erased triangle. -/
namespace F.PH5Support
open Finset

def FaceTri (p : Fin 5) (i j k : ℕ) : Prop :=
  TQuad.adj (mask p i) (mask p j) = true ∧
  TQuad.adj (mask p i) (mask p k) = true ∧
  TQuad.adj (mask p j) (mask p k) = true

structure FaceFree (p : Fin 5) (s : Finset ℕ) (i j k l : ℕ) : Prop where
  form : s = {i,j,k,l}
  free : s ⊆ freeRows
  ordered : i < j ∧ j < k
  triangle : FaceTri p i j k
  columns : reducedAt s 175 175 = {(i,175,175),(j,175,175),(k,175,175),(l,175,175)}

structure FaceBig (p : Fin 5) (s : Finset ℕ) (g i j l : ℕ) : Prop where
  form : s = {g,i,j,l}
  big : g ∈ bigRows
  pool : s ⊆ freeRows ∪ bigRows
  count : 2 ≤ (bigPart s).card
  ordered : g < i ∧ i < j
  triangle : FaceTri p g i j
  columns : reducedAt s g 175 = {contrastAt g 175 i,contrastAt g 175 j,contrastAt g 175 l}

structure FaceLeaf (p : Fin 5) (s : Finset ℕ) (k : Fin 4) (i j u v : ℕ) : Prop where
  form : s = {i,j,u,v}
  left : i ∈ freeRows
  right : j ∈ freeRows
  leaf : u ∈ leaves k
  base : v ∈ leaves k
  ordered : i < j
  triangle : FaceTri p i j u
  columns : reducedAt s 175 v = {(i,175,175),(j,175,175),(u,175,v)}

inductive FaceRest (p : Fin 5) (s : Finset ℕ) : Prop
  | cglf {k : Fin 4} {g i u : ℕ} (form : s = {g,i,root k,u})
      (big : g ∈ bigRows) (free : i ∈ freeRows) (leaf : u ∈ leaves k)
      (triangle : FaceTri p g i (root k) ∨ FaceTri p g i u)
      (columns : reducedAt s g u = {(i,175,175),(root k,u,g)}) : FaceRest p s
  | cggl {k : Fin 4} {g i u : ℕ} (form : s = {g,i,root k,u})
      (big : g ∈ bigRows) (other : i ∈ bigRows) (leaf : u ∈ leaves k) (ordered : g < i)
      (triangle : FaceTri p g i (root k) ∨ FaceTri p g i u)
      (columns : reducedAt s g u = {(i,175,g),(root k,u,g)}) : FaceRest p s
  | ggll {k : Fin 4} {g i u v : ℕ} (form : s = {g,i,u,v})
      (big : g ∈ bigRows) (other : i ∈ bigRows) (leaf : u ∈ leaves k)
      (base : v ∈ leaves k) (ordered : g < i) (triangle : FaceTri p g i u)
      (columns : reducedAt s g v = {(i,175,g),(u,175,v)}) : FaceRest p s

end F.PH5Support
end

/- PH5SupportReject -/
section
/-! A nonzero minor rules out every nonempty support covered by its
    columns.  The rows are arbitrary integer coordinates annihilating y,
    so identities involving complementary rows are permitted as well. -/
namespace F.PH5Support
open Finset Packed

def rowGood (y : ℕ → ℝ) (f : ℕ → ℤ) : Prop :=
  ∑ i ∈ range 175, (f i : ℝ) * y i = 0

inductive Minor (y : ℕ → ℝ) (u : Finset Contrast) : Prop
  | one {a : Contrast} {f : ℕ → ℤ} (hc : u ⊆ {a}) (hf : rowGood y f)
      (hd : eval f a ≠ 0) : Minor y u
  | two {a b : Contrast} {f h : ℕ → ℤ} (hc : u ⊆ {a,b})
      (hf : rowGood y f) (hh : rowGood y h)
      (hd : det2 (eval f a) (eval h a) (eval f b) (eval h b) ≠ 0) : Minor y u
  | three {a b c : Contrast} {f h j : ℕ → ℤ} (hc : u ⊆ {a,b,c})
      (hf : rowGood y f) (hh : rowGood y h) (hj : rowGood y j)
      (hd : det3 (eval f a) (eval h a) (eval j a)
        (eval f b) (eval h b) (eval j b)
        (eval f c) (eval h c) (eval j c) ≠ 0) : Minor y u
  | four {a b c d : Contrast} {f h j k : ℕ → ℤ} (hc : u ⊆ {a,b,c,d})
      (hf : rowGood y f) (hh : rowGood y h) (hj : rowGood y j) (hk : rowGood y k)
      (hd : det4 (eval f a) (eval h a) (eval j a) (eval k a)
        (eval f b) (eval h b) (eval j b) (eval k b)
        (eval f c) (eval h c) (eval j c) (eval k c)
        (eval f d) (eval h d) (eval j d) (eval k d) ≠ 0) : Minor y u

namespace Minor
variable {y : ℕ → ℝ} {u v : Finset Contrast} {a : Contrast} {w : Contrast → ℝ}

private noncomputable def weight (u : Finset Contrast) (w : Contrast → ℝ) (a : Contrast) : ℝ :=
  if a ∈ u then w a else 0

private theorem peel (u : Finset Contrast) (a : Contrast) (f : ℕ → ℤ) (w : Contrast → ℝ) :
    ∑ r ∈ u, (eval f r : ℝ) * w r =
      (eval f a : ℝ) * weight u w a + ∑ r ∈ u.erase a, (eval f r : ℝ) * w r := by
  by_cases h : a ∈ u
  · rw [weight,ite_eq_left h]
    exact (add_sum_erase u (fun r => (eval f r : ℝ) * w r) h).symm
  · rw [weight,ite_eq_right h,erase_eq_of_notMem h,mul_zero,zero_add]

private theorem drop_head (h : u ⊆ insert a v) : u.erase a ⊆ v := by
  intro r hr
  obtain ⟨hne,hm⟩ := mem_erase.mp hr
  exact (mem_insert.mp (h hm)).resolve_left hne

private theorem drop_last (h : u ⊆ {a}) : u.erase a = ∅ := by
  apply eq_empty_of_forall_notMem
  intro r hr
  obtain ⟨hne,hm⟩ := mem_erase.mp hr
  exact hne (mem_singleton.mp (h hm))

private theorem keep (hw : ∀ r ∈ u, w r ≠ 0) (he : v = u)
    (hz : weight v w a = 0) : v.erase a = u := by
  subst v
  apply erase_eq_of_notMem
  intro ha
  rw [weight,ite_eq_left ha] at hz
  exact hw a ha hz

theorem mono (h : Minor y u) (hv : v ⊆ u) : Minor y v := by
  cases h with
  | one hc hf hd => exact .one (hv.trans hc) hf hd
  | two hc hf hh hd => exact .two (hv.trans hc) hf hh hd
  | three hc hf hh hj hd => exact .three (hv.trans hc) hf hh hj hd
  | four hc hf hh hj hk hd => exact .four (hv.trans hc) hf hh hj hk hd

theorem impossible (h : Minor y u) (hu : u.Nonempty) (red : Reduction y u) : False := by
  obtain ⟨w,hw,he⟩ := red
  have hz (f : ℕ → ℤ) (hf : rowGood y f) : ∑ r ∈ u, (eval f r : ℝ) * w r = 0 :=
    (he f).symm.trans hf
  cases h with
  | @one a f hc hf hd =>
    have hem := drop_last hc
    have hsum := hz f hf
    rw [peel u a,hem,sum_empty,add_zero] at hsum
    have hn : (eval f a : ℝ) ≠ 0 := by exact_mod_cast hd
    have ha := (mul_eq_zero.mp hsum).resolve_left hn
    exact hu.ne_empty ((keep hw rfl ha).symm.trans hem)
  | @two a b f h hc hf hh hd =>
    have hem := drop_last (drop_head hc)
    have eqn (z : ℕ → ℤ) (hZ : rowGood y z) :
        (eval z a : ℝ) * weight u w a +
        (eval z b : ℝ) * weight (u.erase a) w b = 0 := by
      have hsum := hz z hZ
      rwa [peel u a,peel _ b,hem,sum_empty,add_zero] at hsum
    obtain ⟨ha,hb⟩ := solve2 (eqn f hf) (eqn h hh) hd
    exact hu.ne_empty ((keep hw (keep hw rfl ha) hb).symm.trans hem)
  | @three a b c f h j hc hf hh hj hd =>
    have hem := drop_last (drop_head (drop_head hc))
    have eqn (z : ℕ → ℤ) (hZ : rowGood y z) :
        (eval z a : ℝ) * weight u w a +
        (eval z b : ℝ) * weight (u.erase a) w b +
        (eval z c : ℝ) * weight ((u.erase a).erase b) w c = 0 := by
      have hsum := hz z hZ
      rwa [peel u a,peel _ b,peel _ c,hem,sum_empty,add_zero,← add_assoc] at hsum
    obtain ⟨ha,hb,hc'⟩ := solve3 (eqn f hf) (eqn h hh) (eqn j hj) hd
    exact hu.ne_empty ((keep hw (keep hw (keep hw rfl ha) hb) hc').symm.trans hem)
  | @four a b c d f h j k hc hf hh hj hk hd =>
    have hem := drop_last (drop_head (drop_head (drop_head hc)))
    have eqn (z : ℕ → ℤ) (hZ : rowGood y z) :
        (eval z a : ℝ) * weight u w a +
        (eval z b : ℝ) * weight (u.erase a) w b +
        (eval z c : ℝ) * weight ((u.erase a).erase b) w c +
        (eval z d : ℝ) * weight (((u.erase a).erase b).erase c) w d = 0 := by
      have hsum := hz z hZ
      rwa [peel u a,peel _ b,peel _ c,peel _ d,hem,sum_empty,add_zero,
        ← add_assoc,← add_assoc] at hsum
    obtain ⟨ha,hb,hc',hd'⟩ := solve4 (eqn f hf) (eqn h hh) (eqn j hj) (eqn k hk) hd
    exact hu.ne_empty ((keep hw (keep hw (keep hw (keep hw rfl ha) hb) hc') hd').symm.trans hem)

end Minor

theorem reject_of_minors {p : Fin 5} {q : Finset ℕ} {c : ℕ → ℕ → ℤ}
    (cert : ∀ s t : Finset ℕ, Pattern p q s t → s.Nonempty → (s ∩ range 26).card ≠ 1 →
      ∀ y : ℕ → ℝ, Residual s y → (∀ x ∈ q, x ∉ t → rowGood y (c x)) →
        ∃ g l, (g = 175 ∨ g ∈ bigRows) ∧ (l = 175 ∨ l ∈ leafRows) ∧
          Minor y (reducedAt s g l)) :
    Reject p q c := by
  intro s t h y hy hrows
  by_contra hn
  have hs := nonempty_iff_ne_empty.mpr hn
  obtain ⟨g,l,hg,hl,hminor⟩ := cert s t h hs (large_not_one hy) y hy hrows
  have red := reduce_at h.fixed hy hg hl
  exact hminor.impossible (reduction_nonempty h.fixed hy hs red) red

end F.PH5Support
end

/- PH5SupportSmall -/
section
/-! Nonempty fixed supports of size at most three.  Each alternative lists
    the actual indices, not just the number of rows of each class. -/
namespace F.PH5Support
open Finset

inductive SmallShape (s : Finset ℕ) : Prop
  | f {i : ℕ} (hi : i ∈ freeRows) (he : s = {i})
  | ff {i j : ℕ} (hi : i ∈ freeRows) (hj : j ∈ freeRows)
      (hij : i ≠ j) (he : s = {i,j})
  | gg {i j : ℕ} (hi : i ∈ bigRows) (hj : j ∈ bigRows)
      (hij : i ≠ j) (he : s = {i,j})
  | ll {b : Fin 4} {i j : ℕ} (hi : i ∈ leaves b) (hj : j ∈ leaves b)
      (hij : i ≠ j) (he : s = {i,j})
  | fff {i j k : ℕ} (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hk : k ∈ freeRows)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (he : s = {i,j,k})
  | fgg {i j k : ℕ} (hi : i ∈ freeRows) (hj : j ∈ bigRows) (hk : k ∈ bigRows)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (he : s = {i,j,k})
  | ggg {i j k : ℕ} (hi : i ∈ bigRows) (hj : j ∈ bigRows) (hk : k ∈ bigRows)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (he : s = {i,j,k})
  | cgl {b : Fin 4} {g l : ℕ} (hg : g ∈ bigRows) (hl : l ∈ leaves b)
      (he : s = {root b,g,l})
  | fll {b : Fin 4} {i j k : ℕ} (hi : i ∈ freeRows) (hj : j ∈ leaves b)
      (hk : k ∈ leaves b) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (he : s = {i,j,k})

variable {p : Fin 5} {q s t : Finset ℕ} {y : ℕ → ℝ} {i j k g l : ℕ} {b : Fin 4}

private theorem pair_or_triple (hsize : s.card ≤ 3) (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) :
    s = {i,j} ∨ ∃ a ∈ s, a ≠ i ∧ a ≠ j ∧ s = {a,i,j} := by
  have hs : {i,j} ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  by_cases h : s ⊆ {i,j}
  · exact Or.inl (Subset.antisymm h hs)
  obtain ⟨a,ha,hn⟩ := not_subset.mp h
  have hcard : ({a,i,j} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem hn,card_pair hne]
  rw [mem_insert,mem_singleton,not_or] at hn
  exact Or.inr ⟨a,ha,hn.1,hn.2,
    (eq_of_subset_of_card_le (insert_subset ha hs) (hcard.symm ▸ hsize)).symm⟩

private theorem free_only (h : s ⊆ freeRows) (hne : s.Nonempty) (hsize : s.card ≤ 3) :
    SmallShape s := by
  have hpos := card_pos.mpr hne
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with h1|h2|h3
  · obtain ⟨i,he⟩ := card_eq_one.mp h1
    exact .f (h (by simp [he] : i ∈ s)) he
  · obtain ⟨i,j,hij,he⟩ := card_eq_two.mp h2
    exact .ff (h (by simp [he] : i ∈ s)) (h (by simp [he] : j ∈ s)) hij he
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := card_eq_three.mp h3
  exact .fff (h (by simp [he] : i ∈ s)) (h (by simp [he] : j ∈ s))
    (h (by simp [he] : k ∈ s)) hij hik hjk he

private theorem unblocked_small (h : Pattern p q s t) (hne : s.Nonempty)
    (hsize : s.card ≤ 3) (hy : Residual s y) (hno : blockPart s = ∅) : SmallShape s := by
  have types (a : ℕ) (ha : a ∈ s) : a ∈ freeRows ∨ a ∈ bigRows :=
    unblocked_type ha h.fixed (by simp [hno])
  have large (a : ℕ) (ha : a ∈ s ∩ range 26) : a ∈ bigRows := by
    obtain ⟨has,hal⟩ := mem_inter.mp ha
    exact (types a has).resolve_left fun hf => (mem_sdiff.mp hf).2 (mem_union_left _ hal)
  have hne1 := large_not_one hy
  have hle := (card_le_card (show s ∩ range 26 ⊆ s from inter_subset_left)).trans hsize
  have hcases : (s ∩ range 26).card = 0 ∨ (s ∩ range 26).card = 2 ∨
      (s ∩ range 26).card = 3 := by omega
  rcases hcases with h0|h2|h3
  · apply free_only _ hne hsize
    intro a ha
    apply (types a ha).resolve_right
    intro hb
    have hm : a ∈ s ∩ range 26 := mem_inter.mpr ⟨ha,(mem_sdiff.mp hb).1⟩
    rw [card_eq_zero.mp h0] at hm
    exact notMem_empty _ hm
  · obtain ⟨j,k,hjk,he⟩ := card_eq_two.mp h2
    have hj : j ∈ s ∩ range 26 := by simp [he]
    have hk : k ∈ s ∩ range 26 := by simp [he]
    rcases pair_or_triple hsize (mem_inter.mp hj).1 (mem_inter.mp hk).1 hjk with
      heq|⟨i,hi,hij,hik,heq⟩
    · exact .gg (large j hj) (large k hk) hjk heq
    have hf : i ∈ freeRows := by
      apply (types i hi).resolve_right
      intro hb
      have hm : i ∈ s ∩ range 26 := mem_inter.mpr ⟨hi,(mem_sdiff.mp hb).1⟩
      rw [he,mem_insert,mem_singleton] at hm
      exact hm.elim hij hik
    exact .fgg hf (large j hj) (large k hk) hij hik hjk heq
  · have hh : s ∩ range 26 = s := eq_of_subset_of_card_le inter_subset_left
      (show s.card ≤ (s ∩ range 26).card by omega)
    obtain ⟨i,j,k,hij,hik,hjk,he⟩ := card_eq_three.mp h3
    exact .ggg (large i (by simp [he])) (large j (by simp [he])) (large k (by simp [he]))
      hij hik hjk (hh.symm.trans he)

theorem small_shape (h : Pattern p q s t) (hn : s.Nonempty) (hk : s.card ≤ 3)
    (hy : Residual s y) : SmallShape s := by
  rcases support_types h hy with ⟨hno,_⟩ | ⟨b,j,hj,k,hl,hjk,he,_⟩ |
      ⟨b,l,hl,he,_,g,hg⟩
  · exact unblocked_small h hn hk hy hno
  · have hjs : j ∈ s := (mem_inter.mp (show j ∈ blockPart s by simp [he])).1
    have hks : k ∈ s := (mem_inter.mp (show k ∈ blockPart s by simp [he])).1
    rcases pair_or_triple hk hjs hks hjk.ne with heq|⟨i,hi,hij,hik,heq⟩
    · exact .ll hj hl hjk.ne heq
    have hf : i ∈ freeRows := by
      apply (unblocked_type hi h.fixed (by simp [he,hij,hik])).resolve_right
      intro hb
      have hil := (mem_sdiff.mp hb).1
      have hjl : j ∉ range 26 := fun hm => (leaf_above (leaf_mem hj)).not_gt (mem_range.mp hm)
      have hkl : k ∉ range 26 := fun hm => (leaf_above (leaf_mem hl)).not_gt (mem_range.mp hm)
      have he' : s ∩ range 26 = {i} := by
        ext a
        rw [heq,mem_inter,mem_insert,mem_insert,mem_singleton,mem_singleton]
        grind
      exact large_not_one hy (by rw [he',card_singleton])
    exact .fll hf hj hl hij hik hjk.ne heq
  · obtain ⟨hgs,hgb⟩ := mem_inter.mp hg
    have hcs : root b ∈ s := (mem_inter.mp (show root b ∈ blockPart s by simp [he])).1
    have hls : l ∈ s := (mem_inter.mp (show l ∈ blockPart s by simp [he])).1
    have hcg : root b ≠ g := fun e => (mem_sdiff.mp hgb).2 (e ▸ root_mem b)
    have hcl := (lt_of_lt_of_le (root_below (root_mem b)) (leaf_above (leaf_mem hl))).ne
    have hgl := (lt_of_lt_of_le (mem_range.mp (mem_sdiff.mp hgb).1)
      (leaf_above (leaf_mem hl))).ne
    have hsub : {root b,g,l} ⊆ s := insert_subset hcs (insert_subset hgs (singleton_subset_iff.mpr hls))
    have hnmem : root b ∉ ({g,l} : Finset ℕ) := by simp [hcg,hcl]
    have hcard : ({root b,g,l} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem hnmem,card_pair hgl]
    exact .cgl hgb hl (eq_of_subset_of_card_le hsub (hcard.symm ▸ hk)).symm

private theorem free_ne (hi : i ∈ freeRows) : i ≠ 175 :=
  (mem_range.mp (mem_sdiff.mp hi).1).ne
private theorem big_ne (hi : i ∈ bigRows) : i ≠ 175 :=
  ((mem_range.mp (mem_sdiff.mp hi).1).trans (by decide : 26 < 175)).ne
private theorem leaf_ne (hi : i ∈ leaves b) : i ≠ 175 :=
  (mem_range.mp (leaf_sub (leaf_mem hi))).ne

theorem columns_f (hi : i ∈ freeRows) :
    reducedAt {i} 175 175 = {(i,175,175)} := by
  have he : headsAt {i} 175 175 = {i} := by
    have := free_ne hi
    ext
    simp only [headsAt,mem_erase,mem_singleton]
    grind
  rw [reducedAt,he,image_singleton,contrast_free _ _ hi]

theorem columns_ff (hi : i ∈ freeRows) (hj : j ∈ freeRows) :
    reducedAt {i,j} 175 175 = {(i,175,175),(j,175,175)} := by
  have he : headsAt {i,j} 175 175 = {i,j} := by
    have := free_ne hi
    have := free_ne hj
    ext
    simp only [headsAt,mem_erase,mem_insert,mem_singleton]
    grind
  rw [reducedAt,he,image_insert,image_singleton,contrast_free _ _ hi,contrast_free _ _ hj]

theorem columns_gg (hj : j ∈ bigRows) (hij : i ≠ j) :
    reducedAt {i,j} i 175 = {(j,175,i)} := by
  have he : headsAt {i,j} i 175 = {j} := by
    have := big_ne hj
    ext
    simp only [headsAt,mem_erase,mem_insert,mem_singleton]
    grind
  rw [reducedAt,he,image_singleton,contrast_big _ _ hj]

theorem columns_ll (hi : i ∈ leaves b) (hij : i ≠ j) :
    reducedAt {i,j} 175 j = {(i,175,j)} := by
  have he : headsAt {i,j} 175 j = {i} := by
    have := leaf_ne hi
    ext
    simp only [headsAt,mem_erase,mem_insert,mem_singleton]
    grind
  rw [reducedAt,he,image_singleton,contrast_leaf _ _ (leaf_mem hi)]

theorem columns_fff (hi : i ∈ freeRows) (hj : j ∈ freeRows) (hk : k ∈ freeRows) :
    reducedAt {i,j,k} 175 175 = {(i,175,175),(j,175,175),(k,175,175)} := by
  have he : headsAt {i,j,k} 175 175 = {i,j,k} := by
    have := free_ne hi
    have := free_ne hj
    have := free_ne hk
    ext
    simp only [headsAt,mem_erase,mem_insert,mem_singleton]
    grind
  rw [reducedAt,he,image_insert,image_insert,image_singleton,
    contrast_free _ _ hi,contrast_free _ _ hj,contrast_free _ _ hk]

theorem columns_fgg (hi : i ∈ freeRows) (hk : k ∈ bigRows) (hij : i ≠ j) (hjk : j ≠ k) :
    reducedAt {i,j,k} j 175 = {(i,175,175),(k,175,j)} := by
  have he : headsAt {i,j,k} j 175 = {i,k} := by
    have := free_ne hi
    have := big_ne hk
    ext
    simp only [headsAt,mem_erase,mem_insert,mem_singleton]
    grind
  rw [reducedAt,he,image_insert,image_singleton,contrast_free _ _ hi,contrast_big _ _ hk]

theorem columns_ggg (hj : j ∈ bigRows) (hk : k ∈ bigRows) (hij : i ≠ j) (hik : i ≠ k) :
    reducedAt {i,j,k} i 175 = {(j,175,i),(k,175,i)} := by
  have he : headsAt {i,j,k} i 175 = {j,k} := by
    have := big_ne hj
    have := big_ne hk
    ext
    simp only [headsAt,mem_erase,mem_insert,mem_singleton]
    grind
  rw [reducedAt,he,image_insert,image_singleton,contrast_big _ _ hj,contrast_big _ _ hk]

theorem columns_cgl (hg : g ∈ bigRows) (hl : l ∈ leaves b) :
    reducedAt {root b,g,l} g l = {(root b,l,g)} := by
  have he : headsAt {root b,g,l} g l = {root b} := by
    have hcg : root b ≠ g := fun e => (mem_sdiff.mp hg).2 (e ▸ root_mem b)
    have hcl := (lt_of_lt_of_le (root_below (root_mem b)) (leaf_above (leaf_mem hl))).ne
    ext
    simp only [headsAt,mem_erase,mem_insert,mem_singleton]
    grind
  rw [reducedAt,he,image_singleton,contrast_root _ _ (root_mem b)]

theorem columns_fll (hi : i ∈ freeRows) (hj : j ∈ leaves b) (hik : i ≠ k) (hjk : j ≠ k) :
    reducedAt {i,j,k} 175 k = {(i,175,175),(j,175,k)} := by
  have he : headsAt {i,j,k} 175 k = {i,j} := by
    have := free_ne hi
    have := leaf_ne hj
    ext
    simp only [headsAt,mem_erase,mem_insert,mem_singleton]
    grind
  rw [reducedAt,he,image_insert,image_singleton,contrast_free _ _ hi,contrast_leaf _ _ (leaf_mem hj)]

end F.PH5Support
end

/- PH5Faces -/
section
/-! Classify four fixed positions by the active block. At most one index
can be erased. A pair in the same block is never adjacent, so in the
blocked cases it determines which two positions remain in the triangle. -/
namespace F.PH5Support
open Finset

namespace Faces
variable {p : Fin 5} {q s t : Finset ℕ} {i j u v : ℕ}

theorem sorted_two (hc : s.card = 2) : ∃ i j : ℕ, i < j ∧ s = {i,j} := by
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,he⟩
  exact ⟨j,i,h,he.trans (pair_comm i j)⟩

theorem sorted_three (hc : s.card = 3) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ s = {i,j,k} := by
  have ne : s.Nonempty := card_pos.mp (by omega)
  let i := s.min' ne
  have hi : i ∈ s := min'_mem _ _
  have two : (s.erase i).card = 2 := by rw [card_erase_of_mem hi,hc]
  obtain ⟨j,k,hjk,he⟩ := sorted_two two
  have hjs : j ∈ s.erase i := by rw [he]; exact mem_insert_self _ _
  obtain ⟨hji,hj⟩ := mem_erase.mp hjs
  exact ⟨i,j,k,lt_of_le_of_ne (min'_le s j hj) (Ne.symm hji),hjk,
    (insert_erase hi).symm.trans (congrArg (insert i) he)⟩

def adjacentExcept (p : Fin 5) (s : Finset ℕ) (e : ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ e → j ≠ e → i ≠ j →
    TQuad.adj (mask p i) (mask p j) = true

theorem clique (h : Pattern p q s t) : ∃ e, adjacentExcept p s e := by
  obtain ⟨e,he⟩ := h.clique
  refine ⟨e,?_⟩
  intro a ha b hb na nb ab
  have adj := he a (mem_union_left _ ha) b (mem_union_left _ hb) na nb ab
  simpa only [atMask,ite_eq_left (mem_range.mp (h.fixed ha)),
    ite_eq_left (mem_range.mp (h.fixed hb))] using adj

theorem triangle (h : Pattern p q s t) (hc : s.card = 4) :
    ∃ i j k l : ℕ, s = {i,j,k,l} ∧ i < j ∧ j < k ∧ FaceTri p i j k := by
  obtain ⟨e,adj⟩ := clique h
  obtain ⟨l,hl,he⟩ : ∃ l ∈ s, ∀ a ∈ s.erase l, a ≠ e := by
    by_cases hm : e ∈ s
    · exact ⟨e,hm,fun _ ha => (mem_erase.mp ha).1⟩
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨l,hl,fun _ ha eq => hm (eq ▸ (mem_erase.mp ha).2)⟩
  obtain ⟨i,j,k,hij,hjk,heq⟩ := sorted_three
    (show (s.erase l).card = 3 by rw [card_erase_of_mem hl,hc])
  have hi : i ∈ s.erase l := by simp [heq]
  have hj : j ∈ s.erase l := by simp [heq]
  have hk : k ∈ s.erase l := by simp [heq]
  have ok {a b : ℕ} (ha : a ∈ s.erase l) (hb : b ∈ s.erase l) (lt : a < b) :=
    adj a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 (he a ha) (he b hb) lt.ne
  refine ⟨i,j,k,l,?_,hij,hjk,ok hi hj hij,ok hi hk (hij.trans hjk),ok hj hk hjk⟩
  rw [←insert_erase hl,heq,insert_comm l i,insert_comm l j,pair_comm l k]

theorem outside175 (h : Pattern p q s t) : 175 ∉ s :=
  fun hi => (lt_irrefl 175) (mem_range.mp (h.fixed hi))

theorem drop_first (hc : s.card = 4) (he : s = {i,j,u,v}) :
    s.erase i = {j,u,v} := by
  have hi : i ∈ s := by simp [he]
  refine eq_of_subset_of_card_le (by rw [he]; exact erase_insert_subset _ _) ?_
  rw [card_erase_of_mem hi,hc]
  have h₁ := card_insert_le j ({u,v} : Finset ℕ)
  have h₂ := card_insert_le u ({v} : Finset ℕ)
  rw [card_singleton] at h₂
  omega

theorem drop_last (hc : s.card = 4) (he : s = {i,j,u,v}) :
    s.erase v = {i,j,u} := by
  refine drop_first hc ?_
  rw [insert_comm v i,insert_comm v j,pair_comm v u,he]

theorem two_columns (hc : s.card = 4) (he : s = {i,j,u,v}) :
    reducedAt s i v = {contrastAt i v j,contrastAt i v u} := by
  have hi : i ∈ s := by simp [he]
  have hv : v ∈ s.erase i := by rw [drop_first hc he]; simp
  have he' : s.erase i = {v,j,u} := by
    rw [drop_first hc he,insert_comm v j,pair_comm v u]
  have eq : (s.erase i).erase v = {j,u} := by
    refine eq_of_subset_of_card_le (by rw [he']; exact erase_insert_subset _ _) ?_
    rw [card_erase_of_mem hv,card_erase_of_mem hi,hc]
    have h₁ := card_insert_le j ({u} : Finset ℕ)
    rw [card_singleton] at h₁
    omega
  simp only [reducedAt,headsAt,eq,image_insert,image_singleton]

theorem high (hi : i ∈ freeRows) : i ∉ range 26 :=
  fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)

theorem unblocked (h : Pattern p q s t) (hc : s.card = 4)
    (hn : (s ∩ range 26).card ≠ 1) (hb : ¬(blockPart s).Nonempty) :
    (∃ i j k l, FaceFree p s i j k l) ∨ (∃ g i j l, FaceBig p s g i j l) := by
  obtain ⟨i,j,k,l,he,hij,hjk,tri⟩ := triangle h hc
  have hi : i ∈ s := by simp [he]
  have hj : j ∈ s := by simp [he]
  have hk : k ∈ s := by simp [he]
  have hl : l ∈ s := by simp [he]
  have all : s ⊆ freeRows ∪ bigRows :=
    fun a ha => mem_union.mpr (unblocked_type ha h.fixed (fun e => hb ⟨a,e⟩))
  have big_of {a : ℕ} (ha : a ∈ s) (hlt : a ∈ range 26) : a ∈ bigRows :=
    (mem_union.mp (all ha)).resolve_left (fun k => high k hlt)
  have eq : bigPart s = s ∩ range 26 := by
    ext a
    simp only [bigPart,mem_inter]
    exact ⟨fun v => ⟨v.1,(mem_sdiff.mp v.2).1⟩,fun v => ⟨v.1,big_of v.1 v.2⟩⟩
  by_cases ne : (bigPart s).Nonempty
  · right
    have lower : 2 ≤ (bigPart s).card := by
      rw [←eq] at hn
      have := card_pos.mpr ne
      omega
    have big : i ∈ bigRows := by
      apply big_of hi
      by_contra hh
      have n := mem_range.not.mp hh
      have sub : bigPart s ⊆ {l} := by
        intro a ha
        rw [eq] at ha
        obtain ⟨hma,hta⟩ := mem_inter.mp ha
        rw [he,mem_insert,mem_insert,mem_insert,mem_singleton] at hma
        rw [mem_range] at hta
        rw [mem_singleton]
        omega
      have ub := card_le_card sub
      rw [card_singleton] at ub
      omega
    refine ⟨i,j,k,l,he,big,all,lower,⟨hij,hjk⟩,tri,?_⟩
    have none : 175 ∉ s.erase i := fun e => outside175 h (mem_erase.mp e).2
    rw [reducedAt,headsAt,erase_eq_of_notMem none,drop_first hc he]
    simp only [image_insert,image_singleton]
  left
  have free : s ⊆ freeRows := fun a ha =>
    (mem_union.mp (all ha)).resolve_right (fun hm => ne ⟨a,mem_inter.mpr ⟨ha,hm⟩⟩)
  refine ⟨i,j,k,l,he,free,⟨hij,hjk⟩,tri,?_⟩
  rw [reducedAt,headsAt,erase_eq_of_notMem (outside175 h),erase_eq_of_notMem (outside175 h),he]
  simp only [image_insert,image_singleton,contrast_free _ _ (free hi),
    contrast_free _ _ (free hj),contrast_free _ _ (free hk),contrast_free _ _ (free hl)]

end Faces
end F.PH5Support


namespace F.PH5Support
open Finset
namespace Faces
variable {p : Fin 5} {q s t : Finset ℕ} {k : Fin 4} {i j u v : ℕ}

theorem block_pair (h : Pattern p q s t) (hc : s.card = 4) (hb : (blockPart s).Nonempty) :
    ∃ (k : Fin 4) (i j u v : ℕ), i < j ∧ u < v ∧
      i ∈ s \ blockPart s ∧ j ∈ s \ blockPart s ∧
      u ∈ block k ∧ v ∈ leaves k ∧ s = {i,j,u,v} := by
  obtain ⟨a,ha⟩ := hb
  obtain ⟨k,hak⟩ := blockPart_mem.mp ha
  have hpos : 0 < (block k ∩ s).card := card_pos.mpr ⟨a,hak⟩
  have two := (h.counts k).resolve_left hpos.ne'
  obtain ⟨u,v,lt,he⟩ := sorted_two two
  have hu : u ∈ block k := (mem_inter.mp (show u ∈ block k ∩ s by simp [he])).1
  have hv : v ∈ leaves k := by
    have hm : v ∈ block k := (mem_inter.mp (show v ∈ block k ∩ s by simp [he])).1
    rcases mem_insert.mp hm with e|hl
    · have hr := mem_range.mp (data k).2.1
      rcases mem_insert.mp hu with f|hlu
      · omega
      have := (data k).2.2.1 _ hlu
      omega
    exact hl
  have proj := one_active_block h hak
  have sub : blockPart s ⊆ s := inter_subset_left
  have hrest : (s \ blockPart s).card = 2 := by
    rw [card_sdiff_of_subset sub,hc,proj,two]
  obtain ⟨i,j,hij,eq⟩ := sorted_two hrest
  refine ⟨k,i,j,u,v,hij,lt,by simp [eq],by simp [eq],hu,hv,?_⟩
  calc
    s = (s \ blockPart s) ∪ blockPart s := (sdiff_union_of_subset sub).symm
    _ = {i,j,u,v} := by
      rw [eq,proj,he]
      ext a
      simp only [mem_union,mem_insert,mem_singleton,or_assoc]

theorem block_triangle (h : Pattern p q s t) (hij : i < j) (huv : u < v)
    (hi : i ∈ s \ blockPart s) (hj : j ∈ s \ blockPart s)
    (hu : u ∈ block k) (hv : v ∈ block k) (he : s = {i,j,u,v}) :
    FaceTri p i j u ∨ FaceTri p i j v := by
  have us : u ∈ s := by simp [he]
  have vs : v ∈ s := by simp [he]
  have ub : u ∈ blockPart s := blockPart_mem.mpr ⟨k,mem_inter.mpr ⟨hu,us⟩⟩
  have vb : v ∈ blockPart s := blockPart_mem.mpr ⟨k,mem_inter.mpr ⟨hv,vs⟩⟩
  obtain ⟨is',in'⟩ := mem_sdiff.mp hi
  obtain ⟨js,jn⟩ := mem_sdiff.mp hj
  have iu : i ≠ u := fun e => in' (e.symm ▸ ub)
  have iv : i ≠ v := fun e => in' (e.symm ▸ vb)
  have ju : j ≠ u := fun e => jn (e.symm ▸ ub)
  have jv : j ≠ v := fun e => jn (e.symm ▸ vb)
  obtain ⟨e,adj⟩ := clique h
  by_cases eu : e = u
  · subst e
    exact .inr ⟨adj i is' j js iu ju hij.ne,adj i is' v vs iu huv.ne' iv,
      adj j js v vs ju huv.ne' jv⟩
  have ev : e = v := by
    by_contra hn
    have yes := adj u us v vs (Ne.symm eu) (Ne.symm hn) huv.ne
    rw [separated p k u hu v hv] at yes
    contradiction
  subst e
  exact .inl ⟨adj i is' j js iv jv hij.ne,adj i is' u us iv huv.ne iu,
    adj j js u us jv huv.ne ju⟩

theorem ordered_types (hs : s ⊆ range 175) (hij : i < j)
    (hi : i ∈ s \ blockPart s) (hj : j ∈ s \ blockPart s) :
    (i ∈ freeRows ∧ j ∈ freeRows) ∨ (i ∈ bigRows ∧ j ∈ freeRows) ∨
    (i ∈ bigRows ∧ j ∈ bigRows) := by
  obtain ⟨im,hin⟩ := mem_sdiff.mp hi
  obtain ⟨jm,hjn⟩ := mem_sdiff.mp hj
  rcases unblocked_type im hs hin with fi|bi <;> rcases unblocked_type jm hs hjn with fj|bj
  · exact .inl ⟨fi,fj⟩
  · exact (high fi (mem_range.mpr (hij.trans (mem_range.mp (mem_sdiff.mp bj).1)))).elim
  · exact .inr (.inl ⟨bi,fj⟩)
  exact .inr (.inr ⟨bi,bj⟩)

theorem not_single (hn : (s ∩ range 26).card ≠ 1)
    (he : s = {i,j,u,v}) (hi : i ∈ range 26) (hj : j ∉ range 26)
    (hu : u ∉ range 26) (hv : v ∉ range 26) : False := by
  apply hn
  refine card_eq_one.mpr ⟨i,?_⟩
  ext a
  rw [mem_inter,he,mem_insert,mem_insert,mem_insert,mem_singleton,mem_singleton]
  constructor
  · rintro ⟨rfl|rfl|rfl|rfl,ha⟩
    · rfl
    · exact (hj ha).elim
    · exact (hu ha).elim
    exact (hv ha).elim
  rintro rfl
  exact ⟨.inl rfl,hi⟩

theorem leaf_case (h : Pattern p q s t) (hc : s.card = 4)
    (he : s = {i,j,u,v}) (hi : i ∈ freeRows) (hj : j ∈ freeRows)
    (hu : u ∈ leaves k) (hv : v ∈ leaves k) (lt : i < j)
    (tri : FaceTri p i j u) : FaceLeaf p s k i j u v := by
  refine ⟨he,hi,hj,hu,hv,lt,tri,?_⟩
  rw [reducedAt,headsAt,erase_eq_of_notMem (outside175 h),drop_last hc he]
  simp only [image_insert,image_singleton,contrast_free _ _ hi,
    contrast_free _ _ hj,contrast_leaf _ _ (leaf_mem hu)]

theorem blocked (h : Pattern p q s t) (hc : s.card = 4)
    (hn : (s ∩ range 26).card ≠ 1) (hb : (blockPart s).Nonempty) :
    (∃ k : Fin 4, ∃ i j u v, FaceLeaf p s k i j u v) ∨ FaceRest p s := by
  obtain ⟨k,i,j,u,v,hij,huv,hi,hj,hu,hv,he⟩ := block_pair h hc hb
  have tri := block_triangle h hij huv hi hj hu (mem_insert_of_mem hv) he
  have kind := ordered_types h.fixed hij hi hj
  have highL {a : ℕ} (ha : a ∈ leaves k) : a ∉ range 26 :=
    fun e => ((data k).2.2.1 a ha).not_gt (mem_range.mp e)
  rcases mem_insert.mp hu with hu|hu
  · subst u
    right
    rcases kind with ⟨fi,fj⟩|⟨bi,fj⟩|⟨bi,bj⟩
    · have hs : s = {root k,i,j,v} := by rw [insert_comm (root k) i,insert_comm (root k) j,he]
      exact (not_single hn hs (data k).2.1 (high fi) (high fj) (highL hv)).elim
    · refine .cglf he bi fj hv tri ?_
      rw [two_columns hc he,contrast_free _ _ fj,contrast_root _ _ (root_mem k)]
    · refine .cggl he bi bj hv hij tri ?_
      rw [two_columns hc he,contrast_big _ _ bj,contrast_root _ _ (root_mem k)]
  have swap : s = {i,j,v,u} := by rw [he,pair_comm u v]
  rcases kind with ⟨fi,fj⟩|⟨bi,fj⟩|⟨bi,bj⟩
  · left
    rcases tri with tu|tv
    · exact ⟨k,i,j,u,v,leaf_case h hc he fi fj hu hv hij tu⟩
    exact ⟨k,i,j,v,u,leaf_case h hc swap fi fj hv hu hij tv⟩
  · exact (not_single hn he (mem_sdiff.mp bi).1 (high fj) (highL hu) (highL hv)).elim
  right
  rcases tri with tu|tv
  · refine .ggll he bi bj hu hv hij tu ?_
    rw [two_columns hc he,contrast_big _ _ bj,contrast_leaf _ _ (leaf_mem hu)]
  refine .ggll swap bi bj hv hu hij tv ?_
  rw [two_columns hc swap,contrast_big _ _ bj,contrast_leaf _ _ (leaf_mem hv)]

end Faces

theorem faces {p : Fin 5} {q s t : Finset ℕ}
    (h : Pattern p q s t) (hc : s.card = 4) (hn : (s ∩ range 26).card ≠ 1) :
    (∃ i j k l, FaceFree p s i j k l) ∨ (∃ g i j l, FaceBig p s g i j l) ∨
    (∃ k : Fin 4, ∃ i j u v, FaceLeaf p s k i j u v) ∨ FaceRest p s := by
  by_cases hb : (blockPart s).Nonempty
  · exact .inr (.inr (Faces.blocked h hc hn hb))
  rcases Faces.unblocked h hc hn hb with hf|hg
  · exact .inl hf
  exact .inr (.inl hg)

end F.PH5Support
end

/- PH5SupportCases -/
section
namespace F.PH5Support
open Finset

def ChosenMinor (s : Finset ℕ) (y : ℕ → ℝ) : Prop :=
  ∃ g l, (g = 175 ∨ g ∈ bigRows) ∧ (l = 175 ∨ l ∈ leafRows) ∧
    Minor y (reducedAt s g l)

structure SmallCases (s : Finset ℕ) (y : ℕ → ℝ) : Prop where
  f : ∀ i ∈ freeRows, s = {i} → Minor y {(i,175,175)}
  ff : ∀ i ∈ freeRows, ∀ j ∈ freeRows, i ≠ j → s = {i,j} →
    Minor y {(i,175,175),(j,175,175)}
  gg : ∀ i ∈ bigRows, ∀ j ∈ bigRows, i ≠ j → s = {i,j} →
    Minor y {(j,175,i)}
  ll : ∀ b : Fin 4, ∀ i ∈ leaves b, ∀ j ∈ leaves b, i ≠ j → s = {i,j} →
    Minor y {(i,175,j)}
  fff : ∀ i ∈ freeRows, ∀ j ∈ freeRows, ∀ k ∈ freeRows, i ≠ j → i ≠ k → j ≠ k →
    s = {i,j,k} → Minor y {(i,175,175),(j,175,175),(k,175,175)}
  fgg : ∀ i ∈ freeRows, ∀ j ∈ bigRows, ∀ k ∈ bigRows, i ≠ j → i ≠ k → j ≠ k →
    s = {i,j,k} → Minor y {(i,175,175),(k,175,j)}
  ggg : ∀ i ∈ bigRows, ∀ j ∈ bigRows, ∀ k ∈ bigRows, i ≠ j → i ≠ k → j ≠ k →
    s = {i,j,k} → Minor y {(j,175,i),(k,175,i)}
  cgl : ∀ b : Fin 4, ∀ g ∈ bigRows, ∀ l ∈ leaves b, s = {root b,g,l} →
    Minor y {(root b,l,g)}
  fll : ∀ b : Fin 4, ∀ i ∈ freeRows, ∀ j ∈ leaves b, ∀ k ∈ leaves b,
    i ≠ j → i ≠ k → j ≠ k → s = {i,j,k} → Minor y {(i,175,175),(j,175,k)}

theorem SmallShape.minor {s : Finset ℕ} {y : ℕ → ℝ} (h : SmallShape s)
    (cert : SmallCases s y) : ChosenMinor s y := by
  cases h with
  | @f i hi he =>
    refine ⟨175,175,Or.inl rfl,Or.inl rfl,?_⟩
    rw [he,columns_f hi]
    exact cert.f i hi he
  | @ff i j hi hj hij he =>
    refine ⟨175,175,Or.inl rfl,Or.inl rfl,?_⟩
    rw [he,columns_ff hi hj]
    exact cert.ff i hi j hj hij he
  | @gg i j hi hj hij he =>
    refine ⟨i,175,Or.inr hi,Or.inl rfl,?_⟩
    rw [he,columns_gg hj hij]
    exact cert.gg i hi j hj hij he
  | @ll b i j hi hj hij he =>
    refine ⟨175,j,Or.inl rfl,Or.inr (leaf_mem hj),?_⟩
    rw [he,columns_ll hi hij]
    exact cert.ll b i hi j hj hij he
  | @fff i j k hi hj hk hij hik hjk he =>
    refine ⟨175,175,Or.inl rfl,Or.inl rfl,?_⟩
    rw [he,columns_fff hi hj hk]
    exact cert.fff i hi j hj k hk hij hik hjk he
  | @fgg i j k hi hj hk hij hik hjk he =>
    refine ⟨j,175,Or.inr hj,Or.inl rfl,?_⟩
    rw [he,columns_fgg hi hk hij hjk]
    exact cert.fgg i hi j hj k hk hij hik hjk he
  | @ggg i j k hi hj hk hij hik hjk he =>
    refine ⟨i,175,Or.inr hi,Or.inl rfl,?_⟩
    rw [he,columns_ggg hj hk hij hik]
    exact cert.ggg i hi j hj k hk hij hik hjk he
  | @cgl b g l hg hl he =>
    refine ⟨g,l,Or.inr hg,Or.inr (leaf_mem hl),?_⟩
    rw [he,columns_cgl hg hl]
    exact cert.cgl b g hg l hl he
  | @fll b i j k hi hj hk hij hik hjk he =>
    refine ⟨175,k,Or.inl rfl,Or.inr (leaf_mem hk),?_⟩
    rw [he,columns_fll hi hj hik hjk]
    exact cert.fll b i hi j hj k hk hij hik hjk he

theorem reject_by_size {p : Fin 5} {q : Finset ℕ} {c : ℕ → ℕ → ℤ}
    (small : ∀ s t, Pattern p q s t → s.Nonempty → s.card ≤ 3 →
      ∀ y, Residual s y → (∀ x ∈ q, x ∉ t → rowGood y (c x)) → SmallCases s y)
    (four : ∀ s, Pattern p q s ∅ → s.card = 4 →
      ∀ y, Residual s y → (∀ x ∈ q, rowGood y (c x)) → ChosenMinor s y) :
    Reject p q c := by
  apply reject_of_minors
  intro s t h hn _ y hy hr
  by_cases hs : s.card ≤ 3
  · exact (small_shape h hn hs hy).minor (small s t h hn hs y hy hr)
  have hsize := h.size
  have he : t = ∅ := card_eq_zero.mp (by omega)
  subst t
  exact four s h (by omega) y hy (fun x hx => hr x hx (notMem_empty _))

end F.PH5Support
end
