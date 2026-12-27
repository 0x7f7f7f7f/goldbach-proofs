import Mathlib

/-!
# The exact maximum of Möbius pattern complexity

N. S. Mande, S. Sanyal and S. Sherif, One-Way Communication Complexity
and Non-Adaptive Decision Trees, STACS 2022, Definition 1.10 and
Conjecture 4.5 (Conjecture 4.7 in arXiv 2105.01963v3).

We prove a sharp finite inequality and give extremizers in all sizes.
The growth of the extremizers also rules out the suggested power saving.
For the related reduced symmetric matrix construction see W. H. Haemers
and M. J. P. Peeters, Electronic Journal of Linear Algebra 24 (2012),
Proposition 2.2 and the construction on page 5.
-/

namespace MeetCap

def a (n : ℕ) : ℕ := 2 ^ ((n+1)/2)
def b (n : ℕ) : ℕ := 2 ^ (n/2)
def G (n : ℕ) : ℕ := a n + b n
def OK (n t N : ℕ) : Prop := 2^t * N + a n ≤ 2^t * G n

private theorem a_mono {m n : ℕ} (h : m ≤ n) : a m ≤ a n :=
  Nat.pow_le_pow_right (by decide) (show (m+1)/2 ≤ (n+1)/2 by omega)

private theorem b_mono {m n : ℕ} (h : m ≤ n) : b m ≤ b n :=
  Nat.pow_le_pow_right (by decide) (show m/2 ≤ n/2 by omega)

private theorem a_succ (n : ℕ) : a (n+1) = 2 * b n := by
  unfold a b
  rw [show (n+1+1)/2 = n/2+1 by omega, pow_succ']

private theorem a_two (n : ℕ) : a (n+2) = 2 * a n := a_succ (n+1)

private theorem b_two (n : ℕ) : b (n+2) = 2 * b n := a_succ n

private theorem prod_shift {m p r : ℕ} (e : m + r = p) :
    2^r * a m * b m = a p * b p := by
  unfold a b
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

-- Rearranged nonnegativity of (y - x) * (v - u).
private theorem cross {x y u v : ℕ} (h : x ≤ y) (k : u ≤ v) :
    x * v + y * u ≤ x * u + y * v := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
  linarith only [Nat.mul_le_mul_left w k]

theorem OK.mono {n m t U V : ℕ} (h : OK m t V) (hle : m ≤ n) (hu : U ≤ V) :
    OK n t U := by
  unfold OK G at h ⊢
  linarith only [h, Nat.mul_le_mul_left (2^t) hu, Nat.mul_le_mul_left (2^t) (b_mono hle),
    cross (a_mono hle) (show 1 ≤ 2^t from Nat.succ_le_of_lt (by positivity))]

theorem OK.lt {n t U : ℕ} (h : OK n t U) : U < G n := by
  unfold OK at h
  have ha : 0 < a n := by unfold a; positivity
  by_contra! h'
  have := Nat.mul_le_mul_left (2^t) h'
  omega

theorem easy {n t U : ℕ} (h : n ≤ t) (hu : U ≤ n+1) : OK n t U := by
  have ha : (n+1)/2 < a n := Nat.lt_two_pow_self
  have hb : n/2 < b n := Nat.lt_two_pow_self
  have hc : a n ≤ 2^t :=
    Nat.pow_le_pow_right (by decide) (show (n+1)/2 ≤ t by omega)
  have hg : U + 1 ≤ G n := by unfold G; omega
  unfold OK
  linarith only [hc, Nat.mul_le_mul_left (2^t) hg]

theorem OK.single {n U V : ℕ} (h : 1 ≤ n) (hu : U < G (n-1)) (hv : V ≤ 1) :
    OK n 1 (U+V) := by
  cases n with
  | zero => omega
  | succ n =>
    change U < a n + b n at hu
    change 2 * (U+V) + a (n+1) ≤ 2 * (a (n+1) + a n)
    rw [a_succ]
    omega

theorem OK.block {n p m r t U V : ℕ} (h : p + 2 ≤ n) (e : m + r = p)
    (ht : 1 ≤ t) (hu : OK p (t+r) U) (hv : OK m t V) : OK n t (U+V) := by
  suffices OK (p+2) t (U+V) from this.mono h le_rfl
  have hm : m ≤ p := by omega
  have hc : 2 ≤ 2^t := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hx : a m ≤ 2^t * b p := by
    exact (a_mono (show m ≤ p+1 by omega)).trans
      ((a_succ p).le.trans (Nat.mul_le_mul_right (b p) hc))
  unfold OK G at hu hv ⊢
  rw [pow_add] at hu
  rw [a_two, b_two]
  refine le_of_mul_le_mul_left ?_ (show 0 < 2^r * b p by unfold b; positivity)
  linarith only [Nat.mul_le_mul_left (b p) hu, Nat.mul_le_mul_left (2^r * b p) hv,
    Nat.mul_le_mul_left (2^r * b p) (cross (a_mono hm) hc),
    Nat.mul_le_mul_left (2^r) (cross hx (b_mono hm)), prod_shift e]

private theorem four_le {m n : ℕ} (h : 2 * a m < a n) : 4 * b m ≤ a n := by
  have e : (m+1)/2 + 2 ≤ (n+1)/2 := by
    by_contra! he
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (n+1)/2 ≤ (m+1)/2 + 1 by omega)
    rw [pow_succ'] at h'
    exact (not_le_of_gt h) h'
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show m/2 + 2 ≤ (n+1)/2 by omega)
  rw [pow_succ', pow_succ'] at h'
  unfold a b
  linarith only [h']

theorem OK.fork {n m d t U V : ℕ} (e : m + d + 1 = n) (hd : 1 ≤ d) (ht : 2 ≤ t)
    (hu : OK (n-1) d U) (hv : OK m (t-1) V) : OK n t (U+V) := by
  have hg : 2 * a m ≤ a n := (a_two m).symm.le.trans (a_mono (by omega))
  have hgap : 2*a m * (2^t * a n) + a n * (2*a n + 2*2^t*b m) ≤
      2*a m * (2*a n + 2*2^t*b m) + a n * (2^t * a n) := by
    rcases hg.lt_or_eq with h|h
    · apply cross hg
      have hc : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
      linarith only [Nat.mul_le_mul_left (2^t) (four_le h), Nat.mul_le_mul_right (a n) hc]
    · rw [h, add_comm]
  have hu' : 2 * (2^d * U + b n) ≤ 2^d * (2*b n + a n) := by
    cases n with
    | zero => omega
    | succ n =>
      change 2^d * U + a n ≤ 2^d * (a n + b n) at hu
      rw [a_succ]
      change 2 * (2^d * U + a n) ≤ 2^d * (2*a n + 2*b n)
      linarith only [hu]
  have hv' : 2^t * V + 2*a m ≤ 2^t * (a m + b m) := by
    unfold OK G at hv
    rw [show 2^t = 2 * 2^(t-1) by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]]
    linarith only [hv]
  have hp := prod_shift (show m + (d+1) = n by omega)
  rw [pow_succ'] at hp
  unfold OK G
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * 2^d * a n by unfold a; positivity)
  linarith only [Nat.mul_le_mul_left (2^t * a n) hu', Nat.mul_le_mul_left (2 * 2^d * a n) hv',
    Nat.mul_le_mul_left (2^d) hgap, congrArg (fun z => 2^t * z) hp]

end MeetCap

/-!
# A sharp bound for meet-closed families

An interval of dimension at least two cannot contain all its atoms.
This holds for any intersection-closed family with weights zero or one
and nonzero coordinate weights. No weights are used for the count.
-/

open Finset
open scoped Classical

noncomputable section
namespace MeetBound

variable {α : Type} [DecidableEq α]

abbrev Family (α : Type) := Finset (Finset α)

def NoFan (F : Family α) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → (∀ x ∈ B \ A, insert x A ∈ F) → (B \ A).card ≤ 1

structure Clean (S : Finset α) (F : Family α) : Prop where
  dom : ∀ A ∈ F, A ⊆ S
  meet : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  noFan : NoFan F

/-- Prerequisites of i, including i. -/
def down (S : Finset α) (F : Family α) (i : α) : Finset α :=
  S.filter fun j => ∀ A ∈ F, i ∈ A → j ∈ A

/-- Coordinates requiring i, including i. -/
def up (S : Finset α) (F : Family α) (i : α) : Finset α :=
  S.filter fun j => ∀ A ∈ F, j ∈ A → i ∈ A

def Live (S : Finset α) (F : Family α) : Prop :=
  ∀ i ∈ S, ∃ A ∈ F, i ∈ A

def simple (S : Finset α) (F : Family α) : Finset α :=
  S.filter fun i => {i} ∈ F

variable {S : Finset α} {F : Family α} {i j : α}

theorem down_sub (S : Finset α) (F : Family α) (i : α) : down S F i ⊆ S :=
  filter_subset _ _

theorem up_sub (S : Finset α) (F : Family α) (i : α) : up S F i ⊆ S :=
  filter_subset _ _

theorem self_down (hi : i ∈ S) (F : Family α) : i ∈ down S F i :=
  mem_filter.mpr ⟨hi,fun _ _ h => h⟩

theorem self_up (hi : i ∈ S) (F : Family α) : i ∈ up S F i :=
  mem_filter.mpr ⟨hi,fun _ _ h => h⟩

theorem dual (hi : i ∈ S) (hj : j ∈ S) :
    i ∈ down S F j ↔ j ∈ up S F i := by
  simp [down,up,hi,hj]

theorem required {A : Finset α} (hA : A ∈ F) (hi : i ∈ A) (S : Finset α) :
    down S F i ⊆ A :=
  fun _ h => (mem_filter.mp h).2 _ hA hi

theorem Clean.principal (g : Clean S F) (l : Live S F) (hi : i ∈ S) :
    down S F i ∈ F := by
  obtain ⟨A,hA,ha⟩ := l i hi
  obtain ⟨B,hB,hmin⟩ := exists_minimal
    (show (F.filter (i ∈ ·)).Nonempty from ⟨A,mem_filter.mpr ⟨hA,ha⟩⟩)
  obtain ⟨b,hb⟩ := mem_filter.mp hB
  suffices down S F i = B by rwa [this]
  refine Subset.antisymm (required b hb S) ?_
  intro j hj
  refine mem_filter.mpr ⟨g.dom _ b hj, ?_⟩
  intro C hC hc
  have he : B ⊆ B ∩ C :=
    hmin (mem_filter.mpr ⟨g.meet B b C hC,mem_inter.mpr ⟨hb,hc⟩⟩) inter_subset_left
  exact (mem_inter.mp (he hj)).2

def omitAt (F : Family α) (i : α) : Family α :=
  F.filter fun A => i ∉ A

def keepAt (S : Finset α) (F : Family α) (i : α) : Family α :=
  (F.filter (i ∈ ·)).image fun A => A \ down S F i

theorem split_card (S : Finset α) (F : Family α) (i : α) :
    (omitAt F i).card + (keepAt S F i).card = F.card := by
  have hin : Set.InjOn (fun A : Finset α => A \ down S F i)
      ↑(F.filter (i ∈ ·)) := by
    intro A hA B hB he
    obtain ⟨ha,ia⟩ := mem_filter.mp hA
    obtain ⟨hb,ib⟩ := mem_filter.mp hB
    calc
      A = down S F i ∪ (A \ down S F i) := (union_sdiff_of_subset (required ha ia S)).symm
      _ = down S F i ∪ (B \ down S F i) := by rw [show A \ _ = B \ _ from he]
      _ = B := union_sdiff_of_subset (required hb ib S)
  rw [keepAt,card_image_iff.mpr hin,add_comm]
  exact card_filter_add_card_filter_not (fun A : Finset α => i ∈ A)

theorem Clean.omitted (g : Clean S F) (i : α) :
    Clean (S \ up S F i) (omitAt F i) := by
  constructor
  · intro A ha j hj
    obtain ⟨hA,h⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨g.dom _ hA hj,fun e => h ((mem_filter.mp e).2 A hA hj)⟩
  · intro A ha B hb
    obtain ⟨hA,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨g.meet _ hA _ (mem_filter.mp hb).1,fun e => h (mem_inter.mp e).1⟩
  · exact fun A hA B hB h f => g.noFan A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
      h fun x hx => (mem_filter.mp (f x hx)).1

theorem lift_mem {A : Finset α} (hA : A ∈ keepAt S F i) :
    A ∪ down S F i ∈ F ∧ Disjoint A (down S F i) := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hA
  obtain ⟨hB,h⟩ := mem_filter.mp hb
  refine ⟨?_,sdiff_disjoint⟩
  rwa [sdiff_union_of_subset (required hB h S)]

theorem Clean.kept (g : Clean S F) (i : α) :
    Clean (S \ down S F i) (keepAt S F i) := by
  constructor
  · intro A hA
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hA
    exact sdiff_subset_sdiff (g.dom B (mem_filter.mp hb).1) Subset.rfl
  · intro A ha B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨hC,h₁⟩ := mem_filter.mp hc
    obtain ⟨hD,h₂⟩ := mem_filter.mp hd
    refine mem_image.mpr ⟨C ∩ D,mem_filter.mpr ⟨g.meet _ hC _ hD,mem_inter.mpr ⟨h₁,h₂⟩⟩,?_⟩
    ext t
    simp only [mem_inter,mem_sdiff]
    tauto
  · intro A hA B hB h f
    obtain ⟨a,_⟩ := lift_mem hA
    obtain ⟨b,d⟩ := lift_mem hB
    have e : (B ∪ down S F i) \ (A ∪ down S F i) = B \ A := by
      ext x
      have hh : x ∈ B → x ∉ down S F i := fun h => disjoint_left.mp d h
      simp only [mem_sdiff,mem_union]
      tauto
    rw [← e]
    refine g.noFan _ a _ b (union_subset_union h Subset.rfl) ?_
    rw [e]
    intro x hx
    simpa only [insert_union] using (lift_mem (f x hx)).1

theorem simple_sub (S : Finset α) (F : Family α) : simple S F ⊆ S :=
  filter_subset _ _

theorem simple_down (h : i ∈ simple S F) : down S F i = {i} := by
  obtain ⟨hi,h⟩ := mem_filter.mp h
  exact Subset.antisymm (required h (mem_singleton_self _) S)
    (singleton_subset_iff.mpr (self_down hi F))

theorem Clean.split_small (g : Clean S F) (l : Live S F) (hi : i ∈ S)
    (h : (down S F i).card ≤ 1) : i ∈ simple S F := by
  have e : down S F i = {i} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (self_down hi F)) (by simpa)).symm
  exact mem_filter.mpr ⟨hi,e ▸ g.principal l hi⟩

theorem Clean.atom (g : Clean S F) (l : Live S F) (hi : i ∈ S) :
    ∃ j ∈ down S F i, down S F j ⊆ up S F j := by
  obtain ⟨j,hj,hjmin⟩ :=
    exists_min_image (down S F i) (fun t => (down S F t).card)
      (show (down S F i).Nonempty from ⟨i,self_down hi _⟩)
  have js := down_sub _ _ _ hj
  refine ⟨j,hj,?_⟩
  intro k hk
  have dj := required (g.principal l hi) hj S
  have dk := required (g.principal l js) hk S
  have he := eq_of_subset_of_card_le dk (hjmin k (dj hk))
  exact (dual js (down_sub _ _ _ hk)).mp (by rw [he]; exact self_down js _)

theorem Clean.all_simple (g : Clean S F) {A : Finset α} (h : A ∈ F)
    (ha : A ⊆ simple S F) : A.card ≤ 1 := by
  by_contra! hsize
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hsize
  have he : (∅ : Finset α) ∈ F := by
    have e : ({x} : Finset α) ∩ {y} = ∅ := by
      ext j
      simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
      exact fun hj => hxy (hj.1.symm.trans hj.2)
    rw [← e]
    exact g.meet _ (mem_filter.mp (ha hx)).2 _ (mem_filter.mp (ha hy)).2
  have hs := g.noFan _ he _ h (empty_subset _) fun i hi =>
    (mem_filter.mp (ha (mem_sdiff.mp hi).1)).2
  simp only [sdiff_empty] at hs
  omega

theorem Clean.discrete (g : Clean S F) (h : S ⊆ simple S F) :
    F.card ≤ S.card + 1 := by
  have sub : F ⊆ insert ∅ (S.image fun i => ({i} : Finset α)) := by
    intro A hA
    rcases eq_empty_or_nonempty A with he|⟨i,hi⟩
    · exact mem_insert.mpr (Or.inl he)
    have h₁ := g.all_simple hA ((g.dom _ hA).trans h)
    refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,g.dom A hA hi,?_⟩))
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))

theorem simple_omit (S : Finset α) (F : Family α) (i : α) :
    simple (S \ up S F i) (omitAt F i) ⊆ (simple S F).erase i := by
  intro x h
  obtain ⟨hx,hx'⟩ := mem_filter.mp h
  obtain ⟨he,hn⟩ := mem_filter.mp hx'
  exact mem_erase.mpr ⟨fun e => hn (mem_singleton.mpr e.symm),
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩⟩

/-- A new singleton in the reduced family forces the block that was removed. -/
theorem new_atom (h : down S F i ⊆ up S F i)
    (hj : j ∈ simple (S \ down S F i) (keepAt S F i)) (hn : j ∉ simple S F)
    (g : Clean S F) : j ∈ up S F i \ down S F i := by
  obtain ⟨hj,hk⟩ := mem_filter.mp hj
  obtain ⟨hs,hd⟩ := mem_sdiff.mp hj
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,?_⟩,hd⟩
  intro A ha hj
  by_contra e
  have he : A ∩ ({j} ∪ down S F i) = {j} := by
    ext x
    simp only [mem_inter,mem_union,mem_singleton]
    refine ⟨fun hx => hx.2.resolve_right (fun dx => e ((mem_filter.mp (h dx)).2 A ha hx.1)),
      fun ex => ⟨ex.symm ▸ hj,Or.inl ex⟩⟩
  apply hn
  exact mem_filter.mpr ⟨hs,he ▸ g.meet _ ha _ (lift_mem hk).1⟩

theorem Clean.new_singletons (g : Clean S F) (hi : i ∈ simple S F) :
    simple (S \ down S F i) (keepAt S F i) ⊆ up S F i \ down S F i := by
  have d := simple_down hi
  intro j hj
  have sub : down S F i ⊆ up S F i := by
    rw [d]
    exact singleton_subset_iff.mpr (self_up (simple_sub S F hi) F)
  refine new_atom sub hj ?_ g
  intro h
  obtain ⟨js,jk⟩ := mem_filter.mp hj
  have neq := (mem_sdiff.mp js).2
  have e := (lift_mem jk).1
  rw [d] at neq e
  have c := g.all_simple e (union_subset (singleton_subset_iff.mpr h) (singleton_subset_iff.mpr hi))
  rw [singleton_union,card_insert_of_notMem neq,card_singleton] at c
  omega

def Covered (S : Finset α) (F : Family α) : Prop :=
  ∀ x ∈ S, ∃ i ∈ down S F x, i ∈ simple S F

theorem Covered.only (c : Covered S F) (g : Clean S F) (hi : i ∈ simple S F)
    (h : (simple S F).card ≤ 1) : (omitAt F i).card ≤ 1 := by
  rw [card_le_one]
  have empty : ∀ A ∈ omitAt F i, A = ∅ := by
    intro A ha
    obtain ⟨hA,hni⟩ := mem_filter.mp ha
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,hj,js⟩ := c x (g.dom A hA hx)
    have ej := card_le_one.mp h j js i hi
    exact hni (ej ▸ required hA hx S hj)
  exact fun _ ha _ hb => (empty _ ha).trans (empty _ hb).symm

theorem Covered.dependency (c : Covered S F) (h : ¬ S ⊆ simple S F) :
    ∃ i ∈ simple S F, 2 ≤ (up S F i).card := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h
  obtain ⟨j,hj,js⟩ := c x hx
  have hu := (dual (simple_sub S F js) hx).mp hj
  exact ⟨j,js,one_lt_card.mpr ⟨x,hu,j,self_up (simple_sub S F js) F,fun e => hx' (e.symm ▸ js)⟩⟩

theorem Clean.block (g : Clean S F) (l : Live S F) (h : ¬ Covered S F) :
    ∃ i ∈ S, down S F i ⊆ up S F i ∧ 2 ≤ (down S F i).card := by
  unfold Covered at h
  push Not at h
  obtain ⟨x,hx,hn⟩ := h
  obtain ⟨i,hi,he⟩ := g.atom l hx
  have hs := down_sub _ _ _ hi
  refine ⟨i,hs,he,?_⟩
  by_contra! hsmall
  exact hn i hi (g.split_small l hs (by omega))

/-- A test for the abstract interval condition via real weights. -/
theorem of_weights {w : α → ℝ}
    (dom : ∀ A ∈ F, A ⊆ S)
    (meet : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (wt : ∀ A ∈ F, (∑ x ∈ A, w x) = 0 ∨ (∑ x ∈ A, w x) = 1)
    (nz : ∀ x ∈ S, w x ≠ 0) : Clean S F := by
  refine ⟨dom,meet,?_⟩
  intro A hA B hB sub fan
  have he : (∑ x ∈ B \ A, w x) = ((B \ A).card : ℝ) * (1 - 2 * ∑ x ∈ A, w x) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hx
    have d := nz x (dom _ hB hb)
    have e := wt _ (fan x hx)
    rw [sum_insert ha] at e
    rcases wt _ hA with a|a <;> rcases e with b|b <;> first | linarith | exact (d (by linarith)).elim
  have e := sum_sdiff sub (f := w)
  have h : ((B \ A).card : ℝ) ≤ 1 := by
    rcases wt _ hA with a|a <;> rw [a] at he <;> rcases wt _ hB with b|b <;> linarith
  exact_mod_cast h

open MeetCap

def Smaller (α : Type) [DecidableEq α] (n : ℕ) : Prop :=
  ∀ {T : Finset α} {J : Family α} {r : ℕ}, T.card < n → Clean T J → 1 ≤ r →
    (simple T J).card ≤ r → OK T.card r J.card

variable {t : ℕ}

theorem omit_lt (F : Family α) (hi : i ∈ S) : (S \ up S F i).card < S.card :=
  card_lt_card (sdiff_ssubset (up_sub S F i) ⟨i,self_up hi F⟩)

theorem keep_lt (F : Family α) (hi : i ∈ S) : (S \ down S F i).card < S.card :=
  card_lt_card (sdiff_ssubset (down_sub S F i) ⟨i,self_down hi F⟩)

theorem Smaller.dead (ih : Smaller α S.card) (g : Clean S F)
    (ht : 1 ≤ t) (hs : (simple S F).card ≤ t) (h : ¬ Live S F) :
    OK S.card t F.card := by
  unfold Live at h
  push Not at h
  obtain ⟨i,hi,hn⟩ := h
  have h₁ := (card_le_card ((simple_omit S F i).trans (erase_subset _ _))).trans hs
  have hp := ih (omit_lt F hi) (g.omitted i) ht h₁
  have e : omitAt F i = F := filter_true_of_mem hn
  rw [e] at hp
  exact hp.mono (omit_lt F hi).le le_rfl

/-- Split at a minimal block of at least two tied coordinates. -/
theorem Smaller.tied (ih : Smaller α S.card) (g : Clean S F)
    (ht : 1 ≤ t) (hs : (simple S F).card ≤ t)
    (hi : i ∈ S) (hu : down S F i ⊆ up S F i) (hd : 2 ≤ (down S F i).card) :
    OK S.card t F.card := by
  have h₀ := (card_le_card ((simple_omit S F i).trans (erase_subset _ _))).trans hs
  have h₁ : simple (S \ down S F i) (keepAt S F i) ⊆ simple S F ∪ (up S F i \ down S F i) := by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun h => new_atom hu hx h g)
  have h₂ := (card_le_card h₁).trans ((card_union_le _ _).trans (Nat.add_le_add_right hs _))
  have ev := ih (omit_lt F hi) (g.omitted i) ht h₀
  have eu := ih (keep_lt F hi) (g.kept i) (by omega) h₂
  rw [← split_card S F i,add_comm]
  apply OK.block _ _ ht eu ev
  · rw [card_sdiff_of_subset (down_sub S F i)]
    have := card_le_card (down_sub S F i)
    omega
  · rw [card_sdiff_of_subset (up_sub S F i),card_sdiff_of_subset hu,
      card_sdiff_of_subset (down_sub S F i)]
    have := card_le_card (up_sub S F i)
    have := card_le_card hu
    omega

/-- Strip a forced singleton, tracking the new singleton budget on each side. -/
theorem Smaller.branch (ih : Smaller α S.card) (g : Clean S F)
    (ht : 1 ≤ t) (hs : (simple S F).card ≤ t)
    (c : Covered S F) (hi : i ∈ simple S F) (hu : 2 ≤ (up S F i).card) :
    OK S.card t F.card := by
  have is₀ := simple_sub S F hi
  have d := simple_down hi
  have h : down S F i ⊆ up S F i := by rw [d]; exact singleton_subset_iff.mpr (self_up is₀ _)
  have u := card_le_card (up_sub S F i)
  have hd : 1 ≤ (up S F i \ down S F i).card := by
    rw [card_sdiff_of_subset h,d,card_singleton]
    omega
  have eu := ih (keep_lt F is₀) (g.kept i) hd (card_le_card (g.new_singletons hi))
  have nk : (S \ down S F i).card = S.card - 1 := by
    rw [card_sdiff_of_subset (down_sub S F i),d,card_singleton]
  rw [nk] at eu
  rw [← split_card S F i,add_comm]
  rcases eq_or_lt_of_le ht with he|h₂
  · subst t
    exact OK.single (by omega) eu.lt (c.only g hi hs)
  have hm := card_le_card (simple_omit S F i)
  rw [card_erase_of_mem hi] at hm
  have ev := ih (omit_lt F is₀) (g.omitted i) (show 1 ≤ t-1 by omega) (by omega)
  refine OK.fork ?_ hd h₂ eu ev
  rw [card_sdiff_of_subset (up_sub S F i),card_sdiff_of_subset h,d,card_singleton]
  omega

theorem Clean.estimate (g : Clean S F) (ht : 1 ≤ t) (hs : (simple S F).card ≤ t) :
    OK S.card t F.card := by
  generalize hn : S.card = n
  induction n using Nat.strong_induction_on generalizing S F t with
  | ind n recH =>
    subst n
    have ih : Smaller α S.card := fun h z hr hj => recH _ h z hr hj rfl
    by_cases l : Live S F
    · by_cases c : Covered S F
      · by_cases h : S ⊆ simple S F
        · exact easy ((card_le_card h).trans hs) (g.discrete h)
        obtain ⟨i,hi,hu⟩ := c.dependency h
        exact ih.branch g ht hs c hi hu
      obtain ⟨i,hi,h₁,h₂⟩ := g.block l c
      exact ih.tied g ht hs hi h₁ h₂
    exact ih.dead g ht hs l

theorem Clean.bound (g : Clean S F) : F.card < G S.card :=
  (g.estimate (t := (simple S F).card + 1) (by omega) (by omega)).lt

/-- The deficit is at least a power of two when singletons are scarce. -/
theorem Clean.tight (g : Clean S F) (ht : 1 ≤ t) (hs : (simple S F).card ≤ t) :
    F.card + 2 ^ ((S.card + 1) / 2 - t) ≤ G S.card := by
  by_cases h : t ≤ (S.card + 1) / 2
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ t by positivity)
    rw [Nat.mul_add, ← pow_add, Nat.add_sub_of_le h]
    exact g.estimate ht hs
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),pow_zero]
    exact g.bound

end MeetBound


namespace MeetExample

private theorem grow (n : ℕ) : MeetCap.G (n+2) = 2 * MeetCap.G n := by
  unfold MeetCap.G MeetCap.a MeetCap.b
  rw [show (n+2+1)/2=(n+1)/2+1 by omega,show (n+2)/2=n/2+1 by omega,pow_succ,pow_succ]
  ring

private structure Model (s : ℕ) where
  F : Finset (Finset ℕ)
  w : ℕ → ℝ
  count : F.card + 1 = MeetCap.G s
  ground : ∀ A ∈ F, A ⊆ range s
  closed : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  values : ∀ A ∈ F, (∑ i ∈ A, w i) = 0 ∨ (∑ i ∈ A, w i) = 1
  signs : ∀ i ∈ range s, w i = 1 ∨ w i = -1
  empty : ∅ ∈ F
  full : range s ∈ F
  tests : ∀ i ∈ range s, ∃ C ∈ F, i ∉ C ∧ insert i C ∈ F
  singles : ((range s).filter (fun i => {i} ∈ F)).card = (s + 1) / 2

private noncomputable def seed (s : ℕ) (hs : s ≤ 1) : Model s where
  F := (range s).powerset
  w := fun _ => 1
  count := by rw [card_powerset, card_range]; interval_cases s <;> decide
  ground := fun _ hA => mem_powerset.mp hA
  closed := fun _ hA _ _ => mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hA))
  values := by
    intro A hA
    have h := card_le_card (mem_powerset.mp hA)
    rw [card_range] at h
    rcases (show A.card = 0 ∨ A.card = 1 by omega) with ha | ha <;> simp [ha]
  signs := by simp
  empty := by simp
  full := by simp
  tests := by
    intro i hi
    exact ⟨∅, by simp, by simp, by simpa using hi⟩
  singles := by interval_cases s <;> decide

/- Keep the old sets, give each a copy with a cancelling pair of new
   coordinates, and adjoin just the positive singleton. -/
private noncomputable def extend {s : ℕ} (d : Model s) : Model (s + 2) := by
  let tag (A : Finset ℕ) := insert (s + 1) (insert s A)
  let G := insert {s} (d.F ∪ d.F.image tag)
  let u (i : ℕ) := if i = s then (1 : ℝ) else if i = s + 1 then -1 else d.w i
  have us : u s = 1 := by simp [u]
  have ut : u (s + 1) = -1 := by simp [u]
  have keep (i : ℕ) (hi : i ∈ range s) : u i = d.w i := by
    have := mem_range.mp hi
    simp [u, show i ≠ s by omega, show i ≠ s + 1 by omega]
  have same (A : Finset ℕ) (ha : A ∈ d.F) : (∑ i ∈ A, u i) = ∑ i ∈ A, d.w i :=
    sum_congr rfl fun i hi => keep i (d.ground A ha hi)
  have fresh (A : Finset ℕ) (ha : A ∈ d.F) : s ∉ A ∧ s + 1 ∉ A := by
    have h := d.ground A ha
    exact ⟨fun hi => (by simp : s ∉ range s) (h hi),
      fun hi => (by simp : s + 1 ∉ range s) (h hi)⟩
  have mem (A : Finset ℕ) :
      A ∈ G ↔ A = {s} ∨ A ∈ d.F ∨ ∃ B ∈ d.F, tag B = A := by
    simp only [G, mem_insert, mem_union, mem_image]
  have single : {s} ∈ G := (mem _).mpr (.inl rfl)
  have old (A : Finset ℕ) (ha : A ∈ d.F) : A ∈ G := (mem _).mpr (.inr (.inl ha))
  have copy (A : Finset ℕ) (ha : A ∈ d.F) : tag A ∈ G :=
    (mem _).mpr (.inr (.inr ⟨A, ha, rfl⟩))
  have top : range (s + 2) = tag (range s) := by rw [range_add_one, range_add_one]
  have nonsingle (A : Finset ℕ) (i : ℕ) : tag A ≠ {i} := by
    intro he
    have ht : s + 1 ∈ tag A := mem_insert_self _ _
    have hs : s ∈ tag A := mem_insert_of_mem (mem_insert_self _ _)
    rw [he, mem_singleton] at ht hs
    omega
  refine ⟨G, u, ?_, ?_, ?_, ?_, ?_, old _ d.empty, top.symm ▸ copy _ d.full, ?_, ?_⟩
  · have strip (A : Finset ℕ) (ha : A ∈ d.F) : tag A ∩ range s = A := by
      dsimp only [tag]
      rw [insert_inter_of_notMem (show s + 1 ∉ range s by simp),
        insert_inter_of_notMem (show s ∉ range s by simp), inter_eq_left.mpr (d.ground A ha)]
    have inj : Set.InjOn tag ↑d.F := by
      intro A ha B hb h
      rw [← strip A ha, ← strip B hb, h]
    have dis : Disjoint d.F (d.F.image tag) := by
      refine disjoint_left.mpr ?_
      intro A ha h
      obtain ⟨B, _, rfl⟩ := mem_image.mp h
      exact (fresh _ ha).2 (mem_insert_self _ _)
    have extra : ({s} : Finset ℕ) ∉ d.F ∪ d.F.image tag := by
      intro h
      rcases mem_union.mp h with ha | hb
      · exact (fresh _ ha).1 (mem_singleton_self _)
      · obtain ⟨B, _, he⟩ := mem_image.mp hb
        exact nonsingle B s he
    dsimp only [G]
    rw [card_insert_of_notMem extra, card_union_of_disjoint dis, card_image_of_injOn inj,
      grow]
    have := d.count
    omega
  · intro A hA
    have sub : range s ⊆ range (s + 2) := range_mono (by omega)
    rcases (mem A).mp hA with rfl | ha | ⟨B, hb, rfl⟩
    · simp
    · exact (d.ground _ ha).trans sub
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp
      rcases mem_insert.mp hi with rfl | hi
      · simp
      exact sub (d.ground B hb hi)
  · have meetSingle (B : Finset ℕ) : {s} ∩ B ∈ G := by
      by_cases h : s ∈ B
      · rw [singleton_inter_of_mem h]; exact single
      · rw [singleton_inter_of_notMem h]; exact old _ d.empty
    have meetOld (A : Finset ℕ) (ha : A ∈ d.F) (B : Finset ℕ) (hb : B ∈ G) :
        A ∩ B ∈ G := by
      rcases (mem B).mp hb with rfl | h | ⟨C, h, rfl⟩
      · rw [inter_comm]; exact meetSingle _
      · exact old _ (d.closed A ha B h)
      · dsimp only [tag]
        rw [inter_insert_of_notMem (fresh A ha).2, inter_insert_of_notMem (fresh A ha).1]
        exact old _ (d.closed A ha C h)
    intro A ha B hb
    rcases (mem A).mp ha with rfl | h | ⟨X, hx, rfl⟩
    · exact meetSingle B
    · exact meetOld A h B hb
    rcases (mem B).mp hb with rfl | h | ⟨Y, hy, rfl⟩
    · rw [inter_comm]; exact meetSingle _
    · rw [inter_comm]; exact meetOld B h _ ha
    · have eq : tag X ∩ tag Y = tag (X ∩ Y) := by
        ext i
        simp only [tag, mem_insert, mem_inter]
        tauto
      rw [eq]
      exact copy _ (d.closed X hx Y hy)
  · intro A hA
    rcases (mem A).mp hA with rfl | ha | ⟨B, hb, rfl⟩
    · simp [us]
    · rw [same A ha]; exact d.values A ha
    · dsimp only [tag]
      rw [sum_insert (show s + 1 ∉ insert s B by simp [(fresh B hb).2]),
        sum_insert (fresh B hb).1, same B hb, ut, us, ← add_assoc, neg_add_cancel, zero_add]
      exact d.values B hb
  · intro i hi
    rw [top] at hi
    rcases mem_insert.mp hi with rfl | hi
    · exact .inr ut
    rcases mem_insert.mp hi with rfl | hi
    · exact .inl us
    rw [keep i hi]
    exact d.signs i hi
  · intro i hi
    rw [top] at hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨{s}, single, by simp, copy _ d.empty⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨∅, old _ d.empty, by simp, single⟩
    obtain ⟨C, hc, hnot, hci⟩ := d.tests i hi
    exact ⟨C, old _ hc, hnot, old _ hci⟩
  · have test (i : ℕ) : {i} ∈ G ↔ i = s ∨ {i} ∈ d.F := by
      rw [mem, singleton_inj]
      exact or_congr Iff.rfl (or_iff_left (by
        rintro ⟨A, _, he⟩
        exact nonsingle A i he))
    have eq : (range (s + 2)).filter (fun i => {i} ∈ G) =
        insert s ((range s).filter (fun i => {i} ∈ d.F)) := by
      ext i
      simp only [mem_filter, mem_range, mem_insert, test]
      by_cases hi : {i} ∈ d.F
      · have hlt := mem_range.mp (d.ground _ hi (mem_singleton_self _))
        simp [hi, hlt, show i < s + 2 by omega]
      · simp [hi]
        omega
    rw [eq, card_insert_of_notMem (by simp), d.singles]
    omega

private noncomputable def model : (s : ℕ) → Model s
  | 0 => seed 0 (by decide)
  | 1 => seed 1 (by decide)
  | n + 2 => extend (model n)

theorem example_family (s : ℕ) :
    ∃ (F : Finset (Finset ℕ)) (w : ℕ → ℝ),
      F.card + 1 = MeetCap.G s ∧
      (∀ A ∈ F, A ⊆ range s) ∧ (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) ∧
      (∀ A ∈ F, (∑ i ∈ A, w i) = 0 ∨ (∑ i ∈ A, w i) = 1) ∧
      (∀ i ∈ range s, w i = 1 ∨ w i = -1) ∧ range s ∈ F ∧
      ∀ i ∈ range s, ∃ C ∈ F, i ∉ C ∧ insert i C ∈ F := by
  let d := model s
  exact ⟨d.F,d.w,d.count,d.ground,d.closed,d.values,d.signs,d.full,d.tests⟩

end MeetExample

/-!
# Exact Möbius pattern complexity

Patterns record which of the supported monomials evaluate to one.
The indices of the monomials do not have to be the supports themselves.
The empty monomial, when present, counts toward sparsity.
-/
namespace MobiusPattern

open MeetCap MeetBound

variable {I X : Type} [DecidableEq I] [DecidableEq X] [Fintype X]

def trace (S : Finset I) (m : I → Finset X) (T : Finset X) : Finset I :=
  S.filter fun i => m i ⊆ T

def patterns (S : Finset I) (m : I → Finset X) : Family I :=
  univ.image (trace S m)

theorem legal (S : Finset I) (m : I → Finset X) (w : I → ℝ)
    (nz : ∀ i ∈ S, w i ≠ 0)
    (bin : ∀ T, (∑ i ∈ trace S m T, w i) = 0 ∨ (∑ i ∈ trace S m T, w i) = 1) :
    Clean S (patterns S m) := by
  refine of_weights ?_ ?_ ?_ nz
  · intro A ha
    obtain ⟨T,_,rfl⟩ := mem_image.mp ha
    exact filter_subset _ _
  · intro A ha B hb
    obtain ⟨T,_,rfl⟩ := mem_image.mp ha
    obtain ⟨U,_,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨T ∩ U,mem_univ _,?_⟩
    ext x
    simp only [trace,mem_filter,subset_inter_iff,mem_inter]
    tauto
  · intro A ha
    obtain ⟨T,_,rfl⟩ := mem_image.mp ha
    exact bin T

theorem pattern_bound (S : Finset I) (m : I → Finset X) (w : I → ℝ)
    (nz : ∀ i ∈ S, w i ≠ 0)
    (bin : ∀ T, (∑ i ∈ trace S m T, w i) = 0 ∨ (∑ i ∈ trace S m T, w i) = 1) :
    (patterns S m).card < G S.card :=
  (legal S m w nz bin).bound

/-- A coordinate records exactly the members that omit its index. -/
def code (F : Family I) (i : I) : Finset ↥F :=
  univ.filter fun A => i ∉ A.val

theorem distinct {S : Finset I} {F : Family I}
    (tests : ∀ i ∈ S, ∃ C ∈ F, i ∉ C ∧ insert i C ∈ F) :
    Set.InjOn (code F) (↑S : Set I) := by
  intro i hi j _ eq
  obtain ⟨C,hC,hn,ho⟩ := tests i hi
  have e : (⟨C,hC⟩ : ↥F) ∈ code F j := eq ▸ (by simp [code,hn] : (⟨C,hC⟩ : ↥F) ∈ code F i)
  have h : (⟨insert i C,ho⟩ : ↥F) ∉ code F j := by rw [← eq]; simp [code]
  simp [code] at e h
  exact (Classical.byContradiction (fun hn => e (h hn)) : j = i).symm

theorem represent {S : Finset I} {F : Family I}
    (dom : ∀ A ∈ F, A ⊆ S) (meet : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (full : S ∈ F) : patterns S (code F) = F := by
  have all_mem (V : Finset ↥F) : (S.filter fun i => ∀ A ∈ V, i ∈ A.val) ∈ F := by
    induction V using Finset.induction_on with
    | empty => simpa using full
    | @insert A V hn ih =>
      have e : (S.filter fun i => ∀ B ∈ insert A V, i ∈ B.val) =
          A.val ∩ (S.filter fun i => ∀ B ∈ V, i ∈ B.val) := by
        ext i
        simp only [mem_inter,mem_filter,forall_mem_insert]
        tauto
      rw [e]
      exact meet _ A.property _ ih
  ext A
  constructor
  · intro h
    obtain ⟨T,_,rfl⟩ := mem_image.mp h
    have e : trace S (code F) T = (S.filter fun i => ∀ B ∈ Tᶜ, i ∈ B.val) := by
      ext i
      simp only [trace,mem_filter,code,Finset.subset_iff,mem_univ,true_and,mem_compl]
      exact and_congr_right fun _ => forall_congr' fun B => not_imp_comm
    rw [e]
    exact all_mem Tᶜ
  · intro hA
    refine mem_image.mpr ⟨({⟨A,hA⟩} : Finset ↥F)ᶜ,mem_univ _,?_⟩
    ext i
    simp only [trace,mem_filter,code,Finset.subset_iff,mem_univ,true_and,mem_compl,
      mem_singleton]
    refine ⟨fun h => Classical.byContradiction fun h' => @h.2 ⟨A,hA⟩ h' rfl,fun h => ⟨dom A hA h,?_⟩⟩
    rintro _ hn rfl
    exact hn h

/-- All extremal counts are attained by polynomials with unit signs. -/
theorem attains (s : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (m : ℕ → Finset X) (w : ℕ → ℝ),
      Set.InjOn m (↑(range s) : Set ℕ) ∧ (∀ i ∈ range s, w i = 1 ∨ w i = -1) ∧
      (∀ T, (∑ i ∈ trace (range s) m T, w i) = 0 ∨ (∑ i ∈ trace (range s) m T, w i) = 1) ∧
      (patterns (range s) m).card + 1 = G s := by
  obtain ⟨F,w,c,d,f,v,u,h,t⟩ := MeetExample.example_family s
  have e := represent d f h
  have val (T : Finset ↥F) := mem_image_of_mem (trace (range s) (code F)) (mem_univ T)
  change ∀ T, trace (range s) (code F) T ∈ patterns (range s) (code F) at val
  rw [e] at val
  have size : (patterns (range s) (code F)).card + 1 = G s := by rw [e,c]
  exact ⟨↥F,inferInstance,inferInstance,code F,w,distinct t,u,fun T => v _ (val T),size⟩

theorem optimal (s n : ℕ) :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (m : ℕ → Finset X) (w : ℕ → ℝ),
      Set.InjOn m (↑(range s) : Set ℕ) →
      (∀ i ∈ range s, w i ≠ 0) →
      (∀ T, (∑ i ∈ trace (range s) m T, w i) = 0 ∨ (∑ i ∈ trace (range s) m T, w i) = 1) →
      (patterns (range s) m).card ≤ n) ↔ G s ≤ n + 1 := by
  constructor
  · intro h
    obtain ⟨X,fx,dx,m,w,inj,u,v,e⟩ := attains s
    have nz : ∀ i ∈ range s, w i ≠ 0 := by
      intro i hi
      rcases u i hi with h|h <;> simp [h]
    rw [← e]
    exact Nat.add_le_add_right (h X m w inj nz v) 1
  · intro h X _ _ m w _ nz v
    have e := pattern_bound _ m w nz v
    rw [card_range] at e
    omega

end MobiusPattern

/-- The support indices may belong to any type. Only the finite set S matters. -/
theorem Conjectures.LogRank.MobiusPatternMaximum : (by
  classical
  exact ∀ s n : ℕ,
    (∀ (I X : Type) [DecidableEq I] [Fintype X] [DecidableEq X]
      (S : Finset I) (m : I → Finset X) (w : I → ℝ),
      let P := fun T : Finset X => S.filter (fun i => m i ⊆ T)
      let f := fun T => ∑ i ∈ P T, w i
      S.card = s → Set.InjOn m (↑S : Set I) → (∀ i ∈ S, w i ≠ 0) →
      (∀ T, f T = 0 ∨ f T = 1) →
      (Finset.univ.image P).card ≤ n) ↔
    2 ^ ((s+1)/2) + 2 ^ (s/2) ≤ n + 1) := by
  classical
  intro s n
  constructor
  · intro h
    apply (MobiusPattern.optimal s n).mp
    intro X _ _ m w hi hn hb
    exact h ℕ X (Finset.range s) m w (Finset.card_range _) hi hn hb
  · intro h I X _ _ _ S m w
    dsimp only
    intro hs _ hn hb
    have b := MobiusPattern.pattern_bound S m w hn hb
    rw [hs] at b
    change MeetCap.G s ≤ n + 1 at h
    exact Nat.lt_succ_iff.mp (lt_of_lt_of_le b h)
