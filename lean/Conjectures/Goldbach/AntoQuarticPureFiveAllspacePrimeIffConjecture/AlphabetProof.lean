import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Counting finite families by the successive choices along one path.
The size of the set of choices may depend on every earlier answer.
-/

namespace CubicCount

open Finset
open scoped Classical

variable {α β : Type*}

noncomputable def agree (s : Finset α) (X : ℕ → α → β) (n : ℕ) (x : α) : Finset α :=
  s.filter fun y => ∀ i < n, X i y = X i x

noncomputable def options (s : Finset α) (X : ℕ → α → β) (n : ℕ) (x : α) : Finset β :=
  (agree s X n x).image (X n)

variable {s : Finset α} {X : ℕ → α → β} {n : ℕ} {x y : α}

@[simp] theorem mem_agree :
    y ∈ agree s X n x ↔ y ∈ s ∧ ∀ i < n, X i y = X i x := by
  simp only [agree, mem_filter]

@[simp] theorem mem_options {b : β} :
    b ∈ options s X n x ↔ ∃ y ∈ s, (∀ i < n, X i y = X i x) ∧ X n y = b := by
  simp only [options, mem_image, mem_agree, and_assoc]

theorem self_mem_agree (hx : x ∈ s) : x ∈ agree s X n x :=
  mem_agree.mpr ⟨hx, fun _ _ => rfl⟩

theorem agree_eq_of_mem (hy : y ∈ agree s X n x) {i : ℕ} (hi : i ≤ n) :
    agree s X i y = agree s X i x := by
  ext z
  simp only [mem_agree]
  refine and_congr_right fun _ => ?_
  exact forall_congr' fun j => forall_congr' fun hj =>
    by rw [(mem_agree.mp hy).2 j (hj.trans_le hi)]

theorem agree_succ (s : Finset α) (X : ℕ → α → β) (n : ℕ) (x : α) :
    agree s X (n + 1) x = (agree s X n x).filter fun y => X n y = X n x := by
  ext y
  simp only [mem_agree, mem_filter, and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self _)⟩
  · intro h i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hl
    · exact h.2
    · exact h.1 i hl

/-- One path attains at least the size of the family after multiplying by
the number of items still indistinguishable at its endpoint. -/
theorem exists_large_path (hs : s.Nonempty) (X : ℕ → α → β) (n : ℕ) :
    ∃ x ∈ s, s.card ≤ (agree s X n x).card * ∏ i ∈ range n, (options s X i x).card := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, hx, by simp [agree]⟩
  | succ n ih =>
    obtain ⟨x, hx, hbig⟩ := ih
    let S := agree s X n x
    have hxS : x ∈ S := self_mem_agree hx
    obtain ⟨y, hyS, hy⟩ := S.exists_max_image (fun z =>
      (S.filter fun a => X n a = X n z).card) ⟨x, hxS⟩
    have hcard : S.card ≤ (agree s X (n+1) y).card * (options s X n y).card := by
      rw [agree_succ, options, agree_eq_of_mem hyS le_rfl]
      apply card_le_mul_card_image_of_maps_to (f := X n)
        (fun z hz => mem_image_of_mem _ hz)
      intro b hb
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
      exact hy z hz
    have hp : (∏ i ∈ range n, (options s X i x).card) =
        ∏ i ∈ range n, (options s X i y).card := by
      apply prod_congr rfl
      intro i hi
      rw [options, options, agree_eq_of_mem hyS (mem_range.mp hi).le]
    refine ⟨y, (mem_agree.mp hyS).1, hbig.trans ?_⟩
    rw [prod_range_succ, hp, mul_comm (∏ i ∈ range n, (options s X i y).card), ← mul_assoc]
    exact Nat.mul_le_mul_right _ hcard

theorem card_le_of_choices (s : Finset α) (X : ℕ → α → β) (n B : ℕ)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i y = X i x) → y = x)
    (h : ∀ x ∈ s, (∏ i ∈ range n, (options s X i x).card) ≤ B) :
    s.card ≤ B := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  obtain ⟨x, hx, hbig⟩ := exists_large_path hs X n
  have hc : (agree s X n x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact (hinj x hx y (mem_agree.mp hy).1 (mem_agree.mp hy).2).trans
      (hinj x hx z (mem_agree.mp hz).1 (mem_agree.mp hz).2).symm
  exact hbig.trans ((Nat.mul_le_mul hc (h x hx)).trans_eq (one_mul _))

theorem card_le_of_costs (s : Finset α) (X : ℕ → α → β) (n B : ℕ)
    (cost : ℕ → α → ℕ)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i y = X i x) → y = x)
    (hcost : ∀ x ∈ s, ∀ i < n, (options s X i x).card ≤ cost i x)
    (h : ∀ x ∈ s, (∏ i ∈ range n, cost i x) ≤ B) :
    s.card ≤ B := by
  apply card_le_of_choices s X n B hinj
  intro x hx
  exact (prod_le_prod fun i hi => hcost x hx i (mem_range.mp hi)).trans (h x hx)

end CubicCount

/-!
A sorted zero sum in one real embedding. A large gap determines the last
letter of the preceding cluster. A cluster consisting of two letters also
bounds the absolute value of its first letter in terms of the running sum.
-/

namespace CubicCount

open Finset
open scoped Classical

variable {U : Type*} {f : U → ℝ} {D R : ℝ} {m : ℕ} {t : Finset ℕ}
  {w w' : ℕ → U}

/-- The scale is chosen large enough to separate the whole tail of a word. -/
structure Scale (m : ℕ) (R D : ℝ) : Prop where
  one : 1 ≤ R
  large : (4 * (m : ℝ) + 8) * R ≤ D

theorem Scale.pos (s : Scale m R D) : 0 < D := by
  have h : 0 < R := lt_of_lt_of_le zero_lt_one s.one
  exact lt_of_lt_of_le (by positivity) s.large

theorem Scale.six (s : Scale m R D) : 6 * R ≤ D := by
  apply le_trans _ s.large
  exact mul_le_mul_of_nonneg_right (by linarith [(show 0 ≤ (m : ℝ) from by positivity)])
    (zero_le_one.trans s.one)

/-- Separation of distinct real values, in relative error. -/
def Separated (f : U → ℝ) (R : ℝ) : Prop :=
  Function.Injective f ∧ ∀ x y, x ≠ y → |f x| ≤ R * |f x - f y|

/-- A condition on pairs in the particular word. -/
def NoOpp (f : U → ℝ) (R : ℝ) (m : ℕ) (w : ℕ → U) : Prop :=
  ∀ i < m, ∀ j < m, i ≠ j → |f (w i)| ≤ R * |f (w i) + f (w j)|

/-- A descending word together with the indices at which a cluster ends. -/
structure Sorted (f : U → ℝ) (D : ℝ) (m : ℕ) (t : Finset ℕ) (w : ℕ → U) : Prop where
  mono : ∀ i j, i ≤ j → j < m → |f (w j)| ≤ |f (w i)|
  cut : ∀ i < m, i ∈ t ↔ i + 1 = m ∨ D * |f (w (i+1))| < |f (w i)|

def Vanishes (f : U → ℝ) (m : ℕ) (w : ℕ → U) : Prop :=
  ∑ i ∈ range m, f (w i) = 0

def Near (D a b : ℝ) : Prop := |a| ≤ D * |b| ∧ |b| ≤ D * |a|

theorem Sorted.after_gap (s : Scale m R D) (h : Sorted f D m t w)
    (hz : Vanishes f m w) {i : ℕ} (hi : i < m) (he : i ∈ t) :
    4 * R * |(∑ j ∈ range i, f (w j)) + f (w i)| ≤ |f (w i)| := by
  let n := m - (i+1)
  have hn : i+1+n = m := Nat.add_sub_of_le hi
  have hv : (∑ j ∈ range i, f (w j)) + f (w i) =
      -(∑ j ∈ range n, f (w (i+1+j))) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← sum_range_succ, ← sum_range_add, hn]
    exact hz
  have hd := s.pos
  have ht (j : ℕ) (hj : j ∈ range n) :
      D * |f (w (i+1+j))| ≤ |f (w i)| := by
    have hji : i+1+j < m := hn ▸ Nat.add_lt_add_left (mem_range.mp hj) (i+1)
    have hlt : D * |f (w (i+1))| < |f (w i)| :=
      ((h.cut i hi).mp he).resolve_left (by omega)
    exact (mul_le_mul_of_nonneg_left (h.mono _ _ (Nat.le_add_right _ _) hji) hd.le).trans hlt.le
  have hb : D * |∑ j ∈ range n, f (w (i+1+j))| ≤ (m:ℝ) * |f (w i)| := by
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hd.le).trans
    rw [mul_sum]
    apply (sum_le_sum ht).trans
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ m from Nat.sub_le _ _))
      (abs_nonneg _)
  rw [hv, abs_neg]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = (4 * R) * (D * |∑ j ∈ range n, f (w (i+1+j))|) := by ring
    _ ≤ (4 * R) * ((m:ℝ) * |f (w i)|) :=
      mul_le_mul_of_nonneg_left hb (by linarith [s.one])
    _ = (4 * (m:ℝ) * R) * |f (w i)| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [s.one, s.large]) (abs_nonneg _)

private theorem end_eq {x y c R : ℝ} (hr : 1 ≤ R)
    (hx : 4 * R * |c + x| ≤ |x|) (hy : 4 * R * |c + y| ≤ |y|)
    (he : |x| ≤ R * |x-y|) (he' : |y| ≤ R * |y-x|) : x = y := by
  have ht : |x-y| ≤ |c+x| + |c+y| := by
    simpa only [add_sub_add_left_eq_sub] using abs_sub (c+x) (c+y)
  rw [abs_sub_comm y x] at he'
  have hn := mul_le_mul_of_nonneg_left ht (show 0 ≤ R from zero_le_one.trans hr)
  have hs : R * |x-y| ≤ 0 := by linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hs (zero_lt_one.trans_le hr)) (abs_nonneg _)))

theorem Sorted.unique_end (s : Scale m R D) (hs : Separated f R)
    (h : Sorted f D m t w) (h' : Sorted f D m t w')
    (hz : Vanishes f m w) (hz' : Vanishes f m w')
    {i : ℕ} (hi : i < m) (he : i ∈ t) (hp : ∀ j < i, w' j = w j) :
    w' i = w i := by
  have hsum : (∑ j ∈ range i, f (w' j)) = ∑ j ∈ range i, f (w j) :=
    sum_congr rfl fun j hj => congrArg f (hp j (mem_range.mp hj))
  have hy := h'.after_gap s hz' hi he
  rw [hsum] at hy
  by_contra hne
  exact hne (hs.1 (end_eq s.one hy (h.after_gap s hz hi he)
    (hs.2 _ _ hne) (hs.2 _ _ (Ne.symm hne))))

private theorem short_pair {a b c : ℝ} (hr : 1 ≤ R)
    (ho : |a| ≤ R * |a+b|) (hab : |b| ≤ |a|)
    (ht : 4 * R * |c+a+b| ≤ |b|) : |a| ≤ 2 * R * |c| ∧ |c| ≤ 3 * |a| := by
  have h1 : |a+b| ≤ |c+a+b| + |c| := by
    simpa only [show c+a+b-c = a+b by ring] using abs_sub (c+a+b) c
  have h2 : |c| ≤ |c+a+b| + |a+b| := by
    simpa only [show c+a+b-(a+b) = c by ring] using abs_sub (c+a+b) (a+b)
  have hx := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hr)
  have hy := mul_le_mul_of_nonneg_right hr (abs_nonneg (c+a+b))
  exact ⟨by linarith, by linarith [abs_add_le a b, abs_nonneg (c+a+b)]⟩

theorem Sorted.pair_bound (s : Scale m R D) (h : Sorted f D m t w)
    (hz : Vanishes f m w) (ho : NoOpp f R m w) {i : ℕ}
    (hi : i+1 < m) (he : i+1 ∈ t) :
    |f (w i)| ≤ 2 * R * |∑ j ∈ range i, f (w j)| ∧
      |∑ j ∈ range i, f (w j)| ≤ 3 * |f (w i)| := by
  have ht := h.after_gap s hz hi he
  rw [sum_range_succ] at ht
  exact short_pair s.one (ho i (by omega) (i+1) hi (by omega))
    (h.mono _ _ (by omega) hi) ht

theorem Sorted.near_pair (s : Scale m R D)
    (h : Sorted f D m t w) (h' : Sorted f D m t w')
    (hz : Vanishes f m w) (hz' : Vanishes f m w')
    (ho : NoOpp f R m w) (ho' : NoOpp f R m w')
    {i : ℕ} (hi : i+1 < m) (he : i+1 ∈ t) (hp : ∀ j < i, w' j = w j) :
    Near D (f (w' i)) (f (w i)) := by
  have hx := h.pair_bound s hz ho hi he
  have hy := h'.pair_bound s hz' ho' hi he
  have hsum : (∑ j ∈ range i, f (w' j)) = ∑ j ∈ range i, f (w j) :=
    sum_congr rfl fun j hj => congrArg f (hp j (mem_range.mp hj))
  rw [hsum] at hy
  have ha (a b c : ℝ) (h1 : |a| ≤ 2 * R * |c|) (h2 : |c| ≤ 3 * |b|) :
      |a| ≤ D * |b| := by
    apply h1.trans
    apply (mul_le_mul_of_nonneg_left h2 (by linarith [s.one] : 0 ≤ 2 * R)).trans
    rw [show 2 * R * (3 * |b|) = 6 * R * |b| by ring]
    exact mul_le_mul_of_nonneg_right s.six (abs_nonneg _)
  exact ⟨ha _ _ _ hy.1 hx.2, ha _ _ _ hx.1 hy.2⟩

end CubicCount

/-!
A counting estimate when many indices are cluster ends, and a bound for
the number of possible one-dimensional sequences of bins in all cases.
-/

namespace CubicCount

open Finset
open scoped Classical

variable {U α : Type*} {f : U → ℝ} {D R : ℝ} {m L W : ℕ} {t : Finset ℕ}

structure Layout (m : ℕ) (t : Finset ℕ) : Prop where
  sub : t ⊆ range m
  last : 0 < m → m - 1 ∈ t

def starts (m : ℕ) (t : Finset ℕ) : Finset ℕ :=
  (range m).filter fun i => i = 0 ∨ i - 1 ∈ t

def free (m : ℕ) (t : Finset ℕ) : Finset ℕ :=
  (starts m t).filter fun i => i ∉ t ∧ i + 1 ∉ t

@[simp] theorem mem_starts {i : ℕ} :
    i ∈ starts m t ↔ i < m ∧ (i = 0 ∨ i - 1 ∈ t) := by
  simp [starts]

@[simp] theorem mem_free {i : ℕ} :
    i ∈ free m t ↔ i ∈ starts m t ∧ i ∉ t ∧ i + 1 ∉ t := by
  simp only [free, mem_filter]

theorem Layout.num_starts (ht : Layout m t) : (starts m t).card ≤ t.card := by
  apply card_le_card_of_injOn (fun i => if i = 0 then m - 1 else i - 1)
  · intro i hi
    rcases mem_starts.mp hi with ⟨hi, h⟩
    change (if i = 0 then m - 1 else i - 1) ∈ t
    split
    · exact ht.last (by omega)
    · exact h.resolve_left (by assumption)
  · intro i hi j hj hij
    have hi' := (mem_starts.mp hi).1
    have hj' := (mem_starts.mp hj).1
    dsimp at hij
    split_ifs at hij <;> omega

theorem Layout.num_free (ht : Layout m t) :
    2 * (free m t).card ≤ (range m \ t).card := by
  let S := free m t
  have hdis : Disjoint S (S.image Nat.succ) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact (mem_free.mp hj).2.1 (by simpa using (mem_starts.mp (mem_free.mp hi).1).2)
  have hsub : S ∪ S.image Nat.succ ⊆ range m \ t := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨h0,h1,_⟩ := mem_free.mp h
      exact mem_sdiff.mpr ⟨mem_range.mpr (mem_starts.mp h0).1, h1⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨h0,h1,h2⟩ := mem_free.mp hj
      have hj' := (mem_starts.mp h0).1
      have hneq : m - 1 ≠ j := by
        intro he
        exact h1 (he ▸ ht.last (by omega))
      exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),h2⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injective _ Nat.succ_injective] at hcard
  rwa [two_mul]

theorem Layout.count_exp (ht : Layout m t) (hmany : 2*m ≤ 5*t.card) :
    (range m \ t).card + (free m t).card ≤ (9*m)/10 := by
  have h₁ := ht.num_free
  have h₂ := card_le_card ht.sub
  rw [card_range] at h₂
  rw [card_sdiff_of_subset ht.sub, card_range] at h₁ ⊢
  omega

theorem Sorted.near_prev {w : ℕ → U} (s : Scale m R D)
    (h : Sorted f D m t w) {i : ℕ} (hi : i < m) (ha : i ∉ starts m t) :
    Near D (f (w i)) (f (w (i-1))) := by
  have h0 : i ≠ 0 := fun h0 => ha (mem_starts.mpr ⟨hi, Or.inl h0⟩)
  have h1 : i-1 ∉ t := fun h1 => ha (mem_starts.mpr ⟨hi, Or.inr h1⟩)
  constructor
  · exact (h.mono _ _ (Nat.sub_le i 1) hi).trans
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith [s.six, s.one]))
  · apply le_of_not_gt
    intro hc
    apply h1
    apply (h.cut (i-1) (by omega)).mpr
    exact Or.inr (by simpa only [show i-1+1=i by omega] using hc)

variable [Fintype U]

/-- Discrete sizes may overestimate the geometric bounds. A bin is just
an integer index. The geometry enters through the two neighborhood bounds. -/
structure Axis (f : U → ℝ) (D : ℝ) (L W : ℕ) where
  bin : U → ℤ
  around : ℤ → Finset ℤ
  bins : (univ.image bin).card ≤ W * L
  band : ∀ i, (around i).card ≤ W
  fits : ∀ x y, Near D (f x) (f y) → bin x ∈ around (bin y)
  strip : ∀ y, (univ.filter fun x => Near D (f x) (f y)).card ≤ W * L
  total : Fintype.card U ≤ W * L^2

variable {s : Finset α} {X : ℕ → α → U}

theorem Axis.many_ends (a : Axis f D L W) (scale : Scale m R D)
    (hs : Separated f R) (hL : 0 < L) (hW : 0 < W) (ht : Layout m t)
    (hmany : 2*m ≤ 5*t.card)
    (hx : ∀ x ∈ s, Sorted f D m t (fun i => X i x) ∧
      Vanishes f m (fun i => X i x) ∧ NoOpp f R m (fun i => X i x))
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < m, X i y = X i x) → y = x) :
    s.card ≤ W^m * L^((9*m)/10) := by
  let cost (i : ℕ) := W * (if i ∈ range m \ t then L else 1) *
    (if i ∈ free m t then L else 1)
  apply card_le_of_costs s X m _ (fun i _ => cost i) hinj
  · intro x hxs i hi
    obtain ⟨h0, h1, h2⟩ := hx x hxs
    by_cases he : i ∈ t
    · have hu : (options s X i x).card ≤ 1 := by
        apply card_le_one.mpr
        intro b hb c hc
        obtain ⟨y,hy,hp,rfl⟩ := mem_options.mp hb
        obtain ⟨z,hz,hq,rfl⟩ := mem_options.mp hc
        obtain ⟨hy0,hy1,_⟩ := hx y hy
        obtain ⟨hz0,hz1,_⟩ := hx z hz
        exact hz0.unique_end scale hs hy0 hz1 hy1 hi he fun j hj =>
          (hp j hj).trans (hq j hj).symm
      exact hu.trans (Nat.succ_le_of_lt (by unfold cost; split_ifs <;> positivity))
    have hnt : i ∈ range m \ t := mem_sdiff.mpr ⟨mem_range.mpr hi, he⟩
    by_cases hf : i ∈ free m t
    · have hb := (card_le_univ (options s X i x)).trans a.total
      simpa only [cost, ite_eq_left hnt, ite_eq_left hf, pow_two, mul_assoc] using hb
    have hgoal : cost i = W * L := by simp only [cost, ite_eq_left hnt, ite_eq_right hf, mul_one]
    rw [hgoal]
    by_cases hst : i ∈ starts m t
    · have hn : i + 1 ∈ t := by
        by_contra h
        exact hf (mem_free.mpr ⟨hst, he, h⟩)
      apply le_trans _ (a.strip (X i x))
      apply card_le_card
      intro b hb
      obtain ⟨y,hy,hp,rfl⟩ := mem_options.mp hb
      obtain ⟨hy0,hy1,hy2⟩ := hx y hy
      exact mem_filter.mpr ⟨mem_univ _, h0.near_pair scale hy0 h1 hy1 h2 hy2
        (mem_range.mp (ht.sub hn)) hn hp⟩
    · apply le_trans _ (a.strip (X (i-1) x))
      apply card_le_card
      intro b hb
      obtain ⟨y,hy,hp,rfl⟩ := mem_options.mp hb
      have h0' : i ≠ 0 := fun hc => hst (mem_starts.mpr ⟨hi, Or.inl hc⟩)
      rw [← hp (i-1) (by omega)]
      exact mem_filter.mpr ⟨mem_univ _, (hx y hy).1.near_prev scale hi hst⟩
  · intro _ _
    have ht' : free m t ⊆ range m := fun i hi =>
      mem_range.mpr (mem_starts.mp (mem_free.mp hi).1).1
    unfold cost
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range, prod_ite_mem,
      prod_ite_mem, inter_eq_right.mpr sdiff_subset, inter_eq_right.mpr ht',
      prod_const, prod_const, mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (ht.count_exp hmany))

/-- Read a finite tuple at an integer index, extending by zero. -/
def readBin (i : ℕ) (v : Fin m → ℤ) : ℤ := if hi : i < m then v ⟨i, hi⟩ else 0

@[simp] theorem readBin_lt (v : Fin m → ℤ) {i : ℕ} (hi : i < m) :
    readBin i v = v ⟨i,hi⟩ := by simp [readBin, hi]

def axisWord (a : Axis f D L W) (m : ℕ) (X : ℕ → α → U) (x : α) (i : Fin m) :=
  a.bin (X i x)

theorem Axis.bin_count (a : Axis f D L W) (scale : Scale m R D)
    (hL : 0 < L) (ht : Layout m t)
    (hx : ∀ x ∈ s, Sorted f D m t (fun i => X i x)) :
    (s.image (axisWord a m X)).card ≤ W^m * L^t.card := by
  let cost (i : ℕ) := W * (if i ∈ starts m t then L else 1)
  apply card_le_of_costs _ readBin m _ (fun i _ => cost i)
  · intro x _ y _ hxy
    funext i
    simpa using hxy i i.isLt
  · intro x _ i hi
    by_cases hst : i ∈ starts m t
    · rw [show cost i = W * L by simp only [cost, ite_eq_left hst]]
      apply le_trans _ a.bins
      apply card_le_card
      intro c hc
      obtain ⟨y,hy,_,rfl⟩ := mem_options.mp hc
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      rw [readBin_lt _ hi]
      exact mem_image_of_mem _ (mem_univ _)
    · rw [show cost i = W by simp only [cost, ite_eq_right hst, mul_one]]
      apply le_trans _ (a.band (readBin (i-1) x))
      apply card_le_card
      intro c hc
      obtain ⟨y,hy,hp,rfl⟩ := mem_options.mp hc
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have h0 : i ≠ 0 := fun h0 => hst (mem_starts.mpr ⟨hi, Or.inl h0⟩)
      rw [← hp (i-1) (by omega), readBin_lt _ hi,
        readBin_lt _ (show i-1 < m by omega)]
      exact a.fits _ _ ((hx z hz).near_prev scale hi hst)
  · intro _ _
    have hsub : starts m t ⊆ range m := filter_subset _ _
    unfold cost
    rw [prod_mul_distrib, prod_const, card_range, prod_ite_mem, inter_eq_right.mpr hsub, prod_const]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL ht.num_starts)

end CubicCount

/-!
A relative power saving for zero sums with no opposite pair. All geometric
data enter through the two real coordinates and the size of a joint bin.
-/

namespace CubicCount

open Finset
open scoped Classical

variable {U : Type*} [Nonempty U] {f g : U → ℝ} {D R : ℝ}
  {m L W : ℕ} {x : Fin m → U}

structure WordOK (f : U → ℝ) (R : ℝ) (x : Fin m → U) : Prop where
  zero : ∑ i, f (x i) = 0
  noOpp : ∀ i j, i ≠ j → |f (x i)| ≤ R * |f (x i) + f (x j)|

noncomputable def atRank (σ : Equiv.Perm (Fin m)) (i : ℕ) (x : Fin m → U) : U :=
  if hi : i < m then x (σ ⟨i,hi⟩) else Classical.choice (inferInstance : Nonempty U)

@[simp] theorem atRank_lt (σ : Equiv.Perm (Fin m)) (x : Fin m → U) {i : ℕ} (hi : i < m) :
    atRank σ i x = x (σ ⟨i,hi⟩) := by simp [atRank, hi]

@[simp] theorem atRank_symm (σ : Equiv.Perm (Fin m)) (x : Fin m → U) (i : Fin m) :
    atRank σ (σ.symm i) x = x i := by rw [atRank_lt _ _ (σ.symm i).isLt]; simp

theorem atRank_injective (σ : Equiv.Perm (Fin m)) {x y : Fin m → U}
    (h : ∀ i < m, atRank σ i y = atRank σ i x) : y = x := by
  funext i
  simpa only [atRank_symm] using h (σ.symm i) (σ.symm i).isLt

theorem WordOK.vanishes (h : WordOK f R x) (σ : Equiv.Perm (Fin m)) :
    Vanishes f m (fun i => atRank σ i x) := by
  unfold Vanishes
  rw [← Fin.sum_univ_eq_sum_range]
  apply Eq.trans _ ((Equiv.sum_comp σ fun i => f (x i)).trans h.zero)
  exact sum_congr rfl fun i _ => by simp only [atRank_lt _ _ i.isLt]

theorem WordOK.no_opp (h : WordOK f R x) (σ : Equiv.Perm (Fin m)) :
    NoOpp f R m (fun i => atRank σ i x) := by
  intro i hi j hj hij
  simp only [atRank_lt _ _ hi, atRank_lt _ _ hj]
  exact h.noOpp _ _ fun he => hij (congrArg Fin.val (σ.injective he))

noncomputable def shape (f : U → ℝ) (D : ℝ) (x : Fin m → U) :
    Equiv.Perm (Fin m) × Finset ℕ :=
  let σ := Tuple.sort fun i => -|f (x i)|
  (σ,(range m).filter fun i => i+1=m ∨
    D * |f (atRank σ (i+1) x)| < |f (atRank σ i x)|)

theorem shape_good {σ : Equiv.Perm (Fin m)} {t : Finset ℕ}
    (he : shape f D x = (σ,t)) :
    Layout m t ∧ Sorted f D m t (fun i => atRank σ i x) := by
  simp only [shape, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  refine ⟨⟨filter_subset _ _,fun hm => mem_filter.mpr
    ⟨mem_range.mpr (by omega), Or.inl (by omega)⟩⟩,?_,?_⟩
  · intro i j hij hj
    have hi : i < m := lt_of_le_of_lt hij hj
    simp only [atRank_lt _ _ hi,atRank_lt _ _ hj]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -|f (x i)|)
      (show (⟨i,hi⟩ : Fin m) ≤ ⟨j,hj⟩ from hij))
  · intro i hi
    simp only [mem_filter, mem_range, hi, true_and]

def shapeSpace (m : ℕ) : Finset (Equiv.Perm (Fin m) × Finset ℕ) :=
  univ ×ˢ (range m).powerset

theorem shapeSpace_card (m : ℕ) :
    (shapeSpace m).card = m.factorial * 2^m := by
  simp [shapeSpace, Fintype.card_perm]

theorem shape_mem (f : U → ℝ) (D : ℝ) (x : Fin m → U) :
    shape f D x ∈ shapeSpace m := by
  exact mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (filter_subset _ _)⟩

variable [Fintype U] {s : Finset (Fin m → U)}

def JointBound (a : Axis f D L W) (b : Axis g D L W) : Prop :=
  ∀ r s, (univ.filter fun u => a.bin u = r ∧ b.bin u = s).card ≤ W

theorem joint_count (a : Axis f D L W) (b : Axis g D L W) (hab : JointBound a b)
    (σ ρ : Equiv.Perm (Fin m)) (r q : Fin m → ℤ)
    (h : ∀ x ∈ s, (axisWord a m (atRank σ) x, axisWord b m (atRank ρ) x) = (r,q)) :
    s.card ≤ W^m := by
  apply card_le_of_costs s (atRank (Equiv.refl _)) m _ (fun _ _ => W)
    (fun _ _ _ _ => atRank_injective _)
  · intro x _ i hi
    let j : Fin m := ⟨i,hi⟩
    apply le_trans _ (hab (r (σ.symm j)) (q (ρ.symm j)))
    apply card_le_card
    intro u hu
    obtain ⟨y,hy,_,rfl⟩ := mem_options.mp hu
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (h y hy)
    have hu₁ := congrFun h₁ (σ.symm j)
    have hu₂ := congrFun h₂ (ρ.symm j)
    simp only [axisWord, atRank_symm] at hu₁ hu₂
    rw [atRank_lt _ _ hi, Equiv.refl_apply]
    exact mem_filter.mpr ⟨mem_univ _,hu₁,hu₂⟩
  · intro _ _
    simp

theorem count_by_axes (a : Axis f D L W) (b : Axis g D L W) (hab : JointBound a b)
    (σ ρ : Equiv.Perm (Fin m)) :
    s.card ≤ W^m * ((s.image (axisWord a m (atRank σ))).card *
      (s.image (axisWord b m (atRank ρ))).card) := by
  rw [← card_product]
  apply card_le_mul_card_image_of_maps_to (s := s)
    (t := (s.image (axisWord a m (atRank σ))) ×ˢ (s.image (axisWord b m (atRank ρ))))
    (f := fun x => (axisWord a m (atRank σ) x,axisWord b m (atRank ρ) x))
    (fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩)
  rintro ⟨r,q⟩ _
  exact joint_count a b hab σ ρ r q fun _ hy => (mem_filter.mp hy).2

theorem fixed_shape_count (a : Axis f D L W) (b : Axis g D L W) (hab : JointBound a b)
    (scale : Scale m R D) (hf : Separated f R) (hg : Separated g R)
    (hL : 0 < L) (hW : 0 < W)
    {σ ρ : Equiv.Perm (Fin m)} {t u : Finset ℕ}
    (hok : ∀ x ∈ s, WordOK f R x ∧ WordOK g R x)
    (hshape : ∀ x ∈ s, shape f D x = (σ,t) ∧ shape g D x = (ρ,u)) :
    s.card ≤ (W^m)^3 * L^((9*m)/10) := by
  rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  have ht := (shape_good (hshape x hx).1).1
  have hu := (shape_good (hshape x hx).2).1
  have hle : W^m * L^((9*m)/10) ≤ (W^m)^3 * L^((9*m)/10) := by
    apply Nat.mul_le_mul_right
    exact le_self_pow₀ (by exact Nat.succ_le_of_lt (by positivity)) (by decide)
  by_cases h₁ : 2*m ≤ 5*t.card
  · apply le_trans _ hle
    apply a.many_ends (X := atRank σ) scale hf hL hW ht h₁
    · intro y hy
      exact ⟨(shape_good (hshape y hy).1).2, (hok y hy).1.vanishes σ, (hok y hy).1.no_opp σ⟩
    · exact fun _ _ _ _ => atRank_injective σ
  by_cases h₂ : 2*m ≤ 5*u.card
  · apply le_trans _ hle
    apply b.many_ends (X := atRank ρ) scale hg hL hW hu h₂
    · intro y hy
      exact ⟨(shape_good (hshape y hy).2).2, (hok y hy).2.vanishes ρ, (hok y hy).2.no_opp ρ⟩
    · exact fun _ _ _ _ => atRank_injective ρ
  apply (count_by_axes a b hab σ ρ).trans
  have ha := a.bin_count (s:=s) (X:=atRank σ) scale hL ht
    fun y hy => (shape_good (hshape y hy).1).2
  have hb := b.bin_count (s:=s) (X:=atRank ρ) scale hL hu
    fun y hy => (shape_good (hshape y hy).2).2
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)).trans
  calc
    _ = (W^m)^3 * L^(t.card+u.card) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by omega))

/-- Zero words in two separated real embeddings, excluding opposite pairs. -/
theorem count_zero_words (a : Axis f D L W) (b : Axis g D L W) (hab : JointBound a b)
    (scale : Scale m R D) (hf : Separated f R) (hg : Separated g R)
    (hL : 0 < L) (hW : 0 < W)
    (hok : ∀ x ∈ s, WordOK f R x ∧ WordOK g R x) :
    s.card ≤ (W^m)^3 * L^((9*m)/10) * (m.factorial * 2^m)^2 := by
  rw [← shapeSpace_card, pow_two, ← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=fun x => (shape f D x, shape g D x))
    (fun x _ => mem_product.mpr ⟨shape_mem _ _ _, shape_mem _ _ _⟩)
  rintro ⟨⟨σ,t⟩,⟨ρ,u⟩⟩ _
  exact fixed_shape_count a b hab scale hf hg hL hW
    (fun x hx => hok x (mem_filter.mp hx).1)
    (fun _ hx => Prod.mk.inj (mem_filter.mp hx).2)

end CubicCount

/-!
A directed edge estimate. Each direction admits a cut preserving every
other direction. At a cut, charge both kinds of crossing to the smaller side.
-/

namespace CubicCount

open Finset
open scoped Classical

variable {ι V : Type*} [AddCommGroup V] {I : Finset ι} {e : ι → V}

def Clean (I : Finset ι) (e : ι → V) : Prop :=
  ∀ i ∈ I, ∀ x : V, ∃ P : V → Prop, P x ∧ ¬P (x - e i) ∧
    ∀ j ∈ I, j ≠ i → ∀ z, P (z - e j) ↔ P z

noncomputable def edges (I : Finset ι) (e : ι → V) (S : Finset V) : Finset (V × ι) :=
  (S ×ˢ I).filter fun v => v.1 - e v.2 ∈ S

@[simp] theorem mem_edges {S : Finset V} {x : V} {i : ι} :
    (x,i) ∈ edges I e S ↔ (x ∈ S ∧ i ∈ I) ∧ x - e i ∈ S := by
  simp [edges]

theorem split_edges (S : Finset V) (i : ι) (P : V → Prop) [DecidablePred P]
    (hp : ∀ j ∈ I, j ≠ i → ∀ z, P (z - e j) ↔ P z) :
    (edges I e S).card ≤ (edges I e (S.filter P)).card +
      (edges I e (S.filter fun v => ¬ P v)).card + 2 * (S.filter P).card := by
  let T := S.filter P
  let U := S.filter fun v => ¬P v
  let B := T ∪ T.image (fun x => x + e i)
  have hsub : edges I e S ⊆ (edges I e T ∪ edges I e U) ∪ B ×ˢ {i} := by
    rintro ⟨x,j⟩ h
    obtain ⟨⟨hx,hj⟩,hy⟩ := mem_edges.mp h
    by_cases hpx : P x
    · have ht : x ∈ T := mem_filter.mpr ⟨hx,hpx⟩
      by_cases hpy : P (x-e j)
      · exact mem_union_left _ (mem_union_left _ (mem_edges.mpr
          ⟨⟨ht,hj⟩,mem_filter.mpr ⟨hy,hpy⟩⟩))
      · have he : j = i := by
          by_contra hn
          exact hpy ((hp j hj hn x).mpr hpx)
        exact mem_union_right _ (mem_product.mpr
          ⟨mem_union_left _ ht,mem_singleton.mpr he⟩)
    · have hu : x ∈ U := mem_filter.mpr ⟨hx,hpx⟩
      by_cases hpy : P (x-e j)
      · have he : j = i := by
          by_contra hn
          exact hpx ((hp j hj hn x).mp hpy)
        subst j
        have hxt : x-e i ∈ T := mem_filter.mpr ⟨hy,hpy⟩
        exact mem_union_right _ (mem_product.mpr
          ⟨mem_union_right _ (mem_image.mpr ⟨_,hxt,sub_add_cancel _ _⟩),mem_singleton_self _⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_edges.mpr
          ⟨⟨hu,hj⟩,mem_filter.mpr ⟨hy,hpy⟩⟩))
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (card_union_le _ _) ?_
  rw [card_product, card_singleton, mul_one, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

private theorem log_charge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b) :
    4*a*Real.log a + 4*b*Real.log b + 2*a ≤ 4*(a+b)*Real.log (a+b) := by
  have ht := Real.log_le_log (by positivity : 0 < 2*a) (show 2*a ≤ a+b by linarith)
  rw [Real.log_mul (by norm_num) ha.ne'] at ht
  have h₁ := mul_le_mul_of_nonneg_left ht ha.le
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_log hb (show b ≤ a+b by linarith)) hb.le
  have h₃ := mul_lt_mul_of_pos_left Real.log_two_gt_d9 ha
  linarith

theorem card_edges (hc : Clean I e) (S : Finset V) :
    ((edges I e S).card : ℝ) ≤ 4 * S.card * Real.log S.card := by
  refine Finset.strongInductionOn S ?_
  intro S ih
  rcases (edges I e S).eq_empty_or_nonempty with h | ⟨⟨x,i⟩,hx⟩
  · rw [h, card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  obtain ⟨⟨hx,hi⟩,hy⟩ := mem_edges.mp hx
  obtain ⟨P,hx',hy',hp⟩ := hc i hi x
  let T := S.filter P
  let U := S.filter fun v => ¬P v
  have ht : T ⊂ S := filter_ssubset.mpr ⟨_,hy,hy'⟩
  have hu : U ⊂ S := filter_ssubset.mpr ⟨_,hx,not_not.mpr hx'⟩
  have ht' : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩)
  have hu' : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    ⟨_,mem_filter.mpr ⟨hy,hy'⟩⟩)
  have hcount : (T.card:ℝ)+U.card = S.card := by
    exact_mod_cast (show T.card+U.card = S.card from card_filter_add_card_filter_not P)
  rcases le_total (T.card:ℝ) U.card with hle | hle
  · have hb : ((edges I e S).card:ℝ) ≤
        (edges I e T).card + ((edges I e U).card:ℝ) + 2*T.card := by
      exact_mod_cast split_edges S i P hp
    rw [← hcount]
    exact hb.trans ((add_le_add_left (add_le_add (ih _ ht) (ih _ hu)) _).trans
      (log_charge ht' hu' hle))
  · have hc' : (edges I e S).card ≤
        (edges I e U).card + (edges I e T).card + 2*U.card := by
      have hh := split_edges S i (fun v => ¬ P v)
        (I := I) (e := e) (fun j hj hj' z => not_congr (hp j hj hj' z))
      simpa only [T, U, not_not] using hh
    have hb : ((edges I e S).card:ℝ) ≤
        (edges I e U).card + ((edges I e T).card:ℝ) + 2*U.card := by
      exact_mod_cast hc'
    rw [← hcount, add_comm (T.card:ℝ)]
    exact hb.trans ((add_le_add_left (add_le_add (ih _ hu) (ih _ ht)) _).trans
      (log_charge hu' ht' hle))

theorem edge_sum (hc : Clean I e) (S : Finset V) :
    (∑ x ∈ S, (I.filter fun i => x - e i ∈ S).card) ≤
      S.card * ⌈4 * Real.log S.card⌉₊ := by
  have he : (∑ x ∈ S, (I.filter fun i => x - e i ∈ S).card) = (edges I e S).card := by
    unfold edges
    have hh := sum_boole (R := ℕ) (fun z : V × ι => z.1 - e z.2 ∈ S) (S ×ˢ I)
    rw [sum_product] at hh
    simpa only [sum_boole, Nat.cast_id] using hh
  rw [he]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine (card_edges hc S).trans ?_
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

end CubicCount

/-!
Selecting independent labels modulo linear relations. One additional
vector is held fixed, accounting for the unpaired displacements.
-/

namespace CubicCount

open Finset Module Submodule
open scoped Classical

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {I G : Finset ι} {e : ι → V}

def dirSpan (K : Type*) [Field K] [Module K V] (e : ι → V) (I : Finset ι) :
    Submodule K V := Submodule.span K (e '' (I : Set ι))

theorem dir_mem {i : ι} (hi : i ∈ I) : e i ∈ dirSpan K e I :=
  subset_span ⟨i,hi,rfl⟩

theorem dir_mono (h : G ⊆ I) : dirSpan K e G ≤ dirSpan K e I :=
  span_mono (Set.image_mono (show (G : Set ι) ⊆ I from h))

theorem dir_le {R : Submodule K V} (h : ∀ i ∈ I, e i ∈ R) : dirSpan K e I ≤ R := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

theorem dir_rank (e : ι → V) (I : Finset ι) :
    finrank K (dirSpan K e I) ≤ I.card := by
  have h := finrank_span_finset_le_card (R := K) (I.image e)
  rw [coe_image] at h
  exact h.trans card_image_le

def Irredundant (P : Submodule K V) (e : ι → V) (G : Finset ι) : Prop :=
  ∀ i ∈ G, e i ∉ P ⊔ dirSpan K e (G.erase i)

theorem Clean.of_irredundant {P R : Submodule K V} (h : R ≤ P)
    (hg : Irredundant P e G) : Clean G (fun i => R.mkQ (e i)) := by
  intro i hi x
  let N := P ⊔ dirSpan K e (G.erase i)
  let Q := N.map R.mkQ
  have he : R.mkQ (e i) ∉ Q := by
    intro hm
    obtain ⟨y, hy, heq⟩ := mem_map.mp hm
    have hd : e i - y ∈ R := (Submodule.Quotient.eq R).mp heq.symm
    exact hg i hi (by
      have hr : R ≤ N := le_trans h le_sup_left
      simpa only [sub_add_cancel] using N.add_mem (hr hd) hy)
  refine ⟨fun v => x - v ∈ Q,by simp,by simpa only [sub_sub_cancel] using he,?_⟩
  intro j hj hne z
  have hj' : R.mkQ (e j) ∈ Q :=
    mem_map.mpr ⟨_, (show dirSpan K e (G.erase i) ≤ N from le_sup_right)
      (dir_mem (mem_erase.mpr ⟨hne,hj⟩)), rfl⟩
  dsimp only
  rw [show x - (z - R.mkQ (e j)) = x - z + R.mkQ (e j) by abel]
  exact Q.add_mem_iff_left hj'

variable [FiniteDimensional K V]

theorem rank_sup_bound (P Q : Submodule K V) :
    finrank K (P ⊔ Q : Submodule K V) ≤ finrank K P + finrank K Q := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
  omega

theorem rank_of_irredundant {P : Submodule K V} (h : Irredundant P e G) :
    finrank K P + G.card ≤ finrank K (P ⊔ dirSpan K e G : Submodule K V) := by
  induction G using Finset.induction_on with
  | empty =>
    rw [card_empty, Nat.add_zero]
    exact Submodule.finrank_mono le_sup_left
  | @insert i G hi ih =>
    have hg : Irredundant P e G := by
      intro j hj he
      apply h j (mem_insert_of_mem hj)
      refine (show P ⊔ dirSpan K e (G.erase j) ≤
          P ⊔ dirSpan K e ((insert i G).erase j) from
        sup_le_sup_left (dir_mono ?_) _) he
      exact erase_subset_erase _ (subset_insert _ _)
    have hlt : P ⊔ dirSpan K e G < P ⊔ dirSpan K e (insert i G) := by
      apply lt_of_le_of_ne (sup_le_sup_left (dir_mono (subset_insert _ _)) _)
      intro he
      apply h i (mem_insert_self i G)
      rw [erase_insert hi, he]
      exact (show dirSpan K e (insert i G) ≤ P ⊔ dirSpan K e (insert i G) from le_sup_right)
        (dir_mem (mem_insert_self _ _))
    rw [card_insert_of_notMem hi, ← Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (ih hg) (Submodule.finrank_lt_finrank_of_lt hlt)

structure Frame (K : Type*) [Field K] [Module K V] (d : V) (e : ι → V) (I : Finset ι) : Prop where
  dimension : finrank K V = I.card + 1
  full : Submodule.span K ({d} : Set V) ⊔ dirSpan K e I = ⊤

def origin (R : Submodule K V) (d : V) : Submodule K V :=
  R ⊔ Submodule.span K ({d} : Set V)

structure Selected (R : Submodule K V) (d : V) (e : ι → V)
    (I G : Finset ι) : Prop where
  sub : G ⊆ I
  full : origin R d ⊔ dirSpan K e G = ⊤
  clean : Irredundant (origin R d) e G
  size : finrank K R + G.card = I.card

theorem origin_rank {R : Submodule K V} {d : V} (h : d ∉ R) :
    finrank K (origin R d) = finrank K R + 1 := by
  have hlt : R < origin R d := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro he
    apply h
    rw [he]
    exact (show Submodule.span K ({d} : Set V) ≤ origin R d from le_sup_right)
      (subset_span (Set.mem_singleton d))
  have hb := Submodule.finrank_lt_finrank_of_lt hlt
  have hu := rank_sup_bound R (Submodule.span K ({d} : Set V))
  have h1 : finrank K (Submodule.span K ({d} : Set V)) ≤ 1 := by
    simpa using (finrank_span_le_card (R := K) ({d} : Set V))
  exact le_antisymm (hu.trans (Nat.add_le_add_left h1 _)) hb

theorem Frame.select {d : V} (hd : Frame K d e I) {R : Submodule K V} (h : d ∉ R) :
    ∃ G, Selected R d e I G := by
  let P := origin R d
  let F := I.powerset.filter fun J => P ⊔ dirSpan K e J = ⊤
  have hf : I ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr Subset.rfl, top_unique ?_⟩
    rw [← hd.full]
    exact sup_le_sup_right (show Submodule.span K ({d} : Set V) ≤ P from le_sup_right) _
  obtain ⟨G,hG,hmin⟩ := F.exists_min_image Finset.card ⟨I,hf⟩
  obtain ⟨hsub,htop⟩ := mem_filter.mp hG
  have hsub' := mem_powerset.mp hsub
  have hir : Irredundant P e G := by
    intro i hi he
    apply (card_erase_lt_of_mem hi).not_ge
    apply hmin
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub'),top_unique ?_⟩
    rw [← htop]
    refine sup_le le_sup_left (dir_le fun j hj => ?_)
    by_cases heq : j = i
    · exact heq.symm ▸ he
    exact (show dirSpan K e (G.erase i) ≤ P ⊔ dirSpan K e (G.erase i) from le_sup_right)
      (dir_mem (mem_erase.mpr ⟨heq,hj⟩))
  refine ⟨G,hsub',htop,hir,?_⟩
  have hl := rank_of_irredundant hir
  have hu := rank_sup_bound P (dirSpan K e G)
  have hd' := dir_rank (K := K) e G
  have hp : finrank K P = finrank K R + 1 := origin_rank h
  rw [htop, finrank_top, hd.dimension] at hl hu
  omega

omit [FiniteDimensional K V] in
theorem Selected.proj_clean {d : V} {R : Submodule K V} (h : Selected R d e I G) :
    Clean G (fun i => R.mkQ (e i)) :=
  Clean.of_irredundant le_sup_left h.clean

omit [FiniteDimensional K V] in
theorem Selected.determine {d : V} {R : Submodule K V} (h : Selected R d e I G)
    {a b : V →ₗ[K] K} (ha : R ≤ a.ker) (hb : R ≤ b.ker)
    (hd : a d = b d) (hg : ∀ i ∈ G, a (e i) = b (e i)) : a = b := by
  have ht : origin R d ⊔ dirSpan K e G ≤ (a-b).ker := by
    refine sup_le (sup_le ?_ ?_) (dir_le fun i hi => ?_)
    · intro v hv
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.mem_ker.mp (ha hv),
        LinearMap.mem_ker.mp (hb hv),sub_zero]
    · refine Submodule.span_le.mpr ?_
      rintro _ (rfl : _ = d)
      exact LinearMap.mem_ker.mpr (by simp [hd])
    · exact LinearMap.mem_ker.mpr (by simp [hg i hi])
  rw [h.full] at ht
  ext v
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (ht (Submodule.mem_top : v ∈ (⊤ : Submodule K V))))

end CubicCount

/-!
Recording the independent equalities of visited positions.
The records determine the relation space at every earlier time.
-/

namespace CubicCount

open Finset Module Submodule
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {w w' : ℕ → V} {a a' : V →ₗ[K] K} {m n : ℕ}

def relations (w : ℕ → V) (a : V →ₗ[K] K) (n : ℕ) : Submodule K V :=
  span K {v | ∃ i j, i ≤ j ∧ j ≤ n ∧ a (w i) = a (w j) ∧ v = w j - w i}

theorem relations_mono (h : m ≤ n) : relations w a m ≤ relations w a n := by
  apply span_mono
  rintro v ⟨i,j,hij,hj,h₁,h₂⟩
  exact ⟨i,j,hij,hj.trans h,h₁,h₂⟩

theorem relations_le {P : Submodule K V}
    (h : ∀ i j, i ≤ j → j ≤ n → a (w i) = a (w j) → w j - w i ∈ P) :
    relations w a n ≤ P := by
  apply span_le.mpr
  rintro _ ⟨i,j,hij,hj,h₁,rfl⟩
  exact h i j hij hj h₁

theorem diff_mem {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (he : a (w i) = a (w j)) :
    w j - w i ∈ relations w a n := by
  rcases le_total i j with h | h
  · exact subset_span ⟨i,j,h,hj,he,rfl⟩
  · rw [← neg_sub]
    exact (relations w a n).neg_mem (subset_span ⟨j,i,h,hi,he.symm,rfl⟩)

theorem rel_ker : relations w a n ≤ a.ker := by
  apply relations_le
  intro i j _ _ h
  exact LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self])

theorem quotient_eq_iff {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (relations w a n).mkQ (w i) = (relations w a n).mkQ (w j) ↔
      a (w i) = a (w j) := by
  rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq]
  constructor
  · intro hv
    exact sub_eq_zero.mp ((map_sub a _ _).symm.trans (LinearMap.mem_ker.mp (rel_ker hv)))
  · exact fun h => diff_mem hj hi h.symm

def records (K : Type*) [Field K] [Module K V] (w : ℕ → V)
    (E : Finset (ℕ × ℕ)) (n : ℕ) : Submodule K V :=
  span K {v | ∃ p ∈ E, p.1 ≤ n ∧ p.2 ≤ n ∧ v = w p.2 - w p.1}

theorem records_same (K : Type*) [Field K] [Module K V] (E : Finset (ℕ × ℕ))
    (h : ∀ i ≤ n, w i = w' i) : records K w E n = records K w' E n := by
  unfold records
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun h₁ =>
    and_congr_right fun h₂ => ?_
  rw [h _ h₁,h _ h₂]

structure History (w : ℕ → V) (a : V →ₗ[K] K) (n : ℕ) (E : Finset (ℕ × ℕ)) : Prop where
  sub : E ⊆ range (n+1) ×ˢ range (n+1)
  sound : ∀ p ∈ E, a (w p.1) = a (w p.2)
  bound : E.card ≤ finrank K (relations w a n)
  covers : ∀ i ≤ n, relations w a i ≤ records K w E i

variable {E : Finset (ℕ × ℕ)}

theorem History.record_eq (h : History w a n E) {i : ℕ} (hi : i ≤ n) :
    relations w a i = records K w E i := by
  apply le_antisymm (h.covers i hi)
  apply span_le.mpr
  rintro _ ⟨p,hp,hi,hj,rfl⟩
  exact diff_mem hi hj (h.sound p hp)

theorem History.common (h : History w a n E) (h' : History w' a' n E)
    {i : ℕ} (hi : i ≤ n) (he : ∀ j ≤ i, w j = w' j) :
    relations w a i = relations w' a' i := by
  rw [h.record_eq hi, h'.record_eq hi]
  exact records_same K E he

theorem History.growing (h : History w a n E) {i : ℕ} (hi : i+1 ≤ n)
    (hg : relations w a i ≠ relations w a (i+1)) :
    ∃ p ∈ E, max p.1 p.2 = i+1 := by
  by_contra! hn
  apply hg
  apply le_antisymm (relations_mono (Nat.le_succ _))
  rw [h.record_eq hi, h.record_eq (by omega : i ≤ n)]
  apply span_mono
  rintro _ ⟨p,hp,h₁,h₂,rfl⟩
  have := hn p hp
  exact ⟨p,hp,by omega,by omega,rfl⟩

private theorem old_collision (hg : relations w a n ≠ relations w a (n+1)) :
    ∃ i ≤ n, a (w i) = a (w (n+1)) := by
  by_contra! hn
  apply hg
  apply le_antisymm (relations_mono (Nat.le_succ _))
  apply relations_le
  intro i j hij hj he
  by_cases h : j ≤ n
  · exact diff_mem (hij.trans h) h he
  have h' : j = n+1 := by omega
  subst j
  by_cases hi : i ≤ n
  · exact False.elim (hn i hi he)
  rw [show i = n+1 by omega,sub_self]
  exact zero_mem _

variable [FiniteDimensional K V]

theorem exists_history (w : ℕ → V) (a : V →ₗ[K] K) (n : ℕ) :
    ∃ E, History w a n E := by
  induction n with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,by simp,?_⟩
    intro n hn
    apply relations_le
    intro i j hij hj _
    rw [show i = j by omega, sub_self]
    exact zero_mem _
  | succ n ih =>
    obtain ⟨E,he⟩ := ih
    have hsub : E ⊆ range (n+1+1) ×ˢ range (n+1+1) := by
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp (he.sub hp)
      exact mem_product.mpr ⟨range_mono (Nat.le_succ _) h₁, range_mono (Nat.le_succ _) h₂⟩
    by_cases hg : relations w a n = relations w a (n+1)
    · refine ⟨E,hsub,he.sound,hg ▸ he.bound,?_⟩
      intro i hi
      rcases hi.eq_or_lt with rfl | hl
      · rw [← hg]
        apply (he.covers _ le_rfl).trans
        apply span_mono
        rintro _ ⟨p,hp,hi,hj,rfl⟩
        exact ⟨p,hp,by omega,by omega,rfl⟩
      · exact he.covers i (Nat.le_of_lt_succ hl)
    obtain ⟨i,hi,heq⟩ := old_collision hg
    let E' := insert (i,n+1) E
    have hmon : ∀ j ≤ n, relations w a j ≤ records K w E' j := by
      intro j hj
      apply (he.covers j hj).trans
      apply span_mono
      rintro _ ⟨p,hp,h₁,h₂,rfl⟩
      exact ⟨p,mem_insert_of_mem hp,h₁,h₂,rfl⟩
    refine ⟨E', ?_, ?_, ?_, ?_⟩
    · exact insert_subset (mem_product.mpr
        ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩) hsub
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact heq
      · exact he.sound p hp
    · have hl := finrank_lt_finrank_of_lt (lt_of_le_of_ne (relations_mono (Nat.le_succ _)) hg)
      exact (card_insert_le _ _).trans (Nat.lt_of_le_of_lt he.bound hl)
    · intro j hj
      rcases hj.eq_or_lt with rfl | hlt
      · have hprev : relations w a n ≤ records K w E' (n+1) := by
          apply (hmon n le_rfl).trans
          apply span_mono
          rintro _ ⟨p,hp,h₁,h₂,rfl⟩
          exact ⟨p,hp,by omega,by omega,rfl⟩
        have hnew : w (n+1) - w i ∈ records K w E' (n+1) :=
          subset_span ⟨(i,n+1), mem_insert_self _ _, by dsimp; omega, le_rfl, rfl⟩
        apply relations_le
        intro u v huv hv he'
        by_cases hn : v ≤ n
        · exact hprev (diff_mem (huv.trans hn) hn he')
        have hv' : v = n+1 := by omega
        subst v
        by_cases hu : u ≤ n
        · simpa only [sub_add_sub_cancel] using
            (records K w E' (n+1)).add_mem hnew (hprev (diff_mem hu hi (he'.trans heq.symm)))
        rw [show u = n+1 by omega,sub_self]
        exact zero_mem _
      · exact hmon _ (Nat.le_of_lt_succ hlt)

end CubicCount

/-!
Bounds for three kinds of exceptional times in a paired walk, by the rank
of the displacement relations. An opening creates an independent variable
unless the endpoint has never been seen. The reverse statement applies
to a closing whose departure position is visited later.
-/

namespace CubicCount

open Finset Module Submodule
open scoped Classical

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {w : ℕ → V} {a : V →ₗ[K] K} {n : ℕ}

noncomputable def visited (w : ℕ → V) (a : V →ₗ[K] K) (n : ℕ) :=
  (range (n+1)).image fun i => a (w i)

noncomputable def onGrid (w : ℕ → V) (a : V →ₗ[K] K) (n : ℕ) :=
  (range (n+1)).image fun i => (relations w a n).mkQ (w i)

theorem onGrid_card (w : ℕ → V) (a : V →ₗ[K] K) (n : ℕ) :
    (onGrid w a n).card = (visited w a n).card := by
  let P := relations w a n
  let f := P.liftQ a rel_ker
  have he (i : ℕ) : f (P.mkQ (w i)) = a (w i) := by
    simp [f]
  have him : (onGrid w a n).image f = visited w a n := by
    rw [onGrid, image_image, visited]
    exact image_congr fun i _ => he i
  rw [← him]
  symm
  apply card_image_of_injOn
  intro x hx y hy h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact (quotient_eq_iff (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj))).mpr ((he i).symm.trans (h.trans (he j)))

def FirstArrival (w : ℕ → V) (a : V →ₗ[K] K) (i : ℕ) : Prop :=
  ∀ j ≤ i, a (w j) ≠ a (w (i+1))

def Returns (w : ℕ → V) (a : V →ₗ[K] K) (n i : ℕ) : Prop :=
  ∃ j, i < j ∧ j ≤ n ∧ a (w j) = a (w i)

def Fresh (K : Type*) [Field K] [Module K V] (w : ℕ → V) (i : ℕ) : Prop :=
  ∃ P : Submodule K V, w (i+1) ∉ P ∧ ∀ j ≤ i, w j ∈ P

def Finished (K : Type*) [Field K] [Module K V] (w : ℕ → V) (n i : ℕ) : Prop :=
  ∃ P : Submodule K V, w i ∉ P ∧ ∀ j, i < j → j ≤ n → w j ∈ P

theorem fresh_grows {i : ℕ} (hf : Fresh K w i) (hr : ¬FirstArrival w a i) :
    relations w a i < relations w a (i+1) := by
  obtain ⟨P,hp,hprev⟩ := hf
  unfold FirstArrival at hr
  push Not at hr
  obtain ⟨j,hj,he⟩ := hr
  have hrel : relations w a i ≤ P :=
    relations_le fun u v huv hv _ => P.sub_mem (hprev _ hv) (hprev _ (huv.trans hv))
  apply lt_of_le_of_ne (relations_mono (Nat.le_succ _))
  intro h
  have hd := diff_mem (hj.trans (Nat.le_succ _)) le_rfl he
  rw [← h] at hd
  exact hp (by simpa only [sub_add_cancel] using P.add_mem (hrel hd) (hprev _ hj))

theorem num_first {S : Finset ℕ} (hs : S ⊆ range n)
    (hf : ∀ i ∈ S, FirstArrival w a i) : S.card ≤ (visited w a n).card := by
  apply card_le_card_of_injOn (fun i => a (w (i+1)))
  · exact fun i hi => mem_image.mpr ⟨_,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (hs hi))),rfl⟩
  · intro i hi j hj h
    rcases lt_trichotomy i j with hlt|he|hgt
    · exact False.elim (hf j hj _ hlt h)
    · exact he
    · exact False.elim (hf i hi _ hgt h.symm)

variable [FiniteDimensional K V]

theorem num_growth {S : Finset ℕ} (hs : S ⊆ range n)
    (hg : ∀ i ∈ S, relations w a i < relations w a (i+1)) :
    S.card ≤ finrank K (relations w a n) := by
  let r (i : ℕ) := finrank K (relations w a i)
  have hinc (i j : ℕ) (hi : i ∈ S) (hij : i < j) : r i < r j :=
    lt_of_lt_of_le (finrank_lt_finrank_of_lt (hg i hi))
      (finrank_mono (relations_mono hij))
  change S.card ≤ r n
  rw [← card_range (r n)]
  apply card_le_card_of_injOn r
  · exact fun i hi => mem_range.mpr (hinc _ _ hi (mem_range.mp (hs hi)))
  · intro i hi j hj h
    exact le_antisymm (le_of_not_gt fun hl => (hinc _ _ hj hl).ne h.symm)
      (le_of_not_gt fun hl => (hinc _ _ hi hl).ne h)

theorem num_returns {S : Finset ℕ} (hs : S ⊆ range n)
    (hf : ∀ i ∈ S, Finished K w n i) (hr : ∀ i ∈ S, Returns w a n i) :
    S.card ≤ finrank K (relations w a n) := by
  let v (i : ℕ) := w (n-i)
  let rev (i : ℕ) := n-1-i
  have hsub : S.image rev ⊆ range n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp (hs hj)
    exact mem_range.mpr (by dsimp [rev]; omega)
  have hinj : Set.InjOn rev (S:Set ℕ) := by
    intro i hi j hj he
    have h1 := mem_range.mp (hs hi)
    have h2 := mem_range.mp (hs hj)
    dsimp [rev] at he
    omega
  have hrel : relations v a n ≤ relations w a n := by
    apply relations_le
    intro i j _ _ he
    exact diff_mem (Nat.sub_le _ _) (Nat.sub_le _ _) he
  rw [← card_image_of_injOn hinj]
  refine le_trans (num_growth (w:=v) (a:=a) hsub ?_) (finrank_mono hrel)
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  obtain ⟨P,hiP,hP⟩ := hf i hi
  obtain ⟨j,hj,hjn,he⟩ := hr i hi
  have hrev : v (rev i+1) = w i := by
    unfold v rev
    congr
    omega
  apply fresh_grows
  · refine ⟨P,by rw [hrev]; exact hiP,?_⟩
    intro t ht
    dsimp [rev] at ht
    exact hP (n-t) (by omega) (Nat.sub_le _ _)
  · intro hc
    apply hc (n-j) (by dsimp [rev]; omega)
    rw [hrev,show v (n-j) = w j by simp [v,Nat.sub_sub_self hjn]]
    exact he

def Easy (w : ℕ → V) (a : V →ₗ[K] K) (n : ℕ) (G : Finset ι) (Y : ℕ → ι) (i : ℕ) :
    Prop :=
  ¬ FirstArrival w a i ∧ ¬ Returns w a n i ∧
    relations w a i = relations w a (i+1) ∧ Y i ∈ G

theorem costly_count {O C : Finset ℕ} {G I : Finset ι} {Y : ℕ → ι}
    (ho : O ⊆ range n) (hc : C ⊆ range n) (hd : Disjoint O C)
    (hf : ∀ i ∈ O, Fresh K w i) (hg : ∀ i ∈ C, Finished K w n i)
    (hY : Set.InjOn Y (C:Set ℕ)) (hm : ∀ i ∈ C, Y i ∈ I)
    (hs : (I \ G).card ≤ finrank K (relations w a n)) :
    (C.filter fun i => ¬Easy w a n G Y i).card + O.card ≤
      (visited w a n).card + 4 * finrank K (relations w a n) := by
  let fresh := O.filter (FirstArrival w a)
  let old := O.filter fun i => ¬FirstArrival w a i
  let new := C.filter (FirstArrival w a)
  let ret := C.filter (Returns w a n)
  let grow := C.filter fun i => relations w a i ≠ relations w a (i+1)
  let lost := C.filter fun i => Y i ∉ G
  have h1 : old.card ≤ finrank K (relations w a n) := by
    apply num_growth ((filter_subset _ _).trans ho)
    intro i hi
    exact fresh_grows (hf i (mem_filter.mp hi).1) (mem_filter.mp hi).2
  have h2 : fresh.card + new.card ≤ (visited w a n).card := by
    rw [← card_union_of_disjoint (show Disjoint fresh new from
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd)]
    refine num_first (union_subset ((filter_subset _ _).trans ho) ((filter_subset _ _).trans hc)) ?_
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (mem_filter.mp h).2) fun h => (mem_filter.mp h).2
  have h3 : ret.card ≤ finrank K (relations w a n) := by
    apply num_returns ((filter_subset _ _).trans hc)
    · exact fun i hi => hg i (mem_filter.mp hi).1
    · exact fun _ hi => (mem_filter.mp hi).2
  have h4 : grow.card ≤ finrank K (relations w a n) := by
    apply num_growth ((filter_subset _ _).trans hc)
    exact fun _ hi => lt_of_le_of_ne (relations_mono (Nat.le_succ _)) (mem_filter.mp hi).2
  have h5 : lost.card ≤ finrank K (relations w a n) := by
    apply le_trans _ hs
    apply card_le_card_of_injOn Y
    · intro i hi
      obtain ⟨hh,hn⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨hm _ hh,hn⟩
    · exact hY.mono (show (lost : Set ℕ) ⊆ C from filter_subset _ _)
  have h6 : (C.filter fun i => ¬Easy w a n G Y i) ⊆ (new ∪ ret) ∪ (grow ∪ lost) := by
    intro i hi
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
    simp only [new,ret,grow,lost,mem_union,mem_filter,h₀,true_and]
    unfold Easy at h₁
    tauto
  have h7 := (card_le_card h6).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have h8 : fresh.card + old.card = O.card :=
    card_filter_add_card_filter_not (FirstArrival w a)
  omega

end CubicCount

/-!
Finite coordinate counts and two elementary size estimates used in the
walk enumeration.
-/

namespace CubicCount

open Finset
open scoped Classical

variable {α ι U K : Type*} {n : ℕ}

/-- A product estimate using a bound on the total number of choices. -/
theorem prod_of_sum {a : ℕ → ℕ} {b : ℕ} (h : ∑ i ∈ range n, a i ≤ n*b) :
    (∏ i ∈ range n, a i) ≤ b^n := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hg := Real.geom_mean_le_arith_mean (range n) (fun _ => (1:ℝ)) (fun i => (a i : ℝ))
    (fun _ _ => zero_le_one) (by simpa using hp) (fun _ _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at hg
  have hs : (∑ i ∈ range n, (a i:ℝ)) / n ≤ b := by
    rw [div_le_iff₀ hp,mul_comm]
    exact_mod_cast h
  have hx := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) _)
    (hg.trans hs) n
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hn] at hx
  exact_mod_cast hx

/-- At most k choices on the marked coordinates, and at most b on
average on the remaining ones. -/
theorem prod_split {a : ℕ → ℕ} {J : Finset ℕ} {b k : ℕ}
    (hj : J ⊆ range n) (h₁ : ∀ i ∈ J, a i ≤ k)
    (h₂ : ∑ i ∈ range n \ J, a i ≤ n*b) :
    (∏ i ∈ range n, a i) ≤ k^J.card * (b+1)^n := by
  let z (i : ℕ) := if i ∈ range n \ J then a i else 1
  have hs : ∑ i ∈ range n, z i ≤ n*(b+1) := by
    unfold z
    rw [sum_ite, filter_mem_eq_inter, inter_eq_right.mpr sdiff_subset,
      sum_const, smul_eq_mul, mul_one, mul_add, mul_one]
    exact Nat.add_le_add h₂ ((card_filter_le _ _).trans_eq (card_range _))
  have hh := prod_of_sum hs
  unfold z at hh
  rw [prod_ite_mem, inter_eq_right.mpr sdiff_subset] at hh
  rw [← prod_sdiff hj,mul_comm]
  refine Nat.mul_le_mul ?_ hh
  exact (prod_le_prod fun i hi => h₁ i hi).trans_eq (prod_const _)

noncomputable def subfamilies (S : Finset α) (r : ℕ) :=
  S.powerset.filter fun A => A.card ≤ r

@[simp] theorem mem_subfamilies {S A : Finset α} {r : ℕ} :
    A ∈ subfamilies S r ↔ A ⊆ S ∧ A.card ≤ r := by simp [subfamilies]

theorem subfamilies_bound (S : Finset α) (r : ℕ) :
    (subfamilies S r).card ≤ (S.card + 1)^r := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact card_le_one.mpr fun x hx y hy => by
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_subfamilies.mp hx).2),
        card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_subfamilies.mp hy).2)]
  | succ r ih =>
    let T := subfamilies S r
    let F := fun z : α × Finset α => insert z.1 z.2
    have ht : subfamilies S (r+1) ⊆ insert ∅ ((S ×ˢ T).image F) := by
      intro U hU
      obtain ⟨hsub,hcard⟩ := mem_subfamilies.mp hU
      rcases U.eq_empty_or_nonempty with h0|⟨u,hu⟩
      · exact mem_insert.mpr (.inl h0)
      refine mem_insert_of_mem (mem_image.mpr ⟨(u,U.erase u),mem_product.mpr
        ⟨hsub hu,mem_subfamilies.mpr ⟨(erase_subset _ _).trans hsub,?_⟩⟩,insert_erase hu⟩)
      have := card_erase_add_one hu
      change (U.erase u).card ≤ r
      omega
    apply (card_le_card ht).trans
    apply (card_insert_le _ _).trans
    rw [pow_succ', add_mul, one_mul]
    apply Nat.add_le_add _ (Nat.succ_le_of_lt (by positivity))
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

theorem count_by_coordinates (S : Finset α) (I : Finset ι) (Y : ι → α → U) (b : ℕ)
    (hsize : ∀ i ∈ I, (S.image (Y i)).card ≤ b)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I, Y i y = Y i x) → y = x) :
    S.card ≤ b ^ I.card := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    rw [card_empty, pow_zero]
    exact card_le_one.mpr fun x hx y hy => hinj y hy x hx (by simp)
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi, pow_succ]
    apply le_trans _ (Nat.mul_le_mul_left _ (hsize i (mem_insert_self _ _)))
    apply card_le_mul_card_image_of_maps_to (f:=Y i)
      (fun _ hx => mem_image_of_mem _ hx)
    intro a _
    apply ih
    · intro j hj
      exact (card_le_card (image_mono _ (filter_subset _ _))).trans (hsize j (mem_insert_of_mem hj))
    · intro x hx y hy he
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      apply hinj x hx y hy
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hy'.trans hx'.symm
      · exact he _ hj

theorem count_by_atoms [Fintype U] (S : Finset α) (I G : Finset ι)
    (Y : ι → α → U) (tag : U → K) (b : ℕ)
    (hatom : ∀ k, (univ.filter fun u => tag u = k).card ≤ b)
    (hdet : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ G, Y i y = Y i x) →
      ∀ i ∈ I, tag (Y i y) = tag (Y i x))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I, Y i y = Y i x) → y = x) :
    S.card ≤ (Fintype.card U)^G.card * b^(I\G).card := by
  let proj (x : α) := fun i : G => Y i x
  rw [mul_comm, ← Fintype.card_coe G, ← Fintype.card_fun, ← card_univ]
  apply card_le_mul_card_image_of_maps_to (f:=proj) (fun x _ => mem_univ _)
  intro val _
  let T := S.filter fun x => proj x = val
  have ha (x : α) (hx : x ∈ T) (y : α) (hy : y ∈ T) :
      ∀ i ∈ G, Y i y = Y i x := by
    intro i hi
    exact congrFun ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm) ⟨i,hi⟩
  apply count_by_coordinates T (I\G) Y b
  · intro i hi
    rcases T.eq_empty_or_nonempty with ht|⟨x,hx⟩
    · simp [ht]
    apply le_trans _ (hatom (tag (Y i x)))
    apply card_le_card
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,hdet x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (ha _ hx _ hy) i (mem_sdiff.mp hi).1⟩
  · intro x hx y hy he
    apply hinj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    intro i hi
    by_cases h : i ∈ G
    · exact ha _ hx _ hy i h
    · exact he i (mem_sdiff.mpr ⟨hi,h⟩)

end CubicCount

/-!
A path family with prescribed opening times, closing times and offsets.
The only undetermined steps of the formal walk are the closing labels.
The evaluation functional assigns the residues of the chosen letters.
-/

namespace CubicCount

open Finset Module Submodule
open scoped Classical

structure WalkFamily (K V ι U α : Type*) [Field K] [AddCommGroup V] [Module K V] where
  n : ℕ
  labels : Finset ι
  opens : Finset ℕ
  closes : Finset ℕ
  background : V
  step : ι → V
  tag : U → K
  letter : ℕ → α → ι
  atom : ι → α → U
  position : α → ℕ → V
  eval : α → V →ₗ[K] K
  frame : Frame K background step labels
  base : ∀ x, eval x background = 1
  value : ∀ x i, i ∈ labels → eval x (step i) = tag (atom i x)
  hO : opens ⊆ range n
  hC : closes ⊆ range n
  disj : Disjoint opens closes
  balance : opens.card = labels.card
  fresh : ∀ x i, i ∈ opens → Fresh K (position x) i
  finished : ∀ x i, i ∈ closes → Finished K (position x) n i
  closed : ∀ x i, i ∈ closes → position x (i+1) = position x i - step (letter i x)
  distinct : ∀ x, Set.InjOn (fun i => letter i x) (closes : Set ℕ)
  uses : ∀ x i, i ∈ closes → letter i x ∈ labels
  known : ∀ x y i, i < n → i ∉ closes → letter i x = letter i y
  past : ∀ x y i, i ≤ n → (∀ j < i, letter j x = letter j y) →
      position x i = position y i
  recover : ∀ x y, (∀ i < n, letter i x = letter i y) →
      (∀ i ∈ labels, atom i x = atom i y) → x = y

namespace WalkFamily

variable {K V ι U α : Type*} [Field K] [AddCommGroup V] [Module K V]
  (M : WalkFamily K V ι U α)

abbrev rel (x : α) := relations (M.position x) (M.eval x) M.n

noncomputable def loss (x : α) := finrank K (M.rel x)

noncomputable def sites (x : α) := (visited (M.position x) (M.eval x) M.n).card

noncomputable def hard (x : α) (G : Finset ι) :=
  M.closes.filter fun i => ¬Easy (M.position x) (M.eval x) M.n G (fun j => M.letter j x) i

structure Mark (x : α) (G : Finset ι) (E : Finset (ℕ × ℕ)) (J : Finset ℕ) : Prop where
  chosen : Selected (M.rel x) M.background M.step M.labels G
  hist : History (M.position x) (M.eval x) M.n E
  cost : M.hard x G = J

variable {M} {S : Finset α} {G : Finset ι} {E : Finset (ℕ × ℕ)} {J : Finset ℕ} {x : α}

theorem Mark.unmarked (hx : M.Mark x G E J) {i : ℕ} (hi : i ∈ M.closes \ J) :
    Easy (M.position x) (M.eval x) M.n G (fun j => M.letter j x) i := by
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
  by_contra he
  exact hj (hx.cost ▸ (show i ∈ M.hard x G from mem_filter.mpr ⟨hi,he⟩))

theorem Mark.sub (hx : M.Mark x G E J) : J ⊆ M.closes := by
  rw [← hx.cost]
  exact filter_subset _ _

theorem Mark.grid_injective (hx : M.Mark x G E J) :
    Set.InjOn (fun i => (M.rel x).mkQ (M.position x i)) ((M.closes \ J : Finset ℕ) : Set ℕ) := by
  intro i hi j hj h
  have hi' := (mem_range.mp (M.hC (mem_sdiff.mp hi).1)).le
  have hj' := (mem_range.mp (M.hC (mem_sdiff.mp hj).1)).le
  have he := (quotient_eq_iff hi' hj').mp h
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim ((hx.unmarked hi).2.1 ⟨j,hij,hj',he.symm⟩)
  · exact hij
  · exact False.elim ((hx.unmarked hj).2.1 ⟨i,hij,hi',he⟩)

theorem Mark.next {y : α} (hx : M.Mark x G E J) (hy : M.Mark y G E J)
    {i : ℕ} (hi : i ∈ M.closes \ J) (hp : ∀ j < i, M.letter j y = M.letter j x) :
    (M.rel x).mkQ (M.position x i) - (M.rel x).mkQ (M.step (M.letter i y)) ∈
      onGrid (M.position x) (M.eval x) M.n := by
  have hi' := mem_range.mp (M.hC (mem_sdiff.mp hi).1)
  have hs (j : ℕ) (hj : j ≤ i) : M.position y j = M.position x j :=
    M.past y x j (hj.trans hi'.le) fun k hk => hp k (hk.trans_le hj)
  obtain ⟨hfirst,_,hg,_⟩ := hy.unmarked hi
  unfold FirstArrival at hfirst
  push Not at hfirst
  obtain ⟨k,hk,he⟩ := hfirst
  have hmem := diff_mem (hk.trans (Nat.le_succ _)) le_rfl he
  rw [← hg,hy.hist.common hx.hist hi'.le hs,M.closed y i (mem_sdiff.mp hi).1,
    hs i le_rfl,hs k hk] at hmem
  refine mem_image.mpr ⟨k,mem_range.mpr (by omega),?_⟩
  rw [← map_sub]
  exact ((Submodule.Quotient.eq (M.rel x)).mpr (relations_mono hi'.le hmem)).symm

theorem Mark.options_bound (hx : M.Mark x G E J)
    (hM : ∀ y ∈ S, M.Mark y G E J) :
    (∑ i ∈ M.closes \ J, (options S M.letter i x).card) ≤
      (M.sites x) * ⌈4 * Real.log (M.sites x)⌉₊ := by
  let V₀ := onGrid (M.position x) (M.eval x) M.n
  let A (v : V ⧸ M.rel x) := (G.filter fun j => v - (M.rel x).mkQ (M.step j) ∈ V₀).card
  let z (i : ℕ) := (M.rel x).mkQ (M.position x i)
  have hsub : (M.closes \ J).image z ⊆ V₀ := by
    apply image_subset_iff.mpr
    intro i hi
    have hi' := mem_range.mp (M.hC (mem_sdiff.mp hi).1)
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have hs : V₀.card = M.sites x := onGrid_card _ _ _
  calc
    _ ≤ ∑ i ∈ M.closes \ J, A (z i) := by
      apply sum_le_sum
      intro i hi
      apply card_le_card
      intro j hj
      obtain ⟨y,hy,hp,rfl⟩ := mem_options.mp hj
      exact mem_filter.mpr ⟨((hM y hy).unmarked hi).2.2.2,hx.next (hM y hy) hi hp⟩
    _ = ∑ v ∈ (M.closes \ J).image z, A v := (sum_image hx.grid_injective).symm
    _ ≤ ∑ v ∈ V₀, A v := sum_le_sum_of_subset hsub
    _ ≤ _ := by rw [← hs]; exact edge_sum hx.chosen.proj_clean V₀

noncomputable def edgeFactor (n : ℕ) := 2 * ⌈4 * Real.log ((n:ℝ)+1)⌉₊ + 2

theorem Mark.choices (hx : M.Mark x G E J) (hM : ∀ y ∈ S, M.Mark y G E J) :
    (∏ i ∈ range M.n, (options S M.letter i x).card) ≤
      (M.labels.card+1)^J.card * (edgeFactor M.n)^M.n := by
  unfold edgeFactor
  rw [show ∀ a : ℕ, a+2=a+1+1 by omega]
  apply prod_split (hx.sub.trans M.hC)
  · intro i hi
    have he : options S M.letter i x ⊆ M.labels := by
      intro u hu
      obtain ⟨y,_,_,rfl⟩ := mem_options.mp hu
      exact M.uses y i (hx.sub hi)
    exact (card_le_card he).trans (Nat.le_succ _)
  · let f (i : ℕ) := (options S M.letter i x).card
    have hs : M.sites x ≤ M.n+1 := card_image_le.trans_eq (card_range _)
    have hp : 0 < M.sites x := by
      apply card_pos.mpr
      exact ⟨_,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
    have hl := Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hs)) (by norm_num : (0:ℝ) ≤ 4))
    rw [Nat.cast_add, Nat.cast_one] at hl
    have hsplit : range M.n \ J ⊆ (M.closes \ J) ∪ (range M.n \ M.closes) := by
      intro i hi
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
      by_cases hc : i ∈ M.closes
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,hj⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hc⟩)
    have hdis : Disjoint (M.closes \ J) (range M.n \ M.closes) :=
      disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_sdiff.mp h₁).1
    have hrest : ∑ i ∈ range M.n \ M.closes, f i ≤ M.n := by
      calc
        _ ≤ ∑ _i ∈ range M.n \ M.closes, 1 := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hi,hc⟩ := mem_sdiff.mp hi
          apply card_le_one.mpr
          intro b hb c hc'
          obtain ⟨y,_,_,rfl⟩ := mem_options.mp hb
          obtain ⟨z,_,_,rfl⟩ := mem_options.mp hc'
          exact M.known y z i (mem_range.mp hi) hc
        _ = (range M.n \ M.closes).card := by simp
        _ ≤ _ := (card_le_card sdiff_subset).trans_eq (card_range _)
    by_cases hn : M.n = 0
    · simp [hn]
    have hsize : M.sites x ≤ M.n * 2 := by omega
    apply (sum_le_sum_of_subset hsplit).trans
    rw [sum_union hdis, mul_add, mul_one, ← mul_assoc]
    exact Nat.add_le_add ((hx.options_bound hM).trans (Nat.mul_le_mul hsize hl)) hrest

variable [FiniteDimensional K V]

theorem Mark.hard_bound (hx : M.Mark x G E J) :
    J.card + M.labels.card ≤ M.sites x + 4 * M.loss x := by
  have hs : (M.labels \ G).card ≤ M.loss x := by
    rw [card_sdiff_of_subset hx.chosen.sub]
    have hh := hx.chosen.size
    unfold loss
    omega
  rw [← hx.cost, ← M.balance]
  exact costly_count M.hO M.hC M.disj (M.fresh x) (M.finished x) (M.distinct x)
    (M.uses x) hs

theorem mark_exists (M : WalkFamily K V ι U α) (x : α) : ∃ G E J, M.Mark x G E J := by
  have hm : M.background ∉ M.rel x := by
    intro h
    exact one_ne_zero ((M.base x).symm.trans (LinearMap.mem_ker.mp (rel_ker h)))
  obtain ⟨G,hG⟩ := M.frame.select hm
  obtain ⟨E,hE⟩ := exists_history (M.position x) (M.eval x) M.n
  exact ⟨G,E,M.hard x G,hG,hE,rfl⟩

end WalkFamily
end CubicCount

/-!
Counting a whole family of paired walks with fixed positions of the
unpaired steps. The labels on opening steps may have arbitrary fibres in
the residue field, subject only to an upper bound for each fibre size.
-/

namespace CubicCount.WalkFamily

open Finset Module
open scoped Classical

variable {K V ι U α : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype U] {M : WalkFamily K V ι U α}
  {S : Finset α} {G : Finset ι} {E : Finset (ℕ × ℕ)} {J : Finset ℕ}
  {r s F : ℕ}

/-- Once the path and the independent records are known, the values on
the selected labels determine every other residue. -/
theorem count_leaf (hM : ∀ y ∈ S, M.Mark y G E J) (x : α)
    (hat : ∀ k, (univ.filter fun u => M.tag u = k).card ≤ F) :
    (agree S M.letter M.n x).card ≤
      (Fintype.card U)^G.card * F^(M.labels\G).card := by
  apply count_by_atoms _ _ _ M.atom M.tag F hat
  · intro y hy z hz hv
    obtain ⟨hy,h₁⟩ := mem_agree.mp hy
    obtain ⟨hz,h₂⟩ := mem_agree.mp hz
    have hm := hM y hy
    have he : M.rel y = M.rel z :=
      hm.hist.common (hM z hz).hist le_rfl fun i hi =>
        M.past y z i hi fun j hj => (h₁ j (hj.trans_le hi)).trans (h₂ j (hj.trans_le hi)).symm
    have hd : M.rel y ≤ (M.eval z).ker := he.symm ▸ rel_ker
    have hs : M.eval z = M.eval y := by
      apply hm.chosen.determine hd rel_ker ((M.base z).trans (M.base y).symm)
      intro i hi
      rw [M.value z i (hm.chosen.sub hi),M.value y i (hm.chosen.sub hi),hv i hi]
    intro i hi
    rw [← M.value _ _ hi,← M.value _ _ hi,hs]
  · intro y hy z hz he
    apply M.recover _ _ _ he
    exact fun i hi => ((mem_agree.mp hz).2 i hi).trans ((mem_agree.mp hy).2 i hi).symm

variable [FiniteDimensional K V]

theorem count_mark (hM : ∀ x ∈ S, M.Mark x G E J)
    (hr : ∀ x ∈ S, M.loss x = r) (hs : ∀ x ∈ S, M.sites x = s)
    (hat : ∀ k, (univ.filter fun u => M.tag u = k).card ≤ F) :
    S.card ≤ ((Fintype.card U)^(M.labels.card-r) * F^r) *
      ((M.labels.card+1)^(s+4*r-M.labels.card) * (edgeFactor M.n)^M.n) := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x,hx,hbig⟩ := exists_large_path h M.letter M.n
  have hm := hM x hx
  have he : M.loss x + G.card = M.labels.card := hm.chosen.size
  rw [hr x hx] at he
  have h₁ := count_leaf hM x hat
  rw [card_sdiff_of_subset hm.chosen.sub,show M.labels.card - G.card = r by omega,
    show G.card = M.labels.card-r by omega] at h₁
  have h₂ := hm.hard_bound
  rw [hr x hx,hs x hx] at h₂
  apply hbig.trans
  apply Nat.mul_le_mul h₁
  exact (hm.choices hM).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))

theorem count_level (hr : ∀ x ∈ S, M.loss x = r) (hs : ∀ x ∈ S, M.sites x = s)
    (hat : ∀ k, (univ.filter fun u => M.tag u = k).card ≤ F) :
    S.card ≤ ((Fintype.card U)^(M.labels.card-r) * F^r) *
      ((M.labels.card+1)^(s+4*r-M.labels.card) * (edgeFactor M.n)^M.n) *
      (4^M.n * ((M.n+1)^2+1)^r) := by
  choose g e j hm using M.mark_exists
  let T := M.labels.powerset ×ˢ M.closes.powerset ×ˢ
    subfamilies (range (M.n+1) ×ˢ range (M.n+1)) r
  have ht : T.card ≤ 4^M.n * ((M.n+1)^2+1)^r := by
    have hb : M.labels.card ≤ M.n := M.balance ▸
      ((card_le_card M.hO).trans_eq (card_range _))
    have hc : M.closes.card ≤ M.n := (card_le_card M.hC).trans_eq (card_range _)
    unfold T
    rw [card_product,card_product,card_powerset,card_powerset,← mul_assoc]
    apply Nat.mul_le_mul
    · rw [show 4=2*2 by decide,mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb) (Nat.pow_le_pow_right (by decide) hc)
    · simpa only [card_product,card_range,pow_two] using
        subfamilies_bound (range (M.n+1) ×ˢ range (M.n+1)) r
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  apply card_le_mul_card_image_of_maps_to (f := fun x => (g x,j x,e x))
    (s:=S) (t:=T) (fun x hx => ?_)
  · rintro ⟨G',J',E'⟩ _
    apply count_mark (M:=M) (G:=G') (E:=E') (J:=J')
      _ (fun x hx => hr x (mem_filter.mp hx).1) (fun x hx => hs x (mem_filter.mp hx).1) hat
    intro x hx
    have ht' : (g x, j x, e x) = (G',J',E') := (mem_filter.mp hx).2
    simp only [Prod.mk.injEq] at ht'
    rcases ht' with ⟨rfl,rfl,rfl⟩
    exact hm x
  · refine mem_product.mpr ⟨mem_powerset.mpr (hm x).chosen.sub,
      mem_product.mpr ⟨mem_powerset.mpr (hm x).sub,
        mem_subfamilies.mpr ⟨(hm x).hist.sub,?_⟩⟩⟩
    exact (hm x).hist.bound.trans_eq (hr x hx)

end CubicCount.WalkFamily

/-!
Summing over ranks and numbers of visited residues.
A small upper bound on each residue fibre absorbs the independent relations.
-/

namespace CubicCount.WalkFamily

open Finset Module
open scoped Classical

private theorem weight_arith {b r s N F n W : ℕ} (hb : b ≤ n)
    (hr : r ≤ b) (hsite : b ≤ s + 4*r) (hf : (n+2)^6 * F ≤ N) :
    (n+2)^b * (N^(b-r) * F^r * ((b+1)^(s+4*r-b) * W^n) *
      (4^n * ((n+1)^2+1)^r)) ≤
      N^b * (4*W)^n * (n+2)^s := by
  have hx := Nat.pow_le_pow_left (show b+1 ≤ n+2 by omega) (s+4*r-b)
  have hy := Nat.pow_le_pow_left (show (n+1)^2+1 ≤ (n+2)^2 by nlinarith) r
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)) (Nat.mul_le_mul_left _ hy)))
  calc
    _ = N^(b-r) * F^r * (4*W)^n * ((n+2)^b * (n+2)^(s+4*r-b)) * ((n+2)^2)^r := by
      rw [mul_pow]
      ring
    _ = N^(b-r) * ((n+2)^6 * F)^r * (4*W)^n * (n+2)^s := by
      rw [← pow_add,Nat.add_sub_of_le hsite,pow_add,pow_mul, mul_pow ((n+2)^6) F]
      rw [show (n+2)^6 = (n+2)^4 * (n+2)^2 by ring, mul_pow ((n+2)^4) ((n+2)^2) r]
      ring
    _ ≤ N^(b-r) * N^r * (4*W)^n * (n+2)^s := by
      gcongr
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hr]

variable {K V ι U α : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {M : WalkFamily K V ι U α}
  {S : Finset α} {r s F : ℕ}

theorem loss_le (M : WalkFamily K V ι U α) (x : α) :
    M.loss x ≤ M.labels.card := by
  obtain ⟨_,_,_,h⟩ := M.mark_exists x
  exact Nat.le.intro h.chosen.size

omit [FiniteDimensional K V] in
theorem labels_le (M : WalkFamily K V ι U α) : M.labels.card ≤ M.n :=
  M.balance ▸ ((card_le_card M.hO).trans_eq (card_range _))

omit [FiniteDimensional K V] in
theorem sites_le (M : WalkFamily K V ι U α) (x : α) : M.sites x ≤ M.n + 1 :=
  card_image_le.trans_eq (card_range _)

variable [Fintype U]

theorem level_scaled (hr : ∀ x ∈ S, M.loss x = r) (hs : ∀ x ∈ S, M.sites x = s)
    (hat : ∀ k, (univ.filter fun u => M.tag u = k).card ≤ F)
    (hf : (M.n+2)^6 * F ≤ Fintype.card U) :
    (M.n+2)^M.labels.card * S.card ≤
      (Fintype.card U)^M.labels.card * (4*edgeFactor M.n)^M.n * (M.n+2)^s := by
  rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · simp [h]
  obtain ⟨_,_,_,h⟩ := M.mark_exists x
  apply (Nat.mul_le_mul_left _ (count_level hr hs hat)).trans
  apply weight_arith M.labels_le _ _ hf
  · exact (hr x hx) ▸ M.loss_le x
  · have hb := h.hard_bound
    rw [hs x hx,hr x hx] at hb
    omega

noncomputable def massFactor (n : ℕ) (τ : ℝ) :=
  ((4:ℝ)*edgeFactor n)^n * (max 1 (((n:ℝ)+2)*τ))^(n+1)

theorem level_weighted (hr : ∀ x ∈ S, M.loss x = r) (hs : ∀ x ∈ S, M.sites x = s)
    (hat : ∀ k, (univ.filter fun u => M.tag u = k).card ≤ F)
    (hf : (M.n+2)^6 * F ≤ Fintype.card U) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((M.n:ℝ)+2)^M.labels.card * (∑ x ∈ S, τ^(M.sites x)) ≤
      (Fintype.card U:ℝ)^M.labels.card * massFactor M.n τ := by
  rcases S.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,sum_empty,mul_zero]
    unfold massFactor
    positivity
  have hsn : s ≤ M.n+1 := (hs x hx) ▸ M.sites_le x
  have hb : ((M.n:ℝ)+2)^M.labels.card * S.card ≤
      (Fintype.card U:ℝ)^M.labels.card * (4*(edgeFactor M.n:ℝ))^M.n * ((M.n:ℝ)+2)^s :=
    by exact_mod_cast level_scaled hr hs hat hf
  have hs' : (∑ x ∈ S, τ^(M.sites x)) = (S.card:ℝ) * τ^s := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x h => by rw [hs x h]
  rw [hs', ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg hτ s)).trans
  unfold massFactor
  rw [mul_assoc, ← mul_pow, ← mul_assoc ((Fintype.card U:ℝ)^M.labels.card)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) s).trans
    (pow_le_pow_right₀ (le_max_left _ _) hsn)

/-- Weighted number of walks, summing over all matching choices and all
letter assignments. The exponent on the left is the number of pairs. -/
theorem weighted_count (M : WalkFamily K V ι U α) (S : Finset α)
    (hat : ∀ k, (univ.filter fun u => M.tag u = k).card ≤ F)
    (hf : (M.n+2)^6 * F ≤ Fintype.card U) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((M.n:ℝ)+2)^M.labels.card * (∑ x ∈ S, τ^(M.sites x)) ≤
      ((M.n:ℝ)+2)^2 * ((Fintype.card U:ℝ)^M.labels.card * massFactor M.n τ) := by
  let T := range (M.n+2) ×ˢ range (M.n+2)
  have ht : ∀ x ∈ S, (M.loss x,M.sites x) ∈ T := by
    intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((M.loss_le x).trans (M.labels_le.trans (Nat.le_succ _)))),
      mem_range.mpr (Nat.lt_succ_of_le (M.sites_le _))⟩
  rw [← sum_fiberwise_of_maps_to ht, mul_sum]
  have hc : ((M.n:ℝ)+2)^2 = T.card := by
    rw [show T.card = (M.n+2)*(M.n+2) by simp [T],pow_two]
    norm_cast
  rw [hc,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  rintro ⟨r,s⟩ _
  exact level_weighted (r:=r) (s:=s)
    (fun _ h => (Prod.mk.inj (mem_filter.mp h).2).1)
    (fun _ h => (Prod.mk.inj (mem_filter.mp h).2).2) hat hf hτ

end CubicCount.WalkFamily

/-!
The abstract path count applied to letter sequences with arbitrary
fixed unpaired positions and a matching that may vary among the words.
-/

namespace CubicCount

open Finset Module
open scoped Classical

structure Pairing (K U α : Type*) [Field K] where
  n : ℕ
  opens : Finset ℕ
  closes : Finset ℕ
  tag : U → K
  word : ℕ → α → U
  pair : ℕ → α → ℕ
  hO : opens ⊆ range n
  hC : closes ⊆ range n
  disj : Disjoint opens closes
  uses : ∀ x i, i ∈ closes → pair i x ∈ opens
  before : ∀ x i, i ∈ closes → pair i x < i
  distinct : ∀ x, Set.InjOn (fun i => pair i x) (closes : Set ℕ)
  cancels : ∀ x i, i ∈ closes → tag (word i x) = -tag (word (pair i x) x)
  static : ∀ x y i, i < n → i ∉ opens → i ∉ closes → word i x = word i y
  known : ∀ x y i, i < n → i ∉ closes → pair i x = pair i y
  recover : ∀ x y, (∀ i < n, pair i x = pair i y) →
    (∀ i ∈ opens, word i x = word i y) → x = y

noncomputable def numSums {K U : Type*} [AddCommMonoid K] (tag : U → K)
    (n : ℕ) (w : ℕ → U) :=
  ((range (n+1)).image fun i => ∑ j ∈ range i, tag (w j)).card

namespace Pairing

variable {K U α : Type*} [Field K] (M : Pairing K U α)

abbrev Space := Option M.opens → K

noncomputable def base : M.Space := Pi.single none 1

noncomputable def dir (i : ℕ) : M.Space :=
  if h : i ∈ M.opens then Pi.single (some ⟨i,h⟩) 1 else 0

theorem dir_of_mem {i : ℕ} (hi : i ∈ M.opens) :
    M.dir i = Pi.single (some ⟨i,hi⟩) 1 := dite_eq_left hi

theorem frame : Frame K M.base M.dir M.opens := by
  constructor
  · simp only [Space,finrank_pi,Fintype.card_option,Fintype.card_coe]
  · apply top_unique
    intro v _
    let P := Submodule.span K ({M.base} : Set M.Space) ⊔ dirSpan K M.dir M.opens
    change v ∈ P
    rw [← univ_sum_single v]
    apply P.sum_mem
    intro i _
    have ht : (Pi.single i (1:K) : M.Space) ∈ P := by
      cases i with
      | none =>
        exact (show Submodule.span K ({M.base} : Set M.Space) ≤ P from le_sup_left)
          (Submodule.subset_span (Set.mem_singleton _))
      | some j =>
        have hj := dir_mem (K:=K) (e:=M.dir) j.property
        rw [M.dir_of_mem j.property] at hj
        exact (show dirSpan K M.dir M.opens ≤ P from le_sup_right) hj
    convert P.smul_mem (v i) ht using 1
    ext j
    simp [Pi.single_apply]

noncomputable def coeff (x : α) : Option M.opens → K
  | none => 1
  | some i => M.tag (M.word i x)

noncomputable def eval (x : α) : M.Space →ₗ[K] K :=
  ∑ i : Option M.opens, (M.coeff x i) • (LinearMap.proj i : M.Space →ₗ[K] K)

theorem eval_one (x : α) (i : Option M.opens) :
    M.eval x (Pi.single i 1) = M.coeff x i := by
  simp only [eval,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']

theorem eval_base (x : α) : M.eval x M.base = 1 := M.eval_one x none

theorem eval_dir (x : α) {i : ℕ} (hi : i ∈ M.opens) :
    M.eval x (M.dir i) = M.tag (M.word i x) := by
  rw [M.dir_of_mem hi,eval_one]
  rfl

noncomputable def inc (x : α) (i : ℕ) : M.Space :=
  if i ∈ M.opens then M.dir i else if i ∈ M.closes then -M.dir (M.pair i x)
  else M.tag (M.word i x) • M.base

noncomputable def pos (x : α) (i : ℕ) : M.Space :=
  ∑ j ∈ range i, M.inc x j

theorem close_step (x : α) {i : ℕ} (hi : i ∈ M.closes) :
    M.pos x (i+1) = M.pos x i - M.dir (M.pair i x) := by
  have ho : i ∉ M.opens := fun h => disjoint_left.mp M.disj h hi
  rw [pos,sum_range_succ,inc,ite_eq_right ho,ite_eq_left hi,sub_eq_add_neg,pos]

theorem eval_inc (x : α) (i : ℕ) :
    M.eval x (M.inc x i) = M.tag (M.word i x) := by
  unfold inc
  split
  · exact M.eval_dir _ (by assumption)
  · split
    · rename_i hi
      rw [map_neg, M.eval_dir _ (M.uses x i hi), M.cancels x i hi]
    · rw [map_smul, M.eval_base,smul_eq_mul,mul_one]

theorem eval_pos (x : α) (i : ℕ) :
    M.eval x (M.pos x i) = ∑ j ∈ range i, M.tag (M.word j x) := by
  simp only [pos,map_sum,eval_inc]

theorem past (x y : α) {i : ℕ} (hi : i ≤ M.n)
    (he : ∀ j < i, M.pair j x = M.pair j y) : M.pos x i = M.pos y i := by
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  unfold inc
  split
  · rfl
  · split
    · rw [he _ h]
    · rw [M.static x y j (h.trans_le hi) (by assumption) (by assumption)]

theorem inc_at (x : α) (i : M.opens) (j : ℕ) :
    M.inc x j (some i) =
      (if i.val = j then 1 else 0) -
      (if j ∈ M.closes ∧ M.pair j x = i.val then 1 else 0) := by
  by_cases h : j ∈ M.opens
  · have hn : j ∉ M.closes := disjoint_left.mp M.disj h
    simp [inc,h,M.dir_of_mem h,hn,Pi.single_apply,Subtype.ext_iff]
  by_cases hc : j ∈ M.closes
  · have hne : i.val ≠ j := fun he => h (he ▸ i.property)
    simp [inc,h,hc,M.dir_of_mem (M.uses x j hc),hne,Pi.single_apply,Subtype.ext_iff,eq_comm]
  have hne : i.val ≠ j := fun he => h (he ▸ i.property)
  simp [inc,h,hc,hne,base]

theorem before_open (x : α) (i : M.opens) {j : ℕ} (hj : j ≤ i.val) :
    M.pos x j (some i) = 0 := by
  rw [pos,Finset.sum_apply (M:=fun _ : Option M.opens => K)]
  apply sum_eq_zero
  intro r hr
  have hl := (mem_range.mp hr).trans_le hj
  have hne : ¬(r ∈ M.closes ∧ M.pair r x = i.val) := by
    rintro ⟨hc,he⟩
    have := M.before x r hc
    omega
  rw [inc_at,ite_eq_right hl.ne',ite_eq_right hne,sub_zero]

theorem fresh (x : α) (i : ℕ) (hi : i ∈ M.opens) : Fresh K (M.pos x) i := by
  let q : M.opens := ⟨i,hi⟩
  let p : M.Space →ₗ[K] K := LinearMap.proj (some q)
  refine ⟨p.ker, ?_,fun j hj => LinearMap.mem_ker.mpr (M.before_open x q hj)⟩
  rw [LinearMap.mem_ker]
  change M.pos x (i+1) (some q) ≠ 0
  rw [pos,sum_range_succ,Pi.add_apply]
  have hp := M.before_open x q (j:=i) le_rfl
  unfold pos at hp
  have hn : i ∉ M.closes := disjoint_left.mp M.disj hi
  rw [hp,inc_at]
  simp [hn,q]

theorem close_coordinate (x : α) {i : ℕ} (hi : i ∈ M.closes) (j : ℕ) :
    M.pos x j (some ⟨M.pair i x,M.uses x i hi⟩) =
      (if M.pair i x < j then 1 else 0) - (if i < j then 1 else 0) := by
  have he (k : ℕ) : (k ∈ M.closes ∧ M.pair k x = M.pair i x) ↔ k = i := by
    constructor
    · exact fun h => M.distinct x h.1 hi h.2
    · rintro rfl
      exact ⟨hi,rfl⟩
  rw [pos,Finset.sum_apply (M:=fun _ : Option M.opens => K)]
  simp only [inc_at,he,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_range]

theorem finished (x : α) (i : ℕ) (hi : i ∈ M.closes) : Finished K (M.pos x) M.n i := by
  let q : M.opens := ⟨M.pair i x,M.uses x i hi⟩
  let p : M.Space →ₗ[K] K := LinearMap.proj (some q)
  refine ⟨p.ker, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    change M.pos x i (some q) ≠ 0
    simp only [q, M.close_coordinate x hi, ite_eq_left (M.before x _ hi),
      lt_self_iff_false,ite_false, sub_zero]
    exact one_ne_zero
  · intro j hj _
    rw [LinearMap.mem_ker]
    change M.pos x j (some q) = 0
    simp only [q,M.close_coordinate x hi,ite_eq_left ((M.before x _ hi).trans hj),
      ite_eq_left hj, sub_self]

noncomputable def family : WalkFamily K M.Space ℕ U α where
  n := M.n
  labels := M.opens
  opens := M.opens
  closes := M.closes
  background := M.base
  step := M.dir
  tag := M.tag
  letter := M.pair
  atom := M.word
  position := M.pos
  eval := M.eval
  frame := M.frame
  base := M.eval_base
  value := fun x _ => M.eval_dir x
  hO := M.hO
  hC := M.hC
  disj := M.disj
  balance := rfl
  fresh := M.fresh
  finished := M.finished
  closed := fun x _ => M.close_step x
  distinct := M.distinct
  uses := M.uses
  known := M.known
  past := fun x y _ => M.past x y
  recover := M.recover

theorem sites (x : α) : M.family.sites x = numSums M.tag M.n (fun i => M.word i x) := by
  unfold WalkFamily.sites visited numSums
  congr 1
  exact image_congr fun i _ => M.eval_pos x i

theorem weighted [Fintype U] (S : Finset α) {F : ℕ}
    (hat : ∀ k, (univ.filter fun u => M.tag u = k).card ≤ F)
    (hf : (M.n+2)^6 * F ≤ Fintype.card U) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((M.n:ℝ)+2)^M.opens.card *
      (∑ x ∈ S, τ^(numSums M.tag M.n (fun i => M.word i x))) ≤
      ((M.n:ℝ)+2)^2 * ((Fintype.card U:ℝ)^M.opens.card * WalkFamily.massFactor M.n τ) := by
  have h := M.family.weighted_count S hat hf hτ
  simp only [M.sites] at h
  exact h

end Pairing
end CubicCount

/-!
Removal of opposite pairs from a zero word, keeping track of the original
order. Paired positions are split into the earlier openings and the later
closings. The remaining positions give a word to which the power saving
from separated real embeddings applies.
-/

namespace CubicCount

open Finset
open scoped Classical

variable {U : Type*} {f g : U → ℝ} {R : ℝ}
  {w : ℕ → U} {P O C S : Finset ℕ} {Y : ℕ → ℕ}

structure Match (f : U → ℝ) (w : ℕ → U) (P O C S : Finset ℕ) (Y : ℕ → ℕ) : Prop where
  disj : Disjoint O C
  disj' : Disjoint (O ∪ C) S
  partition : (O ∪ C) ∪ S = P
  earlier : ∀ j ∈ C, Y j < j
  cancel : ∀ j ∈ C, f (w (Y j)) + f (w j) = 0
  inj : Set.InjOn Y (C : Set ℕ)
  image : C.image Y = O
  fixed : ∀ j ∉ C, Y j = 0
  rem : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f (w i) + f (w j) ≠ 0

theorem Match.uses (h : Match f w P O C S Y) {i : ℕ} (hi : i ∈ C) : Y i ∈ O := by
  rw [← h.image]
  exact mem_image_of_mem _ hi

theorem Match.sub (h : Match f w P O C S Y) : O ⊆ P ∧ C ⊆ P ∧ S ⊆ P := by
  rw [← h.partition]
  exact ⟨fun _ hi => mem_union_left _ (mem_union_left _ hi),
    fun _ hi => mem_union_left _ (mem_union_right _ hi),subset_union_right⟩

theorem Match.numbers (h : Match f w P O C S Y) :
    2 * O.card + S.card = P.card := by
  have he : O.card = C.card := h.image ▸ card_image_of_injOn h.inj
  rw [← h.partition,card_union_of_disjoint h.disj',card_union_of_disjoint h.disj]
  omega

theorem Match.extend {i j : ℕ} (hi : i ∈ P) (hj : j ∈ P) (hij : i < j)
    (hc : f (w i) + f (w j) = 0)
    (h : Match f w ((P.erase i).erase j) O C S Y) :
    Match f w P (insert i O) (insert j C) S (fun k => if k = j then i else Y k) := by
  have hh (x : ℕ) (hx : x ∈ (P.erase i).erase j) : x ≠ j ∧ x ≠ i :=
    ⟨(mem_erase.mp hx).1,(mem_erase.mp (mem_erase.mp hx).2).1⟩
  have hiO : i ∉ O := fun h' => (hh _ (h.sub.1 h')).2 rfl
  have hjO : j ∉ O := fun h' => (hh _ (h.sub.1 h')).1 rfl
  have hiC : i ∉ C := fun h' => (hh _ (h.sub.2.1 h')).2 rfl
  have hjC : j ∉ C := fun h' => (hh _ (h.sub.2.1 h')).1 rfl
  have hiS : i ∉ S := fun h' => (hh _ (h.sub.2.2 h')).2 rfl
  have hjS : j ∉ S := fun h' => (hh _ (h.sub.2.2 h')).1 rfl
  let Z := fun k => if k = j then i else Y k
  have hZ (k : ℕ) (hk : k ∈ C) : Z k = Y k :=
    ite_eq_right (hh _ (h.sub.2.1 hk)).1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,h.rem⟩
  · rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun h' => (mem_insert.mp h').elim hij.ne hiC,hjO,h.disj⟩
  · apply disjoint_left.mpr
    intro k hk hs
    rcases mem_union.mp hk with hk|hk
    · rcases mem_insert.mp hk with rfl|hk
      · exact hiS hs
      · exact disjoint_left.mp h.disj' (mem_union_left _ hk) hs
    · rcases mem_insert.mp hk with rfl|hk
      · exact hjS hs
      · exact disjoint_left.mp h.disj' (mem_union_right _ hk) hs
  · ext k
    have hsub : k ∈ (P.erase i).erase j ↔ k ∈ (O ∪ C) ∪ S := by rw [h.partition]
    simp only [mem_erase,mem_union] at hsub
    simp only [mem_insert,mem_union]
    by_cases hki : k = i
    · subst k; simp [hi]
    by_cases hkj : k = j
    · subst k; simp [hj]
    tauto
  · intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · simpa using hij
    · change Z k < k
      rw [hZ _ hk]
      exact h.earlier k hk
  · intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · simpa using hc
    · change f (w (Z k)) + _ = 0
      rw [hZ _ hk]
      exact h.cancel _ hk
  · change Set.InjOn Z _
    rw [coe_insert,Set.injOn_insert (show j ∉ (C:Set ℕ) from hjC)]
    constructor
    · intro k hk l hl he
      rw [hZ _ hk,hZ _ hl] at he
      exact h.inj hk hl he
    · rintro ⟨k,hk,he⟩
      rw [hZ _ hk,show Z j = i by simp [Z]] at he
      exact hiO (he ▸ h.uses hk)
  · change (insert j C).image Z = _
    rw [image_insert,image_congr hZ,h.image,show Z j = i by simp [Z]]
  · intro k hk
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_insert.mpr hk)
    exact (ite_eq_right h₁).trans (h.fixed _ h₂)

theorem exists_match (f : U → ℝ) (w : ℕ → U) (P : Finset ℕ) :
    ∃ O C S Y, Match f w P O C S Y := by
  refine Finset.strongInductionOn P ?_
  intro P ih
  by_cases h : ∃ i ∈ P, ∃ j ∈ P, i < j ∧ f (w i) + f (w j) = 0
  · obtain ⟨i,hi,j,hj,hij,hc⟩ := h
    have hlt : (P.erase i).erase j ⊂ P :=
      lt_of_le_of_lt (erase_subset _ _) (erase_ssubset hi)
    obtain ⟨O,C,S,Y,hM⟩ := ih _ hlt
    exact ⟨_,_,_,_,hM.extend hi hj hij hc⟩
  refine ⟨∅,∅,P,fun _ => 0,by simp,by simp,by simp,by simp,by simp,by simp,by simp,
    by simp,?_⟩
  intro i hi j hj hne he
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact h ⟨i,hi,j,hj,hlt,he⟩
  · exact h ⟨j,hj,i,hi,hlt,(add_comm _ _).trans he⟩

noncomputable def remaining (S : Finset ℕ) (w : ℕ → U) (i : Fin S.card) :=
  w (S.equivFin.symm i)

theorem remaining_get (w : ℕ → U) {i : ℕ} (hi : i ∈ S) :
    remaining S w (S.equivFin ⟨i,hi⟩) = w i := by simp [remaining]

theorem Match.rem_sum (h : Match f w P O C S Y)
    (hg : ∀ x y, f x + f y = 0 → g x + g y = 0) :
    ∑ i, g (remaining S w i) = ∑ i ∈ P, g (w i) := by
  have hpair : (∑ i ∈ O, g (w i)) = -(∑ j ∈ C, g (w j)) := by
    rw [← h.image, sum_image h.inj, ← sum_neg_distrib]
    exact sum_congr rfl fun j hj => eq_neg_of_add_eq_zero_left (hg _ _ (h.cancel j hj))
  rw [← h.partition,sum_union h.disj',sum_union h.disj,hpair,neg_add_cancel,zero_add]
  exact (Equiv.sum_comp S.equivFin.symm (fun i => g (w i))).trans (by
    simpa using sum_attach S (fun i => g (w i)))

theorem Match.rem_good (h : Match f w P O C S Y)
    (hg : ∀ x y, f x + f y = 0 → g x + g y = 0)
    (hs : ∀ x y, f x + f y ≠ 0 → |g x| ≤ R * |g x + g y|)
    (hz : ∑ i ∈ P, g (w i) = 0) :
    WordOK g R (remaining S w) := by
  refine ⟨(h.rem_sum hg).trans hz,?_⟩
  intro i j hij
  exact hs _ _ (h.rem _ (S.equivFin.symm i).property _ (S.equivFin.symm j).property
    fun he => hij (S.equivFin.symm.injective (Subtype.ext he)))

end CubicCount

/-!
Combining the power saving on the unpaired letters with the weighted
estimate on pairs. The parameter L is the number-scale for the two
logarithmic axes, W accounts for bounded-width slices, n is the word length.
-/

namespace CubicCount

open Finset
open scoped Classical

variable {U K α : Type*} [Fintype U] [Nonempty U] [Field K]
  {n k : ℕ} {O C S : Finset ℕ} {X : ℕ → α → U}
  {Y : α → ℕ → ℕ} {s : Finset α} {τ : ℝ} {tag : U → K}

/-- Two real observations of the letters, with mutual control on opposite pairs. -/
structure Alphabet (U : Type*) [Fintype U] (n : ℕ) where
  f : U → ℝ
  g : U → ℝ
  R : ℝ
  D : ℝ
  L : ℕ
  W : ℕ
  first : Axis f D L W
  second : Axis g D L W
  joint : JointBound first second
  scale : Scale n R D
  sep₁ : Separated f R
  sep₂ : Separated g R
  hL : 0 < L
  hW : 0 < W
  opp : ∀ u v, f u + f v = 0 → g u + g v = 0
  rel₁ : ∀ u v, f u + f v ≠ 0 → |f u| ≤ R * |f u + f v|
  rel₂ : ∀ u v, f u + f v ≠ 0 → |g u| ≤ R * |g u + g v|
  room : W^30 * L^9 * (2*(n+1))^20 * (n+2)^5 ≤ (Fintype.card U)^5

namespace Alphabet

variable (A : Alphabet U n)

structure Local (A : Alphabet U n) (tag : U → K) : Prop where
  opp : ∀ u v, A.f u + A.f v = 0 → tag u + tag v = 0
  fiber : ∃ F : ℕ, (∀ k, (univ.filter fun u => tag u = k).card ≤ F) ∧
    (n+2)^6 * F ≤ Fintype.card U

def Vanishes (A : Alphabet U n) (w : ℕ → U) :=
  (∑ i ∈ range n, A.f (w i)) = 0 ∧ (∑ i ∈ range n, A.g (w i)) = 0

omit [Nonempty U] in
theorem room_for_words {m r t : ℕ} (hm : m ≤ n) (he : m = 2*r)
    (ht : t ≤ (A.W^m)^3 * A.L^((9*m)/10) * (m.factorial * 2^m)^2) :
    t * (n+2)^r ≤ (Fintype.card U)^r := by
  have hfact : m.factorial * 2^m ≤ (2*(n+1))^m := by
    rw [mul_comm,mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left (by omega) m))
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    _ ≤ ((A.W^m)^3 * A.L^((9*m)/10) * ((2*(n+1))^m)^2 * (n+2)^r)^5 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (ht.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfact _)))) _
    _ ≤ (A.W^30 * A.L^9 * (2*(n+1))^20 * (n+2)^5)^r := by
      simp only [mul_pow,← pow_mul]
      apply Nat.mul_le_mul
      · apply Nat.mul_le_mul
        · exact Nat.mul_le_mul (le_of_eq (congrArg (A.W^·) (by omega)))
            (Nat.pow_le_pow_right A.hL (by omega))
        · rw [show m*2*5 = 20*r by omega]
      · exact le_of_eq (congrArg ((n+2)^·) (by omega))
    _ ≤ ((Fintype.card U)^5)^r := Nat.pow_le_pow_left A.room _
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm 5]

theorem count_remaining (hM : ∀ x ∈ s, Match A.f (fun i => X i x) (range n) O C S (Y x))
    (hz : ∀ x ∈ s, A.Vanishes (fun i => X i x)) (hS : S.card ≤ n)
    {r : ℕ} (he : S.card = 2*r) :
    (s.image fun x => remaining S (fun i => X i x)).card * (n+2)^r ≤
      (Fintype.card U)^r := by
  apply A.room_for_words hS he
  have hs : Scale S.card A.R A.D := by
    refine ⟨A.scale.one,le_trans ?_ A.scale.large⟩
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans A.scale.one)
    gcongr
  apply count_zero_words A.first A.second A.joint hs A.sep₁ A.sep₂ A.hL A.hW
  rintro _ hmem
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
  exact ⟨(hM x hx).rem_good (fun _ _ h => h) A.rel₁ (hz x hx).1,
    (hM x hx).rem_good A.opp A.rel₂ (hz x hx).2⟩

theorem common_remaining (hl : A.Local tag) (hτ : 0 ≤ τ)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i x = X i y) → x = y)
    (hM : ∀ x ∈ s, Match A.f (fun i => X i x) (range n) O C S (Y x))
    (he : ∀ x ∈ s, ∀ y ∈ s, remaining S (fun i => X i x) = remaining S (fun i => X i y)) :
    ((n:ℝ)+2)^O.card * (∑ x ∈ s, τ^(numSums tag n (fun i => X i x))) ≤
      ((n:ℝ)+2)^2 * ((Fintype.card U:ℝ)^O.card * WalkFamily.massFactor n τ) := by
  rcases s.eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp only [h,sum_empty,mul_zero]
    unfold WalkFamily.massFactor
    positivity
  have hstatic (x y : s) (i : ℕ) (hi : i < n) (ho : i ∉ O) (hc : i ∉ C) :
      X i x.val = X i y.val := by
    have hs : i ∈ S := by
      have hr := mem_range.mpr hi
      rw [← (hM z hz).partition] at hr
      exact (mem_union.mp hr).resolve_left (fun h => (mem_union.mp h).elim ho hc)
    have h := congrFun (he _ x.property _ y.property) (S.equivFin ⟨i,hs⟩)
    simpa only [remaining_get _ hs] using h
  have hrec (x y : s) (hm : ∀ i < n, Y x.val i = Y y.val i)
      (ho : ∀ i ∈ O, X i x.val = X i y.val) : x = y := by
    apply Subtype.ext
    apply hinj _ x.property _ y.property
    intro i hi
    by_cases h₁ : i ∈ O
    · exact ho i h₁
    by_cases h₂ : i ∈ C
    · apply A.sep₁.1
      have hx := (hM x.val x.property).cancel i h₂
      have hy := (hM y.val y.property).cancel i h₂
      rw [ho _ ((hM _ x.property).uses h₂), hm _ hi] at hx
      exact add_left_cancel (hx.trans hy.symm)
    · exact hstatic x y i hi h₁ h₂
  let M : Pairing K U s :=
    ⟨n,O,C,tag,fun i x => X i x.val,fun i x => Y x.val i,
      (hM z hz).sub.1,(hM z hz).sub.2.1,(hM z hz).disj,
      fun x _ hi => (hM _ x.property).uses hi, fun x => (hM _ x.property).earlier,
      fun x => (hM _ x.property).inj,
      fun x i hi => eq_neg_of_add_eq_zero_right (hl.opp _ _ ((hM _ x.property).cancel i hi)),
      hstatic,fun x y i _ hi => ((hM _ x.property).fixed i hi).trans
        ((hM _ y.property).fixed i hi).symm,hrec⟩
  obtain ⟨F,hat,hf⟩ := hl.fiber
  rw [← sum_attach s,attach_eq_univ]
  exact M.weighted _ hat hf hτ

theorem sum_by_values {ι : Type*} (t : Finset ι) [DecidableEq ι] (p : α → ι)
    {c b : ℝ} {w : α → ℝ} (hp : ∀ x ∈ s, p x ∈ t)
    (hs : ∀ i ∈ t, c * (∑ x ∈ s with p x = i, w x) ≤ b) :
    c * (∑ x ∈ s, w x) ≤ (t.card:ℝ) * b := by
  rw [← sum_fiberwise_of_maps_to hp w,mul_sum]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul t _ b hs

theorem fixed_partition (hl : A.Local tag) (hτ : 0 ≤ τ) (hn : n = 2*k)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ s, A.Vanishes (fun i => X i x))
    (hM : ∀ x ∈ s, Match A.f (fun i => X i x) (range n) O C S (Y x)) :
    ((n:ℝ)+2)^k * (∑ x ∈ s, τ^(numSums tag n (fun i => X i x))) ≤
      ((n:ℝ)+2)^2 * ((Fintype.card U:ℝ)^k * WalkFamily.massFactor n τ) := by
  rcases s.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · simp only [h,sum_empty,mul_zero]
    unfold WalkFamily.massFactor
    positivity
  have hn' := (hM z hz').numbers
  rw [card_range] at hn'
  let r := k - O.card
  have he : S.card = 2*r := by dsimp [r]; omega
  have hk : k = r + O.card := by dsimp [r]; omega
  let p := fun x => remaining S (fun i => X i x)
  let t := s.image p
  let w := fun x => τ^(numSums tag n (fun i => X i x))
  let b := ((n:ℝ)+2)^2 * ((Fintype.card U:ℝ)^O.card * WalkFamily.massFactor n τ)
  have hb : 0 ≤ b := by unfold b WalkFamily.massFactor; positivity
  have hm : (t.card:ℝ) * ((n:ℝ)+2)^r ≤ (Fintype.card U:ℝ)^r := by
    exact_mod_cast A.count_remaining hM hz (by omega) he
  have ht : ((n:ℝ)+2)^O.card * (∑ x ∈ s, w x) ≤ (t.card:ℝ) * b := by
    apply sum_by_values t p (fun _ hx => mem_image_of_mem _ hx)
    intro i _
    apply A.common_remaining (O:=O) (C:=C) (S:=S) (Y:=Y) hl hτ
    · exact fun _ hx _ hy => hinj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    · exact fun _ hx => hM _ (mem_filter.mp hx).1
    · exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [hk,pow_add,pow_add, mul_assoc]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((n:ℝ)+2)^r)).trans
  rw [← mul_assoc, mul_comm _ (t.card:ℝ)]
  apply (mul_le_mul_of_nonneg_right hm hb).trans
  unfold b
  exact le_of_eq (by ring)

/-- Weighted estimate for arbitrary closed words, allowing opposite pairs.
The only local information needed is a bound on each fiber of the tag map. -/
theorem weighted_zero (hl : A.Local tag) (hτ : 0 ≤ τ) (hn : n = 2*k)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ s, A.Vanishes (fun i => X i x)) :
    ((n:ℝ)+2)^k * (∑ x ∈ s, τ^(numSums tag n (fun i => X i x))) ≤
      8^n * (((n:ℝ)+2)^2 * ((Fintype.card U:ℝ)^k * WalkFamily.massFactor n τ)) := by
  choose O C S Y hM using fun x => exists_match A.f (fun i => X i x) (range n)
  let t := (range n).powerset
  let p := fun x => (O x, C x, S x)
  have ht : (((t ×ˢ t ×ˢ t).card:ℕ):ℝ) = 8^n := by
    simp only [t,card_product,card_powerset,card_range,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,← mul_pow]
    norm_num
  rw [← ht]
  apply sum_by_values _ p
  · intro x _
    exact mem_product.mpr ⟨mem_powerset.mpr (hM x).sub.1,mem_product.mpr
      ⟨mem_powerset.mpr (hM x).sub.2.1,mem_powerset.mpr (hM x).sub.2.2⟩⟩
  rintro ⟨o,c,a⟩ _
  apply A.fixed_partition (O:=o) (C:=c) (S:=a) (Y:=Y) hl hτ hn
  · exact fun _ hx _ hy => hinj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
  · exact fun _ hx => hz _ (mem_filter.mp hx).1
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj (mem_filter.mp hx).2 |>.imp_right Prod.mk.inj
    rw [← h₁,← h₂,← h₃]
    exact hM x

end Alphabet
end CubicCount

/-!
A path is allowed if every visited point has all coordinates nonzero.
The count averaged over starting points on a product of finite fields
reduces by convexity to a weighted path count over a single field.
-/

namespace CubicCount
open Finset
open scoped Classical

variable {U ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*}
  [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {n k : ℕ} {tag : U → ∀ i, K i} {w : ℕ → U}

/-- The initial value plus every running sum is locally nonzero. -/
noncomputable def origins (tag : U → ∀ i, K i) (n : ℕ) (w : ℕ → U) :=
  univ.filter fun x : ∀ i, K i => ∀ j ≤ n, ∀ i,
    (x + ∑ a ∈ range j, tag (w a)) i ≠ 0

noncomputable def allowedAt (tag : U → ∀ i, K i) (n : ℕ) (w : ℕ → U) (i : ι) :=
  (((range (n+1)).image fun j => ∑ a ∈ range j, tag (w a) i).image (fun x => -x))ᶜ

theorem origins_eq (tag : U → ∀ i, K i) (n : ℕ) (w : ℕ → U) :
    origins tag n w = Fintype.piFinset (allowedAt tag n w) := by
  ext x
  simp only [origins,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,
    allowedAt,mem_compl,mem_image,mem_range,Nat.lt_succ_iff,Pi.add_apply,
    Finset.sum_apply (M:=K)]
  constructor
  · rintro h i ⟨_,⟨j,hj,rfl⟩,he⟩
    exact h j hj i (eq_neg_iff_add_eq_zero.mp he.symm)
  · intro h j hj i he
    exact h i ⟨_,⟨j,hj,rfl⟩,(eq_neg_iff_add_eq_zero.mpr he).symm⟩

omit [DecidableEq ι] [Fintype ι] in
theorem allowedAt_add (tag : U → ∀ i, K i) (n : ℕ) (w : ℕ → U) (i : ι) :
    (allowedAt tag n w i).card + numSums (fun x => tag x i) n w = Fintype.card (K i) := by
  unfold allowedAt numSums
  rw [card_compl,card_image_of_injective _ neg_injective]
  exact Nat.sub_add_cancel (card_le_univ _)

noncomputable def reciprocalSum (K : ι → Type*) [∀ i, Fintype (K i)] :=
  ∑ i, ((Fintype.card (K i) : ℝ))⁻¹

noncomputable def shares (K : ι → Type*) [∀ i, Fintype (K i)] (i : ι) :=
  ((Fintype.card (K i) : ℝ))⁻¹ / reciprocalSum K

omit [DecidableEq ι] [∀ i, Field (K i)] in
theorem shares_sum (hB : 0 < reciprocalSum K) : ∑ i, shares K i = 1 := by
  unfold shares
  rw [← sum_div]
  exact div_self hB.ne'

omit [DecidableEq ι] [∀ i, Field (K i)] in
theorem shares_nonneg (hB : 0 < reciprocalSum K) (i : ι) : 0 ≤ shares K i := by
  unfold shares
  positivity

theorem origins_ratio (tag : U → ∀ i, K i) (n : ℕ) (w : ℕ → U) :
    ((origins tag n w).card:ℝ) / Fintype.card (∀ i,K i) ≤
      Real.exp (∑ i, -((numSums (fun u => tag u i) n w:ℝ) *
        (Fintype.card (K i):ℝ)⁻¹)) := by
  rw [origins_eq,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,
    ← prod_div_distrib, Real.exp_sum]
  apply prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  apply le_trans _ (Real.add_one_le_exp _)
  have h : 0 < (Fintype.card (K i) : ℝ) := by positivity
  have he : ((allowedAt tag n w i).card:ℝ) + numSums (fun u => tag u i) n w =
      Fintype.card (K i) := by exact_mod_cast allowedAt_add tag n w i
  rw [← div_eq_mul_inv]
  apply le_of_eq
  field_simp
  linarith

theorem origins_jensen (hB : 0 < reciprocalSum K)
    (tag : U → ∀ i, K i) (n : ℕ) (w : ℕ → U) :
    ((origins tag n w).card:ℝ) / Fintype.card (∀ i,K i) ≤
      ∑ i, shares K i * Real.exp (-(reciprocalSum K)) ^
        numSums (fun u => tag u i) n w := by
  let ν := fun i => numSums (fun u => tag u i) n w
  let p := fun i => (ν i:ℝ) * -(reciprocalSum K)
  have h := convexOn_exp.map_sum_le (p:=p) (fun i _ => shares_nonneg hB i)
    (shares_sum hB) (fun _ _ => Set.mem_univ _)
  have he (i : ι) : shares K i * p i = -((ν i:ℝ) * (Fintype.card (K i):ℝ)⁻¹) := by
    unfold p shares
    field_simp
  have hp (i : ι) : Real.exp (p i) = Real.exp (-(reciprocalSum K)) ^ ν i :=
    Real.exp_nat_mul _ _
  simp only [smul_eq_mul,he,hp] at h
  exact (origins_ratio tag n w).trans h

variable {α : Type*} [Fintype U] [Nonempty U] {X : ℕ → α → U} {s : Finset α}

/-- Total number of pairs of an admissible starting point and a zero word,
averaged over all starting points. -/
theorem Alphabet.compressed_zero (A : Alphabet U n) (hB : 0 < reciprocalSum K)
    (hl : ∀ i, A.Local (fun u => tag u i)) (hn : n = 2*k)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ s, A.Vanishes (fun i => X i x)) :
    ((n:ℝ)+2)^k * ((∑ x ∈ s, ((origins tag n (fun i => X i x)).card:ℝ)) /
      Fintype.card (∀ i,K i)) ≤ 8^n * (((n:ℝ)+2)^2 * ((Fintype.card U:ℝ)^k *
      WalkFamily.massFactor n (Real.exp (-(reciprocalSum K))))) := by
  let M := 8^n * (((n:ℝ)+2)^2 * ((Fintype.card U:ℝ)^k *
    WalkFamily.massFactor n (Real.exp (-(reciprocalSum K)))))
  rw [sum_div]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x (_ : x ∈ s) => origins_jensen hB tag n (fun i => X i x))
    (by positivity : 0 ≤ ((n:ℝ)+2)^k)).trans
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ i, shares K i * M := by
      apply sum_le_sum
      intro i _
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (A.weighted_zero (hl i) (Real.exp_pos _).le hn hinj hz) (shares_nonneg hB i)
    _ = _ := by rw [← sum_mul,shares_sum hB,one_mul]

end CubicCount

/-!
Uncompressed moments, used for the exceptional unprojected stretches in a
truncated word. Pair labels may be chosen independently here.
-/
namespace CubicCount.Alphabet
open Finset
open scoped Classical

variable {U α : Type*} [Fintype U] [Nonempty U]
  {n k : ℕ} {O C S : Finset ℕ} {X : ℕ → α → U}
  {Y : α → ℕ → ℕ} {s : Finset α} (A : Alphabet U n)

theorem raw_partition (hn : n = 2*k)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ s, A.Vanishes (fun i => X i x))
    (hM : ∀ x ∈ s, Match A.f (fun i => X i x) (range n) O C S (Y x)) :
    s.card ≤ (Fintype.card U)^k * (n+1)^k := by
  rcases s.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · simp [h]
  have hn' := (hM z hz').numbers
  rw [card_range] at hn'
  have hc : C.card = O.card := by
    rw [← (hM z hz').image,card_image_of_injOn (hM z hz').inj]
  let r := k - O.card
  have he : S.card = 2*r := by dsimp [r]; omega
  let p := fun x => remaining S (fun i => X i x)
  let t := s.image p
  have ht : t.card ≤ (Fintype.card U)^r := by
    apply le_trans _ (A.count_remaining hM hz (by omega) he)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hd (x : s) (i : C) : Y x i < n+1 := by
    exact ((hM _ x.property).earlier _ i.property).trans
      ((mem_range.mp ((hM _ x.property).sub.2.1 i.property)).trans (Nat.lt_succ_self _))
  let j : s → t × (O → U) × (C → Fin (n+1)) := fun x =>
    (⟨p x.val,mem_image_of_mem _ x.property⟩,fun i => X i x.val,fun i => ⟨Y x i,hd x i⟩)
  have hj : Function.Injective j := by
    intro x y hxy
    obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj hxy |>.imp_right Prod.mk.inj
    apply Subtype.ext
    apply hinj _ x.property _ y.property
    intro i hi
    have ho (i) (hi : i ∈ O) : X i x.val = X i y.val := congrFun h₂ ⟨i,hi⟩
    have hh : i ∈ O ∪ C ∪ S := (hM z hz').partition.symm ▸ mem_range.mpr hi
    rcases mem_union.mp hh with h|h
    · rcases mem_union.mp h with h|h
      · exact ho i h
      · apply A.sep₁.1
        have hx := (hM _ x.property).cancel i h
        have hy := (hM _ y.property).cancel i h
        have hy' : Y x.val i = Y y.val i := congrArg Fin.val (congrFun h₃ ⟨i,h⟩)
        rw [ho _ ((hM _ x.property).uses h),hy'] at hx
        exact add_left_cancel (hx.trans hy.symm)
    · have hp : p x.val = p y.val := congrArg Subtype.val h₁
      simpa only [p,remaining_get _ h] using congrFun hp (S.equivFin ⟨i,h⟩)
  have hcard := Fintype.card_le_of_injective _ hj
  simp only [Fintype.card_prod, Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
    hc,← mul_assoc] at hcard
  apply hcard.trans
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) (by omega))
  apply (Nat.mul_le_mul_right _ ht).trans
  rw [← pow_add,show r+O.card = k by dsimp [r]; omega]

theorem raw_zero (hn : n = 2*k)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ s, A.Vanishes (fun i => X i x)) :
    s.card ≤ 8^n * ((Fintype.card U)^k * (n+1)^k) := by
  choose O C S Y hM using fun x => exists_match A.f (fun i => X i x) (range n)
  let t := (range n).powerset
  let p := fun x => (O x, C x, S x)
  have ht : (t ×ˢ t ×ˢ t).card = 8^n := by
    simp only [t,card_product,card_powerset,card_range,← mul_pow]
    norm_num
  rw [← ht,mul_comm]
  apply card_le_mul_card_image_of_maps_to (f:=p)
  · intro x _
    exact mem_product.mpr ⟨mem_powerset.mpr (hM x).sub.1,mem_product.mpr
      ⟨mem_powerset.mpr (hM x).sub.2.1,mem_powerset.mpr (hM x).sub.2.2⟩⟩
  rintro ⟨o,c,a⟩ _
  apply A.raw_partition (O:=o) (C:=c) (S:=a) (Y:=Y) hn
  · exact fun _ hx _ hy => hinj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
  · exact fun _ hx => hz _ (mem_filter.mp hx).1
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj (mem_filter.mp hx).2 |>.imp_right Prod.mk.inj
    rw [← h₁,← h₂,← h₃]
    exact hM x


theorem normalized_raw_zero (a : ℝ) (hn : n = 2*k)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ s, A.Vanishes (fun i => X i x)) :
    a^n * (s.card:ℝ) ≤ (64 * a^2 * Fintype.card U * ((n:ℝ)+1))^k := by
  have h : (s.card:ℝ) ≤ 8^n * ((Fintype.card U:ℝ)^k * ((n:ℝ)+1)^k) :=
    by exact_mod_cast A.raw_zero hn hinj hz
  have ha : 0 ≤ a^n := by rw [hn,pow_mul]; positivity
  apply (mul_le_mul_of_nonneg_left h ha).trans
  rw [hn,show (64:ℝ) = 8^2 by norm_num]
  simp only [mul_pow,← pow_mul]
  exact le_of_eq (by ring)

noncomputable def weightMax (n : ℕ) (τ : ℝ) := max 1 (((n:ℝ)+2)*τ)

noncomputable def decay (n N : ℕ) (a τ : ℝ) :=
  ((32*a*WalkFamily.edgeFactor n)^2 * N * (weightMax n τ)^2) / ((n:ℝ)+2)

private theorem decay_arith {R τ a : ℝ} {N : ℕ} (hn : n = 2*k)
    (h : ((n:ℝ)+2)^k * R ≤ 8^n * (((n:ℝ)+2)^2 *
      ((N:ℝ)^k * WalkFamily.massFactor n τ))) :
    a^n * R ≤ ((n:ℝ)+2)^2 * weightMax n τ * (decay n N a τ)^k := by
  have ha : 0 ≤ a^n := by rw [hn,pow_mul]; positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n:ℝ)+2)^k)
  rw [mul_assoc,mul_comm R]
  apply (mul_le_mul_of_nonneg_left h ha).trans
  rw [mul_assoc _ ((decay n N a τ)^k), ← mul_pow, decay,div_mul_cancel₀ _ (by positivity)]
  unfold WalkFamily.massFactor weightMax
  rw [hn,show (32:ℝ) = 8*4 by norm_num]
  simp only [mul_pow,← pow_mul]
  exact le_of_eq (by ring)

theorem normalized_compressed_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)] {tag : U → ∀ i,K i}
    (a : ℝ) (hB : 0 < reciprocalSum K) (hl : ∀ i, A.Local (fun u => tag u i)) (hn : n = 2*k)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i < n, X i x = X i y) → x = y)
    (hz : ∀ x ∈ s, A.Vanishes (fun i => X i x)) :
    a^n * ((∑ x ∈ s, ((origins tag n (fun i => X i x)).card:ℝ)) /
      Fintype.card (∀ i,K i)) ≤
      ((n:ℝ)+2)^2 * weightMax n (Real.exp (-(reciprocalSum K))) *
        (decay n (Fintype.card U) a (Real.exp (-(reciprocalSum K))))^k :=
  decay_arith hn (A.compressed_zero hB hl hn hinj hz)

end CubicCount.Alphabet

end
