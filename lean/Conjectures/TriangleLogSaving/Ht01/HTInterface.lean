import Mathlib
import Conjectures.TriangleLogSaving.Ht01.BinaryTiles

/-
DyadicLift.cnt comes from the author's earlier personal work DyadicSeparation.
-/

open Finset
open scoped Classical

/-! Numeric ordered profiles for the binary lift. -/

namespace HT01

open BinaryTiles

abbrev Words := Finset ℕ
abbrev Rows := ℕ → Words

def merge (X Y : Words) : Words := expand X 0 ∪ expand Y 1

def sortBits : ℕ → Words → Words
  | 0, X => if X.Nonempty then {0} else ∅
  | n+1, X =>
      let A := sortBits n (sectionAt X 0)
      let B := sortBits n (sectionAt X 1)
      merge (A ∪ B) (A ∩ B)

def wt (n x : ℕ) : ℕ := (decode n x).card

def ball (n : ℕ) (j : ℤ) : Words :=
  (range (2^n)).filter fun x => (wt n x : ℤ) ≤ j

variable {n x y b : ℕ} {X Y A : Words}

theorem sortBits_merge (n : ℕ) (X Y : Words) :
    sortBits (n+1) (merge X Y) =
    merge (sortBits n X ∪ sortBits n Y) (sortBits n X ∩ sortBits n Y) := by
  rw [sortBits, show sectionAt (merge X Y) 0 = X from branch_zero X Y,
    show sectionAt (merge X Y) 1 = Y from branch_one X Y]

theorem mem_merge_zero : 2*x+0 ∈ merge X Y ↔ x ∈ X := by
  rw [← in_section (by decide : 0 < 2), merge, branch_zero]

theorem mem_merge_one : 2*x+1 ∈ merge X Y ↔ x ∈ Y := by
  rw [← in_section (by decide : 1 < 2), merge, branch_one]

theorem decode_bound (n x : ℕ) : decode n x ⊆ range n := by
  induction n generalizing x with
  | zero => simp [decode]
  | succ n ih =>
    rw [decode, range_add_one]
    split
    · exact (ih _).trans (subset_insert _ _)
    · exact insert_subset_insert _ (ih _)

theorem decode_even (n x : ℕ) : decode (n+1) (2*x+0) = decode n x := by
  rw [decode, ite_eq_left (by omega), show (2*x+0)/2 = x by omega]

theorem decode_odd (n x : ℕ) : decode (n+1) (2*x+1) = insert n (decode n x) := by
  rw [decode, ite_eq_right (by omega), show (2*x+1)/2 = x by omega]

theorem decode_omit (n x : ℕ) : n ∉ decode n x :=
  fun e => (lt_irrefl n) (mem_range.mp (decode_bound n x e))

theorem wt_even : wt (n+1) (2*x+0) = wt n x := by
  rw [wt, decode_even, wt]

theorem wt_odd : wt (n+1) (2*x+1) = wt n x + 1 := by
  rw [wt, decode_odd, card_insert_of_notMem (decode_omit n x), wt]

theorem rank_bound (n : ℕ) (A : Words) : rank n A < 2^n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [rank, pow_succ]
    split <;> omega

theorem decode_rank (ha : A ⊆ range n) : decode n (rank n A) = A := by
  induction n generalizing A with
  | zero =>
    have e : A = ∅ := by simpa using ha
    simp [e, decode]
  | succ n ih =>
    have small : A.erase n ⊆ range n := by
      intro i hi
      obtain ⟨ne, h⟩ := mem_erase.mp hi
      have := mem_range.mp (ha h)
      exact mem_range.mpr (by omega)
    rw [rank]
    by_cases h : n ∈ A
    · have e : rank n A = rank n (A.erase n) := by
        simpa only [insert_erase h] using rank_insert (A.erase n) (le_refl n)
      rw [ite_eq_left h, e, decode_odd, ih small, insert_erase h]
    · rw [erase_eq_of_notMem h] at small
      rw [ite_eq_right h, decode_even, ih small]

theorem sortBits_range (n : ℕ) (X : Words) : sortBits n X ⊆ range (2^n) := by
  induction n generalizing X with
  | zero =>
    rw [sortBits]
    split <;> simp
  | succ n ih =>
    have a := ih (sectionAt X 0)
    have b := ih (sectionAt X 1)
    rw [sortBits]
    exact union_subset (expand_range (union_subset a b) (by decide : 0 < 2))
      (expand_range (inter_subset_left.trans a) (by decide : 1 < 2))

private theorem fork_unmarked {F G : Family} (h : n ∉ A) :
    A ∈ fork n F G ↔ A ∈ F ∨ A ∈ G := by
  rw [fork, mem_union, mem_union]
  exact or_iff_left (by
    rintro e
    obtain ⟨S, _, rfl⟩ := mem_image.mp e
    exact h (mem_insert_self ..))

private theorem fork_marked {F G : Family} (a : BinaryTiles.Closed n F)
    (b : BinaryTiles.Closed n G) (h : n ∉ A) :
    insert n A ∈ fork n F G ↔ A ∈ F ∧ A ∈ G := by
  constructor
  · intro ha
    rcases fork_mem ha with e | e | ⟨S, hs, ht, eq⟩
    · exact False.elim (a.omit e (mem_insert_self ..))
    · exact False.elim (b.omit e (mem_insert_self ..))
    · have same : S = A := by
        simpa only [erase_insert (a.omit hs), erase_insert h] using
          congrArg (fun T : Words => T.erase n) eq
      exact same ▸ And.intro hs ht
  · exact fun e => fork_both n e.1 e.2

theorem sortBits_decode (hx : x < 2^n) :
    x ∈ sortBits n X ↔ decode n x ∈ profile n X := by
  induction n generalizing x X with
  | zero =>
    have e : x = 0 := by simpa using hx
    rw [sortBits, profile, decode, e]
    split <;> simp
  | succ n ih =>
    rw [pow_succ] at hx
    have h : x/2 < 2^n := by omega
    by_cases he : x % 2 = 0
    · rw [show x = 2*(x/2)+0 by omega, sortBits, mem_merge_zero, mem_union,
        decode_even, profile, fork_unmarked (decode_omit n _), ih h, ih h]
    · rw [show x = 2*(x/2)+1 by omega, sortBits, mem_merge_one, mem_inter,
        decode_odd, profile, fork_marked (profile_closed n _) (profile_closed n _)
          (decode_omit n _), ih h, ih h]

theorem mem_ball_even {j : ℤ} : 2*x+0 ∈ ball (n+1) j ↔ x ∈ ball n j := by
  simp only [ball, mem_filter, mem_range, pow_succ, wt_even]
  omega

theorem mem_ball_odd {j : ℤ} : 2*x+1 ∈ ball (n+1) j ↔ x ∈ ball n (j-1) := by
  simp only [ball, mem_filter, mem_range, pow_succ, wt_odd]
  omega

theorem sortBits_single_layer (j : ℤ)
    (lo : ball n (j-1) ⊆ X) (hi : X ⊆ ball n j) : sortBits n X = X := by
  induction n generalizing X j with
  | zero =>
    have a : X ⊆ {0} := by
      have h : X ⊆ range (2^0) := hi.trans (filter_subset _ _)
      simpa using h
    rw [sortBits]
    split
    · rename_i hx
      obtain ⟨x, hx⟩ := hx
      have e := mem_singleton.mp (a hx)
      subst x
      exact Subset.antisymm (singleton_subset_iff.mpr hx) a
    · rename_i hx
      exact (not_nonempty_iff_eq_empty.mp hx).symm
  | succ n ih =>
    have lo₀ : ball n (j-1) ⊆ sectionAt X 0 := fun _ h =>
      (in_section (by decide : 0 < 2)).mpr (lo (mem_ball_even.mpr h))
    have hi₀ : sectionAt X 0 ⊆ ball n j := fun _ h =>
      mem_ball_even.mp (hi ((in_section (by decide : 0 < 2)).mp h))
    have lo₁ : ball n (j-1-1) ⊆ sectionAt X 1 := fun _ h =>
      (in_section (by decide : 1 < 2)).mpr (lo (mem_ball_odd.mpr h))
    have hi₁ : sectionAt X 1 ⊆ ball n (j-1) := fun _ h =>
      mem_ball_odd.mp (hi ((in_section (by decide : 1 < 2)).mp h))
    have sub := hi₁.trans lo₀
    rw [sortBits, ih j lo₀ hi₀, ih (j-1) lo₁ hi₁,
      union_eq_left.mpr sub, inter_eq_right.mpr sub]
    exact merge_expand X

theorem sortBits_two (a : X ⊆ range 4) (b : X.card ≠ 2) :
    sortBits 2 X = range X.card := by
  have test : ∀ Y ∈ (range 4).powerset, Y.card ≠ 2 → sortBits 2 Y = range Y.card := by
    decide +kernel
  exact test X (mem_powerset.mpr a) b

end HT01

/-! The row counts use the definition from DyadicSeparation. -/
namespace DyadicLift

def cnt (q : ℕ) (X : Finset ℕ) (r : ℕ) : ℕ :=
  (X.filter fun x => x % q = r).card

end DyadicLift

/-! Packing arbitrary low and high widths. -/
namespace HT01

open Finset BinaryTiles DyadicLift
open scoped Classical

variable {l t x y r : ℕ} {R S : Rows} {X Y : Words}

def pack : ℕ → Rows → Words
  | 0, R => R 0
  | l+1, R => merge (pack l (fun x => R (2*x)))
                    (pack l (fun x => R (2*x+1)))

def col (l t y : ℕ) (R : Rows) : Words :=
  (range (2^l)).filter fun x => y ∈ sortBits t (R x)

private theorem pack_split (hr : r < 2^(l+1)) :
    ∃ i < 2^l, r = 2*i+0 ∨ r = 2*i+1 := by
  rw [pow_succ] at hr
  exact ⟨r / 2,by omega,by omega⟩

private theorem pack_shift (l y i b : ℕ) :
    2^(l+1)*y+(2*i+b) = 2*(2^l*y+i)+b := by
  rw [pow_succ]
  ring

theorem pack_mem (hr : r < 2^l) :
    2^l*y + r ∈ pack l R ↔ y ∈ R r := by
  induction l generalizing r R with
  | zero =>
    have h : r = 0 := by simpa using hr
    simp [pack,h]
  | succ l ih =>
    obtain ⟨i,hi,h|h⟩ := pack_split hr
    · rw [h,pack_shift,pack,mem_merge_zero,ih hi,add_zero]
    · rw [h,pack_shift,pack,mem_merge_one,ih hi]

theorem pack_div_mod : x ∈ pack l R ↔ x / 2^l ∈ R (x % 2^l) := by
  simpa only [Nat.div_add_mod] using
    (pack_mem (R := R) (y := x / 2^l) (Nat.mod_lt x (by positivity : 0 < 2^l)))

theorem pack_lt (hr : r < 2^l) : 2^l*y + r < 2^(t+l) ↔ y < 2^t := by
  have hp : 0 < 2^l := by positivity
  rw [pow_add, ← Nat.div_lt_iff_lt_mul hp, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]

theorem pack_range (a : ∀ r < 2^l, R r ⊆ range (2^t)) :
    pack l R ⊆ range (2^(t+l)) := by
  intro x hx
  have hr : x % 2^l < 2^l := Nat.mod_lt _ (by positivity)
  have hy := mem_range.mp (a _ hr (pack_div_mod.mp hx))
  rw [mem_range,pow_add]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hy

theorem pack_cnt (hr : r < 2^l) :
    cnt (2^l) (pack l R) r = (R r).card := by
  unfold cnt
  symm
  refine card_bij (fun y _ => 2^l*y+r) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨(pack_mem hr).mpr hy, by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr]⟩
  · intro y _ z _ he
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^l) (Nat.add_right_cancel he)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact ⟨_,pack_div_mod.mp hx,Nat.div_add_mod x (2^l)⟩

theorem wt_pack (hr : r < 2^l) (hy : y < 2^t) :
    wt (t+l) (2^l*y+r) = wt t y + wt l r := by
  induction l generalizing r y with
  | zero =>
    have h : r = 0 := by simpa using hr
    simp [h,wt,decode]
  | succ l ih =>
    obtain ⟨i,hi,h|h⟩ := pack_split hr
    · rw [h,pack_shift,Nat.add_succ,wt_even,wt_even,ih hi hy]
    · rw [h,pack_shift,Nat.add_succ,wt_odd,wt_odd,ih hi hy,add_assoc]

theorem section_col {b : ℕ} (hb : b < 2) :
    sectionAt (col (l+1) t y R) b = col l t y (fun x => R (2*x+b)) := by
  ext x
  simp only [in_section hb,col,mem_filter,mem_range,pow_succ]
  exact and_congr (by omega) Iff.rfl

/-- Each high word tracks a column through all the low-bit forks. -/
theorem sortBits_pack (hr : r < 2^l) :
    2^l*y+r ∈ sortBits (t+l) (pack l R) ↔ r ∈ sortBits l (col l t y R) := by
  induction l generalizing r R with
  | zero =>
    have h : r = 0 := by simpa using hr
    by_cases hy : y ∈ sortBits t (R 0) <;>
      simp [h,hy,col,pack,sortBits,Finset.filter_singleton]
  | succ l ih =>
    rw [Nat.add_succ,pack,sortBits_merge,sortBits,
      section_col (by decide : 0 < 2),section_col (by decide : 1 < 2)]
    obtain ⟨i,hi,h|h⟩ := pack_split hr
    · rw [h,pack_shift,mem_merge_zero,mem_merge_zero,mem_union,mem_union,ih hi,ih hi]
      simp only [add_zero]
    · rw [h,pack_shift,mem_merge_one,mem_merge_one,mem_inter,mem_inter,ih hi,ih hi]
      simp only [add_zero]

/-- Bounded words are determined by their quotient and remainder coordinates. -/
theorem pack_ext_bounded (a : X ⊆ range (2^(t+l))) (b : Y ⊆ range (2^(t+l)))
    (h : ∀ r < 2^l, ∀ y < 2^t, 2^l*y+r ∈ X ↔ 2^l*y+r ∈ Y) : X = Y := by
  ext x
  by_cases hx : x < 2^(t+l)
  · have hp : 0 < 2^l := by positivity
    rw [pow_add] at hx
    simpa only [Nat.div_add_mod] using
      h _ (Nat.mod_lt x hp) _ ((Nat.div_lt_iff_lt_mul hp).mpr hx)
  · exact iff_of_false (fun hx' => hx (mem_range.mp (a hx')))
      (fun hx' => hx (mem_range.mp (b hx')))

theorem sortBits_pack_ext
    (h : ∀ y < 2^t, sortBits l (col l t y R) = sortBits l (col l t y S)) :
    sortBits (t+l) (pack l R) = sortBits (t+l) (pack l S) := by
  apply pack_ext_bounded (sortBits_range _ _) (sortBits_range _ _)
  intro r hr y hy
  rw [sortBits_pack hr,sortBits_pack hr,h y hy]

theorem sortBits_pack_congr (h : ∀ r < 2^l, sortBits t (R r) = sortBits t (S r)) :
    sortBits (t+l) (pack l R) = sortBits (t+l) (pack l S) := by
  apply sortBits_pack_ext
  intro y _
  exact congrArg (sortBits l) (filter_congr fun x hx => by rw [h x (mem_range.mp hx)])

theorem sortBits_pack_ball (j : ℤ)
    (h : ∀ y < 2^t, sortBits l (col l t y R) = ball l (j - (wt t y : ℤ))) :
    sortBits (t+l) (pack l R) = ball (t+l) j := by
  apply pack_ext_bounded (sortBits_range _ _) (filter_subset _ _)
  intro r hr y hy
  rw [sortBits_pack hr,h y hy]
  simp only [ball,mem_filter,mem_range,hr,pack_lt hr,hy,true_and,wt_pack hr hy]
  omega


end HT01

namespace HT01

def negAt (m x : ℕ) : ℕ := (m - x) % m

end HT01

/-! Binary tree actions on bounded words. -/

namespace HT01

open BinaryTiles

variable {n l t x y : ℕ} {X : Words} {R S : Rows} {f g : ℕ → ℕ}

inductive Tree : ℕ → (ℕ → ℕ) → Prop where
  | leaf {f : ℕ → ℕ} (z : f 0 = 0) : Tree 0 f
  | step {n a : ℕ} {f g h : ℕ → ℕ}
      (bit : a < 2) (left : Tree n g) (right : Tree n h)
      (even : ∀ x < 2^n, f (2*x) = 2*g x+a)
      (odd : ∀ x < 2^n, f (2*x+1) = 2*h x+(1-a)) : Tree (n+1) f

def pull (n : ℕ) (f : ℕ → ℕ) (X : Words) : Words :=
  (range (2^n)).filter fun x => f x ∈ X

private theorem tree_cases (hx : x < 2^(n+1)) :
    ∃ u < 2^n, x = 2*u ∨ x = 2*u+1 := by
  rw [pow_succ] at hx
  exact ⟨x/2, by omega, by omega⟩

theorem Tree.maps (hf : Tree n f) (hx : x < 2^n) : f x < 2^n := by
  induction hf generalizing x with
  | leaf z =>
    have e : x = 0 := by simpa using hx
    simp [e, z]
  | step bit _ _ even odd left right =>
    obtain ⟨u, hu, rfl | rfl⟩ := tree_cases hx
    · rw [even u hu, pow_succ]
      have := left hu
      omega
    · rw [odd u hu, pow_succ]
      have := right hu
      omega

theorem Tree.injective (hf : Tree n f) (hx : x < 2^n) (hy : y < 2^n)
    (e : f x = f y) : x = y := by
  induction hf generalizing x y with
  | leaf =>
    simp only [pow_zero] at hx hy
    omega
  | step bit _ _ even odd left right =>
    obtain ⟨u, hu, rfl | rfl⟩ := tree_cases hx <;>
      obtain ⟨v, hv, rfl | rfl⟩ := tree_cases hy
    · rw [even u hu, even v hv] at e
      rw [left hu hv (by omega)]
    · rw [even u hu, odd v hv] at e
      omega
    · rw [odd u hu, even v hv] at e
      omega
    · rw [odd u hu, odd v hv] at e
      rw [right hu hv (by omega)]

theorem Tree.inj (hf : Tree n f) : Set.InjOn f (↑(range (2^n)) : Set ℕ) :=
  fun _ hx _ hy => hf.injective (mem_range.mp hx) (mem_range.mp hy)

theorem Tree.image_subset (hf : Tree n f) (a : X ⊆ range (2^n)) :
    X.image f ⊆ range (2^n) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact mem_range.mpr (hf.maps (mem_range.mp (a hx)))

theorem Tree.image_range (hf : Tree n f) : (range (2^n)).image f = range (2^n) :=
  eq_of_subset_of_card_le (hf.image_subset (Subset.refl _)) (card_image_of_injOn hf.inj).ge

theorem Tree.image_pull (hf : Tree n f) (a : X ⊆ range (2^n)) :
    (pull n f X).image f = X := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  · intro hy
    have h := a hy
    rw [← hf.image_range] at h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hy⟩, rfl⟩

theorem Tree.pull_image (hf : Tree n f) (a : X ⊆ range (2^n)) :
    pull n f (X.image f) = X := by
  ext x
  rw [pull, mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, e⟩ := mem_image.mp h
    exact hf.inj (a hy) hx e ▸ hy
  · exact fun hx => ⟨a hx, mem_image_of_mem _ hx⟩

private theorem section_pull {a b : ℕ} (ha : a < 2) (hb : b < 2)
    (e : ∀ u < 2^n, f (2*u+b) = 2*g u+a) :
    sectionAt (pull (n+1) f X) b = pull n g (sectionAt X a) := by
  ext u
  rw [in_section hb]
  simp only [pull, mem_filter, mem_range, in_section ha, pow_succ]
  rw [show 2*u+b < 2^n*2 ↔ u < 2^n by omega]
  exact and_congr_right fun hu => by rw [e u hu]

theorem Tree.pull_sort (hf : Tree n f) (a : X ⊆ range (2^n)) :
    sortBits n (pull n f X) = sortBits n X := by
  induction hf generalizing X with
  | @leaf f z =>
    have e : pull 0 f X = X := by
      ext x
      rw [pull, mem_filter]
      by_cases h : x ∈ range (2^0)
      · have e : x = 0 := by simpa using h
        rw [and_iff_right h, e, z]
      · exact iff_of_false (fun k => h k.1) (fun k => h (a k))
    rw [e]
  | @step n b f g h bit _ _ even odd left right =>
    have bit' : 1-b < 2 := by omega
    simp only [sortBits]
    rw [section_pull bit (by decide : 0 < 2) even,
      section_pull bit' (by decide : 1 < 2) odd,
      left (section_range a bit), right (section_range a bit')]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · rfl
    · rw [union_comm, inter_comm]

theorem Tree.image_sort (hf : Tree n f) (a : X ⊆ range (2^n)) :
    sortBits n (X.image f) = sortBits n X := by
  rw [← hf.pull_sort (hf.image_subset a), hf.pull_image a]

theorem Tree.col_pull (hf : Tree l f) (R : Rows) (t y : ℕ) :
    col l t y (fun x => R (f x)) = pull l f (col l t y R) := by
  apply filter_congr
  intro x hx
  rw [col, mem_filter, and_iff_right (mem_range.mpr (hf.maps (mem_range.mp hx)))]

theorem Tree.rows_sort (hf : Tree l f) (R : Rows) (t : ℕ) :
    sortBits (t+l) (pack l (fun x => R (f x))) = sortBits (t+l) (pack l R) := by
  apply sortBits_pack_ext
  intro y _
  rw [hf.col_pull]
  exact hf.pull_sort (filter_subset _ _)

def revBits (n x : ℕ) : ℕ := 2^n-1-x

theorem revBits_twice (hx : x < 2^n) : revBits n (revBits n x) = x := by
  unfold revBits
  omega

theorem revBits_even (hx : x < 2^n) :
    revBits (n+1) (2*x) = 2 * revBits n x + 1 := by
  unfold revBits
  rw [pow_succ]
  omega

theorem revBits_odd (hx : x < 2^n) :
    revBits (n+1) (2*x+1) = 2 * revBits n x := by
  unfold revBits
  rw [pow_succ]
  omega

theorem negAt_even (hx : x < 2^n) :
    negAt (2^(n+1)) (2*x) = 2 * negAt (2^n) x := by
  by_cases hz : x = 0
  · simp [negAt, hz]
  unfold negAt
  rw [pow_succ, Nat.mod_eq_of_lt (by omega : 2^n*2-2*x < 2^n*2),
    Nat.mod_eq_of_lt (by omega : 2^n-x < 2^n)]
  omega

theorem negAt_odd (hx : x < 2^n) :
    negAt (2^(n+1)) (2*x+1) = 2 * revBits n x + 1 := by
  unfold negAt revBits
  rw [pow_succ, Nat.mod_eq_of_lt (by omega : 2^n*2-(2*x+1) < 2^n*2)]
  omega

theorem tree_id (n : ℕ) : Tree n id := by
  induction n with
  | zero => exact .leaf rfl
  | succ n ih => exact .step (by decide : 0 < 2) ih ih (fun _ _ => rfl) (fun _ _ => rfl)

theorem tree_rev (n : ℕ) : Tree n (revBits n) := by
  induction n with
  | zero => exact .leaf rfl
  | succ n ih =>
    exact .step (by decide : 1 < 2) ih ih (fun _ hx => revBits_even hx)
      (fun _ hx => revBits_odd hx)

theorem tree_neg (n : ℕ) : Tree n (negAt (2^n)) := by
  induction n with
  | zero => exact .leaf rfl
  | succ n ih =>
    exact .step (by decide : 0 < 2) ih (tree_rev n) (fun _ hx => negAt_even hx)
      (fun _ hx => negAt_odd hx)

/-- Complement the digits until the walk first reaches the target height. -/
def front : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _n+1, 0, x => x
  | n+1, t+1, x =>
      if x % 2 = 0 then 2 * front n (t+2) (x/2) + 1
      else 2 * front n t (x/2)

theorem front_even : front (n+1) (t+1) (2*x) = 2 * front n (t+2) x + 1 := by
  rw [front, ite_eq_left (by omega), show 2*x/2 = x by omega]

theorem front_odd : front (n+1) (t+1) (2*x+1) = 2 * front n t x := by
  rw [front, ite_eq_right (by omega), show (2*x+1)/2 = x by omega]

theorem tree_front (n t : ℕ) : Tree n (front n t) := by
  induction n generalizing t with
  | zero => exact .leaf rfl
  | succ n ih =>
    cases t with
    | zero =>
      rw [show front (n+1) 0 = id by funext x; rw [front]; rfl]
      exact tree_id _
    | succ t =>
      exact .step (by decide : 1 < 2) (ih (t+2)) (ih t) (fun _ _ => front_even)
        (fun _ _ => front_odd)

/-- Maximum height reached, including the initial point. -/
def height : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, x => max 0 (height n (x/2) + (2*((x % 2 : ℕ) : ℤ) - 1))

theorem height_nonneg (n x : ℕ) : 0 ≤ height n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem height_even : height (n+1) (2*x) = max 0 (height n x - 1) := by
  rw [height, show 2*x/2 = x by omega, show (2*x) % 2 = 0 by omega]
  omega

theorem height_odd : height (n+1) (2*x+1) = height n x + 1 := by
  rw [height, show (2*x+1)/2 = x by omega, show (2*x+1) % 2 = 1 by omega]
  have := height_nonneg n x
  omega

private theorem wt_even_tree : wt (n+1) (2*x) = wt n x := wt_even

theorem height_ge (n x : ℕ) : 2*(wt n x : ℤ) - n ≤ height n x := by
  induction n generalizing x with
  | zero => simp [wt, decode, height]
  | succ n ih =>
    obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u ∨ x = 2*u+1 := ⟨x/2, by omega⟩
    · rw [height_even, wt_even_tree]
      have := ih u
      omega
    · rw [height_odd, wt_odd]
      have := ih u
      omega

theorem wt_front (n t x : ℕ) :
    (wt n (front n t x) : ℤ) =
      if (t : ℤ) ≤ height n x then (wt n x : ℤ) - t else (n : ℤ) - wt n x := by
  induction n generalizing t x with
  | zero =>
    simp only [height, wt, decode, card_empty]
    split_ifs <;> omega
  | succ n ih =>
    cases t with
    | zero => simp [front, height_nonneg]
    | succ t =>
      obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u ∨ x = 2*u+1 := ⟨x/2, by omega⟩
      · rw [front_even, wt_odd, wt_even_tree, height_even, Nat.cast_add,
          ih (t+2) u]
        split_ifs <;> omega
      · rw [front_odd, wt_even_tree, wt_odd, height_odd, ih t u]
        split_ifs <;> omega

theorem front_ball {b : ℤ} (hb : 2*b ≤ (n : ℤ) + t) :
    pull n (front n t) (ball n (b-t)) =
      (range (2^n)).filter fun x => (wt n x : ℤ) ≤ b ∧ (t : ℤ) ≤ height n x := by
  ext x
  simp only [pull, ball, mem_filter, mem_range]
  by_cases hx : x < 2^n
  · have h₁ := (tree_front n t).maps hx
    have h₂ := height_ge n x
    rw [wt_front]
    split_ifs <;> omega
  · simp [hx]

theorem wt_front_ge (n t x : ℕ) :
    (wt n x : ℤ) - t ≤ wt n (front n t x) := by
  have h := height_ge n x
  rw [wt_front]
  split_ifs <;> omega

private theorem ball_below {i j : ℤ} (h : i ≤ j) : ball n i ⊆ ball n j := by
  intro x hx
  obtain ⟨a, b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a, b.trans h⟩

theorem front_sort {b : ℤ} (hb : 2*b ≤ (n : ℤ) + t) :
    sortBits n ((range (2^n)).filter fun x =>
      (wt n x : ℤ) ≤ b ∧ (t : ℤ) ≤ height n x) = ball n (b-t) := by
  have h₀ : ball n (b-t) ⊆ range (2^n) := filter_subset _ _
  rw [← front_ball hb, (tree_front n t).pull_sort h₀]
  apply sortBits_single_layer (b-t) _ (Subset.refl _)
  exact ball_below (by omega)

/-- A transported ball with an arbitrary subset of the next layer. -/
theorem Tree.sort_layer (hf : Tree n f) {j : ℤ} (a : X ⊆ range (2^n))
    (h : ∀ x ∈ X, (wt n (f x) : ℤ) ≤ j+1) :
    sortBits n (pull n f (ball n j) ∪ X) = ball n j ∪ X.image f := by
  have h₀ : ball n j ⊆ range (2^n) := filter_subset _ _
  have h₁ : pull n f (ball n j) ⊆ range (2^n) := filter_subset _ _
  rw [← hf.image_sort (union_subset h₁ a), image_union, hf.image_pull h₀]
  apply sortBits_single_layer (j+1)
  · rw [add_sub_cancel_right]
    exact subset_union_left
  · apply union_subset
    · exact ball_below (by omega)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_range.mpr (hf.maps (mem_range.mp (a hx))), h x hx⟩

/-! Relabellings for the two involutions in the lift. -/

def liftAt (a : ℕ) (f g : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x % 2 = 0 then 2*f (x/2)+a else 2*g (x/2)+(1-a)

theorem liftAt_even {a : ℕ} : liftAt a f g (2*x) = 2*f x+a := by
  rw [liftAt, ite_eq_left (by omega), show 2*x/2 = x by omega]

theorem liftAt_odd {a : ℕ} : liftAt a f g (2*x+1) = 2*g x+(1-a) := by
  rw [liftAt, ite_eq_right (by omega), show (2*x+1)/2 = x by omega]

theorem tree_liftAt {a : ℕ} (ha : a < 2) (hf : Tree n f) (hg : Tree n g) :
    Tree (n+1) (liftAt a f g) :=
  .step ha hf hg (fun _ _ => liftAt_even) (fun _ _ => liftAt_odd)

def firstFlip := liftAt 1 id id

def innerConj (n : ℕ) := liftAt 0 id (revBits n)

theorem tree_firstFlip (n : ℕ) : Tree (n+1) firstFlip :=
  tree_liftAt (by decide) (tree_id n) (tree_id n)

theorem tree_innerConj (n : ℕ) : Tree (n+1) (innerConj n) :=
  tree_liftAt (by decide) (tree_id n) (tree_rev n)

theorem firstFlip_even : firstFlip (2*x) = 2*x+1 := liftAt_even

theorem firstFlip_odd : firstFlip (2*x+1) = 2*x := liftAt_odd

theorem innerConj_even : innerConj n (2*x) = 2*x := liftAt_even

theorem innerConj_odd : innerConj n (2*x+1) = 2*revBits n x+1 := liftAt_odd

theorem innerConj_twice (hx : x < 2^(n+1)) : innerConj n (innerConj n x) = x := by
  obtain ⟨u, hu, rfl | rfl⟩ := tree_cases hx
  · rw [innerConj_even, innerConj_even]
  · rw [innerConj_odd, innerConj_odd, revBits_twice hu]

theorem innerConj_flip (hx : x < 2^(n+1)) :
    innerConj n (firstFlip x) = revBits (n+1) (innerConj n x) := by
  obtain ⟨u, hu, rfl | rfl⟩ := tree_cases hx
  · rw [firstFlip_even, innerConj_odd, innerConj_even, revBits_even hu]
  · rw [firstFlip_odd, innerConj_even, innerConj_odd, revBits_odd ((tree_rev n).maps hu),
      revBits_twice hu]

/-- Reverse the suffix exactly on residue one modulo four. -/
def centralConj (n : ℕ) := liftAt 0 id (liftAt 0 (revBits n) id)

def centralFlip (n : ℕ) := liftAt 1 (liftAt 1 (revBits n) id) (liftAt 1 id (revBits n))

theorem tree_centralConj (n : ℕ) : Tree (n+2) (centralConj n) :=
  tree_liftAt (by decide) (tree_id (n+1)) (tree_liftAt (by decide) (tree_rev n) (tree_id n))

theorem tree_centralFlip (n : ℕ) : Tree (n+2) (centralFlip n) :=
  tree_liftAt (by decide) (tree_liftAt (by decide) (tree_rev n) (tree_id n))
    (tree_liftAt (by decide) (tree_id n) (tree_rev n))

theorem centralConj_even : centralConj n (2*x) = 2*x := liftAt_even

theorem centralConj_zero : centralConj n (4*x) = 4*x := by
  rw [show 4*x = 2*(2*x) by omega, centralConj_even]

theorem centralConj_one : centralConj n (4*x+1) = 4*revBits n x+1 := by
  rw [show 4*x+1 = 2*(2*x)+1 by omega, centralConj, liftAt_odd, liftAt_even]
  omega

theorem centralConj_two : centralConj n (4*x+2) = 4*x+2 := by
  rw [show 4*x+2 = 2*(2*x+1) by omega, centralConj_even]

theorem centralConj_three : centralConj n (4*x+3) = 4*x+3 := by
  rw [show 4*x+3 = 2*(2*x+1)+1 by omega, centralConj, liftAt_odd, liftAt_odd]
  rfl

theorem centralFlip_zero : centralFlip n (4*x) = 4*revBits n x+3 := by
  rw [show 4*x = 2*(2*x) by omega, centralFlip, liftAt_even, liftAt_even]
  omega

theorem centralFlip_one : centralFlip n (4*x+1) = 4*x+2 := by
  rw [show 4*x+1 = 2*(2*x)+1 by omega, centralFlip, liftAt_odd, liftAt_even, id_eq]
  omega

theorem centralFlip_two : centralFlip n (4*x+2) = 4*x+1 := by
  rw [show 4*x+2 = 2*(2*x+1) by omega, centralFlip, liftAt_even, liftAt_odd, id_eq]
  omega

theorem centralFlip_three : centralFlip n (4*x+3) = 4*revBits n x := by
  rw [show 4*x+3 = 2*(2*x+1)+1 by omega, centralFlip, liftAt_odd, liftAt_odd]
  omega

private theorem tree_four_cases (hx : x < 2^(n+2)) :
    ∃ u < 2^n, x = 4*u ∨ x = 4*u+1 ∨ x = 4*u+2 ∨ x = 4*u+3 := by
  rw [pow_succ, pow_succ] at hx
  exact ⟨x/4, by omega, by omega⟩

theorem centralConj_twice (hx : x < 2^(n+2)) : centralConj n (centralConj n x) = x := by
  obtain ⟨u, hu, rfl | rfl | rfl | rfl⟩ := tree_four_cases hx
  · rw [centralConj_zero, centralConj_zero]
  · rw [centralConj_one, centralConj_one, revBits_twice hu]
  · rw [centralConj_two, centralConj_two]
  · rw [centralConj_three, centralConj_three]

theorem centralConj_flip (hx : x < 2^(n+2)) :
    centralConj n (centralFlip n x) = revBits (n+2) (centralConj n x) := by
  obtain ⟨u, hu, rfl | rfl | rfl | rfl⟩ := tree_four_cases hx
  · rw [centralFlip_zero, centralConj_three, centralConj_zero]
    unfold revBits
    rw [pow_succ, pow_succ]
    omega
  · rw [centralFlip_one, centralConj_two, centralConj_one]
    unfold revBits
    rw [pow_succ, pow_succ]
    omega
  · rw [centralFlip_two, centralConj_one, centralConj_two]
    unfold revBits
    rw [pow_succ, pow_succ]
    omega
  · rw [centralFlip_three, centralConj_zero, centralConj_three]
    unfold revBits
    rw [pow_succ, pow_succ]
    omega

theorem firstFlip_twice (x : ℕ) : firstFlip (firstFlip x) = x := by
  obtain ⟨u, rfl | rfl⟩ : ∃ u, x = 2*u ∨ x = 2*u+1 := ⟨x/2, by omega⟩
  · rw [firstFlip_even, firstFlip_odd]
  · rw [firstFlip_odd, firstFlip_even]

theorem centralFlip_twice (hx : x < 2^(n+2)) : centralFlip n (centralFlip n x) = x := by
  obtain ⟨u, hu, rfl | rfl | rfl | rfl⟩ := tree_four_cases hx
  · rw [centralFlip_zero, centralFlip_three, revBits_twice hu]
  · rw [centralFlip_one, centralFlip_two]
  · rw [centralFlip_two, centralFlip_one]
  · rw [centralFlip_three, centralFlip_zero, revBits_twice hu]

theorem innerConj_rev (hx : x < 2^(n+1)) :
    innerConj n (revBits (n+1) x) = firstFlip (innerConj n x) := by
  have hu := (tree_innerConj n).maps hx
  have e := innerConj_flip hu
  rw [innerConj_twice hx] at e
  rw [← e, innerConj_twice ((tree_firstFlip n).maps hu)]

theorem centralConj_rev (hx : x < 2^(n+2)) :
    centralConj n (revBits (n+2) x) = centralFlip n (centralConj n x) := by
  have hu := (tree_centralConj n).maps hx
  have e := centralConj_flip hu
  rw [centralConj_twice hx] at e
  rw [← e, centralConj_twice ((tree_centralFlip n).maps hu)]

end HT01

/-! Lift data for the central restricted layer. -/
namespace HT01

open Finset

def belt (p : ℕ) : Words :=
  (range (2^(2*p))).filter fun x => wt (2*p) x = p ∧ height (2*p) x < 4

def fringe (p : ℕ) : Words :=
  (belt p).image fun x => 8*x+2

structure Pairing (p : ℕ) (B S₀ S₁ : Words) : Prop where
  holes : ∀ x ∈ B, x < 2^(2*p) ∧ wt (2*p) x + 1 = p
  dis : Disjoint S₀ S₁
  union : S₀ ∪ S₁ = belt p
  fill₀ : sortBits (2*p) ((ball (2*p) ((p : ℤ)-1) \ B) ∪ S₀) = ball (2*p) ((p : ℤ)-1)
  fill₁ : sortBits (2*p) ((ball (2*p) ((p : ℤ)-1) \ B) ∪ S₁) = ball (2*p) ((p : ℤ)-1)

end HT01
