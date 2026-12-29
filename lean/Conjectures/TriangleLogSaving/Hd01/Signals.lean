import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

-- WinRank
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Win

variable {R b d t u p q i : ℕ}

/-- Admissible step locations. Their ranks allow the two constant
boundary steps to be dealt with without inserting extra primes. -/
def sieve (R b : ℕ) : Finset ℕ :=
  (range (4*R+1)).filter fun p => p.Prime ∧ R ≤ p ∧ b < 20*p

theorem mem_sieve : p ∈ sieve R b ↔ p.Prime ∧ R ≤ p ∧ p ≤ 4*R ∧ b < 20*p := by
  simp only [sieve, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

def active (R b d t : ℕ) : Finset ℕ :=
  (sieve R b).filter fun p => 20*(p*t) ≤ b*d

def idx (R b d t : ℕ) := (active R b d t).card

def rank (P : Finset ℕ) (p : ℕ) := (P.filter fun q => q ≤ p).card

theorem idx_le (R b d t : ℕ) : idx R b d t ≤ (sieve R b).card := card_filter_le _ _

theorem sieve_le (R b : ℕ) : (sieve R b).card ≤ 4*R+1 :=
  (card_filter_le _ _).trans (card_range _).le

private theorem rank_lt (P : Finset ℕ) (hq : q ∈ P) (hpq : p < q) :
    rank P p < rank P q := by
  refine card_lt_card ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    (mem_filter.mp h).2.trans hpq.le⟩, ?_⟩
  intro h
  exact hpq.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hq, le_refl q⟩))).2

theorem of_rank (P : Finset ℕ) (hi : 0 < i) (hi' : i ≤ P.card) :
    ∃ p ∈ P, rank P p = i := by
  have hinj : Set.InjOn (rank P) (P : Set ℕ) := by
    intro p hp q hq he
    exact le_antisymm (le_of_not_gt (fun h => (rank_lt P hp h).ne he.symm))
      (le_of_not_gt (fun h => (rank_lt P hq h).ne he))
  have hset : P.image (rank P) = Icc 1 P.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, le_rfl⟩⟩, card_filter_le _ _⟩
    · rw [card_image_of_injOn hinj, Nat.card_Icc]
      omega
  exact mem_image.mp (hset.symm ▸ mem_Icc.mpr ⟨hi, hi'⟩)

theorem rank_le_iff (hp : p ∈ sieve R b) :
    rank (sieve R b) p ≤ idx R b d t ↔ 20*(p*t) ≤ b*d := by
  constructor
  · intro h
    by_contra hn
    have hlt : idx R b d t < rank (sieve R b) p := by
      refine card_lt_card ⟨?_, fun hs => hn (mem_filter.mp (hs
        (mem_filter.mpr ⟨hp, le_rfl⟩))).2⟩
      intro q hq
      obtain ⟨hq', hq''⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq', le_of_not_gt (fun hpq =>
        hn ((Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right t hpq.le)).trans hq''))⟩
    exact hlt.not_ge h
  · intro h
    refine card_le_card fun q hq => ?_
    obtain ⟨hq', hq''⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq', (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right t hq'')).trans h⟩

theorem double_cross (htu : t ≤ u) (hp : p ∈ active R b d t) (hq : q ∈ active R b d t)
    (hp' : p ∉ active R b d u) (hq' : q ∉ active R b d u) (hne : p ≠ q) :
    idx R b d u + 2 ≤ idx R b d t := by
  have hs : active R b d u ⊆ active R b d t := by
    intro a ha
    obtain ⟨ha', ha''⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha', (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left a htu)).trans ha''⟩
  have he := card_le_card (insert_subset hp (insert_subset hq hs))
  rw [card_insert_of_notMem (by simp [hne, hp']), card_insert_of_notMem hq'] at he
  exact he

end HD01.Win
end
end

-- WinBits
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Win

variable {R b d i j : ℕ} {a : ℕ × ℕ}

def family (R b : ℕ) : Finset (ℕ × ℕ) :=
  let I := range ((sieve R b).card + 1)
  (I ×ˢ I).filter fun a => a.1+2 ≤ a.2

def code (i j : ℕ) : ℕ × ℕ := (min i j, max i j)

def hit (a : ℕ × ℕ) (i j : ℕ) : ℝ := if code i j = a then 1 else 0

def bit (u i : ℕ) : ℝ := if u ≤ i then 1 else 0

def mixed (u v i j : ℕ) : ℝ := bit u i * bit v j + bit v i * bit u j

theorem gap (ha : a ∈ family R b) : a.1+2 ≤ a.2 := (mem_filter.mp ha).2

theorem size (R b : ℕ) : (family R b).card ≤ (4*R+2)^2 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_range, pow_two]
  have h := sieve_le R b
  exact Nat.mul_le_mul (by omega) (by omega)

theorem binary (a : ℕ × ℕ) (i j : ℕ) : hit a i j = 0 ∨ hit a i j = 1 := by
  unfold hit
  split <;> simp

theorem total (R b i j : ℕ) :
    (∑ a ∈ family R b, hit a i j) = if code i j ∈ family R b then 1 else 0 := by
  simp only [hit, sum_ite_eq]

theorem miss (hi : i ≤ (sieve R b).card) (hj : j ≤ (sieve R b).card)
    (h : code i j ∉ family R b) : i ≤ j+1 ∧ j ≤ i+1 := by
  have h' : ¬ min i j + 2 ≤ max i j := fun he =>
    h (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by unfold code; simp only; omega),
      mem_range.mpr (by unfold code; simp only; omega)⟩, he⟩)
  omega

theorem hit_eq (h : code i j = a) : (i = a.1 ∨ i = a.2) ∧ (j = a.1 ∨ j = a.2) := by
  subst a
  simp only [code]
  omega

private theorem diff_bit (u i : ℕ) : bit u i - bit (u+1) i = if u = i then 1 else 0 := by
  unfold bit
  split_ifs <;> first | omega | norm_num

private theorem hit_prod (ha : a.1 + 2 ≤ a.2) (i j : ℕ) :
    hit a i j = (if a.1 = i then 1 else 0) * (if a.2 = j then 1 else 0) +
      (if a.2 = i then 1 else 0) * (if a.1 = j then 1 else 0) := by
  simp only [hit, code, Prod.ext_iff]
  split_ifs <;> first | omega | norm_num

theorem expand_hit (ha : a.1+2 ≤ a.2) (i j : ℕ) :
    hit a i j = mixed a.1 a.2 i j - mixed (a.1+1) a.2 i j -
      mixed a.1 (a.2+1) i j + mixed (a.1+1) (a.2+1) i j := by
  rw [hit_prod ha, ← diff_bit, ← diff_bit, ← diff_bit, ← diff_bit]
  unfold mixed
  ring

end HD01.Win
end
end
