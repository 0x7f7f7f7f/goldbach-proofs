import Conjectures.TriangleLogSaving.Rq10.Engine
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

section
open Finset RQTenRefine
namespace RQTenData

def cols : Finset ℕ := {7,109,112,116,117,126,135,144,149,151,154,157,161,162,168,170,171}
def column (x : ℕ) : ℕ := (0x83c0e000000358000160028004810000007000000000030000000000140000000000830000200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (5*x)) % 32
def pick (m : ℕ) : Finset ℕ := cols.filter fun x => m.testBit (column x)
def stamp (J : Finset ℕ) : ℕ := ∑ x ∈ J, 2 ^ column x

def forbidden : Finset (Finset ℕ) :=
  {{7,117,149,162}, {112,135,170,171}, {117,135,149,162}}

lemma pick_subset (m : ℕ) : pick m ⊆ cols := filter_subset _ _

lemma pick_mono {m n : ℕ} (h : m &&& n = m) : pick m ⊆ pick n := by
  intro x hx
  obtain ⟨hc,hb⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hc,?_⟩
  have h' := congrArg (fun t : ℕ => t.testBit (column x)) h
  change (m &&& n).testBit (column x) = m.testBit (column x) at h'
  rw [Nat.testBit_and,hb,Bool.true_and] at h'
  exact h'

def readEntry (A : DB) (j : ℕ) := (A.get (j / 64) >>> (28*(j % 64))) % 268435456
def keyAt (A : DB) (j : ℕ) := readEntry A j % 131072
def refAt (A : DB) (j : ℕ) := readEntry A j / 131072
def derive (A : DB) (j : ℕ) := pick (keyAt A j)

def failed (A : DB) (n : ℕ) := (range n).filter fun j => 1024 ≤ refAt A j
def failures (A : DB) (n : ℕ) := (failed A n).image (derive A)

def slot (A : DB) (n k : ℕ) (W : DB) (t : ℕ) (rejected : List ℕ) (j : ℕ) :=
  (derive A j).card = k ∧ stamp (derive A j) = keyAt A j ∧
    (j+1 < n → keyAt A j < keyAt A (j+1)) ∧
    if refAt A j < 1024 then
      refAt A j < t ∧ keyAt A j &&& W.get (refAt A j) = keyAt A j
    else keyAt A j ∈ rejected

def Indexed (A : DB) (n k : ℕ) (W : DB) (t : ℕ) (rejected : List ℕ) :=
  ∀ j ∈ range n, slot A n k W t rejected j

lemma next_block {m r : ℕ} {f : ℕ → Prop} (h : ∀ j ∈ range m, f j)
    (h' : ∀ j ∈ range r, f (m+j)) : ∀ j ∈ range (m+r), f j := by
  intro j hj
  by_cases e : j < m
  · exact h j (mem_range.mpr e)
  have l := Nat.le_of_not_lt e
  have e' : j-m < r := by
    have e' : m + (j-m) < m+r := by
      rw [Nat.add_sub_of_le l]
      exact mem_range.mp hj
    exact Nat.lt_of_add_lt_add_left e'
  simpa only [Nat.add_sub_of_le l] using h' (j-m) (mem_range.mpr e')

variable {A W : DB} {n k t : ℕ} {rejected : List ℕ}

lemma indexed_order (h : Indexed A n k W t rejected)
    (i j : ℕ) (hi : i < j) (hj : j < n) : keyAt A i < keyAt A j := by
  induction j with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ j ih =>
    have step := (h j (mem_range.mpr (Nat.lt_of_succ_lt hj))).2.2.1 hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hij
    · exact step
    exact Nat.lt_trans (ih hij (Nat.lt_of_succ_lt hj)) step

lemma indexed_inj (h : Indexed A n k W t rejected) :
    Set.InjOn (derive A) (↑(range n) : Set ℕ) := by
  intro i hi j hj e
  have eq : keyAt A i = keyAt A j :=
    (h i hi).2.1.symm.trans ((congrArg stamp e).trans (h j hj).2.1)
  rcases lt_trichotomy i j with hij|hij|hij
  · exact ((indexed_order h i j hij (mem_range.mp hj)).ne eq).elim
  · exact hij
  exact ((indexed_order h j i hij (mem_range.mp hi)).ne eq.symm).elim

lemma indexed_image (h : Indexed A n k W t rejected) (hn : cols.card.choose k = n) :
    (range n).image (derive A) = powersetCard k cols := by
  apply eq_of_subset_of_card_le
  · intro J hJ
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hJ
    exact mem_powersetCard.mpr ⟨pick_subset _,(h j hj).1⟩
  rw [card_image_iff.mpr (indexed_inj h),card_range,card_powersetCard,hn]

lemma indexed_count (h : Indexed A n k W t rejected) :
    (failures A n).card = (failed A n).card := by
  apply card_image_iff.mpr
  intro i hi j hj
  exact indexed_inj h (mem_filter.mp hi).1 (mem_filter.mp hj).1

lemma indexed_spec (h : Indexed A n k W t rejected) (hn : cols.card.choose k = n)
    (can : Finset ℕ → Prop) (yes : ∀ i ∈ range t, ∀ J ⊆ pick (W.get i), can J)
    (no : ∀ m ∈ rejected, ¬can (pick m)) :
    (∀ J ∈ powersetCard k cols, can J ↔ J ∉ failures A n) ∧
      failures A n ⊆ powersetCard k cols := by
  have img := indexed_image h hn
  constructor
  · intro J hj
    constructor
    · intro hc hb
      obtain ⟨j,hflag,rfl⟩ := mem_image.mp hb
      have hraw : j ∈ range n ∧ 1024 ≤ refAt A j := mem_filter.mp hflag
      obtain ⟨hr,hf⟩ := hraw
      have hm := (h j hr).2.2.2
      rw [ite_eq_right (Nat.not_lt.mpr hf)] at hm
      exact no _ hm hc
    intro hb
    rw [← img] at hj
    obtain ⟨j,hentry,rfl⟩ := mem_image.mp hj
    have ht : refAt A j < 1024 :=
      Nat.lt_of_not_ge fun hh => hb (mem_image.mpr ⟨j,mem_filter.mpr ⟨hentry,hh⟩,rfl⟩)
    have hm := (h j hentry).2.2.2
    rw [ite_eq_left ht] at hm
    exact yes _ (mem_range.mpr hm.1) _ (pick_mono hm.2)
  rw [← img]
  exact image_mono (derive A) (show failed A n ⊆ range n from filter_subset _ _)

end RQTenData
end
