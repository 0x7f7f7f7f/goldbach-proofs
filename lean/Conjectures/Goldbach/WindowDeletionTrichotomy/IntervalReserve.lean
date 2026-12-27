import Conjectures.Goldbach.WindowDeletionTrichotomy.ReserveCut

/-!
任意长短的整数区间，各有独立的删项预算。
在每个前缀上同时达到最小并集。下界对任意集合成立，反向构造用到连续性。
-/

open Finset
noncomputable section
namespace WindowDeletionTrichotomyIntervalReserve

variable {I : Type} [DecidableEq I] (W : I → Finset ℕ) (loss : I → ℕ)

def val (n : ℕ) (T : Finset I) :=
  ((T.biUnion W) ∩ range n).card - ∑ i ∈ T, loss i

def bound (J : Finset I) (n : ℕ) := J.powerset.sup (val W loss n)

def peaks (J : Finset I) (n : ℕ) :=
  (range n).filter (fun x => bound W loss J x < bound W loss J (x+1))

def legal (J : Finset I) (A : I → Finset ℕ) :=
  ∀ i ∈ J, A i ⊆ W i ∧ (W i \ A i).card ≤ loss i

variable {W loss} {J : Finset I} {n m : ℕ}

omit [DecidableEq I] in
theorem lower {A : I → Finset ℕ} (ha : legal W loss J A) (n : ℕ) :
    bound W loss J n ≤ ((J.biUnion A) ∩ range n).card := by
  apply Finset.sup_le
  intro T ht
  have h := mem_powerset.mp ht
  have hs : T.biUnion W ∩ range n ⊆
      (J.biUnion A ∩ range n) ∪ T.biUnion (fun i => W i \ A i) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hx
    by_cases he : x ∈ A i
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,h hi,he⟩,hx'⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hw,he⟩⟩)
  have hb := (card_le_card hs).trans (card_union_le _ _)
  apply Nat.sub_le_iff_le_add.mpr
  exact hb.trans (Nat.add_le_add_left (card_biUnion_le.trans
    (sum_le_sum (fun i hi => (ha i (h hi)).2))) _)

omit [DecidableEq I] in
theorem witness (W : I → Finset ℕ) (loss : I → ℕ) (J : Finset I) (n : ℕ) :
    ∃ T ⊆ J, bound W loss J n + ∑ i ∈ T, loss i = (T.biUnion W ∩ range n).card := by
  by_cases hz : bound W loss J n = 0
  · exact ⟨∅,empty_subset _,by simp [hz]⟩
  obtain ⟨T,ht,he⟩ := exists_mem_eq_sup J.powerset ⟨∅,mem_powerset.mpr (empty_subset J)⟩
    (val W loss n)
  change bound W loss J n = _ at he
  unfold val at he
  exact ⟨T,mem_powerset.mp ht,by omega⟩

omit [DecidableEq I] in
theorem pay {T : Finset I} (h : T ⊆ J) (n : ℕ) :
    (T.biUnion W ∩ range n).card ≤ bound W loss J n + ∑ i ∈ T, loss i := by
  apply Nat.sub_le_iff_le_add.mp
  exact le_sup (f := val W loss n) (mem_powerset.mpr h)

omit [DecidableEq I] in
theorem monotone (hm : m ≤ n) : bound W loss J m ≤ bound W loss J n := by
  obtain ⟨T,ht,he⟩ := witness W loss J m
  have h1 := pay (W := W) (loss := loss) ht n
  have h2 := card_le_card (inter_subset_inter (Subset.refl (T.biUnion W)) (range_mono hm))
  omega

omit [DecidableEq I] in
theorem step (W : I → Finset ℕ) (loss : I → ℕ) (J : Finset I) (n : ℕ) :
    bound W loss J (n+1) ≤ bound W loss J n+1 := by
  obtain ⟨T,ht,he⟩ := witness W loss J (n+1)
  have h1 := pay (W := W) (loss := loss) ht n
  have hs : T.biUnion W ∩ range (n+1) ⊆ insert n (T.biUnion W ∩ range n) := by
    intro x hx
    obtain ⟨hx,hr⟩ := mem_inter.mp hx
    rcases (Nat.lt_succ_iff.mp (mem_range.mp hr)).eq_or_lt with rfl|hl
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hx,mem_range.mpr hl⟩)
  have h2 := (card_le_card hs).trans (card_insert_le ..)
  omega

omit [DecidableEq I] in
theorem size (W : I → Finset ℕ) (loss : I → ℕ) (J : Finset I) (n : ℕ) :
    (peaks W loss J n).card = bound W loss J n := by
  induction n with
  | zero =>
    obtain ⟨T,_,he⟩ := witness W loss J 0
    simp [peaks] at he ⊢
    omega
  | succ n ih =>
    have h1 := monotone (W := W) (loss := loss) (J := J) (Nat.le_succ n)
    change bound W loss J n ≤ bound W loss J (n+1) at h1
    have h2 := step W loss J n
    have hn : n ∉ peaks W loss J n := by simp [peaks]
    unfold peaks at ih hn ⊢
    rw [range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem hn]
      omega
    · omega

omit [DecidableEq I] in
theorem restrict_peaks (hm : m ≤ n) :
    peaks W loss J n ∩ range m = peaks W loss J m := by
  ext x
  simp only [peaks,mem_inter,mem_filter,mem_range]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans_le hm,h.2⟩,h.1⟩⟩

theorem charge {a b : ℕ} (hab : a ≤ b) {i : I} (hi : i ∈ J) (he : W i = Ico a b) :
    bound W loss J a + (W i).card ≤ bound W loss J b + loss i := by
  obtain ⟨T,ht,hT⟩ := witness W loss J a
  have h1 := pay (W := W) (loss := loss) (insert_subset hi ht) b
  have h2 : ∑ j ∈ insert i T, loss j ≤ loss i + ∑ j ∈ T, loss j := by
    by_cases hm : i ∈ T
    · rw [insert_eq_of_mem hm]
      omega
    · exact (sum_insert hm).le
  have hd : Disjoint (T.biUnion W ∩ range a) (W i) := by
    rw [he,disjoint_left]
    intro x hx hy
    exact (mem_range.mp (mem_inter.mp hx).2).not_ge (mem_Ico.mp hy).1
  have hs : T.biUnion W ∩ range a ∪ W i ⊆ (insert i T).biUnion W ∩ range b := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hx,hr⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨biUnion_subset_biUnion_of_subset_left _ (subset_insert ..) hx,
        range_mono hab hr⟩
    · exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,mem_insert_self ..,hx⟩,
        mem_range.mpr (mem_Ico.mp (he ▸ hx)).2⟩
  have h3 := card_le_card hs
  rw [card_union_of_disjoint hd] at h3
  omega

def windows (W : I → Finset ℕ) (J : Finset I) (N : ℕ) :=
  ∀ i ∈ J, ∃ a b, a ≤ b ∧ b ≤ N ∧ W i = Ico a b

theorem possible (hw : windows W J n) (loss : I → ℕ) :
    legal W loss J (fun i => W i ∩ peaks W loss J n) := by
  intro i hi
  refine ⟨inter_subset_left,?_⟩
  obtain ⟨a,b,hab,hb,he⟩ := hw i hi
  let U := peaks W loss J n
  have h1 := charge (loss := loss) hab hi he
  have h2 : (U ∩ range a).card = bound W loss J a := by
    rw [show U ∩ range a = _ from restrict_peaks (hab.trans hb),size]
  have h3 : (U ∩ range b).card = bound W loss J b := by
    rw [show U ∩ range b = _ from restrict_peaks hb,size]
  have hs : U ∩ range b ⊆ U ∩ range a ∪ (W i ∩ U) := by
    intro x hx
    obtain ⟨hx,hr⟩ := mem_inter.mp hx
    rcases lt_or_ge x a with ha|ha
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_range.mpr ha⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨he.symm ▸ mem_Ico.mpr ⟨ha,mem_range.mp hr⟩,hx⟩)
  have h4 := (card_le_card hs).trans (card_union_le _ _)
  have h5 := card_sdiff_add_card_inter (W i) (W i ∩ U)
  rw [← inter_assoc,inter_self] at h5
  change (W i \ (W i ∩ U)).card ≤ _
  omega

theorem attain (hw : windows W J n) (loss : I → ℕ) :
    ∃ A, legal W loss J A ∧ ∀ m ≤ n, ((J.biUnion A) ∩ range m).card = bound W loss J m := by
  refine ⟨_,possible hw loss,fun m hm => le_antisymm ?_ (lower (possible hw loss) _)⟩
  rw [← size W loss J m,← restrict_peaks hm]
  apply card_le_card
  intro x hx
  obtain ⟨hx,hr⟩ := mem_inter.mp hx
  obtain ⟨_,_,ha⟩ := mem_biUnion.mp hx
  exact mem_inter.mpr ⟨(mem_inter.mp ha).2,hr⟩

end WindowDeletionTrichotomyIntervalReserve
