import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowReserve

/-!
步长不少于需求时，每行先前都取最右边的 k 项即可使重叠上界处处取等。
这一行少给一个位置，就能让某段合法历史无法继续。
-/

open Finset WindowDeletionTrichotomyWindowReserve
noncomputable section
namespace WindowDeletionTrichotomyWindowHistory

def window (q s i : ℕ) := Ico (i*s) (i*s+q)

def last (q s k i : ℕ) := Ico (i*s+q-k) (i*s+q)

variable {q s k i j : ℕ}

theorem inside (hq : k ≤ q) (s i : ℕ) :
    last q s k i ⊆ window q s i ∧ (last q s k i).card = k := by
  constructor
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨by omega,h2⟩
  · rw [last,Nat.card_Ico]
    omega

theorem apart (q : ℕ) (hs : k ≤ s) (h : i < j) :
    Disjoint (last q s k i) (last q s k j) := by
  have hg := Nat.mul_le_mul_right s h
  rw [Nat.succ_mul] at hg
  rw [disjoint_left]
  intro x hx hy
  have h1 := (mem_Ico.mp hx).2
  have h2 := (mem_Ico.mp hy).1
  omega

theorem overlap (q s k : ℕ) (h : i < j) :
    (window q s j ∩ last q s k i).card = charge q s k (j-i) := by
  rw [window,last,Ico_inter_Ico,Nat.card_Ico,charge,Nat.sub_mul]
  have := Nat.mul_le_mul_right s h.le
  omega

theorem exact_stage (hq : k ≤ q) (hs : k ≤ s) (n : ℕ) :
    k + (window q s n ∩ (range n).biUnion (last q s k)).card = need q s k (n+1) := by
  have hd : (↑(range n) : Set ℕ).PairwiseDisjoint
      (fun i => window q s n ∩ last q s k i) := by
    intro i _ j _ hij
    have ha : Disjoint (last q s k i) (last q s k j) := by
      rcases hij.lt_or_gt with h|h
      · exact apart q hs h
      · exact (apart q hs h).symm
    exact ha.mono inter_subset_right inter_subset_right
  rw [inter_biUnion,card_biUnion hd]
  have he : (∑ i ∈ range n, (window q s n ∩ last q s k i).card) =
      ∑ i ∈ range n, charge q s k (n-1-i+1) := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [overlap q s k h,show n-1-i+1 = n-i by omega]
  have h := sum_range_reflect (fun j => charge q s k (j+1)) n
  rw [he,h,need,sum_range_succ',show charge q s k 0 = k by simp [charge,hq],add_comm]

theorem sharp (hk : 0 < k) (hq : k ≤ q) (hs : k ≤ s) (n : ℕ) :
    ∃ F, packing (window q s) F k n ∧
      ∃ T ⊆ window q s n, T.card = need q s k (n+1)-1 ∧
        (T \ (range n).biUnion F).card < k := by
  refine ⟨last q s k,⟨fun i _ => inside hq s i,fun _ _ _ h => apart q hs h⟩,?_⟩
  let U := (range n).biUnion (last q s k)
  let X := window q s n ∩ U
  obtain ⟨Y,hy,hc⟩ := WindowDeletionTrichotomyReserveCut.small
    (show k-1 ≤ (last q s k n).card from (Nat.sub_le _ _).trans (inside hq s n).2.ge)
  have he : Disjoint U (last q s k n) := by
    rw [disjoint_comm,disjoint_biUnion_right]
    exact fun i hi => (apart q hs (mem_range.mp hi)).symm
  have hd : Disjoint X Y := he.mono inter_subset_right hy
  refine ⟨X ∪ Y,union_subset inter_subset_left (hy.trans (inside hq s n).1),?_,?_⟩
  · have hh : k + X.card = _ := exact_stage hq hs n
    rw [card_union_of_disjoint hd,hc]
    omega
  · have hu : (X ∪ Y) \ U ⊆ Y := by
      intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      exact (mem_union.mp hz).resolve_left fun h => hn (mem_inter.mp h).2
    exact (card_le_card hu).trans_lt (by omega)

end WindowDeletionTrichotomyWindowHistory
