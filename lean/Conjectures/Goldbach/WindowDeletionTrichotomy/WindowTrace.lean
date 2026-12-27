import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowReserve

/-!
在无限整数射线上试走。先跳过 d 个未用位置，接着取 k 个。
每一步新取的 k 个位置必定连续，且都在以往选择的右侧。
-/

open Finset
noncomputable section
namespace WindowDeletionTrichotomyWindowTrace

def height (U : Finset ℕ) (b : ℕ) := (U.filter fun x => b ≤ x).card

def used (a : ℕ → ℕ) (k d : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 =>
    let U := used a k d i
    let p := a i + d + height U (a i)
    U ∪ Ico p (p+k)

def load (a : ℕ → ℕ) (k d i : ℕ) := height (used a k d i) (a i)

def start (a : ℕ → ℕ) (k d i : ℕ) := a i + d + load a k d i

def block (a : ℕ → ℕ) (k d i : ℕ) := Ico (start a k d i) (start a k d i+k)

variable {a : ℕ → ℕ} {i j k d : ℕ}

theorem advance (a : ℕ → ℕ) (k d i : ℕ) :
    used a k d (i+1) = used a k d i ∪ block a k d i := by
  rw [used]
  rfl

theorem grow (a : ℕ → ℕ) (k d : ℕ) (h : i ≤ j) :
    used a k d i ⊆ used a k d j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ j _ ih => rw [advance]; exact ih.trans subset_union_left

theorem cover {U : Finset ℕ} {x y : ℕ} :
    height U x ≤ height U y + (y-x) := by
  have h : (U.filter fun z => x ≤ z) ⊆ (U.filter fun z => y ≤ z) ∪ Ico x y := by
    intro z hz
    obtain ⟨hz,hx⟩ := mem_filter.mp hz
    rcases le_or_gt y z with hy | hy
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hy⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨hx,hy⟩)
  have he := (card_le_card h).trans (card_union_le _ _)
  rw [Nat.card_Ico] at he
  exact he

theorem jump (ha : Monotone a) (limit : ∀ x ∈ used a k d i, x < start a k d i) :
    start a k d i + k ≤ start a k d (i+1) := by
  have hs : a i ≤ start a k d i := by unfold start; omega
  have hd : Disjoint ((used a k d i).filter fun x => a i ≤ x) (block a k d i) := by
    rw [disjoint_left]
    intro x hx hy
    exact (limit _ (mem_filter.mp hx).1).not_ge (mem_Ico.mp hy).1
  have hb : ((used a k d i).filter fun x => a i ≤ x) ∪ block a k d i ⊆
      ((used a k d (i+1)).filter fun x => a i ≤ x) := by
    rw [advance]
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_union_left _ hx,hx'⟩
    · exact mem_filter.mpr ⟨mem_union_right _ hx,hs.trans (mem_Ico.mp hx).1⟩
  have h1 := card_le_card hb
  rw [card_union_of_disjoint hd,block,Nat.card_Ico] at h1
  have h2 := cover (U := used a k d (i+1)) (x := a i) (y := a (i+1))
  have h3 : a i ≤ a (i+1) := ha (Nat.le_succ i)
  unfold start load height at *
  omega

theorem limit (ha : Monotone a) (k d i : ℕ) :
    ∀ x ∈ used a k d i, x < start a k d i := by
  induction i with
  | zero => simp [used]
  | succ i ih =>
    have h := jump ha ih
    intro x hx
    rw [advance] at hx
    rcases mem_union.mp hx with hx|hx
    · have := ih x hx
      omega
    · exact (mem_Ico.mp hx).2.trans_le h

theorem ordered (ha : Monotone a) (k d : ℕ) : Monotone (start a k d) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (Nat.le_add_right ..).trans (jump ha (limit ha k d i))

theorem size (ha : Monotone a) (k d i : ℕ) : (used a k d i).card = i*k := by
  induction i with
  | zero => simp [used]
  | succ i ih =>
    have hd : Disjoint (used a k d i) (block a k d i) := by
      rw [disjoint_left]
      exact fun x hx hy => (limit ha k d i _ hx).not_ge (mem_Ico.mp hy).1
    rw [advance,card_union_of_disjoint hd,block,Nat.card_Ico,ih,Nat.succ_mul]
    omega

theorem recent (ha : Monotone a) (h : j ≤ i) {x : ℕ}
    (hx : x ∈ used a k d i \ used a k d j) : start a k d j ≤ x := by
  induction i, h using Nat.le_induction with
  | base => simp at hx
  | succ i hi ih =>
    rw [advance] at hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hx with hx|hx
    · exact ih (mem_sdiff.mpr ⟨hx,hx'⟩)
    · exact (ordered ha k d hi).trans (mem_Ico.mp hx).1

theorem reaches (ha : Monotone a) {x t : ℕ} (hx : (t-1)*k < x) (hu : x ≤ t*k)
    (ht : 0 < t) (hi : t ≤ i) :
    x ≤ load a k d i ↔ a i + x ≤ start a k d (i-t) + t*k := by
  let j := i-t
  have hj : j+1 ≤ i := by unfold j; omega
  have he : i*k = j*k+t*k := by rw [← add_mul,show j+t=i by unfold j; omega]
  have h0 : (t-1).succ = t := by omega
  have h1 : (t-1)*k + k = t*k := by rw [← Nat.succ_mul,h0]
  have h2 := grow a k d hj
  have h3 := grow a k d (show j ≤ i by omega)
  have h4 : (used a k d i \ used a k d (j+1)).card = i*k-(j+1)*k := by
    rw [card_sdiff_of_subset h2,size ha,size ha]
  have h5 : (used a k d i \ used a k d j).card = t*k := by
    rw [card_sdiff_of_subset h3,size ha,size ha,he]
    omega
  change x ≤ height (used a k d i) (a i) ↔ a i + x ≤ start a k d j + t*k
  constructor
  · intro hh
    have hs : ((used a k d i).filter fun z => a i ≤ z) ⊆
        (used a k d i \ used a k d (j+1)) ∪ Ico (a i) (start a k d j+k) := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      by_cases hy : z ∈ used a k d (j+1)
      · apply mem_union_right
        refine mem_Ico.mpr ⟨hz',?_⟩
        rw [advance] at hy
        rcases mem_union.mp hy with hy|hy
        · exact (limit ha k d j _ hy).trans_le (Nat.le_add_right ..)
        · exact (mem_Ico.mp hy).2
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,hy⟩)
    have hg := hh.trans ((card_le_card hs).trans (card_union_le _ _))
    rw [h4,Nat.succ_mul,Nat.card_Ico] at hg
    omega
  · intro hh
    have hs : used a k d i \ used a k d j ⊆
        ((used a k d i).filter fun z => a i ≤ z) ∪ Ico (start a k d j) (a i) := by
      intro z hz
      rcases le_or_gt (a i) z with hl|hl
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hl⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨recent ha (show j ≤ i by omega) hz,hl⟩)
    have hg := (card_le_card hs).trans (card_union_le _ _)
    rw [h5,Nat.card_Ico] at hg
    unfold height
    omega

end WindowDeletionTrichotomyWindowTrace
