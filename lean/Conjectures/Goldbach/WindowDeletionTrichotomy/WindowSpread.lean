import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowGrowth
import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowReserve

/-!
任取 d+1 行。先用给定最小间距找出 j+1 行，使这些原始区间的并集尽量大。
当行号连续且间距固定时，任何 j+1 行均不能超出同一个界。
-/

open Finset WindowDeletionTrichotomyWindowGrowth
noncomputable section
namespace WindowDeletionTrichotomyWindowSpread

def row {n : ℕ} (a : ℕ → ℕ) (q : ℕ) (i : Fin n) := Ico (a i.val) (a i.val + q)

def regular (s i : ℕ) := i*s

variable {n q s m r j d t : ℕ} {a : ℕ → ℕ} {J : Finset (Fin n)}

theorem many (hJ : d+1 ≤ J.card) (i : Fin n) (hi : ∀ z ∈ J, i ≤ z) (t : ℕ) :
    d+1-t ≤ (J.filter fun z => i.val+t ≤ z.val).card := by
  have h : (J.filter fun z => ¬ i.val+t ≤ z.val).card ≤ t := by
    have hs : (J.filter fun z => ¬ i.val+t ≤ z.val).image Fin.val ⊆ Ico i.val (i.val+t) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hz,ht⟩ := mem_filter.mp hz
      exact mem_Ico.mpr ⟨hi z hz,lt_of_not_ge ht⟩
    have he := card_le_card hs
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at he
    omega
  have he := card_filter_add_card_filter_not (s := J) (fun z => i.val+t ≤ z.val)
  omega

theorem next (ha : ∀ i, a i+s ≤ a (i+1))
    (i : Fin n) (T : Finset (Fin n)) (ht : ∀ z ∈ T, i.val+t ≤ z.val) :
    min q (t*s) + (T.biUnion (row a q)).card ≤
      ((insert i T).biUnion (row a q)).card := by
  let L := Ico (a i.val) (a i.val + min q (t*s))
  have hd : Disjoint L (T.biUnion (row a q)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨z,hz,hh⟩ := mem_biUnion.mp hy
    have h1 := (mem_Ico.mp hx).2
    have h2 := (mem_Ico.mp hh).1
    have h3 := ht z hz
    have h4 := WindowDeletionTrichotomyWindowReserve.gap ha (show i.val ≤ z.val by omega)
    have h5 := Nat.mul_le_mul_right s (show t ≤ z.val-i.val by omega)
    omega
  have hs : L ∪ T.biUnion (row a q) ⊆ (insert i T).biUnion (row a q) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨h1,h2⟩ := mem_Ico.mp h
      exact mem_biUnion.mpr ⟨i,mem_insert_self ..,mem_Ico.mpr ⟨h1,by omega⟩⟩
    · exact biUnion_subset_biUnion_of_subset_left _ (subset_insert ..) h
  have h := card_le_card hs
  rw [card_union_of_disjoint hd] at h
  simpa [L] using h

theorem lower (hq : q = m*s+r) (hr : r ≤ s) (ha : ∀ i, a i+s ≤ a (i+1))
    (hJ : d+1 ≤ J.card) (hj : j ≤ d) :
    ∃ T ⊆ J, T.card = j+1 ∧ q + gain q s m r d j ≤ (T.biUnion (row a q)).card := by
  induction j generalizing d J with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
    exact ⟨{i},singleton_subset_iff.mpr hi,by simp,by simp [WindowDeletionTrichotomyWindowGrowth.zero,row]⟩
  | succ j ih =>
    obtain ⟨t,e,ht,hj',he,hg⟩ := WindowDeletionTrichotomyWindowGrowth.split hq hr hj
    obtain ⟨i,hi,hl⟩ := exists_min_image J id (card_pos.mp (show 0 < J.card by omega))
    change ∀ z ∈ J, i ≤ z at hl
    let K := J.filter fun z => i.val+t ≤ z.val
    have hk : e+1 ≤ K.card := (show e+1 ≤ d+1-t by omega).trans (many hJ i hl t)
    obtain ⟨T,hs,hc,hm⟩ := ih hk hj'
    have hx (z : Fin n) (hz : z ∈ T) : i.val+t ≤ z.val := (mem_filter.mp (hs hz)).2
    have hn : i ∉ T := fun hy => by have := hx i hy; omega
    refine ⟨insert i T,insert_subset hi (hs.trans (filter_subset ..)),?_,?_⟩
    · rw [card_insert_of_notMem hn,hc]
    · have h := next (q := q) ha i T hx
      rw [← hg]
      omega

theorem front (s q : ℕ) (i u : Fin n) (hi : i ≤ u) (hu : u ∈ J) :
    ((insert i J).biUnion (row (regular s) q)).card ≤
      min q ((u.val-i.val)*s) + (J.biUnion (row (regular s) q)).card := by
  let L := Ico (i.val*s) (i.val*s+min q ((u.val-i.val)*s))
  have he : i.val*s + (u.val-i.val)*s = u.val*s := by
    rw [← add_mul,Nat.add_sub_of_le (show i.val ≤ u.val from hi)]
  have hs : (insert i J).biUnion (row (regular s) q) ⊆
      L ∪ (J.biUnion (row (regular s) q)) := by
    intro x hx
    obtain ⟨z,hz,hrow⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hz with hzi | h
    · subst z
      obtain ⟨h1,h2⟩ := mem_Ico.mp hrow
      unfold regular at h1 h2
      by_cases hl : x < u.val*s
      · exact mem_union_left _ (mem_Ico.mpr ⟨h1,by omega⟩)
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨u,hu,mem_Ico.mpr ⟨le_of_not_gt hl,by unfold regular; omega⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨z,h,hrow⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [L] using hh

theorem upper (hq : q = m*s+r) (hr : r ≤ s)
    (hc : J.card = j+1) (hd : ∀ u ∈ J, ∀ v ∈ J, v.val ≤ u.val+d) :
    (J.biUnion (row (regular s) q)).card ≤ q + gain q s m r d j := by
  induction j generalizing d J with
  | zero =>
    obtain ⟨z,rfl⟩ := card_eq_one.mp hc
    simp [WindowDeletionTrichotomyWindowGrowth.zero,row]
  | succ j ih =>
    obtain ⟨i,hi,hl⟩ := exists_min_image J id (card_pos.mp (show 0 < J.card by omega))
    change ∀ z ∈ J, i ≤ z at hl
    let K := J.erase i
    have hk : K.card = j+1 := by unfold K; rw [card_erase_of_mem hi,hc]; omega
    obtain ⟨u,hu,hm⟩ := exists_min_image K id (card_pos.mp (show 0 < K.card by omega))
    change ∀ z ∈ K, u ≤ z at hm
    have hs : K ⊆ J := erase_subset ..
    let t := u.val-i.val
    have h1 : i.val ≤ u.val := hl u (hs hu)
    have h2 := hd i hi u (hs hu)
    have he : d-t+t = d := by unfold t; omega
    have hn (v : Fin n) (hv : v ∈ K) (w : Fin n) (hw : w ∈ K) :
        w.val ≤ v.val + (d-t) := by
      have h3 : u.val ≤ v.val := hm v hv
      have h4 := hd i hi w (hs hw)
      unfold t
      omega
    have h3 := ih hk hn
    have h4 := front s q i u h1 hu
    rw [show insert i K = J from insert_erase hi] at h4
    have h5 := WindowDeletionTrichotomyWindowGrowth.add hq hr (d-t) j t
    rw [he] at h5
    unfold t at h3 h5
    omega

end WindowDeletionTrichotomyWindowSpread
