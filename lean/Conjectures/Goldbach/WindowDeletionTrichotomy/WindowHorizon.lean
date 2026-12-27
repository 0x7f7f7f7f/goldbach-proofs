import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowSpread
import Conjectures.Goldbach.WindowDeletionTrichotomy.IntervalHall

/-!
固定行数、统一删项量。把所有区间子族和所有可能删法化为每个行数上的三个不等式。
最小许可间距的等步长排列同时达到最坏情形。
-/

open Finset WindowDeletionTrichotomyWindowSpread WindowDeletionTrichotomyWindowGrowth WindowDeletionTrichotomyIntervalHall
noncomputable section
namespace WindowDeletionTrichotomyWindowHorizon

def tests (q s m r n k loss : ℕ) :=
  ∀ d < n, ∃ j ≤ d, (d+1)*k + (j+1)*loss ≤ q + gain q s m r d j

def safe (a : ℕ → ℕ) (q n k loss : ℕ) :=
  robust (row (n := n) a q) (fun _ => k) (fun _ => loss)

variable {a : ℕ → ℕ} {q s m r n k loss : ℕ}

theorem bounded (n q : ℕ) (a : ℕ → ℕ) :
    WindowDeletionTrichotomyIntervalReserve.windows (row (n := n) a q) univ
      (univ.sup (fun i : Fin n => a i.val + q)) := by
  intro i hi
  exact ⟨a i.val,a i.val+q,Nat.le_add_right ..,
    Finset.le_sup (f := fun i : Fin n => a i.val+q) hi,rfl⟩

theorem sufficient (hq : q = m*s+r) (hr : r ≤ s)
    (h : tests q s m r n k loss) (ha : ∀ i, a i+s ≤ a (i+1)) : safe a q n k loss := by
  apply enough (bounded n q a)
  intro J
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact ⟨∅,empty_subset _,by simp⟩
  obtain ⟨d,he⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hJ).ne'
  have hd := card_le_univ J
  rw [Fintype.card_fin] at hd
  obtain ⟨j,hj,hb⟩ := h d (by omega)
  obtain ⟨T,ht,hc,hu⟩ := lower hq hr ha he.ge hj
  refine ⟨T,ht,?_⟩
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,hc,he]
  exact hb.trans hu

theorem necessary (hk : 0 < k) (hq : q = m*s+r) (hr : r ≤ s)
    (h : safe (regular s) q n k loss) : tests q s m r n k loss := by
  intro d hd
  let J := univ.filter fun i : Fin n => i.val ≤ d
  have he : J.card = d+1 := by
    have hm : J.image Fin.val = range (d+1) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hi).2)
      · intro hx
        have hx' := Nat.lt_succ_iff.mp (mem_range.mp hx)
        exact mem_image.mpr ⟨⟨x,hx'.trans_lt hd⟩,mem_filter.mpr ⟨mem_univ _,hx'⟩,rfl⟩
    rw [← card_image_of_injective _ Fin.val_injective,hm,card_range]
  obtain ⟨T,ht,hu⟩ := required (bounded n q (regular s)) h J
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,he] at hu
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp at hu
    have hp := Nat.mul_pos (Nat.succ_pos d) hk
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hT).ne'
  have hc := card_le_card ht
  have hs (u : Fin n) (_ : u ∈ T) (v : Fin n) (hv : v ∈ T) : v.val ≤ u.val + d :=
    le_trans (mem_filter.mp (ht hv)).2 (Nat.le_add_left ..)
  rw [hj] at hu
  exact ⟨j,by omega,hu.trans (upper hq hr hj hs)⟩

theorem criterion (hk : 0 < k) (hq : q = m*s+r) (hr : r ≤ s) :
    (∀ a : ℕ → ℕ, (∀ i, a i+s ≤ a (i+1)) → safe a q n k loss) ↔
      tests q s m r n k loss := by
  refine ⟨fun h => necessary hk hq hr (h (regular s) ?_),fun h _ => sufficient hq hr h⟩
  intro i
  simp [regular,Nat.succ_mul]

end WindowDeletionTrichotomyWindowHorizon
