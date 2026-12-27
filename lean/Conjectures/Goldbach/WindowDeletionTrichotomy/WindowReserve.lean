import Conjectures.Goldbach.WindowDeletionTrichotomy.ReserveCut

/-!
等长整数窗口，起点每次至少前进 s，每行取 k 个位置。
用实际重叠长度截断旧行的消耗，最坏旧选择也不会耗尽本行。
-/

open Finset
noncomputable section
namespace WindowDeletionTrichotomyWindowReserve

def charge (q s k j : ℕ) := min k (q - j*s)

def need (q s k n : ℕ) := ∑ j ∈ range n, charge q s k j

def packing (A F : ℕ → Finset ℕ) (k n : ℕ) :=
  (∀ i < n, F i ⊆ A i ∧ (F i).card = k) ∧
  (∀ j < n, ∀ i < j, Disjoint (F i) (F j))

variable {q s k m r n : ℕ} {a : ℕ → ℕ} {A F : ℕ → Finset ℕ}

theorem gap (ha : ∀ i, a i + s ≤ a (i+1)) {i j : ℕ} (h : i ≤ j) :
    a i + (j-i)*s ≤ a j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show j+1-i = j-i+1 by omega,add_mul,one_mul]
    have := ha j
    omega

theorem full (h : k ≤ s) (j : ℕ) (hj : j < m) :
    charge (m*s+r) s k j = k := by
  have hb := Nat.mul_le_mul_right s hj
  rw [Nat.succ_mul] at hb
  exact min_eq_left (by omega)

theorem outside (h : r ≤ s) (j : ℕ) (hj : m < j) :
    charge (m*s+r) s k j = 0 := by
  have hb := Nat.mul_le_mul_right s hj
  rw [Nat.succ_mul] at hb
  simp [charge,show m*s+r-j*s = 0 by omega]

theorem formula (h : k ≤ s) :
    need (m*s+r) s k (m+1) = m*k + min k r := by
  rw [need,sum_range_succ]
  have he : (∑ j ∈ range m, charge (m*s+r) s k j) = ∑ _j ∈ range m, k :=
    sum_congr rfl fun j hj => full h j (mem_range.mp hj)
  rw [he,sum_const,card_range,smul_eq_mul]
  simp [charge]

theorem closed (h : k ≤ s) (hr : r ≤ s) (n : ℕ) :
    need (m*s+r) s k n ≤ m*k + min k r := by
  by_cases hn : n ≤ m+1
  · rw [← formula h]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => Nat.zero_le _)
  · have he : need (m*s+r) s k n = need (m*s+r) s k (m+1) := by
      apply Eq.symm
      apply sum_subset (range_mono (le_of_not_ge hn))
      intro j _ hj
      exact outside hr j (by simp at hj; omega)
    rw [he,formula h]

theorem cut (ha : ∀ i, a i + s ≤ a (i+1))
    (hs : ∀ i, A i ⊆ Ico (a i) (a i+q)) (hp : packing A F k n) {i : ℕ} (hi : i < n) :
    (F i ∩ A n).card ≤ charge q s k (n-i) := by
  apply le_min
  · exact (card_le_card inter_subset_left).trans (hp.1 i hi).2.le
  have hx : F i ∩ A n ⊆ Ico (a n) (a i+q) := by
    intro x h
    obtain ⟨hx,hy⟩ := mem_inter.mp h
    exact mem_Ico.mpr ⟨(mem_Ico.mp (hs n hy)).1,(mem_Ico.mp (hs i ((hp.1 i hi).1 hx))).2⟩
  have h1 := card_le_card hx
  rw [Nat.card_Ico] at h1
  have h2 := gap ha hi.le
  omega

theorem stage (ha : ∀ i, a i + s ≤ a (i+1))
    (hs : ∀ i, A i ⊆ Ico (a i) (a i+q)) (hp : packing A F k n) (hq : k ≤ q) :
    k + ((A n) ∩ (range n).biUnion F).card ≤ need q s k (n+1) := by
  have hu : A n ∩ (range n).biUnion F ⊆ (range n).biUnion (fun i => F i ∩ A n) := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    obtain ⟨i,hi,h3⟩ := mem_biUnion.mp h2
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨h3,h1⟩⟩
  have hd : ((A n) ∩ (range n).biUnion F).card ≤
      ∑ i ∈ range n, charge q s k (n-1-i+1) := by
    refine (card_le_card hu).trans (card_biUnion_le.trans ?_)
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [show n-1-i+1 = n-i by omega]
    exact cut ha hs hp hi'
  have he := sum_range_reflect (fun j => charge q s k (j+1)) n
  rw [he] at hd
  rw [need,sum_range_succ',show charge q s k 0 = k by simp [charge,hq],add_comm]
  exact Nat.add_le_add_right hd _

theorem plenty (ha : ∀ i, a i + s ≤ a (i+1))
    (hs : ∀ i, A i ⊆ Ico (a i) (a i+q)) (hp : packing A F k n) (hq : k ≤ q)
    (ht : need q s k (n+1) ≤ (A n).card) :
    k ≤ (A n \ (range n).biUnion F).card := by
  have h := (stage ha hs hp hq).trans ht
  have := card_sdiff_add_card_inter (A n) ((range n).biUnion F)
  omega

theorem uniform (ha : ∀ i, a i + s ≤ a (i+1))
    (hs : ∀ i, A i ⊆ Ico (a i) (a i+(m*s+r))) (hp : packing A F k n)
    (h : k ≤ s) (hr : r ≤ s) (hq : k ≤ m*s+r)
    (ht : m*k + min k r ≤ (A n).card) :
    k ≤ (A n \ (range n).biUnion F).card :=
  plenty ha hs hp hq ((closed h hr _).trans ht)

theorem select (ha : ∀ i, a i + s ≤ a (i+1))
    (hs : ∀ i, A i ⊆ Ico (a i) (a i+q)) (hq : k ≤ q)
    (ht : ∀ i < n, need q s k (i+1) ≤ (A i).card) :
    ∃ F, packing A F k n := by
  induction n with
  | zero => exact ⟨fun _ => ∅,by simp [packing]⟩
  | succ n ih =>
    obtain ⟨F,hf⟩ := ih fun i hi => ht i (by omega)
    obtain ⟨X,hx,hk⟩ := WindowDeletionTrichotomyReserveCut.small (plenty ha hs hf hq (ht n (by omega)))
    let G (i : ℕ) := if i = n then X else F i
    have old (i : ℕ) (hi : i < n) : G i = F i := ite_eq_right hi.ne
    have last : G n = X := ite_eq_left rfl
    refine ⟨G,?_,?_⟩
    · intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | ht'
      · rw [last]
        exact ⟨hx.trans sdiff_subset,hk⟩
      · rw [old i ht']
        exact hf.1 i ht'
    · intro j hj i hi
      have hn : i < n := by omega
      rw [old i hn]
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | ht'
      · rw [last,disjoint_left]
        intro x hxi hxx
        exact (mem_sdiff.mp (hx hxx)).2 (mem_biUnion.mpr ⟨i,mem_range.mpr hn,hxi⟩)
      · rw [old j ht']
        exact hf.2 j ht' i hi

end WindowDeletionTrichotomyWindowReserve
