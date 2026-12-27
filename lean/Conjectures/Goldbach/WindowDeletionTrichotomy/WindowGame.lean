import Conjectures.Goldbach.WindowDeletionTrichotomy.ReserveCover
import Conjectures.Goldbach.WindowDeletionTrichotomy.WindowTrace

/-!
等长窗口按起点顺序出现。无限射线上的试走恰好判定有限窗口中的逐行删项博弈。
-/

open Finset WindowDeletionTrichotomyWindowTrace WindowDeletionTrichotomyReserveCover
noncomputable section
namespace WindowDeletionTrichotomyWindowGame

def request (a : ℕ → ℕ) (q k d i : ℕ) : Row ℕ :=
  ⟨Ico (a i) (a i+q),k,d⟩

def rows (a : ℕ → ℕ) (q k d : ℕ) : ℕ → ℕ → List (Row ℕ)
  | _, 0 => []
  | i, n+1 => request a q k d i :: rows a q k d (i+1) n

def left (a : ℕ → ℕ) (k d i : ℕ) := Ico (a i) (start a k d i) \ used a k d i

variable {a : ℕ → ℕ} {i n q k d N : ℕ}

theorem future (ha : Monotone a) {x y : ℕ} (h : x ≤ y) (hu : y < a i+q)
    {j : ℕ} (hj : i ≤ j) : covers (rows a q k d j n) x y := by
  intro r hr
  induction n generalizing j with
  | zero => simp [rows] at hr
  | succ n ih =>
    rw [rows,List.mem_cons] at hr
    rcases hr with rfl|hr
    · intro hx
      exact mem_Ico.mpr ⟨(mem_Ico.mp hx).1.trans h,hu.trans_le (Nat.add_le_add_right (ha hj) _)⟩
    · exact ih (Nat.le_succ_of_le hj) hr

theorem size_left (ha : Monotone a) (k d i : ℕ) : (left a k d i).card = d := by
  have he : Ico (a i) (start a k d i) ∩ used a k d i =
      ((used a k d i).filter fun x => a i ≤ x) := by
    ext x
    simp only [mem_inter,mem_filter,mem_Ico]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,limit ha k d i _ h.1⟩,h.1⟩⟩
  have hs := card_sdiff_add_card_inter (Ico (a i) (start a k d i)) (used a k d i)
  rw [he,Nat.card_Ico] at hs
  unfold left start load height at *
  omega

theorem small (ha : Monotone a) (hk : 0 < k)
    (h : win (request a q k d i :: rows a q k d (i+1) n) (range N \ used a k d i)) :
    start a k d i + k ≤ a i+q := by
  have hs : (range N \ used a k d i) ∩ (request a q k d i).menu ⊆
      left a k d i ∪ Ico (start a k d i) (a i+q) := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_inter.mp hx
    have hl := mem_Ico.mp hh
    rcases lt_or_ge x (start a k d i) with h1|h1
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hl.1,h1⟩,(mem_sdiff.mp hx).2⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨h1,hl.2⟩)
  have hb := (shortage (r := request a q k d i) hk h).trans
    ((card_le_card hs).trans (card_union_le _ _))
  rw [size_left ha,Nat.card_Ico] at hb
  change k+d ≤ _ at hb
  omega

theorem one (ha : Monotone a) (hk : 0 < k) (hb : a i+q ≤ N) :
    win (request a q k d i :: rows a q k d (i+1) n) (range N \ used a k d i) ↔
    start a k d i+k ≤ a i+q ∧ win (rows a q k d (i+1) n) (range N \ used a k d (i+1)) := by
  by_cases hv : start a k d i+k ≤ a i+q
  · have ls : a i ≤ start a k d i := by unfold start; omega
    have hs : Split (request a q k d i) (range N \ used a k d i)
        (left a k d i) (block a k d i) := by
      refine ⟨?_,?_,size_left ha k d i,?_⟩
      · intro x hx
        rcases mem_union.mp hx with hx|hx
        · obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
          obtain ⟨hl,hr⟩ := mem_Ico.mp hx
          exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn⟩,
            mem_Ico.mpr ⟨hl,by omega⟩⟩
        · obtain ⟨hl,hr⟩ := mem_Ico.mp hx
          exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),
            fun hu => (limit ha k d i _ hu).not_ge hl⟩,mem_Ico.mpr ⟨by omega,by omega⟩⟩
      · rw [disjoint_left]
        exact fun _ hx hy => (mem_Ico.mp (mem_sdiff.mp hx).1).2.not_ge (mem_Ico.mp hy).1
      · simp [block,request]
    rw [and_iff_right hv,advance,← sdiff_sdiff_left]
    apply test hs
    · intro x hx y hy
      exact future ha ((mem_Ico.mp (mem_sdiff.mp hx).1).2.le.trans (mem_Ico.mp hy).1)
        ((mem_Ico.mp hy).2.trans_le hv) (Nat.le_succ _)
    · intro y hy z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      obtain ⟨hu,hz⟩ := mem_inter.mp hz
      obtain ⟨hl,hr⟩ := mem_Ico.mp hz
      have he : start a k d i+k ≤ z := by
        by_contra! h
        apply hn
        rcases lt_or_ge z (start a k d i) with h1|h1
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hl,h1⟩,(mem_sdiff.mp hu).2⟩)
        · exact mem_union_right _ (mem_Ico.mpr ⟨h1,h⟩)
      exact future ha ((mem_Ico.mp hy).2.le.trans he) hr (Nat.le_succ _)
  · exact iff_of_false (fun h => hv (small ha hk h)) (fun h => hv h.1)

theorem steps (ha : Monotone a) (hk : 0 < k) (hb : a (i+n)+q ≤ N) :
    win (rows a q k d i n) (range N \ used a k d i) ↔
      ∀ j, i ≤ j → j < i+n → d+load a k d j+k ≤ q := by
  induction n generalizing i with
  | zero => simp [rows,win]; intros; omega
  | succ n ih =>
    have h1 := (Nat.add_le_add_right (ha (Nat.le_add_right i (n+1))) q).trans hb
    have h2 : i+1+n = i+(n+1) := by omega
    rw [rows,one ha hk h1,ih (i := i+1) (by rwa [h2]),h2,start]
    constructor
    · rintro ⟨h1,h2⟩ j hj hj'
      rcases hj.eq_or_lt with rfl|hj
      · omega
      · exact h2 j hj hj'
    · intro h
      have hh := h i le_rfl (by omega)
      exact ⟨by omega,fun j hj hj' => h _ (by omega) hj'⟩

theorem game (ha : Monotone a) (hk : 0 < k) (q d n : ℕ) :
    win (rows a q k d 0 n) (range (a n+q)) ↔ ∀ i < n, d + load a k d i + k ≤ q := by
  simpa [used] using (steps (i := 0) (n := n) (q := q) (d := d) (N := a n+q) ha hk
    (by simp))

end WindowDeletionTrichotomyWindowGame
