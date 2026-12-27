import Conjectures.SampleCompression.QuadraticBound.GuidedRecord
import Conjectures.SampleCompression.QuadraticBound.RateLetter

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.WindowClock
open Finset Finish GuidedBuild
open scoped Classical

structure Clock (m : ℕ) where
  width : ℕ
  positive : 0 < width

namespace Clock
variable {m : ℕ} (b : Clock m)

def count := (m-1)/b.width+1
abbrev I := Fin b.count
def left (i : b.I) := i.val * b.width
def right (i : b.I) := min m ((i.val+1)*b.width)
def cuts := univ.image b.right
def time (t : ℕ) : b.I :=
  ⟨min ((t-1)/b.width) ((m-1)/b.width),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem recorded (i : b.I) : b.right i ∈ b.cuts := mem_image_of_mem _ (mem_univ i)

theorem within (t : ℕ) (h : t ∈ b.cuts) : t ≤ m := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact min_le_left _ _

theorem time_val (t : ℕ) (h : t ≤ m) : (b.time t).val = (t-1)/b.width :=
  min_eq_left (Nat.div_le_div_right (Nat.sub_le_sub_right h _))

theorem time_le (t : ℕ) (h : t ≤ m) (i : b.I) : b.time t ≤ i ↔ t ≤ b.right i := by
  rw [Fin.le_def,b.time_val t h,right,le_min_iff,and_iff_right h,
    ← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul b.positive]
  have : 0 < (i.val+1)*b.width := Nat.mul_pos (Nat.succ_pos i.val) b.positive
  change (t-1 < (i.val+1)*b.width) ↔ _
  omega

theorem le_right_time (t : ℕ) (h : t ≤ m) : t ≤ b.right (b.time t) :=
  (b.time_le t h _).mp le_rfl

theorem left_lt (t : ℕ) (h : t ≤ m) (i : b.I) (h' : i ≤ b.time t) :
    b.left i < t ∨ b.left i = 0 := by
  rw [Fin.le_def,b.time_val t h,Nat.le_div_iff_mul_le b.positive] at h'
  unfold left
  omega

theorem length (i : b.I) : b.right i - b.left i ≤ b.width := by
  unfold left right
  rw [Nat.succ_mul]
  omega

theorem cards : b.cuts.card ≤ b.count := card_image_le.trans (by simp [I])

variable [NeZero m]

theorem left_bound (i : b.I) : b.left i < m := by
  have h : i.val ≤ (m-1)/b.width := Nat.le_of_lt_succ i.isLt
  rw [Nat.le_div_iff_mul_le b.positive] at h
  have := NeZero.ne m
  unfold left
  omega

theorem increasing (i : b.I) : b.left i < b.right i := by
  rw [right,Nat.succ_mul]
  exact lt_min (b.left_bound i) (Nat.lt_add_of_pos_right b.positive)

theorem left_le_right (i : b.I) : b.left i ≤ b.right i := (b.increasing i).le

theorem time_right (i : b.I) : b.time (b.right i) = i := by
  apply le_antisymm
  · exact (b.time_le _ (b.within _ (b.recorded i)) i).mpr le_rfl
  · rw [Fin.le_def,b.time_val _ (b.within _ (b.recorded i)),
      Nat.le_div_iff_mul_le b.positive]
    have e := b.increasing i
    unfold left at e
    omega

theorem left_mem (i : b.I) : b.left i = 0 ∨ b.left i ∈ b.cuts := by
  by_cases h : i.val = 0
  · exact Or.inl (by simp [left,h])
  let j : b.I := ⟨i.val-1,by have := i.isLt; omega⟩
  have e : b.right j = b.left i := by
    have he : j.val + 1 = i.val := Nat.sub_add_cancel (by omega)
    rw [right,he]
    exact min_eq_right (b.left_bound i).le
  exact Or.inr (e ▸ b.recorded j)

def embed : b.I ↪ ↥b.cuts where
  toFun i := ⟨b.right i,b.recorded i⟩
  inj' i j eq := by
    have e : b.right i = b.right j := congrArg Subtype.val eq
    exact (b.time_right i).symm.trans ((congrArg b.time e).trans (b.time_right j))

theorem fit {t u : ℝ} (size : m ≤ ticks u (1/t^880))
    (width : b.width = ticks u (1/t^1013)) : b.count ≤ windows t u := by
  have hp : 0 < (b.width:ℝ) := Nat.cast_pos.mpr b.positive
  have hi : (m:ℝ) / b.width ≤ (windows t u:ℝ) := by
    unfold windows
    rw [← width]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr size) hp.le).trans (Nat.le_ceil _)
  rw [div_le_iff₀ hp] at hi
  have he : m ≤ windows t u * b.width := by exact_mod_cast hi
  rw [count,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul b.positive]
  have := NeZero.ne m
  omega

omit [NeZero m] in
theorem window (t : ℕ) (h : t ≤ m) :
    min m (boundary b.width b.width t) = b.right (b.time t) := by
  rw [right,b.time_val t h]
  by_cases ht : t = 0
  · simp [ht,boundary]
  obtain ⟨q,e,hq⟩ := window_end b.positive (le_refl b.width) t
  have hi := hq.resolve_left ht
  have lo := (boundary_bounds (le_refl b.width) t).1
  have eq : (t-1)/b.width = q := by
    apply le_antisymm
    · rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul b.positive,Nat.succ_mul]
      omega
    · rw [Nat.le_div_iff_mul_le b.positive]
      omega
  rw [e,eq,Nat.succ_mul,add_comm b.width]

def mark (first : ℕ) (bad : Bool) : Option b.I :=
  if bad = false ∧ first ≤ m then some (b.time first) else none

omit [NeZero m] in
theorem marked (first : ℕ) (bad : Bool) (i : b.I)
    (h : b.mark first bad = some i) :
    min m (boundary b.width b.width first) = b.right i ∧ first ≤ m ∧ bad = false := by
  rw [mark] at h
  split at h
  · rename_i he
    exact ⟨(b.window first he.2).trans (congrArg b.right (Option.some.inj h)),he.2,he.1⟩
  · contradiction

theorem signal (first : ℕ) (bad : Bool) (i : b.I)
    (h : b.mark first bad = some i) :
    b.time (min m (boundary b.width b.width first)) = i ∧ first ≤ m := by
  obtain ⟨he,ht,_⟩ := b.marked first bad i h
  exact ⟨by rw [he,b.time_right],ht⟩

def layout {d N k : ℕ} {σ : ℝ} (hd : 2 ≤ d) (hn : 0 < N) (small : N ≤ d^2)
    (size : b.count ≤ k) (cap : m ≤ 2*N*d^40) (x : RateMachine.Rates d N σ)
    (clock first : UniformDriving.Word N m → ℕ) (bad : UniformDriving.Word N m → Bool)
    (stop : ∀ w, clock w = min m (boundary b.width b.width (first w))) :
    RateLetter.Layout d N m k σ b.cuts b.I where
  hd := hd
  hn := hn
  small := small
  size := b.cards.trans size
  cap := cap
  x := x
  right := b.embed
  within := b.within
  time := clock
  bound w := (stop w).trans_le (min_le_left _ _)
  mark w := b.mark (first w) (bad w)
  hits w j h := (stop w).trans (b.marked _ _ j h).1
  flag w := if bad w then 1 else 0

end Clock

theorem positive {C d L t R M N : ℝ} (h : Scale C d L t R M N) :
    0 < ticks (tick d N) (1/t^1013) := by
  by_contra! hf
  have eq := Nat.eq_zero_of_le_zero hf
  have he := h.floor_lower (le_refl 1013)
  rw [eq] at he
  norm_num at he

def actual {C d L t R M N : ℝ} (h : Scale C d L t R M N) (m : ℕ) : Clock m :=
  ⟨ticks (tick d N) (1/t^1013),positive h⟩

theorem actual_fit {C d L t R M N : ℝ} (h : Scale C d L t R M N) {m : ℕ} [NeZero m]
    (hm : m ≤ ticks (tick d N) (1/t^880)) :
    (actual h m).count ≤ windows t (tick d N) :=
  (actual h m).fit hm rfl

end SampleCompression.WindowClock
end
