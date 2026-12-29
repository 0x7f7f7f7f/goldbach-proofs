import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

section
open Finset

namespace FiberDifference

noncomputable section

variable {ι H : Type*} [AddCommGroup H]

def Between (x z y : ι → ℤ) : Prop :=
  ∀ i, x i ≤ z i ∧ z i ≤ y i ∨ y i ≤ z i ∧ z i ≤ x i

structure Section (A : (ι → ℤ) →+ H) (S : Finset (ι → ℤ)) : Prop where
  eq : ∀ x ∈ S, ∀ y ∈ S, A x = A y
  fill : ∀ x ∈ S, ∀ y ∈ S, ∀ z, A z = A x → Between x z y → z ∈ S

def Primitive (A : (ι → ℤ) →+ H) (g : ι → ℤ) : Prop :=
  g ≠ 0 ∧ A g = 0 ∧ ∀ h, A h = 0 → Between 0 h g → h = 0 ∨ h = g

def Opposed (A : (ι → ℤ) →+ H) (S : Finset (ι → ℤ))
    (F G : (ι → ℤ) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S,
    Primitive A (x - y) → x - y = u - v → (F x - F y) * (G u - G v) ≤ 0

def Reflected (S : Finset (ι → ℤ)) (s : ι → ℤ) : Prop :=
  ∀ x ∈ S, s - x ∈ S

def OddOn (S : Finset (ι → ℤ)) (s : ι → ℤ) (F : (ι → ℤ) → ℝ) : Prop :=
  ∀ x ∈ S, F (s - x) = -F x

variable {A : (ι → ℤ) →+ H} {S T : Finset (ι → ℤ)}
variable {F G : (ι → ℤ) → ℝ} {s : ι → ℤ}

theorem Opposed.subset (h : Opposed A S F G) (ht : T ⊆ S) : Opposed A T F G :=
  fun x hx y hy u hu v hv => h x (ht hx) y (ht hy) u (ht hu) v (ht hv)

theorem Between.shift {x y z : ι → ℤ} (h : Between x z y) (d : ι → ℤ) :
    Between (x - d) (z - d) (y - d) := by
  intro i
  simp only [Pi.sub_apply]
  specialize h i
  omega

theorem Between.reflect {x y z : ι → ℤ} (h : Between x z y) (a : ι → ℤ) :
    Between (a - x) (a - z) (a - y) := by
  intro i
  simp only [Pi.sub_apply]
  specialize h i
  omega

theorem pair_primitive [DecidableEq (ι → ℤ)] {x y : ι → ℤ}
    (sec : Section A {x, y}) (hxy : x ≠ y) : Primitive A (x - y) := by
  have hx : x ∈ ({x,y} : Finset (ι → ℤ)) := by simp
  have hy : y ∈ ({x,y} : Finset (ι → ℤ)) := by simp
  refine ⟨sub_ne_zero.mpr hxy, by rw [map_sub, sec.eq x hx y hy, sub_self], ?_⟩
  intro h he hb
  have hm := sec.fill y hy x hx (h + y) (by rw [map_add, he, zero_add]) (by
    intro i
    specialize hb i
    simp only [Pi.zero_apply, Pi.sub_apply] at hb
    simp only [Pi.add_apply]
    omega)
  simp only [mem_insert, mem_singleton] at hm
  exact hm.symm.imp (fun he' => add_right_cancel (he'.trans (zero_add y).symm))
    (fun he' => (eq_sub_iff_add_eq).mpr he')

theorem Reflected.sum (r : Reflected S s) (F : (ι → ℤ) → ℝ) :
    ∑ x ∈ S, F (s - x) = ∑ x ∈ S, F x := by
  exact sum_nbij' (s - ·) (s - ·) r r (fun _ _ => sub_sub_cancel _ _)
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => rfl)

theorem OddOn.sum_eq_zero (r : Reflected S s) (h : OddOn S s F) :
    ∑ x ∈ S, F x = 0 := by
  have he := (r.sum F).symm.trans (sum_congr rfl h)
  rw [sum_neg_distrib] at he
  linarith

variable [DecidableEq (ι → ℤ)]

def overlap (S : Finset (ι → ℤ)) (d : ι → ℤ) : Finset (ι → ℤ) :=
  S.filter fun x => x - d ∈ S

@[simp] theorem mem_overlap {x d : ι → ℤ} :
    x ∈ overlap S d ↔ x ∈ S ∧ x - d ∈ S := mem_filter

@[simp] theorem overlap_zero (S : Finset (ι → ℤ)) : overlap S 0 = S := by
  ext
  simp

theorem overlap_lt (hS : S.Nonempty) {d : ι → ℤ} (hd : d ≠ 0) : overlap S d ⊂ S := by
  apply filter_ssubset.mpr
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! hn
    exact hd (funext hn)
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨x, hx, mx⟩ := exists_max_image S (fun z => z i) hS
    refine ⟨x, hx, fun hm => ?_⟩
    have le : x i - d i ≤ x i := mx _ hm
    omega
  · obtain ⟨x, hx, mn⟩ := exists_min_image S (fun z => z i) hS
    refine ⟨x, hx, fun hm => ?_⟩
    have le : x i ≤ x i - d i := mn _ hm
    omega

theorem Section.overlap (hs : Section A S) (d : ι → ℤ) :
    Section A (overlap S d) := by
  constructor
  · exact fun x hx y hy => hs.eq x (mem_overlap.mp hx).1 y (mem_overlap.mp hy).1
  · intro x hx y hy z hz hb
    obtain ⟨hx₁, hx₂⟩ := mem_overlap.mp hx
    obtain ⟨hy₁, hy₂⟩ := mem_overlap.mp hy
    exact mem_overlap.mpr ⟨hs.fill x hx₁ y hy₁ z hz hb,
      hs.fill _ hx₂ _ hy₂ _ (by rw [map_sub, map_sub, hz]) (hb.shift d)⟩

theorem Reflected.overlap (r : Reflected S s) (d : ι → ℤ) :
    Reflected (overlap S d) (s + d) := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_overlap.mp hx
  apply mem_overlap.mpr
  rw [show s + d - x - d = s - x by abel, show s + d - x = s - (x - d) by abel]
  exact ⟨r _ hx₂, r _ hx₁⟩

def liftPair (d : ι → ℤ) (F : (ι → ℤ) → ℝ) (x : ι → ℤ) : ℝ :=
  F x + F (x - d)

theorem OddOn.liftPair (h : OddOn S s F) (d : ι → ℤ) :
    OddOn (overlap S d) (s + d) (liftPair d F) := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_overlap.mp hx
  unfold FiberDifference.liftPair
  rw [show s + d - x - d = s - x by abel, show s + d - x = s - (x - d) by abel,
     h _ hx₁, h _ hx₂]
  ring

theorem Opposed.liftPair (h : Opposed A S F G) (d : ι → ℤ) :
    Opposed A (overlap S d) (liftPair d F) (liftPair d G) := by
  intro x hx y hy u hu v hv hp he
  obtain ⟨hx₁, hx₂⟩ := mem_overlap.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_overlap.mp hy
  obtain ⟨hu₁, hu₂⟩ := mem_overlap.mp hu
  obtain ⟨hv₁, hv₂⟩ := mem_overlap.mp hv
  have eq₁ : x - d - (y - d) = x - y := sub_sub_sub_cancel_right _ _ _
  have eq₂ : u - d - (v - d) = u - v := sub_sub_sub_cancel_right _ _ _
  have hp' : Primitive A (x - d - (y - d)) := eq₁.symm ▸ hp
  have h₁ := h x hx₁ y hy₁ u hu₁ v hv₁ hp he
  have h₂ := h x hx₁ y hy₁ _ hu₂ _ hv₂ hp (he.trans eq₂.symm)
  have h₃ := h _ hx₂ _ hy₂ u hu₁ v hv₁ hp' (eq₁.trans he)
  have h₄ := h _ hx₂ _ hy₂ _ hu₂ _ hv₂ hp' (eq₁.trans (he.trans eq₂.symm))
  unfold FiberDifference.liftPair
  linarith only [h₁,h₂,h₃,h₄]

def differences (S : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  (S ×ˢ S).image fun p => p.1 - p.2

theorem zero_mem_differences (h : S.Nonempty) : 0 ∈ differences S := by
  obtain ⟨x,hx⟩ := h
  exact mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,sub_self _⟩

theorem sum_by_difference (S : Finset (ι → ℤ)) (f : (ι → ℤ) → (ι → ℤ) → ℝ) :
    (∑ d ∈ differences S, ∑ x ∈ overlap S d, f x (x - d))
      = ∑ x ∈ S, ∑ y ∈ S, f x y := by
  simp only [overlap, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter]
  symm
  refine sum_nbij' (x - ·) (x - ·) ?_ (fun _ hd => (mem_filter.mp hd).2)
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩, by simpa using hy⟩
  · intro y _
    rw [sub_sub_cancel]

omit [DecidableEq (ι → ℤ)] in
theorem pair_product (S : Finset (ι → ℤ)) (F G : (ι → ℤ) → ℝ)
    (hf : ∑ x ∈ S, F x = 0) (hg : ∑ x ∈ S, G x = 0) :
    (∑ x ∈ S, ∑ y ∈ S, (F x + F y) * (G x + G y)) =
      2 * (S.card : ℝ) * ∑ x ∈ S, F x * G x := by
  calc
    _ = ∑ x ∈ S, ((S.card : ℝ) * (F x * G x) + ∑ y ∈ S, F y * G y) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [add_mul, mul_add, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const,
        nsmul_eq_mul, hf, hg]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring

theorem off_diagonal (r : Reflected S s) (hf : OddOn S s F) (hg : OddOn S s G)
    (hne : S.Nonempty) :
    (∑ d ∈ (differences S).erase 0, ∑ x ∈ overlap S d, liftPair d F x * liftPair d G x) =
      (2 * (S.card : ℝ) - 4) * ∑ x ∈ S, F x * G x := by
  rw [sum_erase_eq_sub (zero_mem_differences hne)]
  have diag : (∑ x ∈ overlap S 0, liftPair 0 F x * liftPair 0 G x) =
      4 * ∑ x ∈ S, F x * G x := by
    rw [overlap_zero, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [liftPair, sub_zero]
    ring
  rw [diag, sub_mul]
  refine congrArg (· - _) ?_
  exact (sum_by_difference S (fun x y => (F x + F y) * (G x + G y))).trans
    (pair_product S F G (hf.sum_eq_zero r) (hg.sum_eq_zero r))

theorem reflected_nonpos (sec : Section A S) (r : Reflected S s)
    (hf : OddOn S s F) (hg : OddOn S s G) (ho : Opposed A S F G) :
    ∑ x ∈ S, F x * G x ≤ 0 := by
  induction S using Finset.strongInductionOn generalizing s F G with
  | _ S ih =>
    have zf := hf.sum_eq_zero r
    have zg := hg.sum_eq_zero r
    by_cases h0 : S.card = 0
    · simp [card_eq_zero.mp h0]
    by_cases h1 : S.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
      rw [sum_singleton] at zf
      simp [zf]
    by_cases h2 : S.card = 2
    · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
      have hx : x ∈ ({x,y} : Finset (ι → ℤ)) := by simp
      have hy : y ∈ ({x,y} : Finset (ι → ℤ)) := by simp
      have hb := ho x hx y hy x hx y hy (pair_primitive sec hxy) rfl
      rw [sum_pair hxy] at zf zg ⊢
      have he₁ : F y = -F x := by linarith
      have he₂ : G y = -G x := by linarith
      rw [he₁,he₂] at hb ⊢
      linarith
    have hn : 2 < S.card := by omega
    have hne : S.Nonempty := card_pos.mp (by omega)
    have hp : (0 : ℝ) < 2 * (S.card : ℝ) - 4 := by
      have : (2 : ℝ) < S.card := by exact_mod_cast hn
      linarith
    apply nonpos_of_mul_nonpos_right _ hp
    rw [← off_diagonal r hf hg hne]
    refine sum_nonpos fun d hd => ?_
    exact ih _ (overlap_lt hne (mem_erase.mp hd).1) (sec.overlap d) (r.overlap d)
      (hf.liftPair d) (hg.liftPair d) (ho.liftPair d)

end

end FiberDifference
end

section
open Finset

namespace FiberDifference

noncomputable section

structure LogConcave (w : ℤ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  interval : ∀ a t c, a ≤ t → t ≤ c → 0 < w a → 0 < w c → 0 < w t
  local_le : ∀ t, w (t - 1) * w (t + 1) ≤ w t * w t

variable {w : ℤ → ℝ}

theorem LogConcave.inward (hw : LogConcave w) (a b : ℤ) (hab : a < b) :
    w a * w b ≤ w (a + 1) * w (b - 1) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, b = a + 1 + (n : ℤ) := ⟨(b-a-1).toNat, by omega⟩
  clear hab
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    let b := a + 1 + (n : ℤ)
    have hb : a < b := by unfold b; omega
    rw [Nat.cast_succ, ← add_assoc, add_sub_cancel_right]
    obtain ha | ha := (hw.nn a).eq_or_lt
    · rw [← ha, zero_mul]
      exact mul_nonneg (hw.nn _) (hw.nn _)
    obtain hc | hc := (hw.nn (b + 1)).eq_or_lt
    · rw [← hc, mul_zero]
      exact mul_nonneg (hw.nn _) (hw.nn _)
    have hm := hw.interval a b (b + 1) (by omega) (by omega) ha hc
    apply le_of_mul_le_mul_right _ hm
    calc
      _ = w a * w b * w (b + 1) := by ring
      _ ≤ w (a + 1) * w (b - 1) * w (b + 1) := mul_le_mul_of_nonneg_right ih hc.le
      _ = w (a + 1) * (w (b - 1) * w (b + 1)) := by ring
      _ ≤ w (a + 1) * (w b * w b) := mul_le_mul_of_nonneg_left (hw.local_le b) (hw.nn _)
      _ = _ := by ring

theorem LogConcave.inner (hw : LogConcave w) (a b k : ℤ)
    (hk : 0 ≤ k) (hb : a + 2 * k ≤ b) :
    w a * w b ≤ w (a + k) * w (b - k) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, by omega⟩
  clear hk
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    refine (ih (by omega)).trans ?_
    rw [← add_assoc, ← sub_sub]
    exact hw.inward _ _ (by omega)

theorem LogConcave.central (hw : LogConcave w) (s a t : ℤ)
    (ha : a ≤ t ∧ t ≤ s - a ∨ s - a ≤ t ∧ t ≤ a) :
    w a * w (s - a) ≤ w t * w (s - t) := by
  let lo := min a (s - a)
  let m := min t (s - t)
  have him : lo ≤ m := by unfold lo m; omega
  have hms : m + m ≤ s := by unfold m; omega
  have h := hw.inner lo (s - lo) (m - lo) (by omega) (by omega)
  rw [show lo + (m - lo) = m by omega, show s - lo - (m - lo) = s - m by omega] at h
  have swap (i : ℤ) : w (min i (s-i)) * w (s - min i (s-i)) = w i * w (s-i) := by
    rcases le_total i (s-i) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, sub_sub_cancel, mul_comm]
  rwa [← swap a, ← swap t]

theorem LogConcave.level (hw : LogConcave w) (s a t b : ℤ) (r : ℝ)
    (ht : a ≤ t ∧ t ≤ b ∨ b ≤ t ∧ t ≤ a)
    (ha : r < w a * w (s - a)) (hb : r < w b * w (s - b)) :
    r < w t * w (s - t) := by
  by_cases hm : a ≤ t ∧ t ≤ s - a ∨ s - a ≤ t ∧ t ≤ a
  · exact ha.trans_le (hw.central s a t hm)
  exact hb.trans_le (hw.central s b t (by omega))

structure Mixable {τ : Type*} (P : (τ → ℝ) → Prop) : Prop where
  zero : P (fun _ => 0)
  add : ∀ {f g}, P f → P g → P (fun t => f t + g t)
  scale : ∀ {f} {c : ℝ}, 0 ≤ c → P f → P (fun t => c * f t)

variable {τ : Type*} {Q : (τ → ℝ) → Prop}

theorem Mixable.sum {α : Type*} (hq : Mixable Q) (S : Finset α) (f : α → τ → ℝ)
    (hi : ∀ x ∈ S, Q (f x)) : Q (fun t => ∑ x ∈ S, f x t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hq.zero
  | @insert a S ha ih =>
    simp_rw [sum_insert ha]
    exact hq.add (hi _ (mem_insert_self _ _)) (ih fun _ hx => hi _ (mem_insert_of_mem hx))

theorem layers {α : Type*} (hq : Mixable Q) (S : Finset α) (f : α → τ → ℝ) (w : α → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hl : ∀ r : ℝ, Q (fun t => ∑ x ∈ S with r < w x, f x t)) :
    Q (fun t => ∑ x ∈ S, w x * f x t) := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | hs
    · simpa [h0] using hq.zero
    obtain ⟨a,ha,hm⟩ := exists_min_image S w hs
    let T := S.filter fun x => w a < w x
    have ht : T ⊂ S := filter_ssubset.mpr ⟨a,ha,lt_irrefl _⟩
    have hsub : Q (fun t => ∑ x ∈ T, (w x - w a) * f x t) := by
      refine ih T ht (fun x => w x - w a)
        (fun _ hx => sub_nonneg.mpr (mem_filter.mp hx).2.le) ?_
      intro r
      have he : T.filter (fun x => r < w x - w a) =
          S.filter (fun x => max (w a) (r + w a) < w x) := by
        ext x
        simp only [T, mem_filter, max_lt_iff, lt_sub_iff_add_lt, and_assoc]
      rw [he]
      exact hl _
    have hall : Q (fun t => ∑ x ∈ S, f x t) := by
      have hh := hl (-1)
      rwa [filter_eq_self.mpr (fun x hx => (by linarith only [hw x hx] : -1 < w x))] at hh
    have he (t : τ) : ∑ x ∈ T, (w x - w a) * f x t = ∑ x ∈ S, (w x - w a) * f x t := by
      refine sum_subset (filter_subset _ _) ?_
      intro x hx hxt
      have : w x = w a := le_antisymm (le_of_not_gt (fun hh => hxt (mem_filter.mpr ⟨hx,hh⟩)))
        (hm x hx)
      rw [this, sub_self, zero_mul]
    have hn := hq.add hsub (hq.scale (hw a ha) hall)
    simp_rw [he] at hn
    simpa only [sub_mul, sum_sub_distrib, ← mul_sum, sub_add_cancel] using hn

variable {ι H : Type*} [AddCommGroup H] {A : (ι → ℤ) →+ H}
variable {S T : Finset (ι → ℤ)} {s : ι → ℤ} {F G : (ι → ℤ) → ℝ}

theorem product_layers (hq : Mixable Q) (S : Finset (ι → ℤ)) (s : ι → ℤ)
    (I : Finset ι) (w : ι → ℤ → ℝ) (hw : ∀ i, LogConcave (w i))
    (f : (ι → ℤ) → τ → ℝ) (P : Finset (ι → ℤ) → Prop) (hs : P S)
    (step : ∀ T, P T → ∀ (i : ι) (r : ℝ),
       P (T.filter fun x => r < w i (x i) * w i (s i - x i)))
    (base : ∀ T, P T → Q (fun t => ∑ x ∈ T, f x t)) :
    Q (fun t => ∑ x ∈ S, (∏ i ∈ I, w i (x i) * w i (s i - x i)) * f x t) := by
  classical
  induction I using Finset.induction_on generalizing S with
  | empty => simpa using base S hs
  | @insert i I hi ih =>
    simp only [prod_insert hi]
    simp_rw [mul_assoc (w i _ * w i _) _ _]
    exact layers hq S (fun x t => (∏ j ∈ I, w j (x j) * w j (s j - x j)) * f x t)
      (fun x => w i (x i) * w i (s i - x i))
      (fun x _ => mul_nonneg ((hw i).nn _) ((hw i).nn _))
      (fun r => ih _ (step S hs i r))

theorem nonpos_mixable : Mixable (fun f : Unit → ℝ => f () ≤ 0) :=
  ⟨le_rfl, fun ha hb => add_nonpos ha hb, fun hc hf => mul_nonpos_of_nonneg_of_nonpos hc hf⟩

theorem Section.level (sec : Section A S) (s : ι → ℤ)
    (i : ι) (hw : LogConcave w) (r : ℝ) :
    Section A (S.filter fun x => r < w (x i) * w (s i - x i)) := by
  constructor
  · exact fun x hx y hy => sec.eq x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  intro x hx y hy z hz hb
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨sec.fill x hx₁ y hy₁ z hz hb, hw.level _ _ _ _ _ (hb i) hx₂ hy₂⟩

theorem Reflected.level (h : Reflected S s) (i : ι) (w : ℤ → ℝ) (r : ℝ) :
    Reflected (S.filter fun x => r < w (x i) * w (s i - x i)) s := by
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨h x hx₁,?_⟩
  rwa [Pi.sub_apply, sub_sub_cancel, mul_comm]

theorem reflected_product_nonpos (sec : Section A S) (r : Reflected S s)
    (hf : OddOn S s F) (hg : OddOn S s G) (ho : Opposed A S F G)
    (I : Finset ι) (w : ι → ℤ → ℝ) (hw : ∀ i, LogConcave (w i)) :
    ∑ x ∈ S, (∏ i ∈ I, w i (x i) * w i (s i - x i)) * (F x * G x) ≤ 0 := by
  classical
  refine product_layers nonpos_mixable S s I w hw (fun x _ => F x * G x)
    (fun T => T ⊆ S ∧ Section A T ∧ Reflected T s)
    ⟨Subset.rfl,sec,r⟩ ?_ ?_
  · rintro T ⟨ht,he,hr⟩ i t
    exact ⟨(filter_subset _ _).trans ht, he.level s i (hw i) t, hr.level i _ _⟩
  · rintro T ⟨ht,he,hr⟩
    exact reflected_nonpos he hr (fun x hx => hf x (ht hx)) (fun x hx => hg x (ht hx))
      (ho.subset ht)

variable [DecidableEq (ι → ℤ)]

def centers (S T : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  (S ×ˢ T).image fun p => p.1 + p.2

def slice (S T : Finset (ι → ℤ)) (s : ι → ℤ) : Finset (ι → ℤ) :=
  S.filter fun x => s - x ∈ T

@[simp] theorem mem_slice {x : ι → ℤ} :
    x ∈ slice S T s ↔ x ∈ S ∧ s - x ∈ T := mem_filter

theorem sum_by_center (S T : Finset (ι → ℤ)) (f : (ι → ℤ) → (ι → ℤ) → ℝ) :
    (∑ s ∈ centers S T, ∑ x ∈ slice S T s, f x (s - x))
      = ∑ x ∈ S, ∑ y ∈ T, f x y := by
  simp only [slice, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter]
  symm
  refine sum_nbij' (x + ·) (· - x) ?_ (fun _ hd => (mem_filter.mp hd).2)
    (fun _ _ => add_sub_cancel_left _ _) (fun _ _ => add_sub_cancel _ _) ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩, by simpa using hy⟩
  · intro y _
    rw [add_sub_cancel_left]

theorem Section.slice (hs : Section A S) (ht : Section A T) (s : ι → ℤ) :
    Section A (slice S T s) := by
  constructor
  · exact fun x hx y hy => hs.eq x (mem_slice.mp hx).1 y (mem_slice.mp hy).1
  intro x hx y hy z hz hb
  obtain ⟨hx₁, hx₂⟩ := mem_slice.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_slice.mp hy
  exact mem_slice.mpr ⟨hs.fill x hx₁ y hy₁ z hz hb,
    ht.fill _ hx₂ _ hy₂ _ (by rw [map_sub, map_sub, hz]) (hb.reflect s)⟩

theorem slice_reflected (S : Finset (ι → ℤ)) (s : ι → ℤ) : Reflected (slice S S s) s := by
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := mem_slice.mp hx
  exact mem_slice.mpr ⟨hx₂,by simpa using hx₁⟩

def anti (s : ι → ℤ) (F : (ι → ℤ) → ℝ) (x : ι → ℤ) : ℝ := F x - F (s-x)

omit [DecidableEq (ι → ℤ)] in
theorem anti_odd (S : Finset (ι → ℤ)) (s : ι → ℤ) (F : (ι → ℤ) → ℝ) :
    OddOn S s (anti s F) := by
  intro x _
  unfold anti
  rw [sub_sub_cancel, neg_sub]

omit [DecidableEq (ι → ℤ)] in
theorem Opposed.anti (h : Opposed A S F G) (r : Reflected S s) :
    Opposed A S (anti s F) (anti s G) := by
  intro x hx y hy u hu v hv hp he
  have e₁ : s - y - (s - x) = x - y := sub_sub_sub_cancel_left _ _ _
  have e₂ : s - v - (s - u) = u - v := sub_sub_sub_cancel_left _ _ _
  have hp' : Primitive A (s - y - (s - x)) := e₁.symm ▸ hp
  have h₁ := h x hx y hy u hu v hv hp he
  have h₂ := h x hx y hy _ (r v hv) _ (r u hu) hp (he.trans e₂.symm)
  have h₃ := h _ (r y hy) _ (r x hx) u hu v hv hp' (e₁.trans he)
  have h₄ := h _ (r y hy) _ (r x hx) _ (r v hv) _ (r u hu) hp' (e₁.trans (he.trans e₂.symm))
  unfold FiberDifference.anti
  linarith only [h₁,h₂,h₃,h₄]

def mass (I : Finset ι) (w : ι → ℤ → ℝ) (x : ι → ℤ) : ℝ := ∏ i ∈ I, w i (x i)

omit [DecidableEq (ι → ℤ)] in
theorem mass_pair (I : Finset ι) (w : ι → ℤ → ℝ) (s x : ι → ℤ) :
    mass I w x * mass I w (s - x) = ∏ i ∈ I, w i (x i) * w i (s i - x i) := by
  simp only [mass, Pi.sub_apply, prod_mul_distrib]

theorem coefficient_nonpos (sec : Section A S) (ho : Opposed A S F G)
    (I : Finset ι) (w : ι → ℤ → ℝ) (hw : ∀ i, LogConcave (w i)) (s : ι → ℤ) :
    ∑ x ∈ slice S S s, mass I w x * mass I w (s - x) *
        ((F x - F (s - x)) * (G x - G (s - x))) ≤ 0 := by
  have r := slice_reflected S s
  have hs : slice S S s ⊆ S := filter_subset _ _
  simp_rw [mass_pair]
  exact reflected_product_nonpos (sec.slice sec s) r (anti_odd _ _ _) (anti_odd _ _ _)
    ((ho.subset hs).anti r) I w hw

omit [DecidableEq (ι → ℤ)] in

theorem covariance_identity {α : Type*} (S : Finset α) (p f g : α → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, p x * p y * ((f x - f y) * (g x - g y))) =
      2 * ((∑ x ∈ S, p x) * (∑ x ∈ S, p x * (f x * g x)) -
        (∑ x ∈ S, p x * f x) * ∑ x ∈ S, p x * g x) := by
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S,
        (p x * (f x * g x) * p y + p x * (p y * (f y * g y))
          - (p x * f x) * (p y * g y) - (p x * g x) * (p y * f y)) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring

theorem weighted_covariance (sec : Section A S) (ho : Opposed A S F G)
    (I : Finset ι) (w : ι → ℤ → ℝ) (hw : ∀ i, LogConcave (w i)) :
    (∑ x ∈ S, mass I w x) * (∑ x ∈ S, mass I w x * (F x * G x)) ≤
      (∑ x ∈ S, mass I w x * F x) * ∑ x ∈ S, mass I w x * G x := by
  have h : ∑ x ∈ S, ∑ y ∈ S,
      mass I w x * mass I w y * ((F x - F y) * (G x - G y)) ≤ 0 := by
    rw [← sum_by_center S S (fun x y =>
      mass I w x * mass I w y * ((F x - F y) * (G x - G y)))]
    exact sum_nonpos fun a _ => coefficient_nonpos sec ho I w hw a
  rw [covariance_identity] at h
  linarith

variable {κ τ : Type*}
variable {U : (ι → ℤ) →+ (κ → ℤ)} {V : (ι → ℤ) →+ (τ → ℤ)}

def DirectionTest (A : (ι → ℤ) →+ H) (S : Finset (ι → ℤ))
    (U : (ι → ℤ) →+ (κ → ℤ)) (V : (ι → ℤ) →+ (τ → ℤ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Primitive A (x-y) → ∀ i j, U (x-y) i * V (x-y) j ≤ 0

private theorem incr_witness {α β : Type*} {W : α → β → ℤ} {f : (β → ℤ) → ℝ}
    {x y : α} (hf : Monotone f) (h : f (W y) < f (W x)) :
    ∃ i, W y i < W x i := by
  by_contra! he
  exact h.not_ge (hf he)

omit [DecidableEq (ι → ℤ)] in
theorem DirectionTest.opposed (ht : DirectionTest A S U V)
    {f : (κ → ℤ) → ℝ} {g : (τ → ℤ) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    Opposed A S (f ∘ U) (g ∘ V) := by
  intro x hx y hy u _ v _ hp he
  simp only [Function.comp_apply]
  have hdir (i : κ) (j : τ) : (U x i - U y i) * (V u j - V v j) ≤ 0 := by
    have hv : V (x - y) j = V u j - V v j := by rw [he, map_sub, Pi.sub_apply]
    have h := ht x hx y hy hp i j
    rwa [hv, map_sub, Pi.sub_apply] at h
  rcases lt_trichotomy (f (U x)) (f (U y)) with hl|heq|hr
  · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le)
    apply sub_nonneg.mpr
    by_contra! h
    obtain ⟨i,hi⟩ := incr_witness hf hl
    obtain ⟨j,hj⟩ := incr_witness hg h
    exact (hdir i j).not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hi) (sub_neg.mpr hj))
  · rw [heq, sub_self, zero_mul]
  · apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.le)
    apply sub_nonpos.mpr
    by_contra! h
    obtain ⟨i,hi⟩ := incr_witness hf hr
    obtain ⟨j,hj⟩ := incr_witness hg h
    exact (hdir i j).not_gt (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj))

theorem primitive_section {x y : ι → ℤ} (hp : Primitive A (x-y)) :
    Section A {x,y} := by
  have he : A x = A y := sub_eq_zero.mp (by rw [← map_sub]; exact hp.2.1)
  have eqn (z : ι → ℤ) (hz : z ∈ ({x,y} : Finset (ι → ℤ))) : A z = A y := by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact he
    · rfl
  refine ⟨fun a ha b hb => (eqn a ha).trans (eqn b hb).symm, ?_⟩
  intro a ha b hb z hz hbt
  have hker : A (z-y) = 0 := by rw [map_sub,hz,eqn a ha,sub_self]
  have hh : Between 0 (z-y) (x-y) := by
    intro i
    specialize hbt i
    simp only [mem_insert, mem_singleton] at ha hb
    simp only [Pi.zero_apply, Pi.sub_apply]
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] at hbt <;> omega
  rcases hp.2.2 (z-y) hker hh with h|h
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (sub_eq_zero.mp h)))
  · exact mem_insert.mpr (Or.inl (sub_left_inj.mp h))

theorem universal_iff :
    DirectionTest A S U V ↔
    ∀ T ⊆ S, Section A T → ∀ (I : Finset ι) (w : ι → ℤ → ℝ), (∀ i, LogConcave (w i)) →
      ∀ (f : (κ → ℤ) → ℝ) (g : (τ → ℤ) → ℝ), Monotone f → Monotone g →
      (∑ x ∈ T, mass I w x) * (∑ x ∈ T, mass I w x * (f (U x) * g (V x))) ≤
        (∑ x ∈ T, mass I w x * f (U x)) * ∑ x ∈ T, mass I w x * g (V x) := by
  constructor
  · intro h T ht sec I w hw f g hf hg
    exact weighted_covariance sec ((h.opposed hf hg).subset ht) I w hw
  · intro h x hx y hy hp i j
    have hxy : x ≠ y := sub_ne_zero.mp hp.1
    have ht : ({x,y} : Finset (ι → ℤ)) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    have one : LogConcave (fun _ => (1 : ℝ)) :=
      ⟨fun _ => zero_le_one, fun _ _ _ _ _ _ _ => zero_lt_one, fun _ => le_rfl⟩
    have hh := h _ ht (primitive_section hp) ∅ (fun _ _ => 1) (fun _ => one)
      (fun z => z i) (fun z => z j) (fun _ _ he => Int.cast_le.mpr (he i))
      (fun _ _ he => Int.cast_le.mpr (he j))
    simp only [sum_pair hxy, mass, prod_empty, one_mul] at hh
    rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply]
    have hv : ((U x i : ℝ) - U y i) * ((V x j : ℝ) - V y j) ≤ 0 := by linarith
    exact_mod_cast hv

end

end FiberDifference
end

section
open Finset

namespace FiberDifference

noncomputable section

abbrev Tests (α : Type*) := (α → ℝ) × (α → ℝ)

variable {α : Type*}

def Joint (R : α → α → Prop) (P Q : Finset α) (L : Tests α → ℝ) : Prop :=
  ∃ M : α → α → ℝ, (∀ x ∈ P, ∀ y ∈ Q, 0 ≤ M x y ∧ (¬ R x y → M x y = 0)) ∧
    ∀ t, (∑ x ∈ P, ∑ y ∈ Q, M x y * (t.1 x + t.2 y)) = L t

theorem joint_mixable (R : α → α → Prop) (P Q : Finset α) :
    Mixable (Joint R P Q) := by
  constructor
  · exact ⟨fun _ _ => 0, fun _ _ _ _ => ⟨le_rfl,fun _ => rfl⟩, fun _ => by simp⟩
  · rintro f g ⟨M,hm,he⟩ ⟨N,hn,hf⟩
    refine ⟨fun x y => M x y + N x y, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨h₁,h₂⟩ := hm x hx y hy
      obtain ⟨h₃,h₄⟩ := hn x hx y hy
      exact ⟨add_nonneg h₁ h₃, fun hr => by simp [h₂ hr,h₄ hr]⟩
    · intro t
      simp only [add_mul, sum_add_distrib, he, hf]
  · rintro f c hc ⟨M,hm,he⟩
    refine ⟨fun x y => c * M x y, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨h₁,h₂⟩ := hm x hx y hy
      exact ⟨mul_nonneg hc h₁, fun hr => by simp [h₂ hr]⟩
    · intro t
      simp only [mul_assoc, ← mul_sum, he]

theorem joint_single {R : α → α → Prop} {P Q : Finset α}
    {x y : α} (hx : x ∈ P) (hy : y ∈ Q) (hr : R x y) :
    Joint R P Q (fun t => t.1 x + t.2 y) := by
  classical
  refine ⟨fun a b => if a = x then if b = y then 1 else 0 else 0, ?_, ?_⟩
  · intro a _ b _
    by_cases ha : a = x
    · subst a
      by_cases hb : b = y
      · subst b
        simp [hr]
      · simp [hb]
    · simp [ha]
  · intro t
    rw [sum_eq_single_of_mem x hx]
    · simp [hy]
    · intro a _ ha
      simp [ha]

theorem Joint.marginals {R : α → α → Prop} {P Q : Finset α} {u v : α → ℝ}
    (h : Joint R P Q (fun t => ∑ x ∈ P, ∑ y ∈ Q, u x * v y * (t.1 x + t.2 y))) :
    ∃ M : α → α → ℝ, (∀ x ∈ P, ∀ y ∈ Q, 0 ≤ M x y ∧ (¬ R x y → M x y = 0)) ∧
      (∀ x ∈ P, ∑ y ∈ Q, M x y = u x * ∑ y ∈ Q, v y) ∧
      (∀ y ∈ Q, ∑ x ∈ P, M x y = (∑ x ∈ P, u x) * v y) := by
  classical
  obtain ⟨M,hm,he⟩ := h
  refine ⟨M,hm,?_,?_⟩
  · intro x hx
    have hs := he (fun a => if a = x then 1 else 0, fun _ => 0)
    dsimp only at hs
    rw [sum_eq_single_of_mem x hx, sum_eq_single_of_mem x hx] at hs
    · simpa [← mul_sum] using hs
    all_goals intro a _ ha; simp [ha]
  · intro y hy
    have hs := he (fun _ => 0, fun b => if b = y then 1 else 0)
    simpa [hy, ← sum_mul] using hs

variable {ι H : Type*} [AddCommGroup H] {A : (ι → ℤ) →+ H}
variable {P Q S : Finset (ι → ℤ)} {s : ι → ℤ}

def Reduced (A : (ι → ℤ) →+ H) (x y : ι → ℤ) : Prop :=
  ∀ h, A h = 0 → Between 0 h (x-y) → h = 0

def Exchange (A : (ι → ℤ) →+ H) (P Q : Finset (ι → ℤ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, ∀ z, A z = A x → Between x z y → z ∈ P ∧ x + y - z ∈ Q

theorem exchange_box {b c : H} {B : (ι → ℤ) → Prop}
    (hb : ∀ x y z, B x → B y → Between x z y → B z)
    (hp : ∀ x, x ∈ P ↔ B x ∧ A x = b) (hq : ∀ x, x ∈ Q ↔ B x ∧ A x = c) :
    Exchange A P Q := by
  intro x hx y hy z hz hbt
  obtain ⟨hx₁,hx₂⟩ := (hp _).mp hx
  obtain ⟨hy₁,hy₂⟩ := (hq _).mp hy
  refine ⟨(hp _).mpr ⟨hb _ _ _ hx₁ hy₁ hbt,hz.trans hx₂⟩, (hq _).mpr ⟨?_,?_⟩⟩
  · apply hb _ _ _ hx₁ hy₁
    intro i
    simp only [Pi.sub_apply,Pi.add_apply]
    specialize hbt i
    omega
  · rw [map_sub,map_add,hz,add_sub_cancel_left,hy₂]

structure Bridge (A : (ι → ℤ) →+ H) (P Q S : Finset (ι → ℤ)) (s : ι → ℤ) : Prop where
  left : S ⊆ P
  right : ∀ x ∈ S, s-x ∈ Q
  fill : ∀ x ∈ S, ∀ y ∈ S, ∀ z, A z = A x → Between x z (s-y) → z ∈ S

theorem Bridge.level (h : Bridge A P Q S s) (i : ι) {w : ℤ → ℝ}
    (hw : LogConcave w) (r : ℝ) :
    Bridge A P Q (S.filter fun x => r < w (x i) * w (s i - x i)) s := by
  refine ⟨(filter_subset _ _).trans h.left, fun x hx => h.right x (mem_filter.mp hx).1, ?_⟩
  intro x hx y hy z hz hbt
  obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨h.fill x hx₁ y hy₁ z hz hbt, hw.level (s i) _ _ _ r (hbt i) hx₂ ?_⟩
  rwa [Pi.sub_apply,sub_sub_cancel,mul_comm]

theorem Bridge.reduced_single {x : ι → ℤ} (h : Bridge A P Q {x} s) :
    Reduced A x (s - x) := by
  intro u hu hb
  have hx : x ∈ ({x} : Finset (ι → ℤ)) := mem_singleton_self x
  have hz := h.fill x hx x hx (x - u) (by rw [map_sub, hu, sub_zero]) (by
    intro i
    specialize hb i
    simp only [Pi.zero_apply, Pi.sub_apply] at hb
    simp only [Pi.sub_apply]
    omega)
  exact sub_eq_self.mp (mem_singleton.mp hz)

variable [DecidableEq (ι → ℤ)]

theorem Exchange.bridge (h : Exchange A P Q) (s : ι → ℤ) :
    Bridge A P Q (slice P Q s) s := by
  refine ⟨filter_subset _ _, fun x hx => (mem_slice.mp hx).2, ?_⟩
  intro x hx y hy z hz hb
  have hl := h x (mem_slice.mp hx).1 (s-y) (mem_slice.mp hy).2 z hz hb
  have hr := h y (mem_slice.mp hy).1 (s-x) (mem_slice.mp hx).2 (y-x+z)
    (by rw [map_add,map_sub,hz,sub_add_cancel]) (by
      intro i
      specialize hb i
      simp only [Pi.sub_apply] at hb
      simp only [Pi.add_apply,Pi.sub_apply]
      omega)
  rw [show y + (s-x) - (y-x+z) = s-z by abel] at hr
  exact mem_slice.mpr ⟨hl.1,hr.2⟩

theorem Bridge.overlap (h : Bridge A P Q S s) (d : ι → ℤ) :
    Bridge A P Q (overlap S d) (s+d) := by
  refine ⟨(filter_subset _ _).trans h.left, ?_, ?_⟩
  · intro x hx
    rw [show s+d-x = s-(x-d) by abel]
    exact h.right _ (mem_overlap.mp hx).2
  · intro x hx y hy z hz hb
    obtain ⟨hx₁,hx₂⟩ := mem_overlap.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_overlap.mp hy
    apply mem_overlap.mpr
    have hb' := hb.shift d
    rw [show s+d-y-d = s-y by abel] at hb'
    rw [show s+d-y = s-(y-d) by abel] at hb
    exact ⟨h.fill _ hx₁ _ hy₂ _ hz hb,
      h.fill _ hx₂ _ hy₁ _ (by rw [map_sub, map_sub, hz]) hb'⟩

theorem bridge_sum (hne : S.Nonempty) (s : ι → ℤ) (t : Tests (ι → ℤ)) :
    (∑ d ∈ (differences S).erase 0, ∑ x ∈ overlap S d, (t.1 x + t.2 (s+d-x))) =
      ((S.card : ℝ) - 1) * ∑ x ∈ S, (t.1 x + t.2 (s-x)) := by
  rw [sum_erase_eq_sub (zero_mem_differences hne),overlap_zero,add_zero,sub_mul,one_mul]
  refine congrArg (· - _) ?_
  have h := sum_by_difference S (fun x y => t.1 x + t.2 (s-y))
  have e (x d : ι → ℤ) : s-(x-d) = s+d-x := by abel
  simp only [e] at h
  rw [h]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

theorem Bridge.joint (h : Bridge A P Q S s) :
    Joint (Reduced A) P Q (fun t => ∑ x ∈ S, (t.1 x + t.2 (s-x))) := by
  have hq := joint_mixable (Reduced A) P Q
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · simpa [he] using hq.zero
    by_cases h1 : S.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
      simp only [sum_singleton]
      exact joint_single (h.left (mem_singleton_self x)) (h.right x (mem_singleton_self x))
        h.reduced_single
    have hn : (1 : ℝ) < S.card := by
      have : 1 < S.card := by have := card_pos.mpr hne; omega
      exact_mod_cast this
    have hp := sub_pos.mpr hn
    have hs := hq.sum ((differences S).erase 0)
      (fun d t => ∑ x ∈ FiberDifference.overlap S d, (t.1 x + t.2 (s+d-x)))
      (fun d hd => ih _ (overlap_lt hne (mem_erase.mp hd).1) (h.overlap d))
    simp_rw [bridge_sum hne] at hs
    simpa only [inv_mul_cancel_left₀ hp.ne'] using hq.scale (inv_nonneg.mpr hp.le) hs

theorem bridge_product (h : Exchange A P Q) (s : ι → ℤ)
    (I : Finset ι) (w : ι → ℤ → ℝ) (hw : ∀ i, LogConcave (w i)) :
    Joint (Reduced A) P Q (fun t => ∑ x ∈ slice P Q s,
      mass I w x * mass I w (s-x) * (t.1 x + t.2 (s-x))) := by
  simp_rw [mass_pair]
  exact product_layers (joint_mixable _ _ _) _ s I w hw (fun x t => t.1 x + t.2 (s-x))
    (fun S => Bridge A P Q S s) (h.bridge s)
    (fun _ hb i r => hb.level i (hw i) r) (fun _ hb => hb.joint)

theorem reduced_transport (h : Exchange A P Q) (I : Finset ι) (w : ι → ℤ → ℝ)
    (hw : ∀ i, LogConcave (w i)) :
    ∃ M : (ι → ℤ) → (ι → ℤ) → ℝ,
      (∀ x ∈ P, ∀ y ∈ Q, 0 ≤ M x y ∧ (¬ Reduced A x y → M x y = 0)) ∧
      (∀ x ∈ P, ∑ y ∈ Q, M x y = mass I w x * ∑ y ∈ Q, mass I w y) ∧
      (∀ y ∈ Q, ∑ x ∈ P, M x y = (∑ x ∈ P, mass I w x) * mass I w y) := by
  apply Joint.marginals
  have hh := (joint_mixable (Reduced A) P Q).sum (centers P Q)
    (fun s t => ∑ x ∈ slice P Q s, mass I w x * mass I w (s-x) * (t.1 x + t.2 (s-x)))
    (fun s _ => bridge_product h s I w hw)
  have eq (t : Tests (ι → ℤ)) := sum_by_center P Q
    (fun x y => mass I w x * mass I w y * (t.1 x + t.2 y))
  simp_rw [eq] at hh
  exact hh

theorem Joint.test_le {R : α → α → Prop} {P Q : Finset α} {L : Tests α → ℝ}
    (h : Joint R P Q L) (t : Tests α)
    (ht : ∀ x ∈ P, ∀ y ∈ Q, R x y → t.1 x + t.2 y ≤ 0) : L t ≤ 0 := by
  obtain ⟨M,hm,he⟩ := h
  rw [← he t]
  refine sum_nonpos fun x hx => sum_nonpos fun y hy => ?_
  obtain ⟨hn,hz⟩ := hm x hx y hy
  by_cases hr : R x y
  · exact mul_nonpos_of_nonneg_of_nonpos hn (ht x hx y hy hr)
  rw [hz hr,zero_mul]

end

end FiberDifference
end

theorem Conjectures.Goldbach.ReducedFiberCoupling :
  (by
  classical
  exact ∀ (ι H : Type) [AddCommGroup H] (A : (ι → ℤ) →+ H) (P Q : Finset (ι → ℤ))
    (I : Finset ι) (w : ι → ℤ → ℝ),
    let box := fun x z y : ι → ℤ => ∀ i, x i ≤ z i ∧ z i ≤ y i ∨ y i ≤ z i ∧ z i ≤ x i
    let m := fun x : ι → ℤ => ∏ i ∈ I, w i (x i)
    (∀ x ∈ P, ∀ y ∈ Q, ∀ z, A z = A x → box x z y → z ∈ P ∧ x + y - z ∈ Q) →
    (∀ i, (∀ u, 0 ≤ w i u) ∧
      (∀ a t c, a ≤ t → t ≤ c → 0 < w i a → 0 < w i c → 0 < w i t) ∧
      (∀ t, w i (t-1) * w i (t+1) ≤ w i t * w i t)) →
    ∃ M : (ι → ℤ) → (ι → ℤ) → ℝ,
      (∀ x ∈ P, ∀ y ∈ Q, 0 ≤ M x y ∧
        (¬ (∀ h, A h = 0 → box 0 h (x-y) → h = 0) → M x y = 0)) ∧
      (∀ x ∈ P, ∑ y ∈ Q, M x y = m x * ∑ y ∈ Q, m y) ∧
      (∀ y ∈ Q, ∑ x ∈ P, M x y = (∑ x ∈ P, m x) * m y)) := by
  classical
  intro ι H _ A P Q I w box m h hw
  exact FiberDifference.reduced_transport (A:=A) (P:=P) (Q:=Q) h I w
    (fun i => ⟨(hw i).1, (hw i).2.1, (hw i).2.2⟩)
