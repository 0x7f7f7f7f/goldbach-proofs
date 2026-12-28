import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section
noncomputable section

namespace ContrastGrid

open Finset
open scoped Classical

variable {X : Type} [Fintype X]

def energy (f : X → ℝ) : ℝ := ∑ x, f x ^ 2

theorem energy_nonneg (f : X → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero (f : X → ℝ) (h : energy f = 0) : ∀ x, f x = 0 := by
  have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun x => f x ^ 2)
    (fun _ _ => sq_nonneg _)).mp h
  intro x
  exact sq_eq_zero_iff.mp (hh x (mem_univ _))

omit [Fintype X] in

theorem sparse_sum_sq (s : Finset X) (f : X → ℝ) (k : ℕ)
    (h : (s.filter fun x => f x ≠ 0).card ≤ k) :
    (∑ x ∈ s, f x) ^ 2 ≤ (k : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  let t := s.filter fun x => f x ≠ 0
  have ht : t ⊆ s := filter_subset _ _
  have hh : (t.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show t.card ≤ k from h)
  have sumt : ∑ x ∈ t, f x = ∑ x ∈ s, f x := by
    refine sum_subset ht ?_
    intro x hx hxt
    by_contra hf
    exact hxt (mem_filter.mpr ⟨hx, hf⟩)
  have sqt : ∑ x ∈ t, f x ^ 2 ≤ ∑ x ∈ s, f x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
  rw [← sumt]
  calc
    _ ≤ (t.card : ℝ) * ∑ x ∈ t, f x ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) f
    _ ≤ _ := mul_le_mul hh sqt (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

omit [Fintype X] in

theorem diff_card (s : Finset X) (f g : X → ℝ) {k j : ℕ}
    (hf : (s.filter fun x => f x ≠ 0).card ≤ k)
    (hg : (s.filter fun x => g x ≠ 0).card ≤ j) :
    (s.filter fun x => f x - g x ≠ 0).card ≤ k + j := by
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add hf hg))
  intro x hx
  obtain ⟨hxs, hne⟩ := mem_filter.mp hx
  by_cases h : f x = 0
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxs, fun he =>
      hne (by rw [h, he, sub_self])⟩))
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hxs, h⟩))

variable {ι α : Type} [DecidableEq ι] [Fintype α]

abbrev Table (ι α : Type) := (ι → α) → ℝ

def avg (i : ι) (f : Table ι α) : Table ι α :=
  fun x => (∑ a, f (Function.update x i a)) / (Fintype.card α : ℝ)

def cut (i : ι) (f : Table ι α) : Table ι α := fun x => f x - avg i f x

def project : List ι → Table ι α → Table ι α
  | [], f => f
  | i :: rest, f => cut i (project rest f)

def Sparse (k : ℕ) (f : Table ι α) : Prop := ∀ i x,
  (univ.filter fun a : α => f (Function.update x i a) ≠ 0).card ≤ k

def LineControl (k : ℕ) (f : Table ι α) : Prop := ∀ i x,
  (∑ a, f (Function.update x i a)) ^ 2 ≤
    (k : ℝ) * ∑ a, f (Function.update x i a) ^ 2

theorem sparse_control {k : ℕ} {f : Table ι α} (hf : Sparse k f) : LineControl k f :=
  fun i x => sparse_sum_sq univ (fun a => f (Function.update x i a)) k (hf i x)

theorem avg_update (i : ι) (f : Table ι α) (x : ι → α) (a : α) :
    avg i f (Function.update x i a) = avg i f x := by
  simp only [avg, Function.update_idem]

theorem avg_sub (i : ι) (f g : Table ι α) :
    avg i (f - g) = avg i f - avg i g := by
  funext x
  simp only [avg, Pi.sub_apply, sum_sub_distrib, sub_div]

theorem avg_avg (i j : ι) (f : Table ι α) :
    avg i (avg j f) = avg j (avg i f) := by
  by_cases h : i = j
  · rw [h]
  funext x
  simp only [avg, div_eq_mul_inv, ← sum_mul, Function.update_comm h]
  rw [sum_comm]

theorem avg_project (i : ι) (l : List ι) (f : Table ι α) :
    avg i (project l f) = project l (avg i f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change avg i (project l f - avg j (project l f)) = _
    rw [avg_sub, avg_avg i j, ih]
    rfl

theorem project_sub (l : List ι) (f g : Table ι α) :
    project l (f - g) = project l f - project l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [project, ih]
    change project l f - project l g - avg i (project l f - project l g) =
      (project l f - avg i (project l f)) - (project l g - avg i (project l g))
    rw [avg_sub]
    exact sub_sub_sub_comm _ _ _ _

theorem project_zero (l : List ι) : project l (0 : Table ι α) = 0 := by
  simpa using project_sub l (0 : Table ι α) 0

variable [Fintype ι] [Nonempty α]

private theorem card_pos : (0 : ℝ) < Fintype.card α := by
  exact_mod_cast Fintype.card_pos (α := α)

omit [Nonempty α] in

theorem sum_updated (i : ι) (f : Table ι α) :
    (∑ x : ι → α, ∑ a, f (Function.update x i a)) =
    (Fintype.card α : ℝ) * ∑ x, f x := by
  let swap : ((ι → α) × α) ≃ ((ι → α) × α) :=
    { toFun := fun z => (Function.update z.1 i z.2, z.1 i)
      invFun := fun z => (Function.update z.1 i z.2, z.1 i)
      left_inv := by intro z; simp [Function.update_idem]
      right_inv := by intro z; simp [Function.update_idem] }
  have h := swap.sum_comp (fun z => f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [swap, Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul, mul_sum] using h

theorem sum_avg (i : ι) (f : Table ι α) : ∑ x, avg i f x = ∑ x, f x := by
  unfold avg
  simp only [div_eq_mul_inv, ← sum_mul, sum_updated]
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt card_pos), one_mul]

theorem energy_split (i : ι) (f : Table ι α) :
    energy (cut i f) + energy (avg i f) = energy f := by
  have h : (∑ x, f x * avg i f x) = ∑ x, (avg i f x) ^ 2 := by
    rw [← sum_avg i (fun x => f x * avg i f x)]
    apply sum_congr rfl
    intro x _
    change (∑ a, f (Function.update x i a) * avg i f (Function.update x i a)) /
      (Fintype.card α : ℝ) = _
    simp only [avg_update, ← sum_mul]
    change _ = ((∑ a, f (Function.update x i a)) / (Fintype.card α : ℝ)) ^ 2
    unfold avg
    ring
  unfold energy cut
  simp only [sub_sq, mul_assoc (2 : ℝ), sum_add_distrib,
    sum_sub_distrib, ← mul_sum]
  linarith

theorem energy_project_le (l : List ι) (f : Table ι α) :
    energy (project l f) ≤ energy f := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [project]
    linarith [energy_split i (project l f), energy_nonneg (avg i (project l f))]

theorem controlled_avg {k : ℕ} (f : Table ι α) (hf : LineControl k f) (i : ι) :
    (Fintype.card α : ℝ) * energy (avg i f) ≤ (k : ℝ) * energy f := by
  have h := sum_le_sum (s := (univ : Finset (ι → α))) fun x _ => hf i x
  rw [← mul_sum, sum_updated i (fun x => f x ^ 2)] at h
  apply le_of_mul_le_mul_left _ (card_pos (α := α))
  unfold energy avg
  rw [mul_left_comm (Fintype.card α : ℝ) (k : ℝ), ← mul_assoc, mul_sum]
  convert h using 1
  apply sum_congr rfl
  intro x _
  have hq := card_pos (α := α)
  field_simp

theorem controlled_projection (l : List ι) {k : ℕ} (f : Table ι α) (hf : LineControl k f) :
    (Fintype.card α : ℝ) * energy f ≤ (Fintype.card α : ℝ) * energy (project l f)
      + (l.length : ℝ) * k * energy f := by
  induction l with
  | nil => simp [project]
  | cons i l ih =>
    have h := energy_project_le l (avg i f)
    rw [← avg_project] at h
    have g := (mul_le_mul_of_nonneg_left h (card_pos (α := α)).le).trans (controlled_avg f hf i)
    rw [project, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e := energy_split i (project l f)
    rw [← e, mul_add] at ih
    linarith

theorem projection_bound (l : List ι) {k : ℕ} (f : Table ι α) (hf : Sparse k f) :
    (Fintype.card α : ℝ) * energy f ≤ (Fintype.card α : ℝ) * energy (project l f)
      + (l.length : ℝ) * k * energy f :=
  controlled_projection l f (sparse_control hf)

omit [Fintype ι] [Nonempty α] in
theorem sparse_difference {k j : ℕ} {f g : Table ι α} (hf : Sparse k f) (hg : Sparse j g) :
    Sparse (k + j) (f - g) := by
  intro i x
  exact diff_card univ (fun a => f (Function.update x i a))
    (fun a => g (Function.update x i a)) (hf i x) (hg i x)

theorem stability (l : List ι) {k j : ℕ} {f g : Table ι α}
    (hf : Sparse k f) (hg : Sparse j g) :
    ((Fintype.card α : ℝ) - (l.length : ℝ) * (k + (j : ℝ))) * energy (f - g)
      ≤ (Fintype.card α : ℝ) * energy (project l f - project l g) := by
  have h := projection_bound l (f - g) (sparse_difference hf hg)
  rw [project_sub, Nat.cast_add] at h
  linarith

theorem unique (l : List ι) {k : ℕ} {f g : Table ι α}
    (hf : Sparse k f) (hg : Sparse k g) (hq : 2 * l.length * k < Fintype.card α)
    (he : project l f = project l g) : f = g := by
  have h := stability l hf hg
  rw [he, sub_self, show energy (0 : Table ι α) = 0 by simp [energy], mul_zero] at h
  have hpos : (0 : ℝ) < Fintype.card α - (l.length : ℝ) * (k + (k : ℝ)) := by
    have hh : 2 * (l.length : ℝ) * k < Fintype.card α := by exact_mod_cast hq
    linarith
  have hz : energy (f - g) = 0 := by
    apply le_antisymm _ (energy_nonneg _)
    exact nonpos_of_mul_nonpos_right h hpos
  exact sub_eq_zero.mp (funext (energy_zero _ hz))

def Background (b : ι → Table ι α) : Prop :=
  ∀ i x a, b i (Function.update x i a) = b i x

omit [Fintype ι] [Nonempty α] in
theorem project_add (l : List ι) (f g : Table ι α) :
    project l (f + g) = project l f + project l g := by
  have h := project_sub l (f + g) g
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

omit [Fintype ι] in
theorem project_missed (l : List ι) (f : Table ι α) (i : ι) (hi : i ∈ l)
    (hf : ∀ x a, f (Function.update x i a) = f x) : project l f = 0 := by
  have he : avg i f = f := by
    funext x
    simp only [avg, hf, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (ne_of_gt card_pos)]
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst j
      change project l f - avg i (project l f) = 0
      rw [avg_project, he, sub_self]
    · rw [project, ih h]
      funext x
      simp [cut, avg]

theorem strip_background (l : List ι) (hl : ∀ i, i ∈ l)
    (u : Table ι α) (b : ι → Table ι α) (hb : Background b) :
    project l (u + ∑ i, b i) = project l u := by
  have vanish (s : Finset ι) : project l (∑ i ∈ s, b i) = 0 := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, project_zero]
    | @insert i s hi ih =>
      rw [sum_insert hi, project_add, ih, project_missed l (b i) i (hl i) (hb i), zero_add]
  rw [project_add, vanish, add_zero]

omit [Nonempty α] in

theorem residual_background (l : List ι) (u : Table ι α) :
    ∃ b : ι → Table ι α, Background b ∧ u = project l u + ∑ i, b i := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0, fun _ _ _ => rfl, ?_⟩
    simp [project]
  | cons i l ih =>
    obtain ⟨b, hb, he⟩ := ih
    let t := avg i (project l u)
    refine ⟨fun j => b j + if j = i then t else 0, ?_, ?_⟩
    · intro j x a
      by_cases h : j = i
      · subst j
        simp only [Pi.add_apply, hb i, ite_true, t, avg_update]
      · simp [h, hb j]
    · rw [project, sum_add_distrib, sum_ite_eq', ite_eq_left_iff.mpr (by simp)]
      change u = (project l u - t) + ((∑ j, b j) + t)
      rw [add_comm (∑ j, b j), ← add_assoc, sub_add_cancel, ← he]

end ContrastGrid
end
end

section
noncomputable section
namespace ContrastSigns

open Finset Real
open scoped Classical

variable {I A X : Type} [Fintype I] [Nonempty I] [Fintype A] [Fintype X]

def height (f : I → ℝ) := univ.sup' univ_nonempty f

def peak (f : I → ℝ) := exp (height f)

theorem height_at (f : I → ℝ) (i : I) : f i ≤ height f :=
  le_sup' f (mem_univ i)

theorem height_eq (f : I → ℝ) : ∃ i, height f = f i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i, h⟩

theorem exp_pair (a b c d : ℝ) (ha : a ≤ c) (hb : b ≤ c) (hs : a+b ≤ c+d) :
    exp a + exp b ≤ exp c + exp d := by
  have h := Real.exp_le_exp.mpr hs
  rw [Real.exp_add, Real.exp_add] at h
  have u := mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ha))
    (sub_nonneg.mpr (Real.exp_le_exp.mpr hb))
  apply le_of_mul_le_mul_left _ (exp_pos c)
  linarith only [h, u]

theorem contraction (h u v : I → ℝ) (hp : ∀ i, |u i| ≤ |v i|)
    (hd : ∀ i j, |u i-u j| ≤ |v i-v j|) :
    peak (fun i => h i+u i) + peak (fun i => h i-u i) ≤
    peak (fun i => h i+v i) + peak (fun i => h i-v i) := by
  let c := height (fun i => h i+v i)
  let d := height (fun i => h i-v i)
  have hc (i : I) : h i+v i ≤ c := height_at _ i
  have he (i : I) : h i-v i ≤ d := height_at _ i
  have major (i : I) : h i + |u i| ≤ max c d := by
    refine (add_le_add_right (hp i) (h i)).trans ?_
    rcases le_total 0 (v i) with hi | hi
    · rw [abs_of_nonneg hi]
      exact (hc i).trans (le_max_left _ _)
    rw [abs_of_nonpos hi, ← sub_eq_add_neg]
    exact (he i).trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := height_eq (fun i => h i+u i)
  obtain ⟨j, hj⟩ := height_eq (fun i => h i-u i)
  have ha : h i + u i ≤ max c d := le_trans (by linarith only [le_abs_self (u i)]) (major i)
  have hb : h j - u j ≤ max c d := le_trans (by linarith only [neg_le_abs (u j)]) (major j)
  have hs : h i + u i + (h j - u j) ≤ c+d := by
    have hu := (le_abs_self _).trans (hd i j)
    rcases le_total 0 (v i-v j) with h1 | h1
    · rw [abs_of_nonneg h1] at hu
      linarith only [hu, hc i, he j]
    rw [abs_of_nonpos h1] at hu
    linarith only [hu, hc j, he i]
  unfold peak
  rw [hi, hj]
  rcases le_total d c with hdc | hdc
  · rw [max_eq_left hdc] at ha hb
    exact exp_pair _ _ c d ha hb hs
  rw [max_eq_right hdc] at ha hb
  rw [add_comm c d] at hs
  exact (exp_pair _ _ d c ha hb hs).trans_eq (add_comm _ _)

theorem jensen (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) :
    exp (∑ a, w a*f a) ≤ ∑ a, w a*exp (f a) := by
  let m := ∑ a, w a*f a
  have line (a : A) : w a*((f a-m+1)*exp m) ≤ w a*exp (f a) := by
    apply mul_le_mul_of_nonneg_left _ (hw a)
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (f a-m)) (exp_pos m).le
    rwa [← Real.exp_add, sub_add_cancel] at h
  refine le_trans ?_ (sum_le_sum (s := univ) fun a _ => line a)
  simp only [← mul_assoc, ← sum_mul, mul_add, mul_one, mul_sub, sum_add_distrib,
    sum_sub_distrib, h1, one_mul]
  change exp m ≤ (m - m + 1) * exp m
  simp

theorem ghost (w : A → ℝ) (h : I → ℝ) (g : A → I → ℝ)
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) :
    (∑ a, w a * peak (fun i => h i + (g a i - ∑ b, w b*g b i))) ≤
      ∑ a, w a * ∑ b, w b * peak (fun i => h i + (g a i-g b i)) := by
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hw a)
  let f := fun b i => h i + (g a i-g b i)
  obtain ⟨i, hi⟩ := height_eq (fun i => h i + (g a i - ∑ b, w b*g b i))
  have e : h i + (g a i - ∑ b, w b*g b i) = ∑ b, w b*f b i := by
    simp only [f, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, one_mul]
  unfold peak
  rw [hi, e]
  exact (jensen w (fun b => f b i) hw h1).trans
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (height_at (f b) i)) (hw b))

section Product

variable [Nonempty A] [DecidableEq X]

private def swapAt (x : X) : ((X → A) × A) ≃ ((X → A) × A) where
  toFun p := (Function.update p.1 x p.2, p.1 x)
  invFun p := (Function.update p.1 x p.2, p.1 x)
  left_inv := by rintro ⟨v, a⟩; simp [Function.update_idem]
  right_inv := by rintro ⟨v, a⟩; simp [Function.update_idem]

omit [Nonempty A] in
private theorem refresh (F : (X → A) → ℝ) (x : X) :
    (∑ v : X → A, ∑ a, F (Function.update v x a)) =
      (Fintype.card A : ℝ) * ∑ v, F v := by
  have h := (swapAt (A := A) x).sum_comp (fun p => F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change (∑ v : X → A, ∑ a, F (Function.update v x a)) = ∑ v, ∑ _ : A, F v at h
  rw [h]
  simp [nsmul_eq_mul, mul_sum]

omit [Nonempty A] in
private theorem one_coord (w : X → A → ℝ) (v : X → A → I → ℝ) (x : X) (z : X → A) :
    (∑ a, (∏ y, w y (Function.update z x a y)) *
      peak (fun i => ∑ y, v y (Function.update z x a y) i)) =
    (∏ y ∈ univ.erase x, w y (z y)) *
    ∑ a, w x a * peak (fun i => (∑ y ∈ univ.erase x, v y (z y) i) + v x a i) := by
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hp : (∏ y, w y (Function.update z x a y)) =
      (∏ y ∈ univ.erase x, w y (z y)) * w x a := by
    rw [← prod_erase_mul _ (fun y => w y (Function.update z x a y)) (mem_univ x),
        Function.update_self]
    congr 1
    exact prod_congr rfl fun y hy => by simp [(mem_erase.mp hy).1]
  have hs (i : I) : (∑ y, v y (Function.update z x a y) i) =
      (∑ y ∈ univ.erase x, v y (z y) i) + v x a i := by
    rw [← sum_erase_add _ (fun y => v y (Function.update z x a y) i) (mem_univ x),
        Function.update_self]
    congr 1
    exact sum_congr rfl fun y hy => by simp [(mem_erase.mp hy).1]
  rw [hp, mul_assoc, funext hs]

theorem tensorize (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (u v : X → A → I → ℝ)
    (step : ∀ (x : X) (h : I → ℝ),
      (∑ a, p a * peak (fun i => h i + u x a i)) ≤
       ∑ a, q a * peak (fun i => h i + v x a i)) :
    (∑ z : X → A, (∏ x, p (z x)) * peak (fun i => ∑ x, u x (z x) i)) ≤
     ∑ z : X → A, (∏ x, q (z x)) * peak (fun i => ∑ x, v x (z x) i) := by
  let w := fun (s : Finset X) (x : X) => if x ∈ s then q else p
  let g := fun (s : Finset X) (x : X) => if x ∈ s then v x else u x
  let F := fun (s : Finset X) (z : X → A) =>
    (∏ x, w s x (z x)) * peak (fun i => ∑ x, g s x (z x) i)
  have total (s : Finset X) : (∑ z, F ∅ z) ≤ ∑ z, F s z := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert x s hx ih =>
      refine ih.trans ?_
      have pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
      apply le_of_mul_le_mul_left _ pos
      rw [← refresh (F s) x, ← refresh (F (insert x s)) x]
      refine sum_le_sum fun z _ => ?_
      unfold F
      rw [one_coord, one_coord]
      have ew (y : X) (hy : y ∈ univ.erase x) : w (insert x s) y = w s y := by
        simp [w, (mem_erase.mp hy).1]
      have eg (y : X) (hy : y ∈ univ.erase x) : g (insert x s) y = g s y := by
        simp [g, (mem_erase.mp hy).1]
      have pw : (∏ y ∈ univ.erase x, w (insert x s) y (z y)) =
          ∏ y ∈ univ.erase x, w s y (z y) :=
        prod_congr rfl fun y hy => by rw [ew y hy]
      have pg (i : I) : (∑ y ∈ univ.erase x, g (insert x s) y (z y) i) =
          ∑ y ∈ univ.erase x, g s y (z y) i :=
        sum_congr rfl fun y hy => by rw [eg y hy]
      rw [pw]
      apply mul_le_mul_of_nonneg_left
      · simp only [pg, show w s x = p from ite_eq_right hx, show g s x = u x from ite_eq_right hx,
          show w (insert x s) x = q from ite_eq_left (mem_insert_self ..),
          show g (insert x s) x = v x from ite_eq_left (mem_insert_self ..)]
        exact step x _
      exact prod_nonneg fun y _ => by unfold w; split <;> first | apply hp | apply hq
  simpa [F, g, w] using total univ

end Product

abbrev Label := Option Bool

def law (p b : ℝ) : Label → ℝ
  | none => 1-p-b
  | some true => p
  | some false => b

def rate (p b : ℝ) := p*b+(p+b)*(1-p-b)

def term : Label → ℝ → ℝ
  | none => fun x => -|x|
  | some true => fun x => x
  | some false => fun x => -x

def coeff : Label → ℝ
  | none => 0
  | some true => 1
  | some false => -1

theorem law_one (p b : ℝ) : ∑ a, law p b a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [law]
  ring

theorem law_pos {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    ∀ a, 0 ≤ law p b a := by
  rintro (_ | (_ | _)) <;> simp only [law] <;> assumption

theorem rate_pos {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    0 ≤ rate p b := add_nonneg (mul_nonneg hp hb) (mul_nonneg (add_nonneg hp hb) hg)

theorem rate_law {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    ∀ a, 0 ≤ law (rate p b) (rate p b) a := by
  apply law_pos (rate_pos hp hb hg) (rate_pos hp hb hg)
  unfold rate
  nlinarith only [sq_nonneg p, sq_nonneg b, sq_nonneg (1-p-b)]

theorem rate_bound {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    rate p b ≤ 1-p-b + min p b := by
  unfold rate
  rcases le_total p b with h | h
  · rw [min_eq_left h]
    nlinarith only [sq_nonneg (1-p-b), mul_nonneg hp (show 0 ≤ 1-b by linarith)]
  rw [min_eq_right h]
  nlinarith only [sq_nonneg (1-p-b), mul_nonneg hb (show 0 ≤ 1-p by linarith)]

theorem term_mean (p b x : ℝ) :
    (∑ a, law p b a * term a x) = (p-b)*x-(1-p-b)*|x| := by
  simp only [Fintype.sum_option, Fintype.sum_bool, law, term]
  ring

theorem term_change (a : Label) (x y : ℝ) : |term a x-term a y| ≤ |x-y| := by
  rcases a with _ | (_ | _)
  · simp only [term, neg_sub_neg]
    apply abs_le.mpr
    exact ⟨by linarith only [abs_sub_abs_le_abs_sub x y],
      (abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)⟩
  · simp only [term, neg_sub_neg, abs_sub_comm y x, le_refl]
  exact le_rfl

private theorem term_pair (a b : Label) (x y c : ℝ) :
    |(c*term a x-c*term b x) - (c*term a y-c*term b y)| ≤ |2*c*x-2*c*y| := by
  rw [show (c*term a x-c*term b x)-(c*term a y-c*term b y) =
    c*((term a x-term a y)-(term b x-term b y)) by ring, abs_mul,
    show 2*c*x-2*c*y = c*(2*(x-y)) by ring, abs_mul c, abs_mul (2:ℝ), abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  linarith only [abs_sub (term a x-term a y) (term b x-term b y),
    term_change a x y, term_change b x y]

def centered (p b : ℝ) (a : Label) (x : ℝ) :=
  term a x - ((p-b)*x-(1-p-b)*|x|)

theorem compare_one (p b c : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b)
    (h d : I → ℝ) :
    (∑ a, law p b a * peak (fun i => h i + c * centered p b a (d i))) ≤
    ∑ a, law (rate p b) (rate p b) a *
      peak (fun i => h i + coeff a * (2*c*d i)) := by
  let F := fun (a b : Label) => peak (fun i => h i + (c*term a (d i)-c*term b (d i)))
  let U := peak (fun i => h i + 2*c*d i)
  let V := peak (fun i => h i - 2*c*d i)
  have diag (a : Label) : F a a = peak h := by simp [F]
  have pair (a b : Label) : F a b + F b a ≤ U+V := by
    have hp' (i : I) : |c*term a (d i)-c*term b (d i)| ≤ |2*c*d i| := by
      have zero (t : Label) : term t 0 = 0 := by
        rcases t with _ | (_ | _) <;> simp [term]
      simpa only [zero, mul_zero, sub_self, sub_zero] using term_pair a b (d i) 0 c
    have e := contraction h (fun i => c*term a (d i)-c*term b (d i))
      (fun i => 2*c*d i) hp' (fun i j => term_pair a b (d i) (d j) c)
    have same (i : I) : h i - (c*term a (d i)-c*term b (d i)) =
        h i + (c*term b (d i)-c*term a (d i)) := by ring
    simp only [same] at e
    exact e
  have hh := ghost (law p b) h (fun a i => c*term a (d i)) (law_pos hp hb hg) (law_one p b)
  have mean (i : I) : (∑ a, law p b a * (c*term a (d i))) =
      c * ((p-b)*d i-(1-p-b)*|d i|) := by
    rw [← term_mean, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have center (a : Label) (i : I) :
      c * centered p b a (d i) = c*term a (d i) -
        ∑ l, law p b l * (c*term l (d i)) := by
    rw [mean, centered, mul_sub]
  simp only [center]
  refine hh.trans ?_
  change (∑ a, law p b a * ∑ t, law p b t * F a t) ≤ _
  have h1 := mul_le_mul_of_nonneg_left (pair none (some true)) (mul_nonneg hg hp)
  have h2 := mul_le_mul_of_nonneg_left (pair none (some false)) (mul_nonneg hg hb)
  have h3 := mul_le_mul_of_nonneg_left (pair (some true) (some false)) (mul_nonneg hp hb)
  simp only [Fintype.sum_option, Fintype.sum_bool, law, diag, coeff, one_mul, zero_mul,
    neg_mul, add_zero, ← sub_eq_add_neg, rate]
  change _ ≤ _ * peak h + (_ * U + _ * V)
  linarith only [h1, h2, h3]

end ContrastSigns
end
end

section
noncomputable section
namespace ContrastMoment

open Finset Real ContrastSigns
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]

def reproduces (K : X → X → ℝ) (d : X → ℝ) :=
  ∀ x, (Fintype.card X : ℝ)*d x = ∑ y, K x y * d y

def mass (d : X → ℝ) := ∑ i, |d i|

theorem pointwise {κ : ℝ} {K : X → X → ℝ} {d : X → ℝ}
    (hm : ∀ x y, |K x y| ≤ κ) (hd : reproduces K d) (x : X) :
    (Fintype.card X : ℝ) * |d x| ≤ κ * mass d := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ _), ← abs_mul, hd x]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm x y) (abs_nonneg _)

theorem small_cosh {x : ℝ} (h : |x| ≤ 1/4) : cosh x ≤ 1+(9/17:ℝ)*x^2 := by
  have eq : x^2 ≤ 1/16 := by nlinarith [sq_abs x, abs_nonneg x]
  refine (cosh_le_exp_half_sq x).trans ?_
  apply (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-x^2/2)]
  nlinarith only [sq_nonneg x, mul_le_mul_of_nonneg_right eq (sq_nonneg x)]

theorem signed_mgf {r x : ℝ} (hr : 0 ≤ r) (hx : |x| ≤ 1/4) :
    (∑ a, law r r a * exp (coeff a*x)) ≤ exp ((18/17:ℝ)*r*x^2) := by
  have t := mul_le_mul_of_nonneg_left (small_cosh hx) hr
  rw [Real.cosh_eq] at t
  simp only [Fintype.sum_option, Fintype.sum_bool, law, coeff, zero_mul, exp_zero, one_mul,
    mul_one, neg_mul]
  linarith only [t, add_one_le_exp ((18/17:ℝ)*r*x^2)]

theorem column_mgf [DecidableEq X] {r c κ : ℝ} (k : X → ℝ)
    (hr : 0 ≤ r) (hs : ∀ x, |2*c*k x| ≤ 1/4)
    (he : ∑ x, k x ^ 2 ≤ (Fintype.card X : ℝ)*κ) :
    (∑ z : X → Label, (∏ x, law r r (z x)) *
      exp (∑ x, coeff (z x)*(2*c*k x))) ≤
    exp ((18/17:ℝ)*r*(2*c)^2*((Fintype.card X : ℝ)*κ)) := by
  let f := fun x a => law r r a * exp (coeff a*(2*c*k x))
  have hf (x : X) : 0 ≤ ∑ a, f x a := by
    simp only [f, Fintype.sum_option, Fintype.sum_bool, law, coeff, zero_mul, exp_zero, one_mul,
      mul_one, neg_mul]
    have h1 := add_one_le_exp (2*c*k x)
    have h2 := add_one_le_exp (-(2*c*k x))
    nlinarith only [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left h2 hr]
  simp only [Real.exp_sum, ← prod_mul_distrib]
  change (∑ z : X → Label, ∏ x, f x (z x)) ≤ _
  rw [← Fintype.prod_sum]
  refine (Finset.prod_le_prod₀ (fun x _ => hf x) (fun x _ => signed_mgf hr (hs x))).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  simp only [mul_pow, ← mul_assoc, ← mul_sum]
  rw [mul_assoc _ (Fintype.card X : ℝ) κ]
  apply mul_le_mul_of_nonneg_left he
  positivity

theorem kernel_peak [Nonempty X] {κ : ℝ} {K : X → X → ℝ} (w : X → ℝ) (d : I → X → ℝ)
    (hm : ∀ x y, |K x y| ≤ κ) (hd : ∀ i, reproduces K (d i))
    (hn : ∀ i, mass (d i) = (Fintype.card X : ℝ)) :
    (Fintype.card X : ℝ) * peak (fun i => ∑ x, w x * d i x) ≤
    κ * ∑ y, (exp (∑ x, w x * K x y) + exp (-(∑ x, w x * K x y))) := by
  let n := (Fintype.card X : ℝ)
  have hpos : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  obtain ⟨i, hi⟩ := height_eq (fun i => ∑ x, w x * d i x)
  let H (y : X) := ∑ x, w x*K x y
  let u (y : X) := if 0 ≤ d i y then H y else -(H y)
  let p (y : X) := |d i y|/n
  have cap (y : X) : |d i y| ≤ κ := by
    have hp := pointwise hm (hd i) y
    rw [hn, mul_comm κ] at hp
    exact le_of_mul_le_mul_left hp hpos
  have hsum : ∑ y, p y = 1 := by
    simp only [p, div_eq_mul_inv, ← sum_mul]
    change mass (d i) * n⁻¹ = 1
    rw [hn]
    exact mul_inv_cancel₀ hpos.ne'
  have mul (y : X) : |d i y| * u y = d i y * H y := by
    unfold u
    split
    · rw [abs_of_nonneg ‹_›]
    · rw [abs_of_neg (lt_of_not_ge ‹_›), neg_mul_neg]
  have mean : (∑ x, w x * d i x) = ∑ y, p y*u y := by
    apply mul_left_cancel₀ hpos.ne'
    rw [mul_sum, mul_sum]
    simp only [p, ← mul_assoc, mul_div_cancel₀ _ hpos.ne', mul]
    simp only [H, mul_sum]
    rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset X))
      (f := fun y x => d i y * (w x * K x y))]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, mul_left_comm, hd i x, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  unfold peak
  rw [hi, mean]
  refine (mul_le_mul_of_nonneg_left (jensen p u (fun y => div_nonneg (abs_nonneg _) hpos.le)
    hsum) hpos.le).trans ?_
  change n * (∑ y, p y*exp (u y)) ≤ _
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc, show n*p y = |d i y| from mul_div_cancel₀ _ hpos.ne']
  refine (mul_le_mul_of_nonneg_right (cap y) (exp_pos _).le).trans ?_
  apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans (cap y))
  change exp (u y) ≤ exp (H y) + exp (-(H y))
  unfold u
  split
  · exact le_add_of_nonneg_right (exp_pos _).le
  · exact le_add_of_nonneg_left (exp_pos _).le

def weight (p b : ℝ) (z : X → Label) := ∏ x, law p b (z x)

def offset (p b : ℝ) (z : X → Label) (d : X → ℝ) :=
  ∑ x, centered p b (z x) (d x)

theorem weight_pos {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b)
    (z : X → Label) : 0 ≤ weight p b z :=
  prod_nonneg fun x _ => law_pos hp hb hg (z x)

variable [DecidableEq X] [Nonempty X]

omit [Nonempty X] in
theorem weight_total (p b : ℝ) : (∑ z : X → Label, weight p b z) = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : X) a => law p b a)]
  simp only [law_one, prod_const_one]

theorem family_mgf {p b κ c : ℝ} {K : X → X → ℝ} (d : I → X → ℝ)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) (hk : 0 < κ)
    (hm : ∀ x y, |K x y| ≤ κ) (he : ∀ y, ∑ x, K x y ^ 2 ≤ (Fintype.card X : ℝ)*κ)
    (hs : ∀ x y, |2*c*K x y| ≤ 1/4) (hd : ∀ i, reproduces K (d i))
    (hn : ∀ i, mass (d i) = (Fintype.card X : ℝ)) :
    (∑ z : X → Label, weight p b z * peak (fun i => c*offset p b z (d i))) ≤
      2*κ*exp ((18/17:ℝ)*rate p b*(2*c)^2*((Fintype.card X : ℝ)*κ)) := by
  let r := rate p b
  let n := (Fintype.card X : ℝ)
  have hr : 0 ≤ r := rate_pos hp hb hg
  have hn0 : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  let W := fun (z : X → Label) (x : X) => coeff (z x)*(2*c)
  let H := fun (z : X → Label) (y : X) => ∑ x, W z x * K x y
  let B := exp ((18/17:ℝ)*r*(2*c)^2*(n*κ))
  have col (y : X) :
      (∑ z : X → Label, weight r r z * (exp (H z y)+exp (-(H z y)))) ≤ B+B := by
    simp only [mul_add, sum_add_distrib]
    apply add_le_add
    · simpa only [H, W, weight, B, n, mul_assoc] using
        column_mgf (c := c) (fun x => K x y) hr (fun x => hs x y) (he y)
    have hs' (x : X) : |2*(-c)*K x y| ≤ 1/4 := by
      simpa only [mul_neg, neg_mul, abs_neg] using hs x y
    have h := column_mgf (c := -c) (fun x => K x y) hr hs' (he y)
    simpa only [H, W, weight, B, n, mul_neg, neg_mul, even_two.neg_pow,
      sum_neg_distrib, mul_assoc] using h
  have tr := tensorize (law p b) (law r r) (law_pos hp hb hg) (rate_law hp hb hg)
    (fun x a i => c * centered p b a (d i x)) (fun x a i => coeff a * (2*c*d i x))
    (fun x h => compare_one p b c hp hb hg h (fun i => d i x))
  simp only [← mul_sum] at tr
  refine tr.trans ?_
  apply le_of_mul_le_mul_left _ hn0
  rw [mul_sum]
  calc
    _ ≤ ∑ z : X → Label, κ * ∑ y, weight r r z * (exp (H z y)+exp (-(H z y))) := by
      apply sum_le_sum
      intro z _
      have hw : 0 ≤ weight r r z := prod_nonneg fun x _ => rate_law hp hb hg (z x)
      have key := mul_le_mul_of_nonneg_left (kernel_peak (W z) d hm hd hn) hw
      rw [mul_left_comm n, ← mul_sum, mul_left_comm κ]
      simpa only [W, H, n, weight, mul_assoc] using key
    _ = κ * ∑ y, ∑ z : X → Label, weight r r z * (exp (H z y)+exp (-(H z y))) := by
      rw [← mul_sum, sum_comm]
    _ ≤ κ * ∑ _ : X, (B+B) := mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => col y) hk.le
    _ = n * (2*κ*B) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      unfold n
      ring

def Bad (K : X → X → ℝ) (p b t : ℝ) (z : X → Label) : Prop :=
  ∃ d : X → ℝ, reproduces K d ∧ mass d = (Fintype.card X : ℝ) ∧
    (Fintype.card X : ℝ)*t ≤ offset p b z d

omit [Nonempty X] in
theorem markov_peak {K : X → X → ℝ} {p b t c : ℝ} (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b)
    (d : I → X → ℝ)
    (cover : ∀ z, Bad K p b t z → ∃ i, (Fintype.card X : ℝ)*t ≤ offset p b z (d i)) :
    (∑ z ∈ univ.filter (Bad K p b t), weight p b z) * exp (c*((Fintype.card X : ℝ)*t)) ≤
    ∑ z : X → Label, weight p b z * peak (fun i => c * offset p b z (d i)) := by
  rw [sum_mul, sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  · obtain ⟨i, hi⟩ := cover z ‹_›
    apply mul_le_mul_of_nonneg_left _ (weight_pos hp hb hg z)
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hi hc).trans
      (height_at (fun i => c * offset p b z (d i)) i)
  exact mul_nonneg (weight_pos hp hb hg z) (exp_pos _).le

private theorem exponent_cost {κ t β r : ℝ} (n : ℝ) (hn : 0 < n)
    (hk : 0 < κ) (hβ : 0 < β) (hr : r ≤ β) :
    (18/17:ℝ)*r*(2*(t/(8*κ*β)))^2*(n*κ) - t/(8*κ*β)*(n*t) ≤
      -(n*t^2/(17*κ*β)) := by
  refine le_trans (b := (18/17:ℝ)*β*(2*(t/(8*κ*β)))^2*(n*κ) - t/(8*κ*β)*(n*t)) ?_ ?_
  · gcongr
  apply le_of_eq
  field_simp
  ring

theorem random_upper {p b κ t : ℝ} {K : X → X → ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ht : 0 < t) (hg : t ≤ 1-p-b) (hk : 0 < κ)
    (hm : ∀ x y, |K x y| ≤ κ)
    (he : ∀ y, ∑ x, K x y ^ 2 ≤ (Fintype.card X : ℝ)*κ) :
    (∑ z ∈ univ.filter (Bad K p b t), weight p b z) ≤
      2*κ*exp (-((Fintype.card X : ℝ)*t^2/(17*κ*(1-p-b+min p b)))) := by
  let n := (Fintype.card X : ℝ)
  let β := 1-p-b+min p b
  let c := t/(8*κ*β)
  have htg : 0 ≤ 1-p-b := ht.le.trans hg
  have htβ : t ≤ β := hg.trans (le_add_of_nonneg_right (le_min hp hb))
  have hβ : 0 < β := ht.trans_le htβ
  have hc : 0 < c := by unfold c; positivity
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hs (x y : X) : |2*c*K x y| ≤ 1/4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*c)]
    refine (mul_le_mul_of_nonneg_left (hm x y) (by positivity : 0 ≤ 2*c)).trans ?_
    unfold c
    field_simp
    linarith
  by_cases hex : ∃ z, Bad K p b t z
  · let J := {z : X → Label // Bad K p b t z}
    let : Nonempty J := ⟨⟨hex.choose, hex.choose_spec⟩⟩
    choose d hd hn' hval using (fun z : J => z.property)
    have cover (z : X → Label) (hz : Bad K p b t z) : ∃ i, n*t ≤ offset p b z (d i) :=
      ⟨⟨z, hz⟩, hval ⟨z, hz⟩⟩
    have bound := (markov_peak hc.le hp hb htg d cover).trans
      (family_mgf d hp hb htg hk hm he hs hd hn')
    apply (le_div_iff₀ (exp_pos (c*(n*t)))).mpr bound |>.trans
    rw [mul_div_assoc, ← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (exponent_cost n hn hk hβ (rate_bound hp hb htg))
  have empty : univ.filter (Bad K p b t) = ∅ := by
    ext z
    simp [show ¬ Bad K p b t z from fun h => hex ⟨z, h⟩]
  rw [empty, sum_empty]
  positivity

end ContrastMoment
end
end

section
noncomputable section
namespace ContrastCoupling

open Finset
open scoped Classical

variable {A B G : Type} [Fintype A] [Fintype G]
variable [DecidableEq B]

def marginal (w : A → ℝ) (f : A → B) (s : B) :=
  ∑ a ∈ univ.filter (fun a => f a = s), w a

def overlap [Fintype B] (w : A → ℝ) (f g : A → B) :=
  ∑ s, min (marginal w f s) (marginal w g s)

def part (w : A → ℝ) (f g : A → B) (a b : A) :=
  if f a = g b then
    w a * w b / max (marginal w f (f a)) (marginal w g (g b))
  else 0

def linked (w : A → ℝ) (f g : A → B) (a b : A) :=
  (part w f g a b + part w f g b a)/2

def rest (w : A → ℝ) (f g : A → B) (a : A) :=
  w a - ∑ b, linked w f g a b

def joint [DecidableEq A] (w : A → ℝ) (f g : A → B) (a b : A) :=
  linked w f g a b + if a = b then rest w f g a else 0

variable {w : A → ℝ} {f g : A → B}

theorem marginal_pos (hw : ∀ a, 0 ≤ w a) (f : A → B) (s : B) :
    0 ≤ marginal w f s := sum_nonneg fun i _ => hw i

theorem part_pos (hw : ∀ a, 0 ≤ w a) (f g : A → B) (a b : A) :
    0 ≤ part w f g a b := by
  unfold part
  split
  · exact div_nonneg (mul_nonneg (hw a) (hw b))
      ((marginal_pos hw _ _).trans (le_max_left _ _))
  exact le_rfl

theorem part_row (w : A → ℝ) (f g : A → B) (a : A) :
    (∑ b, part w f g a b) =
    w a * (marginal w g (f a) / max (marginal w f (f a)) (marginal w g (f a))) := by
  let t := (max (marginal w f (f a)) (marginal w g (f a)))⁻¹
  have eq (b : A) : part w f g a b =
      w a * ((if g b = f a then w b else 0) * t) := by
    by_cases h : f a = g b
    · simp [part, t, h, div_eq_mul_inv, mul_assoc]
    simp [part, h, Ne.symm h]
  simp only [eq, ← mul_sum, ← sum_mul, ← sum_filter]
  rfl

theorem part_le (hw : ∀ a, 0 ≤ w a) (f g : A → B) (a : A) :
    (∑ b, part w f g a b) ≤ w a := by
  rw [part_row]
  apply mul_le_of_le_one_right (hw a)
  have pos := marginal_pos hw g (f a)
  rcases pos.eq_or_lt with h | h
  · rw [← h, zero_div]
    exact zero_le_one
  exact (div_le_one (h.trans_le (le_max_right _ _))).mpr (le_max_right _ _)

theorem part_swap (w : A → ℝ) (f g : A → B) (a b : A) :
    part w f g b a = part w g f a b := by
  simp only [part, show f b = g a ↔ g a = f b from eq_comm, mul_comm (w a), max_comm (marginal w g (g a))]

private theorem overlap_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*(y/max x y) = min x y := by
  by_cases h : x = 0
  · simp [h, min_eq_left hy]
  by_cases k : y = 0
  · simp [k, min_eq_right hx]
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy, min_eq_left hxy, div_self k, mul_one]
  rw [max_eq_left hxy, min_eq_right hxy, mul_div_cancel₀ y h]

theorem part_total [Fintype B] (hw : ∀ a, 0 ≤ w a) (f g : A → B) :
    (∑ a, ∑ b, part w f g a b) = overlap w f g := by
  rw [← sum_fiberwise univ f (fun a => ∑ b, part w f g a b)]
  refine sum_congr rfl fun s _ => ?_
  have h : (∑ a ∈ univ.filter (fun a => f a = s), ∑ b, part w f g a b) =
      marginal w f s * (marginal w g s / max (marginal w f s) (marginal w g s)) := by
    unfold marginal
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [part_row, (mem_filter.mp ha).2]
    rfl
  exact h.trans (overlap_eq (marginal_pos hw _ _) (marginal_pos hw _ _))

theorem rest_pos (hw : ∀ a, 0 ≤ w a) (f g : A → B) (a : A) : 0 ≤ rest w f g a := by
  have col : (∑ b, part w f g b a) ≤ w a := by
    simp only [part_swap w f g]
    exact part_le hw g f a
  simp only [rest, linked, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  linarith only [col, part_le hw f g a]

theorem rest_total [Fintype B] (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (f g : A → B) :
    (∑ a, rest w f g a) = 1-overlap w f g := by
  simp only [rest, sum_sub_distrib, h1, linked, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [sum_comm (f := fun a b => part w f g b a), part_total hw]
  ring

variable [DecidableEq A]

theorem joint_pos (hw : ∀ a, 0 ≤ w a) (f g : A → B) (a b : A) :
    0 ≤ joint w f g a b := by
  unfold joint linked
  exact add_nonneg (div_nonneg (add_nonneg (part_pos hw _ _ _ _)
    (part_pos hw _ _ _ _)) (by norm_num)) (ite_nonneg (rest_pos hw f g a) le_rfl)

theorem joint_row (w : A → ℝ) (f g : A → B) (a : A) :
    (∑ b, joint w f g a b) = w a := by
  simp [joint, sum_add_distrib, rest]

theorem joint_symm (w : A → ℝ) (f g : A → B) (a b : A) :
    joint w f g a b = joint w f g b a := by
  by_cases h : a = b
  · rw [h]
  simp [joint, linked, h, Ne.symm h, add_comm]

def Related (f g : A → B) (a b : A) : Prop := f a = g b ∨ f b = g a

theorem unrelated {a b : A} (h : ¬ Related f g a b) :
    joint w f g a b = if a = b then rest w f g a else 0 := by
  have h1 : f a ≠ g b := fun e => h (.inl e)
  have h2 : f b ≠ g a := fun e => h (.inr e)
  simp [joint, linked, part, h1, h2]

def Independent (f g : A → B) (good : (G → A) → Prop) :=
  ∀ u v, good u → good v → (∀ i, u i = v i ∨ Related f g (u i) (v i)) →
    ∀ i, ¬ Related f g (u i) (v i)

def sample (w : A → ℝ) (u : G → A) := ∏ i, w (u i)

def pairWeight (w : A → ℝ) (f g : A → B) (u v : G → A) :=
  ∏ i, joint w f g (u i) (v i)

theorem pair_pos (hw : ∀ a, 0 ≤ w a) (f g : A → B) (u v : G → A) :
    0 ≤ pairWeight w f g u v := prod_nonneg fun _ _ => joint_pos hw _ _ _ _

theorem pair_symm (w : A → ℝ) (f g : A → B) (u v : G → A) :
    pairWeight w f g u v = pairWeight w f g v u :=
  prod_congr rfl fun _ _ => joint_symm _ _ _ _ _

variable [DecidableEq G]

theorem pair_row (w : A → ℝ) (f g : A → B) (u : G → A) :
    (∑ v, pairWeight w f g u v) = sample w u := by
  unfold pairWeight sample
  rw [← Fintype.prod_sum (fun i a => joint w f g (u i) a)]
  simp only [joint_row]

variable {good : (G → A) → Prop}

omit [DecidableEq G] in
private theorem good_pair (hw : ∀ a, 0 ≤ w a) (h : Independent f g good)
    (u v : G → A) (hu : good u) (hv : good v) :
    pairWeight w f g u v ≤ if u = v then sample (rest w f g) u else 0 := by
  by_cases hz : pairWeight w f g u v = 0
  · rw [hz]
    exact ite_nonneg (prod_nonneg fun _ _ => rest_pos hw _ _ _) le_rfl
  have hall (i : G) : u i = v i ∨ Related f g (u i) (v i) := by
    by_contra he
    have nu : u i ≠ v i := fun e => he (.inl e)
    have nr : ¬ Related f g (u i) (v i) := fun e => he (.inr e)
    exact hz (prod_eq_zero (mem_univ i) ((unrelated nr).trans (ite_eq_right nu)))
  have hrel := h u v hu hv hall
  have same : u = v := funext fun i => (hall i).resolve_right (hrel i)
  rw [ite_eq_left same]
  apply le_of_eq
  exact prod_congr rfl fun i _ => (unrelated (hrel i)).trans (ite_eq_left (congrFun same i))

theorem overlap_lower [Fintype B] (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (h : Independent f g good) :
    (1-(1-overlap w f g)^Fintype.card G)/2 ≤
      ∑ u ∈ univ.filter (fun u => ¬good u), sample w u := by
  let J := pairWeight (G := G) w f g
  let H := fun (u v : G → A) => if ¬good u then J u v else 0
  let M := ∑ u ∈ univ.filter (fun u => ¬good u), sample w u
  have hm : (∑ u, ∑ v, H u v) = M := by
    unfold M
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : good u
    · simp [H, hu]
    simp [H, hu, J, pair_row]
  have hm' : (∑ u, ∑ v, H v u) = M := by rw [sum_comm, hm]
  have full : (∑ u, ∑ v, J u v) = 1 := by
    simp only [J, pair_row, sample]
    rw [← Fintype.prod_sum (fun (_ : G) a => w a)]
    simp [h1]
  have rem : (∑ u : G → A, ∑ v, if u = v then sample (rest w f g) u else 0) =
      (1-overlap w f g)^Fintype.card G := by
    simp only [sum_ite_eq, mem_univ, ite_true, sample]
    rw [← Fintype.prod_sum (fun (_ : G) a => rest w f g a)]
    simp [rest_total hw h1]
  have point (u v : G → A) :
      J u v ≤ H u v + H v u + if u = v then sample (rest w f g) u else 0 := by
    have h0 : 0 ≤ (if u = v then sample (rest w f g) u else 0) :=
      ite_nonneg (prod_nonneg fun _ _ => rest_pos hw _ _ _) le_rfl
    have hs : J v u = J u v := pair_symm _ _ _ _ _
    by_cases hu : good u
    · by_cases hv : good v
      · simpa [H, hu, hv] using good_pair hw h u v hu hv
      simp only [H, hu, hv, not_true, not_false_eq_true, ite_true, ite_false, hs, zero_add]
      exact le_add_of_nonneg_right h0
    apply le_add_of_le_of_nonneg _ h0
    unfold H
    rw [ite_eq_left hu]
    exact le_add_of_nonneg_right (ite_nonneg (pair_pos hw _ _ _ _) le_rfl)
  have z := sum_le_sum (s := univ) (fun u _ =>
    sum_le_sum (s := univ) (fun v _ => point u v))
  simp only [sum_add_distrib, full, hm, hm', rem] at z
  change _ ≤ M
  linarith only [z]

end ContrastCoupling
end
end

section
noncomputable section
namespace ContrastOrder

open Finset
open scoped Classical

variable {A B : Type} [PartialOrder B] {s t : A → B}

def clash (s t : A → B) (a b : A) := t a ≤ s b ∨ t b ≤ s a

def linkedSet (s t : A → B) (K : Finset A) :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → clash s t a b

def crosses (s t : A → B) (f : B → Prop) (a : A) := ¬ f (s a) ∧ f (t a)

theorem separate (f : B → Prop) (hf : Monotone f) {a b : A}
    (ha : crosses s t f a) (hb : crosses s t f b) : ¬clash s t a b := by
  rintro (h | h)
  · exact hb.1 (hf h ha.2)
  exact ha.1 (hf h hb.2)

theorem separator {ok : A → Prop} (h : ∀ a b, ok a → ok b → ¬clash s t a b) :
    ∃ f : B → Prop, Monotone f ∧ ∀ a, ok a → crosses s t f a := by
  refine ⟨fun x => ∃ a, ok a ∧ t a ≤ x, ?_, ?_⟩
  · rintro x y hxy ⟨a, ha, hx⟩
    exact ⟨a, ha, hx.trans hxy⟩
  intro a ha
  refine ⟨?_, a, ha, le_rfl⟩
  rintro ⟨b, hb, he⟩
  exact h b a hb ha (.inl he)

variable [Fintype A] [Fintype B]

def cutMass (s t : A → B) (w : A → ℝ) (f : B → Prop) :=
  ∑ a ∈ univ.filter (crosses s t f), w a

def tests (B : Type) [Fintype B] [PartialOrder B] : Finset (B → Prop) :=
  univ.filter Monotone

theorem tests_nonempty (B : Type) [Fintype B] [PartialOrder B] : (tests B).Nonempty :=
  ⟨fun _ => False, mem_filter.mpr ⟨mem_univ _, fun _ _ _ h => h⟩⟩

def optimum (s t : A → B) (w : A → ℝ) :=
  (tests B).sup' (tests_nonempty B) (cutMass s t w)

theorem cut_le (s t : A → B) (w : A → ℝ) {f : B → Prop} (hf : Monotone f) :
    cutMass s t w f ≤ optimum s t w :=
  le_sup' (cutMass s t w) (mem_filter.mpr ⟨mem_univ _, hf⟩)

theorem attain (s t : A → B) (w : A → ℝ) :
    ∃ f : B → Prop, Monotone f ∧ optimum s t w = cutMass s t w f := by
  obtain ⟨f, hf, he⟩ := exists_mem_eq_sup' (tests_nonempty B) (cutMass s t w)
  exact ⟨f, (mem_filter.mp hf).2, he⟩

theorem optimum_nonneg (s t : A → B) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    0 ≤ optimum s t w := by
  obtain ⟨_, _, h⟩ := attain s t w
  rw [h]
  exact sum_nonneg fun a _ => hw a

theorem layer (hst : ∀ a, s a ≤ t a) (w : A → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (H : B → ℝ) (hm : Monotone H) (h0 : ∀ b, 0 ≤ H b) (hK : ∀ b, H b ≤ K) :
    ∑ a, w a * (H (t a) - H (s a)) ≤ K * optimum s t w := by
  let U := univ.filter (fun b => 0 < H b)
  by_cases pos : U.Nonempty
  · obtain ⟨b, hb, small⟩ := exists_min_image U H pos
    have hb' := (mem_filter.mp hb).2
    let F := fun x => 0 < H x
    let R := fun x => max 0 (H x - H b)
    have mf : Monotone F := fun _ _ he h => lt_of_lt_of_le h (hm he)
    have mr : Monotone R := fun _ _ he => max_le_max le_rfl (sub_le_sub (hm he) le_rfl)
    have hbK : 0 ≤ K - H b := sub_nonneg.mpr (hK b)
    have lower (x) : 0 ≤ R x := le_max_left _ _
    have upper (x) : R x ≤ K - H b := max_le hbK (sub_le_sub (hK x) le_rfl)
    have dec : (univ.filter (fun b => 0 < R b)).card < U.card := by
      apply card_lt_card
      have sub : univ.filter (fun b => 0 < R b) ⊆ U := by
        intro y hy
        have e := (mem_filter.mp hy).2
        change 0 < max 0 (H y - H b) at e
        exact mem_filter.mpr ⟨mem_univ _, hb'.trans (sub_pos.mp (lt_max_iff.mp e |>.resolve_left (lt_irrefl _)))⟩
      exact (ssubset_iff_of_subset sub).mpr ⟨b, hb, by simp [R]⟩
    have ih := layer hst w hbK R mr lower upper
    have eq (x : B) : H x = R x + if F x then H b else 0 := by
      by_cases hx : 0 < H x
      · have le := small x (mem_filter.mpr ⟨mem_univ _, hx⟩)
        rw [ite_eq_left (show F x from hx)]
        unfold R
        rw [max_eq_right (sub_nonneg.mpr le), sub_add_cancel]
      have he : H x = 0 := le_antisymm (le_of_not_gt hx) (h0 x)
      rw [ite_eq_right (show ¬ F x from hx), add_zero]
      exact le_antisymm (he.le.trans (lower x)) (max_le (h0 x) (sub_le_self _ hb'.le))
    have each (a) : w a * (H (t a) - H (s a)) =
        w a * (R (t a) - R (s a)) + H b * (if crosses s t F a then w a else 0) := by
      have step := mf (hst a)
      conv_lhs => rw [eq (t a), eq (s a)]
      by_cases l : F (s a)
      · simp only [crosses, l, step l, not_true_eq_false, false_and, ite_false, ite_true]
        ring
      by_cases r : F (t a) <;> simp [crosses, l, r]
      ring
    simp only [each, sum_add_distrib, ← mul_sum, ← sum_filter]
    have bound := mul_le_mul_of_nonneg_left (cut_le s t w mf) hb'.le
    unfold cutMass at bound
    linarith only [ih, bound]
  have hz (b) : H b = 0 :=
    le_antisymm (le_of_not_gt fun h => pos ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩) (h0 b)
  have base : Monotone (fun _ : B => False) := fun _ _ _ h => h
  have h := cut_le s t w base
  have eq0 : cutMass s t w (fun _ => False) = 0 :=
    sum_eq_zero (fun _ ha => ((mem_filter.mp ha).2.2).elim)
  rw [eq0] at h
  simpa only [hz, sub_self, mul_zero, sum_const_zero] using mul_nonneg hk h
termination_by (univ.filter (fun b => 0 < H b)).card
decreasing_by exact dec

theorem chain_bound (hst : ∀ a, s a ≤ t a) {w r : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    {K : ℝ} (hk : 0 ≤ K) (collapse : ∀ a, t a ≤ s a → r a = 0)
    (cap : ∀ C, linkedSet s t C → ∑ a ∈ C, r a ≤ K) :
    ∑ a, w a * r a ≤ K * optimum s t w := by
  let Q (b : B) := univ.filter (fun C : Finset A => linkedSet s t C ∧ ∀ a ∈ C, t a ≤ b)
  have ex (b : B) : (Q b).Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [linkedSet]⟩⟩
  let value (C : Finset A) := ∑ a ∈ C, r a
  let H (b : B) := (Q b).sup' (ex b) value
  have zero (b) : 0 ≤ H b := by
    have e : ∅ ∈ Q b := mem_filter.mpr ⟨mem_univ _, by simp [linkedSet]⟩
    exact (show 0 ≤ value ∅ by simp [value]).trans (le_sup' value e)
  have top (b) : H b ≤ K :=
    sup'_le _ _ (fun C hC => cap C (mem_filter.mp hC).2.1)
  have inc : Monotone H := by
    intro b c he
    apply sup'_le
    intro C hC
    obtain ⟨l, h⟩ := (mem_filter.mp hC).2
    exact le_sup' value (mem_filter.mpr ⟨mem_univ C, l, fun a ha => (h a ha).trans he⟩)
  refine le_trans (sum_le_sum ?_) (layer hst w hk H inc zero top)
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  by_cases eq : t a ≤ s a
  · rw [collapse a eq]
    exact sub_nonneg.mpr (inc (hst a))
  obtain ⟨C, hC, hc⟩ := exists_mem_eq_sup' (ex (s a)) value
  obtain ⟨lc, tc⟩ := (mem_filter.mp hC).2
  have out : a ∉ C := fun ha => eq (tc a ha)
  have bigger : insert a C ∈ Q (t a) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro u hu v hv ne
      rcases mem_insert.mp hu with rfl | gu <;> rcases mem_insert.mp hv with rfl | gv
      · exact (ne rfl).elim
      · exact .inr (tc v gv)
      · exact .inl (tc u gu)
      exact lc u gu v gv ne
    intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact le_rfl
    exact (tc u h).trans (hst a)
  refine le_sub_iff_add_le.mpr ?_
  have hi : value (insert a C) ≤ H (t a) := le_sup' value bigger
  rw [show H (s a) = value C from hc]
  simpa only [value, sum_insert out] using hi

end ContrastOrder
end
end

section
noncomputable section
namespace ContrastTensor

open Finset ContrastOrder
open scoped Classical

variable {A B G : Type} [PartialOrder B] {s t : A → B}

def compatible (s t : A → B) (ok : (G → A) → Prop) : Prop :=
  ∀ x y, ok x → ok y → (∀ i, x i = y i ∨ clash s t (x i) (y i)) →
    ∀ i, ¬clash s t (x i) (y i)

variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq G]

def score (w : G → A → ℝ) (ok : (G → A) → Prop) :=
  ∑ x, if ok x then ∏ i, w i (x i) else 0

theorem score_pos {w : G → A → ℝ} (hw : ∀ i a, 0 ≤ w i a) (ok : (G → A) → Prop) :
    0 ≤ score w ok :=
  sum_nonneg fun _ _ => ite_nonneg (prod_nonneg fun i _ => hw i _) le_rfl

theorem score_mono {w : G → A → ℝ} (hw : ∀ i a, 0 ≤ w i a)
    {P Q : (G → A) → Prop} (h : ∀ x, P x → Q x) : score w P ≤ score w Q := by
  apply sum_le_sum
  intro x _
  by_cases hx : P x
  · rw [ite_eq_left hx, ite_eq_left (h x hx)]
  rw [ite_eq_right hx]
  exact ite_nonneg (prod_nonneg fun i _ => hw i _) le_rfl

variable {n : ℕ}

def put (a : A) (x : Fin n → A) : Fin (n+1) → A := Fin.cons a x

theorem split (w : Fin (n+1) → A → ℝ) (ok : (Fin (n+1) → A) → Prop) :
    score w ok = ∑ a, w 0 a * score (fun i : Fin n => w i.succ) (fun x => ok (put a x)) := by
  unfold score
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => A), Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro a _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro x _
  change (if ok (put a x) then ∏ i, w i (put a x i) else 0) = _
  rw [Fin.prod_univ_succ]
  simp only [put, Fin.cons_zero, Fin.cons_succ, mul_ite, mul_zero]

omit [Fintype A] [Fintype B] in
private theorem join_condition {ok : (Fin (n+1) → A) → Prop} (ho : compatible s t ok)
    {a b : A} {x y : Fin n → A} (ha : ok (put a x)) (hb : ok (put b y))
    (head : a = b ∨ clash s t a b)
    (tail : ∀ i, x i = y i ∨ clash s t (x i) (y i)) :
    ¬clash s t a b ∧ ∀ i, ¬clash s t (x i) (y i) := by
  have e := ho _ _ ha hb (by
    intro i
    cases i using Fin.cases with
    | zero => simpa only [put, Fin.cons_zero] using head
    | succ i => simpa only [put, Fin.cons_succ] using tail i)
  constructor
  · simpa only [put, Fin.cons_zero] using e 0
  intro i
  simpa only [put, Fin.cons_succ] using e i.succ

omit [Fintype B] in
private theorem on_chain {ok : (Fin (n+1) → A) → Prop}
    (ho : compatible s t ok) {K : Finset A} (hk : linkedSet s t K) (v : Fin n → A → ℝ) :
    ∃ p : (Fin n → A) → Prop, compatible s t p ∧
    ∑ a ∈ K, score v (fun x => ok (put a x)) = score v p := by
  let p := fun x => ∃ a ∈ K, ok (put a x)
  have head (a : A) (ha : a ∈ K) (b : A) (hb : b ∈ K) : a = b ∨ clash s t a b :=
    or_iff_not_imp_left.mpr (hk a ha b hb)
  refine ⟨p, ?_, ?_⟩
  · rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ hxy
    exact (join_condition ho hx hy (head a ha b hb) hxy).2
  unfold score
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  by_cases e : p x
  · rw [ite_eq_left e]
    obtain ⟨a, ha, he⟩ := e
    rw [sum_eq_single_of_mem a ha, ite_eq_left he]
    intro b hb ne
    have hc := hk b hb a ha ne
    exact ite_eq_right fun h =>
      (join_condition ho h he (.inr hc) (fun _ => .inl rfl)).1 hc
  rw [ite_eq_right e]
  exact sum_eq_zero (fun a ha => ite_eq_right fun h => e ⟨a, ha, h⟩)

private theorem boxes_fin (hst : ∀ a, s a ≤ t a) (w : Fin n → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (ok : (Fin n → A) → Prop) (ho : compatible s t ok) :
    score w ok ≤ ∏ i, optimum s t (w i) := by
  induction n with
  | zero =>
    have h : score w (fun _ => True) = 1 := by simp [score]
    rw [show ∏ i, optimum s t (w i) = 1 by simp, ← h]
    exact score_mono hw (fun _ _ => trivial)
  | succ n ih =>
    rw [split, Fin.prod_univ_succ, mul_comm]
    let v : Fin n → A → ℝ := fun i => w i.succ
    have hv (i a) : 0 ≤ v i a := hw _ _
    refine chain_bound hst (hw 0) (prod_nonneg fun i _ => optimum_nonneg _ _ (hv i)) ?_ ?_
    · intro a he
      apply sum_eq_zero
      intro x _
      refine ite_eq_right ?_
      intro h
      exact (join_condition ho h h (.inl rfl) (fun _ => .inl rfl)).1 (.inl he)
    intro C hc
    obtain ⟨p, hp, h⟩ := on_chain ho hc v
    exact h.le.trans (ih v hv p hp)

theorem boxes (hst : ∀ a, s a ≤ t a) (w : G → A → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (ok : (G → A) → Prop) (ho : compatible s t ok) :
    score w ok ≤ ∏ i, optimum s t (w i) := by
  let e := Fintype.equivFin G
  let E := e.symm.arrowCongr (Equiv.refl A)
  let v := fun i => w (e.symm i)
  have hv (i a) : 0 ≤ v i a := hw _ _
  have eq : score w ok = score v (fun z => ok (E z)) := by
    unfold score
    rw [← E.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    have mul : ∏ i, w i (E z i) = ∏ i, v i (z i) :=
      Fintype.prod_equiv e _ _ (fun i => by simp [E, v])
    rw [mul]
  rw [eq, ← e.symm.prod_comp (fun i => optimum s t (w i))]
  refine boxes_fin hst v hv _ ?_
  intro x y hx hy hxy i
  have h := ho _ _ hx hy (fun j => hxy (e j)) (e.symm i)
  simpa only [E, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply] using h

omit [PartialOrder B] [Fintype B] in

theorem product_score (s t : A → B) (w : G → A → ℝ) (f : G → B → Prop) :
    score w (fun x => ∀ i, crosses s t (f i) (x i)) = ∏ i, cutMass s t (w i) (f i) := by
  unfold score cutMass
  simp only [sum_filter]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, crosses s t (f i) (x i)
  · rw [ite_eq_left h]
    exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

end ContrastTensor
end
end

section
noncomputable section
namespace ContrastAtoms

open Finset Real ContrastSigns ContrastTensor
open scoped Classical

def tag (x : ℤ) : Label :=
  if 0 < x then some true else if x < 0 then some false else none

def cost (a b x : ℝ) := if 0 ≤ x then a*x else -b*x

def price (p b : ℝ) := -Real.log (p / (1-b))

def atom (p b : ℝ) (t : ℤ) :=
  (1-p-b) * exp (-cost (price p b) (price b p) t)

variable {p b : ℝ}

theorem positive (hp : 0 < p) (hg : 0 < 1-p-b) : 0 < price p b :=
  neg_pos.mpr (Real.log_neg (div_pos hp (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)))

theorem atom_pos (hg : 0 < 1-p-b) (t : ℤ) : 0 < atom p b t :=
  mul_pos hg (exp_pos _)

private theorem tail (hp : 0 < p) (hg : 0 < 1-p-b) :
    HasSum (fun n : ℕ => (1-p-b)*exp (-(price p b*((n : ℝ)+1)))) p := by
  have hd : 0 < 1-b := by linarith
  let q := p/(1-b)
  have hq : 0 < q := div_pos hp hd
  have h1 : q < 1 := (div_lt_one hd).mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one hq.le h1).mul_left ((1-p-b)*q)
  have e : (1-p-b)*q*(1-q)⁻¹ = p := by
    rw [← div_eq_mul_inv, div_eq_iff (sub_pos.mpr h1).ne']
    unfold q
    field_simp
    ring
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [show -(price p b*((n : ℝ)+1)) = Real.log q+(n : ℝ)*Real.log q by
    unfold price q; ring, exp_add, exp_nat_mul, exp_log hq, mul_assoc]

private theorem up (hp : 0 < p) (hg : 0 < 1-p-b) :
    HasSum (fun n : ℕ => atom p b (↑n+1)) p := by
  refine (tail hp hg).congr_fun fun n => ?_
  simp [atom, cost, show (0 : ℝ) ≤ n+1 by positivity]

private theorem down (hb : 0 < b) (hg : 0 < 1-p-b) :
    HasSum (fun n : ℕ => atom p b (-(↑n+1))) b := by
  refine (tail hb (show 0 < 1-b-p by linarith)).congr_fun fun n => ?_
  simp only [atom, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, cost]
  rw [ite_eq_right (show ¬(0 : ℝ) ≤ -((n : ℝ)+1) from not_le.mpr (neg_lt_zero.mpr (by positivity))),
    neg_mul_neg, show 1-p-b = 1-b-p by ring]

theorem marginal (hp : 0 < p) (hb : 0 < b) (hg : 0 < 1-p-b) (s : Label) :
    HasSum (fun t => if tag t = s then atom p b t else 0) (law p b s) := by
  let f (t : ℤ) := if tag t = s then atom p b t else 0
  have pos : HasSum (fun n : ℕ => f ↑n) ((if some true = s then p else 0) + f 0) := by
    have h : HasSum (fun n : ℕ => f ↑(n+1)) (if some true = s then p else 0) := by
      by_cases e : some true = s
      · rw [ite_eq_left e]
        refine (up hp hg).congr_fun fun n => ?_
        simp [f, tag, e]
      simpa only [f, tag, Nat.cast_add, Nat.cast_one, show ∀ n : ℕ, (0 : ℤ) < n+1 by
        intro n; omega, ite_true, ite_eq_right e] using (hasSum_zero (β := ℕ) (α := ℝ))
    simpa only [sum_range_one, Nat.cast_zero] using
      (hasSum_nat_add_iff (f := fun n : ℕ => f ↑n) 1).mp h
  have neg : HasSum (fun n : ℕ => f (-(↑n+1))) (if some false = s then b else 0) := by
    have he (n : ℕ) : tag (-(↑n+1)) = some false := by
      unfold tag
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    by_cases e : some false = s
    · rw [ite_eq_left e]
      refine (down hb hg).congr_fun fun n => ?_
      simp only [f, he, ite_eq_left e]
    rw [ite_eq_right e]
    refine hasSum_zero.congr_fun fun n => ?_
    simp only [f, he, ite_eq_right e]
  have mid : f 0 = if none = s then 1-p-b else 0 := by simp [f, tag, atom, cost]
  have eq : (if some true = s then p else 0) + f 0 +
      (if some false = s then b else 0) = law p b s := by
    rw [mid]
    clear neg pos mid f
    rcases s with _ | (_ | _) <;> simp [law]
  rw [← eq]
  refine (pos.int_rec neg).congr_fun ?_
  intro x
  cases x <;> rfl

variable {n : ℕ}

theorem product {A : Type} (w : Fin n → A → ℝ) (u : Fin n → ℝ)
    (hw : ∀ i t, 0 ≤ w i t) (hs : ∀ i, HasSum (w i) (u i)) :
    HasSum (fun x : Fin n → A => ∏ i, w i (x i)) (∏ i, u i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let v (x : Fin n → A) := ∏ i : Fin n, w i.succ (x i)
    have h : HasSum v (∏ i : Fin n, u i.succ) :=
      ih (fun i => w i.succ) (fun i => u i.succ) (fun i t => hw _ _) (fun i => hs _)
    have h1 : Summable (fun a => ‖w 0 a‖) := by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hw _ _)]
      exact (hs 0).summable
    have h2 : Summable (fun x => ‖v x‖) := by
      have hv (x) : 0 ≤ v x := prod_nonneg fun _ _ => hw _ _
      simp only [Real.norm_eq_abs, abs_of_nonneg (hv _)]
      exact h.summable
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => A).hasSum_iff, Fin.prod_univ_succ]
    refine ((hs 0).mul h (summable_mul_of_summable_norm h1 h2)).congr_fun ?_
    rintro ⟨a,x⟩
    change (∏ i, w i (put a x i)) = _
    rw [Fin.prod_univ_succ]
    simp only [put, Fin.cons_zero, Fin.cons_succ, v]

def mass (p b : Fin n → ℝ) (x : Fin n → ℤ) := ∏ i, atom (p i) (b i) (x i)

def chance (p b : Fin n → ℝ) (ok : (Fin n → Label) → Prop) :=
  score (fun i => law (p i) (b i)) ok

variable {P B : Fin n → ℝ}

theorem mass_pos (hg : ∀ i, 0 < 1-P i-B i) (x : Fin n → ℤ) : 0 < mass P B x :=
  prod_pos fun i _ => atom_pos (hg i) _

theorem single (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i) (hg : ∀ i, 0 < 1-P i-B i)
    (z : Fin n → Label) :
    HasSum (fun x => if tag ∘ x = z then mass P B x else 0) (∏ i, law (P i) (B i) (z i)) := by
  refine (product (fun i t => if tag t = z i then atom (P i) (B i) t else 0)
    (fun i => law (P i) (B i) (z i)) (fun i _ => ite_nonneg (atom_pos (hg i) _).le le_rfl)
    (fun i => marginal (hp i) (hb i) (hg i) _)).congr_fun ?_
  intro x
  by_cases he : tag ∘ x = z
  · rw [ite_eq_left he]
    exact prod_congr rfl fun i _ => (ite_eq_left (congrFun he i : tag (x i) = z i)).symm
  rw [ite_eq_right he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  exact (prod_eq_zero (mem_univ i) (ite_eq_right (show tag (x i) ≠ z i from hi))).symm

theorem lift (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i) (hg : ∀ i, 0 < 1-P i-B i)
    (ok : (Fin n → Label) → Prop) :
    HasSum (fun x : {x : Fin n → ℤ // ok (tag ∘ x)} => mass P B x.val) (chance P B ok) := by
  let s : Set (Fin n → ℤ) := {x | ok (tag ∘ x)}
  change HasSum (mass P B ∘ (Subtype.val : s → _)) _
  rw [hasSum_subtype_iff_indicator]
  unfold chance score
  rw [← sum_filter]
  refine (hasSum_sum (f := fun z x => if tag ∘ x = z then mass P B x else 0)
    (fun z _ => single hp hb hg z)).congr_fun fun x => ?_
  rw [sum_ite_eq]
  simp only [s, Set.indicator, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]

theorem total (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i) (hg : ∀ i, 0 < 1-P i-B i) :
    HasSum (mass P B) 1 := by
  have h (i) : HasSum (atom (P i) (B i)) 1 := by
    rw [← law_one (P i) (B i)]
    refine (hasSum_sum (f := fun z t => if tag t = z then atom (P i) (B i) t else 0)
      (fun z _ => marginal (hp i) (hb i) (hg i) z)).congr_fun fun t => ?_
    simp
  have hh := product (fun i => atom (P i) (B i)) (fun i => 1)
    (fun i t => (atom_pos (hg i) t).le) h
  rw [prod_const_one] at hh
  exact hh

end ContrastAtoms
end
end

section
noncomputable section
namespace ContrastDescent

open Finset Filter ContrastAtoms ContrastSigns
open scoped Classical

variable {X C : Type}

theorem improve {f : X → ℝ} (hf : Summable f) (hpos : ∀ x, 0 < f x)
    (code : X → C) (tie : X → ℝ) (ok : X → Prop)
    (step : ∀ x, ¬ok x → ∃ y, code y = code x ∧
      (f x < f y ∨ (f x = f y ∧ tie x < tie y))) (x : X) :
    ∃ y, ok y ∧ code y = code x ∧ f x ≤ f y := by
  have hfin : {y | ¬f y < f x}.Finite :=
    eventually_cofinite.mp (hf.tendsto_cofinite_zero.eventually (gt_mem_nhds (hpos x)))
  let S := hfin.toFinset.filter (fun y => code y = code x)
  have hs (y) : y ∈ S ↔ f x ≤ f y ∧ code y = code x := by
    simp [S, not_lt]
  obtain ⟨v,hv,hm⟩ := exists_max_image S f ⟨x,(hs x).mpr ⟨le_rfl,rfl⟩⟩
  obtain ⟨y,hy,hymax⟩ := exists_max_image (S.filter fun t => f t = f v)
    tie ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  obtain ⟨hle,hcode⟩ := (hs y).mp hy'
  refine ⟨y,?_,hcode,hle⟩
  by_contra bad
  obtain ⟨z,hz,h⟩ := step y bad
  have hz' : z ∈ S := (hs z).mpr
    ⟨hle.trans (h.elim LT.lt.le (fun e => e.1.le)), hz.trans hcode⟩
  rcases h with h | ⟨h,h'⟩
  · exact h.not_ge ((hm z hz').trans he.ge)
  exact h'.not_ge (hymax z (mem_filter.mpr ⟨hz',h.symm.trans he⟩))

theorem bound {f : X → ℝ} (hf : Summable f) (hpos : ∀ x, 0 < f x)
    (code : X → C) (tie : X → ℝ) (ok good : X → Prop)
    (step : ∀ x, ¬ok x → ∃ y, code y = code x ∧
      (f x < f y ∨ (f x = f y ∧ tie x < tie y)))
    (sep : ∀ x y, good x → good y → code x = code y → x = y)
    {s t : ℝ} (hs : HasSum (fun x : {x // good x} => f x.val) s)
    (ht : HasSum (fun x : {x // ok x} => f x.val) t) :
    s ≤ t := by
  choose g hg hcode hle using improve hf hpos code tie ok step
  let e (x : {x // good x}) : {x // ok x} := ⟨g x, hg x⟩
  have hinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply sep _ _ x.property y.property
    exact (hcode x).symm.trans ((congrArg code (congrArg Subtype.val h)).trans (hcode y))
  rw [← hs.tsum_eq, ← ht.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj e hinj (fun _ _ => (hpos _).le) (fun x => hle x)
    hs.summable ht.summable

def change (a b : ℝ) (s : Label) (d : ℝ) :=
  match s with
  | some true => a*d
  | some false => -b*d
  | none => cost a b d

theorem unit_change (a b : ℝ) (x d : ℤ) (h : -1 ≤ d ∧ d ≤ 1) :
    cost a b ↑(x+d) - cost a b ↑x = change a b (tag x) d := by
  have hc : ∀ t : ℤ, t ≤ 0 → cost a b t = -b*(t : ℝ) := by
    intro t ht
    rcases eq_or_lt_of_le ht with ht | ht
    · simp [ht, cost]
    exact ite_eq_right (not_le.mpr (Int.cast_lt_zero.mpr ht))
  have hp : ∀ t : ℤ, 0 ≤ t → cost a b t = a*(t : ℝ) := fun t ht =>
    ite_eq_left (by exact_mod_cast ht)
  rcases lt_trichotomy x 0 with e | e | e
  · rw [hc x e.le, hc (x+d) (by omega)]
    simp only [tag, ite_eq_right e.not_gt, ite_eq_left e, change, Int.cast_add]
    ring
  · simp [e, tag, change, show cost a b 0 = 0 by simp [cost]]
  rw [hp x e.le, hp (x+d) (by omega)]
  simp only [tag, ite_eq_left e, change, Int.cast_add]
  ring

variable {n : ℕ}

def shift (a b : Fin n → ℝ) (z : Fin n → Label) (v : Fin n → ℝ) :=
  ∑ i, change (a i) (b i) (z i) (v i)

def line (c v : Fin n → ℝ) := ∑ i, c i * v i

def cast (x : Fin n → ℤ) := fun i => (x i : ℝ)

def first (a b : Fin n → ℝ) (x : Fin n → ℤ) :=
  ∑ i, cost (a i) (b i) (x i)

def accept (D : Set (Fin n → ℤ)) (a b c : Fin n → ℝ) (z : Fin n → Label) :=
  ∀ d ∈ D, 0 < shift a b z (cast d) ∨
    (shift a b z (cast d) = 0 ∧ 0 < line c (cast d))

theorem ratio (P B : Fin n → ℝ) (x : Fin n → ℤ) :
    mass P B x = (∏ i, (1-P i-B i)) *
      Real.exp (-first (fun i => price (P i) (B i)) (fun i => price (B i) (P i)) x) := by
  unfold first mass atom
  rw [← sum_neg_distrib, Real.exp_sum, prod_mul_distrib]

theorem increments (a b c : Fin n → ℝ) (x d : Fin n → ℤ) (hd : ∀ i, -1 ≤ d i ∧ d i ≤ 1) :
    first a b (x+d) - first a b x = shift a b (tag ∘ x) (cast d) ∧
    line c (cast (x+d)) = line c (cast x)+line c (cast d) := by
  constructor
  · unfold first
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => unit_change _ _ _ _ (hd i)
  simp only [line, cast, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]

theorem advance (P B c : Fin n → ℝ)
    (hg : ∀ i, 0 < 1-P i-B i) (D : Set (Fin n → ℤ))
    (hd : ∀ d ∈ D, ∀ i, -1 ≤ d i ∧ d i ≤ 1)
    (hc : ∀ d ∈ D, line c (cast d) ≠ 0)
    (code : (Fin n → ℤ) → C) (hcode : ∀ x d, d ∈ D → code (x+d) = code x) :
    ∀ x, ¬accept D (fun i => price (P i) (B i)) (fun i => price (B i) (P i)) c (tag ∘ x) →
      ∃ y, code y = code x ∧ (mass P B x < mass P B y ∨
        (mass P B x = mass P B y ∧ -line c (cast x) < -line c (cast y))) := by
  let a i := price (P i) (B i)
  let b i := price (B i) (P i)
  intro x h
  change ¬accept D a b c (tag ∘ x) at h
  unfold accept at h
  obtain ⟨d,h⟩ := not_forall.mp h
  obtain ⟨hd',he⟩ := not_imp.mp h
  refine ⟨x+d,hcode _ _ hd',?_⟩
  have hpos : 0 < ∏ i, (1-P i-B i) := prod_pos (fun i _ => hg i)
  obtain ⟨ef,el⟩ := increments a b c x d (hd d hd')
  rw [ratio, ratio]
  change (∏ i, (1-P i-B i)) * Real.exp (-first a b x) <
    (∏ i, (1-P i-B i)) * Real.exp (-first a b (x+d)) ∨
    ((∏ i, (1-P i-B i)) * Real.exp (-first a b x) =
    (∏ i, (1-P i-B i)) * Real.exp (-first a b (x+d)) ∧ _)
  rcases lt_trichotomy (shift a b (tag ∘ x) (cast d)) 0 with e | e | e
  · exact Or.inl (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg (sub_neg.mp (ef.trans_lt e)))) hpos)
  · have hn := (lt_or_gt_of_ne (hc d hd')).resolve_right (fun h' => he (Or.inr ⟨e,h'⟩))
    right
    rw [sub_eq_zero.mp (ef.trans e), el]
    exact ⟨rfl, neg_lt_neg (add_lt_of_neg_right _ hn)⟩
  exact (he (Or.inl e)).elim

theorem optimal_bound (P B c : Fin n → ℝ) (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i)
    (hg : ∀ i, 0 < 1-P i-B i) (D : Set (Fin n → ℤ))
    (hd : ∀ d ∈ D, ∀ i, -1 ≤ d i ∧ d i ≤ 1)
    (hc : ∀ d ∈ D, line c (cast d) ≠ 0)
    (code : (Fin n → ℤ) → C) (hcode : ∀ x d, d ∈ D → code (x+d) = code x)
    (ok : (Fin n → Label) → Prop)
    (sep : ∀ x y, ok (tag ∘ x) → ok (tag ∘ y) → code x = code y → x = y) :
    chance P B ok ≤ chance P B (accept D
      (fun i => price (P i) (B i)) (fun i => price (B i) (P i)) c) := by
  let a i := price (P i) (B i)
  let b i := price (B i) (P i)
  refine bound (total hp hb hg).summable (mass_pos hg) code
    (fun x => -line c (cast x)) (fun x => accept D a b c (tag ∘ x)) (fun x => ok (tag ∘ x))
    (advance P B c hg D hd hc code hcode) sep
    (lift hp hb hg ok) (lift hp hb hg (accept D a b c))

end ContrastDescent
end
end

section
noncomputable section
namespace ContrastRegular

open Finset ContrastSigns ContrastAtoms ContrastDescent
open scoped Classical

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

def allow : Label → ℝ → Prop
  | none => fun t => t = 0
  | some true => fun t => 0 ≤ t
  | some false => fun t => t ≤ 0

def follows (s : Fin n → Label) (x : Vec n) := ∀ i, allow (s i) (x i)

def agrees (t d : ℝ) := d = 0 ∨ (d = 1 ∧ 0 < t) ∨ (d = -1 ∧ t < 0)

structure Regular (U : Submodule ℝ (Vec n)) (D : Set (Fin n → ℤ)) : Prop where
  unit : ∀ d ∈ D, ∀ i, -1 ≤ d i ∧ d i ≤ 1
  inside : ∀ d ∈ D, cast d ∈ U
  symm : ∀ d ∈ D, -d ∈ D
  witness : ∀ v ∈ U, v ≠ 0 → ∃ d ∈ D, ∀ i, agrees (v i) (cast d i)

private theorem opposite {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s t : Label} (hs : allow s u) (ht : allow t v) (h : u < v) :
    change a b s 1 + change a b t (-1) ≤ 0 := by
  rcases s with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    norm_num [allow, change, cost] at * <;> linarith

theorem two_sides {a b u v d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s t : Label} (hs : allow s u) (ht : allow t v) (h : agrees (v-u) d) :
    change a b s d + change a b t (-d) ≤ 0 := by
  rcases h with rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases s with _ | (_ | _) <;> rcases t with _ | (_ | _) <;> simp [change, cost]
  · exact opposite ha hb hs ht (sub_pos.mp h)
  rw [neg_neg, add_comm]
  exact opposite ha hb ht hs (sub_neg.mp h)

variable {U : Submodule ℝ (Vec n)} {D : Set (Fin n → ℤ)} {a b c : Vec n}

theorem unique (reg : Regular U D) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {s t : Fin n → Label} (hs : accept D a b c s) (ht : accept D a b c t)
    {x y : Vec n} (hx : follows s x) (hy : follows t y) (hxy : y-x ∈ U) : x = y := by
  by_contra hne
  obtain ⟨d,hd,h⟩ := reg.witness _ hxy (sub_ne_zero.mpr (Ne.symm hne))
  have sum : shift a b s (cast d) + shift a b t (cast (-d)) ≤ 0 := by
    unfold shift
    rw [← sum_add_distrib]
    refine sum_nonpos fun i _ => ?_
    have ne : cast (-d) i = -cast d i := by simp [ContrastDescent.cast]
    rw [ne]
    exact two_sides (ha i) (hb i) (hx i) (hy i) (h i)
  have neg : line c (cast (-d)) = -line c (cast d) := by
    simp [line, ContrastDescent.cast, sum_neg_distrib]
  rcases hs d hd with h1 | ⟨h1,h2⟩ <;>
    rcases ht (-d) (reg.symm d hd) with h3 | ⟨h3,h4⟩ <;> linarith

def succeeds (U : Submodule ℝ (Vec n)) (f : Vec n → Vec n) (s : Fin n → Label) :=
  ∀ x, follows s x → ∀ v ∈ U, f (v+x) = x

def candidates (U : Submodule ℝ (Vec n)) (D : Set (Fin n → ℤ)) (a b c y x : Vec n) :=
  y-x ∈ U ∧ ∃ s, accept D a b c s ∧ follows s x

def decode (U : Submodule ℝ (Vec n)) (D : Set (Fin n → ℤ)) (a b c y : Vec n) :=
  if h : ∃ x, candidates U D a b c y x then h.choose else 0

theorem reaches (reg : Regular U D) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {s : Fin n → Label} (hs : accept D a b c s) :
    succeeds U (decode U D a b c) s := by
  intro x hx v hv
  have e : ∃ y, candidates U D a b c (v+x) y :=
    ⟨x,by simpa using hv, s,hs,hx⟩
  unfold decode
  rw [dite_eq_left e]
  obtain ⟨he,t,ht,hy⟩ := e.choose_spec
  refine unique reg ha hb ht hs hy hx ?_
  rw [show x-e.choose = (v+x-e.choose)-v by abel]
  exact U.sub_mem he hv

def observations (U : Submodule ℝ (Vec n)) (x : Fin n → ℤ) : Set (Vec n) :=
  {y | y-cast x ∈ U}

theorem same (reg : Regular U D) (x d : Fin n → ℤ) (hd : d ∈ D) :
    observations U (x+d) = observations U x := by
  have he : cast (x+d) = cast x + cast d := by ext i; simp [ContrastDescent.cast]
  ext y
  change y-cast (x+d) ∈ U ↔ y-cast x ∈ U
  rw [he, ← sub_sub]
  exact U.sub_mem_iff_left (reg.inside d hd)

def strict (U : Submodule ℝ (Vec n)) (f : Vec n → Vec n) (s : Fin n → Label) :=
  ∀ x : Fin n → ℤ, tag ∘ x = s → ∀ v ∈ U, f (v+cast x) = cast x

theorem separate (f : Vec n → Vec n) (x y : Fin n → ℤ)
    (hx : strict U f (tag ∘ x)) (hy : strict U f (tag ∘ y))
    (h : observations U x = observations U y) : x = y := by
  have e : cast x - cast y ∈ U := by
    change cast x ∈ observations U y
    rw [← h]
    change cast x - cast x ∈ U
    rw [sub_self]
    exact U.zero_mem
  have eq := hy y rfl _ e
  rw [sub_add_cancel] at eq
  have base := hx x rfl _ (U.zero_mem)
  rw [zero_add] at base
  ext i
  have v := congrFun (base.symm.trans eq) i
  exact Int.cast_injective (α := ℝ) v

theorem weaken (f : Vec n → Vec n) {s : Fin n → Label} (h : succeeds U f s) : strict U f s := by
  rintro x rfl
  refine h (cast x) ?_
  intro i
  simp only [Function.comp_apply, tag, ContrastDescent.cast]
  split
  · rename_i hi
    change 0 ≤ (x i : ℝ)
    exact_mod_cast hi.le
  split
  · rename_i hi
    change (x i : ℝ) ≤ 0
    exact_mod_cast hi.le
  change (x i : ℝ) = 0
  exact_mod_cast (show x i = 0 by omega)

theorem optimal (P B c : Vec n) (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i)
    (hg : ∀ i, 0 < 1-P i-B i) (reg : Regular U D)
    (hc : ∀ d ∈ D, line c (cast d) ≠ 0) :
    let a := fun i => price (P i) (B i)
    let b := fun i => price (B i) (P i)
    (∀ f, chance P B (strict U f) ≤ chance P B (accept D a b c)) ∧
    chance P B (succeeds U (decode U D a b c)) = chance P B (accept D a b c) := by
  intro a b
  have upper (f) : chance P B (strict U f) ≤ chance P B (accept D a b c) :=
    optimal_bound P B c hp hb hg D reg.unit hc (observations U) (same reg) _ (separate f)
  have hw (i) (s : Label) : 0 ≤ law (P i) (B i) s := by
    rcases s with _ | (_ | _)
    · exact (hg i).le
    · exact (hb i).le
    exact (hp i).le
  refine ⟨upper, le_antisymm ((ContrastTensor.score_mono hw
    (fun _ h => weaken _ h)).trans (upper _)) ?_⟩
  have ha (i) : 0 ≤ a i := (positive (hp i) (hg i)).le
  have hB (i) : 0 ≤ b i := (positive (hb i) (show 0 < 1-B i-P i by linarith [hg i])).le
  exact ContrastTensor.score_mono hw (fun _ h => reaches reg ha hB h)

end ContrastRegular
end
end

theorem Conjectures.AiFoundations.RegularSignOptimum :
  (by
  classical
  exact ∀ (n : ℕ) (U : Submodule ℝ (Fin n → ℝ)) (D : Set (Fin n → ℤ)) (P B c : Fin n → ℝ),
    (∀ i, 0 < P i) → (∀ i, 0 < B i) → (∀ i, 0 < 1-P i-B i) →
    let e := fun (d : Fin n → ℤ) i => (d i : ℝ)
    let dot := fun d => ∑ i, c i * e d i
    (∀ d ∈ D, ∀ i, -1 ≤ d i ∧ d i ≤ 1) →
    (∀ d ∈ D, e d ∈ U) → (∀ d ∈ D, -d ∈ D) →
    (∀ v ∈ U, v ≠ 0 → ∃ d ∈ D, ∀ i, e d i = 0 ∨
       (e d i = 1 ∧ 0 < v i) ∨ (e d i = -1 ∧ v i < 0)) →
    (∀ d ∈ D, dot d ≠ 0) →
    let a := fun i => -Real.log (P i / (1-B i))
    let b := fun i => -Real.log (B i / (1-P i))
    let law := fun i (s : Option Bool) => match s with
       | none => 1-P i-B i
       | some true => P i
       | some false => B i
    let prob := fun (H : (Fin n → Option Bool) → Prop) =>
      ∑ s, if H s then ∏ i, law i (s i) else 0
    let change := fun i (s : Option Bool) (t : ℝ) => match s with
       | some true => a i*t
       | some false => -b i*t
       | none => if 0 ≤ t then a i*t else -b i*t
    let C := fun (s : Fin n → Option Bool) d => ∑ i, change i (s i) (e d i)
    let R := prob fun s => ∀ d ∈ D, 0 < C s d ∨ (C s d = 0 ∧ 0 < dot d)
    let tag := fun (x : ℤ) => if 0 < x then some true else if x < 0 then some false else none
    let ok := fun (s : Option Bool) (t : ℝ) => match s with
       | none => t = 0
       | some true => 0 ≤ t
       | some false => t ≤ 0
    (∀ f : (Fin n → ℝ) → (Fin n → ℝ),
      prob (fun s => ∀ x : Fin n → ℤ, tag ∘ x = s → ∀ v ∈ U, f (v+e x) = e x) ≤ R) ∧
    (∃ f : (Fin n → ℝ) → (Fin n → ℝ),
      prob (fun s => ∀ x : Fin n → ℝ, (∀ i, ok (s i) (x i)) → ∀ v ∈ U, f (v+x) = x) = R)) := by
  classical
  intro n U D P B c hp hb hg e dot he hi hsym hw hc a b law prob change C R tag ok
  have reg : ContrastRegular.Regular U D := ⟨he, hi, hsym, hw⟩
  have h := ContrastRegular.optimal P B c hp hb hg reg hc
  have h1 (i) (s : Option Bool) : law i s = ContrastSigns.law (P i) (B i) s := by
    rcases s with _ | (_ | _) <;> rfl
  have h2 (i) (s : Option Bool) (t : ℝ) :
      change i s t = ContrastDescent.change (a i) (b i) s t := by
    rcases s with _ | (_ | _) <;> rfl
  have h3 (s : Option Bool) (t : ℝ) : ok s t = ContrastRegular.allow s t := by
    rcases s with _ | (_ | _) <;> rfl
  have h4 (H) : prob H = ContrastAtoms.chance P B H := by
    dsimp only [prob]
    simp only [h1]
    rfl
  have hr : R = ContrastAtoms.chance P B (ContrastDescent.accept D a b c) := by
    dsimp only [R, C]
    simp only [h4,h2]
    rfl
  simp only [h4,hr,h3]
  exact ⟨h.1, ⟨_, h.2⟩⟩
