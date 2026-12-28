import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Fin.Basic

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

noncomputable section

namespace ContrastGrid

open Finset Matrix
open scoped Classical

variable {ι α : Type} [DecidableEq ι] [Fintype ι] [Fintype α]

private abbrev Rows (ι α : Type) := ι → α → ι → ℝ

private def readRows (b : Rows ι α) (x : ι → α) : Matrix ι ι ℝ :=
  Matrix.of (fun i => b i (x i))

private def alt (b : Rows ι α) : Table ι α := fun x => (readRows b x).det

private def centeredRows (b : Rows ι α) (l : List ι) : Rows ι α :=
  fun i a => if i ∈ l then
    b i a + (-(Fintype.card α : ℝ)⁻¹) • (∑ t, b i t) else b i a

omit [Fintype α] in
private theorem det_sum {β : Type} (M : Matrix ι ι ℝ) (i : ι)
    (v : β → ι → ℝ) (s : Finset β) :
    (M.updateRow i (∑ x ∈ s, v x)).det = ∑ x ∈ s, (M.updateRow i (v x)).det := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using M.det_updateRow_smul i 0 (0 : ι → ℝ)
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, det_updateRow_add, ih]

private theorem alt_project (b : Rows ι α) (l : List ι) (hl : l.Nodup) :
    project l (alt b) = alt (centeredRows b l) := by
  induction l with
  | nil =>
    have he : centeredRows b [] = b := by funext i a; simp [centeredRows]
    rw [project, he]
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    rw [project, ih hn]
    funext x
    let M := readRows (centeredRows b l) x
    have hrow : M i = b i (x i) := by
      funext j
      simp [M, readRows, centeredRows, hi]
    have hchange (a : α) :
        readRows (centeredRows b l) (Function.update x i a) = M.updateRow i (b i a) := by
      ext j k
      by_cases hj : j = i
      · subst j
        simp [readRows, centeredRows, hi]
      · simp [M, readRows, updateRow_apply, hj]
    have hcenter : readRows (centeredRows b (i :: l)) x = M.updateRow i
        (M i + (-(Fintype.card α : ℝ)⁻¹) • (∑ t, b i t)) := by
      ext j k
      by_cases hj : j = i
      · subst j
        rw [updateRow_self, hrow]
        simp [readRows, centeredRows]
      · simp [M, readRows, centeredRows, updateRow_apply, hj]
    change M.det - (∑ a, (readRows (centeredRows b l) (Function.update x i a)).det) /
      (Fintype.card α : ℝ) = (readRows (centeredRows b (i :: l)) x).det
    simp only [hchange, hcenter, det_updateRow_add, updateRow_eq_self, det_updateRow_smul,
      det_sum]
    ring

variable [Nonempty ι] [Nonempty α]

private theorem alt_zero (b : Rows ι α) (hb : ∀ i a, ∑ j, b i a j = 1)
    (l : List ι) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    project l (alt b) = 0 := by
  rw [alt_project b l hl]
  funext x
  let M := readRows (centeredRows b l) x
  have hz : M *ᵥ (1 : ι → ℝ) = 0 := by
    funext i
    have hp : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mulVec, dotProduct, M, readRows, of_apply, centeredRows, hall, ite_true,
      Pi.add_apply, Pi.one_apply, Pi.zero_apply, mul_one, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, sum_add_distrib, ← mul_sum, hb]
    rw [sum_comm]
    simp [hb, hp]
  change M.det = 0
  by_contra h
  have hinj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
  exact one_ne_zero (hinj (hz.trans M.mulVec_zero.symm))

private def indicatorRows (group : ι → α → ι) : Rows ι α :=
  fun i a j => if group i a = j then 1 else 0

omit [Nonempty ι] [Nonempty α] [Fintype α] in
private theorem distinct_groups {group : ι → α → ι} {x : ι → α}
    (h : alt (indicatorRows group) x ≠ 0) :
    Function.Injective (fun i => group i (x i)) := by
  intro i j he
  by_contra hn
  apply h
  apply Matrix.det_zero_of_row_eq hn
  funext t
  change group i (x i) = group j (x j) at he
  simp [readRows, indicatorRows, he]

omit [Nonempty ι] [Nonempty α] [Fintype α] in
private theorem same_group {group : ι → α → ι} (i : ι) (x : ι → α) {a b : α}
    (ha : alt (indicatorRows group) (Function.update x i a) ≠ 0)
    (hb : alt (indicatorRows group) (Function.update x i b) ≠ 0) :
    group i a = group i b := by
  have sa := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨distinct_groups ha, rfl⟩).2
  obtain ⟨j, hj⟩ := sa (group i b)
  change group j (Function.update x i a j) = group i b at hj
  by_cases he : j = i
  · simpa [he] using hj
  · have eq : group j (Function.update x i b j) = group i (Function.update x i b i) := by
      simpa [he] using hj
    exact (he (distinct_groups hb eq)).elim

private def color (tag : α → Fin 2) (x : ι → α) : ℕ := (∑ i, (tag (x i)).val) % 2

omit [Nonempty ι] [Nonempty α] [Fintype α] in
private theorem same_tag (tag : α → Fin 2) (i : ι) (x : ι → α) {a b : α}
    (h : color tag (Function.update x i a) = color tag (Function.update x i b)) :
    tag a = tag b := by
  have e (u : α) : color tag (Function.update x i u) =
      ((∑ j ∈ univ.erase i, (tag (x j)).val) + (tag u).val) % 2 := by
    unfold color
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
    have aux : (∑ j ∈ univ.erase i, (tag (Function.update x i u j)).val) =
        ∑ j ∈ univ.erase i, (tag (x j)).val := by
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [aux]
  rw [e, e] at h
  exact Fin.ext (by omega)

omit [Nonempty ι] [Nonempty α] in
private theorem color_sparse {k : ℕ} (group : ι → α → ι) (tag : α → Fin 2)
    (num : α → Fin k) (code : ∀ i a b, group i a = group i b →
      tag a = tag b → num a = num b → a = b)
    (u : Table ι α) (m : ℕ) (hu : ∀ x, u x ≠ 0 →
      alt (indicatorRows group) x ≠ 0 ∧ color tag x = m) :
    Sparse k u := by
  intro i x
  rw [← Fintype.card_fin k, ← card_univ]
  refine card_le_card_of_injOn num (fun _ _ => mem_univ _) ?_
  intro a ha b hb hnum
  obtain ⟨ha₁, ha₂⟩ := hu _ (mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := hu _ (mem_filter.mp hb).2
  exact code i a b (same_group i x ha₁ hb₁) (same_tag tag i x (ha₂.trans hb₂.symm)) hnum

theorem collision (k : ℕ) (l : List ι) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hq : Fintype.card α ≤ 2 * Fintype.card ι * k) :
    ∃ f g : Table ι α, Sparse k f ∧ Sparse k g ∧ f ≠ g ∧ project l f = project l g := by
  have hsize : Fintype.card α ≤ Fintype.card (ι × Fin 2 × Fin k) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    convert hq using 1
    ring
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsize
  obtain ⟨a⟩ := ‹Nonempty α›
  let group := fun (i : ι) (b : α) => Equiv.swap (e a).1 i (e b).1
  let tag := fun b => (e b).2.1
  let num := fun b => (e b).2.2
  have code : ∀ i b c, group i b = group i c → tag b = tag c → num b = num c → b = c := by
    intro i b c h₁ h₂ h₃
    exact e.injective (Prod.ext ((Equiv.swap (e a).1 i).injective h₁) (Prod.ext h₂ h₃))
  let f := alt (indicatorRows group)
  have hzero : project l f = 0 := by
    apply alt_zero _ _ l hl hall
    intro i b
    simp [indicatorRows]
  have hdiag : f (fun _ => a) = 1 := by
    have hm : readRows (indicatorRows group) (fun _ => a) = (1 : Matrix ι ι ℝ) := by
      ext i j
      simp [readRows, indicatorRows, group, Matrix.one_apply]
    change (readRows (indicatorRows group) (fun _ => a)).det = 1
    rw [hm, Matrix.det_one]
  let left : Table ι α := fun x => if color tag x = 0 then f x else 0
  let right : Table ι α := fun x => if color tag x = 0 then 0 else -f x
  have hd : left - right = f := by
    funext x
    simp only [Pi.sub_apply, left, right]
    split <;> simp
  refine ⟨left, right, color_sparse group tag num code left 0 ?_,
    color_sparse group tag num code right 1 ?_, ?_, ?_⟩
  · intro x hx
    by_cases hm : color tag x = 0
    · exact ⟨by simpa [left, hm, f] using hx, hm⟩
    · simp [left, hm] at hx
  · intro x hx
    by_cases hm : color tag x = 0
    · simp [right, hm] at hx
    · refine ⟨by simpa [right, hm, f] using hx, ?_⟩
      unfold color at *
      omega
  · intro he
    rw [he, sub_self] at hd
    rw [← hd] at hdiag
    exact zero_ne_one hdiag
  · exact sub_eq_zero.mp (by rw [← project_sub, hd, hzero])

theorem sharp_threshold (k : ℕ) :
    (∀ f g : Table ι α, Sparse k f → Sparse k g →
      project (univ : Finset ι).toList f = project (univ : Finset ι).toList g → f = g) ↔
      2 * Fintype.card ι * k < Fintype.card α := by
  constructor
  · intro hu
    by_contra! hsmall
    obtain ⟨f, g, hf, hg, hne, he⟩ := collision k (univ : Finset ι).toList
      (nodup_toList _) (by simp) hsmall
    exact hne (hu f g hf hg he)
  · intro h f g hf hg he
    apply unique _ hf hg _ he
    simpa using h

def Quota (p n : ℕ) (f : Table ι α) : Prop := ∀ i x,
  (univ.filter fun a : α => 0 < f (Function.update x i a)).card ≤ p ∧
  (univ.filter fun a : α => f (Function.update x i a) < 0).card ≤ n

omit [Nonempty α] in
private theorem positive_sq {k : ℕ} (f : α → ℝ)
    (hs : 0 ≤ ∑ a, f a) (hp : (univ.filter fun a => 0 < f a).card ≤ k) :
    (∑ a, f a) ^ 2 ≤ (k : ℝ) * ∑ a, f a ^ 2 := by
  let s := univ.filter fun a => 0 < f a
  have hsum : (∑ a, f a) ≤ ∑ a ∈ s, f a := by
    have hn : ∑ a ∈ univ.filter (fun a => ¬0 < f a), f a ≤ 0 := by
      exact sum_nonpos fun _ ha => le_of_not_gt (mem_filter.mp ha).2
    exact (sum_filter_add_sum_filter_not univ (fun a => 0 < f a) f).symm.le.trans
      (add_le_of_nonpos_right hn)
  have hh : (s.filter fun a => f a ≠ 0).card ≤ k :=
    (card_le_card (filter_subset _ s)).trans hp
  exact ((sq_le_sq₀ hs (hs.trans hsum)).mpr hsum).trans
    ((sparse_sum_sq s f k hh).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _) (by positivity)))

omit [Nonempty α] in
theorem positive_count (f g : α → ℝ) {p n : ℕ}
    (hp : (univ.filter fun a => 0 < f a).card ≤ p)
    (hn : (univ.filter fun a => g a < 0).card ≤ n) :
    (univ.filter fun a => 0 < f a - g a).card ≤ p + n := by
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add hp hn))
  intro a ha
  have h := (mem_filter.mp ha).2
  by_cases hpos : 0 < f a
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, hpos⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, by linarith⟩))

omit [Fintype ι] [Nonempty ι] [Nonempty α] in
theorem quota_control {p n : ℕ} {f g : Table ι α} (hf : Quota p n f) (hg : Quota p n g) :
    LineControl (p+n) (f - g) := by
  intro i x
  let u := fun a => f (Function.update x i a)
  let v := fun a => g (Function.update x i a)
  change (∑ a, (u a - v a)) ^ 2 ≤ (↑(p+n) : ℝ) * ∑ a, (u a - v a) ^ 2
  rcases le_total 0 (∑ a, (u a - v a)) with h | h
  · exact positive_sq (fun a => u a - v a) h (positive_count u v (hf i x).1 (hg i x).2)
  · have h' : 0 ≤ ∑ a, (v a - u a) := by
      rw [sum_sub_distrib] at h ⊢
      linarith
    have e := positive_sq (fun a => v a - u a) h' (positive_count v u (hg i x).1 (hf i x).2)
    simp only [show ∀ a, v a - u a = -(u a - v a) by intro; ring, neg_sq, sum_neg_distrib] at e
    exact e

omit [Nonempty ι] in
theorem quota_unique {p n : ℕ} {f g : Table ι α} (l : List ι)
    (hf : Quota p n f) (hg : Quota p n g) (hq : l.length * (p+n) < Fintype.card α)
    (he : project l f = project l g) : f = g := by
  have h := controlled_projection l (f - g) (quota_control hf hg)
  rw [project_sub, he, sub_self, show energy (0 : Table ι α) = 0 by simp [energy]] at h
  have hh : (l.length : ℝ) * (↑(p+n) : ℝ) < Fintype.card α := by exact_mod_cast hq
  have hz : energy (f - g) = 0 := by
    apply le_antisymm _ (energy_nonneg _)
    exact nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr hh)
  exact sub_eq_zero.mp (funext (energy_zero _ hz))

omit [Nonempty ι] [Nonempty α] [Fintype α] in
private theorem slot_cancel {s : ℕ} [NeZero s] (tag : α → Fin s) (i : ι) (x : ι → α)
    {a b : α} (h : (∑ j, tag (Function.update x i a j)) =
      ∑ j, tag (Function.update x i b j)) : tag a = tag b := by
  have eq (t : α) : (∑ j, tag (Function.update x i t j)) =
      (∑ j ∈ univ.erase i, tag (x j)) + tag t := by
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
    exact congrArg (· + tag t) (sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hj)])
  rw [eq, eq] at h
  exact add_left_cancel h

omit [Fintype ι] [Nonempty ι] [Nonempty α] in
private theorem quota_by_slot {p n : ℕ} (slot : (ι → α) → Fin (p+n)) (f u : Table ι α)
    (hinj : ∀ i x a b, f (Function.update x i a) ≠ 0 → f (Function.update x i b) ≠ 0 →
      slot (Function.update x i a) = slot (Function.update x i b) → a = b)
    (hpos : ∀ x, 0 < u x → f x ≠ 0 ∧ (slot x).val < p)
    (hneg : ∀ x, u x < 0 → f x ≠ 0 ∧ p ≤ (slot x).val) : Quota p n u := by
  intro i x
  constructor
  · refine le_trans ?_ (card_range p).le
    apply card_le_card_of_injOn (fun a => (slot (Function.update x i a)).val)
    · intro a ha
      exact mem_range.mpr (hpos _ (mem_filter.mp ha).2).2
    · intro a ha b hb he
      exact hinj i x a b (hpos _ (mem_filter.mp ha).2).1
        (hpos _ (mem_filter.mp hb).2).1 (Fin.ext he)
  · refine le_trans ?_ (card_range n).le
    apply card_le_card_of_injOn (fun a => (slot (Function.update x i a)).val - p)
    · intro a ha
      have h := (hneg _ (mem_filter.mp ha).2).2
      apply mem_range.mpr
      change (slot (Function.update x i a)).val - p < n
      have := (slot (Function.update x i a)).isLt
      omega
    · intro a ha b hb he
      obtain ⟨ha₁, ha₂⟩ := hneg _ (mem_filter.mp ha).2
      obtain ⟨hb₁, hb₂⟩ := hneg _ (mem_filter.mp hb).2
      change (slot (Function.update x i a)).val - p = (slot (Function.update x i b)).val - p at he
      exact hinj i x a b ha₁ hb₁ (Fin.ext (by omega))

theorem quota_collision (p n : ℕ) (l : List ι) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hq : Fintype.card α ≤ Fintype.card ι * (p+n)) :
    ∃ f g : Table ι α, Quota p n f ∧ Quota p n g ∧ f ≠ g ∧ project l f = project l g := by
  have : NeZero (p+n) := by
    refine ⟨fun hz => ?_⟩
    rw [hz, mul_zero] at hq
    exact (not_le.mpr (Fintype.card_pos (α := α))) hq
  have hsize : Fintype.card α ≤ Fintype.card (ι × Fin (p+n)) := by
    simpa using hq
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsize
  obtain ⟨a⟩ := ‹Nonempty α›
  let group := fun (i : ι) (b : α) => Equiv.swap (e a).1 i (e b).1
  let tag := fun b => (e b).2
  let slot := fun x : ι → α => ∑ j, tag (x j)
  let f := alt (indicatorRows group)
  have hzero : project l f = 0 := by
    apply alt_zero _ _ l hl hall
    intro i b
    simp [indicatorRows]
  have hdiag : f (fun _ => a) = 1 := by
    have hm : readRows (indicatorRows group) (fun _ => a) = (1 : Matrix ι ι ℝ) := by
      ext i j
      simp [readRows, indicatorRows, group, Matrix.one_apply]
    change (readRows (indicatorRows group) (fun _ => a)).det = 1
    rw [hm, Matrix.det_one]
  have hinj : ∀ i x b c, f (Function.update x i b) ≠ 0 → f (Function.update x i c) ≠ 0 →
      slot (Function.update x i b) = slot (Function.update x i c) → b = c := by
    intro i x b c hb hc he
    exact e.injective (Prod.ext ((Equiv.swap (e a).1 i).injective (same_group i x hb hc))
      (slot_cancel tag i x he))
  let splitPart := fun (s : ℝ) (x : ι → α) =>
    if (slot x).val < p then max (s * f x) 0 else min (s * f x) 0
  have hquota (s : ℝ) : Quota p n (splitPart s) := by
    apply quota_by_slot slot f _ hinj
    · intro x hx
      constructor
      · intro he
        simp [splitPart, he] at hx
      · by_contra hn
        simp [splitPart, hn] at hx
    · intro x hx
      constructor
      · intro he
        simp [splitPart, he] at hx
      · by_contra! hn
        simp [splitPart, hn] at hx
  have hd : splitPart 1 - splitPart (-1) = f := by
    funext x
    simp only [Pi.sub_apply, splitPart, one_mul, neg_one_mul]
    by_cases h : 0 ≤ f x
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), min_eq_right h,
        min_eq_left (neg_nonpos.mpr h)]
      split <;> simp
    · have hn : f x ≤ 0 := (lt_of_not_ge h).le
      simp [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), min_eq_left hn,
        min_eq_right (neg_nonneg.mpr hn)]
      split <;> simp
  refine ⟨_, _, hquota 1, hquota (-1), ?_, ?_⟩
  · intro he
    rw [he, sub_self] at hd
    rw [← hd] at hdiag
    exact zero_ne_one hdiag
  · exact sub_eq_zero.mp (by rw [← project_sub, hd, hzero])

theorem sharp_quota (p n : ℕ) :
    (∀ f g : Table ι α, Quota p n f → Quota p n g →
      project (univ : Finset ι).toList f = project (univ : Finset ι).toList g → f = g) ↔
      Fintype.card ι * (p+n) < Fintype.card α := by
  constructor
  · intro hu
    by_contra! hsmall
    obtain ⟨f, g, hf, hg, hne, he⟩ := quota_collision p n (univ : Finset ι).toList
      (nodup_toList _) (by simp) hsmall
    exact hne (hu f g hf hg he)
  · intro h f g hf hg he
    apply quota_unique _ hf hg _ he
    simpa using h

def Identifiable (C : Table ι α → Prop) : Prop :=
  ∀ (u v : Table ι α) (a b : ι → Table ι α), C u → C v → Background a → Background b →
    u + ∑ i, a i = v + ∑ i, b i → u = v

omit [Nonempty ι] in
theorem identifiable_iff (C : Table ι α → Prop) :
    Identifiable C ↔ ∀ u v : Table ι α, C u → C v →
      project (univ : Finset ι).toList u = project (univ : Finset ι).toList v → u = v := by
  let l := (univ : Finset ι).toList
  constructor
  · intro h u v hu hv he
    obtain ⟨a, ha, hea⟩ := residual_background l u
    obtain ⟨b, hb, heb⟩ := residual_background l v
    apply h u v b a hu hv hb ha
    change project l u = project l v at he
    rw [hea, heb, he, add_right_comm]
  · intro h u v a b hu hv ha hb he
    have hall : ∀ i, i ∈ l := by simp [l]
    exact h u v hu hv (by
      rw [← strip_background l hall u a ha, ← strip_background l hall v b hb, he])

theorem sharp_observation (k : ℕ) :
    Identifiable (Sparse (ι := ι) (α := α) k) ↔
      2 * Fintype.card ι * k < Fintype.card α :=
  (identifiable_iff _).trans (sharp_threshold k)

theorem sharp_quota_observation (p n : ℕ) :
    Identifiable (Quota (ι := ι) (α := α) p n) ↔
      Fintype.card ι * (p+n) < Fintype.card α :=
  (identifiable_iff _).trans (sharp_quota p n)

omit [Nonempty ι] in

theorem flat_collision (p n : ℕ) (hq : Fintype.card α ≤ p+n) :
    ∃ u v : Table ι α, Quota p n u ∧ Quota p n v ∧ Sparse p u ∧ Sparse n v ∧
      u ≠ v ∧ ∀ x, u x - v x = 1 := by
  have : NeZero (p+n) := ⟨(Nat.lt_of_lt_of_le Fintype.card_pos hq).ne'⟩
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card (Fin (p+n)) by simpa)
  let slot := fun x : ι → α => ∑ i, tag (x i)
  let u := fun x => if (slot x).val < p then (1 : ℝ) else 0
  let v := fun x => if (slot x).val < p then (0 : ℝ) else -1
  have inject : ∀ i x a b, (1 : Table ι α) (Function.update x i a) ≠ 0 →
      (1 : Table ι α) (Function.update x i b) ≠ 0 →
      slot (Function.update x i a) = slot (Function.update x i b) → a = b :=
    fun i x _ _ _ _ he => tag.injective (slot_cancel tag i x he)
  have hu : Quota p n u := by
    apply quota_by_slot slot 1 u inject
    · intro x hx
      refine ⟨one_ne_zero, ?_⟩
      by_contra hh
      simp [u, hh] at hx
    · intro x hx
      unfold u at hx
      split at hx <;> norm_num at hx
  have hv : Quota p n v := by
    apply quota_by_slot slot 1 v inject
    · intro x hx
      unfold v at hx
      split at hx <;> norm_num at hx
    · intro x hx
      refine ⟨one_ne_zero, ?_⟩
      by_contra! hh
      simp [v, hh] at hx
  have he (x) : u x - v x = 1 := by
    unfold u v
    split <;> simp
  refine ⟨u, v, hu, hv, ?_, ?_, ?_, he⟩
  · intro i x
    refine le_trans (card_le_card ?_) (hu i x).1
    intro a ha
    have h := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold u at h ⊢
    split <;> rename_i ht <;> simp [ht] at h ⊢
  · intro i x
    refine le_trans (card_le_card ?_) (hv i x).2
    intro a ha
    have h := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold v at h ⊢
    split <;> rename_i ht <;> simp [ht] at h ⊢
  · intro h
    obtain ⟨a⟩ := ‹Nonempty α›
    have hu' := he (fun _ => a)
    rw [h, sub_self] at hu'
    exact zero_ne_one hu'

end ContrastGrid
end

theorem Conjectures.AiFoundations.AxisSparseRecovery :
  (by
  classical
  exact ∀ (I S : Type) [DecidableEq I] [Fintype I] [Fintype S] [Nonempty I] [Nonempty S]
    (k p n : ℕ),
    let ok := fun b : I → (I → S) → ℝ => ∀ i x a, b i (Function.update x i a) = b i x
    let unique := fun C : ((I → S) → ℝ) → Prop =>
      ∀ (u v : (I → S) → ℝ) (a b : I → (I → S) → ℝ),
        C u → C v → ok a → ok b → u + ∑ i, a i = v + ∑ i, b i → u = v
    let sparse := fun f : (I → S) → ℝ => ∀ i x,
      (Finset.univ.filter fun a : S => f (Function.update x i a) ≠ 0).card ≤ k
    let signed := fun f : (I → S) → ℝ => ∀ i x,
      (Finset.univ.filter fun a : S => 0 < f (Function.update x i a)).card ≤ p ∧
      (Finset.univ.filter fun a : S => f (Function.update x i a) < 0).card ≤ n
    (unique sparse ↔ 2 * Fintype.card I * k < Fintype.card S) ∧
    (unique signed ↔ Fintype.card I * (p+n) < Fintype.card S)) := by
  classical
  intro I S _ _ _ _ _ k p n
  exact ⟨ContrastGrid.sharp_observation (ι := I) (α := S) k,
    ContrastGrid.sharp_quota_observation (ι := I) (α := S) p n⟩
