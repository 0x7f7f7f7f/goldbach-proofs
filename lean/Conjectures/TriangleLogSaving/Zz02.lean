import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace ZzMoment

variable {R : ℕ} {J : Finset ℕ} {M : Fin R → Finset ℕ}

lemma extendSum {s t : Finset ℕ} (h : s ⊆ t) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) = ∑ i ∈ t, if i ∈ s then f i else 0 := by
  have e : t.filter (fun i => i ∈ s) = s := by
    ext i
    rw [mem_filter]
    exact ⟨fun a => a.2, fun a => ⟨h a, a⟩⟩
  rw [← sum_filter, e]

lemma weight (k : ℕ) (P : Fin R → Prop) [DecidablePred P] (x : ℝ)
    (h : k * (univ.filter P).card = R) :
    (k:ℝ) * (∑ r, if P r then x else 0) = (R:ℝ) * x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, h]

lemma once (sub : ∀ r, M r ⊆ J)
    (ht : ∀ j ∈ J, 4 * (univ.filter (fun r => j ∈ M r)).card = R)
    (f : ℕ → ℝ) :
    4 * (∑ r, ∑ j ∈ M r, f j) = (R:ℝ) * ∑ j ∈ J, f j := by
  have e (r) := extendSum (sub r) f
  simp_rw [e]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  simpa only [Nat.cast_ofNat] using weight 4 (fun r => j ∈ M r) (f j) (ht j hj)

lemma separate {s : Finset ℕ} (hs : s ⊆ J)
    (hn : ∀ j ∈ s, j+1 ∉ s) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ s, ∑ k ∈ s, if j < k then f j k else 0) =
      ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k),
        if j ∈ s ∧ k ∈ s then f j k else 0 := by
  rw [extendSum hs]
  refine sum_congr rfl ?_
  intro j _
  by_cases a : j ∈ s
  · rw [ite_eq_left a, extendSum hs, sum_filter]
    refine sum_congr rfl ?_
    intro k _
    by_cases b : k ∈ s
    · have n : k ≠ j+1 := fun e => hn _ a (e ▸ b)
      have eq : j < k ↔ j+1 < k := by omega
      simp [a,b,eq]
    · simp [b]
  · simp [a]

lemma twice (sub : ∀ r, M r ⊆ J) (hn : ∀ r j, j ∈ M r → j+1 ∉ M r)
    (ht : ∀ j ∈ J, ∀ k ∈ J, j+1 < k →
      16 * (univ.filter (fun r => j ∈ M r ∧ k ∈ M r)).card = R)
    (f : ℕ → ℕ → ℝ) :
    16 * (∑ r, ∑ j ∈ M r, ∑ k ∈ M r, if j < k then f j k else 0) =
      (R:ℝ) * ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), f j k := by
  have e (r) := separate (sub r) (hn r) f
  simp_rw [e]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨hk,lt⟩ := mem_filter.mp hk
  simpa only [Nat.cast_ofNat] using
    weight 16 (fun r => j ∈ M r ∧ k ∈ M r) (f j k) (ht _ hj _ hk lt)

end ZzMoment

namespace ZzMoment
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (J : Finset ℕ) (v : ℕ → E)

lemma expand :
    ‖∑ j ∈ J, v j‖^2 =
      (∑ j ∈ J, ‖v j‖^2) +
      2 * (∑ j ∈ J, ∑ k ∈ J, if j < k then inner ℝ (v j) (v k) else 0) := by
  let g (j k : ℕ) := if j < k then inner ℝ (v j) (v k) else 0
  have pair (j k : ℕ) : inner ℝ (v j) (v k) =
      (if j = k then ‖v j‖^2 else 0) + g j k + g k j := by
    rcases lt_trichotomy j k with h|rfl|h
    · simp [g, h, h.ne, h.not_gt]
    · simp [g]
    · simp [g, h, h.ne', h.not_gt, real_inner_comm]
  have diag : (∑ j ∈ J, ∑ k ∈ J, if j = k then ‖v j‖^2 else 0) =
      ∑ j ∈ J, ‖v j‖^2 := by
    refine sum_congr rfl ?_
    intro j hj
    simp [hj]
  have swap : (∑ j ∈ J, ∑ k ∈ J, g k j) = ∑ j ∈ J, ∑ k ∈ J, g j k := sum_comm
  change _ = _ + 2 * (∑ j ∈ J, ∑ k ∈ J, g j k)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, pair, sum_add_distrib]
  rw [diag, swap]
  ring

lemma total :
    ‖∑ j ∈ J, v j‖^2 =
      (∑ j ∈ J, ‖v j‖^2) +
      2 * ((∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), inner ℝ (v j) (v k)) +
        (∑ j ∈ J, inner ℝ (v j) (if j+1 ∈ J then v (j+1) else 0))) := by
  rw [expand, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl ?_
  intro j _
  have splitPair (k : ℕ) : (if j < k then inner ℝ (v j) (v k) else 0) =
      (if j+1 < k then inner ℝ (v j) (v k) else 0) +
      (if j+1 = k then inner ℝ (v j) (v k) else 0) := by
    by_cases e : j+1 = k
    · subst k
      simp
    · have s : j < k ↔ j+1 < k := by omega
      simp [e,s]
  simp_rw [splitPair]
  rw [sum_add_distrib, sum_filter, sum_ite_eq]
  by_cases e : j+1 ∈ J <;> simp [e]

lemma adjacent :
    -(∑ j ∈ J, ‖v j‖^2) ≤
      ∑ j ∈ J, inner ℝ (v j) (if j+1 ∈ J then v (j+1) else 0) := by
  let w := fun j : ℕ => if j+1 ∈ J then v (j+1) else 0
  have nextSq : (∑ j ∈ J, ‖w j‖^2) ≤ ∑ j ∈ J, ‖v j‖^2 := by
    let D := J.filter fun j => j+1 ∈ J
    have imageSub : D.image (fun j => j+1) ⊆ J := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      exact (mem_filter.mp hj).2
    have hj : Set.InjOn (fun j : ℕ => j+1) (↑D : Set ℕ) := by
      intro i _ k _ e
      exact Nat.succ.inj e
    calc
      _ = ∑ j ∈ D, ‖v (j+1)‖^2 := by
        rw [show D = J.filter (fun j => j+1 ∈ J) from rfl, sum_filter]
        refine sum_congr rfl ?_
        intro j _
        by_cases e : j+1 ∈ J <;> simp [w,e]
      _ = ∑ k ∈ D.image (fun j => j+1), ‖v k‖^2 := by rw [sum_image hj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg imageSub (fun _ _ _ => sq_nonneg _)
  have bound := sum_nonneg (s := J) (f := fun j => ‖v j + w j‖ ^ 2)
    (fun j _ => sq_nonneg _)
  simp_rw [norm_add_sq_real, sum_add_distrib] at bound
  rw [← mul_sum] at bound
  change _ ≤ ∑ j ∈ J, inner ℝ (v j) (w j)
  linarith

end ZzMoment

namespace ZzMoment

lemma tail {R : ℕ} {A : ℝ} (f : Fin R → ℝ) (ha : 0 ≤ A)
    (hf : ∀ r, 0 ≤ f r) (bound : (∑ r, f r) ≤ 5 * R * A) :
    3 * R ≤ 4 * (univ.filter (fun r => f r ≤ 20 * A)).card := by
  by_contra! h
  let bad := univ.filter (fun r => ¬ f r ≤ 20 * A)
  have partition : (univ.filter (fun r => f r ≤ 20 * A)).card + bad.card = R := by
    unfold bad
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have large : R < 4 * bad.card := by omega
  have non : bad.Nonempty := card_pos.mp (by omega)
  have low : (∑ _r ∈ bad, 20 * A) < ∑ r ∈ bad, f r := by
    apply sum_lt_sum_of_nonempty non
    intro r hr
    exact lt_of_not_ge (mem_filter.mp hr).2
  have hi : (∑ r ∈ bad, f r) ≤ ∑ r, f r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => hf r)
  rw [sum_const, nsmul_eq_mul] at low
  have hR : (R : ℝ) ≤ 4 * (bad.card : ℝ) := by exact_mod_cast large.le
  have lt := low.trans_le (hi.trans bound)
  linarith [mul_le_mul_of_nonneg_right hR ha]

end ZzMoment

theorem Conjectures.TriangleLogSaving.Zz02 : (∀ n : ℕ, 1 ≤ n →
let J := Finset.Icc 1 n
let design := fun (R : ℕ) (M : Fin R → Finset ℕ) =>
  0 < R ∧ (∀ r, M r ⊆ J) ∧
  (∀ r j, j ∈ M r → j+1 ∉ M r) ∧
  (∀ j ∈ J, 4 * (Finset.univ.filter (fun r => j ∈ M r)).card = R) ∧
  (∀ j ∈ J, ∀ k ∈ J, j+1 < k →
    16 * (Finset.univ.filter (fun r => j ∈ M r ∧ k ∈ M r)).card = R)
∀ (R : ℕ) (M : Fin R → Finset ℕ), design R M →
∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℕ → E),
let A := ∑ j ∈ J, ‖v j‖^2
let F := ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), inner ℝ (v j) (v k)
let N := ∑ j ∈ J, inner ℝ (v j) (if j+1 ∈ J then v (j+1) else 0)
let S := ∑ j ∈ J, v j
let Y := fun r => (4:ℝ) • (∑ j ∈ M r, v j)
(∑ r, ‖Y r‖^2) = (R:ℝ)*(4*A+2*F) ∧
(∑ r, ‖Y r-S‖^2) = (R:ℝ)*(3*A-2*N) ∧
3*R ≤ 4*(Finset.univ.filter (fun r => ‖Y r-S‖^2 ≤ 20*A)).card) := by
  intro n _ J design R M hd E inst grp v A F N S Y
  obtain ⟨_,sub,hn,ho,ht⟩ := hd
  have first : (∑ r, ‖Y r‖^2) = (R:ℝ)*(4*A+2*F) := by
    have point (r : Fin R) : ‖Y r‖^2 =
        16 * (∑ j ∈ M r, ‖v j‖^2) +
        32 * (∑ j ∈ M r, ∑ k ∈ M r, if j < k then inner ℝ (v j) (v k) else 0) := by
      change ‖(4:ℝ) • (∑ j ∈ M r, v j)‖^2 = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
        mul_pow, ZzMoment.expand]
      ring
    simp_rw [point, sum_add_distrib, ← Finset.mul_sum]
    have a := ZzMoment.once sub ho (fun j => ‖v j‖^2)
    have b := ZzMoment.twice sub hn ht (fun j k => inner ℝ (v j) (v k))
    unfold A F
    linarith only [a,b]
  have mean : (∑ r, inner ℝ (Y r) S) = (R:ℝ) * ‖S‖^2 := by
    have a := ZzMoment.once sub ho (fun j => inner ℝ (v j) S)
    rw [← sum_inner J v S, real_inner_self_eq_norm_sq] at a
    simp only [Y, real_inner_smul_left, sum_inner]
    rw [← Finset.mul_sum]
    exact a
  have full : ‖S‖^2 = A + 2 * (F+N) := ZzMoment.total J v
  have second : (∑ r, ‖Y r-S‖^2) = (R:ℝ)*(3*A-2*N) := by
    simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib]
    rw [← Finset.mul_sum, mean, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, first, full]
    ring
  refine ⟨first, second, ZzMoment.tail (fun r => ‖Y r-S‖^2)
    (show 0 ≤ A from sum_nonneg (fun _ _ => sq_nonneg _)) (fun _ => sq_nonneg _) ?_⟩
  rw [second]
  have h : -A ≤ N := ZzMoment.adjacent J v
  have hR : (0:ℝ) ≤ R := by positivity
  linarith only [mul_le_mul_of_nonneg_left h hR]
