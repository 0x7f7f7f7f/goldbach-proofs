import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset


open Finset
noncomputable section
namespace ZH04

theorem identity : ∀ n : ℕ, 2 ≤ n → ∀ z : ℂ, ‖z‖ = 1 →
    let S := fun m : ℕ => ∑ j ∈ Finset.range m, z^j
    let J₀ := Finset.Icc 1 n
    let b := fun v : ℕ → ℂ => (∑ j ∈ J₀, (star z)^(j-1) * v j) / (n:ℂ)
    let L₀ := Finset.Ico 1 n
    let G := fun j : ℕ => (star z)^j * ((j:ℂ)/(n:ℂ)*S n - S j)
    let err := fun (v : ℕ → ℂ) (j : ℕ) => v (j+1) - z*v j
    ∀ v : ℕ → ℂ, (∑ j ∈ J₀, v j) - b v*S n = ∑ j ∈ L₀, G j*err v j := by
  intro n hn z hz S J b L G err v
  have h1 : 1 ≤ n := by omega
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have unit : z * star z = 1 := by
    simpa only [starRingEnd_apply,hz,Complex.ofReal_one,one_pow] using Complex.mul_conj' z
  have g0 : G 0 = 0 := by simp [G,S]
  have gn : G n = 0 := by simp [G,hn']
  let term (j : ℕ) := v j - (star z)^(j-1)*v j/(n:ℂ)*S n
  have coeff (j : ℕ) (hj : 1 ≤ j) :
      (G (j-1) - z*G j)*v j = term j := by
    obtain _|k := j
    · omega
    have e : z * (star z)^(k+1) = (star z)^k := by
      rw [pow_succ', ← mul_assoc, unit, one_mul]
    have f : (star z)^k * z^k = 1 := by
      rw [← mul_pow, mul_comm (star z), unit, one_pow]
    change (G k - z*G (k+1))*v (k+1) = _
    have a : S (k+1) = S k + z^k := sum_range_succ _ _
    unfold G
    rw [← mul_assoc z, e, a, Nat.cast_add, Nat.cast_one]
    change _ = v (k+1) - (star z)^k * v (k+1)/(n:ℂ)*S n
    calc
      _ = (star z)^k * z^k * v (k+1) - (star z)^k * v (k+1)/(n:ℂ)*S n := by ring
      _ = _ := by rw [f,one_mul]
  let F (j : ℕ) := G (j-1) * v j
  have e (j : ℕ) (hj : j ∈ L) :
      G j * err v j = term j + (F (j+1) - F j) := by
    rw [← coeff j (mem_Ico.mp hj).1]
    simp only [F,err,Nat.add_sub_cancel]
    ring
  have fn : F n = term n := by
    rw [← coeff n h1,gn,mul_zero,sub_zero]
  have f1 : F 1 = 0 := by simp [F,g0]
  have whole : (∑ j ∈ J, v j) - b v * S n = ∑ j ∈ J, term j := by
    dsimp only [term,b]
    simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul]
  rw [whole, sum_congr rfl e, sum_add_distrib]
  change (∑ j ∈ Icc 1 n, term j) =
    (∑ j ∈ Ico 1 n, term j) + ∑ j ∈ Ico 1 n, (F (j+1) - F j)
  rw [sum_Ico_sub F h1, fn,f1,sub_zero,sum_Ico_add_eq_sum_Icc h1]

end ZH04
end

namespace ZH05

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

lemma upperAdj :
    (∑ j ∈ J, inner ℝ (v j) (if j+1 ∈ J then v (j+1) else 0)) ≤
      ∑ j ∈ J, ‖v j‖^2 := by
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
  have bound := sum_nonneg (s := J) (f := fun j => ‖v j - w j‖ ^ 2)
    (fun j _ => sq_nonneg _)
  simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib] at bound
  rw [← mul_sum] at bound
  change (∑ j ∈ J, inner ℝ (v j) (w j)) ≤ _
  linarith

end ZH05

namespace ZH05

lemma totalBound (J : Finset ℕ) (y : ℕ → ℂ) (q b : ℂ) (D : ℝ)
    (totalY : (∑ i ∈ J, y i) = q - b)
    (yy : (∑ i ∈ J, ‖y i‖^2) ≤ 100 * D) :
    let F := ∑ i ∈ J, ∑ l ∈ J.filter (fun l => i+1 < l), (y i * star (y l)).re
    ‖q‖^2 ≤ 600 * D + 4 * F + 2 * ‖b‖^2 ∧
      2 * F ≤ 2 * ‖q‖^2 + 100 * D + 2 * ‖b‖^2 := by
  intro F
  have eq (x t : ℂ) : inner ℝ x t = (x * star t).re := by
    rw [real_inner_comm]
    rfl
  have e := total J y
  simp_rw [eq] at e
  rw [totalY] at e
  have a := adjacent J y
  have c := upperAdj J y
  simp_rw [eq] at a c
  have low : ‖q‖^2 ≤ 2 * ‖q-b‖^2 + 2 * ‖b‖^2 := by
    have h := norm_add_le (q-b) b
    rw [sub_add_cancel] at h
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖q-b‖-‖b‖)]
  have high : ‖q-b‖^2 ≤ 2*‖q‖^2 + 2*‖b‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le q b) 2,
      sq_nonneg (‖q‖-‖b‖)]
  unfold F
  constructor
  · linarith only [low,c,e,yy]
  · linarith only [high,a,e,yy]

end ZH05

namespace ZH05

lemma flipSum {E : Type} [AddCommMonoid E] (I J : Finset ℕ)
    (K : ℕ → ℕ → Prop) [DecidableRel K] (f : ℕ → E) :
    (∑ i ∈ I, ∑ j ∈ J.filter (K i), f j) =
    ∑ j ∈ J, ∑ _i ∈ I.filter (fun i => K i j), f j := by
  simp_rw [sum_filter]
  exact sum_comm

lemma squareSum (I J : Finset ℕ) (K : ℕ → ℕ → Prop) [DecidableRel K] (f : ℕ → ℝ)
    (c : ℕ) (row : ∀ i ∈ I, (J.filter (K i)).card ≤ c)
    (col : ∀ j ∈ J, (I.filter (fun i => K i j)).card ≤ c) :
    (∑ i ∈ I, (∑ j ∈ J.filter (K i), f j)^2) ≤
      (c:ℝ)^2 * ∑ j ∈ J, (f j)^2 := by
  calc
    _ ≤ ∑ i ∈ I, (c:ℝ) * ∑ j ∈ J.filter (K i), f j ^ 2 := by
      refine sum_le_sum ?_
      intro i hi
      have h := Finset.sum_mul_sq_le_sq_mul_sq (J.filter (K i)) (fun _ => (1:ℝ)) f
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
      have a : ((J.filter (K i)).card : ℝ) ≤ c := by exact_mod_cast row i hi
      exact h.trans (mul_le_mul_of_nonneg_right a (sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum, flipSum, pow_two, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro j hj
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast col j hj

lemma column (n h j : ℕ) (hj : j ∈ Ico 1 n) :
    ((Icc 1 (n+h)).filter (fun i => j ≤ i ∧ i < j+h)).card = h := by
  have eq : (Icc 1 (n+h)).filter (fun i => j ≤ i ∧ i < j+h) = Ico j (j+h) := by
    ext i
    rw [mem_filter,mem_Icc,mem_Ico]
    have a := mem_Ico.mp hj
    omega
  rw [eq,Nat.card_Ico,Nat.add_sub_cancel_left]

lemma mean {n h : ℕ} (hh : 1 ≤ h) (f : ℕ → ℂ) :
    (∑ i ∈ Icc 1 (n+h), (∑ j ∈ (Ico 1 n).filter
      (fun j => j ≤ i ∧ i < j+h), f j)/(h:ℂ)) = ∑ j ∈ Ico 1 n, f j := by
  have hn : (h:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [flipSum _ _ (fun i j => j ≤ i ∧ i < j+h) f]
  rw [Finset.sum_mul]
  refine sum_congr rfl ?_
  intro j hj
  rw [sum_const,column n h j hj,nsmul_eq_mul,← div_eq_mul_inv,mul_div_cancel_left₀ _ hn]

lemma squareWindows (n h : ℕ) (v : ℕ → ℂ) :
    (∑ i ∈ Icc 1 (n+h), (∑ j ∈ (Icc 1 n).filter
      (fun j => j ≤ i ∧ i < j+h), ‖v j‖)^2) ≤
      (h:ℝ)^2 * ∑ j ∈ Icc 1 n, ‖v j‖^2 := by
  refine squareSum _ _ (fun i j => j ≤ i ∧ i < j+h) (fun j => ‖v j‖) h ?_ ?_
  · intro i _
    have s : (Icc 1 n).filter (fun j => j ≤ i ∧ i < j+h) ⊆ Ico (i+1-h) (i+1) := by
      intro j hj
      have a := (mem_filter.mp hj).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    apply (card_le_card s).trans
    rw [Nat.card_Ico]
    omega
  · intro j _
    have s : (Icc 1 (n+h)).filter (fun i => j ≤ i ∧ i < j+h) ⊆ Ico j (j+h) :=
      fun _ hi => mem_Ico.mpr (mem_filter.mp hi).2
    apply (card_le_card s).trans
    rw [Nat.card_Ico,Nat.add_sub_cancel_left]

lemma squareEnds (n h : ℕ) (v : ℕ → ℂ) :
    (∑ i ∈ Icc 1 (n+h), (∑ j ∈ (Ico 1 n).filter
      (fun j => j = i ∨ j+h = i), ‖v (j+1)‖)^2) ≤
      4 * ∑ j ∈ Icc 1 n, ‖v j‖^2 := by
  have a : (∑ j ∈ Ico 1 n, ‖v (j+1)‖^2) ≤ ∑ j ∈ Icc 1 n, ‖v j‖^2 := by
    have s : (Ico 1 n).image (fun j => j+1) ⊆ Icc 1 n := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      have q := mem_Ico.mp hj
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have e : Set.InjOn (fun j : ℕ => j+1) (↑(Ico 1 n) : Set ℕ) :=
      fun _ _ _ _ hr => Nat.succ.inj hr
    have t := sum_le_sum_of_subset_of_nonneg (f := fun j => ‖v j‖^2) s
      (fun _ _ _ => sq_nonneg _)
    rw [sum_image e] at t
    exact t
  refine le_trans (squareSum (Icc 1 (n+h)) (Ico 1 n) (fun i j => j = i ∨ j+h = i)
    (fun j => ‖v (j+1)‖) 2 ?_ ?_) ?_
  · intro i _
    have s : (Ico 1 n).filter (fun j => j = i ∨ j+h = i) ⊆ {i,i-h} := by
      intro j hj
      have q := (mem_filter.mp hj).2
      rw [mem_insert,mem_singleton]
      omega
    exact (card_le_card s).trans card_le_two
  · intro j _
    have s : (Icc 1 (n+h)).filter (fun i => j = i ∨ j+h = i) ⊆ {j,j+h} := by
      intro i hi
      have q := (mem_filter.mp hi).2
      rw [mem_insert,mem_singleton]
      omega
    exact (card_le_card s).trans card_le_two
  · rw [show ((2:ℕ):ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left a (by norm_num)

end ZH05

namespace ZH05

lemma geo (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ j ∈ range m, z^j‖ ≤ m ∧ ‖∑ j ∈ range m, z^j‖ * ‖1-z‖ ≤ 2 := by
  constructor
  · apply (norm_sum_le _ _).trans
    simp [norm_pow,hz]
  · rw [← norm_mul,geom_sum_mul_neg]
    have h := norm_sub_le (1:ℂ) (z^m)
    rw [norm_one,norm_pow,hz,one_pow] at h
    linarith

lemma coeff (n h : ℕ) (hn : 2 ≤ n) (z : ℂ) (hz : ‖z‖ = 1)
    (size : n ≤ h ∨ 1 ≤ (h:ℝ)*‖1-z‖) :
    let S := fun m : ℕ => ∑ j ∈ range m, z^j
    let G := fun j : ℕ => (star z)^j * ((j:ℂ)/(n:ℂ)*S n - S j)
    ∀ j ∈ Ico 1 n, ‖G j‖ ≤ 4 * (h:ℝ) := by
  intro S G j hj
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have jn : (j:ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hj).2.le
  have ratio : ‖(j:ℂ)/(n:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,Complex.norm_natCast,div_le_iff₀ nn,one_mul]
    exact jn
  have k : ‖G j‖ ≤ ‖S n‖ + ‖S j‖ := by
    unfold G
    rw [norm_mul,norm_pow,Complex.star_def,Complex.norm_conj,hz,one_pow,one_mul]
    have t := norm_sub_le ((j:ℂ)/(n:ℂ)*S n) (S j)
    rw [norm_mul] at t
    linarith only [t,mul_le_mul_of_nonneg_right ratio (norm_nonneg (S n))]
  have a : ‖S n‖ ≤ n ∧ ‖S n‖*‖1-z‖ ≤ 2 := geo z hz n
  have b : ‖S j‖ ≤ j ∧ ‖S j‖*‖1-z‖ ≤ 2 := geo z hz j
  rcases size with small|large
  · have r : (n:ℝ) ≤ h := by exact_mod_cast small
    linarith
  · have m : ‖G j‖*‖1-z‖ ≤ 4 := by
      linarith only [a.2,b.2,mul_le_mul_of_nonneg_right k (norm_nonneg (1-z))]
    linarith only [mul_le_mul_of_nonneg_left large (norm_nonneg (G j)),
      mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) h)]

set_option maxHeartbeats 1200000 in
lemma localBound (n h : ℕ) (hn : 2 ≤ n) (z : ℂ) (hz : ‖z‖ = 1)
    (size : n ≤ h ∨ 1 ≤ (h:ℝ)*‖1-z‖) (v : ℕ → ℂ) (i : ℕ) :
    let S := fun m : ℕ => ∑ j ∈ range m, z^j
    let G := fun j : ℕ => (star z)^j * ((j:ℂ)/(n:ℂ)*S n - S j)
    ‖∑ j ∈ (Ico 1 n).filter (fun j => j ≤ i ∧ i < j+h),
      G j * (v (j+1) - z*v j)‖ ≤
    2 * (∑ j ∈ (Icc 1 n).filter (fun j => j ≤ i ∧ i < j+h), ‖v j‖) +
    4 * (h:ℝ) * (∑ j ∈ (Ico 1 n).filter (fun j => j = i ∨ j+h = i), ‖v (j+1)‖) := by
  intro S G
  let J := Icc 1 n
  let L := Ico 1 n
  let p := fun j : ℕ => j ≤ i ∧ i < j+h
  let w := fun j => if p j then v j else 0
  let A := ∑ j ∈ J.filter p, ‖v j‖
  let T := ∑ j ∈ J, (star z)^(j-1) * w j
  have nw : (∑ j ∈ J, ‖w j‖) = A := by
    unfold A
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    unfold w p
    by_cases a : j ≤ i ∧ i < j+h
    · simp only [ite_eq_left a]
    · simp only [ite_eq_right a,norm_zero]
  have t : ‖T‖ ≤ A := by
    unfold T
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,norm_pow,Complex.star_def,Complex.norm_conj,hz,one_pow,one_mul]
    exact nw.le
  have b : ‖T/(n:ℂ)*S n‖ ≤ A := by
    rw [norm_mul,norm_div,Complex.norm_natCast]
    have nn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply le_trans (mul_le_mul_of_nonneg_left
      (show ‖S n‖ ≤ (n:ℝ) from (geo z hz n).1) (by positivity))
    rw [div_mul_cancel₀ _ nn]
    exact t
  have base : ‖∑ j ∈ L, G j * (w (j+1) - z*w j)‖ ≤ 2*A := by
    have eq : (∑ j ∈ J, w j) - T/(n:ℂ)*S n =
        ∑ j ∈ L, G j * (w (j+1) - z*w j) := ZH04.identity n hn z hz w
    rw [← eq]
    have s := (norm_sum_le J w).trans nw.le
    linarith only [norm_sub_le (∑ j ∈ J, w j) (T/(n:ℂ)*S n),b,s]
  let err := fun j => G j * (w (j+1) - if p j then v (j+1) else 0)
  have tail : ‖∑ j ∈ L, err j‖ ≤
      4 * (h:ℝ) * (∑ j ∈ L.filter (fun j => j = i ∨ j+h = i), ‖v (j+1)‖) := by
    apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum,sum_filter]
    apply sum_le_sum
    intro j hj
    unfold err
    by_cases e : j = i ∨ j+h = i
    · rw [ite_eq_left e,norm_mul]
      refine mul_le_mul (coeff n h hn z hz size j hj) ?_ (norm_nonneg _) (by positivity)
      by_cases a : p j <;> by_cases c : p (j+1) <;> simp [w,a,c]
    · have e' : p (j+1) ↔ p j := by unfold p; omega
      simp [w,e,e']
  have splitSum : (∑ j ∈ L.filter p, G j * (v (j+1) - z*v j)) =
      (∑ j ∈ L, G j * (w (j+1) - z*w j)) - ∑ j ∈ L, err j := by
    rw [sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold err w p
    by_cases a : j ≤ i ∧ i < j+h
    · simp only [ite_eq_left a]
      ring
    · simp only [ite_eq_right a]
      ring
  rw [splitSum]
  exact (norm_sub_le _ _).trans (add_le_add base tail)

end ZH05

set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.Zh05 : (∀ n : ℕ, 2 ≤ n → ∀ z : ℂ, ‖z‖ = 1 →
let d := ‖1-z‖
let S := fun m : ℕ => ∑ j ∈ Finset.range m, z^j
let J₀ := Finset.Icc 1 n
let b := fun v : ℕ → ℂ => (∑ j ∈ J₀, (star z)^(j-1) * v j) / (n:ℂ)
let L₀ := Finset.Ico 1 n
let G := fun j : ℕ => (star z)^j * ((j:ℂ)/(n:ℂ)*S n - S j)
let err := fun (v : ℕ → ℂ) (j : ℕ) => v (j+1) - z*v j
∀ (h : ℕ) (v : ℕ → ℂ), 1 ≤ h → (n ≤ h ∨ 1 ≤ (h:ℝ)*d) →
let I₀ := Finset.Icc 1 (n+h)
let y := fun i : ℕ =>
  (∑ j ∈ L₀.filter (fun j => j ≤ i ∧ i < j+h), G j*err v j)/(h:ℂ)
let D := ∑ j ∈ J₀, ‖v j‖^2
let Q := ‖∑ j ∈ J₀, v j‖^2
let B₀ := ‖b v*S n‖^2
let F₀ := ∑ i ∈ I₀, ∑ l ∈ I₀.filter (fun l => i+1 < l), (y i * star (y l)).re
(∑ i ∈ I₀, y i) = (∑ j ∈ J₀, v j) - b v*S n ∧
(∑ i ∈ I₀, ‖y i‖^2) ≤ 100*D ∧
Q ≤ 600*D + 4*F₀ + 2*B₀ ∧ 2*F₀ ≤ 2*Q + 100*D + 2*B₀) := by
  intro n hn z hz d S J b L G err h v hh size I y D Q B F
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have e : (∑ i ∈ I, y i) = (∑ j ∈ J, v j) - b v*S n :=
    (ZH05.mean (n := n) hh (fun j => G j*err v j)).trans (ZH04.identity n hn z hz v).symm
  let A := fun i : ℕ => ∑ j ∈ J.filter (fun j => j ≤ i ∧ i < j+h), ‖v j‖
  let Z := fun i : ℕ => ∑ j ∈ L.filter (fun j => j = i ∨ j+h = i), ‖v (j+1)‖
  have point (i : ℕ) : (h:ℝ)^2 * ‖y i‖^2 ≤
      20*(A i)^2 + 20*(h:ℝ)^2*(Z i)^2 := by
    have t : (h:ℝ)*‖y i‖ ≤ 2*A i + 4*(h:ℝ)*Z i := by
      unfold y
      rw [norm_div,Complex.norm_natCast,mul_div_cancel₀ _ hp.ne']
      exact ZH05.localBound n h hn z hz size v i
    rw [← mul_pow]
    linarith only [pow_le_pow_left₀ (by positivity) t 2,
      sq_nonneg (4*A i-2*(h:ℝ)*Z i)]
  have energy : (∑ i ∈ I, ‖y i‖^2) ≤ 100*D := by
    have t := sum_le_sum (s := I) (fun i _ => point i)
    rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at t
    have a : (∑ i ∈ I, (A i)^2) ≤ (h:ℝ)^2*D := ZH05.squareWindows n h v
    have c : (∑ i ∈ I, (Z i)^2) ≤ 4*D := ZH05.squareEnds n h v
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    linarith only [t,a,mul_le_mul_of_nonneg_left c (sq_nonneg (h:ℝ))]
  exact ⟨e,energy,ZH05.totalBound I y (∑ j ∈ J, v j) (b v*S n) D e energy⟩
