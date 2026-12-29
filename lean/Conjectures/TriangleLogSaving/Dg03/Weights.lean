import Conjectures.TriangleLogSaving.Dg03.Moments

namespace Dg03

open Finset
noncomputable section
variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

def D (j n : ℕ) : ℝ := ∏ i : Fin j, ((n:ℝ) - i.val)
def P (j n : ℕ) : ℝ := ∏ i : Fin j, ((n:ℝ) - (i.val + 1))
def wt (j : ℕ) (a : ℕ → ℝ) (A : Finset ℕ) := (∑ y ∈ A, a y) * P j A.card
def row (J : Finset ℕ) (j : ℕ) (a : ℕ → ℝ) (p x : ℕ) := wt j a (U J p x)
def cls (J : Finset ℕ) (p r : ℕ) := J.filter fun y => y % p = r
def full (J : Finset ℕ) (j : ℕ) (a : ℕ → ℝ) (p r : ℕ) := wt j a (cls J p r)
def bounded (J : Finset ℕ) (a : ℕ → ℝ) := ∀ y ∈ J, |a y| ≤ 1

lemma P_zero (n : ℕ) : P 0 n = 1 := by simp [P]
lemma D_zero (n : ℕ) : D 0 n = 1 := by simp [D]

lemma P_succ (j n : ℕ) : P (j+1) n = P j n * ((n:ℝ) - (j + 1)) := by
  unfold P
  rw [Fin.prod_univ_castSucc]
  rfl

lemma P_succ_arg (j n : ℕ) : P j (n+1) = D j n := by
  unfold P D
  refine prod_congr rfl fun i _ => ?_
  push_cast
  ring

lemma D_succ (j n : ℕ) : D (j+1) n = n * P j n := by
  unfold D P
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]

lemma D_succ_arg (j n : ℕ) : D (j+1) (n+1) = (n+1:ℝ) * D j n := by
  rw [D_succ, P_succ_arg, Nat.cast_add, Nat.cast_one]

lemma D_vanish {j n : ℕ} (h : n < j) : D j n = 0 := by
  exact prod_eq_zero (mem_univ (⟨n,h⟩ : Fin j)) (sub_self _)

lemma D_nonneg (j n : ℕ) : 0 ≤ D j n := by
  by_cases h : n < j
  · rw [D_vanish h]
  refine prod_nonneg fun i _ => sub_nonneg.mpr (Nat.cast_le.mpr ?_)
  omega

lemma D_mono {j m n : ℕ} (h : m ≤ n) : D j m ≤ D j n := by
  by_cases ht : m < j
  · rw [D_vanish ht]
    exact D_nonneg _ _
  exact prod_le_prod₀ (fun i _ => sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
    fun i _ => by gcongr

lemma D_le_pow (j n : ℕ) : D j n ≤ (n:ℝ)^j := by
  by_cases h : n < j
  · rw [D_vanish h]
    positivity
  calc
    _ ≤ ∏ _ : Fin j, (n:ℝ) :=
      prod_le_prod₀ (fun i _ => sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
        fun _ _ => sub_le_self _ (by positivity)
    _ = _ := by simp

lemma abs_sum_bound {A : Finset ℕ} {a : ℕ → ℝ} (ha : bounded J a) (hA : A ⊆ J) :
    |∑ y ∈ A, a y| ≤ (A.card:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := A) (g := fun _ => (1:ℝ)) (fun y hy => ha y (hA hy))

lemma abs_wt {A : Finset ℕ} {a : ℕ → ℝ} (ha : bounded J a) (hA : A ⊆ J) (j : ℕ) :
    |wt j a A| ≤ D (j+1) A.card := by
  rw [wt, abs_mul]
  apply (mul_le_mul_of_nonneg_right (abs_sum_bound ha hA) (abs_nonneg _)).trans
  refine le_of_eq ?_
  rw [← abs_of_nonneg (show (0:ℝ) ≤ A.card by positivity), ← abs_mul, ← D_succ,
    abs_of_nonneg (D_nonneg _ _)]

lemma wt_one (j : ℕ) (A : Finset ℕ) : wt j (fun _ => 1) A = D (j+1) A.card := by
  simp [wt, D_succ]

lemma abs_row {a : ℕ → ℝ} (ha : bounded J a) (j p x : ℕ) :
    |row J j a p x| ≤ D (j+1) (U J p x).card := abs_wt ha (Usub _ _ _) _

lemma row_one (J : Finset ℕ) (j p x : ℕ) :
    row J j (fun _ => 1) p x = D (j+1) (U J p x).card := wt_one _ _

lemma abs_full {a : ℕ → ℝ} (ha : bounded J a) (j p x : ℕ) :
    |full J j a p (x % p)| ≤ D (j+1) (m J p x) := abs_wt ha (Hsub _ _ _) _

lemma row_eq_full {x : ℕ} (hx : x ∉ J) (a : ℕ → ℝ) (j p : ℕ) :
    row J j a p x = full J j a p (x % p) := by
  rw [row, U, erase_eq_of_notMem (show x ∉ H J p x from fun h => hx (Hsub _ _ _ h))]
  rfl

lemma U_card {x : ℕ} (hx : x ∈ J) (p : ℕ) :
    m J p x = (U J p x).card + 1 := by
  have hp := card_pos.mpr (show (H J p x).Nonempty from ⟨x,Hmem hx p⟩)
  unfold m U
  rw [card_erase_of_mem (Hmem hx _)]
  omega

lemma U_le (J : Finset ℕ) (p x : ℕ) : (U J p x).card ≤ m J p x :=
  card_le_card (erase_subset _ _)

lemma row_ambient_bound {a : ℕ → ℝ} (ha : bounded J a) (j p x : ℕ) :
    |row J j a p x| ≤ ((m J p x : ℝ) + K N)^(j+1) :=
  ((abs_row ha _ _ _).trans (D_mono (U_le _ _ _))).trans
    ((D_le_pow _ _).trans (by gcongr; exact le_add_of_nonneg_right (by positivity)))

lemma full_ambient_bound {a : ℕ → ℝ} (ha : bounded J a) (j p x : ℕ) :
    |full J j a p (x % p)| ≤ ((m J p x : ℝ) + K N)^(j+1) :=
  (abs_full ha _ _ _).trans
    ((D_le_pow _ _).trans (by gcongr; exact le_add_of_nonneg_right (by positivity)))

lemma cls_sum (A : Finset ℕ) {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ r ∈ range p, ∑ x ∈ cls A p r, f x) = ∑ x ∈ A, f x :=
  sum_fiberwise_of_maps_to (g := fun x => x % p)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hp)) f

lemma cls_value (A : Finset ℕ) {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ r ∈ range p, (cls A p r).card * f r) = ∑ x ∈ A, f (x % p) := by
  rw [← cls_sum A hp]
  refine sum_congr rfl fun r _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ hx => congrArg f (mem_filter.mp hx).2.symm

lemma full_sq (u : Setup N J ν) {p j : ℕ} (hp : p ∈ primes J.card)
    (hj : j + 1 ≤ K N) {a : ℕ → ℝ} (ha : bounded J a) :
    (∑ r ∈ range p, (full J j a p r)^2) ≤ J.card * C N := by
  calc
    _ ≤ ∑ r ∈ range p, (cls J p r).card * (full J j a p r)^2 := by
      refine sum_le_sum fun r _ => ?_
      by_cases hc : (cls J p r).Nonempty
      · exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (card_pos.mpr hc))
      · simp [full, wt, not_nonempty_iff_eq_empty.mp hc]
    _ = ∑ x ∈ J, (full J j a p (x % p))^2 :=
      cls_value J (u.prime hp).2.2.pos (fun r => (full J j a p r)^2)
    _ ≤ ∑ x ∈ J, ((m J p x:ℝ) + K N)^((j+1)*2) := by
      refine sum_le_sum fun x _ => ?_
      rw [← sq_abs, pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (full_ambient_bound ha j p x) _
    _ ≤ _ := class_moment u hp (by omega)

lemma diff_sq (u : Setup N J ν) {p j : ℕ} (hp : p ∈ primes J.card)
    (hj : j + 1 ≤ K N) {a : ℕ → ℝ} (ha : bounded J a) :
    (∑ x ∈ X N, (row J j a p x - full J j a p (x % p))^2) ≤ 4 * (J.card * C N) := by
  rw [← sum_subset u.sub (f := fun x => (row J j a p x - full J j a p (x % p))^2)
    (by intro x _ hx; simp [row_eq_full hx])]
  apply le_trans _ (mul_le_mul_of_nonneg_left (class_moment u hp
    (show (j+1)*2 ≤ 2 * K N by omega)) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have b := (abs_sub _ _).trans (add_le_add (row_ambient_bound (N:=N) ha j p x)
    (full_ambient_bound (N:=N) ha j p x))
  rw [← sq_abs, pow_mul]
  apply (pow_le_pow_left₀ (abs_nonneg _) b 2).trans
  exact le_of_eq (by ring)

end
end Dg03
