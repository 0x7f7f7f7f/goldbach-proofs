import Conjectures.Collatz.InverseOffsetComparison

noncomputable section
open Finset IOC
namespace IOAtom

-- The bound is stable under arbitrary bounded, sample-dependent translations.
-- This allows three finite differences to be taken before summing over paths.
variable {k y : ℕ}
def Cap (A : Finset (Sample k)) (n : ℕ) (M : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ (z : Sample k → ℕ) (t : ℕ), (∀ v, z v ≤ 0) →
    ∑ v ∈ A, |f (partialCost n v + z v + t)| ≤ M

theorem cap_avg {A : Finset (Sample k)} {n : ℕ} {M : ℝ} {f : ℕ → ℝ}
    (hf : Cap A n M f) : Cap A n M (avg f) := by
  intro z t hz
  unfold avg
  simp_rw [abs_div,abs_of_pos (show (0:ℝ) < 54 by norm_num)]
  rw [← sum_div, div_le_iff₀ (by norm_num : (0:ℝ) < 54)]
  calc
    _ ≤ ∑ v ∈ A, ∑ i : Fin 54, |f (partialCost n v + z v + t + step i)| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 54, ∑ v ∈ A, |f (partialCost n v + z v + (t + step i))| := by
      rw [sum_comm]; simp only [Nat.add_assoc]
    _ ≤ ∑ _i : Fin 54, M := sum_le_sum fun i _ => hf z (t + step i) hz
    _ = M * 54 := by simp [mul_comm]

private theorem agree {n : ℕ} (u v : Sample k) (h : ∀ j ∈ first k n, v j = u j) :
    partialCost n v = partialCost n u :=
  sum_congr rfl fun j hj => by rw [h j hj]

private theorem sparse_first (k n : ℕ) : Sparse n (first k n) :=
  ⟨fun _ h => mem_first.mpr h,fun _ h => Or.inl (mem_first.mp h)⟩

-- Expand each variable-length difference by a fixed 54-term telescoping sum.
theorem telesc (f : ℕ → ℝ) (x a : ℕ) (ha : a ≤ 54) :
    diff a f x = ∑ j ∈ range 54, if j < a then diff 1 f (x+j) else 0 := by
  rw [← sum_filter]
  have he : (range 54).filter (fun j => j < a) = range a := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [he]
  unfold diff
  simpa only [Nat.add_assoc,Nat.add_zero] using (sum_range_sub (fun j => f (x+j)) a).symm

-- A single moving shift can be paid for by a fixed sum of translated bounds.
theorem moveBound {A : Finset (Sample k)} {M : ℝ} (X : Sample k → ℕ)
    (f : Sample k → ℕ → ℝ) (a : Sample k → ℕ) (ha : ∀ v, a v ≤ 54)
    (hf : ∀ j : ℕ, ∑ v ∈ A, |diff 1 (f v) (X v + j)| ≤ M) :
    ∑ v ∈ A, |diff (a v) (f v) (X v)| ≤ 54 * M := by
  calc
    _ ≤ ∑ v ∈ A, ∑ j ∈ range 54, |diff 1 (f v) (X v + j)| := by
      apply sum_le_sum
      intro v _
      rw [telesc _ _ _ (ha v)]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro j _
      split
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    _ = ∑ j ∈ range 54, ∑ v ∈ A, |diff 1 (f v) (X v + j)| := sum_comm
    _ ≤ ∑ _j ∈ range 54, M := sum_le_sum fun j _ => hf j
    _ = 54 * M := by simp

private theorem commute (a b : ℕ) (f : ℕ → ℝ) : diff a (diff b f) = diff b (diff a f) := by
  funext x
  simp only [diff, Nat.add_right_comm x a b]
  ring

theorem threeBound {A : Finset (Sample k)} {n : ℕ} {M : ℝ} {f : ℕ → ℝ}
    (hf : Cap A n M (diff 1 (diff 1 (diff 1 f))))
    (a b c : Sample k → ℕ) (ha : ∀ v, a v ≤ 54) (hb : ∀ v, b v ≤ 54)
    (hc : ∀ v, c v ≤ 54) :
    ∑ v ∈ A, |diff (a v) (diff (b v) (diff (c v) f)) (partialCost n v)| ≤
      54 * (54 * (54 * M)) := by
  apply moveBound (partialCost n) (fun v => diff (b v) (diff (c v) f)) a ha
  intro i
  have hb' (v : Sample k) := commute 1 (b v) (diff (c v) f)
  simp_rw [hb']
  apply moveBound (fun v => partialCost n v + i) (fun v => diff 1 (diff (c v) f)) b hb
  intro j
  have he (d : ℕ) : diff 1 (diff 1 (diff d f)) = diff d (diff 1 (diff 1 f)) := by
    rw [commute 1 d,commute 1 d]
  simp_rw [he]
  apply moveBound (fun v => partialCost n v + i + j) (fun _ => diff 1 (diff 1 f)) c hc
  intro l
  simpa only [Nat.add_zero,Nat.add_assoc] using hf (fun _ => 0) (i+j+l) (fun _ => by decide)

theorem replaceLocal {n : ℕ} (hn : n+2 < k) (h : Fin k → ℕ) (hy : y % 3 ≠ 0)
    {M : ℝ} {f : ℕ → ℝ} (hf : Cap (offsets y h) n M (diff 1 (diff 1 (diff 1 f)))) :
    |∑ v ∈ offsets y h, centered f (partialCost (n+2) v) (step (v ⟨n+2,hn⟩))| ≤
      314928 * M := by
  let i : Fin k := ⟨n+2,hn⟩
  let b : Fin k := ⟨n+1,by omega⟩
  let z := fun v : Sample k => partialCost n v + step (v b)
  have h1 := cancel h hy i (sparse_first k (n+1)) (by simp [i]) (by simp [i])
    (by simp [i]) f (partialCost (n+1)) agree
  have h2 : Sparse n (insert b (first k n)) := by
    refine ⟨fun j hj => mem_insert_of_mem (mem_first.mpr hj),?_⟩
    intro j hj
    rcases mem_insert.mp hj with he|he
    · right; rw [he]; simp [b]
    · exact Or.inl (mem_first.mp he)
  have hne : i ∉ insert b (first k n) := by simp [i,b,Fin.ext_iff]
  have h3 := cancel h hy i h2 (by simp [i]) (by simp [i]) hne f z (by
    intro u v he
    unfold z
    rw [agree u v (n:=n) (fun j hj => he j (mem_insert_of_mem hj)),he b (mem_insert_self _ _)])
  have h4 := cancel h hy i (sparse_first k n) (by simp [i]) (by simp [i])
    (by simp [i]) f (partialCost n) agree
  let a : Fin k := ⟨n,by omega⟩
  let D := fun (v : Sample k) (c : ℕ) =>
    diff (step (v a)) (diff (step (v b)) (diff c f)) (partialCost n v)
  let R := fun (v : Sample k) => D v (step (v i)) - (∑ u : Fin 54, D v (step u)) / 54
  have hr (v : Sample k) : R v =
      centered f (partialCost (n+2) v) (step (v i)) -
      centered f (partialCost (n+1) v) (step (v i)) -
      centered f (z v) (step (v i)) + centered f (partialCost n v) (step (v i)) := by
    rw [partial_next (show n+1 < k by omega),partial_next (show n < k by omega)]
    simp only [R,D,diff,centered,avg,z,sum_sub_distrib,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin,Nat.cast_ofNat,a,b]
    ring
  have he : (∑ v ∈ offsets y h, R v) =
      ∑ v ∈ offsets y h, centered f (partialCost (n+2) v) (step (v i)) := by
    simp_rw [hr]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,h1,h3,h4,sub_zero,sub_zero,add_zero]
  rw [← he]
  unfold R
  rw [sum_sub_distrib,← sum_div,sum_comm]
  have hd (c : Sample k → Fin 54) :
      |∑ v ∈ offsets y h, D v (step (c v))| ≤ 54 * (54 * (54 * M)) :=
    (abs_sum_le_sum_abs _ _).trans (threeBound hf (fun v => step (v a))
      (fun v => step (v b)) (fun v => step (c v)) (fun _ => step_le _)
      (fun _ => step_le _) (fun _ => step_le _))
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 54)]
  have hu : |∑ u : Fin 54, ∑ v ∈ offsets y h, D v (step u)| ≤
      54 * (54 * (54 * (54 * M))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht := sum_le_sum (s := (univ : Finset (Fin 54))) (fun u _ => hd (fun _ => u))
    simpa using ht
  linarith [hd (fun v => v i)]

-- A pairing of the 54 offsets factors the walk into a binary walk and an odd walk.
def coin (f : ℕ → ℝ) (x : ℕ) : ℝ := (f x + f (x+1)) / 2
def oddWalk (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (∑ i ∈ range 27, f (x + (2*i+1))) / 27

theorem factor (f : ℕ → ℝ) : avg f = oddWalk (coin f) := by
  funext x
  unfold avg oddWalk coin step
  rw [Fin.sum_univ_eq_sum_range (fun i => f (x + (i+1)))]
  have h (n : ℕ) : (∑ i ∈ range (2*n), f (x + (i+1))) =
      ∑ i ∈ range n, (f (x + (2*i+1)) + f (x + (2*i+1) + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
      simp only [Nat.add_assoc,add_assoc]
  rw [show 54 = 2*(27:ℕ) by decide,h,← sum_div]
  ring

theorem coin_odd (f : ℕ → ℝ) : coin (oddWalk f) = oddWalk (coin f) := by
  funext x
  unfold coin oddWalk
  simp only [Nat.add_right_comm x 1,← sum_div,← add_div,← sum_add_distrib]
  ring

theorem coin_power (n : ℕ) (f : ℕ → ℝ) :
    coin ((oddWalk^[n]) f) = (oddWalk^[n]) (coin f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',coin_odd,ih]

theorem factor_power (n : ℕ) (f : ℕ → ℝ) :
    (avg^[n]) f = (oddWalk^[n]) ((coin^[n]) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,factor,coin_power,
      Function.iterate_succ_apply' oddWalk,Function.iterate_succ_apply' coin]

theorem cap_odd {A : Finset (Sample k)} {n : ℕ} {M : ℝ} {f : ℕ → ℝ}
    (hf : Cap A n M f) : Cap A n M (oddWalk f) := by
  intro z t hz
  unfold oddWalk
  simp_rw [abs_div,abs_of_pos (show (0:ℝ) < 27 by norm_num)]
  rw [← sum_div, div_le_iff₀ (by norm_num : (0:ℝ) < 27)]
  calc
    _ ≤ ∑ v ∈ A, ∑ i ∈ range 27, |f (partialCost n v + z v + t + (2*i+1))| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ range 27, ∑ v ∈ A, |f (partialCost n v + z v + (t + (2*i+1)))| := by
      rw [sum_comm]; simp only [Nat.add_assoc]
    _ ≤ ∑ _i ∈ range 27, M := sum_le_sum fun i _ => hf z (t + (2*i+1)) hz
    _ = M * 27 := by simp [mul_comm]

-- The binary derivative has total variation twice the middle binomial coefficient.
theorem coin_formula (f : ℕ → ℝ) (x n : ℕ) :
    (coin^[n]) f x * 2^n = ∑ j ∈ range (n+1), (n.choose j : ℝ) * f (x+j) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',coin,pow_succ]
    have he : ((coin^[n]) f x + (coin^[n]) f (x+1)) / 2 * (2^n * 2) =
        (coin^[n]) f x * 2^n + (coin^[n]) f (x+1) * 2^n := by ring
    rw [he,ih,ih,sum_range_succ' (fun j => ((n+1).choose j : ℝ) * f (x+j))]
    have hh : (∑ j ∈ range (n+1), (n.choose j : ℝ) * f (x+j)) =
        (∑ j ∈ range (n+1), (n.choose (j+1) : ℝ) * f (x+(j+1))) + f x := by
      rw [sum_range_succ' (fun j => (n.choose j : ℝ) * f (x+j)),
        sum_range_succ (fun j => (n.choose (j+1) : ℝ) * f (x+(j+1)))]
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [hh]
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,
      show ∀ n : ℕ, n.choose 0 = 1 from fun n => by simp,Nat.cast_one,one_mul,Nat.add_zero,Nat.add_right_comm x 1,Nat.add_assoc]
    ring

theorem slope (n j : ℕ) :
    |(n.choose j : ℝ) - (n.choose (j+1) : ℝ)| =
      if j < n/2 then (n.choose (j+1) : ℝ) - n.choose j
      else (n.choose j : ℝ) - n.choose (j+1) := by
  have h := Nat.choose_succ_right_eq n j
  split
  · rename_i hj
    have hl : n.choose j ≤ n.choose (j+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [h]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl))]
  · rename_i hj
    have hl : n.choose (j+1) ≤ n.choose j := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [h]
      exact Nat.mul_le_mul_left _ (by omega)
    exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl))

theorem variation (n : ℕ) :
    (∑ j ∈ range (n+1), |(n.choose j : ℝ) - n.choose (j+1)|) + 1 =
      2 * (n.choose (n/2) : ℝ) := by
  let g := fun j => (n.choose j : ℝ)
  have he (j : ℕ) : |g j - g (j+1)| =
      2 * (if j < n/2 then g (j+1) - g j else 0) - (g (j+1) - g j) := by
    unfold g
    rw [slope]
    split <;> ring
  change (∑ j ∈ range (n+1), |g j - g (j+1)|) + 1 = _
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← sum_filter]
  have hr : (range (n+1)).filter (fun j => j < n/2) = range (n/2) := by
    ext j; simp only [mem_filter,mem_range]; omega
  rw [hr,sum_range_sub,sum_range_sub]
  simp only [g,show ∀ n : ℕ, n.choose 0 = 1 from fun n => by simp,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    Nat.cast_zero,Nat.cast_one]
  ring

theorem deriv_formula (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    diff 1 ((coin^[n]) f) x * 2^n =
      (∑ j ∈ range (n+1), ((n.choose j : ℝ) - n.choose (j+1)) * f (x+(j+1))) - f x := by
  rw [diff,sub_mul,coin_formula,coin_formula]
  have hh : (∑ j ∈ range (n+1), (n.choose j : ℝ) * f (x+j)) =
      (∑ j ∈ range (n+1), (n.choose (j+1) : ℝ) * f (x+(j+1))) + f x := by
    rw [sum_range_succ' (fun j => (n.choose j : ℝ) * f (x+j)),
      sum_range_succ (fun j => (n.choose (j+1) : ℝ) * f (x+(j+1)))]
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  rw [hh]
  simp only [sub_mul,sum_sub_distrib,Nat.add_right_comm x 1,Nat.add_assoc]
  ring

theorem cap_deriv {A : Finset (Sample k)} {n : ℕ} {M : ℝ} {f : ℕ → ℝ}
    (hM : 0 ≤ M) (hf : Cap A n M f) (r : ℕ) :
    Cap A n (4 * M / Real.sqrt ((r:ℝ)+1)) (diff 1 ((coin^[r]) f)) := by
  intro z t hz
  let X := fun v => partialCost n v + z v + t
  let d := fun j => (r.choose j : ℝ) - r.choose (j+1)
  have h0 : 0 < Real.sqrt ((r:ℝ)+1) := by positivity
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^r)
  rw [sum_mul]
  calc
    _ ≤ ∑ v ∈ A, ((∑ j ∈ range (r+1), |d j| * |f (X v + (j+1))|) + |f (X v)|) := by
      apply sum_le_sum
      intro v _
      rw [← abs_of_pos (by positivity : (0:ℝ) < 2^r),← abs_mul,deriv_formula]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul,d,X,le_refl]
    _ ≤ ((∑ j ∈ range (r+1), |d j|) + 1) * M := by
      rw [sum_add_distrib,sum_comm,add_mul,one_mul,sum_mul]
      apply add_le_add _ (hf z t hz)
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [X,Nat.add_assoc] using hf z (t+(j+1)) hz
    _ ≤ _ := by
      unfold d
      rw [variation,div_mul_eq_mul_div,le_div_iff₀ h0]
      nlinarith only [mul_le_mul_of_nonneg_right (choose_mass r (r/2)) hM]

theorem diff_iter (n : ℕ) (f : ℕ → ℝ) :
    diff 1 ((avg^[n]) f) = (avg^[n]) (diff 1 f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',diff_avg,ih,Function.iterate_succ_apply']

theorem cap_walk {A : Finset (Sample k)} {n : ℕ} {M : ℝ} {f : ℕ → ℝ}
    (hM : 0 ≤ M) (hf : Cap A n M f) (r : ℕ) :
    Cap A n (4 * M / Real.sqrt ((r:ℝ)+1)) (diff 1 ((avg^[r]) f)) := by
  rw [factor_power]
  have hh := cap_deriv hM hf r
  generalize (coin^[r]) f = g at hh ⊢
  suffices ∀ s : ℕ, Cap A n (4 * M / Real.sqrt ((r:ℝ)+1)) (diff 1 ((oddWalk^[s]) g)) from this r
  intro s
  induction s with
  | zero => exact hh
  | succ s ih =>
    have he (u : ℕ → ℝ) : diff 1 (oddWalk u) = oddWalk (diff 1 u) := by
      funext x
      simp only [diff,oddWalk,Nat.add_right_comm x 1,sum_sub_distrib,sub_div]
    rw [Function.iterate_succ_apply',he]
    exact cap_odd ih

theorem cap_cube {A : Finset (Sample k)} {n : ℕ} {M : ℝ} {f : ℕ → ℝ}
    (hM : 0 ≤ M) (hf : Cap A n M f) (r : ℕ) :
    Cap A n (64 * M / (Real.sqrt ((r:ℝ)+1))^3)
      (diff 1 (diff 1 (diff 1 ((avg^[r+r+r]) f)))) := by
  let s := Real.sqrt ((r:ℝ)+1)
  have h₁ := cap_walk hM hf r
  have h₂ := cap_walk (by positivity) h₁ r
  have h₃ := cap_walk (by positivity) h₂ r
  rw [Function.iterate_add_apply,Function.iterate_add_apply]
  simp only [diff_iter] at h₃ ⊢
  convert h₃ using 1
  ring

theorem cap_tail {A : Finset (Sample k)} {n : ℕ} {M : ℝ} {f : ℕ → ℝ}
    (hf : Cap A n M f) (r : ℕ) : Cap A n M ((avg^[r]) f) := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact cap_avg ih

theorem local_error {n : ℕ} (hn : n+2 < k) (h : Fin k → ℕ) (hy : y % 3 ≠ 0)
    {M : ℝ} {f : ℕ → ℝ} (hM : 0 ≤ M) (hf : Cap (offsets y h) n M f)
    (l r : ℕ) (hr : r+r+r ≤ l) :
    (∑ v ∈ offsets y h, (avg^[l]) f (partialCost (n+3) v)) ≤
      (∑ v ∈ offsets y h, (avg^[l+1]) f (partialCost (n+2) v)) +
        314928 * (64 * M / (Real.sqrt ((r:ℝ)+1))^3) := by
  have hh := cap_cube hM (cap_tail hf (l-(r+r+r))) r
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le hr] at hh
  have hb := (abs_le.mp (replaceLocal hn h hy hh)).2
  simp only [centered,sum_sub_distrib] at hb
  simp_rw [partial_next hn,Function.iterate_succ_apply' avg l]
  exact sub_le_iff_le_add'.mp hb

def R : ℕ := 10^40
def W : ℕ := 54*R + 1
def point (m x : ℕ) : ℝ := if x ≤ m ∧ m < x + W then 1 else 0
def P (A : Finset (Sample k)) (n : ℕ) (f : ℕ → ℝ) := ∑ v ∈ A, f (partialCost n v)

theorem avg_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (r x : ℕ) : 0 ≤ (avg^[r]) f x := by
  induction r generalizing x with
  | zero => exact hf x
  | succ r ih =>
    rw [Function.iterate_succ_apply',avg]
    exact div_nonneg (sum_nonneg fun _ _ => ih _) (by norm_num)

theorem point_bound (r m x : ℕ) : (avg^[r]) (point m) x ≤ 2 * (W:ℝ) / Real.sqrt ((r:ℝ)+1) := by
  have he (f : ℕ → ℝ) (l : ℕ) :
      (avg^[l]) f x = (avg^[l]) (fun j => f (x+j)) 0 := by
    suffices ∀ z, (avg^[l]) f (x+z) = (avg^[l]) (fun j => f (x+j)) z by
      simpa using this 0
    intro z
    induction l generalizing z with
    | zero => rfl
    | succ l ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',avg,avg]
      apply congrArg (fun a : ℝ => a / 54)
      exact sum_congr rfl fun i _ => by rw [Nat.add_assoc,ih]
  rw [he,← uniform_avg]
  have hh := band r (m+1-W-x) W

  refine le_trans ?_ hh
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_boole]
  apply sum_le_sum
  intro v _
  unfold point
  split_ifs <;> first | omega | norm_num

theorem cap_basic (A : Finset (Sample k)) (n m : ℕ) : Cap A n A.card (point m) := by
  intro z t _
  calc
    _ ≤ ∑ _v ∈ A, (1:ℝ) := by
      apply sum_le_sum
      intro v _
      unfold point
      split <;> norm_num
    _ = _ := by simp

def root (j : ℕ) := Real.sqrt ((j:ℝ)+1)
theorem rootpos (j : ℕ) : 0 < root j := by unfold root; positivity
theorem rootsq (j : ℕ) : root j ^ 2 = (j:ℝ)+1 := Real.sq_sqrt (by positivity)
theorem rootle {j l : ℕ} (h : j+1 ≤ 16*(l+1)) : root j ≤ 4 * root l := by
  have h' : (j:ℝ)+1 ≤ 16*((l:ℝ)+1) := by exact_mod_cast h
  nlinarith [rootsq j,rootsq l,rootpos j,rootpos l]

theorem decay (j : ℕ) : 1 / root j ^ 3 ≤ 4 * (1 / root j - 1 / root (j+1)) := by
  have hp := rootpos j
  have hq := rootpos (j+1)
  have hd : root (j+1)^2 = root j^2 + 1 := by rw [rootsq,rootsq]; push_cast; ring
  have he : root (j+1) ≤ 2 * root j := by nlinarith [rootsq j, Nat.cast_nonneg (α:=ℝ) j]
  have hc : root (j+1) * (root (j+1) + root j) ≤ 4 * root j^2 := by
    nlinarith [rootsq j, Nat.cast_nonneg (α:=ℝ) j, sq_nonneg (root (j+1)-root j)]
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < root (j+1) + root j by positivity)
  nlinarith only [hc,congrArg (fun x : ℝ => 4 * root j ^ 2 * x) hd]

theorem fees (R N : ℕ) :
    (∑ j ∈ range N, 1 / root ((R+j)/3)^3) ≤ 256 / root R := by
  calc
    _ ≤ ∑ j ∈ range N, 256 * (1 / root (R+j) - 1 / root (R+(j+1))) := by
      apply sum_le_sum
      intro j _
      have h := rootle (j:=R+j) (l:=(R+j)/3) (by omega)
      have hp := rootpos (R+j)
      have hq := rootpos ((R+j)/3)
      have hh : 1 / root ((R+j)/3)^3 ≤ 64 * (1 / root (R+j)^3) := by
        field_simp
        nlinarith only [pow_le_pow_left₀ hp.le h 3]
      rw [← Nat.add_assoc R j 1]
      linarith [decay (R+j)]
    _ ≤ _ := by
      have ht := sum_range_sub (fun j => -(1 / root (R+j))) N
      simp only [neg_sub_neg] at ht
      rw [← mul_sum,ht]
      simp only [Nat.add_zero]
      rw [show 256 / root R = 256 * (1 / root R) by ring]
      linarith [one_div_pos.mpr (rootpos (R+N))]


def K : ℝ := 10^50

theorem avg_pair (u w x r : ℕ) (hx : x ≤ u ∧ w < x + W) (hw : u + 54*r ≤ w + W) :
    1 ≤ (avg^[r]) (point w) x + (avg^[r]) (point (w+W)) x := by
  induction r generalizing x u with
  | zero =>
    simp only [Function.iterate_zero_apply,point]
    split_ifs <;> first | omega | norm_num
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',avg,avg,← add_div,
      ← sum_add_distrib,le_div_iff₀ (by norm_num : (0:ℝ)<54)]
    calc
      _ = ∑ _i : Fin 54, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have := step_le i
        exact ih (u+54) (x+step i) (by omega) (by omega)

theorem halfBound {A : Finset (Sample k)} {n : ℕ} {M : ℝ}
    (ih : ∀ m, P A n ((avg^[R]) (point m)) ≤ M) (m : ℕ) :
    Cap A n (2*M) (point m) := by
  intro z t hz
  let w := m-t
  calc
    _ ≤ ∑ v ∈ A, ((avg^[R]) (point w) (partialCost n v) +
        (avg^[R]) (point (w+W)) (partialCost n v)) := by
      apply sum_le_sum
      intro v _
      have hz' := hz v
      have h₁ := avg_nonneg (f:=point w) (fun x => by unfold point; split <;> norm_num) R (partialCost n v)
      have h₂ := avg_nonneg (f:=point (w+W)) (fun x => by unfold point; split <;> norm_num) R (partialCost n v)
      change |if partialCost n v + z v + t ≤ m ∧ m < partialCost n v + z v + t + W then (1:ℝ) else 0| ≤ _
      split
      · rw [abs_one]
        exact avg_pair w w _ R (by unfold w; omega) (by unfold W; omega)
      · rw [abs_zero]; exact add_nonneg h₁ h₂
    _ ≤ _ := by rw [sum_add_distrib,two_mul]; exact add_le_add (ih _) (ih _)


theorem prefixBound (h : Fin k → ℕ) (hy : y % 3 ≠ 0) (N : ℕ) (hN : N ≤ k) (m : ℕ) :
    P (offsets y h) N ((avg^[R]) (point m)) ≤ K * ((offsets y h).card:ℝ) / root N := by
  let A := offsets y h
  let D : ℝ := A.card
  have hd : 0 ≤ D := by unfold D; positivity
  induction N using Nat.strong_induction_on generalizing m with
  | ind N ih =>
    have hp := rootpos N
    by_cases hs : N < 6
    · have he : root N ≤ 3 := by
        have hn : (N:ℝ) < 6 := by exact_mod_cast hs
        nlinarith [rootsq N]
      have hh := cap_tail (cap_basic A N m) (R) (fun _ => 0) 0 (fun _ => by decide)
      simp only [Nat.add_zero] at hh
      refine (sum_le_sum (fun v (_ : v ∈ A) => le_abs_self ((avg^[R]) (point m) (partialCost N v)))).trans (hh.trans ?_)
      change D ≤ K * D / root N
      rw [le_div_iff₀ hp]
      unfold K
      nlinarith
    let F := fun j => P A (N-j) ((avg^[R+j]) (point m))
    let E := 20155392 * D * 64 / root N ^ 3
    let L := 20155392 * (2 * (4 * K * D / root N))
    have hK : 0 < K := by unfold K; norm_num
    have hE : 0 ≤ E := by unfold E; positivity
    have hL : 0 ≤ L := by unfold L; positivity
    have stepF (j : ℕ) (hj : j < N-2) : F j ≤ F (j+1) + (E + L * (1 / root ((R+j)/3)^3)) := by
      let n := N-j-3
      have hn : n+2 < k := by unfold n; omega
      have hz : N-j = n+3 := by unfold n; omega
      have hz' : N-(j+1) = n+2 := by unfold n; omega
      unfold F P A
      rw [hz,hz',← Nat.add_assoc (R) j 1]
      by_cases hc : N+1 ≤ 16*(n+1)
      · have hq := rootle hc
        have hn' := rootpos n
        have hm (u : ℕ) : P A n ((avg^[R]) (point u)) ≤ 4*K*D/root N := by
          refine (ih n (by omega) (by omega) u).trans ?_
          change K * D / root n ≤ _
          rw [div_le_div_iff₀ hn' hp]
          exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hK.le hd)).trans_eq (by ring)
        have hm' := halfBound hm m
        have hnn : 0 ≤ 2 * (4*K*D/root N) :=
          mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK.le) hd) hp.le)
        have ht := local_error hn h hy hnn hm' (R+j) ((R+j)/3) (by omega)
        refine ht.trans (add_le_add le_rfl ?_)
        refine le_add_of_nonneg_of_le hE ?_
        unfold L root
        exact le_of_eq (by ring)
      · have hq := rootle (j:=N) (l:=(R+j)/3) (by omega)
        have ht := local_error hn h hy hd (cap_basic A n m) (R+j) ((R+j)/3) (by omega)
        refine ht.trans (add_le_add le_rfl ?_)
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg hL (by have := rootpos ((R+j)/3); positivity))
        change 314928 * (64*D/root ((R+j)/3)^3) ≤ E
        unfold E
        have := rootpos ((R+j)/3)
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hq 3) hd]
    have ht := sum_le_sum (s:=range (N-2)) (fun j hj => sub_le_iff_le_add'.mpr (stepF j (mem_range.mp hj)))
    have hf := sum_range_sub (fun j => -F j) (N-2)
    simp only [neg_sub_neg] at hf
    rw [hf,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at ht
    have base : F (N-2) ≤ 8 * (W:ℝ) * D / root N := by
      have hq := rootle (j:=N) (l:=R+(N-2)) (by omega)
      have hr := rootpos (R+(N-2))
      refine (sum_le_sum (s:=A) (fun v _ => point_bound (R+(N-2)) m (partialCost (N-(N-2)) v))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      change D * (2 * (W:ℝ) / root (R+(N-2))) ≤ _
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ (W:ℝ)*D by positivity)]
    have early : ((N-2:ℕ):ℝ) * E ≤ 2000000000 * D / root N := by
      have he : ((N-2:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N 2
      unfold E
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right he hd,congrArg (fun x : ℝ => x*D) (rootsq N),hd]
    have late : L * (256 / root R) ≤ 10^48 * D / root N := by
      have hr : (10:ℝ)^20 ≤ root R := by
        apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (rootpos R).le
        rw [rootsq]
        unfold R
        norm_num
      have := rootpos R
      unfold L K
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hr hd]
    have hu := (mul_le_mul_of_nonneg_left (fees R (N-2)) hL).trans late
    change F 0 ≤ K * D / root N
    have hw : (W:ℝ) = 54 * 10^40 + 1 := by unfold W R; push_cast; ring
    rw [hw] at base
    unfold K
    rw [mul_div_assoc] at base early hu ⊢
    linarith [div_nonneg hd hp.le]

theorem completeBound (h : Fin k → ℕ) (hy : y % 3 ≠ 0) (m : ℕ) :
    k * ((offsets y h).filter (fun v => cost v = m)).card^2 ≤
      (2*10^50)^2 * (offsets y h).card^2 := by
  let A := offsets y h
  let S := A.filter (fun v => cost v = m)
  have ht := halfBound (prefixBound h hy k le_rfl) m (fun _ => 0) 0 (fun _ => by decide)
  simp only [Nat.add_zero,partial_all] at ht
  have hb : (S.card:ℝ) ≤ 2 * (K * (A.card:ℝ) / root k) := by
    refine le_trans ?_ ht
    unfold S
    rw [← sum_boole]
    apply sum_le_sum
    intro v _
    by_cases hv : cost v = m
    · simp [point,hv,show 0 < W by unfold W; omega]
    · simp [hv,abs_nonneg]
  rw [← mul_div_assoc,le_div_iff₀ (rootpos k)] at hb
  have hh := pow_le_pow_left₀ (show 0 ≤ (S.card:ℝ) * root k from mul_nonneg (by positivity) (rootpos k).le) hb 2
  rw [mul_pow,rootsq] at hh
  unfold K at hh
  have hf : (k:ℝ) * (S.card:ℝ)^2 ≤ (2*10^50:ℝ)^2 * (A.card:ℝ)^2 := by
    nlinarith only [hh,sq_nonneg (S.card:ℝ)]
  exact_mod_cast hf

end IOAtom
end


private theorem atomSmall {α : Type} (A : Finset α) (p : α → Prop) [DecidablePred p]
    {k C : ℕ} (hk : k ≤ C) : k * (A.filter p).card ^ 2 ≤ C * A.card ^ 2 := by
  exact Nat.mul_le_mul hk (Nat.pow_le_pow_left (Finset.card_filter_le A p) 2)

theorem Conjectures.Collatz.InverseOffsetAtoms : (by
  classical
  exact (∃ C : ℕ, 0 < C ∧ ∀ k y : ℕ, 0 < k → y % 3 ≠ 0 → ∀ h : Fin k → ℕ, let B : ℕ := 54; let V : Finset (Fin k → Fin B) := Finset.univ; let A := V.filter (fun v => ∃ z : ℕ → ℕ, z 0 = y ∧ ∀ i : Fin k, let b := B * h i + (v i).val + 1; 2 ^ b * z i.val % 3 = 1 ∧ (i.val + 1 = k ∨ 2 ^ b * z i.val % 9 ≠ 1) ∧ z (i.val + 1) = (2 ^ b * z i.val - 1) / 3);
    ∀ m : ℕ, let S := A.filter (fun v => (∑ i : Fin k, ((v i).val + 1)) = m);
      k * S.card^2 ≤ C * A.card^2)) := by
  classical
  refine ⟨(2*10^50)^2, by positivity, ?_⟩
  intro k y hk hy h B V A m S
  exact IOAtom.completeBound h hy m
