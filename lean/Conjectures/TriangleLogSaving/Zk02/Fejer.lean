import Conjectures.TriangleLogSaving.Zk02.Moment

/- Fejér kernel identity and integration adapted from our ZK01 Grid and Combine
   proofs (allezgavin). Here the two translates give positivity at every angle. -/
noncomputable section
open MeasureTheory ZE Finset
open scoped Real
namespace StableZ

/- The triangular cosine polynomial is a square modulus. -/
private lemma fejer_aux (x : ℝ) (M : ℕ) :
    (∑ j ∈ range (M+1), Real.cos ((j : ℝ) * x)) ^ 2 +
    (∑ j ∈ range (M+1), Real.sin ((j : ℝ) * x)) ^ 2 =
    (M : ℝ) + 1 + 2 * ∑ k ∈ range M,
      ((M : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have cross :
        (∑ j ∈ range (M+1), Real.cos ((j : ℝ) * x)) * Real.cos (((M+1 : ℕ) : ℝ) * x) +
        (∑ j ∈ range (M+1), Real.sin ((j : ℝ) * x)) * Real.sin (((M+1 : ℕ) : ℝ) * x) =
        ∑ k ∈ range (M+1), Real.cos (((k+1 : ℕ) : ℝ) * x) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib,
        ← sum_range_reflect (fun k => Real.cos (((k+1 : ℕ) : ℝ) * x)) (M+1)]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_comm, mul_comm (Real.sin _), ← Real.cos_sub]
      have h : j ≤ M := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_add, Nat.cast_sub h]
      congr 1
      ring
    have weights :
        (∑ k ∈ range (M+1), (((M+1 : ℕ) : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * x)) =
        (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * x)) +
        ∑ k ∈ range (M+1), Real.cos (((k+1 : ℕ) : ℝ) * x) := by
      rw [sum_range_succ, sum_range_succ (fun k => Real.cos (((k+1 : ℕ) : ℝ) * x)),
        ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        push_cast
        ring
      · push_cast
        ring
    rw [weights, sum_range_succ (fun j => Real.cos ((j : ℝ) * x)) (M+1),
      sum_range_succ (fun j => Real.sin ((j : ℝ) * x)) (M+1)]
    have hh := Real.cos_sq_add_sin_sq (((M+1 : ℕ) : ℝ) * x)
    rw [Nat.cast_succ] at cross hh ⊢
    linarith

private lemma fejer_pair (x θ : ℝ) (M : ℕ) :
    0 ≤ (M : ℝ) + 1 + ∑ k ∈ range M, 2 * ((M : ℝ) - k) *
      Real.cos (((k+1 : ℕ) : ℝ) * x) * Real.cos (((k+1 : ℕ) : ℝ) * θ) := by
  have aux (t : ℝ) := (fejer_aux t M) ▸
    (show 0 ≤ (∑ j ∈ range (M+1), Real.cos ((j : ℝ) * t)) ^ 2 +
      (∑ j ∈ range (M+1), Real.sin ((j : ℝ) * t)) ^ 2 from add_nonneg (sq_nonneg _) (sq_nonneg _))
  have he :
      (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * (x+θ))) +
      (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * (x-θ))) =
      ∑ k ∈ range M, 2 * ((M : ℝ) - k) *
        Real.cos (((k+1 : ℕ) : ℝ) * x) * Real.cos (((k+1 : ℕ) : ℝ) * θ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [← he]
  linarith [aux (x+θ), aux (x-θ)]

private lemma fejer_integral {f : ℝ → ℝ} (hf : prob f) (t x : ℝ) (M : ℕ) :
    0 ≤ (M : ℝ) + 1 + ∑ k ∈ Icc 1 M, 2 * ((M : ℝ) + 1 - k) *
      (cf f (k*t) * Real.cos (k*x)) := by
  let a := fun k : ℕ => 2 * ((M : ℝ) + 1 - k) * Real.cos (k*x)
  let g := fun (k : ℕ) (s : ℝ) => a k * (Real.cos ((k*t)*s) * f s)
  have hg : ∀ k ∈ Icc 1 M, Integrable (g k) := fun k _ => (cfInt hf (k*t)).const_mul (a k)
  have hc : Integrable (fun s => ((M : ℝ)+1) * f s) := hf.2.1.const_mul _
  calc
    0 ≤ ∫ s, (((M : ℝ)+1) * f s + ∑ k ∈ Icc 1 M, g k s) := by
      refine integral_nonneg fun s => ?_
      apply (mul_nonneg (fejer_pair x (t*s) M) (hf.1 s)).trans_eq
      rw [add_mul, sum_mul]
      congr 1
      rw [← show Ico (0+1) (M+1) = Icc 1 M by ext; simp, ← sum_Ico_add' (fun k => g k s),
        Nat.Ico_zero_eq_range]
      refine sum_congr rfl fun k _ => ?_
      unfold g a
      push_cast
      rw [← mul_assoc ((k:ℝ)+1) t s]
      ring
    _ = _ := by
      rw [integral_add hc (integrable_finsetSum _ hg), integral_const_mul, hf.2.2,
        mul_one, integral_finsetSum _ hg]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      unfold g a cf
      rw [integral_const_mul]
      ring

private lemma cf_abs_bound {f : ℝ → ℝ} (hf : prob f) (y : ℝ) :
    |cf f y| ≤ 1 := by
  unfold cf
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ hf.2.2.le
  apply integral_mono (cfInt hf y).abs hf.2.1
  intro s
  simp only [abs_mul, abs_of_nonneg (hf.1 s)]
  exact mul_le_of_le_one_left (hf.1 s) (Real.abs_cos_le_one _)

private lemma sum_cost {i j n : ℕ} (hi : 1 ≤ i) (hj : j ≤ n)
    {w : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ k ∈ Icc i j, w k ≤ c) :
    ∑ k ∈ Icc i j, w k ≤ n * c := by
  apply (sum_le_sum hw).trans
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1-i ≤ n by omega)) hc

private lemma fejer_err {L M : ℕ} (hL : 6 ≤ L) (hM : L ≤ M) (v : ℕ → ℝ)
    (hv : ∀ k, |v k| ≤ 1) (hh : ∀ k, L-1 ≤ k → |v k| ≤ 1/(L:ℝ)^16) :
    ∑ k ∈ Icc 1 M, 2 * ((M : ℝ)+1-k) * v k ≤
      ((M:ℝ)+1) * (2 * ∑ k ∈ Icc 1 (L-2), v k) + 2*(L:ℝ)^2 +
        2*(M:ℝ)^2 * (1/(L:ℝ)^16) := by
  have hu : Icc 1 M = Icc 1 (L-2) ∪ Icc (L-1) M := by
    ext k
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc 1 (L-2)) (Icc (L-1) M) := by
    rw [disjoint_left]
    simp only [mem_Icc]
    omega
  rw [hu, sum_union hd]
  refine add_le_add ?_ ?_
  · have hlow : ∑ k ∈ Icc 1 (L-2), -(2*(k:ℝ)*v k) ≤ L * (2*(L:ℝ)) := by
      refine sum_cost le_rfl (by omega) (by positivity) fun k hk => ?_
      have hk' : (k:ℝ) ≤ L := by exact_mod_cast (show k ≤ L from (mem_Icc.mp hk).2.trans (by omega))
      apply le_trans (neg_le_abs _)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ))]
      exact (mul_le_of_le_one_right (by positivity) (hv k)).trans (by linarith)
    rw [show 2*(L:ℝ)^2 = L * (2*(L:ℝ)) by ring]
    apply le_trans _ (add_le_add_right hlow _)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun k _ => by ring)
  · rw [show 2*(M:ℝ)^2 * (1/(L:ℝ)^16) = M * (2 * (M:ℝ) * (1/(L:ℝ)^16)) by ring]
    refine sum_cost (by omega) le_rfl (by positivity) fun k hk => ?_
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h2 : (k:ℝ) ≤ M := by exact_mod_cast hk₂
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2*((M:ℝ)+1-k))]
    exact mul_le_mul (by linarith) (hh k hk₁) (abs_nonneg _) (by positivity)

theorem fejer : ∀ L : ℕ, 6 ≤ L → ∀ f : ℝ → ℝ, prob f → ∀ t : ℝ,
    (∀ k : ℕ, L-1 ≤ k → |cf f (k*t)| ≤ 1/(L:ℝ)^16) →
    ∀ u : ℕ → ℝ, (∀ k ∈ Finset.Icc 1 (L-2), u k = cf f (k*t)) →
    ∀ x : ℝ, -(1/(L:ℝ)^4) ≤ poly L u x := by
  intro L hL f hf t ht u hu x
  let M := L^8
  have hM : L ≤ M := Nat.le_self_pow (by decide) L
  have hL' : (6:ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0:ℝ) < L := by linarith
  let v := fun k : ℕ => cf f (k*t) * Real.cos (k*x)
  have hv (k : ℕ) : |v k| ≤ |cf f (k*t)| := by
    unfold v
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have he := fejer_err hL hM v (fun k => (hv k).trans (cf_abs_bound hf _))
    (fun k hk => (hv k).trans (ht k hk))
  have hpos : 0 ≤ (M:ℝ)+1 + ∑ k ∈ Icc 1 M, 2*((M:ℝ)+1-k)*v k :=
    fejer_integral hf t x M
  have htail : 2*(M:ℝ)^2 * (1/(L:ℝ)^16) = 2 := by
    unfold M
    push_cast
    field_simp
  rw [htail] at he
  have hpoly : poly L u x = 1 + 2 * ∑ k ∈ Icc 1 (L-2), v k := by
    unfold poly
    congr 2
    exact sum_congr rfl fun k hk => by rw [hu k hk]
  rw [hpoly]
  have hbudget : 2*(L:ℝ)^2 + 2 ≤ ((M:ℝ)+1) * (1/(L:ℝ)^4) := by
    have hs : 4 ≤ (L:ℝ)^2 := by nlinarith
    calc
      _ ≤ (L:ℝ)^4 := by nlinarith [sq_nonneg ((L:ℝ)^2-2)]
      _ = (M:ℝ) * (1/(L:ℝ)^4) := by unfold M; push_cast; field_simp
      _ ≤ _ := by gcongr; linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ)+1)
  linarith only [hpos, he, hbudget]

end StableZ
