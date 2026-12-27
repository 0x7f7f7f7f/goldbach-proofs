import Mathlib

section
open Finset Metric
noncomputable section
namespace TR
-- Adapted from Goldbach Tr01 by umaribnlaahad, Apache-2.0.


private lemma inside {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c w : ℂ} {r M : ℝ}
    (hr : 0 < r) (h : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) (hw : dist w c ≤ r) :
    ‖f w‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall (x := c) (r := r))
    hf.diffContOnCl ?_ (subset_closure (mem_closedBall.mpr hw))
  rwa [frontier_closedBall _ hr.ne']

-- Strip off one zero at a time. On the outer circle each factor has
-- modulus at least 16, while at the sample point it has modulus at most 8.
private lemma zeros {c w : ℂ} (hw : dist w c ≤ 4) (x : ℕ → ℂ) (n : ℕ)
    (hx : ∀ i < n, dist (x i) c ≤ 4) (hin : ∀ i < n, ∀ j < n, i ≠ j → x i ≠ x j)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hz : ∀ i < n, f (x i) = 0)
    {M : ℝ} (hb : ∀ z ∈ sphere c 20, ‖f z‖ ≤ M) :
    ‖f w‖ * 2 ^ n ≤ M := by
  induction n generalizing f M with
  | zero =>
    simpa using inside hf (by norm_num) hb (show dist w c ≤ 20 by linarith)
  | succ n ih =>
    let g := dslope f (x n)
    have hg : Differentiable ℂ g := fun z => ((hf.analyticAt z).dslope (x n)).differentiableAt
    have he (z : ℂ) : (z - x n) * g z = f z := by
      simpa only [smul_eq_mul, hz n (Nat.lt_succ_self n), sub_zero, g] using
        sub_smul_dslope f (x n) z
    have hn := hx n (Nat.lt_succ_self n)
    have hgz : ∀ i < n, g (x i) = 0 := by
      intro i hi
      have hne := hin i (by omega) n (by omega) hi.ne
      exact (mul_eq_zero.mp ((he _).trans (hz i (by omega)))).resolve_left (sub_ne_zero.mpr hne)
    have hgb : ∀ z ∈ sphere c 20, ‖g z‖ ≤ M / 16 := by
      intro z h
      have hd : 16 ≤ ‖z - x n‖ := by
        rw [← dist_eq_norm_sub]
        linarith [mem_sphere.mp h, dist_triangle z (x n) c]
      have hi := hb z h
      rw [← he z, norm_mul] at hi
      linarith [mul_le_mul_of_nonneg_right hd (norm_nonneg (g z))]
    have hrec := ih (fun i hi => hx i (by omega))
      (fun i hi j hj => hin i (by omega) j (by omega)) hg hgz hgb
    have hd : ‖w - x n‖ ≤ 8 := by
      rw [← dist_eq_norm_sub]
      linarith [dist_triangle_right w (x n) c]
    rw [← he w, norm_mul, pow_succ]
    linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ ‖g w‖ * 2 ^ n by positivity)]


-- The two sides of a point on an equally spaced grid give two factorials.
private lemma gapProd (m i : ℕ) (hi : i ≤ m) :
    (∏ j ∈ (range (m + 1)).erase i, |(i : ℝ) - j|) =
      (i.factorial : ℝ) * (m - i).factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  let g (j : ℕ) := if j = i then (1 : ℝ) else |(i : ℝ) - j|
  have hl : (∏ j ∈ range i, g j) = (i.factorial : ℝ) := by
    rw [← prod_range_reflect, ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j hj
    have hj' := mem_range.mp hj
    have he : (i : ℝ) - ↑(i - 1 - j) = ↑(j + 1 : ℕ) := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show i = j + 1 + (i - 1 - j) by omega)
    simp only [g, ite_eq_right (show i - 1 - j ≠ i by omega), he, Nat.abs_cast]
  have hu : (∏ j ∈ range (k + 1), g (i + j)) = (k.factorial : ℝ) := by
    rw [prod_range_succ', show g (i + 0) = 1 by simp [g], mul_one,
      ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j _
    rw [show g (i + (j + 1)) = |(i : ℝ) - ↑(i + (j + 1) : ℕ)| by
      simp only [g, ite_eq_right (show i + (j + 1) ≠ i by omega)]]
    rw [Nat.cast_add, sub_add_cancel_left, abs_neg, Nat.abs_cast]
  calc
    _ = ∏ j ∈ (range (i + k + 1)).erase i, g j := by
      exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
    _ = _ := by
      rw [prod_erase _ (show g i = 1 by simp [g]), Nat.add_assoc, prod_range_add, hl, hu,
        Nat.add_sub_cancel_left]


private lemma factorialBound (m i : ℕ) :
    (m : ℝ) ^ i ≤ 3 ^ m * (i.factorial : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < i.factorial)).mp
  apply (Real.pow_div_factorial_le_exp m (by positivity) i).trans
  calc
    Real.exp m = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _

private lemma denom {x : ℕ → ℂ} {m : ℕ} (hm : 0 < (m : ℝ))
    (sep : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ)-j| ≤ 8*m*‖x i - x j‖) (i : ℕ) (hi : i ≤ m) :
    1 ≤ 72 ^ m * ∏ j ∈ (range (m + 1)).erase i, ‖x i - x j‖ := by
  have hcard : ((range (m + 1)).erase i).card = m := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)), card_range]
    rfl
  have h : (∏ j ∈ (range (m+1)).erase i, |(i : ℝ) - j|) ≤
      ∏ j ∈ (range (m+1)).erase i, (8 * (m : ℝ) * ‖x i - x j‖) := by
    refine prod_le_prod₀ (fun j _ => abs_nonneg _) ?_
    intro j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
    exact sep i hi j hj'
  rw [gapProd _ _ hi, prod_mul_distrib, prod_const, hcard] at h
  apply le_of_mul_le_mul_left _ (pow_pos hm m)
  calc
    (m : ℝ) ^ m * 1 = (m : ℝ) ^ i * (m : ℝ) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi, mul_one]
    _ ≤ (3 ^ m * (i.factorial : ℝ)) * (3 ^ m * ((m-i).factorial : ℝ)) :=
      mul_le_mul (factorialBound _ _) (factorialBound _ _) (by positivity) (by positivity)
    _ = 9 ^ m * ((i.factorial : ℝ) * (m-i).factorial) := by
      rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      rw [show (72:ℝ) = 9*8 by norm_num, mul_pow]
      rw [mul_pow] at h
      rw [show (m:ℝ)^m * (9^m * 8^m * ∏ j ∈ (range (m+1)).erase i, ‖x i - x j‖) = 9^m * (8^m * (m:ℝ)^m * ∏ j ∈ (range (m+1)).erase i, ‖x i - x j‖) by ring]
      exact mul_le_mul_of_nonneg_left h (by positivity)


private def basis (x : ℕ → ℂ) (m i : ℕ) (z : ℂ) :=
  ∏ j ∈ (range (m+1)).erase i, (z - x j) / (x i - x j)

private lemma basisBound {x : ℕ → ℂ} {c : ℂ} {m : ℕ} (hm : 0 < (m : ℝ))
    (hx : ∀ i ≤ m, dist (x i) c ≤ 4)
    (sep : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ)-j| ≤ 8*m*‖x i - x j‖) (i : ℕ) (hi : i ≤ m)
    {z : ℂ} (hz : dist z c ≤ 20) :
    ‖basis x m i z‖ ≤ (2 ^ m : ℝ) ^ 11 := by
  let S := (range (m + 1)).erase i
  have hs : S.card = m := by
    unfold S
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)),
      card_range]
    rfl
  have hnum : (∏ j ∈ S, ‖z - x j‖) ≤ 24 ^ m := by
    calc
      _ ≤ ∏ _j ∈ S, (24 : ℝ) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
        intro j hj
        have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
        have hd := (div_le_one hm).mpr (show (j : ℝ) ≤ m by exact_mod_cast hj')
        rw [← dist_eq_norm_sub]
        linarith [dist_triangle_right z (x j) c, hx j hj']
      _ = _ := by rw [prod_const, hs]
  have hden : 1 ≤ 72 ^ m * ∏ j ∈ S, ‖x i - x j‖ := denom hm sep i hi
  have hp : 0 < ∏ j ∈ S, ‖x i - x j‖ := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 72 ^ m) hh]
  rw [basis, prod_div_distrib, norm_div, norm_prod, norm_prod]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ 24 ^ m := hnum
    _ = 24 ^ m * (1 : ℝ) := (mul_one _).symm
    _ ≤ 24 ^ m * (72 ^ m * ∏ j ∈ S, ‖x i - x j‖) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_pow, ← pow_mul, Nat.mul_comm m, pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hp.le

-- Subtract the Lagrange polynomial through the small values and apply
-- the preceding zero estimate to the remainder.
set_option maxHeartbeats 800000 in
lemma scaled {x : ℕ → ℂ} {c w : ℂ} {m : ℕ} (hm : 0 < (m : ℝ))
    (hx : ∀ i ≤ m, dist (x i) c ≤ 4)
    (sep : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ)-j| ≤ 8*m*‖x i - x j‖) (hw : dist w c ≤ 4)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {B : ℝ} (hB : 0 ≤ B) (hsmall : ∀ i ≤ m, ‖f (x i)‖ * (2 ^ m : ℝ) ^ 13 ≤ B)
    {M : ℝ} (hb : ∀ z ∈ sphere c 20, ‖f z‖ ≤ M) :
    ‖f w‖ * (2 ^ m : ℝ) ≤ M + 2*B := by
  let P (z : ℂ) := ∑ i ∈ range (m+1), f (x i) * basis x m i z
  have hdiff : Differentiable ℂ P := by
    refine Differentiable.fun_sum fun i _ => (differentiable_const _).mul ?_
    exact Differentiable.fun_finsetProd fun j _ =>
      (differentiable_id.sub (differentiable_const (x j))).div_const _
  have hin : ∀ i < m+1, ∀ j < m+1, i ≠ j → x i ≠ x j := by
    intro i hi j hj hne he
    have h := sep i (by omega) j (by omega)
    rw [he,sub_self,norm_zero,mul_zero] at h
    have e := sub_eq_zero.mp (abs_nonpos_iff.mp h)
    exact hne (by exact_mod_cast e)
  have hz : ∀ i < m+1, (f - P) (x i) = 0 := by
    intro i hi
    rw [Pi.sub_apply, sub_eq_zero]
    unfold P
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [basis, prod_eq_one, mul_one]
      intro j hj
      exact div_self (sub_ne_zero.mpr
        (hin i hi j (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm))
    · intro j _ hji
      rw [basis, prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_range.mpr hi⟩), mul_zero]
      rw [sub_self, zero_div]
  have hP (z : ℂ) (hz' : dist z c ≤ 20) : ‖P z‖ * 2 ^ m ≤ B := by
    have hpow : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ m := by exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ m)
    unfold P
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity :
      (0 : ℝ) ≤ 2 ^ m * 2 ^ m)).trans
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ range (m + 1), B := by
        refine sum_le_sum fun i hi => ?_
        have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [norm_mul]
        calc
          _ ≤ ‖f (x i)‖ * (2 ^ m : ℝ) ^ 11 * (2 ^ m * 2 ^ m) := by
            gcongr
            exact basisBound hm hx sep i hi' hz'
          _ = ‖f (x i)‖ * (2 ^ m : ℝ) ^ 13 := by ring
          _ ≤ B := hsmall i hi'
      _ ≤ _ := by simpa [mul_comm B] using mul_le_mul_of_nonneg_right hpow hB
  have hrec := zeros hw x (m+1) (fun i hi => hx i (by omega))
    hin (hf.sub hdiff) hz (M := M+B) (by
      intro z h
      have hp := hP z (mem_sphere.mp h).le
      have hle : ‖P z‖ ≤ B := by
        exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans hp
      exact (norm_sub_le _ _).trans (add_le_add (hb z h) hle))
  rw [Pi.sub_apply, pow_succ] at hrec
  have ht := norm_add_le (f w - P w) (P w)
  rw [sub_add_cancel] at ht
  have hpos : 0 ≤ ‖f w - P w‖ * 2 ^ m := by positivity
  linarith [mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 2 ^ m), hP w (by linarith)]



end TR
end
end

namespace TR
open Metric
lemma line_dist (x y j : ℝ) :
    dist ((x:ℂ)+Complex.I*y) (Complex.I*j) ≤ |x|+|y-j| := by
  rw [dist_eq_norm_sub,add_sub_assoc,← mul_sub,← Complex.ofReal_sub]
  simpa only [norm_mul, Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (x:ℂ) (Complex.I*((y-j:ℝ):ℂ))

set_option maxRecDepth 2400 in
lemma good_line {j : ℝ} {w : ℂ} {K : ℝ} (hk : 2 ≤ K)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ z ∈ sphere (Complex.I*j) 20, ‖f z‖ ≤ K)
    (hw : dist w (Complex.I*j) ≤ 4) (hl : 1 ≤ ‖f w‖ * K) :
    ∃ y : ℝ, j ≤ y ∧ y ≤ j+1 ∧ ∀ x ∈ Set.Icc (-2:ℝ) 3,
       1 ≤ ‖f (x + Complex.I*y)‖ * K ^ 65 := by
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (one_le_pow₀ hk1 (n := 4)) (by norm_num : (1 : ℝ) < 2)
  let m := n + 1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  have hm' : (2 : ℝ)^m ≤ K^5 := by
    unfold m
    rw [pow_succ, show K^5 = K^4 * K by ring]
    exact mul_le_mul hn hk (by norm_num) (by positivity)
  by_contra! h
  let y (i : ℕ) := j+i/(m:ℝ)
  have hy (i : ℕ) (hi : i ≤ m) : j ≤ y i ∧ y i ≤ j+1 := by
    unfold y
    exact ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl ((div_le_one hm).mpr (by exact_mod_cast hi))⟩
  have hp (i : ℕ) : ∃ x : ℝ, i ≤ m → x ∈ Set.Icc (-2:ℝ) 3 ∧
      ‖f (x + Complex.I*y i)‖ * (2 ^ m : ℝ) ^ 13 ≤ 1 := by
    by_cases hi : i ≤ m
    · obtain ⟨x, hx, hsmall⟩ := h (y i) (hy i hi).1 (hy i hi).2
      refine ⟨x, fun _ => ⟨hx, le_trans ?_ hsmall.le⟩⟩
      rw [show K ^ 65 = (K ^ 5) ^ 13 by rw [← pow_mul]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' 13) (norm_nonneg _)
    · exact ⟨0,fun e => (hi e).elim⟩
  let x i := (hp i).choose
  let u i : ℂ := x i + Complex.I*y i
  have hu (i : ℕ) (hi : i ≤ m) : dist (u i) (Complex.I*j) ≤ 4 := by
    obtain ⟨a,b⟩ := (show x i ∈ Set.Icc (-2:ℝ) 3 from ((hp i).choose_spec hi).1)
    refine (line_dist (x i) (y i) j).trans ?_
    obtain ⟨e,g⟩ := hy i hi
    exact (add_le_add (abs_le.mpr ⟨by linarith, b⟩) (abs_le.mpr ⟨by linarith,by linarith⟩ : |y i-j| ≤ 1)).trans (by norm_num)
  have sep (a : ℕ) (_ : a ≤ m) (b : ℕ) (_ : b ≤ m) :
      |(a:ℝ)-b| ≤ 8*m*‖u a-u b‖ := by
    have h1 := Complex.abs_im_le_norm (u a-u b)
    have im (i : ℕ) : (u i).im = y i := by simp [u]
    rw [Complex.sub_im,im,im] at h1
    unfold y at h1
    rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos hm] at h1
    nlinarith [(div_le_iff₀ hm).mp h1,norm_nonneg (u a-u b)]
  have hbound := scaled hm hu sep hw hf (B := 1) (by norm_num) (fun i hi => ((hp i).choose_spec hi).2) hb
  have hlt : K + 2 < K ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ K^2 by nlinarith) hk0.le]
  have hbig : K ^ 3 ≤ ‖f w‖ * 2 ^ m := by
    calc
      _ ≤ ‖f w‖ * K * K ^ 3 := le_mul_of_one_le_left (by positivity) hl
      _ = ‖f w‖ * K ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn'.le (norm_nonneg _)
  exact (not_le.mpr hlt) (hbig.trans (by simpa only [mul_one] using hbound))
end TR

namespace TR
open Real Finset
noncomputable section
def turn (n : ℕ) := Int.fract ((n : ℝ) * √2)

set_option maxHeartbeats 500000 in
private lemma turn_gap {i j K : ℕ} (hi : i < K) (hj : j < K) (h : i ≠ j) :
    1 ≤ 4*(K:ℝ)*|turn i - turn j| := by
  let m := (i:ℤ) - j
  let b := ⌊(i:ℝ)*√2⌋ - ⌊(j:ℝ)*√2⌋
  let w := (m:ℝ)*√2
  have hm : m ≠ 0 := by unfold m; omega
  have hw : Irrational w := irrational_sqrt_two.intCast_mul hm
  have hh : w^2 = (m:ℝ)^2*2 := by unfold w; rw [mul_pow,sq_sqrt (by norm_num)]
  have nz : 2*m^2-b^2 ≠ 0 := by
    intro he
    have he' : 2*(m:ℝ)^2-(b:ℝ)^2 = 0 := by exact_mod_cast he
    have heq : w^2 = (b:ℝ)^2 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ heq with e | e
    · exact hw.ne_int b e
    · exact hw.ne_int (-b) (by push_cast; exact e)
  have hl : (1:ℤ) ≤ |2*m^2-b^2| := by
    have := abs_pos.mpr nz
    omega
  have hn : (1:ℝ) ≤ |2*(m:ℝ)^2-(b:ℝ)^2| := by exact_mod_cast hl
  have e : turn i - turn j = w - b := by
    unfold turn Int.fract w m b
    push_cast
    ring
  have hp (n : ℕ) (hn : n < K) : (n:ℝ)*√2 ≤ 2*K := by
    have hs : √2 ≤ 2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have hn' : (n:ℝ) ≤ K := by exact_mod_cast hn.le
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]
  have hu : |w+(b:ℝ)| ≤ 4*K := by
    have fi := Int.floor_le ((i:ℝ)*√2)
    have fj := Int.floor_le ((j:ℝ)*√2)
    have pi : 0 ≤ (⌊(i:ℝ)*√2⌋:ℝ) := by
      exact_mod_cast (Int.floor_nonneg.mpr (by positivity : 0 ≤ (i:ℝ)*√2))
    have pj : 0 ≤ (⌊(j:ℝ)*√2⌋:ℝ) := by
      exact_mod_cast (Int.floor_nonneg.mpr (by positivity : 0 ≤ (j:ℝ)*√2))
    unfold w m b
    push_cast
    rw [abs_le]
    constructor <;> linarith [hp i hi,hp j hj]
  have eq : 2*(m:ℝ)^2-(b:ℝ)^2 = (w+b)*(w-b) := by
    rw [← sq_sub_sq,hh]; ring
  rw [eq,abs_mul] at hn
  rw [e]
  exact hn.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

private lemma ordered_turns (K : ℕ) (hk : 1 ≤ K) :
    ∃ x : Fin K → ℝ, (∀ i, ∃ n < K, turn n = x i) ∧
    ∀ i j, i < j → (j.val:ℝ)-i.val ≤ 4*K*(x j-x i) := by
  classical
  let S := (range K).image turn
  have hs : S.card = K := by
    unfold S
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    by_contra h
    have hm := turn_gap (mem_range.mp hi) (mem_range.mp hj) h
    norm_num [he] at hm
  let x := S.orderEmbOfFin hs
  have hx (i : Fin K) : ∃ n < K, turn n = x i := by
    simpa only [S,mem_image,mem_range] using S.orderEmbOfFin_mem hs i
  refine ⟨x,hx,?_⟩
  have gap (i j : Fin K) (h : i < j) : 1 ≤ 4*K*(x j-x i) := by
    obtain ⟨n,hn,en⟩ := hx i
    obtain ⟨m,hm,em⟩ := hx j
    have hlt := x.strictMono h
    have hne : m ≠ n := by intro e; subst m; linarith
    have hgap := turn_gap hm hn hne
    rwa [em,en,abs_of_pos (sub_pos.mpr hlt)] at hgap
  have hmono : Monotone (fun i : Fin K => 4*K*x i - i.val) := by
    cases K with
    | zero => omega
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hz := gap i.castSucc i.succ Fin.castSucc_lt_succ
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
      push_cast at hz
      linarith
  intro i j h
  have hz := hmono h.le
  dsimp at hz
  linarith
end
end TR

namespace TR
open Real
set_option maxHeartbeats 600000 in
theorem rotation_nodes (R : ℝ → ℂ) (δ : ℝ) (hd : 0 ≤ δ)
    (h : ∀ t : ℝ, t = 0 ∨ t = 1 ∨ t = Real.sqrt 2 → ∀ x ∈ Set.Icc (-2:ℝ) 3,
      t-x ∈ Set.Icc (-2:ℝ) 3 → ‖R x + star (R (t-x))‖ ≤ δ)
    (K : ℕ) (hk : 1 ≤ K) :
    ∃ x : Fin K → ℝ, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i j, i < j → (j.val:ℝ)-i.val ≤ 4*K*(x j-x i)) ∧
      ∀ i, ‖R (x i)-R 0‖ ≤ 6*K*δ := by
  have jump (x y s t : ℝ) (hs : s = 0 ∨ s = 1 ∨ s = √2)
      (ht : t = 0 ∨ t = 1 ∨ t = √2)
      (hx : x ∈ Set.Icc (-2:ℝ) 3) (hy : y ∈ Set.Icc (-2:ℝ) 3)
      (hz : s-x ∈ Set.Icc (-2:ℝ) 3) (he : t-y = s-x) :
      ‖R y - R x‖ ≤ 2*δ := by
    have h₁ := h s hs x hx hz
    have h₂ := h t ht y hy (by rwa [he])
    rw [he] at h₂
    rw [← add_sub_add_right_eq_sub (R y) (R x) (star (R (s-x))),two_mul]
    exact (norm_sub_le ..).trans (add_le_add h₂ h₁)
  have step (x : ℝ) (hx : 1 ≤ x) (hu : x ≤ 3) :
      ‖R (x-1)-R x‖ ≤ 2*δ :=
    jump x (x-1) 1 0 (.inr (.inl rfl)) (.inl rfl)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by ring)
  have reduce (x : ℝ) (hx : 1 ≤ x) (hu : x < 3) :
      ‖R (Int.fract x)-R x‖ ≤ 4*δ := by
    by_cases low : x < 2
    · have e : Int.fract x = x-1 := (Int.fract_eq_iff.mpr
        ⟨by linarith, by linarith, 1, by push_cast; ring⟩)
      rw [e]
      exact (step x hx hu.le).trans (by linarith)
    have e : Int.fract x = (x-1)-1 := Int.fract_eq_iff.mpr
        ⟨by linarith, by linarith, 2, by push_cast; ring⟩
    rw [e,← sub_add_sub_cancel (R ((x-1)-1)) (R (x-1)) (R x)]
    exact (norm_add_le ..).trans ((add_le_add (step (x-1) (by linarith) (by linarith))
      (step x hx hu.le)).trans (by linarith))
  have orbit (n : ℕ) : ‖R (turn n)-R 0‖ ≤ 6*n*δ := by
    induction n with
    | zero => simp [turn]
    | succ n ih =>
      have h₁ : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
      have h₂ : √2 ≤ 2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      have lo : 0 ≤ turn n := Int.fract_nonneg _
      have hi : turn n < 1 := Int.fract_lt_one _
      have j := jump (turn n) (turn n + √2) 0 (√2) (.inl rfl) (.inr (.inr rfl))
        (by constructor <;> linarith) (by constructor <;> linarith)
        (by constructor <;> linarith) (by ring)
      have a := reduce (turn n + √2) (by linarith) (by linarith)
      have e : turn (n+1) = Int.fract (turn n + √2) := by
        simp [turn,add_mul,Int.fract_fract_add]
      rw [e]
      have t := norm_sub_le_norm_sub_add_norm_sub (R (Int.fract (turn n+√2)))
        (R (turn n+√2)) (R 0)
      have t' := norm_sub_le_norm_sub_add_norm_sub (R (turn n+√2)) (R (turn n)) (R 0)
      push_cast
      linarith only [t,t',a,j,ih]
  obtain ⟨x,hx,hg⟩ := ordered_turns K hk
  refine ⟨x,?_,hg,?_⟩
  · intro i
    obtain ⟨n,_,e⟩ := hx i
    rw [← e]
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  · intro i
    obtain ⟨n,hn,e⟩ := hx i
    rw [← e]
    exact (orbit n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le) (by norm_num)) hd)

end TR

namespace TR
theorem ratio_reflect {u v a b : ℂ} {m ε : ℝ}
    (hm : 0 < m) (hu : m ≤ ‖u‖) (ha : m ≤ ‖a‖)
    (h : ‖u * star b + v * star a‖ ≤ ε) :
    ‖v/u + star (b/a)‖ ≤ ε/(m*m) := by
  have hu' : u ≠ 0 := norm_pos_iff.mp (hm.trans_le hu)
  have ha' : star a ≠ 0 := star_ne_zero.mpr (norm_pos_iff.mp (hm.trans_le ha))
  have he : (v/u + star (b/a)) * (u * star a) = u * star b + v * star a := by
    rw [star_div₀]
    field_simp
    <;> ring
  rw [le_div_iff₀ (mul_pos hm hm)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hu ha hm.le (norm_nonneg _))
    (norm_nonneg _)).trans ?_
  rw [← norm_star a,← norm_mul,← norm_mul,he]
  exact h

end TR

namespace TR
set_option maxHeartbeats 600000 in
theorem line_nodes {U V : ℂ → ℂ} {b δ y j : ℝ} (hb : 0 < b) (hd : 0 ≤ δ)
    (hjy : j ≤ y) (hyj : y ≤ j+1)
    (hu : ∀ x ∈ Set.Icc (-2:ℝ) 3, 1 ≤ ‖U (x + Complex.I*y)‖ * b)
    (h : ∀ t : ℝ, t = 0 ∨ t = 1 ∨ t = Real.sqrt 2 → ∀ x ∈ Set.Icc (-2:ℝ) 3,
      t-x ∈ Set.Icc (-2:ℝ) 3 →
      ‖U (x+Complex.I*y)*star (V ((t-x:ℝ)+Complex.I*y)) +
        V (x+Complex.I*y)*star (U ((t-x:ℝ)+Complex.I*y))‖ ≤ δ)
    (m : ℕ) (hm : 0 < (m:ℝ)) :
    ∃ u : ℕ → ℂ, (∀ i ≤ m, dist (u i) (Complex.I*j) ≤ 4) ∧
      (∀ i ≤ m, ∀ l ≤ m, |(i:ℝ)-l| ≤ 8*m*‖u i-u l‖) ∧
      (∀ i ≤ m, ‖V (u i)/U (u i)-V (Complex.I*y)/U (Complex.I*y)‖ ≤ 12*m*δ*b^2) ∧
      ∀ i ≤ m, U (u i) ≠ 0 := by
  let R (x : ℝ) := V (x+Complex.I*y) / U (x+Complex.I*y)
  have ht (x : ℝ) (hx : x ∈ Set.Icc (-2:ℝ) 3) :
      1/b ≤ ‖U (x+Complex.I*y)‖ := (div_le_iff₀ hb).mpr (hu x hx)
  have hr (t : ℝ) (ht' : t = 0 ∨ t = 1 ∨ t = Real.sqrt 2)
      (x : ℝ) (hx : x ∈ Set.Icc (-2:ℝ) 3) (hz : t-x ∈ Set.Icc (-2:ℝ) 3) :
      ‖R x + star (R (t-x))‖ ≤ δ/(1/b*(1/b)) :=
    ratio_reflect (by positivity) (ht x hx) (ht _ hz) (h t ht' x hx hz)
  obtain ⟨x,hx,hs,hg⟩ := rotation_nodes R _ (by positivity) hr (m+1) (by omega)
  let idx (i : ℕ) : Fin (m+1) := ⟨min i m,by omega⟩
  let u := fun i => (x (idx i):ℂ) + Complex.I*y
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from (Nat.cast_pos.mp hm))
  have h2 (i : ℕ) : x (idx i) ∈ Set.Icc (-2:ℝ) 3 := by
    obtain ⟨a,b⟩ := hx (idx i)
    constructor <;> linarith
  have gap (i l : ℕ) (hi : i ≤ m) (hl : l ≤ m) (hil : i ≤ l) :
      (l:ℝ)-i ≤ 8*m*‖u l-u i‖ := by
    rcases hil.eq_or_lt with e|e
    · subst l; simp
    have hlt : idx i < idx l := by
      change min i m < min l m
      rwa [min_eq_left hi,min_eq_left hl]
    have hsep := hs (idx i) (idx l) hlt
    simp only [idx,min_eq_left hi,min_eq_left hl] at hsep
    have hreal : (u l-u i).re = x (idx l) - x (idx i) := by simp [u]
    have he : x (idx l)-x (idx i) ≤ ‖u l-u i‖ :=
      by rw [← hreal]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hlim : 4*((m+1:ℕ):ℝ) ≤ 8*m := by push_cast; linarith
    refine hsep.trans ?_
    simpa only [idx,min_eq_left hi,min_eq_left hl] using
      (mul_le_mul_of_nonneg_left he (show 0 ≤ 4*((m+1:ℕ):ℝ) by positivity)).trans
        (mul_le_mul_of_nonneg_right hlim (norm_nonneg _))
  refine ⟨u,?_,?_,?_,?_⟩
  · intro i _
    obtain ⟨a,c⟩ := hx (idx i)
    apply (line_dist (x (idx i)) y j).trans
    rw [abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr hjy)]
    linarith
  · intro i hi l hl
    rcases le_total l i with hil|hil
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hil : (l:ℝ) ≤ i))]
      exact gap l i hl hi hil
    · rw [abs_sub_comm,norm_sub_rev,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hil : (i:ℝ) ≤ l))]
      exact gap i l hi hl hil
  · intro i _
    have e : R 0 = V (Complex.I*y)/U (Complex.I*y) := by simp [R]
    rw [← e]
    refine (hg (idx i)).trans ?_
    rw [show δ/(1/b*(1/b)) = δ*b^2 by field_simp]
    push_cast
    have hmul := mul_le_mul_of_nonneg_right (show 6*((m:ℝ)+1) ≤ 12*m by linarith)
      (show 0 ≤ δ*b^2 by positivity)
    linarith only [hmul]
  · intro i _
    exact norm_pos_iff.mp ((by positivity : (0:ℝ)<1/b).trans_le (ht _ (h2 i)))

end TR

namespace TR
set_option maxRecDepth 4500 in
lemma disk_bound {K M δ S r t : ℝ} (hk : 2 ≤ K) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hs : K^100 ≤ S) (hs' : S ≤ K^101) (hr : 0 ≤ r) (hr' : r ≤ S)
    (h : t*S ≤ M*K+M*K*K^65*K+2*(12*r*(K*δ)*(K^65)^2*K*S^13)) :
    t ≤ M/K^25+K^1600*δ := by
  have k : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have sp : 1 ≤ S := (one_le_pow₀ k).trans hs
  have s : 0 < S := by linarith
  apply le_of_mul_le_mul_right _ s
  rw [add_mul]
  apply h.trans
  apply add_le_add
  · calc
      _ ≤ M*K*K^65*K + M*K*K^65*K := by
        exact add_le_add (le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ k))
          (le_mul_of_one_le_right (by positivity) k)) le_rfl
      _ = 2*(M*K^67) := by ring
      _ ≤ K*(M*K^67) := by gcongr
      _ = M/K^25*K^93 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ k (by decide : 93 ≤ 100)).trans hs) (by positivity)
  · calc
      _ ≤ 2*(12*K^101*(K*δ)*(K^65)^2*K*(K^101)^13) := by
        have := hr'.trans hs'
        gcongr
      _ = 24*(K^1546*δ) := by ring
      _ ≤ K^5*(K^1546*δ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by norm_num : (24:ℝ) ≤ 2^5) (pow_le_pow_left₀ (by norm_num) hk _)
      _ = K^1551*δ := by ring
      _ ≤ K^1600*δ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ k (by decide)) hd
      _ ≤ _ := le_mul_of_one_le_right (by positivity) sp
end TR
namespace TR
set_option maxRecDepth 4500 in
set_option maxHeartbeats 650000 in
lemma disk {K M δ j : ℝ} {w : ℂ} {U V : ℂ → ℂ}
    (hk : 2 ≤ K) (hM : 0 ≤ M) (hd : 0 ≤ δ)
    (hu : Differentiable ℂ U) (hv : Differentiable ℂ V)
    (bu : ∀ z, dist z (Complex.I*j) ≤ 20 → ‖U z‖ ≤ K)
    (bv : ∀ z, dist z (Complex.I*j) ≤ 20 → ‖V z‖ ≤ M*K)
    (hw : dist w (Complex.I*j) ≤ 1) (hl : 1 ≤ ‖U w‖*K)
    (h : ∀ y t : ℝ, t = 0 ∨ t = 1 ∨ t = Real.sqrt 2 → ∀ x ∈ Set.Icc (-2:ℝ) 3,
      t-x ∈ Set.Icc (-2:ℝ) 3 →
      ‖U (x+Complex.I*y)*star (V ((t-x:ℝ)+Complex.I*y)) +
        V (x+Complex.I*y)*star (U ((t-x:ℝ)+Complex.I*y))‖ ≤ K*δ)
    (z : ℂ) (hz : ‖z-w‖ ≤ 2) :
    let E := M/K^25+K^1600*δ
    ‖U z‖ ≤ K ∧ ‖V z-V w/U w*U z‖ ≤ E+E*K*K := by
  intro E
  have kp : 0 < K := by linarith
  have k : 1 ≤ K := by linarith
  have h4 : dist w (Complex.I*j) ≤ 4 := by linarith
  obtain ⟨y,hy,hy',hyu⟩ := good_line hk hu (fun t ht => bu t (Metric.mem_sphere.mp ht).le) h4 hl
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (one_le_pow₀ k (n := 100)) (by norm_num : (1 : ℝ) < 2)
  let m := n+1
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hs : (2:ℝ)^m ≤ K^101 := by
    unfold m
    rw [pow_succ,show K^101 = K^100*K by ring]
    exact mul_le_mul hn hk (by norm_num) (by positivity)
  obtain ⟨u,huc,sep,hr,hnz⟩ := line_nodes (V := V) (by positivity) (by positivity) hy hy' hyu (h y) m hm
  let a := V (Complex.I*y)/U (Complex.I*y)
  let g := fun t => V t-a*U t
  have hg : Differentiable ℂ g := hv.sub (hu.const_mul a)
  have ratio (t : ℂ) (ht : U t ≠ 0) :
      ‖V t/U t-a‖*‖U t‖ = ‖g t‖ := by
    rw [← norm_mul,sub_mul,div_mul_cancel₀ _ ht]
  have ha : ‖a‖ ≤ M*K*K^65 := by
    have h0 := hyu 0 (by constructor <;> norm_num)
    rw [Complex.ofReal_zero,zero_add] at h0
    have hp : 0 < ‖U (Complex.I*y)‖ := pos_of_mul_pos_left (by linarith : 0 < ‖U (Complex.I*y)‖*K^65) (by positivity)
    have hyc : dist (Complex.I*y) (Complex.I*j) ≤ 20 := by
      rw [dist_eq_norm_sub,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr (by constructor <;> linarith)
    unfold a
    rw [norm_div,div_le_iff₀ hp,mul_assoc,mul_comm (K^65)]
    exact (bv _ hyc).trans (le_mul_of_one_le_right (by positivity) h0)
  have he (t : ℂ) (ht : dist t (Complex.I*j) ≤ 4) : ‖g t‖ ≤ E := by
    apply disk_bound (S := 2^m) (r := m) hk hM hd hn'.le hs hm.le
    · exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    apply scaled hm huc sep ht hg (by positivity)
    · intro i hi
      rw [← ratio _ (hnz i hi)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hr i hi) (bu _ ((huc i hi).trans (by norm_num))) (norm_nonneg _) (by positivity)) (by positivity)
    · intro v hv'
      have h20 := (Metric.mem_sphere.mp hv').le
      refine (norm_sub_le _ _).trans (add_le_add (bv _ h20) ?_)
      rw [norm_mul]
      exact mul_le_mul ha (bu _ h20) (norm_nonneg _) (by positivity)
  have hw0 : U w ≠ 0 := by intro e; rw [e,norm_zero,zero_mul] at hl; norm_num at hl
  have hwa : ‖V w/U w-a‖ ≤ E*K := by
    calc
      _ ≤ ‖V w/U w-a‖*(‖U w‖*K) := le_mul_of_one_le_right (norm_nonneg _) hl
      _ ≤ _ := by rw [← mul_assoc,ratio w hw0]; exact mul_le_mul_of_nonneg_right (he w h4) kp.le
  have hzc : dist z (Complex.I*j) ≤ 4 := by
    rw [← dist_eq_norm_sub] at hz
    exact (dist_triangle z w _).trans (by linarith)
  have huz := bu z (hzc.trans (by norm_num))
  refine ⟨huz,?_⟩
  rw [show V z-V w/U w*U z = g z-(V w/U w-a)*U z by unfold g; ring]
  refine (norm_sub_le _ _).trans (add_le_add (he z hzc) ?_)
  rw [norm_mul]
  exact mul_le_mul hwa huz (norm_nonneg _) ((norm_nonneg _).trans hwa)
end TR

namespace TR
open Polynomial Finset

private lemma linear_prod_coeff (x : ℕ → ℂ) (S : Finset ℕ) (h : ∀ i ∈ S, ‖x i‖ ≤ 2) :
    ∀ k : ℕ, ‖(∏ i ∈ S, (X - C (x i))).coeff k‖ ≤ 3^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro k
    rw [prod_empty,Polynomial.coeff_one]
    split <;> simp
  | @insert i S hi ih =>
    have hxi := h i (mem_insert_self ..)
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    intro k
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    let P := ∏ j ∈ S, (X-C (x j))
    change ‖((X - C (x i))*P).coeff k‖ ≤ _
    have hb (j : ℕ) : ‖x i * P.coeff j‖ ≤ 2 * 3^S.card := by
      rw [norm_mul]
      exact mul_le_mul hxi (hs j) (norm_nonneg _) (by norm_num)
    cases k with
    | zero =>
      rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub,norm_neg]
      linarith [hb 0,show 0 ≤ (3:ℝ)^S.card by positivity]
    | succ k =>
      rw [coeff_X_sub_C_mul]
      exact (norm_sub_le ..).trans ((add_le_add (hs k) (hb (k+1))).trans (by linarith))

private lemma basis_coeff {x : ℕ → ℂ} {m : ℕ} (hm : 0 < (m:ℝ))
    (sep : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ)-j| ≤ 8*m*‖x i - x j‖)
    (hn : ∀ i ≤ m, ‖x i‖ ≤ 2) (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    ‖(Lagrange.basis (range (m+1)) x i).coeff k‖ ≤ 216^m := by
  let S := (range (m+1)).erase i
  have hc : S.card = m := by
    rw [show S = _ from rfl,card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)),card_range]
    rfl
  have hp := linear_prod_coeff x S (fun j hj =>
    hn j (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2))) k
  rw [hc] at hp
  have hden : 1 ≤ 72^m * ∏ j ∈ S, ‖x i - x j‖ := denom hm sep i hi
  have hpos : 0 < ∏ j ∈ S, ‖x i - x j‖ := by
    by_contra! he
    have hz := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (72:ℝ)^m by positivity) he
    linarith
  have inv : (∏ j ∈ S, ‖x i - x j‖)⁻¹ ≤ 72^m := by
    rw [← one_div,div_le_iff₀ hpos]
    exact hden
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [prod_mul_distrib,← map_prod,coeff_C_mul,norm_mul,norm_prod]
  simp only [norm_inv,prod_inv_distrib]
  exact (mul_le_mul inv hp (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← mul_pow]; norm_num)

end TR

namespace TR
open Polynomial Finset

set_option maxHeartbeats 900000 in
theorem coeff_bound (N m : ℕ) (hN : 2 ≤ N) (hm : 2^m ≤ N)
    (a : ℕ → ℂ) (k : ℕ) (hk : k ≤ m) :
    ∃ x ∈ Set.Icc (1:ℝ) 2, ‖a k‖ ≤ (N:ℝ)^10 * ‖∑ i ∈ range (m+1), a i * (x:ℂ)^i‖ := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  by_cases mz : m = 0
  · subst m
    have kz : k = 0 := by omega
    refine ⟨1,⟨le_rfl,by norm_num⟩,?_⟩
    simpa [kz] using (le_mul_of_one_le_left (norm_nonneg (a 0)) (one_le_pow₀ hn (n := 10)))
  have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero mz
  let u (i : ℕ) := 1+(i:ℝ)/m
  let x (i : ℕ) := (u i : ℂ)
  have hu (i : ℕ) (hi : i ≤ m) : u i ∈ Set.Icc (1:ℝ) 2 := by
    unfold u
    have hb := (div_le_one mp).mpr (show (i:ℝ) ≤ m by exact_mod_cast hi)
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  have hx (i : ℕ) (hi : i ≤ m) : ‖x i‖ ≤ 2 := by
    obtain ⟨h1,h2⟩ := hu i hi
    rw [show x i = (u i:ℂ) from rfl, Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ u i)]
    exact h2
  have sep (i : ℕ) (_ : i ≤ m) (j : ℕ) (_ : j ≤ m) :
      |(i : ℝ)-j| ≤ 8*m*‖x i - x j‖ := by
    unfold x u
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,add_sub_add_left_eq_sub,
        ← sub_div,abs_div,abs_of_pos mp,← mul_div_assoc]
    field_simp
    linarith [abs_nonneg ((i:ℝ)-j)]
  let S := range (m+1)
  let P : Polynomial ℂ := ∑ i ∈ S, C (a i) * X^i
  have inj : Set.InjOn x S := by
    intro i hi j hj e
    have hh := sep i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [e,sub_self,norm_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
    exact_mod_cast hh
  have hc : S.card = m+1 := card_range _
  have hp : P.degree < S.card := by
    have he : P.natDegree ≤ m := by
      refine natDegree_sum_le_of_forall_le S _ ?_
      intro i hi
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hi))
    rw [hc]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le he))
  have hcoeff : P.coeff k = a k := by
    unfold P
    rw [← lcoeff_apply,map_sum]
    simp [S,Nat.lt_succ_of_le hk]
  obtain ⟨j,hj,maxj⟩ := exists_max_image S (fun i => ‖P.eval (x i)‖) (by
    exact ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine ⟨u j,hu j hj',?_⟩
  have e : P.eval (x j) = ∑ i ∈ range (m+1), a i * (u j:ℂ)^i := by
    simp [P,x,S,eval_finsetSum]
  rw [← e,← hcoeff]
  have hb : (S.card:ℝ) * (216:ℝ)^m ≤ (N:ℝ)^10 := by
    have hc' : (S.card:ℝ) ≤ (2:ℝ)^m := by
      rw [hc]
      exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
    calc
      _ ≤ (2:ℝ)^m * 216^m := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ ≤ ((2:ℝ)^10)^m := by rw [← mul_pow]; gcongr; norm_num
      _ = ((2:ℝ)^m)^10 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _
  have hp' := congrArg (fun Q : Polynomial ℂ => Q.coeff k) (Lagrange.eq_interpolate inj hp)
  change P.coeff k = (Lagrange.interpolate S x (fun i => P.eval (x i))).coeff k at hp'
  rw [hp',Lagrange.interpolate_apply,← lcoeff_apply,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, ‖P.eval (x j)‖ * (216:ℝ)^m := by
      apply sum_le_sum
      intro i hi
      rw [lcoeff_apply,coeff_C_mul,norm_mul]
      exact mul_le_mul (maxj i hi) (basis_coeff mp sep hx i
        (Nat.le_of_lt_succ (mem_range.mp hi)) k) (norm_nonneg _) (norm_nonneg _)
    _ = ((S.card:ℝ)*216^m) * ‖P.eval (x j)‖ := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end TR

namespace TR
open Finset Real

theorem exp_coeff_bound (N q d : ℕ) (hq : Nat.Prime q) (hN : 2 ≤ N) (hd : q^d ≤ N)
    (w : ℕ → ℂ) (k : ℕ) (hk : k ≤ d) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, ‖w k‖ ≤ (N:ℝ)^10 *
      ‖∑ i ∈ range (d+1), w i * Complex.exp ((x:ℂ) * Real.log ((q^i:ℕ):ℝ))‖ := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hl : 0 < log (q:ℝ) := log_pos (by linarith)
  have hp : 2^d ≤ N := (Nat.pow_le_pow_left hq.two_le d).trans hd
  obtain ⟨a,⟨ha,hb⟩,h⟩ := coeff_bound N d hN hp w k hk
  have ha0 : 0 < a := by linarith
  let x := log a/log q
  have e : x * log q = log a := div_mul_cancel₀ _ hl.ne'
  have hl' := log_le_log ha0 (hb.trans h2)
  refine ⟨x,⟨div_nonneg (log_nonneg ha) hl.le,(div_le_one hl).mpr hl'⟩,?_⟩
  have pow (i : ℕ) : Complex.exp ((x:ℂ) * Real.log ((q^i:ℕ):ℝ)) = (a:ℂ)^i := by
    rw [Nat.cast_pow,Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,mul_left_comm,
      Complex.exp_nat_mul,← Complex.ofReal_mul,e,← Complex.ofReal_exp,Real.exp_log ha0]
  simp_rw [pow]
  exact h

theorem exp_coeff_base (N q d : ℕ) (hq : Nat.Prime q) (hN : 2 ≤ N) (hd : q^d ≤ N)
    (w : ℕ → ℂ) (k : ℕ) (hk : k ≤ d) (b : ℕ) (hb : 0 < b) (j : ℕ) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, ‖w k‖ ≤ (N:ℝ)^10 * ‖∑ i ∈ range (d+1),
      w i * Complex.exp (((x:ℂ)+ Complex.I*j) * Real.log ((b*q^i:ℕ):ℝ))‖ := by
  let a := fun i : ℕ => w i * Complex.exp (Complex.I*j * Real.log ((b*q^i:ℕ):ℝ))
  obtain ⟨x,hx,h⟩ := exp_coeff_bound N q d hq hN hd a k hk
  have hn : ‖a k‖ = ‖w k‖ := by
    simp [a,norm_mul,Complex.norm_exp,Complex.mul_re]
  have hq0 := hq.pos
  let B := Complex.exp ((x:ℂ)*Real.log (b:ℝ))
  have hB : 1 ≤ ‖B‖ := by
    rw [show B = _ from rfl,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hx.1
      (Real.log_nonneg (by exact_mod_cast hb : 1 ≤ (b:ℝ))))
  have e (i : ℕ) :
      w i * Complex.exp (((x:ℂ)+ Complex.I*j) * Real.log ((b*q^i:ℕ):ℝ)) =
        B * (a i * Complex.exp ((x:ℂ) * Real.log ((q^i:ℕ):ℝ))) := by
    unfold B a
    rw [add_mul,Complex.exp_add]
    have hel : Complex.exp ((x:ℂ)*Real.log ((b*q^i:ℕ):ℝ)) =
        Complex.exp ((x:ℂ)*Real.log (b:ℝ)) * Complex.exp ((x:ℂ)*Real.log ((q^i:ℕ):ℝ)) := by
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Complex.ofReal_add,
        mul_add,Complex.exp_add]
    rw [hel]
    ring
  refine ⟨x,hx,?_⟩
  rw [hn] at h
  simp_rw [e]
  rw [← Finset.mul_sum,norm_mul]
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (norm_nonneg _) hB) (by positivity))

end TR

namespace TR
open Finset

private lemma grp_repr {N q : ℕ} (hq : Nat.Prime q) (n : ℕ) (hn : n ∈ Icc 1 N) :
    ∃ b ∈ Icc 1 N, ¬ q ∣ b ∧ ∃ k ∈ range (Nat.log q N + 1), b*q^k = n := by
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  obtain ⟨k,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) q hq.ne_one
  have hb1 : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h] at hb; exact hb (dvd_zero _))
  have hb2 := Nat.le_mul_of_pos_left b (pow_pos hq.pos k)
  have hk := Nat.le_log_of_pow_le hq.one_lt ((Nat.le_mul_of_pos_right _ hb1).trans hn2)
  exact ⟨b,mem_Icc.mpr ⟨hb1,hb2.trans hn2⟩,hb,k,mem_range.mpr (by omega),mul_comm _ _⟩

private lemma grp_unique {q : ℕ} (hq : Nat.Prime q) {b k : ℕ} (h : ¬q ∣ b) :
    (b*q^k).factorization q = k := by
  have hb : b ≠ 0 := by intro h0; rw [h0] at h; exact h (dvd_zero _)
  rw [Nat.factorization_mul hb (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h,Nat.factorization_pow_self hq,zero_add]

private lemma grp_width {q : ℕ} (hq : Nat.Prime q) {b k p : ℕ} (h : ¬q ∣ b) (hp : p ≠ q) :
    (b*q^k).factorization p = b.factorization p := by
  have hb : b ≠ 0 := by intro h0; rw [h0] at h; exact h (dvd_zero _)
  rw [Nat.factorization_mul hb (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,
    hq.factorization_pow,Finsupp.single_eq_of_ne hp,add_zero]

private lemma grp_sum {N q : ℕ} (hq : Nat.Prime q) (T s : Finset ℕ)
    (hs : ∀ b, b ∈ s ↔ b ∈ Icc 1 N ∧ ¬ q ∣ b ∧ ∃ k ∈ range (Nat.log q N + 1), b*q^k ∈ T)
    (ht : T ⊆ Icc 1 N) (f : ℕ → ℂ) :
    (∑ b ∈ s, ∑ k ∈ range (Nat.log q N + 1), if b*q^k ∈ T then f (b*q^k) else 0) =
      ∑ n ∈ T, f n := by
  let g := fun p : ℕ × ℕ => p.1 * q^p.2
  let S := (s ×ˢ range (Nat.log q N + 1)).filter fun p => g p ∈ T
  have him : S.image g = T := by
    ext n
    constructor
    · intro hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp hp).2
    · intro hn
      obtain ⟨b,hb,hqb,k,hk,rfl⟩ := grp_repr hq _ (ht hn)
      have hbs := (hs b).mpr ⟨hb,hqb,k,hk,hn⟩
      exact mem_image.mpr ⟨(b,k),mem_filter.mpr ⟨mem_product.mpr ⟨hbs,hk⟩,hn⟩,rfl⟩
  have hinj : Set.InjOn g ↑S := by
    rintro ⟨b,k⟩ hb ⟨c,l⟩ hc (h : b*q^k = c*q^l)
    have hb' := ((hs b).mp (mem_product.mp (mem_filter.mp hb).1).1).2.1
    have hc' := ((hs c).mp (mem_product.mp (mem_filter.mp hc).1).1).2.1
    have he : k = l := by rw [←grp_unique (k:=k) hq hb', h, grp_unique hq hc']
    subst l
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos k) h) rfl
  calc
    _ = ∑ p ∈ S, f (g p) := by
      unfold S
      rw [sum_filter,sum_product]
    _ = _ := by rw [←sum_image hinj,him]

private lemma grp_max {N : ℕ} (hN : 2 ≤ N) (s : Finset ℕ) (hsub : s ⊆ Icc 1 N)
    (a : ℕ → ℂ) (b : ℕ) (hb : b ∈ s) (h : 1 ≤ (N:ℝ)^11 * ‖a b‖) :
    ∃ c ∈ s, ((N:ℝ)^13)⁻¹ ≤ ‖a c‖ ∧ ∀ d ∈ s, (d:ℝ)^2*‖a d‖ ≤ (c:ℝ)^2*‖a c‖ := by
  obtain ⟨c,hc,hm⟩ := exists_max_image s (fun d => (d:ℝ)^2 * ‖a d‖) ⟨b,hb⟩
  refine ⟨c,hc,?_,hm⟩
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp (hsub hb)).1
  have hc2 : (c:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp (hsub hc)).2
  apply (inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ)<(N:ℝ)^13)).mpr
  calc
    _ ≤ (N:ℝ)^11 * ‖a b‖ := h
    _ ≤ (N:ℝ)^11 * ((b:ℝ)^2 * ‖a b‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hb1)
    _ ≤ (N:ℝ)^11 * ((c:ℝ)^2 * ‖a c‖) := mul_le_mul_of_nonneg_left (hm b hb) (by positivity)
    _ ≤ (N:ℝ)^11 * ((N:ℝ)^2 * ‖a c‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc2 _) (norm_nonneg _)
    _ = _ := by ring
theorem grouping {N q D : ℕ} (hN : 2 ≤ N) (hq : Nat.Prime q) (u : ℕ → ℝ)
    (hu : ∀ n ∈ Icc 1 N, 0 ≤ u n) (hs : ∑ n ∈ Icc 1 N, u n = 2)
    (hw : ∀ b ∈ Icc 1 N, u b ≠ 0 → ∀ c ∈ Icc 1 N, u c ≠ 0 →
      ∀ p : ℕ, Nat.Prime p → p ≠ q → b.factorization p ≤ c.factorization p + D)
    (j : ℕ) :
    ∃ (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ), x ∈ Set.Icc (0:ℝ) 1 ∧ s ⊆ Icc 1 N ∧
      (∀ b ∈ s, ¬ q ∣ b) ∧
      (∀ b ∈ s, ∀ c ∈ s, ∀ p : ℕ, Nat.Prime p → p ≠ q →
        b.factorization p ≤ c.factorization p + D) ∧
      (∃ b ∈ s, ((N:ℝ)^13)⁻¹ ≤ ‖a b‖ ∧ ∀ c ∈ s, (c:ℝ)^2*‖a c‖ ≤ (b:ℝ)^2*‖a b‖) ∧
      ∀ χ : ℕ → ℂ, (∀ n h : ℕ, χ (n*q^h) = χ n) →
        ∑ b ∈ s, a b * χ b = ∑ n ∈ Icc 1 N, (u n:ℂ)*χ n*Complex.exp (((x:ℂ)+Complex.I*j)*Real.log n)
    := by
  classical
  let T := (Icc 1 N).filter fun n => u n ≠ 0
  let d := Nat.log q N
  let s := (Icc 1 N).filter fun b => ¬ q ∣ b ∧ ∃ k ∈ range (d+1), b*q^k ∈ T
  have hsub : s ⊆ Icc 1 N := filter_subset _ _
  have ht : T ⊆ Icc 1 N := filter_subset _ _
  have hpos : (0:ℝ) < N := by positivity
  have hl : ∑ _ ∈ Icc 1 N, (N:ℝ)⁻¹ ≤ ∑ n ∈ Icc 1 N, u n := by
    rw [hs,sum_const,nsmul_eq_mul,Nat.card_Icc, show N+1-1=N by omega,mul_inv_cancel₀ hpos.ne']
    norm_num
  obtain ⟨n,hn,hn'⟩ := exists_le_of_sum_le (nonempty_Icc.mpr (by omega)) hl
  have hnT : n ∈ T := mem_filter.mpr ⟨hn,(lt_of_lt_of_le (inv_pos.mpr hpos) hn').ne'⟩
  obtain ⟨b,hb,hqb,k,hk,rfl⟩ := grp_repr hq n hn
  have hbs : b ∈ s := mem_filter.mpr ⟨hb,hqb,k,hk,hnT⟩
  let w := fun b i => if b*q^i ∈ T then (u (b*q^i) : ℂ) else 0
  obtain ⟨x,hx,hlx⟩ := exp_coeff_base N q d hq hN (Nat.pow_log_le_self _ (by omega))
    (w b) k (Nat.le_of_lt_succ (mem_range.mp hk)) b (mem_Icc.mp hb).1 j
  let a := fun b => ∑ i ∈ range (d+1), w b i * Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((b*q^i:ℕ):ℝ))
  refine ⟨s,a,x,hx,hsub,fun b hb => (mem_filter.mp hb).2.1,?_,grp_max hN s hsub a b hbs ?_,?_⟩
  · intro b hb c hc p hp hpq
    obtain ⟨_,hqb,k,_,htk⟩ := mem_filter.mp hb
    obtain ⟨_,hqc,l,_,htl⟩ := mem_filter.mp hc
    obtain ⟨hbk,hbk'⟩ := mem_filter.mp htk
    obtain ⟨hcl,hcl'⟩ := mem_filter.mp htl
    have hbc := hw _ hbk hbk' _ hcl hcl' p hp hpq
    rwa [grp_width hq hqb hpq,grp_width hq hqc hpq] at hbc
  · have he : ‖w b k‖ = u (b*q^k) := by
      simp only [w,ite_eq_left hnT,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu _ hn)]
    rw [he] at hlx
    have hh : (N:ℝ)⁻¹ ≤ (N:ℝ)^10 * ‖a b‖ := hn'.trans hlx
    rw [show (N:ℝ)^11 = (N:ℝ)*(N:ℝ)^10 by ring,mul_assoc]
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hpos).mp hh
  · intro χ hχ
    let f := fun n : ℕ => (u n:ℂ)*χ n*Complex.exp (((x:ℂ)+Complex.I*j)*Real.log n)
    calc
      _ = ∑ b ∈ s, ∑ i ∈ range (d+1), if b*q^i ∈ T then f (b*q^i) else 0 := by
        refine sum_congr rfl fun c _ => ?_
        unfold a
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        by_cases hc : c*q^i ∈ T
        · simp only [f,w,ite_eq_left hc,hχ]
          ring
        · simp [w,hc]
      _ = ∑ n ∈ T, f n := grp_sum hq T s (fun _ => mem_filter) ht f
      _ = _ := by
        apply sum_subset ht
        intro n hn hn'
        have hz : u n = 0 := by
          by_contra h
          exact hn' (mem_filter.mpr ⟨hn,h⟩)
        simp [f,hz]
end TR

namespace TR
open Finset Polynomial
noncomputable section

def grid (K i : ℕ) : ℂ := Complex.exp (Complex.I * (((i:ℝ)/K:ℝ):ℂ))
lemma norm_grid (K i : ℕ) : ‖grid K i‖ = 1 := Complex.norm_exp_I_mul_ofReal _

def gap (i j : ℕ) : ℕ := if i ≤ j then j-i else i-j
lemma gap_eq (i j : ℕ) : (gap i j : ℝ) = |(i:ℝ)-j| := by
  unfold gap
  split
  · rename_i h
    rw [Nat.cast_sub h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rename_i h
    have h' := (not_le.mp h).le
    rw [Nat.cast_sub h',abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]

lemma grid_spacing {K i j : ℕ} (hi : i < K) (hj : j < K) :
    (gap i j:ℝ) ≤ 2*K*‖grid K i - grid K j‖ := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  let x := ((i:ℝ)-j)/K
  have hx : |x| = (gap i j:ℝ)/K := by
    unfold x
    rw [abs_div, abs_of_pos hp, gap_eq]
  have hxx : |x| ≤ 1 := by
    rw [hx, div_le_iff₀ hp, one_mul]
    exact_mod_cast (show gap i j ≤ K by unfold gap; split <;> omega)
  have hch : 2/Real.pi * |x| ≤ ‖Complex.exp (Complex.I * (x:ℂ)) - 1‖ := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh : |x/2| = |x|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := Real.mul_abs_le_abs_sin (x:=x/2) (by rw [hh]; linarith [Real.pi_gt_three])
    rw [hh] at h
    linarith
  have hz : (Complex.exp (Complex.I * (x:ℂ)) - 1) * grid K j = grid K i-grid K j := by
    unfold grid
    rw [sub_mul,one_mul,← Complex.exp_add]
    congr 2
    unfold x
    push_cast
    ring
  have h0 : 1/2 * |x| ≤ ‖grid K i-grid K j‖ := by
    rw [← hz,norm_mul,norm_grid,mul_one]
    exact le_trans (mul_le_mul_of_nonneg_right
      (by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]) (abs_nonneg _)) hch
  rw [hx] at h0
  field_simp at h0
  linarith

def stepCost (d : ℕ) : ℝ := Real.sqrt ((d:ℝ)+1) - Real.sqrt d
lemma step_nonneg (d : ℕ) : 0 ≤ stepCost d :=
  sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))

lemma sum_gap {K j : ℕ} (hj : j < K) :
    ∑ i ∈ range K, stepCost (gap i j) ≤ 2*Real.sqrt K := by
  have aux (S : Finset ℕ) (hsub : S ⊆ range K) (hinj : Set.InjOn (fun i => gap i j) S) :
      ∑ i ∈ S, stepCost (gap i j) ≤ Real.sqrt K := by
    rw [← sum_image hinj]
    have hs : S.image (fun i => gap i j) ⊆ range K := by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      have := mem_range.mp (hsub hi)
      apply mem_range.mpr
      change gap i j < K
      unfold gap
      split <;> omega
    apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => step_nonneg i)).trans
    have ht := sum_range_sub (fun i => Real.sqrt (i:ℝ)) K
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Real.sqrt_zero,sub_zero] at ht
    exact ht.le
  rw [← sum_filter_add_sum_filter_not (range K) (fun i => i ≤ j), two_mul]
  apply add_le_add <;> apply aux _ (filter_subset _ _) <;>
    intro a ha b hb e <;> simp only [SetLike.mem_coe,mem_filter,gap] at ha hb e <;>
    split_ifs at e <;> omega

lemma step_lower (d : ℕ) (hd : 0 < d) : 1 ≤ 3 * Real.sqrt d * stepCost d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ha := Real.sq_sqrt (show 0 ≤ (d:ℝ) by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ (d:ℝ)+1 by positivity)
  have he : Real.sqrt ((d:ℝ)+1) ≤ 2*Real.sqrt d := by
    nlinarith [Real.sqrt_nonneg (d:ℝ)]
  have hh := mul_le_mul_of_nonneg_right he (step_nonneg d)
  unfold stepCost at *
  nlinarith

def rootCost (K i j : ℕ) := 3 * Real.sqrt K * stepCost (gap i j)
lemma rootCost_nonneg (K i j : ℕ) : 0 ≤ rootCost K i j :=
  mul_nonneg (by positivity) (step_nonneg _)

lemma sum_rootCost {j K : ℕ} (hj : j < K) :
    ∑ i ∈ range K, rootCost K i j ≤ 6*K := by
  unfold rootCost
  rw [← mul_sum]
  have h := mul_le_mul_of_nonneg_left (sum_gap hj)
    (show 0 ≤ 3*Real.sqrt K by positivity)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ K by positivity)]

lemma root_bound {K i j : ℕ} (hi : i < K) (hj : j < K) {z : ℂ} (hne :
    ‖grid K j-z‖ ≤ ‖grid K i-z‖) {L : ℝ} (hL : 1 ≤ L)
    (hc : rootCost K i j ≤ L) (hs : L < Real.sqrt K) :
    max 1 ‖z‖ ≤ 5*L^2 * ‖grid K i-z‖ := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hg : 0 < gap i j := by
    by_contra! hh
    rw [rootCost,Nat.eq_zero_of_le_zero hh,stepCost] at hc
    norm_num at hc
    linarith
  have ht := norm_sub_le_norm_sub_add_norm_sub (grid K i) z (grid K j)
  rw [norm_sub_rev z] at ht
  have hdist : (gap i j:ℝ) ≤ 4*K*‖grid K i-z‖ := by
    have ht' : ‖grid K i-grid K j‖ ≤ 2*‖grid K i-z‖ := by linarith
    nlinarith [grid_spacing hi hj,mul_le_mul_of_nonneg_left ht' hp.le]
  have hstep : Real.sqrt K ≤ L * Real.sqrt (gap i j) := by
    unfold rootCost at hc
    nlinarith [mul_le_mul_of_nonneg_left (step_lower _ hg) (Real.sqrt_nonneg K),
      mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (gap i j))]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg K) hstep 2
  rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity)] at hsq
  have hone : 1 ≤ 4*L^2*‖grid K i-z‖ := by
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left hdist (sq_nonneg L)]
  have hz := norm_sub_norm_le z (grid K i)
  rw [norm_grid,norm_sub_rev] at hz
  apply max_le <;> nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ L^2 by nlinarith)
    (norm_nonneg (grid K i-z))]

lemma mult_bound (S : Multiset ℂ) (x : ℂ) (L : ℝ) (hL : 1 ≤ L)
    (h : ∀ z ∈ S, max 1 ‖z‖ ≤ 5*L^2 * ‖x-z‖) :
    (S.map (fun z => max 1 ‖z‖)).prod ≤
      (5*L^2)^S.card * ‖(S.map (x-·)).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ,
      Multiset.map_cons,Multiset.prod_cons,norm_mul]
    have hs : 0 ≤ (s.map fun z => max 1 ‖z‖).prod :=
      Multiset.prod_nonneg (by
        intro y hy
        obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hy
        positivity)
    apply le_trans (mul_le_mul (h a (by simp)) (ih (fun z hz => h z (by simp [hz]))) hs
      (by positivity))
    exact le_of_eq (by ring)

lemma coeff_grid_bound {D : ℕ} (P : ℂ[X]) (hD : P.natDegree ≤ D) (n : ℕ) (x : ℂ)
    {L : ℝ} (hL : 1 ≤ L) (h : ∀ z ∈ P.roots, max 1 ‖z‖ ≤ 5*L^2 * ‖x-z‖) :
    ‖P.coeff n‖ ≤ (4*L)^(2*D)*‖P.eval x‖ := by
  have hm := mult_bound P.roots x L hL h
  have hh : P.mahlerMeasure ≤ (5*L^2)^D * ‖P.eval x‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
        (IsAlgClosed.splits P).eval_eq_prod_roots x,norm_mul,mul_left_comm ( (5*L^2)^D)]
    exact mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by nlinarith) (P.card_roots'.trans hD)) (norm_nonneg _))) (norm_nonneg _)
  have hc : ((P.natDegree.choose n):ℝ) ≤ 2^D := by
    exact_mod_cast (Nat.choose_le_two_pow P.natDegree n).trans
      (Nat.pow_le_pow_right (by decide) hD)
  apply (P.norm_coeff_le_choose_mul_mahlerMeasure n).trans
  apply (mul_le_mul hc hh P.mahlerMeasure_nonneg (by positivity)).trans
  rw [← mul_assoc,← mul_pow,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (norm_nonneg _)

def clampN (K : ℕ) (z : ℂ) : ℝ := max (1/(K:ℝ)) (min 1 ‖z‖)
def pot (D K : ℕ) (z : ℂ) : ℝ := (clampN K z)⁻¹ ^ (((2*D:ℕ):ℝ)⁻¹)
lemma clamp_pos {K : ℕ} (hK : 0 < K) (z : ℂ) : 0 < clampN K z :=
  lt_max_of_lt_left (by positivity)
lemma clamp_one {K : ℕ} (hK : 0 < K) (z : ℂ) : clampN K z ≤ 1 := by
  apply max_le _ (min_le_left _ _)
  rw [div_le_iff₀ (by positivity : 0 < (K:ℝ)),one_mul]
  exact_mod_cast hK

lemma pot_pow {K D : ℕ} (hK : 0 < K) (hD : 0 < D) (z : ℂ) :
    pot D K z ^ (2*D) = (clampN K z)⁻¹ :=
  Real.rpow_inv_natCast_pow (inv_nonneg.mpr (clamp_pos hK z).le) (by omega)

lemma pot_pos {K : ℕ} (hK : 0 < K) (D : ℕ) (z : ℂ) : 0 < pot D K z :=
  Real.rpow_pos_of_pos (inv_pos.mpr (clamp_pos hK z)) _

lemma clamp_scale {K : ℕ} (hK : 0 < K) {x y : ℂ} {t : ℝ} (ht : 1 ≤ t)
    (h : ‖y‖ ≤ t*‖x‖) : clampN K y ≤ t * clampN K x := by
  apply max_le
  · exact (le_max_left _ _).trans (le_mul_of_one_le_left (clamp_pos hK x).le ht)
  · by_cases hx : ‖x‖ ≤ 1
    · exact (min_le_right _ _).trans (h.trans (mul_le_mul_of_nonneg_left
        ((min_eq_right hx).symm.le.trans (le_max_right _ _)) (by linarith)))
    · have h1 : 1 ≤ clampN K x := le_max_of_le_right (le_min le_rfl (not_le.mp hx).le)
      exact (min_le_left _ _).trans (h1.trans (le_mul_of_one_le_left (by linarith) ht))

lemma pot_scale {K D : ℕ} (hK : 0 < K) (hD : 0 < D) {x y : ℂ} {L : ℝ} (hL : 1 ≤ L)
    (h : L < Real.sqrt K → ‖y‖ ≤ (4*L)^(2*D)*‖x‖) :
    pot D K x ≤ 4*L*pot D K y := by
  have h4 : 1 ≤ 4*L := by linarith
  apply le_of_pow_le_pow_left₀ (by omega : 2*D ≠ 0)
    (mul_nonneg (by linarith) (pot_pos hK D y).le)
  rw [mul_pow,pot_pow hK hD,pot_pow hK hD,← one_div,← div_eq_mul_inv,
    div_le_div_iff₀ (clamp_pos hK x) (clamp_pos hK y),one_mul]
  by_cases h' : L < Real.sqrt K
  · exact clamp_scale hK (one_le_pow₀ h4) (h h')
  · have hk : (K:ℝ) ≤ (4*L)^(2*D) := by
      rw [pow_mul]
      have h1 : (K:ℝ) ≤ (4*L)^2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (K:ℝ)),Real.sqrt_nonneg (K:ℝ)]
      exact h1.trans (le_self_pow₀ (one_le_pow₀ h4) (by omega))
    apply (clamp_one hK y).trans
    have h0 : 1/(K:ℝ) ≤ clampN K x := le_max_left _ _
    have h1 := (div_le_iff₀ (by positivity : 0 < (K:ℝ))).mp h0
    exact h1.trans (by rw [mul_comm (clampN K x)]; exact mul_le_mul_of_nonneg_right hk (clamp_pos hK x).le)

theorem inv_grid {K D : ℕ} (hK : 0 < K) (hD : 0 < D) (P : ℂ[X])
    (hp : P.natDegree ≤ D) (n : ℕ) :
    (∑ i ∈ range K, pot D K (P.eval (grid K i))) ≤
      K * (4 + 24*(D:ℝ)) * pot D K (P.coeff n) := by
  classical
  have hmin (z : ℂ) := (range K).exists_min_image (fun j => ‖grid K j - z‖)
    (nonempty_range_iff.mpr hK.ne')
  let j := fun z : ℂ => (hmin z).choose
  have hj (z : ℂ) : j z < K := mem_range.mp (hmin z).choose_spec.1
  let S := P.roots.toFinset
  let L := fun i : ℕ => 1 + ∑ z ∈ S, rootCost K i (j z)
  have hL (i : ℕ) : 1 ≤ L i :=
    le_add_of_nonneg_right (sum_nonneg fun z _ => rootCost_nonneg _ _ _)
  have hsum : ∑ i ∈ range K, L i ≤ K * (1 + 6*(D:ℝ)) := by
    have hcard : (S.card:ℝ) ≤ D := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans (P.card_roots'.trans hp)
    unfold L
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sum_comm]
    have he := sum_le_card_nsmul S (fun z => ∑ i ∈ range K, rootCost K i (j z))
      (6*(K:ℝ)) (fun z _ => sum_rootCost (hj z))
    rw [nsmul_eq_mul] at he
    nlinarith [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) K)]
  calc
    _ ≤ ∑ i ∈ range K, 4 * L i * pot D K (P.coeff n) := by
      refine sum_le_sum fun i hi => pot_scale hK hD (hL i) (fun hs => ?_)
      refine coeff_grid_bound P hp n _ (hL i) (fun z hz => ?_)
      apply root_bound (mem_range.mp hi) (hj z) ((hmin z).choose_spec.2 i hi) (hL i) _ hs
      have hz' : z ∈ S := Multiset.mem_toFinset.mpr hz
      exact (single_le_sum (f:=fun z => rootCost K i (j z))
        (fun z _ => rootCost_nonneg _ _ _) hz').trans (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (by linarith) (pot_pos hK D _).le

end
end TR

namespace TR
open Finset Polynomial
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K D : ℕ}

lemma update_sum (f : (ι → Fin K) → ℝ) (p : ι) :
    (∑ w : ι → Fin K, ∑ k : Fin K, f (Function.update w p k)) =
      (K:ℝ) * ∑ w, f w := by
  let s := fun v : (ι → Fin K) × Fin K => (Function.update v.1 p v.2, v.1 p)
  have hs : Function.Involutive s := by
    intro v
    simp [s]
  have h := Equiv.sum_comp hs.toPerm (fun v : (ι → Fin K) × Fin K => f v.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa [Function.Involutive.toPerm,s,Finset.mul_sum] using h

def phase (e : ℕ → ι → ℕ) (w : ι → Fin K) (n : ℕ) : ℂ :=
  ∏ p : ι, grid K (w p).val ^ e n p

lemma norm_phase (e : ℕ → ι → ℕ) (w : ι → Fin K) (n : ℕ) : ‖phase e w n‖ = 1 := by
  simp [phase,norm_prod,norm_pow,norm_grid]

lemma pot_mul {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    pot D K (z*u) = pot D K z := by
  simp [pot,clampN,norm_mul,hu]

lemma phase_step (hK : 0 < K) (hD : 0 < D) (s : Finset ℕ) (a : ℕ → ℂ)
    (e : ℕ → ι → ℕ) (w : ι → Fin K) (p : ι) {b : ℕ} (hb : b ∈ s)
    (he : ∀ n ∈ s, ∀ m ∈ s, e n p ≤ e m p + D) :
    (∑ k : Fin K, pot D K (∑ n ∈ s, a n * phase e (Function.update w p k) n)) ≤
      K * (4 + 24*(D:ℝ)) * pot D K
        (∑ n ∈ s with e b p = e n p, a n * phase e w n) := by
  obtain ⟨m,hm,hmin⟩ := s.exists_min_image (fun n => e n p) ⟨b,hb⟩
  let u := fun n => a n * ∏ q ∈ univ.erase p, grid K (w q).val ^ e n q
  let P : ℂ[X] := ∑ n ∈ s, C (u n) * X ^ (e n p-e m p)
  have hdeg : P.natDegree ≤ D := by
    unfold P
    apply natDegree_sum_le_of_forall_le
    intro n hn
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le_iff_le_add'.mpr (he n hn m hm))
  have hsplit (k : Fin K) (n : ℕ) :
      a n * phase e (Function.update w p k) n = u n * grid K k.val ^ e n p := by
    unfold phase u
    rw [← prod_erase_mul _ _ (mem_univ p),Function.update_self,← mul_assoc]
    congr 2
    exact prod_congr rfl fun q hq => by rw [Function.update_of_ne (mem_erase.mp hq).1]
  have hev (k : Fin K) :
      (∑ n ∈ s, a n * phase e (Function.update w p k) n) =
      P.eval (grid K k.val) * grid K k.val ^ e m p := by
    unfold P
    rw [eval_finsetSum,sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [hsplit,eval_mul,eval_C,eval_pow,eval_X,mul_assoc (u n) _ (grid K k.val ^ e m p),← pow_add,Nat.sub_add_cancel (hmin n hn)]
  have hco : (∑ n ∈ s with e b p = e n p, a n * phase e w n) =
      P.coeff (e b p-e m p) * grid K (w p).val ^ e b p := by
    unfold P
    rw [sum_filter,finsetSum_coeff,sum_mul]
    refine sum_congr rfl fun n hn => ?_
    have iff' : e b p-e m p = e n p-e m p ↔ e b p=e n p := by
      have := hmin b hb
      have := hmin n hn
      omega
    simp only [coeff_C_mul_X_pow,iff']
    split
    · rename_i h
      rw [h]
      simpa using hsplit (w p) n
    · simp
  rw [hco,pot_mul (by simp [norm_pow,norm_grid])]
  have hpw (i t : ℕ) (z : ℂ) : pot D K (z*grid K i ^ t) = pot D K z :=
    pot_mul (by simp [norm_pow,norm_grid]) _
  simp_rw [hev,hpw]
  simpa only [← Fin.sum_univ_eq_sum_range] using inv_grid hK hD P hdeg (e b p-e m p)

lemma phase_tensor (hK : 0 < K) (hD : 0 < D) (s : Finset ℕ) (a : ℕ → ℂ)
    (e : ℕ → ι → ℕ) {b : ℕ} (hb : b ∈ s) (T : Finset ι)
    (he : ∀ n ∈ s, ∀ m ∈ s, ∀ p ∈ T, e n p ≤ e m p + D) :
    (∑ w : ι → Fin K, pot D K (∑ n ∈ s, a n * phase e w n)) ≤
      (4 + 24*(D:ℝ))^T.card * ∑ w : ι → Fin K, pot D K
        (∑ n ∈ s with ∀ p ∈ T, e b p = e n p, a n * phase e w n) := by
  induction T using Finset.induction_on generalizing s with
  | empty => simp
  | @insert p T hp ih =>
    let t := s.filter fun n => e b p = e n p
    have hbt : b ∈ t := mem_filter.mpr ⟨hb,rfl⟩
    have ht := ih t hbt (fun n hn m hm q hq => he n (mem_filter.mp hn).1 m
      (mem_filter.mp hm).1 q (mem_insert_of_mem hq))
    have hsum := sum_le_sum (s:=univ) (fun w _ => phase_step hK hD s a e w p hb
      (fun n hn m hm => he n hn m hm p (mem_insert_self _ _)))
    rw [← mul_sum] at hsum
    have hstep : (∑ w : ι → Fin K, pot D K (∑ n ∈ s, a n * phase e w n)) ≤
        (4+24*(D:ℝ)) * ∑ w : ι → Fin K, pot D K (∑ n ∈ t, a n * phase e w n) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ))
      rw [← update_sum (fun w => pot D K (∑ n ∈ s, a n * phase e w n)) p,← mul_assoc]
      exact hsum
    have hs : (s.filter fun n => ∀ q ∈ insert p T, e b q = e n q) =
        (t.filter fun n => ∀ q ∈ T, e b q = e n q) := by
      simp [t,filter_filter]
    rw [hs,card_insert_of_notMem hp,pow_succ',mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end
end TR

namespace TR
open Finset
noncomputable section

def major (d : ℕ) : ℝ := 2 / (2*(d:ℝ)+3)
lemma major_nonneg (d : ℕ) : 0 ≤ major d - major (d+1) := by
  unfold major
  push_cast
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

lemma term_major {b d : ℕ} (hb : 0 < b) {x y : ℝ} (hx : 0 ≤ x)
    (h : ((b * (d+2) : ℕ) : ℝ)^2 * x ≤ (b:ℝ)^2 * y) :
    x ≤ (major d - major (d+1)) * y := by
  push_cast at h
  rw [mul_pow,mul_assoc] at h
  have hxy := le_of_mul_le_mul_left h (by positivity : 0 < (b:ℝ)^2)
  apply le_trans _ (mul_le_mul_of_nonneg_left hxy (major_nonneg d))
  rw [← mul_assoc]
  apply le_mul_of_one_le_left hx
  unfold major
  push_cast
  field_simp
  nlinarith

lemma tail_est {N b : ℕ} (s : Finset ℕ) (hs : s ⊆ Icc 1 N) (hb : b ∈ s)
    (hd : ∀ c ∈ s, b ∣ c) (a χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ = 1)
    (hma : ∀ c ∈ s, (c:ℝ)^2 * ‖a c‖ ≤ (b:ℝ)^2 * ‖a b‖) :
    ‖a b‖ / 4 ≤ ‖∑ c ∈ s, a c * χ c‖ := by
  have hb0 : 0 < b := (mem_Icc.mp (hs hb)).1
  let d := fun c : ℕ => c/b - 2
  have he (c : ℕ) (hc : c ∈ s.erase b) : c = b * (d c+2) ∧ d c < N := by
    obtain ⟨hne,hc⟩ := mem_erase.mp hc
    have h1 := Nat.mul_div_cancel' (hd c hc)
    obtain ⟨hc0,hcN⟩ := mem_Icc.mp (hs hc)
    have ht : 2 ≤ c/b := by
      have hzero := Nat.zero_le (c/b)
      rcases (show c/b = 0 ∨ c/b = 1 ∨ 2 ≤ c/b by omega) with h|h|h
      · rw [h,mul_zero] at h1; omega
      · rw [h,mul_one] at h1; omega
      · exact h
    unfold d
    rw [Nat.sub_add_cancel ht]
    exact ⟨h1.symm,by have := Nat.div_le_self c b; omega⟩
  let g := fun i => major i - major (i+1)
  have htail : ‖∑ c ∈ s.erase b, a c * χ c‖ ≤ (2/3:ℝ)*‖a b‖ := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ c ∈ s.erase b, g (d c) * ‖a b‖ := by
        refine sum_le_sum fun c hc => ?_
        rw [norm_mul,hχ,mul_one]
        apply term_major hb0 (norm_nonneg _)
        rw [← (he c hc).1]
        exact hma c (mem_erase.mp hc).2
      _ ≤ (2/3:ℝ)*‖a b‖ := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hi : Set.InjOn d (s.erase b) := by
          intro c hc c' hc' e
          exact (he c hc).1.trans ((congrArg (fun t => b*(t+2)) e).trans (he c' hc').1.symm)
        rw [← sum_image hi]
        have hsub : (s.erase b).image d ⊆ range N := by
          intro j hj
          obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
          exact mem_range.mpr (he c hc).2
        apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => major_nonneg i)).trans
        rw [sum_range_sub']
        have h0 : major 0 = 2/3 := by norm_num [major]
        have hn : 0 ≤ major N := by unfold major; positivity
        linarith
  rw [← add_sum_erase _ _ hb]
  have h1 := norm_sub_norm_le (a b * χ b + ∑ c ∈ s.erase b, a c * χ c)
    (∑ c ∈ s.erase b, a c * χ c)
  have h2 := norm_sub_le (a b * χ b + ∑ c ∈ s.erase b, a c * χ c)
    (∑ c ∈ s.erase b, a c * χ c)
  rw [add_sub_cancel_right,norm_mul,hχ,mul_one] at h2
  linarith [norm_nonneg (a b)]

def expo (N q n : ℕ) (p : Fin (N+1)) : ℕ :=
  if p.val = q then 0 else n.factorization p.val

def picked (N b : ℕ) : Finset (Fin (N+1)) :=
  univ.filter fun p => p.val ∈ b.primeFactors

lemma picked_count {N b : ℕ} (hb : b ∈ Icc 1 N) :
    2^(picked N b).card ≤ N := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hb
  have hsub : (picked N b).image Fin.val ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  have hc := card_le_card hsub
  rw [card_image_of_injective _ Fin.val_injective] at hc
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans
  have hprod := Nat.le_of_dvd h1 (Nat.prod_primeFactors_dvd b)
  apply le_trans _ (hprod.trans h2)
  rw [← prod_const]
  exact prod_le_prod' (fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le)

lemma picked_dvd {N b q c : ℕ} (hb : b ∈ Icc 1 N) (hq : ¬ q ∣ b) (hc : c ∈ Icc 1 N)
    (he : ∀ p ∈ picked N b, expo N q b p = expo N q c p) : b ∣ c := by
  obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
  have hc1 := (mem_Icc.mp hc).1
  rw [← Nat.factorization_prime_le_iff_dvd (by omega) (by omega)]
  intro p hp
  by_cases hpb : p ∣ b
  · have hpn := (Nat.le_of_dvd hb1 hpb).trans hb2
    have hpq : p ≠ q := by rintro rfl; contradiction
    have hm : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpb,by omega⟩
    have h := he ⟨p,by omega⟩ (mem_filter.mpr ⟨mem_univ _,hm⟩)
    simpa [expo,hpq] using h.le
  · exact (Nat.factorization_eq_zero_of_not_dvd hpb).le.trans (Nat.zero_le _)

lemma expo_width {N b c q D : ℕ} (hq : ¬q ∣ b)
    (h : ∀ p : ℕ, Nat.Prime p → p ≠ q → b.factorization p ≤ c.factorization p + D)
    (p : Fin (N+1)) : expo N q b p ≤ expo N q c p + D := by
  unfold expo
  split
  · omega
  · rename_i hne
    by_cases hp : p.val.Prime
    · exact h _ hp hne
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
end
end TR

namespace TR

theorem phase_mul {N K q : ℕ} (w : Fin (N+1) → Fin K) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    phase (expo N q) w (n*m) = phase (expo N q) w n * phase (expo N q) w m := by
  unfold phase
  rw [←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.val = q
  · simp [expo,hp]
  · simp [expo,hp,Nat.factorization_mul hn.ne' hm.ne',pow_add]

theorem phase_q {N K q : ℕ} (hq : Nat.Prime q) (w : Fin (N+1) → Fin K) (n h : ℕ) :
    phase (expo N q) w (n*q^h) = phase (expo N q) w n := by
  by_cases hn : n = 0
  · simp [hn]
  unfold phase
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.val = q
  · simp [expo,hp]
  · simp [expo,hp,Nat.factorization_mul hn (pow_ne_zero h hq.ne_zero),
      hq.factorization_pow,Finsupp.single_eq_of_ne hp]
end TR

namespace TR
open Finset
noncomputable section
variable {N q K D : ℕ}

def cost (D : ℕ) := 4 + 24*D
lemma cost_pow (t : ℕ) (ht : 2^t ≤ N) :
    (4+24*(D:ℝ))^t ≤ (N:ℝ)^(cost D) := by
  have h1 := (@Nat.lt_two_pow_self (cost D))
  have h : cost D ^ t ≤ N ^ cost D := by
    apply le_trans (Nat.pow_le_pow_left h1.le t)
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left ht _
  unfold cost at *
  exact_mod_cast h

lemma pot_major (hN : 2 ≤ N) (hK : 0 < K) (hD : 0 < D) {z : ℂ}
    (h : ((N:ℝ)^13)⁻¹ / 4 ≤ ‖z‖) : pot D K z ≤ (N:ℝ)^15 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by linarith
  have hp : 0 < (N:ℝ) := by linarith
  have hl : ((N:ℝ)^15)⁻¹ ≤ clampN K z := by
    apply le_max_of_le_right
    apply le_min
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
    · apply le_trans _ h
      rw [show (15:ℕ) = 13 + 2 by rfl,pow_add,mul_inv,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact inv_anti₀ (by norm_num) (by nlinarith)
  apply le_of_pow_le_pow_left₀ (by omega : 2*D ≠ 0) (by positivity)
  rw [pot_pow hK hD]
  have hc := one_div_le_one_div_of_le (by positivity) hl
  simp only [one_div,inv_inv] at hc
  exact hc.trans (le_self_pow₀ (one_le_pow₀ hn1) (by omega))

lemma pot_lower {E : ℕ} (hN : 2 ≤ N) (hK : N^(E*(2*D)) < K) (hD : 0 < D) {z : ℂ}
    (h : pot D K z ≤ (N:ℝ)^E) : (N:ℝ)^(-(↑(E*(2*D)) : ℝ)) ≤ ‖z‖ := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hc := pow_le_pow_left₀ (pot_pos (by omega : 0 < K) D z).le h (2*D)
  rw [pot_pow (by omega) hD,← pow_mul] at hc
  have hl := one_div_le_one_div_of_le (inv_pos.mpr (clamp_pos (by omega : 0 < K) z)) hc
  simp only [one_div,inv_inv] at hl
  rw [Real.rpow_neg hp.le,Real.rpow_natCast]
  have hlt : 1/(K:ℝ) < ((N:ℝ)^(E*(2*D)))⁻¹ := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hK)
  exact ((le_max_iff.mp hl).resolve_left hlt.not_ge).trans (min_le_right _ _)

lemma group_mean (hN : 2 ≤ N) (hK : 0 < K) (hD : 0 < D) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : s ⊆ Icc 1 N) (hq : ∀ b ∈ s, ¬q ∣ b)
    (he : ∀ b ∈ s, ∀ c ∈ s, ∀ p : ℕ, Nat.Prime p → p ≠ q →
        b.factorization p ≤ c.factorization p + D)
    (hm : ∃ b ∈ s, ((N:ℝ)^13)⁻¹ ≤ ‖a b‖ ∧
      ∀ c ∈ s, (c:ℝ)^2*‖a c‖ ≤ (b:ℝ)^2*‖a b‖) :
    (∑ w : Fin (N+1) → Fin K, pot D K (∑ n ∈ s, a n * phase (expo N q) w n)) ≤
      ∑ _w : Fin (N+1) → Fin K, (N:ℝ)^(cost D+15) := by
  obtain ⟨b,hb,hm,hma⟩ := hm
  let P := picked N b
  let t := s.filter fun n => ∀ p ∈ P, expo N q b p = expo N q n p
  have ht : t ⊆ s := filter_subset _ _
  have hd (n : ℕ) (hn : n ∈ t) : b ∣ n :=
    picked_dvd (hs hb) (hq _ hb) (hs (ht hn)) (mem_filter.mp hn).2
  have hstep := phase_tensor hK hD s a (expo N q) hb P
    (fun n hn m hms p _ => expo_width (hq n hn) (he n hn m hms) p)
  apply hstep.trans
  rw [Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [pow_add]
  apply mul_le_mul (cost_pow _ (picked_count (hs hb))) _ (pot_pos hK D _).le (by positivity)
  apply pot_major hN hK hD
  apply le_trans (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 4))
  apply (tail_est t (ht.trans hs) (mem_filter.mpr ⟨hb,fun _ _ => rfl⟩) hd a
    (phase (expo N q) w) (norm_phase _ _) (fun c hc => hma c (ht hc))).trans
  apply le_of_eq
  congr 2
  ext n
  simp [t]

lemma joint_peak {ι : Type} [Fintype ι] [Nonempty ι] (hN : 2 ≤ N) (hD : 0 < D)
    (hK : N^((cost D+15+4)*(2*D)) < K)
    (F : ℕ → ι → ℂ)
    (h : ∀ j, (∑ w : ι, pot D K (F j w)) ≤ ∑ _w : ι, (N:ℝ)^(cost D+15)) :
    ∃ w : ι, ∀ j : ℕ, j ≤ N^3 →
      (N:ℝ)^(-(↑((cost D+15+4)*(2*D)) : ℝ)) ≤ ‖F j w‖ := by
  have hm : (∑ w : ι, ∑ j ∈ range (N^3+1), pot D K (F j w)) ≤
      ∑ _w : ι, (N:ℝ)^(cost D+15+4) := by
    rw [sum_comm]
    apply (sum_le_sum (fun j _ => h j)).trans
    rw [sum_comm]
    refine sum_le_sum fun _ _ => ?_
    have hpow : (N:ℝ)^3+1 ≤ (N:ℝ)^4 := by
      have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
      rw [show (4:ℕ) = 3+1 by rfl,pow_succ (N:ℝ) 3]
      nlinarith [one_le_pow₀ (show (1:ℝ) ≤ N by linarith) (n:=3),
        mul_le_mul_of_nonneg_left hn (show 0 ≤ (N:ℝ)^3 by positivity)]
    rw [sum_const,card_range,nsmul_eq_mul,pow_add (N:ℝ) (cost D+15) 4,mul_comm _ ((N:ℝ)^4)]
    push_cast
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty hm
  refine ⟨w,fun j hj => pot_lower hN hK hD ?_⟩
  exact (single_le_sum (f:= fun i => pot D K (F i w))
    (fun _ _ => (pot_pos (by omega) _ _).le) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans hw

theorem peak (D : ℕ) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N → ∀ u : ℕ → ℝ,
      (∀ n ∈ Icc 1 N, 0 ≤ u n) → (∑ n ∈ Icc 1 N, u n) = 2 →
      ∀ q : ℕ, q.Prime →
      (∀ p : ℕ, p.Prime → p ≠ q → ∀ n ∈ (Icc 1 N).filter (fun n => 0 < u n),
        ∀ m ∈ (Icc 1 N).filter (fun n => 0 < u n), n.factorization p ≤ m.factorization p + D) →
      ∃ χ : ℕ → ℂ, (∀ n, ‖χ n‖=1) ∧
        (∀ n m : ℕ, 0 < n → 0 < m → χ (n*m)=χ n*χ m) ∧
        ∀ j : ℕ, j ≤ N^3 → ∃ x : ℝ, 0≤x ∧ x≤1 ∧
        (N:ℝ)^(-B) ≤ ‖∑ n∈Icc 1 N, (u n:ℂ)*χ n*Complex.exp (((x:ℂ)+Complex.I*j)*Real.log n)‖ := by
  classical
  let E := (cost D+15+4)*(2*D)
  refine ⟨(E:ℝ),by unfold E; positivity,?_⟩
  intro N hN u hu hs q hq hw
  let K := N^E+1
  have hK : 0 < K := Nat.succ_pos _
  haveI : NeZero K := ⟨hK.ne'⟩
  let f (j : ℕ) (x : ℝ) (w : Fin (N+1) → Fin K) :=
    ∑ n ∈ Icc 1 N, (u n:ℂ)*phase (expo N q) w n *
      Complex.exp (((x:ℂ)+Complex.I*j)*Real.log n)
  have hgrp (j : ℕ) : ∃ x : ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧
      (∑ w : Fin (N+1) → Fin K, pot D K (f j x w)) ≤
      ∑ _w : Fin (N+1) → Fin K, (N:ℝ)^(cost D+15) := by
    have hwd (b : ℕ) (hb : b ∈ Icc 1 N) (hb' : u b ≠ 0)
        (c : ℕ) (hc : c ∈ Icc 1 N) (hc' : u c ≠ 0) (p : ℕ) (hp : Nat.Prime p) (hpq : p ≠ q) :=
      hw p hp hpq b (mem_filter.mpr ⟨hb,lt_of_le_of_ne (hu _ hb) hb'.symm⟩)
        c (mem_filter.mpr ⟨hc,lt_of_le_of_ne (hu _ hc) hc'.symm⟩)
    obtain ⟨s,a,x,hx,hS,hq',he,hm,hf⟩ := grouping hN hq u hu hs hwd j
    refine ⟨x,hx,le_trans (le_of_eq ?_) (group_mean hN hK hD s a hS hq' he hm)⟩
    exact sum_congr rfl fun w _ => congrArg (pot D K) (hf _ (phase_q hq w)).symm
  let x := fun j => (hgrp j).choose
  obtain ⟨w,hw'⟩ := joint_peak hN hD (show N^E < K from Nat.lt_succ_self _)
    (fun j => f j (x j)) (fun j => (hgrp j).choose_spec.2)
  refine ⟨phase (expo N q) w,norm_phase _ _,phase_mul w,fun j hj => ?_⟩
  exact ⟨x j,(hgrp j).choose_spec.1.1,(hgrp j).choose_spec.1.2,hw' j hj⟩

end
end TR

namespace TR
open Finset
noncomputable section
def F (N : ℕ) (a : ℕ → ℂ) (z : ℂ) := ∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (z * Real.log n)

private lemma loggap {N n r : ℕ} (hn : n ∈ Icc 1 N) (hr : r ∈ Icc 1 N) (hne : r < n) :
    1 ≤ (N:ℝ)*(Real.log n-Real.log r) := by
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr1
  have hh : (r:ℝ)+1 ≤ n := by exact_mod_cast hne
  have h := Real.log_le_sub_one_of_pos (div_pos hr0 hn0)
  rw [Real.log_div hr0.ne' hn0.ne'] at h
  have g : (n:ℝ)*(Real.log r-Real.log n+1) ≤ r :=
    (le_div_iff₀' hn0).mp (by linarith)
  have hnn : (n:ℝ) ≤ N := by exact_mod_cast hn2
  have hl := Real.log_le_log hr0 (show (r:ℝ) ≤ n by linarith)
  nlinarith

private lemma chord {x : ℝ} (hx : |x| ≤ 1) :
    2/Real.pi * |x| ≤ ‖Complex.exp (Complex.I * (x:ℂ)) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : |x/2| = |x|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.mul_abs_le_abs_sin (x:=x/2) (by rw [hh]; linarith [Real.pi_gt_three])
  rw [hh] at h
  linarith

private lemma geom {N n r : ℕ} (hN : 2 ≤ N) (hn : n ∈ Icc 1 N) (hr : r ∈ Icc 1 N)
    (hne : n ≠ r) :
    ‖∑ j ∈ range (N^4), Complex.exp (Complex.I *
      (((j:ℝ)/N*(Real.log n-Real.log r) : ℝ) : ℂ))‖ ≤ 7/2*(N:ℝ)^2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb {a : ℕ} (ha : a ∈ Icc 1 N) : 0 ≤ Real.log a ∧ Real.log a ≤ N := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    have h : (1:ℝ) ≤ a := by exact_mod_cast h1
    exact ⟨Real.log_nonneg h,(Real.log_le_sub_one_of_pos (by linarith : 0 < (a:ℝ))).trans
      (by linarith [show (a:ℝ) ≤ N by exact_mod_cast h2])⟩
  let x := (Real.log n-Real.log r)/N
  have hx : |x| ≤ 1 := by
    unfold x
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
    constructor <;> linarith [hb hn,hb hr]
  have hl : 1 ≤ (N:ℝ)^2 * |x| := by
    unfold x
    rw [abs_div,abs_of_pos hp,show (N:ℝ)^2 = N*(N:ℝ) by ring, mul_assoc,mul_div_cancel₀ _ hp.ne']
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]
      exact (loggap hr hn h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)
    exact (loggap hn hr h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)
  let z := Complex.exp (Complex.I * (x:ℂ))
  have hz : ‖z‖=1 := Complex.norm_exp_I_mul_ofReal _
  have hh : 2 ≤ 7/2*(N:ℝ)^2 * ‖z-1‖ := by
    have h : 2 ≤ Real.pi * ((N:ℝ)^2 * ‖z-1‖) := by
      have h' := mul_le_mul_of_nonneg_left (chord hx) (by positivity : 0 ≤ (N:ℝ)^2)
      have ht := mul_le_mul_of_nonneg_left h' Real.pi_pos.le
      rw [show Real.pi * ((N:ℝ)^2 * (2/Real.pi * |x|)) = 2*((N:ℝ)^2*|x|) by field_simp] at ht
      exact (by linarith : 2 ≤ 2*((N:ℝ)^2*|x|)).trans ht
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity))
  have he (j : ℕ) : Complex.exp (Complex.I *
      (((j:ℝ)/N*(Real.log n-Real.log r) : ℝ) : ℂ)) = z^j := by
    unfold z x
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [he]
  have hpos : 0 < ‖z-1‖ := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 7/2*(N:ℝ)^2) h]
  apply le_of_mul_le_mul_right _ hpos
  rw [←norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow,hz,one_pow,norm_one]; linarith)

private def kernel (N r n : ℕ) : ℂ :=
  ∑ j ∈ range (N^4), Complex.exp (Complex.I *
      (((j:ℝ)/N*(Real.log n-Real.log r) : ℝ) : ℂ))

private lemma modulate (N r : ℕ) (a : ℕ → ℂ) (y : ℝ) :
    ‖∑ n ∈ Icc 1 N, a n * Complex.exp (Complex.I *
      ((y*(Real.log n-Real.log r) : ℝ) : ℂ))‖ = ‖F N a (Complex.I*y)‖ := by
  let z : ℂ := Complex.exp (Complex.I * ((-y*Real.log r : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have h : ∑ n ∈ Icc 1 N, a n * Complex.exp (Complex.I *
      ((y*(Real.log n-Real.log r) : ℝ) : ℂ)) = F N a (Complex.I*y) * z := by
    rw [F,Finset.sum_mul]
    refine sum_congr rfl fun n _ => ?_
    unfold z
    rw [mul_assoc,←Complex.exp_add]
    apply congrArg (fun w => a n * Complex.exp w)
    push_cast
    ring
  rw [h,norm_mul,hz,mul_one]

private lemma test {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℂ) (M : ℝ)
    (hf : ∀ x : ℝ, 0 ≤ x → x ≤ (N:ℝ)^3 → ‖F N a (Complex.I*x)‖ ≤ M) (r : ℕ) :
    ‖∑ n ∈ Icc 1 N, a n * kernel N r n‖ ≤ (N:ℝ)^4*M := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold kernel
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (N^4), M := by
      refine sum_le_sum fun j hj => ?_
      have ht : (j:ℝ)/N ≤ (N:ℝ)^3 := by
        rw [div_le_iff₀ hp,←pow_succ]
        exact_mod_cast (mem_range.mp hj).le
      rw [modulate]
      exact hf _ (by positivity) ht
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]

private lemma recover_absorb {N x M : ℝ} (hn : 2 ≤ N) (hx : 0 ≤ x)
    (h : x*N^4 ≤ N^4*M + (N-1)*(x*(7/2*N^2))) : x ≤ 8*M := by
  have hbound : (N-1)*(x*(7/2*N^2)) ≤ 7/8*(x*N^4) := by
    have he : 0 ≤ x*N^2*(N-2)^2 := by positivity
    linarith
  have hpos : 0 < N := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < N^4)
  linarith

theorem recover {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℂ) (M : ℝ)
    (hf : ∀ x : ℝ, 0 ≤ x → x ≤ (N:ℝ)^3 → ‖F N a (Complex.I*x)‖ ≤ M) :
    ∀ r ∈ Icc 1 N, ‖a r‖ ≤ 8*M := by
  intro r hr
  obtain ⟨s,hs,hmax⟩ := exists_max_image (Icc 1 N) (fun i => ‖a i‖) ⟨r,hr⟩
  refine (hmax r hr).trans (recover_absorb (by exact_mod_cast hN : (2:ℝ) ≤ N) (norm_nonneg _) ?_)
  let T := (Icc 1 N).erase s
  have hT : (T.card:ℝ) = (N:ℝ)-1 := by
    unfold T
    rw [card_erase_of_mem hs,Nat.card_Icc,show N+1-1=N by omega,Nat.cast_sub (by omega),Nat.cast_one]
  have hsum : ‖∑ n ∈ T, a n * kernel N s n‖ ≤ ((N:ℝ)-1)*(‖a s‖*(7/2*(N:ℝ)^2)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ T, ‖a s‖*(7/2*(N:ℝ)^2) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hne,hn'⟩ := mem_erase.mp hn
        rw [norm_mul]
        exact mul_le_mul (hmax n hn') (geom hN hn' hs hne) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hT]
  have he : a s * kernel N s s = (∑ n ∈ Icc 1 N, a n * kernel N s n) -
      ∑ n ∈ T, a n * kernel N s n := by
    exact eq_sub_of_add_eq (add_sum_erase _ _ hs)
  have hh := (norm_sub_le _ _).trans (add_le_add (test hN a M hf s) hsum)
  rw [←he,norm_mul] at hh
  have hdiag : kernel N s s = (N:ℂ)^4 := by simp [kernel]
  rw [hdiag,norm_pow,Complex.norm_natCast] at hh
  exact hh

end
end TR

namespace TR
open Finset
noncomputable section

def osc (r y : ℝ) : ℂ := Complex.exp (Complex.I * ((r*y:ℝ):ℂ))

lemma osc_norm (r y : ℝ) : ‖osc r y‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private lemma osc_add (r y h : ℝ) : osc r (y+h) = osc r y * osc r h := by
  unfold osc
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma osc_shift {r s : ℝ} (hr : r ≠ s) (y : ℝ) :
    osc (-s) (Real.pi/(r-s))*osc r (y+Real.pi/(r-s)) = -osc r y := by
  rw [osc_add]
  have h : osc (-s) (Real.pi/(r-s))*osc r (Real.pi/(r-s)) = -1 := by
    unfold osc
    rw [← Complex.exp_add, ←mul_add, ← Complex.ofReal_add,
      show -s*(Real.pi/(r-s))+r*(Real.pi/(r-s)) = Real.pi by field_simp [sub_ne_zero.mpr hr]; ring,
      mul_comm, Complex.exp_pi_mul_I]
  rw [mul_left_comm,h,mul_neg_one]

lemma extract (S : Finset ℝ) (s : ℝ) (hs : s ∈ S) (c : ℝ → ℂ) (δ : ℝ)
    (h : ∀ y : ℝ, ‖∑ r ∈ S, c r * osc r y‖ ≤ δ) : ‖c s‖ ≤ δ := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    by_cases hS : S = {s}
    · subst S
      simpa only [sum_singleton,norm_mul,osc_norm,mul_one] using h 0
    obtain ⟨r,hr,hrs⟩ : ∃ r ∈ S, r ≠ s := by
      by_contra! he
      exact hS (by ext t; rw [mem_singleton]; exact ⟨he t,fun e => e.symm ▸ hs⟩)
    let t := Real.pi/(r-s)
    let d := fun w => c w * (1 + osc (-s) t * osc w t) / 2
    have de (w y : ℝ) : d w * osc w y =
        (c w*osc w y + osc (-s) t * (c w*osc w (y+t))) / 2 := by
      rw [osc_add]
      unfold d
      ring
    have ds : d s = c s := by
      have e : osc (-s) t * osc s t = 1 := by
        unfold osc
        rw [←Complex.exp_add, ←mul_add, ←Complex.ofReal_add,neg_mul,neg_add_cancel,
          Complex.ofReal_zero,mul_zero,Complex.exp_zero]
      unfold d
      rw [e]
      ring
    rw [←ds]
    apply ih (S.erase r) (erase_ssubset hr) (mem_erase.mpr ⟨hrs.symm,hs⟩) d
    intro y
    have dr : d r * osc r y = 0 := by
      rw [de, mul_left_comm (osc (-s) t), osc_shift hrs]
      ring
    have es := add_sum_erase S (fun w => d w * osc w y) hr
    rw [dr,zero_add] at es
    rw [es]
    simp_rw [de]
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul, ←div_eq_mul_inv, Finset.sum_add_distrib, ←Finset.mul_sum, norm_div,Complex.norm_ofNat]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,osc_norm,one_mul]
    linarith [h y,h (y+t)]

end
end TR
namespace TR
open Finset

theorem transfer {ι : Type} (S : Finset ι) (ω : ι → ℝ) (c w : ι → ℂ)
    (δ K : ℝ) (hd : 0 ≤ δ) (hk : 0 ≤ K)
    (h : ∀ y : ℝ, ‖∑ i ∈ S, c i * osc (ω i) y‖ ≤ δ)
    (hw : ∀ i ∈ S, ‖w i‖ ≤ K)
    (hc : ∀ i ∈ S, ∀ j ∈ S, ω i = ω j → w i = w j) :
    ‖∑ i ∈ S, c i * w i‖ ≤ (S.card:ℝ) * (δ*K) := by
  classical
  let T := S.image ω
  let C := fun r => ∑ i ∈ S with ω i = r, c i
  have ht : ∀ i ∈ S, ω i ∈ T := fun i hi => mem_image_of_mem _ hi
  have hC : ∀ y : ℝ, ‖∑ r ∈ T, C r * osc r y‖ ≤ δ := by
    intro y
    refine (le_of_eq ?_).trans (h y)
    rw [←sum_fiberwise_of_maps_to ht (fun i => c i * osc (ω i) y)]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    unfold C
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  rw [←sum_fiberwise_of_maps_to ht]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ T, δ*K := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨j,hj,hjr⟩ := mem_image.mp hr
      have hh : (∑ i ∈ S with ω i = r, c i * w i) = C r * w j := by
        unfold C
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        rw [hc i hi j hj (he.trans hjr.symm)]
      rw [hh,norm_mul]
      exact mul_le_mul (extract T r hr C δ hC) (hw j hj) (norm_nonneg _) hd
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_image_le : T.card ≤ S.card)) (by positivity)
end TR
namespace TR
open Finset
open scoped ComplexConjugate
noncomputable section



private def freq (p : ℕ × ℕ) : ℝ := Real.log p.1 - Real.log p.2
private def raw (a c : ℕ → ℝ) (b : ℝ) (p : ℕ × ℕ) : ℂ :=
  ((a p.1:ℂ)*a p.2 - (c p.1:ℂ)*c p.2) *
    Complex.exp (((b*(Real.log p.1 + Real.log p.2):ℝ):ℂ))
private def wt (χ : ℕ → ℂ) (b : ℝ) (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  χ p.1 * conj (χ p.2) * Complex.exp ((z-b)*freq p)

private lemma sqamp (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    ((‖F N (fun i => (a i : ℂ)) z‖^2 : ℝ):ℂ) =
      ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, (a p.1:ℂ)*a p.2 *
        Complex.exp (z*Real.log p.1 + conj z*Real.log p.2) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  unfold F
  rw [map_sum,Finset.sum_mul_sum,Finset.sum_product]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  dsimp only
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.exp_add]
  ring

private lemma observe (N : ℕ) (a c : ℕ → ℝ) (b y : ℝ) :
    ‖∑ p ∈ Icc 1 N ×ˢ Icc 1 N, raw a c b p * osc (freq p) y‖ =
      |‖F N (fun i => (a i : ℂ)) (b+Complex.I*y)‖^2 -
      ‖F N (fun i => (c i : ℂ)) (b+Complex.I*y)‖^2| := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,sqamp,sqamp,←Finset.sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  unfold raw osc freq
  rw [←sub_mul,mul_assoc,←Complex.exp_add]
  congr 2
  rw [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  ring

private lemma reflect_exp (b x y : ℝ) (z : ℂ) :
    Complex.exp (z*x)*conj (Complex.exp ((2*b - conj z)*y)) =
      Complex.exp (((b*(x+y):ℝ):ℂ)) * Complex.exp ((z-b)*((x-y:ℝ):ℂ)) := by
  rw [←Complex.exp_conj,←Complex.exp_add,←Complex.exp_add,map_mul,map_sub,map_mul,
    map_ofNat,Complex.conj_ofReal,Complex.conj_ofReal,starRingEnd_self_apply]
  congr 1
  push_cast
  ring

private lemma reflect_sum (N : ℕ) (a c : ℕ → ℝ) (χ : ℕ → ℂ) (b : ℝ) (z : ℂ) :
    let U := F N (fun i => ((a i+c i : ℝ):ℂ)*χ i)
    let V := F N (fun i => ((a i-c i : ℝ):ℂ)*χ i)
    U z * conj (V (2*b - conj z)) + V z * conj (U (2*b - conj z)) =
    2 * ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, raw a c b p * wt χ b z p := by
  intro U V
  unfold U V F
  rw [map_sum,map_sum,Finset.sum_mul_sum,Finset.sum_mul_sum,
    ←Finset.sum_add_distrib,Finset.sum_product,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_mul,Complex.conj_ofReal,raw,wt,freq]
  have he := reflect_exp b (Real.log n) (Real.log m) z
  calc
    _ = 2 * ((a n:ℂ)*a m - (c n:ℂ)*c m) * (χ n * conj (χ m)) *
        (Complex.exp (z*Real.log n)*conj (Complex.exp ((2*b-conj z)*Real.log m))) := by
      push_cast
      ring
    _ = _ := by rw [he]; ring

private lemma wt_same {N : ℕ} (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖=1)
    (hχmul : ∀ n m, 0 < n → 0 < m → χ (n*m)=χ n*χ m)
    (b : ℝ) (z : ℂ) (p : ℕ × ℕ) (hp : p ∈ Icc 1 N ×ˢ Icc 1 N)
    (q : ℕ × ℕ) (hq : q ∈ Icc 1 N ×ˢ Icc 1 N)
    (h : freq p = freq q) : wt χ b z p = wt χ b z q := by
  simp only [mem_product,mem_Icc] at hp hq
  have hp1 : 0 < p.1 := hp.1.1
  have hp2 : 0 < p.2 := hp.2.1
  have hq1 : 0 < q.1 := hq.1.1
  have hq2 : 0 < q.2 := hq.2.1
  have hh : (p.1:ℝ)*q.2 = (q.1:ℝ)*p.2 := by
    apply Real.log_injOn_pos (by exact show (0:ℝ)<p.1*(q.2:ℝ) by positivity)
      (by exact show (0:ℝ)<q.1*(p.2:ℝ) by positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    unfold freq at h
    linarith
  have hn : p.1*q.2 = q.1*p.2 := by exact_mod_cast hh
  have hm : χ p.1 * χ q.2 = χ q.1 * χ p.2 := by
    rw [←hχmul _ _ hp1 hq2,←hχmul _ _ hq1 hp2,hn]
  have hu : ∀ n, χ n * conj (χ n) = 1 := by
    intro n
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hχ]
    norm_num
  unfold wt
  rw [h]
  congr 1
  calc
    _ = χ p.1 * χ q.2 * conj (χ p.2) * conj (χ q.2) := by
      conv => lhs; rw [←mul_one (χ p.1 * conj (χ p.2)),←hu q.2]
      ring
    _ = _ := by
      rw [hm,mul_assoc (χ q.1),hu, mul_one]

private lemma wt_bound {N : ℕ} (hN : 2 ≤ N) (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖=1)
    (b : ℝ) (hb : |b| ≤ 1) (z : ℂ) (hz : |z.re| ≤ 3)
    (p : ℕ × ℕ) (hp : p ∈ Icc 1 N ×ˢ Icc 1 N) : ‖wt χ b z p‖ ≤ (N:ℝ)^4 := by
  have hl : ∀ n ∈ Icc 1 N, 0 ≤ Real.log n ∧ Real.log n ≤ Real.log N := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact ⟨Real.log_nonneg (by exact_mod_cast h1),Real.log_le_log (by positivity) (by exact_mod_cast h2)⟩
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  have hf : |freq p| ≤ Real.log N := by
    unfold freq
    obtain ⟨ha,hb'⟩ := hl _ hp1
    obtain ⟨hc,hd⟩ := hl _ hp2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold wt
  rw [norm_mul,norm_mul,Complex.norm_conj,hχ,hχ,one_mul,one_mul,Complex.norm_exp]
  calc
    _ ≤ Real.exp (4*Real.log N) := by
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hf (abs_nonneg _) (by norm_num)
    _ = _ := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
theorem reflection {N : ℕ} (hN : 2 ≤ N) (a c : ℕ → ℝ)
    (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖=1)
    (hχmul : ∀ n m, 0 < n → 0 < m → χ (n*m)=χ n*χ m)
    (b δ : ℝ) (hb : |b| ≤ 1) (hδ : 0 ≤ δ)
    (h : ∀ y : ℝ, |‖F N (fun i => (a i : ℂ)) (b+Complex.I*y)‖^2 -
      ‖F N (fun i => (c i : ℂ)) (b+Complex.I*y)‖^2| ≤ δ)
    (z : ℂ) (hz : |z.re| ≤ 3) :
    let U := F N (fun i => ((a i+c i : ℝ):ℂ)*χ i)
    let V := F N (fun i => ((a i-c i : ℝ):ℂ)*χ i)
    ‖U z * conj (V (2*b - conj z)) + V z * conj (U (2*b - conj z))‖ ≤ 2*(N:ℝ)^6*δ
    := by
  dsimp only
  rw [reflect_sum,norm_mul,Complex.norm_ofNat]
  have hh := transfer (Icc 1 N ×ˢ Icc 1 N) freq (raw a c b) (wt χ b z) δ ((N:ℝ)^4)
    hδ (by positivity) (fun y => by rw [observe]; exact h y)
    (wt_bound hN χ hχ b hb z hz) (wt_same χ hχ hχmul b z)
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq ?_)
  rw [card_product,Nat.card_Icc, show N+1-1=N by omega,Nat.cast_mul]
  ring
end
end TR

namespace TR
open Finset
open scoped Classical ComplexConjugate

private lemma f_diff (N : ℕ) (a : ℕ → ℂ) : Differentiable ℂ (F N a) := by
  refine Differentiable.fun_sum fun n _ => ?_
  exact ((differentiable_id.mul_const (Real.log n : ℂ)).cexp).const_mul _

private lemma f_bound {N : ℕ} (a : ℕ → ℝ) (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖=1)
    {j : ℝ} {z : ℂ} (hz : dist z (Complex.I*j) ≤ 20) :
    ‖F N (fun n => (a n:ℂ)*χ n) z‖ ≤ (∑ n ∈ Icc 1 N, |a n|) * (N:ℝ)^20 := by
  have hr : z.re ≤ 20 := by
    rw [dist_eq_norm_sub] at hz
    have hh := (Complex.abs_re_le_norm _).trans hz
    simp [Complex.mul_re] at hh
    exact (le_abs_self _).trans hh
  unfold F
  apply (norm_sum_le _ _).trans
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  rw [norm_mul,norm_mul,hχ,mul_one,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ Real.exp (↑(20 : ℕ) * Real.log n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simpa using hr) (Real.log_nonneg hn'))
    _ = (n : ℝ)^20 := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_Icc.mp hn).2) _

private lemma two_pow {N : ℕ} (hN : 2 ≤ N) {K : ℝ} (hk : (N:ℝ)^25 ≤ K) {n : ℕ} (hn : n ≤ 20) :
    2 * (N:ℝ)^n ≤ K := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ (N:ℝ)*(N:ℝ)^n := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (N:ℝ)^(n+1) := (pow_succ' _ _).symm
    _ ≤ (N:ℝ)^25 := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ K := hk
theorem bounds (N : ℕ) (hN : 2 ≤ N) (a c : ℕ → ℝ) (ha : ∀ n ∈ Icc 1 N, 0 ≤ a n)
    (hc : ∀ n ∈ Icc 1 N, 0 ≤ c n) (sa : ∑ n ∈ Icc 1 N, a n = 1)
    (sc : ∑ n ∈ Icc 1 N, c n = 1)
    (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖=1)
    (hχmul : ∀ n m : ℕ, 0 < n → 0 < m → χ (n*m)=χ n*χ m)
    (K δ : ℝ) (hk : (N:ℝ)^25 ≤ K) (hd : 0 ≤ δ)
    (h : ∀ b ∈ ({0,1/2,Real.sqrt 2/2} : Finset ℝ), ∀ y : ℝ,
      |‖F N (fun i => (a i : ℂ)) (b+Complex.I*y)‖^2 -
      ‖F N (fun i => (c i : ℂ)) (b+Complex.I*y)‖^2| ≤ δ) :
    let U := F N (fun i => ((a i+c i : ℝ):ℂ)*χ i)
    let V := F N (fun i => ((a i-c i : ℝ):ℂ)*χ i)
    let M := ∑ n ∈ Icc 1 N, |a n-c n|
    Differentiable ℂ U ∧ Differentiable ℂ V ∧
    (∀ j : ℝ, ∀ z, dist z (Complex.I*j) ≤ 20 → ‖U z‖ ≤ K) ∧
    (∀ j : ℝ, ∀ z, dist z (Complex.I*j) ≤ 20 → ‖V z‖ ≤ M*K) ∧
    (∀ y t : ℝ, t = 0 ∨ t = 1 ∨ t = Real.sqrt 2 → ∀ x ∈ Set.Icc (-2:ℝ) 3,
      t-x ∈ Set.Icc (-2:ℝ) 3 →
      ‖U (x+Complex.I*y)*star (V ((t-x:ℝ)+Complex.I*y)) +
        V (x+Complex.I*y)*star (U ((t-x:ℝ)+Complex.I*y))‖ ≤ K*δ)
    := by
  intro U V M
  refine ⟨f_diff _ _,f_diff _ _,?_,?_,?_⟩
  · intro j z hz
    refine (f_bound (N:=N) (fun n => a n + c n) χ hχ hz).trans ?_
    have hs : ∑ n ∈ Icc 1 N, |a n + c n| = 2 := by
      calc
        _ = ∑ n ∈ Icc 1 N, (a n + c n) := sum_congr rfl fun n hn =>
          abs_of_nonneg (add_nonneg (ha _ hn) (hc _ hn))
        _ = _ := by rw [sum_add_distrib,sa,sc]; norm_num
    rw [hs]
    exact two_pow hN hk le_rfl
  · intro j z hz
    refine (f_bound (N:=N) (fun n => a n - c n) χ hχ hz).trans ?_
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (show (1:ℝ) ≤ N by exact_mod_cast
      (show 1 ≤ N by omega)) (show 20 ≤ 25 by decide)).trans hk)
      (sum_nonneg fun _ _ => abs_nonneg _)
  · intro y t ht x hx _
    have htb : t/2 ∈ ({0,1/2,Real.sqrt 2/2} : Finset ℝ) := by
      rcases ht with rfl|rfl|rfl <;> simp
    have hta : |t/2| ≤ 1 := by
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      rcases ht with rfl|rfl|rfl <;> apply abs_le.mpr <;> constructor <;> nlinarith
    have hz : |((x:ℂ)+Complex.I*y).re| ≤ 3 := by
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
        zero_mul,mul_zero,sub_zero,add_zero]
      exact abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    have he : 2 * ((t/2:ℝ):ℂ) - conj ((x:ℂ)+Complex.I*y) = ((t-x:ℝ):ℂ)+Complex.I*y := by
      rw [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
      push_cast
      ring
    have hr := reflection hN a c χ hχ hχmul (t/2) δ hta hd (h _ htb) (x+Complex.I*y) hz
    dsimp only at hr
    rw [he] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (two_pow hN hk (by decide)) hd)
end TR

namespace TR

private lemma chain_near (x y t s : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1)
    (hy : 0 ≤ y) (hY : y ≤ 1) (ht : |t-s| ≤ 1) :
    ‖((x:ℂ)+Complex.I*t)-((y:ℂ)+Complex.I*s)‖ ≤ 2 := by
  rw [add_sub_add_comm,←mul_sub,←Complex.ofReal_sub,←Complex.ofReal_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  have hxy : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem chain (N : ℕ) (U V : ℂ → ℂ) (z : ℕ → ℂ)
    (hz : ∀ j ≤ N^3, ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ z j = (x:ℂ)+Complex.I*j)
    (ε A E : ℝ) (he : 0 < ε) (ha : 1 ≤ A) (hE : 0 ≤ E)
    (hu : ∀ j ≤ N^3, ε ≤ ‖U (z j)‖ ∧ ∀ w : ℂ, ‖w-z j‖ ≤ 2 →
      ‖U w‖ ≤ A ∧ ‖V w-V (z j)/U (z j)*U w‖ ≤ E) :
    ∀ x : ℝ, 0 ≤ x → x ≤ (N:ℝ)^3 →
      ‖V (Complex.I*x)-V (z 0)/U (z 0)*U (Complex.I*x)‖ ≤ E+(N:ℝ)^3*(E/ε)*A
      := by
  let c := fun j => V (z j)/U (z j)
  have step (j : ℕ) (hj : j ≤ N^3) : ‖c j - c 0‖ ≤ (j:ℝ)*(E/ε) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ N^3 := by omega
      have hd : ‖z (j+1)-z j‖ ≤ 2 := by
        obtain ⟨x,hx,hX,hzx⟩ := hz _ hj
        obtain ⟨y,hy,hY,hzy⟩ := hz _ hj'
        rw [hzx,hzy]
        simpa using chain_near x y ((j:ℝ)+1) j hx hX hy hY (by simp)
      have hlow := (hu _ hj).1
      have hne := norm_pos_iff.mp (he.trans_le hlow)
      have hstep : ‖c (j+1)-c j‖ ≤ E/ε := by
        apply (le_div_iff₀ he).mpr
        refine (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)).trans ?_
        rw [← norm_mul,sub_mul,show c (j+1) * U (z (j+1)) = V (z (j+1)) from div_mul_cancel₀ _ hne]
        exact ((hu _ hj').2 _ hd).2
      have htri := norm_add_le (c (j+1)-c j) (c j-c 0)
      rw [sub_add_sub_cancel] at htri
      rw [Nat.cast_succ]
      exact htri.trans ((add_le_add hstep (ih hj')).trans_eq (by ring))
  intro t ht ht'
  let j := ⌊t⌋₊
  have hj : (j : ℝ) ≤ t := Nat.floor_le ht
  have hjT : (j : ℝ) ≤ (N:ℝ)^3 := hj.trans ht'
  have hj' : j ≤ N^3 := by exact_mod_cast hjT
  have hd : ‖Complex.I*t-z j‖ ≤ 2 := by
    obtain ⟨x,hx,hX,hzx⟩ := hz _ hj'
    rw [hzx]
    have hf : t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl : |t-j| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    simpa using chain_near 0 x t j le_rfl zero_le_one hx hX hl
  obtain ⟨hb,hl⟩ := (hu _ hj').2 _ hd
  let w := Complex.I*t
  change ‖V w-c 0*U w‖ ≤ _
  rw [show V w - c 0 * U w = (V w - c j * U w) + (c j - c 0) * U w by ring]
  apply (norm_add_le _ _).trans
  refine add_le_add hl ?_
  rw [norm_mul]
  exact mul_le_mul ((step j hj').trans (mul_le_mul_of_nonneg_right hjT (by positivity)))
    hb (norm_nonneg _) (by positivity)
end TR

namespace TR
open Finset
lemma finish {N : ℕ} (hN : 2 ≤ N) (u v : ℕ → ℝ)
    (hu : ∀ n ∈ Icc 1 N, 0 ≤ u n) (su : ∑ n ∈ Icc 1 N, u n = 2)
    (sv : ∑ n ∈ Icc 1 N, v n = 0)
    (χ : ℕ → ℂ) (hc : ∀ n, ‖χ n‖ = 1) (a : ℂ) (R : ℝ)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ (N:ℝ)^3 →
      ‖F N (fun n => (v n:ℂ)*χ n) (Complex.I*x)-a*F N (fun n => (u n:ℂ)*χ n) (Complex.I*x)‖ ≤ R) :
    ∑ n ∈ Icc 1 N, |v n| ≤ 16*N*R := by
  let d (n : ℕ) := (v n:ℂ)-a*u n
  have he : ∑ n ∈ Icc 1 N, ‖d n‖ ≤ N*(8*R) := by
    have hf := recover hN (fun n => d n*χ n) R (by
      intro x hx hx'
      convert h x hx hx' using 2
      unfold F
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun n _ => by unfold d; ring))
    calc
      _ ≤ ∑ _n ∈ Icc 1 N, 8*R := Finset.sum_le_sum fun n hn => by simpa only [norm_mul,hc,mul_one] using hf n hn
      _ = _ := by simp [Nat.card_Icc]
  have ha : ‖a‖*2 ≤ N*(8*R) := by
    have hh := (norm_sum_le (Icc 1 N) d).trans he
    unfold d at hh
    rw [sum_sub_distrib,← mul_sum,← Complex.ofReal_sum,← Complex.ofReal_sum,sv,su] at hh
    simpa [norm_mul] using hh
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (‖d n‖ + ‖a‖*u n) := by
      apply sum_le_sum
      intro n hn
      have ht := norm_add_le (d n) (a*u n)
      rw [show d n + a*u n = (v n:ℂ) by unfold d; ring,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hu n hn)] at ht
      exact ht
    _ ≤ _ := by rw [sum_add_distrib,← mul_sum,su]; linarith
end TR

namespace TR

set_option maxRecDepth 4500 in
set_option maxHeartbeats 600000 in
theorem absorb {N K M δ : ℝ} (hn : 2 ≤ N) (hk : N ≤ K) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (h : let E := M/K^25+K^1600*δ
         let R := E+E*K*K
         M ≤ 16*N*(R+N^3*(R/(1/K))*K)) :
    M ≤ 32*N*K^1609*δ := by
  have h2 := hn.trans hk
  have h1 : 1 ≤ K := by linarith
  have h0 : 0 < K := by linarith
  have hn0 : 0 < N := by linarith
  let E := M/K^25+K^1600*δ
  let R := E+E*K*K
  have hE : 0 ≤ E := by unfold E; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have aux (n : ℕ) : 1+K^n ≤ K^(n+1) := by
    rw [pow_succ]
    nlinarith [one_le_pow₀ h1 (n := n)]
  have h3 : R ≤ E*K^3 := by
    calc
      R = E*(1+K^2) := by unfold R; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (aux 2) hE
  have h6 : 1+N^3*K^2 ≤ K^6 := by
    apply le_trans _ (aux 5)
    rw [show K^5 = K^3*K^2 by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn0.le hk 3) (sq_nonneg K)) 1
  have h9 : R+N^3*(R/(1/K))*K ≤ E*K^9 := by
    calc
      _ = R*(1+N^3*K^2) := by rw [one_div, div_inv_eq_mul]; ring
      _ ≤ E*K^3*K^6 := mul_le_mul h3 h6 (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc,← pow_add]
  have hu : 32*N ≤ K^16 := by
    have h32 : 32 ≤ K^5 := by
      exact (show (32:ℝ) = 2^5 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) h2 5)
    calc
      _ ≤ K^5*K := mul_le_mul h32 hk hn0.le (by positivity)
      _ = K^6 := by ring
      _ ≤ K^16 := pow_le_pow_right₀ h1 (by decide)
  have ht : 16*N*(M/K^16) ≤ M/2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hu hm]
  have heq : E*K^9 = M/K^16+K^1609*δ := by
    unfold E
    rw [add_mul,show K^1609 = K^1600*K^9 from pow_add K 1600 9,
      mul_right_comm (K^1600) δ]
    congr 1
    field_simp
  have hh := h.trans (mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 16*N))
  rw [heq,mul_add] at hh
  linarith only [hh,ht]

end TR

open Finset TR
set_option maxRecDepth 4500 in
set_option maxHeartbeats 800000 in
theorem Conjectures.TriangleLogSaving.Tr02 : (open scoped Classical in
let P := fun (N : ℕ) (a : ℕ → ℝ) =>
 (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 N, a n) = 1
let I := fun (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 N,
   (a n:ℂ) * Complex.exp (((b:ℂ)+Complex.I*y) * Real.log n)‖^2
∀ D : ℕ, 0 < D → ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
 ∀ N : ℕ, 2 ≤ N → ∀ a c, P N a → P N c →
 let S := (Finset.Icc 1 N).filter fun n => 0 < a n + c n
 (∃ q : ℕ, Nat.Prime q ∧ ∀ p : ℕ, Nat.Prime p → p ≠ q →
   ∀ n ∈ S, ∀ m ∈ S, n.factorization p ≤ m.factorization p + D) →
 ∀ δ : ℝ, 0 ≤ δ →
 (∀ b ∈ ({0,1/2,Real.sqrt 2/2} : Finset ℝ), ∀ y : ℝ, |I N a b y - I N c b y| ≤ δ) →
 (∑ n ∈ Finset.Icc 1 N, |a n-c n|) ≤ C*(N:ℝ)^A * δ) := by
  intro P J D hD
  obtain ⟨B,hB,hp⟩ := peak D hD
  let L := B+25
  have hL : 0 < L := by unfold L; linarith
  refine ⟨1+L*1609,32,by positivity,by norm_num,?_⟩
  intro N hN a c ha hc S hq δ hd hh
  obtain ⟨q,hq,hwidth⟩ := hq
  let u (n : ℕ) := a n+c n
  let v (n : ℕ) := a n-c n
  have hu (n) (hn : n ∈ Icc 1 N) : 0 ≤ u n := add_nonneg (ha.1 n hn) (hc.1 n hn)
  have su : ∑ n ∈ Icc 1 N, u n = 2 := by unfold u; rw [sum_add_distrib,ha.2,hc.2]; norm_num
  have sv : ∑ n ∈ Icc 1 N, v n = 0 := by unfold v; rw [sum_sub_distrib,ha.2,hc.2,sub_self]
  obtain ⟨χ,hχ,hχm,hhp⟩ := hp N hN u hu su q hq hwidth
  let K := (N:ℝ)^L
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn1 : 1 ≤ (N:ℝ) := by linarith
  have hn0 : 0 < (N:ℝ) := by linarith
  have hk25 : (N:ℝ)^25 ≤ K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by unfold L; norm_num; linarith)
  have hnk : (N:ℝ) ≤ K := (le_self_pow₀ hn1 (by decide : (25:ℕ) ≠ 0)).trans hk25
  have hk := hn.trans hnk
  have kp : 0 < K := by linarith
  let U := F N (fun i => (u i:ℂ)*χ i)
  let V := F N (fun i => (v i:ℂ)*χ i)
  let M := ∑ n ∈ Icc 1 N, |v n|
  have hm : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨du,dv,bu,bv,hr⟩ := bounds N hN a c ha.1 hc.1 ha.2 hc.2 χ hχ hχm K δ hk25 hd hh
  have hx (j : ℕ) : ∃ x : ℝ, j ≤ N^3 → 0 ≤ x ∧ x ≤ 1 ∧ 1/K ≤ ‖U (x+Complex.I*j)‖ := by
    by_cases hj : j ≤ N^3
    · obtain ⟨x,hx,hx',hx''⟩ := hhp j hj
      refine ⟨x,fun _ => ⟨hx,hx',le_trans ?_ hx''⟩⟩
      rw [Real.rpow_neg hn0.le,← one_div]
      exact one_div_le_one_div_of_le (by positivity : 0 < (N:ℝ)^B)
        (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold L; linarith))
    · exact ⟨0,fun e => (hj e).elim⟩
  let x j := (hx j).choose
  let z (j : ℕ) : ℂ := x j+Complex.I*j
  let E := M/K^25+K^1600*δ
  let R := E+E*K*K
  have hz (j : ℕ) (hj : j ≤ N^3) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z j = t+Complex.I*j :=
    ⟨x j,((hx j).choose_spec hj).1,((hx j).choose_spec hj).2.1,rfl⟩
  have hchain := chain N U V z hz (1/K) K R (by positivity) (by linarith)
    (by unfold R E; positivity) (by
      intro j hj
      obtain ⟨h1,h2,h3⟩ := (hx j).choose_spec hj
      refine ⟨h3,?_⟩
      have hw : dist (z j) (Complex.I*(j:ℝ)) ≤ 1 := by
        simp only [z,Complex.ofReal_natCast,dist_eq_norm_sub,add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ x j from h1)]
        exact h2
      exact disk hk hm hd du dv (bu j) (bv j) hw ((div_le_iff₀ kp).mp h3) hr)
  have hf := finish hN u v hu su sv χ hχ (V (z 0)/U (z 0)) _ hchain
  have ht := absorb hn hnk hm hd hf
  rw [Real.rpow_add hn0,Real.rpow_one,show (N:ℝ)^(L*1609) = K^1609 by
    unfold K; rw [← Real.rpow_mul_natCast hn0.le]; norm_num,← mul_assoc]
  exact ht
