import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteExposureBase

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical Real
open Finset Matrix MeasureTheory

section OrdinaryWalk

/-! ## Section 1: Elementary Inequalities & Frobenius Norm on `Tor d L` -/

lemma exp_neg_sub_one_add_le {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp (-u) - (1 - u) ∧ Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-u)]
  · have hsum : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hq_pos : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
    have hprod : 1 ≤ (1 - u + u ^ 2 / 2) * Real.exp u := by
      have h1 : 1 ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) := by
        nlinarith [sq_nonneg (u ^ 2)]
      exact h1.trans (mul_le_mul_of_nonneg_left hsum hq_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-u)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    linarith

lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
  rw [← Real.exp_add, show -a + -(b - a) = -b by ring] at h2
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos]
  have h1 : |(-2 : ℝ) * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2)| =
      2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| := by
    rw [abs_mul, abs_mul]; norm_num
  rw [h1]
  have hs1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hs2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h2 : |(x - y) / 2| = |x - y| / 2 := by rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [h2] at hs2
  have hnn : 0 ≤ |Real.sin ((x - y) / 2)| := abs_nonneg _
  nlinarith

def frobNormSq (d L : ℕ) [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ) : ℝ :=
  ∑ x : Tor d L, ∑ y : Tor d L, M x y * M x y

def frobNorm (d L : ℕ) [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ) : ℝ :=
  Real.sqrt (frobNormSq d L M)

lemma frobNormSq_nonneg (d L : ℕ) [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ) :
    0 ≤ frobNormSq d L M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma frobNorm_nonneg (d L : ℕ) [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ) :
    0 ≤ frobNorm d L M := Real.sqrt_nonneg _

lemma abs_entry_le_frobNorm (d L : ℕ) [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (x y : Tor d L) : |M x y| ≤ frobNorm d L M := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc M x y ^ 2 = M x y * M x y := sq _
    _ ≤ ∑ y' : Tor d L, M x y' * M x y' :=
        Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ y)
    _ ≤ frobNormSq d L M :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ x)

lemma frobNorm_smul (d L : ℕ) [NeZero L] (c : ℝ) (M : Matrix (Tor d L) (Tor d L) ℝ) :
    frobNorm d L (c • M) = |c| * frobNorm d L M := by
  unfold frobNorm frobNormSq
  have h : (∑ x : Tor d L, ∑ y : Tor d L, (c • M) x y * (c • M) x y) =
      c ^ 2 * (∑ x : Tor d L, ∑ y : Tor d L, M x y * M x y) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma frobNorm_add_le (d L : ℕ) [NeZero L] (A B : Matrix (Tor d L) (Tor d L) ℝ) :
    frobNorm d L (A + B) ≤ frobNorm d L A + frobNorm d L B := by
  have hAB : (∑ x : Tor d L, ∑ y : Tor d L, A x y * B x y) ≤ frobNorm d L A * frobNorm d L B := by
    have hcs : (∑ x : Tor d L, ∑ y : Tor d L, A x y * B x y) ^ 2 ≤
        frobNormSq d L A * frobNormSq d L B := by
      set S := ∑ x : Tor d L, ∑ y : Tor d L, A x y * B x y
      set nA := frobNormSq d L A
      set nB := frobNormSq d L B
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * nA - 2 * t * S + nB := fun t => by
        have hnn : 0 ≤ ∑ x : Tor d L, ∑ y : Tor d L, (t * A x y - B x y) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : (∑ x : Tor d L, ∑ y : Tor d L, (t * A x y - B x y) ^ 2) =
            t ^ 2 * nA - 2 * t * S + nB := by
          have hpt : ∀ x y : Tor d L, (t * A x y - B x y) ^ 2 =
              t ^ 2 * (A x y * A x y) - 2 * t * (A x y * B x y) + B x y * B x y := fun x y => by ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
        linarith
      by_cases hA0 : nA = 0
      · have hS0 : S = 0 := by
          by_contra hSne
          have hq := hquad ((nB + 1) / (2 * S))
          rw [hA0, mul_zero, zero_sub] at hq
          have hmul : 2 * ((nB + 1) / (2 * S)) * S = nB + 1 := by field_simp [hSne]
          linarith
        rw [hS0, hA0]; norm_num
      · have hApos : 0 < nA := lt_of_le_of_ne (frobNormSq_nonneg d L A) (Ne.symm hA0)
        have hq := hquad (S / nA)
        have hmul : (S / nA) ^ 2 * nA - 2 * (S / nA) * S + nB = (nA * nB - S ^ 2) / nA := by
          field_simp [hApos.ne']; ring
        rw [hmul, div_nonneg_iff] at hq
        rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    calc (∑ x : Tor d L, ∑ y : Tor d L, A x y * B x y)
        ≤ |∑ x : Tor d L, ∑ y : Tor d L, A x y * B x y| := le_abs_self _
      _ = Real.sqrt ((∑ x : Tor d L, ∑ y : Tor d L, A x y * B x y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (frobNormSq d L A * frobNormSq d L B) := Real.sqrt_le_sqrt hcs
      _ = frobNorm d L A * frobNorm d L B := Real.sqrt_mul (frobNormSq_nonneg d L A) _
  have hsq : frobNormSq d L (A + B) ≤ (frobNorm d L A + frobNorm d L B) ^ 2 := by
    have hexp : frobNormSq d L (A + B) =
        frobNormSq d L A + 2 * (∑ x : Tor d L, ∑ y : Tor d L, A x y * B x y) + frobNormSq d L B := by
      unfold frobNormSq
      have h1 : ∀ x y : Tor d L, (A + B) x y * (A + B) x y =
          A x y * A x y + 2 * (A x y * B x y) + B x y * B x y := fun x y => by
        simp only [Matrix.add_apply]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, show frobNorm d L A ^ 2 = frobNormSq d L A from
        Real.sq_sqrt (frobNormSq_nonneg d L A),
      show frobNorm d L B ^ 2 = frobNormSq d L B from
        Real.sq_sqrt (frobNormSq_nonneg d L B)]
    linarith
  calc frobNorm d L (A + B) = Real.sqrt (frobNormSq d L (A + B)) := rfl
    _ ≤ Real.sqrt ((frobNorm d L A + frobNorm d L B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm d L A + frobNorm d L B :=
        Real.sqrt_sq (add_nonneg (frobNorm_nonneg d L A) (frobNorm_nonneg d L B))

lemma frobNorm_sub_le (d L : ℕ) [NeZero L] (A B C : Matrix (Tor d L) (Tor d L) ℝ) :
    frobNorm d L (A - C) ≤ frobNorm d L (A - B) + frobNorm d L (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]; exact frobNorm_add_le d L _ _

lemma frobNorm_mul_le_of_left_op (d L : ℕ) [NeZero L]
    (A B : Matrix (Tor d L) (Tor d L) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ v : Tor d L → ℝ, ipT d L (A.mulVec v) (A.mulVec v) ≤ c ^ 2 * ipT d L v v) :
    frobNorm d L (A * B) ≤ c * frobNorm d L B := by
  have hsq : frobNormSq d L (A * B) ≤ c ^ 2 * frobNormSq d L B := by
    unfold frobNormSq
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun x y => B x y * B x y),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hcol : ∀ x : Tor d L, (A * B) x y = A.mulVec (fun z => B z y) x := fun x => by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp_rw [hcol]
    exact hA (fun z => B z y)
  calc frobNorm d L (A * B) = Real.sqrt (frobNormSq d L (A * B)) := rfl
    _ ≤ Real.sqrt (c ^ 2 * frobNormSq d L B) := Real.sqrt_le_sqrt hsq
    _ = c * frobNorm d L B := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; rfl

lemma frobNorm_mul_le_of_right_op (d L : ℕ) [NeZero L]
    (A B : Matrix (Tor d L) (Tor d L) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ v : Tor d L → ℝ, ipT d L (B.transpose.mulVec v) (B.transpose.mulVec v) ≤ c ^ 2 * ipT d L v v) :
    frobNorm d L (A * B) ≤ c * frobNorm d L A := by
  have hsq : frobNormSq d L (A * B) ≤ c ^ 2 * frobNormSq d L A := by
    unfold frobNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hrow : ∀ y : Tor d L, (A * B) x y = B.transpose.mulVec (fun z => A x z) y := fun y => by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    simp_rw [hrow]
    exact hB (fun z => A x z)
  calc frobNorm d L (A * B) = Real.sqrt (frobNormSq d L (A * B)) := rfl
    _ ≤ Real.sqrt (c ^ 2 * frobNormSq d L A) := Real.sqrt_le_sqrt hsq
    _ = c * frobNorm d L A := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]; rfl

lemma frobNorm_pow_sub_pow_le (d L : ℕ) [NeZero L]
    (A B : Matrix (Tor d L) (Tor d L) ℝ)
    (hA : ∀ v : Tor d L → ℝ, ipT d L (A.mulVec v) (A.mulVec v) ≤ ipT d L v v)
    (hBt : ∀ v : Tor d L → ℝ, ipT d L (B.transpose.mulVec v) (B.transpose.mulVec v) ≤ ipT d L v v)
    (N : ℕ) :
    frobNorm d L (A ^ N - B ^ N) ≤ (N : ℝ) * frobNorm d L (A - B) := by
  induction N with
  | zero =>
    simp [frobNorm, frobNormSq]
  | succ N ih =>
    have hsplit : A ^ (N + 1) - B ^ (N + 1) = A * (A ^ N - B ^ N) + (A - B) * B ^ N := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hBtN : ∀ v : Tor d L → ℝ,
        ipT d L ((B ^ N).transpose.mulVec v) ((B ^ N).transpose.mulVec v) ≤ ipT d L v v := by
      clear ih hsplit
      induction N with
      | zero => intro v; simp
      | succ k ihk =>
        intro v
        rw [pow_succ, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
        exact (hBt _).trans (ihk v)
    rw [hsplit]
    have h1 := frobNorm_add_le d L (A * (A ^ N - B ^ N)) ((A - B) * B ^ N)
    have h2 : frobNorm d L (A * (A ^ N - B ^ N)) ≤ 1 * frobNorm d L (A ^ N - B ^ N) :=
      frobNorm_mul_le_of_left_op d L A (A ^ N - B ^ N) zero_le_one (fun v => by simpa using hA v)
    have h3 : frobNorm d L ((A - B) * B ^ N) ≤ 1 * frobNorm d L (A - B) :=
      frobNorm_mul_le_of_right_op d L (A - B) (B ^ N) zero_le_one (fun v => by simpa using hBtN v)
    push_cast
    linarith

lemma frobNorm_le_of_entry_le (d L : ℕ) [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ x y : Tor d L, |M x y| ≤ C) :
    frobNorm d L M ≤ (nV d L : ℝ) * C := by
  have hsq : frobNormSq d L M ≤ ((nV d L : ℝ) * C) ^ 2 := by
    unfold frobNormSq
    calc (∑ x : Tor d L, ∑ y : Tor d L, M x y * M x y)
        ≤ ∑ _x : Tor d L, ∑ _y : Tor d L, C ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            have h := hM x y
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ((nV d L : ℝ) * C) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nV, Fintype.card_pi,
            ZMod.card, Finset.prod_const, Fintype.card_fin, Nat.cast_pow]
          ring
  calc frobNorm d L M = Real.sqrt (frobNormSq d L M) := rfl
    _ ≤ Real.sqrt (((nV d L : ℝ) * C) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (nV d L : ℝ) * C := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hC)

lemma ipT_swapMat_eq (d L : ℕ) [NeZero L] (e : TorEdge d L) (v : Tor d L → ℝ) :
    ipT d L ((swapMat d L e).mulVec v) ((swapMat d L e).mulVec v) = ipT d L v v := by
  unfold ipT
  have hmv : ∀ x : Tor d L, (swapMat d L e).mulVec v x = v (Equiv.swap e.1 (torTip e) x) := fun x => by
    simp only [Matrix.mulVec, dotProduct, swapMat]
    rw [Finset.sum_eq_single (Equiv.swap e.1 (torTip e) x)]
    · simp [Equiv.swap_apply_self]
    · intro y _ hne
      have hne' : Equiv.swap e.1 (torTip e) y ≠ x := fun h => hne (by rw [← h, Equiv.swap_apply_self])
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hmv]
  exact Equiv.sum_comp (Equiv.swap e.1 (torTip e)) (fun z => v z * v z)

/-! ## Section 2: Ordinary Discrete-Time Torus Walk `ordSwapMat`, `ordSliceMat`, `ordWalkMat` -/

def ordSwapMat (d L : ℕ) [NeZero L] (pE : ℝ) (e : TorEdge d L) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  (1 - pE) • (1 : Matrix (Tor d L) (Tor d L) ℝ) + pE • swapMat d L e

def ordEdgeAt (d L : ℕ) [NeZero L] (hd : 0 < d) (t : ℕ) : TorEdge d L :=
  torEdgeEquiv d L ⟨t % nE d L, Nat.mod_lt t (nE_pos d L hd)⟩

def ordSliceMat (d L : ℕ) [NeZero L] (pE : ℝ) : Matrix (Tor d L) (Tor d L) ℝ :=
  (List.range (nE d L)).foldl
    (fun M r => if h : r < nE d L then ordSwapMat d L pE (torEdgeEquiv d L ⟨r, h⟩) * M else M) 1

def ordWalkMat (d L : ℕ) [NeZero L] (hd : 0 < d) (pE : ℝ) (a b : ℕ) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  (List.range (b - a)).foldl (fun M j => ordSwapMat d L pE (ordEdgeAt d L hd (a + j)) * M) 1

def torusLaplacian (d L : ℕ) [NeZero L] : Matrix (Tor d L) (Tor d L) ℝ :=
  ∑ e : TorEdge d L, (swapMat d L e - (1 : Matrix (Tor d L) (Tor d L) ℝ))

lemma ordSwapMat_symm (d L : ℕ) [NeZero L] (pE : ℝ) (e : TorEdge d L) :
    (ordSwapMat d L pE e).transpose = ordSwapMat d L pE e := by
  unfold ordSwapMat
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, swapMat_symm]

lemma ordSwapMat_nonneg (d L : ℕ) [NeZero L] {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (e : TorEdge d L) (x y : Tor d L) : 0 ≤ ordSwapMat d L pE e x y := by
  unfold ordSwapMat
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have h1 : 0 ≤ (1 - pE) * (if x = y then (1 : ℝ) else 0) :=
    mul_nonneg (by linarith) (by split_ifs <;> norm_num)
  have h2 : 0 ≤ pE * swapMat d L e x y := mul_nonneg hp0 (swapMat_nonneg d L e x y)
  linarith

lemma ordSwapMat_col_sum (d L : ℕ) [NeZero L] (pE : ℝ) (e : TorEdge d L) (y : Tor d L) :
    (∑ x : Tor d L, ordSwapMat d L pE e x y) = 1 := by
  unfold ordSwapMat
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, swapMat_col_sum, Matrix.one_apply]
  simp

lemma ordSwapMat_row_sum (d L : ℕ) [NeZero L] (pE : ℝ) (e : TorEdge d L) (x : Tor d L) :
    (∑ y : Tor d L, ordSwapMat d L pE e x y) = 1 := by
  rw [← ordSwapMat_col_sum d L pE e x]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := congr_fun (congr_fun (ordSwapMat_symm d L pE e) y) x
  simpa [Matrix.transpose_apply] using this

lemma ordSwapMat_ip_le (d L : ℕ) [NeZero L] {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (e : TorEdge d L) (v : Tor d L → ℝ) :
    ipT d L ((ordSwapMat d L pE e).mulVec v) ((ordSwapMat d L pE e).mulVec v) ≤ ipT d L v v := by
  have hlin : (ordSwapMat d L pE e).mulVec v = (1 - pE) • v + pE • (swapMat d L e).mulVec v := by
    unfold ordSwapMat; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hlin]
  have hconv : ∀ x : Tor d L,
      ((1 - pE) * v x + pE * (swapMat d L e).mulVec v x) ^ 2 ≤
        (1 - pE) * (v x) ^ 2 + pE * ((swapMat d L e).mulVec v x) ^ 2 := fun x => by
    have hnn : 0 ≤ pE * (1 - pE) * (v x - (swapMat d L e).mulVec v x) ^ 2 :=
      mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _)
    linarith
  have hsum : ipT d L ((1 - pE) • v + pE • (swapMat d L e).mulVec v)
        ((1 - pE) • v + pE • (swapMat d L e).mulVec v) ≤
      (1 - pE) * ipT d L v v + pE * ipT d L ((swapMat d L e).mulVec v) ((swapMat d L e).mulVec v) := by
    unfold ipT
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => by
      have := hconv x; nlinarith
  rw [ipT_swapMat_eq] at hsum
  linarith

lemma ordWalkMat_self (d L : ℕ) [NeZero L] (hd : 0 < d) (pE : ℝ) (a : ℕ) :
    ordWalkMat d L hd pE a a = 1 := by
  simp [ordWalkMat]

lemma ordWalkMat_succ (d L : ℕ) [NeZero L] (hd : 0 < d) (pE : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ordWalkMat d L hd pE a (b + 1) =
      ordSwapMat d L pE (ordEdgeAt d L hd b) * ordWalkMat d L hd pE a b := by
  unfold ordWalkMat
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hadd : a + (b - a) = b := by omega
  rw [hadd]

lemma ordWalkMat_add (d L : ℕ) [NeZero L] (hd : 0 < d) (pE : ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ordWalkMat d L hd pE b c * ordWalkMat d L hd pE a b = ordWalkMat d L hd pE a c := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbc
    subst hb0; simp [ordWalkMat_self]
  | succ c ih =>
    by_cases hEq : b = c + 1
    · subst hEq; simp [ordWalkMat_self]
    · have hbc' : b ≤ c := by omega
      rw [ordWalkMat_succ d L hd pE hbc', ordWalkMat_succ d L hd pE (hab.trans hbc'),
        Matrix.mul_assoc, ih hbc']

lemma ordWalkMat_slice (d L : ℕ) [NeZero L] (hd : 0 < d) (pE : ℝ) (m : ℕ) :
    ordWalkMat d L hd pE (m * nE d L) ((m + 1) * nE d L) = ordSliceMat d L pE := by
  unfold ordWalkMat ordSliceMat
  have hsub : (m + 1) * nE d L - m * nE d L = nE d L := by rw [Nat.add_mul, one_mul]; omega
  rw [hsub]
  have hgen : ∀ k ≤ nE d L,
      (List.range k).foldl (fun M j => ordSwapMat d L pE (ordEdgeAt d L hd (m * nE d L + j)) * M) 1 =
      (List.range k).foldl (fun M r => if h : r < nE d L then ordSwapMat d L pE (torEdgeEquiv d L ⟨r, h⟩) * M else M) 1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
      have hklt : k < nE d L := Nat.lt_of_succ_le hk
      simp only [hklt, dite_true]
      congr 2
      unfold ordEdgeAt
      have hmod : (m * nE d L + k) % nE d L = k := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hklt]
      exact congr_arg (torEdgeEquiv d L) (Fin.ext hmod)
  exact hgen (nE d L) le_rfl

lemma ordWalkMat_mul_nE (d L : ℕ) [NeZero L] (hd : 0 < d) (pE : ℝ) (a m : ℕ) :
    ordWalkMat d L hd pE (a * nE d L) ((a + m) * nE d L) = ordSliceMat d L pE ^ m := by
  induction m with
  | zero => simp [ordWalkMat_self]
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1, ← ordWalkMat_add d L hd pE (Nat.mul_le_mul_right _ (Nat.le_add_right a m))
        (Nat.mul_le_mul_right _ (Nat.le_succ _)),
      ordWalkMat_slice d L hd pE (a + m), ih, pow_succ']

lemma ordWalkMat_nonneg (d L : ℕ) [NeZero L] (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    {a b : ℕ} (hab : a ≤ b) (x y : Tor d L) : 0 ≤ ordWalkMat d L hd pE a b x y := by
  induction b generalizing x with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp [ordWalkMat_self, Matrix.one_apply]; split_ifs <;> norm_num
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [ordWalkMat_self, Matrix.one_apply]; split_ifs <;> norm_num
    · rw [ordWalkMat_succ d L hd pE (by omega)]
      exact Finset.sum_nonneg fun z _ => mul_nonneg
        (ordSwapMat_nonneg d L hp0 hp1 _ x z) (ih (by omega) z)

lemma ordWalkMat_col_sum (d L : ℕ) [NeZero L] (hd : 0 < d) (pE : ℝ)
    {a b : ℕ} (hab : a ≤ b) (y : Tor d L) :
    (∑ x : Tor d L, ordWalkMat d L hd pE a b x y) = 1 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp [ordWalkMat_self, Matrix.one_apply]
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [ordWalkMat_self, Matrix.one_apply]
    · rw [ordWalkMat_succ d L hd pE (by omega)]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ordSwapMat_col_sum, one_mul]
      exact ih (by omega)

lemma ordWalkMat_row_sum (d L : ℕ) [NeZero L] (hd : 0 < d) (pE : ℝ)
    {a b : ℕ} (hab : a ≤ b) (x : Tor d L) :
    (∑ y : Tor d L, ordWalkMat d L hd pE a b x y) = 1 := by
  induction b generalizing x with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp [ordWalkMat_self, Matrix.one_apply]
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [ordWalkMat_self, Matrix.one_apply]
    · rw [ordWalkMat_succ d L hd pE (by omega)]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hih : ∀ z : Tor d L, (∑ y : Tor d L, ordWalkMat d L hd pE a b z y) = 1 :=
        fun z => ih (by omega) z
      simp_rw [← Finset.mul_sum, hih, mul_one]
      exact ordSwapMat_row_sum d L pE _ x

lemma ordWalkMat_ip_le (d L : ℕ) [NeZero L] (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    {a b : ℕ} (hab : a ≤ b) (v : Tor d L → ℝ) :
    ipT d L ((ordWalkMat d L hd pE a b).mulVec v) ((ordWalkMat d L hd pE a b).mulVec v) ≤
      ipT d L v v := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp [ordWalkMat_self]
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [ordWalkMat_self]
    · rw [ordWalkMat_succ d L hd pE (by omega), ← Matrix.mulVec_mulVec]
      exact (ordSwapMat_ip_le d L hp0 hp1 _ _).trans (ih (by omega))

lemma ordWalkMat_transpose_ip_le (d L : ℕ) [NeZero L] (hd : 0 < d) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) {a b : ℕ} (hab : a ≤ b) (v : Tor d L → ℝ) :
    ipT d L ((ordWalkMat d L hd pE a b).transpose.mulVec v)
        ((ordWalkMat d L hd pE a b).transpose.mulVec v) ≤ ipT d L v v := by
  induction b generalizing v with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp [ordWalkMat_self]
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [ordWalkMat_self]
    · rw [ordWalkMat_succ d L hd pE (by omega), Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec, ordSwapMat_symm]
      exact (ih (by omega) _).trans (ordSwapMat_ip_le d L hp0 hp1 _ v)

lemma ordSliceMat_ip_le (d L : ℕ) [NeZero L] (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (v : Tor d L → ℝ) :
    ipT d L ((ordSliceMat d L pE).mulVec v) ((ordSliceMat d L pE).mulVec v) ≤ ipT d L v v := by
  have h0 := ordWalkMat_slice d L hd pE 0
  rw [← h0]
  exact ordWalkMat_ip_le d L hd hp0 hp1 (Nat.mul_le_mul_right (nE d L) (Nat.zero_le 1)) v

lemma ordSliceMat_sub_linear_frob_le (d L : ℕ) [NeZero L] {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) :
    frobNorm d L (ordSliceMat d L pE - ((1 : Matrix (Tor d L) (Tor d L) ℝ) + pE • torusLaplacian d L)) ≤
      4 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) * pE ^ 2 := by
  have hop_diff : ∀ (e : TorEdge d L) (v : Tor d L → ℝ),
      ipT d L ((swapMat d L e - 1).mulVec v) ((swapMat d L e - 1).mulVec v) ≤ 2 ^ 2 * ipT d L v v := by
    intro e v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hpt : ∀ x : Tor d L,
        ((swapMat d L e).mulVec v x - v x) * ((swapMat d L e).mulVec v x - v x) ≤
          2 * ((swapMat d L e).mulVec v x * (swapMat d L e).mulVec v x + v x * v x) := fun x => by
      nlinarith [sq_nonneg ((swapMat d L e).mulVec v x + v x)]
    calc ipT d L ((swapMat d L e).mulVec v - v) ((swapMat d L e).mulVec v - v)
        ≤ ∑ x : Tor d L, 2 * ((swapMat d L e).mulVec v x * (swapMat d L e).mulVec v x + v x * v x) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = 2 * (ipT d L ((swapMat d L e).mulVec v) ((swapMat d L e).mulVec v) + ipT d L v v) := by
          unfold ipT; rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 ^ 2 * ipT d L v v := by rw [ipT_swapMat_eq]; ring
  have hfrob_diff : ∀ e : TorEdge d L,
      frobNorm d L (swapMat d L e - (1 : Matrix (Tor d L) (Tor d L) ℝ)) ≤ 2 * Real.sqrt (nV d L : ℝ) := by
    intro e
    have h1 : frobNorm d L (1 : Matrix (Tor d L) (Tor d L) ℝ) = Real.sqrt (nV d L : ℝ) := by
      unfold frobNorm frobNormSq
      have hs : (∑ x : Tor d L, ∑ y : Tor d L,
          (1 : Matrix (Tor d L) (Tor d L) ℝ) x y * (1 : Matrix (Tor d L) (Tor d L) ℝ) x y) =
          (nV d L : ℝ) := by
        simp [Matrix.one_apply, nV, Fintype.card_pi, ZMod.card]
      rw [hs]
    have h2 : frobNorm d L (swapMat d L e) = Real.sqrt (nV d L : ℝ) := by
      unfold frobNorm frobNormSq
      have hs : (∑ x : Tor d L, ∑ y : Tor d L, swapMat d L e x y * swapMat d L e x y) = (nV d L : ℝ) := by
        have hrow : ∀ x : Tor d L, (∑ y : Tor d L, swapMat d L e x y * swapMat d L e x y) = 1 := fun x => by
          rw [Finset.sum_eq_single (Equiv.swap e.1 (torTip e) x)]
          · simp [swapMat, Equiv.swap_apply_self]
          · intro y _ hne
            have hne' : Equiv.swap e.1 (torTip e) y ≠ x := fun h => hne (by rw [← h, Equiv.swap_apply_self])
            simp [swapMat, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hrow, nV, Fintype.card_pi, ZMod.card]
      rw [hs]
    have hsub : swapMat d L e - 1 = swapMat d L e + (-1 : ℝ) • (1 : Matrix (Tor d L) (Tor d L) ℝ) := by
      ext x y; simp [sub_eq_add_neg]
    rw [hsub]
    calc frobNorm d L (swapMat d L e + (-1 : ℝ) • 1)
        ≤ frobNorm d L (swapMat d L e) + frobNorm d L ((-1 : ℝ) • (1 : Matrix (Tor d L) (Tor d L) ℝ)) :=
          frobNorm_add_le d L _ _
      _ = 2 * Real.sqrt (nV d L : ℝ) := by rw [frobNorm_smul, h1, h2]; simp only [abs_neg, abs_one, one_mul]; ring
  let P : ℕ → Matrix (Tor d L) (Tor d L) ℝ := fun k =>
    (List.range k).foldl
      (fun M r => if h : r < nE d L then ordSwapMat d L pE (torEdgeEquiv d L ⟨r, h⟩) * M else M) 1
  let S : ℕ → Matrix (Tor d L) (Tor d L) ℝ := fun k =>
    ∑ r ∈ Finset.range k, if h : r < nE d L then swapMat d L (torEdgeEquiv d L ⟨r, h⟩) - 1 else 0
  have hS_frob : ∀ k : ℕ, frobNorm d L (S k) ≤ (k : ℝ) * (2 * Real.sqrt (nV d L : ℝ)) := by
    intro k
    induction k with
    | zero => simp [S, frobNorm, frobNormSq]
    | succ k ih =>
      dsimp only [S] at ih ⊢
      rw [Finset.sum_range_succ]
      refine (frobNorm_add_le d L _ _).trans ?_
      have hterm : frobNorm d L (if h : k < nE d L then swapMat d L (torEdgeEquiv d L ⟨k, h⟩) - 1 else 0) ≤
          2 * Real.sqrt (nV d L : ℝ) := by
        split_ifs
        · exact hfrob_diff _
        · simp [frobNorm, frobNormSq]
      push_cast; linarith
  have hind : ∀ k : ℕ, k ≤ nE d L →
      frobNorm d L (P k - (1 + pE • S k)) ≤
        (k : ℝ) ^ 2 * (4 * Real.sqrt (nV d L : ℝ)) * pE ^ 2 := by
    intro k
    induction k with
    | zero => intro _; simp [P, S, frobNorm, frobNormSq]
    | succ k ih =>
      intro hk
      have hklt : k < nE d L := Nat.lt_of_succ_le hk
      set e := torEdgeEquiv d L ⟨k, hklt⟩
      have hP_succ : P (k + 1) = ordSwapMat d L pE e * P k := by
        dsimp only [P]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [hklt, e]
      have hS_succ : S (k + 1) = S k + (swapMat d L e - 1) := by
        dsimp only [S]; rw [Finset.sum_range_succ]; simp [hklt, e]
      have hord_eq : ordSwapMat d L pE e = 1 + pE • (swapMat d L e - 1) := by
        ext x y; unfold ordSwapMat; simp; ring
      have halg : P (k + 1) - (1 + pE • S (k + 1)) =
          ordSwapMat d L pE e * (P k - (1 + pE • S k)) +
          pE ^ 2 • ((swapMat d L e - 1) * S k) := by
        rw [hP_succ, hS_succ, hord_eq]
        ext x y
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
        ring
      rw [halg]
      have h1 := frobNorm_add_le d L (ordSwapMat d L pE e * (P k - (1 + pE • S k)))
        (pE ^ 2 • ((swapMat d L e - 1) * S k))
      have h2 : frobNorm d L (ordSwapMat d L pE e * (P k - (1 + pE • S k))) ≤
          1 * frobNorm d L (P k - (1 + pE • S k)) :=
        frobNorm_mul_le_of_left_op d L _ _ zero_le_one (fun v => by simpa using ordSwapMat_ip_le d L hp0 hp1 e v)
      have h3 : frobNorm d L (pE ^ 2 • ((swapMat d L e - 1) * S k)) ≤
          pE ^ 2 * (2 * ((k : ℝ) * (2 * Real.sqrt (nV d L : ℝ)))) := by
        rw [frobNorm_smul, abs_of_nonneg (sq_nonneg pE)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg pE)
        exact (frobNorm_mul_le_of_left_op d L _ _ (by norm_num) (hop_diff e)).trans
          (mul_le_mul_of_nonneg_left (hS_frob k) (by norm_num))
      have hih := ih (Nat.le_of_succ_le hk)
      have hsq_step : (k : ℝ) ^ 2 + (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hnn : 0 ≤ 4 * Real.sqrt (nV d L : ℝ) * pE ^ 2 := by positivity
      calc frobNorm d L (ordSwapMat d L pE e * (P k - (1 + pE • S k)) + pE ^ 2 • ((swapMat d L e - 1) * S k))
          ≤ frobNorm d L (P k - (1 + pE • S k)) + (k : ℝ) * (4 * Real.sqrt (nV d L : ℝ)) * pE ^ 2 := by linarith
        _ ≤ ((k : ℝ) ^ 2 + (k : ℝ)) * (4 * Real.sqrt (nV d L : ℝ) * pE ^ 2) := by linarith
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (4 * Real.sqrt (nV d L : ℝ) * pE ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_step hnn
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (4 * Real.sqrt (nV d L : ℝ)) * pE ^ 2 := by ring
  have hS_eq : S (nE d L) = torusLaplacian d L := by
    dsimp only [S]; unfold torusLaplacian
    rw [← (torEdgeEquiv d L).sum_comp (fun e => swapMat d L e - 1)]
    symm
    refine Finset.sum_bij (fun (i : Fin (nE d L)) _ => i.val)
      (fun i _ => Finset.mem_range.mpr i.isLt)
      (fun _ _ _ _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp [i.isLt])
  have hfin := hind (nE d L) le_rfl
  rw [hS_eq] at hfin
  exact hfin.trans_eq (by ring)

/-! ## Section 3: Exact Fourier Torus Heat Kernel `heat1D` and `heatTor` -/

def fourier1D (L : ℕ) (m : Fin L) (u : ZMod L) : ℂ :=
  Complex.exp ((2 * Real.pi * ((m.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) * Complex.I)

lemma fourier1D_norm (L : ℕ) (m : Fin L) (u : ZMod L) : ‖fourier1D L m u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma fourier1D_zero_right (L : ℕ) (m : Fin L) : fourier1D L m 0 = 1 := by
  unfold fourier1D; simp

lemma fourier1D_add (L : ℕ) [NeZero L] (m : Fin L) (u v : ZMod L) :
    fourier1D L m (u + v) = fourier1D L m u * fourier1D L m v := by
  unfold fourier1D
  rw [← Complex.exp_add]
  have hL : 0 < L := NeZero.pos L
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hmod : ((u + v).val : ℤ) ≡ (u.val : ℤ) + (v.val : ℤ) [ZMOD (L : ℤ)] := by
    rw [Int.ModEq, ← Int.natCast_add, ZMod.val_add, Int.natCast_emod, Int.emod_emod]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hval : ((u + v).val : ℝ) = (u.val : ℝ) + (v.val : ℝ) + (k : ℝ) * (L : ℝ) := by
    have h1 : ((u + v).val : ℤ) = (u.val : ℤ) + (v.val : ℤ) + (L : ℤ) * k := by linarith
    have h2 : (((u + v).val : ℤ) : ℝ) = (((u.val : ℤ) + (v.val : ℤ) + (L : ℤ) * k : ℤ) : ℝ) :=
      congr_arg Int.cast h1
    push_cast at h2; linarith
  have hexp : (((2 * Real.pi * ((m.val : ℝ) * ((u + v).val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((m.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I +
       ((2 * Real.pi * ((m.val : ℝ) * (v.val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I) +
      (((m.val : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval]; push_cast; field_simp [hL_ne]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma fourier1D_neg (L : ℕ) [NeZero L] (m : Fin L) (u : ZMod L) :
    fourier1D L m (-u) = star (fourier1D L m u) := by
  unfold fourier1D
  have h1 : fourier1D L m (-u) * fourier1D L m u = 1 := by
    rw [← fourier1D_add, neg_add_cancel, fourier1D_zero_right]
  have h2 : star (Complex.exp ((2 * Real.pi * ((m.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) * Complex.I)) *
      Complex.exp ((2 * Real.pi * ((m.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero]
  have hne : Complex.exp ((2 * Real.pi * ((m.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) * Complex.I) ≠ 0 :=
    Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (by simpa [fourier1D] using h1.trans h2.symm)

lemma fourier1D_sum_zmod (L : ℕ) [NeZero L] (m : Fin L) :
    (∑ u : ZMod L, fourier1D L m u) = if m.val = 0 then (L : ℂ) else 0 := by
  have hL : 0 < L := NeZero.pos L
  by_cases hm0 : m.val = 0
  · simp only [hm0, ↓reduceIte, fourier1D, Nat.cast_zero, zero_mul, mul_zero, zero_div,
      Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one]
  · simp only [hm0, ↓reduceIte]
    set ζ : ℂ := Complex.exp ((2 * Real.pi * (m.val : ℝ) / (L : ℝ) : ℝ) * Complex.I)
    have hsum_eq : (∑ u : ZMod L, fourier1D L m u) = ∑ j ∈ Finset.range L, ζ ^ j := by
      symm
      refine Finset.sum_bij (fun j _ => (j : ZMod L)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := congr_arg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at h1
        exact h1
      · intro u _
        exact ⟨u.val, Finset.mem_range.mpr (ZMod.val_lt u), ZMod.natCast_zmod_val u⟩
      · intro j hj
        have hjlt : j < L := Finset.mem_range.mp hj
        simp only [fourier1D, ζ, ← Complex.exp_nat_mul]
        rw [ZMod.val_natCast_of_lt hjlt]
        congr 1; push_cast; ring
    have hζL : ζ ^ L = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hexp : (L : ℂ) * (((2 * Real.pi * (m.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((m.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hLne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      have hre := congr_arg Complex.re h1
      dsimp only [ζ] at hre
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have hpos : 0 < 2 * Real.pi * (m.val : ℝ) / (L : ℝ) := by
        have hmpos : (0 : ℝ) < (m.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        positivity
      have hlt : 2 * Real.pi * (m.val : ℝ) / (L : ℝ) < 2 * Real.pi := by
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        rw [div_lt_iff₀ hLpos]
        have hmlt : (m.val : ℝ) < (L : ℝ) := by exact_mod_cast m.isLt
        nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos (2 * Real.pi * (m.val : ℝ) / (L : ℝ)) < 1 := by
        have hhalf : 2 * (Real.pi * (m.val : ℝ) / (L : ℝ)) = 2 * Real.pi * (m.val : ℝ) / (L : ℝ) := by ring
        have hsin : Real.sin (Real.pi * (m.val : ℝ) / (L : ℝ)) > 0 := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · linarith
          · linarith
        have h2 : Real.cos (2 * Real.pi * (m.val : ℝ) / (L : ℝ)) =
            1 - 2 * Real.sin (Real.pi * (m.val : ℝ) / (L : ℝ)) ^ 2 := by
          have := Real.cos_two_mul' (Real.pi * (m.val : ℝ) / (L : ℝ))
          have hsc := Real.sin_sq_add_cos_sq (Real.pi * (m.val : ℝ) / (L : ℝ))
          rw [hhalf] at this
          linarith
        nlinarith
      linarith
    rw [hsum_eq, geom_sum_eq hζ_ne1, hζL, sub_self, zero_div]

lemma fourier1D_ortho_fin (L : ℕ) [NeZero L] (m₁ m₂ : Fin L) :
    (∑ u : ZMod L, fourier1D L m₁ u * star (fourier1D L m₂ u)) =
      if m₁ = m₂ then (L : ℂ) else 0 := by
  have hL : 0 < L := NeZero.pos L
  let d_idx : Fin L := ⟨(m₁.val + (L - m₂.val)) % L, Nat.mod_lt _ hL⟩
  have hprod : ∀ u : ZMod L, fourier1D L m₁ u * star (fourier1D L m₂ u) = fourier1D L d_idx u := fun u => by
    have hm2_le : m₂.val ≤ L := le_of_lt m₂.isLt
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    unfold fourier1D
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
    have hmod : (d_idx.val : ℤ) ≡ (m₁.val : ℤ) - (m₂.val : ℤ) [ZMOD (L : ℤ)] := by
      rw [Int.ModEq]; dsimp only [d_idx]
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_sub hm2_le]
      have : ((m₁.val : ℤ) + ((L : ℤ) - (m₂.val : ℤ))) = (m₁.val : ℤ) - (m₂.val : ℤ) + (L : ℤ) := by ring
      rw [this, Int.add_emod_right, Int.emod_emod]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hval : (d_idx.val : ℝ) = (m₁.val : ℝ) - (m₂.val : ℝ) + (k : ℝ) * (L : ℝ) := by
      have h1 : (d_idx.val : ℤ) = (m₁.val : ℤ) - (m₂.val : ℤ) + (L : ℤ) * k := by linarith
      have h2 : ((d_idx.val : ℤ) : ℝ) = (((m₁.val : ℤ) - (m₂.val : ℤ) + (L : ℤ) * k : ℤ) : ℝ) :=
        congr_arg Int.cast h1
      push_cast at h2; linarith
    have hexp : (((2 * Real.pi * ((d_idx.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * ((m₁.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I +
         -(((2 * Real.pi * ((m₂.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I)) +
        ((k * (u.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hval]; push_cast; field_simp [hLne]; ring
    symm; rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hprod]
  rw [fourier1D_sum_zmod]
  have hiff : d_idx.val = 0 ↔ m₁ = m₂ := by
    dsimp only [d_idx]
    constructor
    · intro h0
      have hdvd : L ∣ (m₁.val + (L - m₂.val)) := Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨q, hq⟩
      have hm1 := m₁.isLt; have hm2 := m₂.isLt
      have hq1 : q = 1 := by
        by_contra hne
        have : q = 0 ∨ 2 ≤ q := by omega
        rcases this with rfl | h2
        · omega
        · have : L * 2 ≤ L * q := Nat.mul_le_mul_left L h2
          omega
      rw [hq1, mul_one] at hq
      exact Fin.ext (by omega)
    · rintro rfl
      have hm1 := m₁.isLt
      have : m₁.val + (L - m₁.val) = L := by omega
      rw [this, Nat.mod_self]
  exact if_congr hiff rfl rfl

lemma fourier1D_sum_fin (L : ℕ) [NeZero L] (u : ZMod L) :
    (∑ m : Fin L, fourier1D L m u) = if u = 0 then (L : ℂ) else 0 := by
  have hswap : (∑ m : Fin L, fourier1D L m u) =
      ∑ v : ZMod L, fourier1D L ⟨u.val, ZMod.val_lt u⟩ v := by
    refine Finset.sum_bij (fun (m : Fin L) _ => (m.val : ZMod L))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro m₁ _ m₂ _ heq
      have h1 := congr_arg ZMod.val heq
      rw [ZMod.val_natCast_of_lt m₁.isLt, ZMod.val_natCast_of_lt m₂.isLt] at h1
      exact Fin.ext h1
    · intro v _
      exact ⟨⟨v.val, ZMod.val_lt v⟩, Finset.mem_univ _, ZMod.natCast_zmod_val v⟩
    · intro m _
      unfold fourier1D
      rw [ZMod.val_natCast_of_lt m.isLt]
      congr 2; push_cast; ring
  rw [hswap, fourier1D_sum_zmod]
  have hiff : (⟨u.val, ZMod.val_lt u⟩ : Fin L).val = 0 ↔ u = 0 := by
    simp only [ZMod.val_eq_zero]
  exact if_congr hiff rfl rfl

def eig1D (L : ℕ) (m : Fin L) : ℝ :=
  2 * (1 - Real.cos (2 * Real.pi * (m.val : ℝ) / (L : ℝ)))

lemma eig1D_nonneg (L : ℕ) (m : Fin L) : 0 ≤ eig1D L m := by
  unfold eig1D; linarith [Real.cos_le_one (2 * Real.pi * (m.val : ℝ) / (L : ℝ))]

lemma eig1D_le_four (L : ℕ) (m : Fin L) : eig1D L m ≤ 4 := by
  unfold eig1D; linarith [Real.neg_one_le_cos (2 * Real.pi * (m.val : ℝ) / (L : ℝ))]

def heat1Dc (L : ℕ) [NeZero L] (t : ℝ) (u : ZMod L) : ℂ :=
  ((L : ℂ)⁻¹) * ∑ m : Fin L, (Real.exp (-t * eig1D L m) : ℂ) * fourier1D L m u

lemma heat1Dc_real (L : ℕ) [NeZero L] (t : ℝ) (u : ZMod L) :
    star (heat1Dc L t u) = heat1Dc L t u := by
  have hL : 0 < L := NeZero.pos L
  let negF : Fin L ≃ Fin L :=
    { toFun := fun m => ⟨(L - m.val) % L, Nat.mod_lt _ hL⟩
      invFun := fun m => ⟨(L - m.val) % L, Nat.mod_lt _ hL⟩
      left_inv := fun m => Fin.ext (by
        by_cases h0 : m.val = 0
        · simp [h0]
        · have hm := m.isLt
          have h1 : (L - m.val) % L = L - m.val := Nat.mod_eq_of_lt (by omega)
          dsimp only
          rw [h1, Nat.sub_sub_self hm.le, Nat.mod_eq_of_lt hm])
      right_inv := fun m => Fin.ext (by
        by_cases h0 : m.val = 0
        · simp [h0]
        · have hm := m.isLt
          have h1 : (L - m.val) % L = L - m.val := Nat.mod_eq_of_lt (by omega)
          dsimp only
          rw [h1, Nat.sub_sub_self hm.le, Nat.mod_eq_of_lt hm]) }
  unfold heat1Dc
  rw [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  rw [← Equiv.sum_comp negF]
  refine Finset.sum_congr rfl fun m _ => ?_
  have heig : eig1D L (negF m) = eig1D L m := by
    unfold eig1D; simp only [negF, Equiv.coe_fn_mk]
    by_cases h0 : m.val = 0
    · simp [h0]
    · have hm := m.isLt
      have h1 : (L - m.val) % L = L - m.val := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.cast_sub hm.le]
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have h2 : 2 * Real.pi * ((L : ℝ) - (m.val : ℝ)) / (L : ℝ) =
          -(2 * Real.pi * (m.val : ℝ) / (L : ℝ)) + 2 * Real.pi := by field_simp [hLne]; ring
      rw [h2, Real.cos_add_two_pi, Real.cos_neg]
  have hfour : (starRingEnd ℂ) (fourier1D L (negF m) u) = fourier1D L m u := by
    unfold fourier1D; simp only [negF, Equiv.coe_fn_mk]
    by_cases h0 : m.val = 0
    · simp [h0]
    · have hm := m.isLt
      have h1 : (L - m.val) % L = L - m.val := Nat.mod_eq_of_lt (by omega)
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, h1,
        Nat.cast_sub hm.le]
      have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hexp : -(((2 * Real.pi * (((L : ℝ) - (m.val : ℝ)) * (u.val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((2 * Real.pi * ((m.val : ℝ) * (u.val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I) +
          ((-(u.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hLne]; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [map_mul, Complex.conj_ofReal, heig, hfour]

def heat1D (L : ℕ) [NeZero L] (t : ℝ) (u : ZMod L) : ℝ := (heat1Dc L t u).re

lemma heat1D_ofReal (L : ℕ) [NeZero L] (t : ℝ) (u : ZMod L) :
    (heat1D L t u : ℂ) = heat1Dc L t u := by
  have h := heat1Dc_real L t u
  rw [Complex.star_def, Complex.conj_eq_iff_re] at h
  exact h

def heatTor (d L : ℕ) [NeZero L] (t : ℝ) : Matrix (Tor d L) (Tor d L) ℝ :=
  fun x y => ∏ i : Fin d, heat1D L t (x i - y i)

lemma heatTor_symm (d L : ℕ) [NeZero L] (t : ℝ) :
    (heatTor d L t).transpose = heatTor d L t := by
  ext x y
  simp only [Matrix.transpose_apply, heatTor]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : heat1Dc L t (y i - x i) = heat1Dc L t (x i - y i) := by
    rw [show y i - x i = -(x i - y i) by ring]
    have h1 : heat1Dc L t (-(x i - y i)) = star (heat1Dc L t (x i - y i)) := by
      unfold heat1Dc
      rw [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum]
      exact congrArg (((L : ℂ)⁻¹) * ·) (Finset.sum_congr rfl fun m _ => by
        rw [map_mul, Complex.conj_ofReal, fourier1D_neg, Complex.star_def])
    rw [h1, heat1Dc_real]
  unfold heat1D; rw [h]

lemma heat1D_zero (L : ℕ) [NeZero L] (u : ZMod L) :
    heat1D L 0 u = if u = 0 then 1 else 0 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hc : heat1Dc L 0 u = if u = 0 then (1 : ℂ) else 0 := by
    unfold heat1Dc
    simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, fourier1D_sum_fin]
    split_ifs <;> simp [hL]
  unfold heat1D; rw [hc]; split_ifs <;> simp

lemma heat1D_add (L : ℕ) [NeZero L] (s t : ℝ) (u : ZMod L) :
    (∑ v : ZMod L, heat1D L s (u - v) * heat1D L t v) = heat1D L (s + t) u := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hc : (∑ v : ZMod L, heat1Dc L s (u - v) * heat1Dc L t v) = heat1Dc L (s + t) u := by
    unfold heat1Dc
    have hterm : ∀ v : ZMod L,
        ((L : ℂ)⁻¹ * ∑ m₁ : Fin L, (Real.exp (-s * eig1D L m₁) : ℂ) * fourier1D L m₁ (u - v)) *
        ((L : ℂ)⁻¹ * ∑ m₂ : Fin L, (Real.exp (-t * eig1D L m₂) : ℂ) * fourier1D L m₂ v) =
        (L : ℂ)⁻¹ * (L : ℂ)⁻¹ * ∑ m₁ : Fin L, ∑ m₂ : Fin L,
          ((Real.exp (-s * eig1D L m₁) : ℂ) * (Real.exp (-t * eig1D L m₂) : ℂ) * fourier1D L m₁ u) *
          (fourier1D L m₂ v * star (fourier1D L m₁ v)) := fun v => by
      rw [mul_mul_mul_comm, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [sub_eq_add_neg, fourier1D_add, fourier1D_neg]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsw : (∑ m₁ : Fin L, ∑ v : ZMod L, ∑ m₂ : Fin L,
          ((Real.exp (-s * eig1D L m₁) : ℂ) * (Real.exp (-t * eig1D L m₂) : ℂ) * fourier1D L m₁ u) *
            (fourier1D L m₂ v * star (fourier1D L m₁ v))) =
        ∑ m₁ : Fin L, ∑ m₂ : Fin L,
          ((Real.exp (-s * eig1D L m₁) : ℂ) * (Real.exp (-t * eig1D L m₂) : ℂ) * fourier1D L m₁ u) *
            (∑ v : ZMod L, fourier1D L m₂ v * star (fourier1D L m₁ v)) := by
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hsw]
    simp_rw [fourier1D_ortho_fin]
    have hcollapse : (∑ m₁ : Fin L, ∑ m₂ : Fin L,
          ((Real.exp (-s * eig1D L m₁) : ℂ) * (Real.exp (-t * eig1D L m₂) : ℂ) * fourier1D L m₁ u) *
            (if m₂ = m₁ then (L : ℂ) else 0)) =
        (L : ℂ) * ∑ m₁ : Fin L, (Real.exp (-(s + t) * eig1D L m₁) : ℂ) * fourier1D L m₁ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_eq_single m₁]
      · simp only [↓reduceIte, ← Complex.ofReal_mul, ← Real.exp_add]
        have he : -s * eig1D L m₁ + -t * eig1D L m₁ = -(s + t) * eig1D L m₁ := by ring
        rw [he]; ring
      · intro m₂ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ m₁) h
    rw [hcollapse]
    field_simp [hL]
  have hcast : ((∑ v : ZMod L, heat1D L s (u - v) * heat1D L t v : ℝ) : ℂ) = (heat1D L (s + t) u : ℂ) := by
    push_cast; simp_rw [heat1D_ofReal]; exact hc
  exact Complex.ofReal_injective hcast

lemma heatTor_zero (d L : ℕ) [NeZero L] : heatTor d L 0 = 1 := by
  ext x y
  simp only [heatTor, heat1D_zero, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin d, x i - y i ≠ 0 := by
      by_contra hall; push Not at hall
      exact h (funext fun i => sub_eq_zero.mp (hall i))
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma heatTor_add (d L : ℕ) [NeZero L] (s t : ℝ) :
    heatTor d L s * heatTor d L t = heatTor d L (s + t) := by
  ext x y
  simp only [Matrix.mul_apply, heatTor]
  have hfactor : (∑ z : Tor d L, (∏ i : Fin d, heat1D L s (x i - z i)) *
        (∏ i : Fin d, heat1D L t (z i - y i))) =
      ∏ i : Fin d, ∑ u : ZMod L, heat1D L s (x i - u) * heat1D L t (u - y i) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : Fin d) (u : ZMod L) =>
      heat1D L s (x i - u) * heat1D L t (u - y i))).symm
  rw [hfactor]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hshift : (∑ u : ZMod L, heat1D L s (x i - u) * heat1D L t (u - y i)) =
      ∑ v : ZMod L, heat1D L s ((x i - y i) - v) * heat1D L t v := by
    refine Fintype.sum_equiv (Equiv.subRight (y i)) _ _ fun u => ?_
    simp [sub_sub_sub_cancel_right]
  rw [hshift, heat1D_add]

lemma heatTor_pow (d L : ℕ) [NeZero L] (h : ℝ) (N : ℕ) :
    (heatTor d L h) ^ N = heatTor d L ((N : ℝ) * h) := by
  induction N with
  | zero => simp [heatTor_zero]
  | succ N ih =>
    rw [pow_succ, ih, heatTor_add]
    congr 1; push_cast; ring

lemma heatTor_ip_le (d L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) (v : Tor d L → ℝ) :
    ipT d L ((heatTor d L t).mulVec v) ((heatTor d L t).mulVec v) ≤ ipT d L v v := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  let Φ : (Fin d → Fin L) → Tor d L → ℂ := fun ξ x => ∏ i : Fin d, fourier1D L (ξ i) (x i)
  have hΦ_ortho : ∀ ξ₁ ξ₂ : Fin d → Fin L,
      (∑ x : Tor d L, Φ ξ₁ x * star (Φ ξ₂ x)) = if ξ₁ = ξ₂ then ((L : ℂ) ^ d) else 0 := fun ξ₁ ξ₂ => by
    have hfac : (∑ x : Tor d L, Φ ξ₁ x * star (Φ ξ₂ x)) =
        ∏ i : Fin d, ∑ u : ZMod L, fourier1D L (ξ₁ i) u * star (fourier1D L (ξ₂ i) u) := by
      dsimp only [Φ]
      simp_rw [star_prod, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun (i : Fin d) (u : ZMod L) =>
        fourier1D L (ξ₁ i) u * star (fourier1D L (ξ₂ i) u))).symm
    rw [hfac]
    simp_rw [fourier1D_ortho_fin]
    by_cases h : ξ₁ = ξ₂
    · subst h; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin d, ξ₁ i ≠ ξ₂ i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hheat_exp : ∀ x y : Tor d L,
      (heatTor d L t x y : ℂ) =
        ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L,
          (Real.exp (-t * ∑ i : Fin d, eig1D L (ξ i)) : ℂ) * (Φ ξ x * star (Φ ξ y)) := fun x y => by
    unfold heatTor
    rw [Complex.ofReal_prod]
    simp_rw [heat1D_ofReal]
    unfold heat1Dc
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      Fintype.prod_sum]
    congr 1; refine Finset.sum_congr rfl fun ξ _ => ?_
    dsimp only [Φ]
    rw [star_prod, ← Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
      ← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, fourier1D_add, fourier1D_neg]
  let F : (Fin d → Fin L) → ℂ := fun ξ => ∑ y : Tor d L, (v y : ℂ) * star (Φ ξ y)
  have hmv_exp : ∀ x : Tor d L, ((heatTor d L t).mulVec v x : ℂ) =
      ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L,
        (Real.exp (-t * ∑ i : Fin d, eig1D L (ξ i)) : ℂ) * F ξ * Φ ξ x := fun x => by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [hheat_exp, mul_assoc, ← Finset.mul_sum]
    congr 1
    have h1 : (∑ y : Tor d L, (∑ ξ : Fin d → Fin L,
          (Real.exp (-t * ∑ i : Fin d, eig1D L (ξ i)) : ℂ) * (Φ ξ x * star (Φ ξ y))) * (v y : ℂ)) =
        ∑ ξ : Fin d → Fin L, (Real.exp (-t * ∑ i : Fin d, eig1D L (ξ i)) : ℂ) * (F ξ * Φ ξ x) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      dsimp only [F]; symm; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    exact h1
  have hparseval : ∀ (w : Tor d L → ℝ) (c : (Fin d → Fin L) → ℂ),
      (∀ x : Tor d L, (w x : ℂ) = ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, c ξ * Φ ξ x) →
      (ipT d L w w : ℂ) = ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, c ξ * star (c ξ) := by
    intro w c hw
    unfold ipT
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    have hstar : ∀ x : Tor d L, (w x : ℂ) = star (w x : ℂ) := fun x => by simp
    have h1 : (∑ x : Tor d L, (w x : ℂ) * (w x : ℂ)) =
        ∑ x : Tor d L, (((L : ℂ) ^ d)⁻¹ * ∑ ξ₁, c ξ₁ * Φ ξ₁ x) *
          star (((L : ℂ) ^ d)⁻¹ * ∑ ξ₂, c ξ₂ * Φ ξ₂ x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_lhs => rhs; rw [hstar x]
      rw [hw x]
    rw [h1]
    have hterm : ∀ x : Tor d L,
        (((L : ℂ) ^ d)⁻¹ * ∑ ξ₁, c ξ₁ * Φ ξ₁ x) * star (((L : ℂ) ^ d)⁻¹ * ∑ ξ₂, c ξ₂ * Φ ξ₂ x) =
        ((L : ℂ) ^ d)⁻¹ * ((L : ℂ) ^ d)⁻¹ * ∑ ξ₁, ∑ ξ₂, (c ξ₁ * star (c ξ₂)) * (Φ ξ₁ x * star (Φ ξ₂ x)) := fun x => by
      simp only [Complex.star_def, map_mul, map_inv₀, map_pow, map_natCast, map_sum]
      rw [mul_mul_mul_comm]
      congr 1
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ₂ _ => by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsw : (∑ ξ₁, ∑ x : Tor d L, ∑ ξ₂, (c ξ₁ * star (c ξ₂)) * (Φ ξ₁ x * star (Φ ξ₂ x))) =
        ∑ ξ₁, ∑ ξ₂, (c ξ₁ * star (c ξ₂)) * (∑ x : Tor d L, Φ ξ₁ x * star (Φ ξ₂ x)) := by
      refine Finset.sum_congr rfl fun ξ₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hsw]
    simp_rw [hΦ_ortho]
    have hcol : (∑ ξ₁, ∑ ξ₂, (c ξ₁ * star (c ξ₂)) * (if ξ₁ = ξ₂ then (L : ℂ) ^ d else 0)) =
        (L : ℂ) ^ d * ∑ ξ₁, c ξ₁ * star (c ξ₁) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ₁ _ => ?_
      rw [Finset.sum_eq_single ξ₁]
      · simp [mul_comm]
      · intro ξ₂ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ ξ₁) h
    rw [hcol]
    have hLd_ne : (L : ℂ) ^ d ≠ 0 := pow_ne_zero d hL_ne
    field_simp [hLd_ne]
  have hv_exp : ∀ x : Tor d L, (v x : ℂ) = ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, F ξ * Φ ξ x := fun x => by
    have h0 := hmv_exp x
    have hheat0 := heatTor_zero d L
    have hmv0 : (heatTor d L 0).mulVec v x = v x := by rw [hheat0, Matrix.one_mulVec]
    have h1 : ∀ ξ : Fin d → Fin L,
        (Real.exp (-0 * ∑ i : Fin d, eig1D L (ξ i)) : ℂ) * F ξ * Φ ξ x = F ξ * Φ ξ x := fun ξ => by
      simp
    have := hheat_exp
    have hzero : ((heatTor d L 0).mulVec v x : ℂ) = ((L : ℂ) ^ d)⁻¹ * ∑ ξ, F ξ * Φ ξ x := by
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      have h0e : ∀ y : Tor d L, (heatTor d L 0 x y : ℂ) =
          ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, Φ ξ x * star (Φ ξ y) := fun y => by
        unfold heatTor; rw [Complex.ofReal_prod]; simp_rw [heat1D_ofReal]; unfold heat1Dc
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
          Fintype.prod_sum]
        congr 1; refine Finset.sum_congr rfl fun ξ _ => ?_
        dsimp only [Φ]; rw [star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by simp [sub_eq_add_neg, fourier1D_add, fourier1D_neg]
      simp_rw [h0e, mul_assoc, ← Finset.mul_sum]
      congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      dsimp only [F]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
    rwa [hmv0] at hzero
  have hP1 := congr_arg Complex.re (hparseval _ _ hmv_exp)
  have hP2 := congr_arg Complex.re (hparseval _ _ hv_exp)
  simp only [Complex.ofReal_re] at hP1 hP2
  have hre_norm : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hre_mul : ∀ (s : ℂ), (((L : ℂ) ^ d)⁻¹ * s).re = ((L : ℝ) ^ d)⁻¹ * s.re := fun s => by
    have : ((L : ℂ) ^ d)⁻¹ = (((L : ℝ) ^ d)⁻¹ : ℝ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [hre_mul, Complex.re_sum] at hP1 hP2
  rw [hP1, hP2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
  rw [hre_norm, hre_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  have hexp_le1 : Real.exp (-t * ∑ i : Fin d, eig1D L (ξ i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun i _ => eig1D_nonneg L (ξ i)))
  have hsq_le1 : Real.exp (-t * ∑ i : Fin d, eig1D L (ξ i)) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-t * ∑ i : Fin d, eig1D L (ξ i))]
  exact mul_le_of_le_one_left (sq_nonneg _) hsq_le1

lemma heatTor_sub_linear_frob_le (d L : ℕ) [NeZero L] {h : ℝ} (hh : 0 ≤ h) :
    frobNorm d L (heatTor d L h - ((1 : Matrix (Tor d L) (Tor d L) ℝ) + h • torusLaplacian d L)) ≤
      8 * (d : ℝ) ^ 2 * (nV d L : ℝ) * h ^ 2 := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  let Φ : (Fin d → Fin L) → Tor d L → ℂ := fun ξ x => ∏ i : Fin d, fourier1D L (ξ i) (x i)
  have hΦ_norm : ∀ ξ x, ‖Φ ξ x‖ = 1 := fun ξ x => by
    dsimp only [Φ]; rw [norm_prod]; exact Finset.prod_eq_one fun i _ => fourier1D_norm L (ξ i) (x i)
  have hheat_c : ∀ x y : Tor d L,
      (heatTor d L h x y : ℂ) =
        ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L,
          (Real.exp (-h * ∑ i : Fin d, eig1D L (ξ i)) : ℂ) * Φ ξ (x - y) := fun x y => by
    unfold heatTor; rw [Complex.ofReal_prod]; simp_rw [heat1D_ofReal]; unfold heat1Dc
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      Fintype.prod_sum]
    congr 1; refine Finset.sum_congr rfl fun ξ _ => ?_
    dsimp only [Φ]
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]; rfl
  have hone_c : ∀ x y : Tor d L,
      ((1 : Matrix (Tor d L) (Tor d L) ℝ) x y : ℂ) =
        ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, Φ ξ (x - y) := fun x y => by
    have h0 := hheat_c x y
    rw [← heatTor_zero d L]
    have h0' : (heatTor d L 0 x y : ℂ) =
        ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, Φ ξ (x - y) := by
      unfold heatTor; rw [Complex.ofReal_prod]; simp_rw [heat1D_ofReal]; unfold heat1Dc
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
        Fintype.prod_sum]
      congr 1; refine Finset.sum_congr rfl fun ξ _ => by simp [Φ]
    exact h0'
  have hlap_c : ∀ x y : Tor d L,
      (torusLaplacian d L x y : ℂ) =
        ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L,
          (-(∑ i : Fin d, eig1D L (ξ i)) : ℂ) * Φ ξ (x - y) := fun x y => by
    -- Compute `torusLaplacian x y` directly via `∑_i (1_{x = y + e_i} + 1_{x = y - e_i} - 2 * 1_{x = y})`:
    have hlap_sum : torusLaplacian d L x y =
        ∑ i : Fin d,
          ((if x = y + fun j => if j = i then (1 : ZMod L) else 0 then (1 : ℝ) else 0) +
           (if x = y - fun j => if j = i then (1 : ZMod L) else 0 then (1 : ℝ) else 0) -
           2 * (if x = y then (1 : ℝ) else 0)) := by
      unfold torusLaplacian
      rw [Matrix.sum_apply, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      let eᵢ : Tor d L := fun j => if j = i then (1 : ZMod L) else 0
      have htip : ∀ u : Tor d L, torTip (u, i) = u + eᵢ := fun u => by
        funext j; by_cases hji : j = i <;> simp [torTip, eᵢ, hji]
      have hterm : ∀ u : Tor d L, (swapMat d L (u, i) - (1 : Matrix (Tor d L) (Tor d L) ℝ)) x y =
          (if u = y then (if x = y + eᵢ then (1 : ℝ) else 0) - (if x = y then 1 else 0) else 0) +
          (if u = y - eᵢ then (if x = y - eᵢ then (1 : ℝ) else 0) - (if x = y then 1 else 0) else 0) := by
        intro u
        by_cases he0 : eᵢ = 0
        · have h10 : (1 : ZMod L) = 0 := by simpa [eᵢ] using congr_fun he0 i
          have hsub : ∀ a b : Tor d L, a = b := fun a b => funext fun j =>
            sub_eq_zero.mp (by rw [← mul_one (a j - b j), h10, mul_zero])
          have hxy : x = y := hsub x y
          have hu : u = y := hsub u y
          have htip_y : torTip (y, i) = y := by rw [htip, he0, add_zero]
          simp [swapMat, hxy, hu, he0, htip_y]
        · have hne : u ≠ u + eᵢ := fun h => he0 (by simpa using congr_arg (fun w => w - u) h.symm)
          have hne_y : y ≠ y - eᵢ := fun h => he0 (by simpa using congr_arg (fun w => y - w) h.symm)
          by_cases huy : u = y
          · rw [huy]
            simp only [Matrix.sub_apply, swapMat, Matrix.one_apply, htip, ↓reduceIte, hne_y, add_zero]
            rw [Equiv.swap_apply_left]
            by_cases hxy : x = y + eᵢ <;> by_cases hxy' : x = y <;> simp [hxy, hxy', eq_comm]
          · by_cases huy' : u = y - eᵢ
            · rw [huy']
              have hadd : y - eᵢ + eᵢ = y := sub_add_cancel y eᵢ
              have hne_y' : y - eᵢ ≠ y := hne_y.symm
              simp only [Matrix.sub_apply, swapMat, Matrix.one_apply, htip, hadd, hne_y', ↓reduceIte, zero_add]
              rw [Equiv.swap_apply_right]
              by_cases hxy : x = y - eᵢ <;> by_cases hxy' : x = y <;> simp [hxy, hxy', eq_comm]
            · have hy1 : y ≠ u := Ne.symm huy
              have hy2 : y ≠ u + eᵢ := fun h => huy' (by rw [h, add_sub_cancel_right])
              simp only [Matrix.sub_apply, swapMat, Matrix.one_apply, htip, huy, huy', ↓reduceIte, add_zero]
              rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
              by_cases hxy : x = y <;> simp [hxy, eq_comm]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ y, Finset.sum_ite_eq' Finset.univ (y - eᵢ)]
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    rw [hlap_sum, Complex.ofReal_sum]
    have hstep_i : ∀ i : Fin d,
        (((if x = y + fun j => if j = i then (1 : ZMod L) else 0 then (1 : ℝ) else 0) +
          (if x = y - fun j => if j = i then (1 : ZMod L) else 0 then (1 : ℝ) else 0) -
          2 * (if x = y then (1 : ℝ) else 0) : ℝ) : ℂ) =
        ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, (-eig1D L (ξ i) : ℂ) * Φ ξ (x - y) := fun i => by
      let eᵢ : Tor d L := fun j => if j = i then (1 : ZMod L) else 0
      have h1 : Complex.ofReal (if x = y + eᵢ then (1 : ℝ) else 0) =
          ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, Φ ξ (x - (y + eᵢ)) := by
        simpa only [Matrix.one_apply] using hone_c x (y + eᵢ)
      have h2 : Complex.ofReal (if x = y - eᵢ then (1 : ℝ) else 0) =
          ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, Φ ξ (x - (y - eᵢ)) := by
        simpa only [Matrix.one_apply] using hone_c x (y - eᵢ)
      have h3 : Complex.ofReal (if x = y then (1 : ℝ) else 0) =
          ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L, Φ ξ (x - y) := by
        simpa only [Matrix.one_apply] using hone_c x y
      rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      change Complex.ofReal (if x = y + eᵢ then (1 : ℝ) else 0) +
          Complex.ofReal (if x = y - eᵢ then (1 : ℝ) else 0) -
          2 * Complex.ofReal (if x = y then (1 : ℝ) else 0) = _
      rw [h1, h2, h3, ← mul_add, ← mul_assoc, mul_comm (2 : ℂ) (((L : ℂ) ^ d)⁻¹), mul_assoc,
        ← mul_sub, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun ξ _ => ?_
      have hshift_p : Φ ξ (x - (y + eᵢ)) = fourier1D L (ξ i) (-1) * Φ ξ (x - y) := by
        dsimp only [Φ]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hcongr : (∏ j ∈ Finset.univ.erase i, fourier1D L (ξ j) ((x - (y + eᵢ)) j)) =
            ∏ j ∈ Finset.univ.erase i, fourier1D L (ξ j) ((x - y) j) :=
          Finset.prod_congr rfl fun j hj => by simp [eᵢ, (Finset.mem_erase.mp hj).1]
        rw [hcongr, ← mul_assoc]; congr 1
        simp only [Pi.sub_apply, Pi.add_apply, eᵢ, ↓reduceIte]
        rw [show x i - (y i + 1) = (x i - y i) + (-1) by ring, fourier1D_add, mul_comm]
      have hshift_m : Φ ξ (x - (y - eᵢ)) = fourier1D L (ξ i) 1 * Φ ξ (x - y) := by
        dsimp only [Φ]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hcongr : (∏ j ∈ Finset.univ.erase i, fourier1D L (ξ j) ((x - (y - eᵢ)) j)) =
            ∏ j ∈ Finset.univ.erase i, fourier1D L (ξ j) ((x - y) j) :=
          Finset.prod_congr rfl fun j hj => by simp [eᵢ, (Finset.mem_erase.mp hj).1]
        rw [hcongr, ← mul_assoc]; congr 1
        simp only [Pi.sub_apply, eᵢ, ↓reduceIte]
        rw [show x i - (y i - 1) = (x i - y i) + 1 by ring, fourier1D_add, mul_comm]
      rw [hshift_p, hshift_m]
      have hcos : fourier1D L (ξ i) (-1) + fourier1D L (ξ i) 1 - 2 = (-eig1D L (ξ i) : ℂ) := by
        by_cases hL1 : L = 1
        · subst hL1
          have h0 : (ξ i).val = 0 := by omega
          have h1z : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
          rw [h1z, neg_zero, fourier1D_zero_right, eig1D, h0]; simp; norm_num
        · have h1v : (1 : ZMod L).val = 1 := by
            rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := NeZero.pos L; omega)]
          rw [fourier1D_neg]
          unfold fourier1D eig1D
          rw [h1v, Nat.cast_one, mul_one, Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
          set θ : ℝ := 2 * Real.pi * ((ξ i).val : ℝ) / (L : ℝ)
          rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, Complex.exp_mul_I]
          simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
          push_cast; ring
      calc fourier1D L (ξ i) (-1) * Φ ξ (x - y) + fourier1D L (ξ i) 1 * Φ ξ (x - y) - 2 * Φ ξ (x - y)
          = (fourier1D L (ξ i) (-1) + fourier1D L (ξ i) 1 - 2) * Φ ξ (x - y) := by ring
        _ = (-eig1D L (ξ i) : ℂ) * Φ ξ (x - y) := by rw [hcos]
    simp_rw [hstep_i, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  refine (frobNorm_le_of_entry_le d L _ (by positivity : 0 ≤ 8 * (d : ℝ) ^ 2 * h ^ 2) fun x y => ?_).trans_eq (by ring)
  have hentry : ((heatTor d L h - ((1 : Matrix (Tor d L) (Tor d L) ℝ) + h • torusLaplacian d L)) x y : ℂ) =
      ((L : ℂ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L,
        ((Real.exp (-h * ∑ i : Fin d, eig1D L (ξ i)) - (1 - h * ∑ i : Fin d, eig1D L (ξ i))) : ℂ) *
          Φ ξ (x - y) := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    rw [hheat_c, hone_c, hlap_c]
    rw [← mul_assoc, mul_comm (h : ℂ) (((L : ℂ) ^ d)⁻¹), mul_assoc, ← mul_add, ← mul_sub,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun ξ _ => by push_cast; ring
  have hnorm : |(heatTor d L h - (1 + h • torusLaplacian d L)) x y| =
      ‖((heatTor d L h - (1 + h • torusLaplacian d L)) x y : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hentry, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((L : ℝ) ^ d)⁻¹ * ‖∑ ξ : Fin d → Fin L,
        ((Real.exp (-h * ∑ i : Fin d, eig1D L (ξ i)) - (1 - h * ∑ i : Fin d, eig1D L (ξ i))) : ℂ) *
          Φ ξ (x - y)‖
      ≤ ((L : ℝ) ^ d)⁻¹ * ∑ ξ : Fin d → Fin L,
          ‖((Real.exp (-h * ∑ i : Fin d, eig1D L (ξ i)) - (1 - h * ∑ i : Fin d, eig1D L (ξ i))) : ℂ) *
            Φ ξ (x - y)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((L : ℝ) ^ d)⁻¹ * ∑ _ξ : Fin d → Fin L, (8 * (d : ℝ) ^ 2 * h ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
        rw [norm_mul, hΦ_norm, mul_one]
        rw [show (↑(Real.exp (-h * ∑ i : Fin d, eig1D L (ξ i))) : ℂ) -
              (1 - ↑h * ↑(∑ i : Fin d, eig1D L (ξ i))) =
            ((Real.exp (-h * ∑ i : Fin d, eig1D L (ξ i)) - (1 - h * ∑ i : Fin d, eig1D L (ξ i)) : ℝ) : ℂ) by
              push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs]
        set lam : ℝ := ∑ i : Fin d, eig1D L (ξ i)
        have hlam0 : 0 ≤ lam := Finset.sum_nonneg fun i _ => eig1D_nonneg L (ξ i)
        have hlam4 : lam ≤ 4 * (d : ℝ) := by
          calc lam ≤ ∑ _i : Fin d, (4 : ℝ) := Finset.sum_le_sum fun i _ => eig1D_le_four L (ξ i)
            _ = 4 * (d : ℝ) := by simp [mul_comm]
        have hu := exp_neg_sub_one_add_le (mul_nonneg hh hlam0)
        rw [show -(h * lam) = -h * lam by ring] at hu
        rw [abs_of_nonneg hu.1]
        have hsq : (h * lam) ^ 2 ≤ (h * (4 * (d : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hh hlam0) (mul_le_mul_of_nonneg_left hlam4 hh) 2
        linarith
    _ = 8 * (d : ℝ) ^ 2 * h ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
        field_simp [hL_pos.ne']

/-! ## Section 4: Riemann-Sum Convergence `heat1D L t 0 → TothHeatLine.q t 0` & Uniform Bounds -/

lemma heat1D_diag_eq (L : ℕ) [NeZero L] (t : ℝ) :
    heat1D L t 0 = (L : ℝ)⁻¹ * ∑ m : Fin L, Real.exp (-t * eig1D L m) := by
  unfold heat1D heat1Dc
  simp only [fourier1D_zero_right, mul_one, ← Complex.ofReal_sum]
  have : ((L : ℂ)⁻¹ * ((∑ m : Fin L, Real.exp (-t * eig1D L m) : ℝ) : ℂ)) =
      (((L : ℝ)⁻¹ * ∑ m : Fin L, Real.exp (-t * eig1D L m) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.ofReal_re]

lemma abs_heat1D_le_diag (L : ℕ) [NeZero L] (t : ℝ) (u : ZMod L) :
    |heat1D L t u| ≤ heat1D L t 0 := by
  have h1 : |heat1D L t u| = ‖heat1Dc L t u‖ := by
    rw [← heat1D_ofReal, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, heat1D_diag_eq]
  unfold heat1Dc
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ m : Fin L, (Real.exp (-t * eig1D L m) : ℂ) * fourier1D L m u‖
      ≤ ∑ m : Fin L, ‖(Real.exp (-t * eig1D L m) : ℂ) * fourier1D L m u‖ := norm_sum_le _ _
    _ = ∑ m : Fin L, Real.exp (-t * eig1D L m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [norm_mul, fourier1D_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]

lemma abs_heatTor_le_diag (d L : ℕ) [NeZero L] (t : ℝ) (x y : Tor d L) :
    |heatTor d L t x y| ≤ heatTor d L t 0 0 := by
  unfold heatTor
  rw [Finset.abs_prod]
  have hgen : ∀ s : Finset (Fin d),
      (∏ i ∈ s, |heat1D L t (x i - y i)|) ≤ ∏ _i ∈ s, heat1D L t 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (abs_heat1D_le_diag L t (x i - y i)) ih
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        ((abs_nonneg _).trans (abs_heat1D_le_diag L t (x i - y i)))
  simpa only [Pi.zero_apply, sub_zero] using hgen Finset.univ

lemma heat1D_diag_sub_q_le (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    |heat1D L t 0 - TothHeatLine.q t 0| ≤ 4 * Real.pi * t / (L : ℝ) := by
  have hL : 0 < L := NeZero.pos L
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let f : ℝ → ℝ := fun x => Real.exp (-2 * t * (1 - Real.cos x))
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hq_int : TothHeatLine.q t 0 = (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
    let t_nn : NNReal := ⟨t, ht⟩
    have ht_coe : (t_nn : ℝ) = t := rfl
    have hmf := congr_arg Complex.re (TothHeatLine.mass_fourier t_nn t_nn 0)
    have hsr : TothHeatLine.q t 0 = TothHeatLine.mass t_nn t_nn 0 := TothHeatLine.self_rates ht 0
    rw [← hsr] at hmf
    have hsym_re : ∀ x : ℝ, (TothHeatLine.symbol t_nn t_nn 0 x).re = f x := fun x => by
      unfold TothHeatLine.symbol TothHeatLine.wave f
      simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
      rw [ht_coe]
      have harg : (t : ℂ) * (Complex.exp ((x : ℂ) * Complex.I) - 1) +
          (t : ℂ) * (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - 1) =
          ((-2 * t * (1 - Real.cos x) : ℝ) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hint_re : (∫ x in Set.Ioc (-Real.pi) Real.pi, TothHeatLine.symbol t_nn t_nn 0 x).re =
        ∫ x in Set.Ioc (-Real.pi) Real.pi, f x := by
      have hcont_sym : Continuous (TothHeatLine.symbol t_nn t_nn 0) := by
        unfold TothHeatLine.symbol TothHeatLine.wave; fun_prop
      have hi : IntegrableOn (TothHeatLine.symbol t_nn t_nn 0) (Set.Ioc (-Real.pi) Real.pi) := by
        refine (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Set.Ioc (-Real.pi) Real.pi) ≠ ⊤)).mono'
          hcont_sym.aestronglyMeasurable ?_
        filter_upwards with x
        rw [TothHeatLine.symbol_norm]
        exact Real.exp_le_one_iff.mpr (by
          have : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
          rw [ht_coe]; nlinarith)
      change RCLike.re (∫ x in Set.Ioc (-Real.pi) Real.pi, TothHeatLine.symbol t_nn t_nn 0 x) = _
      rw [← integral_re hi]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ => hsym_re x
    have hmf_r : (∫ x in Set.Ioc (-Real.pi) Real.pi, f x) = 2 * Real.pi * TothHeatLine.q t 0 := by
      rw [← hint_re, hmf, Complex.ofReal_re]
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hmf_r
    have hper : Function.Periodic f (2 * Real.pi) := fun x => by
      dsimp only [f]; rw [Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    have heq_int : (∫ x in (-Real.pi)..Real.pi, f x) = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hshift
    rw [heq_int] at hmf_r
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [hmf_r]; field_simp [h2pi]
  -- Split `[0, 2π]` into `L` subintervals of width `2π / L`:
  let a : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (L : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haL : a L = 2 * Real.pi := by dsimp only [a]; field_simp [hL_pos.ne']
  have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi), f x) =
      ∑ k ∈ Finset.range L, ∫ x in a k..a (k + 1), f x := by
    rw [← ha0, ← haL]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      hf_cont.intervalIntegrable _ _).symm
  have hdiag_sum : heat1D L t 0 =
      (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range L, (2 * Real.pi / (L : ℝ)) * f (a k) := by
    rw [heat1D_diag_eq, ← Finset.mul_sum]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcongr : (∑ m : Fin L, Real.exp (-t * eig1D L m)) =
        ∑ k ∈ Finset.range L, f (a k) := by
      refine Finset.sum_bij (fun (m : Fin L) _ => m.val)
        (fun m _ => Finset.mem_range.mpr m.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun m _ => by unfold eig1D; dsimp only [f, a]; congr 1; ring)
    rw [hcongr]; field_simp [h2pi, hL_pos.ne']
  rw [hq_int, hsplit, hdiag_sum, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
    ← Finset.sum_sub_distrib]
  have hsub_each : ∀ k ∈ Finset.range L,
      |(2 * Real.pi / (L : ℝ)) * f (a k) - ∫ x in a k..a (k + 1), f x| ≤
        (2 * Real.pi / (L : ℝ)) * (4 * Real.pi * t / (L : ℝ)) := fun k _ => by
    have hle : a k ≤ a (k + 1) := by
      dsimp only [a]; apply div_le_div_of_nonneg_right _ hL_pos.le
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) (by positivity)
    have hwidth : a (k + 1) - a k = 2 * Real.pi / (L : ℝ) := by
      dsimp only [a]; push_cast; ring
    have hconst : (2 * Real.pi / (L : ℝ)) * f (a k) = ∫ _x in a k..a (k + 1), f (a k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hwidth]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hf_cont.intervalIntegrable _ _)]
    have hbd : ∀ x ∈ Set.Icc (a k) (a (k + 1)), |f (a k) - f x| ≤ 4 * Real.pi * t / (L : ℝ) := fun x hx => by
      dsimp only [f]
      have h1 : 0 ≤ 2 * t * (1 - Real.cos (a k)) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one _))
      have h2 : 0 ≤ 2 * t * (1 - Real.cos x) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one _))
      rw [show -2 * t * (1 - Real.cos (a k)) = -(2 * t * (1 - Real.cos (a k))) by ring,
        show -2 * t * (1 - Real.cos x) = -(2 * t * (1 - Real.cos x)) by ring]
      calc |Real.exp (-(2 * t * (1 - Real.cos (a k)))) - Real.exp (-(2 * t * (1 - Real.cos x)))|
          ≤ |2 * t * (1 - Real.cos (a k)) - 2 * t * (1 - Real.cos x)| :=
            abs_exp_neg_sub_exp_neg_le h1 h2
        _ = 2 * t * |Real.cos x - Real.cos (a k)| := by
            rw [show 2 * t * (1 - Real.cos (a k)) - 2 * t * (1 - Real.cos x) =
                2 * t * (Real.cos x - Real.cos (a k)) by ring, abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ 2 * t * |x - a k| := mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le x (a k)) (by linarith)
        _ ≤ 2 * t * (2 * Real.pi / (L : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [abs_of_nonneg (sub_nonneg.mpr hx.1), ← hwidth]; linarith [hx.2]
        _ = 4 * Real.pi * t / (L : ℝ) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * Real.pi * t / (L : ℝ))
      fun x hx => by
        rw [Real.norm_eq_abs]; rw [Set.uIoc_of_le hle] at hx
        exact hbd x ⟨hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hwidth] at hnorm
    linarith
  calc (2 * Real.pi)⁻¹ * |∑ k ∈ Finset.range L, ((2 * Real.pi / (L : ℝ)) * f (a k) - ∫ x in a k..a (k + 1), f x)|
      ≤ (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range L, |(2 * Real.pi / (L : ℝ)) * f (a k) - ∫ x in a k..a (k + 1), f x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∑ _k ∈ Finset.range L, (2 * Real.pi / (L : ℝ)) * (4 * Real.pi * t / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsub_each) (by positivity)
    _ = 4 * Real.pi * t / (L : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [h2pi, hL_pos.ne']

lemma heatTor_diag_sub_kernel_le (d L : ℕ) [NeZero L] {t : ℝ} (ht : 1 ≤ t) :
    |heatTor d L t 0 0 - TothGreen.kernel t (0 : Lat d)| ≤
      (d : ℝ) * (1 + 4 * Real.pi * t / (L : ℝ)) ^ d * (4 * Real.pi * t / (L : ℝ)) := by
  have ht0 : 0 ≤ t := by linarith
  have h1 := heat1D_diag_sub_q_le L ht0
  have hq_nn : 0 ≤ TothHeatLine.q t 0 := TothHeatLine.q_nonneg ht0 0
  have hq_le1 : TothHeatLine.q t 0 ≤ 1 :=
    (TothHeatLine.q_le ht 0).trans (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num))
  have hh_nn : 0 ≤ heat1D L t 0 := by
    rw [heat1D_diag_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have ha_ge : 1 ≤ 1 + 4 * Real.pi * t / (L : ℝ) := by linarith [show 0 ≤ 4 * Real.pi * t / (L : ℝ) by positivity]
  have hh_le : |heat1D L t 0| ≤ 1 + 4 * Real.pi * t / (L : ℝ) := by
    rw [abs_of_nonneg hh_nn]; linarith [(abs_le.mp h1).2]
  have hq_le : |TothHeatLine.q t 0| ≤ 1 + 4 * Real.pi * t / (L : ℝ) := by
    rw [abs_of_nonneg hq_nn]; linarith
  have herr : |heat1D L t 0 - TothHeatLine.q t 0| ≤
      (4 * Real.pi * t / (L : ℝ)) * (1 + 4 * Real.pi * t / (L : ℝ)) :=
    h1.trans (le_mul_of_one_le_right (by positivity) ha_ge)
  have hprod := TothGreen.product_error (Finset.univ : Finset (Fin d))
    (f := fun _ => heat1D L t 0) (g := fun _ => TothHeatLine.q t 0)
    (a := 1 + 4 * Real.pi * t / (L : ℝ)) (c := 4 * Real.pi * t / (L : ℝ))
    (by positivity) (by positivity) (fun _ => hh_le) (fun _ => hq_le) (fun _ => herr)
  have hLHS : (∏ _i : Fin d, heat1D L t 0) = heatTor d L t 0 0 := by
    unfold heatTor; simp
  have hRHS : (∏ _i : Fin d, TothHeatLine.q t 0) = TothGreen.kernel t (0 : Lat d) := by
    unfold TothGreen.kernel; simp
  rw [hLHS, hRHS, Finset.card_univ, Fintype.card_fin] at hprod
  exact hprod.trans_eq (by ring)

lemma heatTor_entry_le_of_large_L (d L : ℕ) [NeZero L] {t : ℝ} (ht : 1 ≤ t)
    (hL : 4 * Real.pi * t * t ^ ((1 : ℝ) / 2) ≤ (L : ℝ)) (x y : Tor d L) :
    |heatTor d L t x y| ≤ (2 : ℝ) ^ d * t ^ (-(d : ℝ) / 2) := by
  have ht0 : 0 < t := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h1d : heat1D L t 0 ≤ 2 * t ^ (-(1 : ℝ) / 2) := by
    have hq := TothHeatLine.q_le ht 0
    have herr := (abs_le.mp (heat1D_diag_sub_q_le L ht0.le)).2
    have hsmall : 4 * Real.pi * t / (L : ℝ) ≤ t ^ (-(1 : ℝ) / 2) := by
      rw [div_le_iff₀ hL_pos]
      have hmul : t ^ (-(1 : ℝ) / 2) * (4 * Real.pi * t * t ^ ((1 : ℝ) / 2)) = 4 * Real.pi * t := by
        rw [show t ^ (-(1 : ℝ) / 2) * (4 * Real.pi * t * t ^ ((1 : ℝ) / 2)) =
          4 * Real.pi * t * (t ^ (-(1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) by ring,
          ← Real.rpow_add ht0, show -(1 : ℝ) / 2 + 1 / 2 = 0 by ring, Real.rpow_zero, mul_one]
      calc 4 * Real.pi * t = t ^ (-(1 : ℝ) / 2) * (4 * Real.pi * t * t ^ ((1 : ℝ) / 2)) := hmul.symm
        _ ≤ t ^ (-(1 : ℝ) / 2) * (L : ℝ) := mul_le_mul_of_nonneg_left hL (by positivity)
        _ = t ^ (-(1 : ℝ) / 2) * (L : ℝ) := rfl
    linarith
  have hh_nn : 0 ≤ heat1D L t 0 := by
    rw [heat1D_diag_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  calc |heatTor d L t x y| ≤ heatTor d L t 0 0 := abs_heatTor_le_diag d L t x y
    _ = (heat1D L t 0) ^ d := by unfold heatTor; simp
    _ ≤ (2 * t ^ (-(1 : ℝ) / 2)) ^ d := pow_le_pow_left₀ hh_nn h1d d
    _ = (2 : ℝ) ^ d * t ^ (-(d : ℝ) / 2) := by rw [mul_pow, TothGreen.dpower ht0.le]

/-! ## Section 5: Master Comparison `ordWalkMat` vs `heatTor` as `K → ∞` -/

lemma ordWalkMat_sub_heatTor_frob_le (d L K : ℕ) [NeZero L] (hd : 0 < d) {β : ℝ}
    (hβ : 0 < β) (hK : 1 ≤ K) (hβK : β / (K : ℝ) ≤ 1)
    {a b : ℕ} (hab : a ≤ b) :
    let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
    let h : ℝ := β / (K : ℝ)
    let N : ℕ := b / nE d L - a / nE d L
    frobNorm d L (ordWalkMat d L hd pE a b - heatTor d L ((N : ℝ) * h)) ≤
      4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h +
      (N : ℝ) * (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) * h ^ 2 := by
  intro pE h N
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh0 : 0 ≤ h := div_nonneg hβ.le hK_pos.le
  have hp0 : 0 ≤ pE := by
    dsimp only [pE]; linarith [Real.exp_le_one_iff.mpr (show -β / (K : ℝ) ≤ 0 by rw [neg_div]; linarith)]
  have hp_le_h : pE ≤ h := by
    dsimp only [pE, h]; rw [neg_div]; linarith [Real.add_one_le_exp (-(β / (K : ℝ)))]
  have hp1 : pE ≤ 1 := hp_le_h.trans hβK
  have hph : |pE - h| ≤ h ^ 2 / 2 := by
    have hu := exp_neg_sub_one_add_le hh0
    have heq : pE - h = -(Real.exp (-h) - (1 - h)) := by dsimp only [pE, h]; rw [neg_div]; ring
    rw [heq, abs_neg, abs_of_nonneg hu.1]; exact hu.2
  have hslice_step : frobNorm d L (ordSliceMat d L pE - heatTor d L h) ≤
      (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) * h ^ 2 := by
    have h1 := ordSliceMat_sub_linear_frob_le d L hp0 hp1
    have h1' : frobNorm d L (ordSliceMat d L pE - (1 + pE • torusLaplacian d L)) ≤
        4 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) * h ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp_le_h 2) (by positivity))
    have hlap_frob : frobNorm d L (torusLaplacian d L) ≤ 2 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) := by
      unfold torusLaplacian
      have hgen : ∀ s : Finset (TorEdge d L),
          frobNorm d L (∑ e ∈ s, (swapMat d L e - (1 : Matrix (Tor d L) (Tor d L) ℝ))) ≤
            (s.card : ℝ) * (2 * Real.sqrt (nV d L : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [frobNorm, frobNormSq]
        | @insert e s he ih =>
          rw [Finset.sum_insert he, Finset.card_insert_of_notMem he]
          refine (frobNorm_add_le d L _ _).trans ?_
          have hf1 : frobNorm d L (swapMat d L e - 1) ≤ 2 * Real.sqrt (nV d L : ℝ) := by
            have h1I : frobNorm d L (1 : Matrix (Tor d L) (Tor d L) ℝ) = Real.sqrt (nV d L : ℝ) := by
              unfold frobNorm frobNormSq
              have hs : (∑ x : Tor d L, ∑ y : Tor d L,
                  (1 : Matrix (Tor d L) (Tor d L) ℝ) x y * (1 : Matrix (Tor d L) (Tor d L) ℝ) x y) =
                  (nV d L : ℝ) := by simp [Matrix.one_apply, nV, Fintype.card_pi, ZMod.card]
              rw [hs]
            have h2S : frobNorm d L (swapMat d L e) = Real.sqrt (nV d L : ℝ) := by
              unfold frobNorm frobNormSq
              have hs : (∑ x : Tor d L, ∑ y : Tor d L, swapMat d L e x y * swapMat d L e x y) = (nV d L : ℝ) := by
                have hrow : ∀ x : Tor d L, (∑ y : Tor d L, swapMat d L e x y * swapMat d L e x y) = 1 := fun x => by
                  rw [Finset.sum_eq_single (Equiv.swap e.1 (torTip e) x)]
                  · simp [swapMat, Equiv.swap_apply_self]
                  · intro y _ hne
                    have hne' : Equiv.swap e.1 (torTip e) y ≠ x := fun h => hne (by rw [← h, Equiv.swap_apply_self])
                    simp [swapMat, hne']
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp [hrow, nV, Fintype.card_pi, ZMod.card]
              rw [hs]
            have hsub : swapMat d L e - 1 = swapMat d L e + (-1 : ℝ) • (1 : Matrix (Tor d L) (Tor d L) ℝ) := by
              ext x y; simp [sub_eq_add_neg]
            rw [hsub]
            calc frobNorm d L (swapMat d L e + (-1 : ℝ) • 1)
                ≤ frobNorm d L (swapMat d L e) + frobNorm d L ((-1 : ℝ) • (1 : Matrix (Tor d L) (Tor d L) ℝ)) :=
                  frobNorm_add_le d L _ _
              _ = 2 * Real.sqrt (nV d L : ℝ) := by rw [frobNorm_smul, h1I, h2S]; simp only [abs_neg, abs_one, one_mul]; ring
          push_cast; linarith
      have hcard : (Finset.univ : Finset (TorEdge d L)).card = nE d L := by
        unfold nE; exact Finset.card_univ
      have h := hgen Finset.univ
      rw [hcard] at h; linarith
    have h2 : frobNorm d L ((1 + pE • torusLaplacian d L) - (1 + h • torusLaplacian d L)) ≤
        (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h ^ 2 := by
      have heq : (1 + pE • torusLaplacian d L) - (1 + h • torusLaplacian d L) =
          (pE - h) • torusLaplacian d L := by ext x y; simp; ring
      rw [heq, frobNorm_smul]
      calc |pE - h| * frobNorm d L (torusLaplacian d L)
          ≤ (h ^ 2 / 2) * (2 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ)) :=
            mul_le_mul hph hlap_frob (frobNorm_nonneg d L _) (by positivity)
        _ = (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h ^ 2 := by ring
    have h3 : frobNorm d L ((1 + h • torusLaplacian d L) - heatTor d L h) ≤
        8 * (d : ℝ) ^ 2 * (nV d L : ℝ) * h ^ 2 := by
      have hneg : (1 + h • torusLaplacian d L) - heatTor d L h =
          (-1 : ℝ) • (heatTor d L h - (1 + h • torusLaplacian d L)) := by ext x y; simp
      rw [hneg, frobNorm_smul]; norm_num
      exact heatTor_sub_linear_frob_le d L hh0
    have hnE_ge1 : (1 : ℝ) ≤ (nE d L : ℝ) := by exact_mod_cast nE_pos d L hd
    have htri := (frobNorm_sub_le d L (ordSliceMat d L pE) (1 + pE • torusLaplacian d L) (heatTor d L h)).trans
      (add_le_add h1' ((frobNorm_sub_le d L (1 + pE • torusLaplacian d L) (1 + h • torusLaplacian d L) (heatTor d L h)).trans
        (add_le_add h2 h3)))
    have hnE_sq : (nE d L : ℝ) ≤ (nE d L : ℝ) ^ 2 := by nlinarith
    have hextra : (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h ^ 2 ≤
        2 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) * h ^ 2 := by
      have : 0 ≤ Real.sqrt (nV d L : ℝ) * h ^ 2 := by positivity
      nlinarith
    linarith
  have hpow_bd : frobNorm d L (ordSliceMat d L pE ^ N - heatTor d L ((N : ℝ) * h)) ≤
      (N : ℝ) * (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) * h ^ 2 := by
    rw [← heatTor_pow]
    have h := frobNorm_pow_sub_pow_le d L (ordSliceMat d L pE) (heatTor d L h)
      (ordSliceMat_ip_le d L hd hp0 hp1)
      (fun v => by rw [heatTor_symm]; exact heatTor_ip_le d L hh0 v) N
    exact h.trans ((mul_le_mul_of_nonneg_left hslice_step (Nat.cast_nonneg N)).trans_eq (by ring))
  -- Now compare `ordWalkMat a b` to `ordSliceMat ^ N = ordWalkMat (a_s * nE) (b_s * nE)`:
  have hnE : 0 < nE d L := nE_pos d L hd
  set a_s := a / nE d L
  set b_s := b / nE d L
  have hab_s : a_s ≤ b_s := Nat.div_le_div_right hab
  have hstep_sub_I : ∀ s t : ℕ, s ≤ t →
      frobNorm d L (ordWalkMat d L hd pE s t - 1) ≤ ((t - s : ℕ) : ℝ) * (2 * Real.sqrt (nV d L : ℝ)) * h := by
    intro s t hst
    induction t with
    | zero =>
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hst
      subst hs0; simp [ordWalkMat_self, frobNorm, frobNormSq]
    | succ t ih =>
      by_cases hEq : s = t + 1
      · subst hEq; simp [ordWalkMat_self, frobNorm, frobNormSq]
      · have hst' : s ≤ t := by omega
        rw [ordWalkMat_succ d L hd pE hst']
        have hsplit : ordSwapMat d L pE (ordEdgeAt d L hd t) * ordWalkMat d L hd pE s t - 1 =
            ordSwapMat d L pE (ordEdgeAt d L hd t) * (ordWalkMat d L hd pE s t - 1) +
            pE • (swapMat d L (ordEdgeAt d L hd t) - 1) := by
          unfold ordSwapMat; ext x y
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.mul_sub, Matrix.mul_one, Matrix.one_apply]
          ring
        rw [hsplit]
        have h1 := frobNorm_add_le d L
          (ordSwapMat d L pE (ordEdgeAt d L hd t) * (ordWalkMat d L hd pE s t - 1))
          (pE • (swapMat d L (ordEdgeAt d L hd t) - 1))
        have h2 : frobNorm d L (ordSwapMat d L pE (ordEdgeAt d L hd t) * (ordWalkMat d L hd pE s t - 1)) ≤
            1 * frobNorm d L (ordWalkMat d L hd pE s t - 1) :=
          frobNorm_mul_le_of_left_op d L _ _ zero_le_one (fun v => by simpa using ordSwapMat_ip_le d L hp0 hp1 _ v)
        have h3 : frobNorm d L (pE • (swapMat d L (ordEdgeAt d L hd t) - 1)) ≤
            2 * Real.sqrt (nV d L : ℝ) * h := by
          rw [frobNorm_smul, abs_of_nonneg hp0]
          have hf1 : frobNorm d L (swapMat d L (ordEdgeAt d L hd t) - 1) ≤ 2 * Real.sqrt (nV d L : ℝ) := by
            have h1I : frobNorm d L (1 : Matrix (Tor d L) (Tor d L) ℝ) = Real.sqrt (nV d L : ℝ) := by
              unfold frobNorm frobNormSq
              have hs : (∑ x : Tor d L, ∑ y : Tor d L,
                  (1 : Matrix (Tor d L) (Tor d L) ℝ) x y * (1 : Matrix (Tor d L) (Tor d L) ℝ) x y) =
                  (nV d L : ℝ) := by simp [Matrix.one_apply, nV, Fintype.card_pi, ZMod.card]
              rw [hs]
            have h2S : frobNorm d L (swapMat d L (ordEdgeAt d L hd t)) = Real.sqrt (nV d L : ℝ) := by
              unfold frobNorm frobNormSq
              have hs : (∑ x : Tor d L, ∑ y : Tor d L,
                  swapMat d L (ordEdgeAt d L hd t) x y * swapMat d L (ordEdgeAt d L hd t) x y) = (nV d L : ℝ) := by
                have hrow : ∀ x : Tor d L,
                    (∑ y : Tor d L, swapMat d L (ordEdgeAt d L hd t) x y * swapMat d L (ordEdgeAt d L hd t) x y) = 1 := fun x => by
                  rw [Finset.sum_eq_single (Equiv.swap (ordEdgeAt d L hd t).1 (torTip (ordEdgeAt d L hd t)) x)]
                  · simp [swapMat, Equiv.swap_apply_self]
                  · intro y _ hne
                    have hne' : Equiv.swap (ordEdgeAt d L hd t).1 (torTip (ordEdgeAt d L hd t)) y ≠ x :=
                      fun h => hne (by rw [← h, Equiv.swap_apply_self])
                    simp [swapMat, hne']
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp [hrow, nV, Fintype.card_pi, ZMod.card]
              rw [hs]
            have hsub : swapMat d L (ordEdgeAt d L hd t) - 1 =
                swapMat d L (ordEdgeAt d L hd t) + (-1 : ℝ) • (1 : Matrix (Tor d L) (Tor d L) ℝ) := by
              ext x y; simp [sub_eq_add_neg]
            rw [hsub]
            calc frobNorm d L (swapMat d L (ordEdgeAt d L hd t) + (-1 : ℝ) • 1)
                ≤ frobNorm d L (swapMat d L (ordEdgeAt d L hd t)) +
                  frobNorm d L ((-1 : ℝ) • (1 : Matrix (Tor d L) (Tor d L) ℝ)) := frobNorm_add_le d L _ _
              _ = 2 * Real.sqrt (nV d L : ℝ) := by rw [frobNorm_smul, h1I, h2S]; simp only [abs_neg, abs_one, one_mul]; ring
          calc pE * frobNorm d L (swapMat d L (ordEdgeAt d L hd t) - 1)
              ≤ h * (2 * Real.sqrt (nV d L : ℝ)) := mul_le_mul hp_le_h hf1 (frobNorm_nonneg d L _) hh0
            _ = 2 * Real.sqrt (nV d L : ℝ) * h := by ring
        have hsub_eq : ((t + 1 - s : ℕ) : ℝ) = ((t - s : ℕ) : ℝ) + 1 := by
          have : t + 1 - s = (t - s) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hsub_eq]; linarith [ih hst']
  have hpart_bd : frobNorm d L (ordWalkMat d L hd pE a b - ordSliceMat d L pE ^ N) ≤
      4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h := by
    have hpow_eq : ordSliceMat d L pE ^ N = ordWalkMat d L hd pE (a_s * nE d L) (b_s * nE d L) := by
      have hadd : a_s + N = b_s := by dsimp only [N]; omega
      rw [← ordWalkMat_mul_nE d L hd pE a_s N, hadd]
    rw [hpow_eq]
    have ha_ge : a_s * nE d L ≤ a := Nat.div_mul_le_self a (nE d L)
    have hb_ge : b_s * nE d L ≤ b := Nat.div_mul_le_self b (nE d L)
    have ha_diff : a - a_s * nE d L ≤ nE d L := by
      have hdm := Nat.div_add_mod a (nE d L)
      have hml := Nat.mod_lt a hnE
      dsimp only [a_s]; rw [mul_comm] at hdm; omega
    have hb_diff : b - b_s * nE d L ≤ nE d L := by
      have hdm := Nat.div_add_mod b (nE d L)
      have hml := Nat.mod_lt b hnE
      dsimp only [b_s]; rw [mul_comm] at hdm; omega
    have hdecomp : ordWalkMat d L hd pE (a_s * nE d L) b =
        ordWalkMat d L hd pE a b * ordWalkMat d L hd pE (a_s * nE d L) a :=
      (ordWalkMat_add d L hd pE ha_ge hab).symm
    have hdecomp2 : ordWalkMat d L hd pE (a_s * nE d L) b =
        ordWalkMat d L hd pE (b_s * nE d L) b * ordWalkMat d L hd pE (a_s * nE d L) (b_s * nE d L) :=
      (ordWalkMat_add d L hd pE (Nat.mul_le_mul_right _ hab_s) hb_ge).symm
    have h1 : frobNorm d L (ordWalkMat d L hd pE a b - ordWalkMat d L hd pE (a_s * nE d L) b) ≤
        2 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h := by
      have heq : ordWalkMat d L hd pE a b - ordWalkMat d L hd pE (a_s * nE d L) b =
          (-1 : ℝ) • (ordWalkMat d L hd pE a b * (ordWalkMat d L hd pE (a_s * nE d L) a - 1)) := by
        rw [hdecomp]; ext x y; simp [Matrix.mul_sub]
      rw [heq, frobNorm_smul]; norm_num
      have hmul := frobNorm_mul_le_of_left_op d L (ordWalkMat d L hd pE a b)
        (ordWalkMat d L hd pE (a_s * nE d L) a - 1) zero_le_one
        (fun v => by simpa using ordWalkMat_ip_le d L hd hp0 hp1 hab v)
      have hst := hstep_sub_I (a_s * nE d L) a ha_ge
      have hle : ((a - a_s * nE d L : ℕ) : ℝ) ≤ (nE d L : ℝ) := by exact_mod_cast ha_diff
      calc frobNorm d L (ordWalkMat d L hd pE a b * (ordWalkMat d L hd pE (a_s * nE d L) a - 1))
          ≤ 1 * frobNorm d L (ordWalkMat d L hd pE (a_s * nE d L) a - 1) := hmul
        _ ≤ ((a - a_s * nE d L : ℕ) : ℝ) * (2 * Real.sqrt (nV d L : ℝ)) * h := by linarith
        _ ≤ (nE d L : ℝ) * (2 * Real.sqrt (nV d L : ℝ)) * h :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hh0
        _ = 2 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h := by ring
    have h2 : frobNorm d L (ordWalkMat d L hd pE (a_s * nE d L) b - ordWalkMat d L hd pE (a_s * nE d L) (b_s * nE d L)) ≤
        2 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h := by
      have heq : ordWalkMat d L hd pE (a_s * nE d L) b - ordWalkMat d L hd pE (a_s * nE d L) (b_s * nE d L) =
          (ordWalkMat d L hd pE (b_s * nE d L) b - 1) * ordWalkMat d L hd pE (a_s * nE d L) (b_s * nE d L) := by
        rw [hdecomp2, Matrix.sub_mul, Matrix.one_mul]
      rw [heq]
      have hmul := frobNorm_mul_le_of_right_op d L (ordWalkMat d L hd pE (b_s * nE d L) b - 1)
        (ordWalkMat d L hd pE (a_s * nE d L) (b_s * nE d L)) zero_le_one
        (fun v => by simpa using ordWalkMat_transpose_ip_le d L hd hp0 hp1 (Nat.mul_le_mul_right _ hab_s) v)
      have hst := hstep_sub_I (b_s * nE d L) b hb_ge
      have hle : ((b - b_s * nE d L : ℕ) : ℝ) ≤ (nE d L : ℝ) := by exact_mod_cast hb_diff
      calc frobNorm d L ((ordWalkMat d L hd pE (b_s * nE d L) b - 1) *
              ordWalkMat d L hd pE (a_s * nE d L) (b_s * nE d L))
          ≤ 1 * frobNorm d L (ordWalkMat d L hd pE (b_s * nE d L) b - 1) := hmul
        _ ≤ ((b - b_s * nE d L : ℕ) : ℝ) * (2 * Real.sqrt (nV d L : ℝ)) * h := by linarith
        _ ≤ (nE d L : ℝ) * (2 * Real.sqrt (nV d L : ℝ)) * h :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hh0
        _ = 2 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * h := by ring
    exact (frobNorm_sub_le d L _ (ordWalkMat d L hd pE (a_s * nE d L) b) _).trans
      ((add_le_add h1 h2).trans_eq (by ring))
  exact (frobNorm_sub_le d L _ (ordSliceMat d L pE ^ N) _).trans (add_le_add hpart_bd hpow_bd)

/-- Convenient pointwise upper bound for `ordWalkMat` over any interval of duration `≥ β / 4`:
for `β ≥ 4`, `L` large enough, and `K` large enough, every entry of `ordWalkMat a b` is
`≤ (2^d + 1) * (β / 4)^(-d/2)` whenever `b / nE - a / nE ≥ K / 3`. -/
lemma ordWalkMat_entry_le_of_gap (d L K : ℕ) [NeZero L] (hd : 0 < d) {β : ℝ}
    (hβ : 4 ≤ β) (hK : 10 ≤ K) (hβK : β / (K : ℝ) ≤ 1)
    {M_laps : ℕ} (_hM : 1 ≤ M_laps)
    (hL_heat : 4 * Real.pi * ((M_laps : ℝ) * β) * ((M_laps : ℝ) * β) ^ ((1 : ℝ) / 2) ≤ (L : ℝ))
    (hK_frob : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        ((M_laps * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2 ≤ (β / 4) ^ (-(d : ℝ) / 2))
    {a b : ℕ} (hab : a ≤ b) (hb_laps : b / nE d L - a / nE d L ≤ M_laps * K)
    (hgap : K / 3 ≤ b / nE d L - a / nE d L) (x y : Tor d L) :
    ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) a b x y ≤
      ((2 : ℝ) ^ d + 1) * (β / 4) ^ (-(d : ℝ) / 2) := by
  have hβ_pos : 0 < β := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set N := b / nE d L - a / nE d L
  set t := (N : ℝ) * (β / (K : ℝ))
  have ht_ge : β / 4 ≤ t := by
    have hK3 : (K : ℝ) ≤ 4 * ((K / 3 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ 4 * (K / 3) by omega)
    have hN3 : ((K / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgap
    dsimp only [t]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have h1 : β * (K : ℝ) ≤ 4 * (N : ℝ) * β := by nlinarith
    have h2 : β ≤ 4 * (N : ℝ) * (β / (K : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hK_pos]; linarith
    linarith
  have ht1 : 1 ≤ t := by linarith
  have ht_le : t ≤ (M_laps : ℝ) * β := by
    have hN_le : (N : ℝ) ≤ (M_laps : ℝ) * (K : ℝ) := by exact_mod_cast hb_laps
    dsimp only [t]
    calc (N : ℝ) * (β / (K : ℝ)) ≤ ((M_laps : ℝ) * (K : ℝ)) * (β / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = (M_laps : ℝ) * β := by field_simp [hK_pos.ne']
  have hL_t : 4 * Real.pi * t * t ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
    refine le_trans ?_ hL_heat
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht_le (by positivity))
      (Real.rpow_le_rpow (by linarith) ht_le (by norm_num)) (by positivity) (by positivity)
  have hheat := heatTor_entry_le_of_large_L d L ht1 hL_t x y
  have hfrob := ordWalkMat_sub_heatTor_frob_le d L K hd hβ_pos (by omega) hβK hab
  have hentry := (abs_le.mp ((abs_entry_le_frobNorm d L _ x y).trans hfrob)).2
  have hN_cast : (N : ℝ) ≤ ((M_laps * K : ℕ) : ℝ) := by exact_mod_cast hb_laps
  have herr_le : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
      (N : ℝ) * (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 ≤ (β / 4) ^ (-(d : ℝ) / 2) := by
    refine le_trans ?_ hK_frob
    have hfac : 0 ≤ (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 := by positivity
    nlinarith
  have ht_pow : t ^ (-(d : ℝ) / 2) ≤ (β / 4) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) ht_ge (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have habs := (abs_le.mp hheat).2
  have hpow_mul : (2 : ℝ) ^ d * t ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ d * (β / 4) ^ (-(d : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left ht_pow (by positivity)
  simp only [Matrix.sub_apply] at hentry
  linarith

/-- Quantitative diagonal convergence `|(ordWalkMat 0 (j * nS)) 0 0 - TothGreen.kernel (j * β) 0| ≤ ε`
for fixed `j ≥ 1`, `β ≥ 1`, and sufficiently large `L` and `K`. -/
lemma ordWalkMat_diag_sub_kernel_le (d L K : ℕ) [NeZero L] (hd : 0 < d) {β : ℝ}
    (hβ : 1 ≤ β) (hK : 1 ≤ K) (hβK : β / (K : ℝ) ≤ 1) (j : ℕ) (hj : 1 ≤ j) :
    let t : ℝ := (j : ℝ) * β
    |ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) 0 (j * nS d L K) 0 0 -
      TothGreen.kernel t (0 : Lat d)| ≤
      (d : ℝ) * (1 + 4 * Real.pi * t / (L : ℝ)) ^ d * (4 * Real.pi * t / (L : ℝ)) +
      (4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        ((j * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2) := by
  intro t
  have hβ_pos : 0 < β := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : 1 ≤ t := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    dsimp only [t]; nlinarith
  have hnE : 0 < nE d L := nE_pos d L hd
  have hN_eq : (j * nS d L K) / nE d L - 0 / nE d L = j * K := by
    rw [Nat.zero_div, Nat.sub_zero, nS, ← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
  have ht_eq : (((j * nS d L K) / nE d L - 0 / nE d L : ℕ) : ℝ) * (β / (K : ℝ)) = t := by
    rw [hN_eq]; push_cast; dsimp only [t]; field_simp [hK_pos.ne']
  have h1 := heatTor_diag_sub_kernel_le d L ht1
  have h2 := (abs_entry_le_frobNorm d L _ 0 0).trans
    (ordWalkMat_sub_heatTor_frob_le d L K hd hβ_pos hK hβK (Nat.zero_le (j * nS d L K)))
  simp only [Matrix.sub_apply] at h2
  rw [ht_eq, hN_eq] at h2
  calc |ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) 0 (j * nS d L K) 0 0 -
          TothGreen.kernel t (0 : Lat d)|
      ≤ |ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) 0 (j * nS d L K) 0 0 - heatTor d L t 0 0| +
        |heatTor d L t 0 0 - TothGreen.kernel t (0 : Lat d)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-! ## Section 6: Off-Diagonal Kernel Convergence & Multi-Lap Entry Bounds -/

private lemma fourier1D_intCast_re (L : ℕ) [NeZero L] (m : Fin L) (z : ℤ) :
    (fourier1D L m (z : ZMod L)).re =
      Real.cos ((z.natAbs : ℝ) * (2 * Real.pi * (m.val : ℝ) / (L : ℝ))) := by
  have hL : 0 < L := NeZero.pos L
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hmod : (((z : ZMod L).val : ℤ) : ZMod L) = (z : ZMod L) := by simp
  have hdvd : (L : ℤ) ∣ (((z : ZMod L).val : ℤ) - z) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hval : ((z : ZMod L).val : ℝ) = (z : ℝ) + (k : ℝ) * (L : ℝ) := by
    have h1 : ((z : ZMod L).val : ℤ) = z + (L : ℤ) * k := by linarith
    have h2 : (((z : ZMod L).val : ℤ) : ℝ) = ((z + (L : ℤ) * k : ℤ) : ℝ) := congr_arg Int.cast h1
    push_cast at h2; linarith
  have hexp : (((2 * Real.pi * ((m.val : ℝ) * ((z : ZMod L).val : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((m.val : ℝ) * (z : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I) +
      (((m.val : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval]; push_cast; field_simp [hL_ne]
  have hf : fourier1D L m (z : ZMod L) =
      Complex.exp (((2 * Real.pi * ((m.val : ℝ) * (z : ℝ)) / (L : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold fourier1D
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hf, Complex.exp_ofReal_mul_I_re]
  have hcos_abs : Real.cos ((z : ℝ) * (2 * Real.pi * (m.val : ℝ) / (L : ℝ))) =
      Real.cos ((z.natAbs : ℝ) * (2 * Real.pi * (m.val : ℝ) / (L : ℝ))) := by
    rcases Int.natAbs_eq z with h | h
    · have hz : (z : ℝ) = (z.natAbs : ℝ) := by
        simpa using congr_arg (Int.cast (R := ℝ)) h
      rw [hz]
    · have hz : (z : ℝ) = -(z.natAbs : ℝ) := by
        simpa using congr_arg (Int.cast (R := ℝ)) h
      rw [hz, neg_mul, Real.cos_neg]
  rw [← hcos_abs]; congr 1; ring

private lemma heat1D_q_eq_integral {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    TothHeatLine.q t m = (2 * Real.pi)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * Real.pi), Real.exp (-2 * t * (1 - Real.cos x)) * Real.cos ((m : ℝ) * x) := by
  let f : ℝ → ℝ := fun x => Real.exp (-2 * t * (1 - Real.cos x)) * Real.cos ((m : ℝ) * x)
  let t_nn : NNReal := ⟨t, ht⟩
  have ht_coe : (t_nn : ℝ) = t := rfl
  have hmf := congr_arg Complex.re (TothHeatLine.mass_fourier t_nn t_nn m)
  have hsr : TothHeatLine.q t m = TothHeatLine.mass t_nn t_nn m := TothHeatLine.self_rates ht m
  rw [← hsr] at hmf
  have hsym_re : ∀ x : ℝ, (TothHeatLine.symbol t_nn t_nn m x).re = f x := fun x => by
    unfold TothHeatLine.symbol TothHeatLine.wave f
    have harg : (t_nn : ℂ) * (Complex.exp ((x : ℂ) * Complex.I) - 1) +
        (t_nn : ℂ) * (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - 1) =
        ((-2 * t * (1 - Real.cos x) : ℝ) : ℂ) := by
      rw [ht_coe, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [harg, ← Complex.ofReal_exp, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact congr_arg (Real.exp (-2 * t * (1 - Real.cos x)) * ·) (by rw [neg_mul, Real.cos_neg])
  have hint_re : (∫ x in Set.Ioc (-Real.pi) Real.pi, TothHeatLine.symbol t_nn t_nn m x).re =
      ∫ x in Set.Ioc (-Real.pi) Real.pi, f x := by
    have hcont_sym : Continuous (TothHeatLine.symbol t_nn t_nn m) := by
      unfold TothHeatLine.symbol TothHeatLine.wave; fun_prop
    have hi : IntegrableOn (TothHeatLine.symbol t_nn t_nn m) (Set.Ioc (-Real.pi) Real.pi) := by
      refine (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Set.Ioc (-Real.pi) Real.pi) ≠ ⊤)).mono'
        hcont_sym.aestronglyMeasurable ?_
      filter_upwards with x
      rw [TothHeatLine.symbol_norm]
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ 1 - Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
        rw [ht_coe]; nlinarith)
    change RCLike.re (∫ x in Set.Ioc (-Real.pi) Real.pi, TothHeatLine.symbol t_nn t_nn m x) = _
    rw [← integral_re hi]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => hsym_re x
  have hmf_r : (∫ x in Set.Ioc (-Real.pi) Real.pi, f x) = 2 * Real.pi * TothHeatLine.q t m := by
    rw [← hint_re, hmf, Complex.ofReal_re]
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hmf_r
  have hcos_nat : ∀ k : ℕ, ∀ y : ℝ, Real.cos (y + (k : ℝ) * (2 * Real.pi)) = Real.cos y := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; push_cast
      rw [show y + ((k : ℝ) + 1) * (2 * Real.pi) = (y + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, ih]
  have hper : Function.Periodic f (2 * Real.pi) := fun x => by
    dsimp only [f]
    rw [Real.cos_add_two_pi, mul_add, hcos_nat m ((m : ℝ) * x)]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have heq_int : (∫ x in (-Real.pi)..Real.pi, f x) = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hshift
  rw [heq_int] at hmf_r
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [hmf_r]; field_simp [h2pi]

lemma heat1D_sub_q_le (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) (z : ℤ) :
    |heat1D L t (z : ZMod L) - TothHeatLine.q t z.natAbs| ≤
      (4 * Real.pi * t + 2 * Real.pi * (z.natAbs : ℝ)) / (L : ℝ) := by
  have hL : 0 < L := NeZero.pos L
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set m := z.natAbs
  let f : ℝ → ℝ := fun x => Real.exp (-2 * t * (1 - Real.cos x)) * Real.cos ((m : ℝ) * x)
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hq_int : TothHeatLine.q t m = (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), f x :=
    heat1D_q_eq_integral ht m
  let a : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (L : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haL : a L = 2 * Real.pi := by dsimp only [a]; field_simp [hL_pos.ne']
  have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi), f x) =
      ∑ k ∈ Finset.range L, ∫ x in a k..a (k + 1), f x := by
    rw [← ha0, ← haL]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      hf_cont.intervalIntegrable _ _).symm
  have hheat_sum : heat1D L t (z : ZMod L) =
      (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range L, (2 * Real.pi / (L : ℝ)) * f (a k) := by
    have hre : heat1D L t (z : ZMod L) =
        (L : ℝ)⁻¹ * ∑ r : Fin L, Real.exp (-t * eig1D L r) *
          Real.cos ((m : ℝ) * (2 * Real.pi * (r.val : ℝ) / (L : ℝ))) := by
      unfold heat1D heat1Dc
      have hLinv : ((L : ℂ)⁻¹) = (((L : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hLinv, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.re_ofReal_mul, fourier1D_intCast_re]
    rw [hre, ← Finset.mul_sum]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcongr : (∑ r : Fin L, Real.exp (-t * eig1D L r) *
          Real.cos ((m : ℝ) * (2 * Real.pi * (r.val : ℝ) / (L : ℝ)))) =
        ∑ k ∈ Finset.range L, f (a k) := by
      refine Finset.sum_bij (fun (r : Fin L) _ => r.val)
        (fun r _ => Finset.mem_range.mpr r.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun r _ => by unfold eig1D; dsimp only [f, a]; congr 2; ring)
    rw [hcongr]; field_simp [h2pi, hL_pos.ne']
  rw [hq_int, hsplit, hheat_sum, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), ← Finset.sum_sub_distrib]
  set M_lip : ℝ := (4 * Real.pi * t + 2 * Real.pi * (m : ℝ)) / (L : ℝ)
  have hsub_each : ∀ k ∈ Finset.range L,
      |(2 * Real.pi / (L : ℝ)) * f (a k) - ∫ x in a k..a (k + 1), f x| ≤
        (2 * Real.pi / (L : ℝ)) * M_lip := fun k _ => by
    have hle : a k ≤ a (k + 1) := by
      dsimp only [a]; apply div_le_div_of_nonneg_right _ hL_pos.le
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) (by positivity)
    have hwidth : a (k + 1) - a k = 2 * Real.pi / (L : ℝ) := by dsimp only [a]; push_cast; ring
    have hconst : (2 * Real.pi / (L : ℝ)) * f (a k) = ∫ _x in a k..a (k + 1), f (a k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hwidth]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hf_cont.intervalIntegrable _ _)]
    have hbd : ∀ x ∈ Set.Icc (a k) (a (k + 1)), |f (a k) - f x| ≤ M_lip := fun x hx => by
      dsimp only [f]
      have hx_diff : |x - a k| ≤ 2 * Real.pi / (L : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), ← hwidth]; linarith [hx.2]
      have h1 : 0 ≤ 2 * t * (1 - Real.cos (a k)) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one _))
      have h2 : 0 ≤ 2 * t * (1 - Real.cos x) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one _))
      have hexp_diff : |Real.exp (-2 * t * (1 - Real.cos (a k))) - Real.exp (-2 * t * (1 - Real.cos x))| ≤
          4 * Real.pi * t / (L : ℝ) := by
        rw [show -2 * t * (1 - Real.cos (a k)) = -(2 * t * (1 - Real.cos (a k))) by ring,
          show -2 * t * (1 - Real.cos x) = -(2 * t * (1 - Real.cos x)) by ring]
        calc |Real.exp (-(2 * t * (1 - Real.cos (a k)))) - Real.exp (-(2 * t * (1 - Real.cos x)))|
            ≤ |2 * t * (1 - Real.cos (a k)) - 2 * t * (1 - Real.cos x)| := abs_exp_neg_sub_exp_neg_le h1 h2
          _ = 2 * t * |Real.cos x - Real.cos (a k)| := by
              rw [show 2 * t * (1 - Real.cos (a k)) - 2 * t * (1 - Real.cos x) =
                2 * t * (Real.cos x - Real.cos (a k)) by ring, abs_mul, abs_of_nonneg (by linarith)]
          _ ≤ 2 * t * |x - a k| := mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le x (a k)) (by linarith)
          _ ≤ 2 * t * (2 * Real.pi / (L : ℝ)) := mul_le_mul_of_nonneg_left hx_diff (by linarith)
          _ = 4 * Real.pi * t / (L : ℝ) := by ring
      have hexp_le1 : Real.exp (-2 * t * (1 - Real.cos x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have hcos_diff : |Real.cos ((m : ℝ) * a k) - Real.cos ((m : ℝ) * x)| ≤
          2 * Real.pi * (m : ℝ) / (L : ℝ) := by
        calc |Real.cos ((m : ℝ) * a k) - Real.cos ((m : ℝ) * x)|
            ≤ |(m : ℝ) * a k - (m : ℝ) * x| := abs_cos_sub_cos_le _ _
          _ = (m : ℝ) * |x - a k| := by
              rw [show (m : ℝ) * a k - (m : ℝ) * x = -(m : ℝ) * (x - a k) by ring,
                abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
          _ ≤ (m : ℝ) * (2 * Real.pi / (L : ℝ)) := mul_le_mul_of_nonneg_left hx_diff (Nat.cast_nonneg m)
          _ = 2 * Real.pi * (m : ℝ) / (L : ℝ) := by ring
      have htri : Real.exp (-2 * t * (1 - Real.cos (a k))) * Real.cos ((m : ℝ) * a k) -
            Real.exp (-2 * t * (1 - Real.cos x)) * Real.cos ((m : ℝ) * x) =
          (Real.exp (-2 * t * (1 - Real.cos (a k))) - Real.exp (-2 * t * (1 - Real.cos x))) *
            Real.cos ((m : ℝ) * a k) +
          Real.exp (-2 * t * (1 - Real.cos x)) *
            (Real.cos ((m : ℝ) * a k) - Real.cos ((m : ℝ) * x)) := by ring
      rw [htri]
      calc |_ + _|
          ≤ |(Real.exp (-2 * t * (1 - Real.cos (a k))) - Real.exp (-2 * t * (1 - Real.cos x))) *
              Real.cos ((m : ℝ) * a k)| +
            |Real.exp (-2 * t * (1 - Real.cos x)) *
              (Real.cos ((m : ℝ) * a k) - Real.cos ((m : ℝ) * x))| := abs_add_le _ _
        _ = |Real.exp (-2 * t * (1 - Real.cos (a k))) - Real.exp (-2 * t * (1 - Real.cos x))| *
              |Real.cos ((m : ℝ) * a k)| +
            Real.exp (-2 * t * (1 - Real.cos x)) *
              |Real.cos ((m : ℝ) * a k) - Real.cos ((m : ℝ) * x)| := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ (4 * Real.pi * t / (L : ℝ)) * 1 + 1 * (2 * Real.pi * (m : ℝ) / (L : ℝ)) := by
              exact add_le_add
                (mul_le_mul hexp_diff (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
                (mul_le_mul hexp_le1 hcos_diff (abs_nonneg _) zero_le_one)
        _ = M_lip := by dsimp only [M_lip]; ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_lip)
      fun x hx => by
        rw [Real.norm_eq_abs]; rw [Set.uIoc_of_le hle] at hx
        exact hbd x ⟨hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hwidth] at hnorm
    linarith
  calc (2 * Real.pi)⁻¹ * |∑ k ∈ Finset.range L, ((2 * Real.pi / (L : ℝ)) * f (a k) - ∫ x in a k..a (k + 1), f x)|
      ≤ (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range L, |(2 * Real.pi / (L : ℝ)) * f (a k) - ∫ x in a k..a (k + 1), f x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∑ _k ∈ Finset.range L, (2 * Real.pi / (L : ℝ)) * M_lip :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsub_each) (by positivity)
    _ = M_lip := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [h2pi, hL_pos.ne']

lemma heatTor_entry_sub_kernel_le (d L : ℕ) [NeZero L] {t : ℝ} (ht : 1 ≤ t) (x y : Lat d) :
    let dist1 : ℝ := ∑ i : Fin d, ((y i - x i).natAbs : ℝ)
    let err1 : ℝ := (4 * Real.pi * t + 2 * Real.pi * dist1) / (L : ℝ)
    |heatTor d L t (red L y) (red L x) - TothGreen.kernel t (y - x)| ≤
      (d : ℝ) * (1 + err1) ^ d * err1 := by
  intro dist1 err1
  have ht0 : 0 ≤ t := by linarith
  have herr1_nn : 0 ≤ err1 := by
    dsimp only [err1, dist1]; positivity
  have ha_ge : 1 ≤ 1 + err1 := by linarith
  have h1d_err : ∀ i : Fin d,
      |heat1D L t ((red L y) i - (red L x) i) - TothHeatLine.q t ((y - x) i).natAbs| ≤ err1 := fun i => by
    have hcast : (red L y) i - (red L x) i = ((y i - x i : ℤ) : ZMod L) := by
      simp [red]
    rw [hcast]
    have hq := heat1D_sub_q_le L ht0 (y i - x i)
    have hle : ((y i - x i).natAbs : ℝ) ≤ dist1 :=
      Finset.single_le_sum (f := fun j : Fin d => ((y j - x j).natAbs : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    refine hq.trans ?_
    dsimp only [err1]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
    linarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hq_le : ∀ i : Fin d, |TothHeatLine.q t ((y - x) i).natAbs| ≤ 1 + err1 := fun i => by
    have hnn := TothHeatLine.q_nonneg ht0 ((y - x) i).natAbs
    have hle1 : TothHeatLine.q t ((y - x) i).natAbs ≤ 1 :=
      (TothHeatLine.q_le ht _).trans (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num))
    rw [abs_of_nonneg hnn]; linarith
  have hh_le : ∀ i : Fin d, |heat1D L t ((red L y) i - (red L x) i)| ≤ 1 + err1 := fun i => by
    have hle1 : TothHeatLine.q t ((y - x) i).natAbs ≤ 1 :=
      (TothHeatLine.q_le ht _).trans (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num))
    have hnn := TothHeatLine.q_nonneg ht0 ((y - x) i).natAbs
    have hsub := h1d_err i
    have htri := abs_sub_abs_le_abs_sub (heat1D L t ((red L y) i - (red L x) i))
      (TothHeatLine.q t ((y - x) i).natAbs)
    rw [abs_of_nonneg hnn] at htri
    linarith
  have hprod := TothGreen.product_error (Finset.univ : Finset (Fin d))
    (f := fun i => heat1D L t ((red L y) i - (red L x) i))
    (g := fun i => TothHeatLine.q t ((y - x) i).natAbs)
    (a := 1 + err1) (c := err1) (by linarith) herr1_nn hh_le hq_le
    (fun i => (h1d_err i).trans (le_mul_of_one_le_right herr1_nn ha_ge))
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  exact hprod.trans_eq (by ring)

lemma ordWalkMat_entry_sub_kernel_le (d L K : ℕ) [NeZero L] (hd : 0 < d) {β : ℝ}
    (hβ : 1 ≤ β) (hK : 1 ≤ K) (hβK : β / (K : ℝ) ≤ 1) (j : ℕ) (hj : 1 ≤ j) (x y : Lat d) :
    let t : ℝ := (j : ℝ) * β
    let dist1 : ℝ := ∑ i : Fin d, ((y i - x i).natAbs : ℝ)
    let err1 : ℝ := (4 * Real.pi * t + 2 * Real.pi * dist1) / (L : ℝ)
    |ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) 0 (j * nS d L K) (red L y) (red L x) -
      TothGreen.kernel t (y - x)| ≤
      (d : ℝ) * (1 + err1) ^ d * err1 +
      (4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        ((j * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2) := by
  intro t dist1 err1
  have hβ_pos : 0 < β := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : 1 ≤ t := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    dsimp only [t]; nlinarith
  have hnE : 0 < nE d L := nE_pos d L hd
  have hN_eq : (j * nS d L K) / nE d L - 0 / nE d L = j * K := by
    rw [Nat.zero_div, Nat.sub_zero, nS, ← Nat.mul_assoc, Nat.mul_div_cancel _ hnE]
  have ht_eq : (((j * nS d L K) / nE d L - 0 / nE d L : ℕ) : ℝ) * (β / (K : ℝ)) = t := by
    rw [hN_eq]; push_cast; dsimp only [t]; field_simp [hK_pos.ne']
  have h1 := heatTor_entry_sub_kernel_le d L ht1 x y
  have h2 := (abs_entry_le_frobNorm d L _ (red L y) (red L x)).trans
    (ordWalkMat_sub_heatTor_frob_le d L K hd hβ_pos hK hβK (Nat.zero_le (j * nS d L K)))
  simp only [Matrix.sub_apply] at h2
  rw [ht_eq, hN_eq] at h2
  calc |ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) 0 (j * nS d L K) (red L y) (red L x) -
          TothGreen.kernel t (y - x)|
      ≤ |ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) 0 (j * nS d L K) (red L y) (red L x) -
            heatTor d L t (red L y) (red L x)| +
        |heatTor d L t (red L y) (red L x) - TothGreen.kernel t (y - x)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

lemma ordWalkMat_entry_le_of_laps (d L K : ℕ) [NeZero L] (hd : 0 < d) {β : ℝ}
    (hβ : 1 ≤ β) (hK : 1 ≤ K) (hβK : β / (K : ℝ) ≤ 1)
    {M_laps r : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M_laps)
    (hL_heat : 4 * Real.pi * ((M_laps : ℝ) * β) * ((M_laps : ℝ) * β) ^ ((1 : ℝ) / 2) ≤ (L : ℝ))
    (hK_frob : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
        ((M_laps * K : ℕ) : ℝ) *
          (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
          (β / (K : ℝ)) ^ 2 ≤ ((M_laps : ℝ) * β) ^ (-(d : ℝ) / 2))
    {a b : ℕ} (hab : a ≤ b) (hb_laps : b / nE d L - a / nE d L ≤ M_laps * K)
    (hgap : r * K ≤ b / nE d L - a / nE d L) (x y : Tor d L) :
    ordWalkMat d L hd (1 - Real.exp (-β / (K : ℝ))) a b x y ≤
      ((2 : ℝ) ^ d + 1) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := by
  have hβ_pos : 0 < β := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set N := b / nE d L - a / nE d L
  set t := (N : ℝ) * (β / (K : ℝ))
  have hrβ_ge1 : 1 ≤ (r : ℝ) * β := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have ht_ge : (r : ℝ) * β ≤ t := by
    have hN : (r : ℝ) * (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgap
    dsimp only [t]
    calc (r : ℝ) * β = ((r : ℝ) * (K : ℝ)) * (β / (K : ℝ)) := by field_simp [hK_pos.ne']
      _ ≤ (N : ℝ) * (β / (K : ℝ)) := mul_le_mul_of_nonneg_right hN (by positivity)
  have ht1 : 1 ≤ t := hrβ_ge1.trans ht_ge
  have ht_le : t ≤ (M_laps : ℝ) * β := by
    have hN_le : (N : ℝ) ≤ (M_laps : ℝ) * (K : ℝ) := by exact_mod_cast hb_laps
    dsimp only [t]
    calc (N : ℝ) * (β / (K : ℝ)) ≤ ((M_laps : ℝ) * (K : ℝ)) * (β / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = (M_laps : ℝ) * β := by field_simp [hK_pos.ne']
  have hL_t : 4 * Real.pi * t * t ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
    refine le_trans ?_ hL_heat
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht_le (by positivity))
      (Real.rpow_le_rpow (by linarith) ht_le (by norm_num)) (by positivity) (by positivity)
  have hheat := heatTor_entry_le_of_large_L d L ht1 hL_t x y
  have hfrob := ordWalkMat_sub_heatTor_frob_le d L K hd hβ_pos hK hβK hab
  have hentry := (abs_le.mp ((abs_entry_le_frobNorm d L _ x y).trans hfrob)).2
  have hN_cast : (N : ℝ) ≤ ((M_laps * K : ℕ) : ℝ) := by exact_mod_cast hb_laps
  have hM_pow : ((M_laps : ℝ) * β) ^ (-(d : ℝ) / 2) ≤ ((r : ℝ) * β) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hrM) hβ_pos.le)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have herr_le : 4 * (nE d L : ℝ) * Real.sqrt (nV d L : ℝ) * (β / (K : ℝ)) +
      (N : ℝ) * (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 ≤ ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := by
    refine le_trans ?_ (hK_frob.trans hM_pow)
    have hfac : 0 ≤ (6 * (nE d L : ℝ) ^ 2 * Real.sqrt (nV d L : ℝ) + 8 * (d : ℝ) ^ 2 * (nV d L : ℝ)) *
        (β / (K : ℝ)) ^ 2 := by positivity
    nlinarith
  have ht_pow : t ^ (-(d : ℝ) / 2) ≤ ((r : ℝ) * β) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) ht_ge (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have habs := (abs_le.mp hheat).2
  have hpow_mul : (2 : ℝ) ^ d * t ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ d * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left ht_pow (by positivity)
  simp only [Matrix.sub_apply] at hentry
  linarith

end OrdinaryWalk

end TothCapstone

end
