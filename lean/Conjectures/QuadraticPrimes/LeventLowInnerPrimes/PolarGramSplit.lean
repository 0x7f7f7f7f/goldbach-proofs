import Mathlib

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

open scoped Matrix ComplexOrder

section Matrices

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def frobSq (A : Matrix α β ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem schurTest (R : Matrix γ γ ℂ) {B_R : ℝ} (_hB : 0 ≤ B_R)
    (hrow : ∀ i, (∑ j, ‖R i j‖) ≤ B_R)
    (hcol : ∀ j, (∑ i, ‖R i j‖) ≤ B_R) (v : γ → ℂ) :
    ‖∑ i, ∑ j, star (v i) * R i j * v j‖ ≤ B_R * ∑ i, ‖v i‖ ^ 2 := by
  have hr : (∑ i, ∑ j, ‖R i j‖ * ‖v i‖ ^ 2) ≤ B_R * ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hc : (∑ i, ∑ j, ‖R i j‖ * ‖v j‖ ^ 2) ≤ B_R * ∑ j, ‖v j‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, (‖R i j‖ * ‖v i‖ ^ 2 + ‖R i j‖ * ‖v j‖ ^ 2) / 2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_star]
      nlinarith only [mul_nonneg (norm_nonneg (R i j)) (sq_nonneg (‖v i‖ - ‖v j‖))]
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      linarith only [hr, hc]

private lemma frobSq_trace (A : Matrix α β ℂ) :
    frobSq A = (A * Aᴴ).trace.re := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma frobSq_adjoint (A : Matrix α β ℂ) : frobSq Aᴴ = frobSq A := by
  simp only [frobSq, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

private lemma frobSq_gram (D : Matrix α β ℂ) :
    frobSq (Dᴴ * D) = frobSq (D * Dᴴ) := by
  simp only [frobSq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc Dᴴ D (Dᴴ * D), Matrix.trace_mul_comm Dᴴ]
  simp only [Matrix.mul_assoc]

private lemma polarFactors (E : Matrix β γ ℂ) :
    ∃ T S : Matrix γ γ ℂ, Tᴴ = T ∧ Sᴴ = S ∧ Eᴴ * E = T * T ∧
      T * (S * T) = T ∧ S * (T * T) = T := by
  let H := Matrix.isHermitian_conjTranspose_mul_self E
  let F := Unitary.conjStarAlgAut ℂ (Matrix γ γ ℂ) H.eigenvectorUnitary
  let t : γ → ℂ := fun i => (Real.sqrt (H.eigenvalues i) : ℂ)
  let s : γ → ℂ := fun i => (t i)⁻¹
  have hself (u : γ → ℂ) (hu : ∀ i, star (u i) = u i) :
      (F (Matrix.diagonal u))ᴴ = F (Matrix.diagonal u) := by
    have hu' : star u = u := funext hu
    rw [← Matrix.star_eq_conjTranspose, ← map_star F, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, hu']
  have ht (i : γ) : star (t i) = t i := by
    dsimp only [t]
    rw [Complex.star_def, Complex.conj_ofReal]
  have hs (i : γ) : star (s i) = s i := by
    dsimp only [s]
    rw [star_inv₀, ht]
  have hspec : Eᴴ * E = F (Matrix.diagonal (fun i => (H.eigenvalues i : ℂ))) :=
    H.spectral_theorem
  have htt (i : γ) : t i * t i = (H.eigenvalues i : ℂ) := by
    have hn : 0 ≤ H.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg E i
    dsimp only [t]
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hn]
  have htst (i : γ) : t i * (s i * t i) = t i := by
    rw [← mul_assoc]
    exact mul_inv_mul_cancel (t i)
  have hstt (i : γ) : s i * (t i * t i) = t i := by
    rw [← mul_assoc]
    exact inv_mul_mul_self (t i)
  refine ⟨F (Matrix.diagonal t), F (Matrix.diagonal s), hself t ht, hself s hs, ?_, ?_, ?_⟩
  · rw [hspec, ← map_mul F, Matrix.diagonal_mul_diagonal]
    simp only [htt]
  · simp only [← map_mul F, Matrix.diagonal_mul_diagonal, htst]
  · simp only [← map_mul F, Matrix.diagonal_mul_diagonal, hstt]

theorem finitePolarDecomposition (E : Matrix β γ ℂ) :
    ∃ (V : Matrix β γ ℂ) (T : Matrix γ γ ℂ),
      E = V * T ∧ Tᴴ = T ∧ T * T = Eᴴ * E ∧ V * Vᴴ * V = V := by
  obtain ⟨T, S, hT, hS, hG, hTST, hSTT⟩ := polarFactors E
  have hET : E * (S * T) = E := by
    have hz : E * (S * T - 1) = 0 := by
      apply (Matrix.conjTranspose_mul_self_mul_eq_zero E (S * T - 1)).mp
      rw [Matrix.mul_sub, Matrix.mul_one, hG, Matrix.mul_assoc T T (S * T), hTST, sub_self]
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
  have hV : E * S * (E * S)ᴴ * E = E := by
    rw [Matrix.conjTranspose_mul, hS]
    calc
      _ = E * (S * (S * (Eᴴ * E))) := by simp only [Matrix.mul_assoc]
      _ = E := by rw [hG, hSTT, hET]
  refine ⟨E * S, T, ?_, hT, hG.symm, ?_⟩
  · rw [Matrix.mul_assoc, hET]
  · rw [← Matrix.mul_assoc (E * S * (E * S)ᴴ) E S, hV]

private lemma frobSq_mul_partial (A : Matrix α β ℂ) (V : Matrix β γ ℂ)
    (hV : V * Vᴴ * V = V) : frobSq (A * V) ≤ frobSq A := by
  let X := A - A * V * Vᴴ
  have hz : X * V = 0 := by
    dsimp only [X]
    rw [Matrix.sub_mul, Matrix.mul_assoc A V Vᴴ,
      Matrix.mul_assoc A (V * Vᴴ) V, hV, sub_self]
  have hx : Xᴴ = Aᴴ - V * (A * V)ᴴ := by
    change (A - A * V * Vᴴ)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hid : X * Xᴴ = A * Aᴴ - A * V * (A * V)ᴴ := by
    rw [hx, Matrix.mul_sub, ← Matrix.mul_assoc X V, hz, Matrix.zero_mul, sub_zero]
    change (A - A * V * Vᴴ) * Aᴴ = _
    rw [Matrix.sub_mul, Matrix.mul_assoc (A * V) Vᴴ Aᴴ, Matrix.conjTranspose_mul]
  have hn : 0 ≤ frobSq X :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [frobSq_trace, hid, Matrix.trace_sub, Complex.sub_re, ← frobSq_trace,
    ← frobSq_trace] at hn
  exact sub_nonneg.mp hn

private lemma frobSq_compressed (D : Matrix α β ℂ) (V : Matrix β γ ℂ)
    (hV : V * Vᴴ * V = V) :
    frobSq ((D * V)ᴴ * (D * V)) ≤ frobSq (D * Dᴴ) := by
  calc
    _ = frobSq (((D * V)ᴴ * D) * V) := by rw [Matrix.mul_assoc]
    _ ≤ frobSq ((D * V)ᴴ * D) := frobSq_mul_partial _ V hV
    _ = frobSq ((Dᴴ * D) * V) := by
      rw [← frobSq_adjoint ((D * V)ᴴ * D), Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Dᴴ D V]
    _ ≤ frobSq (Dᴴ * D) := frobSq_mul_partial _ V hV
    _ = _ := frobSq_gram D

private lemma trace_quadratic_bound (A : Matrix α γ ℂ) (R : Matrix γ γ ℂ) {B : ℝ}
    (hR : ∀ v : γ → ℂ, ‖∑ i, ∑ j, star (v i) * R i j * v j‖ ≤ B * ∑ i, ‖v i‖ ^ 2) :
    (A * R * Aᴴ).trace.re ≤ B * frobSq A := by
  rw [frobSq, Finset.mul_sum, Matrix.trace, Complex.re_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hv := hR (fun i => star (A a i))
  simp only [star_star, norm_star] at hv
  exact (Complex.re_le_norm _).trans hv

private lemma trace_pair_bound (J H : Matrix γ γ ℂ) :
    (J * H).trace.re ≤ Real.sqrt (frobSq J) * Real.sqrt (frobSq H) := by
  calc
    _ ≤ ∑ i, ∑ j, ‖J i j‖ * ‖H j i‖ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact (Complex.re_le_norm _).trans_eq (norm_mul _ _)
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (γ × γ))
        (fun p => ‖J p.1 p.2‖) (fun p => ‖H p.2 p.1‖)
      simp only [Fintype.sum_prod_type] at h
      rw [show (∑ i, ∑ j, ‖H j i‖ ^ 2) = frobSq H from Finset.sum_comm] at h
      exact h

theorem projectiveGramRotationSplit (D : Matrix α β ℂ) (E : Matrix β γ ℂ)
    (R J : Matrix γ γ ℂ) {B_R B_J : ℝ} (hsplit : Eᴴ * E = R + J)
    (hBR : 0 ≤ B_R)
    (hR : ∀ v : γ → ℂ, ‖∑ i, ∑ j, star (v i) * R i j * v j‖ ≤ B_R * ∑ i, ‖v i‖ ^ 2)
    (hBJ : 0 ≤ B_J) (hJ : frobSq J ≤ B_J ^ 2) :
    frobSq (D * E) ≤ B_R * frobSq D + B_J * Real.sqrt (frobSq (D * Dᴴ)) := by
  obtain ⟨V, T, hE, hT, hG, hV⟩ := finitePolarDecomposition E
  have hid : D * E * (D * E)ᴴ =
      D * V * R * (D * V)ᴴ + D * V * J * (D * V)ᴴ := by
    calc
      _ = D * V * (T * T) * (D * V)ᴴ := by
        rw [hE]
        simp only [Matrix.conjTranspose_mul, hT, Matrix.mul_assoc]
      _ = _ := by rw [hG, hsplit, Matrix.mul_add, Matrix.add_mul]
  rw [frobSq_trace (D * E), hid, Matrix.trace_add, Complex.add_re]
  refine add_le_add ?_ ?_
  · exact (trace_quadratic_bound (D * V) R hR).trans
      (mul_le_mul_of_nonneg_left (frobSq_mul_partial D V hV) hBR)
  · rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    exact (trace_pair_bound J ((D * V)ᴴ * (D * V))).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hBJ, hJ⟩)
        (Real.sqrt_le_sqrt (frobSq_compressed D V hV)) (Real.sqrt_nonneg _) hBJ)

end Matrices

def rotDisc (a b c d : ℤ) : ℤ :=
  (b ^ 2 + d ^ 2 - a ^ 2 - c ^ 2) ^ 2 + 4 * (a * b + c * d) ^ 2

theorem rotDisc_eq_zero_iff {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    rotDisc a b c d = 0 ↔
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
      (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) ∨
      (a = 0 ∧ b = -1 ∧ c = 1 ∧ d = 0) ∨
      (a = 0 ∧ b = 1 ∧ c = -1 ∧ d = 0) := by
  constructor
  · intro hz
    have hsq : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 = (2 : ℤ) ^ 2 := by
      calc
        _ = rotDisc a b c d + 4 * (a * d - b * c) ^ 2 := by
          unfold rotDisc
          ring
        _ = _ := by rw [hz, hdet] <;> norm_num
    have hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · have hn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by positivity
        linarith only [h, hn]
    have he : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by
      linear_combination hsum - 2 * hdet
    have ha : (a - d) ^ 2 = 0 := by
      linarith only [he, sq_nonneg (a - d), sq_nonneg (b + c)]
    have hb : (b + c) ^ 2 = 0 := by linarith only [he, ha]
    have had := sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hbc : b = -c := by
      have := sq_eq_zero_iff.mp hb
      omega
    subst d
    subst b
    have hac : a ^ 2 + c ^ 2 = 1 := by nlinarith only [hdet]
    have ha₁ : -1 ≤ a := by nlinarith only [hac, sq_nonneg (a + 1), sq_nonneg c]
    have ha₂ : a ≤ 1 := by nlinarith only [hac, sq_nonneg (a - 1), sq_nonneg c]
    have hc₁ : -1 ≤ c := by nlinarith only [hac, sq_nonneg (c + 1), sq_nonneg a]
    have hc₂ : c ≤ 1 := by nlinarith only [hac, sq_nonneg (c - 1), sq_nonneg a]
    interval_cases a <;> interval_cases c <;> (try norm_num at hac) <;> norm_num
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num [rotDisc]

theorem rotationGramSplit {β γ : Type*} [Fintype β] (E : Matrix β γ ℂ)
    (a b c d : γ → γ → ℤ) :
    Eᴴ * E =
      (Matrix.of fun i j =>
        if rotDisc (a i j) (b i j) (c i j) (d i j) = 0 then (Eᴴ * E) i j else 0) +
      (Matrix.of fun i j =>
        if rotDisc (a i j) (b i j) (c i j) (d i j) = 0 then 0 else (Eᴴ * E) i j) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma isotropic_second_ne_zero {k : Type*} [Field k] {x y : k}
    (h : x ^ 2 + y ^ 2 = 0) (hn : ¬ (x = 0 ∧ y = 0)) : y ≠ 0 := by
  intro hy
  have hx : x ^ 2 = 0 := by simpa [hy] using h
  exact hn ⟨sq_eq_zero_iff.mp hx, hy⟩

private lemma projective_field_elim {k : Type*} [Field k] (a b c d x y x' y' : k)
    (h : x ^ 2 + y ^ 2 = 0) (h' : x' ^ 2 + y' ^ 2 = 0)
    (hn : ¬ (x = 0 ∧ y = 0)) (hn' : ¬ (x' = 0 ∧ y' = 0))
    (hc : (a * x' + b * y') * y - (c * x' + d * y') * x = 0) :
    (b ^ 2 + d ^ 2 - a ^ 2 - c ^ 2) ^ 2 + 4 * (a * b + c * d) ^ 2 = 0 := by
  have hy := isotropic_second_ne_zero h hn
  have hy' := isotropic_second_ne_zero h' hn'
  let u := a * x' + b * y'
  let v := c * x' + d * y'
  have huv : u * y - v * x = 0 := hc
  have hi : u ^ 2 + v ^ 2 = 0 := by
    have he : (u ^ 2 + v ^ 2) * y ^ 2 = 0 := by
      linear_combination (u * y + v * x) * huv + v ^ 2 * h
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 hy)
  let A := b ^ 2 + d ^ 2 - a ^ 2 - c ^ 2
  let B := a * b + c * d
  have hl : A * y' + 2 * B * x' = 0 := by
    have he : (A * y' + 2 * B * x') * y' = 0 := by
      dsimp only [A, B]
      dsimp only [u, v] at hi
      linear_combination hi - (a ^ 2 + c ^ 2) * h'
    exact (mul_eq_zero.mp he).resolve_right hy'
  have hd : (A ^ 2 + 4 * B ^ 2) * y' ^ 2 = 0 := by
    linear_combination (A * y' - 2 * B * x') * hl + 4 * B ^ 2 * h'
  exact (mul_eq_zero.mp hd).resolve_right (pow_ne_zero 2 hy')

theorem prime_dvd_rotDisc {p : ℕ} (hp : p.Prime) {a b c d x y x' y' : ℤ}
    (_hdet : a * d - b * c = 1)
    (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) (h' : (p : ℤ) ∣ x' ^ 2 + y' ^ 2)
    (hn : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y))
    (hn' : ¬ ((p : ℤ) ∣ x' ∧ (p : ℤ) ∣ y'))
    (hc : (p : ℤ) ∣ (a * x' + b * y') * y - (c * x' + d * y') * x) :
    (p : ℤ) ∣ rotDisc a b c d := by
  letI : Fact p.Prime := ⟨hp⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h h' hn hn' hc ⊢
  unfold rotDisc
  push_cast at h h' hc ⊢
  exact projective_field_elim (a : ZMod p) b c d x y x' y' h h' hn hn' hc

theorem squarefree_dvd_rotDisc {q : ℕ} (hq : 0 < q) (hsq : Squarefree q)
    {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (hw : ∀ p : ℕ, p.Prime → p ∣ q → ∃ x y x' y' : ℤ,
      (p : ℤ) ∣ x ^ 2 + y ^ 2 ∧ (p : ℤ) ∣ x' ^ 2 + y' ^ 2 ∧
      ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) ∧ ¬ ((p : ℤ) ∣ x' ∧ (p : ℤ) ∣ y') ∧
      (p : ℤ) ∣ (a * x' + b * y') * y - (c * x' + d * y') * x) :
    (q : ℤ) ∣ rotDisc a b c d := by
  rw [Int.natCast_dvd]
  by_cases hz : (rotDisc a b c d).natAbs = 0
  · rw [hz]
    exact dvd_zero _
  rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hz]
  intro p hp
  obtain ⟨hpp, hpq⟩ := (Nat.mem_primeFactors_of_ne_zero hq.ne').mp hp
  obtain ⟨x, y, x', y', h, h', hn, hn', hc⟩ := hw p hpp hpq
  exact (Nat.mem_primeFactors_of_ne_zero hz).mpr
    ⟨hpp, Int.natCast_dvd.mp (prime_dvd_rotDisc hpp hdet h h' hn hn' hc)⟩

def stepInd (M L : ℕ) (x : ZMod M) : ℂ :=
  if x.val < L then 1 else 0

def stepFourier (M L : ℕ) (h : ZMod M) : ℂ :=
  (M : ℂ)⁻¹ * ∑ j ∈ Finset.range L,
    Complex.exp (2 * Real.pi * Complex.I * (-h).val / (M : ℂ)) ^ j

section Fourier

variable {M L : ℕ} [NeZero M]

private lemma char_norm (h : ZMod M) : ‖ZMod.stdAddChar h‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma stepFourier_char (L : ℕ) (h : ZMod M) :
    stepFourier M L h =
      (M : ℂ)⁻¹ * ∑ j ∈ Finset.range L, ZMod.stdAddChar (-h) ^ j := by
  simp only [stepFourier, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private lemma dft_stepInd (hL : L ≤ M) (h : ZMod M) :
    ZMod.dft (stepInd M L) h = ∑ j ∈ Finset.range L, ZMod.stdAddChar (-h) ^ j := by
  rw [ZMod.dft_apply]
  simp only [stepInd, smul_eq_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (x : ZMod M) _ => x.val) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · intro x _ y _ hxy
    exact ZMod.val_injective M hxy
  · intro j hj
    have hjL := Finset.mem_range.mp hj
    have hv := ZMod.val_natCast_of_lt (lt_of_lt_of_le hjL hL)
    refine ⟨(j : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv⟩
    rwa [hv]
  · intro x _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_neg]

private lemma stepFourier_inversion (hL : L ≤ M) (x : ZMod M) :
    stepInd M L x = ∑ h : ZMod M, stepFourier M L h * ZMod.stdAddChar (h * x) := by
  calc
    _ = ((ZMod.dft (N := M) (E := ℂ)).symm (ZMod.dft (stepInd M L))) x := by
      rw [LinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [smul_eq_mul, dft_stepInd hL, stepFourier_char]
      ring

theorem stepFourier_reconstruct (hL : L ≤ M) (x : ZMod M) :
    stepInd M L x = ∑ h : ZMod M, stepFourier M L h *
      Complex.exp ((2 * Real.pi * Complex.I * ((h.val * x.val : ℕ) : ℂ)) / (M : ℂ)) := by
  rw [stepFourier_inversion hL x]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ZMod.stdAddChar_apply, ← ZMod.toCircle_natCast (N := M) (h.val * x.val),
    Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private lemma stepFourier_zero_le (hL : L ≤ M) : ‖stepFourier M L 0‖ ≤ 1 := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [stepFourier_char, neg_zero, AddChar.map_zero_eq_one]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hm, mul_one]
  exact Nat.cast_le.mpr hL

private lemma char_chord_neg (h : ZMod M) :
    ‖ZMod.stdAddChar (-h) - 1‖ = ‖ZMod.stdAddChar h - 1‖ := by
  calc
    _ = ‖ZMod.stdAddChar (-h) * (1 - ZMod.stdAddChar h)‖ := by
      rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    _ = _ := by rw [norm_mul, char_norm, one_mul, norm_sub_rev]

private lemma char_chord_lower (h : ZMod M) (hh : 2 * h.val ≤ M) :
    4 * (h.val : ℝ) / (M : ℝ) ≤ ‖ZMod.stdAddChar h - 1‖ := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hv : 2 * (h.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast hh
  let u : ℝ := Real.pi * h.val / M
  have hu : 0 ≤ u := by
    dsimp only [u]
    positivity
  have hu' : u ≤ Real.pi / 2 := by
    dsimp only [u]
    apply (div_le_iff₀ hm).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]
  have he : ZMod.stdAddChar h = Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    dsimp only [u]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * u / 2 = u by ring,
    Real.norm_eq_abs]
  calc
    _ = 2 * (2 / Real.pi * u) := by
      dsimp only [u]
      field_simp [Real.pi_ne_zero, hm.ne'] <;> ring
    _ ≤ 2 * Real.sin u := mul_le_mul_of_nonneg_left (Real.mul_le_sin hu hu') (by norm_num)
    _ ≤ _ := le_abs_self _

private lemma stepFourier_chord (L : ℕ) (h : ZMod M) :
    ‖stepFourier M L h‖ * ‖ZMod.stdAddChar (-h) - 1‖ ≤ (M : ℝ)⁻¹ * 2 := by
  rw [← norm_mul, stepFourier_char, mul_assoc, geom_sum_mul, norm_mul, norm_inv,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ‖ZMod.stdAddChar (-h) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, char_norm, one_pow, norm_one] <;> norm_num

private lemma chord_to_inv {t : ℝ} (ht : 0 ≤ t) (k : ZMod M) (hk : k ≠ 0)
    (hhalf : 2 * k.val ≤ M) (hb : t * ‖ZMod.stdAddChar k - 1‖ ≤ (M : ℝ)⁻¹ * 2) :
    t ≤ (k.val : ℝ)⁻¹ / 2 := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hv : 0 < (k.val : ℝ) := Nat.cast_pos.mpr (ZMod.val_pos.mpr hk)
  have h := (mul_le_mul_of_nonneg_left (char_chord_lower k hhalf) ht).trans hb
  rw [← mul_div_assoc, div_le_iff₀ hm, inv_mul_eq_div, div_mul_cancel₀ _ hm.ne'] at h
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← one_div, le_div_iff₀ hv]
  nlinarith only [h]

private lemma stepFourier_pointwise (hL : L ≤ M) (h : ZMod M) :
    ‖stepFourier M L h‖ ≤ (if h = 0 then (1 : ℝ) else 0) +
      ((h.val : ℝ)⁻¹ + ((-h).val : ℝ)⁻¹) / 2 := by
  by_cases hh : h = 0
  · subst h
    simpa using stepFourier_zero_le hL
  rw [if_neg hh, zero_add]
  have hb := stepFourier_chord L h
  by_cases hs : 2 * h.val ≤ M
  · rw [char_chord_neg] at hb
    have hu := chord_to_inv (norm_nonneg _) h hh hs hb
    have hn : 0 ≤ ((-h).val : ℝ)⁻¹ := by positivity
    linarith only [hu, hn]
  · have hn : 2 * (-h).val ≤ M := by
      rw [ZMod.neg_val, if_neg hh]
      omega
    have hu := chord_to_inv (norm_nonneg _) (-h) (neg_ne_zero.mpr hh) hn hb
    have hv : 0 ≤ (h.val : ℝ)⁻¹ := by positivity
    linarith only [hu, hv]

private lemma sum_val_inv_le (M : ℕ) [NeZero M] :
    (∑ h : ZMod M, (h.val : ℝ)⁻¹) ≤ 1 + Real.log (M : ℝ) := by
  calc
    _ = ∑ j ∈ Finset.range M, (j : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun (h : ZMod M) _ => h.val) ?_ ?_ ?_ ?_
      · intro h _
        exact Finset.mem_range.mpr (ZMod.val_lt h)
      · intro x _ y _ hxy
        exact ZMod.val_injective M hxy
      · intro j hj
        exact ⟨(j : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
      · intro h _
        rfl
    _ ≤ ∑ j ∈ Finset.range (M + 1), (j : ℝ)⁻¹ := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)
    _ = (harmonic M : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_zero,
        inv_zero, add_zero]
    _ ≤ _ := harmonic_le_one_add_log M

theorem stepFourier_l1 (hL : L ≤ M) :
    (∑ h : ZMod M, ‖stepFourier M L h‖) ≤ 3 + Real.log (M : ℝ) := by
  have hneg : (∑ h : ZMod M, ((-h).val : ℝ)⁻¹) = ∑ h : ZMod M, (h.val : ℝ)⁻¹ :=
    Equiv.sum_comp (Equiv.neg (ZMod M)) (fun h => (h.val : ℝ)⁻¹)
  have hone : (∑ h : ZMod M, if h = 0 then (1 : ℝ) else 0) = 1 :=
    Fintype.sum_ite_eq' (0 : ZMod M) (fun _ => (1 : ℝ))
  calc
    _ ≤ ∑ h : ZMod M, ((if h = 0 then (1 : ℝ) else 0) +
        ((h.val : ℝ)⁻¹ + ((-h).val : ℝ)⁻¹) / 2) :=
      Finset.sum_le_sum fun h _ => stepFourier_pointwise hL h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, hone, ← Finset.sum_div, Finset.sum_add_distrib, hneg]
      linarith only [sum_val_inv_le M]

variable {ι₁ ι₂ : Type*} {K : ℕ}

private lemma rank_step_fourier (hM : 2 * K < M) (hL : L ≤ M)
    (r₁ : ι₁ → ℕ) (r₂ : ι₂ → ℕ) (hr₁ : ∀ i, r₁ i < K) (hr₂ : ∀ j, r₂ j < K) :
    ∃ (c : ZMod M → ℂ) (ψ φ : ZMod M → ℕ → ℂ),
      (∀ h n, ‖ψ h n‖ = 1) ∧ (∀ h n, ‖φ h n‖ = 1) ∧
      (∑ h, ‖c h‖) ≤ 3 + Real.log (M : ℝ) ∧
      ∀ i j, (if K + r₁ i - r₂ j < L then (1 : ℂ) else 0) =
        ∑ h, c h * ψ h (r₁ i) * φ h (r₂ j) := by
  refine ⟨stepFourier M L, (fun h n => ZMod.stdAddChar (h * ((K : ZMod M) + (n : ZMod M)))),
    (fun h n => ZMod.stdAddChar (-(h * (n : ZMod M)))),
    fun _ _ => char_norm _, fun _ _ => char_norm _, stepFourier_l1 hL, ?_⟩
  intro i j
  have hi := hr₁ i
  have hj := hr₂ j
  have hs : r₂ j ≤ K + r₁ i := by omega
  have ht : K + r₁ i - r₂ j < M := by omega
  have he := stepFourier_inversion hL ((K + r₁ i - r₂ j : ℕ) : ZMod M)
  rw [stepInd, ZMod.val_natCast_of_lt ht] at he
  refine he.trans (Finset.sum_congr rfl fun h _ => ?_)
  rw [Nat.cast_sub hs, Nat.cast_add, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
    mul_assoc]

theorem rank_lt_fourier (hM : 2 * K < M) (r₁ : ι₁ → ℕ) (r₂ : ι₂ → ℕ)
    (hr₁ : ∀ i, r₁ i < K) (hr₂ : ∀ j, r₂ j < K) :
    ∃ (c : ZMod M → ℂ) (ψ φ : ZMod M → ℕ → ℂ),
      (∀ h n, ‖ψ h n‖ = 1) ∧ (∀ h n, ‖φ h n‖ = 1) ∧
      (∑ h, ‖c h‖) ≤ 3 + Real.log (M : ℝ) ∧
      ∀ i j, (if r₁ i < r₂ j then (1 : ℂ) else 0) =
        ∑ h, c h * ψ h (r₁ i) * φ h (r₂ j) := by
  obtain ⟨c, ψ, φ, hψ, hφ, hc, he⟩ :=
    rank_step_fourier (L := K) hM (by omega) r₁ r₂ hr₁ hr₂
  refine ⟨c, ψ, φ, hψ, hφ, hc, ?_⟩
  intro i j
  have hj := hr₂ j
  have hp : K + r₁ i - r₂ j < K ↔ r₁ i < r₂ j := by omega
  simpa only [hp] using he i j

theorem rank_le_fourier (hM : 2 * K < M) (r₁ : ι₁ → ℕ) (r₂ : ι₂ → ℕ)
    (hr₁ : ∀ i, r₁ i < K) (hr₂ : ∀ j, r₂ j < K) :
    ∃ (c : ZMod M → ℂ) (ψ φ : ZMod M → ℕ → ℂ),
      (∀ h n, ‖ψ h n‖ = 1) ∧ (∀ h n, ‖φ h n‖ = 1) ∧
      (∑ h, ‖c h‖) ≤ 3 + Real.log (M : ℝ) ∧
      ∀ i j, (if r₁ i ≤ r₂ j then (1 : ℂ) else 0) =
        ∑ h, c h * ψ h (r₁ i) * φ h (r₂ j) := by
  obtain ⟨c, ψ, φ, hψ, hφ, hc, he⟩ :=
    rank_step_fourier (L := K + 1) hM (by omega) r₁ r₂ hr₁ hr₂
  refine ⟨c, ψ, φ, hψ, hφ, hc, ?_⟩
  intro i j
  have hp : K + r₁ i - r₂ j < K + 1 ↔ r₁ i ≤ r₂ j := by omega
  simpa only [hp] using he i j

end Fourier

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes

end
