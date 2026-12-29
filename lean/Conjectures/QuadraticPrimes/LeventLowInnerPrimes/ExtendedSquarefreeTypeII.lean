import Mathlib
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.PolarGramSplit
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.CorrelationReference
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.FareyPositiveFactorization

noncomputable section

open scoped Matrix Classical

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 3 Module 7: Extended squarefree Type II assembly (R4 Section 2.2, 4, Theorem 1).
  Assembles the polar-Gram rotation split (PolarGramSplit), autocorrelation multiplicity
  reduction (R4 Eq. (19), (33)), Cauchy-Schwarz passage from L2 matrix norm to bilinear sum,
  and cyclic Fourier rank-comparison separation (Referee Minor #2 and Minor #4).
  Ready to plug directly into Lemma 2 from PairOrbitSpectral once compiled.
-/

/-! ### 1. Autocorrelation multiplicity reduction for ||D D*||_F^2 (R4 Eq. (19), (33)) -/

/-- If (D * D^H)_{delta, delta'} = Q^2 * C(rel(delta, delta')) and every g in G_set has at most
    mult(g) pairs (delta, delta') mapping to it, then
    frobSq (D * D^H) <= Q^4 * sum_{g in G_set} mult(g) * |C(g)|^2. -/
theorem frobSq_gram_le_multiplicity_sum
    {α β Γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq Γ]
    (D : Matrix α β ℂ) (Q : ℝ) (rel : α → α → Γ) (C : Γ → ℂ)
    (G_set : Finset Γ) (mult : Γ → ℝ)
    (hmap : ∀ δ δ' : α, rel δ δ' ∈ G_set)
    (hDD : ∀ δ δ' : α, (D * Dᴴ) δ δ' = ((Q ^ 2 : ℝ) : ℂ) * C (rel δ δ'))
    (hmult : ∀ g ∈ G_set,
      ((((Finset.univ : Finset (α × α)).filter (fun p => rel p.1 p.2 = g)).card : ℝ)) ≤ mult g) :
    frobSq (D * Dᴴ) ≤ Q ^ 4 * ∑ g ∈ G_set, mult g * ‖C g‖ ^ 2 := by
  have h1 : frobSq (D * Dᴴ) = ∑ p : α × α, Q ^ 4 * ‖C (rel p.1 p.2)‖ ^ 2 := by
    unfold frobSq
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro δ _
    apply Finset.sum_congr rfl
    intro δ' _
    rw [hDD δ δ', norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg Q)]
    ring
  rw [h1, ← Finset.mul_sum]
  have hfiber :
      (∑ p : α × α, ‖C (rel p.1 p.2)‖ ^ 2)
        = ∑ g ∈ G_set,
            (((Finset.univ : Finset (α × α)).filter (fun p => rel p.1 p.2 = g)).card : ℝ)
              * ‖C g‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun p _ => hmap p.1 p.2)
          (fun p : α × α => ‖C (rel p.1 p.2)‖ ^ 2)]
    apply Finset.sum_congr rfl
    intro g _
    have hcongr : (∑ p ∈ (Finset.univ : Finset (α × α)).filter (fun p => rel p.1 p.2 = g),
        ‖C (rel p.1 p.2)‖ ^ 2)
        = ∑ _p ∈ (Finset.univ : Finset (α × α)).filter (fun p => rel p.1 p.2 = g),
            ‖C g‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hsum_le :
      (∑ p : α × α, ‖C (rel p.1 p.2)‖ ^ 2) ≤ ∑ g ∈ G_set, mult g * ‖C g‖ ^ 2 := by
    rw [hfiber]
    apply Finset.sum_le_sum
    intro g hg
    exact mul_le_mul_of_nonneg_right (hmult g hg) (sq_nonneg _)
  have hQ4 : 0 ≤ Q ^ 4 := by positivity
  exact mul_le_mul_of_nonneg_left hsum_le hQ4

/-! ### 2. Balanced-layer assembly combining PolarGramSplit with autocorrelation bound (R4 Eq. (17)+(33)) -/

/-- Combined balanced-layer Frobenius estimate (R4 Eq. (17) + Eq. (33)):
    given E^H E = R + J with Schur row/col bound B_R on R and Frobenius bound B_J on J,
    and autocorrelation multiplicity bound Q^4 * S_autocorr on frobSq (D * D^H), we obtain
    frobSq (D * E) <= B_R * frobSq D + B_J * Q^2 * sqrt(S_autocorr). -/
theorem balanced_layer_frobSq_le
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (D : Matrix α β ℂ) (E : Matrix β γ ℂ) (R J : Matrix γ γ ℂ)
    {B_R B_J Q S_auto : ℝ}
    (hsplit : Eᴴ * E = R + J)
    (hBR : 0 ≤ B_R)
    (hrow : ∀ i, (∑ j, ‖R i j‖) ≤ B_R)
    (hcol : ∀ j, (∑ i, ‖R i j‖) ≤ B_R)
    (hBJ : 0 ≤ B_J) (hJ : frobSq J ≤ B_J ^ 2)
    (hQ : 0 ≤ Q) (hS : 0 ≤ S_auto)
    (hDD : frobSq (D * Dᴴ) ≤ Q ^ 4 * S_auto) :
    frobSq (D * E) ≤ B_R * frobSq D + B_J * Q ^ 2 * Real.sqrt S_auto := by
  have hpol := projectiveGramRotationSplit D E R J hsplit hBR
    (fun v => schurTest R hBR hrow hcol v) hBJ hJ
  have hsqrt : Real.sqrt (frobSq (D * Dᴴ)) ≤ Q ^ 2 * Real.sqrt S_auto := by
    calc Real.sqrt (frobSq (D * Dᴴ))
        ≤ Real.sqrt (Q ^ 4 * S_auto) := Real.sqrt_le_sqrt hDD
      _ = Real.sqrt ((Q ^ 2) ^ 2 * S_auto) := by ring_nf
      _ = Real.sqrt ((Q ^ 2) ^ 2) * Real.sqrt S_auto := Real.sqrt_mul (sq_nonneg _) S_auto
      _ = Q ^ 2 * Real.sqrt S_auto := by rw [Real.sqrt_sq (sq_nonneg Q)]
  have hmul : B_J * Real.sqrt (frobSq (D * Dᴴ)) ≤ B_J * (Q ^ 2 * Real.sqrt S_auto) :=
    mul_le_mul_of_nonneg_left hsqrt hBJ
  linarith

/-! ### 3. Cauchy-Schwarz passage from L2 norm bound to linear sum (R4 Eq. (9) -> Theorem 1) -/

/-- General Cauchy-Schwarz bound for a complex weighted sum over a finite set. -/
theorem norm_weighted_sum_le_sqrt_mul_sqrt {ι : Type*}
    (S : Finset ι) (α L : ι → ℂ) :
    ‖∑ i ∈ S, α i * L i‖ ≤
      Real.sqrt (∑ i ∈ S, ‖α i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖L i‖ ^ 2) := by
  calc ‖∑ i ∈ S, α i * L i‖
      ≤ ∑ i ∈ S, ‖α i * L i‖ := norm_sum_le _ _
    _ = ∑ i ∈ S, ‖α i‖ * ‖L i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        exact norm_mul _ _
    _ ≤ Real.sqrt (∑ i ∈ S, ‖α i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖L i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt S (fun i => ‖α i‖) (fun i => ‖L i‖)

/-- Unit-bounded coefficient specialization: if |alpha_i| <= B_a on S and sum |L_i|^2 <= B_L2,
    then |sum_{i in S} alpha_i * L_i| <= B_a * sqrt(|S|) * sqrt(B_L2). -/
theorem norm_weighted_sum_le_of_l2_bound {ι : Type*}
    (S : Finset ι) (α L : ι → ℂ) {B_a B_L2 : ℝ}
    (hBa : 0 ≤ B_a) (hα : ∀ i ∈ S, ‖α i‖ ≤ B_a)
    (hL2 : (∑ i ∈ S, ‖L i‖ ^ 2) ≤ B_L2) :
    ‖∑ i ∈ S, α i * L i‖ ≤ B_a * Real.sqrt (S.card : ℝ) * Real.sqrt B_L2 := by
  have h1 := norm_weighted_sum_le_sqrt_mul_sqrt S α L
  have hα2 : (∑ i ∈ S, ‖α i‖ ^ 2) ≤ (S.card : ℝ) * B_a ^ 2 := by
    calc (∑ i ∈ S, ‖α i‖ ^ 2)
        ≤ ∑ _i ∈ S, B_a ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hni := hα i hi
          nlinarith [norm_nonneg (α i)]
      _ = (S.card : ℝ) * B_a ^ 2 := by simp
  have hsq1 : Real.sqrt (∑ i ∈ S, ‖α i‖ ^ 2) ≤ B_a * Real.sqrt (S.card : ℝ) := by
    calc Real.sqrt (∑ i ∈ S, ‖α i‖ ^ 2)
        ≤ Real.sqrt ((S.card : ℝ) * B_a ^ 2) := Real.sqrt_le_sqrt hα2
      _ = Real.sqrt (S.card : ℝ) * Real.sqrt (B_a ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = B_a * Real.sqrt (S.card : ℝ) := by rw [Real.sqrt_sq hBa, mul_comm]
  have hsq2 : Real.sqrt (∑ i ∈ S, ‖L i‖ ^ 2) ≤ Real.sqrt B_L2 := Real.sqrt_le_sqrt hL2
  exact h1.trans (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (mul_nonneg hBa (Real.sqrt_nonneg _)))

/-! ### 4. Rank-comparison Fourier separation for bilinear sums (Referee Minor #2 & #4) -/

/-- Strict rank-comparison (<) separation for bilinear sums:
    if every twisted bilinear sum (with unimodular twists on both sides) has norm <= E_0,
    then inserting the indicator 1_{r1(i) < r2(j)} multiplies the bound by at most 3 + log M. -/
theorem bilinear_rank_lt_separation {ι₁ ι₂ : Type*} {M K : ℕ} [NeZero M]
    (hM : 2 * K < M)
    (I₁ : Finset ι₁) (I₂ : Finset ι₂)
    (r₁ : ι₁ → ℕ) (r₂ : ι₂ → ℕ) (hr₁ : ∀ i, r₁ i < K) (hr₂ : ∀ j, r₂ j < K)
    (K_ker : ι₁ → ι₂ → ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (htwist : ∀ (u : ι₁ → ℂ) (v : ι₂ → ℂ),
      (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ‖∑ i ∈ I₁, ∑ j ∈ I₂, u i * v j * K_ker i j‖ ≤ E₀) :
    ‖∑ i ∈ I₁, ∑ j ∈ I₂, (if r₁ i < r₂ j then (1 : ℂ) else 0) * K_ker i j‖ ≤
      (3 + Real.log (M : ℝ)) * E₀ := by
  obtain ⟨c, ψ, φ, hψ, hφ, hc, hrep⟩ := rank_lt_fourier (M := M) hM r₁ r₂ hr₁ hr₂
  have hrew :
      (∑ i ∈ I₁, ∑ j ∈ I₂, (if r₁ i < r₂ j then (1 : ℂ) else 0) * K_ker i j)
        = ∑ h : ZMod M, c h * (∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) := by
    have hstep1 :
        (∑ i ∈ I₁, ∑ j ∈ I₂, (if r₁ i < r₂ j then (1 : ℂ) else 0) * K_ker i j)
          = ∑ i ∈ I₁, ∑ j ∈ I₂, ∑ h : ZMod M, c h * (ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hrep i j, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      ring
    rw [hstep1]
    calc (∑ i ∈ I₁, ∑ j ∈ I₂, ∑ h : ZMod M, c h * (ψ h (r₁ i) * φ h (r₂ j) * K_ker i j))
        = ∑ i ∈ I₁, ∑ h : ZMod M, ∑ j ∈ I₂, c h * (ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ h : ZMod M, ∑ i ∈ I₁, ∑ j ∈ I₂, c h * (ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) :=
          Finset.sum_comm
      _ = ∑ h : ZMod M, c h * (∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) := by
          apply Finset.sum_congr rfl
          intro h _
          simp_rw [Finset.mul_sum]
  rw [hrew]
  calc ‖∑ h : ZMod M, c h * (∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j)‖
      ≤ ∑ h : ZMod M, ‖c h * (∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j)‖ :=
        norm_sum_le _ _
    _ = ∑ h : ZMod M, ‖c h‖ * ‖∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j‖ := by
        apply Finset.sum_congr rfl
        intro h _
        exact norm_mul _ _
    _ ≤ ∑ h : ZMod M, ‖c h‖ * E₀ := by
        apply Finset.sum_le_sum
        intro h _
        exact mul_le_mul_of_nonneg_left
          (htwist (fun i => ψ h (r₁ i)) (fun j => φ h (r₂ j))
            (fun i => hψ h (r₁ i)) (fun j => hφ h (r₂ j)))
          (norm_nonneg _)
    _ = (∑ h : ZMod M, ‖c h‖) * E₀ := by rw [← Finset.sum_mul]
    _ ≤ (3 + Real.log (M : ℝ)) * E₀ := mul_le_mul_of_nonneg_right hc hE₀

/-- Non-strict rank-comparison (<=) separation for bilinear sums (Referee Minor #4). -/
theorem bilinear_rank_le_separation {ι₁ ι₂ : Type*} {M K : ℕ} [NeZero M]
    (hM : 2 * K < M)
    (I₁ : Finset ι₁) (I₂ : Finset ι₂)
    (r₁ : ι₁ → ℕ) (r₂ : ι₂ → ℕ) (hr₁ : ∀ i, r₁ i < K) (hr₂ : ∀ j, r₂ j < K)
    (K_ker : ι₁ → ι₂ → ℂ) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (htwist : ∀ (u : ι₁ → ℂ) (v : ι₂ → ℂ),
      (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ‖∑ i ∈ I₁, ∑ j ∈ I₂, u i * v j * K_ker i j‖ ≤ E₀) :
    ‖∑ i ∈ I₁, ∑ j ∈ I₂, (if r₁ i ≤ r₂ j then (1 : ℂ) else 0) * K_ker i j‖ ≤
      (3 + Real.log (M : ℝ)) * E₀ := by
  obtain ⟨c, ψ, φ, hψ, hφ, hc, hrep⟩ := rank_le_fourier (M := M) hM r₁ r₂ hr₁ hr₂
  have hrew :
      (∑ i ∈ I₁, ∑ j ∈ I₂, (if r₁ i ≤ r₂ j then (1 : ℂ) else 0) * K_ker i j)
        = ∑ h : ZMod M, c h * (∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) := by
    have hstep1 :
        (∑ i ∈ I₁, ∑ j ∈ I₂, (if r₁ i ≤ r₂ j then (1 : ℂ) else 0) * K_ker i j)
          = ∑ i ∈ I₁, ∑ j ∈ I₂, ∑ h : ZMod M, c h * (ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hrep i j, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      ring
    rw [hstep1]
    calc (∑ i ∈ I₁, ∑ j ∈ I₂, ∑ h : ZMod M, c h * (ψ h (r₁ i) * φ h (r₂ j) * K_ker i j))
        = ∑ i ∈ I₁, ∑ h : ZMod M, ∑ j ∈ I₂, c h * (ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ h : ZMod M, ∑ i ∈ I₁, ∑ j ∈ I₂, c h * (ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) :=
          Finset.sum_comm
      _ = ∑ h : ZMod M, c h * (∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j) := by
          apply Finset.sum_congr rfl
          intro h _
          simp_rw [Finset.mul_sum]
  rw [hrew]
  calc ‖∑ h : ZMod M, c h * (∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j)‖
      ≤ ∑ h : ZMod M, ‖c h * (∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j)‖ :=
        norm_sum_le _ _
    _ = ∑ h : ZMod M, ‖c h‖ * ‖∑ i ∈ I₁, ∑ j ∈ I₂, ψ h (r₁ i) * φ h (r₂ j) * K_ker i j‖ := by
        apply Finset.sum_congr rfl
        intro h _
        exact norm_mul _ _
    _ ≤ ∑ h : ZMod M, ‖c h‖ * E₀ := by
        apply Finset.sum_le_sum
        intro h _
        exact mul_le_mul_of_nonneg_left
          (htwist (fun i => ψ h (r₁ i)) (fun j => φ h (r₂ j))
            (fun i => hψ h (r₁ i)) (fun j => hφ h (r₂ j)))
          (norm_nonneg _)
    _ = (∑ h : ZMod M, ‖c h‖) * E₀ := by rw [← Finset.sum_mul]
    _ ≤ (3 + Real.log (M : ℝ)) * E₀ := mul_le_mul_of_nonneg_right hc hE₀

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
