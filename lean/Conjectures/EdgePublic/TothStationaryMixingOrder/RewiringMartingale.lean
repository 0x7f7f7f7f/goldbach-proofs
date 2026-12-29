import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1
import Conjectures.EdgePublic.TothStationaryMixingOrder.PermCycles
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling
import Conjectures.EdgePublic.TothStationaryMixingOrder.SemigroupAndLower

open scoped BigOperators
open Filter

noncomputable section

namespace TothMixing

/-! ### Section 6: Rewiring operator `H_Nk`, centrality, Efron-Stein on `G k`, and deletion invariance -/

def embed {k N : ℕ} (x : Fin k ↪ Fin N) (σ : G k) : G N :=
  Equiv.Perm.extendDomain σ (Equiv.ofInjective x x.injective)

lemma embed_apply_image {k N : ℕ} (x : Fin k ↪ Fin N) (σ : G k) (i : Fin k) :
    embed x σ (x i) = x (σ i) := by
  unfold embed
  have h := Equiv.Perm.extendDomain_apply_image σ (Equiv.ofInjective x x.injective) i
  simpa [Equiv.ofInjective_apply] using h

lemma embed_apply_not_mem {k N : ℕ} (x : Fin k ↪ Fin N) (σ : G k) {a : Fin N}
    (ha : a ∉ Set.range x) : embed x σ a = a :=
  Equiv.Perm.extendDomain_apply_not_subtype σ (Equiv.ofInjective x x.injective) ha

lemma embed_mul {k N : ℕ} (x : Fin k ↪ Fin N) (σ τ : G k) :
    embed x (σ * τ) = embed x σ * embed x τ := by
  ext a
  by_cases ha : a ∈ Set.range x
  · obtain ⟨i, rfl⟩ := ha
    simp [Equiv.Perm.mul_apply, embed_apply_image]
  · simp [Equiv.Perm.mul_apply, embed_apply_not_mem x _ ha]

lemma embed_one {k N : ℕ} (x : Fin k ↪ Fin N) : embed x 1 = 1 := by
  ext a
  by_cases ha : a ∈ Set.range x
  · obtain ⟨i, rfl⟩ := ha; simp [embed_apply_image]
  · simp [embed_apply_not_mem x _ ha]

lemma embed_inv {k N : ℕ} (x : Fin k ↪ Fin N) (σ : G k) : embed x σ⁻¹ = (embed x σ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← embed_mul, inv_mul_cancel, embed_one]

lemma embed_swap {k N : ℕ} (x : Fin k ↪ Fin N) (i j : Fin k) :
    embed x (Equiv.swap i j) = Equiv.swap (x i) (x j) := by
  refine Equiv.ext fun a => ?_
  by_cases ha : a ∈ Set.range x
  · obtain ⟨m, rfl⟩ := ha
    rw [embed_apply_image]
    by_cases hmi : m = i
    · subst hmi; simp
    · by_cases hmj : m = j
      · subst hmj; simp [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hmi hmj,
          Equiv.swap_apply_of_ne_of_ne (x.injective.ne hmi) (x.injective.ne hmj)]
  · rw [embed_apply_not_mem x _ ha]
    have h1 : a ≠ x i := fun h => ha ⟨i, h.symm⟩
    have h2 : a ≠ x j := fun h => ha ⟨j, h.symm⟩
    exact (Equiv.swap_apply_of_ne_of_ne h1 h2).symm

lemma embed_conj {k N : ℕ} (τ : G N) (x : Fin k ↪ Fin N) (σ : G k) :
    τ * embed x σ * τ⁻¹ = embed (x.trans τ.toEmbedding) σ := by
  refine Equiv.ext fun a => ?_
  by_cases ha : τ⁻¹ a ∈ Set.range x
  · obtain ⟨i, hi⟩ := ha
    have ha_eq : a = τ (x i) := by rw [hi]; simp
    rw [ha_eq]
    have h1 : (x.trans τ.toEmbedding) i = τ (x i) := rfl
    conv_rhs => rw [← h1, embed_apply_image]
    change τ (embed x σ (τ⁻¹ (τ (x i)))) = τ (x (σ i))
    have hinv : τ⁻¹ (τ (x i)) = x i := τ.symm_apply_apply (x i)
    rw [hinv, embed_apply_image]
  · have ha' : a ∉ Set.range (x.trans τ.toEmbedding) := fun ⟨i, hi⟩ =>
      ha ⟨i, by have : τ (x i) = a := hi; rw [← this]; simp⟩
    rw [embed_apply_not_mem _ _ ha']
    change τ (embed x σ (τ⁻¹ a)) = a
    rw [embed_apply_not_mem x σ ha]
    exact τ.apply_symm_apply a

lemma embed_injective {k N : ℕ} (x : Fin k ↪ Fin N) : Function.Injective (embed x) := by
  intro σ τ h
  refine Equiv.ext fun i => ?_
  have hi := congrArg (fun ρ : G N => ρ (x i)) h
  rw [embed_apply_image, embed_apply_image] at hi
  exact x.injective hi

/-! Uniform `k`-point rewiring kernel `H_Nk` -/

def H_Nk_fixed {k N : ℕ} (x : Fin k ↪ Fin N) (F : G N → ℝ) (π : G N) : ℝ :=
  ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, F (π * embed x σ)

def H_Nk {N : ℕ} (k : ℕ) (F : G N → ℝ) (π : G N) : ℝ :=
  ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ x : Fin k ↪ Fin N, H_Nk_fixed x F π

lemma card_emb_pos {k N : ℕ} (hkN : k ≤ N) : 0 < Fintype.card (Fin k ↪ Fin N) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact Nat.descFactorial_pos.mpr hkN

lemma H_Nk_fixed_inv_right {k N : ℕ} (x : Fin k ↪ Fin N) (F : G N → ℝ) (π : G N) (τ : G k) :
    H_Nk_fixed x F (π * embed x τ) = H_Nk_fixed x F π := by
  unfold H_Nk_fixed; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp [mul_assoc, ← embed_mul]

lemma H_Nk_fixed_idem {k N : ℕ} (x : Fin k ↪ Fin N) (F : G N → ℝ) :
    H_Nk_fixed x (H_Nk_fixed x F) = H_Nk_fixed x F := by
  funext π
  change ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, H_Nk_fixed x F (π * embed x σ) = H_Nk_fixed x F π
  simp_rw [H_Nk_fixed_inv_right]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

lemma H_Nk_fixed_selfAdj {k N : ℕ} (x : Fin k ↪ Fin N) (F H' : G N → ℝ) :
    innerN F (H_Nk_fixed x H') = innerN (H_Nk_fixed x F) H' := by
  simp only [innerN, H_Nk_fixed, EN]
  have h1 : ∑ π : G N, F π * (((k.factorial : ℝ)⁻¹) * ∑ σ : G k, H' (π * embed x σ)) =
      ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, ∑ π : G N, F π * H' (π * embed x σ) := by
    have h1a : ∀ π : G N, F π * (((k.factorial : ℝ)⁻¹) * ∑ σ : G k, H' (π * embed x σ)) =
        ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, F π * H' (π * embed x σ) := fun π => by
      rw [← mul_assoc, mul_comm (F π), mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun π _ => h1a π, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  have h2 : ∑ π : G N, (((k.factorial : ℝ)⁻¹) * ∑ σ : G k, F (π * embed x σ)) * H' π =
      ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, ∑ π : G N, F (π * embed x σ) * H' π := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  rw [h1, h2]; congr 2
  refine Fintype.sum_equiv (Equiv.inv (G k)) _ _ fun σ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight (embed x σ)) _ _ fun π => ?_
  simp [embed_inv, mul_assoc]

lemma H_Nk_fixed_dirichlet {k N : ℕ} (x : Fin k ↪ Fin N) (F : G N → ℝ) :
    innerN F (fun π => F π - H_Nk_fixed x F π) =
      EN (fun π => ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, (F (π * embed x σ) - H_Nk_fixed x F π) ^ 2) := by
  have h1 : innerN F (fun π => F π - H_Nk_fixed x F π) =
      innerN (fun π => F π - H_Nk_fixed x F π) (fun π => F π - H_Nk_fixed x F π) := by
    rw [innerN_sub_left, innerN_sub_right, innerN_sub_right, ← H_Nk_fixed_selfAdj x F F,
      ← H_Nk_fixed_selfAdj x F (H_Nk_fixed x F), H_Nk_fixed_idem]; ring
  rw [h1]
  have h2 : EN (fun π => ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, (F (π * embed x σ) - H_Nk_fixed x F π) ^ 2) =
      ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, EN (fun π => (F (π * embed x σ) - H_Nk_fixed x F (π * embed x σ)) ^ 2) := by
    simp_rw [H_Nk_fixed_inv_right]
    simp only [EN, ← Finset.mul_sum]
    rw [Finset.sum_comm]; ring
  rw [h2]
  have h3 : ∀ σ : G k, EN (fun π => (F (π * embed x σ) - H_Nk_fixed x F (π * embed x σ)) ^ 2) =
      EN (fun π => (F π - H_Nk_fixed x F π) ^ 2) := fun σ =>
    EN_mul_right (embed x σ) (fun π => (F π - H_Nk_fixed x F π) ^ 2)
  simp_rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero k))]
  simp only [innerN, sq]

lemma H_Nk_add {N : ℕ} (k : ℕ) (F H' : G N → ℝ) :
    H_Nk k (fun π => F π + H' π) = fun π => H_Nk k F π + H_Nk k H' π := by
  funext π; simp [H_Nk, H_Nk_fixed, Finset.sum_add_distrib, mul_add]

lemma H_Nk_smul {N : ℕ} (k : ℕ) (c : ℝ) (F : G N → ℝ) :
    H_Nk k (fun π => c * F π) = fun π => c * H_Nk k F π := by
  funext π; simp only [H_Nk, H_Nk_fixed, ← Finset.mul_sum]; ring

lemma H_Nk_sub {N : ℕ} (k : ℕ) (F H' : G N → ℝ) :
    H_Nk k (fun π => F π - H' π) = fun π => H_Nk k F π - H_Nk k H' π := by
  funext π; simp [H_Nk, H_Nk_fixed, Finset.sum_sub_distrib, mul_sub]

lemma H_Nk_const {N k : ℕ} (hkN : k ≤ N) (c : ℝ) : H_Nk k (fun _ : G N => c) = fun _ => c := by
  funext π
  have hc : (Fintype.card (Fin k ↪ Fin N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_emb_pos hkN).ne'
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [H_Nk, H_Nk_fixed, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hf, inv_mul_cancel_left₀ hc]

lemma H_Nk_comm_mul_right {N k : ℕ} (τ : G N) (F : G N → ℝ) (π : G N) :
    H_Nk k (fun ρ => F (ρ * τ)) π = H_Nk k F (π * τ) := by
  unfold H_Nk H_Nk_fixed
  congr 1
  let e : (Fin k ↪ Fin N) ≃ (Fin k ↪ Fin N) :=
    { toFun := fun x => x.trans τ.symm.toEmbedding
      invFun := fun x => x.trans τ.toEmbedding
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
  have hconj := embed_conj τ (e x) σ
  have heq : (e x).trans τ.toEmbedding = x := e.left_inv x
  rw [heq] at hconj
  have hmul : π * embed x σ * τ = π * τ * embed (e x) σ := by
    rw [← hconj]; group
  dsimp only; rw [hmul]

lemma H_Nk_comm_KN {N : ℕ} (k : ℕ) (F : G N → ℝ) : H_Nk k (KN F) = KN (H_Nk k F) := by
  funext π
  change H_Nk k (fun ρ => ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, F (ρ * Equiv.swap a b)) π =
    ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, H_Nk k F (π * Equiv.swap a b)
  rw [H_Nk_smul]
  have hsum : ∀ (S : Finset (Fin N)) (g : Fin N → G N → ℝ),
      H_Nk k (fun ρ => ∑ a ∈ S, g a ρ) = fun ρ => ∑ a ∈ S, H_Nk k (g a) ρ := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => intro g; funext ρ; simp [H_Nk, H_Nk_fixed]
    | insert a s ha ih =>
      intro g
      have hrew : (fun ρ => ∑ b ∈ insert a s, g b ρ) = fun ρ => g a ρ + ∑ b ∈ s, g b ρ :=
        funext fun ρ => Finset.sum_insert ha
      rw [hrew, H_Nk_add, ih]; funext ρ; exact (Finset.sum_insert ha).symm
  dsimp only
  rw [congrFun (hsum Finset.univ (fun a ρ => ∑ b : Fin N, F (ρ * Equiv.swap a b))) π]; congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [congrFun (hsum Finset.univ (fun b ρ => F (ρ * Equiv.swap a b))) π]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact H_Nk_comm_mul_right (Equiv.swap a b) F π

lemma H_Nk_comm_HN {N : ℕ} (hN : 0 < N) (k : ℕ) (s : ℝ) (F : G N → ℝ) :
    H_Nk k (HN s F) = HN s (H_Nk k F) :=
  HN_comm_linear hN (H_Nk k) (H_Nk_add k) (H_Nk_smul k) (H_Nk_comm_KN k) s F

lemma EN_H_Nk {N k : ℕ} (hkN : k ≤ N) (F : G N → ℝ) : EN (H_Nk k F) = EN F := by
  have hc : (Fintype.card (Fin k ↪ Fin N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_emb_pos hkN).ne'
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  unfold H_Nk H_Nk_fixed
  rw [EN_smul]
  have h1 : EN (fun π : G N => ∑ x : Fin k ↪ Fin N, ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, F (π * embed x σ)) =
      ∑ x : Fin k ↪ Fin N, ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, EN (fun π : G N => F (π * embed x σ)) := by
    simp only [EN, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [← mul_assoc, mul_comm ((N.factorial : ℝ)⁻¹), mul_assoc, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [h1]
  simp_rw [EN_mul_right, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hf, inv_mul_cancel_left₀ hc]

/-! ### Finite Efron-Stein / Martingale Variance Inequality on `G k` -/

lemma efron_stein_Gk (k : ℕ) (hk : 1 ≤ k) (φ : G k → ℝ) :
    EN (fun σ : G k => (φ σ - EN φ) ^ 2) ≤
      (1 / (2 * (k : ℝ))) * EN (fun σ : G k => ∑ i : Fin k, ∑ j : Fin k, (φ σ - φ (σ * Equiv.swap i j)) ^ 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have huniv : ∀ σ : G 1, σ = 1 := fun σ => Equiv.ext fun i => Subsingleton.elim _ _
    have hconst : EN φ = φ 1 := by
      have hrew : φ = fun _ => φ 1 := funext fun σ => by rw [huniv σ]
      rw [hrew, EN_const]
    have hzero : EN (fun σ : G 1 => (φ σ - EN φ) ^ 2) = 0 := by
      have hrew : (fun σ : G 1 => (φ σ - EN φ) ^ 2) = fun _ => 0 :=
        funext fun σ => by rw [huniv σ, hconst]; ring
      rw [hrew, EN_const]
    rw [hzero]
    exact mul_nonneg (by positivity) (EN_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac1_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    -- For each `r : Fin (k + 1)`, partition `G (k + 1)` by `a = σ⁻¹ r`
    have hbound_r : ∀ r : Fin (k + 1),
        EN (fun σ : G (k + 1) => (φ σ - EN φ) ^ 2) ≤
        EN (fun σ : G (k + 1) =>
          (1 / (2 * (k : ℝ))) * ∑ i ∈ Finset.univ.erase (σ⁻¹ r), ∑ j ∈ Finset.univ.erase (σ⁻¹ r),
            (φ σ - φ (σ * Equiv.swap i j)) ^ 2 +
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) * ∑ b : Fin (k + 1),
            (φ σ - φ (σ * Equiv.swap (σ⁻¹ r) b)) ^ 2) := by
      intro r
      let C : Fin (k + 1) → Finset (G (k + 1)) := fun a => Finset.univ.filter fun σ => σ a = r
      let emb : Fin (k + 1) → (Fin k ↪ Fin (k + 1)) := fun a => Fin.succAboveEmb a
      let toC : (a : Fin (k + 1)) → G k → G (k + 1) := fun a τ => Equiv.swap a r * embed (emb a) τ
      have htoC_mem : ∀ a τ, toC a τ ∈ C a := fun a τ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hnot : a ∉ Set.range (emb a) := fun ⟨i, hi⟩ => Fin.succAbove_ne a i hi
        simp [toC, Equiv.Perm.mul_apply, embed_apply_not_mem (emb a) τ hnot]
      have htoC_inj : ∀ a, Function.Injective (toC a) := fun a τ₁ τ₂ h =>
        embed_injective (emb a) (mul_left_cancel h)
      have htoC_img : ∀ a, C a = Finset.univ.image (toC a) := fun a => by
        ext σ; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hσ
          let ρ : G (k + 1) := Equiv.swap a r * σ
          have hρa : ρ a = a := by simp [ρ, Equiv.Perm.mul_apply, hσ]
          have hρ_ne : ∀ i : Fin k, ρ (emb a i) ≠ a := fun i h => by
            have := ρ.injective (h.trans hρa.symm); exact Fin.succAbove_ne a i this
          let eSucc : Fin k ≃ {x : Fin (k + 1) // x ≠ a} :=
            Equiv.ofBijective (fun i => ⟨a.succAbove i, Fin.succAbove_ne a i⟩)
              ⟨fun i j h => Fin.succAbove_right_injective (congrArg Subtype.val h),
               fun ⟨x, hx⟩ => by obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx; exact ⟨i, Subtype.ext hi⟩⟩
          let ρsub : Equiv.Perm {x : Fin (k + 1) // x ≠ a} :=
            { toFun := fun ⟨x, hx⟩ => ⟨ρ x, fun h => hx (ρ.injective (h.trans hρa.symm))⟩
              invFun := fun ⟨x, hx⟩ => ⟨ρ⁻¹ x, fun h => hx (by rw [← hρa, ← h]; simp)⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp)
              right_inv := fun ⟨x, _⟩ => Subtype.ext (by simp) }
          let τ : G k := eSucc.trans (ρsub.trans eSucc.symm)
          refine ⟨τ, ?_⟩
          have hembed : embed (emb a) τ = ρ := by
            refine Equiv.ext fun x => ?_
            by_cases hxa : x = a
            · subst hxa
              have hnot : x ∉ Set.range (emb x) := fun ⟨i, hi⟩ => Fin.succAbove_ne x i hi
              rw [embed_apply_not_mem (emb x) τ hnot, hρa]
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxa
              have h1 : (emb a) i = a.succAbove i := rfl
              rw [← h1, embed_apply_image]
              change (eSucc (eSucc.symm (ρsub (eSucc i)))).val = ρ (a.succAbove i)
              rw [Equiv.apply_symm_apply]; rfl
          dsimp only [toC]; rw [hembed]; simp [ρ, ← mul_assoc]
        · rintro ⟨τ, rfl⟩
          exact (Finset.mem_filter.mp (htoC_mem a τ)).2
      have hsum_part : ∀ f : G (k + 1) → ℝ,
          ∑ σ : G (k + 1), f σ = ∑ a : Fin (k + 1), ∑ σ ∈ C a, f σ := fun f => by
        rw [← Finset.sum_biUnion]
        · congr 1; ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, C, Finset.mem_filter, true_and, true_iff]
          exact ⟨σ⁻¹ r, by simp⟩
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr fun σ ha hb => hab ?_
          have h1 := (Finset.mem_filter.mp ha).2
          have h2 := (Finset.mem_filter.mp hb).2
          exact σ.injective (h1.trans h2.symm)
      let μ : Fin (k + 1) → ℝ := fun a => ((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a, φ σ
      have hEN_μ : EN φ = (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin (k + 1), μ a := by
        rw [EN, hsum_part]
        simp only [μ, ← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul, mul_inv]
        ring
      -- Law of Total Variance
      have hLTV : EN (fun σ : G (k + 1) => (φ σ - EN φ) ^ 2) =
          (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin (k + 1), (((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a, (φ σ - μ a) ^ 2) +
          (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin (k + 1), (μ a - EN φ) ^ 2 := by
        have hCardC : ∀ a, (C a).card = k.factorial := fun a => by
          rw [htoC_img a, Finset.card_image_of_injective _ (htoC_inj a), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        have h1 : ∀ a, ∑ σ ∈ C a, (φ σ - μ a) ^ 2 = ∑ σ ∈ C a, φ σ ^ 2 - (k.factorial : ℝ) * μ a ^ 2 := fun a => by
          have hexp : ∀ σ, (φ σ - μ a) ^ 2 = φ σ ^ 2 - 2 * μ a * φ σ + μ a ^ 2 := fun σ => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            hCardC a, nsmul_eq_mul]
          have hsumφ : ∑ σ ∈ C a, φ σ = (k.factorial : ℝ) * μ a := by
            dsimp only [μ]; rw [mul_inv_cancel_left₀ hfac_ne]
          rw [hsumφ]; ring
        have h2 : ∑ a : Fin (k + 1), (μ a - EN φ) ^ 2 =
            ∑ a : Fin (k + 1), μ a ^ 2 - ((k + 1 : ℕ) : ℝ) * (EN φ) ^ 2 := by
          have hexp : ∀ a, (μ a - EN φ) ^ 2 = μ a ^ 2 - 2 * EN φ * μ a + (EN φ) ^ 2 := fun a => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsumμ : ∑ a : Fin (k + 1), μ a = ((k + 1 : ℕ) : ℝ) * EN φ := by
            rw [hEN_μ, mul_inv_cancel_left₀ hk1pos.ne']
          rw [hsumμ]; ring
        have hL : EN (fun σ : G (k + 1) => (φ σ - EN φ) ^ 2) =
            EN (fun σ => φ σ ^ 2) - (EN φ) ^ 2 := by
          have hexp : (fun σ : G (k + 1) => (φ σ - EN φ) ^ 2) = fun σ => φ σ ^ 2 - (2 * EN φ) * φ σ + (EN φ) ^ 2 :=
            funext fun σ => by ring
          rw [hexp, EN_add, EN_sub, EN_smul, EN_const]; ring
        rw [hL, h2]
        simp_rw [h1, mul_sub, inv_mul_cancel_left₀ hfac_ne, Finset.sum_sub_distrib]
        rw [EN, hsum_part]
        simp only [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_sub, ← Finset.mul_sum,
          inv_mul_cancel_left₀ hk1pos.ne']
        ring
      -- Term 1: apply IH on each fiber `C a`
      have hTerm1 : ∀ a : Fin (k + 1),
          ((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a, (φ σ - μ a) ^ 2 ≤
          (1 / (2 * (k : ℝ))) * (((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a,
            ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a, (φ σ - φ (σ * Equiv.swap i j)) ^ 2) := fun a => by
        let ψ : G k → ℝ := fun τ => φ (toC a τ)
        have hμ_eq : μ a = EN ψ := by
          dsimp only [μ, EN, ψ]; congr 1
          rw [htoC_img a, Finset.sum_image (fun _ _ _ _ h => htoC_inj a h)]
        have hL_eq : ((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a, (φ σ - μ a) ^ 2 = EN (fun τ : G k => (ψ τ - EN ψ) ^ 2) := by
          rw [hμ_eq, EN, htoC_img a, Finset.sum_image (fun _ _ _ _ h => htoC_inj a h)]; rfl
        have hR_eq : ((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a,
              ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a, (φ σ - φ (σ * Equiv.swap i j)) ^ 2 =
            EN (fun τ : G k => ∑ i : Fin k, ∑ j : Fin k, (ψ τ - ψ (τ * Equiv.swap i j)) ^ 2) := by
          rw [EN, htoC_img a, Finset.sum_image (fun _ _ _ _ h => htoC_inj a h)]
          congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
          have hImg : Finset.univ.erase a = Finset.univ.image (emb a) := by
            ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
            exact ⟨fun hx => Fin.exists_succAbove_eq hx, fun ⟨i, hi⟩ => hi ▸ Fin.succAbove_ne a i⟩
          rw [hImg, Finset.sum_image (fun _ _ _ _ h => (emb a).injective h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => (emb a).injective h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [ψ, toC]
          rw [embed_mul, ← mul_assoc, embed_swap]
        rw [hL_eq, hR_eq]; exact ih ψ
      -- Term 2: between-fiber variance via swap bijection `C a → C b`
      have hTerm2 : (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin (k + 1), (μ a - EN φ) ^ 2 ≤
          (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin (k + 1),
            (1 / (2 * ((k + 1 : ℕ) : ℝ))) * (((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a,
              ∑ b : Fin (k + 1), (φ σ - φ (σ * Equiv.swap a b)) ^ 2) := by
        have hpair_var : (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin (k + 1), (μ a - EN φ) ^ 2 =
            (1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) * ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (μ a - μ b) ^ 2 := by
          have hexp1 : ∑ a : Fin (k + 1), (μ a - EN φ) ^ 2 =
              ∑ a : Fin (k + 1), μ a ^ 2 - ((k + 1 : ℕ) : ℝ) * (EN φ) ^ 2 := by
            have h1 : ∀ a, (μ a - EN φ) ^ 2 = μ a ^ 2 - 2 * EN φ * μ a + (EN φ) ^ 2 := fun a => by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hsumμ : ∑ a : Fin (k + 1), μ a = ((k + 1 : ℕ) : ℝ) * EN φ := by
              rw [hEN_μ, mul_inv_cancel_left₀ hk1pos.ne']
            rw [hsumμ]; ring
          have hexp2 : ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (μ a - μ b) ^ 2 =
              2 * ((k + 1 : ℕ) : ℝ) * (∑ a : Fin (k + 1), μ a ^ 2) - 2 * (∑ a : Fin (k + 1), μ a) ^ 2 := by
            have h1 : ∀ a b, (μ a - μ b) ^ 2 = μ a ^ 2 - 2 * (μ a * μ b) + μ b ^ 2 := fun a b => by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            rw [← Finset.sum_mul]; ring
          rw [hexp1, hexp2, hEN_μ]; field_simp [hk1pos.ne']
        have hdiff_sq : ∀ a b : Fin (k + 1), (μ a - μ b) ^ 2 ≤
            ((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a, (φ σ - φ (σ * Equiv.swap a b)) ^ 2 := fun a b => by
          have hμb : μ b = ((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a, φ (σ * Equiv.swap a b) := by
            dsimp only [μ]; congr 1
            refine Finset.sum_bij (fun τ _ => τ * Equiv.swap a b) ?_ ?_ ?_ ?_
            · intro τ hτ
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hτ).2]
            · intro τ₁ _ τ₂ _ h; exact mul_right_cancel h
            · intro σ hσ
              refine ⟨σ * Equiv.swap a b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [mul_assoc]⟩
              simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hσ).2]
            · intro τ _; simp [mul_assoc]
          rw [show μ a - μ b = ((k.factorial : ℝ)⁻¹) * ∑ σ ∈ C a, (φ σ - φ (σ * Equiv.swap a b)) by
            rw [hμb]; dsimp only [μ]; rw [← mul_sub, ← Finset.sum_sub_distrib]]
          rw [mul_pow]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := C a) (fun _ => (1 : ℝ))
            (fun σ => φ σ - φ (σ * Equiv.swap a b))
          have hCardC : (C a).card = k.factorial := by
            rw [htoC_img a, Finset.card_image_of_injective _ (htoC_inj a), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          simp only [one_mul, one_pow, Finset.sum_const, hCardC, nsmul_eq_mul, mul_one] at hcs
          exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hfac_ne])
        rw [hpair_var]
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          hdiff_sq a b) (by positivity)).trans_eq ?_
        simp_rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := C _)]
        field_simp [hk1pos.ne']
      -- Combine Term 1 and Term 2
      rw [hLTV]
      refine (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hTerm1 a)
        (by positivity)) hTerm2).trans_eq ?_
      rw [← mul_add, ← Finset.sum_add_distrib, EN, hsum_part]
      simp only [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha_eq : ∀ σ ∈ C a, σ⁻¹ r = a := fun σ hσ => by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact (Finset.mem_filter.mp hσ).2.symm
      have hRHS_a : ∑ σ ∈ C a,
            ((1 / (2 * (k : ℝ))) * ∑ i ∈ Finset.univ.erase (σ⁻¹ r), ∑ j ∈ Finset.univ.erase (σ⁻¹ r),
              (φ σ - φ (σ * Equiv.swap i j)) ^ 2 +
            (1 / (2 * ((k + 1 : ℕ) : ℝ))) * ∑ b : Fin (k + 1), (φ σ - φ (σ * Equiv.swap (σ⁻¹ r) b)) ^ 2) =
          (1 / (2 * (k : ℝ))) * (∑ σ ∈ C a, ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a,
              (φ σ - φ (σ * Equiv.swap i j)) ^ 2) +
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) * (∑ σ ∈ C a, ∑ b : Fin (k + 1), (φ σ - φ (σ * Equiv.swap a b)) ^ 2) := by
        rw [Finset.sum_congr rfl fun σ hσ => by rw [ha_eq σ hσ], Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hRHS_a]; ring
    -- Average `hbound_r` over all `r : Fin (k + 1)`
    have havg : ((k + 1 : ℕ) : ℝ) * EN (fun σ : G (k + 1) => (φ σ - EN φ) ^ 2) ≤
        ∑ r : Fin (k + 1), EN (fun σ : G (k + 1) =>
          (1 / (2 * (k : ℝ))) * ∑ i ∈ Finset.univ.erase (σ⁻¹ r), ∑ j ∈ Finset.univ.erase (σ⁻¹ r),
            (φ σ - φ (σ * Equiv.swap i j)) ^ 2 +
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) * ∑ b : Fin (k + 1),
            (φ σ - φ (σ * Equiv.swap (σ⁻¹ r) b)) ^ 2) := by
      have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hbound_r r
      simpa [Finset.sum_const] using hsum
    have hRHS_eq : ∑ r : Fin (k + 1), EN (fun σ : G (k + 1) =>
          (1 / (2 * (k : ℝ))) * ∑ i ∈ Finset.univ.erase (σ⁻¹ r), ∑ j ∈ Finset.univ.erase (σ⁻¹ r),
            (φ σ - φ (σ * Equiv.swap i j)) ^ 2 +
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) * ∑ b : Fin (k + 1),
            (φ σ - φ (σ * Equiv.swap (σ⁻¹ r) b)) ^ 2) =
        (((k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ))) *
          EN (fun σ : G (k + 1) => ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (φ σ - φ (σ * Equiv.swap i j)) ^ 2) := by
      simp only [EN, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ σ : G (k + 1),
          ∑ r : Fin (k + 1),
            ((1 / (2 * (k : ℝ))) * ∑ i ∈ Finset.univ.erase (σ⁻¹ r), ∑ j ∈ Finset.univ.erase (σ⁻¹ r),
              (φ σ - φ (σ * Equiv.swap i j)) ^ 2 +
             (1 / (2 * ((k + 1 : ℕ) : ℝ))) * ∑ b : Fin (k + 1),
              (φ σ - φ (σ * Equiv.swap (σ⁻¹ r) b)) ^ 2) =
          (((k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ))) *
            ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (φ σ - φ (σ * Equiv.swap i j)) ^ 2 := fun σ => by
        rw [Fintype.sum_equiv σ⁻¹ (fun r => _) (fun a =>
          (1 / (2 * (k : ℝ))) * ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a,
            (φ σ - φ (σ * Equiv.swap i j)) ^ 2 +
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) * ∑ b : Fin (k + 1), (φ σ - φ (σ * Equiv.swap a b)) ^ 2) fun _ => rfl]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hpart1 : ∑ a : Fin (k + 1), ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a,
              (φ σ - φ (σ * Equiv.swap i j)) ^ 2 =
            ((k - 1 : ℕ) : ℝ) * ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (φ σ - φ (σ * Equiv.swap i j)) ^ 2 := by
          have hrew : ∀ a : Fin (k + 1),
              ∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase a, (φ σ - φ (σ * Equiv.swap i j)) ^ 2 =
              ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
                if i ≠ a ∧ j ≠ a then (φ σ - φ (σ * Equiv.swap i j)) ^ 2 else 0 := fun a => by
            have h1 : Finset.univ.erase a = Finset.univ.filter (fun i : Fin (k + 1) => i ≠ a) := by
              ext i; simp
            rw [h1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hia : i = a
            · subst hia; simp
            · simp only [hia, ne_eq, not_false_eq_true, true_and, ite_true]
              rw [Finset.sum_filter]
          simp_rw [hrew]
          rw [Finset.sum_comm]
          have hcomm2 : ∀ i : Fin (k + 1),
              ∑ a : Fin (k + 1), ∑ j : Fin (k + 1),
                (if i ≠ a ∧ j ≠ a then (φ σ - φ (σ * Equiv.swap i j)) ^ 2 else 0) =
              ∑ j : Fin (k + 1), ∑ a : Fin (k + 1),
                (if i ≠ a ∧ j ≠ a then (φ σ - φ (σ * Equiv.swap i j)) ^ 2 else 0) :=
            fun i => Finset.sum_comm
          simp_rw [hcomm2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp [show σ * Equiv.refl (Fin (k + 1)) = σ from mul_one σ]
          · have hfilt : ∑ a : Fin (k + 1), (if i ≠ a ∧ j ≠ a then (φ σ - φ (σ * Equiv.swap i j)) ^ 2 else 0) =
                ((Finset.univ.filter fun a : Fin (k + 1) => i ≠ a ∧ j ≠ a).card : ℝ) *
                  (φ σ - φ (σ * Equiv.swap i j)) ^ 2 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hfilt]; congr 1
            have hset : Finset.univ.filter (fun a : Fin (k + 1) => i ≠ a ∧ j ≠ a) =
                (Finset.univ.erase i).erase j := by
              ext a; simp [and_comm, ne_comm]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            congr 1
        rw [hpart1]; ring
      rw [Finset.sum_congr rfl fun σ _ => hinner σ, ← Finset.mul_sum]; ring
    rw [hRHS_eq] at havg
    have hcoeff : (((k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ))) / ((k + 1 : ℕ) : ℝ) ≤
        1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hk, Nat.cast_one, div_le_iff₀ hk1pos]
      have h1 : (((k : ℝ) - 1) / (2 * (k : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ))) =
          ((k : ℝ) * ((k : ℝ) + 1) - 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
        push_cast; field_simp [hkpos.ne', hk1pos.ne']; ring
      rw [show (1 / (2 * ((k + 1 : ℕ) : ℝ))) * ((k + 1 : ℕ) : ℝ) = 1 / 2 by field_simp [hk1pos.ne'],
        h1, div_le_iff₀ (by positivity)]
      linarith
    have hD_nn : 0 ≤ EN (fun σ : G (k + 1) => ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (φ σ - φ (σ * Equiv.swap i j)) ^ 2) :=
      EN_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ((le_div_iff₀' hk1pos).mpr havg).trans (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hcoeff hD_nn)

/-! 2-transitivity fiber counting for `Fin k ↪ Fin N` and the Dirichlet comparison for `H_Nk` -/

lemma emb_pair_avg {k N : ℕ} (hk : 1 ≤ k) (hN2 : 2 ≤ N) (hkN : k ≤ N)
    (g : Fin N → Fin N → ℝ) (hdiag : ∀ a, g a a = 0) :
    ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ x : Fin k ↪ Fin N, ∑ i : Fin k, ∑ j : Fin k, g (x i) (x j) =
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * ∑ a : Fin N, ∑ b : Fin N, g a b := by
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hkN)
  have hNN1_pos : (0 : ℝ) < (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    have : 0 < N := by omega
    have : 0 < N - 1 := by omega
    positivity
  -- For any fixed `i ≠ j : Fin k`, all fibers `{x | x i = a ∧ x j = b}` (for `a ≠ b`) have the same cardinality
  have hfiber : ∀ (i j : Fin k), i ≠ j →
      ∑ x : Fin k ↪ Fin N, g (x i) (x j) =
        ((Fintype.card (Fin k ↪ Fin N) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) * ∑ a : Fin N, ∑ b : Fin N, g a b := by
    intro i j hij
    let F : Fin N → Fin N → Finset (Fin k ↪ Fin N) := fun a b =>
      Finset.univ.filter fun x => x i = a ∧ x j = b
    have hcard_eq : ∀ a₁ b₁ a₂ b₂ : Fin N, a₁ ≠ b₁ → a₂ ≠ b₂ → (F a₁ b₁).card = (F a₂ b₂).card := by
      intro a₁ b₁ a₂ b₂ h1 h2
      let τ₁ : G N := Equiv.swap a₁ a₂
      let b₁' : Fin N := τ₁ b₁
      have hb₁'_ne : b₁' ≠ a₂ := fun h => h1 (τ₁.injective (by simp [b₁', τ₁, h]))
      let τ : G N := Equiv.swap b₁' b₂ * τ₁
      have hτa : τ a₁ = a₂ := by
        dsimp only [τ, τ₁]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hb₁'_ne.symm h2
      have hτb : τ b₁ = b₂ := by
        dsimp only [τ, b₁']; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      refine Finset.card_bij (fun x _ => x.trans τ.toEmbedding) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxi, hxj⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxi, hτa], by simp [hxj, hτb]⟩
      · intro x₁ _ x₂ _ h
        exact DFunLike.ext x₁ x₂ fun m => τ.injective (congrArg (fun f : Fin k ↪ Fin N => f m) h)
      · intro y hy
        obtain ⟨hyi, hyj⟩ := (Finset.mem_filter.mp hy).2
        refine ⟨y.trans τ.symm.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by ext m; simp⟩
        · simp [hyi, ← hτa]
        · simp [hyj, ← hτb]
    let a₀ : Fin N := ⟨0, by omega⟩
    let b₀ : Fin N := ⟨1, by omega⟩
    have hab₀ : a₀ ≠ b₀ := fun h => by have := congrArg Fin.val h; dsimp only [a₀, b₀] at this; omega
    let c : ℕ := (F a₀ b₀).card
    have hpart : ∀ f : (Fin k ↪ Fin N) → ℝ,
        ∑ x : Fin k ↪ Fin N, f x = ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, ∑ x ∈ F a b, f x := fun f => by
      have h1 : (Finset.univ : Finset (Fin k ↪ Fin N)) =
          Finset.univ.biUnion fun a : Fin N => (Finset.univ.erase a).biUnion fun b => F a b := by
        ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_erase, F, Finset.mem_filter, true_and, and_true, true_iff]
        exact ⟨x i, x j, x.injective.ne hij.symm, rfl, rfl⟩
      rw [h1, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_biUnion fun b₁ _ b₂ _ hb => ?_
        refine Finset.disjoint_left.mpr fun x h₁ h₂ => hb ?_
        exact ((Finset.mem_filter.mp h₁).2.2).symm.trans (Finset.mem_filter.mp h₂).2.2
      · intro a₁ _ a₂ _ ha
        refine Finset.disjoint_left.mpr fun x h₁ h₂ => ha ?_
        obtain ⟨_, _, hx1⟩ := Finset.mem_biUnion.mp h₁
        obtain ⟨_, _, hx2⟩ := Finset.mem_biUnion.mp h₂
        exact ((Finset.mem_filter.mp hx1).2.1).symm.trans (Finset.mem_filter.mp hx2).2.1
    have hcard_tot : (Fintype.card (Fin k ↪ Fin N) : ℝ) = ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) * (c : ℝ) := by
      have h1 := hpart (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      rw [h1]
      have h2 : ∀ a : Fin N, ∑ b ∈ Finset.univ.erase a, ((F a b).card : ℝ) = ((N - 1 : ℕ) : ℝ) * (c : ℝ) := fun a => by
        rw [Finset.sum_congr rfl fun b hb => congrArg Nat.cast (hcard_eq a b a₀ b₀ (Ne.symm (Finset.mem_erase.mp hb).1) hab₀)]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    rw [hpart]
    have hsum_g : ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, ∑ x ∈ F a b, g (x i) (x j) =
        (c : ℝ) * ∑ a : Fin N, ∑ b : Fin N, g a b := by
      have h1 : ∀ a : Fin N, ∀ b ∈ Finset.univ.erase a,
          ∑ x ∈ F a b, g (x i) (x j) = (c : ℝ) * g a b := fun a b hb => by
        rw [Finset.sum_congr rfl fun x hx => by
          obtain ⟨hxi, hxj⟩ := (Finset.mem_filter.mp hx).2; rw [hxi, hxj]]
        rw [Finset.sum_const, nsmul_eq_mul, hcard_eq a b a₀ b₀ (Ne.symm (Finset.mem_erase.mp hb).1) hab₀]
      simp_rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => h1 a b hb, ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase Finset.univ (fun b => g a b) (Finset.mem_univ a), hdiag a, zero_add]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum_g, hcard_tot]; field_simp [hNne, hN1ne]
  rw [Finset.sum_comm]
  have hcomm2 : ∀ i : Fin k, ∑ x : Fin k ↪ Fin N, ∑ j : Fin k, g (x i) (x j) =
      ∑ j : Fin k, ∑ x : Fin k ↪ Fin N, g (x i) (x j) := fun _ => Finset.sum_comm
  simp_rw [hcomm2]
  have hinner : ∀ i : Fin k, ∑ j : Fin k, ∑ x : Fin k ↪ Fin N, g (x i) (x j) =
      ((k - 1 : ℕ) : ℝ) * (((Fintype.card (Fin k ↪ Fin N) : ℝ) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ))) *
        ∑ a : Fin N, ∑ b : Fin N, g a b) := fun i => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag0 : ∑ x : Fin k ↪ Fin N, g (x i) (x i) = 0 := Finset.sum_eq_zero fun x _ => hdiag (x i)
    rw [hdiag0, zero_add, Finset.sum_congr rfl fun j hj => hfiber i j (Ne.symm (Finset.mem_erase.mp hj).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hc_pos.ne', hNN1_pos.ne']

lemma H_Nk_dirichlet_le {N k : ℕ} (hk : 1 ≤ k) (hN2 : 2 ≤ N) (hkN : k ≤ N) (F : G N → ℝ) :
    innerN F (fun π => F π - H_Nk k F π) ≤ 4 * (k : ℝ) * innerN F (LN F) := by
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin N) : ℝ) := Nat.cast_pos.mpr (card_emb_pos hkN)
  have hsplit : innerN F (fun π => F π - H_Nk k F π) =
      ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ x : Fin k ↪ Fin N,
        innerN F (fun π => F π - H_Nk_fixed x F π) := by
    have hrew : (fun π => F π - H_Nk k F π) = fun π =>
        ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) * ∑ x : Fin k ↪ Fin N, (F π - H_Nk_fixed x F π) := by
      funext π; unfold H_Nk
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hc_pos.ne']
    rw [hrew, innerN_smul_right]; congr 1
    simp only [innerN, EN, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsplit]
  have hper_x : ∀ x : Fin k ↪ Fin N, innerN F (fun π => F π - H_Nk_fixed x F π) ≤
      (1 / (2 * (k : ℝ))) * ∑ i : Fin k, ∑ j : Fin k,
        EN (fun π : G N => (F π - F (π * Equiv.swap (x i) (x j))) ^ 2) := fun x => by
    rw [H_Nk_fixed_dirichlet x F]
    have hpt : ∀ π : G N,
        ((k.factorial : ℝ)⁻¹) * ∑ σ : G k, (F (π * embed x σ) - H_Nk_fixed x F π) ^ 2 ≤
        (1 / (2 * (k : ℝ))) * ((k.factorial : ℝ)⁻¹) * ∑ σ : G k,
          ∑ i : Fin k, ∑ j : Fin k, (F (π * embed x σ) - F (π * embed x (σ * Equiv.swap i j))) ^ 2 := fun π => by
      have h := efron_stein_Gk k hk (fun σ => F (π * embed x σ))
      simpa [EN, H_Nk_fixed, mul_assoc] using h
    refine (EN_mono hpt).trans_eq ?_
    unfold EN
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm : ∀ σ : G k,
        ∑ π : G N, ((N.factorial : ℝ)⁻¹) * ((1 / (2 * (k : ℝ))) * ((k.factorial : ℝ)⁻¹) *
          ∑ i : Fin k, ∑ j : Fin k, (F (π * embed x σ) - F (π * embed x (σ * Equiv.swap i j))) ^ 2) =
        ((k.factorial : ℝ)⁻¹) * ((1 / (2 * (k : ℝ))) * ∑ i : Fin k, ∑ j : Fin k,
          ((N.factorial : ℝ)⁻¹) * ∑ π : G N, (F π - F (π * Equiv.swap (x i) (x j))) ^ 2) := fun σ => by
      have h1 : ∀ π : G N,
          ((N.factorial : ℝ)⁻¹) * ((1 / (2 * (k : ℝ))) * ((k.factorial : ℝ)⁻¹) *
            ∑ i : Fin k, ∑ j : Fin k, (F (π * embed x σ) - F (π * embed x (σ * Equiv.swap i j))) ^ 2) =
          ((k.factorial : ℝ)⁻¹) * ((1 / (2 * (k : ℝ))) * ((N.factorial : ℝ)⁻¹ *
            ∑ i : Fin k, ∑ j : Fin k, (F (π * embed x σ) - F (π * embed x σ * Equiv.swap (x i) (x j))) ^ 2)) := fun π => by
        have hinner : ∀ i j : Fin k, π * embed x (σ * Equiv.swap i j) = π * embed x σ * Equiv.swap (x i) (x j) := fun i j => by
          rw [embed_mul, embed_swap, mul_assoc]
        simp_rw [hinner]; ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1; congr 1; congr 1
      rw [Fintype.sum_equiv (Equiv.mulRight (embed x σ))
        (fun π => ∑ i : Fin k, ∑ j : Fin k, (F (π * embed x σ) - F (π * embed x σ * Equiv.swap (x i) (x j))) ^ 2)
        (fun π => ∑ i : Fin k, ∑ j : Fin k, (F π - F (π * Equiv.swap (x i) (x j))) ^ 2) fun _ => rfl]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hLHS_rew : ∑ y : G k, ∑ x_1 : G N, ∑ x_2 : Fin k, ∑ i : Fin k,
          ((N.factorial : ℝ)⁻¹) * ((1 / (2 * (k : ℝ))) * ((k.factorial : ℝ)⁻¹) *
            (F (x_1 * embed x y) - F (x_1 * embed x (y * Equiv.swap x_2 i))) ^ 2) =
        ∑ σ : G k, ∑ π : G N, ((N.factorial : ℝ)⁻¹) * ((1 / (2 * (k : ℝ))) * ((k.factorial : ℝ)⁻¹) *
          ∑ i : Fin k, ∑ j : Fin k, (F (π * embed x σ) - F (π * embed x (σ * Equiv.swap i j))) ^ 2) := by
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun π _ => ?_
      simp only [Finset.mul_sum]
    rw [hLHS_rew, Finset.sum_congr rfl fun σ _ => hcomm σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    simp only [Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hper_x x) (by positivity)).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (1 / (2 * (k : ℝ))), mul_assoc]
  rw [emb_pair_avg hk hN2 hkN (fun a b => EN (fun π : G N => (F π - F (π * Equiv.swap a b)) ^ 2))
    (fun a => by simp [show ∀ π : G N, π * Equiv.refl (Fin N) = π from mul_one, EN_const])]
  have hdir_sum : ∑ a : Fin N, ∑ b : Fin N, EN (fun π : G N => (F π - F (π * Equiv.swap a b)) ^ 2) =
      2 * (N : ℝ) ^ 2 * innerN F (LN F) := by
    rw [dirichlet_eq hNpos]
    have hswap : EN (fun π : G N => ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, (F π - F (π * Equiv.swap a b)) ^ 2) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, EN (fun π : G N => (F π - F (π * Equiv.swap a b)) ^ 2) := by
      rw [EN_smul]; congr 1
      simp only [EN, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [hswap]; field_simp [hNR.ne']
  rw [hdir_sum]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN1pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoeff : 1 / (2 * (k : ℝ)) * (((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
      (2 * (N : ℝ) ^ 2)) ≤ 4 * (k : ℝ) := by
    have hsimpl : 1 / (2 * (k : ℝ)) * (((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
        (2 * (N : ℝ) ^ 2)) = ((k - 1 : ℕ) : ℝ) * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
      field_simp [hkpos.ne', hNR.ne', hN1pos.ne']
    rw [hsimpl]
    have hNratio : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hN1pos, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith
    have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
  calc 1 / (2 * (k : ℝ)) * (((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
        (2 * (N : ℝ) ^ 2 * innerN F (LN F)))
      = (1 / (2 * (k : ℝ)) * (((k : ℝ) * ((k - 1 : ℕ) : ℝ)) / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
          (2 * (N : ℝ) ^ 2))) * innerN F (LN F) := by ring
    _ ≤ 4 * (k : ℝ) * innerN F (LN F) := mul_le_mul_of_nonneg_right hcoeff (dirichlet_nonneg hNpos F)

/-! ### Deletion invariance for cycles hitting a `k`-point subset: `E[2^{M(π, x)}] = k + 1` -/

lemma cycles_conj {N : ℕ} (τ π : G N) :
    cycles (τ * π * τ⁻¹) = (cycles π).image (fun C => C.image τ) := by
  have hcyc : ∀ a : Fin N, cyc (τ * π * τ⁻¹) (τ a) = (cyc π a).image τ := fun a => by
    ext y; simp only [mem_cyc_iff, Finset.mem_image]
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(π ^ m) a, ⟨m, rfl⟩, ?_⟩
      rw [conj_zpow]; simp [Equiv.Perm.mul_apply]
    · rintro ⟨x, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, by rw [conj_zpow]; simp [Equiv.Perm.mul_apply]⟩
  ext D; simp only [cycles, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨cyc π (τ⁻¹ b), ⟨τ⁻¹ b, rfl⟩, ?_⟩
    have := hcyc (τ⁻¹ b); simpa using this.symm
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨τ a, hcyc a⟩

lemma EN_two_pow_hit : ∀ (N k : ℕ), k ≤ N → ∀ (x : Fin k ↪ Fin N),
    EN (fun π : G N => (2 : ℝ) ^ (((cycles π).filter fun C => (C ∩ Finset.univ.image x).Nonempty).card)) =
      (k : ℝ) + 1 := by
  intro N
  induction N with
  | zero =>
    intro k hkN x
    have hk0 : k = 0 := by omega
    subst hk0
    have hzero : ∀ π : G 0, cycles π = ∅ := fun π => by ext C; simp [cycles]
    simp [hzero, EN_const]
  | succ N ih =>
    intro k hkN x
    by_cases hkeq : k = N + 1
    · subst hkeq
      have hsurj : Finset.univ.image x = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injective _ x.injective, Finset.card_univ, Fintype.card_fin]
      have hfilt : ∀ π : G (N + 1),
          (cycles π).filter (fun C => (C ∩ Finset.univ.image x).Nonempty) = cycles π := fun π => by
        rw [hsurj]; apply Finset.filter_true_of_mem fun C hC => ?_
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
        exact ⟨a, Finset.mem_inter.mpr ⟨mem_cyc_self π a, Finset.mem_univ a⟩⟩
      simp_rw [hfilt]; exact EN_two_pow_cycles (N + 1)
    · have hkN' : k ≤ N := by omega
      -- Find a vertex `v₀` outside `image x` and conjugate `v₀` to `Fin.last N`
      have hnot_univ : (Finset.univ.image x).card < (Finset.univ : Finset (Fin (N + 1))).card := by
        rw [Finset.card_image_of_injective _ x.injective, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]; omega
      obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hnot_univ
      let τ : G (N + 1) := Equiv.swap v₀ (Fin.last N)
      let x' : Fin k ↪ Fin (N + 1) := x.trans τ.toEmbedding
      have hlast_not : Fin.last N ∉ Finset.univ.image x' := by
        intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have hxi : x i = v₀ := by
          have : τ (x i) = Fin.last N := hi
          exact τ.injective (by simpa [τ] using this)
        exact hv₀ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi⟩)
      have hconj_eq : EN (fun π : G (N + 1) =>
            (2 : ℝ) ^ (((cycles π).filter fun C => (C ∩ Finset.univ.image x).Nonempty).card)) =
          EN (fun π : G (N + 1) =>
            (2 : ℝ) ^ (((cycles π).filter fun C => (C ∩ Finset.univ.image x').Nonempty).card)) := by
        unfold EN; congr 1
        refine Fintype.sum_equiv
          { toFun := fun π => τ * π * τ⁻¹
            invFun := fun π => τ⁻¹ * π * τ
            left_inv := fun π => by group
            right_inv := fun π => by group } _ _ fun π => ?_
        congr 1
        change ((cycles π).filter fun C => (C ∩ Finset.univ.image x).Nonempty).card =
          ((cycles (τ * π * τ⁻¹)).filter fun C => (C ∩ Finset.univ.image x').Nonempty).card
        rw [cycles_conj]
        refine Finset.card_bij (fun C _ => C.image τ) ?_ ?_ ?_
        · intro C hC
          obtain ⟨hCm, a, ha⟩ := Finset.mem_filter.mp hC
          obtain ⟨haC, hax⟩ := Finset.mem_inter.mp ha
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hax
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hCm,
            ⟨τ (x i), Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haC,
              Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩⟩
        · intro C₁ _ C₂ _ h
          ext a; constructor <;> intro ha
          · have : τ a ∈ C₂.image τ := h ▸ Finset.mem_image_of_mem _ ha
            obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← τ.injective hba]
          · have : τ a ∈ C₁.image τ := h.symm ▸ Finset.mem_image_of_mem _ ha
            obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← τ.injective hba]
        · intro D hD
          obtain ⟨hDm, b, hb⟩ := Finset.mem_filter.mp hD
          obtain ⟨C, hCm, rfl⟩ := Finset.mem_image.mp hDm
          obtain ⟨hbC, hbx⟩ := Finset.mem_inter.mp hb
          obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp hbC
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbx
          have hxi : x i = a := τ.injective hi
          exact ⟨C, Finset.mem_filter.mpr ⟨hCm, ⟨a, Finset.mem_inter.mpr ⟨haC,
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi⟩⟩⟩⟩, rfl⟩
      rw [hconj_eq]
      -- Factor `x'` through `Fin.castSuccEmb : Fin N ↪ Fin (N + 1)`
      have hx'_lt : ∀ i : Fin k, (x' i).val < N := fun i => by
        have hne : x' i ≠ Fin.last N := fun h => hlast_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
        have hlt := (x' i).isLt
        have hne' : (x' i).val ≠ N := fun h => hne (Fin.ext h)
        omega
      let y : Fin k ↪ Fin N :=
        ⟨fun i => ⟨(x' i).val, hx'_lt i⟩, fun i j h => by
          have hv : (x' i).val = (x' j).val := congrArg (Fin.val : Fin N → ℕ) h
          exact x'.injective (Fin.ext hv)⟩
      have hx'_eq : ∀ i : Fin k, x' i = Fin.castSucc (y i) := fun i => Fin.ext rfl
      -- Bijection `G N × Fin (N + 1) ≃ G (N + 1)` via `(ρ, p) ↦ embed Fin.castSuccEmb ρ * swap p (Fin.last N)`
      let embL : Fin N ↪ Fin (N + 1) := Fin.castSuccEmb
      let ins : G N × Fin (N + 1) → G (N + 1) := fun q => embed embL q.1 * Equiv.swap q.2 (Fin.last N)
      have hins_bij : Function.Bijective ins := by
        constructor
        · rintro ⟨ρ₁, p₁⟩ ⟨ρ₂, p₂⟩ h
          have hp : p₁ = p₂ := by
            have hlast : (ins (ρ₁, p₁)) p₁ = Fin.last N := by
              have hnot : Fin.last N ∉ Set.range embL := fun ⟨i, hi⟩ =>
                by have := congrArg Fin.val hi; dsimp [embL] at this; omega
              simp [ins, Equiv.Perm.mul_apply, embed_apply_not_mem embL ρ₁ hnot]
            have hlast2 : (ins (ρ₂, p₂)) p₁ = Fin.last N := h ▸ hlast
            have hnot : Fin.last N ∉ Set.range embL := fun ⟨i, hi⟩ =>
              by have := congrArg Fin.val hi; dsimp [embL] at this; omega
            have h2 : (ins (ρ₂, p₂)) p₂ = Fin.last N := by
              simp [ins, Equiv.Perm.mul_apply, embed_apply_not_mem embL ρ₂ hnot]
            exact (ins (ρ₂, p₂)).injective (hlast2.trans h2.symm)
          subst hp
          have hρ : embed embL ρ₁ = embed embL ρ₂ := mul_right_cancel h
          exact Prod.ext (embed_injective embL hρ) rfl
        · intro π
          let p := π⁻¹ (Fin.last N)
          let σ := π * Equiv.swap p (Fin.last N)
          have hσlast : σ (Fin.last N) = Fin.last N := by simp [σ, p, Equiv.Perm.mul_apply]
          have hσ_lt : ∀ i : Fin N, (σ (Fin.castSucc i)).val < N := fun i => by
            have hne : σ (Fin.castSucc i) ≠ Fin.last N := fun h => by
              have := σ.injective (h.trans hσlast.symm)
              have := congrArg Fin.val this; simp at this; omega
            have hlt := (σ (Fin.castSucc i)).isLt
            have hne' : (σ (Fin.castSucc i)).val ≠ N := fun h => hne (Fin.ext h)
            omega
          have hσinv_lt : ∀ i : Fin N, (σ⁻¹ (Fin.castSucc i)).val < N := fun i => by
            have hne : σ⁻¹ (Fin.castSucc i) ≠ Fin.last N := fun h => by
              have := congrArg (⇑σ) h; simp [hσlast] at this
            have hlt := (σ⁻¹ (Fin.castSucc i)).isLt
            have hne' : (σ⁻¹ (Fin.castSucc i)).val ≠ N := fun h => hne (Fin.ext h)
            omega
          let ρ : G N :=
            { toFun := fun i => ⟨(σ (Fin.castSucc i)).val, hσ_lt i⟩
              invFun := fun i => ⟨(σ⁻¹ (Fin.castSucc i)).val, hσinv_lt i⟩
              left_inv := fun i => Fin.ext (by
                have h1 : Fin.castSucc ⟨(σ (Fin.castSucc i)).val, hσ_lt i⟩ = σ (Fin.castSucc i) := Fin.ext rfl
                change (σ⁻¹ (Fin.castSucc ⟨(σ (Fin.castSucc i)).val, hσ_lt i⟩)).val = i.val
                rw [h1]; simp)
              right_inv := fun i => Fin.ext (by
                have h1 : Fin.castSucc ⟨(σ⁻¹ (Fin.castSucc i)).val, hσinv_lt i⟩ = σ⁻¹ (Fin.castSucc i) := Fin.ext rfl
                change (σ (Fin.castSucc ⟨(σ⁻¹ (Fin.castSucc i)).val, hσinv_lt i⟩)).val = i.val
                rw [h1]; simp) }
          have hemb : embed embL ρ = σ := by
            refine Equiv.ext fun a => ?_
            by_cases ha : a = Fin.last N
            · subst ha
              have hnot : Fin.last N ∉ Set.range embL := fun ⟨i, hi⟩ =>
                by have := congrArg Fin.val hi; dsimp [embL] at this; omega
              rw [embed_apply_not_mem embL ρ hnot, hσlast]
            · have halt : a.val < N := by
                have := a.isLt; have : a.val ≠ N := fun h => ha (Fin.ext h); omega
              have ha_eq : a = embL ⟨a.val, halt⟩ := Fin.ext rfl
              rw [ha_eq, embed_apply_image]; exact Fin.ext rfl
          refine ⟨(ρ, p), ?_⟩
          dsimp only [ins]; rw [hemb]; simp [σ, mul_assoc]
      -- For every `(ρ, p)`, `ins (ρ, p)` has the exact same number of cycles hitting `image x'` as `ρ` hitting `image y`
      have hhit_eq : ∀ (ρ : G N) (p : Fin (N + 1)),
          ((cycles (ins (ρ, p))).filter fun C => (C ∩ Finset.univ.image x').Nonempty).card =
          ((cycles ρ).filter fun C => (C ∩ Finset.univ.image y).Nonempty).card := by
        intro ρ p
        let π₀ : G (N + 1) := embed embL ρ
        have hnotL : Fin.last N ∉ Set.range embL := fun ⟨i, hi⟩ =>
          by have := congrArg Fin.val hi; dsimp [embL] at this; omega
        have hπ₀_last : π₀ (Fin.last N) = Fin.last N := embed_apply_not_mem embL ρ hnotL
        have hpow_emb : ∀ (m : ℤ) (a : Fin N), (π₀ ^ m) (embL a) = embL ((ρ ^ m) a) := fun m => by
          induction m using Int.induction_on with
          | zero => intro a; simp
          | succ m ihm =>
            intro a
            rw [zpow_add_one, Equiv.Perm.mul_apply, embed_apply_image, ihm, ← Equiv.Perm.mul_apply, ← zpow_add_one]
          | pred m ihm =>
            intro a
            rw [zpow_sub_one, Equiv.Perm.mul_apply]
            have hinv : π₀⁻¹ (embL a) = embL (ρ⁻¹ a) := by
              dsimp only [π₀]; rw [← embed_inv, embed_apply_image]
            rw [hinv, ihm, ← Equiv.Perm.mul_apply, ← zpow_sub_one]
        have hcyc_emb : ∀ a : Fin N, cyc π₀ (embL a) = (cyc ρ a).image embL := fun a => by
          ext z; simp only [mem_cyc_iff, Finset.mem_image]
          constructor
          · rintro ⟨m, rfl⟩; exact ⟨(ρ ^ m) a, ⟨m, rfl⟩, (hpow_emb m a).symm⟩
          · rintro ⟨b, ⟨m, rfl⟩, rfl⟩; exact ⟨m, hpow_emb m a⟩
        have hcyc_last : cyc π₀ (Fin.last N) = {Fin.last N} := by
          have hpowL : ∀ m : ℤ, (π₀ ^ m) (Fin.last N) = Fin.last N := fun m => by
            induction m using Int.induction_on with
            | zero => simp
            | succ m ihm => rw [zpow_add_one, Equiv.Perm.mul_apply, hπ₀_last, ihm]
            | pred m ihm =>
              rw [zpow_sub_one, Equiv.Perm.mul_apply]
              have hinvL : π₀⁻¹ (Fin.last N) = Fin.last N := by
                rw [Equiv.Perm.inv_eq_iff_eq]; exact hπ₀_last.symm
              rw [hinvL, ihm]
          ext z; simp only [mem_cyc_iff, Finset.mem_singleton]
          exact ⟨fun ⟨m, hm⟩ => by rw [← hm, hpowL m], fun h => ⟨0, by simp [h]⟩⟩
        have hhit_img : ∀ C : Finset (Fin N),
            (C.image embL ∩ Finset.univ.image x').Nonempty ↔ (C ∩ Finset.univ.image y).Nonempty := fun C => by
          constructor
          · rintro ⟨z, hz⟩
            obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
            obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp hz1
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz2
            have hay : y i = a := embL.injective (by change (y i).castSucc = embL a; rw [← hx'_eq i]; exact hi)
            exact ⟨a, Finset.mem_inter.mpr ⟨haC, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hay⟩⟩⟩
          · rintro ⟨a, ha⟩
            obtain ⟨haC, hay⟩ := Finset.mem_inter.mp ha
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hay
            exact ⟨embL (y i), Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haC,
              Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hx'_eq i⟩⟩⟩
        have hhit_ins : ∀ C : Finset (Fin N),
            (insert (Fin.last N) (C.image embL) ∩ Finset.univ.image x').Nonempty ↔
            (C ∩ Finset.univ.image y).Nonempty := fun C => by
          rw [← hhit_img C]
          constructor
          · rintro ⟨z, hz⟩
            obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
            rcases Finset.mem_insert.mp hz1 with rfl | hz1'
            · exact absurd hz2 hlast_not
            · exact ⟨z, Finset.mem_inter.mpr ⟨hz1', hz2⟩⟩
          · rintro ⟨z, hz⟩
            obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
            exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hz1, hz2⟩⟩
        by_cases hpL : p = Fin.last N
        · subst hpL
          have hins_eq : ins (ρ, Fin.last N) = π₀ := by
            change π₀ * Equiv.swap (Fin.last N) (Fin.last N) = π₀
            rw [Equiv.swap_self]; exact mul_one π₀
          rw [hins_eq]
          symm
          refine Finset.card_bij (fun C _ => C.image embL) ?_ ?_ ?_
          · intro C hC
            obtain ⟨hCm, hCh⟩ := Finset.mem_filter.mp hC
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hCm
            exact Finset.mem_filter.mpr ⟨by rw [← hcyc_emb a]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _),
              (hhit_img _).mpr hCh⟩
          · intro C₁ _ C₂ _ h
            ext a; constructor <;> intro ha
            · have : embL a ∈ C₂.image embL := h ▸ Finset.mem_image_of_mem _ ha
              obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← embL.injective hba]
            · have : embL a ∈ C₁.image embL := h.symm ▸ Finset.mem_image_of_mem _ ha
              obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← embL.injective hba]
          · intro D hD
            obtain ⟨hDm, hDh⟩ := Finset.mem_filter.mp hD
            obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hDm
            by_cases hz : z = Fin.last N
            · subst hz; rw [hcyc_last] at hDh
              obtain ⟨w, hw⟩ := hDh
              obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
              rw [Finset.mem_singleton.mp hw1] at hw2; exact absurd hw2 hlast_not
            · have hzlt : z.val < N := by
                have := z.isLt; have : z.val ≠ N := fun h => hz (Fin.ext h); omega
              have hzeq : z = embL ⟨z.val, hzlt⟩ := Fin.ext rfl
              rw [hzeq, hcyc_emb] at hDh ⊢
              exact ⟨cyc ρ ⟨z.val, hzlt⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (hhit_img _).mp hDh⟩, rfl⟩
        · have hplt : p.val < N := by
            have := p.isLt; have : p.val ≠ N := fun h => hpL (Fin.ext h); omega
          let a₀ : Fin N := ⟨p.val, hplt⟩
          have hp_eq : p = embL a₀ := Fin.ext rfl
          let σ := ins (ρ, p)
          have hσ_def : σ = π₀ * Equiv.swap p (Fin.last N) := rfl
          obtain ⟨hinj, hper, himg⟩ := orbit_period_props π₀ p
          let L := cycLen π₀ p
          have hpowσ : ∀ r : ℕ, 1 ≤ r → r ≤ L → (σ ^ r) (Fin.last N) = (π₀ ^ r) p := fun r hr1 hrL => by
            induction r with
            | zero => omega
            | succ r ihr =>
              by_cases hr0 : r = 0
              · subst hr0; simp [hσ_def, Equiv.Perm.mul_apply]
              · rw [pow_succ', Equiv.Perm.mul_apply, ihr (by omega) (by omega), pow_succ', Equiv.Perm.mul_apply]
                have hne_p : (π₀ ^ r) p ≠ p := fun h => by
                  have := hinj r 0 (by omega) (cycLen_pos π₀ p) (by simpa using h); omega
                have hne_L : (π₀ ^ r) p ≠ Fin.last N := fun h => by
                  have hmem : Fin.last N ∈ cyc π₀ p := h ▸ (mem_cyc_iff π₀ p _).mpr ⟨(r : ℤ), by simp⟩
                  rw [hp_eq, hcyc_emb] at hmem
                  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
                  exact hnotL ⟨b, hb⟩
                change π₀ (Equiv.swap p (Fin.last N) ((π₀ ^ r) p)) = π₀ ((π₀ ^ r) p)
                rw [Equiv.swap_apply_of_ne_of_ne hne_p hne_L]
          have hcycσ_L : cyc σ (Fin.last N) = insert (Fin.last N) (cyc π₀ p) := by
            have hsub : insert (Fin.last N) (cyc π₀ p) ⊆ cyc σ (Fin.last N) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzp
              · exact mem_cyc_self σ (Fin.last N)
              · rw [himg] at hzp
                obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hzp
                by_cases hr0 : r = 0
                · subst hr0
                  exact (mem_cyc_iff σ (Fin.last N) _).mpr ⟨(L : ℤ), by
                    rw [zpow_natCast, hpowσ L (cycLen_pos π₀ p) le_rfl, hper]; simp⟩
                · exact (mem_cyc_iff σ (Fin.last N) _).mpr ⟨(r : ℤ), by
                    rw [zpow_natCast, hpowσ r (by omega) (Nat.le_of_lt (Finset.mem_range.mp hr))]⟩
            refine Finset.Subset.antisymm (fun z hz => ?_) hsub
            by_contra hnot
            rw [Finset.mem_insert, not_or] at hnot
            have hnp : ¬π₀.SameCycle p z := fun h => hnot.2 ((mem_cyc_iff π₀ p z).mpr h)
            have hnL : ¬π₀.SameCycle (Fin.last N) z := fun h => hnot.1 (by
              have : z ∈ cyc π₀ (Fin.last N) := (mem_cyc_iff π₀ (Fin.last N) z).mpr h
              rw [hcyc_last, Finset.mem_singleton] at this; exact this)
            have hout := cyc_mul_swap_outside π₀ p (Fin.last N) z hnp hnL
            have hmem : Fin.last N ∈ cyc σ z := (mem_cyc_iff σ z (Fin.last N)).mpr ((mem_cyc_iff σ (Fin.last N) z).mp hz).symm
            rw [hσ_def, hout] at hmem
            exact hnL ((mem_cyc_iff π₀ z (Fin.last N)).mp hmem).symm
          have hmap_cyc : ∀ C ∈ cycles ρ,
              (if C = cyc ρ a₀ then insert (Fin.last N) (C.image embL) else C.image embL) ∈ cycles σ := by
            intro C hC
            by_cases hC0 : C = cyc ρ a₀
            · subst hC0; rw [ite_eq_left rfl, ← hcyc_emb a₀, ← hp_eq, ← hcycσ_L]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last N))
            · rw [ite_eq_right hC0]
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
              have hna : ¬π₀.SameCycle p (embL a) := fun h => hC0 (by
                have hmem : embL a ∈ cyc π₀ p := (mem_cyc_iff π₀ p _).mpr h
                rw [hp_eq, hcyc_emb, Finset.mem_image] at hmem
                obtain ⟨b, hb, hba⟩ := hmem
                rw [embL.injective hba] at hb
                exact (cyc_eq_iff ρ a a₀).mpr ((mem_cyc_iff ρ a₀ a).mp hb).symm)
              have hnL : ¬π₀.SameCycle (Fin.last N) (embL a) := fun h => by
                have hmem : embL a ∈ cyc π₀ (Fin.last N) := (mem_cyc_iff π₀ (Fin.last N) _).mpr h
                rw [hcyc_last, Finset.mem_singleton] at hmem
                exact hnotL ⟨a, hmem⟩
              have hout := cyc_mul_swap_outside π₀ p (Fin.last N) (embL a) hna hnL
              rw [← hcyc_emb a, ← hout]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ (embL a))
          symm
          refine Finset.card_bij
            (fun C _ => if C = cyc ρ a₀ then insert (Fin.last N) (C.image embL) else C.image embL) ?_ ?_ ?_
          · intro C hC
            obtain ⟨hCm, hCh⟩ := Finset.mem_filter.mp hC
            refine Finset.mem_filter.mpr ⟨hmap_cyc C hCm, ?_⟩
            split_ifs
            · exact (hhit_ins C).mpr hCh
            · exact (hhit_img C).mpr hCh
          · intro C₁ _ C₂ _ h
            have hsame : C₁.image embL = C₂.image embL := by
              ext z
              have hnotz : ∀ C : Finset (Fin N), Fin.last N ∉ C.image embL := fun C hz => by
                obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hz; exact hnotL ⟨b, hb⟩
              by_cases hz : z = Fin.last N
              · subst hz; simp [hnotz]
              · have := Finset.ext_iff.mp h z
                split_ifs at this <;> simpa [Finset.mem_insert, hz] using this
            ext a; constructor <;> intro ha
            · have : embL a ∈ C₂.image embL := hsame ▸ Finset.mem_image_of_mem _ ha
              obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← embL.injective hba]
            · have : embL a ∈ C₁.image embL := hsame.symm ▸ Finset.mem_image_of_mem _ ha
              obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp this; rwa [← embL.injective hba]
          · intro D hD
            obtain ⟨hDm, hDh⟩ := Finset.mem_filter.mp hD
            obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hDm
            by_cases hz : z ∈ insert (Fin.last N) (cyc π₀ p)
            · have hcz : cyc σ z = insert (Fin.last N) (cyc π₀ p) :=
                ((cyc_eq_iff σ z (Fin.last N)).mpr ((mem_cyc_iff σ (Fin.last N) z).mp (hcycσ_L.symm ▸ hz)).symm).trans hcycσ_L
              rw [hcz, hp_eq, hcyc_emb] at hDh ⊢
              refine ⟨cyc ρ a₀, Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a₀), (hhit_ins _).mp hDh⟩, ?_⟩
              simp
            · rw [Finset.mem_insert, not_or] at hz
              have hzlt : z.val < N := by
                have := z.isLt; have : z.val ≠ N := fun h => hz.1 (Fin.ext h); omega
              have hzeq : z = embL ⟨z.val, hzlt⟩ := Fin.ext rfl
              have hnp : ¬π₀.SameCycle p z := fun h => hz.2 ((mem_cyc_iff π₀ p z).mpr h)
              have hnL : ¬π₀.SameCycle (Fin.last N) z := fun h => hz.1 (by
                have : z ∈ cyc π₀ (Fin.last N) := (mem_cyc_iff π₀ (Fin.last N) z).mpr h
                rw [hcyc_last, Finset.mem_singleton] at this; exact this)
              have hout := cyc_mul_swap_outside π₀ p (Fin.last N) z hnp hnL
              have hcz : cyc σ z = (cyc ρ ⟨z.val, hzlt⟩).image embL := by
                rw [hσ_def, hout]
                conv_lhs => rw [hzeq]
                exact hcyc_emb ⟨z.val, hzlt⟩
              have hne_c : cyc ρ ⟨z.val, hzlt⟩ ≠ cyc ρ a₀ := fun h => hz.2 (by
                rw [hzeq, hp_eq, hcyc_emb, ← h]
                exact Finset.mem_image_of_mem _ (mem_cyc_self ρ _))
              rw [hcz] at hDh ⊢
              refine ⟨cyc ρ ⟨z.val, hzlt⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (hhit_img _).mp hDh⟩, ?_⟩
              simp [hne_c]
      -- Conclude by reindexing `G (N + 1)` via `ins : G N × Fin (N + 1) ≃ G (N + 1)`
      let eIns : G N × Fin (N + 1) ≃ G (N + 1) := Equiv.ofBijective ins hins_bij
      rw [← ih k hkN' y, EN, EN]
      rw [← Fintype.sum_equiv eIns (fun q => (2 : ℝ) ^ (((cycles (ins q)).filter fun C => (C ∩ Finset.univ.image x').Nonempty).card))
        (fun π => (2 : ℝ) ^ (((cycles π).filter fun C => (C ∩ Finset.univ.image x').Nonempty).card)) fun _ => rfl]
      rw [Fintype.sum_prod_type]
      simp_rw [hhit_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      generalize ∑ ρ : G N, (2 : ℝ) ^ (((cycles ρ).filter fun C => (C ∩ Finset.univ.image y).Nonempty).card) = S
      field_simp [hN1ne]

end TothMixing
end
