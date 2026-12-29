import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1
import Conjectures.EdgePublic.TothStationaryMixingOrder.PermCycles
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling

open scoped BigOperators Topology
open MeasureTheory Filter RefreshPath

noncomputable section

namespace TothMixing

/-! ### Section 4: Finite `L²` inner product, semigroup `HN`, log-convexity, and Nash inequality -/

def innerN {N : ℕ} (F H' : G N → ℝ) : ℝ := EN (fun π => F π * H' π)

def LN {N : ℕ} (F : G N → ℝ) (π : G N) : ℝ := F π - KN F π

lemma EN_const {N : ℕ} (c : ℝ) : EN (fun _ : G N => c) = c := by
  simp only [EN, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) c

lemma EN_add {N : ℕ} (F H' : G N → ℝ) : EN (fun π => F π + H' π) = EN F + EN H' := by
  simp [EN, Finset.sum_add_distrib, mul_add]

lemma EN_sub {N : ℕ} (F H' : G N → ℝ) : EN (fun π => F π - H' π) = EN F - EN H' := by
  simp [EN, Finset.sum_sub_distrib, mul_sub]

lemma EN_smul {N : ℕ} (c : ℝ) (F : G N → ℝ) : EN (fun π => c * F π) = c * EN F := by
  simp only [EN, ← Finset.mul_sum]; ring

lemma EN_nonneg {N : ℕ} {F : G N → ℝ} (hF : ∀ π, 0 ≤ F π) : 0 ≤ EN F :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun π _ => hF π)

lemma EN_mono {N : ℕ} {F H' : G N → ℝ} (h : ∀ π, F π ≤ H' π) : EN F ≤ EN H' :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => h π) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma EN_mul_right {N : ℕ} (σ : G N) (F : G N → ℝ) : EN (fun π => F (π * σ)) = EN F := by
  unfold EN; congr 1
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => rfl

lemma EN_mul_left {N : ℕ} (σ : G N) (F : G N → ℝ) : EN (fun π => F (σ * π)) = EN F := by
  unfold EN; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

lemma EN_inv {N : ℕ} (F : G N → ℝ) : EN (fun π => F π⁻¹) = EN F := by
  unfold EN; congr 1
  exact Fintype.sum_equiv (Equiv.inv (G N)) _ _ fun _ => rfl

lemma innerN_comm {N : ℕ} (F H' : G N → ℝ) : innerN F H' = innerN H' F := by
  simp only [innerN, mul_comm]

lemma innerN_nonneg {N : ℕ} (F : G N → ℝ) : 0 ≤ innerN F F :=
  EN_nonneg fun π => mul_self_nonneg (F π)

lemma innerN_add_left {N : ℕ} (F₁ F₂ H' : G N → ℝ) :
    innerN (fun π => F₁ π + F₂ π) H' = innerN F₁ H' + innerN F₂ H' := by
  simp only [innerN, add_mul, EN_add]

lemma innerN_add_right {N : ℕ} (F H₁ H₂ : G N → ℝ) :
    innerN F (fun π => H₁ π + H₂ π) = innerN F H₁ + innerN F H₂ := by
  simp only [innerN, mul_add, EN_add]

lemma innerN_sub_left {N : ℕ} (F₁ F₂ H' : G N → ℝ) :
    innerN (fun π => F₁ π - F₂ π) H' = innerN F₁ H' - innerN F₂ H' := by
  simp only [innerN, sub_mul, EN_sub]

lemma innerN_sub_right {N : ℕ} (F H₁ H₂ : G N → ℝ) :
    innerN F (fun π => H₁ π - H₂ π) = innerN F H₁ - innerN F H₂ := by
  simp only [innerN, mul_sub, EN_sub]

lemma innerN_smul_left {N : ℕ} (c : ℝ) (F H' : G N → ℝ) :
    innerN (fun π => c * F π) H' = c * innerN F H' := by
  simp only [innerN, mul_assoc, EN_smul]

lemma innerN_smul_right {N : ℕ} (c : ℝ) (F H' : G N → ℝ) :
    innerN F (fun π => c * H' π) = c * innerN F H' := by
  rw [innerN_comm, innerN_smul_left, innerN_comm]

lemma innerN_cs {N : ℕ} (F H' : G N → ℝ) : (innerN F H') ^ 2 ≤ innerN F F * innerN H' H' := by
  simp only [innerN, EN, mul_pow, ← sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (G N))) F H'
  have hnn : 0 ≤ (((N.factorial : ℝ)⁻¹) ^ 2) := sq_nonneg _
  have hrew : ((N.factorial : ℝ)⁻¹ * ∑ π : G N, F π ^ 2) *
      ((N.factorial : ℝ)⁻¹ * ∑ π : G N, H' π ^ 2) =
      ((N.factorial : ℝ)⁻¹) ^ 2 * ((∑ π : G N, F π ^ 2) * (∑ π : G N, H' π ^ 2)) := by ring
  rw [hrew]; exact mul_le_mul_of_nonneg_left hcs hnn

lemma KN_const {N : ℕ} (hN : 0 < N) (c : ℝ) : KN (fun _ : G N => c) = fun _ => c := by
  funext π
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [KN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpos.ne']

lemma KN_add {N : ℕ} (F H' : G N → ℝ) : KN (fun π => F π + H' π) = fun π => KN F π + KN H' π := by
  funext π; simp [KN, Finset.sum_add_distrib, mul_add]

lemma KN_smul {N : ℕ} (c : ℝ) (F : G N → ℝ) : KN (fun π => c * F π) = fun π => c * KN F π := by
  funext π; simp only [KN, ← Finset.mul_sum]; ring

lemma KN_selfAdj {N : ℕ} (F H' : G N → ℝ) : innerN F (KN H') = innerN (KN F) H' := by
  simp only [innerN, KN, EN]
  have h1 : ∑ π : G N, F π * (((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, H' (π * Equiv.swap a b)) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ π : G N, F π * H' (π * Equiv.swap a b) := by
    simp_rw [← mul_assoc, mul_comm (F _), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun π _ => mul_comm _ _
  have h2 : ∑ π : G N, (((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, F (π * Equiv.swap a b)) * H' π =
      ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ∑ π : G N, F (π * Equiv.swap a b) * H' π := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, h2]; congr 2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun π => ?_
  simp [mul_assoc]

lemma EN_KN {N : ℕ} (hN : 0 < N) (F : G N → ℝ) : EN (KN F) = EN F := by
  have h := KN_selfAdj (fun _ : G N => (1 : ℝ)) F
  rw [KN_const hN] at h
  simpa [innerN] using h

lemma LN_selfAdj {N : ℕ} (F H' : G N → ℝ) : innerN F (LN H') = innerN (LN F) H' := by
  change innerN F (fun π => H' π - KN H' π) = innerN (fun π => F π - KN F π) H'
  rw [innerN_sub_right, innerN_sub_left, KN_selfAdj]

lemma LN_const {N : ℕ} (hN : 0 < N) (c : ℝ) : LN (fun _ : G N => c) = fun _ => 0 := by
  funext π; dsimp only [LN]; rw [KN_const hN]; ring

lemma LN_add {N : ℕ} (F H' : G N → ℝ) : LN (fun π => F π + H' π) = fun π => LN F π + LN H' π := by
  funext π; simp only [LN, KN_add]; ring

lemma LN_sub {N : ℕ} (F H' : G N → ℝ) : LN (fun π => F π - H' π) = fun π => LN F π - LN H' π := by
  funext π; simp only [LN, KN_sub]; ring

lemma LN_smul {N : ℕ} (c : ℝ) (F : G N → ℝ) : LN (fun π => c * F π) = fun π => c * LN F π := by
  funext π; simp only [LN, KN_smul]; ring

lemma dirichlet_eq {N : ℕ} (hN : 0 < N) (F : G N → ℝ) :
    innerN F (LN F) =
      (1 / 2 : ℝ) * EN (fun π => ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, (F π - F (π * Equiv.swap a b)) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hexp : (fun π : G N => ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, (F π - F (π * Equiv.swap a b)) ^ 2) =
      fun π => F π ^ 2 - 2 * (F π * KN F π) + KN (fun σ => F σ ^ 2) π := by
    funext π
    have h1 : ∑ a : Fin N, ∑ b : Fin N, (F π - F (π * Equiv.swap a b)) ^ 2 =
        (N : ℝ) ^ 2 * F π ^ 2 - 2 * F π * (∑ a : Fin N, ∑ b : Fin N, F (π * Equiv.swap a b)) +
        ∑ a : Fin N, ∑ b : Fin N, F (π * Equiv.swap a b) ^ 2 := by
      have hpw : ∀ a b : Fin N, (F π - F (π * Equiv.swap a b)) ^ 2 =
          F π ^ 2 - 2 * F π * F (π * Equiv.swap a b) + F (π * Equiv.swap a b) ^ 2 := fun a b => by ring
      simp_rw [hpw, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [h1, KN, KN]; field_simp [hNpos.ne']
  rw [hexp, EN_add, EN_sub, EN_smul, EN_KN hN]
  simp only [innerN, LN, mul_sub, EN_sub, ← sq]; ring

lemma dirichlet_nonneg {N : ℕ} (hN : 0 < N) (F : G N → ℝ) : 0 ≤ innerN F (LN F) := by
  rw [dirichlet_eq hN]
  refine mul_nonneg (by norm_num) (EN_nonneg fun π => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ?_)
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

lemma KN_iter_bound_general {N : ℕ} (hN : 0 < N) (F : G N → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, ∀ π : G N, |(KN^[j] F) π| ≤ M := by
  let M : ℝ := (Finset.univ : Finset (G N)).sup' ⟨1, Finset.mem_univ 1⟩ (fun π => |F π|)
  have hM_nn : 0 ≤ M := (abs_nonneg (F 1)).trans (Finset.le_sup' (f := fun π => |F π|) (Finset.mem_univ 1))
  refine ⟨M, hM_nn, fun j => ?_⟩
  induction j with
  | zero => intro π; exact Finset.le_sup' (f := fun π => |F π|) (Finset.mem_univ π)
  | succ j ih => intro π; rw [Function.iterate_succ_apply']; exact KN_bound hN hM_nn ih π

lemma summable_HN_terms {N : ℕ} (hN : 0 < N) (t : ℝ) (F : G N → ℝ) (π : G N) :
    Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (KN^[j] F) π) := by
  obtain ⟨M, hM, hbd⟩ := KN_iter_bound_general hN F
  refine Summable.of_norm_bounded ((summable_pow_div_fact |t|).mul_right M) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hbd j π) (div_nonneg (pow_nonneg (abs_nonneg t) j) (Nat.cast_nonneg _))

lemma HN_zero {N : ℕ} (F : G N → ℝ) : HN 0 F = F := by
  funext π; rw [HN, neg_zero, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0 fun j hj => by simp [zero_pow hj]]
  simp

lemma HN_add {N : ℕ} (hN : 0 < N) (t : ℝ) (F H' : G N → ℝ) :
    HN t (fun π => F π + H' π) = fun π => HN t F π + HN t H' π := by
  funext π; simp only [HN, ← mul_add]; congr 1
  have hiter : ∀ j : ℕ, (KN^[j] (fun σ => F σ + H' σ)) = fun σ => (KN^[j] F) σ + (KN^[j] H') σ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ', Function.comp_apply, ih, KN_add]; rfl
  simp_rw [hiter, mul_add]
  exact (summable_HN_terms hN t F π).tsum_add (summable_HN_terms hN t H' π)

lemma HN_smul {N : ℕ} (_hN : 0 < N) (t c : ℝ) (F : G N → ℝ) :
    HN t (fun π => c * F π) = fun π => c * HN t F π := by
  funext π; simp only [HN]
  have hiter : ∀ j : ℕ, (KN^[j] (fun σ => c * F σ)) = fun σ => c * (KN^[j] F) σ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ', Function.comp_apply, ih, KN_smul]; rfl
  simp_rw [hiter, ← mul_assoc, mul_comm _ c, mul_assoc, tsum_mul_left]
  ring

lemma HN_sub {N : ℕ} (hN : 0 < N) (t : ℝ) (F H' : G N → ℝ) :
    HN t (fun π => F π - H' π) = fun π => HN t F π - HN t H' π := by
  have h1 : (fun π => F π - H' π) = fun π => F π + (-1 : ℝ) * H' π := by funext π; ring
  rw [h1, HN_add hN, HN_smul hN]; funext π; ring

lemma HN_const {N : ℕ} (hN : 0 < N) (t c : ℝ) : HN t (fun _ : G N => c) = fun _ => c := by
  funext π; rw [HN]
  have hiter : ∀ j : ℕ, (KN^[j] (fun _ : G N => c)) = fun _ => c := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ', Function.comp_apply, ih, KN_const hN]
  simp_rw [hiter, tsum_mul_right]
  have hsum : (∑' j : ℕ, t ^ j / (j.factorial : ℝ)) = Real.exp t := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hsum, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma HN_comm_KN {N : ℕ} (hN : 0 < N) (t : ℝ) (F : G N → ℝ) : HN t (KN F) = KN (HN t F) := by
  funext π
  have hs : ∀ a b : Fin N, Summable (fun j : ℕ =>
      Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] F) (π * Equiv.swap a b))) :=
    fun a b => (summable_HN_terms hN t F (π * Equiv.swap a b)).mul_left _
  have hR : KN (HN t F) π =
      ((N : ℝ) ^ 2)⁻¹ * ∑' j : ℕ, ∑ a : Fin N, ∑ b : Fin N,
        Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] F) (π * Equiv.swap a b)) := by
    unfold KN HN
    congr 1
    have hinner : ∀ a : Fin N, ∑ b : Fin N,
        Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (KN^[j] F) (π * Equiv.swap a b) =
        ∑' j : ℕ, ∑ b : Fin N, Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] F) (π * Equiv.swap a b)) := fun a => by
      simp_rw [← tsum_mul_left]
      exact (Summable.tsum_finsetSum fun b _ => hs a b).symm
    simp_rw [hinner]
    exact (Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hs a b).symm
  rw [hR, HN, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← Function.iterate_succ_apply KN j F, Function.iterate_succ_apply' KN j F, KN]
  simp only [← Finset.mul_sum]; ring

lemma HN_comm_LN {N : ℕ} (hN : 0 < N) (t : ℝ) (F : G N → ℝ) : HN t (LN F) = LN (HN t F) := by
  funext π
  change HN t (fun σ => F σ - KN F σ) π = HN t F π - KN (HN t F) π
  rw [HN_sub hN, HN_comm_KN hN]

lemma HN_comm_linear {N : ℕ} (hN : 0 < N) (T : (G N → ℝ) → (G N → ℝ))
    (hadd : ∀ F H', T (fun π => F π + H' π) = fun π => T F π + T H' π)
    (hsmul : ∀ (c : ℝ) F, T (fun π => c * F π) = fun π => c * T F π)
    (hcomm : ∀ F, T (KN F) = KN (T F)) (t : ℝ) (F : G N → ℝ) :
    T (HN t F) = HN t (T F) := by
  have hT_finset : ∀ (s : Finset (G N)) (g : G N → G N → ℝ),
      T (fun π => ∑ σ ∈ s, g σ π) = fun π => ∑ σ ∈ s, T (g σ) π := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro g
      have h0 : T (fun _ => (0 : ℝ)) = fun _ => 0 := by
        have := hsmul 0 (fun _ => (0 : ℝ)); simpa using this
      simpa using h0
    | insert a s ha ih =>
      intro g
      have hrew : (fun π => ∑ σ ∈ insert a s, g σ π) = fun π => g a π + ∑ σ ∈ s, g σ π :=
        funext fun π => Finset.sum_insert ha
      rw [hrew, hadd, ih]
      funext π; exact (Finset.sum_insert ha).symm
  have hT_rep : ∀ H' : G N → ℝ, T H' = fun π => ∑ σ : G N, H' σ * T (fun τ => if τ = σ then 1 else 0) π := by
    intro H'
    have hdec : H' = fun τ => ∑ σ : G N, H' σ * (if τ = σ then (1 : ℝ) else 0) :=
      funext fun τ => by simp
    conv_lhs => rw [hdec]
    rw [hT_finset]
    funext π; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hsmul]
  have hiter : ∀ j : ℕ, T (KN^[j] F) = KN^[j] (T F) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', hcomm, ih]; exact (Function.iterate_succ_apply' KN j (T F)).symm
  funext π
  rw [hT_rep (HN t F)]
  simp only [HN]
  have hs : ∀ σ : G N, Summable (fun j : ℕ =>
      (Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] F) σ)) *
      T (fun τ => if τ = σ then 1 else 0) π) :=
    fun σ => ((summable_HN_terms hN t F σ).mul_left _).mul_right _
  have h1 : ∀ σ : G N, (Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (KN^[j] F) σ) *
      T (fun τ => if τ = σ then 1 else 0) π =
      ∑' j : ℕ, (Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] F) σ)) *
        T (fun τ => if τ = σ then 1 else 0) π :=
    fun σ => by rw [← tsum_mul_left, ← tsum_mul_right]
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum fun σ _ => hs σ, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← hiter j, hT_rep (KN^[j] F)]
  simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring

lemma HN_selfAdj {N : ℕ} (hN : 0 < N) (t : ℝ) (F H' : G N → ℝ) :
    innerN F (HN t H') = innerN (HN t F) H' := by
  have hiter : ∀ j : ℕ, innerN F (KN^[j] H') = innerN (KN^[j] F) H' := fun j => by
    induction j generalizing F H' with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', KN_selfAdj, ih, ← Function.iterate_succ_apply]
  simp only [innerN, EN, HN]
  congr 1
  have hL : ∑ π : G N, F π * (Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (KN^[j] H') π) =
      Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * ∑ π : G N, F π * (KN^[j] H') π := by
    have hs : ∀ π : G N, Summable (fun j : ℕ =>
        F π * (Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] H') π))) :=
      fun π => ((summable_HN_terms hN t H' π).mul_left _).mul_left _
    have hrew : ∀ π : G N, F π * (Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (KN^[j] H') π) =
        ∑' j : ℕ, F π * (Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] H') π)) :=
      fun π => by rw [← tsum_mul_left, ← tsum_mul_left]
    simp_rw [hrew]
    rw [← Summable.tsum_finsetSum fun π _ => hs π, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => by ring
  have hR : ∑ π : G N, (Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (KN^[j] F) π) * H' π =
      Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * ∑ π : G N, (KN^[j] F) π * H' π := by
    have hs : ∀ π : G N, Summable (fun j : ℕ =>
        (Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] F) π)) * H' π) :=
      fun π => ((summable_HN_terms hN t F π).mul_left _).mul_right _
    have hrew : ∀ π : G N, (Real.exp (-t) * ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (KN^[j] F) π) * H' π =
        ∑' j : ℕ, (Real.exp (-t) * (t ^ j / (j.factorial : ℝ) * (KN^[j] F) π)) * H' π :=
      fun π => by rw [← tsum_mul_left, ← tsum_mul_right]
    simp_rw [hrew]
    rw [← Summable.tsum_finsetSum fun π _ => hs π, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => by ring
  rw [hL, hR]; congr 1
  refine tsum_congr fun j => ?_
  have hj := hiter j
  simp only [innerN, EN] at hj
  have hne : ((N.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
  rw [mul_left_cancel₀ hne hj]

lemma EN_HN {N : ℕ} (hN : 0 < N) (t : ℝ) (F : G N → ℝ) : EN (HN t F) = EN F := by
  have h := HN_selfAdj hN t (fun _ : G N => (1 : ℝ)) F
  rw [HN_const hN] at h
  simpa [innerN] using h

/-! Power-series differentiation of `t ↦ HN t F π` -/

lemma pow_sub_linear_bound (t h : ℝ) (hh : |h| ≤ 1) (j : ℕ) :
    |(t + h) ^ j - t ^ j - (j : ℝ) * t ^ (j - 1) * h| ≤ |h| ^ 2 * (|t| + 1) ^ j := by
  cases j with
  | zero => simp [sq_nonneg]
  | succ j =>
    cases j with
    | zero => simp; positivity
    | succ m =>
      have hbin : (t + h) ^ (m + 2) = ∑ k ∈ Finset.range (m + 3),
          ((m + 2).choose k : ℝ) * t ^ (m + 2 - k) * h ^ k := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsplit : ∑ k ∈ Finset.range (m + 3), ((m + 2).choose k : ℝ) * t ^ (m + 2 - k) * h ^ k =
          t ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h +
          ∑ k ∈ Finset.Ico 2 (m + 3), ((m + 2).choose k : ℝ) * t ^ (m + 2 - k) * h ^ k := by
        rw [show Finset.range (m + 3) = insert 0 (insert 1 (Finset.Ico 2 (m + 3))) by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp [Nat.choose_zero_right, Nat.choose_one_right, add_assoc]
      have hdiff : (t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h =
          ∑ k ∈ Finset.Ico 2 (m + 3), ((m + 2).choose k : ℝ) * t ^ (m + 2 - k) * h ^ k := by
        rw [hbin, hsplit]; ring
      rw [show (m + 2 - 1 : ℕ) = m + 1 by omega, hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Ico 2 (m + 3),
          |((m + 2).choose k : ℝ) * t ^ (m + 2 - k) * h ^ k| ≤
            |h| ^ 2 * (((m + 2).choose k : ℝ) * |t| ^ (m + 2 - k)) := fun k hk => by
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
        have hhk : |h| ^ k ≤ |h| ^ 2 := by
          rw [show k = 2 + (k - 2) by omega, pow_add]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg h) hh)
        calc ((m + 2).choose k : ℝ) * |t| ^ (m + 2 - k) * |h| ^ k
            ≤ ((m + 2).choose k : ℝ) * |t| ^ (m + 2 - k) * |h| ^ 2 :=
              mul_le_mul_of_nonneg_left hhk (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg t) _))
          _ = |h| ^ 2 * (((m + 2).choose k : ℝ) * |t| ^ (m + 2 - k)) := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsub : Finset.Ico 2 (m + 3) ⊆ Finset.range (m + 3) := fun k hk =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg t) _)).trans_eq ?_
      rw [add_comm |t| 1, add_pow]; refine Finset.sum_congr rfl fun k _ => by ring

lemma hasDerivAt_HN {N : ℕ} (hN : 0 < N) (F : G N → ℝ) (t : ℝ) (π : G N) :
    HasDerivAt (fun s => HN s F π) (-LN (HN t F) π) t := by
  let S : ℝ → ℝ := fun s => ∑' j : ℕ, s ^ j / (j.factorial : ℝ) * (KN^[j] F) π
  let S' : ℝ := ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (KN^[j + 1] F) π
  have hS_deriv : HasDerivAt S S' t := by
    obtain ⟨M, hM, hbd⟩ := KN_iter_bound_general hN F
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let C : ℝ := M * Real.exp (|t| + 1) + 1
    have hCpos : 0 < C := by positivity
    refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hCpos), fun h hh0 hdist => ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist
    have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hdist (min_le_left _ _)).le
    have hheps : |h| < ε / C := lt_of_lt_of_le hdist (min_le_right _ _)
    have hhne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh0
    have hS'_eq : S' = ∑' j : ℕ, ((j : ℝ) * t ^ (j - 1)) / (j.factorial : ℝ) * (KN^[j] F) π := by
      have hs1 : Summable (fun j : ℕ => ((j : ℝ) * t ^ (j - 1)) / (j.factorial : ℝ) * (KN^[j] F) π) := by
        have hshift : (fun j : ℕ => (((j + 1 : ℕ) : ℝ) * t ^ ((j + 1) - 1)) / ((j + 1).factorial : ℝ) * (KN^[j + 1] F) π) =
            fun j => t ^ j / (j.factorial : ℝ) * (KN^[j + 1] F) π := by
          funext j
          rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          field_simp [hne]
        have hs0 : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (KN^[j + 1] F) π) := by
          simpa [Function.iterate_succ_apply] using summable_HN_terms hN t (KN F) π
        exact (summable_nat_add_iff 1).mp (by rwa [hshift])
      rw [← hs1.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
      refine tsum_congr fun j => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      field_simp [hne]
    have hs_th := summable_HN_terms hN (t + h) F π
    have hs_t := summable_HN_terms hN t F π
    have hs_d : Summable (fun j : ℕ => ((j : ℝ) * t ^ (j - 1)) / (j.factorial : ℝ) * (KN^[j] F) π * h) := by
      have hshift : (fun j : ℕ => (((j + 1 : ℕ) : ℝ) * t ^ ((j + 1) - 1)) / ((j + 1).factorial : ℝ) * (KN^[j + 1] F) π * h) =
          fun j => (t ^ j / (j.factorial : ℝ) * (KN^[j + 1] F) π) * h := by
        funext j; rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        field_simp [hne]
      have hs0 : Summable (fun j : ℕ => (t ^ j / (j.factorial : ℝ) * (KN^[j + 1] F) π) * h) := by
        simpa [Function.iterate_succ_apply] using (summable_HN_terms hN t (KN F) π).mul_right h
      exact (summable_nat_add_iff 1).mp (by rwa [hshift])
    have hdiff : S (t + h) - S t - h * S' =
        ∑' j : ℕ, (((t + h) ^ j - t ^ j - (j : ℝ) * t ^ (j - 1) * h) / (j.factorial : ℝ)) * (KN^[j] F) π := by
      dsimp only [S]
      rw [hS'_eq, mul_comm h, ← tsum_mul_right, ← hs_th.tsum_sub hs_t, ← (hs_th.sub hs_t).tsum_sub hs_d]
      refine tsum_congr fun j => by ring
    have hmaj : Summable (fun j : ℕ => |h| ^ 2 * M * ((|t| + 1) ^ j / (j.factorial : ℝ))) :=
      (summable_pow_div_fact (|t| + 1)).mul_left _
    have habs : |S (t + h) - S t - h * S'| ≤ |h| ^ 2 * M * Real.exp (|t| + 1) := by
      rw [hdiff, ← Real.norm_eq_abs]
      have hterm_le : ∀ j : ℕ, ‖(((t + h) ^ j - t ^ j - (j : ℝ) * t ^ (j - 1) * h) / (j.factorial : ℝ)) * (KN^[j] F) π‖ ≤
          |h| ^ 2 * M * ((|t| + 1) ^ j / (j.factorial : ℝ)) := fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
        have h1 := div_le_div_of_nonneg_right (pow_sub_linear_bound t h hh1 j) (Nat.cast_nonneg j.factorial)
        have h2 := mul_le_mul h1 (hbd j π) (abs_nonneg _) (by positivity)
        exact h2.trans_eq (by ring)
      have hs_err : Summable (fun j : ℕ =>
          ‖(((t + h) ^ j - t ^ j - (j : ℝ) * t ^ (j - 1) * h) / (j.factorial : ℝ)) * (KN^[j] F) π‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj
      refine (norm_tsum_le_tsum_norm hs_err).trans ((hs_err.tsum_le_tsum hterm_le hmaj).trans_eq ?_)
      rw [tsum_mul_left, tsum_pow_div_fact]
    rw [Real.dist_eq, smul_eq_mul, show h⁻¹ * (S (t + h) - S t) - S' = h⁻¹ * (S (t + h) - S t - h * S') by
      field_simp [hhne], abs_mul, abs_inv]
    calc |h|⁻¹ * |S (t + h) - S t - h * S'|
        ≤ |h|⁻¹ * (|h| ^ 2 * M * Real.exp (|t| + 1)) := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| * (M * Real.exp (|t| + 1)) := by field_simp [abs_ne_zero.mpr hhne]
      _ ≤ |h| * C := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg h)
      _ < ε := (lt_div_iff₀ hCpos).mp hheps
  have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t :=
    (hasDerivAt_neg t).exp.congr_deriv (by ring)
  have hprod := hexp.fun_mul hS_deriv
  change HasDerivAt (fun s => Real.exp (-s) * S s) (-LN (HN t F) π) t
  convert hprod using 1
  have hS'_eq_KN : Real.exp (-t) * S' = KN (HN t F) π := by
    rw [← HN_comm_KN hN t F, HN]
    rfl
  rw [LN, ← hS'_eq_KN, HN]; dsimp only [S]; ring

lemma HN_semigroup {N : ℕ} (hN : 0 < N) (s t : ℝ) (F : G N → ℝ) :
    HN (s + t) F = HN s (HN t F) := by
  let u := s + t
  have hderiv : ∀ r : ℝ, ∀ π : G N, HasDerivAt (fun x => HN (u - x) (HN x F) π) 0 r := by
    intro r π
    have hrep : ∀ (x : ℝ) (τ : G N), HN (u - x) (HN x F) τ =
        ∑ σ : G N, HN x F σ * HN (u - x) (fun ρ => if ρ = σ then 1 else 0) τ := by
      intro x τ
      have hdec : HN x F = fun ρ => ∑ σ : G N, HN x F σ * (if ρ = σ then (1 : ℝ) else 0) :=
        funext fun ρ => by simp
      have hlin : ∀ (s' : Finset (G N)) (g : G N → G N → ℝ),
          HN (u - x) (fun ρ => ∑ σ ∈ s', g σ ρ) = fun ρ => ∑ σ ∈ s', HN (u - x) (g σ) ρ := fun s' => by
        classical
        induction s' using Finset.induction_on with
        | empty => intro g; simpa using HN_const hN (u - x) 0
        | insert a s' ha ih =>
          intro g
          have hrew : (fun ρ => ∑ σ ∈ insert a s', g σ ρ) = fun ρ => g a ρ + ∑ σ ∈ s', g σ ρ :=
            funext fun ρ => Finset.sum_insert ha
          rw [hrew, HN_add hN, ih]
          funext ρ; exact (Finset.sum_insert ha).symm
      conv_lhs => rw [hdec, hlin]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [HN_smul hN]
    have hfun_eq : (fun x => HN (u - x) (HN x F) π) =
        fun x => ∑ σ : G N, HN x F σ * HN (u - x) (fun τ => if τ = σ then 1 else 0) π := funext fun x => hrep x π
    rw [hfun_eq]
    have hsum_d : HasDerivAt (fun x => ∑ σ : G N, HN x F σ * HN (u - x) (fun τ => if τ = σ then 1 else 0) π)
        (∑ σ : G N, ((-LN (HN r F) σ) * HN (u - r) (fun τ => if τ = σ then 1 else 0) π +
          HN r F σ * (LN (HN (u - r) (fun τ => if τ = σ then 1 else 0)) π))) r := by
      refine HasDerivAt.fun_sum fun σ _ => ?_
      have h1 := hasDerivAt_HN hN F r σ
      have h2 : HasDerivAt (fun x => HN (u - x) (fun τ => if τ = σ then 1 else 0) π)
          (LN (HN (u - r) (fun τ => if τ = σ then 1 else 0)) π) r := by
        have hc := (hasDerivAt_HN hN (fun τ => if τ = σ then 1 else 0) (u - r) π).comp r
          ((hasDerivAt_const r u).sub (hasDerivAt_id r))
        exact hc.congr_deriv (by ring)
      exact h1.fun_mul h2
    convert hsum_d using 1
    rw [Finset.sum_add_distrib]
    have hA : ∑ σ : G N, (-LN (HN r F) σ) * HN (u - r) (fun τ => if τ = σ then 1 else 0) π =
        -HN (u - r) (LN (HN r F)) π := by
      have hdec : LN (HN r F) = fun τ => ∑ σ : G N, LN (HN r F) σ * (if τ = σ then (1 : ℝ) else 0) :=
        funext fun τ => by simp
      have hlin : ∀ (s' : Finset (G N)) (g : G N → G N → ℝ),
          HN (u - r) (fun τ => ∑ σ ∈ s', g σ τ) = fun τ => ∑ σ ∈ s', HN (u - r) (g σ) τ := fun s' => by
        classical
        induction s' using Finset.induction_on with
        | empty => intro g; simpa using HN_const hN (u - r) 0
        | insert a s' ha ih =>
          intro g
          have hrew : (fun τ => ∑ σ ∈ insert a s', g σ τ) = fun τ => g a τ + ∑ σ ∈ s', g σ τ :=
            funext fun τ => Finset.sum_insert ha
          rw [hrew, HN_add hN, ih]
          funext τ; exact (Finset.sum_insert ha).symm
      conv_rhs => rw [hdec, hlin]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [HN_smul hN]; ring
    have hB : ∑ σ : G N, HN r F σ * LN (HN (u - r) (fun τ => if τ = σ then 1 else 0)) π =
        LN (HN (u - r) (HN r F)) π := by
      have hdec : HN (u - r) (HN r F) = fun τ =>
          ∑ σ : G N, HN r F σ * HN (u - r) (fun ρ => if ρ = σ then 1 else 0) τ := funext fun τ => hrep r τ
      have hlinL : ∀ (s' : Finset (G N)) (g : G N → G N → ℝ),
          LN (fun τ => ∑ σ ∈ s', g σ τ) = fun τ => ∑ σ ∈ s', LN (g σ) τ := fun s' => by
        classical
        induction s' using Finset.induction_on with
        | empty => intro g; simpa using LN_const hN 0
        | insert a s' ha ih =>
          intro g
          have hrew : (fun τ => ∑ σ ∈ insert a s', g σ τ) = fun τ => g a τ + ∑ σ ∈ s', g σ τ :=
            funext fun τ => Finset.sum_insert ha
          rw [hrew, LN_add, ih]
          funext τ; exact (Finset.sum_insert ha).symm
      conv_rhs => rw [hdec, hlinL]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [LN_smul]
    rw [hA, hB, HN_comm_LN hN]; ring
  funext π
  have hconst := is_const_of_deriv_eq_zero (fun r => (hderiv r π).differentiableAt)
    (fun r => (hderiv r π).deriv) t 0
  simp only [u, add_sub_cancel_right, sub_zero, HN_zero] at hconst
  exact hconst.symm

/-! Energy `ϕ(t) = innerN (HN t F) (HN t F)`, its derivatives, log-convexity, and Nash inequality -/

lemma hasDerivAt_energy {N : ℕ} (hN : 0 < N) (F : G N → ℝ) (t : ℝ) :
    HasDerivAt (fun s => innerN (HN s F) (HN s F)) (-2 * innerN (HN t F) (LN (HN t F))) t := by
  simp only [innerN, EN]
  have hd : HasDerivAt (fun s => ((N.factorial : ℝ)⁻¹) * ∑ π : G N, HN s F π * HN s F π)
      (((N.factorial : ℝ)⁻¹) * ∑ π : G N, ((-LN (HN t F) π) * HN t F π + HN t F π * (-LN (HN t F) π))) t :=
    (HasDerivAt.fun_sum fun π _ => (hasDerivAt_HN hN F t π).mul (hasDerivAt_HN hN F t π)).const_mul _
  convert hd using 1
  rw [← mul_assoc, mul_comm (-2 : ℝ), mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun π _ => by ring

lemma hasDerivAt_energy_deriv {N : ℕ} (hN : 0 < N) (F : G N → ℝ) (t : ℝ) :
    HasDerivAt (fun s => -2 * innerN (HN s F) (LN (HN s F)))
      (4 * innerN (LN (HN t F)) (LN (HN t F))) t := by
  have hrew : (fun s => -2 * innerN (HN s F) (LN (HN s F))) =
      fun s => (-2 * ((N.factorial : ℝ)⁻¹)) * ∑ π : G N, HN s F π * HN s (LN F) π := by
    funext s; simp only [innerN, EN, HN_comm_LN hN]; ring
  rw [hrew]
  have hd : HasDerivAt (fun s => (-2 * ((N.factorial : ℝ)⁻¹)) * ∑ π : G N, HN s F π * HN s (LN F) π)
      ((-2 * ((N.factorial : ℝ)⁻¹)) * ∑ π : G N,
        ((-LN (HN t F) π) * HN t (LN F) π + HN t F π * (-LN (HN t (LN F)) π))) t :=
    (HasDerivAt.fun_sum fun π _ => (hasDerivAt_HN hN F t π).mul (hasDerivAt_HN hN (LN F) t π)).const_mul _
  convert hd using 1
  have hsym : innerN (HN t F) (LN (LN (HN t F))) = innerN (LN (HN t F)) (LN (HN t F)) :=
    LN_selfAdj (HN t F) (LN (HN t F))
  simp_rw [HN_comm_LN hN]
  have hsplit : ∑ π : G N, ((-LN (HN t F) π) * LN (HN t F) π + HN t F π * (-LN (LN (HN t F)) π)) =
      -(∑ π : G N, LN (HN t F) π * LN (HN t F) π) - ∑ π : G N, HN t F π * LN (LN (HN t F)) π := by
    rw [Finset.sum_add_distrib]
    simp_rw [neg_mul, mul_neg, Finset.sum_neg_distrib]; ring
  rw [hsplit]
  have hne : ((N.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
  simp only [innerN, EN] at hsym ⊢
  rw [mul_left_cancel₀ hne hsym]; ring

lemma energy_antitone {N : ℕ} (hN : 0 < N) (F : G N → ℝ) :
    Antitone (fun s => innerN (HN s F) (HN s F)) :=
  antitone_of_deriv_nonpos (fun s => (hasDerivAt_energy hN F s).differentiableAt) fun s => by
    rw [(hasDerivAt_energy hN F s).deriv]
    linarith [dirichlet_nonneg hN (HN s F)]

lemma HN_L2_contr {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) (F : G N → ℝ) :
    innerN (HN s F) (HN s F) ≤ innerN F F := by
  have h := energy_antitone hN F hs
  simpa [HN_zero] using h

lemma energy_log_convex_lower {N : ℕ} (hN : 0 < N) (F : G N → ℝ)
    (hpos : 0 < innerN F F) {t : ℝ} (ht : 0 ≤ t) :
    innerN F F * Real.exp (-2 * t * innerN F (LN F) / innerN F F) ≤ innerN (HN t F) (HN t F) := by
  let ϕ : ℝ → ℝ := fun s => innerN (HN s F) (HN s F)
  let ϕ' : ℝ → ℝ := fun s => -2 * innerN (HN s F) (LN (HN s F))
  let ϕ'' : ℝ → ℝ := fun s => 4 * innerN (LN (HN s F)) (LN (HN s F))
  have hstep : ∀ ε : ℝ, 0 < ε →
      (ϕ 0 + ε) * Real.exp (t * ϕ' 0 / (ϕ 0 + ε)) ≤ ϕ t + ε := by
    intro ε hε
    let ϕe : ℝ → ℝ := fun s => ϕ s + ε
    have hϕe_pos : ∀ s, 0 < ϕe s := fun s => add_pos_of_nonneg_of_pos (innerN_nonneg _) hε
    let r : ℝ → ℝ := fun s => ϕ' s / ϕe s
    have hr_deriv : ∀ s, HasDerivAt r ((ϕ'' s * ϕe s - (ϕ' s) ^ 2) / (ϕe s) ^ 2) s := fun s =>
      ((hasDerivAt_energy_deriv hN F s).fun_div ((hasDerivAt_energy hN F s).add_const ε)
        (hϕe_pos s).ne').congr_deriv (by dsimp only [ϕ'', ϕe, ϕ, ϕ']; ring)
    have hr_mono : Monotone r :=
      monotone_of_deriv_nonneg (fun s => (hr_deriv s).differentiableAt) fun s => by
        rw [(hr_deriv s).deriv]
        refine div_nonneg ?_ (sq_nonneg _)
        have hcs := innerN_cs (HN s F) (LN (HN s F))
        have hnn : 0 ≤ innerN (LN (HN s F)) (LN (HN s F)) := innerN_nonneg _
        dsimp only [ϕ'', ϕe, ϕ, ϕ']; nlinarith
    let g : ℝ → ℝ := fun s => Real.log (ϕe s) - r 0 * s
    have hg_deriv : ∀ s, HasDerivAt g (r s - r 0) s := fun s => by
      have h1 := ((hasDerivAt_energy hN F s).add_const ε).log (hϕe_pos s).ne'
      have h2 := (hasDerivAt_id s).const_mul (r 0)
      exact (h1.fun_sub h2).congr_deriv (by dsimp only [r, ϕ', ϕe, ϕ]; ring)
    have hg_mono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hg_deriv s).deriv]; linarith [hr_mono (le_of_lt (by simpa using hs))])
    have hgt : g 0 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht
    have hlog : Real.log (ϕe 0) + r 0 * t ≤ Real.log (ϕe t) := by
      dsimp only [g] at hgt; linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add, Real.exp_log (hϕe_pos 0), Real.exp_log (hϕe_pos t)] at hexp
    have hmul : r 0 * t = t * ϕ' 0 / (ϕ 0 + ε) := by dsimp only [r, ϕe]; ring
    rwa [hmul] at hexp
  have hϕ0 : ϕ 0 = innerN F F := by simp [ϕ, HN_zero]
  have hϕ'0 : ϕ' 0 = -2 * innerN F (LN F) := by simp [ϕ', HN_zero]
  have hseq : ∀ n : ℕ,
      (innerN F F + ((n + 1 : ℕ) : ℝ)⁻¹) *
        Real.exp (t * (-2 * innerN F (LN F)) / (innerN F F + ((n + 1 : ℕ) : ℝ)⁻¹)) ≤
      innerN (HN t F) (HN t F) + ((n + 1 : ℕ) : ℝ)⁻¹ := fun n => by
    have h := hstep (((n + 1 : ℕ) : ℝ)⁻¹) (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
    rwa [hϕ0, hϕ'0] at h
  have hzero : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hL : Tendsto (fun n : ℕ => (innerN F F + ((n + 1 : ℕ) : ℝ)⁻¹) *
      Real.exp (t * (-2 * innerN F (LN F)) / (innerN F F + ((n + 1 : ℕ) : ℝ)⁻¹))) atTop
      (𝓝 (innerN F F * Real.exp (-2 * t * innerN F (LN F) / innerN F F))) := by
    have h1 : Tendsto (fun n : ℕ => innerN F F + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (innerN F F)) := by
      simpa using tendsto_const_nhds.add hzero
    have h2 : Tendsto (fun n : ℕ => t * (-2 * innerN F (LN F)) / (innerN F F + ((n + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (-2 * t * innerN F (LN F) / innerN F F)) := by
      have := (tendsto_const_nhds (x := t * (-2 * innerN F (LN F)))).div h1 hpos.ne'
      convert this using 2; ring
    exact h1.mul (Real.continuous_exp.continuousAt.tendsto.comp h2)
  have hR : Tendsto (fun n : ℕ => innerN (HN t F) (HN t F) + ((n + 1 : ℕ) : ℝ)⁻¹) atTop
      (𝓝 (innerN (HN t F) (HN t F))) := by
    simpa using tendsto_const_nhds.add hzero
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hseq)

lemma nash_upper_finite {N : ℕ} (hN : 0 < N) {F : G N → ℝ} {B t : ℝ}
    (hB : 1 ≤ B) (ht : 0 ≤ t) (hF2 : innerN F F ≤ 4)
    (T : ℕ → (G N → ℝ) → (G N → ℝ))
    (hcomm : ∀ k, 1 ≤ k → k ≤ Nat.ceil (1 + t) + 1 → ∀ s, T k (HN s F) = HN s (T k F))
    (hdir : ∀ k, 1 ≤ k → k ≤ Nat.ceil (1 + t) + 1 → ∀ u : G N → ℝ,
      innerN u (fun π => u π - T k u π) ≤ 4 * (k : ℝ) * innerN u (LN u))
    (hdecay : ∀ k, 1 ≤ k → k ≤ Nat.ceil (1 + t) + 1 → innerN (T k F) (T k F) ≤ (B / (k : ℝ)) ^ 2) :
    Real.sqrt (innerN (HN t F) (HN t F)) ≤ 40 * B / (1 + t) := by
  let ϕ : ℝ → ℝ := fun s => innerN (HN s F) (HN s F)
  let ϕ' : ℝ → ℝ := fun s => -2 * innerN (HN s F) (LN (HN s F))
  by_contra hgt
  push Not at hgt
  have hϕ_pos : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 < ϕ s := fun s hs => by
    have hge : ϕ t ≤ ϕ s := energy_antitone hN F hs.2
    have hsq : 0 < Real.sqrt (ϕ t) := lt_trans (by positivity) hgt
    have ht_pos : 0 < ϕ t := by
      by_contra hle; push Not at hle
      rw [Real.sqrt_eq_zero_of_nonpos hle] at hsq; linarith
    exact lt_of_lt_of_le ht_pos hge
  have hsqrt_gt : ∀ s ∈ Set.Icc (0 : ℝ) t, 40 * B / (1 + t) < Real.sqrt (ϕ s) := fun s hs =>
    lt_of_lt_of_le hgt (Real.sqrt_le_sqrt (energy_antitone hN F hs.2))
  have hsqrt_le2 : ∀ s ∈ Set.Icc (0 : ℝ) t, Real.sqrt (ϕ s) ≤ 2 := fun s hs => by
    have hle4 : ϕ s ≤ 4 := (HN_L2_contr hN hs.1 F).trans hF2
    calc Real.sqrt (ϕ s) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hle4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiff_ineq : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ϕ s * Real.sqrt (ϕ s) / (16 * B) ≤ -ϕ' s := by
    intro s hs
    have hsp : 0 < Real.sqrt (ϕ s) := Real.sqrt_pos.mpr (hϕ_pos s hs)
    let k : ℕ := Nat.ceil (2 * B / Real.sqrt (ϕ s))
    have hk_ge1 : 1 ≤ k := by
      have : 0 < 2 * B / Real.sqrt (ϕ s) := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
    have hk_le_max : k ≤ Nat.ceil (1 + t) + 1 := by
      have h1 : 2 * B / Real.sqrt (ϕ s) < 1 + t := by
        rw [div_lt_iff₀ hsp]
        have h2 := hsqrt_gt s hs
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + t)] at h2
        linarith
      exact (Nat.ceil_le.mpr (h1.le.trans (Nat.le_ceil (1 + t)))).trans (Nat.le_succ _)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
    have hk_lo : 2 * B / Real.sqrt (ϕ s) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_hi : (k : ℝ) ≤ 4 * B / Real.sqrt (ϕ s) := by
      have hge1 : 1 ≤ 2 * B / Real.sqrt (ϕ s) := by
        rw [le_div_iff₀ hsp]; linarith [hsqrt_le2 s hs]
      have hlt : (k : ℝ) < 2 * B / Real.sqrt (ϕ s) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2x : 4 * B / Real.sqrt (ϕ s) = 2 * (2 * B / Real.sqrt (ϕ s)) := by ring
      linarith
    let u := HN s F
    have hsplit : ϕ s = innerN u (T k u) + innerN u (fun π => u π - T k u π) := by
      dsimp only [ϕ, u]; rw [innerN_sub_right]; ring
    have hT_bd : innerN (T k u) (T k u) ≤ (B / (k : ℝ)) ^ 2 := by
      dsimp only [u]; rw [hcomm k hk_ge1 hk_le_max s]
      exact (HN_L2_contr hN hs.1 (T k F)).trans (hdecay k hk_ge1 hk_le_max)
    have hcs1 : innerN u (T k u) ≤ Real.sqrt (ϕ s) * (B / (k : ℝ)) := by
      have hsq : (innerN u (T k u)) ^ 2 ≤ (Real.sqrt (ϕ s) * (B / (k : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hϕ_pos s hs).le]
        exact (innerN_cs u (T k u)).trans (mul_le_mul_of_nonneg_left hT_bd (hϕ_pos s hs).le)
      exact le_of_sq_le_sq hsq (by positivity)
    have hBk : B / (k : ℝ) ≤ Real.sqrt (ϕ s) / 2 := by
      rw [div_le_div_iff₀ hk_pos zero_lt_two]
      have := (div_le_iff₀ hsp).mp hk_lo; linarith
    have hterm1 : innerN u (T k u) ≤ ϕ s / 2 := by
      calc innerN u (T k u) ≤ Real.sqrt (ϕ s) * (Real.sqrt (ϕ s) / 2) :=
            hcs1.trans (mul_le_mul_of_nonneg_left hBk hsp.le)
        _ = ϕ s / 2 := by rw [← mul_div_assoc, Real.mul_self_sqrt (hϕ_pos s hs).le]
    have hterm2 : ϕ s / 2 ≤ 2 * (k : ℝ) * (-ϕ' s) := by
      have hd := hdir k hk_ge1 hk_le_max u
      have hrew : 4 * (k : ℝ) * innerN u (LN u) = 2 * (k : ℝ) * (-ϕ' s) := by
        dsimp only [ϕ', u]; ring
      linarith
    have hneg_nn : 0 ≤ -ϕ' s := by dsimp only [ϕ']; linarith [dirichlet_nonneg hN (HN s F)]
    have hterm3 : ϕ s / 2 ≤ 2 * (4 * B / Real.sqrt (ϕ s)) * (-ϕ' s) :=
      hterm2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_hi zero_le_two) hneg_nn)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * B)]
    have h4 := mul_le_mul_of_nonneg_right hterm3 hsp.le
    have h5 : 2 * (4 * B / Real.sqrt (ϕ s)) * (-ϕ' s) * Real.sqrt (ϕ s) = 8 * B * (-ϕ' s) := by
      field_simp [hsp.ne']; ring
    rw [h5] at h4; linarith
  let ψ : ℝ → ℝ := fun s => (Real.sqrt (ϕ s))⁻¹ - s / (32 * B)
  have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt ψ (-ϕ' s / (2 * ϕ s * Real.sqrt (ϕ s)) - 1 / (32 * B)) s := fun s hs => by
    have h1 := (hasDerivAt_energy hN F s).sqrt (hϕ_pos s hs).ne'
    have hsp := Real.sqrt_pos.mpr (hϕ_pos s hs)
    have h2 := h1.fun_inv hsp.ne'
    have h3 := (hasDerivAt_id s).div_const (32 * B)
    have hsub := h2.fun_sub h3
    exact hsub.congr_deriv (by
      rw [Real.sq_sqrt (hϕ_pos s hs).le]
      dsimp only [ϕ, ϕ']; field_simp [hsp.ne', (hϕ_pos s hs).ne'])
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' : s ∈ Set.Icc 0 t := interior_subset hs
        rw [(hψ_deriv s hs').deriv]
        have hϕp := hϕ_pos s hs'
        have hsp := Real.sqrt_pos.mpr hϕp
        have hd := hdiff_ineq s hs'
        have hge : 1 / (32 * B) ≤ -ϕ' s / (2 * ϕ s * Real.sqrt (ϕ s)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * B)).mp hd
          linarith
        linarith)
  have hψt : ψ 0 ≤ ψ t := hψ_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hψ0 : (1 / 2 : ℝ) ≤ ψ 0 := by
    dsimp only [ψ]; rw [zero_div, sub_zero]
    have hsp0 : 0 < Real.sqrt (ϕ 0) := Real.sqrt_pos.mpr (hϕ_pos 0 ⟨le_rfl, ht⟩)
    have hle2 := hsqrt_le2 0 ⟨le_rfl, ht⟩
    rw [one_div]; exact (inv_le_inv₀ zero_lt_two hsp0).mpr hle2
  have hinv : (1 + t) / (32 * B) ≤ (Real.sqrt (ϕ t))⁻¹ := by
    dsimp only [ψ] at hψt
    have h1 : 1 / (32 * B) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    have h2 : (1 + t) / (32 * B) = 1 / (32 * B) + t / (32 * B) := add_div 1 t (32 * B)
    linarith
  have hspt : 0 < Real.sqrt (ϕ t) := Real.sqrt_pos.mpr (hϕ_pos t ⟨ht, le_rfl⟩)
  have hle32 : Real.sqrt (ϕ t) ≤ 32 * B / (1 + t) := by
    have h1 := (inv_le_inv₀ (inv_pos.mpr hspt) (by positivity : (0 : ℝ) < (1 + t) / (32 * B))).mpr hinv
    simpa [inv_inv, inv_div] using h1
  have h32_lt_40 : 32 * B / (1 + t) < 40 * B / (1 + t) := by
    rw [div_lt_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 + t)]; linarith
  linarith

/-! ### Section 5: Explicit lower-bound witness `g_t` and finite-to-infinite lower bound -/

def hTent (t x : ℝ) : ℝ := max 0 (1 / (2 * t) - |x - 5 / (2 * t)|)

def gTest (t : ℝ) (p : Y) : ℝ := ⨆ i : ℕ, hTent t (p i)

lemma hTent_nonneg (t x : ℝ) : 0 ≤ hTent t x := le_max_left _ _

lemma hTent_le {t : ℝ} (ht : 0 < t) (x : ℝ) : hTent t x ≤ 1 / (2 * t) := by
  unfold hTent; refine max_le (by positivity) ?_; linarith [abs_nonneg (x - 5 / (2 * t))]

lemma hTent_lip (t x y : ℝ) : |hTent t x - hTent t y| ≤ |x - y| := by
  unfold hTent
  have h1 : |(1 / (2 * t) - |x - 5 / (2 * t)|) - (1 / (2 * t) - |y - 5 / (2 * t)|)| ≤ |x - y| := by
    rw [show (1 / (2 * t) - |x - 5 / (2 * t)|) - (1 / (2 * t) - |y - 5 / (2 * t)|) =
      |y - 5 / (2 * t)| - |x - 5 / (2 * t)| by ring]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
      rw [show y - 5 / (2 * t) - (x - 5 / (2 * t)) = -(x - y) by ring, abs_neg])
  rw [abs_le] at h1 ⊢
  constructor
  · have : max 0 (1 / (2 * t) - |y - 5 / (2 * t)|) ≤ max 0 (1 / (2 * t) - |x - 5 / (2 * t)|) + |x - y| :=
      max_le (by linarith [le_max_left (0 : ℝ) (1 / (2 * t) - |x - 5 / (2 * t)|), abs_nonneg (x - y)])
        (by linarith [le_max_right (0 : ℝ) (1 / (2 * t) - |x - 5 / (2 * t)|)])
    linarith
  · have : max 0 (1 / (2 * t) - |x - 5 / (2 * t)|) ≤ max 0 (1 / (2 * t) - |y - 5 / (2 * t)|) + |x - y| :=
      max_le (by linarith [le_max_left (0 : ℝ) (1 / (2 * t) - |y - 5 / (2 * t)|), abs_nonneg (x - y)])
        (by linarith [le_max_right (0 : ℝ) (1 / (2 * t) - |y - 5 / (2 * t)|)])
    linarith

lemma hTent_pos_iff {t : ℝ} (_ht : 0 < t) (x : ℝ) :
    0 < hTent t x ↔ 2 / t < x ∧ x < 3 / t := by
  unfold hTent
  rw [lt_max_iff]
  simp only [lt_self_iff_false, false_or, sub_pos, abs_lt]
  constructor
  · intro ⟨h1, h2⟩; constructor <;> linarith [show 5 / (2 * t) - 1 / (2 * t) = 2 / t by ring,
      show 5 / (2 * t) + 1 / (2 * t) = 3 / t by ring]
  · intro ⟨h1, h2⟩; constructor <;> linarith [show 5 / (2 * t) - 1 / (2 * t) = 2 / t by ring,
      show 5 / (2 * t) + 1 / (2 * t) = 3 / t by ring]

lemma hTent_zero_at_zero {t : ℝ} (ht : 0 < t) : hTent t 0 = 0 := by
  apply le_antisymm _ (hTent_nonneg t 0)
  by_contra hpos; push Not at hpos
  have := ((hTent_pos_iff ht 0).mp hpos).1
  linarith [div_pos (by norm_num : (0 : ℝ) < 2) ht]

lemma gTest_nonneg {t : ℝ} (ht : 0 < t) (p : Y) : 0 ≤ gTest t p :=
  (hTent_nonneg t (p 0)).trans (le_ciSup ⟨1 / (2 * t), Set.forall_mem_range.mpr fun i => hTent_le ht (p i)⟩ 0)

lemma gTest_le {t : ℝ} (ht : 0 < t) (p : Y) : gTest t p ≤ 1 / (2 * t) :=
  ciSup_le fun i => hTent_le ht (p i)

lemma gTest_bl {t : ℝ} (ht : 4 ≤ t) : bl (gTest t) := by
  have ht0 : 0 < t := by linarith
  refine ⟨fun p => ?_, fun x y a ha => ?_⟩
  · rw [abs_of_nonneg (gTest_nonneg ht0 p)]
    exact (gTest_le ht0 p).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  · have hbdx : BddAbove (Set.range fun i => hTent t (x i)) :=
      ⟨1 / (2 * t), Set.forall_mem_range.mpr fun i => hTent_le ht0 (x i)⟩
    have hbdy : BddAbove (Set.range fun i => hTent t (y i)) :=
      ⟨1 / (2 * t), Set.forall_mem_range.mpr fun i => hTent_le ht0 (y i)⟩
    rw [abs_le]; constructor
    · have : gTest t y ≤ gTest t x + a := ciSup_le fun i => by
        have h1 := (abs_le.mp (hTent_lip t (x i) (y i))).1
        have h2 := le_ciSup hbdx i
        dsimp only [gTest]; linarith [ha i]
      linarith
    · have : gTest t x ≤ gTest t y + a := ciSup_le fun i => by
        have h1 := (abs_le.mp (hTent_lip t (x i) (y i))).2
        have h2 := le_ciSup hbdy i
        dsimp only [gTest]; linarith [ha i]
      linarith

lemma gTest_measurable {t : ℝ} (ht : 0 < t) : Measurable (gTest t) := by
  let S : ℕ → Y → ℝ := fun M p =>
    (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ (fun i => hTent t (p i))
  have hS_meas : ∀ M : ℕ, Measurable (S M) := fun M => by
    induction M with
    | zero =>
      have : S 0 = fun p => hTent t (p 0) := by funext p; simp [S]
      rw [this]
      exact measurable_const.max (measurable_const.sub (((measurable_pi_apply 0).sub measurable_const).abs))
    | succ M ih =>
      have : S (M + 1) = fun p => max (S M p) (hTent t (p (M + 1))) := by
        funext p; dsimp only [S]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun i hi => ?_
          have hlt : i < M + 2 := Finset.mem_range.mp hi
          by_cases heq : i = M + 1
          · subst heq; exact le_max_right _ _
          · exact (Finset.le_sup' (f := fun j => hTent t (p j)) (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
        · exact max_le (Finset.sup'_le _ _ fun i hi =>
              Finset.le_sup' (f := fun j => hTent t (p j)) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)))
            (Finset.le_sup' (f := fun j => hTent t (p j)) (Finset.mem_range.mpr (by omega)))
      rw [this]
      exact ih.max (measurable_const.max (measurable_const.sub
        (((measurable_pi_apply (M + 1)).sub measurable_const).abs)))
  refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun p => ?_)
  have hbdd : BddAbove (Set.range fun i => hTent t (p i)) :=
    ⟨1 / (2 * t), Set.forall_mem_range.mpr fun i => hTent_le ht (p i)⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (f := fun i => hTent t (p i)) (by linarith : gTest t p - ε < gTest t p)
  refine ⟨i₀, fun M hM => ?_⟩
  have hle : S M p ≤ gTest t p := Finset.sup'_le _ _ fun i _ => le_ciSup hbdd i
  have hge : hTent t (p i₀) ≤ S M p :=
    Finset.le_sup' (f := fun i => hTent t (p i)) (Finset.mem_range.mpr (by omega))
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

lemma gTest_PN_eq_sup' {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) (π : G N) :
    gTest t (PN N π) =
      (cycles π).sup' ⟨cyc π ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        (fun C => hTent t ((C.card : ℝ) / (N : ℝ))) := by
  let hne : (cycles π).Nonempty := ⟨cyc π ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hbdd : BddAbove (Set.range fun i => hTent t (PN N π i)) :=
    ⟨1 / (2 * t), Set.forall_mem_range.mpr fun i => hTent_le ht _⟩
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    by_cases hi : i < ((cycMultiset π).sort (· ≥ ·)).length
    · have hmemL : ((cycMultiset π).sort (· ≥ ·)).getD i 0 ∈ (cycMultiset π).sort (· ≥ ·) := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have hmemM : ((cycMultiset π).sort (· ≥ ·)).getD i 0 ∈ cycMultiset π :=
        (Multiset.mem_sort (r := (· ≥ ·))).mp hmemL
      have hmemM' : ((cycMultiset π).sort (· ≥ ·)).getD i 0 ∈ (cycles π).val.map Finset.card :=
        cycMultiset_eq_cycles_map π ▸ hmemM
      obtain ⟨C, hC, hCeq⟩ := Multiset.mem_map.mp hmemM'
      have hPN : PN N π i = ((C.card : ℝ) / (N : ℝ)) := by
        change ((((cycMultiset π).sort (· ≥ ·)).getD i 0 : ℕ) : ℝ) / (N : ℝ) = _
        rw [hCeq]
      have hC' : C ∈ cycles π := Finset.mem_def.mpr hC
      rw [hPN]; exact Finset.le_sup' (fun C : Finset (Fin N) => hTent t ((C.card : ℝ) / (N : ℝ))) hC'
    · have hPN0 : PN N π i = 0 := by
        change ((((cycMultiset π).sort (· ≥ ·)).getD i 0 : ℕ) : ℝ) / (N : ℝ) = 0
        rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp
      rw [hPN0, hTent_zero_at_zero ht]
      exact (hTent_nonneg t _).trans (Finset.le_sup' (fun C : Finset (Fin N) => hTent t ((C.card : ℝ) / (N : ℝ)))
        (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hN⟩)))
  · refine Finset.sup'_le hne _ fun C hC => ?_
    have hmemM : C.card ∈ cycMultiset π := by
      rw [cycMultiset_eq_cycles_map]; exact Multiset.mem_map_of_mem _ hC
    have hmemL : C.card ∈ (cycMultiset π).sort (· ≥ ·) := (Multiset.mem_sort (r := (· ≥ ·))).mpr hmemM
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmemL
    have hPN : PN N π i = ((C.card : ℝ) / (N : ℝ)) := by
      change ((((cycMultiset π).sort (· ≥ ·)).getD i 0 : ℕ) : ℝ) / (N : ℝ) = _
      rw [List.getD_eq_getElem _ _ hi, hi_eq]
    rw [← hPN]; exact le_ciSup hbdd i

lemma sup'_sq_ge_sum_sub_pair {α : Type*} [DecidableEq α] (S : Finset α) (hne : S.Nonempty)
    (a : α → ℝ) (ha : ∀ c ∈ S, 0 ≤ a c) :
    (∑ c ∈ S, a c ^ 2) - (1 / 2 : ℝ) * ∑ c₁ ∈ S, ∑ c₂ ∈ S.erase c₁, a c₁ * a c₂ ≤
      (S.sup' hne a) ^ 2 := by
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_mem_eq_sup' hne a
  let M := S.sup' hne a
  have hM : a c₀ = M := hmax.symm
  have hleM : ∀ c ∈ S, a c ≤ M := fun c hc => Finset.le_sup' a hc
  have hsum_sq : ∑ c ∈ S, a c ^ 2 ≤ M ^ 2 + ∑ c ∈ S.erase c₀, M * a c := by
    rw [← Finset.add_sum_erase S (fun c => a c ^ 2) hc₀, hM]
    refine add_le_add le_rfl (Finset.sum_le_sum fun c hc => ?_)
    have hcS := Finset.mem_of_mem_erase hc
    rw [sq]; exact mul_le_mul_of_nonneg_right (hleM c hcS) (ha c hcS)
  have hpair : 2 * ∑ c ∈ S.erase c₀, M * a c ≤ ∑ c₁ ∈ S, ∑ c₂ ∈ S.erase c₁, a c₁ * a c₂ := by
    rw [← Finset.add_sum_erase S (fun c₁ => ∑ c₂ ∈ S.erase c₁, a c₁ * a c₂) hc₀, hM]
    have hsecond : ∑ c₁ ∈ S.erase c₀, M * a c₁ ≤ ∑ c₁ ∈ S.erase c₀, ∑ c₂ ∈ S.erase c₁, a c₁ * a c₂ := by
      refine Finset.sum_le_sum fun c₁ hc₁ => ?_
      have hc₀_in : c₀ ∈ S.erase c₁ := Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hc₁).1, hc₀⟩
      calc M * a c₁ = a c₁ * a c₀ := by rw [hM, mul_comm]
        _ ≤ ∑ c₂ ∈ S.erase c₁, a c₁ * a c₂ :=
            Finset.single_le_sum (fun c₂ hc₂ => mul_nonneg (ha c₁ (Finset.mem_of_mem_erase hc₁))
              (ha c₂ (Finset.mem_of_mem_erase hc₂))) hc₀_in
    linarith
  linarith

lemma integral_hTent {t : ℝ} (ht : 4 ≤ t) :
    ∫ x in (0 : ℝ)..1, hTent t x = 1 / (4 * t ^ 2) := by
  have ht0 : 0 < t := by linarith
  have ha0 : (0 : ℝ) ≤ 2 / t := by positivity
  have hab : 2 / t ≤ 5 / (2 * t) := by rw [div_le_div_iff₀ ht0 (by positivity)]; linarith
  have hbc : 5 / (2 * t) ≤ 3 / t := by rw [div_le_div_iff₀ (by positivity) ht0]; linarith
  have hc1 : 3 / t ≤ 1 := by rw [div_le_one ht0]; linarith
  have hcont : Continuous (hTent t) :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have hint : ∀ u v : ℝ, IntervalIntegrable (hTent t) volume u v := fun u v => hcont.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (2 / t)) (hint (2 / t) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (2 / t) (5 / (2 * t))) (hint (5 / (2 * t)) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (5 / (2 * t)) (3 / t)) (hint (3 / t) 1)]
  have h1 : ∫ x in (0 : ℝ)..(2 / t), hTent t x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
      rw [Set.uIcc_of_le ha0] at hx
      by_contra hne
      have hpos : 0 < hTent t x := lt_of_le_of_ne (hTent_nonneg t x) (Ne.symm hne)
      linarith [((hTent_pos_iff ht0 x).mp hpos).1, hx.2]]
    exact intervalIntegral.integral_zero
  have h4 : ∫ x in (3 / t)..1, hTent t x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
      rw [Set.uIcc_of_le hc1] at hx
      by_contra hne
      have hpos : 0 < hTent t x := lt_of_le_of_ne (hTent_nonneg t x) (Ne.symm hne)
      linarith [((hTent_pos_iff ht0 x).mp hpos).2, hx.1]]
    exact intervalIntegral.integral_zero
  have h2 : ∫ x in (2 / t)..(5 / (2 * t)), hTent t x = 1 / (8 * t ^ 2) := by
    rw [intervalIntegral.integral_congr fun x hx => show hTent t x = x - 2 / t by
      rw [Set.uIcc_of_le hab] at hx
      unfold hTent
      rw [abs_of_nonpos (by linarith [hx.2]), max_eq_right (by linarith [hx.1, show 5 / (2 * t) - 1 / (2 * t) = 2 / t by ring])]
      ring]
    rw [intervalIntegral.integral_sub (f := fun x => x) (g := fun _ => 2 / t)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [ht0.ne']; ring
  have h3 : ∫ x in (5 / (2 * t))..(3 / t), hTent t x = 1 / (8 * t ^ 2) := by
    rw [intervalIntegral.integral_congr fun x hx => show hTent t x = 3 / t - x by
      rw [Set.uIcc_of_le hbc] at hx
      unfold hTent
      rw [abs_of_nonneg (by linarith [hx.1]), max_eq_right (by linarith [hx.2, show 5 / (2 * t) + 1 / (2 * t) = 3 / t by ring])]
      ring]
    rw [intervalIntegral.integral_sub (f := fun _ => 3 / t) (g := fun x => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    field_simp [ht0.ne']; ring
  rw [h1, h2, h3, h4]; ring

lemma integral_hTent_sq {t : ℝ} (ht : 4 ≤ t) :
    ∫ x in (0 : ℝ)..1, (hTent t x) ^ 2 = 1 / (12 * t ^ 3) := by
  have ht0 : 0 < t := by linarith
  have ha0 : (0 : ℝ) ≤ 2 / t := by positivity
  have hab : 2 / t ≤ 5 / (2 * t) := by rw [div_le_div_iff₀ ht0 (by positivity)]; linarith
  have hbc : 5 / (2 * t) ≤ 3 / t := by rw [div_le_div_iff₀ (by positivity) ht0]; linarith
  have hc1 : 3 / t ≤ 1 := by rw [div_le_one ht0]; linarith
  have hcont : Continuous (fun x => (hTent t x) ^ 2) :=
    (continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)).pow 2
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun x => (hTent t x) ^ 2) volume u v := fun u v =>
    hcont.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (2 / t)) (hint (2 / t) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (2 / t) (5 / (2 * t))) (hint (5 / (2 * t)) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (5 / (2 * t)) (3 / t)) (hint (3 / t) 1)]
  have h1 : ∫ x in (0 : ℝ)..(2 / t), (hTent t x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
      rw [Set.uIcc_of_le ha0] at hx
      have h0 : hTent t x = 0 := by
        apply le_antisymm _ (hTent_nonneg t x)
        by_contra hpos; push Not at hpos
        linarith [((hTent_pos_iff ht0 x).mp hpos).1, hx.2]
      simp [h0]]
    exact intervalIntegral.integral_zero
  have h4 : ∫ x in (3 / t)..1, (hTent t x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
      rw [Set.uIcc_of_le hc1] at hx
      have h0 : hTent t x = 0 := by
        apply le_antisymm _ (hTent_nonneg t x)
        by_contra hpos; push Not at hpos
        linarith [((hTent_pos_iff ht0 x).mp hpos).2, hx.1]
      simp [h0]]
    exact intervalIntegral.integral_zero
  have h2 : ∫ x in (2 / t)..(5 / (2 * t)), (hTent t x) ^ 2 = 1 / (24 * t ^ 3) := by
    rw [intervalIntegral.integral_congr fun x hx => show (hTent t x) ^ 2 = (x - 2 / t) ^ 2 by
      rw [Set.uIcc_of_le hab] at hx
      have hlin : hTent t x = x - 2 / t := by
        unfold hTent
        rw [abs_of_nonpos (by linarith [hx.2]), max_eq_right (by linarith [hx.1, show 5 / (2 * t) - 1 / (2 * t) = 2 / t by ring])]
        ring
      rw [hlin]]
    rw [intervalIntegral.integral_comp_sub_right (fun y => y ^ 2) (2 / t), integral_pow]
    have hcalc : (5 / (2 * t) - 2 / t) ^ 3 = 1 / (8 * t ^ 3) := by field_simp [ht0.ne']; ring
    rw [sub_self, zero_pow (by norm_num), sub_zero, hcalc]; ring
  have h3 : ∫ x in (5 / (2 * t))..(3 / t), (hTent t x) ^ 2 = 1 / (24 * t ^ 3) := by
    rw [intervalIntegral.integral_congr fun x hx => show (hTent t x) ^ 2 = (3 / t - x) ^ 2 by
      rw [Set.uIcc_of_le hbc] at hx
      have hlin : hTent t x = 3 / t - x := by
        unfold hTent
        rw [abs_of_nonneg (by linarith [hx.1]), max_eq_right (by linarith [hx.2, show 5 / (2 * t) + 1 / (2 * t) = 3 / t by ring])]
        ring
      rw [hlin]]
    rw [intervalIntegral.integral_comp_sub_left (fun y => y ^ 2) (3 / t), integral_pow]
    have hcalc : (3 / t - 5 / (2 * t)) ^ 3 = 1 / (8 * t ^ 3) := by field_simp [ht0.ne']; ring
    rw [sub_self, zero_pow (by norm_num), sub_zero, show (2 : ℕ) + 1 = 3 by norm_num, hcalc]; ring
  rw [h1, h2, h3, h4]; ring

lemma riemann_right_err {N : ℕ} (hN : 0 < N) {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |φ x - φ y| ≤ L * |x - y|) :
    |((N : ℝ)⁻¹) * (∑ ℓ ∈ Finset.Icc 1 N, φ ((ℓ : ℝ) / (N : ℝ))) - ∫ x in (0 : ℝ)..1, φ x| ≤ L / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcont : Continuous φ := Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => by
      rw [Real.dist_eq] at hy ⊢
      calc |φ y - φ x| ≤ L * |y - x| := hLip y x
        _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  have hsplit : ∫ x in (0 : ℝ)..1, φ x =
      ∑ r ∈ Finset.range N, ∫ x in ((r : ℝ) / (N : ℝ))..(((r + 1 : ℕ) : ℝ) / (N : ℝ)), φ x := by
    have hpart : ∀ k : ℕ, k ≤ N →
        ∫ x in (0 : ℝ)..((k : ℝ) / (N : ℝ)), φ x =
        ∑ r ∈ Finset.range k, ∫ x in ((r : ℝ) / (N : ℝ))..(((r + 1 : ℕ) : ℝ) / (N : ℝ)), φ x := fun k => by
      induction k with
      | zero => simp
      | succ k ihk =>
        intro hk
        rw [Finset.sum_range_succ, ← ihk (by omega)]
        exact (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _)).symm
    simpa [div_self hNpos.ne'] using hpart N le_rfl
  have hsum_eq : ∑ ℓ ∈ Finset.Icc 1 N, φ ((ℓ : ℝ) / (N : ℝ)) =
      ∑ r ∈ Finset.range N, φ (((r + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    refine Finset.sum_bij (fun ℓ _ => ℓ - 1) ?_ ?_ ?_ ?_
    · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; exact Finset.mem_range.mpr (by omega)
    · intro ℓ₁ h1 ℓ₂ h2 h; rw [Finset.mem_Icc] at h1 h2; omega
    · intro r hr; exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩
    · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Nat.sub_add_cancel hℓ.1]
  rw [hsum_eq, hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r ∈ Finset.range N,
      |(N : ℝ)⁻¹ * φ (((r + 1 : ℕ) : ℝ) / (N : ℝ)) -
        ∫ x in ((r : ℝ) / (N : ℝ))..(((r + 1 : ℕ) : ℝ) / (N : ℝ)), φ x| ≤
      (N : ℝ)⁻¹ * (L / (N : ℝ)) := fun r _ => by
    let a := (r : ℝ) / (N : ℝ)
    let b := ((r + 1 : ℕ) : ℝ) / (N : ℝ)
    have hab_sub : b - a = (N : ℝ)⁻¹ := by
      dsimp only [a, b]; rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, one_div]
    have hab : a ≤ b := by linarith [inv_pos.mpr hNpos]
    have hconst : (N : ℝ)⁻¹ * φ b = ∫ _x in a..b, φ b := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hab_sub]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable a b),
      ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := L / (N : ℝ))
      fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        rw [Real.norm_eq_abs]
        have hbx : |b - x| ≤ (N : ℝ)⁻¹ := by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]
        exact (hLip b x).trans ((mul_le_mul_of_nonneg_left hbx hL).trans_eq (by ring))
    rwa [hab_sub, abs_of_pos (inv_pos.mpr hNpos), mul_comm] at hbd
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul])

lemma varN_gTest_lower {t : ℝ} (ht : 4 ≤ t) :
    ∀ᶠ N : ℕ in atTop,
      1 / (300 * t ^ 2) ≤ EN (fun π : G N => (gTest t (PN N π) - EN (gTest t ∘ PN N)) ^ 2) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1000 * t ^ 2)
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hNbig : 1000 * t ^ 2 < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
  let F : G N → ℝ := fun π => gTest t (PN N π)
  have hvar_eq : EN (fun π : G N => (F π - EN F) ^ 2) = EN (fun π => F π ^ 2) - (EN F) ^ 2 := by
    have hpw : (fun π : G N => (F π - EN F) ^ 2) = fun π => F π ^ 2 - (2 * EN F) * F π + (EN F) ^ 2 :=
      funext fun π => by ring
    rw [hpw, EN_add, EN_sub, EN_smul, EN_const]; ring
  rw [show gTest t ∘ PN N = F from rfl, hvar_eq]
  have hF_le_sum : ∀ π : G N, F π ≤ ∑ C ∈ cycles π, hTent t ((C.card : ℝ) / (N : ℝ)) := fun π => by
    dsimp only [F]; rw [gTest_PN_eq_sup' hNpos ht0 π]
    refine Finset.sup'_le _ _ fun C hC => Finset.single_le_sum (fun _ _ => hTent_nonneg t _) hC
  have hF_sq_ge : ∀ π : G N,
      (∑ C ∈ cycles π, (hTent t ((C.card : ℝ) / (N : ℝ))) ^ 2) -
      (1 / 2 : ℝ) * ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
        hTent t ((C₁.card : ℝ) / (N : ℝ)) * hTent t ((C₂.card : ℝ) / (N : ℝ)) ≤ F π ^ 2 := fun π => by
    dsimp only [F]; rw [gTest_PN_eq_sup' hNpos ht0 π]
    exact sup'_sq_ge_sum_sub_pair _ _ _ fun _ _ => hTent_nonneg t _
  let μ : ℝ := ∑ ℓ ∈ Finset.Icc 1 N, hTent t ((ℓ : ℝ) / (N : ℝ)) / (ℓ : ℝ)
  let S2 : ℝ := ∑ ℓ ∈ Finset.Icc 1 N, (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2 / (ℓ : ℝ)
  have hEF_le : EN F ≤ μ := by
    refine (EN_mono hF_le_sum).trans_eq ?_
    simpa [μ] using EN_sum_cycles N (fun ℓ => hTent t ((ℓ : ℝ) / (N : ℝ)))
  have hEF_nn : 0 ≤ EN F := EN_nonneg fun π => gTest_nonneg ht0 _
  have hEF2_ge : S2 - (1 / 2 : ℝ) * μ ^ 2 ≤ EN (fun π => F π ^ 2) := by
    have h1 := EN_mono hF_sq_ge
    rw [EN_sub, EN_smul] at h1
    have hA : EN (fun π : G N => ∑ C ∈ cycles π, (hTent t ((C.card : ℝ) / (N : ℝ))) ^ 2) = S2 :=
      EN_sum_cycles N (fun ℓ => (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2)
    have hB : EN (fun π : G N => ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
        hTent t ((C₁.card : ℝ) / (N : ℝ)) * hTent t ((C₂.card : ℝ) / (N : ℝ))) ≤ μ ^ 2 := by
      rw [EN_sum_pair_cycles N (fun ℓ₁ ℓ₂ => hTent t ((ℓ₁ : ℝ) / (N : ℝ)) * hTent t ((ℓ₂ : ℝ) / (N : ℝ)))]
      have hterm_eq : ∀ ℓ₁ ∈ Finset.Icc 1 N, ∀ ℓ₂ ∈ Finset.Icc 1 (N - ℓ₁),
          hTent t ((ℓ₁ : ℝ) / (N : ℝ)) * hTent t ((ℓ₂ : ℝ) / (N : ℝ)) / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ)) =
          (hTent t ((ℓ₁ : ℝ) / (N : ℝ)) / (ℓ₁ : ℝ)) * (hTent t ((ℓ₂ : ℝ) / (N : ℝ)) / (ℓ₂ : ℝ)) :=
        fun _ _ _ _ => by ring
      rw [Finset.sum_congr rfl fun ℓ₁ h1 => Finset.sum_congr rfl fun ℓ₂ h2 => hterm_eq ℓ₁ h1 ℓ₂ h2]
      calc ∑ ℓ₁ ∈ Finset.Icc 1 N, ∑ ℓ₂ ∈ Finset.Icc 1 (N - ℓ₁),
              (hTent t ((ℓ₁ : ℝ) / (N : ℝ)) / (ℓ₁ : ℝ)) * (hTent t ((ℓ₂ : ℝ) / (N : ℝ)) / (ℓ₂ : ℝ))
          ≤ ∑ ℓ₁ ∈ Finset.Icc 1 N, ∑ ℓ₂ ∈ Finset.Icc 1 N,
              (hTent t ((ℓ₁ : ℝ) / (N : ℝ)) / (ℓ₁ : ℝ)) * (hTent t ((ℓ₂ : ℝ) / (N : ℝ)) / (ℓ₂ : ℝ)) :=
            Finset.sum_le_sum fun ℓ₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.sub_le N ℓ₁))
              (fun _ _ _ => mul_nonneg (div_nonneg (hTent_nonneg t _) (Nat.cast_nonneg _))
                (div_nonneg (hTent_nonneg t _) (Nat.cast_nonneg _)))
        _ = μ ^ 2 := by simp only [μ, sq, Finset.sum_mul_sum]
    linarith
  have hvar_ge : S2 - (3 / 2 : ℝ) * μ ^ 2 ≤ EN (fun π => F π ^ 2) - (EN F) ^ 2 := by
    have hsq : (EN F) ^ 2 ≤ μ ^ 2 := sq_le_sq' (by linarith [hEF_nn, hEF_le]) hEF_le
    linarith
  -- Bound `μ` above and `S2` below using Riemann sums
  have hμ_le : μ ≤ (t / 2) * (1 / (4 * t ^ 2) + 1 / (N : ℝ)) := by
    have hpt : ∀ ℓ ∈ Finset.Icc 1 N, hTent t ((ℓ : ℝ) / (N : ℝ)) / (ℓ : ℝ) ≤
        (t / 2) * ((N : ℝ)⁻¹ * hTent t ((ℓ : ℝ) / (N : ℝ))) := fun ℓ hℓ => by
      by_cases hpos : 0 < hTent t ((ℓ : ℝ) / (N : ℝ))
      · have hlo : 2 / t < (ℓ : ℝ) / (N : ℝ) := ((hTent_pos_iff ht0 _).mp hpos).1
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hℓ).1
        have hinv : (ℓ : ℝ)⁻¹ ≤ (t / 2) * (N : ℝ)⁻¹ := by
          have h1 : 2 * (N : ℝ) < t * (ℓ : ℝ) := by
            have := (div_lt_div_iff₀ ht0 hNR).mp hlo; linarith
          rw [← one_div, show (t / 2) * (N : ℝ)⁻¹ = t / (2 * (N : ℝ)) by ring,
            div_le_div_iff₀ hℓpos (by positivity)]
          linarith
        calc hTent t ((ℓ : ℝ) / (N : ℝ)) / (ℓ : ℝ) = hTent t ((ℓ : ℝ) / (N : ℝ)) * (ℓ : ℝ)⁻¹ := div_eq_mul_inv _ _
          _ ≤ hTent t ((ℓ : ℝ) / (N : ℝ)) * ((t / 2) * (N : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hinv hpos.le
          _ = (t / 2) * ((N : ℝ)⁻¹ * hTent t ((ℓ : ℝ) / (N : ℝ))) := by ring
      · have h0 : hTent t ((ℓ : ℝ) / (N : ℝ)) = 0 := le_antisymm (not_lt.mp hpos) (hTent_nonneg t _)
        simp [h0]
    have hsum := (Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.mul_sum, ← Finset.mul_sum])
    have herr := riemann_right_err hNpos zero_le_one (fun x y => by simpa using hTent_lip t x y)
    rw [integral_hTent ht] at herr
    have hub : (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 N, hTent t ((ℓ : ℝ) / (N : ℝ)) ≤ 1 / (4 * t ^ 2) + 1 / (N : ℝ) := by
      linarith [(abs_le.mp herr).2]
    exact hsum.trans (mul_le_mul_of_nonneg_left hub (by positivity))
  have hS2_ge : (t / 3) * (1 / (12 * t ^ 3) - 1 / (t * (N : ℝ))) ≤ S2 := by
    have hpt : ∀ ℓ ∈ Finset.Icc 1 N,
        (t / 3) * ((N : ℝ)⁻¹ * (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2) ≤
          (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2 / (ℓ : ℝ) := fun ℓ hℓ => by
      by_cases hpos : 0 < hTent t ((ℓ : ℝ) / (N : ℝ))
      · have hhi : (ℓ : ℝ) / (N : ℝ) < 3 / t := ((hTent_pos_iff ht0 _).mp hpos).2
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hℓ).1
        have hinv : (t / 3) * (N : ℝ)⁻¹ ≤ (ℓ : ℝ)⁻¹ := by
          have h1 : t * (ℓ : ℝ) < 3 * (N : ℝ) := by
            have := (div_lt_div_iff₀ hNR ht0).mp hhi; linarith
          rw [show (t / 3) * (N : ℝ)⁻¹ = t / (3 * (N : ℝ)) by ring, ← one_div (ℓ : ℝ),
            div_le_div_iff₀ (by positivity) hℓpos]
          linarith
        calc (t / 3) * ((N : ℝ)⁻¹ * (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2)
            = (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2 * ((t / 3) * (N : ℝ)⁻¹) := by ring
          _ ≤ (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2 * (ℓ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
          _ = (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2 / (ℓ : ℝ) := (div_eq_mul_inv _ _).symm
      · have h0 : hTent t ((ℓ : ℝ) / (N : ℝ)) = 0 := le_antisymm (not_lt.mp hpos) (hTent_nonneg t _)
        simp [h0]
    have hsum : (t / 3) * ((N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 N, (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2) ≤ S2 := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum hpt
    have hLip2 : ∀ x y, |(hTent t x) ^ 2 - (hTent t y) ^ 2| ≤ (1 / t) * |x - y| := fun x y => by
      rw [show (hTent t x) ^ 2 - (hTent t y) ^ 2 = (hTent t x + hTent t y) * (hTent t x - hTent t y) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (hTent_nonneg t x) (hTent_nonneg t y))]
      have hadd : hTent t x + hTent t y ≤ 1 / t := by
        linarith [hTent_le ht0 x, hTent_le ht0 y, show 1 / (2 * t) + 1 / (2 * t) = 1 / t by ring]
      exact mul_le_mul hadd (hTent_lip t x y) (abs_nonneg _) (by positivity)
    have herr := riemann_right_err hNpos (by positivity : 0 ≤ 1 / t) hLip2
    rw [integral_hTent_sq ht, div_div] at herr
    have hlb : 1 / (12 * t ^ 3) - 1 / (t * (N : ℝ)) ≤
        (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 N, (hTent t ((ℓ : ℝ) / (N : ℝ))) ^ 2 := by
      linarith [(abs_le.mp herr).1]
    exact (mul_le_mul_of_nonneg_left hlb (by positivity)).trans hsum
  -- Combine numerical bounds using `1000 * t^2 < N`
  have h1N : 1 / (N : ℝ) < 1 / (1000 * t ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) hNbig
  have hμ_num : μ ≤ (1004 / 8000 : ℝ) / t := by
    have : 1 / (4 * t ^ 2) + 1 / (N : ℝ) ≤ (251 / 1000 : ℝ) / t ^ 2 := by
      have : 1 / (4 * t ^ 2) + 1 / (1000 * t ^ 2) = (251 / 1000 : ℝ) / t ^ 2 := by field_simp [ht0.ne']; ring
      linarith
    calc μ ≤ (t / 2) * ((251 / 1000 : ℝ) / t ^ 2) := hμ_le.trans (mul_le_mul_of_nonneg_left this (by positivity))
      _ = (1004 / 8000 : ℝ) / t := by field_simp [ht0.ne']; ring
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun ℓ _ => div_nonneg (hTent_nonneg t _) (Nat.cast_nonneg _)
  have hS2_num : (247 / 9000 : ℝ) / t ^ 2 ≤ S2 := by
    have h2 : 1 / (t * (N : ℝ)) < 1 / (1000 * t ^ 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hNbig, ht0]
    have h3 : (247 / 3000 : ℝ) / t ^ 3 ≤ 1 / (12 * t ^ 3) - 1 / (t * (N : ℝ)) := by
      have : 1 / (12 * t ^ 3) - 1 / (1000 * t ^ 3) = (247 / 3000 : ℝ) / t ^ 3 := by field_simp [ht0.ne']; ring
      linarith
    calc (247 / 9000 : ℝ) / t ^ 2 = (t / 3) * ((247 / 3000 : ℝ) / t ^ 3) := by field_simp [ht0.ne']; ring
      _ ≤ (t / 3) * (1 / (12 * t ^ 3) - 1 / (t * (N : ℝ))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ S2 := hS2_ge
  have hμ2 : μ ^ 2 ≤ ((1004 / 8000 : ℝ) / t) ^ 2 :=
    sq_le_sq' (by linarith [hμ_nn, hμ_num]) hμ_num
  have hfin : 1 / (300 * t ^ 2) ≤ (247 / 9000 : ℝ) / t ^ 2 - (3 / 2 : ℝ) * ((1004 / 8000 : ℝ) / t) ^ 2 := by
    have hconst : (1 / 300 : ℝ) ≤ 247 / 9000 - (3 / 2) * (1004 / 8000) ^ 2 := by norm_num
    have hrew : (247 / 9000 : ℝ) / t ^ 2 - (3 / 2 : ℝ) * ((1004 / 8000 : ℝ) / t) ^ 2 =
        (247 / 9000 - (3 / 2) * (1004 / 8000) ^ 2) * (t ^ 2)⁻¹ := by ring
    rw [hrew, show 1 / (300 * t ^ 2) = (1 / 300 : ℝ) * (t ^ 2)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right hconst (inv_nonneg.mpr (sq_nonneg t))
  linarith

lemma dirichlet_gTest_upper {t : ℝ} (ht : 4 ≤ t) {N : ℕ} (hN : 0 < N) (hNt : t ≤ (N : ℝ)) :
    innerN (gTest t ∘ PN N) (LN (gTest t ∘ PN N)) ≤ 2 / t ^ 3 := by
  classical
  have ht0 : 0 < t := by linarith
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let F : G N → ℝ := fun π => gTest t (PN N π)
  let Ssupp : Finset ℕ := (Finset.Icc 1 N).filter fun ℓ => 2 / t < (ℓ : ℝ) / (N : ℝ) ∧ (ℓ : ℝ) / (N : ℝ) < 3 / t
  have hSsupp_card : (Ssupp.card : ℝ) ≤ (N : ℝ) / t + 1 := by
    let lo := Nat.floor (2 * (N : ℝ) / t)
    let hi := Nat.floor (3 * (N : ℝ) / t)
    have hsub : Ssupp ⊆ Finset.Icc (lo + 1) hi := by
      intro ℓ hℓ
      have hcond := (Finset.mem_filter.mp hℓ).2
      have h1 : 2 * (N : ℝ) / t < (ℓ : ℝ) := by
        have := (div_lt_div_iff₀ ht0 hNR).mp hcond.1
        rw [div_lt_iff₀ ht0]; linarith
      have h2 : (ℓ : ℝ) < 3 * (N : ℝ) / t := by
        have := (div_lt_div_iff₀ hNR ht0).mp hcond.2
        rw [lt_div_iff₀ ht0]; linarith
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have : lo < ℓ := (Nat.floor_lt (by positivity)).mpr h1
        omega
      · exact Nat.le_floor h2.le
    have hcard : Ssupp.card ≤ hi - lo := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    have hlo : 2 * (N : ℝ) / t - 1 < (lo : ℝ) := by
      linarith [Nat.lt_floor_add_one (2 * (N : ℝ) / t)]
    have hhi : (hi : ℝ) ≤ 3 * (N : ℝ) / t := Nat.floor_le (by positivity)
    by_cases hle : lo ≤ hi
    · calc (Ssupp.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := Nat.cast_le.mpr hcard
        _ = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hle
        _ ≤ (N : ℝ) / t + 1 := by linarith [show 3 * (N : ℝ) / t - (2 * (N : ℝ) / t - 1) = (N : ℝ) / t + 1 by ring]
    · have : Ssupp.card = 0 := by omega
      rw [this, Nat.cast_zero]; positivity
  have hSsupp_div : (Ssupp.card : ℝ) / (N : ℝ) ≤ 2 / t := by
    calc (Ssupp.card : ℝ) / (N : ℝ) ≤ ((N : ℝ) / t + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right hSsupp_card hNR.le
      _ = 1 / t + 1 / (N : ℝ) := by field_simp [hNR.ne']
      _ ≤ 1 / t + 1 / t := add_le_add le_rfl (one_div_le_one_div_of_le ht0 hNt)
      _ = 2 / t := by ring
  -- Pointwise bound on `(F π - F (π * swap a b))^2`
  have hdiff_sq : ∀ π : G N, ∀ a b : Fin N,
      (F π - F (π * Equiv.swap a b)) ^ 2 ≤
        (1 / (4 * t ^ 2)) *
        ((if cycLen π a ∈ Ssupp then (1 : ℝ) else 0) +
         (if cycLen π b ∈ Ssupp then (1 : ℝ) else 0) +
         (if ¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp then (1 : ℝ) else 0) +
         (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp then (1 : ℝ) else 0) +
         (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp then (1 : ℝ) else 0)) := by
    intro π a b
    by_cases heq : F π = F (π * Equiv.swap a b)
    · rw [heq, sub_self, zero_pow (by norm_num)]
      refine mul_nonneg (by positivity) ?_
      refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
        split_ifs <;> norm_num
    · have hsq_bd : (F π - F (π * Equiv.swap a b)) ^ 2 ≤ 1 / (4 * t ^ 2) := by
        have h1 := gTest_nonneg ht0 (PN N π)
        have h2 := gTest_le ht0 (PN N π)
        have h3 := gTest_nonneg ht0 (PN N (π * Equiv.swap a b))
        have h4 := gTest_le ht0 (PN N (π * Equiv.swap a b))
        have habs : |F π - F (π * Equiv.swap a b)| ≤ 1 / (2 * t) := by
          rw [abs_le]; constructor <;> linarith
        calc (F π - F (π * Equiv.swap a b)) ^ 2 = |F π - F (π * Equiv.swap a b)| ^ 2 := (sq_abs _).symm
          _ ≤ (1 / (2 * t)) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (F π - F (π * Equiv.swap a b))]) habs
          _ = 1 / (4 * t ^ 2) := by ring
      -- At least one of the 5 indicator conditions must hold
      have hone : (1 : ℝ) ≤
          (if cycLen π a ∈ Ssupp then (1 : ℝ) else 0) +
          (if cycLen π b ∈ Ssupp then (1 : ℝ) else 0) +
          (if ¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp then (1 : ℝ) else 0) +
          (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp then (1 : ℝ) else 0) +
          (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp then (1 : ℝ) else 0) := by
        by_contra hlt; push Not at hlt
        have hnone : cycLen π a ∉ Ssupp ∧ cycLen π b ∉ Ssupp ∧
            ¬(¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp) ∧
            ¬(∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp) ∧
            ¬(∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp) := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hc <;>
            · simp only [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hlt
              have hnn1 : (0 : ℝ) ≤ if cycLen π a ∈ Ssupp then 1 else 0 := by split_ifs <;> norm_num
              have hnn2 : (0 : ℝ) ≤ if cycLen π b ∈ Ssupp then 1 else 0 := by split_ifs <;> norm_num
              have hnn3 : (0 : ℝ) ≤ if ¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp then 1 else 0 := by split_ifs <;> norm_num
              have hnn4 : (0 : ℝ) ≤ if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp then 1 else 0 := by split_ifs <;> norm_num
              have hnn5 : (0 : ℝ) ≤ if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp then 1 else 0 := by split_ifs <;> norm_num
              linarith
        -- Show `F π = F (π * swap a b)`, contradicting `heq`
        have hms_same : ∀ ℓ ∈ Ssupp, ℓ ∈ cycMultiset π ↔ ℓ ∈ cycMultiset (π * Equiv.swap a b) := by
          intro ℓ hℓ
          by_cases hsc : π.SameCycle a b
          · by_cases hab : a = b
            · subst hab; rw [Equiv.swap_self, show π * Equiv.refl (Fin N) = π from mul_one π]
            · obtain ⟨_, _, himg⟩ := orbit_period_props π a
              have hb_in : b ∈ cyc π a := (mem_cyc_iff π a b).mpr hsc
              rw [himg] at hb_in
              obtain ⟨r, hr, hrb⟩ := Finset.mem_image.mp hb_in
              have hrL : r < cycLen π a := Finset.mem_range.mp hr
              have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => hab (by simpa [h0] using hrb)
              have hms := cycMultiset_mul_swap_same π a r hr0 hrL
              rw [hrb] at hms
              have hneA : ℓ ≠ cycLen π a := fun h => hnone.1 (h ▸ hℓ)
              have hner : ℓ ≠ r := fun h => hnone.2.2.2.1 ⟨r, hr0, hrL, hrb.symm, h ▸ hℓ⟩
              have hneLr : ℓ ≠ cycLen π a - r := fun h => hnone.2.2.2.2 ⟨r, hr0, hrL, hrb.symm, h ▸ hℓ⟩
              rw [hms, Multiset.mem_cons, Multiset.mem_cons]
              simp only [hner, hneLr, false_or]
              exact (Multiset.mem_erase_of_ne hneA).symm
          · have hms := cycMultiset_mul_swap_ne π a b hsc
            have hneA : ℓ ≠ cycLen π a := fun h => hnone.1 (h ▸ hℓ)
            have hneB : ℓ ≠ cycLen π b := fun h => hnone.2.1 (h ▸ hℓ)
            have hneAB : ℓ ≠ cycLen π a + cycLen π b := fun h => hnone.2.2.1 ⟨hsc, h ▸ hℓ⟩
            rw [hms, Multiset.mem_cons]
            simp only [hneAB, false_or]
            rw [Multiset.mem_erase_of_ne hneB, Multiset.mem_erase_of_ne hneA]
        have hF_le : ∀ τ₁ τ₂ : G N, (∀ ℓ ∈ Ssupp, ℓ ∈ cycMultiset τ₁ → ℓ ∈ cycMultiset τ₂) →
            F τ₁ ≤ F τ₂ := fun τ₁ τ₂ himp => by
          dsimp only [F]
          rw [gTest_PN_eq_sup' hN ht0 τ₁, gTest_PN_eq_sup' hN ht0 τ₂]
          refine Finset.sup'_le _ _ fun C hC => ?_
          by_cases hpos : 0 < hTent t ((C.card : ℝ) / (N : ℝ))
          · have hC_in : C.card ∈ Ssupp := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, (hTent_pos_iff ht0 _).mp hpos⟩
              · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC; exact cycLen_pos τ₁ x
              · exact (Finset.card_le_univ C).trans_eq (Fintype.card_fin N)
            have hmem1 : C.card ∈ cycMultiset τ₁ := by
              rw [cycMultiset_eq_cycles_map]; exact Multiset.mem_map_of_mem _ hC
            have hmem2 := himp C.card hC_in hmem1
            rw [cycMultiset_eq_cycles_map, Multiset.mem_map] at hmem2
            obtain ⟨D, hD, hDeq⟩ := hmem2
            have hD' : D ∈ cycles τ₂ := Finset.mem_def.mpr hD
            rw [← hDeq]
            exact Finset.le_sup' (fun D : Finset (Fin N) => hTent t ((D.card : ℝ) / (N : ℝ))) hD'
          · have h0 : hTent t ((C.card : ℝ) / (N : ℝ)) = 0 := le_antisymm (not_lt.mp hpos) (hTent_nonneg t _)
            rw [h0]
            exact (hTent_nonneg t _).trans (Finset.le_sup' (fun D : Finset (Fin N) => hTent t ((D.card : ℝ) / (N : ℝ)))
              (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hN⟩)))
        exact heq (le_antisymm (hF_le _ _ fun ℓ hℓ => (hms_same ℓ hℓ).mp)
          (hF_le _ _ fun ℓ hℓ => (hms_same ℓ hℓ).mpr))
      exact hsq_bd.trans (le_mul_of_one_le_right (by positivity) hone)
  -- Sum over `(a, b)` and take `EN`
  rw [dirichlet_eq hN]
  have hsum_ab : ∀ π : G N,
      ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, (F π - F (π * Equiv.swap a b)) ^ 2 ≤
      (1 / (4 * t ^ 2)) *
        (2 * ((N : ℝ)⁻¹ * ∑ C ∈ cycles π, if C.card ∈ Ssupp then (C.card : ℝ) else 0) +
         ((N : ℝ) ^ 2)⁻¹ * ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
           (if C₁.card + C₂.card ∈ Ssupp then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) +
         2 * ((Ssupp.card : ℝ) / (N : ℝ))) := by
    intro π
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hdiff_sq π a b
    simp_rw [← Finset.mul_sum] at h1
    have hsplit : ∑ a : Fin N, ∑ b : Fin N,
        ((if cycLen π a ∈ Ssupp then (1 : ℝ) else 0) +
         (if cycLen π b ∈ Ssupp then (1 : ℝ) else 0) +
         (if ¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp then (1 : ℝ) else 0) +
         (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp then (1 : ℝ) else 0) +
         (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp then (1 : ℝ) else 0)) =
      (∑ a : Fin N, ∑ _b : Fin N, if cycLen π a ∈ Ssupp then (1 : ℝ) else 0) +
      (∑ _a : Fin N, ∑ b : Fin N, if cycLen π b ∈ Ssupp then (1 : ℝ) else 0) +
      (∑ a : Fin N, ∑ b : Fin N, if ¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp then (1 : ℝ) else 0) +
      (∑ a : Fin N, ∑ b : Fin N, if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp then (1 : ℝ) else 0) +
      (∑ a : Fin N, ∑ b : Fin N, if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp then (1 : ℝ) else 0) := by
      simp only [Finset.sum_add_distrib]
    have hT1 : ∑ a : Fin N, (if cycLen π a ∈ Ssupp then (1 : ℝ) else 0) =
        ∑ C ∈ cycles π, if C.card ∈ Ssupp then (C.card : ℝ) else 0 := by
      have hbi := Finset.sum_biUnion (s := cycles π) (t := id)
        (f := fun a : Fin N => if cycLen π a ∈ Ssupp then (1 : ℝ) else 0)
        fun _ h₁ _ h₂ hne => cyc_disjoint_of_ne π h₁ h₂ hne
      rw [biUnion_cycles π] at hbi
      rw [hbi]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hca : ∀ a ∈ C, cycLen π a = C.card := fun a ha => by
        obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hC
        exact congrArg Finset.card ((cyc_eq_iff π a a₀).mpr ((mem_cyc_iff π a₀ a).mp ha).symm)
      rw [Finset.sum_congr rfl fun a ha => by rw [hca a ha]]
      simp [Finset.sum_const]
    have hT12 : (∑ a : Fin N, ∑ _b : Fin N, if cycLen π a ∈ Ssupp then (1 : ℝ) else 0) +
        (∑ _a : Fin N, ∑ b : Fin N, if cycLen π b ∈ Ssupp then (1 : ℝ) else 0) =
        2 * (N : ℝ) * ∑ C ∈ cycles π, if C.card ∈ Ssupp then (C.card : ℝ) else 0 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hT1]
      ring
    have hT3 : ∑ a : Fin N, ∑ b : Fin N,
        (if ¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp then (1 : ℝ) else 0) =
        ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
          if C₁.card + C₂.card ∈ Ssupp then (C₁.card : ℝ) * (C₂.card : ℝ) else 0 := by
      have hbi : ∀ f : Fin N → ℝ, ∑ x : Fin N, f x = ∑ C ∈ cycles π, ∑ x ∈ C, f x := fun f => by
        have h := Finset.sum_biUnion (s := cycles π) (t := id) (f := f)
          fun _ h₁ _ h₂ hne => cyc_disjoint_of_ne π h₁ h₂ hne
        rwa [biUnion_cycles π] at h
      rw [hbi]
      refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
      simp_rw [hbi (fun b => if ¬π.SameCycle _ b ∧ cycLen π _ + cycLen π b ∈ Ssupp then (1 : ℝ) else 0)]
      rw [Finset.sum_comm]
      have hC₁_zero : ∑ a ∈ C₁, ∑ b ∈ C₁,
          (if ¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
        obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hC₁
        have hsc : π.SameCycle a b := ((mem_cyc_iff π a₀ a).mp ha).symm.trans ((mem_cyc_iff π a₀ b).mp hb)
        simp [hsc]
      rw [← Finset.add_sum_erase (cycles π) _ hC₁, hC₁_zero, zero_add]
      refine Finset.sum_congr rfl fun C₂ hC₂ => ?_
      have hne : C₂ ≠ C₁ := (Finset.mem_erase.mp hC₂).1
      have hC₂m : C₂ ∈ cycles π := Finset.mem_of_mem_erase hC₂
      have hdisj := cyc_disjoint_of_ne π hC₁ hC₂m hne.symm
      have hpw : ∀ a ∈ C₁, ∀ b ∈ C₂,
          (if ¬π.SameCycle a b ∧ cycLen π a + cycLen π b ∈ Ssupp then (1 : ℝ) else 0) =
          if C₁.card + C₂.card ∈ Ssupp then 1 else 0 := fun a ha b hb => by
        obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hC₁
        obtain ⟨b₀, _, rfl⟩ := Finset.mem_image.mp hC₂m
        have hns : ¬π.SameCycle a b := fun h =>
          Finset.disjoint_left.mp hdisj ((mem_cyc_iff π a₀ b).mpr (((mem_cyc_iff π a₀ a).mp ha).trans h)) hb
        have hca : cycLen π a = (cyc π a₀).card :=
          congrArg Finset.card ((cyc_eq_iff π a a₀).mpr ((mem_cyc_iff π a₀ a).mp ha).symm)
        have hcb : cycLen π b = (cyc π b₀).card :=
          congrArg Finset.card ((cyc_eq_iff π b b₀).mpr ((mem_cyc_iff π b₀ b).mp hb).symm)
        simp [hns, hca, hcb]
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpw a ha b hb]
      simp only [Finset.sum_const, nsmul_eq_mul]; split_ifs <;> ring
    have hT4 : ∑ a : Fin N, ∑ b : Fin N,
        (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp then (1 : ℝ) else 0) ≤
        (N : ℝ) * (Ssupp.card : ℝ) := by
      have hinner : ∀ a : Fin N, ∑ b : Fin N,
          (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp then (1 : ℝ) else 0) ≤
          (Ssupp.card : ℝ) := fun a => by
        rw [Finset.sum_boole]
        norm_cast
        refine (Finset.card_le_card (s := Finset.univ.filter _)
          (t := Ssupp.image fun r => (π ^ r) a) fun b hb => ?_).trans Finset.card_image_le
        obtain ⟨r, _, _, rfl, hrS⟩ := (Finset.mem_filter.mp hb).2
        exact Finset.mem_image_of_mem _ hrS
      exact (Finset.sum_le_sum fun a _ => hinner a).trans_eq (by simp)
    have hT5 : ∑ a : Fin N, ∑ b : Fin N,
        (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp then (1 : ℝ) else 0) ≤
        (N : ℝ) * (Ssupp.card : ℝ) := by
      have hinner : ∀ a : Fin N, ∑ b : Fin N,
          (if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp then (1 : ℝ) else 0) ≤
          (Ssupp.card : ℝ) := fun a => by
        rw [Finset.sum_boole]
        norm_cast
        refine (Finset.card_le_card (s := Finset.univ.filter _)
          (t := Ssupp.image fun s => (π ^ (cycLen π a - s)) a) fun b hb => ?_).trans Finset.card_image_le
        obtain ⟨r, hr0, hrL, rfl, hsS⟩ := (Finset.mem_filter.mp hb).2
        exact Finset.mem_image.mpr ⟨cycLen π a - r, hsS, by rw [Nat.sub_sub_self hrL.le]⟩
      exact (Finset.sum_le_sum fun a _ => hinner a).trans_eq (by simp)
    have htot := (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg (N : ℝ))))
    rw [hsplit, hT12, hT3] at htot
    refine htot.trans ?_
    have hcomb : 2 * (N : ℝ) * (∑ C ∈ cycles π, if C.card ∈ Ssupp then (C.card : ℝ) else 0) +
        (∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
          if C₁.card + C₂.card ∈ Ssupp then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) +
        (∑ a : Fin N, ∑ b : Fin N, if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ r ∈ Ssupp then (1 : ℝ) else 0) +
        (∑ a : Fin N, ∑ b : Fin N, if ∃ r, 0 < r ∧ r < cycLen π a ∧ b = (π ^ r) a ∧ cycLen π a - r ∈ Ssupp then (1 : ℝ) else 0) ≤
        2 * (N : ℝ) * (∑ C ∈ cycles π, if C.card ∈ Ssupp then (C.card : ℝ) else 0) +
        (∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
          if C₁.card + C₂.card ∈ Ssupp then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) +
        2 * ((N : ℝ) * (Ssupp.card : ℝ)) := by linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb (by positivity))
      (inv_nonneg.mpr (sq_nonneg (N : ℝ)))).trans_eq ?_
    generalize ∑ C ∈ cycles π, (if C.card ∈ Ssupp then (C.card : ℝ) else 0) = X
    generalize ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
      (if C₁.card + C₂.card ∈ Ssupp then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) = Z
    have hNne : (N : ℝ) ≠ 0 := hNR.ne'
    have htne : t ≠ 0 := ht0.ne'
    field_simp [hNne, htne]
  have hEN_bd := EN_mono hsum_ab
  conv_rhs at hEN_bd => rw [EN_smul, EN_add, EN_add, EN_smul, EN_smul, EN_smul, EN_const]
  -- Evaluate the two expectations via `EN_sum_cycles` and `EN_sum_pair_cycles`
  have hE1 : EN (fun π : G N => ∑ C ∈ cycles π, if C.card ∈ Ssupp then (C.card : ℝ) else 0) = (Ssupp.card : ℝ) := by
    rw [EN_sum_cycles N (fun ℓ => if ℓ ∈ Ssupp then (ℓ : ℝ) else 0)]
    have hpw : ∀ ℓ ∈ Finset.Icc 1 N, (if ℓ ∈ Ssupp then (ℓ : ℝ) else 0) / (ℓ : ℝ) =
        if ℓ ∈ Ssupp then (1 : ℝ) else 0 := fun ℓ hℓ => by
      have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hℓ).1; omega)
      split_ifs <;> simp [hℓ0]
    rw [Finset.sum_congr rfl hpw, Finset.sum_boole]
    norm_cast; congr 1; ext ℓ; simp [Ssupp]
  have hE2 : EN (fun π : G N => ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
      if C₁.card + C₂.card ∈ Ssupp then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) ≤
      (3 * (N : ℝ) / t) * (Ssupp.card : ℝ) := by
    rw [EN_sum_pair_cycles N (fun ℓ₁ ℓ₂ => if ℓ₁ + ℓ₂ ∈ Ssupp then (ℓ₁ : ℝ) * (ℓ₂ : ℝ) else 0)]
    have hpw : ∀ ℓ₁ ∈ Finset.Icc 1 N, ∀ ℓ₂ ∈ Finset.Icc 1 (N - ℓ₁),
        (if ℓ₁ + ℓ₂ ∈ Ssupp then (ℓ₁ : ℝ) * (ℓ₂ : ℝ) else 0) / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ)) =
        if ℓ₁ + ℓ₂ ∈ Ssupp then (1 : ℝ) else 0 := fun ℓ₁ h1 ℓ₂ h2 => by
      have h10 : (ℓ₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp h1).1; omega)
      have h20 : (ℓ₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp h2).1; omega)
      split_ifs <;> simp [h10, h20]
    rw [Finset.sum_congr rfl fun ℓ₁ h1 => Finset.sum_congr rfl fun ℓ₂ h2 => hpw ℓ₁ h1 ℓ₂ h2]
    calc ∑ ℓ₁ ∈ Finset.Icc 1 N, ∑ ℓ₂ ∈ Finset.Icc 1 (N - ℓ₁), (if ℓ₁ + ℓ₂ ∈ Ssupp then (1 : ℝ) else 0)
        ≤ ∑ ℓ₁ ∈ Finset.Icc 1 N, ∑ s ∈ Ssupp, (if ℓ₁ < s then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun ℓ₁ _ => by
            have h1' : ∑ ℓ₂ ∈ Finset.Icc 1 (N - ℓ₁), (if ℓ₁ + ℓ₂ ∈ Ssupp then (1 : ℝ) else 0) =
                ∑ ℓ₂ ∈ (Finset.Icc 1 (N - ℓ₁)).filter (fun ℓ₂ => ℓ₁ + ℓ₂ ∈ Ssupp), (1 : ℝ) :=
              (Finset.sum_filter _ _).symm
            have h2' : ∑ s ∈ Ssupp, (if ℓ₁ < s then (1 : ℝ) else 0) =
                ∑ s ∈ Ssupp.filter (fun s => ℓ₁ < s), (1 : ℝ) := (Finset.sum_filter _ _).symm
            rw [h1', h2']
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
            refine Finset.card_le_card_of_injOn (fun ℓ₂ => ℓ₁ + ℓ₂) ?_ ?_
            · intro ℓ₂ hℓ₂
              obtain ⟨hI, hS⟩ := Finset.mem_filter.mp hℓ₂
              exact Finset.mem_filter.mpr ⟨hS, by dsimp only; have := (Finset.mem_Icc.mp hI).1; omega⟩
            · intro a _ b _ h; dsimp only at h; omega
      _ = ∑ s ∈ Ssupp, ∑ ℓ₁ ∈ Finset.Icc 1 N, (if ℓ₁ < s then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ s ∈ Ssupp, (3 * (N : ℝ) / t) := Finset.sum_le_sum fun s hs => by
          have hs_lt : (s : ℝ) < 3 * (N : ℝ) / t := by
            have := ((Finset.mem_filter.mp hs).2).2
            rw [div_lt_div_iff₀ hNR ht0] at this; rw [lt_div_iff₀ ht0]; linarith
          have hcard : ∑ ℓ₁ ∈ Finset.Icc 1 N, (if ℓ₁ < s then (1 : ℝ) else 0) ≤ (s : ℝ) := by
            rw [Finset.sum_boole]; norm_cast
            refine (Finset.card_le_card (t := Finset.range s) fun ℓ₁ h =>
              Finset.mem_range.mpr (Finset.mem_filter.mp h).2).trans_eq (Finset.card_range s)
          exact hcard.trans hs_lt.le
      _ = (3 * (N : ℝ) / t) * (Ssupp.card : ℝ) := by simp [mul_comm]
  rw [hE1] at hEN_bd
  have hE2_div : ((N : ℝ) ^ 2)⁻¹ * EN (fun π : G N => ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
      if C₁.card + C₂.card ∈ Ssupp then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) ≤ (Ssupp.card : ℝ) / (N : ℝ) := by
    calc ((N : ℝ) ^ 2)⁻¹ * _ ≤ ((N : ℝ) ^ 2)⁻¹ * ((3 * (N : ℝ) / t) * (Ssupp.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hE2 (inv_nonneg.mpr (sq_nonneg _))
      _ = (3 / t) * ((Ssupp.card : ℝ) / (N : ℝ)) := by field_simp [hNR.ne', ht0.ne']
      _ ≤ 1 * ((Ssupp.card : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by rw [div_le_one ht0]; linarith) (by positivity)
      _ = (Ssupp.card : ℝ) / (N : ℝ) := one_mul _
  have hcomb2 : 2 * ((N : ℝ)⁻¹ * (Ssupp.card : ℝ)) +
      ((N : ℝ) ^ 2)⁻¹ * EN (fun π : G N => ∑ C₁ ∈ cycles π, ∑ C₂ ∈ (cycles π).erase C₁,
        if C₁.card + C₂.card ∈ Ssupp then (C₁.card : ℝ) * (C₂.card : ℝ) else 0) +
      2 * ((Ssupp.card : ℝ) / (N : ℝ)) ≤ 5 * (2 / t) := by
    have : (N : ℝ)⁻¹ * (Ssupp.card : ℝ) = (Ssupp.card : ℝ) / (N : ℝ) := by ring
    linarith [hSsupp_div, hE2_div]
  calc (1 / 2 : ℝ) * EN (fun π => ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ b : Fin N, (F π - F (π * Equiv.swap a b)) ^ 2)
      ≤ (1 / 2 : ℝ) * ((1 / (4 * t ^ 2)) * (5 * (2 / t))) :=
        mul_le_mul_of_nonneg_left (hEN_bd.trans (mul_le_mul_of_nonneg_left hcomb2 (by positivity))) (by norm_num)
    _ = 5 / (4 * t ^ 3) := by ring
    _ ≤ 2 / t ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos ht0 3]

lemma mixing_lower_bound {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → Y} (hUm : Measurable U) (hPm : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ n (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hP : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      ∃ f : Y → ℝ, bl f ∧ Measurable f ∧
        c / (1 + t) ≤ Real.sqrt (∫ θ, (H t f (P θ) - ∫ θ', f (P θ') ∂ν) ^ 2 ∂ν) := by
  refine ⟨Real.exp (-600) / 80, by positivity, fun t ht => ?_⟩
  have hge4 : ∀ s : ℝ, 4 ≤ s →
      Real.exp (-600) / (20 * s) ≤
        Real.sqrt (∫ θ, (H s (gTest s) (P θ) - ∫ θ', gTest s (P θ') ∂ν) ^ 2 ∂ν) := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have htend := normN_tendsto_norm hUm hPm hu hlaw hP (gTest_bl hs) (gTest_measurable hs0) (by linarith : 0 ≤ s)
    refine ge_of_tendsto htend ?_
    filter_upwards [varN_gTest_lower hs, Filter.eventually_ge_atTop (max (Nat.ceil s) 1)] with N hvar hN
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hNs : s ≤ (N : ℝ) := (Nat.le_ceil s).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
    let F : G N → ℝ := gTest s ∘ PN N
    let F₀ : G N → ℝ := fun π => F π - EN F
    have hF₀_HN : ∀ π : G N, HN s F₀ π = HN s F π - EN F := fun π => by
      dsimp only [F₀]; rw [HN_sub hNpos, HN_const hNpos]
    have hdir_eq : innerN F₀ (LN F₀) = innerN F (LN F) := by
      rw [dirichlet_eq hNpos, dirichlet_eq hNpos]
      congr 2; funext π; congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        dsimp only [F₀]; ring
    have hdir : innerN F₀ (LN F₀) ≤ 2 / s ^ 3 := hdir_eq ▸ dirichlet_gTest_upper hs hNpos hNs
    have hvar' : 1 / (300 * s ^ 2) ≤ innerN F₀ F₀ := by simpa [innerN, F₀, F, sq] using hvar
    have hvar_pos : 0 < innerN F₀ F₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (300 * s ^ 2)) hvar'
    have hlogc := energy_log_convex_lower hNpos F₀ hvar_pos (by linarith : 0 ≤ s)
    have hexp_ge : -1200 ≤ -2 * s * innerN F₀ (LN F₀) / innerN F₀ F₀ := by
      have h1 : 2 * s * innerN F₀ (LN F₀) / innerN F₀ F₀ ≤ 1200 := by
        rw [div_le_iff₀ hvar_pos]
        calc 2 * s * innerN F₀ (LN F₀) ≤ 2 * s * (2 / s ^ 3) :=
              mul_le_mul_of_nonneg_left hdir (by positivity)
          _ = 4 / s ^ 2 := by field_simp [hs0.ne']; ring
          _ = 1200 * (1 / (300 * s ^ 2)) := by ring
          _ ≤ 1200 * innerN F₀ F₀ := mul_le_mul_of_nonneg_left hvar' (by norm_num)
      linarith [show -2 * s * innerN F₀ (LN F₀) / innerN F₀ F₀ = -(2 * s * innerN F₀ (LN F₀) / innerN F₀ F₀) by ring]
    have hnorm_sq : (Real.exp (-600) / (20 * s)) ^ 2 ≤ EN (fun π : G N => (HN s F π - EN F) ^ 2) := by
      have hrew : EN (fun π : G N => (HN s F π - EN F) ^ 2) = innerN (HN s F₀) (HN s F₀) := by
        simp only [innerN, hF₀_HN, sq]
      rw [hrew]
      calc (Real.exp (-600) / (20 * s)) ^ 2 = (1 / (400 * s ^ 2)) * Real.exp (-1200) := by
            rw [div_pow, ← Real.exp_nat_mul]; ring_nf
        _ ≤ (1 / (300 * s ^ 2)) * Real.exp (-1200) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hs0]
        _ ≤ innerN F₀ F₀ * Real.exp (-2 * s * innerN F₀ (LN F₀) / innerN F₀ F₀) :=
            mul_le_mul hvar' (Real.exp_le_exp.mpr hexp_ge) (Real.exp_pos _).le hvar_pos.le
        _ ≤ innerN (HN s F₀) (HN s F₀) := hlogc
    rw [normN]
    exact (Real.sqrt_sq (by positivity : 0 ≤ Real.exp (-600) / (20 * s))).symm.trans_le (Real.sqrt_le_sqrt hnorm_sq)
  by_cases ht4 : 4 ≤ t
  · refine ⟨gTest t, gTest_bl ht4, gTest_measurable (by linarith), ?_⟩
    refine (?_ : Real.exp (-600) / 80 / (1 + t) ≤ Real.exp (-600) / (20 * t)).trans (hge4 t ht4)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.exp_pos (-600)]
  · push Not at ht4
    refine ⟨gTest 4, gTest_bl le_rfl, gTest_measurable (by norm_num), ?_⟩
    have htend_t := normN_tendsto_norm hUm hPm hu hlaw hP (gTest_bl le_rfl) (gTest_measurable (by norm_num)) ht
    have htend_4 := normN_tendsto_norm hUm hPm hu hlaw hP (gTest_bl le_rfl) (gTest_measurable (by norm_num)) (by norm_num : (0 : ℝ) ≤ 4)
    have hmono : Real.sqrt (∫ θ, (H 4 (gTest 4) (P θ) - ∫ θ', gTest 4 (P θ') ∂ν) ^ 2 ∂ν) ≤
        Real.sqrt (∫ θ, (H t (gTest 4) (P θ) - ∫ θ', gTest 4 (P θ') ∂ν) ^ 2 ∂ν) := by
      refine le_of_tendsto_of_tendsto htend_4 htend_t ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : 0 < N := hN
      let F : G N → ℝ := gTest 4 ∘ PN N
      let F₀ : G N → ℝ := fun π => F π - EN F
      have hF₀ : ∀ s : ℝ, EN (fun π : G N => (HN s F π - EN F) ^ 2) = innerN (HN s F₀) (HN s F₀) := fun s => by
        simp only [innerN, F₀, HN_sub hNpos, HN_const hNpos, sq]
      rw [normN, normN, hF₀ 4, hF₀ t]
      exact Real.sqrt_le_sqrt (energy_antitone hNpos F₀ ht4.le)
    have h4 := hge4 4 le_rfl
    have hbound : Real.exp (-600) / 80 / (1 + t) ≤ Real.exp (-600) / (20 * 4) := by
      rw [show (20 * 4 : ℝ) = 80 by norm_num, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + t)]
      nlinarith [Real.exp_pos (-600)]
    exact hbound.trans (h4.trans hmono)

end TothMixing
end
