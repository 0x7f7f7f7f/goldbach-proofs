import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

/-!
# Early-Window Coupling Q31: Real Covariance vs Finite Split-Merge Model `covK`

Couples the finite-torus interchange covariance `covReal d l a t g` at window time
`u = d * V * (t - a)` to the finite symmetric-group split-merge covariance
`covK (k_param d l) (lambda_ball * u) (eta_L d l a) g` with error
`O((1 + u) * (Z_fn V)^(-chi_exp d))`.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

/-- Real-system two-time covariance of `g ∘ ranks` between times `a` and `t`. -/
noncomputable def covReal (d l : ℕ) (a t : ℝ) (g : (ℕ → ℝ) → ℝ) : ℝ :=
  avg d l a (fun σ => g (ranks d l σ) * avg d l (t - a) (fun τ => g (ranks d l (τ * σ)))) -
  avg d l a (fun σ => g (ranks d l σ)) * avg d l t (fun σ => g (ranks d l σ))

section ElementaryHelpers

/-- Conjugacy invariance of `ranks`: `τ * σ` and `σ * τ` have identical cycle-length ranks. -/
lemma ranks_mul_comm (d l : ℕ) (σ τ : Equiv.Perm (X d l)) :
    ranks d l (τ * σ) = ranks d l (σ * τ) := by
  funext i
  unfold ranks
  congr 3
  apply Finset.filter_congr
  intro j _
  suffices h : above d l (τ * σ) j = above d l (σ * τ) j by rw [h]
  unfold above
  have hconj : τ * σ = σ⁻¹ * (σ * τ) * (σ⁻¹)⁻¹ := by group
  rw [← Equiv.sum_comp σ⁻¹]
  apply Finset.sum_congr rfl
  intro x _
  have hlen : len d l (τ * σ) (σ⁻¹ x) = len d l (σ * τ) x := by
    rw [hconj]; exact len_conj d l (σ * τ) σ⁻¹ x
  rw [hlen]

/-- Uniform average over `Fin h → E d l`. -/
noncomputable def edgeAvg (d l h : ℕ) (φ : (Fin h → E d l) → ℝ) : ℝ :=
  (1 / ((Fintype.card (E d l) : ℝ) ^ h)) * ∑ e : Fin h → E d l, φ e

lemma edgeAvg_const (d l h : ℕ) (hd1 : 1 ≤ d) (c : ℝ) :
    edgeAvg d l h (fun _ => c) = c := by
  unfold edgeAvg
  have hcard_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by
    rw [card_E]; have := V_pos d l; positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, ← mul_assoc, one_div_mul_cancel (pow_ne_zero h hcard_pos.ne'), one_mul]

lemma edgeAvg_add (d l h : ℕ) (φ ψ : (Fin h → E d l) → ℝ) :
    edgeAvg d l h (fun e => φ e + ψ e) = edgeAvg d l h φ + edgeAvg d l h ψ := by
  unfold edgeAvg; rw [Finset.sum_add_distrib, mul_add]

lemma edgeAvg_sub (d l h : ℕ) (φ ψ : (Fin h → E d l) → ℝ) :
    edgeAvg d l h (fun e => φ e - ψ e) = edgeAvg d l h φ - edgeAvg d l h ψ := by
  unfold edgeAvg; rw [Finset.sum_sub_distrib, mul_sub]

lemma edgeAvg_smul (d l h : ℕ) (c : ℝ) (φ : (Fin h → E d l) → ℝ) :
    edgeAvg d l h (fun e => c * φ e) = c * edgeAvg d l h φ := by
  unfold edgeAvg; rw [← Finset.mul_sum]; ring

lemma edgeAvg_sum {ι : Type*} (d l h : ℕ) (s : Finset ι) (φ : ι → (Fin h → E d l) → ℝ) :
    edgeAvg d l h (fun e => ∑ x ∈ s, φ x e) = ∑ x ∈ s, edgeAvg d l h (φ x) := by
  unfold edgeAvg; rw [Finset.sum_comm, Finset.mul_sum]

lemma edgeAvg_mono {d l h : ℕ} {φ ψ : (Fin h → E d l) → ℝ} (hle : ∀ e, φ e ≤ ψ e) :
    edgeAvg d l h φ ≤ edgeAvg d l h ψ := by
  unfold edgeAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hle e) (by positivity)

lemma edgeAvg_abs_le {d l h : ℕ} (φ : (Fin h → E d l) → ℝ) :
    |edgeAvg d l h φ| ≤ edgeAvg d l h (fun e => |φ e|) := by
  unfold edgeAvg
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma edgeAvg_le_of_bound {d l h : ℕ} (hd1 : 1 ≤ d) {φ : (Fin h → E d l) → ℝ} {B : ℝ}
    (hB : ∀ e, |φ e| ≤ B) : |edgeAvg d l h φ| ≤ B :=
  (edgeAvg_abs_le φ).trans ((edgeAvg_mono hB).trans_eq (edgeAvg_const d l h hd1 B))

/-- Single-coordinate marginal of `edgeAvg`. -/
lemma edgeAvg_coord {d l h : ℕ} (hd1 : 1 ≤ d) (i : Fin h) (f : E d l → ℝ) :
    edgeAvg d l h (fun e => f (e i)) = (1 / (Fintype.card (E d l) : ℝ)) * ∑ x : E d l, f x := by
  unfold edgeAvg
  have hcard_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by
    rw [card_E]; have := V_pos d l; positivity
  let equiv : (Fin h → E d l) ≃ E d l × ({j : Fin h // j ≠ i} → E d l) :=
    { toFun := fun e => (e i, fun j => e j.1)
      invFun := fun p j => if hji : j = i then p.1 else p.2 ⟨j, hji⟩
      left_inv := fun e => by funext j; by_cases hji : j = i <;> simp [hji]
      right_inv := fun ⟨x, g⟩ =>
        Prod.ext (by simp) (by funext ⟨j, hj⟩; simp [hj]) }
  have hsum : ∑ e : Fin h → E d l, f (e i) =
      ((Fintype.card (E d l) : ℝ) ^ (h - 1)) * ∑ x : E d l, f x := by
    rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
    have hinner : ∀ x : E d l,
        ∑ g : {j : Fin h // j ≠ i} → E d l, f (equiv.symm (x, g) i) =
        ((Fintype.card (E d l) : ℝ) ^ (h - 1)) * f x := fun x => by
      have hconst : ∀ g : {j : Fin h // j ≠ i} → E d l, f (equiv.symm (x, g) i) = f x :=
        fun g => by simp [equiv]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
      have hcard_sub : Fintype.card {j : Fin h // j ≠ i} = h - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hcard_sub]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hsum]
  have hh1 : 1 ≤ h := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i))
  have hpow : (Fintype.card (E d l) : ℝ) ^ h =
      (Fintype.card (E d l) : ℝ) * (Fintype.card (E d l) : ℝ) ^ (h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hh1]
  rw [hpow]; field_simp [hcard_pos.ne']

/-- Two-coordinate marginal of `edgeAvg` for `i ≠ j`. -/
lemma edgeAvg_pair {d l h : ℕ} (hd1 : 1 ≤ d) {i j : Fin h} (hij : i ≠ j) (f : E d l → E d l → ℝ) :
    edgeAvg d l h (fun e => f (e i) (e j)) =
      (1 / (Fintype.card (E d l) : ℝ) ^ 2) * ∑ x : E d l, ∑ y : E d l, f x y := by
  unfold edgeAvg
  have hcard_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by
    rw [card_E]; have := V_pos d l; positivity
  let equiv : (Fin h → E d l) ≃ (E d l × E d l) × ({k : Fin h // k ≠ i ∧ k ≠ j} → E d l) :=
    { toFun := fun e => ((e i, e j), fun k => e k.1)
      invFun := fun p k =>
        if hki : k = i then p.1.1
        else if hkj : k = j then p.1.2
        else p.2 ⟨k, hki, hkj⟩
      left_inv := fun e => by
        funext k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · simp [hkj, hij.symm]
          · simp [hki, hkj]
      right_inv := fun ⟨⟨x, y⟩, g⟩ =>
        Prod.ext (Prod.ext (by simp) (by simp [hij.symm])) (by funext ⟨k, hk1, hk2⟩; simp [hk1, hk2]) }
  have hcard_sub : Fintype.card {k : Fin h // k ≠ i ∧ k ≠ j} = h - 2 := by
    have hset : (Finset.univ.filter fun k : Fin h => k ≠ i ∧ k ≠ j) = (Finset.univ.erase i).erase j := by
      ext k; simp [and_comm]
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hsum : ∑ e : Fin h → E d l, f (e i) (e j) =
      ((Fintype.card (E d l) : ℝ) ^ (h - 2)) * ∑ x : E d l, ∑ y : E d l, f x y := by
    rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
    have hinner : ∀ p : E d l × E d l,
        ∑ g : {k : Fin h // k ≠ i ∧ k ≠ j} → E d l,
          f (equiv.symm (p, g) i) (equiv.symm (p, g) j) =
        ((Fintype.card (E d l) : ℝ) ^ (h - 2)) * f p.1 p.2 := fun ⟨x, y⟩ => by
      have hconst : ∀ g : {k : Fin h // k ≠ i ∧ k ≠ j} → E d l,
          f (equiv.symm ((x, y), g) i) (equiv.symm ((x, y), g) j) = f x y := fun g => by
        simp [equiv, hij.symm]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard_sub,
        nsmul_eq_mul, Nat.cast_pow]
    simp_rw [hinner, ← Finset.mul_sum, Fintype.sum_prod_type]
  rw [hsum]
  have hh2 : 2 ≤ h := by
    have hlt : ({i, j} : Finset (Fin h)).card ≤ (Finset.univ : Finset (Fin h)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hlt
    exact hlt
  have hpow : (Fintype.card (E d l) : ℝ) ^ h =
      (Fintype.card (E d l) : ℝ) ^ 2 * (Fintype.card (E d l) : ℝ) ^ (h - 2) := by
    rw [← pow_add, show 2 + (h - 2) = h by omega]
  rw [hpow]; field_simp [hcard_pos.ne']

/-- Rewriting `avg d l s f` as Poisson(`d * V * s`) expectation of `edgeAvg`. -/
lemma avg_eq_poisson_edgeAvg (d l : ℕ) (hd1 : 1 ≤ d) (s : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l s f = Real.exp (-((d : ℝ) * (V d l : ℝ) * s)) *
      ∑' h : ℕ, (((d : ℝ) * (V d l : ℝ) * s) ^ h / (h.factorial : ℝ)) *
        edgeAvg d l h (fun e => f (net d l h e)) := by
  unfold avg edgeAvg
  have hcard : (Fintype.card (E d l) : ℝ) = (d : ℝ) * (V d l : ℝ) := by
    rw [card_E]; push_cast; ring
  have hcard_pos : (0 : ℝ) < (d : ℝ) * (V d l : ℝ) := by have := V_pos d l; positivity
  rw [show -(d : ℝ) * (V d l : ℝ) * s = -((d : ℝ) * (V d l : ℝ) * s) by ring]
  congr 1; apply tsum_congr; intro h
  rw [hcard, mul_pow, div_mul_eq_mul_div, one_div]
  field_simp [hcard_pos.ne']

/-- Interchange `avg d l a` with a uniformly dominated `tsum`. -/
lemma avg_tsum_of_bounded (d l : ℕ) {a : ℝ} {B : ℕ → ℝ} (hBs : Summable B)
    (φ : ℕ → Equiv.Perm (X d l) → ℝ) (hφ : ∀ h σ, |φ h σ| ≤ B h) :
    avg d l a (fun σ => ∑' h : ℕ, φ h σ) = ∑' h : ℕ, avg d l a (φ h) := by
  simp_rw [avg_eq_sum_avgWeight]
  have hsum_σ : ∀ σ : Equiv.Perm (X d l), Summable (fun h => avgWeight d l a σ * φ h σ) := by
    intro σ
    apply Summable.of_norm_bounded (g := fun h => |avgWeight d l a σ| * B h) (hBs.mul_left _)
    intro h
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ h σ) (abs_nonneg _)
  have hmul : ∀ σ : Equiv.Perm (X d l),
      avgWeight d l a σ * ∑' h : ℕ, φ h σ = ∑' h : ℕ, avgWeight d l a σ * φ h σ :=
    fun σ => (tsum_mul_left).symm
  simp_rw [hmul]
  exact (Summable.tsum_finsetSum (s := Finset.univ) fun σ _ => hsum_σ σ).symm

/-- Exact Poisson first moment: `exp(-u) * ∑' h, (u^h / h!) * h = u`. -/
lemma poisson_first_moment (u : ℝ) :
    Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * (h : ℝ) = u := by
  have hsum : Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) * (h : ℝ)) := by
    have hshift : Summable (fun k : ℕ => u * (u ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial u).mul_left u
    rw [← summable_nat_add_iff 1]
    refine hshift.congr fun k => ?_
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have hterm : ∀ k : ℕ, (u ^ (k + 1) / ((k + 1).factorial : ℝ)) * ((k + 1 : ℕ) : ℝ) =
      u * (u ^ k / (k.factorial : ℝ)) := fun k => by
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk]
  simp_rw [hterm, tsum_mul_left]
  have hexp : ∑' k : ℕ, u ^ k / (k.factorial : ℝ) = Real.exp u := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← mul_assoc, mul_comm (Real.exp (-u)) u, mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

/-- Exact Poisson mean of `1 + h`: `exp(-u) * ∑' h, (u^h / h!) * (1 + h) = 1 + u`. -/
lemma poisson_one_add_h (u : ℝ) :
    Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * (1 + (h : ℝ)) = 1 + u := by
  have hs0 : Summable (fun h : ℕ => u ^ h / (h.factorial : ℝ)) := Real.summable_pow_div_factorial u
  have hs1 : Summable (fun h : ℕ => (u ^ h / (h.factorial : ℝ)) * (h : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine ((Real.summable_pow_div_factorial u).mul_left u).congr fun k => ?_
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk]
  have hsplit : ∀ h : ℕ, (u ^ h / (h.factorial : ℝ)) * (1 + (h : ℝ)) =
      u ^ h / (h.factorial : ℝ) + (u ^ h / (h.factorial : ℝ)) * (h : ℝ) := fun h => by ring
  simp_rw [hsplit]
  rw [hs0.tsum_add hs1, mul_add, poisson_first_moment u]
  have hexp : Real.exp (-u) * ∑' h : ℕ, u ^ h / (h.factorial : ℝ) = 1 := by
    rw [show (∑' h : ℕ, u ^ h / (h.factorial : ℝ)) = Real.exp u by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hexp]

/-- Markov tail bound for Poisson(`u`): `P(Pois(u) > H) ≤ u / (H + 1)`. -/
lemma poisson_tail_le {u : ℝ} (hu : 0 ≤ u) (H : ℕ) :
    Real.exp (-u) * ∑' h : ℕ, (if H < h then u ^ h / (h.factorial : ℝ) else 0) ≤
      u / ((H + 1 : ℕ) : ℝ) := by
  have hH1_pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos H)
  have hs_lhs : Summable (fun h : ℕ => if H < h then u ^ h / (h.factorial : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
      (fun h => by split_ifs; exact le_rfl; positivity)
      (Real.summable_pow_div_factorial u)
  have hs_rhs : Summable (fun h : ℕ => (1 / ((H + 1 : ℕ) : ℝ)) * ((u ^ h / (h.factorial : ℝ)) * (h : ℝ))) := by
    apply Summable.mul_left
    rw [← summable_nat_add_iff 1]
    refine ((Real.summable_pow_div_factorial u).mul_left u).congr fun k => ?_
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk]
  have hpt : ∀ h : ℕ,
      (if H < h then u ^ h / (h.factorial : ℝ) else 0) ≤
      (1 / ((H + 1 : ℕ) : ℝ)) * ((u ^ h / (h.factorial : ℝ)) * (h : ℝ)) := by
    intro h
    by_cases hh : H < h
    · rw [if_pos hh]
      have hge : ((H + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have h1 : (1 : ℝ) ≤ (h : ℝ) / ((H + 1 : ℕ) : ℝ) := (one_le_div hH1_pos).mpr hge
      calc u ^ h / (h.factorial : ℝ)
          = (u ^ h / (h.factorial : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (u ^ h / (h.factorial : ℝ)) * ((h : ℝ) / ((H + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / ((H + 1 : ℕ) : ℝ)) * ((u ^ h / (h.factorial : ℝ)) * (h : ℝ)) := by ring
    · rw [if_neg hh]; positivity
  calc Real.exp (-u) * ∑' h : ℕ, (if H < h then u ^ h / (h.factorial : ℝ) else 0)
      ≤ Real.exp (-u) * ∑' h : ℕ, (1 / ((H + 1 : ℕ) : ℝ)) * ((u ^ h / (h.factorial : ℝ)) * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left (hs_lhs.tsum_le_tsum hpt hs_rhs) (Real.exp_pos _).le
    _ = (1 / ((H + 1 : ℕ) : ℝ)) * (Real.exp (-u) * ∑' h : ℕ, (u ^ h / (h.factorial : ℝ)) * (h : ℝ)) := by
        rw [tsum_mul_left]; ring
    _ = u / ((H + 1 : ℕ) : ℝ) := by rw [poisson_first_moment u]; ring

/-- Average over uniform box center `z` and uniform injective cut tuple `t : BoxInj d l r k`. -/
noncomputable def boxCutAvg (d l r k : ℕ) (φ : X d l → BoxInj d l r k → ℝ) : ℝ :=
  (1 / (V d l : ℝ)) * ∑ z : X d l, boxInjAvg d l r k (fun t => φ z t)

lemma boxCutAvg_const {d l r k : ℕ} (hr : r ≤ l + 3) (hkr : k ≤ r ^ d) (c : ℝ) :
    boxCutAvg d l r k (fun _ _ => c) = c := by
  unfold boxCutAvg
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr hkr)
  have hc : boxInjAvg d l r k (fun _ => c) = c := by
    unfold boxInjAvg
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hBI_pos.ne', one_mul]
  dsimp only
  rw [hc]
  rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hV_pos.ne', one_mul]

lemma boxCutAvg_add (d l r k : ℕ) (φ ψ : X d l → BoxInj d l r k → ℝ) :
    boxCutAvg d l r k (fun z t => φ z t + ψ z t) =
      boxCutAvg d l r k φ + boxCutAvg d l r k ψ := by
  unfold boxCutAvg
  have hadd : ∀ z, boxInjAvg d l r k (fun t => φ z t + ψ z t) =
      boxInjAvg d l r k (fun t => φ z t) + boxInjAvg d l r k (fun t => ψ z t) := fun z => by
    unfold boxInjAvg; rw [Finset.sum_add_distrib, mul_add]
  simp_rw [hadd]; rw [Finset.sum_add_distrib, mul_add]

lemma boxCutAvg_sub (d l r k : ℕ) (φ ψ : X d l → BoxInj d l r k → ℝ) :
    boxCutAvg d l r k (fun z t => φ z t - ψ z t) =
      boxCutAvg d l r k φ - boxCutAvg d l r k ψ := by
  unfold boxCutAvg
  have hsub : ∀ z, boxInjAvg d l r k (fun t => φ z t - ψ z t) =
      boxInjAvg d l r k (fun t => φ z t) - boxInjAvg d l r k (fun t => ψ z t) := fun z => by
    unfold boxInjAvg; rw [Finset.sum_sub_distrib, mul_sub]
  simp_rw [hsub]; rw [Finset.sum_sub_distrib, mul_sub]

lemma boxCutAvg_smul (d l r k : ℕ) (c : ℝ) (φ : X d l → BoxInj d l r k → ℝ) :
    boxCutAvg d l r k (fun z t => c * φ z t) = c * boxCutAvg d l r k φ := by
  unfold boxCutAvg
  have hsmul : ∀ z, boxInjAvg d l r k (fun t => c * φ z t) =
      c * boxInjAvg d l r k (fun t => φ z t) := fun z => by
    unfold boxInjAvg; rw [← Finset.mul_sum]; ring
  simp_rw [hsmul]; rw [← Finset.mul_sum]; ring

lemma boxCutAvg_mono {d l r k : ℕ} {φ ψ : X d l → BoxInj d l r k → ℝ}
    (hle : ∀ z t, φ z t ≤ ψ z t) :
    boxCutAvg d l r k φ ≤ boxCutAvg d l r k ψ := by
  unfold boxCutAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
  unfold boxInjAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hle z t) (by positivity)

lemma boxCutAvg_abs_le {d l r k : ℕ} (φ : X d l → BoxInj d l r k → ℝ) :
    |boxCutAvg d l r k φ| ≤ boxCutAvg d l r k (fun z t => |φ z t|) := by
  unfold boxCutAvg
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)) (by positivity)
  unfold boxInjAvg
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Segment weight of the unique `inArc` containing vertex `v` (or `0` if uncut). -/
noncomputable def segWeightAt {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (v : X d l) : ℝ :=
  ∑ j : Fin k, if v ∈ inArc σ T hT j then segWeight σ T hT j else 0

lemma segWeightAt_nonneg {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) (v : X d l) :
    0 ≤ segWeightAt σ T hT v := by
  unfold segWeightAt segWeight
  exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

lemma segWeight_le_segWeightAt {d l k : ℕ} (σ : Equiv.Perm (X d l))
    (T : Fin k → X d l) (hT : Function.Injective T) {j : Fin k} {v : X d l}
    (hv : v ∈ inArc σ T hT j) :
    segWeight σ T hT j ≤ segWeightAt σ T hT v := by
  unfold segWeightAt
  have hterm : (if v ∈ inArc σ T hT j then segWeight σ T hT j else 0) = segWeight σ T hT j :=
    if_pos hv
  rw [← hterm]
  exact Finset.single_le_sum (f := fun j' => if v ∈ inArc σ T hT j' then segWeight σ T hT j' else 0)
    (fun j' _ => by unfold segWeight; split_ifs <;> positivity) (Finset.mem_univ j)

lemma edgeAvg_sum_segWeightAt {d l k h : ℕ} (hd1 : 1 ≤ d)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    edgeAvg d l h (fun e => ∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) =
      2 * (h : ℝ) * ∑ j : Fin k, (segWeight σ T hT j) ^ 2 := by
  rw [edgeAvg_sum]
  have hi : ∀ i : Fin h,
      edgeAvg d l h (fun e => segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))) =
      2 * ∑ j : Fin k, (segWeight σ T hT j) ^ 2 := fun i => by
    rw [edgeAvg_add, edgeAvg_coord hd1 i (fun x => segWeightAt σ T hT x.1),
      edgeAvg_coord hd1 i (fun x => segWeightAt σ T hT (edgeEnd2 x))]
    have h1 : (1 / (Fintype.card (E d l) : ℝ)) * ∑ x : E d l, segWeightAt σ T hT x.1 =
        ∑ j : Fin k, (segWeight σ T hT j) ^ 2 := by
      simpa [segWeightAt] using avg_edge_segWeight_fst hd1 σ T hT
    have h2 : (1 / (Fintype.card (E d l) : ℝ)) * ∑ x : E d l, segWeightAt σ T hT (edgeEnd2 x) =
        ∑ j : Fin k, (segWeight σ T hT j) ^ 2 := by
      simpa [segWeightAt] using avg_edge_segWeight_snd hd1 σ T hT
    rw [h1, h2]; ring
  simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end ElementaryHelpers

section SingleTimeAtA

/-- Single-time comparison at `a`: `|avg d l a (g ∘ ranks) - unifK k (g (η * ranksK))| ≤ (3 + 3 C_p) / √k`. -/
lemma avg_at_a_sub_unifK_le {d l : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let k := k_param d l
    let η := eta_L d l a
    |avg d l a (fun σ => g (ranks d l σ)) - unifK k (fun π => g (fun i => η * ranksK k π i))| ≤
      (3 + 3 * C_p) / Real.sqrt (k : ℝ) := by
  intro k η
  set r := r_param d l
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hη0 : 0 ≤ η := by linarith [spec.heta_lo]
  let F_K (π : Equiv.Perm (Fin k)) : ℝ := g (fun i => η * ranksK k π i)
  -- Step 1: Q25 box-reconnection invariance:
  have hq25 := spec.hQ25 (fun σ => g (ranks d l σ)) (fun σ => hg.1 _)
  -- Step 2: Pointwise `(z, t, σ)` comparison via `m = 0` case of `ranks_disjoint_swaps_sub_ranksK_le`:
  have hpt : ∀ (z : X d l) (t : BoxInj d l r k) (σ : Equiv.Perm (X d l)),
      |unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
        unifK k F_K| ≤
      maxUncut σ (shiftedCut t z) +
      Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
      |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η| := by
    intro z t σ
    set T := shiftedCut t z
    set hT := shiftedCut_injective t z
    have hshift : unifK k F_K = unifK k (fun τ => F_K (segPerm σ T hT * τ)) :=
      (unifK_mul_left k (segPerm σ T hT) F_K).symm
    rw [hshift, ← unifK_sub]
    have habs_le : |unifK k (fun τ => g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ))| ≤
        unifK k (fun τ => |g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ)|) := by
      unfold unifK
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hτ : ∀ τ : Equiv.Perm (Fin k),
        |g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ)| ≤
        maxUncut σ T +
        (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
          (fun x => |(∑ y ∈ orbitOf (segPerm σ T hT * τ) x, segWeight σ T hT y) -
            (lenK k (segPerm σ T hT * τ) x : ℝ) * (cutMass σ T hT / (k : ℝ))|) +
        |cutMass σ T hT - η| := fun τ => by
      apply hg.2
      intro i
      have h0 := ranks_disjoint_swaps_sub_ranksK_le (m := 0) hk1 σ T hT τ
        Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
        (fun s => Fin.elim0 s) (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
        (fun s => Fin.elim0 s) (fun s => Fin.elim0 s) hη0 i
      simpa using h0
    have hdev : unifK k (fun τ => (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
        (fun x => |(∑ y ∈ orbitOf (segPerm σ T hT * τ) x, segWeight σ T hT y) -
          (lenK k (segPerm σ T hT * τ) x : ℝ) * (cutMass σ T hT / (k : ℝ))|)) ≤
        Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) := by
      rw [unifK_mul_left k (segPerm σ T hT) (fun π => (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
        (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
          (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|))]
      have hW : (∑ j : Fin k, segWeight σ T hT j) = cutMass σ T hT := rfl
      simpa [hW] using unifK_max_cycle_dev_le hk1 (segWeight σ T hT)
    calc |unifK k (fun τ => g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ))|
        ≤ unifK k (fun τ => |g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ)|) := habs_le
      _ ≤ unifK k (fun τ => maxUncut σ T +
            (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
              (fun x => |(∑ y ∈ orbitOf (segPerm σ T hT * τ) x, segWeight σ T hT y) -
                (lenK k (segPerm σ T hT * τ) x : ℝ) * (cutMass σ T hT / (k : ℝ))|) +
            |cutMass σ T hT - η|) := unifK_mono hτ
      _ = maxUncut σ T + unifK k (fun τ => (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
            (fun x => |(∑ y ∈ orbitOf (segPerm σ T hT * τ) x, segWeight σ T hT y) -
              (lenK k (segPerm σ T hT * τ) x : ℝ) * (cutMass σ T hT / (k : ℝ))|)) +
          |cutMass σ T hT - η| := by
          rw [unifK_add, unifK_add, unifK_const, unifK_const]
      _ ≤ maxUncut σ T + Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) + |cutMass σ T hT - η| := by
          linarith
  -- Step 3: Average over `σ ~ avg a` and `(z, t) ~ boxCutAvg`:
  have hbox_eq : (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
          avg d l a (fun σ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)))) =
      boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
        unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))))) := by
    unfold boxCutAvg boxInjAvg unifK
    congr 1; apply Finset.sum_congr rfl; intro z _
    congr 1; apply Finset.sum_congr rfl; intro t _
    dsimp only
    rw [avg_mul_const, avg_sum]
  have hdiff_box : |boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
      unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))))) -
      unifK k F_K| ≤ 3 * C_p / Real.sqrt (k : ℝ) := by
    have hconst : unifK k F_K = boxCutAvg d l r k (fun _ _ => avg d l a (fun _ => unifK k F_K)) := by
      simp_rw [avg_const]; exact (boxCutAvg_const spec.hr_le spec.hkr _).symm
    rw [hconst, ← boxCutAvg_sub]
    calc |boxCutAvg d l r k (fun z t =>
            avg d l a (fun σ => unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)))) -
            avg d l a (fun _ => unifK k F_K))|
        ≤ boxCutAvg d l r k (fun z t =>
            |avg d l a (fun σ => unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
              unifK k F_K)|) := by
          refine (boxCutAvg_abs_le _).trans (boxCutAvg_mono fun z t => ?_)
          rw [avg_sub]
      _ ≤ boxCutAvg d l r k (fun z t =>
            avg d l a (fun σ => |unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))) -
              unifK k F_K|)) :=
          boxCutAvg_mono fun z t => avg_abs_le d l ha0 _
      _ ≤ boxCutAvg d l r k (fun z t =>
            avg d l a (fun σ => maxUncut σ (shiftedCut t z) +
              Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) +
              |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) :=
          boxCutAvg_mono fun z t => avg_mono d l a ha0 _ _ (hpt z t)
      _ = boxCutAvg d l r k (fun z t => avg d l a (fun σ => maxUncut σ (shiftedCut t z))) +
          boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
            Real.sqrt (∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))) +
          boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
            |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - η|)) := by
          simp_rw [avg_add, boxCutAvg_add]
      _ ≤ C_p / Real.sqrt (k : ℝ) + C_p / Real.sqrt (k : ℝ) + C_p / Real.sqrt (k : ℝ) := by
          have h1 := spec.huncut
          have h2 := spec.hsqrt_wsq
          have h3 := spec.hmass
          unfold boxCutAvg
          linarith
      _ = 3 * C_p / Real.sqrt (k : ℝ) := by ring
  rw [hbox_eq] at hq25
  have htri : |avg d l a (fun σ => g (ranks d l σ)) - unifK k F_K| ≤
      |boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
        unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))))) -
        avg d l a (fun σ => g (ranks d l σ))| +
      |boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
        unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))))) -
        unifK k F_K| := by
    have h := abs_sub_le (avg d l a (fun σ => g (ranks d l σ)))
      (boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
        unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))))))
      (unifK k F_K)
    rwa [abs_sub_comm (avg d l a (fun σ => g (ranks d l σ)))
      (boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
        unifK k (fun τ => g (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))))))] at h
  calc |avg d l a (fun σ => g (ranks d l σ)) - unifK k F_K|
      ≤ 3 / Real.sqrt (k : ℝ) + 3 * C_p / Real.sqrt (k : ℝ) := by linarith
    _ = (3 + 3 * C_p) / Real.sqrt (k : ℝ) := by ring

end SingleTimeAtA

section FixedHGoodEvent

/-- Proposal edges `e : Fin h → E d l` are pairwise `> 2 * R`-separated in torus distance. -/
def PairSep (d l R h : ℕ) (e : Fin h → E d l) : Prop :=
  ∀ i j : Fin h, i ≠ j → 2 * R < torusDist d (l + 3) (e i).1 (e j).1

/-- Per-`(z, t, e, n, w)` good event for `h` proposal swaps on top of trajectory `(n, w)`. -/
def GoodH (d l r k R a_h h : ℕ) (z : X d l) (t : BoxInj d l r k)
    (e : Fin h → E d l) (n : ℕ) (w : Fin n → E d l) : Prop :=
  let σ := net d l n w
  let T := shiftedCut t z
  let hT := shiftedCut_injective t z
  (∀ i : Fin h, isEffEdge d l a_h σ (e i) ↔
    isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)) ∧
  (∀ i : Fin h, ∀ s ≤ a_h, ∀ j : Fin k,
    (σ : X d l → X d l)^[s] (e i).1 ≠ T j ∧ (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ T j) ∧
  (∀ i j : Fin h, i ≠ j → ∀ s ≤ a_h,
    (σ : X d l → X d l)^[s] (e i).1 ≠ (e j).1 ∧
    (σ : X d l → X d l)^[s] (e i).1 ≠ edgeEnd2 (e j) ∧
    (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ (e j).1 ∧
    (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ edgeEnd2 (e j)) ∧
  (∀ i : Fin h, isEffEdge d l a_h σ (e i) →
    (∃ a_i : Fin k, (e i).1 ∈ inArc σ T hT a_i) ∧
    (∃ b_i : Fin k, edgeEnd2 (e i) ∈ inArc σ T hT b_i) ∧
    (∀ j : Fin k, ¬ ((e i).1 ∈ inArc σ T hT j ∧ edgeEnd2 (e i) ∈ inArc σ T hT j))) ∧
  (∀ i₁ i₂ : Fin h, i₁ ≠ i₂ → ∀ j : Fin k,
    ¬ (((e i₁).1 ∈ inArc σ T hT j ∨ edgeEnd2 (e i₁) ∈ inArc σ T hT j) ∧
       ((e i₂).1 ∈ inArc σ T hT j ∨ edgeEnd2 (e i₂) ∈ inArc σ T hT j)))

/-- `PairSep` with `8 ≤ R` implies all `2 h` endpoints of `e` are pairwise distinct across `i ≠ j`. -/
lemma pairSep_imp_disj_ends {d l R h : ℕ} (hR : 8 ≤ R) {e : Fin h → E d l}
    (hsep : PairSep d l R h e) :
    ∀ i j : Fin h, i ≠ j →
      (e i).1 ≠ (e j).1 ∧ (e i).1 ≠ edgeEnd2 (e j) ∧
      edgeEnd2 (e i) ≠ (e j).1 ∧ edgeEnd2 (e i) ≠ edgeEnd2 (e j) := by
  intro i j hij
  have hgt : 2 * R < torusDist d (l + 3) (e i).1 (e j).1 := hsep i j hij
  have h1i : torusDist d (l + 3) (e i).1 (edgeEnd2 (e i)) ≤ 1 :=
    torusDist_eVecT_le_one d l (e i).1 (e i).2
  have h1j : torusDist d (l + 3) (e j).1 (edgeEnd2 (e j)) ≤ 1 :=
    torusDist_eVecT_le_one d l (e j).1 (e j).2
  have hzero : ∀ x : X d l, torusDist d (l + 3) x x = 0 := fun x => by
    unfold torusDist zmodDist; apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_le_iff]; intro c _; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; rw [heq, hzero] at hgt; omega
  · intro heq
    have hle : torusDist d (l + 3) (e i).1 (e j).1 ≤ 1 := by
      rw [heq, torusDist_symm]; exact h1j
    omega
  · intro heq
    have hle : torusDist d (l + 3) (e i).1 (e j).1 ≤ 1 := by
      rw [← heq]; exact h1i
    omega
  · intro heq
    have hle : torusDist d (l + 3) (e i).1 (e j).1 ≤ 1 + 1 := by
      calc torusDist d (l + 3) (e i).1 (e j).1
          ≤ torusDist d (l + 3) (e i).1 (edgeEnd2 (e i)) + torusDist d (l + 3) (edgeEnd2 (e i)) (e j).1 :=
            torusDist_triangle d (l + 3) _ _ _
        _ = torusDist d (l + 3) (e i).1 (edgeEnd2 (e i)) + torusDist d (l + 3) (e j).1 (edgeEnd2 (e j)) := by
            congr 1; rw [heq, torusDist_symm]
        _ ≤ 1 + 1 := Nat.add_le_add h1i h1j
    omega

open Classical in
/-- Probability over uniform `e : Fin h → E d l` that `PairSep` fails is `≤ h^2 * (4 R + 1)^d / V`. -/
lemma edgeAvg_not_pairSep_le {d l R h : ℕ} (hd1 : 1 ≤ d) :
    edgeAvg d l h (fun e => if PairSep d l R h e then (0 : ℝ) else 1) ≤
      (h : ℝ) ^ 2 * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := by
  have hpt : ∀ e : Fin h → E d l,
      (if PairSep d l R h e then (0 : ℝ) else 1) ≤
      ∑ i : Fin h, ∑ j : Fin h,
        if i ≠ j ∧ torusDist d (l + 3) (e i).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0 := by
    intro e
    by_cases hp : PairSep d l R h e
    · rw [if_pos hp]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [if_neg hp]
      unfold PairSep at hp; push Not at hp
      rcases hp with ⟨i₀, j₀, hij, hle⟩
      calc (1 : ℝ) = if i₀ ≠ j₀ ∧ torusDist d (l + 3) (e i₀).1 (e j₀).1 ≤ 2 * R then (1 : ℝ) else 0 :=
            (if_pos ⟨hij, hle⟩).symm
        _ ≤ ∑ j : Fin h, if i₀ ≠ j ∧ torusDist d (l + 3) (e i₀).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun j => if i₀ ≠ j ∧ torusDist d (l + 3) (e i₀).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
        _ ≤ ∑ i : Fin h, ∑ j : Fin h, if i ≠ j ∧ torusDist d (l + 3) (e i).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun i => ∑ j : Fin h, if i ≠ j ∧ torusDist d (l + 3) (e i).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
  refine (edgeAvg_mono hpt).trans ?_
  rw [edgeAvg_sum]
  have hi : ∀ i : Fin h,
      edgeAvg d l h (fun e => ∑ j : Fin h, if i ≠ j ∧ torusDist d (l + 3) (e i).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0) ≤
      (h : ℝ) * (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) := fun i => by
    rw [edgeAvg_sum]
    have hj : ∀ j : Fin h,
        edgeAvg d l h (fun e => if i ≠ j ∧ torusDist d (l + 3) (e i).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0) ≤
        ((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) := fun j => by
      by_cases hij : i = j
      · subst hij
        have h0 : (fun e : Fin h → E d l => if i ≠ i ∧ torusDist d (l + 3) (e i).1 (e i).1 ≤ 2 * R then (1 : ℝ) else 0) =
            fun _ => 0 := by funext e; simp
        rw [h0, edgeAvg_const d l h hd1 0]; positivity
      · have heq : (fun e : Fin h → E d l => if i ≠ j ∧ torusDist d (l + 3) (e i).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0) =
            fun e => if torusDist d (l + 3) (e i).1 (e j).1 ≤ 2 * R then (1 : ℝ) else 0 := by
          funext e; simp [hij]
        rw [heq, edgeAvg_pair hd1 hij (fun x y => if torusDist d (l + 3) x.1 y.1 ≤ 2 * R then (1 : ℝ) else 0)]
        have hcard_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by
          rw [card_E]; have := V_pos d l; positivity
        have hsplit : (1 / (Fintype.card (E d l) : ℝ) ^ 2) *
            ∑ e₁ : E d l, ∑ e₂ : E d l, (if torusDist d (l + 3) e₁.1 e₂.1 ≤ 2 * R then (1 : ℝ) else 0) =
            (1 / (Fintype.card (E d l) : ℝ)) * ∑ e₁ : E d l,
              ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e₂ : E d l,
                if torusDist d (l + 3) e₁.1 e₂.1 ≤ 2 * R then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum]; ring_nf
        rw [hsplit]
        calc (1 / (Fintype.card (E d l) : ℝ)) * ∑ e₁ : E d l,
              ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e₂ : E d l,
                if torusDist d (l + 3) e₁.1 e₂.1 ≤ 2 * R then (1 : ℝ) else 0)
            ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e₁ : E d l,
                (((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun e₁ _ => avg_edge_ball_overlap_le hd1 e₁) (by positivity)
          _ = ((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul]
    exact (Finset.sum_le_sum fun j _ => hj j).trans_eq (by simp)
  exact (Finset.sum_le_sum fun i _ => hi i).trans_eq (by simp [sq, mul_assoc])

open Classical in
/-- Single-edge short-orbit avoidance of cut set `T : Fin k → X d l` fails with prob `≤ 2 k (a_h + 1) / V`. -/
private lemma avg_edge_cut_orbit_hit_le {d l k a_h : ℕ} (hd1 : 1 ≤ d)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) :
    (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
      (if ∃ s ≤ a_h, ∃ j : Fin k,
        (σ : X d l → X d l)^[s] e.1 = T j ∨ (σ : X d l → X d l)^[s] (edgeEnd2 e) = T j
       then (1 : ℝ) else 0) ≤
    2 * (k : ℝ) * ((a_h + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
  have hpt : ∀ e : E d l,
      (if ∃ s ≤ a_h, ∃ j : Fin k,
        (σ : X d l → X d l)^[s] e.1 = T j ∨ (σ : X d l → X d l)^[s] (edgeEnd2 e) = T j
       then (1 : ℝ) else 0) ≤
      ∑ s ∈ Finset.range (a_h + 1), ∑ j : Fin k,
        ((if (σ : X d l → X d l)^[s] e.1 = T j then (1 : ℝ) else 0) +
         (if (σ : X d l → X d l)^[s] (edgeEnd2 e) = T j then (1 : ℝ) else 0)) := by
    intro e
    by_cases h : ∃ s ≤ a_h, ∃ j : Fin k,
        (σ : X d l → X d l)^[s] e.1 = T j ∨ (σ : X d l → X d l)^[s] (edgeEnd2 e) = T j
    · rw [if_pos h]
      rcases h with ⟨s, hs, j, hor⟩
      have h1 : (1 : ℝ) ≤ (if (σ : X d l → X d l)^[s] e.1 = T j then (1 : ℝ) else 0) +
          (if (σ : X d l → X d l)^[s] (edgeEnd2 e) = T j then (1 : ℝ) else 0) := by
        rcases hor with h1 | h2
        · simp [h1]; split_ifs <;> norm_num
        · simp [h2]; split_ifs <;> norm_num
      refine h1.trans ((Finset.single_le_sum
        (f := fun j' => (if (σ : X d l → X d l)^[s] e.1 = T j' then (1 : ℝ) else 0) +
          (if (σ : X d l → X d l)^[s] (edgeEnd2 e) = T j' then (1 : ℝ) else 0))
        (fun _ _ => by positivity) (Finset.mem_univ j)).trans ?_)
      exact Finset.single_le_sum
        (f := fun s' => ∑ j' : Fin k, ((if (σ : X d l → X d l)^[s'] e.1 = T j' then (1 : ℝ) else 0) +
          (if (σ : X d l → X d l)^[s'] (edgeEnd2 e) = T j' then (1 : ℝ) else 0)))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.mem_range.mpr (by omega))
    · rw [if_neg h]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by
    rw [card_E]; have := V_pos d l; positivity
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  calc (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, _
      ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, ∑ s ∈ Finset.range (a_h + 1), ∑ j : Fin k,
          ((if (σ : X d l → X d l)^[s] e.1 = T j then (1 : ℝ) else 0) +
           (if (σ : X d l → X d l)^[s] (edgeEnd2 e) = T j then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hpt e) (by positivity)
    _ = ∑ s ∈ Finset.range (a_h + 1), ∑ j : Fin k,
          ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            (if (σ : X d l → X d l)^[s] e.1 = T j then (1 : ℝ) else 0) +
           (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            (if (σ : X d l → X d l)^[s] (edgeEnd2 e) = T j then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_add_distrib, mul_add]
    _ = ∑ s ∈ Finset.range (a_h + 1), ∑ j : Fin k, (2 / (V d l : ℝ)) := by
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro j _
        rw [avg_edge_fst hd1 (fun x => if (σ : X d l → X d l)^[s] x = T j then (1 : ℝ) else 0),
          avg_edge_snd hd1 (fun x => if (σ : X d l → X d l)^[s] x = T j then (1 : ℝ) else 0)]
        have hiter : (∑ x : X d l, if (σ : X d l → X d l)^[s] x = T j then (1 : ℝ) else 0) = 1 := by
          have heq : ∀ x : X d l, ((σ : X d l → X d l)^[s] x = T j) ↔ (x = (σ ^ s)⁻¹ (T j)) := fun x => by
            rw [← Equiv.Perm.coe_pow]
            constructor
            · intro hx; rw [← hx, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
            · intro hx; rw [hx, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          simp_rw [heq]; simp
        rw [hiter]; ring
    _ = 2 * (k : ℝ) * ((a_h + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
        ring

open Classical in
/-- Uniform failure probability of `GoodH` for `h ≤ √k / 4`. -/
lemma prob_not_goodH_le {d l h : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hh : (h : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 4) :
    let r := r_param d l
    let k := k_param d l
    let R := R_ball_param l
    let ah := a_loc l
    boxCutAvg d l r k (fun z t =>
      edgeAvg d l h (fun e =>
        seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1))) ≤
      (2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ) := by
  intro r k R ah
  change (h : ℝ) ≤ Real.sqrt (k : ℝ) / 4 at hh
  have hd1 : 1 ≤ d := by omega
  have hk16 : 16 ≤ k := spec.hk_ge16
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ k by omega))
  have hinv_k_le : 1 / (k : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith [Real.mul_self_sqrt hk_pos.le]
    exact div_le_div_of_nonneg_left zero_le_one hsqrtk_pos hsq
  have h4h2_le : 4 * (h : ℝ) ^ 2 / (k : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hksq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have h4h : 4 * (h : ℝ) ≤ Real.sqrt (k : ℝ) := by linarith only [hh]
    have hstep : 4 * (h : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith only [h4h, hksq, hsqrtk_pos]
    rw [div_le_div_iff₀ hk_pos hsqrtk_pos]
    nlinarith only [hstep, Nat.cast_nonneg (α := ℝ) h]
  have hh2_le : (h : ℝ) ^ 2 / (k : ℝ) ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hnn : 0 ≤ (h : ℝ) ^ 2 / (k : ℝ) := by positivity
    have h4eq : 4 * (h : ℝ) ^ 2 / (k : ℝ) = 4 * ((h : ℝ) ^ 2 / (k : ℝ)) := by ring
    linarith only [h4h2_le, hnn, h4eq]
  -- Decompose `1_{¬ GoodH}` into union bound of the 5 failure indicators:
  let f1 (e : Fin h → E d l) (n : ℕ) (w : Fin n → E d l) : ℝ :=
    ∑ i : Fin h, if (isEffEdge d l ah (net d l n w) (e i) ↔
      isEffBallList d l ah (e i) (subseqIn (edgeBall d l R (e i).1) n w)) then (0 : ℝ) else 1
  let f2 (z : X d l) (t : BoxInj d l r k) (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    ∑ i : Fin h, if ∃ s ≤ ah, ∃ j : Fin k,
      (σ : X d l → X d l)^[s] (e i).1 = shiftedCut t z j ∨
      (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) = shiftedCut t z j then (1 : ℝ) else 0
  let f3 (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    ∑ i : Fin h, ∑ j : Fin h, if i ≠ j ∧ ∃ s ≤ ah,
      (σ : X d l → X d l)^[s] (e i).1 = (e j).1 ∨
      (σ : X d l → X d l)^[s] (e i).1 = edgeEnd2 (e j) ∨
      (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) = (e j).1 ∨
      (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) = edgeEnd2 (e j) then (1 : ℝ) else 0
  let f4 (z : X d l) (t : BoxInj d l r k) (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    ∑ i : Fin h, if isEffEdge d l ah σ (e i) ∧
      ((∀ j : Fin k, (e i).1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
       (∀ j : Fin k, edgeEnd2 (e i) ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
       (∃ j : Fin k, (e i).1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                     edgeEnd2 (e i) ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
    then (1 : ℝ) else 0
  let f5 (z : X d l) (t : BoxInj d l r k) (e : Fin h → E d l) (σ : Equiv.Perm (X d l)) : ℝ :=
    ∑ i₁ : Fin h, ∑ i₂ : Fin h, if i₁ ≠ i₂ ∧ ∃ j : Fin k,
      ((e i₁).1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∨
       edgeEnd2 (e i₁) ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∧
      ((e i₂).1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∨
       edgeEnd2 (e i₂) ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j)
    then (1 : ℝ) else 0
  have hf_nn : ∀ z t e n w, 0 ≤ f1 e n w ∧ 0 ≤ f2 z t e (net d l n w) ∧
      0 ≤ f3 e (net d l n w) ∧ 0 ≤ f4 z t e (net d l n w) ∧ 0 ≤ f5 z t e (net d l n w) := by
    intro z t e n w
    refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num⟩
  have hpt_union : ∀ z t e n w,
      (if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) ≤
      f1 e n w + f2 z t e (net d l n w) + f3 e (net d l n w) +
      f4 z t e (net d l n w) + f5 z t e (net d l n w) := by
    intro z t e n w
    obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hf_nn z t e n w
    by_cases hg : GoodH d l r k R ah h z t e n w
    · rw [if_pos hg]; linarith
    · rw [if_neg hg]
      unfold GoodH at hg; dsimp only at hg
      have hcases : (¬ ∀ i : Fin h, isEffEdge d l ah (net d l n w) (e i) ↔
            isEffBallList d l ah (e i) (subseqIn (edgeBall d l R (e i).1) n w)) ∨
          (¬ ∀ i : Fin h, ∀ s ≤ ah, ∀ j : Fin k,
            (net d l n w : X d l → X d l)^[s] (e i).1 ≠ shiftedCut t z j ∧
            (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ shiftedCut t z j) ∨
          (¬ ∀ i j : Fin h, i ≠ j → ∀ s ≤ ah,
            (net d l n w : X d l → X d l)^[s] (e i).1 ≠ (e j).1 ∧
            (net d l n w : X d l → X d l)^[s] (e i).1 ≠ edgeEnd2 (e j) ∧
            (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ (e j).1 ∧
            (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ edgeEnd2 (e j)) ∨
          (¬ ∀ i : Fin h, isEffEdge d l ah (net d l n w) (e i) →
            (∃ a_i : Fin k, (e i).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) a_i) ∧
            (∃ b_i : Fin k, edgeEnd2 (e i) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) b_i) ∧
            (∀ j : Fin k, ¬ ((e i).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∧
              edgeEnd2 (e i) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j))) ∨
          (¬ ∀ i₁ i₂ : Fin h, i₁ ≠ i₂ → ∀ j : Fin k,
            ¬ (((e i₁).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                edgeEnd2 (e i₁) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∧
               ((e i₂).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                edgeEnd2 (e i₂) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j))) := by
        tauto
      rcases hcases with h1 | h2 | h3 | h4 | h5
      · push Not at h1; rcases h1 with ⟨i₀, hi₀⟩
        have hge1 : (1 : ℝ) ≤ f1 e n w := by
          calc (1 : ℝ) = if (isEffEdge d l ah (net d l n w) (e i₀) ↔
                isEffBallList d l ah (e i₀) (subseqIn (edgeBall d l R (e i₀).1) n w)) then (0 : ℝ) else 1 :=
                (if_neg (by tauto)).symm
            _ ≤ f1 e n w := Finset.single_le_sum
                (f := fun i => if (isEffEdge d l ah (net d l n w) (e i) ↔
                  isEffBallList d l ah (e i) (subseqIn (edgeBall d l R (e i).1) n w)) then (0 : ℝ) else 1)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
        linarith
      · push Not at h2; rcases h2 with ⟨i₀, s, hs, j, hor⟩
        have hor' : (net d l n w : X d l → X d l)^[s] (e i₀).1 = shiftedCut t z j ∨
            (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = shiftedCut t z j := by tauto
        have hge1 : (1 : ℝ) ≤ f2 z t e (net d l n w) := by
          calc (1 : ℝ) = if ∃ s ≤ ah, ∃ j : Fin k,
                (net d l n w : X d l → X d l)^[s] (e i₀).1 = shiftedCut t z j ∨
                (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = shiftedCut t z j then (1 : ℝ) else 0 :=
                (if_pos ⟨s, hs, j, hor'⟩).symm
            _ ≤ f2 z t e (net d l n w) := Finset.single_le_sum
                (f := fun i => if ∃ s ≤ ah, ∃ j : Fin k,
                  (net d l n w : X d l → X d l)^[s] (e i).1 = shiftedCut t z j ∨
                  (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i)) = shiftedCut t z j then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
        linarith
      · push Not at h3; rcases h3 with ⟨i₀, j₀, hij, s, hs, hor⟩
        have hor' : (net d l n w : X d l → X d l)^[s] (e i₀).1 = (e j₀).1 ∨
            (net d l n w : X d l → X d l)^[s] (e i₀).1 = edgeEnd2 (e j₀) ∨
            (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = (e j₀).1 ∨
            (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = edgeEnd2 (e j₀) := by tauto
        have hge1 : (1 : ℝ) ≤ f3 e (net d l n w) := by
          calc (1 : ℝ) = if i₀ ≠ j₀ ∧ ∃ s ≤ ah,
                (net d l n w : X d l → X d l)^[s] (e i₀).1 = (e j₀).1 ∨
                (net d l n w : X d l → X d l)^[s] (e i₀).1 = edgeEnd2 (e j₀) ∨
                (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = (e j₀).1 ∨
                (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = edgeEnd2 (e j₀) then (1 : ℝ) else 0 :=
                (if_pos ⟨hij, s, hs, hor'⟩).symm
            _ ≤ ∑ j : Fin h, if i₀ ≠ j ∧ ∃ s ≤ ah,
                (net d l n w : X d l → X d l)^[s] (e i₀).1 = (e j).1 ∨
                (net d l n w : X d l → X d l)^[s] (e i₀).1 = edgeEnd2 (e j) ∨
                (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = (e j).1 ∨
                (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = edgeEnd2 (e j) then (1 : ℝ) else 0 :=
                Finset.single_le_sum
                  (f := fun j => if i₀ ≠ j ∧ ∃ s ≤ ah,
                    (net d l n w : X d l → X d l)^[s] (e i₀).1 = (e j).1 ∨
                    (net d l n w : X d l → X d l)^[s] (e i₀).1 = edgeEnd2 (e j) ∨
                    (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = (e j).1 ∨
                    (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i₀)) = edgeEnd2 (e j) then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
            _ ≤ f3 e (net d l n w) := Finset.single_le_sum
                (f := fun i => ∑ j : Fin h, if i ≠ j ∧ ∃ s ≤ ah,
                  (net d l n w : X d l → X d l)^[s] (e i).1 = (e j).1 ∨
                  (net d l n w : X d l → X d l)^[s] (e i).1 = edgeEnd2 (e j) ∨
                  (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i)) = (e j).1 ∨
                  (net d l n w : X d l → X d l)^[s] (edgeEnd2 (e i)) = edgeEnd2 (e j) then (1 : ℝ) else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
        linarith
      · have h4ex : ∃ i₀ : Fin h, isEffEdge d l ah (net d l n w) (e i₀) ∧
            ((∀ j : Fin k, (e i₀).1 ∉ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∨
             (∀ j : Fin k, edgeEnd2 (e i₀) ∉ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∨
             (∃ j : Fin k, (e i₀).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∧
               edgeEnd2 (e i₀) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j)) := by
          by_contra hc
          apply h4; intro i heff
          have hci : ¬ ((∀ j : Fin k, (e i).1 ∉ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∨
              (∀ j : Fin k, edgeEnd2 (e i) ∉ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∨
              (∃ j : Fin k, (e i).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∧
                edgeEnd2 (e i) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j)) :=
            fun hb => hc ⟨i, heff, hb⟩
          have hA : ∃ a_i : Fin k, (e i).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) a_i := by
            by_contra hno; exact hci (Or.inl fun j hj => hno ⟨j, hj⟩)
          have hB : ∃ b_i : Fin k, edgeEnd2 (e i) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) b_i := by
            by_contra hno; exact hci (Or.inr (Or.inl fun j hj => hno ⟨j, hj⟩))
          have hC : ∀ j : Fin k, ¬ ((e i).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∧
              edgeEnd2 (e i) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) :=
            fun j hj => hci (Or.inr (Or.inr ⟨j, hj⟩))
          exact ⟨hA, hB, hC⟩
        rcases h4ex with ⟨i₀, heff, hbad'⟩
        have hge1 : (1 : ℝ) ≤ f4 z t e (net d l n w) := by
          calc (1 : ℝ) = if isEffEdge d l ah (net d l n w) (e i₀) ∧
                ((∀ j : Fin k, (e i₀).1 ∉ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∨
                 (∀ j : Fin k, edgeEnd2 (e i₀) ∉ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∨
                 (∃ j : Fin k, (e i₀).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∧
                   edgeEnd2 (e i₀) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j))
                then (1 : ℝ) else 0 := (if_pos ⟨heff, hbad'⟩).symm
            _ ≤ f4 z t e (net d l n w) := Finset.single_le_sum
                (f := fun i => if isEffEdge d l ah (net d l n w) (e i) ∧
                  ((∀ j : Fin k, (e i).1 ∉ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∨
                   (∀ j : Fin k, edgeEnd2 (e i) ∉ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∨
                   (∃ j : Fin k, (e i).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∧
                     edgeEnd2 (e i) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j))
                  then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
        linarith
      · push Not at h5; rcases h5 with ⟨i₁, i₂, hij, j, hj⟩
        have hge1 : (1 : ℝ) ≤ f5 z t e (net d l n w) := by
          calc (1 : ℝ) = if i₁ ≠ i₂ ∧ ∃ j : Fin k,
                ((e i₁).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                 edgeEnd2 (e i₁) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∧
                ((e i₂).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                 edgeEnd2 (e i₂) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j)
                then (1 : ℝ) else 0 := (if_pos ⟨hij, j, hj⟩).symm
            _ ≤ ∑ i₂' : Fin h, if i₁ ≠ i₂' ∧ ∃ j : Fin k,
                ((e i₁).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                 edgeEnd2 (e i₁) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∧
                ((e i₂').1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                 edgeEnd2 (e i₂') ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j)
                then (1 : ℝ) else 0 :=
                Finset.single_le_sum
                  (f := fun i₂' => if i₁ ≠ i₂' ∧ ∃ j : Fin k,
                    ((e i₁).1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                     edgeEnd2 (e i₁) ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∧
                    ((e i₂').1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                     edgeEnd2 (e i₂') ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j)
                    then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₂)
            _ ≤ f5 z t e (net d l n w) := Finset.single_le_sum
                (f := fun i₁' => ∑ i₂' : Fin h, if i₁' ≠ i₂' ∧ ∃ j : Fin k,
                  ((e i₁').1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                   edgeEnd2 (e i₁') ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j) ∧
                  ((e i₂').1 ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j ∨
                   edgeEnd2 (e i₂') ∈ inArc (net d l n w) (shiftedCut t z) (shiftedCut_injective t z) j)
                  then (1 : ℝ) else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₁)
        linarith
  -- Bound each of the 5 expectations:
  have hB1 : boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun e => seqAvg d l a (f1 e))) ≤
      (h : ℝ) / Real.sqrt (k : ℝ) := by
    have he1 : ∀ e : Fin h → E d l, seqAvg d l a (f1 e) ≤ (h : ℝ) / (k : ℝ) := fun e => by
      have hsum : seqAvg d l a (f1 e) = ∑ i : Fin h, seqAvg d l a (fun n w =>
          if (isEffEdge d l ah (net d l n w) (e i) ↔
            isEffBallList d l ah (e i) (subseqIn (edgeBall d l R (e i).1) n w)) then (0 : ℝ) else 1) := by
        -- Use induction on Finset for `seqAvg` of finite sum:
        have hgen : ∀ (S : Finset (Fin h)),
            seqAvg d l a (fun n w => ∑ i ∈ S,
              if (isEffEdge d l ah (net d l n w) (e i) ↔
                isEffBallList d l ah (e i) (subseqIn (edgeBall d l R (e i).1) n w)) then (0 : ℝ) else 1) =
            ∑ i ∈ S, seqAvg d l a (fun n w =>
              if (isEffEdge d l ah (net d l n w) (e i) ↔
                isEffBallList d l ah (e i) (subseqIn (edgeBall d l R (e i).1) n w)) then (0 : ℝ) else 1) := by
          intro S; induction S using Finset.induction_on with
          | empty => simp [seqAvg_const]
          | @insert i S hi ih =>
            simp_rw [Finset.sum_insert hi]
            rw [seqAvg_add d l a (B := (S.card + 1 : ℝ)) (by positivity)
              (fun _ _ => by split_ifs <;> norm_num; linarith [Nat.cast_nonneg (α := ℝ) S.card])
              (fun _ _ => by
                rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
                calc (∑ j ∈ S, _) ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                  _ = (S.card : ℝ) := by simp
                  _ ≤ (S.card : ℝ) + 1 := by linarith), ih]
        exact hgen Finset.univ
      rw [hsum]
      calc ∑ i : Fin h, seqAvg d l a _
          ≤ ∑ _i : Fin h, (1 / (k : ℝ)) :=
            Finset.sum_le_sum fun i _ =>
              (prob_isEffEdge_ne_ball_le (R := R) (a_h := ah) (K := K_hop_param l) ha0 spec.hfit (e i)).trans spec.hball_err
        _ = (h : ℝ) / (k : ℝ) := by simp [div_eq_mul_inv]
    calc boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun e => seqAvg d l a (f1 e)))
        ≤ boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun _ => (h : ℝ) / (k : ℝ))) :=
          boxCutAvg_mono fun _ _ => edgeAvg_mono he1
      _ = (h : ℝ) / (k : ℝ) := by
          rw [edgeAvg_const d l h hd1, boxCutAvg_const spec.hr_le spec.hkr]
      _ ≤ (h : ℝ) / Real.sqrt (k : ℝ) := by
          calc (h : ℝ) / (k : ℝ) = (h : ℝ) * (1 / (k : ℝ)) := by ring
            _ ≤ (h : ℝ) * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hinv_k_le (Nat.cast_nonneg h)
            _ = (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  have hB2 : boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (f2 z t e))) ≤
      2 * (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hzt : ∀ z t, edgeAvg d l h (fun e => avg d l a (f2 z t e)) ≤ 2 * (h : ℝ) / (k : ℝ) := fun z t => by
      have hcomm : edgeAvg d l h (fun e => avg d l a (f2 z t e)) =
          avg d l a (fun σ => edgeAvg d l h (fun e => f2 z t e σ)) := by
        unfold edgeAvg; rw [avg_mul_const, avg_sum]
      rw [hcomm]
      refine (avg_mono d l a ha0 _ (fun _ => 2 * (h : ℝ) / (k : ℝ)) fun σ => ?_).trans_eq (avg_const d l a _)
      dsimp only [f2]; rw [edgeAvg_sum]
      calc ∑ i : Fin h, edgeAvg d l h (fun e =>
            if ∃ s ≤ ah, ∃ j : Fin k,
              (σ : X d l → X d l)^[s] (e i).1 = shiftedCut t z j ∨
              (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) = shiftedCut t z j then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin h, (2 * (k : ℝ) * ((ah + 1 : ℕ) : ℝ) / (V d l : ℝ)) :=
            Finset.sum_le_sum fun i _ => by
              rw [edgeAvg_coord hd1 i (fun x =>
                if ∃ s ≤ ah, ∃ j : Fin k,
                  (σ : X d l → X d l)^[s] x.1 = shiftedCut t z j ∨
                  (σ : X d l → X d l)^[s] (edgeEnd2 x) = shiftedCut t z j then (1 : ℝ) else 0)]
              exact avg_edge_cut_orbit_hit_le hd1 σ (shiftedCut t z)
        _ = 2 * (h : ℝ) * ((k : ℝ) * ((ah + 1 : ℕ) : ℝ) / (V d l : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ 2 * (h : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left spec.hcut_ovl (by positivity)
        _ = 2 * (h : ℝ) / (k : ℝ) := by ring
    calc boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (f2 z t e)))
        ≤ boxCutAvg d l r k (fun _ _ => 2 * (h : ℝ) / (k : ℝ)) := boxCutAvg_mono hzt
      _ = 2 * (h : ℝ) / (k : ℝ) := boxCutAvg_const spec.hr_le spec.hkr _
      _ ≤ 2 * (h : ℝ) / Real.sqrt (k : ℝ) := by
          calc 2 * (h : ℝ) / (k : ℝ) = (2 * (h : ℝ)) * (1 / (k : ℝ)) := by ring
            _ ≤ (2 * (h : ℝ)) * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hinv_k_le (by positivity)
            _ = 2 * (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  have hB3 : boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun e => avg d l a (f3 e))) ≤
      (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hcomm : edgeAvg d l h (fun e => avg d l a (f3 e)) =
        avg d l a (fun σ => edgeAvg d l h (fun e => f3 e σ)) := by
      unfold edgeAvg; rw [avg_mul_const, avg_sum]
    have hle_σ : ∀ σ : Equiv.Perm (X d l), edgeAvg d l h (fun e => f3 e σ) ≤ (h : ℝ) ^ 2 / (k : ℝ) := fun σ => by
      let P3 (x y : E d l) : Prop := ∃ s ≤ ah,
        (σ : X d l → X d l)^[s] x.1 = y.1 ∨
        (σ : X d l → X d l)^[s] x.1 = edgeEnd2 y ∨
        (σ : X d l → X d l)^[s] (edgeEnd2 x) = y.1 ∨
        (σ : X d l → X d l)^[s] (edgeEnd2 x) = edgeEnd2 y
      dsimp only [f3]; rw [edgeAvg_sum]
      have hi : ∀ i : Fin h,
          edgeAvg d l h (fun e => ∑ j : Fin h, if i ≠ j ∧ P3 (e i) (e j) then (1 : ℝ) else 0) ≤
          (h : ℝ) * (1 / (k : ℝ)) := fun i => by
        rw [edgeAvg_sum]
        have hj : ∀ j : Fin h,
            edgeAvg d l h (fun e => if i ≠ j ∧ P3 (e i) (e j) then (1 : ℝ) else 0) ≤ 1 / (k : ℝ) := fun j => by
          by_cases hij : i = j
          · subst hij
            have h0 : (fun e : Fin h → E d l => if i ≠ i ∧ P3 (e i) (e i) then (1 : ℝ) else 0) = fun _ => 0 := by
              funext e; simp
            rw [h0, edgeAvg_const d l h hd1 0]; positivity
          · have heq : (fun e : Fin h → E d l => if i ≠ j ∧ P3 (e i) (e j) then (1 : ℝ) else 0) =
                fun e => if P3 (e i) (e j) then (1 : ℝ) else 0 := by
              funext e; simp [hij]
            rw [heq, edgeAvg_pair hd1 hij (fun x y => if P3 x y then (1 : ℝ) else 0)]
            have hcard_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by
              rw [card_E]; have := V_pos d l; positivity
            have hsplit : (1 / (Fintype.card (E d l) : ℝ) ^ 2) * ∑ e₁ : E d l, ∑ e₂ : E d l,
                (if P3 e₁ e₂ then (1 : ℝ) else 0) =
                (1 / (Fintype.card (E d l) : ℝ)) * ∑ e₁ : E d l,
                  ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e₂ : E d l, if P3 e₁ e₂ then (1 : ℝ) else 0) := by
              rw [← Finset.mul_sum]; ring_nf
            rw [hsplit]
            calc (1 / (Fintype.card (E d l) : ℝ)) * ∑ e₁ : E d l,
                  ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e₂ : E d l, if P3 e₁ e₂ then (1 : ℝ) else 0)
                ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e₁ : E d l, (1 / (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₁ _ =>
                    (avg_edge_short_orbit_overlap_le hd1 σ e₁).trans spec.horb_ovl) (by positivity)
              _ = 1 / (k : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul]
        exact (Finset.sum_le_sum fun j _ => hj j).trans_eq (by simp)
      exact (Finset.sum_le_sum fun i _ => hi i).trans_eq (by simp [sq, div_eq_mul_inv]; ring)
    have havg_le : edgeAvg d l h (fun e => avg d l a (f3 e)) ≤ (h : ℝ) ^ 2 / (k : ℝ) := by
      rw [hcomm]
      exact (avg_mono d l a ha0 _ _ hle_σ).trans_eq (avg_const d l a _)
    calc boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun e => avg d l a (f3 e)))
        = edgeAvg d l h (fun e => avg d l a (f3 e)) := boxCutAvg_const spec.hr_le spec.hkr _
      _ ≤ (h : ℝ) ^ 2 / (k : ℝ) := havg_le
      _ ≤ (h : ℝ) / Real.sqrt (k : ℝ) := hh2_le
  have hB4 : boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (f4 z t e))) ≤
      C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hzt : ∀ z t, edgeAvg d l h (fun e => avg d l a (f4 z t e)) =
        (h : ℝ) * avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
          if isEffEdge d l ah σ e ∧
            ((∀ j : Fin k, e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
             (∀ j : Fin k, edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
             (∃ j : Fin k, e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                           edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
          then (1 : ℝ) else 0) := fun z t => by
      have hcomm : edgeAvg d l h (fun e => avg d l a (f4 z t e)) =
          avg d l a (fun σ => edgeAvg d l h (fun e => f4 z t e σ)) := by
        unfold edgeAvg; rw [avg_mul_const, avg_sum]
      rw [hcomm, ← avg_mul_const]
      apply congrArg (avg d l a); funext σ
      let P4 (x : E d l) : Prop := isEffEdge d l ah σ x ∧
        ((∀ j : Fin k, x.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
         (∀ j : Fin k, edgeEnd2 x ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
         (∃ j : Fin k, x.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                       edgeEnd2 x ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
      dsimp only [f4]; rw [edgeAvg_sum]
      change ∑ i : Fin h, edgeAvg d l h (fun e => if P4 (e i) then (1 : ℝ) else 0) =
        (h : ℝ) * ((1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, if P4 e then (1 : ℝ) else 0)
      have hi : ∀ i : Fin h,
          edgeAvg d l h (fun e => if P4 (e i) then (1 : ℝ) else 0) =
          (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, if P4 e then (1 : ℝ) else 0 :=
        fun i => edgeAvg_coord hd1 i (fun x => if P4 x then (1 : ℝ) else 0)
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hzt]; rw [boxCutAvg_smul]
    calc (h : ℝ) * boxCutAvg d l r k (fun z t => avg d l a _)
        ≤ (h : ℝ) * (C_p / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left spec.heff_bad (Nat.cast_nonneg h)
      _ = C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  have hB5 : boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (f5 z t e))) ≤
      C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by
    have hzt : ∀ z t, edgeAvg d l h (fun e => avg d l a (f5 z t e)) ≤
        (4 * (h : ℝ) ^ 2) * avg d l a (fun σ =>
          ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := fun z t => by
      have hcomm : edgeAvg d l h (fun e => avg d l a (f5 z t e)) =
          avg d l a (fun σ => edgeAvg d l h (fun e => f5 z t e σ)) := by
        unfold edgeAvg; rw [avg_mul_const, avg_sum]
      rw [hcomm, ← avg_mul_const]
      refine avg_mono d l a ha0 _ _ fun σ => ?_
      let P5 (x y : E d l) : Prop := ∃ j : Fin k,
        (x.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∨
         edgeEnd2 x ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∧
        (y.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∨
         edgeEnd2 y ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j)
      dsimp only [f5]; rw [edgeAvg_sum]
      have hi : ∀ i₁ : Fin h,
          edgeAvg d l h (fun e => ∑ i₂ : Fin h, if i₁ ≠ i₂ ∧ P5 (e i₁) (e i₂) then (1 : ℝ) else 0) ≤
          (h : ℝ) * (4 * ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2) := fun i₁ => by
        rw [edgeAvg_sum]
        have hj : ∀ i₂ : Fin h,
            edgeAvg d l h (fun e => if i₁ ≠ i₂ ∧ P5 (e i₁) (e i₂) then (1 : ℝ) else 0) ≤
            4 * ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2 := fun i₂ => by
          by_cases hij : i₁ = i₂
          · subst hij
            have h0 : (fun e : Fin h → E d l => if i₁ ≠ i₁ ∧ P5 (e i₁) (e i₁) then (1 : ℝ) else 0) = fun _ => 0 := by
              funext e; simp
            rw [h0, edgeAvg_const d l h hd1 0]
            exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · have heq : (fun e : Fin h → E d l => if i₁ ≠ i₂ ∧ P5 (e i₁) (e i₂) then (1 : ℝ) else 0) =
                fun e => if P5 (e i₁) (e i₂) then (1 : ℝ) else 0 := by
              funext e; simp [hij]
            rw [heq, edgeAvg_pair hd1 hij (fun x y => if P5 x y then (1 : ℝ) else 0)]
            exact avg_edge_pair_same_inArc_le hd1 σ (shiftedCut t z) (shiftedCut_injective t z)
        exact (Finset.sum_le_sum fun i₂ _ => hj i₂).trans_eq (by simp)
      exact (Finset.sum_le_sum fun i₁ _ => hi i₁).trans_eq (by simp [sq]; ring)
    have hCp_nn : 0 ≤ C_p := by
      have h0 : (0 : ℝ) ≤ boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
          ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) := by
        have h := boxCutAvg_mono (d := d) (l := l) (r := r) (k := k)
          (φ := fun _ _ => (0 : ℝ))
          (ψ := fun z t => avg d l a (fun σ => ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2))
          (fun z t => by
            rw [← avg_const d l a 0]
            exact avg_mono d l a ha0 _ _ fun σ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rwa [boxCutAvg_const spec.hr_le spec.hkr 0] at h
      have h1 : (0 : ℝ) ≤ C_p / (k : ℝ) := h0.trans spec.hwsq
      by_contra hc; push Not at hc
      have hneg : C_p / (k : ℝ) < 0 := div_neg_of_neg_of_pos hc hk_pos
      linarith only [h1, hneg]
    calc boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (f5 z t e)))
        ≤ boxCutAvg d l r k (fun z t => (4 * (h : ℝ) ^ 2) * avg d l a (fun σ =>
            ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) :=
          boxCutAvg_mono hzt
      _ = (4 * (h : ℝ) ^ 2) * boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
            ∑ j : Fin k, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) j) ^ 2)) :=
          boxCutAvg_smul d l r k _ _
      _ ≤ (4 * (h : ℝ) ^ 2) * (C_p / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left spec.hwsq (by positivity)
      _ = C_p * (4 * (h : ℝ) ^ 2 / (k : ℝ)) := by ring
      _ ≤ C_p * ((h : ℝ) / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left h4h2_le hCp_nn
      _ = C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by ring
  -- Combine all 5 bounds via `seqAvg_le_seqAvg` and `seqAvg_add`:
  have hB_bound : (h : ℝ) + (h : ℝ) ^ 2 + 1 ≥ 0 := by positivity
  have hcomb : ∀ z t e,
      seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1) ≤
      seqAvg d l a (f1 e) + avg d l a (f2 z t e) + avg d l a (f3 e) +
      avg d l a (f4 z t e) + avg d l a (f5 z t e) := fun z t e => by
    let B : ℝ := (h : ℝ) ^ 2 + (h : ℝ) + 1
    have hB0 : 0 ≤ B := by positivity
    have hbd1 : ∀ n w, |f1 e n w| ≤ B := fun n w => by
      rw [abs_of_nonneg (hf_nn z t e n w).1]
      calc f1 e n w ≤ ∑ _i : Fin h, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (h : ℝ) := by simp
        _ ≤ B := by dsimp only [B]; nlinarith [Nat.cast_nonneg (α := ℝ) h]
    have hbd2 : ∀ n w, |f2 z t e (net d l n w)| ≤ B := fun n w => by
      rw [abs_of_nonneg (hf_nn z t e n w).2.1]
      calc f2 z t e (net d l n w) ≤ ∑ _i : Fin h, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (h : ℝ) := by simp
        _ ≤ B := by dsimp only [B]; nlinarith [Nat.cast_nonneg (α := ℝ) h]
    have hbd3 : ∀ n w, |f3 e (net d l n w)| ≤ B := fun n w => by
      rw [abs_of_nonneg (hf_nn z t e n w).2.2.1]
      calc f3 e (net d l n w) ≤ ∑ _i : Fin h, ∑ _j : Fin h, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (h : ℝ) ^ 2 := by simp [sq]
        _ ≤ B := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) h]
    have hbd4 : ∀ n w, |f4 z t e (net d l n w)| ≤ B := fun n w => by
      rw [abs_of_nonneg (hf_nn z t e n w).2.2.2.1]
      calc f4 z t e (net d l n w) ≤ ∑ _i : Fin h, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (h : ℝ) := by simp
        _ ≤ B := by dsimp only [B]; nlinarith [Nat.cast_nonneg (α := ℝ) h]
    have hbd5 : ∀ n w, |f5 z t e (net d l n w)| ≤ B := fun n w => by
      rw [abs_of_nonneg (hf_nn z t e n w).2.2.2.2]
      calc f5 z t e (net d l n w) ≤ ∑ _i : Fin h, ∑ _j : Fin h, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (h : ℝ) ^ 2 := by simp [sq]
        _ ≤ B := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) h]
    have hle := seqAvg_le_seqAvg d l ha0 (B := 5 * B) (by positivity)
      (fun n w => by
        by_cases hg : GoodH d l r k R ah h z t e n w
        · simp [hg]; positivity
        · simp [hg]; dsimp only [B]; nlinarith [Nat.cast_nonneg (α := ℝ) h])
      (fun n w => by
        have := hf_nn z t e n w
        have h1 := hbd1 n w; have h2 := hbd2 n w; have h3 := hbd3 n w; have h4 := hbd4 n w; have h5 := hbd5 n w
        rw [abs_of_nonneg (by linarith)]
        linarith [abs_le.mp h1, abs_le.mp h2, abs_le.mp h3, abs_le.mp h4, abs_le.mp h5])
      (hpt_union z t e)
    refine hle.trans_eq ?_
    rw [seqAvg_add d l a (B := 4 * B) (by positivity)
      (fun n w => by
        have := hf_nn z t e n w
        rw [abs_of_nonneg (by linarith)]
        linarith [abs_le.mp (hbd1 n w), abs_le.mp (hbd2 n w), abs_le.mp (hbd3 n w), abs_le.mp (hbd4 n w)])
      (fun n w => (hbd5 n w).trans (by linarith)),
      seqAvg_add d l a (B := 3 * B) (by positivity)
      (fun n w => by
        have := hf_nn z t e n w
        rw [abs_of_nonneg (by linarith)]
        linarith [abs_le.mp (hbd1 n w), abs_le.mp (hbd2 n w), abs_le.mp (hbd3 n w)])
      (fun n w => (hbd4 n w).trans (by linarith)),
      seqAvg_add d l a (B := 2 * B) (by positivity)
      (fun n w => by
        have := hf_nn z t e n w
        rw [abs_of_nonneg (by linarith)]
        linarith [abs_le.mp (hbd1 n w), abs_le.mp (hbd2 n w)])
      (fun n w => (hbd3 n w).trans (by linarith)),
      seqAvg_add d l a (B := B) hB0 hbd1 hbd2]
    simp_rw [← avg_eq_seqAvg]
  calc boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
        seqAvg d l a (fun n w => if GoodH d l r k R ah h z t e n w then (0 : ℝ) else 1)))
      ≤ boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e =>
          seqAvg d l a (f1 e) + avg d l a (f2 z t e) + avg d l a (f3 e) +
          avg d l a (f4 z t e) + avg d l a (f5 z t e))) :=
        boxCutAvg_mono fun z t => edgeAvg_mono (hcomb z t)
    _ = boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun e => seqAvg d l a (f1 e))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (f2 z t e))) +
        boxCutAvg d l r k (fun _ _ => edgeAvg d l h (fun e => avg d l a (f3 e))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (f4 z t e))) +
        boxCutAvg d l r k (fun z t => edgeAvg d l h (fun e => avg d l a (f5 z t e))) := by
        simp_rw [edgeAvg_add, boxCutAvg_add]
    _ ≤ (h : ℝ) / Real.sqrt (k : ℝ) + 2 * (h : ℝ) / Real.sqrt (k : ℝ) +
        (h : ℝ) / Real.sqrt (k : ℝ) + C_p * (h : ℝ) / Real.sqrt (k : ℝ) +
        C_p * (h : ℝ) / Real.sqrt (k : ℝ) := by linarith
    _ = (2 * C_p + 4) * (h : ℝ) / Real.sqrt (k : ℝ) := by ring

end FixedHGoodEvent

section PointwiseGoodHCoupling

open Classical in
/-- Ball-local effective-edge count for `e : Fin h → E d l` on trajectory `(n, w)`. -/
noncomputable def ballEffCount (d l R a_h h : ℕ) (e : Fin h → E d l) (n : ℕ) (w : Fin n → E d l) : ℕ :=
  (Finset.univ.filter fun i : Fin h =>
    isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)).card

/-- On `PairSep ∧ GoodH`, extract `m = ballEffCount` disjoint cut-segment swaps matching the
effective edges in `net d l h e` up to `h * a_h / V`. -/
private lemma goodH_extract_swaps {d l r k R a_h h : ℕ} (hk1 : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    {η : ℝ} (hη : 0 ≤ η) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let m := ballEffCount d l R a_h h e n w
    ∃ (a b : Fin m → Fin k),
      Function.Injective a ∧ Function.Injective b ∧ (∀ s₁ s₂, a s₁ ≠ b s₂) ∧
      (∑ s : Fin m, (segWeight σ T hT (a s) + segWeight σ T hT (b s))) ≤
        ∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))) ∧
      ∀ (τ : Equiv.Perm (Fin k)) (q : ℕ),
        let σ' := σ * liftPerm T hT τ
        let π' := segPerm σ T hT * τ
        let ρ_seg := ((List.finRange m).map (fun s => Equiv.swap (a s) (b s))).prod
        |ranks d l (σ' * net d l h e) q - η * ranksK k (π' * ρ_seg) q| ≤
          (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) +
          maxUncut σ T +
          (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
            (fun x => |(∑ y ∈ orbitOf (π' * ρ_seg) x, segWeight σ T hT y) -
              (lenK k (π' * ρ_seg) x : ℝ) * (cutMass σ T hT / (k : ℝ))|) +
          (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
          |cutMass σ T hT - η| := by
  classical
  intro σ T hT m
  obtain ⟨hmatch, hno_cut, hno_orb, heff_arcs, heff_disj⟩ := hgood
  have hdisj := pairSep_imp_disj_ends hR hsep
  let P (i : Fin h) : Bool := decide (isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w))
  let effL : List (Fin h) := (List.finRange h).filter (fun i => P i)
  have hP_false : ∀ i : Fin h, P i = false → ¬ isEffEdge d l a_h σ (e i) := by
    intro i hpf heff
    have hball : isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w) := (hmatch i).mp heff
    simp [P, hball] at hpf
  have heffL_nd : effL.Nodup := (List.nodup_finRange h).filter _
  have heffL_len : effL.length = m := by
    dsimp only [effL, m, ballEffCount]
    have hto : effL.toFinset = Finset.univ.filter (fun i : Fin h =>
        isEffBallList d l a_h (e i) (subseqIn (edgeBall d l R (e i).1) n w)) := by
      ext i; simp [effL, P]
    rw [← List.toFinset_card_of_nodup heffL_nd, hto]
  -- Index elements of `effL` by `Fin m`:
  let idx (s : Fin m) : Fin h := effL.get (s.cast heffL_len.symm)
  have hidx_inj : Function.Injective idx := fun s₁ s₂ heq => by
    have hget := (List.nodup_iff_injective_get.mp heffL_nd) heq
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  have hidx_eff : ∀ s : Fin m, isEffEdge d l a_h σ (e (idx s)) := fun s => by
    have hmem : idx s ∈ effL := List.get_mem effL (s.cast heffL_len.symm)
    have hPtrue : P (idx s) = true := (List.mem_filter.mp hmem).2
    exact (hmatch (idx s)).mpr (of_decide_eq_true hPtrue)
  -- Choose `a s, b s : Fin k` containing the two endpoints of `e (idx s)`:
  let a (s : Fin m) : Fin k := Classical.choose (heff_arcs (idx s) (hidx_eff s)).1
  let b (s : Fin m) : Fin k := Classical.choose (heff_arcs (idx s) (hidx_eff s)).2.1
  have hu_mem : ∀ s : Fin m, (e (idx s)).1 ∈ inArc σ T hT (a s) :=
    fun s => Classical.choose_spec (heff_arcs (idx s) (hidx_eff s)).1
  have hv_mem : ∀ s : Fin m, edgeEnd2 (e (idx s)) ∈ inArc σ T hT (b s) :=
    fun s => Classical.choose_spec (heff_arcs (idx s) (hidx_eff s)).2.1
  have ha_inj : Function.Injective a := fun s₁ s₂ heq => by
    by_contra hne
    exact heff_disj (idx s₁) (idx s₂) (fun h => hne (hidx_inj h)) (a s₁)
      ⟨Or.inl (hu_mem s₁), Or.inl (heq ▸ hu_mem s₂)⟩
  have hb_inj : Function.Injective b := fun s₁ s₂ heq => by
    by_contra hne
    exact heff_disj (idx s₁) (idx s₂) (fun h => hne (hidx_inj h)) (b s₁)
      ⟨Or.inr (hv_mem s₁), Or.inr (heq ▸ hv_mem s₂)⟩
  have hab_disj : ∀ s₁ s₂ : Fin m, a s₁ ≠ b s₂ := fun s₁ s₂ heq => by
    by_cases hs : s₁ = s₂
    · subst hs
      exact (heff_arcs (idx s₁) (hidx_eff s₁)).2.2 (a s₁) ⟨hu_mem s₁, heq ▸ hv_mem s₁⟩
    · exact heff_disj (idx s₁) (idx s₂) (fun h => hs (hidx_inj h)) (a s₁)
        ⟨Or.inl (hu_mem s₁), Or.inr (heq ▸ hv_mem s₂)⟩
  have hsum_w : (∑ s : Fin m, (segWeight σ T hT (a s) + segWeight σ T hT (b s))) ≤
      ∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))) := by
    calc ∑ s : Fin m, (segWeight σ T hT (a s) + segWeight σ T hT (b s))
        ≤ ∑ s : Fin m, (segWeightAt σ T hT (e (idx s)).1 + segWeightAt σ T hT (edgeEnd2 (e (idx s)))) :=
          Finset.sum_le_sum fun s _ => add_le_add (segWeight_le_segWeightAt σ T hT (hu_mem s)) (segWeight_le_segWeightAt σ T hT (hv_mem s))
      _ = ∑ i ∈ Finset.univ.image idx,
            (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))) := by
          rw [Finset.sum_image (fun s₁ _ s₂ _ h => hidx_inj h)]
      _ ≤ ∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i))) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => add_nonneg (segWeightAt_nonneg σ T hT _) (segWeightAt_nonneg σ T hT _)
  -- Show `(effL.map step).prod = ((finRange m).map (fun s => swap (u s) (v s))).prod`:
  have hprod_eq : (effL.map (fun i => step d l (e i))).prod =
      ((List.finRange m).map (fun s => Equiv.swap (e (idx s)).1 (edgeEnd2 (e (idx s))))).prod := by
    have hlist_eq : effL = (List.finRange m).map idx := by
      apply List.ext_get (by simp [heffL_len])
      intro p hp1 hp2
      simp [idx]
    conv_lhs => rw [hlist_eq]
    rw [List.map_map]
    congr 1
  refine ⟨a, b, ha_inj, hb_inj, hab_disj, hsum_w, ?_⟩
  intro τ q σ' π' ρ_seg
  have h1 := ranks_mul_net_sub_eff_le σ T hT τ e hdisj hno_cut hno_orb P hP_false q
  have h2 := ranks_disjoint_swaps_sub_ranksK_le hk1 σ T hT τ a b
    (fun s => (e (idx s)).1) (fun s => edgeEnd2 (e (idx s)))
    ha_inj hb_inj hab_disj hu_mem hv_mem hη q
  rw [hprod_eq] at h1
  have htri := abs_sub_le (ranks d l (σ' * net d l h e) q)
    (ranks d l (σ' * ((List.finRange m).map (fun s => Equiv.swap (e (idx s)).1 (edgeEnd2 (e (idx s))))).prod) q)
    (η * ranksK k (π' * ρ_seg) q)
  linarith

/-- On `PairSep ∧ GoodH`, pointwise bound for the `unifK`-averaged two-time product vs `K_op^m`. -/
lemma goodH_pointwise_two_time_le {d l r k R a_h h : ℕ} (hk1 : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    {η : ℝ} (hη : 0 ≤ η) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let m := ballEffCount d l R a_h h e n w
    let F_K := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    |unifK k (fun τ =>
        g (ranks d l (σ * liftPerm T hT τ)) *
        g (ranks d l ((σ * liftPerm T hT τ) * net d l h e))) -
      unifK k (fun π => F_K π * ((K_op k)^[m] F_K π))| ≤
      2 * maxUncut σ T + 2 * |cutMass σ T hT - η| +
      2 * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) +
      (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
      (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + 4 * (h : ℝ) ^ 2 / (k : ℝ) := by
  intro σ T hT m F_K
  obtain ⟨a, b, ha_inj, hb_inj, hab_disj, _, hrank_end⟩ :=
    goodH_extract_swaps hk1 hR hsep hgood hη
  set ρ_seg : Equiv.Perm (Fin k) := ((List.finRange m).map (fun s => Equiv.swap (a s) (b s))).prod
  -- Step 1: Compare `unifK τ (g(ranks σ') * g(ranks (σ' * net)))` with `unifK π (F_K π * F_K (π * ρ_seg))`:
  have hF_bd : ∀ π, |F_K π| ≤ 1 := fun π => hg.1 _
  have hF_conj : ∀ γ π, F_K (γ * π * γ⁻¹) = F_K π := fun γ π => by
    dsimp only [F_K]; congr 1; funext i; rw [ranksK_conj_inv]
  have hstep1 : |unifK k (fun τ =>
        g (ranks d l (σ * liftPerm T hT τ)) * g (ranks d l ((σ * liftPerm T hT τ) * net d l h e))) -
      unifK k (fun π => F_K π * F_K (π * ρ_seg))| ≤
      2 * maxUncut σ T + 2 * |cutMass σ T hT - η| +
      2 * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) +
      (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
      (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by
    have hshift : unifK k (fun π => F_K π * F_K (π * ρ_seg)) =
        unifK k (fun τ => F_K (segPerm σ T hT * τ) * F_K ((segPerm σ T hT * τ) * ρ_seg)) :=
      (unifK_mul_left k (segPerm σ T hT) (fun π => F_K π * F_K (π * ρ_seg))).symm
    rw [hshift, ← unifK_sub]
    have habs_le : |unifK k (fun τ =>
          g (ranks d l (σ * liftPerm T hT τ)) * g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) -
          F_K (segPerm σ T hT * τ) * F_K ((segPerm σ T hT * τ) * ρ_seg))| ≤
        unifK k (fun τ =>
          |g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ)| +
          |g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) - F_K ((segPerm σ T hT * τ) * ρ_seg)|) := by
      have h1 : |unifK k (fun τ =>
            g (ranks d l (σ * liftPerm T hT τ)) * g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) -
            F_K (segPerm σ T hT * τ) * F_K ((segPerm σ T hT * τ) * ρ_seg))| ≤
          unifK k (fun τ =>
            |g (ranks d l (σ * liftPerm T hT τ)) * g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) -
            F_K (segPerm σ T hT * τ) * F_K ((segPerm σ T hT * τ) * ρ_seg)|) := by
        unfold unifK
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      refine h1.trans (unifK_mono fun τ => ?_)
      set x₁ := g (ranks d l (σ * liftPerm T hT τ))
      set y₁ := g (ranks d l ((σ * liftPerm T hT τ) * net d l h e))
      set x₂ := F_K (segPerm σ T hT * τ)
      set y₂ := F_K ((segPerm σ T hT * τ) * ρ_seg)
      have hx1 : |x₁| ≤ 1 := hg.1 _
      have hy2 : |y₂| ≤ 1 := hg.1 _
      calc |x₁ * y₁ - x₂ * y₂| = |x₁ * (y₁ - y₂) + (x₁ - x₂) * y₂| := by ring_nf
        _ ≤ |x₁ * (y₁ - y₂)| + |(x₁ - x₂) * y₂| := abs_add_le _ _
        _ = |x₁| * |y₁ - y₂| + |x₁ - x₂| * |y₂| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |y₁ - y₂| + |x₁ - x₂| * 1 := add_le_add (mul_le_mul_of_nonneg_right hx1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hy2 (abs_nonneg _))
        _ = |x₁ - x₂| + |y₁ - y₂| := by ring
    let dev (π : Equiv.Perm (Fin k)) : ℝ :=
      (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
        (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
          (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|)
    have hτ1 : ∀ τ, |g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ)| ≤
        maxUncut σ T + dev (segPerm σ T hT * τ) + |cutMass σ T hT - η| := fun τ => by
      apply hg.2; intro i
      have h0 := ranks_disjoint_swaps_sub_ranksK_le (m := 0) hk1 σ T hT τ
        Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
        (fun s => Fin.elim0 s) (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
        (fun s => Fin.elim0 s) (fun s => Fin.elim0 s) hη i
      simpa [dev] using h0
    have hτ2 : ∀ τ, |g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) -
        F_K ((segPerm σ T hT * τ) * ρ_seg)| ≤
        (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
        dev ((segPerm σ T hT * τ) * ρ_seg) +
        (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
        |cutMass σ T hT - η| := fun τ => by
      apply hg.2; intro q; exact hrank_end τ q
    have hdev1 : unifK k (fun τ => dev (segPerm σ T hT * τ)) ≤
        Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) := by
      rw [unifK_mul_left k (segPerm σ T hT) dev]
      exact unifK_max_cycle_dev_le hk1 (segWeight σ T hT)
    have hdev2 : unifK k (fun τ => dev ((segPerm σ T hT * τ) * ρ_seg)) ≤
        Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) := by
      rw [unifK_mul_left k (segPerm σ T hT) (fun π => dev (π * ρ_seg)), unifK_mul_right k ρ_seg dev]
      exact unifK_max_cycle_dev_le hk1 (segWeight σ T hT)
    calc |unifK k (fun τ => _ - _)|
        ≤ unifK k (fun τ => |g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ)| +
            |g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) - F_K ((segPerm σ T hT * τ) * ρ_seg)|) := habs_le
      _ = unifK k (fun τ => |g (ranks d l (σ * liftPerm T hT τ)) - F_K (segPerm σ T hT * τ)|) +
          unifK k (fun τ => |g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) -
            F_K ((segPerm σ T hT * τ) * ρ_seg)|) := unifK_add k _ _
      _ ≤ unifK k (fun τ => maxUncut σ T + dev (segPerm σ T hT * τ) + |cutMass σ T hT - η|) +
          unifK k (fun τ => (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
            dev ((segPerm σ T hT * τ) * ρ_seg) +
            (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
            |cutMass σ T hT - η|) := add_le_add (unifK_mono hτ1) (unifK_mono hτ2)
      _ = (maxUncut σ T + unifK k (fun τ => dev (segPerm σ T hT * τ)) + |cutMass σ T hT - η|) +
          ((h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
            unifK k (fun τ => dev ((segPerm σ T hT * τ) * ρ_seg)) +
            (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
            |cutMass σ T hT - η|) := by
          simp_rw [unifK_add, unifK_const]
      _ ≤ 2 * maxUncut σ T + 2 * |cutMass σ T hT - η| +
          2 * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) +
          (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
          (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by linarith
  -- Step 2: Compare `unifK π (F_K π * F_K (π * ρ_seg))` with `unifK π (F_K π * ((K_op k)^[m] F_K π))`:
  have hstep2 := unifK_distinct_swaps_sub_K_op_iter_le hk1 F_K hF_bd hF_conj a b ha_inj hb_inj hab_disj
  have hm_le_h : (m : ℝ) ≤ (h : ℝ) := by
    have hcard : m ≤ h := by
      classical
      dsimp only [m, ballEffCount]
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hcard
  have h4m_le : 4 * (m : ℝ) ^ 2 / (k : ℝ) ≤ 4 * (h : ℝ) ^ 2 / (k : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_h 2) (by norm_num)
  have htri := abs_sub_le
    (unifK k (fun τ => g (ranks d l (σ * liftPerm T hT τ)) * g (ranks d l ((σ * liftPerm T hT τ) * net d l h e))))
    (unifK k (fun π => F_K π * F_K (π * ρ_seg)))
    (unifK k (fun π => F_K π * ((K_op k)^[m] F_K π)))
  linarith

/-- On `PairSep ∧ GoodH`, pointwise bound for the `unifK`-averaged single-time value at `t` vs `unifK k F_K`. -/
lemma goodH_pointwise_one_time_le {d l r k R a_h h : ℕ} (hk1 : 1 ≤ k) (hR : 8 ≤ R)
    {z : X d l} {t : BoxInj d l r k} {e : Fin h → E d l} {n : ℕ} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hgood : GoodH d l r k R a_h h z t e n w)
    {η : ℝ} (hη : 0 ≤ η) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let σ := net d l n w
    let T := shiftedCut t z
    let hT := shiftedCut_injective t z
    let F_K := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    |unifK k (fun τ => g (ranks d l ((σ * liftPerm T hT τ) * net d l h e))) - unifK k F_K| ≤
      maxUncut σ T + |cutMass σ T hT - η| +
      Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) +
      (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
      (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by
  intro σ T hT F_K
  let m := ballEffCount d l R a_h h e n w
  obtain ⟨a, b, _, _, _, _, hrank_end⟩ := goodH_extract_swaps hk1 hR hsep hgood hη
  let ρ_seg : Equiv.Perm (Fin k) := ((List.finRange m).map (fun s => Equiv.swap (a s) (b s))).prod
  have hshift : unifK k F_K = unifK k (fun τ => F_K ((segPerm σ T hT * τ) * ρ_seg)) := by
    rw [unifK_mul_left k (segPerm σ T hT) (fun π => F_K (π * ρ_seg)), unifK_mul_right k ρ_seg F_K]
  rw [hshift, ← unifK_sub]
  have habs_le : |unifK k (fun τ =>
        g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) - F_K ((segPerm σ T hT * τ) * ρ_seg))| ≤
      unifK k (fun τ =>
        |g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) - F_K ((segPerm σ T hT * τ) * ρ_seg)|) := by
    unfold unifK
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  let dev (π : Equiv.Perm (Fin k)) : ℝ :=
    (Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
      (fun x => |(∑ y ∈ orbitOf π x, segWeight σ T hT y) -
        (lenK k π x : ℝ) * (cutMass σ T hT / (k : ℝ))|)
  have hτ2 : ∀ τ, |g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) -
      F_K ((segPerm σ T hT * τ) * ρ_seg)| ≤
      (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
      dev ((segPerm σ T hT * τ) * ρ_seg) +
      (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
      |cutMass σ T hT - η| := fun τ => by
    apply hg.2; intro q; simpa only [dev, ρ_seg] using hrank_end τ q
  have hdev2 : unifK k (fun τ => dev ((segPerm σ T hT * τ) * ρ_seg)) ≤
      Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) := by
    rw [unifK_mul_left k (segPerm σ T hT) (fun π => dev (π * ρ_seg)), unifK_mul_right k ρ_seg dev]
    exact unifK_max_cycle_dev_le hk1 (segWeight σ T hT)
  calc |unifK k (fun τ => _ - _)|
      ≤ unifK k (fun τ => |g (ranks d l ((σ * liftPerm T hT τ) * net d l h e)) -
          F_K ((segPerm σ T hT * τ) * ρ_seg)|) := habs_le
    _ ≤ unifK k (fun τ => (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
          dev ((segPerm σ T hT * τ) * ρ_seg) +
          (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
          |cutMass σ T hT - η|) := unifK_mono hτ2
    _ = (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) + maxUncut σ T +
        unifK k (fun τ => dev ((segPerm σ T hT * τ) * ρ_seg)) +
        (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
        |cutMass σ T hT - η| := by simp_rw [unifK_add, unifK_const]
    _ ≤ maxUncut σ T + |cutMass σ T hT - η| +
        Real.sqrt (∑ j : Fin k, (segWeight σ T hT j) ^ 2) +
        (∑ i : Fin h, (segWeightAt σ T hT (e i).1 + segWeightAt σ T hT (edgeEnd2 (e i)))) +
        (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by linarith

end PointwiseGoodHCoupling


end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
