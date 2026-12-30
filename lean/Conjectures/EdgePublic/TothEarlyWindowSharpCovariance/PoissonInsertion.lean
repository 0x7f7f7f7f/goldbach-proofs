import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CoarseDirtyTail

/-!
# Continuous-Time Poisson Splitting, Word Insertion, and Coordinate Paths

Pure Mathlib combinatorial identities for `TorusModel.avg`:
1. `avgWeight` representation of `avg` as a finite probability measure on `Equiv.Perm (X d l)`,
   linearity, Fubini, translation invariance, and `avg_split` (`u + s`).
2. `seqAvg`: exact Poisson expectation on finite edge sequences `(n, e : Fin n → E d l)`,
   exact `S`-subsequence restriction `subseqIn`, `seqAvg_word_insert` (exact Radon-Nikodym
   change of measure for a commuting path word `w`), `seqAvg_avoid_eq`, and
   `seqAvg_disjoint_indep` (independence on disjoint edge sets `S₁, S₂`).
3. Simple coordinate paths `coordPath` and conjugate swap words `swapWord` realizing
   `Equiv.swap x y` in `k = 2 * L1 - 1 ≤ 2 * d * torusDist x y` steps, with translation
   equivariance and `|pathEdges| ≤ 4 * d * L1`.
4. Directed first-hit arc predicate `hasFirstHit` (matching `TothEarlyWindowSharpCovariance`)
   and path-insertion comparison `prob_firstHit_le_cycleWindow`.
-/

noncomputable section

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion

open Finset BigOperators
open TorusModel LatticeNashFlows DiscreteExposureBase CoarseDirtyTail

/-! ## Section 1: `avgWeight`, Linearity, Translation Invariance, and Time Splitting -/

section AvgBasics

open Classical in
/-- Exact continuous-time probability weight of a permutation `σ` at time `t`. -/
noncomputable def avgWeight (d l : ℕ) (t : ℝ) (σ : Equiv.Perm (X d l)) : ℝ :=
  avg d l t (fun τ => if τ = σ then 1 else 0)

open Classical in
lemma avg_eq_sum_avgWeight (d l : ℕ) (t : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l t f = ∑ σ : Equiv.Perm (X d l), avgWeight d l t σ * f σ := by
  unfold avg avgWeight
  have hpoint : ∀ τ : Equiv.Perm (X d l),
      f τ = ∑ σ : Equiv.Perm (X d l), (if τ = σ then (1 : ℝ) else 0) * f σ := by
    intro τ; simp
  have hterm : ∀ n : ℕ,
      t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, f (net d l n e) =
      ∑ σ : Equiv.Perm (X d l),
        (t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, if net d l n e = σ then (1 : ℝ) else 0) * f σ := by
    intro n
    conv_lhs => arg 2; arg 2; ext e; rw [hpoint (net d l n e)]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    rw [← Finset.sum_mul, mul_assoc]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun σ _ => (summable_avg_term d l t (fun τ => if τ = σ then 1 else 0)).mul_right (f σ))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _
  rw [tsum_mul_right, ← mul_assoc]
  rfl

lemma avgWeight_nonneg (d l : ℕ) {t : ℝ} (ht : 0 ≤ t) (σ : Equiv.Perm (X d l)) :
    0 ≤ avgWeight d l t σ := by
  unfold avgWeight avg
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => ?_)
  refine mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> norm_num

lemma sum_avgWeight_eq_one (d l : ℕ) (t : ℝ) :
    ∑ σ : Equiv.Perm (X d l), avgWeight d l t σ = 1 := by
  have h := avg_eq_sum_avgWeight d l t (fun _ => 1)
  rw [avg_const] at h
  simpa using h.symm

lemma avg_nonneg (d l : ℕ) {t : ℝ} (ht : 0 ≤ t) {f : Equiv.Perm (X d l) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ avg d l t f := by
  rw [avg_eq_sum_avgWeight]
  exact Finset.sum_nonneg fun σ _ => mul_nonneg (avgWeight_nonneg d l ht σ) (hf σ)

lemma avg_add (d l : ℕ) (t : ℝ) (f g : Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => f σ + g σ) = avg d l t f + avg d l t g := by
  rw [avg_eq_sum_avgWeight, avg_eq_sum_avgWeight, avg_eq_sum_avgWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro σ _; ring

lemma avg_sub (d l : ℕ) (t : ℝ) (f g : Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => f σ - g σ) = avg d l t f - avg d l t g := by
  rw [avg_eq_sum_avgWeight, avg_eq_sum_avgWeight, avg_eq_sum_avgWeight, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro σ _; ring

lemma avg_mul_const (d l : ℕ) (t c : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => c * f σ) = c * avg d l t f := by
  rw [avg_eq_sum_avgWeight, avg_eq_sum_avgWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _; ring

lemma avg_sum {ι : Type*} (d l : ℕ) (t : ℝ) (s : Finset ι) (f : ι → Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, avg d l t (f i) := by
  simp_rw [avg_eq_sum_avgWeight, Finset.mul_sum]
  exact Finset.sum_comm

lemma avg_abs_le (d l : ℕ) {t : ℝ} (ht : 0 ≤ t) (f : Equiv.Perm (X d l) → ℝ) :
    |avg d l t f| ≤ avg d l t (fun σ => |f σ|) := by
  rw [avg_eq_sum_avgWeight, avg_eq_sum_avgWeight]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl; intro σ _
  rw [abs_mul, abs_of_nonneg (avgWeight_nonneg d l ht σ)]

lemma avg_comm (d l : ℕ) (t₁ t₂ : ℝ) (f : Equiv.Perm (X d l) → Equiv.Perm (X d l) → ℝ) :
    avg d l t₁ (fun σ₁ => avg d l t₂ (fun σ₂ => f σ₁ σ₂)) =
    avg d l t₂ (fun σ₂ => avg d l t₁ (fun σ₁ => f σ₁ σ₂)) := by
  simp_rw [avg_eq_sum_avgWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro σ₂ _
  apply Finset.sum_congr rfl; intro σ₁ _; ring

lemma avg_cs_sq (d l : ℕ) {t : ℝ} (ht : 0 ≤ t) (f g : Equiv.Perm (X d l) → ℝ) :
    (avg d l t (fun σ => f σ * g σ)) ^ 2 ≤
      avg d l t (fun σ => (f σ) ^ 2) * avg d l t (fun σ => (g σ) ^ 2) := by
  rw [avg_eq_sum_avgWeight, avg_eq_sum_avgWeight, avg_eq_sum_avgWeight]
  have hrew : ∑ σ : Equiv.Perm (X d l), avgWeight d l t σ * (f σ * g σ) =
      ∑ σ : Equiv.Perm (X d l),
        (Real.sqrt (avgWeight d l t σ) * f σ) * (Real.sqrt (avgWeight d l t σ) * g σ) := by
    apply Finset.sum_congr rfl; intro σ _
    have hw := avgWeight_nonneg d l ht σ
    calc avgWeight d l t σ * (f σ * g σ)
        = (Real.sqrt (avgWeight d l t σ) * Real.sqrt (avgWeight d l t σ)) * (f σ * g σ) := by
          rw [Real.mul_self_sqrt hw]
      _ = _ := by ring
  rw [hrew]
  refine (Finset.sum_mul_sq_le_sq_mul_sq univ _ _).trans (le_of_eq ?_)
  congr 1 <;> (apply Finset.sum_congr rfl; intro σ _; rw [mul_pow, Real.sq_sqrt (avgWeight_nonneg d l ht σ)])

/-- Translation of an edge by `z : X d l`. -/
def transEdge {d l : ℕ} (z : X d l) (e : E d l) : E d l := (e.1 + z, e.2)

lemma transEdge_bijective {d l : ℕ} (z : X d l) : Function.Bijective (transEdge (d := d) (l := l) z) := by
  refine ⟨fun e₁ e₂ h => ?_, fun e => ⟨(e.1 - z, e.2), ?_⟩⟩
  · rcases e₁ with ⟨x₁, j₁⟩; rcases e₂ with ⟨x₂, j₂⟩
    simp only [transEdge, Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) h.2
  · simp [transEdge]

def transEdgeEquiv {d l : ℕ} (z : X d l) : E d l ≃ E d l :=
  Equiv.ofBijective (transEdge z) (transEdge_bijective z)

private lemma step_eq_swap (d l : ℕ) (e : E d l) :
    step d l e = Equiv.swap e.1 (e.1 + eVecT d (l + 3) e.2) := by
  unfold step; apply congrArg (Equiv.swap e.1); funext i; simp [eVecT]

lemma step_transEdge {d l : ℕ} (z : X d l) (e : E d l) :
    step d l (transEdge z e) = (Equiv.addRight z) * step d l e * (Equiv.addRight z)⁻¹ :=
  (step_shift d l z e).symm

lemma net_transEdge {d l n : ℕ} (z : X d l) (e : Fin n → E d l) :
    net d l n (fun i => transEdge z (e i)) =
      (Equiv.addRight z) * net d l n e * (Equiv.addRight z)⁻¹ := by
  unfold net
  have hlist : ∀ L : List (E d l),
      (L.map (fun a => step d l (transEdge z a))).prod =
        (Equiv.addRight z) * (L.map (step d l)).prod * (Equiv.addRight z)⁻¹ := by
    intro L; induction L with
    | nil =>
      rw [List.map_nil, List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
    | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, step_transEdge, ih]
      group
  simpa only [List.map_map, Function.comp_def] using hlist ((List.finRange n).map e)

/-- Translation invariance of `TorusModel.avg`. -/
theorem avg_translate (d l : ℕ) (t : ℝ) (z : X d l) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l t (fun σ => f ((Equiv.addRight z) * σ * (Equiv.addRight z)⁻¹)) = avg d l t f := by
  symm
  unfold avg; congr 1; congr 1; ext n; congr 1
  let eqv : (Fin n → E d l) ≃ (Fin n → E d l) := Equiv.arrowCongr (Equiv.refl _) (transEdgeEquiv z)
  rw [← Equiv.sum_comp eqv]
  apply Finset.sum_congr rfl; intro e _
  have heqv : eqv e = fun i => transEdge z (e i) := rfl
  dsimp only
  rw [heqv, net_transEdge]

private lemma tsum_prod_eq_antidiag {F : ℕ → ℕ → ℝ}
    (hsum : Summable (fun p : ℕ × ℕ => F p.1 p.2)) :
    ∑' p : ℕ × ℕ, F p.1 p.2 = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), F k (n - k) := by
  let heqv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, k⟩ => (k.val, n - k.val)
      invFun := fun ⟨a, b⟩ => ⟨a + b, ⟨a, by omega⟩⟩
      left_inv := fun ⟨n, k⟩ => by
        ext
        · dsimp only; omega
        · refine (Fin.heq_ext_iff ?_).mpr rfl; dsimp only; omega
      right_inv := fun ⟨a, b⟩ => by ext <;> dsimp only <;> omega }
  rw [← Equiv.tsum_eq heqv]
  have hsumSig : Summable (fun x : Σ n : ℕ, Fin (n + 1) => F (heqv x).1 (heqv x).2) :=
    (Equiv.summable_iff heqv).mpr hsum
  rw [hsumSig.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  apply tsum_congr; intro n
  rw [tsum_fintype]
  have hfn : (fun k : Fin (n + 1) => F (heqv ⟨n, k⟩).1 (heqv ⟨n, k⟩).2) =
      (fun k : Fin (n + 1) => F k.val (n - k.val)) := rfl
  rw [hfn, Fin.sum_univ_eq_sum_range (fun k => F k (n - k))]

lemma net_append_equiv {d l a b : ℕ} (e₁ : Fin a → E d l) (e₂ : Fin b → E d l) :
    net d l (a + b) (Fin.append e₁ e₂) = net d l a e₁ * net d l b e₂ := by
  unfold net
  have hfin : List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      by_cases hi : i < a
      · rw [List.getElem_append_left (by simp [hi])]
        simp [Fin.ext_iff]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [Fin.ext_iff]; omega
  rw [hfin, List.map_append, List.prod_append, List.map_map, List.map_map]
  congr 1
  · congr 1; apply List.map_congr_left; intro i _; simp [Fin.append_left]
  · congr 1; apply List.map_congr_left; intro i _; simp [Fin.append_right]

/-- Exact time-splitting identity for continuous-time `avg`: `u + s` splits into two
independent periods of lengths `u` and `s`. -/
theorem avg_split_right (d l : ℕ) {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (f : Equiv.Perm (X d l) → ℝ) :
    avg d l (u + s) f = avg d l u (fun σ₁ => avg d l s (fun σ₂ => f (σ₁ * σ₂))) := by
  let F : ℕ → ℕ → ℝ := fun a b =>
    (u ^ a / (a.factorial : ℝ)) * (s ^ b / (b.factorial : ℝ)) *
      ∑ e₁ : Fin a → E d l, ∑ e₂ : Fin b → E d l, f (net d l a e₁ * net d l b e₂)
  have hsumF : Summable (fun p : ℕ × ℕ => F p.1 p.2) := by
    set M := ∑ σ : Equiv.Perm (X d l), |f σ|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hA : Summable (fun a : ℕ => M * ((u * (d * V d l : ℝ)) ^ a / (a.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (u * (d * V d l : ℝ))).mul_left M
    have hB : Summable (fun b : ℕ => (s * (d * V d l : ℝ)) ^ b / (b.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (s * (d * V d l : ℝ))
    have hdom := hA.mul_of_nonneg hB (fun a => by positivity) (fun b => by positivity)
    refine Summable.of_norm_bounded hdom fun ⟨a, b⟩ => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow,
        abs_of_nonneg hu, abs_of_nonneg hs, Nat.abs_cast, Nat.abs_cast]
    have hsum : |∑ e₁ : Fin a → E d l, ∑ e₂ : Fin b → E d l, f (net d l a e₁ * net d l b e₂)| ≤
        M * (d * V d l : ℝ) ^ a * (d * V d l : ℝ) ^ b := by
      calc _ ≤ ∑ _e₁ : Fin a → E d l, ∑ _e₂ : Fin b → E d l, M :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₁ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₂ _ =>
                Finset.single_le_sum (f := fun σ => |f σ|) (fun _ _ => abs_nonneg _) (mem_univ _)))
        _ = _ := by
            simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_E, nsmul_eq_mul]
            push_cast; ring
    calc _ ≤ u ^ a / (a.factorial : ℝ) * (s ^ b / (b.factorial : ℝ)) * (M * (d * V d l : ℝ) ^ a * (d * V d l : ℝ) ^ b) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hRHS : avg d l u (fun σ₁ => avg d l s (fun σ₂ => f (σ₁ * σ₂))) =
      Real.exp (-(d : ℝ) * V d l * (u + s)) * ∑' p : ℕ × ℕ, F p.1 p.2 := by
    rw [hsumF.tsum_prod]
    have hexp : Real.exp (-(d : ℝ) * V d l * (u + s)) =
        Real.exp (-(d : ℝ) * V d l * u) * Real.exp (-(d : ℝ) * V d l * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_assoc, ← tsum_mul_left]
    unfold avg
    congr 1; apply tsum_congr; intro a
    rw [← tsum_mul_left]
    have hinner : ∀ e₁ : Fin a → E d l,
        Real.exp (-(d : ℝ) * V d l * s) * ∑' b : ℕ,
          s ^ b / (b.factorial : ℝ) * ∑ e₂ : Fin b → E d l, f (net d l a e₁ * net d l b e₂) =
        ∑' b : ℕ, Real.exp (-(d : ℝ) * V d l * s) *
          (s ^ b / (b.factorial : ℝ) * ∑ e₂ : Fin b → E d l, f (net d l a e₁ * net d l b e₂)) := fun e₁ =>
      (tsum_mul_left).symm
    simp_rw [hinner]
    rw [← Summable.tsum_finsetSum (fun e₁ _ => (summable_avg_term d l s (fun σ₂ => f (net d l a e₁ * σ₂))).mul_left _)]
    rw [← tsum_mul_left]
    apply tsum_congr; intro b
    dsimp only [F]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hRHS, tsum_prod_eq_antidiag hsumF]
  unfold avg; congr 1
  apply tsum_congr; intro n
  have hpair_eq : ∀ k ∈ Finset.range (n + 1),
      ∑ e₁ : Fin k → E d l, ∑ e₂ : Fin (n - k) → E d l, f (net d l k e₁ * net d l (n - k) e₂) =
      ∑ e : Fin n → E d l, f (net d l n e) := by
    intro k hk
    have hkn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
    generalize hm : n - k = m at hkn ⊢
    subst hkn
    let eqv : (Fin k → E d l) × (Fin m → E d l) ≃ (Fin (k + m) → E d l) :=
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin m) (E d l)).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eqv]
    apply Finset.sum_congr rfl; rintro ⟨e₁, e₂⟩ _
    congr 1
    have hnet : net d l (k + m) (eqv (e₁, e₂)) = net d l (k + m) (Fin.append e₁ e₂) := by
      congr 1; funext i
      change Sum.elim e₁ e₂ (finSumFinEquiv.symm i) = Fin.append e₁ e₂ i
      rcases Fin.addCases (m := k) (n := m) (motive := fun j =>
        Sum.elim e₁ e₂ (finSumFinEquiv.symm j) = Fin.append e₁ e₂ j)
        (fun a => by simp [Fin.append_left]) (fun b => by simp [Fin.append_right]) i with h
      exact h
    rw [hnet, net_append_equiv]
  have hbinom : (u + s) ^ n / (n.factorial : ℝ) =
      ∑ k ∈ Finset.range (n + 1), (u ^ k / (k.factorial : ℝ)) * (s ^ (n - k) / ((n - k).factorial : ℝ)) := by
    rw [add_pow, Finset.sum_div]
    apply Finset.sum_congr rfl; intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch := Nat.choose_mul_factorial_mul_factorial hkle
    have hchR : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hch
    have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hf2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hf1, hf2, hfn]
    rw [← hchR]; ring
  rw [hbinom, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k hk
  dsimp only [F]
  rw [hpair_eq k hk]

/-- Symmetric time-splitting identity with `σ₂ * σ₁`. -/
theorem avg_split_left (d l : ℕ) {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (f : Equiv.Perm (X d l) → ℝ) :
    avg d l (u + s) f = avg d l u (fun σ₁ => avg d l s (fun σ₂ => f (σ₂ * σ₁))) := by
  rw [add_comm u s, avg_split_right d l hs hu, avg_comm]

end AvgBasics

/-! ## Section 2: `seqAvg`, `subseqIn`, Word Insertion, and Disjoint-Subset Independence -/

section SeqAvgAndWordInsertion

/-- Continuous-time Poisson expectation of a function of the raw edge sequence `(n, e)`. -/
noncomputable def seqAvg (d l : ℕ) (t : ℝ) (φ : ∀ n : ℕ, (Fin n → E d l) → ℝ) : ℝ :=
  Real.exp (-(d : ℝ) * V d l * t) * ∑' n : ℕ,
    t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e

lemma avg_eq_seqAvg (d l : ℕ) (t : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l t f = seqAvg d l t (fun n e => f (net d l n e)) := rfl

lemma summable_seqAvg_of_bounded (d l : ℕ) (t : ℝ) (φ : ∀ n : ℕ, (Fin n → E d l) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ n e, |φ n e| ≤ B) :
    Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e) := by
  have hdom : Summable (fun n : ℕ => B * ((|t| * (d * V d l : ℝ)) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (|t| * (d * V d l : ℝ))).mul_left B
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have hsum : |∑ e : Fin n → E d l, φ n e| ≤ B * (d * V d l : ℝ) ^ n := by
    calc |∑ e : Fin n → E d l, φ n e|
        ≤ ∑ e : Fin n → E d l, |φ n e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin n → E d l, B := Finset.sum_le_sum fun e _ => hφ n e
      _ = B * (d * V d l : ℝ) ^ n := by
          simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_E, nsmul_eq_mul]
          push_cast; ring
  calc |t| ^ n / (n.factorial : ℝ) * |∑ e : Fin n → E d l, φ n e|
      ≤ |t| ^ n / (n.factorial : ℝ) * (B * (d * V d l : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B * ((|t| * (d * V d l : ℝ)) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring

lemma seqAvg_le_seqAvg (d l : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {φ ψ : ∀ n : ℕ, (Fin n → E d l) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ n e, |φ n e| ≤ B) (hψ : ∀ n e, |ψ n e| ≤ B)
    (hle : ∀ n e, φ n e ≤ ψ n e) :
    seqAvg d l t φ ≤ seqAvg d l t ψ := by
  unfold seqAvg
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hle n e)
    (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)))
    (summable_seqAvg_of_bounded d l t φ hB hφ)
    (summable_seqAvg_of_bounded d l t ψ hB hψ)

lemma seqAvg_add (d l : ℕ) (t : ℝ) {φ ψ : ∀ n : ℕ, (Fin n → E d l) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ n e, |φ n e| ≤ B) (hψ : ∀ n e, |ψ n e| ≤ B) :
    seqAvg d l t (fun n e => φ n e + ψ n e) = seqAvg d l t φ + seqAvg d l t ψ := by
  unfold seqAvg
  have hrew : ∀ n : ℕ, t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, (φ n e + ψ n e) =
      t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e +
      t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, ψ n e := fun n => by
    rw [Finset.sum_add_distrib, mul_add]
  simp_rw [hrew]
  rw [(summable_seqAvg_of_bounded d l t φ hB hφ).tsum_add (summable_seqAvg_of_bounded d l t ψ hB hψ), mul_add]

lemma seqAvg_sub (d l : ℕ) (t : ℝ) {φ ψ : ∀ n : ℕ, (Fin n → E d l) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ n e, |φ n e| ≤ B) (hψ : ∀ n e, |ψ n e| ≤ B) :
    seqAvg d l t (fun n e => φ n e - ψ n e) = seqAvg d l t φ - seqAvg d l t ψ := by
  unfold seqAvg
  have hrew : ∀ n : ℕ, t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, (φ n e - ψ n e) =
      t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e -
      t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, ψ n e := fun n => by
    rw [Finset.sum_sub_distrib, mul_sub]
  simp_rw [hrew]
  rw [(summable_seqAvg_of_bounded d l t φ hB hφ).tsum_sub (summable_seqAvg_of_bounded d l t ψ hB hψ), mul_sub]

lemma seqAvg_mul_const (d l : ℕ) (t c : ℝ) (φ : ∀ n : ℕ, (Fin n → E d l) → ℝ) :
    seqAvg d l t (fun n e => c * φ n e) = c * seqAvg d l t φ := by
  unfold seqAvg
  have hrew : ∀ n : ℕ, t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, c * φ n e =
      c * (t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, φ n e) := fun n => by
    rw [← Finset.mul_sum]; ring
  simp_rw [hrew, tsum_mul_left]; ring

lemma seqAvg_const (d l : ℕ) (t c : ℝ) :
    seqAvg d l t (fun _ _ => c) = c := avg_const d l t c

/-- Ordered subsequence of edges of `e : Fin n → E d l` belonging to `S`. -/
def subseqIn {d l : ℕ} (S : Finset (E d l)) (n : ℕ) (e : Fin n → E d l) : List (E d l) :=
  ((List.finRange n).map e).filter (fun a => decide (a ∈ S))

lemma subseqIn_eq_nil_iff {d l : ℕ} (S : Finset (E d l)) (n : ℕ) (e : Fin n → E d l) :
    subseqIn S n e = [] ↔ ∀ i : Fin n, e i ∉ S := by
  unfold subseqIn
  rw [List.filter_eq_nil_iff]
  simp only [List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq, forall_exists_index,
    forall_apply_eq_imp_iff]

lemma list_prod_split_comm {d l : ℕ} (S : Finset (E d l)) (L : List (E d l))
    (hcomm : ∀ a ∈ L, a ∉ S → ∀ b ∈ L, b ∈ S → step d l a * step d l b = step d l b * step d l a) :
    (L.map (step d l)).prod =
      ((L.filter (fun a => decide (a ∉ S))).map (step d l)).prod *
      ((L.filter (fun a => decide (a ∈ S))).map (step d l)).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun a ha haS b hb hbS => hcomm a (List.mem_cons_of_mem x ha) haS b (List.mem_cons_of_mem x hb) hbS)
    by_cases hx : x ∈ S
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, decide_eq_true hx,
        decide_eq_false (not_not.mpr hx), Bool.false_eq_true, ↓reduceIte, ih']
      -- Commute `step d l x` past `((xs.filter (· ∉ S)).map step).prod`!
      have hcomm_prod : ∀ M : List (E d l), (∀ a ∈ M, a ∈ xs ∧ a ∉ S) →
          step d l x * (M.map (step d l)).prod = (M.map (step d l)).prod * step d l x := by
        intro M hM; induction M with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.map_cons, List.prod_cons]
          have hy := hM y List.mem_cons_self
          have hc := hcomm y (List.mem_cons_of_mem x hy.1) hy.2 x List.mem_cons_self hx
          rw [← mul_assoc, ← hc, mul_assoc, ihy (fun a ha => hM a (List.mem_cons_of_mem y ha)), mul_assoc]
      rw [← mul_assoc, hcomm_prod _ (fun a ha => by
        rw [List.mem_filter] at ha; exact ⟨ha.1, of_decide_eq_true ha.2⟩), mul_assoc]
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, decide_eq_true hx,
        decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, ih', mul_assoc]

/-- Exact finite-combinatorial decomposition of `Fin n → E d l` by the subset `I` of indices
landing in `S`, recording BOTH the `S`-subsequence and the `Sᶜ`-subsequence! -/
private lemma sum_fin_split_subset {d l : ℕ} (S : Finset (E d l)) (n : ℕ)
    (F : List (E d l) → List (E d l) → ℝ) :
    ∑ e : Fin n → E d l, F (subseqIn S n e) (subseqIn Sᶜ n e) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
        (∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then
          ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∉ S then
            F ((List.finRange k).map e₁) ((List.finRange (n - k)).map e₂)
          else 0
         else 0) := by
  -- Partition `e : Fin n → E d l` by `I(e) = univ.filter (fun i => e i ∈ S)`!
  have hpart : ∑ e : Fin n → E d l, F (subseqIn S n e) (subseqIn Sᶜ n e) =
      ∑ I : Finset (Fin n), ∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
        F (subseqIn S n e) (subseqIn Sᶜ n e) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [hpart]
  -- Group `I : Finset (Fin n)` by `k = I.card ∈ range (n + 1)`!
  have hcard_grp : ∑ I : Finset (Fin n),
        (∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
          F (subseqIn S n e) (subseqIn Sᶜ n e)) =
      ∑ k ∈ Finset.range (n + 1), ∑ I ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
          F (subseqIn S n e) (subseqIn Sᶜ n e) := by
    have hmaps : ∀ I ∈ (univ : Finset (Fin n)).powerset, I.card ∈ Finset.range (n + 1) := fun I _ =>
      mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ I))
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n)).powerset)
      (g := Finset.card) hmaps
      (fun I => ∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
        F (subseqIn S n e) (subseqIn Sᶜ n e))
    have hpow : (univ : Finset (Fin n)).powerset = univ := by ext I; simp
    rw [hpow] at hfib
    rw [← hfib]
    apply Finset.sum_congr rfl; intro k _
    congr 1; ext I; simp [Finset.mem_powersetCard]
  rw [hcard_grp]
  apply Finset.sum_congr rfl; intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  -- Show the inner sum is independent of `I ∈ powersetCard k`!
  have hper_I : ∀ I ∈ (univ : Finset (Fin n)).powersetCard k,
      (∑ e ∈ univ.filter (fun e : Fin n → E d l => univ.filter (fun i => e i ∈ S) = I),
        F (subseqIn S n e) (subseqIn Sᶜ n e)) =
      ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then
        ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∉ S then
          F ((List.finRange k).map e₁) ((List.finRange (n - k)).map e₂)
        else 0
      else 0 := by
    intro I hI
    have hIcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hIccard : Iᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hIcard]
    let embI : Fin k ↪o Fin n := I.orderEmbOfFin hIcard
    let embIc : Fin (n - k) ↪o Fin n := Iᶜ.orderEmbOfFin hIccard
    let eqvIdx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      Equiv.ofBijective (Sum.elim embI embIc) (by
        constructor
        · rintro (a | a) (b | b) h
          · simp only [Sum.elim_inl] at h; exact congrArg Sum.inl (embI.injective h)
          · simp only [Sum.elim_inl, Sum.elim_inr] at h
            exfalso
            have h1 : embI a ∈ I := I.orderEmbOfFin_mem hIcard a
            have h2 : embIc b ∈ Iᶜ := Iᶜ.orderEmbOfFin_mem hIccard b
            rw [← h, Finset.mem_compl] at h2; exact h2 h1
          · simp only [Sum.elim_inl, Sum.elim_inr] at h
            exfalso
            have h1 : embIc a ∈ Iᶜ := Iᶜ.orderEmbOfFin_mem hIccard a
            have h2 : embI b ∈ I := I.orderEmbOfFin_mem hIcard b
            rw [h, Finset.mem_compl] at h1; exact h1 h2
          · simp only [Sum.elim_inr] at h; exact congrArg Sum.inr (embIc.injective h)
        · intro x
          by_cases hx : x ∈ I
          · have hx' : x ∈ (I : Set (Fin n)) := hx
            rw [← I.range_orderEmbOfFin hIcard] at hx'
            rcases Set.mem_range.mp hx' with ⟨a, rfl⟩
            exact ⟨Sum.inl a, rfl⟩
          · have hxc0 : x ∈ (Iᶜ : Finset (Fin n)) := Finset.mem_compl.mpr hx
            have hxc : x ∈ ((Iᶜ : Finset (Fin n)) : Set (Fin n)) := hxc0
            rw [← Iᶜ.range_orderEmbOfFin hIccard] at hxc
            rcases Set.mem_range.mp hxc with ⟨b, rfl⟩
            exact ⟨Sum.inr b, rfl⟩)
    let eqvFun : (Fin k → E d l) × (Fin (n - k) → E d l) ≃ (Fin n → E d l) :=
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n - k)) (E d l)).symm.trans
        (Equiv.arrowCongr eqvIdx (Equiv.refl _))
    rw [Finset.sum_filter, ← Equiv.sum_comp eqvFun, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro e₁ _
    -- Characterize `eqvFun (e₁, e₂)` on `embI` and `embIc`!
    have happ1 : ∀ (e₂ : Fin (n - k) → E d l) (a : Fin k), eqvFun (e₁, e₂) (embI a) = e₁ a := by
      intro e₂ a
      have hsym : eqvIdx.symm (embI a) = Sum.inl a := eqvIdx.symm_apply_eq.mpr rfl
      change (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n - k)) (E d l)).symm (e₁, e₂) (eqvIdx.symm (embI a)) = e₁ a
      rw [hsym]; rfl
    have happ2 : ∀ (e₂ : Fin (n - k) → E d l) (b : Fin (n - k)), eqvFun (e₁, e₂) (embIc b) = e₂ b := by
      intro e₂ b
      have hsym : eqvIdx.symm (embIc b) = Sum.inr b := eqvIdx.symm_apply_eq.mpr rfl
      change (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (n - k)) (E d l)).symm (e₁, e₂) (eqvIdx.symm (embIc b)) = e₂ b
      rw [hsym]; rfl
    have hfilt_iff : ∀ e₂ : Fin (n - k) → E d l,
        (univ.filter (fun i : Fin n => eqvFun (e₁, e₂) i ∈ S) = I) ↔
        ((∀ a, e₁ a ∈ S) ∧ (∀ b, e₂ b ∉ S)) := by
      intro e₂; constructor
      · intro h
        refine ⟨fun a => ?_, fun b => ?_⟩
        · have hmem : embI a ∈ I := I.orderEmbOfFin_mem hIcard a
          rw [← h, mem_filter] at hmem
          have hmem2 := hmem.2
          rwa [happ1] at hmem2
        · have hmem : embIc b ∉ I := Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem hIccard b)
          rw [← h, mem_filter] at hmem
          intro hS; exact hmem ⟨mem_univ _, by rwa [happ2]⟩
      · rintro ⟨h1, h2⟩
        ext i; simp only [mem_filter, mem_univ, true_and]
        rcases eqvIdx.surjective i with ⟨a | b, rfl⟩
        · change eqvFun (e₁, e₂) (embI a) ∈ S ↔ embI a ∈ I
          rw [happ1]; exact iff_of_true (h1 a) (I.orderEmbOfFin_mem hIcard a)
        · change eqvFun (e₁, e₂) (embIc b) ∈ S ↔ embIc b ∈ I
          rw [happ2]; exact iff_of_false (h2 b) (Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem hIccard b))
    -- Order-preserving filter lemma: `(List.finRange n).filter (· ∈ J) = (List.finRange J.card).map (J.orderEmbOfFin hJ)`!
    have hlist_eq : ∀ {l₁ l₂ : List (Fin n)}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ hp _ _; exact (List.perm_nil.mp hp.symm).symm
      | cons a as ih =>
        intro l₂ hp h1 h2
        cases l₂ with
        | nil => exact absurd hp.symm (List.not_perm_nil_cons a as)
        | cons b bs =>
          have hab : a = b := by
            have ha_mem : a ∈ b :: bs := hp.subset List.mem_cons_self
            have hb_mem : b ∈ a :: as := hp.symm.subset List.mem_cons_self
            rcases List.mem_cons.mp ha_mem with rfl | ha_bs
            · rfl
            · rcases List.mem_cons.mp hb_mem with rfl | hb_as
              · rfl
              · exact absurd ((List.pairwise_cons.mp h1).1 b hb_as) (lt_asymm ((List.pairwise_cons.mp h2).1 a ha_bs))
          subst hab
          congr 1
          exact ih ((List.perm_cons a).mp hp) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
    have hord_filter : ∀ (J : Finset (Fin n)) (m : ℕ) (hJ : J.card = m),
        (List.finRange n).filter (fun i => decide (i ∈ J)) = (List.finRange m).map (J.orderEmbOfFin hJ) := by
      intro J m hJ
      have hsort1 : ((List.finRange n).filter (fun i => decide (i ∈ J))).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange n).filter _
      have hsort2 : ((List.finRange m).map (J.orderEmbOfFin hJ)).Pairwise (· < ·) :=
        List.pairwise_map.mpr ((List.pairwise_lt_finRange m).imp (fun h => (J.orderEmbOfFin hJ).strictMono h))
      refine hlist_eq ?_ hsort1 hsort2
      have hnd1 : ((List.finRange n).filter (fun i => decide (i ∈ J))).Nodup :=
        (List.nodup_finRange n).filter _
      have hnd2 : ((List.finRange m).map (J.orderEmbOfFin hJ)).Nodup :=
        (List.nodup_finRange m).map (J.orderEmbOfFin hJ).injective
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro i
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      constructor
      · intro hi
        have hi' : i ∈ (J : Set (Fin n)) := hi
        rw [← J.range_orderEmbOfFin hJ] at hi'
        rcases Set.mem_range.mp hi' with ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact J.orderEmbOfFin_mem hJ a
    by_cases h1 : ∀ a, e₁ a ∈ S
    · rw [if_pos h1]
      apply Finset.sum_congr rfl; intro e₂ _
      by_cases h2 : ∀ b, e₂ b ∉ S
      · have heqI : univ.filter (fun i : Fin n => eqvFun (e₁, e₂) i ∈ S) = I :=
          (hfilt_iff e₂).mpr ⟨h1, h2⟩
        rw [if_pos heqI, if_pos h2]
        have hsub1 : subseqIn S n (eqvFun (e₁, e₂)) = (List.finRange k).map e₁ := by
          unfold subseqIn
          rw [List.filter_map]
          have hpred : (fun i : Fin n => decide (eqvFun (e₁, e₂) i ∈ S)) = (fun i : Fin n => decide (i ∈ I)) := by
            funext i; apply decide_eq_decide.mpr
            have := Finset.ext_iff.mp heqI i; simpa using this
          rw [Function.comp_def, hpred, hord_filter I k hIcard, List.map_map]
          apply List.map_congr_left; intro a _; exact happ1 e₂ a
        have hsub2 : subseqIn Sᶜ n (eqvFun (e₁, e₂)) = (List.finRange (n - k)).map e₂ := by
          unfold subseqIn
          rw [List.filter_map]
          have hpred : (fun i : Fin n => decide (eqvFun (e₁, e₂) i ∈ Sᶜ)) = (fun i : Fin n => decide (i ∈ Iᶜ)) := by
            funext i; apply decide_eq_decide.mpr
            have := Finset.ext_iff.mp heqI i; simp only [Finset.mem_compl, mem_filter, mem_univ, true_and] at this ⊢
            exact not_congr this
          rw [Function.comp_def, hpred, hord_filter Iᶜ (n - k) hIccard, List.map_map]
          apply List.map_congr_left; intro b _; exact happ2 e₂ b
        rw [hsub1, hsub2]
      · rw [if_neg (fun h => h2 ((hfilt_iff e₂).mp h).2), if_neg h2]
    · rw [if_neg h1]
      exact Finset.sum_eq_zero fun e₂ _ => if_neg (fun h => h1 ((hfilt_iff e₂).mp h).1)
  rw [Finset.sum_congr rfl hper_I, Finset.sum_const, Finset.card_powersetCard, card_univ,
      Fintype.card_fin, nsmul_eq_mul]

/-- Exact Radon-Nikodym word-insertion identity for `seqAvg`:
replacing the avoid event `subseqIn S = []` with the exact ordered word `subseqIn S = w`
multiplies the permutation on the right by `(w.map step).prod` and scales probability by `u^k / k!`. -/
theorem seqAvg_word_insert {d l : ℕ} (S : Finset (E d l)) (w : List (E d l))
    (hw_sub : ∀ a ∈ w, a ∈ S)
    (hcomm : ∀ a ∉ S, ∀ b ∈ w, step d l a * step d l b = step d l b * step d l a)
    {u : ℝ} (hu : 0 ≤ u) (g : Equiv.Perm (X d l) → ℝ) :
    seqAvg d l u (fun n e => if subseqIn S n e = w then g (net d l n e) else 0) =
      (u ^ w.length / (w.length.factorial : ℝ)) *
      seqAvg d l u (fun n e => if subseqIn S n e = [] then
        g (net d l n e * (w.map (step d l)).prod) else 0) := by
  set k := w.length
  set σ_w := (w.map (step d l)).prod
  have hsum_step : ∀ n : ℕ,
      (∑ e : Fin n → E d l, if subseqIn S n e = w then g (net d l n e) else 0) =
      if k ≤ n then
        (Nat.choose n k : ℝ) *
          ∑ e₂ : Fin (n - k) → E d l, if subseqIn S (n - k) e₂ = [] then
            g (net d l (n - k) e₂ * σ_w) else 0
      else 0 := by
    intro n
    have hnet_split : ∀ e : Fin n → E d l, subseqIn S n e = w →
        net d l n e = ((subseqIn Sᶜ n e).map (step d l)).prod * σ_w := by
      intro e he
      unfold net
      have hsc : ((List.finRange n).map e).filter (fun a => decide (a ∉ S)) = subseqIn Sᶜ n e := by
        unfold subseqIn; congr 1; ext a; simp
      have hprod := list_prod_split_comm S ((List.finRange n).map e) (fun a _ haS b hb hbS => by
        have hbw : b ∈ w := by
          rw [← he]; unfold subseqIn; exact List.mem_filter.mpr ⟨hb, decide_eq_true hbS⟩
        exact hcomm a haS b hbw)
      rw [hsc] at hprod
      rw [show ((List.finRange n).map (fun i => step d l (e i))) = ((List.finRange n).map e).map (step d l) by
        rw [List.map_map]; rfl]
      rw [hprod, show ((List.finRange n).map e).filter (fun a => decide (a ∈ S)) = subseqIn S n e from rfl, he]
    have hrew : (∑ e : Fin n → E d l, if subseqIn S n e = w then g (net d l n e) else 0) =
        ∑ e : Fin n → E d l, if subseqIn S n e = w then
          g (((subseqIn Sᶜ n e).map (step d l)).prod * σ_w) else 0 := by
      apply Finset.sum_congr rfl; intro e _
      by_cases he : subseqIn S n e = w
      · rw [if_pos he, if_pos he, hnet_split e he]
      · rw [if_neg he, if_neg he]
    rw [hrew, sum_fin_split_subset S n (fun L1 L2 => if L1 = w then g ((L2.map (step d l)).prod * σ_w) else 0)]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      rw [Finset.sum_eq_single k]
      · congr 1
        have huniq : ∑ e₁ : Fin k → E d l, (if ∀ i, e₁ i ∈ S then
              ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∉ S then
                if (List.finRange k).map e₁ = w then g ((((List.finRange (n - k)).map e₂).map (step d l)).prod * σ_w) else 0
              else 0
            else 0) =
            ∑ e₂ : Fin (n - k) → E d l, if subseqIn S (n - k) e₂ = [] then g (net d l (n - k) e₂ * σ_w) else 0 := by
          let e_w : Fin k → E d l := fun i => w[i.val]'i.isLt
          have hew_map : (List.finRange k).map e_w = w := by
            apply List.ext_getElem
            · simp [k]
            · intro i h1 h2; simp [e_w]
          have hew_in : ∀ i, e_w i ∈ S := fun i => hw_sub _ (List.getElem_mem i.isLt)
          rw [Finset.sum_eq_single e_w]
          · rw [if_pos hew_in]
            apply Finset.sum_congr rfl; intro e₂ _
            have hiff2 := subseqIn_eq_nil_iff S (n - k) e₂
            by_cases h2 : ∀ j, e₂ j ∉ S
            · rw [if_pos h2, if_pos (hiff2.mpr h2), if_pos hew_map]
              unfold net; rw [List.map_map]; rfl
            · rw [if_neg h2, if_neg (fun h => h2 (hiff2.mp h))]
          · intro e₁ _ hne
            by_cases h1 : ∀ i, e₁ i ∈ S
            · rw [if_pos h1]
              apply Finset.sum_eq_zero; intro e₂ _
              by_cases h2 : ∀ j, e₂ j ∉ S
              · rw [if_pos h2]
                have hneq : (List.finRange k).map e₁ ≠ w := by
                  intro heq; apply hne; funext i
                  have hget := congrArg (fun L => L[i.val]?) heq
                  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem i.isLt] at hget
                  have hval := Option.some.inj hget
                  simpa [e_w] using hval
                rw [if_neg hneq]
              · rw [if_neg h2]
            · rw [if_neg h1]
          · intro h; exact absurd (mem_univ _) h
        exact huniq
      · intro j _ hjk
        have hz : (∑ e₁ : Fin j → E d l, if ∀ i, e₁ i ∈ S then
              ∑ e₂ : Fin (n - j) → E d l, if ∀ r, e₂ r ∉ S then
                if (List.finRange j).map e₁ = w then g ((((List.finRange (n - j)).map e₂).map (step d l)).prod * σ_w) else 0
              else 0
            else 0) = 0 := by
          apply Finset.sum_eq_zero; intro e₁ _
          by_cases h1 : ∀ i, e₁ i ∈ S
          · rw [if_pos h1]
            apply Finset.sum_eq_zero; intro e₂ _
            by_cases h2 : ∀ r, e₂ r ∉ S
            · rw [if_pos h2]
              have hneq : (List.finRange j).map e₁ ≠ w := fun heq => by
                have hlen := congrArg List.length heq; simp [k] at hlen; exact hjk hlen
              rw [if_neg hneq]
            · rw [if_neg h2]
          · rw [if_neg h1]
        rw [hz, mul_zero]
      · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hkn)) h
    · rw [if_neg hkn]
      apply Finset.sum_eq_zero; intro j hj
      have hjne : j ≠ k := by have := mem_range.mp hj; omega
      have hz : (∑ e₁ : Fin j → E d l, if ∀ i, e₁ i ∈ S then
            ∑ e₂ : Fin (n - j) → E d l, if ∀ r, e₂ r ∉ S then
              if (List.finRange j).map e₁ = w then g ((((List.finRange (n - j)).map e₂).map (step d l)).prod * σ_w) else 0
            else 0
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro e₁ _
        by_cases h1 : ∀ i, e₁ i ∈ S
        · rw [if_pos h1]
          apply Finset.sum_eq_zero; intro e₂ _
          by_cases h2 : ∀ r, e₂ r ∉ S
          · rw [if_pos h2]
            have hneq : (List.finRange j).map e₁ ≠ w := fun heq => by
              have hlen := congrArg List.length heq; simp [k] at hlen; exact hjne hlen
            rw [if_neg hneq]
          · rw [if_neg h2]
        · rw [if_neg h1]
      rw [hz, mul_zero]
  unfold seqAvg
  simp_rw [hsum_step]
  set M := ∑ σ : Equiv.Perm (X d l), |g σ|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum_L : Summable (fun n : ℕ => u ^ n / (n.factorial : ℝ) *
      if k ≤ n then (Nat.choose n k : ℝ) *
        ∑ e₂ : Fin (n - k) → E d l, if subseqIn S (n - k) e₂ = [] then g (net d l (n - k) e₂ * σ_w) else 0
      else 0) := by
    have hs := summable_seqAvg_of_bounded d l u
      (fun n e => if subseqIn S n e = w then g (net d l n e) else 0) hM_nn (fun n e => by
        split_ifs
        · exact Finset.single_le_sum (f := fun σ => |g σ|) (fun _ _ => abs_nonneg _) (mem_univ _)
        · simpa using hM_nn)
    simpa only [hsum_step] using hs
  rw [← hsum_L.sum_add_tsum_nat_add k]
  have hinit : ∑ n ∈ Finset.range k, (u ^ n / (n.factorial : ℝ) *
      if k ≤ n then (Nat.choose n k : ℝ) *
        ∑ e₂ : Fin (n - k) → E d l, if subseqIn S (n - k) e₂ = [] then g (net d l (n - k) e₂ * σ_w) else 0
      else 0) = 0 :=
    Finset.sum_eq_zero fun n hn => by rw [if_neg (by have := mem_range.mp hn; omega), mul_zero]
  rw [hinit, zero_add]
  have hpull : (u ^ k / (k.factorial : ℝ)) * (Real.exp (-(d : ℝ) * V d l * u) *
      ∑' m : ℕ, u ^ m / (m.factorial : ℝ) *
        ∑ e : Fin m → E d l, if subseqIn S m e = [] then g (net d l m e * σ_w) else 0) =
      Real.exp (-(d : ℝ) * V d l * u) * ∑' m : ℕ, (u ^ k / (k.factorial : ℝ)) *
        (u ^ m / (m.factorial : ℝ) *
          ∑ e : Fin m → E d l, if subseqIn S m e = [] then g (net d l m e * σ_w) else 0) := by
    rw [← mul_assoc, mul_comm (u ^ k / (k.factorial : ℝ)) (Real.exp _), mul_assoc, tsum_mul_left]
  rw [hpull]
  congr 1; apply tsum_congr; intro m
  rw [if_pos (Nat.le_add_left k m)]
  have hsub_sum : (∑ e₂ : Fin (m + k - k) → E d l,
      if subseqIn S (m + k - k) e₂ = [] then g (net d l (m + k - k) e₂ * σ_w) else 0) =
      ∑ e₂ : Fin m → E d l, if subseqIn S m e₂ = [] then g (net d l m e₂ * σ_w) else 0 := by
    generalize hmk : m + k - k = r
    have hrm : r = m := by omega
    subst hrm; rfl
  rw [hsub_sum]
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
  rw [Nat.add_sub_cancel] at hch
  have hchR : (Nat.choose (m + k) k : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) = ((m + k).factorial : ℝ) := by
    exact_mod_cast hch
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfmk : ((m + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
  rw [pow_add]
  have hcoef : u ^ m * u ^ k / ((m + k).factorial : ℝ) * (Nat.choose (m + k) k : ℝ) =
      u ^ k / (k.factorial : ℝ) * (u ^ m / (m.factorial : ℝ)) := by
    field_simp [hfk, hfm, hfmk]
    rw [← hchR]; ring
  set Sm := ∑ e₂ : Fin m → E d l, if subseqIn S m e₂ = [] then g (net d l m e₂ * σ_w) else 0
  calc u ^ m * u ^ k / ((m + k).factorial : ℝ) * ((Nat.choose (m + k) k : ℝ) * Sm)
      = (u ^ m * u ^ k / ((m + k).factorial : ℝ) * (Nat.choose (m + k) k : ℝ)) * Sm := by ring
    _ = (u ^ k / (k.factorial : ℝ) * (u ^ m / (m.factorial : ℝ))) * Sm := by rw [hcoef]
    _ = u ^ k / (k.factorial : ℝ) * (u ^ m / (m.factorial : ℝ) * Sm) := by ring

private lemma card_fin_fun_subset {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (k : ℕ) :
    (univ.filter (fun f : Fin k → α => ∀ i, f i ∈ S)).card = S.card ^ k := by
  have heq : (univ.filter (fun f : Fin k → α => ∀ i, f i ∈ S)).card = Fintype.card (Fin k → S) := by
    refine Finset.card_bij (fun f hf => fun i => ⟨f i, (mem_filter.mp hf).2 i⟩)
      (fun _ _ => mem_univ _)
      (fun f₁ _ f₂ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
      (fun g _ => ⟨fun i => (g i).1, mem_filter.mpr ⟨mem_univ _, fun i => (g i).2⟩, rfl⟩)
  rw [heq, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private lemma sum_ite_const_real {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (∑ x : α, if p x then c else 0) = ((univ.filter p).card : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma sum_fin_subseqIn_step {d l : ℕ} (S : Finset (E d l))
    (ψ : List (E d l) → ℝ) (n : ℕ) :
    ∑ e : Fin n → E d l, ψ (subseqIn S n e) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
        (((d * V d l - S.card : ℕ) : ℝ) ^ (n - k) *
          ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0) := by
  rw [sum_fin_split_subset S n (fun L1 _ => ψ L1)]
  apply Finset.sum_congr rfl; intro k _
  congr 1
  have hcard_compl : (univ.filter (fun e₂ : Fin (n - k) → E d l => ∀ j, e₂ j ∉ S)).card =
      (d * V d l - S.card) ^ (n - k) := by
    have hfilt : univ.filter (fun e₂ : Fin (n - k) → E d l => ∀ j, e₂ j ∉ S) =
        univ.filter (fun e₂ : Fin (n - k) → E d l => ∀ j, e₂ j ∈ Sᶜ) := by
      ext e₂; simp [Finset.mem_compl]
    rw [hfilt, card_fin_fun_subset Sᶜ (n - k), Finset.card_compl, card_E]
  have hinner : ∀ e₁ : Fin k → E d l,
      (∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∉ S then ψ ((List.finRange k).map e₁) else 0) =
      ((d * V d l - S.card : ℕ) : ℝ) ^ (n - k) * ψ ((List.finRange k).map e₁) := by
    intro e₁
    rw [sum_ite_const_real]
    congr 1
    rw [← Nat.cast_pow, ← hcard_compl]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e₁ _
  by_cases h1 : ∀ i, e₁ i ∈ S
  · rw [if_pos h1, if_pos h1, hinner e₁]
  · rw [if_neg h1, if_neg h1, mul_zero]

/-- Exact probability of any event depending only on `subseqIn S`. -/
lemma seqAvg_of_subseqIn {d l : ℕ} (S : Finset (E d l)) (u : ℝ)
    (ψ : List (E d l) → ℝ) {B : ℝ} (hB : 0 ≤ B) (hψ : ∀ L, |ψ L| ≤ B) :
    seqAvg d l u (fun n e => ψ (subseqIn S n e)) =
      Real.exp (-(S.card : ℝ) * u) * ∑' k : ℕ, u ^ k / (k.factorial : ℝ) *
        ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0 := by
  have hstep := sum_fin_subseqIn_step S ψ
  let cR : ℝ := ((d * V d l - S.card : ℕ) : ℝ)
  have hS_le : S.card ≤ d * V d l := by rw [← card_E d l]; exact card_le_univ S
  have hcR_eq : cR + (S.card : ℝ) = (d : ℝ) * (V d l : ℝ) := by
    dsimp only [cR]; rw [Nat.cast_sub hS_le]; push_cast; ring
  let fA (k : ℕ) : ℝ := u ^ k / (k.factorial : ℝ) *
    ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0
  let fB (m : ℕ) : ℝ := (cR * u) ^ m / (m.factorial : ℝ)
  have hA_norm : Summable (fun k : ℕ => ‖fA k‖) := by
    have hdom : Summable (fun k : ℕ => B * ((|u| * (S.card : ℝ)) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (|u| * (S.card : ℝ))).mul_left B
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    dsimp only [fA]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hcardS := card_fin_fun_subset S k
    have hsum : |∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0| ≤
        B * (S.card : ℝ) ^ k := by
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ _e₁ ∈ univ.filter (fun e₁ : Fin k → E d l => ∀ i, e₁ i ∈ S), B :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₁ _ => hψ _)
        _ = B * (S.card : ℝ) ^ k := by rw [Finset.sum_const, hcardS, nsmul_eq_mul, Nat.cast_pow]; ring
    calc |u| ^ k / (k.factorial : ℝ) * |∑ e₁, _| ≤ |u| ^ k / (k.factorial : ℝ) * (B * (S.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hB_norm : Summable (fun m : ℕ => ‖fB m‖) := by
    simpa only [fB, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using Real.summable_pow_div_factorial |cR * u|
  have hsumG : Summable (fun p : ℕ × ℕ => fA p.1 * fB p.2) :=
    Summable.of_norm_bounded (hA_norm.mul_of_nonneg hB_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      (fun p => (norm_mul (fA p.1) (fB p.2)).le)
  have hanti : ∑' p : ℕ × ℕ, fA p.1 * fB p.2 = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), fA k * fB (n - k) :=
    tsum_prod_eq_antidiag (F := fun k m => fA k * fB m) hsumG
  have hprod_tsum : ∑' p : ℕ × ℕ, fA p.1 * fB p.2 = (∑' k : ℕ, fA k) * Real.exp (cR * u) := by
    rw [hsumG.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]
    congr 1
    dsimp only [fB]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hterm_eq : ∀ n : ℕ,
      u ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, ψ (subseqIn S n e) =
      ∑ k ∈ Finset.range (n + 1), fA k * fB (n - k) := by
    intro n; rw [hstep n, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch := Nat.choose_mul_factorial_mul_factorial hkn
    have hchR : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hch
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp only [fA, fB, cR]
    rw [mul_pow, show u ^ n = u ^ k * u ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
    have hcoef : u ^ k * u ^ (n - k) / (n.factorial : ℝ) * (Nat.choose n k : ℝ) =
        (u ^ k / (k.factorial : ℝ)) * (u ^ (n - k) / ((n - k).factorial : ℝ)) := by
      field_simp [hfk, hfnk, hfn]; rw [← hchR]; ring
    set Sk := ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0
    calc u ^ k * u ^ (n - k) / (n.factorial : ℝ) * ((Nat.choose n k : ℝ) * (cR ^ (n - k) * Sk))
        = (u ^ k * u ^ (n - k) / (n.factorial : ℝ) * (Nat.choose n k : ℝ)) * (cR ^ (n - k) * Sk) := by ring
      _ = (u ^ k / (k.factorial : ℝ)) * (u ^ (n - k) / ((n - k).factorial : ℝ)) * (cR ^ (n - k) * Sk) := by rw [hcoef]
      _ = u ^ k / (k.factorial : ℝ) * Sk * (cR ^ (n - k) * u ^ (n - k) / ((n - k).factorial : ℝ)) := by ring
  unfold seqAvg
  simp_rw [hterm_eq, ← hanti, hprod_tsum]
  have hexp : Real.exp (-(d : ℝ) * V d l * u) * Real.exp (cR * u) = Real.exp (-(S.card : ℝ) * u) := by
    rw [← Real.exp_add]; congr 1
    have hmul := congrArg (fun x => x * u) hcR_eq
    linarith
  calc Real.exp (-(d : ℝ) * V d l * u) * ((∑' k : ℕ, fA k) * Real.exp (cR * u))
      = (Real.exp (-(d : ℝ) * V d l * u) * Real.exp (cR * u)) * (∑' k : ℕ, fA k) := by ring
    _ = Real.exp (-(S.card : ℝ) * u) * (∑' k : ℕ, fA k) := by rw [hexp]

/-- Exact probability of avoiding an edge subset `S` during `[0, u]`. -/
theorem seqAvg_avoid_eq {d l : ℕ} (S : Finset (E d l)) (u : ℝ) :
    seqAvg d l u (fun n e => if subseqIn S n e = [] then (1 : ℝ) else 0) =
      Real.exp (-(S.card : ℝ) * u) := by
  have h := seqAvg_of_subseqIn S u (fun L => if L = [] then (1 : ℝ) else 0) (B := 1) (by norm_num)
    (fun L => by split_ifs <;> norm_num)
  rw [h]
  have htsum : (∑' k : ℕ, u ^ k / (k.factorial : ℝ) *
      ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then if (List.finRange k).map e₁ = [] then (1 : ℝ) else 0 else 0) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      have hz : (∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then if (List.finRange k).map e₁ = [] then (1 : ℝ) else 0 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro e₁ _
        split_ifs with h1 h2
        · exfalso; have := congrArg List.length h2; simp at this; exact hk this
        · rfl
        · rfl
      rw [hz, mul_zero]
  rw [htsum, mul_one]

/-- Failure probability of avoiding `S` during `[0, u]` is at most `|S| * u`. -/
theorem seqAvg_not_avoid_le {d l : ℕ} (S : Finset (E d l)) {u : ℝ} (hu : 0 ≤ u) :
    seqAvg d l u (fun n e => if subseqIn S n e = [] then (0 : ℝ) else 1) ≤ (S.card : ℝ) * u := by
  have hrew : (fun n e => if subseqIn S n e = [] then (0 : ℝ) else (1 : ℝ)) =
      (fun n e => (1 : ℝ) - (if subseqIn S n e = [] then (1 : ℝ) else 0)) := by
    funext n e; split_ifs <;> norm_num
  rw [hrew, seqAvg_sub d l u (B := 1) (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by split_ifs <;> norm_num),
      seqAvg_const, seqAvg_avoid_eq]
  have h1 : 1 - (S.card : ℝ) * u ≤ Real.exp (-(S.card : ℝ) * u) := by
    have := Real.add_one_le_exp (-(S.card : ℝ) * u); linarith
  linarith

/-- Independence of `seqAvg` for observables depending on disjoint edge subsets `S₁, S₂`! -/
theorem seqAvg_disjoint_indep {d l : ℕ} {S₁ S₂ : Finset (E d l)} (hdisj : Disjoint S₁ S₂)
    (u : ℝ) (ψ₁ ψ₂ : List (E d l) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ L, |ψ₁ L| ≤ B) (h2 : ∀ L, |ψ₂ L| ≤ B) :
    seqAvg d l u (fun n e => ψ₁ (subseqIn S₁ n e) * ψ₂ (subseqIn S₂ n e)) =
      seqAvg d l u (fun n e => ψ₁ (subseqIn S₁ n e)) *
      seqAvg d l u (fun n e => ψ₂ (subseqIn S₂ n e)) := by
  have hsub_union : ∀ (n : ℕ) (e : Fin n → E d l),
      subseqIn S₁ n e = (subseqIn (S₁ ∪ S₂) n e).filter (fun a => decide (a ∈ S₁)) ∧
      subseqIn S₂ n e = (subseqIn (S₁ ∪ S₂) n e).filter (fun a => decide (a ∈ S₂)) := by
    intro n e; unfold subseqIn
    rw [List.filter_filter, List.filter_filter]
    constructor
    · congr 1; funext a; by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2]
    · congr 1; funext a; by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [h1, h2]
  let ψ12 (L : List (E d l)) : ℝ :=
    ψ₁ (L.filter (fun a => decide (a ∈ S₁))) * ψ₂ (L.filter (fun a => decide (a ∈ S₂)))
  have hrew : (fun n e => ψ₁ (subseqIn S₁ n e) * ψ₂ (subseqIn S₂ n e)) =
      (fun n e => ψ12 (subseqIn (S₁ ∪ S₂) n e)) := by
    funext n e; dsimp only [ψ12]; rw [(hsub_union n e).1, (hsub_union n e).2]
  rw [hrew, seqAvg_of_subseqIn (S₁ ∪ S₂) u ψ12 (B := B * B) (mul_nonneg hB hB)
      (fun L => by rw [abs_mul]; exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) hB),
      seqAvg_of_subseqIn S₁ u ψ₁ hB h1, seqAvg_of_subseqIn S₂ u ψ₂ hB h2]
  -- Expand each `Fin n → S₁ ∪ S₂` using `sum_fin_split_subset S₁`!
  have hsum_n : ∀ n : ℕ,
      (∑ e : Fin n → E d l, if ∀ i, e i ∈ S₁ ∪ S₂ then ψ12 ((List.finRange n).map e) else 0) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) *
        (∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S₁ then ψ₁ ((List.finRange k).map e₁) else 0) *
        (∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ S₂ then ψ₂ ((List.finRange (n - k)).map e₂) else 0) := by
    intro n
    have hsplit_eq : (∑ e : Fin n → E d l, if ∀ i, e i ∈ S₁ ∪ S₂ then ψ12 ((List.finRange n).map e) else 0) =
        ∑ e : Fin n → E d l,
          (if ∀ a ∈ subseqIn S₁ n e, a ∈ S₁ then
            if ∀ b ∈ subseqIn S₁ᶜ n e, b ∈ S₂ then ψ₁ (subseqIn S₁ n e) * ψ₂ (subseqIn S₁ᶜ n e) else 0
           else 0) := by
      apply Finset.sum_congr rfl; intro e _
      have hA : ∀ a ∈ subseqIn S₁ n e, a ∈ S₁ := fun a ha => by
        unfold subseqIn at ha; exact of_decide_eq_true (List.mem_filter.mp ha).2
      rw [if_pos hA]
      have hiff : (∀ i, e i ∈ S₁ ∪ S₂) ↔ (∀ b ∈ subseqIn S₁ᶜ n e, b ∈ S₂) := by
        constructor
        · intro hall b hb
          unfold subseqIn at hb
          rcases List.mem_filter.mp hb with ⟨hmem, hnot1⟩
          rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
          have hnot1' : e i ∉ S₁ := by simpa using hnot1
          rcases mem_union.mp (hall i) with h1i | h2i
          · exact absurd h1i hnot1'
          · exact h2i
        · intro h2 i
          by_cases h1i : e i ∈ S₁
          · exact mem_union_left _ h1i
          · apply mem_union_right
            apply h2 (e i)
            unfold subseqIn; rw [List.mem_filter]
            exact ⟨List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, by simpa using h1i⟩
      by_cases hall : ∀ i, e i ∈ S₁ ∪ S₂
      · rw [if_pos hall, if_pos (hiff.mp hall)]
        dsimp only [ψ12]
        have hf1 : ((List.finRange n).map e).filter (fun a => decide (a ∈ S₁)) = subseqIn S₁ n e := rfl
        have hf2 : ((List.finRange n).map e).filter (fun a => decide (a ∈ S₂)) = subseqIn S₁ᶜ n e := by
          unfold subseqIn; apply List.filter_congr; intro a ha
          rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
          apply decide_eq_decide.mpr
          rw [Finset.mem_compl]
          constructor
          · intro ha2 ha1; exact Finset.disjoint_left.mp hdisj ha1 ha2
          · intro hna1; rcases mem_union.mp (hall i) with h1i | h2i
            · exact absurd h1i hna1
            · exact h2i
        rw [hf1, hf2]
      · rw [if_neg hall, if_neg (fun h => hall (hiff.mpr h))]
    rw [hsplit_eq, sum_fin_split_subset S₁ n
      (fun L1 L2 => if ∀ a ∈ L1, a ∈ S₁ then if ∀ b ∈ L2, b ∈ S₂ then ψ₁ L1 * ψ₂ L2 else 0 else 0)]
    apply Finset.sum_congr rfl; intro k _
    rw [mul_assoc]; congr 1
    calc ∑ e₁ : Fin k → E d l, (if ∀ i, e₁ i ∈ S₁ then
            ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∉ S₁ then
              if ∀ a ∈ (List.finRange k).map e₁, a ∈ S₁ then
                if ∀ b ∈ (List.finRange (n - k)).map e₂, b ∈ S₂ then
                  ψ₁ ((List.finRange k).map e₁) * ψ₂ ((List.finRange (n - k)).map e₂)
                else 0
              else 0
            else 0
          else 0)
        = ∑ e₁ : Fin k → E d l, (if ∀ i, e₁ i ∈ S₁ then ψ₁ ((List.finRange k).map e₁) else 0) *
            (∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ S₂ then ψ₂ ((List.finRange (n - k)).map e₂) else 0) := by
          apply Finset.sum_congr rfl; intro e₁ _
          by_cases h1e : ∀ i, e₁ i ∈ S₁
          · rw [if_pos h1e, if_pos h1e, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e₂ _
            have hall1 : ∀ a ∈ (List.finRange k).map e₁, a ∈ S₁ := fun a ha => by
              rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact h1e i
            rw [if_pos hall1]
            have hiff2 : (∀ b ∈ (List.finRange (n - k)).map e₂, b ∈ S₂) ↔ (∀ j, e₂ j ∈ S₂) := by
              simp [List.mem_map]
            by_cases h2e : ∀ j, e₂ j ∈ S₂
            · have hnot1 : ∀ j, e₂ j ∉ S₁ := fun j h => Finset.disjoint_left.mp hdisj h (h2e j)
              rw [if_pos hnot1, if_pos (hiff2.mpr h2e), if_pos h2e]
            · rw [if_neg h2e, mul_zero]
              by_cases hn1 : ∀ j, e₂ j ∉ S₁
              · rw [if_pos hn1, if_neg (fun h => h2e (hiff2.mp h))]
              · rw [if_neg hn1]
          · rw [if_neg h1e, if_neg h1e, zero_mul]
      _ = _ := (Finset.sum_mul _ _ _).symm
  -- Combine exponentials and Cauchy product!
  have hexp : Real.exp (-(((S₁ ∪ S₂).card : ℕ) : ℝ) * u) =
      Real.exp (-(S₁.card : ℝ) * u) * Real.exp (-(S₂.card : ℝ) * u) := by
    rw [← Real.exp_add, Finset.card_union_of_disjoint hdisj]; push_cast; congr 1; ring
  rw [hexp]
  let A (k : ℕ) : ℝ := u ^ k / (k.factorial : ℝ) *
    ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S₁ then ψ₁ ((List.finRange k).map e₁) else 0
  let Bfn (m : ℕ) : ℝ := u ^ m / (m.factorial : ℝ) *
    ∑ e₂ : Fin m → E d l, if ∀ j, e₂ j ∈ S₂ then ψ₂ ((List.finRange m).map e₂) else 0
  have hsum_norm : ∀ (S : Finset (E d l)) (ψ : List (E d l) → ℝ) (hψ : ∀ L, |ψ L| ≤ B),
      Summable (fun k : ℕ => ‖u ^ k / (k.factorial : ℝ) *
        ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0‖) := by
    intro S ψ hψ
    have hdom : Summable (fun k : ℕ => B * ((|u| * (S.card : ℝ)) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (|u| * (S.card : ℝ))).mul_left B
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hcardS := card_fin_fun_subset S k
    have hsum : |∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S then ψ ((List.finRange k).map e₁) else 0| ≤
        B * (S.card : ℝ) ^ k := by
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ _e₁ ∈ univ.filter (fun e₁ : Fin k → E d l => ∀ i, e₁ i ∈ S), B :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₁ _ => hψ _)
        _ = B * (S.card : ℝ) ^ k := by rw [Finset.sum_const, hcardS, nsmul_eq_mul, Nat.cast_pow]; ring
    calc |u| ^ k / (k.factorial : ℝ) * |∑ e₁, _| ≤ |u| ^ k / (k.factorial : ℝ) * (B * (S.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hsumAB : Summable (fun p : ℕ × ℕ => A p.1 * Bfn p.2) :=
    Summable.of_norm_bounded ((hsum_norm S₁ ψ₁ h1).mul_of_nonneg (hsum_norm S₂ ψ₂ h2)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) (fun p => by rw [norm_mul])
  have htsum_eq : (∑' n : ℕ, u ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → E d l, if ∀ i, e i ∈ S₁ ∪ S₂ then ψ12 ((List.finRange n).map e) else 0) =
      (∑' k : ℕ, A k) * (∑' m : ℕ, Bfn m) := by
    have hanti : ∑' p : ℕ × ℕ, A p.1 * Bfn p.2 = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), A k * Bfn (n - k) :=
      tsum_prod_eq_antidiag (F := fun a b => A a * Bfn b) hsumAB
    have hprod : ∑' p : ℕ × ℕ, A p.1 * Bfn p.2 = (∑' k : ℕ, A k) * (∑' m : ℕ, Bfn m) := by
      rw [hsumAB.tsum_prod]
      simp_rw [tsum_mul_left]
      rw [tsum_mul_right]
    rw [← hprod, hanti]
    apply tsum_congr; intro n
    rw [hsum_n n, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch := Nat.choose_mul_factorial_mul_factorial hkn
    have hchR : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hch
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    dsimp only [A, Bfn]
    rw [show u ^ n = u ^ k * u ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
    have hcoef : u ^ k * u ^ (n - k) / (n.factorial : ℝ) * (Nat.choose n k : ℝ) =
        (u ^ k / (k.factorial : ℝ)) * (u ^ (n - k) / ((n - k).factorial : ℝ)) := by
      field_simp [hfk, hfnk, hfn]; rw [← hchR]; ring
    set S1 := ∑ e₁ : Fin k → E d l, if ∀ i, e₁ i ∈ S₁ then ψ₁ ((List.finRange k).map e₁) else 0
    set S2 := ∑ e₂ : Fin (n - k) → E d l, if ∀ j, e₂ j ∈ S₂ then ψ₂ ((List.finRange (n - k)).map e₂) else 0
    calc u ^ k * u ^ (n - k) / (n.factorial : ℝ) * ((Nat.choose n k : ℝ) * S1 * S2)
        = (u ^ k * u ^ (n - k) / (n.factorial : ℝ) * (Nat.choose n k : ℝ)) * S1 * S2 := by ring
      _ = ((u ^ k / (k.factorial : ℝ)) * (u ^ (n - k) / ((n - k).factorial : ℝ))) * S1 * S2 := by rw [hcoef]
      _ = (u ^ k / (k.factorial : ℝ) * S1) * (u ^ (n - k) / ((n - k).factorial : ℝ) * S2) := by ring
  rw [htsum_eq]; dsimp only [A, Bfn]; ring

end SeqAvgAndWordInsertion

/-! ## Section 3: Simple Coordinate Paths and Conjugate Swap Words -/

section CoordinatePaths

/-- Construct a simple coordinate path of vertices `v₀ = x, ..., v_L = y` and edges `[e₀, ..., e_{L-1}]`
with `L ≤ d * torusDist d (l + 3) x y` and all vertices distinct, translation-equivariant! -/
private def stepAlongCoord {d l : ℕ} (x : X d l) (j : Fin d) (s : ℤ) :
    List (X d l) × List (E d l) :=
  if 0 ≤ s then
    let k := s.natAbs
    ((List.range k).map (fun (t : ℕ) => x + (t : ZMod (l + 3)) • eVecT d (l + 3) j),
     (List.range k).map (fun (t : ℕ) => (x + (t : ZMod (l + 3)) • eVecT d (l + 3) j, j)))
  else
    let k := s.natAbs
    ((List.range k).map (fun (t : ℕ) => x - (t : ZMod (l + 3)) • eVecT d (l + 3) j),
     (List.range k).map (fun (t : ℕ) => (x - ((t + 1 : ℕ) : ZMod (l + 3)) • eVecT d (l + 3) j, j)))

private def buildCoordPathAux {d l : ℕ} :
    ∀ (m : ℕ) (_hm : m ≤ d) (cur target : X d l), List (X d l) × List (E d l)
  | 0, _, cur, _ => ([cur], [])
  | m + 1, hm, cur, target =>
    let j : Fin d := ⟨m, hm⟩
    let s : ℤ := liftZMod (l + 3) (target j - cur j)
    let seg := stepAlongCoord cur j s
    let next : X d l := cur + (s : ZMod (l + 3)) • eVecT d (l + 3) j
    let rest := buildCoordPathAux m (Nat.le_of_succ_le hm) next target
    (seg.1 ++ rest.1, seg.2 ++ rest.2)

/-- Vertex list `v₀ = x, ..., v_L = y` of the simple coordinate path from `x` to `y`. -/
def coordPathVerts {d l : ℕ} (x y : X d l) : List (X d l) :=
  (buildCoordPathAux d le_rfl x y).1

/-- Edge list `[e₀, ..., e_{L-1}]` of the simple coordinate path from `x` to `y`. -/
def coordPathEdges {d l : ℕ} (x y : X d l) : List (E d l) :=
  (buildCoordPathAux d le_rfl x y).2

/-- Conjugate swap word `[e₀, ..., e_{L-1}, e_{L-2}, ..., e₀]` realizing `Equiv.swap x y`. -/
def swapWord {d l : ℕ} (x y : X d l) : List (E d l) :=
  let es := coordPathEdges x y
  es ++ (es.dropLast).reverse

/-- Set of all edges touching any vertex of `coordPathVerts x y`. -/
def pathEdges {d l : ℕ} (x y : X d l) : Finset (E d l) :=
  univ.filter (fun e : E d l => e.1 ∈ coordPathVerts x y ∨ e.1 + eVecT d (l + 3) e.2 ∈ coordPathVerts x y)

private lemma stepAlongCoord_len {d l : ℕ} (x : X d l) (j : Fin d) (s : ℤ) :
    (stepAlongCoord x j s).1.length = s.natAbs ∧ (stepAlongCoord x j s).2.length = s.natAbs := by
  unfold stepAlongCoord; split_ifs <;> simp

private lemma stepAlongCoord_spec {d l : ℕ} (x : X d l) (j : Fin d) (s : ℤ)
    (hs : s.natAbs < l + 3) :
    let seg := stepAlongCoord x j s
    let next : X d l := x + (s : ZMod (l + 3)) • eVecT d (l + 3) j
    (∀ v ∈ seg.1, ∀ i : Fin d, i ≠ j → v i = x i) ∧
    (∀ v ∈ seg.1, v j ≠ next j) ∧
    seg.1.Nodup ∧
    (∀ (t : ℕ) (ht1 : t < seg.1.length) (ht2 : t < seg.2.length),
      let v_t := seg.1[t]'ht1
      let v_next := if h : t + 1 < seg.1.length then seg.1[t + 1]'h else next
      step d l (seg.2[t]'ht2) = Equiv.swap v_t v_next ∧
      (seg.2[t]'ht2).1 ∈ ({v_t, v_next} : Finset (X d l)) ∧
      (seg.2[t]'ht2).1 + eVecT d (l + 3) (seg.2[t]'ht2).2 ∈ ({v_t, v_next} : Finset (X d l))) ∧
    (∀ h0 : 0 < seg.1.length, seg.1[0]'h0 = x) := by
  haveI : NeZero (l + 3) := ⟨by omega⟩
  by_cases hpos : 0 ≤ s
  · have hseg : stepAlongCoord x j s =
        ((List.range s.natAbs).map (fun (t : ℕ) => x + (t : ZMod (l + 3)) • eVecT d (l + 3) j),
         (List.range s.natAbs).map (fun (t : ℕ) => (x + (t : ZMod (l + 3)) • eVecT d (l + 3) j, j))) := by
      unfold stepAlongCoord; exact if_pos hpos
    dsimp only
    rw [hseg]
    have hs_eq : ((s.natAbs : ℕ) : ZMod (l + 3)) = (s : ZMod (l + 3)) := by
      have h1 : ((s.natAbs : ℤ) : ZMod (l + 3)) = (s : ZMod (l + 3)) :=
        congrArg (Int.cast : ℤ → ZMod (l + 3)) (Int.natAbs_of_nonneg hpos)
      simpa using h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv i hij
      rcases List.mem_map.mp hv with ⟨t, _, rfl⟩
      simp [eVecT, hij]
    · intro v hv hEq
      rcases List.mem_map.mp hv with ⟨t, ht, rfl⟩
      have htlt : t < s.natAbs := List.mem_range.mp ht
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVecT, ↓reduceIte, mul_one] at hEq
      have hcast : (t : ZMod (l + 3)) = (s.natAbs : ZMod (l + 3)) := by
        rw [hs_eq]; exact add_left_cancel hEq
      have hv1 := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (show t < l + 3 by omega), ZMod.val_natCast_of_lt hs] at hv1
      omega
    · refine (List.nodup_map_iff_inj_on (List.nodup_range)).mpr ?_
      intro a ha b hb hab
      have halt : a < s.natAbs := List.mem_range.mp ha
      have hblt : b < s.natAbs := List.mem_range.mp hb
      have hj := congrFun hab j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVecT, ↓reduceIte, mul_one] at hj
      have hv := congrArg ZMod.val (add_left_cancel hj)
      rwa [ZMod.val_natCast_of_lt (show a < l + 3 by omega), ZMod.val_natCast_of_lt (show b < l + 3 by omega)] at hv
    · intro t ht1 ht2
      have ht : t < s.natAbs := by simpa using ht1
      have hvt : ((List.range s.natAbs).map (fun (r : ℕ) => x + (r : ZMod (l + 3)) • eVecT d (l + 3) j))[t]'ht1 =
          x + (t : ZMod (l + 3)) • eVecT d (l + 3) j := by simp
      have het : ((List.range s.natAbs).map (fun (r : ℕ) => (x + (r : ZMod (l + 3)) • eVecT d (l + 3) j, j)))[t]'ht2 =
          (x + (t : ZMod (l + 3)) • eVecT d (l + 3) j, j) := by simp
      have hvnext : (if h : t + 1 < ((List.range s.natAbs).map (fun (r : ℕ) => x + (r : ZMod (l + 3)) • eVecT d (l + 3) j)).length then
            ((List.range s.natAbs).map (fun (r : ℕ) => x + (r : ZMod (l + 3)) • eVecT d (l + 3) j))[t + 1]'h
          else x + (s : ZMod (l + 3)) • eVecT d (l + 3) j) =
          x + ((t + 1 : ℕ) : ZMod (l + 3)) • eVecT d (l + 3) j := by
        split_ifs with h
        · simp
        · simp only [List.length_map, List.length_range] at h
          have heq : t + 1 = s.natAbs := by omega
          rw [heq, hs_eq]
      have hadd_eq : x + (t : ZMod (l + 3)) • eVecT d (l + 3) j + eVecT d (l + 3) j =
          x + ((t + 1 : ℕ) : ZMod (l + 3)) • eVecT d (l + 3) j := by
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVecT, Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
      dsimp only
      rw [hvt, het, hvnext]
      refine ⟨by rw [step_eq_swap, hadd_eq], by simp, by rw [hadd_eq]; simp⟩
    · intro h0; simp
  · have hseg : stepAlongCoord x j s =
        ((List.range s.natAbs).map (fun (t : ℕ) => x - (t : ZMod (l + 3)) • eVecT d (l + 3) j),
         (List.range s.natAbs).map (fun (t : ℕ) => (x - ((t + 1 : ℕ) : ZMod (l + 3)) • eVecT d (l + 3) j, j))) := by
      unfold stepAlongCoord; exact if_neg hpos
    dsimp only
    rw [hseg]
    have hs_eq : -((s.natAbs : ℕ) : ZMod (l + 3)) = (s : ZMod (l + 3)) := by
      have h0 : -(s.natAbs : ℤ) = s := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos); omega
      have h1 := congrArg (Int.cast : ℤ → ZMod (l + 3)) h0
      rw [Int.cast_neg, Int.cast_natCast] at h1
      exact h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv i hij
      rcases List.mem_map.mp hv with ⟨t, _, rfl⟩
      simp [eVecT, hij]
    · intro v hv hEq
      rcases List.mem_map.mp hv with ⟨t, ht, rfl⟩
      have htlt : t < s.natAbs := List.mem_range.mp ht
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVecT, ↓reduceIte, mul_one] at hEq
      rw [← hs_eq, ← sub_eq_add_neg] at hEq
      have hcast : (t : ZMod (l + 3)) = (s.natAbs : ZMod (l + 3)) := by
        have h1 : -(t : ZMod (l + 3)) = -(s.natAbs : ZMod (l + 3)) := by
          exact add_left_cancel (a := x j) (by simpa [sub_eq_add_neg] using hEq)
        exact neg_injective h1
      have hv1 := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (show t < l + 3 by omega), ZMod.val_natCast_of_lt hs] at hv1
      omega
    · refine (List.nodup_map_iff_inj_on (List.nodup_range)).mpr ?_
      intro a ha b hb hab
      have halt : a < s.natAbs := List.mem_range.mp ha
      have hblt : b < s.natAbs := List.mem_range.mp hb
      have hj := congrFun hab j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eVecT, ↓reduceIte, mul_one] at hj
      have h1 : (a : ZMod (l + 3)) = (b : ZMod (l + 3)) :=
        neg_injective (add_left_cancel (a := x j) (by simpa [sub_eq_add_neg] using hj))
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (show a < l + 3 by omega), ZMod.val_natCast_of_lt (show b < l + 3 by omega)] at hv
    · intro t ht1 ht2
      have ht : t < s.natAbs := by simpa using ht1
      have hvt : ((List.range s.natAbs).map (fun (r : ℕ) => x - (r : ZMod (l + 3)) • eVecT d (l + 3) j))[t]'ht1 =
          x - (t : ZMod (l + 3)) • eVecT d (l + 3) j := by simp
      have het : ((List.range s.natAbs).map (fun (r : ℕ) => (x - ((r + 1 : ℕ) : ZMod (l + 3)) • eVecT d (l + 3) j, j)))[t]'ht2 =
          (x - ((t + 1 : ℕ) : ZMod (l + 3)) • eVecT d (l + 3) j, j) := by simp
      have hvnext : (if h : t + 1 < ((List.range s.natAbs).map (fun (r : ℕ) => x - (r : ZMod (l + 3)) • eVecT d (l + 3) j)).length then
            ((List.range s.natAbs).map (fun (r : ℕ) => x - (r : ZMod (l + 3)) • eVecT d (l + 3) j))[t + 1]'h
          else x + (s : ZMod (l + 3)) • eVecT d (l + 3) j) =
          x - ((t + 1 : ℕ) : ZMod (l + 3)) • eVecT d (l + 3) j := by
        split_ifs with h
        · simp
        · simp only [List.length_map, List.length_range] at h
          have heq : t + 1 = s.natAbs := by omega
          rw [heq, ← hs_eq, sub_eq_add_neg, neg_smul]
      have hadd_eq : x - ((t + 1 : ℕ) : ZMod (l + 3)) • eVecT d (l + 3) j + eVecT d (l + 3) j =
          x - (t : ZMod (l + 3)) • eVecT d (l + 3) j := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eVecT, Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
      dsimp only
      rw [hvt, het, hvnext]
      refine ⟨by rw [step_eq_swap, hadd_eq, Equiv.swap_comm], by simp, by rw [hadd_eq]; simp⟩
    · intro h0; simp

private lemma buildCoordPathAux_len {d l : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ d) (cur target : X d l),
    (buildCoordPathAux m hm cur target).1.length = (buildCoordPathAux m hm cur target).2.length + 1 := by
  intro m; induction m with
  | zero => intro _ _ _; rfl
  | succ m' ih =>
    intro hm cur target
    simp only [buildCoordPathAux, List.length_append]
    let j : Fin d := ⟨m', hm⟩
    let s : ℤ := liftZMod (l + 3) (target j - cur j)
    have hsl := stepAlongCoord_len cur j s
    have hih := ih (Nat.le_of_succ_le hm) (cur + (s : ZMod (l + 3)) • eVecT d (l + 3) j) target
    change (stepAlongCoord cur j s).1.length + (buildCoordPathAux m' (Nat.le_of_succ_le hm) (cur + (s : ZMod (l + 3)) • eVecT d (l + 3) j) target).1.length =
      (stepAlongCoord cur j s).2.length + (buildCoordPathAux m' (Nat.le_of_succ_le hm) (cur + (s : ZMod (l + 3)) • eVecT d (l + 3) j) target).2.length + 1
    omega

private lemma buildCoordPathAux_spec {d l : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ d) (cur target : X d l),
    (∀ i : Fin d, m ≤ i.val → cur i = target i) →
    (buildCoordPathAux m hm cur target).2.length =
      ∑ i ∈ univ.filter (fun i : Fin d => i.val < m), zmodDist (l + 3) (target i - cur i) ∧
    (buildCoordPathAux m hm cur target).1.Nodup ∧
    (buildCoordPathAux m hm cur target).1[0]'(by rw [buildCoordPathAux_len]; omega) = cur ∧
    (buildCoordPathAux m hm cur target).1[(buildCoordPathAux m hm cur target).2.length]'(by rw [buildCoordPathAux_len]; omega) = target ∧
    (∀ (t : ℕ) (ht : t < (buildCoordPathAux m hm cur target).2.length),
      step d l ((buildCoordPathAux m hm cur target).2[t]'ht) =
        Equiv.swap ((buildCoordPathAux m hm cur target).1[t]'(by rw [buildCoordPathAux_len]; omega))
                   ((buildCoordPathAux m hm cur target).1[t + 1]'(by rw [buildCoordPathAux_len]; omega)) ∧
      ((buildCoordPathAux m hm cur target).2[t]'ht).1 ∈ (buildCoordPathAux m hm cur target).1 ∧
      ((buildCoordPathAux m hm cur target).2[t]'ht).1 + eVecT d (l + 3) ((buildCoordPathAux m hm cur target).2[t]'ht).2 ∈ (buildCoordPathAux m hm cur target).1) := by
  intro m; induction m with
  | zero =>
    intro hm cur target hagree
    have heq : cur = target := funext fun i => hagree i (Nat.zero_le _)
    subst heq
    refine ⟨by simp [buildCoordPathAux], List.nodup_singleton _, rfl, rfl, fun t ht => by simp [buildCoordPathAux] at ht⟩
  | succ m' ih =>
    intro hm cur target hagree
    haveI : NeZero (l + 3) := ⟨by omega⟩
    let j : Fin d := ⟨m', hm⟩
    let s : ℤ := liftZMod (l + 3) (target j - cur j)
    have hs_abs : s.natAbs = zmodDist (l + 3) (target j - cur j) := liftZMod_natAbs (l + 3) _
    have hs_lt : s.natAbs < l + 3 := by
      rw [hs_abs]; exact lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)
    let next : X d l := cur + (s : ZMod (l + 3)) • eVecT d (l + 3) j
    have hnext_j : next j = target j := by
      simp only [next, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVecT, ↓reduceIte, mul_one,
        s, liftZMod_cast, add_sub_cancel]
    have hnext_ne : ∀ i : Fin d, i ≠ j → next i = cur i := fun i hij => by
      simp [next, eVecT, hij]
    have hnext_agree : ∀ i : Fin d, m' ≤ i.val → next i = target i := by
      intro i hi
      by_cases hij : i = j
      · subst hij; exact hnext_j
      · rw [hnext_ne i hij]; exact hagree i (by have : i.val ≠ m' := fun h => hij (Fin.ext h); omega)
    have hs_len1 : (stepAlongCoord cur j s).1.length = s.natAbs := (stepAlongCoord_len cur j s).1
    have hs_len2 : (stepAlongCoord cur j s).2.length = s.natAbs := (stepAlongCoord_len cur j s).2
    obtain ⟨hs_other, hs_nej, hs_nd, hs_step, hs_head⟩ := stepAlongCoord_spec cur j s hs_lt
    obtain ⟨hr_len2, hr_nd, hr_head, hr_last, hr_step⟩ := ih (Nat.le_of_succ_le hm) next target hnext_agree
    have hr_len1 := buildCoordPathAux_len m' (Nat.le_of_succ_le hm) next target
    set seg := stepAlongCoord cur j s
    set rest := buildCoordPathAux m' (Nat.le_of_succ_le hm) next target
    have hres_eq1 : (buildCoordPathAux (m' + 1) hm cur target).1 = seg.1 ++ rest.1 := rfl
    have hres_eq2 : (buildCoordPathAux (m' + 1) hm cur target).2 = seg.2 ++ rest.2 := rfl
    have hlen2 : (seg.2 ++ rest.2).length =
        ∑ i ∈ univ.filter (fun i : Fin d => i.val < m' + 1), zmodDist (l + 3) (target i - cur i) := by
      rw [List.length_append, hs_len2, hs_abs, hr_len2]
      have hfilt : univ.filter (fun i : Fin d => i.val < m' + 1) =
          insert j (univ.filter (fun i : Fin d => i.val < m')) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j]; omega
      have hj_not : j ∉ univ.filter (fun i : Fin d => i.val < m') := by simp [j]
      rw [hfilt, Finset.sum_insert hj_not]
      congr 1; apply Finset.sum_congr rfl; intro i hi
      have hij : i ≠ j := fun h => hj_not (h ▸ hi)
      rw [hnext_ne i hij]
    have hrest_j : ∀ v ∈ rest.1, v j = next j := by
      have haux : ∀ (r : ℕ) (hr : r ≤ d) (c t : X d l) (j₀ : Fin d), r ≤ j₀.val → c j₀ = t j₀ →
          ∀ v ∈ (buildCoordPathAux r hr c t).1, v j₀ = c j₀ := by
        intro r; induction r with
        | zero => intro _ c t j₀ _ _ v hv; simp [buildCoordPathAux] at hv; rw [hv]
        | succ r' ihr =>
          intro hr c t j₀ hjr hct v hv
          simp only [buildCoordPathAux, List.mem_append] at hv
          let j' : Fin d := ⟨r', hr⟩
          have hjne : j₀ ≠ j' := fun h => by have := congrArg Fin.val h; dsimp only [j'] at this; omega
          rcases hv with hseg | hrest
          · have hlt : (liftZMod (l + 3) (t j' - c j')).natAbs < l + 3 := by
              rw [liftZMod_natAbs]; exact lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)
            exact (stepAlongCoord_spec c j' _ hlt).1 v hseg j₀ hjne
          · have hnxt : (c + ((liftZMod (l + 3) (t j' - c j') : ℤ) : ZMod (l + 3)) • eVecT d (l + 3) j') j₀ = c j₀ := by
              simp [eVecT, hjne]
            rw [← hnxt]
            exact ihr (Nat.le_of_succ_le hr) _ t j₀ (by omega) (by rw [hnxt]; exact hct) v hrest
      exact haux m' (Nat.le_of_succ_le hm) next target j le_rfl hnext_j
    have hnd : (seg.1 ++ rest.1).Nodup := by
      rw [List.nodup_append]
      refine ⟨hs_nd, hr_nd, fun a ha b hb hab => ?_⟩
      have h1 := hs_nej a ha
      have h2 := hrest_j b hb
      rw [← hab] at h2; exact h1 h2
    have hhead : (seg.1 ++ rest.1)[0]'(by rw [List.length_append, hr_len1]; omega) = cur := by
      by_cases hs0 : 0 < s.natAbs
      · rw [List.getElem_append_left (by omega)]; exact hs_head (by omega)
      · rw [List.getElem_append_right (by omega)]
        have hlen0 : seg.1.length = 0 := by omega
        have hnext_eq : next = cur := by
          have hs0' : s = 0 := Int.natAbs_eq_zero.mp (by omega)
          simp [next, hs0']
        have h0 : 0 - seg.1.length = 0 := by omega
        have hr0 : rest.1[0 - seg.1.length]'(by rw [h0, hr_len1]; omega) = rest.1[0]'(by rw [hr_len1]; omega) := by
          congr 1
        rw [hr0, hr_head, hnext_eq]
    have hlast : (seg.1 ++ rest.1)[(seg.2 ++ rest.2).length]'(by rw [List.length_append, List.length_append, hs_len1, hs_len2, hr_len1]; omega) = target := by
      rw [List.getElem_append_right (by rw [List.length_append, hs_len1, hs_len2]; omega)]
      have hidx : (seg.2 ++ rest.2).length - seg.1.length = rest.2.length := by
        rw [List.length_append, hs_len1, hs_len2]; omega
      have hget : rest.1[(seg.2 ++ rest.2).length - seg.1.length]'(by rw [hidx, hr_len1]; omega) =
          rest.1[rest.2.length]'(by rw [hr_len1]; omega) := by congr 1
      rw [hget]; exact hr_last
    refine ⟨hlen2, hnd, hhead, hlast, ?_⟩
    intro t ht
    change t < (seg.2 ++ rest.2).length at ht
    have h1len_all : (seg.1 ++ rest.1).length = (seg.2 ++ rest.2).length + 1 := by
      simp only [List.length_append, hs_len1, hs_len2, hr_len1]; omega
    change step d l ((seg.2 ++ rest.2)[t]'ht) =
      Equiv.swap ((seg.1 ++ rest.1)[t]'(by omega))
                 ((seg.1 ++ rest.1)[t + 1]'(by omega)) ∧
      ((seg.2 ++ rest.2)[t]'ht).1 ∈ seg.1 ++ rest.1 ∧
      ((seg.2 ++ rest.2)[t]'ht).1 + eVecT d (l + 3) ((seg.2 ++ rest.2)[t]'ht).2 ∈ seg.1 ++ rest.1
    by_cases hts : t < s.natAbs
    · have hst := hs_step t (by omega) (by omega)
      have he_eq : (seg.2 ++ rest.2)[t]'ht = seg.2[t]'(by omega) := List.getElem_append_left (by omega)
      have hv_eq : (seg.1 ++ rest.1)[t]'(by omega) = seg.1[t]'(by omega) :=
        List.getElem_append_left (by omega)
      have hv1_eq : (seg.1 ++ rest.1)[t + 1]'(by omega) =
          if h : t + 1 < seg.1.length then seg.1[t + 1]'h else next := by
        split_ifs with h
        · exact List.getElem_append_left h
        · rw [List.getElem_append_right (by omega)]
          have h0 : t + 1 - seg.1.length = 0 := by omega
          have hget : rest.1[t + 1 - seg.1.length]'(by rw [h0, hr_len1]; omega) = rest.1[0]'(by rw [hr_len1]; omega) := by
            congr 1
          rw [hget]; exact hr_head
      rw [he_eq, hv_eq, hv1_eq]
      refine ⟨hst.1, ?_, ?_⟩
      · rcases mem_insert.mp hst.2.1 with h1 | h2
        · rw [h1]; exact List.mem_append_left _ (List.getElem_mem _)
        · rw [mem_singleton.mp h2]
          split_ifs with h
          · exact List.mem_append_left _ (List.getElem_mem _)
          · change next ∈ seg.1 ++ rest.1; rw [← hr_head]; exact List.mem_append_right _ (List.getElem_mem _)
      · rcases mem_insert.mp hst.2.2 with h1 | h2
        · rw [h1]; exact List.mem_append_left _ (List.getElem_mem _)
        · rw [mem_singleton.mp h2]
          split_ifs with h
          · exact List.mem_append_left _ (List.getElem_mem _)
          · change next ∈ seg.1 ++ rest.1; rw [← hr_head]; exact List.mem_append_right _ (List.getElem_mem _)
    · have hts' : seg.2.length ≤ t := by omega
      have ht' : t - seg.2.length < rest.2.length := by rw [List.length_append] at ht; omega
      have hst := hr_step (t - seg.2.length) ht'
      have he_eq : (seg.2 ++ rest.2)[t]'ht = rest.2[t - seg.2.length]'ht' := List.getElem_append_right hts'
      have h1len : (seg.1 ++ rest.1).length = (seg.2 ++ rest.2).length + 1 := by
        simp only [List.length_append, hs_len1, hs_len2, hr_len1]; omega
      have hv_eq : (seg.1 ++ rest.1)[t]'(by omega) =
          rest.1[t - seg.2.length]'(by rw [hr_len1]; omega) := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      have hv1_eq : (seg.1 ++ rest.1)[t + 1]'(by omega) =
          rest.1[t - seg.2.length + 1]'(by rw [hr_len1]; omega) := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      rw [he_eq, hv_eq, hv1_eq]
      exact ⟨hst.1, List.mem_append_right _ hst.2.1, List.mem_append_right _ hst.2.2⟩

/-- Product of `[swap v₀ v₁, ..., swap v_{L-1} v_L, swap v_{L-2} v_{L-1}, ..., swap v₀ v₁]` equals `swap v₀ v_L`! -/
private lemma prod_conj_swaps {α : Type*} [DecidableEq α] :
    ∀ (vs : List α) (es : List (Equiv.Perm α)),
    vs.Nodup → (hlen : vs.length = es.length + 1) → (h1 : 1 ≤ es.length) →
    (∀ (t : ℕ) (ht : t < es.length), es[t]'ht = Equiv.swap (vs[t]'(by omega)) (vs[t + 1]'(by omega))) →
    (es ++ es.dropLast.reverse).prod = Equiv.swap (vs[0]'(by omega)) (vs[es.length]'(by omega)) := by
  intro vs es hnd hlen h1 hst
  induction es generalizing vs with
  | nil => simp at h1
  | cons e es' ih =>
    cases vs with
    | nil => simp at hlen
    | cons v₀ vs' =>
      cases es' with
      | nil =>
        cases vs' with
        | nil => simp at hlen
        | cons v₁ vs'' =>
          simp only [List.length_cons, List.length_nil] at hlen
          have he0 := hst 0 (by simp)
          simp only [List.dropLast_singleton, List.reverse_nil, List.append_nil, List.prod_cons,
            List.prod_nil, mul_one]
          simpa using he0
      | cons e₁ es'' =>
        have hnd' : vs'.Nodup := (List.nodup_cons.mp hnd).2
        have hv0_not : v₀ ∉ vs' := (List.nodup_cons.mp hnd).1
        have hlen' : vs'.length = (e₁ :: es'').length + 1 := by simp only [List.length_cons] at hlen ⊢; omega
        have hih := ih vs' hnd' hlen' (by simp) (fun t ht => by
          have := hst (t + 1) (by simp only [List.length_cons] at ht ⊢; omega)
          simpa using this)
        have hdl : (e :: e₁ :: es'').dropLast = e :: (e₁ :: es'').dropLast := rfl
        rw [hdl, List.reverse_cons, List.cons_append, List.prod_cons, ← List.append_assoc,
            List.prod_append, List.prod_singleton, hih]
        have he0 : e = Equiv.swap v₀ (vs'[0]'(by omega)) := by
          have := hst 0 (by simp)
          simpa using this
        rw [he0]
        set v₁ := vs'[0]'(by omega)
        set v_end := vs'[(e₁ :: es'').length]'(by omega)
        have hv0_ne_v1 : v₀ ≠ v₁ := fun h => hv0_not (h ▸ List.getElem_mem _)
        have hv0_ne_end : v₀ ≠ v_end := fun h => hv0_not (h ▸ List.getElem_mem _)
        have hv1_ne_end : v₁ ≠ v_end := by
          intro h
          have h0eq : (0 : ℕ) = (e₁ :: es'').length := (List.Nodup.getElem_inj_iff hnd').mp h
          simp at h0eq
        have h0_eq : (v₀ :: vs')[0]'(by omega) = v₀ := rfl
        have hend_eq : (v₀ :: vs')[(Equiv.swap v₀ v₁ :: e₁ :: es'').length]'(by simp only [List.length_cons] at hlen ⊢; omega) = v_end := rfl
        rw [h0_eq, hend_eq]
        ext z
        simp only [Equiv.Perm.mul_apply]
        by_cases hz0 : z = v₀
        · subst hz0
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv0_ne_end.symm hv1_ne_end.symm,
              Equiv.swap_apply_left]
        · by_cases hze : z = v_end
          · subst hze
            rw [Equiv.swap_apply_of_ne_of_ne hv0_ne_end.symm hv1_ne_end.symm, Equiv.swap_apply_right,
                Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hz1 : z = v₁
            · subst hz1
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv0_ne_v1 hv0_ne_end,
                  Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv0_ne_v1.symm hv1_ne_end]
            · rw [Equiv.swap_apply_of_ne_of_ne hz0 hz1, Equiv.swap_apply_of_ne_of_ne hz1 hze,
                  Equiv.swap_apply_of_ne_of_ne hz0 hz1, Equiv.swap_apply_of_ne_of_ne hz0 hze]

/-- Full specification of `swapWord x y` and `pathEdges x y` for any `x ≠ y`! -/
theorem swapWord_spec {d l : ℕ} {x y : X d l} (hxy : x ≠ y) :
    let R := torusDist d (l + 3) x y
    1 ≤ (swapWord x y).length ∧
    (swapWord x y).length ≤ 2 * d * R ∧
    ((swapWord x y).map (step d l)).prod = Equiv.swap x y ∧
    (∀ e ∈ swapWord x y, e ∈ pathEdges x y) ∧
    (∀ e ∉ pathEdges x y, ∀ e' ∈ swapWord x y, step d l e * step d l e' = step d l e' * step d l e) ∧
    (pathEdges x y).card ≤ 4 * d ^ 2 * R := by
  have hd1 : 1 ≤ d := by
    by_contra h0; push Not at h0
    exact hxy (funext fun i => (by have := i.isLt; omega : False).elim)
  have hlen1 : (coordPathVerts x y).length = (coordPathEdges x y).length + 1 :=
    buildCoordPathAux_len d le_rfl x y
  have hspec := buildCoordPathAux_spec d le_rfl x y (fun i hi => by omega)
  obtain ⟨hlen2, hnd, hhead, hlast, hstep⟩ := hspec
  change (coordPathVerts x y)[0]'(by rw [hlen1]; omega) = x at hhead
  change (coordPathVerts x y)[(coordPathEdges x y).length]'(by rw [hlen1]; omega) = y at hlast
  have hL_pos : 1 ≤ (coordPathEdges x y).length := by
    by_contra h0; push Not at h0
    have hl0 : (coordPathEdges x y).length = 0 := by omega
    have hxy_eq : x = y := by
      calc x = (coordPathVerts x y)[0]'(by rw [hlen1]; omega) := hhead.symm
        _ = (coordPathVerts x y)[(coordPathEdges x y).length]'(by rw [hlen1]; omega) := by
          congr 1; exact hl0.symm
        _ = y := hlast
    exact hxy hxy_eq
  have hL_le : (coordPathEdges x y).length ≤ d * torusDist d (l + 3) x y := by
    change (buildCoordPathAux d le_rfl x y).2.length ≤ _
    rw [hlen2]
    have hfilt : univ.filter (fun i : Fin d => i.val < d) = univ := by ext i; simp [i.isLt]
    rw [hfilt]
    calc ∑ i : Fin d, zmodDist (l + 3) (y i - x i)
        ≤ ∑ _i : Fin d, torusDist d (l + 3) x y := by
          apply Finset.sum_le_sum; intro i _
          rw [← zmodDist_neg, neg_sub]
          exact le_sup (f := fun j => zmodDist (l + 3) (x j - y j)) (mem_univ i)
      _ = d * torusDist d (l + 3) x y := by simp
  have hR_pos : 1 ≤ torusDist d (l + 3) x y := by
    by_contra h0; push Not at h0
    have : (coordPathEdges x y).length ≤ 0 := by nlinarith
    omega
  have hlen_w : (swapWord x y).length = 2 * (coordPathEdges x y).length - 1 := by
    unfold swapWord; rw [List.length_append, List.length_reverse, List.length_dropLast]; omega
  have hprod_w : ((swapWord x y).map (step d l)).prod = Equiv.swap x y := by
    unfold swapWord
    rw [List.map_append, List.map_reverse, List.map_dropLast]
    have hp := prod_conj_swaps (coordPathVerts x y) ((coordPathEdges x y).map (step d l)) hnd
      (by rw [List.length_map]; exact hlen1) (by rw [List.length_map]; exact hL_pos)
      (fun t ht => by
        rw [List.length_map] at ht
        rw [List.getElem_map]
        exact (hstep t ht).1)
    have hget_end : (coordPathVerts x y)[((coordPathEdges x y).map (step d l)).length]'(by rw [List.length_map, hlen1]; omega) =
        (coordPathVerts x y)[(coordPathEdges x y).length]'(by rw [hlen1]; omega) := by
      congr 1; exact List.length_map _
    rw [hget_end] at hp
    simpa only [hhead, hlast] using hp
  have hsub_es : ∀ e ∈ coordPathEdges x y, e.1 ∈ coordPathVerts x y ∧
      e.1 + eVecT d (l + 3) e.2 ∈ coordPathVerts x y := by
    intro e he
    rcases List.getElem_of_mem he with ⟨t, ht, rfl⟩
    exact ⟨(hstep t ht).2.1, (hstep t ht).2.2⟩
  have hsub_w : ∀ e ∈ swapWord x y, e ∈ coordPathEdges x y := by
    intro e he; unfold swapWord at he
    rcases List.mem_append.mp he with h1 | h2
    · exact h1
    · exact List.dropLast_subset _ (List.mem_reverse.mp h2)
  have hin_pE : ∀ e ∈ swapWord x y, e ∈ pathEdges x y := fun e he =>
    mem_filter.mpr ⟨mem_univ _, Or.inl (hsub_es e (hsub_w e he)).1⟩
  have hcomm_w : ∀ e ∉ pathEdges x y, ∀ e' ∈ swapWord x y,
      step d l e * step d l e' = step d l e' * step d l e := by
    intro e he e' he'
    have he1 : e.1 ∉ coordPathVerts x y := fun h => he (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
    have he2 : e.1 + eVecT d (l + 3) e.2 ∉ coordPathVerts x y := fun h => he (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
    have he'1 := (hsub_es e' (hsub_w e' he')).1
    have he'2 := (hsub_es e' (hsub_w e' he')).2
    rw [step_eq_swap, step_eq_swap]
    have h11 : e.1 ≠ e'.1 := fun h => he1 (h ▸ he'1)
    have h12 : e.1 ≠ e'.1 + eVecT d (l + 3) e'.2 := fun h => he1 (h ▸ he'2)
    have h21 : e.1 + eVecT d (l + 3) e.2 ≠ e'.1 := fun h => he2 (h ▸ he'1)
    have h22 : e.1 + eVecT d (l + 3) e.2 ≠ e'.1 + eVecT d (l + 3) e'.2 := fun h => he2 (h ▸ he'2)
    apply Equiv.ext; intro z
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hcard_pE : (pathEdges x y).card ≤ 4 * d ^ 2 * torusDist d (l + 3) x y := by
    let S_v := (coordPathVerts x y).toFinset
    have hsub_u : pathEdges x y ⊆ S_v.biUnion (fun v =>
        (univ : Finset (Fin d)).image (fun j => (v, j)) ∪
        (univ : Finset (Fin d)).image (fun j => (v - eVecT d (l + 3) j, j))) := by
      intro e he
      rcases (mem_filter.mp he).2 with h1 | h2
      · exact mem_biUnion.mpr ⟨e.1, List.mem_toFinset.mpr h1, mem_union_left _ (mem_image.mpr ⟨e.2, mem_univ _, rfl⟩)⟩
      · refine mem_biUnion.mpr ⟨e.1 + eVecT d (l + 3) e.2, List.mem_toFinset.mpr h2,
          mem_union_right _ (mem_image.mpr ⟨e.2, mem_univ _, ?_⟩)⟩
        ext <;> simp
    have hle1 : (pathEdges x y).card ≤ S_v.card * (2 * d) := by
      calc (pathEdges x y).card
          ≤ ∑ v ∈ S_v, ((univ : Finset (Fin d)).image (fun j => (v, j)) ∪
              (univ : Finset (Fin d)).image (fun j => (v - eVecT d (l + 3) j, j))).card :=
            (card_le_card hsub_u).trans card_biUnion_le
        _ ≤ ∑ _v ∈ S_v, (2 * d) := by
            apply Finset.sum_le_sum; intro v _
            have h1 := card_union_le ((univ : Finset (Fin d)).image (fun j => (v, j)))
              ((univ : Finset (Fin d)).image (fun j => (v - eVecT d (l + 3) j, j)))
            have h2 : ((univ : Finset (Fin d)).image (fun j => (v, j))).card ≤ d :=
              card_image_le.trans (by simp)
            have h3 : ((univ : Finset (Fin d)).image (fun j => (v - eVecT d (l + 3) j, j))).card ≤ d :=
              card_image_le.trans (by simp)
            omega
        _ = S_v.card * (2 * d) := by rw [Finset.sum_const, smul_eq_mul]
    have hSv_le : S_v.card ≤ 2 * d * torusDist d (l + 3) x y := by
      have h1 : S_v.card ≤ (coordPathEdges x y).length + 1 := by
        rw [← hlen1]; exact List.toFinset_card_le _
      have hdR : 1 ≤ d * torusDist d (l + 3) x y := Nat.mul_pos hd1 hR_pos
      calc S_v.card ≤ (coordPathEdges x y).length + 1 := h1
        _ ≤ d * torusDist d (l + 3) x y + d * torusDist d (l + 3) x y := Nat.add_le_add hL_le hdR
        _ = 2 * d * torusDist d (l + 3) x y := by ring
    calc (pathEdges x y).card ≤ S_v.card * (2 * d) := hle1
      _ ≤ (2 * d * torusDist d (l + 3) x y) * (2 * d) := Nat.mul_le_mul_right (2 * d) hSv_le
      _ = 4 * d ^ 2 * torusDist d (l + 3) x y := by ring
  have hlen_w_le : (swapWord x y).length ≤ 2 * d * torusDist d (l + 3) x y := by
    calc (swapWord x y).length = 2 * (coordPathEdges x y).length - 1 := hlen_w
      _ ≤ 2 * (coordPathEdges x y).length := Nat.sub_le _ _
      _ ≤ 2 * (d * torusDist d (l + 3) x y) := Nat.mul_le_mul_left 2 hL_le
      _ = 2 * d * torusDist d (l + 3) x y := by ring
  refine ⟨by omega, hlen_w_le, hprod_w, hin_pE, hcomm_w, hcard_pE⟩

private lemma stepAlongCoord_trans {d l : ℕ} (z x : X d l) (j : Fin d) (s : ℤ) :
    stepAlongCoord (x + z) j s =
      ((stepAlongCoord x j s).1.map (fun v => v + z), (stepAlongCoord x j s).2.map (transEdge z)) := by
  unfold stepAlongCoord; split_ifs
  · ext1 <;> (simp only [List.map_map]; apply List.map_congr_left; intro t _; simp [transEdge]; abel)
  · ext1 <;> (simp only [List.map_map]; apply List.map_congr_left; intro t _; simp [transEdge]; abel)

private lemma buildCoordPathAux_trans {d l : ℕ} (z : X d l) :
    ∀ (m : ℕ) (hm : m ≤ d) (cur target : X d l),
    buildCoordPathAux m hm (cur + z) (target + z) =
      ((buildCoordPathAux m hm cur target).1.map (fun v => v + z),
       (buildCoordPathAux m hm cur target).2.map (transEdge z)) := by
  intro m; induction m with
  | zero => intro _ cur _; simp [buildCoordPathAux]
  | succ m' ih =>
    intro hm cur target
    simp only [buildCoordPathAux]
    have hdiff : (target + z) ⟨m', hm⟩ - (cur + z) ⟨m', hm⟩ = target ⟨m', hm⟩ - cur ⟨m', hm⟩ := by
      simp only [Pi.add_apply]; ring
    rw [hdiff, stepAlongCoord_trans]
    have hnxt : cur + z + (liftZMod (l + 3) (target ⟨m', hm⟩ - cur ⟨m', hm⟩) : ZMod (l + 3)) •
        eVecT d (l + 3) ⟨m', hm⟩ =
        (cur + (liftZMod (l + 3) (target ⟨m', hm⟩ - cur ⟨m', hm⟩) : ZMod (l + 3)) •
          eVecT d (l + 3) ⟨m', hm⟩) + z := by abel
    rw [hnxt, ih]
    simp only [List.map_append]

lemma swapWord_trans {d l : ℕ} (z x y : X d l) :
    swapWord (x + z) (y + z) = (swapWord x y).map (transEdge z) := by
  unfold swapWord coordPathEdges
  rw [buildCoordPathAux_trans z d le_rfl x y]
  simp only [List.map_append, List.map_reverse, List.map_dropLast]

lemma pathEdges_trans {d l : ℕ} (z x y : X d l) :
    pathEdges (x + z) (y + z) = (pathEdges x y).image (transEdge z) := by
  ext e
  unfold pathEdges coordPathVerts
  rw [buildCoordPathAux_trans z d le_rfl x y]
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro (h1 | h2)
    · rcases List.mem_map.mp h1 with ⟨v, hv, hev⟩
      refine ⟨(e.1 - z, e.2), Or.inl ?_, by simp [transEdge]⟩
      have : e.1 - z = v := by rw [← hev, add_sub_cancel_right]
      rwa [this]
    · rcases List.mem_map.mp h2 with ⟨v, hv, hev⟩
      refine ⟨(e.1 - z, e.2), Or.inr ?_, by simp [transEdge]⟩
      have : e.1 - z + eVecT d (l + 3) e.2 = v := by
        have h1' : e.1 + eVecT d (l + 3) e.2 - z = v := by rw [← hev, add_sub_cancel_right]
        rw [← h1']; abel
      rwa [this]
  · rintro ⟨e', he', rfl⟩
    rcases he' with h1 | h2
    · left; exact List.mem_map.mpr ⟨e'.1, h1, rfl⟩
    · right; refine List.mem_map.mpr ⟨e'.1 + eVecT d (l + 3) e'.2, h2, ?_⟩; simp [transEdge]; abel

end CoordinatePaths

/-! ## Section 4: Directed First-Hit Arc Predicate and Path-Insertion Comparison -/

section FirstHitComparison

/-- Exact directed first-hit predicate matching `Conjectures.EdgePublic.TothEarlyWindowSharpCovariance`. -/
def hasFirstHit (d l : ℕ) (σ : Equiv.Perm (X d l)) (x y : X d l) (n m : ℕ) : Prop :=
  ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ Nat.iterate (σ : X d l → X d l) k x = y ∧
    ∀ j : ℕ, 0 < j → j < k → Nat.iterate (σ : X d l → X d l) j x ≠ y

/-- When `x = y`, `hasFirstHit` for `1 ≤ n` is equivalent to `n ≤ len d l σ x ≤ m`. -/
theorem hasFirstHit_self_iff {d l : ℕ} (σ : Equiv.Perm (X d l)) (x : X d l) {n m : ℕ} (hn : 1 ≤ n) :
    hasFirstHit d l σ x x n m ↔ n ≤ len d l σ x ∧ len d l σ x ≤ m := by
  obtain ⟨hpos, _, hiter, hmin⟩ := len_spec d l σ x
  constructor
  · rintro ⟨k, hnk, hkm, hk_eq, hk_min⟩
    have hk_eq_len : k = len d l σ x := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin k (by omega) hlt hk_eq
      · exact hk_min (len d l σ x) hpos hgt hiter
    omega
  · rintro ⟨hn_le, hle_m⟩
    exact ⟨len d l σ x, hn_le, hle_m, hiter, hmin⟩

/-- When `x ≠ y`, if `hasFirstHit d l σ x y n m` (with `1 ≤ n`), then in `σ * Equiv.swap x y`,
the cycle length of `y` lies in `[n, m]`! -/
theorem len_mul_swap_of_hasFirstHit {d l : ℕ} (σ : Equiv.Perm (X d l)) {x y : X d l} (hxy : x ≠ y)
    {n m : ℕ} (hn : 1 ≤ n) (h : hasFirstHit d l σ x y n m) :
    n ≤ len d l (σ * Equiv.swap x y) y ∧ len d l (σ * Equiv.swap x y) y ≤ m := by
  rcases h with ⟨k, hnk, hkm, hk_eq, hk_min⟩
  set τ := σ * Equiv.swap x y
  have hiter_eq : ∀ t : ℕ, 1 ≤ t → t ≤ k → (τ : X d l → X d l)^[t] y = (σ : X d l → X d l)^[t] x := by
    intro t ht1 htk
    induction t with
    | zero => omega
    | succ t' ih =>
      by_cases ht0 : t' = 0
      · subst ht0; simp [τ]
      · have ht'1 : 1 ≤ t' := by omega
        have ht'lt : t' < k := by omega
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih ht'1 ht'lt.le]
        have hney : (σ : X d l → X d l)^[t'] x ≠ y := hk_min t' ht'1 ht'lt
        have hnex : (σ : X d l → X d l)^[t'] x ≠ x := by
          intro hfx
          have hsub : (σ : X d l → X d l)^[k - t'] x = y := by
            have hd : k = (k - t') + t' := by omega
            rw [hd, Function.iterate_add_apply, hfx] at hk_eq
            exact hk_eq
          exact hk_min (k - t') (by omega) (by omega) hsub
        simp [τ, Equiv.swap_apply_of_ne_of_ne hnex hney]
  have hlen_eq : len d l τ y = k := by
    obtain ⟨hpos, _, hit, hmin⟩ := len_spec d l τ y
    have hhit_k : (τ : X d l → X d l)^[k] y = y := by rw [hiter_eq k (by omega) le_rfl, hk_eq]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hiter_eq (len d l τ y) hpos hlt.le
      rw [hit] at this
      exact hk_min (len d l τ y) hpos hlt this.symm
    · exact hmin k (by omega) hgt hhit_k
  omega

open Classical in
/-- Path-insertion comparison bound for `x ≠ y` (`R = torusDist x y`, `k = (swapWord x y).length ≤ 2 d R`):
`P(hasFirstHit x y n m) ≤ 4 d² R u + (k! / u^k) * P(n ≤ len y ≤ m)` for all `0 < u < β`! -/
theorem prob_firstHit_le_cycleWindow {d l n m : ℕ} (hn : 1 ≤ n)
    {β u : ℝ} (hu0 : 0 < u) (huβ : u ≤ β) {x y : X d l} (hxy : x ≠ y) :
    let R := torusDist d (l + 3) x y
    let k := (swapWord x y).length
    avg d l β (fun σ => if hasFirstHit d l σ x y n m then (1 : ℝ) else 0) ≤
      4 * (d : ℝ) ^ 2 * (R : ℝ) * u +
      ((k.factorial : ℝ) / u ^ k) *
        avg d l β (fun σ => if n ≤ len d l σ y ∧ len d l σ y ≤ m then (1 : ℝ) else 0) := by
  dsimp only
  set S := pathEdges x y
  set w := swapWord x y
  set k := w.length
  obtain ⟨_, _, hprod_w, hin_S, hcomm_w, hcard_S⟩ := swapWord_spec hxy
  let g_cy (σ₁ : Equiv.Perm (X d l)) : ℝ :=
    avg d l (β - u) (fun σ₂ => if n ≤ len d l (σ₂ * σ₁) y ∧ len d l (σ₂ * σ₁) y ≤ m then (1 : ℝ) else 0)
  let g_fh (σ₁ : Equiv.Perm (X d l)) : ℝ :=
    avg d l (β - u) (fun σ₂ => if hasFirstHit d l (σ₂ * σ₁) x y n m then (1 : ℝ) else 0)
  have hg_fh_le1 : ∀ σ₁, g_fh σ₁ ≤ 1 := fun σ₁ => by
    calc g_fh σ₁ ≤ avg d l (β - u) (fun _ => 1) :=
          avg_mono d l (β - u) (by linarith) _ _ (fun _ => by split_ifs <;> norm_num)
      _ = 1 := avg_const d l (β - u) 1
  have hg_fh_nn : ∀ σ₁, 0 ≤ g_fh σ₁ := fun σ₁ =>
    avg_nonneg d l (by linarith) (fun _ => by split_ifs <;> norm_num)
  have hg_cy_nn : ∀ σ₁, 0 ≤ g_cy σ₁ := fun σ₁ =>
    avg_nonneg d l (by linarith) (fun _ => by split_ifs <;> norm_num)
  have hg_cy_le1 : ∀ σ₁, g_cy σ₁ ≤ 1 := fun σ₁ => by
    calc g_cy σ₁ ≤ avg d l (β - u) (fun _ => 1) :=
          avg_mono d l (β - u) (by linarith) _ _ (fun _ => by split_ifs <;> norm_num)
      _ = 1 := avg_const d l (β - u) 1
  have hfh_le_cy : ∀ σ₁, g_fh σ₁ ≤ g_cy (σ₁ * Equiv.swap x y) := fun σ₁ => by
    apply avg_mono d l (β - u) (by linarith)
    intro σ₂
    by_cases hf : hasFirstHit d l (σ₂ * σ₁) x y n m
    · have hlen := len_mul_swap_of_hasFirstHit (σ₂ * σ₁) hxy hn hf
      rw [mul_assoc] at hlen
      rw [if_pos hf, if_pos hlen]
    · rw [if_neg hf]; split_ifs <;> norm_num
  have hβ_eq : u + (β - u) = β := by ring
  rw [← hβ_eq,
      avg_split_left d l hu0.le (by linarith : 0 ≤ β - u)
        (fun σ => if hasFirstHit d l σ x y n m then (1 : ℝ) else 0),
      avg_split_left d l hu0.le (by linarith : 0 ≤ β - u)
        (fun σ => if n ≤ len d l σ y ∧ len d l σ y ≤ m then (1 : ℝ) else 0)]
  change avg d l u g_fh ≤ 4 * (d : ℝ) ^ 2 * (torusDist d (l + 3) x y : ℝ) * u +
    ((k.factorial : ℝ) / u ^ k) * avg d l u g_cy
  rw [avg_eq_seqAvg]
  have hsplit_ev : seqAvg d l u (fun r e => g_fh (net d l r e)) ≤
      seqAvg d l u (fun r e => if subseqIn S r e = [] then (0 : ℝ) else 1) +
      seqAvg d l u (fun r e => if subseqIn S r e = [] then g_cy (net d l r e * (w.map (step d l)).prod) else 0) := by
    rw [← seqAvg_add d l u (B := 1) (by norm_num)
      (fun _ _ => by split_ifs <;> norm_num)
      (fun r e => by split_ifs; rw [abs_of_nonneg (hg_cy_nn _)]; exact hg_cy_le1 _; norm_num)]
    apply seqAvg_le_seqAvg d l hu0.le (B := 2) (by norm_num)
      (fun r e => by rw [abs_of_nonneg (hg_fh_nn _)]; linarith [hg_fh_le1 (net d l r e)])
      (fun r e => by
        split_ifs
        · rw [zero_add, abs_of_nonneg (hg_cy_nn _)]; linarith [hg_cy_le1 (net d l r e * (w.map (step d l)).prod)]
        · rw [add_zero]; norm_num)
    intro r e
    by_cases hav : subseqIn S r e = []
    · rw [if_pos hav, if_pos hav, zero_add, hprod_w]; exact hfh_le_cy (net d l r e)
    · rw [if_neg hav, if_neg hav, add_zero]; exact hg_fh_le1 (net d l r e)
  have hpart1 : seqAvg d l u (fun r e => if subseqIn S r e = [] then (0 : ℝ) else 1) ≤
      4 * (d : ℝ) ^ 2 * (torusDist d (l + 3) x y : ℝ) * u := by
    have h1 := seqAvg_not_avoid_le S hu0.le
    have h2 : (S.card : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (torusDist d (l + 3) x y : ℝ) := by exact_mod_cast hcard_S
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hu0.le)
  have hins := seqAvg_word_insert S w hin_S hcomm_w hu0.le g_cy
  have hpart2 : seqAvg d l u (fun r e => if subseqIn S r e = [] then g_cy (net d l r e * (w.map (step d l)).prod) else 0) ≤
      ((k.factorial : ℝ) / u ^ k) * avg d l u g_cy := by
    have hfac_pos : 0 < u ^ k / (k.factorial : ℝ) := div_pos (pow_pos hu0 k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
    have hinv : seqAvg d l u (fun r e => if subseqIn S r e = [] then g_cy (net d l r e * (w.map (step d l)).prod) else 0) =
        ((k.factorial : ℝ) / u ^ k) * seqAvg d l u (fun r e => if subseqIn S r e = w then g_cy (net d l r e) else 0) := by
      rw [hins, ← mul_assoc]
      have h1 : (k.factorial : ℝ) / u ^ k * (u ^ k / (k.factorial : ℝ)) = 1 := by
        field_simp [(pow_pos hu0 k).ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      rw [h1, one_mul]
    rw [hinv, avg_eq_seqAvg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply seqAvg_le_seqAvg d l hu0.le (B := 1) (by norm_num)
      (fun r e => by split_ifs; rw [abs_of_nonneg (hg_cy_nn _)]; exact hg_cy_le1 _; norm_num)
      (fun r e => by rw [abs_of_nonneg (hg_cy_nn _)]; exact hg_cy_le1 _)
    intro r e; split_ifs; exact le_rfl; exact hg_cy_nn _
  exact hsplit_ev.trans (add_le_add hpart1 hpart2)

end FirstHitComparison

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
