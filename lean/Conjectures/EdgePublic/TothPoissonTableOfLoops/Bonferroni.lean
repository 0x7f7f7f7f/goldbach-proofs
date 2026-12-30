import Mathlib

/-!
# Section 8.3: Multivariate Poisson Calculus and Bonferroni Total Variation Bound

Purely combinatorial and elementary analytic lemmas (zero stochastic process machinery):
1. Multivariate independent Poisson weights `poisVec rate k = ∏ i, e^{-rate i} (rate i)^(k i) / (k i)!`,
   summability to `1`, factorial moments, Markov tail bound, and Poisson rate-perturbation TV bound
   `|Pois(r₂)(S) - Pois(r₁)(S)| ≤ ∑ i, (r₂ i - r₁ i)` for `0 ≤ r₁ i ≤ r₂ i`.
2. Bonferroni inclusion-exclusion `|1_{n = 0} - ∑_{j=0}^h (-1)^j C(n, j)| ≤ C(n, h + 1)`.
3. Exact multinomial color-histogram identity relating `1_{N = k}` (`∑ i, k i = s`) to sums of
   ordered distinct color-tuple counts `ordCount N c = ∏ i, descFact (N i) (hist c i)`.
4. Master Bonferroni TV bound (`bonferroni_tv_bound`) comparing the distribution of any
   `Fin m → ℕ`-valued random vector `N` against `poisVec rate` uniformly in `m` and `S`!
-/

namespace TothPTL

open Classical

noncomputable section

/-! ## Section 1: Univariate and multivariate Poisson weights -/

def pois1 (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

def poisVec {m : ℕ} (rate : Fin m → ℝ) (k : Fin m → ℕ) : ℝ :=
  ∏ i : Fin m, pois1 (rate i) (k i)

lemma pois1_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ pois1 lam k := by
  unfold pois1; positivity

lemma poisVec_nonneg {m : ℕ} {rate : Fin m → ℝ} (hr : ∀ i, 0 ≤ rate i) (k : Fin m → ℕ) :
    0 ≤ poisVec rate k :=
  Finset.prod_nonneg fun i _ => pois1_nonneg (hr i) (k i)

lemma hasSum_pois1 (lam : ℝ) : HasSum (pois1 lam) 1 := by
  have hexp0 : HasSum (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp lam
  have hmul := hexp0.mul_left (Real.exp (-lam))
  have h1 : Real.exp (-lam) * Real.exp lam = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  refine hmul.congr_fun fun k => ?_
  unfold pois1
  ring

lemma summable_pois1 (lam : ℝ) : Summable (pois1 lam) :=
  (hasSum_pois1 lam).summable

lemma tsum_pois1 (lam : ℝ) : (∑' k : ℕ, pois1 lam k) = 1 :=
  (hasSum_pois1 lam).tsum_eq

lemma pois1_le_one {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : pois1 lam k ≤ 1 := by
  rw [← tsum_pois1 lam]
  exact (summable_pois1 lam).le_tsum k (fun j _ => pois1_nonneg hlam j)

lemma hasSum_poisVec : ∀ {m : ℕ} (rate : Fin m → ℝ), (∀ i, 0 ≤ rate i) →
    HasSum (poisVec rate) 1 := by
  intro m
  induction m with
  | zero =>
    intro rate _
    have h1 : poisVec rate = fun _ => 1 := funext fun _ => by simp [poisVec]
    rw [h1]
    have h0 := hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] at h0
    exact h0
  | succ m ih =>
    intro rate hr
    let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun k => (k 0, fun i => k i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun k => by funext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun p => by ext <;> simp }
    have h1 : HasSum (pois1 (rate 0)) 1 := hasSum_pois1 (rate 0)
    have h2 : HasSum (poisVec (fun i : Fin m => rate i.succ)) 1 := ih _ (fun i => hr i.succ)
    have hprod : HasSum (fun p : ℕ × (Fin m → ℕ) =>
        pois1 (rate 0) p.1 * poisVec (fun i : Fin m => rate i.succ) p.2) (1 * 1) :=
      HasSum.mul h1 h2
        (h1.summable.mul_of_nonneg h2.summable (pois1_nonneg (hr 0)) (poisVec_nonneg (fun i => hr i.succ)))
    rw [one_mul] at hprod
    have hcomp := (e.hasSum_iff).mpr hprod
    refine hcomp.congr_fun fun k => ?_
    simp [poisVec, Fin.prod_univ_succ, e]

lemma summable_poisVec {m : ℕ} {rate : Fin m → ℝ} (hr : ∀ i, 0 ≤ rate i) :
    Summable (poisVec rate) :=
  (hasSum_poisVec rate hr).summable

lemma tsum_poisVec {m : ℕ} {rate : Fin m → ℝ} (hr : ∀ i, 0 ≤ rate i) :
    (∑' k : Fin m → ℕ, poisVec rate k) = 1 :=
  (hasSum_poisVec rate hr).tsum_eq

/-- Poisson convolution in 1D: `pois1 (a + b) k = ∑_{j ≤ k} pois1 a j * pois1 b (k - j)`. -/
lemma pois1_add (a b : ℝ) (k : ℕ) :
    pois1 (a + b) k = ∑ j ∈ Finset.range (k + 1), pois1 a j * pois1 b (k - j) := by
  unfold pois1
  rw [add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hexp : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hf1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hf2 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  have hc : (k.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjk).ne'
  rw [← hchoose]
  field_simp [hf1, hf2, hc]

/-- Multivariate Poisson convolution as a `tsum` over `v : Fin m → ℕ` and `u : Fin m → ℕ`. -/
lemma poisVec_add {m : ℕ} (a b : Fin m → ℝ) (k : Fin m → ℕ) :
    poisVec (fun i => a i + b i) k =
      ∑ u ∈ Fintype.piFinset (fun i : Fin m => Finset.range (k i + 1)),
        poisVec a u * poisVec b (fun i => k i - u i) := by
  unfold poisVec
  simp_rw [pois1_add]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib]

/-- **Poisson rate-perturbation total variation bound**:
for `0 ≤ r₁ i ≤ r₂ i` and ANY `S : Set (Fin m → ℕ)`,
`|∑'_{k : S} poisVec r₂ k - ∑'_{k : S} poisVec r₁ k| ≤ ∑ i, (r₂ i - r₁ i)`. -/
theorem poisVec_tv_sub_le {m : ℕ} {r₁ r₂ : Fin m → ℝ}
    (hr₁ : ∀ i, 0 ≤ r₁ i) (hle : ∀ i, r₁ i ≤ r₂ i) (S : Set (Fin m → ℕ)) :
    |(∑' k : S, poisVec r₂ k.1) - (∑' k : S, poisVec r₁ k.1)| ≤
      ∑ i : Fin m, (r₂ i - r₁ i) := by
  let δ : Fin m → ℝ := fun i => r₂ i - r₁ i
  have hδ : ∀ i, 0 ≤ δ i := fun i => sub_nonneg.mpr (hle i)
  have hr₂ : ∀ i, 0 ≤ r₂ i := fun i => (hr₁ i).trans (hle i)
  have hr₂_eq : r₂ = fun i => r₁ i + δ i := funext fun i => by simp [δ]
  -- Write both sums using `tsum_subtype` and expand via product of `poisVec r₁` and `poisVec δ`!
  let F : (Fin m → ℕ) × (Fin m → ℕ) → ℝ := fun uv =>
    if uv.1 + uv.2 ∈ S then poisVec r₁ uv.1 * poisVec δ uv.2 else 0
  have hF_nn : ∀ uv, 0 ≤ F uv := fun uv => by
    dsimp only [F]; split_ifs
    · exact mul_nonneg (poisVec_nonneg hr₁ uv.1) (poisVec_nonneg hδ uv.2)
    · exact le_rfl
  have hprod_sum : Summable (fun uv : (Fin m → ℕ) × (Fin m → ℕ) => poisVec r₁ uv.1 * poisVec δ uv.2) :=
    (summable_poisVec hr₁).mul_of_nonneg (summable_poisVec hδ) (poisVec_nonneg hr₁) (poisVec_nonneg hδ)
  have hF_sum : Summable F :=
    hprod_sum.of_nonneg_of_le hF_nn fun uv => by
      dsimp only [F]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (poisVec_nonneg hr₁ uv.1) (poisVec_nonneg hδ uv.2)
  -- Show `∑' k : S, poisVec r₂ k.1 = ∑' uv, F uv` by summing over fibers `uv.1 + uv.2 = k`!
  have hQ_eq : (∑' k : S, poisVec r₂ k.1) = ∑' uv : (Fin m → ℕ) × (Fin m → ℕ), F uv := by
    rw [tsum_subtype S (poisVec r₂)]
    let eFib : (Σ k : Fin m → ℕ, {p : (Fin m → ℕ) × (Fin m → ℕ) // p.1 + p.2 = k}) ≃
        (Fin m → ℕ) × (Fin m → ℕ) :=
      Equiv.sigmaFiberEquiv (fun p : (Fin m → ℕ) × (Fin m → ℕ) => p.1 + p.2)
    have hF_sig : Summable (fun s => F (eFib s)) := (eFib.summable_iff).mpr hF_sum
    have hfib : (∑' uv : (Fin m → ℕ) × (Fin m → ℕ), F uv) =
        ∑' k : Fin m → ℕ, ∑' uv : {p : (Fin m → ℕ) × (Fin m → ℕ) // p.1 + p.2 = k}, F uv.1 := by
      rw [← Equiv.tsum_eq eFib,
        Summable.tsum_sigma' (fun k => hF_sig.comp_injective sigma_mk_injective) hF_sig]
      rfl
    rw [hfib]
    refine tsum_congr fun k => ?_
    let box := Fintype.piFinset (fun i : Fin m => Finset.range (k i + 1))
    let emb : box ≃ {p : (Fin m → ℕ) × (Fin m → ℕ) // p.1 + p.2 = k} :=
      { toFun := fun u => ⟨(u.1, fun i => k i - u.1 i), funext fun i => by
          have hi : u.1 i < k i + 1 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp u.2) i)
          simp only [Pi.add_apply]; omega⟩
        invFun := fun p => ⟨p.1.1, Fintype.mem_piFinset.mpr fun i => by
          have hi := congrFun p.2 i
          simp only [Pi.add_apply] at hi
          exact Finset.mem_range.mpr (by omega)⟩
        left_inv := fun u => Subtype.ext rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl (funext fun i => by
          dsimp only
          have hi := congrFun p.2 i; simp only [Pi.add_apply] at hi; omega)) }
    rw [← Equiv.tsum_eq emb, tsum_fintype]
    simp only [F, emb, Equiv.coe_fn_mk, Set.indicator_apply]
    have hadd : ∀ u : box, u.1 + (fun i => k i - u.1 i) = k := fun u => funext fun i => by
      have hi : u.1 i < k i + 1 := Finset.mem_range.mp ((Fintype.mem_piFinset.mp u.2) i)
      simp only [Pi.add_apply]; omega
    simp_rw [hadd]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte, hr₂_eq, poisVec_add]
      exact (Finset.sum_coe_sort box (fun u => poisVec r₁ u * poisVec δ (fun i => k i - u i))).symm
    · simp [hk]
  -- Swap `∑' uv, F uv = ∑' v, poisVec δ v * (∑' u, if u + v ∈ S then poisVec r₁ u else 0)`!
  let g : (Fin m → ℕ) → ℝ := fun v => ∑' u : Fin m → ℕ, if u + v ∈ S then poisVec r₁ u else 0
  have hg_bounds : ∀ v, 0 ≤ g v ∧ g v ≤ 1 := fun v => by
    constructor
    · exact tsum_nonneg fun u => by split_ifs; exact poisVec_nonneg hr₁ u; exact le_rfl
    · rw [← tsum_poisVec hr₁]
      refine Summable.tsum_le_tsum (fun u => ?_)
        ((summable_poisVec hr₁).of_nonneg_of_le (fun u => by split_ifs; exact poisVec_nonneg hr₁ u; exact le_rfl)
          (fun u => by split_ifs; exact le_rfl; exact poisVec_nonneg hr₁ u))
        (summable_poisVec hr₁)
      split_ifs
      · exact le_rfl
      · exact poisVec_nonneg hr₁ u
  have hg0 : g 0 = ∑' k : S, poisVec r₁ k.1 := by
    rw [tsum_subtype S (poisVec r₁)]
    refine tsum_congr fun u => by simp [Set.indicator_apply]
  have hQ_swap : (∑' k : S, poisVec r₂ k.1) = ∑' v : Fin m → ℕ, poisVec δ v * g v := by
    rw [hQ_eq, Summable.tsum_prod' hF_sum (fun u => hF_sum.comp_injective (Prod.mk_right_injective u)),
      Summable.tsum_comm hF_sum.prod_symm]
    refine tsum_congr fun v => ?_
    dsimp only [g, F]
    rw [← tsum_mul_left]
    refine tsum_congr fun u => by split_ifs <;> ring
  have hsum_pg : Summable (fun v : Fin m → ℕ => poisVec δ v * g v) :=
    (summable_poisVec hδ).of_nonneg_of_le (fun v => mul_nonneg (poisVec_nonneg hδ v) (hg_bounds v).1)
      (fun v => mul_le_of_le_one_right (poisVec_nonneg hδ v) (hg_bounds v).2)
  let nzSet : Set (Fin m → ℕ) := {v : Fin m → ℕ | v ≠ 0}
  have hQ_split : (∑' k : S, poisVec r₂ k.1) =
      poisVec δ 0 * g 0 + ∑' v : nzSet, poisVec δ v.1 * g v.1 := by
    rw [hQ_swap]
    have h1 := Summable.tsum_eq_add_tsum_ite (b := (0 : Fin m → ℕ)) hsum_pg
    rw [h1]
    congr 1
    rw [tsum_subtype nzSet (fun v => poisVec δ v * g v)]
    refine tsum_congr fun v => by by_cases hv : v = 0 <;> simp [nzSet, hv]
  have h1_split : (1 : ℝ) = poisVec δ 0 + ∑' v : nzSet, poisVec δ v.1 := by
    rw [← tsum_poisVec hδ]
    have h1 := Summable.tsum_eq_add_tsum_ite (b := (0 : Fin m → ℕ)) (summable_poisVec hδ)
    rw [h1]
    congr 1
    rw [tsum_subtype nzSet (poisVec δ)]
    refine tsum_congr fun v => by by_cases hv : v = 0 <;> simp [nzSet, hv]
  have htail_nn : 0 ≤ ∑' v : nzSet, poisVec δ v.1 * g v.1 :=
    tsum_nonneg fun v => mul_nonneg (poisVec_nonneg hδ v.1) (hg_bounds v.1).1
  have htail_le : (∑' v : nzSet, poisVec δ v.1 * g v.1) ≤ 1 - poisVec δ 0 := by
    have hle' : (∑' v : nzSet, poisVec δ v.1 * g v.1) ≤
        ∑' v : nzSet, poisVec δ v.1 :=
      Summable.tsum_le_tsum (fun v => mul_le_of_le_one_right (poisVec_nonneg hδ v.1) (hg_bounds v.1).2)
        (hsum_pg.subtype _) ((summable_poisVec hδ).subtype _)
    linarith [h1_split]
  have h1_sub_p0 : 1 - poisVec δ 0 ≤ ∑ i : Fin m, δ i := by
    have hp0 : poisVec δ 0 = Real.exp (-(∑ i : Fin m, δ i)) := by
      unfold poisVec pois1
      simp only [Pi.zero_apply, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    rw [hp0]
    linarith [Real.add_one_le_exp (-(∑ i : Fin m, δ i))]
  have hdiff_le : |(∑' k : S, poisVec r₂ k.1) - (∑' k : S, poisVec r₁ k.1)| ≤ 1 - poisVec δ 0 := by
    rw [hQ_split, ← hg0, abs_le]
    have ⟨hg0_nn, hg0_le⟩ := hg_bounds 0
    have hp0_nn : 0 ≤ 1 - poisVec δ 0 := by
      have : 0 ≤ ∑' v : nzSet, poisVec δ v.1 := tsum_nonneg fun v => poisVec_nonneg hδ v.1
      linarith [h1_split]
    have hmul_le : (1 - poisVec δ 0) * g 0 ≤ 1 - poisVec δ 0 := mul_le_of_le_one_right hp0_nn hg0_le
    have hmul_nn : 0 ≤ (1 - poisVec δ 0) * g 0 := mul_nonneg hp0_nn hg0_nn
    constructor <;> linarith
  exact hdiff_le.trans h1_sub_p0

/-! ## Section 2: Descending factorials and Poisson factorial moments -/

def descFact (n r : ℕ) : ℕ := r.factorial * n.choose r

lemma descFact_zero (n : ℕ) : descFact n 0 = 1 := by simp [descFact]

lemma descFact_self (n : ℕ) : descFact n n = n.factorial := by simp [descFact]

lemma descFact_eq_zero_of_lt {n r : ℕ} (h : n < r) : descFact n r = 0 := by
  simp [descFact, Nat.choose_eq_zero_of_lt h]

lemma descFact_succ (n r : ℕ) : descFact n (r + 1) = descFact n r * (n - r) := by
  unfold descFact
  by_cases h : r ≤ n
  · have h1 := Nat.choose_succ_right_eq n r
    rw [Nat.factorial_succ]
    -- `n.choose (r + 1) * (r + 1) = n.choose r * (n - r)`
    calc (r + 1) * r.factorial * n.choose (r + 1)
        = r.factorial * (n.choose (r + 1) * (r + 1)) := by ring
      _ = r.factorial * (n.choose r * (n - r)) := by rw [h1]
      _ = r.factorial * n.choose r * (n - r) := by ring
  · have h1 : n < r + 1 := by omega
    have h2 : n < r := by omega
    simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

lemma descFact_add_div_factorial (n r : ℕ) :
    (descFact (n + r) r : ℝ) / ((n + r).factorial : ℝ) = 1 / (n.factorial : ℝ) := by
  unfold descFact
  have h1 : ((n + r).choose r : ℝ) * (r.factorial : ℝ) * (n.factorial : ℝ) = ((n + r).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show r ≤ n + r by omega)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hc : ((n + r).choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [Nat.cast_mul, ← h1]
  field_simp [hfn, hfr, hc]

lemma hasSum_descFact_pois1 {lam : ℝ} (hlam : 0 ≤ lam) (r : ℕ) :
    HasSum (fun n : ℕ => (descFact n r : ℝ) * pois1 lam n) (lam ^ r) := by
  have hshift : HasSum (fun n : ℕ => (descFact (n + r) r : ℝ) * pois1 lam (n + r)) (lam ^ r) := by
    have h1 := (hasSum_pois1 lam).mul_left (lam ^ r)
    rw [mul_one] at h1
    refine h1.congr_fun fun n => ?_
    unfold pois1
    have hdiv := descFact_add_div_factorial n r
    rw [pow_add]
    calc (descFact (n + r) r : ℝ) * (Real.exp (-lam) * (lam ^ n * lam ^ r) / ((n + r).factorial : ℝ))
        = Real.exp (-lam) * (lam ^ n * lam ^ r) * ((descFact (n + r) r : ℝ) / ((n + r).factorial : ℝ)) := by ring
      _ = Real.exp (-lam) * (lam ^ n * lam ^ r) * (1 / (n.factorial : ℝ)) := by rw [hdiv]
      _ = lam ^ r * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) := by ring
  have hzero : ∑ i ∈ Finset.range r, (descFact i r : ℝ) * pois1 lam i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [descFact_eq_zero_of_lt (Finset.mem_range.mp hi)]
  have hres := (hasSum_nat_add_iff (f := fun n : ℕ => (descFact n r : ℝ) * pois1 lam n) r).mp hshift
  rw [hzero, add_zero] at hres
  exact hres

/-- Color histogram of a tuple `c : Fin p → Fin m`. -/
def colorHist {m p : ℕ} (c : Fin p → Fin m) : Fin m → ℕ :=
  fun i => (Finset.univ.filter (fun a : Fin p => c a = i)).card

lemma sum_colorHist {m p : ℕ} (c : Fin p → Fin m) :
    (∑ i : Fin m, colorHist c i) = p := by
  unfold colorHist
  rw [← Finset.card_biUnion (fun i _ j _ hij =>
    Finset.disjoint_filter.mpr fun a _ h1 h2 => hij (h1.symm.trans h2))]
  have hunion : Finset.univ.biUnion (fun i : Fin m => Finset.univ.filter (fun a : Fin p => c a = i)) = Finset.univ := by
    ext a; simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- Ordered distinct color-tuple count `∏ i, descFact (N i) (colorHist c i)`. -/
def ordCount {m p : ℕ} (N : Fin m → ℕ) (c : Fin p → Fin m) : ℕ :=
  ∏ i : Fin m, descFact (N i) (colorHist c i)

lemma prod_pow_colorHist {m p : ℕ} (rate : Fin m → ℝ) (c : Fin p → Fin m) :
    (∏ i : Fin m, (rate i) ^ (colorHist c i)) = ∏ a : Fin p, rate (c a) := by
  have hpart : (∏ a : Fin p, rate (c a)) =
      ∏ i : Fin m, ∏ a ∈ Finset.univ.filter (fun a : Fin p => c a = i), rate (c a) := by
    rw [← Finset.prod_biUnion (fun i _ j _ hij =>
      Finset.disjoint_filter.mpr fun a _ h1 h2 => hij (h1.symm.trans h2))]
    congr 1; ext a; simp
  rw [hpart]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc (rate i) ^ colorHist c i
      = ∏ _a ∈ Finset.univ.filter (fun a : Fin p => c a = i), rate i := by
        rw [Finset.prod_const]; rfl
    _ = ∏ a ∈ Finset.univ.filter (fun a : Fin p => c a = i), rate (c a) :=
        Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

lemma hasSum_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a * b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf0 hg0)

lemma hasSum_comp_equiv {α β : Type*} {f : β → ℝ} {a : ℝ} (e : α ≃ β) (hf : HasSum f a) :
    HasSum (fun x => f (e x)) a :=
  (e.hasSum_iff (f := f)).mpr hf

lemma hasSum_fin_prod : ∀ {m : ℕ} (f : Fin m → ℕ → ℝ) (a : Fin m → ℝ),
    (∀ i, HasSum (f i) (a i)) → (∀ i n, 0 ≤ f i n) →
    HasSum (fun N : Fin m → ℕ => ∏ i : Fin m, f i (N i)) (∏ i : Fin m, a i) := by
  intro m
  induction m with
  | zero =>
    intro f a _ _
    have h1 : (fun N : Fin 0 → ℕ => ∏ i : Fin 0, f i (N i)) = fun _ => 1 := by
      funext N; simp
    rw [h1, Finset.prod_eq_one (fun i _ => Fin.elim0 i)]
    have h0 := hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul] at h0
    exact h0
  | succ m ih =>
    intro f a hf hnn
    let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun k => (k 0, fun i => k i.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun k => by funext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun q => by ext <;> simp }
    have h0 : HasSum (f 0) (a 0) := hf 0
    have h1 : HasSum (fun N : Fin m → ℕ => ∏ i : Fin m, f i.succ (N i)) (∏ i : Fin m, a i.succ) :=
      ih (fun i => f i.succ) (fun i => a i.succ) (fun i => hf i.succ) (fun i => hnn i.succ)
    have hnn1 : ∀ N : Fin m → ℕ, 0 ≤ ∏ i : Fin m, f i.succ (N i) := fun N =>
      Finset.prod_nonneg fun i _ => hnn i.succ (N i)
    have hprod := hasSum_mul_nonneg h0 h1 (hnn 0) hnn1
    rw [← Fin.prod_univ_succ a] at hprod
    have hcomp := hasSum_comp_equiv e hprod
    refine hcomp.congr_fun fun N => ?_
    exact Fin.prod_univ_succ (fun i : Fin (m + 1) => f i (N i))

/-! Clean general factorial moment for `poisVec` indexed by any `r : Fin m → ℕ`. -/
lemma hasSum_prod_descFact_poisVec {m : ℕ} {rate : Fin m → ℝ} (hr : ∀ i, 0 ≤ rate i)
    (r : Fin m → ℕ) :
    HasSum (fun N : Fin m → ℕ => (∏ i : Fin m, (descFact (N i) (r i) : ℝ)) * poisVec rate N)
      (∏ i : Fin m, (rate i) ^ (r i)) := by
  have h := hasSum_fin_prod
    (fun i n => (descFact n (r i) : ℝ) * pois1 (rate i) n)
    (fun i => (rate i) ^ (r i))
    (fun i => hasSum_descFact_pois1 (hr i) (r i))
    (fun i n => mul_nonneg (Nat.cast_nonneg _) (pois1_nonneg (hr i) n))
  exact h.congr_fun fun N => Finset.prod_mul_distrib.symm

lemma hasSum_ordCount_poisVec' {m p : ℕ} {rate : Fin m → ℝ} (hr : ∀ i, 0 ≤ rate i)
    (c : Fin p → Fin m) :
    HasSum (fun N : Fin m → ℕ => (ordCount N c : ℝ) * poisVec rate N)
      (∏ a : Fin p, rate (c a)) := by
  rw [← prod_pow_colorHist]
  simpa [ordCount, Nat.cast_prod] using hasSum_prod_descFact_poisVec hr (colorHist c)

/-- Markov tail bound for the total count `∑ i, k i > M` under `poisVec rate`. -/
lemma poisVec_total_tail_le {m : ℕ} {rate : Fin m → ℝ} (hr : ∀ i, 0 ≤ rate i) (M : ℕ) :
    (∑' k : ({k : Fin m → ℕ | M < ∑ i : Fin m, k i} : Set (Fin m → ℕ)), poisVec rate k.1) ≤
      (∑ i : Fin m, rate i) / ((M + 1 : ℕ) : ℝ) := by
  have h1 : ∀ i : Fin m, HasSum (fun k : Fin m → ℕ => (k i : ℝ) * poisVec rate k) (rate i) := by
    intro i
    let r : Fin m → ℕ := fun j => if j = i then 1 else 0
    have hr_sum := hasSum_prod_descFact_poisVec hr r
    have hprod_eq : (∏ j : Fin m, (rate j) ^ (r j)) = rate i := by
      rw [Finset.prod_eq_single i (fun j _ hne => by simp [r, hne]) (fun h => absurd (Finset.mem_univ i) h)]
      simp [r]
    rw [hprod_eq] at hr_sum
    refine hr_sum.congr_fun fun k => ?_
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hne => by simp [r, hne, descFact_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp [r, descFact]
  have hsum_tot : HasSum (fun k : Fin m → ℕ => ((∑ i : Fin m, k i : ℕ) : ℝ) * poisVec rate k)
      (∑ i : Fin m, rate i) := by
    have h := hasSum_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => h1 i)
    refine h.congr_fun fun k => by simp [Finset.sum_mul]
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  rw [le_div_iff₀ hMpos, mul_comm, ← tsum_mul_left]
  rw [← hsum_tot.tsum_eq]
  rw [tsum_subtype {k : Fin m → ℕ | M < ∑ i : Fin m, k i} (fun k => ((M + 1 : ℕ) : ℝ) * poisVec rate k)]
  refine Summable.tsum_le_tsum (fun k => ?_)
    (((summable_poisVec hr).mul_left _).indicator _) hsum_tot.summable
  rw [Set.indicator_apply]
  split_ifs with hk
  · have hgt : M < ∑ i : Fin m, k i := hk
    refine mul_le_mul_of_nonneg_right ?_ (poisVec_nonneg hr k)
    exact_mod_cast (show M + 1 ≤ ∑ i : Fin m, k i by omega)
  · exact mul_nonneg (Nat.cast_nonneg _) (poisVec_nonneg hr k)

/-! ## Section 3: Bonferroni inclusion-exclusion and multinomial histogram identity -/

/-- Exact alternating binomial sum for `m + 1`: `∑_{j=0}^h (-1)^j C(m+1, j) = (-1)^h C(m, h)`. -/
lemma alt_sum_choose_succ (m h : ℕ) :
    (∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) * ((m + 1).choose j : ℝ)) =
      ((-1 : ℝ) ^ h) * (m.choose h : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- **Bonferroni inequality**: `|1_{n = 0} - ∑_{j=0}^h (-1)^j C(n, j)| ≤ C(n, h + 1)`. -/
lemma bonferroni_zero (n h : ℕ) :
    |(if n = 0 then (1 : ℝ) else 0) -
      ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) * (n.choose j : ℝ)| ≤
      (n.choose (h + 1) : ℝ) := by
  cases n with
  | zero =>
    have hsum : (∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) * ((0 : ℕ).choose j : ℝ)) = 1 := by
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Nat.choose_zero_succ, hj, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)])
        (fun h0 => absurd (Finset.mem_range.mpr (Nat.succ_pos h)) h0)]
      simp
    simp [hsum]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, alt_sum_choose_succ, abs_neg, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    rw [Nat.choose_succ_succ, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) (m.choose (h + 1))]

/-- Extending a color tuple `c₁ : Fin s → Fin m` by `c₂ : Fin j → Fin m` sums `ordCount` to
`ordCount N c₁ * descFact (∑ i, N i - s) j`. -/
lemma sum_ordCount_append {m s : ℕ} (N : Fin m → ℕ) (c₁ : Fin s → Fin m) :
    ∀ j : ℕ,
      (∑ c₂ : Fin j → Fin m, ordCount N (Fin.append c₁ c₂)) =
        ordCount N c₁ * descFact ((∑ i : Fin m, N i) - s) j := by
  intro j
  induction j with
  | zero =>
    have heq : ∀ c₂ : Fin 0 → Fin m, colorHist (Fin.append c₁ c₂) = colorHist c₁ := fun c₂ => by
      funext i; unfold colorHist
      let e0 : Fin (s + 0) ≃ Fin s := finCongr (Nat.add_zero s)
      have hval : ∀ a : Fin (s + 0), Fin.append c₁ c₂ a = c₁ (e0 a) := fun a => by
        have ha : a = Fin.castAdd 0 (e0 a) := Fin.ext rfl
        conv_lhs => rw [ha]
        exact Fin.append_left c₁ c₂ (e0 a)
      refine Finset.card_bij (fun a _ => e0 a) (fun a ha => ?_)
        (fun _ _ _ _ h => e0.injective h) (fun b hb => ⟨e0.symm b, ?_, by simp⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hval a]; exact (Finset.mem_filter.mp ha).2
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hval (e0.symm b), Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2
    have huniq : (Finset.univ : Finset (Fin 0 → Fin m)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [huniq, Finset.sum_singleton, descFact_zero, mul_one]
    unfold ordCount; rw [heq]
  | succ j ih =>
    let e : (Fin (j + 1) → Fin m) ≃ (Fin j → Fin m) × Fin m :=
      { toFun := fun f => (fun a => f a.castSucc, f (Fin.last j))
        invFun := fun p => Fin.snoc (α := fun _ => Fin m) p.1 p.2
        left_inv := fun f => by funext a; exact Fin.lastCases (by simp) (fun b => by simp) a
        right_inv := fun p => Prod.ext (funext fun a => by simp) (by simp) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ c₂ : Fin j → Fin m,
        (∑ i0 : Fin m, ordCount N (Fin.append c₁ (Fin.snoc (α := fun _ => Fin m) c₂ i0))) =
          ordCount N (Fin.append c₁ c₂) * ((∑ i : Fin m, N i) - s - j) := by
      intro c₂
      let h := colorHist (Fin.append c₁ c₂)
      have hh_sum : (∑ i : Fin m, h i) = s + j := sum_colorHist (Fin.append c₁ c₂)
      have hhist_snoc : ∀ i0 : Fin m, colorHist (Fin.append c₁ (Fin.snoc (α := fun _ => Fin m) c₂ i0)) =
          Function.update h i0 (h i0 + 1) := by
        intro i0; funext i
        unfold colorHist h
        let eFin : Fin (s + (j + 1)) ≃ Fin (s + j + 1) := finCongr (by omega)
        have hval_eq : ∀ a : Fin (s + (j + 1)),
            Fin.snoc (α := fun _ => Fin m) (Fin.append c₁ c₂) i0 (eFin a) =
              Fin.append c₁ (Fin.snoc (α := fun _ => Fin m) c₂ i0) a := fun a => by
          refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
          · rw [Fin.append_left]
            have heq : eFin (Fin.castAdd (j + 1) a1) = (Fin.castAdd j a1).castSucc :=
              Fin.ext (by simp [eFin])
            rw [heq, Fin.snoc_castSucc, Fin.append_left]
          · rw [Fin.append_right]
            refine Fin.lastCases ?_ (fun b => ?_) a2
            · rw [Fin.snoc_last]
              have heq : eFin (Fin.natAdd s (Fin.last j)) = Fin.last (s + j) :=
                Fin.ext (by simp [eFin])
              rw [heq, Fin.snoc_last]
            · rw [Fin.snoc_castSucc]
              have heq : eFin (Fin.natAdd s b.castSucc) = (Fin.natAdd s b).castSucc :=
                Fin.ext (by simp [eFin])
              rw [heq, Fin.snoc_castSucc, Fin.append_right]
        have hcard : (Finset.univ.filter (fun a : Fin (s + (j + 1)) =>
              Fin.append c₁ (Fin.snoc (α := fun _ => Fin m) c₂ i0) a = i)).card =
            (Finset.univ.filter (fun a : Fin (s + j + 1) =>
              Fin.snoc (α := fun _ => Fin m) (Fin.append c₁ c₂) i0 a = i)).card := by
          refine Finset.card_bij (fun a _ => eFin a) (fun a ha => ?_)
            (fun _ _ _ _ h => eFin.injective h) (fun b hb => ⟨eFin.symm b, ?_, by simp⟩)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hval_eq a]; exact (Finset.mem_filter.mp ha).2
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hval_eq (eFin.symm b), Equiv.apply_symm_apply]
            exact (Finset.mem_filter.mp hb).2
        rw [hcard]
        let S0 := Finset.univ.filter (fun a : Fin (s + j) => Fin.append c₁ c₂ a = i)
        have hsplit : Finset.univ.filter (fun a : Fin (s + j + 1) =>
              Fin.snoc (α := fun _ => Fin m) (Fin.append c₁ c₂) i0 a = i) =
            S0.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ ∪
              if i0 = i then {Fin.last (s + j)} else ∅ := by
          ext a
          refine Fin.lastCases ?_ (fun b => ?_) a
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last,
              Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
            have hnot : ¬ ∃ x ∈ S0, x.castSucc = Fin.last (s + j) := by
              rintro ⟨x, _, hx⟩; exact (Fin.castSucc_lt_last x).ne hx
            simp only [hnot, false_or]
            split_ifs with h <;> simp [h]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc,
              Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, S0]
            have hnot : b.castSucc ∉ (if i0 = i then ({Fin.last (s + j)} : Finset _) else ∅) := by
              split_ifs <;> simp [(Fin.castSucc_lt_last b).ne]
            simp only [hnot, or_false]
            constructor
            · intro hb; exact ⟨b, hb, rfl⟩
            · rintro ⟨x, hx, hxb⟩
              have := Fin.castSucc_injective _ hxb; subst this
              exact hx
        rw [hsplit, Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro a ha
          obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
          split_ifs <;> simp [(Fin.castSucc_lt_last b).ne]), Finset.card_map]
        by_cases hi : i = i0
        · subst hi; simp [S0, colorHist]
        · have hne : i0 ≠ i := Ne.symm hi
          simp [S0, colorHist, Function.update, hi, hne]
      have hterm : ∀ i0 : Fin m, ordCount N (Fin.append c₁ (Fin.snoc (α := fun _ => Fin m) c₂ i0)) =
          ordCount N (Fin.append c₁ c₂) * (N i0 - h i0) := by
        intro i0
        unfold ordCount
        rw [hhist_snoc i0]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
          ← Finset.mul_prod_erase _ (fun i => descFact (N i) (h i)) (Finset.mem_univ i0)]
        have hrest : ∏ i ∈ Finset.univ.erase i0, descFact (N i) (Function.update h i0 (h i0 + 1) i) =
            ∏ i ∈ Finset.univ.erase i0, descFact (N i) (h i) :=
          Finset.prod_congr rfl fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1]
        rw [hrest, Function.update_self, descFact_succ]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      by_cases hle : ∀ i : Fin m, h i ≤ N i
      · congr 1
        have hsub : (∑ i : Fin m, (N i - h i)) + (∑ i : Fin m, h i) = ∑ i : Fin m, N i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
        omega
      · push Not at hle
        obtain ⟨i1, hi1⟩ := hle
        have hzero : ordCount N (Fin.append c₁ c₂) = 0 := by
          unfold ordCount
          exact Finset.prod_eq_zero (Finset.mem_univ i1) (descFact_eq_zero_of_lt hi1)
        rw [hzero, zero_mul, zero_mul]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    simp_rw [hinner, ← Finset.sum_mul, ih, mul_assoc, descFact_succ]

/-- Multinomial histogram count: `#{c : Fin s → Fin m | colorHist c = k} * ∏ i, (k i)! = s!`. -/
lemma card_colorHist_eq {m : ℕ} : ∀ (s : ℕ) (k : Fin m → ℕ), (∑ i : Fin m, k i) = s →
    (Finset.univ.filter (fun c : Fin s → Fin m => colorHist c = k)).card * (∏ i : Fin m, (k i).factorial) =
      s.factorial := by
  intro s
  induction s with
  | zero =>
    intro k hk
    have hk0 : ∀ i, k i = 0 := fun i => (Finset.sum_eq_zero_iff.mp hk) i (Finset.mem_univ i)
    have hfilt : Finset.univ.filter (fun c : Fin 0 → Fin m => colorHist c = k) = {Fin.elim0} := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim _ _
      · rintro rfl; funext i; simp [colorHist, hk0 i]
    rw [hfilt, Finset.card_singleton, one_mul]
    simp [hk0]
  | succ s ih =>
    intro k hk
    have hsnoc_hist : ∀ (c : Fin s → Fin m) (i0 : Fin m),
        colorHist (Fin.snoc (α := fun _ => Fin m) c i0) = Function.update (colorHist c) i0 (colorHist c i0 + 1) := by
      intro c i0; funext i; unfold colorHist
      let S0 := Finset.univ.filter (fun a : Fin s => c a = i)
      have hsplit : Finset.univ.filter (fun a : Fin (s + 1) => Fin.snoc (α := fun _ => Fin m) c i0 a = i) =
          S0.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ ∪
            if i0 = i then {Fin.last s} else ∅ := by
        ext a
        refine Fin.lastCases ?_ (fun b => ?_) a
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          have hnot : ¬ ∃ x ∈ S0, x.castSucc = Fin.last s := by
            rintro ⟨x, _, hx⟩; exact (Fin.castSucc_lt_last x).ne hx
          simp only [hnot, false_or]
          split_ifs with h <;> simp [h]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, S0]
          have hnot : b.castSucc ∉ (if i0 = i then ({Fin.last s} : Finset _) else ∅) := by
            split_ifs <;> simp [(Fin.castSucc_lt_last b).ne]
          simp only [hnot, or_false]
          constructor
          · intro hb; exact ⟨b, hb, rfl⟩
          · rintro ⟨x, hx, hxb⟩
            have := Fin.castSucc_injective _ hxb; subst this
            exact hx
      rw [hsplit, Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro a ha
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
        split_ifs <;> simp [(Fin.castSucc_lt_last b).ne]), Finset.card_map]
      by_cases hi : i = i0
      · subst hi; simp [S0]
      · have hne : i0 ≠ i := Ne.symm hi
        simp [S0, Function.update, hi, hne]
    -- Partition the filtered set by the last color `i0 : Fin m`!
    have hcard_split : (Finset.univ.filter (fun c : Fin (s + 1) → Fin m => colorHist c = k)).card =
        ∑ i0 : Fin m, if 0 < k i0 then
          (Finset.univ.filter (fun c : Fin s → Fin m =>
            colorHist c = Function.update k i0 (k i0 - 1))).card
        else 0 := by
      have h1 : (Finset.univ.filter (fun c : Fin (s + 1) → Fin m => colorHist c = k)).card =
          ∑ i0 : Fin m, (Finset.univ.filter (fun c : Fin (s + 1) → Fin m =>
            colorHist c = k ∧ c (Fin.last s) = i0)).card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij =>
          Finset.disjoint_filter.mpr fun c _ h1 h2 => hij (h1.2.symm.trans h2.2))]
        congr 1; ext c; simp
      rw [h1]
      refine Finset.sum_congr rfl fun i0 _ => ?_
      split_ifs with hpos
      · refine Finset.card_bij (fun c _ => fun a : Fin s => c a.castSucc) (fun c hc => ?_)
          (fun c1 hc1 c2 hc2 heq => ?_)
          (fun c' hc' => ⟨Fin.snoc (α := fun _ => Fin m) c' i0, ?_, by funext a; simp⟩)
        · have ⟨hck, hlast⟩ := (Finset.mem_filter.mp hc).2
          have hceq : c = Fin.snoc (α := fun _ => Fin m) (fun a : Fin s => c a.castSucc) i0 := by
            funext a; refine Fin.lastCases (by simp [hlast]) (fun b => by simp) a
          rw [hceq, hsnoc_hist] at hck
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => ?_⟩
          have hi := congrFun hck i
          by_cases h : i = i0
          · subst h; simp only [Function.update_self] at hi ⊢; omega
          · simp only [Function.update, h] at hi ⊢; exact hi
        · funext a
          refine Fin.lastCases ?_ (fun b => congrFun heq b) a
          rw [(Finset.mem_filter.mp hc1).2.2, (Finset.mem_filter.mp hc2).2.2]
        · have hc'eq := (Finset.mem_filter.mp hc').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp⟩
          rw [hsnoc_hist, hc'eq]
          funext i
          by_cases h : i = i0
          · subst h
            have hki : k i - 1 + 1 = k i := by omega
            simp only [Function.update_self]; exact hki
          · simp [Function.update, h]
      · have h0 : k i0 = 0 := by omega
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ ⟨hck, hlast⟩
        have hmem : Fin.last s ∈ Finset.univ.filter (fun a : Fin (s + 1) => c a = i0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
        have hpos' : 0 < colorHist c i0 := Finset.card_pos.mpr ⟨Fin.last s, hmem⟩
        rw [hck, h0] at hpos'; omega
    rw [hcard_split, Finset.sum_mul]
    have hterm : ∀ i0 : Fin m,
        (if 0 < k i0 then
          (Finset.univ.filter (fun c : Fin s → Fin m =>
            colorHist c = Function.update k i0 (k i0 - 1))).card
        else 0) * (∏ i : Fin m, (k i).factorial) = k i0 * s.factorial := by
      intro i0
      split_ifs with hpos
      · let k' := Function.update k i0 (k i0 - 1)
        have hk'_sum : (∑ i : Fin m, k' i) = s := by
          have h1 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i0)
          have h2 := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ i0)
          have hrest : ∑ i ∈ Finset.univ.erase i0, k' i = ∑ i ∈ Finset.univ.erase i0, k i :=
            Finset.sum_congr rfl fun i hi => by simp [k', (Finset.mem_erase.mp hi).1]
          rw [hrest] at h2
          have hk'0 : k' i0 = k i0 - 1 := Function.update_self i0 (k i0 - 1) k
          rw [hk'0] at h2
          omega
        have hprod : (∏ i : Fin m, (k i).factorial) = k i0 * (∏ i : Fin m, (k' i).factorial) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase _ (fun i => (k' i).factorial) (Finset.mem_univ i0)]
          have hrest : ∏ i ∈ Finset.univ.erase i0, (k' i).factorial =
              ∏ i ∈ Finset.univ.erase i0, (k i).factorial :=
            Finset.prod_congr rfl fun i hi => by simp [k', (Finset.mem_erase.mp hi).1]
          rw [hrest]
          simp only [k', Function.update_self]
          have hfac : (k i0).factorial = k i0 * (k i0 - 1).factorial := by
            cases hki : k i0 with
            | zero => omega
            | succ n => simp [Nat.factorial_succ]
          rw [hfac]; ring
        rw [hprod]
        calc (Finset.univ.filter (fun c : Fin s → Fin m => colorHist c = k')).card *
              (k i0 * ∏ i : Fin m, (k' i).factorial)
            = k i0 * ((Finset.univ.filter (fun c : Fin s → Fin m => colorHist c = k')).card *
                ∏ i : Fin m, (k' i).factorial) := by ring
          _ = k i0 * s.factorial := by rw [ih k' hk'_sum]
      · have h0 : k i0 = 0 := by omega
        simp [h0]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hk, Nat.factorial_succ]

/-- Exact multinomial sum identity for a single count vector `N : Fin m → ℕ` and target `k` with `∑ k = s`. -/
lemma sum_ordCount_prefix_hist_eq {m s j : ℕ} (N : Fin m → ℕ) (k : Fin m → ℕ)
    (hk : (∑ i : Fin m, k i) = s) :
    (∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
        colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), (ordCount N c : ℝ)) /
      ((s.factorial : ℝ) * (j.factorial : ℝ)) =
      (∏ i : Fin m, ((N i).choose (k i) : ℝ)) * ((((∑ i : Fin m, N i) - s).choose j) : ℝ) := by
  let e : (Fin (s + j) → Fin m) ≃ (Fin s → Fin m) × (Fin j → Fin m) :=
    { toFun := fun c => (fun a => c (Fin.castAdd j a), fun b => c (Fin.natAdd s b))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun c => by
        funext a
        refine Fin.addCases (fun b => ?_) (fun b => ?_) a
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun p => Prod.ext
        (funext fun a => by simp [Fin.append_left])
        (funext fun b => by simp [Fin.append_right]) }
  have hsum_nat : (∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
        colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), ordCount N c) =
      (Finset.univ.filter (fun c₁ : Fin s → Fin m => colorHist c₁ = k)).card *
        ((∏ i : Fin m, descFact (N i) (k i)) * descFact ((∑ i : Fin m, N i) - s) j) := by
    have hbij : (∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
          colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), ordCount N c) =
        ∑ c₁ ∈ Finset.univ.filter (fun c₁ : Fin s → Fin m => colorHist c₁ = k),
          ∑ c₂ : Fin j → Fin m, ordCount N (Fin.append c₁ c₂) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun c _ => e c) (fun c hc => ?_)
        (fun _ _ _ _ h => e.injective h) (fun p hp => ⟨e.symm p, ?_, by simp⟩)
        (fun c _ => by simp only [show Fin.append (e c).1 (e c).2 = c from e.left_inv c])
      · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩,
          Finset.mem_univ _⟩
      · have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hpeq : (fun a : Fin s => (e.symm p) (Fin.castAdd j a)) = p.1 := funext fun a => by
          simp [e, Fin.append_left]
        rw [hpeq]; exact hp1
    rw [hbij]
    have hcongr : ∀ c₁ ∈ Finset.univ.filter (fun c₁ : Fin s → Fin m => colorHist c₁ = k),
        (∑ c₂ : Fin j → Fin m, ordCount N (Fin.append c₁ c₂)) =
          (∏ i : Fin m, descFact (N i) (k i)) * descFact ((∑ i : Fin m, N i) - s) j := fun c₁ hc₁ => by
      rw [sum_ordCount_append N c₁ j]
      unfold ordCount
      rw [(Finset.mem_filter.mp hc₁).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hcast : (∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
        colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), (ordCount N c : ℝ)) =
      ((Finset.univ.filter (fun c₁ : Fin s → Fin m => colorHist c₁ = k)).card : ℝ) *
        ((∏ i : Fin m, (descFact (N i) (k i) : ℝ)) * (descFact ((∑ i : Fin m, N i) - s) j : ℝ)) := by
    rw [← Nat.cast_sum, hsum_nat]
    push_cast; rfl
  rw [hcast]
  have hcard_k : ((Finset.univ.filter (fun c₁ : Fin s → Fin m => colorHist c₁ = k)).card : ℝ) *
      (∏ i : Fin m, ((k i).factorial : ℝ)) = (s.factorial : ℝ) := by
    exact_mod_cast card_colorHist_eq s k hk
  have hdesc_prod : (∏ i : Fin m, (descFact (N i) (k i) : ℝ)) =
      (∏ i : Fin m, ((k i).factorial : ℝ)) * (∏ i : Fin m, ((N i).choose (k i) : ℝ)) := by
    unfold descFact; simp_rw [Nat.cast_mul, Finset.prod_mul_distrib]
  have hdesc_j : (descFact ((∑ i : Fin m, N i) - s) j : ℝ) =
      (j.factorial : ℝ) * (((∑ i : Fin m, N i) - s).choose j : ℝ) := by
    unfold descFact; push_cast; rfl
  have hfs : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hdesc_prod, hdesc_j]
  have hnum : ((Finset.univ.filter (fun c₁ : Fin s → Fin m => colorHist c₁ = k)).card : ℝ) *
      ((∏ i : Fin m, ((k i).factorial : ℝ)) * (∏ i : Fin m, ((N i).choose (k i) : ℝ)) *
        ((j.factorial : ℝ) * (((∑ i : Fin m, N i) - s).choose j : ℝ))) =
      ((s.factorial : ℝ) * (j.factorial : ℝ)) *
        ((∏ i : Fin m, ((N i).choose (k i) : ℝ)) * (((∑ i : Fin m, N i) - s).choose j : ℝ)) := by
    calc _ = (((Finset.univ.filter (fun c₁ : Fin s → Fin m => colorHist c₁ = k)).card : ℝ) *
              (∏ i : Fin m, ((k i).factorial : ℝ))) * (j.factorial : ℝ) *
              ((∏ i : Fin m, ((N i).choose (k i) : ℝ)) * (((∑ i : Fin m, N i) - s).choose j : ℝ)) := by ring
      _ = _ := by rw [hcard_k]
  rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero hfs hfj)]

/-- Pointwise Bonferroni approximation for `1_{N = k}` (`∑ i, k i = s`). -/
lemma indicator_eq_bonferroni {m s h : ℕ} (N k : Fin m → ℕ) (hk : (∑ i : Fin m, k i) = s) :
    |(if N = k then (1 : ℝ) else 0) -
      ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
        ((∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
            colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), (ordCount N c : ℝ)) /
          ((s.factorial : ℝ) * (j.factorial : ℝ)))| ≤
      (∑ c ∈ Finset.univ.filter (fun c : Fin (s + (h + 1)) → Fin m =>
          colorHist (fun a : Fin s => c (Fin.castAdd (h + 1) a)) = k), (ordCount N c : ℝ)) /
        ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := by
  simp_rw [sum_ordCount_prefix_hist_eq N k hk]
  have hfac : ∀ j : ℕ, ((-1 : ℝ) ^ j) * ((∏ i : Fin m, ((N i).choose (k i) : ℝ)) *
      (((∑ i : Fin m, N i) - s).choose j : ℝ)) =
      (∏ i : Fin m, ((N i).choose (k i) : ℝ)) * (((-1 : ℝ) ^ j) * (((∑ i : Fin m, N i) - s).choose j : ℝ)) :=
    fun j => by ring
  simp_rw [hfac, ← Finset.mul_sum]
  have hind : (if N = k then (1 : ℝ) else 0) =
      (∏ i : Fin m, ((N i).choose (k i) : ℝ)) * (if (∑ i : Fin m, N i) - s = 0 then (1 : ℝ) else 0) := by
    by_cases hNk : N = k
    · subst hNk; simp [hk]
    · simp only [hNk, ↓reduceIte]
      by_cases hle : ∀ i : Fin m, k i ≤ N i
      · have hgt : s < ∑ i : Fin m, N i := by
          have hne : ∃ i, k i < N i := by
            by_contra hall; push Not at hall
            exact hNk (funext fun i => le_antisymm (hall i) (hle i))
          obtain ⟨i0, hi0⟩ := hne
          rw [← hk]
          exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, Finset.mem_univ i0, hi0⟩
        have hnz : (∑ i : Fin m, N i) - s ≠ 0 := by omega
        simp [hnz]
      · push Not at hle
        obtain ⟨i0, hi0⟩ := hle
        have hzero : (∏ i : Fin m, ((N i).choose (k i) : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [Nat.choose_eq_zero_of_lt hi0])
        rw [hzero, zero_mul]
  rw [hind, ← mul_sub, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bonferroni_zero ((∑ i : Fin m, N i) - s) h)
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-! ## Section 4: Master Bonferroni Total Variation Bound -/

/-- Total factorial moment sum `∑ c : Fin p → Fin m, ∏ a, rate (c a) = (∑ i, rate i) ^ p`. -/
lemma sum_prod_rate_eq_pow {m p : ℕ} (rate : Fin m → ℝ) :
    (∑ c : Fin p → Fin m, ∏ a : Fin p, rate (c a)) = (∑ i : Fin m, rate i) ^ p := by
  rw [← Fintype.prod_sum (fun (_ : Fin p) (i : Fin m) => rate i)]
  simp

/-- Finite set of all `k : Fin m → ℕ` with total sum `∑ i, k i = s`. -/
def simplexFinset (m s : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (s + 1))).filter (fun k => (∑ i : Fin m, k i) = s)

lemma mem_simplexFinset {m s : ℕ} {k : Fin m → ℕ} :
    k ∈ simplexFinset m s ↔ (∑ i : Fin m, k i) = s := by
  unfold simplexFinset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨fun i => ?_, h⟩
    have : k i ≤ ∑ j : Fin m, k j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Pointwise Bonferroni bound for a single histogram `k ∈ simplexFinset m s`. -/
lemma bonferroni_point_bound {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {m : ℕ} (N : Ω → Fin m → ℕ)
    (hNm : Measurable N) (rate : Fin m → ℝ) (hr : ∀ i, 0 ≤ rate i) (s h : ℕ)
    (hint : ∀ j ≤ h + 1, ∀ c : Fin (s + j) → Fin m,
      MeasureTheory.Integrable (fun ω => (ordCount (N ω) c : ℝ)) μ)
    (k : Fin m → ℕ) (hks : (∑ i : Fin m, k i) = s) :
    let μReal : ∀ (p : ℕ), (Fin p → Fin m) → ℝ := fun p c => ∫ ω, (ordCount (N ω) c : ℝ) ∂μ
    let μPois : ∀ (p : ℕ), (Fin p → Fin m) → ℝ := fun p c => ∏ a : Fin p, rate (c a)
    |(μ {ω | N ω = k}).toReal - poisVec rate k| ≤
      (∑ j ∈ Finset.range (h + 1),
        (∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
            colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), |μReal (s + j) c - μPois (s + j) c|) /
          ((s.factorial : ℝ) * (j.factorial : ℝ))) +
      ((∑ c ∈ Finset.univ.filter (fun c : Fin (s + (h + 1)) → Fin m =>
          colorHist (fun a : Fin s => c (Fin.castAdd (h + 1) a)) = k), μReal (s + (h + 1)) c) +
        (∑ c ∈ Finset.univ.filter (fun c : Fin (s + (h + 1)) → Fin m =>
          colorHist (fun a : Fin s => c (Fin.castAdd (h + 1) a)) = k), μPois (s + (h + 1)) c)) /
        ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := by
  intro μReal μPois
  let Fk : ∀ j : ℕ, Finset (Fin (s + j) → Fin m) := fun j =>
    Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
      colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k)
  let Sreal : ℝ := ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
    ((∑ c ∈ Fk j, μReal (s + j) c) / ((s.factorial : ℝ) * (j.factorial : ℝ)))
  let Spois : ℝ := ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
    ((∑ c ∈ Fk j, μPois (s + j) c) / ((s.factorial : ℝ) * (j.factorial : ℝ)))
  have hreal_bonf : |(μ {ω | N ω = k}).toReal - Sreal| ≤
      (∑ c ∈ Fk (h + 1), μReal (s + (h + 1)) c) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := by
    have hprob_eq : (μ {ω | N ω = k}).toReal = ∫ ω, (if N ω = k then (1 : ℝ) else 0) ∂μ := by
      have hm : MeasurableSet {ω | N ω = k} := hNm (MeasurableSet.singleton k)
      have hind : (fun ω => if N ω = k then (1 : ℝ) else 0) = ({ω | N ω = k}).indicator (fun _ => (1 : ℝ)) := by
        funext ω; simp [Set.indicator_apply]
      rw [hind, MeasureTheory.integral_indicator_const _ hm]; simp [MeasureTheory.Measure.real_def]
    have hSreal_eq : Sreal = ∫ ω, (∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
        ((∑ c ∈ Fk j, (ordCount (N ω) c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))) ∂μ := by
      rw [MeasureTheory.integral_finsetSum _ (fun j hj => by
        have hjle : j ≤ h + 1 := by have := Finset.mem_range.mp hj; omega
        exact ((MeasureTheory.integrable_finsetSum _ fun c _ => hint j hjle c).div_const _).const_mul _)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ h + 1 := by have := Finset.mem_range.mp hj; omega
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div,
        MeasureTheory.integral_finsetSum _ (fun c _ => hint j hjle c)]
    have hrem_eq : (∑ c ∈ Fk (h + 1), μReal (s + (h + 1)) c) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) =
        ∫ ω, ((∑ c ∈ Fk (h + 1), (ordCount (N ω) c : ℝ)) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ))) ∂μ := by
      rw [MeasureTheory.integral_div,
        MeasureTheory.integral_finsetSum _ (fun c _ => hint (h + 1) le_rfl c)]
    have hint1 : MeasureTheory.Integrable (fun ω => if N ω = k then (1 : ℝ) else 0) μ := by
      have hind : (fun ω => if N ω = k then (1 : ℝ) else 0) = ({ω | N ω = k}).indicator (fun _ => (1 : ℝ)) := by
        funext ω; simp [Set.indicator_apply]
      rw [hind]; exact (MeasureTheory.integrable_const _).indicator (hNm (MeasurableSet.singleton k))
    have hint2 : MeasureTheory.Integrable (fun ω => ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
        ((∑ c ∈ Fk j, (ordCount (N ω) c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))) μ :=
      MeasureTheory.integrable_finsetSum _ fun j hj => by
        have hjle : j ≤ h + 1 := by have := Finset.mem_range.mp hj; omega
        exact ((MeasureTheory.integrable_finsetSum _ fun c _ => hint j hjle c).div_const _).const_mul _
    have hint3 : MeasureTheory.Integrable (fun ω => (∑ c ∈ Fk (h + 1), (ordCount (N ω) c : ℝ)) /
        ((s.factorial : ℝ) * ((h + 1).factorial : ℝ))) μ :=
      (MeasureTheory.integrable_finsetSum _ fun c _ => hint (h + 1) le_rfl c).div_const _
    rw [hprob_eq, hSreal_eq, hrem_eq, ← MeasureTheory.integral_sub hint1 hint2]
    have hpt_ω : ∀ ω : Ω,
        |(if N ω = k then (1 : ℝ) else 0) -
          ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
            ((∑ c ∈ Fk j, (ordCount (N ω) c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))| ≤
        (∑ c ∈ Fk (h + 1), (ordCount (N ω) c : ℝ)) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := fun ω =>
      indicator_eq_bonferroni (N ω) k hks
    have hnorm_le : |∫ ω, ((if N ω = k then (1 : ℝ) else 0) -
          ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
            ((∑ c ∈ Fk j, (ordCount (N ω) c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))) ∂μ| ≤
        ∫ ω, |(if N ω = k then (1 : ℝ) else 0) -
          ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
            ((∑ c ∈ Fk j, (ordCount (N ω) c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))| ∂μ := by
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (f := fun ω => (if N ω = k then (1 : ℝ) else 0) -
          ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
            ((∑ c ∈ Fk j, (ordCount (N ω) c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))) (μ := μ)
    exact hnorm_le.trans (MeasureTheory.integral_mono (hint1.sub hint2).abs hint3 hpt_ω)
  have hpois_bonf : |poisVec rate k - Spois| ≤
      (∑ c ∈ Fk (h + 1), μPois (s + (h + 1)) c) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := by
    let diff : (Fin m → ℕ) → ℝ := fun N' =>
      (if N' = k then (1 : ℝ) else 0) -
      ∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
        ((∑ c ∈ Fk j, (ordCount N' c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))
    have hp_eq : poisVec rate k = ∑' N' : Fin m → ℕ, (if N' = k then (1 : ℝ) else 0) * poisVec rate N' := by
      rw [tsum_eq_single k (fun N' hne => by simp [hne])]; simp
    have hterm_sum : ∀ j : ℕ, Summable (fun N' : Fin m → ℕ =>
        ((∑ c ∈ Fk j, (ordCount N' c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ))) * poisVec rate N') := fun j => by
      have h1 : ∀ c ∈ Fk j, Summable (fun N' : Fin m → ℕ => (ordCount N' c : ℝ) * poisVec rate N') := fun c _ =>
        (hasSum_ordCount_poisVec' hr c).summable
      have h2 := (summable_sum h1).div_const ((s.factorial : ℝ) * (j.factorial : ℝ))
      refine h2.congr fun N' => by rw [← Finset.sum_mul, div_mul_eq_mul_div]
    have hSpois_eq : Spois = ∑' N' : Fin m → ℕ,
        (∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
          ((∑ c ∈ Fk j, (ordCount N' c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))) * poisVec rate N' := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Summable.tsum_finsetSum (fun j _ => (hterm_sum j).mul_left _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tsum_mul_left]
      congr 1
      have h1 : (∑ c ∈ Fk j, μPois (s + j) c) =
          ∑' N' : Fin m → ℕ, (∑ c ∈ Fk j, (ordCount N' c : ℝ)) * poisVec rate N' := by
        simp_rw [Finset.sum_mul]
        rw [Summable.tsum_finsetSum (fun c _ => (hasSum_ordCount_poisVec' hr c).summable)]
        refine Finset.sum_congr rfl fun c _ => (hasSum_ordCount_poisVec' hr c).tsum_eq.symm
      rw [h1, ← tsum_div_const]
      refine tsum_congr fun N' => by ring
    have hrem_p_eq : (∑ c ∈ Fk (h + 1), μPois (s + (h + 1)) c) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) =
        ∑' N' : Fin m → ℕ,
          ((∑ c ∈ Fk (h + 1), (ordCount N' c : ℝ)) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ))) *
            poisVec rate N' := by
      have h1 : (∑ c ∈ Fk (h + 1), μPois (s + (h + 1)) c) =
          ∑' N' : Fin m → ℕ, (∑ c ∈ Fk (h + 1), (ordCount N' c : ℝ)) * poisVec rate N' := by
        simp_rw [Finset.sum_mul]
        rw [Summable.tsum_finsetSum (fun c _ => (hasSum_ordCount_poisVec' hr c).summable)]
        refine Finset.sum_congr rfl fun c _ => (hasSum_ordCount_poisVec' hr c).tsum_eq.symm
      rw [h1, ← tsum_div_const]
      refine tsum_congr fun N' => by ring
    have hsum_A : Summable (fun N' : Fin m → ℕ => (if N' = k then (1 : ℝ) else 0) * poisVec rate N') :=
      summable_of_ne_finset_zero (s := {k}) fun N' hne => by simp [Finset.mem_singleton.not.mp hne]
    have hsum_B : Summable (fun N' : Fin m → ℕ =>
        (∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
          ((∑ c ∈ Fk j, (ordCount N' c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))) * poisVec rate N') := by
      simp_rw [Finset.sum_mul, mul_assoc]
      exact summable_sum fun j _ => (hterm_sum j).mul_left _
    have hdiff_bd : ∀ N' : Fin m → ℕ, |diff N' * poisVec rate N'| ≤
        ((∑ c ∈ Fk (h + 1), (ordCount N' c : ℝ)) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ))) *
          poisVec rate N' := fun N' => by
      rw [abs_mul, abs_of_nonneg (poisVec_nonneg hr N')]
      exact mul_le_mul_of_nonneg_right (indicator_eq_bonferroni N' k hks) (poisVec_nonneg hr N')
    have hsum_abs : Summable (fun N' : Fin m → ℕ => |diff N' * poisVec rate N'|) :=
      (hterm_sum (h + 1)).of_nonneg_of_le (fun _ => abs_nonneg _) hdiff_bd
    rw [hp_eq, hSpois_eq, hrem_p_eq, ← Summable.tsum_sub hsum_A hsum_B]
    have htsum_eq : (∑' N' : Fin m → ℕ,
        ((if N' = k then (1 : ℝ) else 0) * poisVec rate N' -
        (∑ j ∈ Finset.range (h + 1), ((-1 : ℝ) ^ j) *
          ((∑ c ∈ Fk j, (ordCount N' c : ℝ)) / ((s.factorial : ℝ) * (j.factorial : ℝ)))) * poisVec rate N')) =
        ∑' N' : Fin m → ℕ, diff N' * poisVec rate N' :=
      tsum_congr fun N' => by dsimp only [diff]; ring
    rw [htsum_eq]
    have hnorm_sum : Summable (fun N' : Fin m → ℕ => ‖diff N' * poisVec rate N'‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    have hnorm : |∑' N' : Fin m → ℕ, diff N' * poisVec rate N'| ≤
        ∑' N' : Fin m → ℕ, |diff N' * poisVec rate N'| := by
      have h0 := norm_tsum_le_tsum_norm hnorm_sum
      simp only [Real.norm_eq_abs] at h0
      exact h0
    exact hnorm.trans (Summable.tsum_le_tsum hdiff_bd hsum_abs (hterm_sum (h + 1)))
  have hSdiff : |Sreal - Spois| ≤
      ∑ j ∈ Finset.range (h + 1),
        (∑ c ∈ Fk j, |μReal (s + j) c - μPois (s + j) c|) / ((s.factorial : ℝ) * (j.factorial : ℝ)) := by
    dsimp only [Sreal, Spois]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (s.factorial : ℝ) * (j.factorial : ℝ)),
      ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have htri : |(μ {ω | N ω = k}).toReal - poisVec rate k| ≤
      |(μ {ω | N ω = k}).toReal - Sreal| + |Sreal - Spois| + |poisVec rate k - Spois| := by
    have h1 := abs_add_le ((μ {ω | N ω = k}).toReal - Sreal) (Sreal - poisVec rate k)
    have h2 := abs_add_le (Sreal - Spois) (Spois - poisVec rate k)
    rw [abs_sub_comm Spois (poisVec rate k)] at h2
    have he1 : ((μ {ω | N ω = k}).toReal - Sreal) + (Sreal - poisVec rate k) =
        (μ {ω | N ω = k}).toReal - poisVec rate k := by ring
    have he2 : (Sreal - Spois) + (Spois - poisVec rate k) = Sreal - poisVec rate k := by ring
    rw [he1] at h1; rw [he2] at h2; linarith
  have hadd_div : (∑ c ∈ Fk (h + 1), μReal (s + (h + 1)) c) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) +
      (∑ c ∈ Fk (h + 1), μPois (s + (h + 1)) c) / ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) =
      ((∑ c ∈ Fk (h + 1), μReal (s + (h + 1)) c) + (∑ c ∈ Fk (h + 1), μPois (s + (h + 1)) c)) /
        ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := (add_div _ _ _).symm
  linarith [htri, hreal_bonf, hpois_bonf, hSdiff, hadd_div]

/-- **Master Bonferroni Total Variation Bound** (§8.3):
Compares the law of any `Fin m → ℕ`-valued measurable map `N` on a probability space `(Ω, μ)`
against the multivariate independent Poisson law `poisVec rate`, uniformly over ALL `m : ℕ`
and ALL sets `S : Set (Fin m → ℕ)`, purely in terms of ordered factorial moments up to order `M + h + 1`! -/
theorem bonferroni_tv_bound {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {m : ℕ} (N : Ω → Fin m → ℕ)
    (hNm : Measurable N) (rate : Fin m → ℝ) (hr : ∀ i, 0 ≤ rate i) (M h : ℕ)
    (hint : ∀ p ≤ M + h + 1, ∀ c : Fin p → Fin m,
      MeasureTheory.Integrable (fun ω => (ordCount (N ω) c : ℝ)) μ) :
    let μReal : ∀ (p : ℕ), (Fin p → Fin m) → ℝ := fun p c => ∫ ω, (ordCount (N ω) c : ℝ) ∂μ
    let μPois : ∀ (p : ℕ), (Fin p → Fin m) → ℝ := fun p c => ∏ a : Fin p, rate (c a)
    ∀ S : Set (Fin m → ℕ),
      |(μ {ω | N ω ∈ S}).toReal - ∑' k : S, poisVec rate k.1| ≤
        ((∑ c : Fin 1 → Fin m, μReal 1 c) + (∑ i : Fin m, rate i)) / ((M + 1 : ℕ) : ℝ) +
        ∑ s ∈ Finset.range (M + 1),
          (∑ j ∈ Finset.range (h + 1),
            (∑ c : Fin (s + j) → Fin m, |μReal (s + j) c - μPois (s + j) c|) /
              ((s.factorial : ℝ) * (j.factorial : ℝ))) +
        ∑ s ∈ Finset.range (M + 1),
          ((∑ c : Fin (s + (h + 1)) → Fin m, μReal (s + (h + 1)) c) +
            (∑ i : Fin m, rate i) ^ (s + (h + 1))) /
            ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := by
  intro μReal μPois S
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  let lowSet : Finset (Fin m → ℕ) := (Finset.range (M + 1)).biUnion (simplexFinset m)
  have hlow_mem : ∀ k : Fin m → ℕ, k ∈ lowSet ↔ ∑ i : Fin m, k i ≤ M := fun k => by
    simp only [lowSet, Finset.mem_biUnion, Finset.mem_range, mem_simplexFinset]
    constructor
    · rintro ⟨s, hs, hks⟩; omega
    · intro hle; exact ⟨∑ i : Fin m, k i, by omega, rfl⟩
  -- Step 1: Decompose `{N ω ∈ S}` and `∑' k : S, poisVec rate k` into `∑ k ≤ M` vs `∑ k > M`.
  have hreal_decomp : (μ {ω | N ω ∈ S}).toReal =
      (∑ k ∈ lowSet, if k ∈ S then (μ {ω | N ω = k}).toReal else 0) +
      (μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal := by
    let A1 : Set Ω := {ω | N ω ∈ S ∧ ∑ i : Fin m, N ω i ≤ M}
    let A2 : Set Ω := {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}
    have hdisj : Disjoint A1 A2 := Set.disjoint_left.mpr fun ω h1 h2 => by
      have h1' : ∑ i : Fin m, N ω i ≤ M := h1.2
      have h2' : M < ∑ i : Fin m, N ω i := h2.2
      omega
    have hunion : {ω | N ω ∈ S} = A1 ∪ A2 := by
      ext ω; simp only [A1, A2, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro h; rcases le_or_gt (∑ i, N ω i) M with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hA2_m : MeasurableSet A2 := by
      have : A2 = N ⁻¹' {k : Fin m → ℕ | k ∈ S ∧ M < ∑ i, k i} := rfl
      rw [this]; exact hNm (MeasurableSet.of_discrete)
    rw [hunion, MeasureTheory.measure_union hdisj hA2_m,
      ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_ne_top μ _)]
    congr 1
    have hA1_eq : A1 = ⋃ k ∈ lowSet.filter (· ∈ S), {ω | N ω = k} := by
      ext ω; simp only [A1, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, hlow_mem]
      constructor
      · intro ⟨hS, hle⟩; exact ⟨N ω, ⟨hle, hS⟩, rfl⟩
      · rintro ⟨k, ⟨hle, hS⟩, rfl⟩; exact ⟨hS, hle⟩
    rw [hA1_eq, MeasureTheory.measure_biUnion_finset (f := fun k => {ω | N ω = k})
      (fun a _ b _ hab => Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.symm.trans h2))
      (fun k _ => hNm (MeasurableSet.singleton k)),
      ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top μ _), Finset.sum_filter]
  let tailSetS : Set (Fin m → ℕ) := {k : Fin m → ℕ | k ∈ S ∧ M < ∑ i : Fin m, k i}
  have hpois_decomp : (∑' k : S, poisVec rate k.1) =
      (∑ k ∈ lowSet, if k ∈ S then poisVec rate k else 0) +
      ∑' k : tailSetS, poisVec rate k.1 := by
    rw [tsum_subtype S (poisVec rate), tsum_subtype tailSetS (poisVec rate)]
    have hsum1 : Summable (Set.indicator S (poisVec rate)) := (summable_poisVec hr).indicator S
    rw [← hsum1.sum_add_tsum_compl (s := lowSet)]
    congr 1
    rw [tsum_subtype (lowSet : Set (Fin m → ℕ))ᶜ (Set.indicator S (poisVec rate))]
    refine tsum_congr fun k => ?_
    by_cases hkl : k ∈ lowSet <;> by_cases hkS : k ∈ S
    · have hle := (hlow_mem k).mp hkl
      simp [tailSetS, hkl, hkS, not_lt.mpr hle]
    · simp [tailSetS, hkl, hkS]
    · have hgt : M < ∑ i : Fin m, k i := by have := (hlow_mem k).not.mp hkl; omega
      simp [tailSetS, hkl, hkS, hgt]
    · simp [tailSetS, hkl, hkS]
  -- Step 2: Markov tail bound for `N` (`M < ∑ i, N ω i`)
  have hreal_tail : (μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal ≤
      (∑ c : Fin 1 → Fin m, μReal 1 c) / ((M + 1 : ℕ) : ℝ) := by
    have hsub : {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i} ⊆ {ω | M < ∑ i : Fin m, N ω i} := fun _ h => h.2
    have hle1 : (μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal ≤
        (μ {ω | M < ∑ i : Fin m, N ω i}).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_mono hsub)
    have hsum1 : (∑ c : Fin 1 → Fin m, μReal 1 c) = ∫ ω, ((∑ i : Fin m, N ω i : ℕ) : ℝ) ∂μ := by
      dsimp only [μReal]
      rw [← MeasureTheory.integral_finsetSum _ (fun c _ => hint 1 (by omega) c)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      have hbij : (∑ c : Fin 1 → Fin m, (ordCount (N ω) c : ℝ)) = ∑ i : Fin m, (N ω i : ℝ) := by
        let e1 : (Fin 1 → Fin m) ≃ Fin m := Equiv.funUnique (Fin 1) (Fin m)
        rw [← Equiv.sum_comp e1.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold ordCount
        have hch : colorHist (e1.symm i) = fun j => if j = i then 1 else 0 := by
          funext j; unfold colorHist
          by_cases hji : j = i
          · subst hji; simp [e1]
          · have hne : i ≠ j := Ne.symm hji
            simp [e1, hne, hji]
        rw [hch, Finset.prod_eq_single i (fun j _ hne => by simp [hne, descFact_zero])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp [descFact]
      dsimp only
      rw [hbij, Nat.cast_sum]
    have hmarkov : (μ {ω | M < ∑ i : Fin m, N ω i}).toReal * ((M + 1 : ℕ) : ℝ) ≤
        ∫ ω, ((∑ i : Fin m, N ω i : ℕ) : ℝ) ∂μ := by
      let Etail : Set Ω := {ω | M < ∑ i : Fin m, N ω i}
      have hE_m : MeasurableSet Etail := by
        change MeasurableSet (N ⁻¹' {k : Fin m → ℕ | M < ∑ i : Fin m, k i})
        exact hNm MeasurableSet.of_discrete
      have hint_tot : MeasureTheory.Integrable (fun ω => ((∑ i : Fin m, N ω i : ℕ) : ℝ)) μ := by
        have heq : (fun ω => ((∑ i : Fin m, N ω i : ℕ) : ℝ)) =
            fun ω => ∑ c : Fin 1 → Fin m, (ordCount (N ω) c : ℝ) := by
          funext ω
          let e1 : (Fin 1 → Fin m) ≃ Fin m := Equiv.funUnique (Fin 1) (Fin m)
          rw [← Equiv.sum_comp e1.symm, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold ordCount
          have hch : colorHist (e1.symm i) = fun j => if j = i then 1 else 0 := by
            funext j; unfold colorHist
            by_cases hji : j = i
            · subst hji; simp [e1]
            · have hne : i ≠ j := Ne.symm hji; simp [e1, hne, hji]
          rw [hch, Finset.prod_eq_single i (fun j _ hne => by simp [hne, descFact_zero])
            (fun h => absurd (Finset.mem_univ i) h)]
          simp [descFact]
        rw [heq]; exact MeasureTheory.integrable_finsetSum _ fun c _ => hint 1 (by omega) c
      have hind_le : ∀ ω, Etail.indicator (fun _ => ((M + 1 : ℕ) : ℝ)) ω ≤
          ((∑ i : Fin m, N ω i : ℕ) : ℝ) := fun ω => by
        rw [Set.indicator_apply]
        split_ifs with hω
        · have hgt : M < ∑ i : Fin m, N ω i := hω
          exact_mod_cast (show M + 1 ≤ ∑ i : Fin m, N ω i by omega)
        · exact Nat.cast_nonneg _
      have hint_ind : MeasureTheory.Integrable (Etail.indicator (fun _ => ((M + 1 : ℕ) : ℝ))) μ :=
        (MeasureTheory.integrable_const _).indicator hE_m
      calc (μ Etail).toReal * ((M + 1 : ℕ) : ℝ)
          = ∫ ω, Etail.indicator (fun _ => ((M + 1 : ℕ) : ℝ)) ω ∂μ := by
            rw [MeasureTheory.integral_indicator_const _ hE_m]; simp [MeasureTheory.Measure.real_def]
        _ ≤ ∫ ω, ((∑ i : Fin m, N ω i : ℕ) : ℝ) ∂μ :=
            MeasureTheory.integral_mono hint_ind hint_tot hind_le
    rw [hsum1, le_div_iff₀ hMpos]
    exact (mul_le_mul_of_nonneg_right hle1 hMpos.le).trans hmarkov
  have hpois_tail : (∑' k : tailSetS, poisVec rate k.1) ≤
      (∑ i : Fin m, rate i) / ((M + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (poisVec_total_tail_le hr M)
    rw [tsum_subtype tailSetS (poisVec rate),
      tsum_subtype ({k : Fin m → ℕ | M < ∑ i : Fin m, k i} : Set (Fin m → ℕ)) (poisVec rate)]
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_poisVec hr).indicator _)
      ((summable_poisVec hr).indicator _)
    simp only [tailSetS, Set.indicator_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.2 h2
    · exact poisVec_nonneg hr k
    · exact le_rfl
  -- Step 3: For each `s ≤ M` and `k ∈ simplexFinset m s`, bound `|(μ {N = k}).toReal - poisVec rate k|` via Bonferroni!
  have hpt_bd : ∀ s ≤ M, ∀ k ∈ simplexFinset m s,
      |(μ {ω | N ω = k}).toReal - poisVec rate k| ≤
        (∑ j ∈ Finset.range (h + 1),
          (∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
              colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), |μReal (s + j) c - μPois (s + j) c|) /
            ((s.factorial : ℝ) * (j.factorial : ℝ))) +
        ((∑ c ∈ Finset.univ.filter (fun c : Fin (s + (h + 1)) → Fin m =>
            colorHist (fun a : Fin s => c (Fin.castAdd (h + 1) a)) = k), μReal (s + (h + 1)) c) +
          (∑ c ∈ Finset.univ.filter (fun c : Fin (s + (h + 1)) → Fin m =>
            colorHist (fun a : Fin s => c (Fin.castAdd (h + 1) a)) = k), μPois (s + (h + 1)) c)) /
          ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := fun s hs k hk =>
    bonferroni_point_bound μ N hNm rate hr s h
      (fun j hj c => hint (s + j) (by omega) c) k (mem_simplexFinset.mp hk)
  -- Step 4: Sum `hpt_bd` over `k ∈ simplexFinset m s` and `s ∈ Finset.range (M + 1)`!
  have hpart_sum : ∀ (s j : ℕ) (f : (Fin (s + j) → Fin m) → ℝ),
      (∑ k ∈ simplexFinset m s,
        ∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
          colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), f c) =
      ∑ c : Fin (s + j) → Fin m, f c := by
    intro s j f
    rw [← Finset.sum_biUnion (fun k1 _ k2 _ hne =>
      Finset.disjoint_filter.mpr fun c _ h1 h2 => hne (h1.symm.trans h2))]
    congr 1; ext c
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_simplexFinset, iff_true]
    exact ⟨colorHist (fun a : Fin s => c (Fin.castAdd j a)), sum_colorHist _, rfl⟩
  have hlow_err : |(∑ k ∈ lowSet, if k ∈ S then (μ {ω | N ω = k}).toReal else 0) -
        (∑ k ∈ lowSet, if k ∈ S then poisVec rate k else 0)| ≤
      (∑ s ∈ Finset.range (M + 1),
        ∑ j ∈ Finset.range (h + 1),
          (∑ c : Fin (s + j) → Fin m, |μReal (s + j) c - μPois (s + j) c|) /
            ((s.factorial : ℝ) * (j.factorial : ℝ))) +
      ∑ s ∈ Finset.range (M + 1),
        ((∑ c : Fin (s + (h + 1)) → Fin m, μReal (s + (h + 1)) c) +
          (∑ i : Fin m, rate i) ^ (s + (h + 1))) /
          ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have h1 : |∑ k ∈ lowSet, ((if k ∈ S then (μ {ω | N ω = k}).toReal else 0) -
          (if k ∈ S then poisVec rate k else 0))| ≤
        ∑ k ∈ lowSet, |(μ {ω | N ω = k}).toReal - poisVec rate k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      split_ifs <;> simp
    refine h1.trans ?_
    have hdisj_s : Pairwise (Function.onFun Disjoint (simplexFinset m)) := fun s1 s2 hne =>
      Finset.disjoint_left.mpr fun k h1 h2 => hne ((mem_simplexFinset.mp h1).symm.trans (mem_simplexFinset.mp h2))
    rw [show lowSet = (Finset.range (M + 1)).biUnion (simplexFinset m) from rfl,
      Finset.sum_biUnion (fun s1 _ s2 _ hne => hdisj_s hne), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    calc ∑ k ∈ simplexFinset m s, |(μ {ω | N ω = k}).toReal - poisVec rate k|
        ≤ ∑ k ∈ simplexFinset m s,
            ((∑ j ∈ Finset.range (h + 1),
              (∑ c ∈ Finset.univ.filter (fun c : Fin (s + j) → Fin m =>
                colorHist (fun a : Fin s => c (Fin.castAdd j a)) = k), |μReal (s + j) c - μPois (s + j) c|) /
                ((s.factorial : ℝ) * (j.factorial : ℝ))) +
            ((∑ c ∈ Finset.univ.filter (fun c : Fin (s + (h + 1)) → Fin m =>
                colorHist (fun a : Fin s => c (Fin.castAdd (h + 1) a)) = k), μReal (s + (h + 1)) c) +
              (∑ c ∈ Finset.univ.filter (fun c : Fin (s + (h + 1)) → Fin m =>
                colorHist (fun a : Fin s => c (Fin.castAdd (h + 1) a)) = k), μPois (s + (h + 1)) c)) /
              ((s.factorial : ℝ) * ((h + 1).factorial : ℝ))) :=
          Finset.sum_le_sum fun k hk => hpt_bd s hsM k hk
      _ = (∑ j ∈ Finset.range (h + 1),
            (∑ c : Fin (s + j) → Fin m, |μReal (s + j) c - μPois (s + j) c|) /
              ((s.factorial : ℝ) * (j.factorial : ℝ))) +
          ((∑ c : Fin (s + (h + 1)) → Fin m, μReal (s + (h + 1)) c) +
            (∑ i : Fin m, rate i) ^ (s + (h + 1))) /
            ((s.factorial : ℝ) * ((h + 1).factorial : ℝ)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_div, hpart_sum]
          · rw [← Finset.sum_div, Finset.sum_add_distrib, hpart_sum, hpart_sum, sum_prod_rate_eq_pow]
  -- Step 5: Assemble low-count + tail errors!
  rw [hreal_decomp, hpois_decomp]
  have htail_diff : |(μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal -
      ∑' k : tailSetS, poisVec rate k.1| ≤
      ((∑ c : Fin 1 → Fin m, μReal 1 c) + (∑ i : Fin m, rate i)) / ((M + 1 : ℕ) : ℝ) := by
    have hnn1 : 0 ≤ (μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal := ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ ∑' k : tailSetS, poisVec rate k.1 :=
      tsum_nonneg fun k => poisVec_nonneg hr k.1
    rw [add_div, abs_le]
    constructor <;> linarith [hreal_tail, hpois_tail]
  have hrew : ((∑ k ∈ lowSet, if k ∈ S then (μ {ω | N ω = k}).toReal else 0) +
        (μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal) -
      ((∑ k ∈ lowSet, if k ∈ S then poisVec rate k else 0) +
        ∑' k : tailSetS, poisVec rate k.1) =
      ((∑ k ∈ lowSet, if k ∈ S then (μ {ω | N ω = k}).toReal else 0) -
        (∑ k ∈ lowSet, if k ∈ S then poisVec rate k else 0)) +
      ((μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal -
        ∑' k : tailSetS, poisVec rate k.1) := by ring
  rw [hrew]
  calc |((∑ k ∈ lowSet, if k ∈ S then (μ {ω | N ω = k}).toReal else 0) -
          (∑ k ∈ lowSet, if k ∈ S then poisVec rate k else 0)) +
        ((μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal -
          ∑' k : tailSetS, poisVec rate k.1)|
      ≤ |(∑ k ∈ lowSet, if k ∈ S then (μ {ω | N ω = k}).toReal else 0) -
          (∑ k ∈ lowSet, if k ∈ S then poisVec rate k else 0)| +
        |(μ {ω | N ω ∈ S ∧ M < ∑ i : Fin m, N ω i}).toReal -
          ∑' k : tailSetS, poisVec rate k.1| := abs_add_le _ _
    _ ≤ _ := by linarith [hlow_err, htail_diff]

end
end TothPTL
