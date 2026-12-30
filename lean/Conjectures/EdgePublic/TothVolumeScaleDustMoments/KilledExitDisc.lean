import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.TorusLift
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteReturn

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothDust

/-!
# Killed Propagator Exit-Mass Exponential Tail Bounds

Proves exponential exit bounds `≤ exp (-c * β)` for BOTH forward (`[0, u]`) and backward (`[u, β]`)
killed propagators `killedProp d l β T ω x₀ A` centered at `x₀` whenever `C * β ≤ A`:

1. `discKilledKernel`: `S`-slice killed propagator with `projBall d l x₀ A` around every switch step.
2. Coupled representation over `(ω, ω₂)` with auxiliary independent Bernoulli edge switches `ω₂`.
3. Deterministic walk exit witness + stars-and-bars path counting bound
   `(2 * d)^j * choose (S + j - 1) j * (2 * β / S)^j`.
4. Pointwise convergence `discKilledKernel S → killedProp 0 β` on `simplex` + Dominated Convergence
   + `TothKilledPropagation` Part 1 + semigroup domination `[0, u] ≤ [0, β]` and `[u, β] ≤ [0, β]`.
-/

section DiscreteKilledCoupling

/-- Single-switch killed transition matrix inside `ballT d l x₀ A`. -/
noncomputable def discKilledStep (d l S : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (x₀ : X d l) (A : ℝ) (k : Fin (S * (d * V d l))) :
    Matrix (X d l) (X d l) ℝ :=
  projBall d l x₀ A * discStepMat d l S β T ω k * projBall d l x₀ A

/-- `S`-slice killed propagator over `[0, β]`. -/
noncomputable def discKilledKernel (d l S : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (x₀ : X d l) (A : ℝ) :
    Matrix (X d l) (X d l) ℝ :=
  ((List.finRange (S * (d * V d l))).reverse.map
    (discKilledStep d l S β T ω x₀ A)).prod

/-- Product Bernoulli weight on auxiliary independent edge-switch bits `ω₂`. -/
noncomputable def edgeMass (d l S : ℕ) (β : ℝ) (ω₂ : Fin (S * (d * V d l)) → Bool) : ℝ :=
  ∏ k : Fin (S * (d * V d l)),
    if ω₂ k then 1 - Real.exp (-(β / (S : ℝ))) else Real.exp (-(β / (S : ℝ)))

/-- Coupled deterministic switch permutation at step `k` given `(ω, ω₂)`. -/
noncomputable def coupledPerm (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin (S * (d * V d l)) → Bool)
    (k : Fin (S * (d * V d l))) : Equiv.Perm (X d l) :=
  if swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω) then
    if ω (swEdge d l S k) then step d l (layerEdge d l S k) else 1
  else
    if ω₂ k then step d l (layerEdge d l S k) else 1

/-- Coupled killed matrix product for fixed `(ω, ω₂)`. -/
noncomputable def coupledKilledProd (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin (S * (d * V d l)) → Bool)
    (x₀ : X d l) (A : ℝ) : Matrix (X d l) (X d l) ℝ :=
  ((List.finRange (S * (d * V d l))).reverse.map fun k =>
    projBall d l x₀ A * permMatX (coupledPerm d l S T ω ω₂ k) * projBall d l x₀ A).prod

private lemma coupledPerm_involution (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin (S * (d * V d l)) → Bool)
    (k : Fin (S * (d * V d l))) (x : X d l) :
    (coupledPerm d l S T ω ω₂ k).symm x = coupledPerm d l S T ω ω₂ k x := by
  unfold coupledPerm
  split_ifs
  · unfold step; simp [Equiv.symm_swap]
  · rfl
  · unfold step; simp [Equiv.symm_swap]
  · rfl

private lemma permMatX_coupledPerm_transpose (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin (S * (d * V d l)) → Bool)
    (k : Fin (S * (d * V d l))) :
    (permMatX (coupledPerm d l S T ω ω₂ k)).transpose = permMatX (coupledPerm d l S T ω ω₂ k) := by
  ext y x
  simp only [Matrix.transpose_apply, permMatX]
  have hiff : coupledPerm d l S T ω ω₂ k y = x ↔ coupledPerm d l S T ω ω₂ k x = y := by
    constructor
    · intro h
      have h1 : (coupledPerm d l S T ω ω₂ k).symm x = y := by
        rw [← h, Equiv.symm_apply_apply]
      rwa [coupledPerm_involution] at h1
    · intro h
      have h1 : (coupledPerm d l S T ω ω₂ k).symm y = x := by
        rw [← h, Equiv.symm_apply_apply]
      rwa [coupledPerm_involution] at h1
  simp [hiff]

private lemma coupledPerm_ne_imp (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin (S * (d * V d l)) → Bool)
    (k : Fin (S * (d * V d l))) {x : X d l}
    (hne : coupledPerm d l S T ω ω₂ k x ≠ x) :
    (ω (swEdge d l S k) || ω₂ k) = true ∧
    coupledPerm d l S T ω ω₂ k = step d l (layerEdge d l S k) := by
  unfold coupledPerm at hne ⊢
  by_cases hu : swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω)
  · rw [ite_eq_left hu] at hne ⊢
    cases h1 : ω (swEdge d l S k)
    · simp [h1] at hne
    · simp [h1]
  · rw [ite_eq_right hu] at hne ⊢
    cases h2 : ω₂ k
    · simp [h2] at hne
    · simp [h2]

/-- General Bernoulli product-expectation identity for reverse list products of matrices. -/
private lemma sum_bernoulli_list_prod {d l : ℕ} (p : ℝ) :
    ∀ (r : ℕ) (M : Fin r → Bool → Matrix (X d l) (X d l) ℝ),
      (∑ f : Fin r → Bool, (∏ i : Fin r, if f i then p else 1 - p) •
        ((List.finRange r).reverse.map fun i => M i (f i)).prod) =
      ((List.finRange r).reverse.map fun i => (1 - p) • M i false + p • M i true).prod := by
  intro r
  induction r with
  | zero =>
    intro M
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [hcard, Finset.sum_singleton]
    simp
  | succ r ih =>
    intro M
    let eEquiv : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) :=
      { toFun := fun ⟨b, g⟩ => Fin.snoc g b
        invFun := fun f => (f (Fin.last r), Fin.init f)
        left_inv := fun ⟨b, g⟩ => by
          ext
          · simp [Fin.snoc_last]
          · simp [Fin.init_snoc]
        right_inv := fun f => by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc, Fin.init] }
    rw [← Fintype.sum_equiv eEquiv _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hstep (b : Bool) (g : Fin r → Bool) :
        (∏ i : Fin (r + 1), if (Fin.snoc (α := fun _ => Bool) g b i) = true then p else 1 - p) •
          ((List.finRange (r + 1)).reverse.map fun i => M i (Fin.snoc (α := fun _ => Bool) g b i)).prod =
        ((if b = true then p else 1 - p) • M (Fin.last r) b) *
          ((∏ i : Fin r, if g i = true then p else 1 - p) •
            ((List.finRange r).reverse.map fun i => M i.castSucc (g i)).prod) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.finRange_succ_last, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons,
        ← List.map_reverse, List.map_map]
      have hmap : (List.finRange r).reverse.map ((fun i => M i (Fin.snoc (α := fun _ => Bool) g b i)) ∘ Fin.castSucc) =
          (List.finRange r).reverse.map fun i => M i.castSucc (g i) :=
        List.map_congr_left fun i _ => by simp [Function.comp_def, Fin.snoc_castSucc]
      rw [hmap, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (if b = true then p else 1 - p)]
    simp only [eEquiv, Equiv.coe_fn_mk]
    simp_rw [hstep]
    have hpull (b : Bool) :
        ∑ g : Fin r → Bool,
          ((if b then p else 1 - p) • M (Fin.last r) b) *
            ((∏ i : Fin r, if g i then p else 1 - p) •
              ((List.finRange r).reverse.map fun i => M i.castSucc (g i)).prod) =
        ((if b then p else 1 - p) • M (Fin.last r) b) *
          ((List.finRange r).reverse.map fun i =>
            (1 - p) • M i.castSucc false + p • M i.castSucc true).prod := by
      rw [← Finset.mul_sum, ih (fun i b' => M i.castSucc b')]
    simp only [hpull, Fintype.sum_bool, ite_true, ite_false, ← add_mul, add_comm ((p) • _)]
    simp only [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]
    rfl

lemma sum_edgeMass_eq_one (d l S : ℕ) (β : ℝ) :
    (∑ ω₂ : Fin (S * (d * V d l)) → Bool, edgeMass d l S β ω₂) = 1 := by
  unfold edgeMass
  have h := Fintype.prod_sum (fun (_ : Fin (S * (d * V d l))) (b : Bool) =>
    if b then 1 - Real.exp (-(β / (S : ℝ))) else Real.exp (-(β / (S : ℝ))))
  rw [← h]
  refine Finset.prod_eq_one fun _ _ => ?_
  simp [Fintype.sum_bool]

lemma edgeMass_nonneg {d l S : ℕ} {β : ℝ} (hβ : 0 ≤ β) (ω₂ : Fin (S * (d * V d l)) → Bool) :
    0 ≤ edgeMass d l S β ω₂ := by
  unfold edgeMass
  refine Finset.prod_nonneg fun k _ => ?_
  have hexp_le : Real.exp (-(β / (S : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hβ (Nat.cast_nonneg S)))
  cases ω₂ k
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact (Real.exp_pos _).le
  · simp only [↓reduceIte]; linarith

lemma swMass_nonneg {d l S : ℕ} {β q : ℝ} (hβ : 0 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ω : Fin (netSwitches d l S) → Bool) :
    0 ≤ swMass d l S β q ω := by
  unfold swMass
  refine Finset.prod_nonneg fun j _ => ?_
  unfold swProb
  cases (mEnc d l S).symm j
  · have hexp_le : Real.exp (-(β / (S : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hβ (Nat.cast_nonneg S)))
    cases ω j
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [Real.exp_pos (-(β / (S : ℝ)))]
    · simp only [↓reduceIte]; linarith
  · cases ω j
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; exact hq0

/-- Averaging `coupledKilledProd` over `ω₂` recovers `discKilledKernel`. -/
lemma sum_edgeMass_coupledKilledProd_eq (d l S : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (x₀ : X d l) (A : ℝ) :
    (∑ ω₂ : Fin (S * (d * V d l)) → Bool,
      edgeMass d l S β ω₂ • coupledKilledProd d l S T ω ω₂ x₀ A) =
    discKilledKernel d l S β T ω x₀ A := by
  set p := 1 - Real.exp (-(β / (S : ℝ)))
  have h1p : 1 - p = Real.exp (-(β / (S : ℝ))) := by unfold p; ring
  let M : Fin (S * (d * V d l)) → Bool → Matrix (X d l) (X d l) ℝ := fun k b =>
    projBall d l x₀ A *
      permMatX (if swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω) then
        if ω (swEdge d l S k) then step d l (layerEdge d l S k) else 1
      else if b then step d l (layerEdge d l S k) else 1) *
      projBall d l x₀ A
  have hsum := sum_bernoulli_list_prod (d := d) (l := l) p (S * (d * V d l)) M
  have hLHS : (∑ ω₂ : Fin (S * (d * V d l)) → Bool,
      edgeMass d l S β ω₂ • coupledKilledProd d l S T ω ω₂ x₀ A) =
      ∑ ω₂ : Fin (S * (d * V d l)) → Bool,
        (∏ k : Fin (S * (d * V d l)), if ω₂ k then p else 1 - p) •
          ((List.finRange (S * (d * V d l))).reverse.map fun k => M k (ω₂ k)).prod := by
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    congr 1
    · unfold edgeMass
      refine Finset.prod_congr rfl fun k _ => ?_
      cases ω₂ k <;> simp [p, h1p]
  rw [hLHS, hsum]
  unfold discKilledKernel
  congr 1
  refine List.map_congr_left fun k _ => ?_
  unfold discKilledStep discStepMat
  dsimp only [M]
  by_cases hu : swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω)
  · simp only [hu, ↓reduceIte]
    rw [← add_smul, sub_add_cancel, one_smul]
    cases ω (swEdge d l S k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : permMatX (1 : Equiv.Perm (X d l)) = (1 : Matrix (X d l) (X d l) ℝ) := by
        ext a b; simp [permMatX, Matrix.one_apply, eq_comm]
      rw [h1]
    · simp only [↓reduceIte]
  · simp only [hu, ↓reduceIte, Bool.false_eq_true]
    have h1 : permMatX (1 : Equiv.Perm (X d l)) = (1 : Matrix (X d l) (X d l) ℝ) := by
      ext a b; simp [permMatX, Matrix.one_apply, eq_comm]
    rw [h1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]

/-- Exact joint probability that `(ω (swEdge k) || ω₂ k) = true` for all `k ∈ K_sub`. -/
lemma sum_swMass_edgeMass_all_true (d l S : ℕ) (β q : ℝ)
    (K_sub : Finset (Fin (S * (d * V d l)))) :
    (∑ ω : Fin (netSwitches d l S) → Bool, swMass d l S β q ω *
      (∑ ω₂ : Fin (S * (d * V d l)) → Bool, edgeMass d l S β ω₂ *
        (if ∀ k ∈ K_sub, (ω (swEdge d l S k) || ω₂ k) = true then (1 : ℝ) else 0))) =
    (1 - (Real.exp (-(β / (S : ℝ)))) ^ 2) ^ K_sub.card := by
  set p := 1 - Real.exp (-(β / (S : ℝ)))
  set eβ := Real.exp (-(β / (S : ℝ)))
  have h1p : 1 - p = eβ := by unfold p eβ; ring
  -- Split `ω : Fin (netSwitches d l S) → Bool` into edge bits `ω₁` and seam bits `ωp` via `mEnc`
  let splitEquiv : ((Fin (S * (d * V d l)) → Bool) × (X d l → Bool)) ≃
      (Fin (netSwitches d l S) → Bool) :=
    { toFun := fun ⟨ω₁, ωp⟩ j => Sum.elim ω₁ ωp ((mEnc d l S).symm j)
      invFun := fun ω => (fun k => ω (swEdge d l S k), fun x => ω (swSeam d l S x))
      left_inv := fun ⟨ω₁, ωp⟩ => by
        ext k
        · simp [swEdge]
        · simp [swSeam]
      right_inv := fun ω => by
        funext j
        cases hj : (mEnc d l S).symm j with
        | inl k =>
          have : j = swEdge d l S k := by unfold swEdge; rw [← hj, Equiv.apply_symm_apply]
          simp [this, swEdge]
        | inr x =>
          have : j = swSeam d l S x := by unfold swSeam; rw [← hj, Equiv.apply_symm_apply]
          simp [this, swSeam] }
  rw [← Fintype.sum_equiv splitEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hsw_factor (ω₁ : Fin (S * (d * V d l)) → Bool) (ωp : X d l → Bool) :
      swMass d l S β q (splitEquiv (ω₁, ωp)) =
        edgeMass d l S β ω₁ * (∏ x : X d l, if ωp x then q else 1 - q) := by
    unfold swMass edgeMass
    rw [← Fintype.prod_equiv (mEnc d l S) _ _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp [splitEquiv, swProb, h1p]
    · refine Finset.prod_congr rfl fun x _ => ?_
      simp [splitEquiv, swProb]
  have hsw_edge (ω₁ : Fin (S * (d * V d l)) → Bool) (ωp : X d l → Bool)
      (k : Fin (S * (d * V d l))) :
      splitEquiv (ω₁, ωp) (swEdge d l S k) = ω₁ k := by
    simp [splitEquiv, swEdge]
  simp only [hsw_factor, hsw_edge]
  have hseam_one : (∑ ωp : X d l → Bool, ∏ x : X d l, if ωp x then q else 1 - q) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : X d l) (b : Bool) => if b then q else 1 - q)]
    refine Finset.prod_eq_one fun _ _ => ?_
    simp [Fintype.sum_bool]
  have hcollapse :
      (∑ ω₁ : Fin (S * (d * V d l)) → Bool, ∑ ωp : X d l → Bool,
        edgeMass d l S β ω₁ * (∏ x : X d l, if ωp x then q else 1 - q) *
          (∑ ω₂ : Fin (S * (d * V d l)) → Bool, edgeMass d l S β ω₂ *
            (if ∀ k ∈ K_sub, (ω₁ k || ω₂ k) = true then (1 : ℝ) else 0))) =
      ∑ ω₁ : Fin (S * (d * V d l)) → Bool, ∑ ω₂ : Fin (S * (d * V d l)) → Bool,
        edgeMass d l S β ω₁ * edgeMass d l S β ω₂ *
          (if ∀ k ∈ K_sub, (ω₁ k || ω₂ k) = true then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    have hfactor : ∀ ωp : X d l → Bool,
        edgeMass d l S β ω₁ * (∏ x : X d l, if ωp x then q else 1 - q) *
          (∑ ω₂ : Fin (S * (d * V d l)) → Bool, edgeMass d l S β ω₂ *
            (if ∀ k ∈ K_sub, (ω₁ k || ω₂ k) = true then (1 : ℝ) else 0)) =
        (∏ x : X d l, if ωp x then q else 1 - q) *
          (edgeMass d l S β ω₁ * ∑ ω₂ : Fin (S * (d * V d l)) → Bool, edgeMass d l S β ω₂ *
            (if ∀ k ∈ K_sub, (ω₁ k || ω₂ k) = true then (1 : ℝ) else 0)) := fun _ => by ring
    rw [Finset.sum_congr rfl fun ωp _ => hfactor ωp, ← Finset.sum_mul, hseam_one, one_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => by ring
  rw [hcollapse]
  -- Pair `(ω₁, ω₂)` as `g : Fin K → Bool × Bool` and use `Fintype.prod_sum`
  let pairEquiv : (Fin (S * (d * V d l)) → Bool × Bool) ≃
      ((Fin (S * (d * V d l)) → Bool) × (Fin (S * (d * V d l)) → Bool)) :=
    { toFun := fun g => (fun k => (g k).1, fun k => (g k).2)
      invFun := fun ⟨f₁, f₂⟩ k => (f₁ k, f₂ k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv pairEquiv _ _ (fun _ => rfl)]
  let w : Fin (S * (d * V d l)) → Bool × Bool → ℝ := fun k b =>
    (if b.1 then p else eβ) * (if b.2 then p else eβ) *
      (if k ∈ K_sub → (b.1 || b.2) = true then (1 : ℝ) else 0)
  have hprod_eq (g : Fin (S * (d * V d l)) → Bool × Bool) :
      edgeMass d l S β (pairEquiv g).1 * edgeMass d l S β (pairEquiv g).2 *
        (if ∀ k ∈ K_sub, ((pairEquiv g).1 k || (pairEquiv g).2 k) = true then (1 : ℝ) else 0) =
      ∏ k : Fin (S * (d * V d l)), w k (g k) := by
    unfold edgeMass w
    simp only [pairEquiv, Equiv.coe_fn_mk, ← Finset.prod_mul_distrib]
    by_cases hall : ∀ k ∈ K_sub, ((g k).1 || (g k).2) = true
    · rw [ite_eq_left hall, mul_one]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [ite_eq_left (fun hk => hall k hk), mul_one]
    · rw [ite_eq_right hall, mul_zero]
      push Not at hall
      rcases hall with ⟨k₀, hk₀, hfalse⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      have hnot : ¬ (k₀ ∈ K_sub → ((g k₀).1 || (g k₀).2) = true) := fun h => hfalse (h hk₀)
      simp only [hnot, ↓reduceIte, mul_zero]
  simp only [hprod_eq]
  rw [← Fintype.prod_sum w]
  have hfactor_k (k : Fin (S * (d * V d l))) :
      (∑ b : Bool × Bool, w k b) = if k ∈ K_sub then 1 - eβ ^ 2 else 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, Fintype.sum_bool]
    by_cases hk : k ∈ K_sub
    · simp only [hk, forall_true_left, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hpe : p + eβ = 1 := by unfold p eβ; ring
      nlinarith
    · simp only [hk, IsEmpty.forall_iff, Bool.false_eq_true, ↓reduceIte]
      have hpe : p + eβ = 1 := by unfold p eβ; ring
      nlinarith
  simp only [hfactor_k, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  congr 1; congr 1
  ext k; simp

end DiscreteKilledCoupling

section WalkExitBound

private lemma permMatX_mulVec_delta {d l : ℕ} (σ : Equiv.Perm (X d l)) (a : X d l) :
    (permMatX σ).mulVec (fun y => if y = a then (1 : ℝ) else 0) =
      fun y => if y = σ a then (1 : ℝ) else 0 := by
  funext y
  simp only [Matrix.mulVec, dotProduct, permMatX]
  rw [Finset.sum_eq_single a]
  · by_cases h : σ a = y
    · simp [h]
    · have h' : y ≠ σ a := Ne.symm h
      simp [h, h']
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ a) hm

/-- Forward deterministic trajectory along `π : Fin K → Perm (X d l)`. -/
private def trajFwd {d l K : ℕ} (π : Fin K → Equiv.Perm (X d l)) (x₀ : X d l) : ℕ → X d l
  | 0 => x₀
  | r + 1 => if hr : r < K then π ⟨r, hr⟩ (trajFwd π x₀ r) else trajFwd π x₀ r

/-- Backward deterministic trajectory along `π : Fin K → Perm (X d l)`. -/
private def trajBack {d l K : ℕ} (π : Fin K → Equiv.Perm (X d l)) (x₀ : X d l) : ℕ → X d l
  | 0 => x₀
  | m + 1 => if hm : m < K then π ⟨K - 1 - m, by omega⟩ (trajBack π x₀ m) else trajBack π x₀ m

private lemma sum_coupledKilledProd_col_eq {d l S : ℕ} (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin (S * (d * V d l)) → Bool)
    (x₀ : X d l) {A : ℝ} (hA : 0 ≤ A) :
    (∑ y : X d l, coupledKilledProd d l S T ω ω₂ x₀ A y x₀) =
      if ∀ r ≤ S * (d * V d l), trajFwd (coupledPerm d l S T ω ω₂) x₀ r ∈ ballT d l x₀ A
      then 1 else 0 := by
  let K := S * (d * V d l)
  let π := coupledPerm d l S T ω ω₂
  have hx0_in : x₀ ∈ ballT d l x₀ A := by
    simp [ballT, rhoT_self, hA]
  have hprefix (r : ℕ) (hr : r ≤ K) :
      (((List.finRange r).reverse.map fun j : Fin r =>
          projBall d l x₀ A * permMatX (π ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) * projBall d l x₀ A).prod).mulVec
        (fun y => if y = x₀ then (1 : ℝ) else 0) =
      if ∀ i ≤ r, trajFwd π x₀ i ∈ ballT d l x₀ A then
        (fun y => if y = trajFwd π x₀ r then (1 : ℝ) else 0)
      else 0 := by
    induction r with
    | zero =>
      simp only [List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
        Matrix.one_mulVec, Nat.le_zero, forall_eq, trajFwd, hx0_in, ↓reduceIte]
      rfl
    | succ r ih =>
      have hr' : r ≤ K := Nat.le_of_succ_le hr
      have hr_lt : r < K := hr
      have hlist :
          ((List.finRange (r + 1)).reverse.map fun j : Fin (r + 1) =>
              projBall d l x₀ A * permMatX (π ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) * projBall d l x₀ A).prod =
          (projBall d l x₀ A * permMatX (π ⟨r, hr_lt⟩) * projBall d l x₀ A) *
            ((List.finRange r).reverse.map fun j : Fin r =>
              projBall d l x₀ A * permMatX (π ⟨j.val, lt_of_lt_of_le j.isLt hr'⟩) * projBall d l x₀ A).prod := by
        simp only [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]
        rfl
      rw [hlist, ← Matrix.mulVec_mulVec, ih hr']
      by_cases hstay : ∀ i ≤ r, trajFwd π x₀ i ∈ ballT d l x₀ A
      · rw [ite_eq_left hstay]
        have hr_in : trajFwd π x₀ r ∈ ballT d l x₀ A := hstay r le_rfl
        have hP1 : (projBall d l x₀ A).mulVec (fun y => if y = trajFwd π x₀ r then (1 : ℝ) else 0) =
            fun y => if y = trajFwd π x₀ r then (1 : ℝ) else 0 := by
          funext y; rw [projBall_mulVec]; by_cases hy : y = trajFwd π x₀ r
          · subst hy; simp [hr_in]
          · simp [hy]
        have htr_succ : trajFwd π x₀ (r + 1) = π ⟨r, hr_lt⟩ (trajFwd π x₀ r) := by
          change (if hr' : r < K then π ⟨r, hr'⟩ (trajFwd π x₀ r) else trajFwd π x₀ r) = _
          rw [dite_eq_left hr_lt]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP1,
          permMatX_mulVec_delta, ← htr_succ]
        by_cases hnext : trajFwd π x₀ (r + 1) ∈ ballT d l x₀ A
        · have hall : ∀ i ≤ r + 1, trajFwd π x₀ i ∈ ballT d l x₀ A := fun i hi => by
            rcases Nat.le_succ_iff.mp hi with h | rfl
            · exact hstay i h
            · exact hnext
          rw [ite_eq_left hall]
          funext y; rw [projBall_mulVec]; by_cases hy : y = trajFwd π x₀ (r + 1)
          · subst hy; simp [hnext]
          · simp [hy]
        · have hnot : ¬ ∀ i ≤ r + 1, trajFwd π x₀ i ∈ ballT d l x₀ A := fun h => hnext (h (r + 1) le_rfl)
          rw [ite_eq_right hnot]
          funext y; rw [projBall_mulVec]; by_cases hy : y = trajFwd π x₀ (r + 1)
          · subst hy; simp [hnext]
          · simp [hy]
      · have hnot : ¬ ∀ i ≤ r + 1, trajFwd π x₀ i ∈ ballT d l x₀ A :=
          fun h => hstay fun i hi => h i (Nat.le_succ_of_le hi)
        rw [ite_eq_right hstay, ite_eq_right hnot, Matrix.mulVec_zero]
  have hcol (y : X d l) :
      coupledKilledProd d l S T ω ω₂ x₀ A y x₀ =
        (coupledKilledProd d l S T ω ω₂ x₀ A).mulVec (fun z => if z = x₀ then (1 : ℝ) else 0) y := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro z _ hz; simp [hz]
    · intro hm; exact absurd (Finset.mem_univ x₀) hm
  simp only [hcol]
  have hK := hprefix K le_rfl
  change (∑ y : X d l, (coupledKilledProd d l S T ω ω₂ x₀ A).mulVec
    (fun z => if z = x₀ then (1 : ℝ) else 0) y) = _
  have heq_mat : ((List.finRange K).reverse.map fun j : Fin K =>
      projBall d l x₀ A * permMatX (π ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩) * projBall d l x₀ A).prod =
      coupledKilledProd d l S T ω ω₂ x₀ A := rfl
  rw [← heq_mat, hK]
  split_ifs <;> simp

private lemma sum_coupledKilledProd_row_eq {d l S : ℕ} (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin (S * (d * V d l)) → Bool)
    (x₀ : X d l) {A : ℝ} (hA : 0 ≤ A) :
    (∑ y : X d l, coupledKilledProd d l S T ω ω₂ x₀ A x₀ y) =
      if ∀ m ≤ S * (d * V d l), trajBack (coupledPerm d l S T ω ω₂) x₀ m ∈ ballT d l x₀ A
      then 1 else 0 := by
  let K := S * (d * V d l)
  let π := coupledPerm d l S T ω ω₂
  have hx0_in : x₀ ∈ ballT d l x₀ A := by simp [ballT, rhoT_self, hA]
  -- Transpose of `coupledKilledProd` equals reverse-order product of the same symmetric factors
  have htr_prod : (coupledKilledProd d l S T ω ω₂ x₀ A).transpose =
      ((List.finRange K).reverse.map fun j : Fin K =>
        projBall d l x₀ A * permMatX (π ⟨K - 1 - j.val, by omega⟩) * projBall d l x₀ A).prod := by
    unfold coupledKilledProd
    have htr_list : ∀ L : List (Matrix (X d l) (X d l) ℝ),
        L.prod.transpose = (L.reverse.map Matrix.transpose).prod := by
      intro L
      induction L with
      | nil => simp
      | cons M Ms ih =>
        simp [List.prod_cons, Matrix.transpose_mul, List.reverse_cons, List.map_append,
          List.prod_append, ih]
    rw [htr_list, ← List.map_reverse, List.reverse_reverse, List.map_map]
    congr 1
    refine List.ext_getElem (by simp [K]) fun i hi1 hi2 => ?_
    simp only [List.length_map, List.length_reverse, List.length_finRange] at hi1 hi2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange,
      List.length_finRange, Function.comp_apply]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, projBall_transpose,
      permMatX_coupledPerm_transpose, Matrix.mul_assoc]
    congr 4
    apply Fin.ext; dsimp [K]; omega
  have hprefix (r : ℕ) (hr : r ≤ K) :
      (((List.finRange r).reverse.map fun j : Fin r =>
          projBall d l x₀ A * permMatX (π ⟨K - 1 - j.val, by omega⟩) * projBall d l x₀ A).prod).mulVec
        (fun y => if y = x₀ then (1 : ℝ) else 0) =
      if ∀ i ≤ r, trajBack π x₀ i ∈ ballT d l x₀ A then
        (fun y => if y = trajBack π x₀ r then (1 : ℝ) else 0)
      else 0 := by
    induction r with
    | zero =>
      simp only [List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
        Matrix.one_mulVec, Nat.le_zero, forall_eq, trajBack, hx0_in, ↓reduceIte]
      rfl
    | succ r ih =>
      have hr' : r ≤ K := Nat.le_of_succ_le hr
      have hr_lt : r < K := hr
      have hlist :
          ((List.finRange (r + 1)).reverse.map fun j : Fin (r + 1) =>
              projBall d l x₀ A * permMatX (π ⟨K - 1 - j.val, by omega⟩) * projBall d l x₀ A).prod =
          (projBall d l x₀ A * permMatX (π ⟨K - 1 - r, by omega⟩) * projBall d l x₀ A) *
            ((List.finRange r).reverse.map fun j : Fin r =>
              projBall d l x₀ A * permMatX (π ⟨K - 1 - j.val, by omega⟩) * projBall d l x₀ A).prod := by
        simp only [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map]
        rfl
      rw [hlist, ← Matrix.mulVec_mulVec, ih hr']
      by_cases hstay : ∀ i ≤ r, trajBack π x₀ i ∈ ballT d l x₀ A
      · rw [ite_eq_left hstay]
        have hr_in : trajBack π x₀ r ∈ ballT d l x₀ A := hstay r le_rfl
        have hP1 : (projBall d l x₀ A).mulVec (fun y => if y = trajBack π x₀ r then (1 : ℝ) else 0) =
            fun y => if y = trajBack π x₀ r then (1 : ℝ) else 0 := by
          funext y; rw [projBall_mulVec]; by_cases hy : y = trajBack π x₀ r
          · subst hy; simp [hr_in]
          · simp [hy]
        have htr_succ : trajBack π x₀ (r + 1) = π ⟨K - 1 - r, by omega⟩ (trajBack π x₀ r) := by
          change (if hr' : r < K then π ⟨K - 1 - r, by omega⟩ (trajBack π x₀ r) else trajBack π x₀ r) = _
          rw [dite_eq_left hr_lt]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP1,
          permMatX_mulVec_delta, ← htr_succ]
        by_cases hnext : trajBack π x₀ (r + 1) ∈ ballT d l x₀ A
        · have hall : ∀ i ≤ r + 1, trajBack π x₀ i ∈ ballT d l x₀ A := fun i hi => by
            rcases Nat.le_succ_iff.mp hi with h | rfl
            · exact hstay i h
            · exact hnext
          rw [ite_eq_left hall]
          funext y; rw [projBall_mulVec]; by_cases hy : y = trajBack π x₀ (r + 1)
          · subst hy; simp [hnext]
          · simp [hy]
        · have hnot : ¬ ∀ i ≤ r + 1, trajBack π x₀ i ∈ ballT d l x₀ A := fun h => hnext (h (r + 1) le_rfl)
          rw [ite_eq_right hnot]
          funext y; rw [projBall_mulVec]; by_cases hy : y = trajBack π x₀ (r + 1)
          · subst hy; simp [hnext]
          · simp [hy]
      · have hnot : ¬ ∀ i ≤ r + 1, trajBack π x₀ i ∈ ballT d l x₀ A :=
          fun h => hstay fun i hi => h i (Nat.le_succ_of_le hi)
        rw [ite_eq_right hstay, ite_eq_right hnot, Matrix.mulVec_zero]
  have hrow (y : X d l) :
      coupledKilledProd d l S T ω ω₂ x₀ A x₀ y =
        (coupledKilledProd d l S T ω ω₂ x₀ A).transpose.mulVec
          (fun z => if z = x₀ then (1 : ℝ) else 0) y := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro z _ hz; simp [hz]
    · intro hm; exact absurd (Finset.mem_univ x₀) hm
  simp only [hrow, htr_prod]
  rw [hprefix K le_rfl]
  split_ifs <;> simp

/-- One directed lattice step from vertex `v` along `(dir : Fin d × Bool)`, returning `(nextVertex, edge)`. -/
private def stepDir (d l : ℕ) (v : X d l) (dir : Fin d × Bool) : X d l × E d l :=
  if dir.2 then
    (tip (v, dir.1), (v, dir.1))
  else
    let u : X d l := fun i => v i - if i = dir.1 then 1 else 0
    (u, (u, dir.1))

private lemma exists_stepDir_of_step_ne {d l : ℕ} {e : E d l} {v : X d l}
    (hne : step d l e v ≠ v) :
    ∃ dir : Fin d × Bool, stepDir d l v dir = (step d l e v, e) := by
  have hmem : v = e.1 ∨ v = tip e := by
    by_contra hnot
    push Not at hnot
    apply hne
    unfold step
    exact Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2
  rcases hmem with rfl | rfl
  · refine ⟨(e.2, true), ?_⟩
    simp only [stepDir, ↓reduceIte, step, Equiv.swap_apply_left]
  · refine ⟨(e.2, false), ?_⟩
    have hu : (fun i => tip e i - if i = e.2 then 1 else 0) = e.1 := by
      funext i; unfold tip; split_ifs <;> ring
    simp only [stepDir, Bool.false_eq_true, ↓reduceIte, hu, step, Equiv.swap_apply_right]

/-- Sequence of vertices along a direction path `dirs : Fin j → Fin d × Bool` starting at `x₀`. -/
private def pathVert {d l j : ℕ} (x₀ : X d l) (dirs : Fin j → Fin d × Bool) : ℕ → X d l
  | 0 => x₀
  | r + 1 => if hr : r < j then (stepDir d l (pathVert x₀ dirs r) (dirs ⟨r, hr⟩)).1 else pathVert x₀ dirs r

/-- Edge traversed at step `a : Fin j` of direction path `dirs` starting at `x₀`. -/
private def pathEdge {d l j : ℕ} (x₀ : X d l) (dirs : Fin j → Fin d × Bool) (a : Fin j) : E d l :=
  (stepDir d l (pathVert x₀ dirs a.val) (dirs a)).2

/-- Stars-and-bars bound: at most `choose (S + j - 1) j` monotone functions `Fin j → Fin S`. -/
private lemma card_monotone_fin_le {S j : ℕ} (hS : 1 ≤ S) :
    (Finset.univ.filter (fun s : Fin j → Fin S => Monotone s)).card ≤ Nat.choose (S + j - 1) j := by
  let enc : (Fin j → Fin S) → Finset (Fin (S + j - 1)) := fun s =>
    Finset.univ.image fun a : Fin j => ⟨(s a).val + a.val, by have := (s a).isLt; have := a.isLt; omega⟩
  have henc_inj_inner (s : Fin j → Fin S) (hs : Monotone s) :
      Function.Injective (fun a : Fin j =>
        (⟨(s a).val + a.val, by have := (s a).isLt; have := a.isLt; omega⟩ : Fin (S + j - 1))) := by
    intro a b hab
    have hv : (s a).val + a.val = (s b).val + b.val := congrArg Fin.val hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have : (s a).val ≤ (s b).val := hs hlt.le
      have : a.val < b.val := hlt
      omega
    · rfl
    · have : (s b).val ≤ (s a).val := hs hgt.le
      have : b.val < a.val := hgt
      omega
  have hmaps : ∀ s ∈ Finset.univ.filter (fun s : Fin j → Fin S => Monotone s),
      enc s ∈ (Finset.univ : Finset (Fin (S + j - 1))).powersetCard j := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    dsimp only [enc]
    rw [Finset.card_image_of_injective _ (henc_inj_inner s hs), Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn enc ↑(Finset.univ.filter (fun s : Fin j → Fin S => Monotone s)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    -- Recover s₁ = s₂ by comparing the sorted lists / order embeddings
    let f₁ : Fin j ↪o Fin (S + j - 1) :=
      OrderEmbedding.ofStrictMono
        (fun a => ⟨(s₁ a).val + a.val, by have := (s₁ a).isLt; have := a.isLt; omega⟩)
        (fun a b hab => by
          have : (s₁ a).val ≤ (s₁ b).val := hs₁ hab.le
          have : a.val < b.val := hab
          change (s₁ a).val + a.val < (s₁ b).val + b.val; omega)
    let f₂ : Fin j ↪o Fin (S + j - 1) :=
      OrderEmbedding.ofStrictMono
        (fun a => ⟨(s₂ a).val + a.val, by have := (s₂ a).isLt; have := a.isLt; omega⟩)
        (fun a b hab => by
          have : (s₂ a).val ≤ (s₂ b).val := hs₂ hab.le
          have : a.val < b.val := hab
          change (s₂ a).val + a.val < (s₂ b).val + b.val; omega)
    have hrange : Set.range f₁ = Set.range f₂ := by
      ext z
      have h1 : z ∈ Set.range f₁ ↔ z ∈ enc s₁ := by
        simp [enc, f₁]; rfl
      have h2 : z ∈ Set.range f₂ ↔ z ∈ enc s₂ := by
        simp [enc, f₂]; rfl
      rw [h1, h2, heq]
    have hf_eq : f₁ = f₂ := by
      -- Two strictly monotone functions from Fin j with the same image are equal!
      have hstep : ∀ (a : ℕ) (ha : a < j), f₁ ⟨a, ha⟩ = f₂ ⟨a, ha⟩ := by
        intro a
        induction a using Nat.strong_induction_on with
        | _ a ih =>
          intro ha
          have hmem1 : f₁ ⟨a, ha⟩ ∈ Set.range f₂ := hrange ▸ ⟨⟨a, ha⟩, rfl⟩
          have hmem2 : f₂ ⟨a, ha⟩ ∈ Set.range f₁ := hrange.symm ▸ ⟨⟨a, ha⟩, rfl⟩
          rcases hmem1 with ⟨b₂, hb₂⟩
          rcases hmem2 with ⟨b₁, hb₁⟩
          have hb2_ge : a ≤ b₂.val := by
            by_contra hlt; push Not at hlt
            have hprev := ih b₂.val hlt b₂.isLt
            have hlt_f : f₁ ⟨b₂.val, b₂.isLt⟩ < f₁ ⟨a, ha⟩ := f₁.strictMono (by exact hlt)
            rw [hprev, hb₂] at hlt_f
            exact lt_irrefl _ hlt_f
          have hb1_ge : a ≤ b₁.val := by
            by_contra hlt; push Not at hlt
            have hprev := ih b₁.val hlt b₁.isLt
            have hlt_f : f₂ ⟨b₁.val, b₁.isLt⟩ < f₂ ⟨a, ha⟩ := f₂.strictMono (by exact hlt)
            rw [← hprev, hb₁] at hlt_f
            exact lt_irrefl _ hlt_f
          have hle1 : f₂ ⟨a, ha⟩ ≤ f₁ ⟨a, ha⟩ := by
            rw [← hb₂]; exact f₂.monotone hb2_ge
          have hle2 : f₁ ⟨a, ha⟩ ≤ f₂ ⟨a, ha⟩ := by
            rw [← hb₁]; exact f₁.monotone hb1_ge
          exact le_antisymm hle2 hle1
      ext a; exact congrArg Fin.val (hstep a.val a.isLt)
    funext a
    have hv : (s₁ a).val + a.val = (s₂ a).val + a.val :=
      congrArg Fin.val (congrArg (fun f => f a) hf_eq)
    exact Fin.ext (by omega)
  calc (Finset.univ.filter (fun s : Fin j → Fin S => Monotone s)).card
      ≤ ((Finset.univ : Finset (Fin (S + j - 1))).powersetCard j).card :=
        Finset.card_le_card_of_injOn enc hmaps hinj
    _ = Nat.choose (S + j - 1) j := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_antitone_fin_le {S j : ℕ} (hS : 1 ≤ S) :
    (Finset.univ.filter (fun s : Fin j → Fin S => Antitone s)).card ≤ Nat.choose (S + j - 1) j := by
  have heq : (Finset.univ.filter (fun s : Fin j → Fin S => Antitone s)).card =
      (Finset.univ.filter (fun s : Fin j → Fin S => Monotone s)).card := by
    refine Finset.card_bij (fun s _ => fun a : Fin j => s a.rev) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      intro a b hab
      exact hs (Fin.rev_le_rev.mpr hab)
    · intro s₁ _ s₂ _ heq
      funext a
      have := congrFun heq a.rev
      simpa [Fin.rev_rev] using this
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨fun a => s a.rev, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a b hab
        exact hs (Fin.rev_le_rev.mpr hab)
      · funext a; simp [Fin.rev_rev]
  rw [heq]
  exact card_monotone_fin_le hS

/-- Extract a `j`-step witness `(dirs, slices)` from any trajectory escaping `ballT d l x₀ A`. -/
private lemma exists_exit_witness {d l S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (isFwd : Bool) (T : Finset (X d l)) (ω : Fin (netSwitches d l S) → Bool)
    (ω₂ : Fin (S * (d * V d l)) → Bool) (x₀ : X d l) {A : ℝ} (hA : 0 ≤ A)
    (idx : Fin (S * (d * V d l)) → Fin (S * (d * V d l)))
    (hidx_inj : Function.Injective idx)
    (hidx_mono : if isFwd then ∀ a b, a ≤ b → (idx a).val / (d * V d l) ≤ (idx b).val / (d * V d l)
                 else ∀ a b, a ≤ b → (idx b).val / (d * V d l) ≤ (idx a).val / (d * V d l))
    (f : ℕ → X d l) (hf0 : f 0 = x₀)
    (hf_step : ∀ r : Fin (S * (d * V d l)), f (r.val + 1) = coupledPerm d l S T ω ω₂ (idx r) (f r.val))
    (hexit : ∃ r ≤ S * (d * V d l), f r ∉ ballT d l x₀ A) :
    let j := Nat.floor A + 1
    ∃ (dirs : Fin j → Fin d × Bool) (slices : Fin j → Fin S),
      (if isFwd then Monotone slices else Antitone slices) ∧
      (let kOf : Fin j → Fin (S * (d * V d l)) :=
        fun a => sliceEdgeIdx (S := S) hd (slices a, pathEdge x₀ dirs a)
       Function.Injective kOf ∧ ∀ a : Fin j, (ω (swEdge d l S (kOf a)) || ω₂ (kOf a)) = true) := by
  intro j
  let K := S * (d * V d l)
  let moves : Finset (Fin K) := Finset.univ.filter fun r => f (r.val + 1) ≠ f r.val
  -- Distance from x₀ is bounded by number of moves before r
  have hdist_le (r : ℕ) (hr : r ≤ K) :
      rhoT d l (f r) x₀ ≤ ((moves.filter fun i : Fin K => i.val < r).card : ℝ) := by
    induction r with
    | zero => simp [hf0, rhoT_self]
    | succ r ih =>
      have hr' : r ≤ K := Nat.le_of_succ_le hr
      have hr_lt : r < K := hr
      by_cases hmv : f (r + 1) ≠ f r
      · have hstep_le : rhoT d l (f (r + 1)) (f r) ≤ 1 := by
          rw [hf_step ⟨r, hr_lt⟩]
          have hne : coupledPerm d l S T ω ω₂ (idx ⟨r, hr_lt⟩) (f r) ≠ f r := by
            rwa [← hf_step ⟨r, hr_lt⟩]
          rw [(coupledPerm_ne_imp d l S T ω ω₂ _ hne).2]
          exact rhoT_step_le_one d l _ _
        have htri : rhoT d l (f (r + 1)) x₀ ≤ rhoT d l (f r) x₀ + 1 :=
          (rhoT_triangle d l (f (r + 1)) (f r) x₀).trans (by linarith)
        have hcard : (moves.filter fun i : Fin K => i.val < r + 1).card =
            (moves.filter fun i : Fin K => i.val < r).card + 1 := by
          have heq : (moves.filter fun i : Fin K => i.val < r + 1) =
              insert ⟨r, hr_lt⟩ (moves.filter fun i : Fin K => i.val < r) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert, moves, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq'
              · exact Or.inr ⟨h1, hlt⟩
              · exact Or.inl (Fin.ext heq')
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨hmv, Nat.lt_succ_self r⟩
              · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
          rw [heq, Finset.card_insert_of_notMem]
          simp
        rw [hcard, Nat.cast_add, Nat.cast_one]
        linarith [ih hr']
      · push Not at hmv
        rw [hmv]
        have hsub : (moves.filter fun i : Fin K => i.val < r) ⊆
            (moves.filter fun i : Fin K => i.val < r + 1) := by
          intro i hi
          simp only [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩
        exact (ih hr').trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hcard_ge : j ≤ moves.card := by
    rcases hexit with ⟨r, hr, hnot⟩
    simp only [ballT, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    have h1 := hdist_le r hr
    have h2 : (moves.filter fun i : Fin K => i.val < r).card ≤ moves.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hlt : A < (moves.card : ℝ) := lt_of_lt_of_le hnot (h1.trans (Nat.cast_le.mpr h2))
    have hfl : Nat.floor A < moves.card := (Nat.floor_lt hA).mpr hlt
    omega
  -- Order-embed the first j moving steps
  let emb : Fin moves.card ↪o Fin K := moves.orderEmbOfFin rfl
  let rSeq : Fin j → Fin K := fun a => emb ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩
  have hrSeq_strict : StrictMono rSeq := fun a b hab => emb.strictMono (by exact hab)
  have hrSeq_mem (a : Fin j) : rSeq a ∈ moves := Finset.orderEmbOfFin_mem moves rfl _
  -- Between consecutive moving steps, f is constant!
  have hconst_between (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ K)
      (hno : ∀ i : Fin K, p ≤ i.val → i.val < q → i ∉ moves) :
      f q = f p := by
    induction q with
    | zero => have : p = 0 := Nat.eq_zero_of_le_zero hpq; rw [this]
    | succ q ih =>
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · rfl
      · have hq_not : (⟨q, hq⟩ : Fin K) ∉ moves := hno ⟨q, hq⟩ (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self q)
        simp only [moves, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq_not
        rw [hq_not]
        exact ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hq)
          fun i h1 h2 => hno i h1 (Nat.lt_succ_of_lt h2)
  have hf_at_r0 (hj : 0 < j) : f (rSeq ⟨0, hj⟩).val = x₀ := by
    rw [← hf0]
    refine hconst_between 0 (rSeq ⟨0, hj⟩).val (Nat.zero_le _) (rSeq ⟨0, hj⟩).isLt.le fun i _ hi hmem => ?_
    -- Any element of moves is ≥ emb 0
    obtain ⟨m, hm⟩ : ∃ m : Fin moves.card, emb m = i := by
      have hrange : Set.range emb = (moves : Set (Fin K)) := Finset.range_orderEmbOfFin moves rfl
      have : i ∈ Set.range emb := by rw [hrange]; exact hmem
      exact this
    have hle : emb ⟨0, lt_of_lt_of_le hj hcard_ge⟩ ≤ emb m := emb.monotone (Nat.zero_le _)
    rw [hm] at hle
    exact not_lt_of_ge hle hi
  have hf_at_succ (a : ℕ) (ha : a + 1 < j) :
      f (rSeq ⟨a + 1, ha⟩).val = f ((rSeq ⟨a, by omega⟩).val + 1) := by
    have hlt_r : (rSeq ⟨a, by omega⟩).val < (rSeq ⟨a + 1, ha⟩).val :=
      hrSeq_strict (show (⟨a, by omega⟩ : Fin j) < ⟨a + 1, ha⟩ by exact Nat.lt_succ_self a)
    refine hconst_between ((rSeq ⟨a, by omega⟩).val + 1) (rSeq ⟨a + 1, ha⟩).val
      (Nat.succ_le_of_lt hlt_r) (rSeq ⟨a + 1, ha⟩).isLt.le fun i hi1 hi2 hmem => ?_
    obtain ⟨m, hm⟩ : ∃ m : Fin moves.card, emb m = i := by
      have hrange : Set.range emb = (moves : Set (Fin K)) := Finset.range_orderEmbOfFin moves rfl
      have : i ∈ Set.range emb := by rw [hrange]; exact hmem
      exact this
    have h1 : (⟨a, lt_of_lt_of_le (by omega) hcard_ge⟩ : Fin moves.card) < m := by
      by_contra hle; push Not at hle
      have := emb.monotone hle
      rw [hm] at this
      have : i.val ≤ (rSeq ⟨a, by omega⟩).val := this
      omega
    have h2 : m < ⟨a + 1, lt_of_lt_of_le ha hcard_ge⟩ := by
      by_contra hge; push Not at hge
      have := emb.monotone hge
      rw [hm] at this
      have : (rSeq ⟨a + 1, ha⟩).val ≤ i.val := this
      omega
    change a < m.val at h1; change m.val < a + 1 at h2; omega
  -- Extract step direction at each move `a : Fin j`
  have hstep_a (a : Fin j) :
      (ω (swEdge d l S (idx (rSeq a))) || ω₂ (idx (rSeq a))) = true ∧
      ∃ dir : Fin d × Bool,
        stepDir d l (f (rSeq a).val) dir = (f ((rSeq a).val + 1), layerEdge d l S (idx (rSeq a))) := by
    have hmv : f ((rSeq a).val + 1) ≠ f (rSeq a).val :=
      (Finset.mem_filter.mp (hrSeq_mem a)).2
    have hne : coupledPerm d l S T ω ω₂ (idx (rSeq a)) (f (rSeq a).val) ≠ f (rSeq a).val := by
      rwa [← hf_step (rSeq a)]
    have hne_imp := coupledPerm_ne_imp d l S T ω ω₂ (idx (rSeq a)) hne
    refine ⟨hne_imp.1, ?_⟩
    have hst : step d l (layerEdge d l S (idx (rSeq a))) (f (rSeq a).val) ≠ f (rSeq a).val := by
      rwa [← hne_imp.2]
    rcases exists_stepDir_of_step_ne hst with ⟨dir, hdir⟩
    refine ⟨dir, ?_⟩
    rw [hdir, ← hne_imp.2, ← hf_step (rSeq a)]
  choose hbit_a dirs hdirs using hstep_a
  have hpathVert (a : ℕ) (ha : a < j) : pathVert x₀ dirs a = f (rSeq ⟨a, ha⟩).val := by
    induction a with
    | zero => exact (hf_at_r0 ha).symm
    | succ a ih =>
      have ha' : a < j := by omega
      have h1 : pathVert x₀ dirs (a + 1) = (stepDir d l (pathVert x₀ dirs a) (dirs ⟨a, ha'⟩)).1 := by
        change (if hr' : a < j then (stepDir d l (pathVert x₀ dirs a) (dirs ⟨a, hr'⟩)).1 else _) = _
        rw [dite_eq_left ha']
      rw [h1, ih ha', hdirs ⟨a, ha'⟩, ← hf_at_succ a ha]
  have hpathEdge (a : Fin j) : pathEdge x₀ dirs a = layerEdge d l S (idx (rSeq a)) := by
    unfold pathEdge
    rw [hpathVert a.val a.isLt, hdirs a]
  -- Define slice sequence
  have hdV_pos : 0 < d * V d l := Nat.mul_pos hd (V_pos d l)
  let slices : Fin j → Fin S := fun a =>
    ⟨(idx (rSeq a)).val / (d * V d l), Nat.div_lt_of_lt_mul
      (lt_of_lt_of_eq (idx (rSeq a)).isLt (mul_comm S (d * V d l)))⟩
  have hkOf_eq (a : Fin j) :
      sliceEdgeIdx (S := S) hd (slices a, pathEdge x₀ dirs a) = idx (rSeq a) := by
    rw [hpathEdge a]
    exact Equiv.apply_symm_apply (sliceEdgeIdx (S := S) hd) (idx (rSeq a))
  refine ⟨dirs, slices, ?_, ?_, ?_⟩
  · cases isFwd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hidx_mono ⊢
      intro a b hab
      exact hidx_mono (rSeq a) (rSeq b) (hrSeq_strict.monotone hab)
    · simp only [↓reduceIte] at hidx_mono ⊢
      intro a b hab
      exact hidx_mono (rSeq a) (rSeq b) (hrSeq_strict.monotone hab)
  · intro a b hab
    dsimp only at hab
    rw [hkOf_eq a, hkOf_eq b] at hab
    exact hrSeq_strict.injective (hidx_inj hab)
  · intro a
    dsimp only
    rw [hkOf_eq a]
    exact hbit_a a

/-- Combinatorial union bound for BOTH forward and backward discrete killed exit masses. -/
lemma sum_swMass_discExit_le {d l S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Finset (X d l)) (x₀ : X d l) {A : ℝ} (hA : 0 ≤ A) :
    let j := Nat.floor A + 1
    (∑ ω : Fin (netSwitches d l S) → Bool, swMass d l S β q ω *
        (1 - ∑ y : X d l, discKilledKernel d l S β T ω x₀ A y x₀)) ≤
      (2 * (d : ℝ)) ^ j * (Nat.choose (S + j - 1) j : ℝ) * (2 * β / (S : ℝ)) ^ j ∧
    (∑ ω : Fin (netSwitches d l S) → Bool, swMass d l S β q ω *
        (1 - ∑ y : X d l, discKilledKernel d l S β T ω x₀ A x₀ y)) ≤
      (2 * (d : ℝ)) ^ j * (Nat.choose (S + j - 1) j : ℝ) * (2 * β / (S : ℝ)) ^ j := by
  intro j
  set K := S * (d * V d l)
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h2p : 1 - (Real.exp (-(β / (S : ℝ)))) ^ 2 ≤ 2 * β / (S : ℝ) := by
    rw [← Real.exp_nat_mul]
    have h1 := Real.add_one_le_exp (-(2 * β / (S : ℝ)))
    have h2 : (2 : ℕ) * (-(β / (S : ℝ))) = -(2 * β / (S : ℝ)) := by push_cast; ring
    rw [h2]; linarith
  have h2p_nn : 0 ≤ 1 - (Real.exp (-(β / (S : ℝ)))) ^ 2 := by
    have hle : Real.exp (-(β / (S : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hβ.le hSpos.le))
    nlinarith [Real.exp_pos (-(β / (S : ℝ)))]
  -- Common proof for forward (`isFwd = true`) and backward (`isFwd = false`)
  have hmain (isFwd : Bool) :
      (∑ ω : Fin (netSwitches d l S) → Bool, swMass d l S β q ω *
        (1 - ∑ y : X d l, if isFwd then discKilledKernel d l S β T ω x₀ A y x₀
                           else discKilledKernel d l S β T ω x₀ A x₀ y)) ≤
      (2 * (d : ℝ)) ^ j * (Nat.choose (S + j - 1) j : ℝ) * (2 * β / (S : ℝ)) ^ j := by
    let sliceSet : Finset (Fin j → Fin S) :=
      Finset.univ.filter fun s => if isFwd then Monotone s else Antitone s
    let witnessSet : Finset ((Fin j → Fin d × Bool) × (Fin j → Fin S)) :=
      (Finset.univ : Finset (Fin j → Fin d × Bool)) ×ˢ sliceSet
    let kOf : (Fin j → Fin d × Bool) × (Fin j → Fin S) → Fin j → Fin K :=
      fun ⟨dirs, slices⟩ a => sliceEdgeIdx (S := S) hd (slices a, pathEdge x₀ dirs a)
    -- Step 1: Rewrite via coupled `ω₂` expectation
    have hrew (ω : Fin (netSwitches d l S) → Bool) :
        1 - (∑ y : X d l, if isFwd then discKilledKernel d l S β T ω x₀ A y x₀
                          else discKilledKernel d l S β T ω x₀ A x₀ y) =
        ∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
          (1 - ∑ y : X d l, if isFwd then coupledKilledProd d l S T ω ω₂ x₀ A y x₀
                            else coupledKilledProd d l S T ω ω₂ x₀ A x₀ y) := by
      have hdisc := sum_edgeMass_coupledKilledProd_eq d l S β T ω x₀ A
      have hsum_y : (∑ y : X d l, if isFwd then discKilledKernel d l S β T ω x₀ A y x₀
                                  else discKilledKernel d l S β T ω x₀ A x₀ y) =
          ∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
            (∑ y : X d l, if isFwd then coupledKilledProd d l S T ω ω₂ x₀ A y x₀
                          else coupledKilledProd d l S T ω ω₂ x₀ A x₀ y) := by
        rw [← hdisc]
        cases isFwd
        · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω₂ _ => by rw [Finset.mul_sum]
        · simp only [↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω₂ _ => by rw [Finset.mul_sum]
      calc 1 - (∑ y : X d l, if isFwd then discKilledKernel d l S β T ω x₀ A y x₀
                             else discKilledKernel d l S β T ω x₀ A x₀ y)
          = (∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂) -
              ∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
                (∑ y : X d l, if isFwd then coupledKilledProd d l S T ω ω₂ x₀ A y x₀
                              else coupledKilledProd d l S T ω ω₂ x₀ A x₀ y) := by
            rw [sum_edgeMass_eq_one, hsum_y]
        _ = ∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
              (1 - ∑ y : X d l, if isFwd then coupledKilledProd d l S T ω ω₂ x₀ A y x₀
                                else coupledKilledProd d l S T ω ω₂ x₀ A x₀ y) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ω₂ _ => by ring
    -- Step 2: Pointwise union bound for fixed `(ω, ω₂)`
    have hpt (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin K → Bool) :
        1 - (∑ y : X d l, if isFwd then coupledKilledProd d l S T ω ω₂ x₀ A y x₀
                          else coupledKilledProd d l S T ω ω₂ x₀ A x₀ y) ≤
        ∑ w ∈ witnessSet,
          if Function.Injective (kOf w) ∧ ∀ a : Fin j, (ω (swEdge d l S (kOf w a)) || ω₂ (kOf w a)) = true
          then (1 : ℝ) else 0 := by
      have hind_eq : 1 - (∑ y : X d l, if isFwd then coupledKilledProd d l S T ω ω₂ x₀ A y x₀
                                       else coupledKilledProd d l S T ω ω₂ x₀ A x₀ y) =
          if (if isFwd then ∃ r ≤ K, trajFwd (coupledPerm d l S T ω ω₂) x₀ r ∉ ballT d l x₀ A
              else ∃ m ≤ K, trajBack (coupledPerm d l S T ω ω₂) x₀ m ∉ ballT d l x₀ A)
          then 1 else 0 := by
        cases isFwd
        · simp only [Bool.false_eq_true, ↓reduceIte, sum_coupledKilledProd_row_eq T ω ω₂ x₀ hA]
          by_cases h : ∀ m ≤ K, trajBack (coupledPerm d l S T ω ω₂) x₀ m ∈ ballT d l x₀ A
          · have hnot : ¬ ∃ m ≤ K, trajBack (coupledPerm d l S T ω ω₂) x₀ m ∉ ballT d l x₀ A := by
              push Not; exact h
            rw [ite_eq_left h, ite_eq_right hnot]; norm_num
          · have hex : ∃ m ≤ K, trajBack (coupledPerm d l S T ω ω₂) x₀ m ∉ ballT d l x₀ A := by
              push Not at h; exact h
            rw [ite_eq_right h, ite_eq_left hex]; norm_num
        · simp only [↓reduceIte, sum_coupledKilledProd_col_eq T ω ω₂ x₀ hA]
          by_cases h : ∀ r ≤ K, trajFwd (coupledPerm d l S T ω ω₂) x₀ r ∈ ballT d l x₀ A
          · have hnot : ¬ ∃ r ≤ K, trajFwd (coupledPerm d l S T ω ω₂) x₀ r ∉ ballT d l x₀ A := by
              push Not; exact h
            rw [ite_eq_left h, ite_eq_right hnot]; norm_num
          · have hex : ∃ r ≤ K, trajFwd (coupledPerm d l S T ω ω₂) x₀ r ∉ ballT d l x₀ A := by
              push Not at h; exact h
            rw [ite_eq_right h, ite_eq_left hex]; norm_num
      rw [hind_eq]
      by_cases hex : if isFwd then ∃ r ≤ K, trajFwd (coupledPerm d l S T ω ω₂) x₀ r ∉ ballT d l x₀ A
                     else ∃ m ≤ K, trajBack (coupledPerm d l S T ω ω₂) x₀ m ∉ ballT d l x₀ A
      · rw [ite_eq_left hex]
        -- Produce one witness w₀ ∈ witnessSet whose indicator is 1!
        have hex_w : ∃ w₀ ∈ witnessSet,
            Function.Injective (kOf w₀) ∧
            ∀ a : Fin j, (ω (swEdge d l S (kOf w₀ a)) || ω₂ (kOf w₀ a)) = true := by
          cases isFwd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hex
            let idxB : Fin K → Fin K := fun r => ⟨K - 1 - r.val, by omega⟩
            have hidxB_inj : Function.Injective idxB := fun a b h => by
              have hv := congrArg Fin.val h; dsimp [idxB] at hv
              exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
            have hidxB_anti : ∀ a b : Fin K, a ≤ b →
                (idxB b).val / (d * V d l) ≤ (idxB a).val / (d * V d l) := fun a b hab =>
              Nat.div_le_div_right (by dsimp [idxB]; have := a.isLt; have := b.isLt; omega)
            have hstepB (r : Fin K) :
                trajBack (coupledPerm d l S T ω ω₂) x₀ (r.val + 1) =
                  coupledPerm d l S T ω ω₂ (idxB r) (trajBack (coupledPerm d l S T ω ω₂) x₀ r.val) := by
              change (if hr : r.val < K then _ else _) = _
              rw [dite_eq_left r.isLt]
            obtain ⟨dirs, slices, hanti, hinj, hbits⟩ :=
              exists_exit_witness hd hS false T ω ω₂ x₀ hA idxB hidxB_inj
                (by simpa using hidxB_anti)
                (trajBack (coupledPerm d l S T ω ω₂) x₀) rfl hstepB hex
            simp only [Bool.false_eq_true, ↓reduceIte] at hanti
            exact ⟨(dirs, slices), Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hanti]⟩⟩, hinj, hbits⟩
          · simp only [↓reduceIte] at hex
            have hidxF_mono : ∀ a b : Fin K, a ≤ b → a.val / (d * V d l) ≤ b.val / (d * V d l) :=
              fun a b hab => Nat.div_le_div_right hab
            have hstepF (r : Fin K) :
                trajFwd (coupledPerm d l S T ω ω₂) x₀ (r.val + 1) =
                  coupledPerm d l S T ω ω₂ r (trajFwd (coupledPerm d l S T ω ω₂) x₀ r.val) := by
              change (if hr : r.val < K then _ else _) = _
              rw [dite_eq_left r.isLt]
            obtain ⟨dirs, slices, hmono, hinj, hbits⟩ :=
              exists_exit_witness hd hS true T ω ω₂ x₀ hA id Function.injective_id
                (by simpa using hidxF_mono)
                (trajFwd (coupledPerm d l S T ω ω₂) x₀) rfl hstepF hex
            simp only [↓reduceIte] at hmono
            exact ⟨(dirs, slices), Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hmono]⟩⟩, hinj, hbits⟩
        rcases hex_w with ⟨w₀, hw₀_mem, hw₀_ok⟩
        have h1_le : (if Function.Injective (kOf w₀) ∧
              ∀ a : Fin j, (ω (swEdge d l S (kOf w₀ a)) || ω₂ (kOf w₀ a)) = true
            then (1 : ℝ) else 0) ≤
            ∑ w ∈ witnessSet,
              if Function.Injective (kOf w) ∧
                ∀ a : Fin j, (ω (swEdge d l S (kOf w a)) || ω₂ (kOf w a)) = true
              then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun w => if Function.Injective (kOf w) ∧
                ∀ a : Fin j, (ω (swEdge d l S (kOf w a)) || ω₂ (kOf w a)) = true
              then (1 : ℝ) else 0)
            (fun w _ => by split_ifs <;> norm_num) hw₀_mem
        simpa only [ite_eq_left hw₀_ok] using h1_le
      · rw [ite_eq_right hex]
        exact Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
    -- Step 3: Average the pointwise bound over `(ω, ω₂)` and swap sums
    calc (∑ ω : Fin (netSwitches d l S) → Bool, swMass d l S β q ω *
            (1 - ∑ y : X d l, if isFwd then discKilledKernel d l S β T ω x₀ A y x₀
                              else discKilledKernel d l S β T ω x₀ A x₀ y))
        = ∑ ω : Fin (netSwitches d l S) → Bool, swMass d l S β q ω *
            (∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
              (1 - ∑ y : X d l, if isFwd then coupledKilledProd d l S T ω ω₂ x₀ A y x₀
                                else coupledKilledProd d l S T ω ω₂ x₀ A x₀ y)) := by
          refine Finset.sum_congr rfl fun ω _ => by rw [hrew ω]
      _ ≤ ∑ ω : Fin (netSwitches d l S) → Bool, swMass d l S β q ω *
            (∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
              ∑ w ∈ witnessSet,
                if Function.Injective (kOf w) ∧
                  ∀ a : Fin j, (ω (swEdge d l S (kOf w a)) || ω₂ (kOf w a)) = true
                then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ω₂ _ => mul_le_mul_of_nonneg_left (hpt ω ω₂) (edgeMass_nonneg hβ.le ω₂))
            (swMass_nonneg hβ.le hq0 hq1 ω)
      _ = ∑ w ∈ witnessSet,
            (∑ ω : Fin (netSwitches d l S) → Bool, swMass d l S β q ω *
              (∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
                if Function.Injective (kOf w) ∧
                  ∀ a : Fin j, (ω (swEdge d l S (kOf w a)) || ω₂ (kOf w a)) = true
                then (1 : ℝ) else 0)) := by
          have hinner (ω : Fin (netSwitches d l S) → Bool) :
              (∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
                ∑ w ∈ witnessSet,
                  if Function.Injective (kOf w) ∧
                    ∀ a : Fin j, (ω (swEdge d l S (kOf w a)) || ω₂ (kOf w a)) = true
                  then (1 : ℝ) else 0) =
              ∑ w ∈ witnessSet, ∑ ω₂ : Fin K → Bool, edgeMass d l S β ω₂ *
                if Function.Injective (kOf w) ∧
                  ∀ a : Fin j, (ω (swEdge d l S (kOf w a)) || ω₂ (kOf w a)) = true
                then (1 : ℝ) else 0 := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          simp_rw [hinner, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _w ∈ witnessSet, (2 * β / (S : ℝ)) ^ j := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hinj : Function.Injective (kOf w)
          · let K_sub : Finset (Fin K) := Finset.univ.image (kOf w)
            have hcard_K : K_sub.card = j := by
              dsimp only [K_sub]
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
            have hiff (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin K → Bool) :
                (Function.Injective (kOf w) ∧
                  ∀ a : Fin j, (ω (swEdge d l S (kOf w a)) || ω₂ (kOf w a)) = true) ↔
                (∀ k ∈ K_sub, (ω (swEdge d l S k) || ω₂ k) = true) := by
              simp [hinj, K_sub]
            simp only [hiff]
            rw [sum_swMass_edgeMass_all_true d l S β q K_sub, hcard_K]
            exact pow_le_pow_left₀ h2p_nn h2p j
          · simp only [hinj, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
            positivity
      _ = (witnessSet.card : ℝ) * (2 * β / (S : ℝ)) ^ j := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (d : ℝ)) ^ j * (Nat.choose (S + j - 1) j : ℝ)) * (2 * β / (S : ℝ)) ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_w : witnessSet.card ≤ (2 * d) ^ j * Nat.choose (S + j - 1) j := by
            dsimp only [witnessSet]
            simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_bool, mul_comm d 2]
            refine Nat.mul_le_mul_left _ ?_
            cases isFwd
            · exact card_antitone_fin_le hS
            · exact card_monotone_fin_le hS
          have hcast : (witnessSet.card : ℝ) ≤ (((2 * d) ^ j * Nat.choose (S + j - 1) j : ℕ) : ℝ) :=
            Nat.cast_le.mpr hcard_w
          simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  exact ⟨by simpa using hmain true, by simpa using hmain false⟩

lemma sum_coupledKilledProd_bounds {d l S : ℕ} (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (ω₂ : Fin (S * (d * V d l)) → Bool)
    (x₀ : X d l) {A : ℝ} (hA : 0 ≤ A) :
    (0 ≤ ∑ y : X d l, coupledKilledProd d l S T ω ω₂ x₀ A y x₀ ∧
      (∑ y : X d l, coupledKilledProd d l S T ω ω₂ x₀ A y x₀) ≤ 1) ∧
    (0 ≤ ∑ y : X d l, coupledKilledProd d l S T ω ω₂ x₀ A x₀ y ∧
      (∑ y : X d l, coupledKilledProd d l S T ω ω₂ x₀ A x₀ y) ≤ 1) := by
  rw [sum_coupledKilledProd_col_eq T ω ω₂ x₀ hA, sum_coupledKilledProd_row_eq T ω ω₂ x₀ hA]
  constructor <;> (split_ifs <;> norm_num)

end WalkExitBound

end TothDust
