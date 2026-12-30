import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiHeatKernel
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision2

/-!
# Grid Coupling & Interchange Heat-Kernel / Collision Bounds

Links the continuous-time Poisson-bell interchange process from `proof.lean` to the finite-box
killed semigroups `Pkill` and `Psep` via uniform dyadic/rational grid discretization:
1. Shared data structures `InterchangeData`, `RWData`, `rwPos`, `clamp01`, `pathX`, `pathY`, `stitch`.
2. Abstract finite-Markov checkpoint sum lemma `sum_runSeq_checkpoints_eq_prod_mat_pow`.
3. Deterministic single-step lemma on `GoodGrid_int (M, K)` (`≤ 1` bell in `boxEdges d (M + 1)`
   per time slice) and exact matrix identities:
   - `interchange_stay_eq_Pkill`: `μ(StayAll_int ∩ End_int) = Pkill d r M β x y`
   - `interchange_good_stay_cyl_eq_Psep`: exact rational-grid cylinder formula `∏ j, Psep ...`
4. Box-exit decay `interchange_stay_compl_le`, interchange heat bounds `(24a)` & `(24b)`
   (`interchange_heat_bound`), and interchange collision bound (`collision_prob_bound_interchange`).
-/

namespace TothPTL

open Classical
open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-! ## Section 1: Exact process structures and path maps matching `proof.lean` -/

def interchangeQuiet {d : ℕ} {Ω : Type} (bells : Edge d → Ω → Finset ℝ) (ω : Ω)
    (x : Lat d) (s t : ℝ) : Prop :=
  ∀ e : Edge d, edgeTouches e x → ∀ u ∈ bells e ω, s < u → u < t → False

def interchangeStep {d : ℕ} {Ω : Type} (bells : Edge d → Ω → Finset ℝ) (ω : Ω)
    (p r : ℝ × Lat d) : Prop :=
  p.1 < r.1 ∧ interchangeQuiet bells ω p.2 p.1 r.1 ∧
    ∃ e : Edge d, r.1 ∈ bells e ω ∧
      ((p.2 = e.1 ∧ r.2 = edgeTip e) ∨ (p.2 = edgeTip e ∧ r.2 = e.1))

structure InterchangeData (d : ℕ) (β : ℝ) where
  Ω : Type
  instM : MeasurableSpace Ω
  μ : Measure Ω
  instP : IsProbabilityMeasure μ
  bells : Edge d → Ω → Finset ℝ
  hbells_mem : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β
  hcount_meas : ∀ e s t, @Measurable Ω ℕ instM inferInstance
    (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card)
  hcount_law : ∀ (n : ℕ) (edge : Fin n → Edge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
    (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
    (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
    (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
      ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
  π : ℝ → Ω → Equiv.Perm (Lat d)
  hπ_meas : ∀ t x, @Measurable Ω (Lat d) instM inferInstance (fun ω => π t ω x)
  hπ_path : ∀ t : ℝ, 0 ≤ t → t ≤ β →
    μ {ω | ¬ (∀ x y, π t ω x = y ↔
      (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (interchangeStep bells ω) (0, x) (a, y) ∧
       ∀ e, edgeTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0

instance instMeasurableSpaceInterchangeData {d : ℕ} {β : ℝ} (I : InterchangeData d β) :
    MeasurableSpace I.Ω := I.instM

instance instIsProbabilityMeasureInterchangeData {d : ℕ} {β : ℝ} (I : InterchangeData d β) :
    IsProbabilityMeasure I.μ := I.instP

structure RWData (d : ℕ) where
  Ξ : Type
  instM : MeasurableSpace Ξ
  ν : Measure Ξ
  instP : IsProbabilityMeasure ν
  N : (Fin d × Bool) → ℝ → Ξ → ℕ
  hN0_meas : ∀ i, @Measurable Ξ ℕ instM inferInstance (N i 0)
  hN_meas : ∀ i t, @Measurable Ξ ℕ instM inferInstance (N i t)
  hN0 : ∀ i ξ, N i 0 ξ = 0
  hN_mono : ∀ i ξ, Monotone (fun t => N i t ξ)
  hN_law : ∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a b : Fin n → ℝ) (k : Fin n → ℕ),
    (∀ i, 0 ≤ a i ∧ a i < b i) →
    (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
    (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
      ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)

instance instMeasurableSpaceRWData {d : ℕ} (R : RWData d) :
    MeasurableSpace R.Ξ := R.instM

instance instIsProbabilityMeasureRWData {d : ℕ} (R : RWData d) :
    IsProbabilityMeasure R.ν := R.instP

def bellCount {d : ℕ} {β : ℝ} (I : InterchangeData d β) (e : Edge d) (s t : ℝ) (ω : I.Ω) : ℕ :=
  ((I.bells e ω).filter (fun u => s < u ∧ u ≤ t)).card

def rwPos {d : ℕ} (R : RWData d) (x : Lat d) (ξ : R.Ξ) (t : ℝ) : Lat d :=
  fun i => x i + (R.N (i, true) t ξ : ℤ) - R.N (i, false) t ξ

def clamp01 (q : ℚ) : ℚ := min 1 (max 0 q)

lemma clamp01_nonneg (q : ℚ) : 0 ≤ clamp01 q := by
  unfold clamp01; exact le_min (by norm_num) (le_max_left 0 q)

lemma clamp01_le_one (q : ℚ) : clamp01 q ≤ 1 := by
  unfold clamp01; exact min_le_left 1 _

lemma clamp01_eq_self {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : clamp01 q = q := by
  unfold clamp01; rw [max_eq_right h0, min_eq_right h1]

def pathX {d r : ℕ} {β : ℝ} (I : InterchangeData d β) (x : Fin r → Lat d) (ω : I.Ω) :
    Fin r → ℚ → Lat d :=
  fun u q => I.π ((clamp01 q : ℝ) * β) ω (x u)

def pathY {d r : ℕ} (R : RWData d) (β : ℝ) (x : Fin r → Lat d) (ξ : Fin r → R.Ξ) :
    Fin r → ℚ → Lat d :=
  fun u q => rwPos R (x u) (ξ u) ((clamp01 q : ℝ) * β)

lemma measurable_rwPos {d : ℕ} (R : RWData d) (x : Lat d) (t : ℝ) :
    Measurable (fun ξ => rwPos R x ξ t) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h1 : Measurable (fun ξ => (R.N (i, true) t ξ : ℤ)) :=
    measurable_from_top.comp (R.hN_meas (i, true) t)
  have h2 : Measurable (fun ξ => (R.N (i, false) t ξ : ℤ)) :=
    measurable_from_top.comp (R.hN_meas (i, false) t)
  exact ((measurable_const.add h1).sub h2)

lemma measurable_pathX {d r : ℕ} {β : ℝ} (I : InterchangeData d β) (x : Fin r → Lat d) :
    Measurable (pathX I x) := by
  refine measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun q => ?_
  exact I.hπ_meas ((clamp01 q : ℝ) * β) (x u)

lemma measurable_pathY {d r : ℕ} (R : RWData d) (β : ℝ) (x : Fin r → Lat d) :
    Measurable (pathY R β x) := by
  refine measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun q => ?_
  exact (measurable_rwPos R (x u) ((clamp01 q : ℝ) * β)).comp (measurable_pi_apply u)

/-- Deterministic path stitching of `L` single-`[0, β]` segments into `ℕ × (ℚ → Lat d)`. -/
def stitch {d : ℕ} (L : ℕ) (hL : 0 < L) (g : Fin L → ℚ → Lat d) : ℕ × (ℚ → Lat d) :=
  (L, fun u : ℚ =>
    if _hu0 : u ≤ 0 then g ⟨0, hL⟩ 0
    else if _huL : (L : ℚ) ≤ u then g ⟨L - 1, by omega⟩ 1
    else
      let j : ℕ := ⌊u⌋₊
      if hj : j < L then g ⟨j, hj⟩ (u - (j : ℚ)) else g ⟨L - 1, by omega⟩ 1)

lemma measurable_stitch {d : ℕ} (L : ℕ) (hL : 0 < L) :
    Measurable (@stitch d L hL) := by
  refine Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun u => ?_)
  dsimp only [stitch]
  split_ifs with hu0 huL hj
  · exact (measurable_pi_apply (0 : ℚ)).comp (measurable_pi_apply (⟨0, hL⟩ : Fin L))
  · exact (measurable_pi_apply (1 : ℚ)).comp (measurable_pi_apply (⟨L - 1, by omega⟩ : Fin L))
  · exact (measurable_pi_apply (u - (⌊u⌋₊ : ℚ))).comp (measurable_pi_apply (⟨⌊u⌋₊, hj⟩ : Fin L))
  · exact (measurable_pi_apply (1 : ℚ)).comp (measurable_pi_apply (⟨L - 1, by omega⟩ : Fin L))

/-! ## Section 2: Abstract finite-Markov checkpoint sum identity & measure helpers -/

/-- Measure-theory helper: if `μ N = 0` and `A, B` agree off `N`, then `μ A = μ B`. -/
lemma measure_eq_of_ae_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N A B : Set Ω} (hN : μ N = 0) (h : ∀ ω, ω ∉ N → (ω ∈ A ↔ ω ∈ B)) :
    μ A = μ B := by
  have h1 : A ⊆ B ∪ N := fun ω hω => by
    by_cases hωN : ω ∈ N
    · exact Or.inr hωN
    · exact Or.inl ((h ω hωN).mp hω)
  have h2 : B ⊆ A ∪ N := fun ω hω => by
    by_cases hωN : ω ∈ N
    · exact Or.inr hωN
    · exact Or.inl ((h ω hωN).mpr hω)
  have hle1 : μ A ≤ μ B := (measure_mono h1).trans ((measure_union_le B N).trans (by rw [hN, add_zero]))
  have hle2 : μ B ≤ μ A := (measure_mono h2).trans ((measure_union_le A N).trans (by rw [hN, add_zero]))
  exact le_antisymm hle1 hle2

/-- Probability helper: `|(μ A).toReal - (μ (A ∩ G)).toReal| ≤ (μ Gᶜ).toReal`. -/
lemma abs_measure_toReal_sub_inter_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A G : Set Ω) :
    |(μ A).toReal - (μ (A ∩ G)).toReal| ≤ (μ Gᶜ).toReal := by
  have hle : (μ (A ∩ G)).toReal ≤ (μ A).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ A) (measure_mono Set.inter_subset_left)
  have hsub : A ⊆ (A ∩ G) ∪ Gᶜ := fun ω hω => by
    by_cases hG : ω ∈ G
    · exact Or.inl ⟨hω, hG⟩
    · exact Or.inr hG
  have hupper : (μ A).toReal ≤ (μ (A ∩ G)).toReal + (μ Gᶜ).toReal := by
    have h1 : μ A ≤ μ (A ∩ G) + μ Gᶜ := (measure_mono hsub).trans (measure_union_le (A ∩ G) Gᶜ)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h2
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

/-- Probability helper: finite disjoint union `.toReal` equals sum of `.toReal`. -/
lemma measure_toReal_biUnion_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {f : ι → Set Ω}
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hmeas : ∀ i ∈ s, MeasurableSet (f i)) :
    (μ (⋃ i ∈ s, f i)).toReal = ∑ i ∈ s, (μ (f i)).toReal := by
  rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]

/-- Probability helper: `(μ sᶜ).toReal = 1 - (μ s).toReal` for measurable `s`. -/
lemma measure_toReal_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    (μ sᶜ).toReal = 1 - (μ s).toReal := by
  rw [prob_compl_eq_one_sub hs, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- Run a sequence of `K` deterministic steps on an `Option S`-valued transition map. -/
def runSeq {S α : Type*} (step : α → S → Option S) : ∀ {K : ℕ}, (Fin K → α) → S → Option S
  | 0, _, x => some x
  | K + 1, σ, x => (runSeq step (fun k : Fin K => σ k.castSucc) x).bind (step (σ (Fin.last K)))

/-- Prefix of `runSeq` of length `t ≤ K`. -/
def runPrefix {S α : Type*} (step : α → S → Option S) {K : ℕ} (σ : Fin K → α)
    (t : ℕ) (ht : t ≤ K) (x : S) : Option S :=
  runSeq step (fun k : Fin t => σ ⟨k.1, lt_of_lt_of_le k.2 ht⟩) x

lemma runSeq_append {S α : Type*} (step : α → S → Option S) :
    ∀ {K₁ K₂ : ℕ} (σ₁ : Fin K₁ → α) (σ₂ : Fin K₂ → α) (x : S),
      runSeq step (Fin.append σ₁ σ₂) x = (runSeq step σ₁ x).bind (runSeq step σ₂) := by
  intro K₁ K₂
  induction K₂ with
  | zero =>
    intro σ₁ σ₂ x
    have h1 : Fin.append σ₁ σ₂ = σ₁ := by
      funext k
      have hk : k.1 < K₁ := by omega
      simp only [Fin.append, Fin.addCases, hk, ↓reduceDIte]
      exact congrArg σ₁ (Fin.ext rfl)
    simp [runSeq, h1]
  | succ K₂ ih =>
    intro σ₁ σ₂ x
    have hcast : (fun k : Fin (K₁ + K₂) => Fin.append σ₁ σ₂ k.castSucc) =
        Fin.append σ₁ (fun k : Fin K₂ => σ₂ k.castSucc) := by
      funext k
      simp only [Fin.append, Fin.addCases]
      by_cases hk : k.1 < K₁
      · simp only [Fin.val_castSucc, hk, ↓reduceDIte]
        exact congrArg σ₁ (Fin.ext rfl)
      · simp [hk]
        exact congrArg σ₂ (Fin.ext (by simp))
    have hlast : Fin.append σ₁ σ₂ (Fin.last (K₁ + K₂)) = σ₂ (Fin.last K₂) := by
      have h : (Fin.last (K₁ + K₂) : Fin (K₁ + (K₂ + 1))) = Fin.natAdd K₁ (Fin.last K₂) :=
        Fin.ext (by simp)
      rw [h, Fin.append_right]
    change (runSeq step (fun k : Fin (K₁ + K₂) => Fin.append σ₁ σ₂ k.castSucc) x).bind
        (step (Fin.append σ₁ σ₂ (Fin.last (K₁ + K₂)))) = _
    rw [hcast, hlast, ih σ₁ (fun k => σ₂ k.castSucc) x]
    cases runSeq step σ₁ x with
    | none => rfl
    | some y => rfl

/-- Single-block Markov path sum identity:
`∑ σ : Fin K → α, (if runSeq step σ x = some y then ∏ k, p (σ k) else 0) = (Q ^ K) x y`. -/
lemma sum_runSeq_eq_mat_pow {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    {step : α → S → Option S} {p : α → ℝ} {Q : Matrix S S ℝ}
    (hQ : ∀ x y : S, Q x y = ∑ a : α, if step a x = some y then p a else 0) :
    ∀ (K : ℕ) (x y : S),
      (∑ σ : Fin K → α, if runSeq step σ x = some y then ∏ k : Fin K, p (σ k) else 0) =
        (Q ^ K) x y := by
  intro K
  induction K with
  | zero =>
    intro x y
    have h1 : (∑ σ : Fin 0 → α, if runSeq step σ x = some y then ∏ k : Fin 0, p (σ k) else 0) =
        if x = y then 1 else 0 := by
      rw [Finset.sum_eq_single (fun i => Fin.elim0 i)
        (fun σ _ hne => absurd (funext fun i => Fin.elim0 i) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [runSeq]
    rw [h1, pow_zero, Matrix.one_apply]
  | succ K ih =>
    intro x y
    let e : (Fin (K + 1) → α) ≃ (Fin K → α) × α :=
      { toFun := fun σ => (fun k => σ k.castSucc, σ (Fin.last K))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun σ => by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp [Fin.snoc_castSucc]
        right_inv := fun q => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm : ∀ (σ' : Fin K → α) (a : α),
        (if runSeq step (e.symm (σ', a)) x = some y then ∏ k : Fin (K + 1), p (e.symm (σ', a) k) else 0) =
          ∑ z : S, (if runSeq step σ' x = some z then ∏ k : Fin K, p (σ' k) else 0) *
            (if step a z = some y then p a else 0) := fun σ' a => by
      have hprod : ∏ k : Fin (K + 1), p (e.symm (σ', a) k) = (∏ k : Fin K, p (σ' k)) * p a := by
        rw [Fin.prod_univ_castSucc]; simp [e, Fin.snoc_castSucc]
      have hrun : runSeq step (e.symm (σ', a)) x = (runSeq step σ' x).bind (step a) := by
        change (runSeq step (fun k => Fin.snoc (α := fun _ => α) σ' a k.castSucc) x).bind
          (step (Fin.snoc (α := fun _ => α) σ' a (Fin.last K))) = _
        have hcast : (fun k : Fin K => Fin.snoc (α := fun _ => α) σ' a k.castSucc) = σ' :=
          funext fun k => Fin.snoc_castSucc _ _ _
        rw [hcast, Fin.snoc_last]
      rw [hprod, hrun]
      cases hσ : runSeq step σ' x with
      | none => simp
      | some z₀ =>
        rw [Finset.sum_eq_single z₀
          (fun z _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [Option.bind_some, ↓reduceIte]
        split_ifs <;> ring
    simp_rw [hterm]
    trans ∑ z : S, (∑ σ' : Fin K → α, if runSeq step σ' x = some z then ∏ k : Fin K, p (σ' k) else 0) *
        (∑ a : α, if step a z = some y then p a else 0)
    · calc ∑ σ' : Fin K → α, ∑ a : α, ∑ z : S, _
          = ∑ σ' : Fin K → α, ∑ z : S, ∑ a : α, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ z : S, ∑ σ' : Fin K → α, ∑ a : α, _ := Finset.sum_comm
        _ = ∑ z : S, _ := Finset.sum_congr rfl fun z _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun σ' _ => (Finset.mul_sum _ _ _).symm
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun z _ => by rw [ih x z, hQ z y]

/-- Multi-checkpoint Markov path sum identity! -/
lemma sum_runSeq_checkpoints_eq_prod_mat_pow {S α : Type*} [Fintype S] [DecidableEq S] [Fintype α]
    {step : α → S → Option S} {p : α → ℝ} {Q : Matrix S S ℝ}
    (hQ : ∀ x y : S, Q x y = ∑ a : α, if step a x = some y then p a else 0) :
    ∀ (m : ℕ) (K : ℕ) (idx : Fin (m + 1) → ℕ)
      (hmono : Monotone idx) (_h0 : idx 0 = 0) (hlast : idx (Fin.last m) = K)
      (w : Fin (m + 1) → S),
      (∑ σ : Fin K → α,
        if ∀ j : Fin (m + 1), runPrefix step σ (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j)
        then ∏ k : Fin K, p (σ k) else 0) =
      ∏ j : Fin m, (Q ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ) := by
  intro m
  induction m with
  | zero =>
    intro K idx hmono h0 hlast w
    have hK0 : K = 0 := by rw [← hlast]; exact h0
    subst hK0
    rw [Finset.sum_eq_single (fun i => Fin.elim0 i)
      (fun σ _ hne => absurd (funext fun i => Fin.elim0 i) hne)
      (fun h => absurd (Finset.mem_univ _) h)]
    have hall : ∀ j : Fin 1, runPrefix step (fun i => Fin.elim0 i) (idx j)
        ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j) := fun j => by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      unfold runPrefix
      have haux : ∀ (t : ℕ) (ht : t = 0) (hle : t ≤ 0),
          runSeq step (fun k : Fin t => (fun i => Fin.elim0 i) ⟨k.1, lt_of_lt_of_le k.2 hle⟩) (w 0) = some (w 0) := by
        rintro _ rfl _; rfl
      exact haux (idx 0) h0 (le_of_eq h0)
    simp [hall]
  | succ m ih =>
    intro K idx hmono h0 hlast w
    let K₁ : ℕ := idx (Fin.last m).castSucc
    have hK₁_le : K₁ ≤ K := (hmono (Fin.le_last _)).trans_eq hlast
    obtain ⟨K₂, rfl⟩ : ∃ K₂ : ℕ, K = K₁ + K₂ := ⟨K - K₁, (Nat.add_sub_of_le hK₁_le).symm⟩
    let e : (Fin (K₁ + K₂) → α) ≃ (Fin K₁ → α) × (Fin K₂ → α) :=
      { toFun := fun σ => (fun k => σ (Fin.castAdd K₂ k), fun k => σ (Fin.natAdd K₁ k))
        invFun := fun q => Fin.append q.1 q.2
        left_inv := fun σ => by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp [Fin.append_left]
          · simp [Fin.append_right]
        right_inv := fun q => by
          ext i
          · simp [Fin.append_left]
          · simp [Fin.append_right] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hcond : ∀ (σ₁ : Fin K₁ → α) (σ₂ : Fin K₂ → α),
        (∀ j : Fin (m + 2),
          runPrefix step (Fin.append σ₁ σ₂) (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j)) ↔
        ((∀ j : Fin (m + 1),
          runPrefix step σ₁ (idx j.castSucc) ((hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))).trans_eq rfl) (w 0) =
            some (w j.castSucc)) ∧
          runSeq step σ₂ (w (Fin.last m).castSucc) = some (w (Fin.last (m + 1)))) := by
      intro σ₁ σ₂
      have hpre_left : ∀ (j : Fin (m + 1)),
          runPrefix step (Fin.append σ₁ σ₂) (idx j.castSucc) ((hmono (Fin.le_last j.castSucc)).trans_eq hlast) (w 0) =
          runPrefix step σ₁ (idx j.castSucc) (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))) (w 0) := fun j => by
        unfold runPrefix
        congr 1; funext k
        have hk : k.1 < K₁ := lt_of_lt_of_le k.2 (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)))
        simp [Fin.append, Fin.addCases, hk]
      have hpre_last : runPrefix step (Fin.append σ₁ σ₂) (idx (Fin.last (m + 1)))
            ((hmono (Fin.le_last _)).trans_eq hlast) (w 0) =
          (runSeq step σ₁ (w 0)).bind (runSeq step σ₂) := by
        unfold runPrefix
        have hlen : idx (Fin.last (m + 1)) = K₁ + K₂ := hlast
        have heq_f : ∀ (n : ℕ) (hn : n = K₁ + K₂) (hle : n ≤ K₁ + K₂),
            runSeq step (fun k : Fin n => Fin.append σ₁ σ₂ ⟨k.1, lt_of_lt_of_le k.2 hle⟩) (w 0) =
            runSeq step (Fin.append σ₁ σ₂) (w 0) := by
          intro n hn hle; subst hn; rfl
        rw [heq_f _ hlen (le_of_eq hlen), runSeq_append]
      have hpre_K₁ : runPrefix step σ₁ (idx (Fin.last m).castSucc)
            (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last (Fin.last m)))) (w 0) =
          runSeq step σ₁ (w 0) := rfl
      constructor
      · intro hall
        have h1 : ∀ j : Fin (m + 1),
            runPrefix step σ₁ (idx j.castSucc) (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))) (w 0) =
              some (w j.castSucc) := fun j => by rw [← hpre_left j]; exact hall j.castSucc
        refine ⟨h1, ?_⟩
        have hlast_eq := hall (Fin.last (m + 1))
        rw [hpre_last] at hlast_eq
        have hK₁_eq : runSeq step σ₁ (w 0) = some (w (Fin.last m).castSucc) := by
          rw [← hpre_K₁]; exact h1 (Fin.last m)
        rwa [hK₁_eq, Option.bind_some] at hlast_eq
      · rintro ⟨h1, h2⟩ j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [hpre_last]
          have hK₁_eq : runSeq step σ₁ (w 0) = some (w (Fin.last m).castSucc) := by
            rw [← hpre_K₁]; exact h1 (Fin.last m)
          rw [hK₁_eq, Option.bind_some]; exact h2
        · rw [hpre_left j']; exact h1 j'
    have hprod_split : ∀ (σ₁ : Fin K₁ → α) (σ₂ : Fin K₂ → α),
        (∏ k : Fin (K₁ + K₂), p (Fin.append σ₁ σ₂ k)) =
          (∏ k : Fin K₁, p (σ₁ k)) * (∏ k : Fin K₂, p (σ₂ k)) := fun σ₁ σ₂ => by
      rw [Fin.prod_univ_add]
      congr 1
      · exact Finset.prod_congr rfl fun k _ => by simp [Fin.append_left]
      · exact Finset.prod_congr rfl fun k _ => by simp [Fin.append_right]
    have hrewrite : (∑ σ₁ : Fin K₁ → α, ∑ σ₂ : Fin K₂ → α,
        if ∀ j : Fin (m + 2),
            runPrefix step (e.symm (σ₁, σ₂)) (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j)
        then ∏ k : Fin (K₁ + K₂), p (e.symm (σ₁, σ₂) k) else 0) =
        (∑ σ₁ : Fin K₁ → α,
          if ∀ j : Fin (m + 1),
              runPrefix step σ₁ (idx j.castSucc) (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))) (w 0) =
                some (w j.castSucc)
          then ∏ k : Fin K₁, p (σ₁ k) else 0) *
        (∑ σ₂ : Fin K₂ → α,
          if runSeq step σ₂ (w (Fin.last m).castSucc) = some (w (Fin.last (m + 1)))
          then ∏ k : Fin K₂, p (σ₂ k) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₂ _ => ?_
      change (if ∀ j : Fin (m + 2),
          runPrefix step (Fin.append σ₁ σ₂) (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j)
        then ∏ k : Fin (K₁ + K₂), p (Fin.append σ₁ σ₂ k) else 0) = _
      rw [hprod_split σ₁ σ₂]
      by_cases h1 : ∀ j : Fin (m + 1),
          runPrefix step σ₁ (idx j.castSucc) (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))) (w 0) =
            some (w j.castSucc) <;>
      by_cases h2 : runSeq step σ₂ (w (Fin.last m).castSucc) = some (w (Fin.last (m + 1)))
      · have hboth := (hcond σ₁ σ₂).mpr ⟨h1, h2⟩
        simp only [hboth, h1, h2, forall_const, ↓reduceIte]
      · have hnot : ¬ ∀ j : Fin (m + 2),
            runPrefix step (Fin.append σ₁ σ₂) (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j) :=
          fun h => h2 ((hcond σ₁ σ₂).mp h).2
        simp only [hnot, h1, h2, forall_const, ↓reduceIte, mul_zero]
      · have hnot : ¬ ∀ j : Fin (m + 2),
            runPrefix step (Fin.append σ₁ σ₂) (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j) :=
          fun h => h1 ((hcond σ₁ σ₂).mp h).1
        simp only [hnot, h1, h2, ↓reduceIte, zero_mul]
      · have hnot : ¬ ∀ j : Fin (m + 2),
            runPrefix step (Fin.append σ₁ σ₂) (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j) :=
          fun h => h1 ((hcond σ₁ σ₂).mp h).1
        simp only [hnot, h1, h2, ↓reduceIte, zero_mul]
    have hih : (∑ σ₁ : Fin K₁ → α,
        if ∀ j : Fin (m + 1),
            runPrefix step σ₁ (idx j.castSucc) (hmono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))) (w 0) =
              some (w j.castSucc)
        then ∏ k : Fin K₁, p (σ₁ k) else 0) =
        ∏ j : Fin m, (Q ^ (idx j.succ.castSucc - idx j.castSucc.castSucc)) (w j.castSucc.castSucc) (w j.succ.castSucc) := by
      have h := ih K₁ (fun j => idx j.castSucc)
        (fun a b hab => hmono (Fin.castSucc_le_castSucc_iff.mpr hab)) h0 rfl (fun j => w j.castSucc)
      simp only [Fin.castSucc_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun σ₁ _ => if_congr Iff.rfl rfl rfl
    rw [hrewrite, hih,
      sum_runSeq_eq_mat_pow hQ K₂ (w (Fin.last m).castSucc) (w (Fin.last (m + 1)))]
    rw [Fin.prod_univ_castSucc]
    congr 1
    have hK₂_eq : K₂ = idx (Fin.last m).succ - idx (Fin.last m).castSucc := by
      have : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [this, hlast]
      change K₂ = K₁ + K₂ - K₁
      omega
    rw [hK₂_eq]
    rfl

/-! ## Section 3: Interchange grid coupling & exact matrix identities -/

/-- Almost-sure path consistency event at all rational times in `[0, 1]`. -/
def PathOK {d : ℕ} {β : ℝ} (I : InterchangeData d β) : Set I.Ω :=
  {ω | ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∀ x y : Lat d, I.π ((q : ℝ) * β) ω x = y ↔
    (∃ a : ℝ, a ≤ (q : ℝ) * β ∧ Relation.ReflTransGen (interchangeStep I.bells ω) (0, x) (a, y) ∧
      ∀ e : Edge d, edgeTouches e y → ∀ u ∈ I.bells e ω, u ≤ (q : ℝ) * β → u ≤ a)}

lemma PathOK_compl_null {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (I : InterchangeData d β) :
    I.μ (PathOK I)ᶜ = 0 := by
  have hsub : (PathOK I)ᶜ ⊆ ⋃ q : {q : ℚ // 0 ≤ q ∧ q ≤ 1},
      {ω | ¬ (∀ x y : Lat d, I.π ((q.1 : ℝ) * β) ω x = y ↔
        (∃ a : ℝ, a ≤ (q.1 : ℝ) * β ∧ Relation.ReflTransGen (interchangeStep I.bells ω) (0, x) (a, y) ∧
          ∀ e : Edge d, edgeTouches e y → ∀ u ∈ I.bells e ω, u ≤ (q.1 : ℝ) * β → u ≤ a))} := by
    intro ω hω
    simp only [PathOK, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    by_contra hnot
    apply hω
    intro q hq0 hq1
    by_contra hbad
    exact hnot (Set.mem_iUnion.mpr ⟨⟨q, hq0, hq1⟩, hbad⟩)
  refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
  have h0 : 0 ≤ (q.1 : ℝ) * β := mul_nonneg (by exact_mod_cast q.2.1) hβ
  have h1 : (q.1 : ℝ) * β ≤ β := by
    have hq1 : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.2.2
    nlinarith
  exact I.hπ_path ((q.1 : ℝ) * β) h0 h1

/-- On `PathOK`, `π 0 ω x = x` for all `x`. -/
lemma π_zero_eq_self_of_PathOK {d : ℕ} {β : ℝ} (I : InterchangeData d β) {ω : I.Ω}
    (hOK : ω ∈ PathOK I) (x : Lat d) : I.π 0 ω x = x := by
  have h0 := (hOK 0 le_rfl (by norm_num) x x).mpr
  rw [Rat.cast_zero, zero_mul] at h0
  refine h0 ⟨0, le_rfl, Relation.ReflTransGen.refl, fun e _ u hu hu0 => ?_⟩
  have hpos := (I.hbells_mem e ω u hu).1
  linarith

/-- Box-stay and `ℓ^1 ≥ 2` separation events over all rational times in `[0, 1]`. -/
def StayAll_int {d r : ℕ} {β : ℝ} (I : InterchangeData d β) (x : Fin r → Lat d) (M : ℕ) : Set I.Ω :=
  {ω | ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∀ u : Fin r, I.π ((q : ℝ) * β) ω (x u) ∈ boxLat d M}

def Good_int {d r : ℕ} {β : ℝ} (I : InterchangeData d β) (x : Fin r → Lat d) : Set I.Ω :=
  {ω | ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∀ u v : Fin r, u ≠ v →
    2 ≤ l1Dist (I.π ((q : ℝ) * β) ω (x u)) (I.π ((q : ℝ) * β) ω (x v))}

def End_int {d r : ℕ} {β : ℝ} (I : InterchangeData d β) (x y : Fin r → Lat d) : Set I.Ω :=
  {ω | ∀ u : Fin r, I.π β ω (x u) = y u}

lemma measurableSet_StayAll_int {d r : ℕ} {β : ℝ} (I : InterchangeData d β)
    (x : Fin r → Lat d) (M : ℕ) : MeasurableSet (StayAll_int I x M) := by
  have heq : StayAll_int I x M =
      ⋂ q : {q : ℚ // 0 ≤ q ∧ q ≤ 1}, ⋂ u : Fin r,
        (fun ω => I.π ((q.1 : ℝ) * β) ω (x u)) ⁻¹' (boxLat d M : Set (Lat d)) := by
    ext ω; simp [StayAll_int]
  rw [heq]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun u =>
    I.hπ_meas ((q.1 : ℝ) * β) (x u) MeasurableSet.of_discrete

lemma measurableSet_Good_int {d r : ℕ} {β : ℝ} (I : InterchangeData d β) (x : Fin r → Lat d) :
    MeasurableSet (Good_int I x) := by
  have heq : Good_int I x =
      ⋂ q : {q : ℚ // 0 ≤ q ∧ q ≤ 1}, ⋂ u : Fin r, ⋂ v : Fin r, ⋂ _h : u ≠ v,
        (fun ω => (I.π ((q.1 : ℝ) * β) ω (x u), I.π ((q.1 : ℝ) * β) ω (x v))) ⁻¹'
          {p : Lat d × Lat d | 2 ≤ l1Dist p.1 p.2} := by
    ext ω; simp [Good_int]
  rw [heq]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun u =>
    MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      ((I.hπ_meas ((q.1 : ℝ) * β) (x u)).prodMk (I.hπ_meas ((q.1 : ℝ) * β) (x v))) MeasurableSet.of_discrete

lemma measurableSet_End_int {d r : ℕ} {β : ℝ} (I : InterchangeData d β) (x y : Fin r → Lat d) :
    MeasurableSet (End_int I x y) := by
  have heq : End_int I x y = ⋂ u : Fin r, (fun ω => I.π β ω (x u)) ⁻¹' {y u} := by
    ext ω; simp [End_int]
  rw [heq]
  exact MeasurableSet.iInter fun u => I.hπ_meas β (x u) MeasurableSet.of_discrete

/-- Helper: `boxLat d M ⊆ boxLat d (M + 1)` and `boxEdges d M ⊆ boxEdges d (M + 1)`. -/
lemma boxLat_subset_succ {d M : ℕ} : boxLat d M ⊆ boxLat d (M + 1) := by
  intro x hx; rw [mem_boxLat_iff] at hx ⊢; intro i; have := hx i; omega

lemma boxEdges_subset_succ {d M : ℕ} : boxEdges d M ⊆ boxEdges d (M + 1) := by
  intro e he
  rw [boxEdges, Finset.mem_product] at he ⊢
  exact ⟨boxLat_subset_succ he.1, he.2⟩

lemma swapSite_mem_boxLat_succ {d M : ℕ} {z : Lat d} (hz : z ∈ boxLat d M) (e : Edge d) :
    swapSite e z ∈ boxLat d (M + 1) := by
  rw [mem_boxLat_iff] at hz ⊢
  intro i
  have h1 : ((swapSite e z) i - z i).natAbs ≤ 1 :=
    (Finset.single_le_sum (f := fun j => ((swapSite e z) j - z j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (l1Dist_swapSite_le e z)
  have h2 := hz i
  omega

/-- Deterministic single-step lemma (0 bells in `boxEdges d (M + 1)`). -/
lemma interchange_step_none {d M : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    {ω : I.Ω} (hOK : ω ∈ PathOK I) {qs qt : ℚ} (h0 : 0 ≤ qs) (hlt : qs < qt) (h1 : qt ≤ 1)
    (hzero : ∀ e ∈ boxEdges d (M + 1), bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 0)
    {x : Lat d} (hz : I.π ((qs : ℝ) * β) ω x ∈ boxLat d M) :
    ∀ q : ℚ, qs ≤ q → q ≤ qt → I.π ((q : ℝ) * β) ω x = I.π ((qs : ℝ) * β) ω x := by
  let z := I.π ((qs : ℝ) * β) ω x
  obtain ⟨a, ha_le, hpath, hquiet_s⟩ := (hOK qs h0 (hlt.le.trans h1) x z).mp rfl
  intro q hq_lo hq_hi
  have hq0 : 0 ≤ q := h0.trans hq_lo
  have hq1 : q ≤ 1 := hq_hi.trans h1
  have hqs_le_q : (qs : ℝ) * β ≤ (q : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hq_lo) hβ.le
  have hq_le_qt : (q : ℝ) * β ≤ (qt : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hq_hi) hβ.le
  refine (hOK q hq0 hq1 x z).mpr ⟨a, ha_le.trans hqs_le_q, hpath, fun e hte u hu hu_le => ?_⟩
  have he_mem : e ∈ boxEdges d (M + 1) := boxEdges_subset_succ (touches_mem_boxEdges hz hte)
  have hnot_gt : ¬ (qs : ℝ) * β < u := by
    intro hgt
    have hmem_flt : u ∈ (I.bells e ω).filter (fun v => (qs : ℝ) * β < v ∧ v ≤ (qt : ℝ) * β) :=
      Finset.mem_filter.mpr ⟨hu, hgt, hu_le.trans hq_le_qt⟩
    have hpos : 0 < bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω := Finset.card_pos.mpr ⟨u, hmem_flt⟩
    have h0e := hzero e he_mem
    omega
  exact hquiet_s e hte u hu (le_of_not_gt hnot_gt)

/-- Deterministic single-step lemma (1 bell on `e₀ ∈ boxEdges d (M + 1)`). -/
lemma interchange_step_some {d M : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    {ω : I.Ω} (hOK : ω ∈ PathOK I) {qs qt : ℚ} (h0 : 0 ≤ qs) (hlt : qs < qt) (h1 : qt ≤ 1)
    {e₀ : Edge d} (he₀ : e₀ ∈ boxEdges d (M + 1))
    (hone : bellCount I e₀ ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 1)
    (hother : ∀ e ∈ boxEdges d (M + 1), e ≠ e₀ → bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 0)
    {x : Lat d} (hz : I.π ((qs : ℝ) * β) ω x ∈ boxLat d M) :
    I.π ((qt : ℝ) * β) ω x = swapSite e₀ (I.π ((qs : ℝ) * β) ω x) ∧
    ∀ q : ℚ, qs ≤ q → q ≤ qt →
      I.π ((q : ℝ) * β) ω x = I.π ((qs : ℝ) * β) ω x ∨
      I.π ((q : ℝ) * β) ω x = swapSite e₀ (I.π ((qs : ℝ) * β) ω x) := by
  let z := I.π ((qs : ℝ) * β) ω x
  by_cases hte₀ : edgeTouches e₀ z
  · obtain ⟨τ, hτ_eq⟩ := Finset.card_eq_one.mp hone
    have hτ_mem : τ ∈ (I.bells e₀ ω).filter (fun v => (qs : ℝ) * β < v ∧ v ≤ (qt : ℝ) * β) := by
      rw [hτ_eq]; exact Finset.mem_singleton_self τ
    obtain ⟨hτ_bell, hτ_gt, hτ_le⟩ := Finset.mem_filter.mp hτ_mem
    have hτ_uniq : ∀ u ∈ I.bells e₀ ω, (qs : ℝ) * β < u → u ≤ (qt : ℝ) * β → u = τ := fun u hu hgt hle => by
      have hm : u ∈ (I.bells e₀ ω).filter (fun v => (qs : ℝ) * β < v ∧ v ≤ (qt : ℝ) * β) :=
        Finset.mem_filter.mpr ⟨hu, hgt, hle⟩
      rw [hτ_eq] at hm; exact Finset.mem_singleton.mp hm
    let z' := swapSite e₀ z
    have hz' : z' ∈ boxLat d (M + 1) := swapSite_mem_boxLat_succ hz e₀
    obtain ⟨a, ha_le, hpath, hquiet_s⟩ := (hOK qs h0 (hlt.le.trans h1) x z).mp rfl
    have hstep : interchangeStep I.bells ω (a, z) (τ, z') := by
      refine ⟨lt_of_le_of_lt ha_le hτ_gt, ?_, e₀, hτ_bell, ?_⟩
      · intro e hte u hu hau huτ
        have he_mem : e ∈ boxEdges d (M + 1) := boxEdges_subset_succ (touches_mem_boxEdges hz hte)
        have hu_gt_s : (qs : ℝ) * β < u := by
          by_contra hle; push Not at hle
          have := hquiet_s e hte u hu hle; linarith
        by_cases he : e = e₀
        · subst he
          have := hτ_uniq u hu hu_gt_s (huτ.le.trans hτ_le); linarith
        · have hm : u ∈ (I.bells e ω).filter (fun v => (qs : ℝ) * β < v ∧ v ≤ (qt : ℝ) * β) :=
            Finset.mem_filter.mpr ⟨hu, hu_gt_s, huτ.le.trans hτ_le⟩
          have hpos : 0 < bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω := Finset.card_pos.mpr ⟨u, hm⟩
          have h0e := hother e he_mem he; omega
      · rcases hte₀ with h | h
        · left; refine ⟨h, ?_⟩; dsimp only [z']; rw [h, swapSite, Equiv.swap_apply_left]
        · right; refine ⟨h, ?_⟩; dsimp only [z']; rw [h, swapSite, Equiv.swap_apply_right]
    have hpath' : Relation.ReflTransGen (interchangeStep I.bells ω) (0, x) (τ, z') :=
      hpath.tail hstep
    have hval_ge : ∀ q : ℚ, qs ≤ q → q ≤ qt → τ ≤ (q : ℝ) * β → I.π ((q : ℝ) * β) ω x = z' := fun q hlo hhi hτq => by
      have hq_le_qt : (q : ℝ) * β ≤ (qt : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hβ.le
      refine (hOK q (h0.trans hlo) (hhi.trans h1) x z').mpr ⟨τ, hτq, hpath', fun e hte u hu hu_le => ?_⟩
      have he_mem : e ∈ boxEdges d (M + 1) := touches_mem_boxEdges hz' hte
      by_cases hu_gt : (qs : ℝ) * β < u
      · by_cases he : e = e₀
        · subst he; exact (hτ_uniq u hu hu_gt (hu_le.trans hq_le_qt)).le
        · exfalso
          have hm : u ∈ (I.bells e ω).filter (fun v => (qs : ℝ) * β < v ∧ v ≤ (qt : ℝ) * β) :=
            Finset.mem_filter.mpr ⟨hu, hu_gt, hu_le.trans hq_le_qt⟩
          have hpos : 0 < bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω := Finset.card_pos.mpr ⟨u, hm⟩
          have h0e := hother e he_mem he; omega
      · push Not at hu_gt; exact hu_gt.trans hτ_gt.le
    have hval_lt : ∀ q : ℚ, qs ≤ q → q ≤ qt → (q : ℝ) * β < τ → I.π ((q : ℝ) * β) ω x = z := fun q hlo hhi hqτ => by
      have hqs_le_q : (qs : ℝ) * β ≤ (q : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hβ.le
      have hq_le_qt : (q : ℝ) * β ≤ (qt : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hβ.le
      refine (hOK q (h0.trans hlo) (hhi.trans h1) x z).mpr ⟨a, ha_le.trans hqs_le_q, hpath, fun e hte u hu hu_le => ?_⟩
      have he_mem : e ∈ boxEdges d (M + 1) := boxEdges_subset_succ (touches_mem_boxEdges hz hte)
      have hnot_gt : ¬ (qs : ℝ) * β < u := by
        intro hgt
        by_cases he : e = e₀
        · subst he
          have := hτ_uniq u hu hgt (hu_le.trans hq_le_qt); linarith
        · have hm : u ∈ (I.bells e ω).filter (fun v => (qs : ℝ) * β < v ∧ v ≤ (qt : ℝ) * β) :=
            Finset.mem_filter.mpr ⟨hu, hgt, hu_le.trans hq_le_qt⟩
          have hpos : 0 < bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω := Finset.card_pos.mpr ⟨u, hm⟩
          have h0e := hother e he_mem he; omega
      exact hquiet_s e hte u hu (le_of_not_gt hnot_gt)
    refine ⟨hval_ge qt hlt.le le_rfl hτ_le, fun q hlo hhi => ?_⟩
    by_cases hτq : τ ≤ (q : ℝ) * β
    · exact Or.inr (hval_ge q hlo hhi hτq)
    · exact Or.inl (hval_lt q hlo hhi (lt_of_not_ge hτq))
  · -- `¬ edgeTouches e₀ z`: identical to the 0-bell case!
    have hsw_eq : swapSite e₀ z = z := swapSite_apply_of_not_touches hte₀
    obtain ⟨a, ha_le, hpath, hquiet_s⟩ := (hOK qs h0 (hlt.le.trans h1) x z).mp rfl
    have hconst : ∀ q : ℚ, qs ≤ q → q ≤ qt → I.π ((q : ℝ) * β) ω x = z := fun q hlo hhi => by
      have hqs_le_q : (qs : ℝ) * β ≤ (q : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hβ.le
      have hq_le_qt : (q : ℝ) * β ≤ (qt : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hβ.le
      refine (hOK q (h0.trans hlo) (hhi.trans h1) x z).mpr ⟨a, ha_le.trans hqs_le_q, hpath, fun e hte u hu hu_le => ?_⟩
      have he_mem : e ∈ boxEdges d (M + 1) := boxEdges_subset_succ (touches_mem_boxEdges hz hte)
      have he_ne : e ≠ e₀ := fun he => hte₀ (he ▸ hte)
      have hnot_gt : ¬ (qs : ℝ) * β < u := by
        intro hgt
        have hm : u ∈ (I.bells e ω).filter (fun v => (qs : ℝ) * β < v ∧ v ≤ (qt : ℝ) * β) :=
          Finset.mem_filter.mpr ⟨hu, hgt, hu_le.trans hq_le_qt⟩
        have hpos : 0 < bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω := Finset.card_pos.mpr ⟨u, hm⟩
        have h0e := hother e he_mem he_ne; omega
      exact hquiet_s e hte u hu (le_of_not_gt hnot_gt)
    refine ⟨(hconst qt hlt.le le_rfl).trans hsw_eq.symm, fun q hlo hhi => Or.inl (hconst q hlo hhi)⟩

/-! ### Extended-box single-step matrices `QkillExt` and `QsepIntExt` -/

abbrev OptEdge (d M : ℕ) := Option {e : Edge d // e ∈ boxEdges d (M + 1)}

def stepProbInt (d M : ℕ) (h : ℝ) (o : OptEdge d M) : ℝ :=
  match o with
  | none => Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h))
  | some _ => Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) * h

def applyOptXr {d r M : ℕ} (o : OptEdge d M) (x : Xr d r) : Xr d r :=
  match o with
  | none => x
  | some e => swapXr e.1 x

def stepSM {d r M : ℕ} (o : OptEdge d M) (x : SM d r M) : Option (SM d r M) :=
  if h : inBox M (applyOptXr o (toXr x)) then some (ofXr M (applyOptXr o (toXr x)) h) else none

def stepSsep {d r M : ℕ} (o : OptEdge d M) (x : Ssep d r M) : Option (Ssep d r M) :=
  if h : isSepBox M (applyOptXr o (toXrSep x)) then some (ofXrSep M (applyOptXr o (toXrSep x)) h) else none

def QkillExt (d r M : ℕ) (h : ℝ) : Matrix (SM d r M) (SM d r M) ℝ :=
  Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) •
    ((1 + ((boxEdges d (M + 1)).card : ℝ) * h) • (1 : Matrix (SM d r M) (SM d r M) ℝ) + h • Lkill d r M)

def QsepIntExt (d r M : ℕ) (h : ℝ) : Matrix (Ssep d r M) (Ssep d r M) ℝ :=
  Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) •
    ((1 + ((boxEdges d (M + 1)).card : ℝ) * h) • (1 : Matrix (Ssep d r M) (Ssep d r M) ℝ) + h • Lsep d r M)

lemma QkillExt_eq_sum (d r M : ℕ) (h : ℝ) (x y : SM d r M) :
    QkillExt d r M h x y = ∑ o : OptEdge d M, if stepSM o x = some y then stepProbInt d M h o else 0 := by
  rw [Fintype.sum_option]
  have hnone : (if stepSM (none : OptEdge d M) x = some y then stepProbInt d M h none else 0) =
      Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) * (if x = y then 1 else 0) := by
    unfold stepSM applyOptXr stepProbInt
    have hin : inBox M (toXr x) := inBox_toXr x
    have hof : ofXr M (toXr x) hin = x := ofXr_toXr x hin
    simp only [hin, ↓reduceDIte, hof, Option.some.injEq]
    split_ifs <;> ring
  have hsome : (∑ e : {e : Edge d // e ∈ boxEdges d (M + 1)},
        if stepSM (some e) x = some y then stepProbInt d M h (some e) else 0) =
      Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) * h *
        (((boxEdges d (M + 1)).card : ℝ) * (if x = y then 1 else 0) + Lkill d r M x y) := by
    have hattach : (∑ e : {e : Edge d // e ∈ boxEdges d (M + 1)},
          if stepSM (some e) x = some y then stepProbInt d M h (some e) else 0) =
        Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) * h *
          ∑ e ∈ boxEdges d (M + 1),
            if hin : inBox M (swapXr e (toXr x)) then (if ofXr M (swapXr e (toXr x)) hin = y then (1 : ℝ) else 0) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_attach (boxEdges d (M + 1))]
      refine Finset.sum_bij (fun (e : {e : Edge d // e ∈ boxEdges d (M + 1)}) _ => e)
        (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h' => h')
        (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
      unfold stepSM applyOptXr stepProbInt
      by_cases hin : inBox M (swapXr e.1 (toXr x))
      · simp only [hin, ↓reduceDIte, Option.some.injEq]
        split_ifs <;> ring
      · simp only [hin, ↓reduceDIte, reduceCtorEq, ↓reduceIte, mul_zero]
    rw [hattach]; congr 1
    have hsplit : (∑ e ∈ boxEdges d (M + 1),
        if hin : inBox M (swapXr e (toXr x)) then (if ofXr M (swapXr e (toXr x)) hin = y then (1 : ℝ) else 0) else 0) =
        (∑ e ∈ boxEdges d (M + 1), (if x = y then (1 : ℝ) else 0)) +
        ∑ e ∈ boxEdges d (M + 1),
          ((if hin : inBox M (swapXr e (toXr x)) then (if ofXr M (swapXr e (toXr x)) hin = y then (1 : ℝ) else 0) else 0) -
            (if x = y then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul]; congr 1
    unfold Lkill; simp only [Matrix.sum_apply]
    symm
    refine Finset.sum_subset boxEdges_subset_succ fun e _ hne => ?_
    have hself : swapXr e (toXr x) = toXr x := by
      apply swapXr_eq_self_of_not_mem_activeEdges
      intro hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hmem
      exact hne (touches_mem_boxEdges (inBox_toXr x u) (mem_incidentEdges_iff.mp hu))
    have hin : inBox M (swapXr e (toXr x)) := hself.symm ▸ inBox_toXr x
    have hof : ofXr M (swapXr e (toXr x)) hin = x := toXr_injective (by rw [toXr_ofXr, hself])
    unfold edgeMat; simp only [hin, ↓reduceDIte, hof, sub_self]
  rw [hnone, hsome]
  unfold QkillExt
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  ring

lemma QsepIntExt_eq_sum (d r M : ℕ) (h : ℝ) (x y : Ssep d r M) :
    QsepIntExt d r M h x y = ∑ o : OptEdge d M, if stepSsep o x = some y then stepProbInt d M h o else 0 := by
  rw [Fintype.sum_option]
  have hnone : (if stepSsep (none : OptEdge d M) x = some y then stepProbInt d M h none else 0) =
      Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) * (if x = y then 1 else 0) := by
    unfold stepSsep applyOptXr stepProbInt
    have hin : isSepBox M (toXrSep x) := isSepBox_toXrSep x
    have hof : ofXrSep M (toXrSep x) hin = x := toXrSep_injective (toXrSep_ofXrSep M _ hin)
    simp only [hin, ↓reduceDIte, hof, Option.some.injEq]
    split_ifs <;> ring
  have hsome : (∑ e : {e : Edge d // e ∈ boxEdges d (M + 1)},
        if stepSsep (some e) x = some y then stepProbInt d M h (some e) else 0) =
      Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) * h *
        (((boxEdges d (M + 1)).card : ℝ) * (if x = y then 1 else 0) + Lsep d r M x y) := by
    have hattach : (∑ e : {e : Edge d // e ∈ boxEdges d (M + 1)},
          if stepSsep (some e) x = some y then stepProbInt d M h (some e) else 0) =
        Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * h)) * h *
          ∑ e ∈ boxEdges d (M + 1),
            if hin : isSepBox M (swapXr e (toXrSep x)) then (if ofXrSep M (swapXr e (toXrSep x)) hin = y then (1 : ℝ) else 0) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_attach (boxEdges d (M + 1))]
      refine Finset.sum_bij (fun (e : {e : Edge d // e ∈ boxEdges d (M + 1)}) _ => e)
        (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h' => h')
        (fun e _ => ⟨e, Finset.mem_univ _, rfl⟩) (fun e _ => ?_)
      unfold stepSsep applyOptXr stepProbInt
      by_cases hin : isSepBox M (swapXr e.1 (toXrSep x))
      · simp only [hin, ↓reduceDIte, Option.some.injEq]
        split_ifs <;> ring
      · simp only [hin, ↓reduceDIte, reduceCtorEq, ↓reduceIte, mul_zero]
    rw [hattach]; congr 1
    have hsplit : (∑ e ∈ boxEdges d (M + 1),
        if hin : isSepBox M (swapXr e (toXrSep x)) then (if ofXrSep M (swapXr e (toXrSep x)) hin = y then (1 : ℝ) else 0) else 0) =
        (∑ e ∈ boxEdges d (M + 1), (if x = y then (1 : ℝ) else 0)) +
        ∑ e ∈ boxEdges d (M + 1),
          ((if hin : isSepBox M (swapXr e (toXrSep x)) then (if ofXrSep M (swapXr e (toXrSep x)) hin = y then (1 : ℝ) else 0) else 0) -
            (if x = y then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul]; congr 1
    unfold Lsep; simp only [Matrix.sum_apply]
    symm
    refine Finset.sum_subset boxEdges_subset_succ fun e _ hne => ?_
    have hself : swapXr e (toXrSep x) = toXrSep x := by
      apply swapXr_eq_self_of_not_mem_activeEdges
      intro hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hmem
      exact hne (touches_mem_boxEdges (inBox_toXr x.1 u) (mem_incidentEdges_iff.mp hu))
    have hin : isSepBox M (swapXr e (toXrSep x)) := hself.symm ▸ isSepBox_toXrSep x
    have hof : ofXrSep M (swapXr e (toXrSep x)) hin = x := toXrSep_injective (by rw [toXrSep_ofXrSep, hself])
    unfold edgeMatSep; simp only [hin, ↓reduceDIte, hof, sub_self]
  rw [hnone, hsome]
  unfold QsepIntExt
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-! ### Grid slice events and exact Poisson-bell probabilities -/

def SliceEventInt {d : ℕ} {β : ℝ} (I : InterchangeData d β) (M K : ℕ) (k : Fin K)
    (o : OptEdge d M) : Set I.Ω :=
  let s : ℝ := ((k.1 : ℝ) / (K : ℝ)) * β
  let t : ℝ := (((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β
  match o with
  | none => {ω | ∀ e ∈ boxEdges d (M + 1), bellCount I e s t ω = 0}
  | some e₀ => {ω | bellCount I e₀.1 s t ω = 1 ∧
      ∀ e ∈ boxEdges d (M + 1), e ≠ e₀.1 → bellCount I e s t ω = 0}

def SeqEventInt {d : ℕ} {β : ℝ} (I : InterchangeData d β) (M K : ℕ) (σ : Fin K → OptEdge d M) : Set I.Ω :=
  ⋂ k : Fin K, SliceEventInt I M K k (σ k)

def GoodGridInt {d : ℕ} {β : ℝ} (I : InterchangeData d β) (M K : ℕ) : Set I.Ω :=
  ⋃ σ : Fin K → OptEdge d M, SeqEventInt I M K σ

lemma measurableSet_SliceEventInt {d : ℕ} {β : ℝ} (I : InterchangeData d β) (M K : ℕ)
    (k : Fin K) (o : OptEdge d M) : MeasurableSet (SliceEventInt I M K k o) := by
  let s : ℝ := ((k.1 : ℝ) / (K : ℝ)) * β
  let t : ℝ := (((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β
  cases o with
  | none =>
    have heq : SliceEventInt I M K k none =
        ⋂ e ∈ boxEdges d (M + 1), (fun ω => bellCount I e s t ω) ⁻¹' {0} := by
      ext ω; simp [SliceEventInt, s, t]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun e _ =>
      I.hcount_meas e s t MeasurableSet.of_discrete
  | some e₀ =>
    have heq : SliceEventInt I M K k (some e₀) =
        ((fun ω => bellCount I e₀.1 s t ω) ⁻¹' {1}) ∩
        ⋂ e ∈ boxEdges d (M + 1), ⋂ _h : e ≠ e₀.1, (fun ω => bellCount I e s t ω) ⁻¹' {0} := by
      ext ω; simp [SliceEventInt, s, t]
    rw [heq]
    exact (I.hcount_meas e₀.1 s t MeasurableSet.of_discrete).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun e _ =>
        MeasurableSet.iInter fun _ => I.hcount_meas e s t MeasurableSet.of_discrete)

lemma measurableSet_SeqEventInt {d : ℕ} {β : ℝ} (I : InterchangeData d β) (M K : ℕ)
    (σ : Fin K → OptEdge d M) : MeasurableSet (SeqEventInt I M K σ) :=
  MeasurableSet.iInter fun k => measurableSet_SliceEventInt I M K k (σ k)

lemma pairwiseDisjoint_SliceEventInt {d : ℕ} {β : ℝ} (I : InterchangeData d β) (M K : ℕ)
    (k : Fin K) : Set.PairwiseDisjoint (Set.univ : Set (OptEdge d M)) (SliceEventInt I M K k) := by
  intro o1 _ o2 _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  cases o1 with
  | none =>
    cases o2 with
    | none => exact hne rfl
    | some e₂ =>
      have := h1 e₂.1 e₂.2
      have := h2.1
      omega
  | some e₁ =>
    cases o2 with
    | none =>
      have := h1.1
      have := h2 e₁.1 e₁.2
      omega
    | some e₂ =>
      have hne' : e₁.1 ≠ e₂.1 := fun h => hne (congrArg some (Subtype.ext h))
      have := h1.1
      have := h2.2 e₁.1 e₁.2 hne'
      omega

lemma pairwiseDisjoint_SeqEventInt {d : ℕ} {β : ℝ} (I : InterchangeData d β) (M K : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin K → OptEdge d M)) (SeqEventInt I M K) := by
  intro σ1 _ σ2 _ hne
  have hex : ∃ k : Fin K, σ1 k ≠ σ2 k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hk⟩ := hex
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  exact Set.disjoint_left.mp (pairwiseDisjoint_SliceEventInt I M K k (Set.mem_univ _) (Set.mem_univ _) hk)
    (Set.mem_iInter.mp h1 k) (Set.mem_iInter.mp h2 k)

/-- Exact probability of `SeqEventInt I M K σ` via a single call to `I.hcount_law`. -/
lemma measure_SeqEventInt {d : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    (M : ℕ) {K : ℕ} (hK : 0 < K) (σ : Fin K → OptEdge d M) :
    (I.μ (SeqEventInt I M K σ)).toReal = ∏ k : Fin K, stepProbInt d M (β / (K : ℝ)) (σ k) := by
  let E := {e : Edge d // e ∈ boxEdges d (M + 1)}
  let _ : Fintype E := Finset.fintypeCoeSort (boxEdges d (M + 1))
  let eIdx : Fin K × E ≃ Fin (Fintype.card (Fin K × E)) := Fintype.equivFin (Fin K × E)
  let edgeFn : Fin (Fintype.card (Fin K × E)) → Edge d := fun i => (eIdx.symm i).2.1
  let aFn : Fin (Fintype.card (Fin K × E)) → ℝ := fun i => (((eIdx.symm i).1.1 : ℝ) / (K : ℝ)) * β
  let bFn : Fin (Fintype.card (Fin K × E)) → ℝ := fun i => ((((eIdx.symm i).1.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β
  let kFn : Fin (Fintype.card (Fin K × E)) → ℕ := fun i =>
    if σ (eIdx.symm i).1 = some (eIdx.symm i).2 then 1 else 0
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hset : SeqEventInt I M K σ =
      {ω | ∀ i : Fin (Fintype.card (Fin K × E)),
        ((I.bells (edgeFn i) ω).filter (fun u => aFn i < u ∧ u ≤ bFn i)).card = kFn i} := by
    ext ω
    constructor
    · intro hω i
      have hk := Set.mem_iInter.mp hω (eIdx.symm i).1
      dsimp only [edgeFn, aFn, bFn, kFn]
      cases hσ : σ (eIdx.symm i).1 with
      | none =>
        rw [hσ] at hk
        simp only [reduceCtorEq, ↓reduceIte]
        exact hk (eIdx.symm i).2.1 (eIdx.symm i).2.2
      | some e₀ =>
        rw [hσ] at hk
        by_cases he : e₀ = (eIdx.symm i).2
        · subst he; simp only [↓reduceIte]; exact hk.1
        · have hne : (eIdx.symm i).2.1 ≠ e₀.1 := fun h => he (Subtype.ext h.symm)
          simp only [Option.some.injEq, he, ↓reduceIte]
          exact hk.2 (eIdx.symm i).2.1 (eIdx.symm i).2.2 hne
    · intro hω
      refine Set.mem_iInter.mpr fun k => ?_
      cases hσ : σ k with
      | none =>
        intro e he
        have hi := hω (eIdx (k, ⟨e, he⟩))
        simp only [edgeFn, aFn, bFn, kFn, Equiv.symm_apply_apply, hσ, reduceCtorEq, ↓reduceIte] at hi
        exact hi
      | some e₀ =>
        refine ⟨?_, fun e he hne => ?_⟩
        · have hi := hω (eIdx (k, e₀))
          simp only [edgeFn, aFn, bFn, kFn, Equiv.symm_apply_apply, hσ, ↓reduceIte] at hi
          exact hi
        · have hi := hω (eIdx (k, ⟨e, he⟩))
          have hne' : e₀ ≠ ⟨e, he⟩ := fun h => hne (congrArg Subtype.val h).symm
          simp only [edgeFn, aFn, bFn, kFn, Equiv.symm_apply_apply, hσ, Option.some.injEq, hne', ↓reduceIte] at hi
          exact hi
  rw [hset, I.hcount_law _ edgeFn aFn bFn kFn]
  · rw [← Equiv.prod_comp eIdx, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hdiff : ∀ e : E, bFn (eIdx (k, e)) - aFn (eIdx (k, e)) = β / (K : ℝ) := fun e => by
      simp only [aFn, bFn, Equiv.symm_apply_apply]; push_cast; field_simp [hKpos.ne']; ring
    have hcardE : Fintype.card E = (boxEdges d (M + 1)).card := Fintype.card_coe _
    cases hσ : σ k with
    | none =>
      have h1 : ∀ e : E, Real.exp (-(bFn (eIdx (k, e)) - aFn (eIdx (k, e)))) *
          (bFn (eIdx (k, e)) - aFn (eIdx (k, e))) ^ kFn (eIdx (k, e)) / ((kFn (eIdx (k, e))).factorial : ℝ) =
          Real.exp (-(β / (K : ℝ))) := fun e => by
        rw [hdiff e]; simp [kFn, hσ]
      rw [Finset.prod_congr rfl (fun e _ => h1 e), Finset.prod_const, Finset.card_univ, hcardE,
        ← Real.exp_nat_mul]
      unfold stepProbInt; congr 1; ring
    | some e₀ =>
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
      have h0 : Real.exp (-(bFn (eIdx (k, e₀)) - aFn (eIdx (k, e₀)))) *
          (bFn (eIdx (k, e₀)) - aFn (eIdx (k, e₀))) ^ kFn (eIdx (k, e₀)) / ((kFn (eIdx (k, e₀))).factorial : ℝ) =
          Real.exp (-(β / (K : ℝ))) * (β / (K : ℝ)) := by
        rw [hdiff e₀]; simp [kFn, hσ]
      have hrest : ∀ e ∈ Finset.univ.erase e₀,
          Real.exp (-(bFn (eIdx (k, e)) - aFn (eIdx (k, e)))) *
          (bFn (eIdx (k, e)) - aFn (eIdx (k, e))) ^ kFn (eIdx (k, e)) / ((kFn (eIdx (k, e))).factorial : ℝ) =
          Real.exp (-(β / (K : ℝ))) := fun e he => by
        have hne : e₀ ≠ e := Ne.symm (Finset.mem_erase.mp he).1
        rw [hdiff e]; simp [kFn, hσ, hne]
      rw [h0, Finset.prod_congr rfl hrest, mul_comm (Real.exp _) (β / (K : ℝ)), mul_assoc,
        Finset.mul_prod_erase Finset.univ (fun _ : E => Real.exp (-(β / (K : ℝ)))) (Finset.mem_univ e₀),
        Finset.prod_const, Finset.card_univ, hcardE, ← Real.exp_nat_mul, mul_comm]
      unfold stepProbInt; congr 2; ring
  · intro i
    dsimp only [aFn, bFn]
    refine ⟨by positivity, ?_, ?_⟩
    · refine mul_lt_mul_of_pos_right ?_ hβ
      exact div_lt_div_of_pos_right (by push_cast; linarith) hKpos
    · have hle : (((eIdx.symm i).1.1 + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (eIdx.symm i).1.2
      have hdiv : (((eIdx.symm i).1.1 + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr hle
      nlinarith
  · intro i j hij hedge
    have hkne : (eIdx.symm i).1 ≠ (eIdx.symm j).1 := fun h => by
      apply hij
      apply eIdx.symm.injective
      exact Prod.ext h (Subtype.ext hedge)
    dsimp only [aFn, bFn]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hgt
    · left
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hKpos.le) hβ.le
      exact_mod_cast (show (eIdx.symm i).1.1 + 1 ≤ (eIdx.symm j).1.1 by omega)
    · right
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hKpos.le) hβ.le
      exact_mod_cast (show (eIdx.symm j).1.1 + 1 ≤ (eIdx.symm i).1.1 by omega)

/-- Probability of failing `GoodGridInt I M K` is `≤ |boxEdges d (M + 1)|² β² / K`. -/
lemma measure_GoodGridInt_compl_le {d : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    (M : ℕ) {K : ℕ} (hK : 0 < K) :
    (I.μ (GoodGridInt I M K)ᶜ).toReal ≤ ((boxEdges d (M + 1)).card : ℝ) ^ 2 * β ^ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hgood_meas : MeasurableSet (GoodGridInt I M K) :=
    MeasurableSet.iUnion fun σ => measurableSet_SeqEventInt I M K σ
  have hgood_prob : (I.μ (GoodGridInt I M K)).toReal =
      (Real.exp (-(((boxEdges d (M + 1)).card : ℝ) * (β / (K : ℝ)))) *
        (1 + ((boxEdges d (M + 1)).card : ℝ) * (β / (K : ℝ)))) ^ K := by
    have hEq : GoodGridInt I M K = ⋃ σ ∈ (Finset.univ : Finset (Fin K → OptEdge d M)), SeqEventInt I M K σ := by
      ext ω; simp [GoodGridInt]
    rw [hEq, measure_toReal_biUnion_finset (fun a _ b _ h => pairwiseDisjoint_SeqEventInt I M K (Set.mem_univ _) (Set.mem_univ _) h)
      (fun σ _ => measurableSet_SeqEventInt I M K σ)]
    simp_rw [measure_SeqEventInt hβ I M hK]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (o : OptEdge d M) => stepProbInt d M (β / (K : ℝ)) o)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.sum_option]
    unfold stepProbInt
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  rw [measure_toReal_compl hgood_meas, hgood_prob]
  let N : ℝ := ((boxEdges d (M + 1)).card : ℝ)
  let Δ : ℝ := β / (K : ℝ)
  have hS : 0 ≤ N * Δ := by positivity
  -- `1 - p^K ≤ K * (1 - p)` for `0 ≤ p ≤ 1`:
  let p : ℝ := Real.exp (-(N * Δ)) * (1 + N * Δ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have h1 : 1 + N * Δ ≤ Real.exp (N * Δ) := by linarith [Real.add_one_le_exp (N * Δ)]
    calc p ≤ Real.exp (-(N * Δ)) * Real.exp (N * Δ) := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1mp : 1 - p ≤ (N * Δ) ^ 2 := by
    have h := exp_sub_one_sub_le hS
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-(N * Δ)))
    have hL : Real.exp (-(N * Δ)) * (Real.exp (N * Δ) - 1 - N * Δ) = 1 - p := by
      dsimp only [p]
      have hexp : Real.exp (-(N * Δ)) * Real.exp (N * Δ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [show Real.exp (-(N * Δ)) * (Real.exp (N * Δ) - 1 - N * Δ) =
        Real.exp (-(N * Δ)) * Real.exp (N * Δ) - Real.exp (-(N * Δ)) * (1 + N * Δ) by ring]
    have hR : Real.exp (-(N * Δ)) * ((N * Δ) ^ 2 * Real.exp (N * Δ)) = (N * Δ) ^ 2 := by
      have hexp : Real.exp (-(N * Δ)) * Real.exp (N * Δ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [mul_left_comm, hexp, mul_one]
    linarith
  have hpow : 1 - p ^ K ≤ (K : ℝ) * (1 - p) := by
    have hind : ∀ n : ℕ, 1 - p ^ n ≤ (n : ℝ) * (1 - p) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        have : 1 - p ^ (n + 1) = (1 - p ^ n) + p ^ n * (1 - p) := by ring
        have hpn : p ^ n ≤ 1 := pow_le_one₀ hp0 hp1
        have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        nlinarith
    exact hind K
  calc 1 - p ^ K ≤ (K : ℝ) * (1 - p) := hpow
    _ ≤ (K : ℝ) * (N * Δ) ^ 2 := mul_le_mul_of_nonneg_left h1mp hKpos.le
    _ = N ^ 2 * β ^ 2 / (K : ℝ) := by dsimp only [Δ]; field_simp [hKpos.ne']

/-! ### Exact equivalence between continuous events and `runSeq` on `PathOK ∩ SeqEventInt` -/

lemma stayAll_and_end_iff_runSeq {d r M : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    {K : ℕ} (hK : 0 < K) {ω : I.Ω} (hOK : ω ∈ PathOK I) {σ : Fin K → OptEdge d M}
    (hσ : ω ∈ SeqEventInt I M K σ) (x y : SM d r M) :
    (ω ∈ StayAll_int I (toXr x).1 M ∧ ω ∈ End_int I (toXr x).1 (toXr y).1) ↔
      runSeq stepSM σ x = some y := by
  -- Prove by induction on `k ≤ K` that staying in `boxLat d M` on `[0, k/K]` and ending at `z`
  -- is equivalent to `runPrefix stepSM σ k hk x = some z`!
  have hmain : ∀ (k : ℕ) (hk : k ≤ K) (z : SM d r M),
      ((∀ q : ℚ, 0 ≤ q → q ≤ (k : ℚ) / (K : ℚ) → ∀ u : Fin r, I.π ((q : ℝ) * β) ω ((toXr x).1 u) ∈ boxLat d M) ∧
        (∀ u : Fin r, I.π (((k : ℚ) / (K : ℚ) : ℝ) * β) ω ((toXr x).1 u) = (toXr z).1 u)) ↔
      runPrefix stepSM σ k hk x = some z := by
    intro k
    induction k with
    | zero =>
      intro hk z
      unfold runPrefix runSeq
      constructor
      · rintro ⟨_, hend⟩
        congr 1; apply toXr_injective; ext u i
        have h0 := hend u
        simp only [Nat.cast_zero, zero_div, Rat.cast_zero, zero_mul, π_zero_eq_self_of_PathOK I hOK] at h0
        exact congrFun h0 i
      · intro h
        have hxz : x = z := Option.some.inj h
        subst hxz
        refine ⟨fun q hq0 hq_le u => ?_, fun u => ?_⟩
        · have hq : q = 0 := le_antisymm (by simpa using hq_le) hq0
          subst hq
          simp only [Rat.cast_zero, zero_mul, π_zero_eq_self_of_PathOK I hOK]
          exact inBox_toXr x u
        · simp only [Nat.cast_zero, zero_div, Rat.cast_zero, zero_mul, π_zero_eq_self_of_PathOK I hOK]
    | succ k ih =>
      intro hk z
      have hk' : k ≤ K := Nat.le_of_succ_le hk
      let kf : Fin K := ⟨k, hk⟩
      let qs : ℚ := (k : ℚ) / (K : ℚ)
      let qt : ℚ := ((k + 1 : ℕ) : ℚ) / (K : ℚ)
      have hK_qpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK
      have hqs0 : 0 ≤ qs := div_nonneg (Nat.cast_nonneg k) hK_qpos.le
      have hlt : qs < qt := div_lt_div_of_pos_right (by push_cast; linarith) hK_qpos
      have hqt1 : qt ≤ 1 := (div_le_one hK_qpos).mpr (by exact_mod_cast hk)
      have hslice := Set.mem_iInter.mp hσ kf
      have hqs_r : (qs : ℝ) * β = ((kf.1 : ℝ) / (K : ℝ)) * β := by dsimp only [qs, kf]; push_cast; rfl
      have hqt_r : (qt : ℝ) * β = (((kf.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β := by dsimp only [qt, kf]; push_cast; rfl
      have hrun_step : runPrefix stepSM σ (k + 1) hk x =
          (runPrefix stepSM σ k hk' x).bind (stepSM (σ kf)) := rfl
      -- Deterministic behavior on `[qs, qt]` given state `w` at `qs`:
      have hstep_det : ∀ (w : SM d r M),
          (∀ u : Fin r, I.π ((qs : ℝ) * β) ω ((toXr x).1 u) = (toXr w).1 u) →
          (∀ u : Fin r, I.π ((qt : ℝ) * β) ω ((toXr x).1 u) = (applyOptXr (σ kf) (toXr w)).1 u) ∧
          (∀ q : ℚ, qs ≤ q → q ≤ qt → ∀ u : Fin r,
            I.π ((q : ℝ) * β) ω ((toXr x).1 u) = (toXr w).1 u ∨
            I.π ((q : ℝ) * β) ω ((toXr x).1 u) = (applyOptXr (σ kf) (toXr w)).1 u) := fun w hw => by
        cases hσk : σ kf with
        | none =>
          rw [hσk] at hslice
          have h0 : ∀ e ∈ boxEdges d (M + 1), bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 0 := by
            rw [hqs_r, hqt_r]; exact hslice
          have hconst : ∀ q : ℚ, qs ≤ q → q ≤ qt → ∀ u : Fin r, I.π ((q : ℝ) * β) ω ((toXr x).1 u) = (toXr w).1 u :=
            fun q hlo hhi u => by
              have hz : I.π ((qs : ℝ) * β) ω ((toXr x).1 u) ∈ boxLat d M := by rw [hw u]; exact inBox_toXr w u
              rw [interchange_step_none hβ I hOK hqs0 hlt hqt1 h0 hz q hlo hhi, hw u]
          exact ⟨fun u => hconst qt hlt.le le_rfl u, fun q hlo hhi u => Or.inl (hconst q hlo hhi u)⟩
        | some e₀ =>
          rw [hσk] at hslice
          have h1 : bellCount I e₀.1 ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 1 := by rw [hqs_r, hqt_r]; exact hslice.1
          have ho : ∀ e ∈ boxEdges d (M + 1), e ≠ e₀.1 → bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 0 := by
            rw [hqs_r, hqt_r]; exact hslice.2
          refine ⟨fun u => ?_, fun q hlo hhi u => ?_⟩
          · have hz : I.π ((qs : ℝ) * β) ω ((toXr x).1 u) ∈ boxLat d M := by rw [hw u]; exact inBox_toXr w u
            have h := (interchange_step_some hβ I hOK hqs0 hlt hqt1 e₀.2 h1 ho hz).1
            rw [hw u] at h; exact h
          · have hz : I.π ((qs : ℝ) * β) ω ((toXr x).1 u) ∈ boxLat d M := by rw [hw u]; exact inBox_toXr w u
            have h := (interchange_step_some hβ I hOK hqs0 hlt hqt1 e₀.2 h1 ho hz).2 q hlo hhi
            rw [hw u] at h; exact h
      have hqs_cast : (qs : ℝ) = ((k : ℚ) : ℝ) / ((K : ℚ) : ℝ) := Rat.cast_div _ _
      have hqt_cast : (qt : ℝ) = (((k + 1 : ℕ) : ℚ) : ℝ) / ((K : ℚ) : ℝ) := Rat.cast_div _ _
      constructor
      · rintro ⟨hstay, hend⟩
        have hw_inj : Function.Injective (fun u : Fin r => I.π ((qs : ℝ) * β) ω ((toXr x).1 u)) :=
          (I.π ((qs : ℝ) * β) ω).injective.comp (toXr x).2
        let wXr : Xr d r := ⟨fun u => I.π ((qs : ℝ) * β) ω ((toXr x).1 u), hw_inj⟩
        have hw_in : inBox M wXr := fun u => hstay qs hqs0 hlt.le u
        let w : SM d r M := ofXr M wXr hw_in
        have hw_eq : ∀ u : Fin r, I.π ((qs : ℝ) * β) ω ((toXr x).1 u) = (toXr w).1 u := fun u => by
          dsimp only [w]; rw [toXr_ofXr]
        have hprev : runPrefix stepSM σ k hk' x = some w :=
          (ih hk' w).mp ⟨fun q hq0 hq_le u => hstay q hq0 (hq_le.trans hlt.le) u,
            fun u => by rw [← hqs_cast]; exact hw_eq u⟩
        rw [hrun_step, hprev, Option.bind_some]
        have hdet := (hstep_det w hw_eq).1
        have hsame : applyOptXr (σ kf) (toXr w) = toXr z := by
          ext u i; rw [← hdet u, hqt_cast, hend u]
        unfold stepSM
        have hin : inBox M (applyOptXr (σ kf) (toXr w)) := hsame.symm ▸ inBox_toXr z
        simp only [hin, ↓reduceDIte, Option.some.injEq]
        exact toXr_injective (by rw [toXr_ofXr, hsame])
      · intro hrun
        rw [hrun_step] at hrun
        cases hprev : runPrefix stepSM σ k hk' x with
        | none => rw [hprev] at hrun; simp at hrun
        | some w =>
          rw [hprev, Option.bind_some] at hrun
          obtain ⟨hstay_prev, hw_eq⟩ := (ih hk' w).mpr hprev
          unfold stepSM at hrun
          by_cases hin : inBox M (applyOptXr (σ kf) (toXr w))
          · simp only [hin, ↓reduceDIte, Option.some.injEq] at hrun
            have hdet := hstep_det w (fun u => by rw [hqs_cast]; exact hw_eq u)
            have hsame : applyOptXr (σ kf) (toXr w) = toXr z := by rw [← hrun, toXr_ofXr]
            refine ⟨fun q hq0 hq_le u => ?_, fun u => by rw [← hqt_cast, hdet.1 u, hsame]⟩
            by_cases hq_s : q ≤ qs
            · exact hstay_prev q hq0 hq_s u
            · rcases hdet.2 q (le_of_not_ge hq_s) hq_le u with h1' | h2'
              · rw [h1']; exact inBox_toXr w u
              · rw [h2', hsame]; exact inBox_toXr z u
          · simp only [hin, ↓reduceDIte] at hrun; simp at hrun
  have h1 := hmain K le_rfl y
  have hdiv : ((K : ℚ) / (K : ℚ)) = 1 := div_self (Nat.cast_ne_zero.mpr hK.ne')
  have hdivR : (((K : ℚ) : ℝ) / ((K : ℚ) : ℝ)) = 1 := div_self (by positivity)
  simpa only [StayAll_int, End_int, runPrefix, hdiv, hdivR, one_mul, Set.mem_ofPred_eq] using h1

/-- Exact identity `(I.μ (StayAll_int I (toXr x).1 M ∩ End_int I (toXr x).1 (toXr y).1)).toReal = Pkill d r M β x y`. -/
theorem interchange_stay_eq_Pkill {d r : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    (M : ℕ) (x y : SM d r M) :
    (I.μ (StayAll_int I (toXr x).1 M ∩ End_int I (toXr x).1 (toXr y).1)).toReal =
      Pkill d r M β x y := by
  let A : Set I.Ω := StayAll_int I (toXr x).1 M ∩ End_int I (toXr x).1 (toXr y).1
  let N_ext : ℝ := ((boxEdges d (M + 1)).card : ℝ)
  have hdiag : ∀ z : SM d r M, -Lkill d r M z z ≤ N_ext := fun z =>
    (Lkill_diag_ge d r M z).trans (by dsimp only [N_ext]; exact Nat.cast_le.mpr (Finset.card_le_card boxEdges_subset_succ))
  obtain ⟨_, _, hQ_err⟩ := discrete_step_pow_error (L := Lkill d r M)
    (fun _ _ => Lkill_off_nonneg d r M) (Lkill_row_sum_nonpos d r M) (N := N_ext)
    (Nat.cast_nonneg _) hdiag
  let C_err : ℝ := N_ext ^ 2 * ‖(1 : Matrix (SM d r M) (SM d r M) ℝ)‖ + N_ext * ‖Lkill d r M‖ +
    ‖Lkill d r M‖ ^ 2 * Real.exp ‖Lkill d r M‖
  have hbound : ∀ K : ℕ, Nat.ceil β + 1 ≤ K →
      |(I.μ A).toReal - Pkill d r M β x y| ≤ (N_ext ^ 2 * β ^ 2 + C_err * β ^ 2) / (K : ℝ) := by
    intro K hK
    have hKpos : 0 < K := by omega
    have hβ_le_K : β ≤ (K : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast (show Nat.ceil β ≤ K by omega))
    -- 1. `|(I.μ A).toReal - (I.μ (A ∩ GoodGridInt I M K)).toReal| ≤ N_ext^2 β^2 / K`
    have hgrid := (abs_measure_toReal_sub_inter_le A (GoodGridInt I M K)).trans
      (measure_GoodGridInt_compl_le hβ I M hKpos)
    -- 2. `(I.μ (A ∩ GoodGridInt I M K)).toReal = (QkillExt d r M (β / K) ^ K) x y`
    have hA_good : (I.μ (A ∩ GoodGridInt I M K)).toReal = (QkillExt d r M (β / (K : ℝ)) ^ K) x y := by
      let Sgood : Finset (Fin K → OptEdge d M) :=
        Finset.univ.filter (fun σ => runSeq stepSM σ x = some y)
      have hnull_eq : I.μ (A ∩ GoodGridInt I M K) = I.μ (⋃ σ ∈ Sgood, SeqEventInt I M K σ) := by
        refine measure_eq_of_ae_iff (PathOK_compl_null hβ.le I) fun ω hOK => ?_
        have hOK' : ω ∈ PathOK I := by simpa using hOK
        constructor
        · rintro ⟨⟨hstay, hend⟩, hG⟩
          obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hG
          refine Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ⟩
          exact (stayAll_and_end_iff_runSeq hβ I hKpos hOK' hσ x y).mp ⟨hstay, hend⟩
        · intro hU
          obtain ⟨σ, hσ_mem, hσ⟩ := Set.mem_iUnion₂.mp hU
          have hrun := (Finset.mem_filter.mp hσ_mem).2
          have ⟨hstay, hend⟩ := (stayAll_and_end_iff_runSeq hβ I hKpos hOK' hσ x y).mpr hrun
          exact ⟨⟨hstay, hend⟩, Set.mem_iUnion.mpr ⟨σ, hσ⟩⟩
      rw [hnull_eq, measure_toReal_biUnion_finset
        (fun a _ b _ h => pairwiseDisjoint_SeqEventInt I M K (Set.mem_univ _) (Set.mem_univ _) h)
        (fun σ _ => measurableSet_SeqEventInt I M K σ)]
      simp_rw [measure_SeqEventInt hβ I M hKpos]
      rw [Finset.sum_filter]
      exact sum_runSeq_eq_mat_pow (QkillExt_eq_sum d r M (β / (K : ℝ))) K x y
    -- 3. `|(QkillExt (β / K) ^ K) x y - Pkill β x y| ≤ C_err * β^2 / K`
    have hmat : |(QkillExt d r M (β / (K : ℝ)) ^ K) x y - Pkill d r M β x y| ≤ C_err * β ^ 2 / (K : ℝ) := by
      have h1 := Matrix.norm_apply_le_linfty_opNorm (QkillExt d r M (β / (K : ℝ)) ^ K - Pkill d r M β) x y
      rw [Matrix.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans (hQ_err K (by omega) β hβ.le hβ_le_K)
    rw [hA_good] at hgrid
    have htri := abs_sub_le (I.μ A).toReal ((QkillExt d r M (β / (K : ℝ)) ^ K) x y) (Pkill d r M β x y)
    have hadd : N_ext ^ 2 * β ^ 2 / (K : ℝ) + C_err * β ^ 2 / (K : ℝ) =
        (N_ext ^ 2 * β ^ 2 + C_err * β ^ 2) / (K : ℝ) := by ring
    linarith
  have hle0 : |(I.μ A).toReal - Pkill d r M β x y| ≤ 0 :=
    le_of_le_add_div_eventually (Kmin := Nat.ceil β + 1) (B := 0)
      (C := N_ext ^ 2 * β ^ 2 + C_err * β ^ 2) fun K hK => by simpa using hbound K hK
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Multi-checkpoint equivalence for `Good_int ∩ StayAll_int` on rational grid `idx j / K`. -/
lemma good_stay_cyl_iff_runSeq {d r M : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    {K : ℕ} (hK : 0 < K) {ω : I.Ω} (hOK : ω ∈ PathOK I) {σ : Fin K → OptEdge d M}
    (hσ : ω ∈ SeqEventInt I M K σ) {m : ℕ} (idx : Fin (m + 1) → ℕ)
    (hmono : Monotone idx) (_h0 : idx 0 = 0) (hlast : idx (Fin.last m) = K)
    (w : Fin (m + 1) → Ssep d r M) :
    (ω ∈ Good_int I (toXrSep (w 0)).1 ∧ ω ∈ StayAll_int I (toXrSep (w 0)).1 M ∧
      ∀ j : Fin (m + 1), ∀ u : Fin r,
        I.π (((idx j : ℚ) / (K : ℚ) : ℝ) * β) ω ((toXrSep (w 0)).1 u) = (toXrSep (w j)).1 u) ↔
    (∀ j : Fin (m + 1),
      runPrefix stepSsep σ (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w 0) = some (w j)) := by
  let x := w 0
  -- First prove initial-segment equivalence for every `k ≤ K` and `z : Ssep d r M`!
  have hpre : ∀ (k : ℕ) (hk : k ≤ K) (z : Ssep d r M),
      ((∀ q : ℚ, 0 ≤ q → q ≤ (k : ℚ) / (K : ℚ) → ∀ u : Fin r, I.π ((q : ℝ) * β) ω ((toXrSep x).1 u) ∈ boxLat d M) ∧
        (∀ q : ℚ, 0 ≤ q → q ≤ (k : ℚ) / (K : ℚ) → ∀ u v : Fin r, u ≠ v →
          2 ≤ l1Dist (I.π ((q : ℝ) * β) ω ((toXrSep x).1 u)) (I.π ((q : ℝ) * β) ω ((toXrSep x).1 v))) ∧
        (∀ u : Fin r, I.π (((k : ℚ) / (K : ℚ) : ℝ) * β) ω ((toXrSep x).1 u) = (toXrSep z).1 u)) ↔
      runPrefix stepSsep σ k hk x = some z := by
    intro k
    induction k with
    | zero =>
      intro hk z
      unfold runPrefix runSeq
      constructor
      · rintro ⟨_, _, hend⟩
        congr 1; apply toXrSep_injective; ext u i
        have h0' := hend u
        simp only [Nat.cast_zero, zero_div, Rat.cast_zero, zero_mul, π_zero_eq_self_of_PathOK I hOK] at h0'
        exact congrFun h0' i
      · intro h
        have hxz : x = z := Option.some.inj h
        subst hxz
        refine ⟨fun q hq0 hq_le u => ?_, fun q hq0 hq_le u v huv => ?_, fun u => ?_⟩
        · have hq : q = 0 := le_antisymm (by simpa using hq_le) hq0
          subst hq; simp only [Rat.cast_zero, zero_mul, π_zero_eq_self_of_PathOK I hOK]
          exact inBox_toXr x.1 u
        · have hq : q = 0 := le_antisymm (by simpa using hq_le) hq0
          subst hq; simp only [Rat.cast_zero, zero_mul, π_zero_eq_self_of_PathOK I hOK]
          exact x.2 u v huv
        · simp only [Nat.cast_zero, zero_div, Rat.cast_zero, zero_mul, π_zero_eq_self_of_PathOK I hOK]
    | succ k ih =>
      intro hk z
      have hk' : k ≤ K := Nat.le_of_succ_le hk
      let kf : Fin K := ⟨k, hk⟩
      let qs : ℚ := (k : ℚ) / (K : ℚ)
      let qt : ℚ := ((k + 1 : ℕ) : ℚ) / (K : ℚ)
      have hK_qpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK
      have hqs0 : 0 ≤ qs := div_nonneg (Nat.cast_nonneg k) hK_qpos.le
      have hlt : qs < qt := div_lt_div_of_pos_right (by push_cast; linarith) hK_qpos
      have hqt1 : qt ≤ 1 := (div_le_one hK_qpos).mpr (by exact_mod_cast hk)
      have hslice := Set.mem_iInter.mp hσ kf
      have hqs_r : (qs : ℝ) * β = ((kf.1 : ℝ) / (K : ℝ)) * β := by dsimp only [qs, kf]; push_cast; rfl
      have hqt_r : (qt : ℝ) * β = (((kf.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β := by dsimp only [qt, kf]; push_cast; rfl
      have hrun_step : runPrefix stepSsep σ (k + 1) hk x =
          (runPrefix stepSsep σ k hk' x).bind (stepSsep (σ kf)) := rfl
      -- On `[qs, qt]`, AT ANY rational `q`, the configuration is EITHER `v` OR `applyOptXr (σ kf) v`!
      -- Wait: check carefully! For `σ kf = some e₀`, there is a SINGLE bell time `τ`, so for `q < τ`
      -- ALL particles are at `v` and for `q ≥ τ` ALL particles are at `swapXr e₀ v`!
      have hstep_all : ∀ (v : Ssep d r M),
          (∀ u : Fin r, I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u) = (toXrSep v).1 u) →
          (∀ u : Fin r, I.π ((qt : ℝ) * β) ω ((toXrSep x).1 u) = (applyOptXr (σ kf) (toXrSep v)).1 u) ∧
          (∀ q : ℚ, qs ≤ q → q ≤ qt →
            (∀ u : Fin r, I.π ((q : ℝ) * β) ω ((toXrSep x).1 u) = (toXrSep v).1 u) ∨
            (∀ u : Fin r, I.π ((q : ℝ) * β) ω ((toXrSep x).1 u) = (applyOptXr (σ kf) (toXrSep v)).1 u)) := fun v hv => by
        cases hσk : σ kf with
        | none =>
          rw [hσk] at hslice
          have h0' : ∀ e ∈ boxEdges d (M + 1), bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 0 := by
            rw [hqs_r, hqt_r]; exact hslice
          have hconst : ∀ q : ℚ, qs ≤ q → q ≤ qt → ∀ u : Fin r, I.π ((q : ℝ) * β) ω ((toXrSep x).1 u) = (toXrSep v).1 u :=
            fun q hlo hhi u => by
              have hz : I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u) ∈ boxLat d M := by rw [hv u]; exact inBox_toXr v.1 u
              rw [interchange_step_none hβ I hOK hqs0 hlt hqt1 h0' hz q hlo hhi, hv u]
          exact ⟨fun u => hconst qt hlt.le le_rfl u, fun q hlo hhi => Or.inl (hconst q hlo hhi)⟩
        | some e₀ =>
          rw [hσk] at hslice
          have h1' : bellCount I e₀.1 ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 1 := by rw [hqs_r, hqt_r]; exact hslice.1
          have ho' : ∀ e ∈ boxEdges d (M + 1), e ≠ e₀.1 → bellCount I e ((qs : ℝ) * β) ((qt : ℝ) * β) ω = 0 := by
            rw [hqs_r, hqt_r]; exact hslice.2
          -- Note: since `v ∈ Ssep`, AT MOST ONE `u` can have `edgeTouches e₀.1 (v u)`!
          -- So `interchange_step_some` for every `u` gives: all `u` not touched by `e₀` stay fixed,
          -- and the at-most-one `u` touched by `e₀` jumps from `v u` to `swapSite e₀ (v u)`!
          have hatmost1 : ∀ u1 u2 : Fin r, edgeTouches e₀.1 ((toXrSep v).1 u1) → edgeTouches e₀.1 ((toXrSep v).1 u2) → u1 = u2 := by
            intro u1 u2 ht1 ht2
            by_contra hne
            have hsep : 2 ≤ l1Dist ((toXrSep v).1 u1) ((toXrSep v).1 u2) := v.2 u1 u2 hne
            have hd1 : l1Dist ((toXrSep v).1 u1) ((toXrSep v).1 u2) ≤ 1 := by
              rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
              · rw [h1, h2, l1Dist_self]; omega
              · rw [h1, h2, l1Dist_comm]
                have := l1Dist_swapSite_le e₀.1 e₀.1.1; simpa [swapSite] using this
              · rw [h1, h2]
                have := l1Dist_swapSite_le e₀.1 e₀.1.1; simpa [swapSite] using this
              · rw [h1, h2, l1Dist_self]; omega
            omega
          have h_end : ∀ u : Fin r, I.π ((qt : ℝ) * β) ω ((toXrSep x).1 u) = (swapXr e₀.1 (toXrSep v)).1 u := fun u => by
            have hz : I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u) ∈ boxLat d M := by rw [hv u]; exact inBox_toXr v.1 u
            have h := (interchange_step_some hβ I hOK hqs0 hlt hqt1 e₀.2 h1' ho' hz).1
            rw [hv u] at h; exact h
          refine ⟨h_end, fun q hlo hhi => ?_⟩
          by_cases hex : ∃ u₀ : Fin r, edgeTouches e₀.1 ((toXrSep v).1 u₀)
          · obtain ⟨u₀, hu₀⟩ := hex
            have hz0 : I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u₀) ∈ boxLat d M := by rw [hv u₀]; exact inBox_toXr v.1 u₀
            have hor := (interchange_step_some hβ I hOK hqs0 hlt hqt1 e₀.2 h1' ho' hz0).2 q hlo hhi
            rw [hv u₀] at hor
            have hfix_other : ∀ u : Fin r, u ≠ u₀ →
                I.π ((q : ℝ) * β) ω ((toXrSep x).1 u) = (toXrSep v).1 u ∧
                (swapXr e₀.1 (toXrSep v)).1 u = (toXrSep v).1 u := fun u hne => by
              have hnt : ¬ edgeTouches e₀.1 ((toXrSep v).1 u) := fun ht => hne (hatmost1 u u₀ ht hu₀)
              have hsw : (swapXr e₀.1 (toXrSep v)).1 u = (toXrSep v).1 u := swapSite_apply_of_not_touches hnt
              have hzu : I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u) ∈ boxLat d M := by rw [hv u]; exact inBox_toXr v.1 u
              have hq := (interchange_step_some hβ I hOK hqs0 hlt hqt1 e₀.2 h1' ho' hzu).2 q hlo hhi
              rw [hv u] at hq
              rcases hq with hq1 | hq2
              · exact ⟨hq1, hsw⟩
              · exact ⟨hq2.trans hsw, hsw⟩
            rcases hor with hor1 | hor2
            · left; intro u; by_cases hu : u = u₀
              · subst hu; exact hor1
              · exact (hfix_other u hu).1
            · right; intro u; by_cases hu : u = u₀
              · subst hu; exact hor2
              · dsimp only [applyOptXr]; rw [(hfix_other u hu).1, (hfix_other u hu).2]
          · push Not at hex
            left; intro u
            have hzu : I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u) ∈ boxLat d M := by rw [hv u]; exact inBox_toXr v.1 u
            have hq := (interchange_step_some hβ I hOK hqs0 hlt hqt1 e₀.2 h1' ho' hzu).2 q hlo hhi
            rw [hv u] at hq
            have hsw : swapSite e₀.1 ((toXrSep v).1 u) = (toXrSep v).1 u := swapSite_apply_of_not_touches (hex u)
            rcases hq with hq1 | hq2
            · exact hq1
            · exact hq2.trans hsw
      have hqs_cast : (qs : ℝ) = ((k : ℚ) : ℝ) / ((K : ℚ) : ℝ) := Rat.cast_div _ _
      have hqt_cast : (qt : ℝ) = (((k + 1 : ℕ) : ℚ) : ℝ) / ((K : ℚ) : ℝ) := Rat.cast_div _ _
      constructor
      · rintro ⟨hstay, hsep, hend⟩
        have hv_inj : Function.Injective (fun u : Fin r => I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u)) :=
          (I.π ((qs : ℝ) * β) ω).injective.comp (toXrSep x).2
        let vXr : Xr d r := ⟨fun u => I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u), hv_inj⟩
        have hv_is : isSepBox M vXr :=
          ⟨fun u => hstay qs hqs0 hlt.le u,
           fun u1 u2 hne => hsep qs hqs0 hlt.le u1 u2 hne⟩
        let v : Ssep d r M := ofXrSep M vXr hv_is
        have hv_eq : ∀ u : Fin r, I.π ((qs : ℝ) * β) ω ((toXrSep x).1 u) = (toXrSep v).1 u := fun u => by
          dsimp only [v]; rw [toXrSep_ofXrSep]
        have hprev : runPrefix stepSsep σ k hk' x = some v :=
          (ih hk' v).mp ⟨fun q hq0 hq_le u => hstay q hq0 (hq_le.trans hlt.le) u,
            fun q hq0 hq_le u1 u2 hne => hsep q hq0 (hq_le.trans hlt.le) u1 u2 hne,
            fun u => by rw [← hqs_cast]; exact hv_eq u⟩
        rw [hrun_step, hprev, Option.bind_some]
        have hdet := (hstep_all v hv_eq).1
        have hsame : applyOptXr (σ kf) (toXrSep v) = toXrSep z := by
          ext u i; rw [← hdet u, hqt_cast, hend u]
        unfold stepSsep
        have his : isSepBox M (applyOptXr (σ kf) (toXrSep v)) := hsame.symm ▸ isSepBox_toXrSep z
        simp only [his, ↓reduceDIte, Option.some.injEq]
        exact toXrSep_injective (by rw [toXrSep_ofXrSep, hsame])
      · intro hrun
        rw [hrun_step] at hrun
        cases hprev : runPrefix stepSsep σ k hk' x with
        | none => rw [hprev] at hrun; simp at hrun
        | some v =>
          rw [hprev, Option.bind_some] at hrun
          obtain ⟨hstay_prev, hsep_prev, hv_eq⟩ := (ih hk' v).mpr hprev
          unfold stepSsep at hrun
          by_cases his : isSepBox M (applyOptXr (σ kf) (toXrSep v))
          · simp only [his, ↓reduceDIte, Option.some.injEq] at hrun
            have hdet := hstep_all v (fun u => by rw [hqs_cast]; exact hv_eq u)
            have hsame : applyOptXr (σ kf) (toXrSep v) = toXrSep z := by rw [← hrun, toXrSep_ofXrSep]
            refine ⟨fun q hq0 hq_le u => ?_, fun q hq0 hq_le u1 u2 hne => ?_, fun u => by rw [← hqt_cast, hdet.1 u, hsame]⟩
            · by_cases hqs : q ≤ qs
              · exact hstay_prev q hq0 hqs u
              · rcases hdet.2 q (le_of_not_ge hqs) hq_le with h1' | h2'
                · rw [h1' u]; exact inBox_toXr v.1 u
                · rw [h2' u, hsame]; exact inBox_toXr z.1 u
            · by_cases hqs : q ≤ qs
              · exact hsep_prev q hq0 hqs u1 u2 hne
              · rcases hdet.2 q (le_of_not_ge hqs) hq_le with h1' | h2'
                · rw [h1' u1, h1' u2]; exact v.2 u1 u2 hne
                · rw [h2' u1, h2' u2, hsame]; exact z.2 u1 u2 hne
          · simp only [his, ↓reduceDIte] at hrun; simp at hrun
  -- Now deduce the multi-checkpoint equivalence from `hpre`!
  have hdiv : ((K : ℚ) / (K : ℚ)) = 1 := div_self (Nat.cast_ne_zero.mpr hK.ne')
  constructor
  · rintro ⟨hgood, hstay, hcyl⟩ j
    have hle : idx j ≤ K := (hmono (Fin.le_last j)).trans_eq hlast
    have hq_le1 : (idx j : ℚ) / (K : ℚ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hK)).mpr (by exact_mod_cast hle)
    exact (hpre (idx j) hle (w j)).mp
      ⟨fun q hq0 hq_le u => hstay q hq0 (hq_le.trans hq_le1) u,
       fun q hq0 hq_le u1 u2 hne => hgood q hq0 (hq_le.trans hq_le1) u1 u2 hne,
       hcyl j⟩
  · intro hall
    have hlast_run : runPrefix stepSsep σ K le_rfl x = some (w (Fin.last m)) := by
      have h := hall (Fin.last m)
      have heq : ∀ (n : ℕ) (hn : n = K) (hle : n ≤ K),
          runPrefix stepSsep σ n hle x = runPrefix stepSsep σ K le_rfl x := by
        intro n hn hle; subst hn; rfl
      rwa [heq _ hlast _] at h
    obtain ⟨hstayK, hgoodK, _⟩ := (hpre K le_rfl (w (Fin.last m))).mpr hlast_run
    rw [hdiv] at hstayK hgoodK
    refine ⟨hgoodK, hstayK, fun j => ?_⟩
    exact ((hpre (idx j) ((hmono (Fin.le_last j)).trans_eq hlast) (w j)).mpr (hall j)).2.2

/-- **Exact rational-grid cylinder probability on `Good_int ∩ StayAll_int`**! -/
theorem interchange_good_stay_cyl_eq_Psep {d r : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    (M : ℕ) {m : ℕ} {D₀ : ℕ} (hD₀ : 0 < D₀) (a : Fin (m + 1) → ℕ)
    (hmono : Monotone a) (ha0 : a 0 = 0) (halast : a (Fin.last m) = D₀)
    (w : Fin (m + 1) → Ssep d r M) :
    (I.μ (Good_int I (toXrSep (w 0)).1 ∩ StayAll_int I (toXrSep (w 0)).1 M ∩
      {ω | ∀ j : Fin (m + 1), ∀ u : Fin r,
        I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω ((toXrSep (w 0)).1 u) = (toXrSep (w j)).1 u})).toReal =
    ∏ j : Fin m, Psep d r M ((((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β) (w j.castSucc) (w j.succ) := by
  let A : Set I.Ω := Good_int I (toXrSep (w 0)).1 ∩ StayAll_int I (toXrSep (w 0)).1 M ∩
    {ω | ∀ j : Fin (m + 1), ∀ u : Fin r,
      I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω ((toXrSep (w 0)).1 u) = (toXrSep (w j)).1 u}
  let P_rhs : ℝ := ∏ j : Fin m, Psep d r M ((((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β) (w j.castSucc) (w j.succ)
  let N_ext : ℝ := ((boxEdges d (M + 1)).card : ℝ)
  have hdiag : ∀ z : Ssep d r M, -Lsep d r M z z ≤ N_ext := fun z =>
    (Lsep_diag_ge_boxEdges d r M z).trans (by dsimp only [N_ext]; exact Nat.cast_le.mpr (Finset.card_le_card boxEdges_subset_succ))
  obtain ⟨hQ_nn, hQ_norm, hQ_err⟩ := discrete_step_pow_error (L := Lsep d r M)
    (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) (N := N_ext)
    (Nat.cast_nonneg _) hdiag
  let C_err : ℝ := N_ext ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_ext * ‖Lsep d r M‖ +
    ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
  have hD₀_rpos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
  have hbound : ∀ n : ℕ, Nat.ceil β + 1 ≤ n →
      |(I.μ A).toReal - P_rhs| ≤ (N_ext ^ 2 * β ^ 2 + (m : ℝ) * C_err * β ^ 2) / (n : ℝ) := by
    intro n hn
    have hn_pos : 0 < n := by omega
    have hK_pos : 0 < D₀ * n := Nat.mul_pos hD₀ hn_pos
    let K : ℕ := D₀ * n
    let idx : Fin (m + 1) → ℕ := fun j => a j * n
    have hidx_mono : Monotone idx := fun i j hij => Nat.mul_le_mul_right n (hmono hij)
    have hidx0 : idx 0 = 0 := by simp [idx, ha0]
    have hidxlast : idx (Fin.last m) = K := by simp [idx, K, halast]
    have hfrac : ∀ j : Fin (m + 1), ((idx j : ℚ) / (K : ℚ)) = ((a j : ℚ) / (D₀ : ℚ)) := fun j => by
      dsimp only [idx, K]; push_cast
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      field_simp [hn0]
    -- 1. Grid truncation error `≤ N_ext^2 β^2 / K ≤ N_ext^2 β^2 / n`
    have hgrid : |(I.μ A).toReal - (I.μ (A ∩ GoodGridInt I M K)).toReal| ≤ N_ext ^ 2 * β ^ 2 / (n : ℝ) := by
      have h1 := (abs_measure_toReal_sub_inter_le A (GoodGridInt I M K)).trans
        (measure_GoodGridInt_compl_le hβ I M hK_pos)
      refine h1.trans (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn_pos) ?_)
      have hle : n ≤ K := Nat.le_mul_of_pos_left n hD₀
      exact_mod_cast hle
    -- 2. Exact discrete product formula on `A ∩ GoodGridInt I M K`
    have hA_good : (I.μ (A ∩ GoodGridInt I M K)).toReal =
        ∏ j : Fin m, (QsepIntExt d r M (β / (K : ℝ)) ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ) := by
      let Sgood : Finset (Fin K → OptEdge d M) :=
        Finset.univ.filter (fun σ => ∀ j : Fin (m + 1),
          runPrefix stepSsep σ (idx j) ((hidx_mono (Fin.le_last j)).trans_eq hidxlast) (w 0) = some (w j))
      have hnull_eq : I.μ (A ∩ GoodGridInt I M K) = I.μ (⋃ σ ∈ Sgood, SeqEventInt I M K σ) := by
        refine measure_eq_of_ae_iff (PathOK_compl_null hβ.le I) fun ω hOK => ?_
        have hOK' : ω ∈ PathOK I := by simpa using hOK
        constructor
        · rintro ⟨⟨⟨hgood, hstay⟩, hcyl⟩, hG⟩
          obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hG
          have hcyl' : ∀ j : Fin (m + 1), ∀ u : Fin r,
              I.π (((idx j : ℚ) / (K : ℚ) : ℝ) * β) ω ((toXrSep (w 0)).1 u) = (toXrSep (w j)).1 u := fun j u => by
            have hfr : (((idx j : ℚ) : ℝ) / ((K : ℚ) : ℝ)) = (((a j : ℚ) : ℝ) / ((D₀ : ℚ) : ℝ)) := by
              rw [← Rat.cast_div, hfrac j, Rat.cast_div]
            rw [hfr]; exact hcyl j u
          refine Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ⟩
          exact (good_stay_cyl_iff_runSeq hβ I hK_pos hOK' hσ idx hidx_mono hidx0 hidxlast w).mp ⟨hgood, hstay, hcyl'⟩
        · intro hU
          obtain ⟨σ, hσ_mem, hσ⟩ := Set.mem_iUnion₂.mp hU
          have ⟨hgood, hstay, hcyl'⟩ :=
            (good_stay_cyl_iff_runSeq hβ I hK_pos hOK' hσ idx hidx_mono hidx0 hidxlast w).mpr
              (Finset.mem_filter.mp hσ_mem).2
          refine ⟨⟨⟨hgood, hstay⟩, fun j u => ?_⟩, Set.mem_iUnion.mpr ⟨σ, hσ⟩⟩
          have hfr : (((a j : ℚ) : ℝ) / ((D₀ : ℚ) : ℝ)) = (((idx j : ℚ) : ℝ) / ((K : ℚ) : ℝ)) := by
            rw [← Rat.cast_div, ← hfrac j, Rat.cast_div]
          rw [hfr]; exact hcyl' j u
      rw [hnull_eq, measure_toReal_biUnion_finset
        (fun a _ b _ h => pairwiseDisjoint_SeqEventInt I M K (Set.mem_univ _) (Set.mem_univ _) h)
        (fun σ _ => measurableSet_SeqEventInt I M K σ)]
      rw [Finset.sum_congr rfl fun σ _ => measure_SeqEventInt hβ I M hK_pos σ, Finset.sum_filter]
      convert sum_runSeq_checkpoints_eq_prod_mat_pow (QsepIntExt_eq_sum d r M (β / (K : ℝ)))
        m K idx hidx_mono hidx0 hidxlast w
    -- 3. Product difference bound `≤ m * C_err * β^2 / n` via `abs_prod_sub_prod_le`!
    have hprod_diff : |(∏ j : Fin m, (QsepIntExt d r M (β / (K : ℝ)) ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ)) -
        P_rhs| ≤ (m : ℝ) * C_err * β ^ 2 / (n : ℝ) := by
      have hQ01 : ∀ (k : ℕ) (u v : Ssep d r M), 0 ≤ (QsepIntExt d r M (β / (K : ℝ)) ^ k) u v ∧
          (QsepIntExt d r M (β / (K : ℝ)) ^ k) u v ≤ 1 := fun k u v => by
        have hnn : 0 ≤ (QsepIntExt d r M (β / (K : ℝ)) ^ k) u v :=
          mat_pow_nonneg (hQ_nn (β / (K : ℝ)) (by positivity)) k u v
        have hle1 : (QsepIntExt d r M (β / (K : ℝ)) ^ k) u v ≤ 1 := by
          have hnorm : ‖QsepIntExt d r M (β / (K : ℝ)) ^ k‖ ≤ 1 := by
            cases k with
            | zero =>
              rw [pow_zero, Matrix.linfty_opNorm_def]
              have : ((Finset.univ : Finset (Ssep d r M)).sup fun a' =>
                  (∑ b', ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ) a' b'‖₊ : NNReal)) ≤ 1 :=
                Finset.sup_le fun a' _ => by
                  rw [Finset.sum_eq_single a' (fun b' _ hne => by simp [Matrix.one_apply_ne (Ne.symm hne)])
                    (fun h => absurd (Finset.mem_univ _) h)]
                  simp
              exact_mod_cast this
            | succ k' => exact (norm_pow_le' _ (Nat.succ_pos k')).trans (pow_le_one₀ (norm_nonneg _) (hQ_norm _ (by positivity)))
          have hpt := Matrix.norm_apply_le_linfty_opNorm (QsepIntExt d r M (β / (K : ℝ)) ^ k) u v
          rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hpt
          exact hpt.trans hnorm
        exact ⟨hnn, hle1⟩
      have hP01 : ∀ (t : ℝ), 0 ≤ t → ∀ u v : Ssep d r M, 0 ≤ Psep d r M t u v ∧ Psep d r M t u v ≤ 1 := fun t ht u v =>
        ⟨matSemigroup_nonneg (fun _ _ => Lsep_off_nonneg d r M) ht u v,
          (Finset.single_le_sum (f := fun z => Psep d r M t u z)
            (fun z _ => matSemigroup_nonneg (fun _ _ => Lsep_off_nonneg d r M) ht u z) (Finset.mem_univ v)).trans
            (matSemigroup_row_sum_le_one (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) ht u)⟩
      have ht_nn : ∀ j : Fin m, 0 ≤ (((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β := fun j => by
        have hle : (a j.castSucc : ℝ) ≤ (a j.succ : ℝ) := by exact_mod_cast hmono (Fin.castSucc_le_succ j)
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hle) hD₀_rpos.le) hβ.le
      refine (abs_prod_sub_prod_le Finset.univ
        (fun j _ => (hQ01 _ _ _).1) (fun j _ => (hQ01 _ _ _).2)
        (fun j _ => (hP01 _ (ht_nn j) _ _).1) (fun j _ => (hP01 _ (ht_nn j) _ _).2)).trans ?_
      have hfactor : ∀ j : Fin m,
          |(QsepIntExt d r M (β / (K : ℝ)) ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ) -
            Psep d r M ((((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β) (w j.castSucc) (w j.succ)| ≤
          C_err * β ^ 2 / (n : ℝ) := fun j => by
        let da : ℕ := a j.succ - a j.castSucc
        have hle_a : a j.castSucc ≤ a j.succ := hmono (Fin.castSucc_le_succ j)
        have hda_eq : idx j.succ - idx j.castSucc = da * n := by
          dsimp only [idx, da]; rw [Nat.sub_mul]
        by_cases hda0 : da = 0
        · have heq_a : a j.succ = a j.castSucc := by omega
          rw [hda_eq, hda0, zero_mul, pow_zero, heq_a, sub_self, zero_div, zero_mul, Psep, matSemigroup_zero, sub_self, abs_zero]
          positivity
        · have hda_pos : 0 < da := Nat.pos_of_ne_zero hda0
          have hda_le : da ≤ D₀ := by
            have h1 : a j.succ ≤ D₀ := (hmono (Fin.le_last _)).trans_eq halast
            omega
          let tj : ℝ := (((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β
          have ht_eq : tj = ((da : ℝ) / (D₀ : ℝ)) * β := by
            dsimp only [tj, da]; rw [Nat.cast_sub hle_a]
          have ht_le_β : tj ≤ β := by
            rw [ht_eq]
            have hdiv1 : (da : ℝ) / (D₀ : ℝ) ≤ 1 := (div_le_one hD₀_rpos).mpr (by exact_mod_cast hda_le)
            nlinarith
          have ht_div : tj / ((da * n : ℕ) : ℝ) = β / (K : ℝ) := by
            rw [ht_eq]; dsimp only [K]; push_cast
            have hda_ne : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hda_pos.ne'
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            field_simp [hda_ne, hD₀_rpos.ne', hn_ne]
          have ht_le_steps : tj ≤ ((da * n : ℕ) : ℝ) := by
            have h1 : β ≤ (n : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast (show Nat.ceil β ≤ n by omega))
            have h2 : (n : ℝ) ≤ ((da * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hda_pos
            linarith
          rw [hda_eq]
          have h1 := Matrix.norm_apply_le_linfty_opNorm
            (QsepIntExt d r M (β / (K : ℝ)) ^ (da * n) - Psep d r M tj) (w j.castSucc) (w j.succ)
          rw [Matrix.sub_apply, Real.norm_eq_abs] at h1
          have h2 := hQ_err (da * n) (Nat.mul_pos hda_pos hn_pos) tj (ht_nn j) ht_le_steps
          rw [ht_div] at h2
          refine h1.trans (h2.trans ?_)
          have hnum : C_err * tj ^ 2 ≤ C_err * β ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [ht_nn j]) ht_le_β) (by positivity)
          have hden : (n : ℝ) ≤ ((da * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hda_pos
          exact (div_le_div_of_nonneg_right hnum (Nat.cast_pos.mpr (Nat.mul_pos hda_pos hn_pos)).le).trans
            (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn_pos) hden)
      calc ∑ j : Fin m, _ ≤ ∑ _j : Fin m, (C_err * β ^ 2 / (n : ℝ)) := Finset.sum_le_sum fun j _ => hfactor j
        _ = (m : ℝ) * C_err * β ^ 2 / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hA_good] at hgrid
    have htri := abs_sub_le (I.μ A).toReal
      (∏ j : Fin m, (QsepIntExt d r M (β / (K : ℝ)) ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ)) P_rhs
    have hadd : N_ext ^ 2 * β ^ 2 / (n : ℝ) + (m : ℝ) * C_err * β ^ 2 / (n : ℝ) =
        (N_ext ^ 2 * β ^ 2 + (m : ℝ) * C_err * β ^ 2) / (n : ℝ) := by ring
    linarith
  have hle0 : |(I.μ A).toReal - P_rhs| ≤ 0 :=
    le_of_le_add_div_eventually (Kmin := Nat.ceil β + 1) (B := 0)
      (C := N_ext ^ 2 * β ^ 2 + (m : ℝ) * C_err * β ^ 2) fun n hn => by simpa using hbound n hn
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Special case (`m = 1`): exact probability of `Good_int ∩ StayAll_int ∩ End_int` = `Psep d r M β x y`. -/
lemma interchange_good_stay_eq_Psep {d r : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    (M : ℕ) (x y : Ssep d r M) :
    (I.μ (Good_int I (toXrSep x).1 ∩ StayAll_int I (toXrSep x).1 M ∩
      End_int I (toXrSep x).1 (toXrSep y).1)).toReal = Psep d r M β x y := by
  let a : Fin 2 → ℕ := ![0, 1]
  let w : Fin 2 → Ssep d r M := ![x, y]
  have hmono : Monotone a := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [a]
  have h := interchange_good_stay_cyl_eq_Psep hβ I M (D₀ := 1) (by omega) a hmono rfl rfl w
  have hR : (∏ j : Fin 1, Psep d r M ((((a j.succ : ℝ) - (a j.castSucc : ℝ)) / ((1 : ℕ) : ℝ)) * β) (w j.castSucc) (w j.succ)) =
      Psep d r M β x y := by
    simp [a, w]
  rw [hR] at h
  rw [← h]
  congr 1
  refine measure_eq_of_ae_iff (PathOK_compl_null hβ.le I) fun ω hOK => ?_
  have hOK' : ω ∈ PathOK I := by simpa using hOK
  constructor
  · rintro ⟨⟨hg, hs⟩, he⟩
    refine ⟨⟨hg, hs⟩, fun j u => ?_⟩
    fin_cases j
    · simp only [Fin.mk_zero, a, w, Matrix.cons_val_zero, Nat.cast_zero, zero_div, Rat.cast_zero, zero_mul]
      exact π_zero_eq_self_of_PathOK I hOK' _
    · simp only [Fin.mk_one, a, w, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, div_one, Rat.cast_one, one_mul]
      exact he u
  · rintro ⟨⟨hg, hs⟩, hc⟩
    refine ⟨⟨hg, hs⟩, fun u => ?_⟩
    have h1 := hc 1 u
    simpa [a, w] using h1

/-! ## Section 4: Box-exit bound, interchange `(24a)` & `(24b)`, and collision bound -/

/-- Helper: maximum `ℓ^∞` coordinate radius of `x : Fin r → Lat d`. -/
def maxCoord {d r : ℕ} (x : Fin r → Lat d) : ℕ :=
  Finset.univ.sup fun u : Fin r => Finset.univ.sup fun i : Fin d => (x u i).natAbs

lemma mem_boxLat_of_maxCoord_le {d r M : ℕ} {x : Fin r → Lat d} (h : maxCoord x ≤ M) (u : Fin r) :
    x u ∈ boxLat d M := by
  rw [mem_boxLat_iff]; intro i
  have h1 : (x u i).natAbs ≤ Finset.univ.sup fun j : Fin d => (x u j).natAbs :=
    Finset.le_sup (f := fun j : Fin d => (x u j).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun j : Fin d => (x u j).natAbs) ≤ maxCoord x :=
    Finset.le_sup (f := fun v : Fin r => Finset.univ.sup fun j : Fin d => (x v j).natAbs) (Finset.mem_univ u)
  have hle : (x u i).natAbs ≤ M := (h1.trans h2).trans h
  omega

/-- Exponential box-exit bound for `StayAll_int`:
`(I.μ (StayAll_int I x.1 M)ᶜ).toReal ≤ 4 * (r * d)² * β * exp(2 β) * exp(-(M - M₀))`. -/
theorem interchange_stay_compl_le {d r : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    (x : Xr d r) {M M₀ : ℕ} (hM₀ : maxCoord x.1 ≤ M₀) (hM : M₀ ≤ M) :
    (I.μ (StayAll_int I x.1 M)ᶜ).toReal ≤
      4 * ((r * d : ℕ) : ℝ) ^ 2 * β * Real.exp (2 * β) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by
  have hx_in : inBox M x := fun u => mem_boxLat_of_maxCoord_le (hM₀.trans hM) u
  let xM : SM d r M := ofXr M x hx_in
  have hxM_eq : (toXr xM).1 = x.1 := by rw [toXr_ofXr]
  have hpart : StayAll_int I x.1 M = ⋃ y ∈ (Finset.univ : Finset (SM d r M)),
      (StayAll_int I x.1 M ∩ End_int I x.1 (toXr y).1) := by
    ext ω
    constructor
    · intro hstay
      have hy_inj : Function.Injective (fun u : Fin r => I.π β ω (x.1 u)) :=
        (I.π β ω).injective.comp x.2
      let yXr : Xr d r := ⟨fun u => I.π β ω (x.1 u), hy_inj⟩
      have hy_in : inBox M yXr := fun u => by
        have := hstay 1 (by norm_num) le_rfl u; simpa using this
      let yM : SM d r M := ofXr M yXr hy_in
      refine Set.mem_iUnion₂.mpr ⟨yM, Finset.mem_univ _, hstay, fun u => ?_⟩
      dsimp only [yM]; rw [toXr_ofXr]
    · intro hU
      obtain ⟨yM, _, hstay, _⟩ := Set.mem_iUnion₂.mp hU
      exact hstay
  have hdisj : ((Finset.univ : Finset (SM d r M)) : Set (SM d r M)).PairwiseDisjoint
      (fun y => StayAll_int I x.1 M ∩ End_int I x.1 (toXr y).1) := by
    intro y1 _ y2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne; apply toXr_injective; ext u i
    exact congrFun ((h1.2 u).symm.trans (h2.2 u)) i
  rw [measure_toReal_compl (measurableSet_StayAll_int I x.1 M), hpart,
    measure_toReal_biUnion_finset hdisj (fun y _ => (measurableSet_StayAll_int I x.1 M).inter (measurableSet_End_int I x.1 (toXr y).1))]
  have hsum_eq : (∑ y : SM d r M, (I.μ (StayAll_int I x.1 M ∩ End_int I x.1 (toXr y).1)).toReal) =
      ∑ y : SM d r M, Pkill d r M β xM y :=
    Finset.sum_congr rfl fun y _ => by rw [← hxM_eq]; exact interchange_stay_eq_Pkill hβ I M xM y
  rw [hsum_eq]
  have hxM_bd : ∀ (u : Fin r) (i : Fin d), ((xM.1 u).1 i).natAbs ≤ M₀ := fun u i => by
    have h1 : (x.1 u i).natAbs ≤ maxCoord x.1 :=
      (Finset.le_sup (f := fun j : Fin d => (x.1 u j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun v : Fin r => Finset.univ.sup fun j : Fin d => (x.1 v j).natAbs) (Finset.mem_univ u))
    exact h1.trans hM₀
  exact Pkill_exit_prob_le xM hxM_bd hβ.le

/-- Helper: if `a ≤ B + C * exp(-M)` for all sufficiently large `M : ℕ`, then `a ≤ B`. -/
lemma le_of_le_add_exp_neg_eventually {a B C : ℝ} {Mmin : ℕ}
    (h : ∀ M : ℕ, Mmin ≤ M → a ≤ B + C * Real.exp (-(M : ℝ))) : a ≤ B := by
  refine le_of_le_add_div_eventually (Kmin := max Mmin 1) (C := |C|) fun M hM => ?_
  have h1 := h M (le_trans (le_max_left _ _) hM)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.exp (-(M : ℝ)) ≤ 1 / (M : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hMpos (by linarith [Real.add_one_le_exp (M : ℝ)])
  have hC : C * Real.exp (-(M : ℝ)) ≤ |C| / (M : ℝ) := by
    calc C * Real.exp (-(M : ℝ)) ≤ |C| * Real.exp (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)
      _ ≤ |C| * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg C)
      _ = |C| / (M : ℝ) := by ring
  linarith

/-- **Interchange `(24a)` & `(24b)` heat-kernel bounds on `Ω`**. -/
theorem interchange_heat_bound (d r : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {β : ℝ}, 0 < β → ∀ (I : InterchangeData d β) (x y : Xr d r),
        (I.μ (End_int I x.1 y.1)).toReal ≤ C₁ * (1 + β) ^ (-(((r * d : ℕ) : ℝ) / 2)) ∧
        (1 ≤ β → (I.μ (End_int I x.1 y.1)).toReal ≤
          C₂ * β ^ (-(((r * d : ℕ) : ℝ) / 2)) *
            Real.exp (-(linfDistXr x y : ℝ) / (2 * Real.sqrt β))) := by
  obtain ⟨C₁, hC₁, h24a⟩ := Pkill_on_diag_bound d r hd hr
  obtain ⟨C₂, hC₂, h24b⟩ := Pkill_off_diag_bound d r hd hr
  refine ⟨C₁, C₂, hC₁, hC₂, fun {β} hβ I x y => ?_⟩
  let M₀ : ℕ := max (maxCoord x.1) (maxCoord y.1)
  have hstep : ∀ (M : ℕ) (hM : M₀ ≤ M),
      (I.μ (End_int I x.1 y.1)).toReal ≤
        Pkill d r M β
          (ofXr M x (show inBox M x from fun u => mem_boxLat_of_maxCoord_le ((le_max_left _ _).trans hM) u))
          (ofXr M y (show inBox M y from fun u => mem_boxLat_of_maxCoord_le ((le_max_right _ _).trans hM) u)) +
        (4 * ((r * d : ℕ) : ℝ) ^ 2 * β * Real.exp (2 * β) * Real.exp (M₀ : ℝ)) * Real.exp (-(M : ℝ)) := by
    intro M hM
    have hx_in : inBox M x := fun u => mem_boxLat_of_maxCoord_le ((le_max_left _ _).trans hM) u
    have hy_in : inBox M y := fun u => mem_boxLat_of_maxCoord_le ((le_max_right _ _).trans hM) u
    let xM : SM d r M := ofXr M x hx_in
    let yM : SM d r M := ofXr M y hy_in
    have h1 := (abs_measure_toReal_sub_inter_le (End_int I x.1 y.1) (StayAll_int I x.1 M)).trans
      (interchange_stay_compl_le hβ I x (le_max_left _ _) hM)
    have h2 : (I.μ (End_int I x.1 y.1 ∩ StayAll_int I x.1 M)).toReal = Pkill d r M β xM yM := by
      rw [Set.inter_comm]
      have hx : (toXr xM).1 = x.1 := by dsimp only [xM]; rw [toXr_ofXr]
      have hy : (toXr yM).1 = y.1 := by dsimp only [yM]; rw [toXr_ofXr]
      rw [← hx, ← hy]
      exact interchange_stay_eq_Pkill hβ I M xM yM
    have hexp : Real.exp (-((M : ℝ) - (M₀ : ℝ))) = Real.exp (M₀ : ℝ) * Real.exp (-(M : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, hexp] at h1
    linarith [(abs_le.mp h1).2]
  constructor
  · refine le_of_le_add_exp_neg_eventually (Mmin := M₀)
      (C := 4 * ((r * d : ℕ) : ℝ) ^ 2 * β * Real.exp (2 * β) * Real.exp (M₀ : ℝ)) fun M hM => ?_
    exact (hstep M hM).trans (add_le_add (h24a M _ _ β hβ.le) le_rfl)
  · intro hβ1
    refine le_of_le_add_exp_neg_eventually (Mmin := M₀)
      (C := 4 * ((r * d : ℕ) : ℝ) ^ 2 * β * Real.exp (2 * β) * Real.exp (M₀ : ℝ)) fun M hM => ?_
    have hx_in : inBox M x := fun u => mem_boxLat_of_maxCoord_le ((le_max_left _ _).trans hM) u
    have hy_in : inBox M y := fun u => mem_boxLat_of_maxCoord_le ((le_max_right _ _).trans hM) u
    have hP := h24b M (ofXr M x hx_in) (ofXr M y hy_in) β hβ1
    rw [toXr_ofXr, toXr_ofXr] at hP
    rw [neg_div]
    exact (hstep M hM).trans (add_le_add hP le_rfl)

/-- **Interchange collision probability bound on `Ω`**:
for `d ≥ 3, r ≥ 2, β ≥ 1, R ≥ 8`, and `x, y : Xr d r` both `R`-separated in `ℓ^∞`,
`(I.μ ((Good_int I x.1)ᶜ ∩ End_int I x.1 y.1)).toReal ≤ C * β^(-(r*d)/2) * R^(2 - d)`. -/
theorem collision_prob_bound_interchange (d r : ℕ) (hd : 3 ≤ d) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 1 ≤ β → ∀ (I : InterchangeData d β) (x y : Xr d r) (R : ℕ), 8 ≤ R →
      (∀ u v : Fin r, u ≠ v → R ≤ linfDist (x.1 u) (x.1 v)) →
      (∀ u v : Fin r, u ≠ v → R ≤ linfDist (y.1 u) (y.1 v)) →
      (I.μ ((Good_int I x.1)ᶜ ∩ End_int I x.1 y.1)).toReal ≤
        C * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
  obtain ⟨C, hC, hPsub⟩ := Pkill_sub_Psep_le d r hd hr
  refine ⟨C, hC, fun {β} hβ I x y R hR8 hxR hyR => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hx_sep : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (x.1 u) (x.1 v) := fun u v huv =>
    (show 2 ≤ R by omega).trans ((hxR u v huv).trans (linfDist_le_l1Dist _ _))
  have hy_sep : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (y.1 u) (y.1 v) := fun u v huv =>
    (show 2 ≤ R by omega).trans ((hyR u v huv).trans (linfDist_le_l1Dist _ _))
  let M₀ : ℕ := max (maxCoord x.1) (maxCoord y.1)
  refine le_of_le_add_exp_neg_eventually (Mmin := M₀)
    (C := 4 * ((r * d : ℕ) : ℝ) ^ 2 * β * Real.exp (2 * β) * Real.exp (M₀ : ℝ)) fun M hM => ?_
  have hx_is : isSepBox M x := ⟨fun u => mem_boxLat_of_maxCoord_le ((le_max_left _ _).trans hM) u, hx_sep⟩
  have hy_is : isSepBox M y := ⟨fun u => mem_boxLat_of_maxCoord_le ((le_max_right _ _).trans hM) u, hy_sep⟩
  let xS : Ssep d r M := ofXrSep M x hx_is
  let yS : Ssep d r M := ofXrSep M y hy_is
  have h1 := (abs_measure_toReal_sub_inter_le ((Good_int I x.1)ᶜ ∩ End_int I x.1 y.1) (StayAll_int I x.1 M)).trans
    (interchange_stay_compl_le hβ0 I x (le_max_left _ _) hM)
  -- `((Good_int)ᶜ ∩ End_int) ∩ StayAll_int = (StayAll_int ∩ End_int) \ (Good_int ∩ StayAll_int ∩ End_int)`!
  have hdiff_set : ((Good_int I x.1)ᶜ ∩ End_int I x.1 y.1) ∩ StayAll_int I x.1 M =
      (StayAll_int I x.1 M ∩ End_int I x.1 y.1) \
      (Good_int I x.1 ∩ StayAll_int I x.1 M ∩ End_int I x.1 y.1) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]; tauto
  have hsub_meas : MeasurableSet (Good_int I x.1 ∩ StayAll_int I x.1 M ∩ End_int I x.1 y.1) :=
    ((measurableSet_Good_int I x.1).inter (measurableSet_StayAll_int I x.1 M)).inter (measurableSet_End_int I x.1 y.1)
  have hsub_set : Good_int I x.1 ∩ StayAll_int I x.1 M ∩ End_int I x.1 y.1 ⊆
      StayAll_int I x.1 M ∩ End_int I x.1 y.1 := fun ω hω => ⟨hω.1.2, hω.2⟩
  have hdiff_eq : (I.μ (((Good_int I x.1)ᶜ ∩ End_int I x.1 y.1) ∩ StayAll_int I x.1 M)).toReal =
      Pkill d r M β xS.1 yS.1 - Psep d r M β xS yS := by
    rw [hdiff_set, measure_sdiff hsub_set hsub_meas.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub_set) (measure_ne_top _ _)]
    have hxS : (toXrSep xS).1 = x.1 := by dsimp only [xS]; rw [toXrSep_ofXrSep]
    have hyS : (toXrSep yS).1 = y.1 := by dsimp only [yS]; rw [toXrSep_ofXrSep]
    have hK_eq : (I.μ (StayAll_int I x.1 M ∩ End_int I x.1 y.1)).toReal = Pkill d r M β xS.1 yS.1 := by
      have hx' : (toXr xS.1).1 = x.1 := hxS
      have hy' : (toXr yS.1).1 = y.1 := hyS
      rw [← hx', ← hy']
      exact interchange_stay_eq_Pkill hβ0 I M xS.1 yS.1
    have hS_eq : (I.μ (Good_int I x.1 ∩ StayAll_int I x.1 M ∩ End_int I x.1 y.1)).toReal = Psep d r M β xS yS := by
      rw [← hxS, ← hyS]
      exact interchange_good_stay_eq_Psep hβ0 I M xS yS
    rw [hK_eq, hS_eq]
  have hP := hPsub M xS yS R hR8
    (fun u v huv => by dsimp only [xS]; rw [toXrSep_ofXrSep]; exact hxR u v huv)
    (fun u v huv => by dsimp only [yS]; rw [toXrSep_ofXrSep]; exact hyR u v huv) β hβ
  have hexp : Real.exp (-((M : ℝ) - (M₀ : ℝ))) = Real.exp (M₀ : ℝ) * Real.exp (-(M : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hdiff_eq, hexp] at h1
  linarith [(abs_le.mp h1).2]

end
end TothPTL
