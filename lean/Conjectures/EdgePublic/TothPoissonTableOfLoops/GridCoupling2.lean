import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiHeatKernel
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision2
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling

/-!
# Random-Walk Grid Coupling, π-λ Path-Law Equality (`good_event_law_eq`), & Multi-Segment Stitching

Completes the probabilistic coupling layer:
1. Single-RW grid coupling (`rw1_stay_eq_Pkill`, `rw1_stay_compl_le`, `rw_heat_bound`, `rw_tail_sum_bound`).
2. `r`-particle independent-RW grid coupling (`rw_stay_eq_prod_Pkill`, `rw_stay_compl_le`,
   `rw_good_stay_cyl_eq_Psep`, `collision_prob_bound_rw`).
3. π-λ path-law equality `good_event_law_eq`: for every `x : Xr d r` with pairwise `l1Dist ≥ 2`
   and every measurable `E : Set (Fin r → ℚ → Lat d)`,
   `(I.μ (Good_int I x.1 ∩ (pathX I x.1)⁻¹' E)).toReal = (νr (Good_rw R β x.1 ∩ (pathY R β x.1)⁻¹' E)).toReal`.
4. Multi-segment independent-increment stitching `rw_multi_segment_law` for `recY`.
-/

namespace TothPTL

open Classical
open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-! ## Section 1: Single-RW grid coupling, `(24a)` & `(24b)`, and tail sum bound -/

def StayAll_rw1 {d : ℕ} (R : RWData d) (x : Lat d) (M : ℕ) (t : ℝ) : Set R.Ξ :=
  {ξ | ∀ q : ℚ, 0 ≤ q → q ≤ 1 → rwPos R x ξ ((q : ℝ) * t) ∈ boxLat d M}

def StayAll_rw {d r : ℕ} (R : RWData d) (β : ℝ) (x : Fin r → Lat d) (M : ℕ) : Set (Fin r → R.Ξ) :=
  {ξ | ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∀ u : Fin r, rwPos R (x u) (ξ u) ((q : ℝ) * β) ∈ boxLat d M}

def Good_rw {d r : ℕ} (R : RWData d) (β : ℝ) (x : Fin r → Lat d) : Set (Fin r → R.Ξ) :=
  {ξ | ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∀ u v : Fin r, u ≠ v →
    2 ≤ l1Dist (rwPos R (x u) (ξ u) ((q : ℝ) * β)) (rwPos R (x v) (ξ v) ((q : ℝ) * β))}

def End_rw {d r : ℕ} (R : RWData d) (β : ℝ) (x y : Fin r → Lat d) : Set (Fin r → R.Ξ) :=
  {ξ | ∀ u : Fin r, rwPos R (x u) (ξ u) β = y u}

lemma measurableSet_StayAll_rw1 {d : ℕ} (R : RWData d) (x : Lat d) (M : ℕ) (t : ℝ) :
    MeasurableSet (StayAll_rw1 R x M t) := by
  have heq : StayAll_rw1 R x M t =
      ⋂ q : {q : ℚ // 0 ≤ q ∧ q ≤ 1}, (fun ξ => rwPos R x ξ ((q.1 : ℝ) * t)) ⁻¹' (boxLat d M : Set (Lat d)) := by
    ext ξ; simp [StayAll_rw1]
  rw [heq]
  exact MeasurableSet.iInter fun q => measurable_rwPos R x ((q.1 : ℝ) * t) MeasurableSet.of_discrete

lemma measurableSet_StayAll_rw {d r : ℕ} (R : RWData d) (β : ℝ) (x : Fin r → Lat d) (M : ℕ) :
    MeasurableSet (StayAll_rw R β x M) := by
  have heq : StayAll_rw R β x M =
      ⋂ u : Fin r, (fun ξ : Fin r → R.Ξ => ξ u) ⁻¹' StayAll_rw1 R (x u) M β := by
    ext ξ; simp [StayAll_rw, StayAll_rw1]; tauto
  rw [heq]
  exact MeasurableSet.iInter fun u => (measurable_pi_apply u) (measurableSet_StayAll_rw1 R (x u) M β)

lemma measurableSet_Good_rw {d r : ℕ} (R : RWData d) (β : ℝ) (x : Fin r → Lat d) :
    MeasurableSet (Good_rw R β x) := by
  have heq : Good_rw R β x =
      ⋂ q : {q : ℚ // 0 ≤ q ∧ q ≤ 1}, ⋂ u : Fin r, ⋂ v : Fin r, ⋂ _h : u ≠ v,
        (fun ξ : Fin r → R.Ξ => (rwPos R (x u) (ξ u) ((q.1 : ℝ) * β), rwPos R (x v) (ξ v) ((q.1 : ℝ) * β))) ⁻¹'
          {p : Lat d × Lat d | 2 ≤ l1Dist p.1 p.2} := by
    ext ξ; simp [Good_rw]
  rw [heq]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun u =>
    MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      (((measurable_rwPos R (x u) ((q.1 : ℝ) * β)).comp (measurable_pi_apply u)).prodMk
        ((measurable_rwPos R (x v) ((q.1 : ℝ) * β)).comp (measurable_pi_apply v))) MeasurableSet.of_discrete

lemma measurableSet_End_rw {d r : ℕ} (R : RWData d) (β : ℝ) (x y : Fin r → Lat d) :
    MeasurableSet (End_rw R β x y) := by
  have heq : End_rw R β x y =
      ⋂ u : Fin r, (fun ξ : Fin r → R.Ξ => rwPos R (x u) (ξ u) β) ⁻¹' {y u} := by
    ext ξ; simp [End_rw]
  rw [heq]
  exact MeasurableSet.iInter fun u => ((measurable_rwPos R (x u) β).comp (measurable_pi_apply u)) MeasurableSet.of_discrete

lemma rwPos_zero {d : ℕ} (R : RWData d) (x : Lat d) (ξ : R.Ξ) : rwPos R x ξ 0 = x := by
  funext i; simp [rwPos, R.hN0]

/-- Single-particle RW step in direction `dir : Fin d × Bool`. -/
def rwStep1 {d : ℕ} (dir : Fin d × Bool) (z : Lat d) : Lat d :=
  fun i => z i + if i = dir.1 then (if dir.2 then 1 else -1) else 0

lemma rwStep1_eq_swapSite {d : ℕ} (dir : Fin d × Bool) (z : Lat d) :
    rwStep1 dir z = swapSite (edgeOfDir z dir) z := by
  rw [swapSite_edgeOfDir]; rfl

/-- Deterministic increment step for `rwPos`: if `N dir t ξ - N dir s ξ = 0` for all `dir`,
then `rwPos` is constant on `[s, t]`; if `= 1` for a unique `dir₀` and `0` elsewhere, then
`rwPos` at `t` is `rwStep1 dir₀ (rwPos s)` and at every `u ∈ [s, t]` is either `rwPos s` or `rwStep1 dir₀ (rwPos s)`. -/
lemma rwPos_step_det {d : ℕ} (R : RWData d) (x : Lat d) (ξ : R.Ξ) {s t : ℝ} (hst : s ≤ t)
    (o : Option (Fin d × Bool))
    (hinc : ∀ dir : Fin d × Bool, R.N dir t ξ - R.N dir s ξ = if o = some dir then 1 else 0) :
    rwPos R x ξ t = o.elim (rwPos R x ξ s) (fun dir₀ => rwStep1 dir₀ (rwPos R x ξ s)) ∧
    ∀ u : ℝ, s ≤ u → u ≤ t →
      rwPos R x ξ u = rwPos R x ξ s ∨
      rwPos R x ξ u = o.elim (rwPos R x ξ s) (fun dir₀ => rwStep1 dir₀ (rwPos R x ξ s)) := by
  have hmono_le : ∀ dir u, s ≤ u → u ≤ t → R.N dir s ξ ≤ R.N dir u ξ ∧ R.N dir u ξ ≤ R.N dir t ξ :=
    fun dir u hsu hut => ⟨R.hN_mono dir ξ hsu, R.hN_mono dir ξ hut⟩
  have hN_other : ∀ dir u, s ≤ u → u ≤ t → o ≠ some dir → R.N dir u ξ = R.N dir s ξ := fun dir u hsu hut hne => by
    have h0 := hinc dir; simp only [hne, ↓reduceIte] at h0
    have ⟨h1, h2⟩ := hmono_le dir u hsu hut
    omega
  cases o with
  | none =>
    have hconst : ∀ u, s ≤ u → u ≤ t → rwPos R x ξ u = rwPos R x ξ s := fun u hsu hut => by
      funext i; unfold rwPos
      rw [hN_other (i, true) u hsu hut (by simp), hN_other (i, false) u hsu hut (by simp)]
    exact ⟨hconst t hst le_rfl, fun u hsu hut => Or.inl (hconst u hsu hut)⟩
  | some dir₀ =>
    have h1 := hinc dir₀; simp only [↓reduceIte] at h1
    have h_st : R.N dir₀ s ξ ≤ R.N dir₀ t ξ := R.hN_mono dir₀ ξ hst
    have hNt : R.N dir₀ t ξ = R.N dir₀ s ξ + 1 := by omega
    have hval_eq : ∀ u, s ≤ u → u ≤ t →
        (R.N dir₀ u ξ = R.N dir₀ s ξ → rwPos R x ξ u = rwPos R x ξ s) ∧
        (R.N dir₀ u ξ = R.N dir₀ s ξ + 1 → rwPos R x ξ u = rwStep1 dir₀ (rwPos R x ξ s)) := fun u hsu hut => by
      constructor <;> intro hNu
      · funext i; unfold rwPos
        have ht : R.N (i, true) u ξ = R.N (i, true) s ξ := by
          by_cases h : dir₀ = (i, true)
          · rw [← h]; exact hNu
          · exact hN_other (i, true) u hsu hut (by simp [h])
        have hf : R.N (i, false) u ξ = R.N (i, false) s ξ := by
          by_cases h : dir₀ = (i, false)
          · rw [← h]; exact hNu
          · exact hN_other (i, false) u hsu hut (by simp [h])
        rw [ht, hf]
      · funext i; unfold rwPos rwStep1
        rcases dir₀ with ⟨i₀, b₀⟩
        by_cases hi : i = i₀
        · subst hi
          cases b₀
          · have ht : R.N (i, true) u ξ = R.N (i, true) s ξ :=
              hN_other (i, true) u hsu hut (by simp)
            rw [ht, hNu]; push_cast; simp; ring
          · have hf : R.N (i, false) u ξ = R.N (i, false) s ξ :=
              hN_other (i, false) u hsu hut (by simp)
            rw [hf, hNu]; push_cast; simp; ring
        · have ht : R.N (i, true) u ξ = R.N (i, true) s ξ :=
            hN_other (i, true) u hsu hut (by intro heq; exact hi (congrArg Prod.fst (Option.some.inj heq)).symm)
          have hf : R.N (i, false) u ξ = R.N (i, false) s ξ :=
            hN_other (i, false) u hsu hut (by intro heq; exact hi (congrArg Prod.fst (Option.some.inj heq)).symm)
          rw [ht, hf]; simp [hi]
    refine ⟨(hval_eq t hst le_rfl).2 hNt, fun u hsu hut => ?_⟩
    have ⟨hl, hr⟩ := hmono_le dir₀ u hsu hut
    have hcases : R.N dir₀ u ξ = R.N dir₀ s ξ ∨ R.N dir₀ u ξ = R.N dir₀ s ξ + 1 := by omega
    rcases hcases with h0 | h1'
    · exact Or.inl ((hval_eq u hsu hut).1 h0)
    · exact Or.inr ((hval_eq u hsu hut).2 h1')

/-! ### `r = 1` discrete step matrix identity & `rw1_stay_eq_Pkill` -/

abbrev OptDir1 (d : ℕ) := Option (Fin d × Bool)

def stepProbRW1 (d : ℕ) (h : ℝ) (o : OptDir1 d) : ℝ :=
  match o with
  | none => Real.exp (-(((2 * d : ℕ) : ℝ) * h))
  | some _ => Real.exp (-(((2 * d : ℕ) : ℝ) * h)) * h

def stepSM1 {d M : ℕ} (o : OptDir1 d) (x : SM d 1 M) : Option (SM d 1 M) :=
  match o with
  | none => some x
  | some dir =>
    let x' : Xr d 1 := swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)
    if h : inBox M x' then some (ofXr M x' h) else none

lemma Q1RW_eq_sum (d M : ℕ) (h : ℝ) (x y : SM d 1 M) :
    Q1RW d M h x y = ∑ o : OptDir1 d, if stepSM1 o x = some y then stepProbRW1 d h o else 0 := by
  let xS : Ssep d 1 M := ⟨x, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  let yS : Ssep d 1 M := ⟨y, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  have hL : Lkill d 1 M x y = ∑ dir : Fin d × Bool, edgeMatSep d 1 M (edgeOfDir ((toXr x).1 0) dir) xS yS := by
    rw [← Lsep_eq_Lkill_on_Ssep d 1 M xS yS, Lsep_eq_rw_sum]
    have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
    rw [huniv1, Finset.sum_singleton]; rfl
  rw [Fintype.sum_option]
  have hnone : (if stepSM1 (none : OptDir1 d) x = some y then stepProbRW1 d h none else 0) =
      Real.exp (-(((2 * d : ℕ) : ℝ) * h)) * (if x = y then 1 else 0) := by
    unfold stepSM1 stepProbRW1; simp only [Option.some.injEq]; split_ifs <;> ring
  have hsome : (∑ dir : Fin d × Bool, if stepSM1 (some dir) x = some y then stepProbRW1 d h (some dir) else 0) =
      Real.exp (-(((2 * d : ℕ) : ℝ) * h)) * h * (((2 * d : ℕ) : ℝ) * (if x = y then 1 else 0) + Lkill d 1 M x y) := by
    rw [hL]
    have hcard : ((Finset.univ : Finset (Fin d × Bool)).card : ℝ) = ((2 * d : ℕ) : ℝ) := by
      simp [Fintype.card_prod]; ring
    have hsplit : ((2 * d : ℕ) : ℝ) * (if x = y then (1 : ℝ) else 0) +
        ∑ dir : Fin d × Bool, edgeMatSep d 1 M (edgeOfDir ((toXr x).1 0) dir) xS yS =
        ∑ dir : Fin d × Bool, ((if x = y then (1 : ℝ) else 0) + edgeMatSep d 1 M (edgeOfDir ((toXr x).1 0) dir) xS yS) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dir _ => ?_
    unfold stepSM1 stepProbRW1 edgeMatSep
    have hxy_iff : (xS = yS) ↔ (x = y) := ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩
    have hsub_xy : (if xS = yS then (1 : ℝ) else 0) = (if x = y then 1 else 0) := by
      by_cases hxy : x = y
      · subst hxy; simp [xS, yS]
      · have hne : xS ≠ yS := fun h' => hxy (hxy_iff.mp h'); simp [hxy, hne]
    rw [hsub_xy]
    have hxs : toXrSep xS = toXr x := rfl
    rw [hxs]
    have his_iff : isSepBox M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) ↔
        inBox M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) :=
      ⟨fun h' => h'.1, fun h' => ⟨h', fun a b hab => absurd (Subsingleton.elim a b) hab⟩⟩
    by_cases hin : inBox M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x))
    · have his : isSepBox M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) := his_iff.mpr hin
      simp only [hin, his, ↓reduceDIte, Option.some.injEq]
      have heq_iff : (ofXrSep M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) his = yS) ↔
          (ofXr M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) hin = y) :=
        ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩
      by_cases hof : ofXr M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) hin = y
      · have hof' : ofXrSep M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) his = yS := heq_iff.mpr hof
        simp only [hof, hof', ↓reduceIte]; ring
      · have hof' : ofXrSep M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) his ≠ yS := fun h' => hof (heq_iff.mp h')
        simp only [hof, hof', ↓reduceIte]; ring
    · have hnis : ¬ isSepBox M (swapXr (edgeOfDir ((toXr x).1 0) dir) (toXr x)) := fun h' => hin (his_iff.mp h')
      simp only [hin, hnis, ↓reduceDIte, reduceCtorEq, ↓reduceIte]; ring
  rw [hnone, hsome]
  unfold Q1RW; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]; ring

def SeqEventRW1 {d : ℕ} (R : RWData d) (t : ℝ) (K : ℕ) (σ : Fin K → OptDir1 d) : Set R.Ξ :=
  {ξ | ∀ (k : Fin K) (dir : Fin d × Bool),
    R.N dir ((((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * t) ξ - R.N dir (((k.1 : ℝ) / (K : ℝ)) * t) ξ =
      if σ k = some dir then 1 else 0}

def GoodGridRW1 {d : ℕ} (R : RWData d) (t : ℝ) (K : ℕ) : Set R.Ξ :=
  ⋃ σ : Fin K → OptDir1 d, SeqEventRW1 R t K σ

lemma measurableSet_SeqEventRW1 {d : ℕ} (R : RWData d) (t : ℝ) (K : ℕ) (σ : Fin K → OptDir1 d) :
    MeasurableSet (SeqEventRW1 R t K σ) := by
  have heq : SeqEventRW1 R t K σ =
      ⋂ k : Fin K, ⋂ dir : Fin d × Bool,
        (fun ξ => R.N dir ((((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * t) ξ - R.N dir (((k.1 : ℝ) / (K : ℝ)) * t) ξ) ⁻¹'
          {if σ k = some dir then 1 else 0} := by
    ext ξ; simp [SeqEventRW1]
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun dir =>
    ((R.hN_meas dir _).sub (R.hN_meas dir _)) MeasurableSet.of_discrete

lemma pairwiseDisjoint_SeqEventRW1 {d : ℕ} (R : RWData d) (t : ℝ) (K : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin K → OptDir1 d)) (SeqEventRW1 R t K) := by
  intro σ1 _ σ2 _ hne
  have hex : ∃ k : Fin K, σ1 k ≠ σ2 k := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hk⟩ := hex
  rw [Function.onFun, Set.disjoint_left]
  intro ξ h1 h2
  cases hσ1 : σ1 k with
  | none =>
    cases hσ2 : σ2 k with
    | none => exact hk (hσ1.trans hσ2.symm)
    | some dir₀ =>
      have a1 := h1 k dir₀; have a2 := h2 k dir₀; simp [hσ1, hσ2] at a1 a2; omega
  | some dir₀ =>
    have a1 := h1 k dir₀; have a2 := h2 k dir₀
    have hne' : σ2 k ≠ some dir₀ := fun h => hk (hσ1.trans h.symm)
    simp [hσ1, hne'] at a1 a2; omega

lemma measure_SeqEventRW1 {d : ℕ} (R : RWData d) {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K)
    (σ : Fin K → OptDir1 d) :
    (R.ν (SeqEventRW1 R t K σ)).toReal = ∏ k : Fin K, stepProbRW1 d (t / (K : ℝ)) (σ k) := by
  let Dir := Fin d × Bool
  let eIdx : Fin K × Dir ≃ Fin (Fintype.card (Fin K × Dir)) := Fintype.equivFin (Fin K × Dir)
  let dirFn : Fin (Fintype.card (Fin K × Dir)) → Dir := fun i => (eIdx.symm i).2
  let aFn : Fin (Fintype.card (Fin K × Dir)) → ℝ := fun i => (((eIdx.symm i).1.1 : ℝ) / (K : ℝ)) * t
  let bFn : Fin (Fintype.card (Fin K × Dir)) → ℝ := fun i => ((((eIdx.symm i).1.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * t
  let kFn : Fin (Fintype.card (Fin K × Dir)) → ℕ := fun i => if σ (eIdx.symm i).1 = some (eIdx.symm i).2 then 1 else 0
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hset : SeqEventRW1 R t K σ =
      {ξ | ∀ i, R.N (dirFn i) (bFn i) ξ - R.N (dirFn i) (aFn i) ξ = kFn i} := by
    ext ξ; constructor
    · intro h i; exact h (eIdx.symm i).1 (eIdx.symm i).2
    · intro h k dir; simpa [dirFn, aFn, bFn, kFn] using h (eIdx (k, dir))
  rw [hset, R.hN_law _ dirFn aFn bFn kFn]
  · rw [← Equiv.prod_comp eIdx, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hdiff : ∀ dir : Dir, bFn (eIdx (k, dir)) - aFn (eIdx (k, dir)) = t / (K : ℝ) := fun dir => by
      simp only [aFn, bFn, Equiv.symm_apply_apply]; push_cast; field_simp [hKpos.ne']; ring
    have hcardD : Fintype.card Dir = 2 * d := by simp [Dir, Fintype.card_prod]; omega
    cases hσ : σ k with
    | none =>
      have h1 : ∀ dir : Dir, Real.exp (-(bFn (eIdx (k, dir)) - aFn (eIdx (k, dir)))) *
          (bFn (eIdx (k, dir)) - aFn (eIdx (k, dir))) ^ kFn (eIdx (k, dir)) / ((kFn (eIdx (k, dir))).factorial : ℝ) =
          Real.exp (-(t / (K : ℝ))) := fun dir => by rw [hdiff dir]; simp [kFn, hσ]
      rw [Finset.prod_congr rfl (fun dir _ => h1 dir), Finset.prod_const, Finset.card_univ, hcardD, ← Real.exp_nat_mul]
      unfold stepProbRW1; congr 1; ring
    | some dir₀ =>
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ dir₀)]
      have h0 : Real.exp (-(bFn (eIdx (k, dir₀)) - aFn (eIdx (k, dir₀)))) *
          (bFn (eIdx (k, dir₀)) - aFn (eIdx (k, dir₀))) ^ kFn (eIdx (k, dir₀)) / ((kFn (eIdx (k, dir₀))).factorial : ℝ) =
          Real.exp (-(t / (K : ℝ))) * (t / (K : ℝ)) := by rw [hdiff dir₀]; simp [kFn, hσ]
      have hrest : ∀ dir ∈ Finset.univ.erase dir₀,
          Real.exp (-(bFn (eIdx (k, dir)) - aFn (eIdx (k, dir)))) *
          (bFn (eIdx (k, dir)) - aFn (eIdx (k, dir))) ^ kFn (eIdx (k, dir)) / ((kFn (eIdx (k, dir))).factorial : ℝ) =
          Real.exp (-(t / (K : ℝ))) := fun dir hdir => by
        have hne : dir₀ ≠ dir := Ne.symm (Finset.mem_erase.mp hdir).1
        rw [hdiff dir]; simp [kFn, hσ, hne]
      rw [h0, Finset.prod_congr rfl hrest, mul_comm (Real.exp _) (t / (K : ℝ)), mul_assoc,
        Finset.mul_prod_erase Finset.univ (fun _ : Dir => Real.exp (-(t / (K : ℝ)))) (Finset.mem_univ dir₀),
        Finset.prod_const, Finset.card_univ, hcardD, ← Real.exp_nat_mul, mul_comm]
      unfold stepProbRW1; congr 2; ring
  · intro i; dsimp only [aFn, bFn]
    exact ⟨by positivity, mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by push_cast; linarith) hKpos) ht⟩
  · intro i j hij hdir
    have hkne : (eIdx.symm i).1 ≠ (eIdx.symm j).1 := fun h =>
      hij (eIdx.symm.injective (Prod.ext h hdir))
    dsimp only [aFn, bFn]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hgt
    · left; refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hKpos.le) ht.le
      exact_mod_cast (show (eIdx.symm i).1.1 + 1 ≤ (eIdx.symm j).1.1 by omega)
    · right; refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hKpos.le) ht.le
      exact_mod_cast (show (eIdx.symm j).1.1 + 1 ≤ (eIdx.symm i).1.1 by omega)

lemma measure_GoodGridRW1_compl_le {d : ℕ} (R : RWData d) {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 0 < K) :
    (R.ν (GoodGridRW1 R t K)ᶜ).toReal ≤ ((2 * d : ℕ) : ℝ) ^ 2 * t ^ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmeas : MeasurableSet (GoodGridRW1 R t K) := MeasurableSet.iUnion fun σ => measurableSet_SeqEventRW1 R t K σ
  have hprob : (R.ν (GoodGridRW1 R t K)).toReal =
      (Real.exp (-(((2 * d : ℕ) : ℝ) * (t / (K : ℝ)))) * (1 + ((2 * d : ℕ) : ℝ) * (t / (K : ℝ)))) ^ K := by
    have hEq : GoodGridRW1 R t K = ⋃ σ ∈ (Finset.univ : Finset (Fin K → OptDir1 d)), SeqEventRW1 R t K σ := by
      ext ξ; simp [GoodGridRW1]
    rw [hEq, measure_toReal_biUnion_finset
      (fun a _ b _ h => pairwiseDisjoint_SeqEventRW1 R t K (Set.mem_univ _) (Set.mem_univ _) h)
      (fun σ _ => measurableSet_SeqEventRW1 R t K σ)]
    simp_rw [measure_SeqEventRW1 R ht hK]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (o : OptDir1 d) => stepProbRW1 d (t / (K : ℝ)) o),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Fintype.sum_option]; unfold stepProbRW1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring
  rw [measure_toReal_compl hmeas, hprob]
  let N : ℝ := ((2 * d : ℕ) : ℝ)
  let Δ : ℝ := t / (K : ℝ)
  let p : ℝ := Real.exp (-(N * Δ)) * (1 + N * Δ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    calc p ≤ Real.exp (-(N * Δ)) * Real.exp (N * Δ) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (N * Δ)]) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1mp : 1 - p ≤ (N * Δ) ^ 2 := by
    have h := exp_sub_one_sub_le (show 0 ≤ N * Δ by positivity)
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-(N * Δ)))
    have hexp : Real.exp (-(N * Δ)) * Real.exp (N * Δ) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hL : Real.exp (-(N * Δ)) * (Real.exp (N * Δ) - 1 - N * Δ) = 1 - p := by
      dsimp only [p]; linarith [show Real.exp (-(N * Δ)) * (Real.exp (N * Δ) - 1 - N * Δ) =
        Real.exp (-(N * Δ)) * Real.exp (N * Δ) - Real.exp (-(N * Δ)) * (1 + N * Δ) by ring]
    have hR : Real.exp (-(N * Δ)) * ((N * Δ) ^ 2 * Real.exp (N * Δ)) = (N * Δ) ^ 2 := by
      rw [mul_left_comm, hexp, mul_one]
    linarith
  have hpow : 1 - p ^ K ≤ (K : ℝ) * (1 - p) := by
    have hind : ∀ n : ℕ, 1 - p ^ n ≤ (n : ℝ) * (1 - p) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        have : 1 - p ^ (n + 1) = (1 - p ^ n) + p ^ n * (1 - p) := by ring
        nlinarith [pow_le_one₀ (n := n) hp0 hp1, sub_nonneg.mpr hp1]
    exact hind K
  calc 1 - p ^ K ≤ (K : ℝ) * (1 - p) := hpow
    _ ≤ (K : ℝ) * (N * Δ) ^ 2 := mul_le_mul_of_nonneg_left h1mp hKpos.le
    _ = N ^ 2 * t ^ 2 / (K : ℝ) := by dsimp only [Δ]; field_simp [hKpos.ne']

/-- Exact identity `(R.ν (StayAll_rw1 R ((toXr x).1 0) M t ∩ {ξ | rwPos R ((toXr x).1 0) ξ t = (toXr y).1 0})).toReal = Pkill d 1 M t x y`. -/
theorem rw1_stay_eq_Pkill {d : ℕ} (R : RWData d) {t : ℝ} (ht : 0 < t) (M : ℕ) (x y : SM d 1 M) :
    (R.ν (StayAll_rw1 R ((toXr x).1 0) M t ∩ {ξ | rwPos R ((toXr x).1 0) ξ t = (toXr y).1 0})).toReal =
      Pkill d 1 M t x y := by
  let A : Set R.Ξ := StayAll_rw1 R ((toXr x).1 0) M t ∩ {ξ | rwPos R ((toXr x).1 0) ξ t = (toXr y).1 0}
  let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
  obtain ⟨_, _, hQ_err⟩ := discrete_step_pow_error (L := Lkill d 1 M)
    (fun _ _ => Lkill_off_nonneg d 1 M) (Lkill_row_sum_nonpos d 1 M) (N := N_1)
    (Nat.cast_nonneg _) (fun z => by dsimp only [N_1]; rw [Lkill_one_diag, neg_neg])
  let C_err : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 M) (SM d 1 M) ℝ)‖ + N_1 * ‖Lkill d 1 M‖ +
    ‖Lkill d 1 M‖ ^ 2 * Real.exp ‖Lkill d 1 M‖
  have hiff_run : ∀ {K : ℕ} (hK : 0 < K) {σ : Fin K → OptDir1 d} {ξ : R.Ξ},
      ξ ∈ SeqEventRW1 R t K σ → (ξ ∈ A ↔ runSeq stepSM1 σ x = some y) := by
    intro K hK σ ξ hσ
    have hmain : ∀ (k : ℕ) (hk : k ≤ K) (z : SM d 1 M),
        ((∀ q : ℚ, 0 ≤ q → q ≤ (k : ℚ) / (K : ℚ) → rwPos R ((toXr x).1 0) ξ ((q : ℝ) * t) ∈ boxLat d M) ∧
          rwPos R ((toXr x).1 0) ξ (((k : ℚ) / (K : ℚ) : ℝ) * t) = (toXr z).1 0) ↔
        runPrefix stepSM1 σ k hk x = some z := by
      intro k
      induction k with
      | zero =>
        intro hk z; unfold runPrefix runSeq; constructor
        · rintro ⟨_, hend⟩
          congr 1; apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
          simp only [Nat.cast_zero, zero_div, Rat.cast_zero, zero_mul, rwPos_zero] at hend
          exact congrFun hend i
        · intro h; have hxz : x = z := Option.some.inj h; subst hxz
          refine ⟨fun q hq0 hq_le => ?_, by simp [rwPos_zero]⟩
          have hq : q = 0 := le_antisymm (by simpa using hq_le) hq0
          subst hq; simp [rwPos_zero, inBox_toXr x 0]
      | succ k ih =>
        intro hk z
        have hk' : k ≤ K := Nat.le_of_succ_le hk
        let kf : Fin K := ⟨k, hk⟩
        let qs : ℚ := (k : ℚ) / (K : ℚ)
        let qt : ℚ := ((k + 1 : ℕ) : ℚ) / (K : ℚ)
        have hK_qpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK
        have hqs0 : 0 ≤ qs := div_nonneg (Nat.cast_nonneg k) hK_qpos.le
        have hlt : qs < qt := div_lt_div_of_pos_right (by push_cast; linarith) hK_qpos
        have hst : (qs : ℝ) * t ≤ (qt : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) ht.le
        have hqs_r : (qs : ℝ) * t = ((kf.1 : ℝ) / (K : ℝ)) * t := by dsimp only [qs, kf]; push_cast; rfl
        have hqt_r : (qt : ℝ) * t = (((kf.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * t := by dsimp only [qt, kf]; push_cast; rfl
        have hdet := rwPos_step_det R ((toXr x).1 0) ξ hst (σ kf) (fun dir => by rw [hqs_r, hqt_r]; exact hσ kf dir)
        have hrun_step : runPrefix stepSM1 σ (k + 1) hk x = (runPrefix stepSM1 σ k hk' x).bind (stepSM1 (σ kf)) := rfl
        have hqs_cast : (qs : ℝ) = ((k : ℚ) : ℝ) / ((K : ℚ) : ℝ) := Rat.cast_div _ _
        have hqt_cast : (qt : ℝ) = (((k + 1 : ℕ) : ℚ) : ℝ) / ((K : ℚ) : ℝ) := Rat.cast_div _ _
        constructor
        · rintro ⟨hstay, hend⟩
          let wXr : Xr d 1 := ⟨fun _ => rwPos R ((toXr x).1 0) ξ ((qs : ℝ) * t), fun a b _ => Subsingleton.elim a b⟩
          have hw_in : inBox M wXr := fun u => by rw [Subsingleton.elim u 0]; exact hstay qs hqs0 hlt.le
          let w : SM d 1 M := ofXr M wXr hw_in
          have hw_eq : rwPos R ((toXr x).1 0) ξ ((qs : ℝ) * t) = (toXr w).1 0 := by dsimp only [w]; rw [toXr_ofXr]
          have hprev : runPrefix stepSM1 σ k hk' x = some w :=
            (ih hk' w).mp ⟨fun q hq0 hq_le => hstay q hq0 (hq_le.trans hlt.le), by rw [← hqs_cast]; exact hw_eq⟩
          rw [hrun_step, hprev, Option.bind_some]
          cases hσk : σ kf with
          | none =>
            rw [hσk] at hdet; simp only [Option.elim_none] at hdet
            rw [← hqt_cast, hdet.1, hw_eq] at hend
            have hwz : w = z := toXr_injective (by ext u i; rw [Subsingleton.elim u 0]; exact congrFun hend i)
            simp [stepSM1, hwz]
          | some dir₀ =>
            rw [hσk] at hdet; simp only [Option.elim_some] at hdet
            rw [← hqt_cast, hdet.1, hw_eq, rwStep1_eq_swapSite] at hend
            have hsw : swapXr (edgeOfDir ((toXr w).1 0) dir₀) (toXr w) = toXr z := by
              ext u i; rw [Subsingleton.elim u 0]; exact congrFun hend i
            unfold stepSM1
            have hin : inBox M (swapXr (edgeOfDir ((toXr w).1 0) dir₀) (toXr w)) := hsw.symm ▸ inBox_toXr z
            simp only [hin, ↓reduceDIte, Option.some.injEq]
            exact toXr_injective (by rw [toXr_ofXr, hsw])
        · intro hrun
          rw [hrun_step] at hrun
          cases hprev : runPrefix stepSM1 σ k hk' x with
          | none => rw [hprev] at hrun; simp at hrun
          | some w =>
            rw [hprev, Option.bind_some] at hrun
            obtain ⟨hstay_prev, hw_eq'⟩ := (ih hk' w).mpr hprev
            have hw_eq : rwPos R ((toXr x).1 0) ξ ((qs : ℝ) * t) = (toXr w).1 0 := by rw [hqs_cast]; exact hw_eq'
            cases hσk : σ kf with
            | none =>
              rw [hσk] at hrun hdet; simp only [Option.elim_none] at hdet
              have hwz : w = z := Option.some.inj hrun
              subst hwz
              refine ⟨fun q hq0 hq_le => ?_, by rw [← hqt_cast, hdet.1, hw_eq]⟩
              by_cases hqs : q ≤ qs
              · exact hstay_prev q hq0 hqs
              · have hlo : (qs : ℝ) * t ≤ (q : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_ge hqs) ht.le
                have hhi : (q : ℝ) * t ≤ (qt : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le) ht.le
                rcases hdet.2 ((q : ℝ) * t) hlo hhi with h1' | h1' <;> rw [h1', hw_eq] <;> exact inBox_toXr w 0
            | some dir₀ =>
              rw [hσk] at hrun hdet; simp only [Option.elim_some] at hdet; unfold stepSM1 at hrun
              by_cases hin : inBox M (swapXr (edgeOfDir ((toXr w).1 0) dir₀) (toXr w))
              · simp only [hin, ↓reduceDIte, Option.some.injEq] at hrun
                have hsw : swapXr (edgeOfDir ((toXr w).1 0) dir₀) (toXr w) = toXr z := by rw [← hrun, toXr_ofXr]
                have hend_z : rwStep1 dir₀ (rwPos R ((toXr x).1 0) ξ ((qs : ℝ) * t)) = (toXr z).1 0 := by
                  rw [hw_eq, rwStep1_eq_swapSite]; exact congrFun (congrArg Subtype.val hsw) 0
                refine ⟨fun q hq0 hq_le => ?_, by rw [← hqt_cast, hdet.1, hend_z]⟩
                by_cases hqs : q ≤ qs
                · exact hstay_prev q hq0 hqs
                · have hlo : (qs : ℝ) * t ≤ (q : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_ge hqs) ht.le
                  have hhi : (q : ℝ) * t ≤ (qt : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le) ht.le
                  rcases hdet.2 ((q : ℝ) * t) hlo hhi with h1' | h2'
                  · rw [h1', hw_eq]; exact inBox_toXr w 0
                  · rw [h2', hend_z]; exact inBox_toXr z 0
              · simp only [hin, ↓reduceDIte] at hrun; simp at hrun
    have h1 := hmain K le_rfl y
    have hdiv : ((K : ℚ) / (K : ℚ)) = 1 := div_self (Nat.cast_ne_zero.mpr hK.ne')
    have hdivR : (((K : ℚ) : ℝ) / ((K : ℚ) : ℝ)) = 1 := div_self (by positivity)
    simpa only [A, StayAll_rw1, runPrefix, hdiv, hdivR, one_mul, Set.mem_inter_iff, Set.mem_ofPred_eq] using h1
  have hbound : ∀ K : ℕ, Nat.ceil t + 1 ≤ K →
      |(R.ν A).toReal - Pkill d 1 M t x y| ≤ (N_1 ^ 2 * t ^ 2 + C_err * t ^ 2) / (K : ℝ) := by
    intro K hK
    have hKpos : 0 < K := by omega
    have ht_le_K : t ≤ (K : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast (show Nat.ceil t ≤ K by omega))
    have hgrid := (abs_measure_toReal_sub_inter_le A (GoodGridRW1 R t K)).trans
      (measure_GoodGridRW1_compl_le R ht hKpos)
    have hA_good : (R.ν (A ∩ GoodGridRW1 R t K)).toReal = (Q1RW d M (t / (K : ℝ)) ^ K) x y := by
      let Sgood : Finset (Fin K → OptDir1 d) := Finset.univ.filter (fun σ => runSeq stepSM1 σ x = some y)
      have heq : A ∩ GoodGridRW1 R t K = ⋃ σ ∈ Sgood, SeqEventRW1 R t K σ := by
        ext ξ; constructor
        · rintro ⟨hA, hG⟩
          obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hG
          exact Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_run hKpos hσ).mp hA⟩, hσ⟩
        · intro hU
          obtain ⟨σ, hσ_mem, hσ⟩ := Set.mem_iUnion₂.mp hU
          exact ⟨(hiff_run hKpos hσ).mpr (Finset.mem_filter.mp hσ_mem).2, Set.mem_iUnion.mpr ⟨σ, hσ⟩⟩
      rw [heq, measure_toReal_biUnion_finset
        (fun a _ b _ h => pairwiseDisjoint_SeqEventRW1 R t K (Set.mem_univ _) (Set.mem_univ _) h)
        (fun σ _ => measurableSet_SeqEventRW1 R t K σ)]
      simp_rw [measure_SeqEventRW1 R ht hKpos]
      rw [Finset.sum_filter]
      exact sum_runSeq_eq_mat_pow (Q1RW_eq_sum d M (t / (K : ℝ))) K x y
    have hmat : |(Q1RW d M (t / (K : ℝ)) ^ K) x y - Pkill d 1 M t x y| ≤ C_err * t ^ 2 / (K : ℝ) := by
      have h1 := Matrix.norm_apply_le_linfty_opNorm (Q1RW d M (t / (K : ℝ)) ^ K - Pkill d 1 M t) x y
      rw [Matrix.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans (hQ_err K (by omega) t ht.le ht_le_K)
    rw [hA_good] at hgrid
    have htri := abs_sub_le (R.ν A).toReal ((Q1RW d M (t / (K : ℝ)) ^ K) x y) (Pkill d 1 M t x y)
    have hadd : N_1 ^ 2 * t ^ 2 / (K : ℝ) + C_err * t ^ 2 / (K : ℝ) = (N_1 ^ 2 * t ^ 2 + C_err * t ^ 2) / (K : ℝ) := by ring
    linarith
  have hle0 : |(R.ν A).toReal - Pkill d 1 M t x y| ≤ 0 :=
    le_of_le_add_div_eventually (Kmin := Nat.ceil t + 1) (B := 0) (C := N_1 ^ 2 * t ^ 2 + C_err * t ^ 2)
      fun K hK => by simpa using hbound K hK
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

theorem rw1_stay_compl_le {d : ℕ} (R : RWData d) (x : Lat d) {t : ℝ} (ht : 0 < t)
    {M M₀ : ℕ} (hM₀ : ∀ i : Fin d, (x i).natAbs ≤ M₀) (hM : M₀ ≤ M) :
    (R.ν (StayAll_rw1 R x M t)ᶜ).toReal ≤
      4 * (d : ℝ) ^ 2 * t * Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by
  let xXr : Xr d 1 := ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩
  have hx_in : inBox M xXr := fun u => by
    rw [mem_boxLat_iff]; intro i; have := (hM₀ i).trans hM; dsimp only [xXr]; omega
  let xM : SM d 1 M := ofXr M xXr hx_in
  have hxM_eq : (toXr xM).1 0 = x := by dsimp only [xM]; rw [toXr_ofXr]
  have hpart : StayAll_rw1 R x M t = ⋃ y ∈ (Finset.univ : Finset (SM d 1 M)),
      (StayAll_rw1 R x M t ∩ {ξ | rwPos R x ξ t = (toXr y).1 0}) := by
    ext ξ; constructor
    · intro hstay
      let yXr : Xr d 1 := ⟨fun _ => rwPos R x ξ t, fun a b _ => Subsingleton.elim a b⟩
      have hy_in : inBox M yXr := fun _ => by have := hstay 1 (by norm_num) le_rfl; simpa [yXr] using this
      let yM : SM d 1 M := ofXr M yXr hy_in
      refine Set.mem_iUnion₂.mpr ⟨yM, Finset.mem_univ _, hstay, ?_⟩
      change rwPos R x ξ t = (toXr yM).1 0
      dsimp only [yM]; rw [toXr_ofXr]
    · intro hU; obtain ⟨_, _, hstay, _⟩ := Set.mem_iUnion₂.mp hU; exact hstay
  have hdisj : ((Finset.univ : Finset (SM d 1 M)) : Set (SM d 1 M)).PairwiseDisjoint
      (fun y => StayAll_rw1 R x M t ∩ {ξ | rwPos R x ξ t = (toXr y).1 0}) := by
    intro y1 _ y2 _ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    apply hne; apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
    exact congrFun (h1.2.symm.trans h2.2) i
  rw [measure_toReal_compl (measurableSet_StayAll_rw1 R x M t), hpart,
    measure_toReal_biUnion_finset hdisj (fun y _ => (measurableSet_StayAll_rw1 R x M t).inter
      (measurable_rwPos R x t (MeasurableSet.singleton ((toXr y).1 0))))]
  have hsum_eq : (∑ y : SM d 1 M, (R.ν (StayAll_rw1 R x M t ∩ {ξ | rwPos R x ξ t = (toXr y).1 0})).toReal) =
      ∑ y : SM d 1 M, Pkill d 1 M t xM y :=
    Finset.sum_congr rfl fun y _ => by rw [← hxM_eq]; exact rw1_stay_eq_Pkill R ht M xM y
  rw [hsum_eq]
  have hxM_bd : ∀ (u : Fin 1) (i : Fin d), ((xM.1 u).1 i).natAbs ≤ M₀ := fun u i => by
    rw [Subsingleton.elim u 0]; exact hM₀ i
  simpa using Pkill_exit_prob_le xM hxM_bd ht.le

/-- **Single-RW `(24a)` & `(24b)` heat-kernel bounds on `Ξ`**. -/
theorem rw_heat_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (R : RWData d) (x y : Lat d) {t : ℝ}, 0 < t →
        (R.ν {ξ | rwPos R x ξ t = y}).toReal ≤ C₁ * (1 + t) ^ (-((d : ℝ) / 2)) ∧
        (1 ≤ t → (R.ν {ξ | rwPos R x ξ t = y}).toReal ≤
          C₂ * t ^ (-((d : ℝ) / 2)) * Real.exp (-(linfDist x y : ℝ) / (2 * Real.sqrt t))) := by
  obtain ⟨C₁, hC₁, h24a⟩ := Pkill_on_diag_bound d 1 hd le_rfl
  obtain ⟨C₂, hC₂, h24b⟩ := Pkill_off_diag_bound d 1 hd le_rfl
  refine ⟨C₁, C₂, hC₁, hC₂, fun R x y {t} ht => ?_⟩
  let M₀ : ℕ := max (Finset.univ.sup fun i : Fin d => (x i).natAbs) (Finset.univ.sup fun i : Fin d => (y i).natAbs)
  have hxM₀ : ∀ i : Fin d, (x i).natAbs ≤ M₀ := fun i =>
    (Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)).trans (le_max_left _ _)
  have hyM₀ : ∀ i : Fin d, (y i).natAbs ≤ M₀ := fun i =>
    (Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ i)).trans (le_max_right _ _)
  let xXr : Xr d 1 := ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩
  let yXr : Xr d 1 := ⟨fun _ => y, fun a b _ => Subsingleton.elim a b⟩
  have hx_in : ∀ {M : ℕ}, M₀ ≤ M → inBox M xXr := fun hM _ => by
    rw [mem_boxLat_iff]; intro i; have := (hxM₀ i).trans hM; dsimp only [xXr]; omega
  have hy_in : ∀ {M : ℕ}, M₀ ≤ M → inBox M yXr := fun hM _ => by
    rw [mem_boxLat_iff]; intro i; have := (hyM₀ i).trans hM; dsimp only [yXr]; omega
  have hstep : ∀ (M : ℕ) (hM : M₀ ≤ M),
      (R.ν {ξ | rwPos R x ξ t = y}).toReal ≤
        Pkill d 1 M t (ofXr M xXr (hx_in hM)) (ofXr M yXr (hy_in hM)) +
        (4 * (d : ℝ) ^ 2 * t * Real.exp (2 * t) * Real.exp (M₀ : ℝ)) * Real.exp (-(M : ℝ)) := by
    intro M hM
    let xM : SM d 1 M := ofXr M xXr (hx_in hM)
    let yM : SM d 1 M := ofXr M yXr (hy_in hM)
    have h1 := (abs_measure_toReal_sub_inter_le {ξ | rwPos R x ξ t = y} (StayAll_rw1 R x M t)).trans
      (rw1_stay_compl_le R x ht hxM₀ hM)
    have h2 : (R.ν ({ξ | rwPos R x ξ t = y} ∩ StayAll_rw1 R x M t)).toReal = Pkill d 1 M t xM yM := by
      rw [Set.inter_comm]
      have hx' : (toXr xM).1 0 = x := by dsimp only [xM]; rw [toXr_ofXr]
      have hy' : (toXr yM).1 0 = y := by dsimp only [yM]; rw [toXr_ofXr]
      rw [← hx', ← hy']
      exact rw1_stay_eq_Pkill R ht M xM yM
    have hexp : Real.exp (-((M : ℝ) - (M₀ : ℝ))) = Real.exp (M₀ : ℝ) * Real.exp (-(M : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, hexp] at h1
    linarith [(abs_le.mp h1).2]
  constructor
  · refine le_of_le_add_exp_neg_eventually (Mmin := M₀)
      (C := 4 * (d : ℝ) ^ 2 * t * Real.exp (2 * t) * Real.exp (M₀ : ℝ)) fun M hM => ?_
    have hP : Pkill d 1 M t (ofXr M xXr (hx_in hM)) (ofXr M yXr (hy_in hM)) ≤ C₁ * (1 + t) ^ (-((d : ℝ) / 2)) := by
      simpa only [Nat.one_mul] using h24a M (ofXr M xXr (hx_in hM)) (ofXr M yXr (hy_in hM)) t ht.le
    exact (hstep M hM).trans (add_le_add hP le_rfl)
  · intro ht1
    refine le_of_le_add_exp_neg_eventually (Mmin := M₀)
      (C := 4 * (d : ℝ) ^ 2 * t * Real.exp (2 * t) * Real.exp (M₀ : ℝ)) fun M hM => ?_
    have hP := h24b M (ofXr M xXr (hx_in hM)) (ofXr M yXr (hy_in hM)) t ht1
    have hdist : linfDistXr (toXr (ofXr M xXr (hx_in hM))) (toXr (ofXr M yXr (hy_in hM))) = linfDist x y := by
      rw [toXr_ofXr, toXr_ofXr]; unfold linfDistXr
      have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
      rw [huniv1, Finset.sup_singleton]
    rw [hdist, Nat.one_mul] at hP
    rw [neg_div]
    exact (hstep M hM).trans (add_le_add hP le_rfl)

/-- **Single-RW long-return tail sum bound** (from `rw_heat_bound` + integral comparison):
for `d ≥ 3, β ≥ 1, l ≥ 1`,
`∑' n : ℕ, (R.ν {ξ | rwPos R x ξ ((((n + l : ℕ) : ℝ) + 1) * β) = x}).toReal ≤ C_tail * β^(-d/2) * l^(1 - d/2)`. -/
theorem rw_tail_sum_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (R : RWData d) (x : Lat d) {β : ℝ}, 1 ≤ β →
      ∀ l : ℕ, 1 ≤ l →
        Summable (fun n : ℕ => (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal) ∧
        (∑' n : ℕ, (R.ν {ξ | rwPos R x ξ ((((n + l : ℕ) : ℝ) + 1) * β) = x}).toReal) ≤
          C_tail * β ^ (-((d : ℝ) / 2)) * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2) := by
  obtain ⟨C₁, _, hC₁, _, hrw⟩ := rw_heat_bound d hd
  let p : ℝ := (d : ℝ) / 2
  have hp1 : 1 < p := by
    dsimp only [p]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let C_tail : ℝ := C₁ / (p - 1)
  have hCt_pos : 0 < C_tail := div_pos hC₁ (by linarith)
  refine ⟨C_tail, hCt_pos, fun R x {β} hβ l hl => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hterm : ∀ k : ℕ, (R.ν {ξ | rwPos R x ξ (((k : ℝ) + 1) * β) = x}).toReal ≤
      C₁ * β ^ (-p) * ((k : ℝ) + 1) ^ (-p) := fun k => by
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) * β := by positivity
    have h1 := (hrw R x x hk_pos).1
    have h2 : (1 + ((k : ℝ) + 1) * β) ^ (-p) ≤ (((k : ℝ) + 1) * β) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by linarith)
    have h3 : (((k : ℝ) + 1) * β) ^ (-p) = β ^ (-p) * ((k : ℝ) + 1) ^ (-p) := by
      rw [Real.mul_rpow (by positivity) hβ0.le, mul_comm]
    calc _ ≤ C₁ * (1 + ((k : ℝ) + 1) * β) ^ (-p) := h1
      _ ≤ C₁ * (β ^ (-p) * ((k : ℝ) + 1) ^ (-p)) := mul_le_mul_of_nonneg_left (h2.trans_eq h3) hC₁.le
      _ = C₁ * β ^ (-p) * ((k : ℝ) + 1) ^ (-p) := by ring
  -- Summability via `Real.summable_nat_rpow_inv`!
  have hsum_pow : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p)) := by
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp1
    have h2 := (summable_nat_add_iff 1).mpr h1
    refine h2.congr fun k => ?_
    push_cast; rw [Real.rpow_neg (by positivity)]
  have hsum_all : Summable (fun n : ℕ => (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal) :=
    (hsum_pow.mul_left (C₁ * β ^ (-p))).of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hterm
  refine ⟨hsum_all, ?_⟩
  -- Telescoping bound `((n + l) + 1)^(-p) ≤ (1 / (p - 1)) * ((n + l)^(1 - p) - (n + l + 1)^(1 - p))`!
  have htele : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) + 1) ^ (-p) ≤ ((m : ℝ) ^ (1 - p) - ((m : ℝ) + 1) ^ (1 - p)) / (p - 1) := fun m hm => by
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let g : ℝ → ℝ := fun u => u ^ (1 - p)
    have hgd : ∀ u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), HasDerivAt g ((1 - p) * u ^ (-p)) u := fun u hu => by
      have hu0 : 0 < u := lt_of_lt_of_le hm0 hu.1
      have h1 := Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hu0.ne')
      have heq : 1 - p - 1 = -p := by ring
      rwa [heq] at h1
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (fun u => (1 - p) * u ^ (-p)) (by linarith : (m : ℝ) < (m : ℝ) + 1)
      (fun u hu => (hgd u hu).continuousAt.continuousWithinAt)
      (fun u hu => hgd u ⟨hu.1.le, hu.2.le⟩)
    have hdiff : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
    rw [hdiff, div_one] at hmv
    have hc_pos : 0 < c := lt_trans hm0 hc.1
    have hpow_le : ((m : ℝ) + 1) ^ (-p) ≤ c ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have h1 : (p - 1) * ((m : ℝ) + 1) ^ (-p) ≤ (m : ℝ) ^ (1 - p) - ((m : ℝ) + 1) ^ (1 - p) := by
      have h2 : (p - 1) * c ^ (-p) = (m : ℝ) ^ (1 - p) - ((m : ℝ) + 1) ^ (1 - p) := by
        dsimp only [g] at hmv; linarith
      nlinarith
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hsum_shift : Summable (fun n : ℕ => (R.ν {ξ | rwPos R x ξ ((((n + l : ℕ) : ℝ) + 1) * β) = x}).toReal) :=
    (summable_nat_add_iff l).mpr hsum_all
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, (R.ν {ξ | rwPos R x ξ ((((n + l : ℕ) : ℝ) + 1) * β) = x}).toReal ≤
      C_tail * β ^ (-p) * (l : ℝ) ^ (1 - p) := fun N => by
    have hsum_t : ∑ n ∈ Finset.range N, (((n + l : ℕ) : ℝ) + 1) ^ (-p) ≤ (l : ℝ) ^ (1 - p) / (p - 1) := by
      calc ∑ n ∈ Finset.range N, (((n + l : ℕ) : ℝ) + 1) ^ (-p)
          ≤ ∑ n ∈ Finset.range N, ((((n + l : ℕ) : ℝ) ^ (1 - p) - (((n + l : ℕ) : ℝ) + 1) ^ (1 - p)) / (p - 1)) :=
            Finset.sum_le_sum fun n _ => htele (n + l) (by omega)
        _ = (∑ n ∈ Finset.range N, (((n + l : ℕ) : ℝ) ^ (1 - p) - (((n + 1 + l : ℕ) : ℝ) ^ (1 - p)))) / (p - 1) := by
            rw [← Finset.sum_div]; congr 1
            refine Finset.sum_congr rfl fun n _ => by push_cast; ring_nf
        _ = ((l : ℝ) ^ (1 - p) - ((N + l : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
            congr 1
            have htel := Finset.sum_range_sub' (fun n : ℕ => ((n + l : ℕ) : ℝ) ^ (1 - p)) N
            simpa using htel
        _ ≤ (l : ℝ) ^ (1 - p) / (p - 1) :=
            div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (N + l)) (1 - p)]) (by linarith)
    calc ∑ n ∈ Finset.range N, (R.ν {ξ | rwPos R x ξ ((((n + l : ℕ) : ℝ) + 1) * β) = x}).toReal
        ≤ ∑ n ∈ Finset.range N, (C₁ * β ^ (-p) * (((n + l : ℕ) : ℝ) + 1) ^ (-p)) :=
          Finset.sum_le_sum fun n _ => hterm (n + l)
      _ = C₁ * β ^ (-p) * ∑ n ∈ Finset.range N, (((n + l : ℕ) : ℝ) + 1) ^ (-p) := (Finset.mul_sum _ _ _).symm
      _ ≤ C₁ * β ^ (-p) * ((l : ℝ) ^ (1 - p) / (p - 1)) :=
          mul_le_mul_of_nonneg_left hsum_t (by positivity)
      _ = C_tail * β ^ (-p) * (l : ℝ) ^ (1 - p) := by dsimp only [C_tail]; ring
  exact hsum_shift.tsum_le_of_sum_range_le hpartial

/-! ## Section 2: `r`-particle RW grid coupling & collision bound -/

theorem rw_stay_eq_prod_Pkill {d r : ℕ} (R : RWData d) {β : ℝ} (hβ : 0 < β) (M : ℕ)
    (x y : SM d r M) :
    ((Measure.pi (fun _ : Fin r => R.ν)) (StayAll_rw R β (toXr x).1 M ∩ End_rw R β (toXr x).1 (toXr y).1)).toReal =
      ∏ u : Fin r, Pkill d 1 M β (toProd x u) (toProd y u) := by
  have hpi : StayAll_rw R β (toXr x).1 M ∩ End_rw R β (toXr x).1 (toXr y).1 =
      Set.univ.pi (fun u : Fin r => StayAll_rw1 R ((toXr x).1 u) M β ∩ {ξ | rwPos R ((toXr x).1 u) ξ β = (toXr y).1 u}) := by
    ext ξ; simp only [StayAll_rw, StayAll_rw1, End_rw, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨fun q hq0 hq1 => h1 q hq0 hq1 i, h2 i⟩
    · intro h; exact ⟨fun q hq0 hq1 u => (h u).1 q hq0 hq1, fun u => (h u).2⟩
  rw [hpi, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  have hx : (toXr (toProd x u)).1 0 = (toXr x).1 u := rfl
  have hy : (toXr (toProd y u)).1 0 = (toXr y).1 u := rfl
  rw [← hx, ← hy]
  exact rw1_stay_eq_Pkill R hβ M (toProd x u) (toProd y u)

theorem rw_stay_compl_le {d r : ℕ} (R : RWData d) {β : ℝ} (hβ : 0 < β) (x : Fin r → Lat d)
    {M M₀ : ℕ} (hM₀ : maxCoord x ≤ M₀) (hM : M₀ ≤ M) :
    ((Measure.pi (fun _ : Fin r => R.ν)) (StayAll_rw R β x M)ᶜ).toReal ≤
      (r : ℝ) * (4 * (d : ℝ) ^ 2 * β * Real.exp (2 * β) * Real.exp (-((M : ℝ) - (M₀ : ℝ)))) := by
  let νr := Measure.pi (fun _ : Fin r => R.ν)
  have hsub : (StayAll_rw R β x M)ᶜ ⊆ ⋃ u : Fin r, (fun ξ : Fin r → R.Ξ => ξ u) ⁻¹' (StayAll_rw1 R (x u) M β)ᶜ := by
    intro ξ hξ
    simp only [StayAll_rw, Set.mem_compl_iff, Set.mem_ofPred_eq] at hξ
    push Not at hξ
    obtain ⟨q, hq0, hq1, u, hu⟩ := hξ
    exact Set.mem_iUnion.mpr ⟨u, fun h => hu (h q hq0 hq1)⟩
  have hle1 : (νr (StayAll_rw R β x M)ᶜ).toReal ≤
      ∑ u : Fin r, (νr ((fun ξ : Fin r → R.Ξ => ξ u) ⁻¹' (StayAll_rw1 R (x u) M β)ᶜ)).toReal := by
    have h1 := (measure_mono hsub).trans (measure_iUnion_fintype_le νr _)
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun u _ => measure_ne_top νr _) h1
    rwa [ENNReal.toReal_sum (fun u _ => measure_ne_top νr _)] at h2
  have hmarg : ∀ u : Fin r, (νr ((fun ξ : Fin r → R.Ξ => ξ u) ⁻¹' (StayAll_rw1 R (x u) M β)ᶜ)).toReal =
      (R.ν (StayAll_rw1 R (x u) M β)ᶜ).toReal := fun u => by
    have hrect : ((fun ξ : Fin r → R.Ξ => ξ u) ⁻¹' (StayAll_rw1 R (x u) M β)ᶜ) =
        Set.univ.pi (fun v : Fin r => if v = u then (StayAll_rw1 R (x u) M β)ᶜ else Set.univ) := by
      ext ξ; simp [Set.mem_pi]
    rw [hrect, Measure.pi_pi, ENNReal.toReal_prod]
    rw [Finset.prod_eq_single u
      (fun v _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ u) h)]
    simp
  refine hle1.trans ?_
  simp_rw [hmarg]
  calc ∑ u : Fin r, (R.ν (StayAll_rw1 R (x u) M β)ᶜ).toReal
      ≤ ∑ _u : Fin r, (4 * (d : ℝ) ^ 2 * β * Real.exp (2 * β) * Real.exp (-((M : ℝ) - (M₀ : ℝ)))) :=
        Finset.sum_le_sum fun u _ => rw1_stay_compl_le R (x u) hβ (fun i =>
          ((Finset.le_sup (f := fun j : Fin d => (x u j).natAbs) (Finset.mem_univ i)).trans
            (Finset.le_sup (f := fun v : Fin r => Finset.univ.sup fun j : Fin d => (x v j).natAbs) (Finset.mem_univ u))).trans hM₀) hM
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### `r`-particle RW separated step matrix & `rw_good_stay_cyl_eq_Psep` -/

abbrev OptDirR (d r : ℕ) := Option (Fin r × (Fin d × Bool))

def stepProbRWR (d r : ℕ) (h : ℝ) (o : OptDirR d r) : ℝ :=
  match o with
  | none => Real.exp (-(((2 * r * d : ℕ) : ℝ) * h))
  | some _ => Real.exp (-(((2 * r * d : ℕ) : ℝ) * h)) * h

def stepSsepRW {d r M : ℕ} (o : OptDirR d r) (x : Ssep d r M) : Option (Ssep d r M) :=
  match o with
  | none => some x
  | some (u, dir) =>
    let x' : Xr d r := swapXr (edgeOfDir ((toXrSep x).1 u) dir) (toXrSep x)
    if h : isSepBox M x' then some (ofXrSep M x' h) else none

lemma QsepRW_eq_sum (d r M : ℕ) (h : ℝ) (x y : Ssep d r M) :
    QsepRW d r M h x y = ∑ o : OptDirR d r, if stepSsepRW o x = some y then stepProbRWR d r h o else 0 := by
  rw [Fintype.sum_option]
  have hnone : (if stepSsepRW (none : OptDirR d r) x = some y then stepProbRWR d r h none else 0) =
      Real.exp (-(((2 * r * d : ℕ) : ℝ) * h)) * (if x = y then 1 else 0) := by
    unfold stepSsepRW stepProbRWR; simp only [Option.some.injEq]; split_ifs <;> ring
  have hsome : (∑ p : Fin r × (Fin d × Bool),
        if stepSsepRW (some p) x = some y then stepProbRWR d r h (some p) else 0) =
      Real.exp (-(((2 * r * d : ℕ) : ℝ) * h)) * h * (((2 * r * d : ℕ) : ℝ) * (if x = y then 1 else 0) + Lsep d r M x y) := by
    rw [Lsep_eq_rw_sum, ← Fintype.sum_prod_type']
    have hcard : ((Finset.univ : Finset (Fin r × (Fin d × Bool))).card : ℝ) = ((2 * r * d : ℕ) : ℝ) := by
      simp [Fintype.card_prod]; ring
    have hsplit : ((2 * r * d : ℕ) : ℝ) * (if x = y then (1 : ℝ) else 0) +
        ∑ p : Fin r × (Fin d × Bool), edgeMatSep d r M (edgeOfDir ((toXrSep x).1 p.1) p.2) x y =
        ∑ p : Fin r × (Fin d × Bool), ((if x = y then (1 : ℝ) else 0) +
          edgeMatSep d r M (edgeOfDir ((toXrSep x).1 p.1) p.2) x y) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨u, dir⟩
    unfold stepSsepRW stepProbRWR edgeMatSep
    by_cases his : isSepBox M (swapXr (edgeOfDir ((toXrSep x).1 u) dir) (toXrSep x))
    · simp only [his, ↓reduceDIte, Option.some.injEq]
      split_ifs <;> ring
    · simp only [his, ↓reduceDIte, reduceCtorEq, ↓reduceIte]; ring
  rw [hnone, hsome]
  unfold QsepRW; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]; ring

def SeqEventRW {d r : ℕ} (R : RWData d) (β : ℝ) (K : ℕ) (σ : Fin K → OptDirR d r) : Set (Fin r → R.Ξ) :=
  Set.univ.pi fun u : Fin r =>
    {ξ_u | ∀ (k : Fin K) (dir : Fin d × Bool),
      R.N dir ((((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β) ξ_u - R.N dir (((k.1 : ℝ) / (K : ℝ)) * β) ξ_u =
        if σ k = some (u, dir) then 1 else 0}

def GoodGridRW {d r : ℕ} (R : RWData d) (β : ℝ) (K : ℕ) : Set (Fin r → R.Ξ) :=
  ⋃ σ : Fin K → OptDirR d r, SeqEventRW R β K σ

lemma measurableSet_SeqEventRW {d r : ℕ} (R : RWData d) (β : ℝ) (K : ℕ) (σ : Fin K → OptDirR d r) :
    MeasurableSet (SeqEventRW R β K σ) := by
  refine MeasurableSet.univ_pi fun u => ?_
  have heq : {ξ_u : R.Ξ | ∀ (k : Fin K) (dir : Fin d × Bool),
      R.N dir ((((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β) ξ_u - R.N dir (((k.1 : ℝ) / (K : ℝ)) * β) ξ_u =
        if σ k = some (u, dir) then 1 else 0} =
      ⋂ k : Fin K, ⋂ dir : Fin d × Bool,
        (fun ξ_u => R.N dir ((((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β) ξ_u - R.N dir (((k.1 : ℝ) / (K : ℝ)) * β) ξ_u) ⁻¹'
          {if σ k = some (u, dir) then 1 else 0} := by ext ξ_u; simp
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun dir =>
    ((R.hN_meas dir _).sub (R.hN_meas dir _)) MeasurableSet.of_discrete

lemma pairwiseDisjoint_SeqEventRW {d r : ℕ} (R : RWData d) (β : ℝ) (K : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin K → OptDirR d r)) (SeqEventRW R β K) := by
  intro σ1 _ σ2 _ hne
  have hex : ∃ k : Fin K, σ1 k ≠ σ2 k := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hk⟩ := hex
  rw [Function.onFun, Set.disjoint_left]
  intro ξ h1 h2
  cases hσ1 : σ1 k with
  | none =>
    cases hσ2 : σ2 k with
    | none => exact hk (hσ1.trans hσ2.symm)
    | some p =>
      have a1 := h1 p.1 (Set.mem_univ _) k p.2
      have a2 := h2 p.1 (Set.mem_univ _) k p.2
      simp [hσ1, hσ2] at a1 a2; omega
  | some p =>
    have a1 := h1 p.1 (Set.mem_univ _) k p.2
    have a2 := h2 p.1 (Set.mem_univ _) k p.2
    have hne' : σ2 k ≠ some p := fun h => hk (hσ1.trans h.symm)
    simp [hσ1, hne'] at a1 a2; omega

lemma measure_SeqEventRW {d r : ℕ} (R : RWData d) {β : ℝ} (hβ : 0 < β) {K : ℕ} (hK : 0 < K)
    (σ : Fin K → OptDirR d r) :
    ((Measure.pi (fun _ : Fin r => R.ν)) (SeqEventRW R β K σ)).toReal =
      ∏ k : Fin K, stepProbRWR d r (β / (K : ℝ)) (σ k) := by
  unfold SeqEventRW
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  let σ_u : Fin r → Fin K → OptDir1 d := fun u k =>
    match σ k with
    | none => none
    | some (v, dir) => if v = u then some dir else none
  have hcoord : ∀ u : Fin r,
      {ξ_u : R.Ξ | ∀ (k : Fin K) (dir : Fin d × Bool),
        R.N dir ((((k.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β) ξ_u - R.N dir (((k.1 : ℝ) / (K : ℝ)) * β) ξ_u =
          if σ k = some (u, dir) then 1 else 0} =
      SeqEventRW1 R β K (σ_u u) := fun u => by
    ext ξ_u; unfold SeqEventRW1; constructor <;> intro h k dir <;> have hk := h k dir
    · convert hk using 2; dsimp only [σ_u]
      cases hσ : σ k with
      | none => simp
      | some p => rcases p with ⟨v, d'⟩; by_cases hv : v = u <;> simp [hv, Prod.ext_iff]
    · convert hk using 2; dsimp only [σ_u]
      cases hσ : σ k with
      | none => simp
      | some p => rcases p with ⟨v, d'⟩; by_cases hv : v = u <;> simp [hv, Prod.ext_iff]
  simp_rw [hcoord, measure_SeqEventRW1 R hβ hK]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases hσ : σ k with
  | none =>
    have h1 : ∀ u : Fin r, stepProbRW1 d (β / (K : ℝ)) (σ_u u k) = Real.exp (-(((2 * d : ℕ) : ℝ) * (β / (K : ℝ)))) :=
      fun u => by simp [σ_u, hσ, stepProbRW1]
    rw [Finset.prod_congr rfl (fun u _ => h1 u), Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    unfold stepProbRWR; congr 1; push_cast; ring
  | some p =>
    rcases p with ⟨u₀, dir₀⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
    have h0 : stepProbRW1 d (β / (K : ℝ)) (σ_u u₀ k) =
        Real.exp (-(((2 * d : ℕ) : ℝ) * (β / (K : ℝ)))) * (β / (K : ℝ)) := by simp [σ_u, hσ, stepProbRW1]
    have hrest : ∀ u ∈ Finset.univ.erase u₀, stepProbRW1 d (β / (K : ℝ)) (σ_u u k) =
        Real.exp (-(((2 * d : ℕ) : ℝ) * (β / (K : ℝ)))) := fun u hu => by
      have hne : u₀ ≠ u := Ne.symm (Finset.mem_erase.mp hu).1
      simp [σ_u, hσ, hne, stepProbRW1]
    rw [h0, Finset.prod_congr rfl hrest, mul_comm (Real.exp _) (β / (K : ℝ)), mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun _ : Fin r => Real.exp (-(((2 * d : ℕ) : ℝ) * (β / (K : ℝ))))) (Finset.mem_univ u₀),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, mul_comm]
    unfold stepProbRWR; congr 2; push_cast; ring

lemma measure_GoodGridRW_compl_le {d r : ℕ} (R : RWData d) {β : ℝ} (hβ : 0 < β) {K : ℕ} (hK : 0 < K) :
    ((Measure.pi (fun _ : Fin r => R.ν)) (GoodGridRW R β K)ᶜ).toReal ≤
      ((2 * r * d : ℕ) : ℝ) ^ 2 * β ^ 2 / (K : ℝ) := by
  let νr := Measure.pi (fun _ : Fin r => R.ν)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmeas : MeasurableSet (GoodGridRW (r := r) R β K) :=
    MeasurableSet.iUnion fun σ => measurableSet_SeqEventRW (r := r) R β K σ
  have hprob : (νr (GoodGridRW (r := r) R β K)).toReal =
      (Real.exp (-(((2 * r * d : ℕ) : ℝ) * (β / (K : ℝ)))) * (1 + ((2 * r * d : ℕ) : ℝ) * (β / (K : ℝ)))) ^ K := by
    have hEq : GoodGridRW (r := r) R β K = ⋃ σ ∈ (Finset.univ : Finset (Fin K → OptDirR d r)), SeqEventRW R β K σ := by
      ext ξ; simp [GoodGridRW]
    rw [hEq, measure_toReal_biUnion_finset
      (fun a _ b _ h => pairwiseDisjoint_SeqEventRW R β K (Set.mem_univ _) (Set.mem_univ _) h)
      (fun σ _ => measurableSet_SeqEventRW R β K σ)]
    rw [Finset.sum_congr rfl fun σ _ => measure_SeqEventRW R hβ hK σ]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (o : OptDirR d r) => stepProbRWR d r (β / (K : ℝ)) o),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Fintype.sum_option]; unfold stepProbRWR
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring
  rw [measure_toReal_compl hmeas, hprob]
  let N : ℝ := ((2 * r * d : ℕ) : ℝ)
  let Δ : ℝ := β / (K : ℝ)
  let p : ℝ := Real.exp (-(N * Δ)) * (1 + N * Δ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    calc p ≤ Real.exp (-(N * Δ)) * Real.exp (N * Δ) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (N * Δ)]) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1mp : 1 - p ≤ (N * Δ) ^ 2 := by
    have h := exp_sub_one_sub_le (show 0 ≤ N * Δ by positivity)
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-(N * Δ)))
    have hexp : Real.exp (-(N * Δ)) * Real.exp (N * Δ) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hL : Real.exp (-(N * Δ)) * (Real.exp (N * Δ) - 1 - N * Δ) = 1 - p := by
      dsimp only [p]; linarith [show Real.exp (-(N * Δ)) * (Real.exp (N * Δ) - 1 - N * Δ) =
        Real.exp (-(N * Δ)) * Real.exp (N * Δ) - Real.exp (-(N * Δ)) * (1 + N * Δ) by ring]
    have hR : Real.exp (-(N * Δ)) * ((N * Δ) ^ 2 * Real.exp (N * Δ)) = (N * Δ) ^ 2 := by
      rw [mul_left_comm, hexp, mul_one]
    linarith
  have hpow : 1 - p ^ K ≤ (K : ℝ) * (1 - p) := by
    have hind : ∀ n : ℕ, 1 - p ^ n ≤ (n : ℝ) * (1 - p) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        have : 1 - p ^ (n + 1) = (1 - p ^ n) + p ^ n * (1 - p) := by ring
        nlinarith [pow_le_one₀ (n := n) hp0 hp1, sub_nonneg.mpr hp1]
    exact hind K
  calc 1 - p ^ K ≤ (K : ℝ) * (1 - p) := hpow
    _ ≤ (K : ℝ) * (N * Δ) ^ 2 := mul_le_mul_of_nonneg_left h1mp hKpos.le
    _ = N ^ 2 * β ^ 2 / (K : ℝ) := by dsimp only [Δ]; field_simp [hKpos.ne']

/-- **Exact rational-grid cylinder probability on `Good_rw ∩ StayAll_rw`** — identical to `interchange_good_stay_cyl_eq_Psep`! -/
theorem rw_good_stay_cyl_eq_Psep {d r : ℕ} (R : RWData d) {β : ℝ} (hβ : 0 < β) (M : ℕ)
    {m D₀ : ℕ} (hD₀ : 0 < D₀) (a : Fin (m + 1) → ℕ)
    (hmono : Monotone a) (ha0 : a 0 = 0) (halast : a (Fin.last m) = D₀)
    (w : Fin (m + 1) → Ssep d r M) :
    ((Measure.pi (fun _ : Fin r => R.ν))
      (Good_rw R β (toXrSep (w 0)).1 ∩ StayAll_rw R β (toXrSep (w 0)).1 M ∩
        {ξ | ∀ j : Fin (m + 1), ∀ u : Fin r,
          rwPos R ((toXrSep (w 0)).1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) = (toXrSep (w j)).1 u})).toReal =
    ∏ j : Fin m, Psep d r M ((((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β) (w j.castSucc) (w j.succ) := by
  let νr := Measure.pi (fun _ : Fin r => R.ν)
  let A : Set (Fin r → R.Ξ) := Good_rw R β (toXrSep (w 0)).1 ∩ StayAll_rw R β (toXrSep (w 0)).1 M ∩
    {ξ | ∀ j : Fin (m + 1), ∀ u : Fin r,
      rwPos R ((toXrSep (w 0)).1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) = (toXrSep (w j)).1 u}
  let P_rhs : ℝ := ∏ j : Fin m, Psep d r M ((((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β) (w j.castSucc) (w j.succ)
  let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
  obtain ⟨hQ_nn, hQ_norm, hQ_err⟩ := discrete_step_pow_error (L := Lsep d r M)
    (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) (N := N_rw)
    (Nat.cast_nonneg _) (Lsep_diag_ge_rw d r M)
  let C_err : ℝ := N_rw ^ 2 * ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ)‖ + N_rw * ‖Lsep d r M‖ +
    ‖Lsep d r M‖ ^ 2 * Real.exp ‖Lsep d r M‖
  have hD₀_rpos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
  -- Deterministic equivalence on `SeqEventRW R β K σ`:
  have hiff_rw : ∀ {K : ℕ} (hK : 0 < K) (idx : Fin (m + 1) → ℕ) (him : Monotone idx) (hi0 : idx 0 = 0)
      (hilast : idx (Fin.last m) = K) {σ : Fin K → OptDirR d r} {ξ : Fin r → R.Ξ},
      ξ ∈ SeqEventRW R β K σ →
      ((ξ ∈ Good_rw R β (toXrSep (w 0)).1 ∧ ξ ∈ StayAll_rw R β (toXrSep (w 0)).1 M ∧
        ∀ j : Fin (m + 1), ∀ u : Fin r,
          rwPos R ((toXrSep (w 0)).1 u) (ξ u) (((idx j : ℚ) / (K : ℚ) : ℝ) * β) = (toXrSep (w j)).1 u) ↔
        ∀ j : Fin (m + 1), runPrefix stepSsepRW σ (idx j) ((him (Fin.le_last j)).trans_eq hilast) (w 0) = some (w j)) := by
    intro K hK idx him hi0 hilast σ ξ hσ
    let x := w 0
    have hpre : ∀ (k : ℕ) (hk : k ≤ K) (z : Ssep d r M),
        ((∀ q : ℚ, 0 ≤ q → q ≤ (k : ℚ) / (K : ℚ) → ∀ u : Fin r, rwPos R ((toXrSep x).1 u) (ξ u) ((q : ℝ) * β) ∈ boxLat d M) ∧
          (∀ q : ℚ, 0 ≤ q → q ≤ (k : ℚ) / (K : ℚ) → ∀ u v : Fin r, u ≠ v →
            2 ≤ l1Dist (rwPos R ((toXrSep x).1 u) (ξ u) ((q : ℝ) * β)) (rwPos R ((toXrSep x).1 v) (ξ v) ((q : ℝ) * β))) ∧
          (∀ u : Fin r, rwPos R ((toXrSep x).1 u) (ξ u) (((k : ℚ) / (K : ℚ) : ℝ) * β) = (toXrSep z).1 u)) ↔
        runPrefix stepSsepRW σ k hk x = some z := by
      intro k
      induction k with
      | zero =>
        intro hk z; unfold runPrefix runSeq; constructor
        · rintro ⟨_, _, hend⟩
          congr 1; apply toXrSep_injective; ext u i
          have h0' := hend u; simp [rwPos_zero] at h0'; exact congrFun h0' i
        · intro h; have hxz : x = z := Option.some.inj h; subst hxz
          refine ⟨fun q hq0 hq_le u => ?_, fun q hq0 hq_le u v huv => ?_, fun u => by simp [rwPos_zero]⟩
          · have hq : q = 0 := le_antisymm (by simpa using hq_le) hq0
            subst hq; simp only [Rat.cast_zero, zero_mul, rwPos_zero]; exact inBox_toXr x.1 u
          · have hq : q = 0 := le_antisymm (by simpa using hq_le) hq0
            subst hq; simp only [Rat.cast_zero, zero_mul, rwPos_zero]; exact x.2 u v huv
      | succ k ih =>
        intro hk z
        have hk' : k ≤ K := Nat.le_of_succ_le hk
        let kf : Fin K := ⟨k, hk⟩
        let qs : ℚ := (k : ℚ) / (K : ℚ)
        let qt : ℚ := ((k + 1 : ℕ) : ℚ) / (K : ℚ)
        have hK_qpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK
        have hqs0 : 0 ≤ qs := div_nonneg (Nat.cast_nonneg k) hK_qpos.le
        have hlt : qs < qt := div_lt_div_of_pos_right (by push_cast; linarith) hK_qpos
        have hst : (qs : ℝ) * β ≤ (qt : ℝ) * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hβ.le
        have hqs_r : (qs : ℝ) * β = ((kf.1 : ℝ) / (K : ℝ)) * β := by dsimp only [qs, kf]; push_cast; rfl
        have hqt_r : (qt : ℝ) * β = (((kf.1 + 1 : ℕ) : ℝ) / (K : ℝ)) * β := by dsimp only [qt, kf]; push_cast; rfl
        have hrun_step : runPrefix stepSsepRW σ (k + 1) hk x = (runPrefix stepSsepRW σ k hk' x).bind (stepSsepRW (σ kf)) := rfl
        -- For each `u`, apply `rwPos_step_det`!
        have hdet_u : ∀ u : Fin r,
            rwPos R ((toXrSep x).1 u) (ξ u) ((qt : ℝ) * β) =
              (match σ kf with | some (v, dir) => if v = u then rwStep1 dir (rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β)) else rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β) | none => rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β)) ∧
            ∀ q : ℚ, qs ≤ q → q ≤ qt →
              rwPos R ((toXrSep x).1 u) (ξ u) ((q : ℝ) * β) = rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β) ∨
              rwPos R ((toXrSep x).1 u) (ξ u) ((q : ℝ) * β) =
                (match σ kf with | some (v, dir) => if v = u then rwStep1 dir (rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β)) else rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β) | none => rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β)) := by
          intro u
          let ou : OptDir1 d := match σ kf with | none => none | some (v, dir) => if v = u then some dir else none
          have hinc_u : ∀ dir : Fin d × Bool,
              R.N dir ((qt : ℝ) * β) (ξ u) - R.N dir ((qs : ℝ) * β) (ξ u) = if ou = some dir then 1 else 0 := fun dir => by
            rw [hqs_r, hqt_r]
            have h := hσ u (Set.mem_univ _) kf dir
            convert h using 2; dsimp only [ou]
            cases hσk : σ kf with
            | none => simp
            | some p => rcases p with ⟨v, d'⟩; by_cases hv : v = u <;> simp [hv, Prod.ext_iff]
          have hd := rwPos_step_det R ((toXrSep x).1 u) (ξ u) hst ou hinc_u
          have hmatch : ou.elim (rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β))
                (fun dir₀ => rwStep1 dir₀ (rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β))) =
              (match σ kf with | some (v, dir) => if v = u then rwStep1 dir (rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β)) else rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β) | none => rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β)) := by
            dsimp only [ou]; cases σ kf with
            | none => rfl
            | some p => rcases p with ⟨v, dir⟩; by_cases hv : v = u <;> simp [hv]
          rw [hmatch] at hd
          refine ⟨hd.1, fun q hlo hhi => hd.2 ((q : ℝ) * β)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hβ.le)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hβ.le)⟩
        have hqs_cast : (qs : ℝ) = ((k : ℚ) : ℝ) / ((K : ℚ) : ℝ) := Rat.cast_div _ _
        have hqt_cast : (qt : ℝ) = (((k + 1 : ℕ) : ℚ) : ℝ) / ((K : ℚ) : ℝ) := Rat.cast_div _ _
        constructor
        · rintro ⟨hstay, hsep, hend⟩
          have hv_sep : ∀ u1 u2 : Fin r, u1 ≠ u2 →
              2 ≤ l1Dist (rwPos R ((toXrSep x).1 u1) (ξ u1) ((qs : ℝ) * β)) (rwPos R ((toXrSep x).1 u2) (ξ u2) ((qs : ℝ) * β)) :=
            fun u1 u2 hne => hsep qs hqs0 hlt.le u1 u2 hne
          have hv_inj : Function.Injective (fun u : Fin r => rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β)) := fun u1 u2 heq => by
            dsimp only at heq; by_contra hne; have h2 := hv_sep u1 u2 hne; rw [heq, l1Dist_self] at h2; omega
          let vXr : Xr d r := ⟨fun u => rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β), hv_inj⟩
          have hv_is : isSepBox M vXr := ⟨fun u => hstay qs hqs0 hlt.le u, hv_sep⟩
          let v : Ssep d r M := ofXrSep M vXr hv_is
          have hv_eq : ∀ u : Fin r, rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β) = (toXrSep v).1 u := fun u => by
            dsimp only [v]; rw [toXrSep_ofXrSep]
          have hprev : runPrefix stepSsepRW σ k hk' x = some v :=
            (ih hk' v).mp ⟨fun q hq0 hq_le u => hstay q hq0 (hq_le.trans hlt.le) u,
              fun q hq0 hq_le u1 u2 hne => hsep q hq0 (hq_le.trans hlt.le) u1 u2 hne,
              fun u => by rw [← hqs_cast]; exact hv_eq u⟩
          rw [hrun_step, hprev, Option.bind_some]
          cases hσk : σ kf with
          | none =>
            have hvz : v = z := toXrSep_injective (by
              ext u i; have h1 := (hdet_u u).1; rw [hσk, hv_eq u] at h1; dsimp only at h1; rw [← h1, hqt_cast, hend u])
            simp [stepSsepRW, hvz]
          | some p =>
            rcases p with ⟨u₀, dir₀⟩
            have hsw : swapXr (edgeOfDir ((toXrSep v).1 u₀) dir₀) (toXrSep v) = toXrSep z := by
              ext u i
              have h1 := (hdet_u u).1; rw [hσk, hv_eq u] at h1
              have hsw_rw := congrFun (congrFun (swapXr_edgeOfDir_eq_rwStep v u₀ dir₀) u) i
              rw [hsw_rw]
              by_cases hu : u = u₀
              · subst hu; simp only [rwStep, Function.update_self]; simp only [↓reduceIte] at h1
                change rwStep1 dir₀ ((toXrSep v).1 u) i = (toXrSep z).1 u i; rw [← h1, hqt_cast, hend u]
              · have hne : u₀ ≠ u := Ne.symm hu
                simp only [rwStep, Function.update_of_ne hu]; simp only [hne, ↓reduceIte] at h1
                rw [← h1, hqt_cast, hend u]
            unfold stepSsepRW
            have his : isSepBox M (swapXr (edgeOfDir ((toXrSep v).1 u₀) dir₀) (toXrSep v)) := hsw.symm ▸ isSepBox_toXrSep z
            simp only [his, ↓reduceDIte, Option.some.injEq]
            exact toXrSep_injective (by rw [toXrSep_ofXrSep, hsw])
        · intro hrun
          rw [hrun_step] at hrun
          cases hprev : runPrefix stepSsepRW σ k hk' x with
          | none => rw [hprev] at hrun; simp at hrun
          | some v =>
            rw [hprev, Option.bind_some] at hrun
            obtain ⟨hstay_prev, hsep_prev, hv_eq'⟩ := (ih hk' v).mpr hprev
            have hv_eq : ∀ u : Fin r, rwPos R ((toXrSep x).1 u) (ξ u) ((qs : ℝ) * β) = (toXrSep v).1 u :=
              fun u => by rw [hqs_cast]; exact hv_eq' u
            cases hσk : σ kf with
            | none =>
              rw [hσk] at hrun
              have hvz : v = z := Option.some.inj hrun; subst hvz
              have hconst : ∀ q : ℚ, qs ≤ q → q ≤ qt → ∀ u : Fin r, rwPos R ((toXrSep x).1 u) (ξ u) ((q : ℝ) * β) = (toXrSep v).1 u :=
                fun q hlo hhi u => by
                  have h := (hdet_u u).2 q hlo hhi; rw [hσk, hv_eq u] at h
                  rcases h with h1 | h2 <;> assumption
              refine ⟨fun q hq0 hq_le u => ?_, fun q hq0 hq_le u1 u2 hne => ?_, fun u => by rw [← hqt_cast]; exact hconst qt hlt.le le_rfl u⟩
              · by_cases hqs : q ≤ qs
                · exact hstay_prev q hq0 hqs u
                · rw [hconst q (le_of_not_ge hqs) hq_le u]; exact inBox_toXr v.1 u
              · by_cases hqs : q ≤ qs
                · exact hsep_prev q hq0 hqs u1 u2 hne
                · rw [hconst q (le_of_not_ge hqs) hq_le u1, hconst q (le_of_not_ge hqs) hq_le u2]; exact v.2 u1 u2 hne
            | some p =>
              rcases p with ⟨u₀, dir₀⟩
              rw [hσk] at hrun; unfold stepSsepRW at hrun
              by_cases his : isSepBox M (swapXr (edgeOfDir ((toXrSep v).1 u₀) dir₀) (toXrSep v))
              · simp only [his, ↓reduceDIte, Option.some.injEq] at hrun
                have hsw : swapXr (edgeOfDir ((toXrSep v).1 u₀) dir₀) (toXrSep v) = toXrSep z := by rw [← hrun, toXrSep_ofXrSep]
                have hother : ∀ u : Fin r, u ≠ u₀ → (toXrSep z).1 u = (toXrSep v).1 u := fun u hu => by
                  have := congrFun (swapXr_edgeOfDir_eq_rwStep v u₀ dir₀) u
                  rw [hsw] at this; simpa [rwStep, hu] using this
                have hu₀_z : rwStep1 dir₀ ((toXrSep v).1 u₀) = (toXrSep z).1 u₀ := by
                  funext j
                  have := congrFun (congrFun (swapXr_edgeOfDir_eq_rwStep v u₀ dir₀) u₀) j
                  rw [hsw] at this; simpa [rwStep, rwStep1] using this.symm
                -- At every `q ∈ [qs, qt]`, all `u ≠ u₀` equal `v u = z u`, and `u₀` equals either `v u₀` or `z u₀`!
                have hall_q : ∀ q : ℚ, qs ≤ q → q ≤ qt →
                    (∀ u : Fin r, rwPos R ((toXrSep x).1 u) (ξ u) ((q : ℝ) * β) = (toXrSep v).1 u) ∨
                    (∀ u : Fin r, rwPos R ((toXrSep x).1 u) (ξ u) ((q : ℝ) * β) = (toXrSep z).1 u) := fun q hlo hhi => by
                  have hfix : ∀ u : Fin r, u ≠ u₀ → rwPos R ((toXrSep x).1 u) (ξ u) ((q : ℝ) * β) = (toXrSep v).1 u := fun u hu => by
                    have h := (hdet_u u).2 q hlo hhi
                    rw [hσk, hv_eq u] at h; simp only [Ne.symm hu, ↓reduceIte] at h
                    rcases h with h1 | h2 <;> assumption
                  have hu0 := (hdet_u u₀).2 q hlo hhi
                  rw [hσk, hv_eq u₀] at hu0; simp only [↓reduceIte, hu₀_z] at hu0
                  rcases hu0 with h1 | h2
                  · left; intro u; by_cases hu : u = u₀
                    · subst hu; exact h1
                    · exact hfix u hu
                  · right; intro u; by_cases hu : u = u₀
                    · subst hu; exact h2
                    · rw [hfix u hu, hother u hu]
                have hend_z : ∀ u : Fin r, rwPos R ((toXrSep x).1 u) (ξ u) ((((k + 1 : ℕ) : ℚ) / (K : ℚ) : ℝ) * β) = (toXrSep z).1 u := fun u => by
                  rw [← hqt_cast]
                  have h := (hdet_u u).1; rw [hσk, hv_eq u] at h
                  by_cases hu : u = u₀
                  · subst hu; simpa [hu₀_z] using h
                  · simp only [Ne.symm hu, ↓reduceIte] at h; rw [h, hother u hu]
                refine ⟨fun q hq0 hq_le u => ?_, fun q hq0 hq_le u1 u2 hne => ?_, hend_z⟩
                · by_cases hqs : q ≤ qs
                  · exact hstay_prev q hq0 hqs u
                  · rcases hall_q q (le_of_not_ge hqs) hq_le with h1' | h2'
                    · rw [h1' u]; exact inBox_toXr v.1 u
                    · rw [h2' u]; exact inBox_toXr z.1 u
                · by_cases hqs : q ≤ qs
                  · exact hsep_prev q hq0 hqs u1 u2 hne
                  · rcases hall_q q (le_of_not_ge hqs) hq_le with h1' | h2'
                    · rw [h1' u1, h1' u2]; exact v.2 u1 u2 hne
                    · rw [h2' u1, h2' u2]; exact z.2 u1 u2 hne
              · simp only [his, ↓reduceDIte] at hrun; simp at hrun
    have hdiv : ((K : ℚ) / (K : ℚ)) = 1 := div_self (Nat.cast_ne_zero.mpr hK.ne')
    constructor
    · rintro ⟨hgood, hstay, hcyl⟩ j
      have hle : idx j ≤ K := (him (Fin.le_last j)).trans_eq hilast
      have hq_le1 : (idx j : ℚ) / (K : ℚ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hK)).mpr (by exact_mod_cast hle)
      exact (hpre (idx j) hle (w j)).mp
        ⟨fun q hq0 hq_le u => hstay q hq0 (hq_le.trans hq_le1) u,
         fun q hq0 hq_le u1 u2 hne => hgood q hq0 (hq_le.trans hq_le1) u1 u2 hne, hcyl j⟩
    · intro hall
      have hlast_run : runPrefix stepSsepRW σ K le_rfl x = some (w (Fin.last m)) := by
        have h := hall (Fin.last m)
        have heq : ∀ (n : ℕ) (hn : n = K) (hle : n ≤ K),
            runPrefix stepSsepRW σ n hle x = runPrefix stepSsepRW σ K le_rfl x := by intro n hn hle; subst hn; rfl
        rwa [heq _ hilast _] at h
      obtain ⟨hstayK, hgoodK, _⟩ := (hpre K le_rfl (w (Fin.last m))).mpr hlast_run
      rw [hdiv] at hstayK hgoodK
      exact ⟨hgoodK, hstayK, fun j => ((hpre (idx j) ((him (Fin.le_last j)).trans_eq hilast) (w j)).mpr (hall j)).2.2⟩
  have hbound : ∀ n : ℕ, Nat.ceil β + 1 ≤ n →
      |(νr A).toReal - P_rhs| ≤ (N_rw ^ 2 * β ^ 2 + (m : ℝ) * C_err * β ^ 2) / (n : ℝ) := by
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
    have hgrid : |(νr A).toReal - (νr (A ∩ GoodGridRW R β K)).toReal| ≤ N_rw ^ 2 * β ^ 2 / (n : ℝ) := by
      have h1 := (abs_measure_toReal_sub_inter_le A (GoodGridRW R β K)).trans (measure_GoodGridRW_compl_le R hβ hK_pos)
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn_pos)
        (by exact_mod_cast Nat.le_mul_of_pos_left n hD₀))
    have hA_good : (νr (A ∩ GoodGridRW R β K)).toReal =
        ∏ j : Fin m, (QsepRW d r M (β / (K : ℝ)) ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ) := by
      let Sgood : Finset (Fin K → OptDirR d r) :=
        Finset.univ.filter (fun σ => ∀ j : Fin (m + 1),
          runPrefix stepSsepRW σ (idx j) ((hidx_mono (Fin.le_last j)).trans_eq hidxlast) (w 0) = some (w j))
      have heq : A ∩ GoodGridRW R β K = ⋃ σ ∈ Sgood, SeqEventRW R β K σ := by
        ext ξ; constructor
        · rintro ⟨⟨⟨hgood, hstay⟩, hcyl⟩, hG⟩
          obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hG
          refine Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ⟩
          refine (hiff_rw hK_pos idx hidx_mono hidx0 hidxlast hσ).mp ⟨hgood, hstay, fun j u => ?_⟩
          have hfr : (((idx j : ℚ) : ℝ) / ((K : ℚ) : ℝ)) = (((a j : ℚ) : ℝ) / ((D₀ : ℚ) : ℝ)) := by
            rw [← Rat.cast_div, hfrac j, Rat.cast_div]
          rw [hfr]; exact hcyl j u
        · intro hU
          obtain ⟨σ, hσ_mem, hσ⟩ := Set.mem_iUnion₂.mp hU
          have ⟨hgood, hstay, hcyl⟩ := (hiff_rw hK_pos idx hidx_mono hidx0 hidxlast hσ).mpr (Finset.mem_filter.mp hσ_mem).2
          refine ⟨⟨⟨hgood, hstay⟩, fun j u => ?_⟩, Set.mem_iUnion.mpr ⟨σ, hσ⟩⟩
          have hfr : (((a j : ℚ) : ℝ) / ((D₀ : ℚ) : ℝ)) = (((idx j : ℚ) : ℝ) / ((K : ℚ) : ℝ)) := by
            rw [← Rat.cast_div, ← hfrac j, Rat.cast_div]
          rw [hfr]; exact hcyl j u
      rw [heq, measure_toReal_biUnion_finset
        (fun a _ b _ h => pairwiseDisjoint_SeqEventRW R β K (Set.mem_univ _) (Set.mem_univ _) h)
        (fun σ _ => measurableSet_SeqEventRW R β K σ)]
      rw [Finset.sum_congr rfl fun σ _ => measure_SeqEventRW R hβ hK_pos σ, Finset.sum_filter]
      convert sum_runSeq_checkpoints_eq_prod_mat_pow (QsepRW_eq_sum d r M (β / (K : ℝ)))
        m K idx hidx_mono hidx0 hidxlast w
    have hprod_diff : |(∏ j : Fin m, (QsepRW d r M (β / (K : ℝ)) ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ)) -
        P_rhs| ≤ (m : ℝ) * C_err * β ^ 2 / (n : ℝ) := by
      have hQ01 : ∀ (k : ℕ) (u v : Ssep d r M), 0 ≤ (QsepRW d r M (β / (K : ℝ)) ^ k) u v ∧
          (QsepRW d r M (β / (K : ℝ)) ^ k) u v ≤ 1 := fun k u v => by
        have hnn : 0 ≤ (QsepRW d r M (β / (K : ℝ)) ^ k) u v := mat_pow_nonneg (hQ_nn (β / (K : ℝ)) (by positivity)) k u v
        have hnorm : ‖QsepRW d r M (β / (K : ℝ)) ^ k‖ ≤ 1 := by
          cases k with
          | zero =>
            rw [pow_zero, Matrix.linfty_opNorm_def]
            have : ((Finset.univ : Finset (Ssep d r M)).sup fun a' =>
                (∑ b', ‖(1 : Matrix (Ssep d r M) (Ssep d r M) ℝ) a' b'‖₊ : NNReal)) ≤ 1 :=
              Finset.sup_le fun a' _ => by
                rw [Finset.sum_eq_single a' (fun b' _ hne => by simp [Matrix.one_apply_ne (Ne.symm hne)])
                  (fun h => absurd (Finset.mem_univ _) h)]; simp
            exact_mod_cast this
          | succ k' => exact (norm_pow_le' _ (Nat.succ_pos k')).trans (pow_le_one₀ (norm_nonneg _) (hQ_norm _ (by positivity)))
        have hpt := Matrix.norm_apply_le_linfty_opNorm (QsepRW d r M (β / (K : ℝ)) ^ k) u v
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hpt
        exact ⟨hnn, hpt.trans hnorm⟩
      have hP01 : ∀ (t : ℝ), 0 ≤ t → ∀ u v : Ssep d r M, 0 ≤ Psep d r M t u v ∧ Psep d r M t u v ≤ 1 := fun t ht u v =>
        ⟨matSemigroup_nonneg (fun _ _ => Lsep_off_nonneg d r M) ht u v,
          (Finset.single_le_sum (f := fun z => Psep d r M t u z)
            (fun z _ => matSemigroup_nonneg (fun _ _ => Lsep_off_nonneg d r M) ht u z) (Finset.mem_univ v)).trans
            (matSemigroup_row_sum_le_one (fun _ _ => Lsep_off_nonneg d r M) (Lsep_row_sum_nonpos d r M) ht u)⟩
      have ht_nn : ∀ j : Fin m, 0 ≤ (((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β := fun j =>
        mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hmono (Fin.castSucc_le_succ j))) hD₀_rpos.le) hβ.le
      refine (abs_prod_sub_prod_le Finset.univ
        (fun j _ => (hQ01 _ _ _).1) (fun j _ => (hQ01 _ _ _).2)
        (fun j _ => (hP01 _ (ht_nn j) _ _).1) (fun j _ => (hP01 _ (ht_nn j) _ _).2)).trans ?_
      have hfactor : ∀ j : Fin m,
          |(QsepRW d r M (β / (K : ℝ)) ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ) -
            Psep d r M ((((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β) (w j.castSucc) (w j.succ)| ≤
          C_err * β ^ 2 / (n : ℝ) := fun j => by
        let da : ℕ := a j.succ - a j.castSucc
        have hle_a : a j.castSucc ≤ a j.succ := hmono (Fin.castSucc_le_succ j)
        have hda_eq : idx j.succ - idx j.castSucc = da * n := by dsimp only [idx, da]; rw [Nat.sub_mul]
        by_cases hda0 : da = 0
        · have heq_a : a j.succ = a j.castSucc := by omega
          rw [hda_eq, hda0, zero_mul, pow_zero, heq_a, sub_self, zero_div, zero_mul, Psep, matSemigroup_zero, sub_self, abs_zero]
          positivity
        · have hda_pos : 0 < da := Nat.pos_of_ne_zero hda0
          have hda_le : da ≤ D₀ := by have := (hmono (Fin.le_last j.succ)).trans_eq halast; omega
          let tj : ℝ := (((a j.succ : ℝ) - (a j.castSucc : ℝ)) / (D₀ : ℝ)) * β
          have ht_eq : tj = ((da : ℝ) / (D₀ : ℝ)) * β := by dsimp only [tj, da]; rw [Nat.cast_sub hle_a]
          have ht_le_β : tj ≤ β := by
            rw [ht_eq]; have : (da : ℝ) / (D₀ : ℝ) ≤ 1 := (div_le_one hD₀_rpos).mpr (by exact_mod_cast hda_le); nlinarith
          have ht_div : tj / ((da * n : ℕ) : ℝ) = β / (K : ℝ) := by
            rw [ht_eq]; dsimp only [K]; push_cast
            field_simp [(Nat.cast_ne_zero.mpr hda_pos.ne'), hD₀_rpos.ne', (Nat.cast_ne_zero.mpr hn_pos.ne')]
          have ht_le_steps : tj ≤ ((da * n : ℕ) : ℝ) := by
            have h1 : β ≤ (n : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast (show Nat.ceil β ≤ n by omega))
            have h2 : (n : ℝ) ≤ ((da * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hda_pos
            linarith
          rw [hda_eq]
          have h1 := Matrix.norm_apply_le_linfty_opNorm (QsepRW d r M (β / (K : ℝ)) ^ (da * n) - Psep d r M tj) (w j.castSucc) (w j.succ)
          rw [Matrix.sub_apply, Real.norm_eq_abs] at h1
          have h2 := hQ_err (da * n) (Nat.mul_pos hda_pos hn_pos) tj (ht_nn j) ht_le_steps
          rw [ht_div] at h2
          refine h1.trans (h2.trans ?_)
          have hnum : C_err * tj ^ 2 ≤ C_err * β ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [ht_nn j]) ht_le_β) (by positivity)
          exact (div_le_div_of_nonneg_right hnum (Nat.cast_pos.mpr (Nat.mul_pos hda_pos hn_pos)).le).trans
            (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn_pos) (by exact_mod_cast Nat.le_mul_of_pos_left n hda_pos))
      calc ∑ j : Fin m, _ ≤ ∑ _j : Fin m, (C_err * β ^ 2 / (n : ℝ)) := Finset.sum_le_sum fun j _ => hfactor j
        _ = (m : ℝ) * C_err * β ^ 2 / (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hA_good] at hgrid
    have htri := abs_sub_le (νr A).toReal
      (∏ j : Fin m, (QsepRW d r M (β / (K : ℝ)) ^ (idx j.succ - idx j.castSucc)) (w j.castSucc) (w j.succ)) P_rhs
    have hadd : N_rw ^ 2 * β ^ 2 / (n : ℝ) + (m : ℝ) * C_err * β ^ 2 / (n : ℝ) =
        (N_rw ^ 2 * β ^ 2 + (m : ℝ) * C_err * β ^ 2) / (n : ℝ) := by ring
    linarith
  have hle0 : |(νr A).toReal - P_rhs| ≤ 0 :=
    le_of_le_add_div_eventually (Kmin := Nat.ceil β + 1) (B := 0)
      (C := N_rw ^ 2 * β ^ 2 + (m : ℝ) * C_err * β ^ 2) fun n hn => by simpa using hbound n hn
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

lemma rw_good_stay_eq_Psep {d r : ℕ} (R : RWData d) {β : ℝ} (hβ : 0 < β) (M : ℕ) (x y : Ssep d r M) :
    ((Measure.pi (fun _ : Fin r => R.ν))
      (Good_rw R β (toXrSep x).1 ∩ StayAll_rw R β (toXrSep x).1 M ∩ End_rw R β (toXrSep x).1 (toXrSep y).1)).toReal =
      Psep d r M β x y := by
  let a : Fin 2 → ℕ := ![0, 1]
  let w : Fin 2 → Ssep d r M := ![x, y]
  have hmono : Monotone a := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [a]
  have h := rw_good_stay_cyl_eq_Psep R hβ M (D₀ := 1) (by omega) a hmono rfl rfl w
  have hR : (∏ j : Fin 1, Psep d r M ((((a j.succ : ℝ) - (a j.castSucc : ℝ)) / ((1 : ℕ) : ℝ)) * β) (w j.castSucc) (w j.succ)) =
      Psep d r M β x y := by simp [a, w]
  rw [hR] at h; rw [← h]; congr 2
  ext ξ; constructor
  · rintro ⟨⟨hg, hs⟩, he⟩
    refine ⟨⟨hg, hs⟩, fun j u => ?_⟩
    fin_cases j
    · simp only [Fin.mk_zero, a, w, Matrix.cons_val_zero, Nat.cast_zero, Rat.cast_zero, zero_div, zero_mul, rwPos_zero]
    · simp only [Fin.mk_one, a, w, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, Rat.cast_one, div_one, one_mul]
      exact he u
  · rintro ⟨⟨hg, hs⟩, hc⟩
    exact ⟨⟨hg, hs⟩, fun u => by simpa [a, w] using hc 1 u⟩

/-- **Independent-RW collision probability bound on `Ξ^r`**:
for `d ≥ 3, r ≥ 2, β ≥ 1, R ≥ 8`, and `x, y : Xr d r` both `R`-separated in `ℓ^∞`,
`(νr ((Good_rw R β x.1)ᶜ ∩ End_rw R β x.1 y.1)).toReal ≤ C * β^(-(r*d)/2) * R^(2 - d)`. -/
theorem collision_prob_bound_rw (d r : ℕ) (hd : 3 ≤ d) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 1 ≤ β → ∀ (R : RWData d) (x y : Xr d r) (Rsep : ℕ), 8 ≤ Rsep →
      (∀ u v : Fin r, u ≠ v → Rsep ≤ linfDist (x.1 u) (x.1 v)) →
      (∀ u v : Fin r, u ≠ v → Rsep ≤ linfDist (y.1 u) (y.1 v)) →
      ((Measure.pi (fun _ : Fin r => R.ν)) ((Good_rw R β x.1)ᶜ ∩ End_rw R β x.1 y.1)).toReal ≤
        C * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (Rsep : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
  obtain ⟨C, hC, hPsub⟩ := Pprod_sub_Psep_le d r hd hr
  refine ⟨C, hC, fun {β} hβ R x y Rsep hR8 hxR hyR => ?_⟩
  let νr := Measure.pi (fun _ : Fin r => R.ν)
  have hβ0 : 0 < β := by linarith
  have hx_sep : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (x.1 u) (x.1 v) := fun u v huv =>
    (show 2 ≤ Rsep by omega).trans ((hxR u v huv).trans (linfDist_le_l1Dist _ _))
  have hy_sep : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (y.1 u) (y.1 v) := fun u v huv =>
    (show 2 ≤ Rsep by omega).trans ((hyR u v huv).trans (linfDist_le_l1Dist _ _))
  let M₀ : ℕ := max (maxCoord x.1) (maxCoord y.1)
  refine le_of_le_add_exp_neg_eventually (Mmin := M₀)
    (C := (r : ℝ) * (4 * (d : ℝ) ^ 2 * β * Real.exp (2 * β)) * Real.exp (M₀ : ℝ)) fun M hM => ?_
  have hx_is : isSepBox M x := ⟨fun u => mem_boxLat_of_maxCoord_le ((le_max_left _ _).trans hM) u, hx_sep⟩
  have hy_is : isSepBox M y := ⟨fun u => mem_boxLat_of_maxCoord_le ((le_max_right _ _).trans hM) u, hy_sep⟩
  let xS : Ssep d r M := ofXrSep M x hx_is
  let yS : Ssep d r M := ofXrSep M y hy_is
  have h1 := (abs_measure_toReal_sub_inter_le ((Good_rw R β x.1)ᶜ ∩ End_rw R β x.1 y.1) (StayAll_rw R β x.1 M)).trans
    (rw_stay_compl_le R hβ0 x.1 (le_max_left _ _) hM)
  have hdiff_set : ((Good_rw R β x.1)ᶜ ∩ End_rw R β x.1 y.1) ∩ StayAll_rw R β x.1 M =
      (StayAll_rw R β x.1 M ∩ End_rw R β x.1 y.1) \
      (Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩ End_rw R β x.1 y.1) := by
    ext ξ; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]; tauto
  have hsub_meas : MeasurableSet (Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩ End_rw R β x.1 y.1) :=
    ((measurableSet_Good_rw R β x.1).inter (measurableSet_StayAll_rw R β x.1 M)).inter (measurableSet_End_rw R β x.1 y.1)
  have hsub_set : Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩ End_rw R β x.1 y.1 ⊆
      StayAll_rw R β x.1 M ∩ End_rw R β x.1 y.1 := fun ξ hξ => ⟨hξ.1.2, hξ.2⟩
  have hdiff_eq : (νr (((Good_rw R β x.1)ᶜ ∩ End_rw R β x.1 y.1) ∩ StayAll_rw R β x.1 M)).toReal =
      (∏ u : Fin r, Pkill d 1 M β (toProd xS.1 u) (toProd yS.1 u)) - Psep d r M β xS yS := by
    rw [hdiff_set, measure_sdiff hsub_set hsub_meas.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub_set) (measure_ne_top _ _)]
    have hxS : (toXrSep xS).1 = x.1 := by dsimp only [xS]; rw [toXrSep_ofXrSep]
    have hyS : (toXrSep yS).1 = y.1 := by dsimp only [yS]; rw [toXrSep_ofXrSep]
    have hK_eq : (νr (StayAll_rw R β x.1 M ∩ End_rw R β x.1 y.1)).toReal =
        ∏ u : Fin r, Pkill d 1 M β (toProd xS.1 u) (toProd yS.1 u) := by
      have hx' : (toXr xS.1).1 = x.1 := hxS
      have hy' : (toXr yS.1).1 = y.1 := hyS
      rw [← hx', ← hy']
      exact rw_stay_eq_prod_Pkill R hβ0 M xS.1 yS.1
    have hS_eq : (νr (Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩ End_rw R β x.1 y.1)).toReal = Psep d r M β xS yS := by
      rw [← hxS, ← hyS]
      exact rw_good_stay_eq_Psep R hβ0 M xS yS
    rw [hK_eq, hS_eq]
  have hP := hPsub M xS yS Rsep hR8
    (fun u v huv => by dsimp only [xS]; rw [toXrSep_ofXrSep]; exact hxR u v huv)
    (fun u v huv => by dsimp only [yS]; rw [toXrSep_ofXrSep]; exact hyR u v huv) β hβ
  have hexp : Real.exp (-((M : ℝ) - (M₀ : ℝ))) = Real.exp (M₀ : ℝ) * Real.exp (-(M : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hdiff_eq, hexp] at h1
  linarith [(abs_le.mp h1).2]


end
end TothPTL
