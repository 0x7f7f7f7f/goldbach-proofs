import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.InfiniteVolume

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory Function

section RefWalkKernel

/-- Direction space `Fin d × Bool` matching `proof.lean`. -/
abbrev RwDir (d : ℕ) := Fin d × Bool

/-- Continuous-time simple random walk position starting at `x`. -/
def rwPos {d : ℕ} {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ) (x : Lat d) (ξ : Ξ) (t : ℝ) : Lat d :=
  fun i => x i + (N (i, true) t ξ : ℤ) - (N (i, false) t ξ : ℤ)

/-- Displacement of `rwPos` across `(a, b]`. -/
def rwStep {d : ℕ} {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ) (a b : ℝ) (ξ : Ξ) : Lat d :=
  fun i => ((N (i, true) b ξ - N (i, true) a ξ : ℕ) : ℤ) -
    ((N (i, false) b ξ - N (i, false) a ξ : ℕ) : ℤ)

/-- `ℓ¹` lattice distance on `Lat d`. -/
def l1Dist {d : ℕ} (x y : Lat d) : ℕ :=
  ∑ i : Fin d, (x i - y i).natAbs

/-- Unit step vector for `e : RwDir d`. -/
def rwDirVec {d : ℕ} (e : RwDir d) : Lat d :=
  fun j => if j = e.1 then (if e.2 then 1 else -1) else 0

/-- Good non-colliding bridge event of length `j` laps (`j ≥ 1`) avoiding `T` at intermediate
integer laps and keeping all pairs of strands at `ℓ¹`-distance `≥ 2` at all rational times. -/
def GoodBridge {d : ℕ} {Ξ : Type} (N : RwDir d → ℝ → Ξ → ℕ) (T : Finset (Lat d))
    (x y : Lat d) (β : ℝ) (j : ℕ) : Set Ξ :=
  {ξ | rwPos N x ξ ((j : ℝ) * β) = y ∧
    (∀ k : ℕ, 0 < k → k < j → rwPos N x ξ ((k : ℝ) * β) ∉ T) ∧
    (∀ a b : ℕ, a < b → b < j → ∀ u : ℚ, 0 ≤ (u : ℝ) → (u : ℝ) ≤ β →
      2 ≤ l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ))))}

lemma rwPos_sub_eq_rwStep {d : ℕ} {Ξ : Type} {N : RwDir d → ℝ → Ξ → ℕ}
    (hMono : ∀ e ξ, Monotone (fun t => N e t ξ)) (x : Lat d) (ξ : Ξ) {a b : ℝ} (hab : a ≤ b) :
    rwPos N x ξ b - rwPos N x ξ a = rwStep N a b ξ := by
  funext i
  have ht : N (i, true) a ξ ≤ N (i, true) b ξ := hMono (i, true) ξ hab
  have hf : N (i, false) a ξ ≤ N (i, false) b ξ := hMono (i, false) ξ hab
  simp only [Pi.sub_apply, rwPos, rwStep]
  have h1 : ((N (i, true) b ξ - N (i, true) a ξ : ℕ) : ℤ) =
      (N (i, true) b ξ : ℤ) - (N (i, true) a ξ : ℤ) := Int.ofNat_sub ht
  have h2 : ((N (i, false) b ξ - N (i, false) a ξ : ℕ) : ℤ) =
      (N (i, false) b ξ : ℤ) - (N (i, false) a ξ : ℤ) := Int.ofNat_sub hf
  linarith

lemma rwPos_zero {d : ℕ} {Ξ : Type} {N : RwDir d → ℝ → Ξ → ℕ}
    (hZero : ∀ e ξ, N e 0 ξ = 0) (x : Lat d) (ξ : Ξ) :
    rwPos N x ξ 0 = x := by
  funext i; simp [rwPos, hZero]

lemma l1Dist_symm {d : ℕ} (x y : Lat d) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

lemma l1Dist_triangle {d : ℕ} (x y z : Lat d) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h]; exact Int.natAbs_add_le _ _

lemma l1Dist_rwPos_le_jumps {d : ℕ} {Ξ : Type} {N : RwDir d → ℝ → Ξ → ℕ}
    (hMono : ∀ e ξ, Monotone (fun t => N e t ξ)) (x : Lat d) (ξ : Ξ) {a b : ℝ} (hab : a ≤ b) :
    l1Dist (rwPos N x ξ b) (rwPos N x ξ a) ≤
      ∑ e : RwDir d, (N e b ξ - N e a ξ) := by
  have hsub := rwPos_sub_eq_rwStep hMono x ξ hab
  have hsum_dir : (∑ e : RwDir d, (N e b ξ - N e a ξ)) =
      ∑ i : Fin d, ((N (i, true) b ξ - N (i, true) a ξ) + (N (i, false) b ξ - N (i, false) a ξ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => by simp [add_comm]
  rw [hsum_dir]; unfold l1Dist
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : rwPos N x ξ b i - rwPos N x ξ a i =
      ((N (i, true) b ξ - N (i, true) a ξ : ℕ) : ℤ) -
        ((N (i, false) b ξ - N (i, false) a ξ : ℕ) : ℤ) := congr_fun hsub i
  rw [hi]
  have h1 := Int.natAbs_add_le ((N (i, true) b ξ - N (i, true) a ξ : ℕ) : ℤ)
    (-((N (i, false) b ξ - N (i, false) a ξ : ℕ) : ℤ))
  simpa [sub_eq_add_neg] using h1

lemma measurable_rwPos {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {N : RwDir d → ℝ → Ξ → ℕ}
    (hMeas : ∀ e t, Measurable (N e t)) (x : Lat d) (t : ℝ) :
    Measurable (fun ξ => rwPos N x ξ t) := by
  rw [measurable_pi_iff]
  intro i
  have h1 : Measurable (fun ξ => (N (i, true) t ξ : ℤ)) :=
    (measurable_from_top (f := (Nat.cast : ℕ → ℤ))).comp (hMeas (i, true) t)
  have h2 : Measurable (fun ξ => (N (i, false) t ξ : ℤ)) :=
    (measurable_from_top (f := (Nat.cast : ℕ → ℤ))).comp (hMeas (i, false) t)
  exact (measurable_const.add h1).sub h2

lemma measurableSet_rwPos_eq {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {N : RwDir d → ℝ → Ξ → ℕ}
    (hMeas : ∀ e t, Measurable (N e t)) (x y : Lat d) (t : ℝ) :
    MeasurableSet {ξ | rwPos N x ξ t = y} :=
  measurable_rwPos hMeas x t (MeasurableSet.singleton y)

lemma measurableSet_rwStep_eq {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {N : RwDir d → ℝ → Ξ → ℕ}
    (hMeas : ∀ e t, Measurable (N e t)) (a b : ℝ) (δ : Lat d) :
    MeasurableSet {ξ | rwStep N a b ξ = δ} := by
  have hm : Measurable (rwStep N a b) := by
    rw [measurable_pi_iff]; intro i
    have h1 : Measurable (fun ξ => ((N (i, true) b ξ - N (i, true) a ξ : ℕ) : ℤ)) :=
      (measurable_from_top (f := (Nat.cast : ℕ → ℤ))).comp ((hMeas (i, true) b).sub (hMeas (i, true) a))
    have h2 : Measurable (fun ξ => ((N (i, false) b ξ - N (i, false) a ξ : ℕ) : ℤ)) :=
      (measurable_from_top (f := (Nat.cast : ℕ → ℤ))).comp ((hMeas (i, false) b).sub (hMeas (i, false) a))
    exact h1.sub h2
  exact hm (MeasurableSet.singleton δ)

lemma measurableSet_GoodBridge {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {N : RwDir d → ℝ → Ξ → ℕ}
    (hMeas : ∀ e t, Measurable (N e t)) (T : Finset (Lat d)) (x y : Lat d) (β : ℝ) (j : ℕ) :
    MeasurableSet (GoodBridge N T x y β j) := by
  have hm_pair : ∀ t₁ t₂ : ℝ, MeasurableSet {ξ | 2 ≤ l1Dist (rwPos N x ξ t₁) (rwPos N x ξ t₂)} := fun t₁ t₂ => by
    have hcomp : Measurable (fun ξ => l1Dist (rwPos N x ξ t₁) (rwPos N x ξ t₂)) := by
      unfold l1Dist
      refine Finset.measurable_sum _ fun i _ => ?_
      exact (measurable_from_top (f := Int.natAbs)).comp
        (((measurable_pi_apply i).comp (measurable_rwPos hMeas x t₁)).sub
          ((measurable_pi_apply i).comp (measurable_rwPos hMeas x t₂)))
    exact measurableSet_le measurable_const hcomp
  have hmid_meas : MeasurableSet {ξ | ∀ k : ℕ, 0 < k → k < j → rwPos N x ξ ((k : ℝ) * β) ∉ T} := by
    have hrew : {ξ | ∀ k : ℕ, 0 < k → k < j → rwPos N x ξ ((k : ℝ) * β) ∉ T} =
        ⋂ k : ℕ, ⋂ _ : 0 < k, ⋂ _ : k < j, (⋃ z : T, {ξ | rwPos N x ξ ((k : ℝ) * β) = z.1})ᶜ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion]
      exact ⟨fun h k hk0 hkj ⟨z, hz⟩ => h k hk0 hkj (hz.symm ▸ z.2),
        fun h k hk0 hkj hmem => h k hk0 hkj ⟨⟨rwPos N x ξ ((k : ℝ) * β), hmem⟩, rfl⟩⟩
    rw [hrew]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (MeasurableSet.iUnion fun z : T => measurableSet_rwPos_eq hMeas x z.1 ((k : ℝ) * β)).compl
  have hsep_meas : MeasurableSet {ξ | ∀ a b : ℕ, a < b → b < j → ∀ u : ℚ, 0 ≤ (u : ℝ) → (u : ℝ) ≤ β →
      2 ≤ l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ)))} := by
    have hrew : {ξ | ∀ a b : ℕ, a < b → b < j → ∀ u : ℚ, 0 ≤ (u : ℝ) → (u : ℝ) ≤ β →
          2 ≤ l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ)))} =
        ⋂ a : ℕ, ⋂ b : ℕ, ⋂ _ : a < b, ⋂ _ : b < j, ⋂ u : ℚ, ⋂ _ : 0 ≤ (u : ℝ), ⋂ _ : (u : ℝ) ≤ β,
          {ξ | 2 ≤ l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ)))} := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hrew]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => hm_pair _ _
  have hrew : GoodBridge N T x y β j =
      ({ξ | rwPos N x ξ ((j : ℝ) * β) = y} ∩
        {ξ | ∀ k : ℕ, 0 < k → k < j → rwPos N x ξ ((k : ℝ) * β) ∉ T}) ∩
      {ξ | ∀ a b : ℕ, a < b → b < j → ∀ u : ℚ, 0 ≤ (u : ℝ) → (u : ℝ) ≤ β →
        2 ≤ l1Dist (rwPos N x ξ ((a : ℝ) * β + (u : ℝ))) (rwPos N x ξ ((b : ℝ) * β + (u : ℝ)))} := by
    ext ξ; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  rw [hrew]
  exact ((measurableSet_rwPos_eq hMeas x y ((j : ℝ) * β)).inter hmid_meas).inter hsep_meas

private lemma hasSum_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ} {A B : ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b)
    (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun p : α × β => f p.1 * g p.2) (A * B) := by
  have hA : 0 ≤ A := hf.nonneg hf_nn
  have hB : 0 ≤ B := hg.nonneg hg_nn
  have hfE : (∑' a : α, ENNReal.ofReal (f a)) = ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hf.summable, hf.tsum_eq]
  have hgE : (∑' b : β, ENNReal.ofReal (g b)) = ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg.summable, hg.tsum_eq]
  have hprodE : (∑' p : α × β, ENNReal.ofReal (f p.1 * g p.2)) = ENNReal.ofReal (A * B) := by
    have heq : (fun p : α × β => ENNReal.ofReal (f p.1 * g p.2)) =
        (fun p : α × β => ENNReal.ofReal (f p.1) * ENNReal.ofReal (g p.2)) :=
      funext fun p => ENNReal.ofReal_mul (hf_nn p.1)
    rw [heq, tsum_prod (f := fun a b => ENNReal.ofReal (f a) * ENNReal.ofReal (g b))]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hfE, hgE, ENNReal.ofReal_mul hA]
  have hne : (∑' p : α × β, ENNReal.ofReal (f p.1 * g p.2)) ≠ ⊤ := by
    rw [hprodE]; exact ENNReal.ofReal_ne_top
  have hs := ENNReal.hasSum_toReal hne
  have htsum_eq : (∑' p : α × β, (ENNReal.ofReal (f p.1 * g p.2)).toReal) = A * B := by
    rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hprodE,
      ENNReal.toReal_ofReal (mul_nonneg hA hB)]
  rw [htsum_eq] at hs
  exact hs.congr_fun fun p => (ENNReal.toReal_ofReal (mul_nonneg (hf_nn p.1) (hg_nn p.2))).symm

/-- Product of `HasSum` over a finite index set `Finset ι` into `ℕ`-indexed functions. -/
private lemma hasSum_pi_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ → ℝ) (hg_nn : ∀ i ∈ s, ∀ k, 0 ≤ g i k)
    (S : ι → ℝ) (hg_sum : ∀ i ∈ s, HasSum (g i) (S i)) :
    HasSum (fun f : (i : {i // i ∈ s}) → ℕ => ∏ i : {i // i ∈ s}, g i.1 (f i)) (∏ i ∈ s, S i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hsum1 : (∑ _f : (i : {i // i ∈ (∅ : Finset ι)}) → ℕ, (1 : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    have h := hasSum_fintype (fun _ : (i : {i // i ∈ (∅ : Finset ι)}) → ℕ => (1 : ℝ))
    rw [hsum1] at h
    rw [Finset.prod_empty]
    exact h.congr_fun fun f =>
      Finset.prod_eq_one fun (i : {i // i ∈ (∅ : Finset ι)}) _ => absurd i.2 (Finset.notMem_empty i.1)
  | @insert a s ha ih =>
    have hih := ih (fun i hi => hg_nn i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg_sum i (Finset.mem_insert_of_mem hi))
    have hga := hg_sum a (Finset.mem_insert_self a s)
    have hmul : HasSum (fun p : ℕ × ((i : {i // i ∈ s}) → ℕ) =>
        g a p.1 * ∏ i : {i // i ∈ s}, g i.1 (p.2 i)) (S a * ∏ i ∈ s, S i) :=
      hasSum_mul_nonneg (f := g a) (g := fun f : (i : {i // i ∈ s}) → ℕ => ∏ i : {i // i ∈ s}, g i.1 (f i))
        (hg_nn a (Finset.mem_insert_self a s))
        (fun f => Finset.prod_nonneg fun i _ => hg_nn i.1 (Finset.mem_insert_of_mem i.2) _)
        hga hih
    let e : (ℕ × ((i : {i // i ∈ s}) → ℕ)) ≃ ((i : {i // i ∈ insert a s}) → ℕ) :=
      { toFun := fun p i => if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩, fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := fun ⟨k, f⟩ => by
          ext
          · simp
          · rename_i i
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne]
        right_inv := fun f => by
          funext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h] }
    rw [Finset.prod_insert ha]
    refine (e.hasSum_iff (f := fun f : (i : {i // i ∈ insert a s}) → ℕ =>
      ∏ i : {i // i ∈ insert a s}, g i.1 (f i))).mp ?_
    refine hmul.congr_fun fun ⟨k, f⟩ => ?_
    dsimp only [Function.comp_apply, e]
    have hprod_eq : (∏ i : {i // i ∈ insert a s},
        g i.1 (if h : i.1 = a then k else f ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)) =
        g a k * ∏ i : {i // i ∈ s}, g i.1 (f i) := by
      have hcongr1 : (∏ i : {i // i ∈ insert a s},
            g i.1 (if h : i.1 = a then k else f ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)) =
          ∏ i : {i // i ∈ insert a s},
            (if h : i.1 = a then g i.1 k else g i.1 (if hi : i.1 ∈ s then f ⟨i.1, hi⟩ else 0)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases h : i.1 = a
        · simp [h]
        · have hi : i.1 ∈ s := (Finset.mem_insert.mp i.2).resolve_left h
          simp [h, hi]
      rw [hcongr1]
      have hcs := Finset.prod_coe_sort (insert a s)
        (fun x : ι => if h : x = a then g x k else g x (if hi : x ∈ s then f ⟨x, hi⟩ else 0))
      rw [hcs, Finset.prod_insert ha]
      simp only [↓reduceDIte]
      congr 1
      have hcs2 := Finset.prod_coe_sort s
        (fun x : ι => if h : x = a then g x k else g x (if hi : x ∈ s then f ⟨x, hi⟩ else 0))
      rw [← hcs2]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
      simp [hne, i.2]
    exact hprod_eq

lemma hasSum_weight_mul_weight (t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    HasSum (fun k : ℕ => TothHeatLine.weight ⟨t, ht⟩ (k + m) * TothHeatLine.weight ⟨t, ht⟩ k)
      (TothHeatLine.q t m) := by
  have hexp_hs : HasSum (fun k : ℕ => t ^ k / (Nat.factorial k : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hsr := TothHeatLine.self_rates ht m
  rw [hsr]; unfold TothHeatLine.mass
  have hw_hs : HasSum (fun r : ℕ => TothHeatLine.weight ⟨t, ht⟩ r) 1 := by
    have h := hexp_hs.mul_left (Real.exp (-t))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact h.congr_fun fun r => by
      change Real.exp (-t) * t ^ r / (Nat.factorial r : ℝ) = Real.exp (-t) * (t ^ r / (Nat.factorial r : ℝ))
      ring
  have hnn : ∀ k, 0 ≤ TothHeatLine.weight ⟨t, ht⟩ k := fun k => by
    unfold TothHeatLine.weight
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht k)) (Nat.cast_nonneg _)
  have hle1 : ∀ k, TothHeatLine.weight ⟨t, ht⟩ (k + m) ≤ 1 := fun k =>
    le_hasSum hw_hs (k + m) (fun r _ => hnn r)
  have hprod_sum : Summable (fun k : ℕ => TothHeatLine.weight ⟨t, ht⟩ (k + m) * TothHeatLine.weight ⟨t, ht⟩ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hnn _) (hnn _))
      (fun k => mul_le_of_le_one_left (hnn k) (hle1 k)) hw_hs.summable
  exact hprod_sum.hasSum

/-- **Joint law of `rwStep` on `M` disjoint intervals combined with `Q` fixed-count Poisson events
on disjoint intervals**. -/
theorem rw_disjoint_steps_and_counts_law {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (M Q : ℕ) (a b : Fin M → ℝ) (δ : Fin M → Lat d)
    (eQ : Fin Q → RwDir d) (aQ bQ : Fin Q → ℝ) (kQ : Fin Q → ℕ)
    (hab : ∀ r, 0 ≤ a r ∧ a r < b r)
    (habQ : ∀ q, 0 ≤ aQ q ∧ aQ q < bQ q)
    (hdisj_M : ∀ r₁ r₂, r₁ ≠ r₂ → b r₁ ≤ a r₂ ∨ b r₂ ≤ a r₁)
    (hdisj_Q : ∀ q₁ q₂, q₁ ≠ q₂ → eQ q₁ = eQ q₂ → bQ q₁ ≤ aQ q₂ ∨ bQ q₂ ≤ aQ q₁)
    (hdisj_MQ : ∀ r q, b r ≤ aQ q ∨ bQ q ≤ a r) :
    (ν {ξ | (∀ r : Fin M, rwStep N (a r) (b r) ξ = δ r) ∧
        (∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)}).toReal =
      (∏ r : Fin M, TothGreen.kernel (b r - a r) (δ r)) *
      (∏ q : Fin Q, Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ)) := by
  let Idx := Fin M × Fin d
  let kPlus : (Idx → ℕ) → Idx → ℕ := fun m p =>
    if 0 ≤ δ p.1 p.2 then m p + (δ p.1 p.2).natAbs else m p
  let kMinus : (Idx → ℕ) → Idx → ℕ := fun m p =>
    if 0 ≤ δ p.1 p.2 then m p else m p + (δ p.1 p.2).natAbs
  let Cell : (Idx → ℕ) → Set Ξ := fun m =>
    {ξ | (∀ p : Idx, N (p.2, true) (b p.1) ξ - N (p.2, true) (a p.1) ξ = kPlus m p ∧
        N (p.2, false) (b p.1) ξ - N (p.2, false) (a p.1) ξ = kMinus m p) ∧
      (∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)}
  have hUnion : {ξ | (∀ r : Fin M, rwStep N (a r) (b r) ξ = δ r) ∧
        (∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q)} =
      ⋃ m : Idx → ℕ, Cell m := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Cell]
    constructor
    · rintro ⟨hstep, hQ⟩
      let m : Idx → ℕ := fun p =>
        if 0 ≤ δ p.1 p.2 then N (p.2, false) (b p.1) ξ - N (p.2, false) (a p.1) ξ
        else N (p.2, true) (b p.1) ξ - N (p.2, true) (a p.1) ξ
      refine ⟨m, fun p => ?_, hQ⟩
      have hi : ((N (p.2, true) (b p.1) ξ - N (p.2, true) (a p.1) ξ : ℕ) : ℤ) -
          ((N (p.2, false) (b p.1) ξ - N (p.2, false) (a p.1) ξ : ℕ) : ℤ) = δ p.1 p.2 :=
        congr_fun (hstep p.1) p.2
      dsimp only [kPlus, kMinus, m]
      by_cases h0 : 0 ≤ δ p.1 p.2
      · simp only [eq_true h0, ite_true]
        have hna : ((δ p.1 p.2).natAbs : ℤ) = δ p.1 p.2 := Int.natAbs_of_nonneg h0
        exact ⟨by omega, trivial⟩
      · simp only [eq_false h0, ite_false]
        have hna : ((δ p.1 p.2).natAbs : ℤ) = -(δ p.1 p.2) := Int.ofNat_natAbs_of_nonpos (by omega)
        exact ⟨trivial, by omega⟩
    · rintro ⟨m, hm, hQ⟩
      refine ⟨fun r => funext fun i => ?_, hQ⟩
      rcases hm (r, i) with ⟨h1, h2⟩
      simp only [rwStep, h1, h2, kPlus, kMinus]
      by_cases h0 : 0 ≤ δ r i
      · simp only [eq_true h0, ite_true]
        have hna : ((δ r i).natAbs : ℤ) = δ r i := Int.natAbs_of_nonneg h0
        omega
      · simp only [eq_false h0, ite_false]
        have hna : ((δ r i).natAbs : ℤ) = -(δ r i) := Int.ofNat_natAbs_of_nonpos (by omega)
        omega
  have hDisj : Pairwise (Function.onFun Disjoint Cell) := fun m₁ m₂ hne => by
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2; apply hne; funext p
    have h1p := h1.1 p; have h2p := h2.1 p
    dsimp only [kPlus, kMinus] at h1p h2p
    by_cases h0 : 0 ≤ δ p.1 p.2
    · simp only [eq_true h0, ite_true] at h1p h2p; exact h1p.2.symm.trans h2p.2
    · simp only [eq_false h0, ite_false] at h1p h2p; exact h1p.1.symm.trans h2p.1
  have hmCell : ∀ m : Idx → ℕ, MeasurableSet (Cell m) := fun m => by
    have hrew : Cell m =
        (⋂ p : Idx, {ξ | N (p.2, true) (b p.1) ξ - N (p.2, true) (a p.1) ξ = kPlus m p} ∩
          {ξ | N (p.2, false) (b p.1) ξ - N (p.2, false) (a p.1) ξ = kMinus m p}) ∩
        (⋂ q : Fin Q, {ξ | N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = kQ q}) := by
      ext ξ; simp [Cell]
    rw [hrew]
    refine (MeasurableSet.iInter fun p => ?_).inter (MeasurableSet.iInter fun q => ?_)
    · exact (((hMeas (p.2, true) (b p.1)).sub (hMeas (p.2, true) (a p.1))) (MeasurableSet.singleton _)).inter
        (((hMeas (p.2, false) (b p.1)).sub (hMeas (p.2, false) (a p.1))) (MeasurableSet.singleton _))
    · exact ((hMeas (eQ q) (bQ q)).sub (hMeas (eQ q) (aQ q))) (MeasurableSet.singleton _)
  set P_Q : ℝ := ∏ q : Fin Q, Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ kQ q / (Nat.factorial (kQ q) : ℝ)
  have hCell_prob : ∀ m : Idx → ℕ, (ν (Cell m)).toReal =
      (∏ p : Idx, TothHeatLine.weight ⟨b p.1 - a p.1, by linarith [(hab p.1).2]⟩ (m p + (δ p.1 p.2).natAbs) *
        TothHeatLine.weight ⟨b p.1 - a p.1, by linarith [(hab p.1).2]⟩ (m p)) * P_Q := fun m => by
    let Tot := (Idx × Bool) ⊕ Fin Q
    let eqF : Fin (Fintype.card Tot) ≃ Tot := (Fintype.equivFin Tot).symm
    let eT : Tot → RwDir d := Sum.elim (fun p => (p.1.2, p.2)) eQ
    let aT : Tot → ℝ := Sum.elim (fun p => a p.1.1) aQ
    let bT : Tot → ℝ := Sum.elim (fun p => b p.1.1) bQ
    let kT : Tot → ℕ := Sum.elim (fun p => if p.2 then kPlus m p.1 else kMinus m p.1) kQ
    have hSetEq : Cell m = {ξ | ∀ i : Fin (Fintype.card Tot),
        N (eT (eqF i)) (bT (eqF i)) ξ - N (eT (eqF i)) (aT (eqF i)) ξ = kT (eqF i)} := by
      ext ξ; simp only [Cell, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i
        cases h : eqF i with
        | inl pb =>
          rcases pb with ⟨p, sgn⟩
          cases sgn
          · simpa [eT, aT, bT, kT] using (h1 p).2
          · simpa [eT, aT, bT, kT] using (h1 p).1
        | inr q => simpa [eT, aT, bT, kT] using h2 q
      · intro hall
        refine ⟨fun p => ⟨?_, ?_⟩, fun q => ?_⟩
        · have h := hall (eqF.symm (Sum.inl (p, true))); simpa [eT, aT, bT, kT] using h
        · have h := hall (eqF.symm (Sum.inl (p, false))); simpa [eT, aT, bT, kT] using h
        · have h := hall (eqF.symm (Sum.inr q)); simpa [eT, aT, bT, kT] using h
    rw [hSetEq]
    have hP := hPois (Fintype.card Tot) (fun i => eT (eqF i)) (fun i => aT (eqF i))
      (fun i => bT (eqF i)) (fun i => kT (eqF i))
      (fun i => by cases h : eqF i with | inl pb => exact hab pb.1.1 | inr q => exact habQ q)
      (fun i j hij heq => by
        have hne : eqF i ≠ eqF j := fun h => hij (eqF.injective h)
        cases hi : eqF i with
        | inl pb1 =>
          cases hj : eqF j with
          | inl pb2 =>
            rw [hi, hj] at heq hne
            obtain ⟨hd1, hd2⟩ := Prod.mk.inj heq
            have hrne : pb1.1.1 ≠ pb2.1.1 := fun hr => hne (by
              rcases pb1 with ⟨⟨r1, i1⟩, s1⟩; rcases pb2 with ⟨⟨r2, i2⟩, s2⟩
              dsimp only at hd1 hd2 hr; subst hr; subst hd1; subst hd2; rfl)
            exact hdisj_M pb1.1.1 pb2.1.1 hrne
          | inr q2 => exact hdisj_MQ pb1.1.1 q2
        | inr q1 =>
          cases hj : eqF j with
          | inl pb2 => exact (hdisj_MQ pb2.1.1 q1).symm
          | inr q2 =>
            rw [hi, hj] at heq hne
            exact hdisj_Q q1 q2 (fun h => hne (congr_arg Sum.inr h)) heq)
    rw [hP, Fintype.prod_equiv eqF _ (fun t => Real.exp (-(bT t - aT t)) * (bT t - aT t) ^ kT t / (Nat.factorial (kT t) : ℝ)) (fun _ => rfl),
      Fintype.prod_sum_type]
    congr 1
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [Fintype.prod_bool, aT, bT, kT, Sum.elim_inl, ↓reduceIte, Bool.false_eq_true,
      TothHeatLine.weight, kPlus, kMinus]
    change (Real.exp (-(b p.1 - a p.1)) * (b p.1 - a p.1) ^ (if 0 ≤ δ p.1 p.2 then m p + (δ p.1 p.2).natAbs else m p) /
          (Nat.factorial (if 0 ≤ δ p.1 p.2 then m p + (δ p.1 p.2).natAbs else m p) : ℝ)) *
        (Real.exp (-(b p.1 - a p.1)) * (b p.1 - a p.1) ^ (if 0 ≤ δ p.1 p.2 then m p else m p + (δ p.1 p.2).natAbs) /
          (Nat.factorial (if 0 ≤ δ p.1 p.2 then m p else m p + (δ p.1 p.2).natAbs) : ℝ)) =
      (Real.exp (-(b p.1 - a p.1)) * (b p.1 - a p.1) ^ (m p + (δ p.1 p.2).natAbs) /
          (Nat.factorial (m p + (δ p.1 p.2).natAbs) : ℝ)) *
        (Real.exp (-(b p.1 - a p.1)) * (b p.1 - a p.1) ^ (m p) / (Nat.factorial (m p) : ℝ))
    by_cases h0 : 0 ≤ δ p.1 p.2
    · simp only [eq_true h0, ite_true]
    · simp only [eq_false h0, ite_false]; ring
  have hMeasU : ν (⋃ m : Idx → ℕ, Cell m) = ∑' m : Idx → ℕ, ν (Cell m) :=
    measure_iUnion hDisj hmCell
  have htoReal : (ν (⋃ m : Idx → ℕ, Cell m)).toReal = ∑' m : Idx → ℕ, (ν (Cell m)).toReal := by
    rw [hMeasU, ENNReal.tsum_toReal_eq (fun m => measure_ne_top ν _)]
  rw [hUnion, htoReal]
  simp_rw [hCell_prob]
  rw [tsum_mul_right]
  congr 1
  let g : Idx → ℕ → ℝ := fun p k =>
    TothHeatLine.weight ⟨b p.1 - a p.1, by linarith [(hab p.1).2]⟩ (k + (δ p.1 p.2).natAbs) *
      TothHeatLine.weight ⟨b p.1 - a p.1, by linarith [(hab p.1).2]⟩ k
  have hHS := hasSum_pi_prod (Finset.univ : Finset Idx) g
    (fun p _ k => mul_nonneg
      (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [(hab p.1).2]) _)) (Nat.cast_nonneg _))
      (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [(hab p.1).2]) _)) (Nat.cast_nonneg _)))
    (fun p => TothHeatLine.q (b p.1 - a p.1) (δ p.1 p.2).natAbs)
    (fun p _ => hasSum_weight_mul_weight (b p.1 - a p.1) (by linarith [(hab p.1).2]) (δ p.1 p.2).natAbs)
  let eqU : (Idx → ℕ) ≃ ((i : {i : Idx // i ∈ (Finset.univ : Finset Idx)}) → ℕ) :=
    { toFun := fun f i => f i.1
      invFun := fun f p => f ⟨p, Finset.mem_univ p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hHS2 : HasSum (fun m : Idx → ℕ => ∏ p : Idx, g p (m p))
      (∏ r : Fin M, TothGreen.kernel (b r - a r) (δ r)) := by
    have h1 := (eqU.hasSum_iff (f := fun f : (i : {i // i ∈ (Finset.univ : Finset Idx)}) → ℕ =>
      ∏ i : {i // i ∈ (Finset.univ : Finset Idx)}, g i.1 (f i))).mpr hHS
    refine (h1.congr_fun fun m => ?_).trans_eq ?_
    · dsimp only [Function.comp_apply, eqU]
      exact (Finset.prod_coe_sort Finset.univ (fun p => g p (m p))).symm
    · rw [Fintype.prod_prod_type]; rfl
  exact hHS2.tsum_eq

lemma rw_prob_eq_kernel {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hZero : ∀ e ξ, N e 0 ξ = 0)
    (hMono : ∀ e ξ, Monotone (fun t => N e t ξ))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (x y : Lat d) {t : ℝ} (ht : 0 < t) :
    (ν {ξ | rwPos N x ξ t = y}).toReal = TothGreen.kernel t (y - x) := by
  let a : Fin 1 → ℝ := fun _ => 0
  let b : Fin 1 → ℝ := fun _ => t
  let δ : Fin 1 → Lat d := fun _ => y - x
  have hrew : {ξ | rwPos N x ξ t = y} =
      {ξ | (∀ r : Fin 1, rwStep N (a r) (b r) ξ = δ r) ∧
        (∀ q : Fin 0, N (Fin.elim0 q) (Fin.elim0 q) ξ - N (Fin.elim0 q) (Fin.elim0 q) ξ = Fin.elim0 q)} := by
    ext ξ; simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.forall_fin_zero, and_true, a, b, δ]
    have hsub := rwPos_sub_eq_rwStep hMono x ξ ht.le
    rw [rwPos_zero hZero x ξ] at hsub
    rw [← hsub]
    exact ⟨fun h => by rw [h], fun h => sub_left_inj.mp h⟩
  rw [hrew]
  have hlaw := rw_disjoint_steps_and_counts_law ν N hMeas hPois 1 0 a b δ
    Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun _ => ⟨le_rfl, ht⟩) (fun q => Fin.elim0 q)
    (fun r₁ r₂ h => absurd (Subsingleton.elim r₁ r₂) h)
    (fun q => Fin.elim0 q) (fun _ q => Fin.elim0 q)
  simpa [a, b, δ] using hlaw

lemma rw_two_time_prob_eq {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : RwDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hZero : ∀ e ξ, N e 0 ξ = 0)
    (hMono : ∀ e ξ, Monotone (fun t => N e t ξ))
    (hPois : ∀ (n : ℕ) (e : Fin n → RwDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (x z y : Lat d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (ν {ξ | rwPos N x ξ t₁ = z ∧ rwPos N x ξ (t₁ + t₂) = y}).toReal =
      TothGreen.kernel t₁ (z - x) * TothGreen.kernel t₂ (y - z) := by
  let a : Fin 2 → ℝ := ![0, t₁]
  let b : Fin 2 → ℝ := ![t₁, t₁ + t₂]
  let δ : Fin 2 → Lat d := ![z - x, y - z]
  have hrew : {ξ | rwPos N x ξ t₁ = z ∧ rwPos N x ξ (t₁ + t₂) = y} =
      {ξ | (∀ r : Fin 2, rwStep N (a r) (b r) ξ = δ r) ∧
        (∀ q : Fin 0, N (Fin.elim0 q) (Fin.elim0 q) ξ - N (Fin.elim0 q) (Fin.elim0 q) ξ = Fin.elim0 q)} := by
    ext ξ; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.forall_fin_zero, and_true,
      a, b, δ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := rwPos_sub_eq_rwStep hMono x ξ ht₁.le
    rw [rwPos_zero hZero x ξ] at h1
    have h2 := rwPos_sub_eq_rwStep hMono x ξ (by linarith : t₁ ≤ t₁ + t₂)
    rw [← h1, ← h2]
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨by rw [e1], by rw [e1, e2]⟩
    · rintro ⟨e1, e2⟩
      have hz : rwPos N x ξ t₁ = z := sub_left_inj.mp e1
      rw [hz] at e2; exact ⟨hz, sub_left_inj.mp e2⟩
  rw [hrew]
  have hlaw := rw_disjoint_steps_and_counts_law ν N hMeas hPois 2 0 a b δ
    Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun r => by
      fin_cases r
      · dsimp [a, b]; exact ⟨le_rfl, ht₁⟩
      · dsimp [a, b]; exact ⟨ht₁.le, by linarith⟩)
    (fun q => Fin.elim0 q)
    (fun r₁ r₂ h => by
      fin_cases r₁ <;> fin_cases r₂
      · exact absurd rfl h
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
      · exact absurd rfl h)
    (fun q => Fin.elim0 q) (fun _ q => Fin.elim0 q)
  simpa [a, b, δ, Fin.prod_univ_two] using hlaw

end RefWalkKernel

end TothCapstone

end
