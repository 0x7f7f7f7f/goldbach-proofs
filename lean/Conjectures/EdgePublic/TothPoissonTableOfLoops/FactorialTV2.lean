import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiHeatKernel
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision2
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling2
import Conjectures.EdgePublic.TothPoissonTableOfLoops.PathLaws
import Conjectures.EdgePublic.TothPoissonTableOfLoops.Bonferroni
import Conjectures.EdgePublic.TothPoissonTableOfLoops.FactorialTV

/-!
# Three-Regime Factorial-Moment TV Convergence & Single-Site Return Convergence

Establishes §8.2 of the manuscript via a unified three-regime decomposition
(`Large` / `Close` / `WellSep`) for fixed cycle lengths `k : Fin p → Fin l`:
1. Constructive `ℓ^∞`-ball & cycle-step coverings (`BoxZ`, `Close2aZ`, `Close2bZ`).
2. `r`-particle independent-RW off-diagonal heat bound (`rw_multi_heat_bound`) and
   shell series tail convergence (`exists_tail_poly_exp_lt`).
3. Unified three-regime bound `fixed_k_3regime_bound`.
4. Main exports:
   - `factorial_moment_tv_converge`: uniform TV convergence of all length-`≤ l` factorial moments.
   - `single_site_return_converge`: uniform convergence of `β^(d/2) P(hitI {x} x x (n+1))` to
     `β^(d/2) P(rwPos x ((n+1) β) = x)` (for §8.4 length-cutoff removal).
-/

namespace TothPTL

open Classical
open MeasureTheory

noncomputable section

/-! ## Section 1: `ℓ^∞`-ball counting & constructive finite coverings -/

def linfBall (d : ℕ) (x : Lat d) (R : ℕ) : Finset (Lat d) :=
  Fintype.piFinset fun i : Fin d => Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))

lemma mem_linfBall_iff {d : ℕ} {x y : Lat d} {R : ℕ} :
    y ∈ linfBall d x R ↔ linfDist x y ≤ R := by
  unfold linfBall linfDist
  rw [Fintype.mem_piFinset, Finset.sup_le_iff]
  constructor
  · intro h i _
    have hi := Finset.mem_Icc.mp (h i)
    omega
  · intro h i
    have hi := h i (Finset.mem_univ i)
    exact Finset.mem_Icc.mpr (by omega)

lemma card_linfBall (d : ℕ) (x : Lat d) (R : ℕ) :
    (linfBall d x R).card = (2 * R + 1) ^ d := by
  unfold linfBall
  rw [Fintype.card_piFinset]
  have hc : ∀ i : Fin d, (Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))).card = 2 * R + 1 := fun i => by
    rw [Int.card_Icc]; omega
  simp_rw [hc]; simp

lemma sub_mem_linfBall_zero_iff {d : ℕ} {x y : Lat d} {R : ℕ} :
    (fun i => y i - x i) ∈ linfBall d 0 R ↔ linfDist x y ≤ R := by
  rw [mem_linfBall_iff]
  unfold linfDist
  have heq : (fun i : Fin d => ((0 : Lat d) i - (y i - x i)).natAbs) = fun i => (x i - y i).natAbs := by
    funext i; change (0 - (y i - x i)).natAbs = (x i - y i).natAbs
    rw [show (0 : ℤ) - (y i - x i) = x i - y i by ring]
  rw [heq]

lemma linfDist_symm {d : ℕ} (x y : Lat d) : linfDist x y = linfDist y x := by
  unfold linfDist
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma finset_sum_biUnion_le {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (g : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ I.biUnion g, f x) ≤ ∑ i ∈ I, ∑ x ∈ g i, f x := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le _ _ hf).trans (add_le_add le_rfl ih)

private lemma real_abs_tsum_le_tsum_abs {α : Type*} {f : α → ℝ}
    (hf : Summable fun x => |f x|) : |∑' x, f x| ≤ ∑' x, |f x| := by
  simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)

abbrev Zall {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l) :=
  {z : Fin (totalLen k) → Lat d // ∀ a : Fin p, z (blockEquiv k ⟨a, 0⟩) ∈ B}

abbrev Zinj {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l) :=
  {z : Xr d (totalLen k) // ∀ a : Fin p, z.1 (blockEquiv k ⟨a, 0⟩) ∈ B}

def maxStep {d p l : ℕ} (k : Fin p → Fin l) (z : Fin (totalLen k) → Lat d) : ℕ :=
  Finset.univ.sup fun u : Fin (totalLen k) => linfDist (z u) (z (cycPerm k u))

lemma linfDist_step_le_maxStep {d p l : ℕ} (k : Fin p → Fin l) (z : Fin (totalLen k) → Lat d)
    (a : Fin p) (m : Fin (k a).1) :
    linfDist (z (blockEquiv k ⟨a, ⟨m.1, by omega⟩⟩)) (z (blockEquiv k ⟨a, ⟨m.1 + 1, by omega⟩⟩)) ≤
      maxStep k z := by
  have h1 := Finset.le_sup (f := fun u : Fin (totalLen k) => linfDist (z u) (z (cycPerm k u)))
    (Finset.mem_univ (blockEquiv k ⟨a, ⟨m.1, by omega⟩⟩))
  rw [cycPerm_apply] at h1
  have hcyc : cycNext (Nat.succ_pos (k a).1) ⟨m.1, by omega⟩ = ⟨m.1 + 1, by omega⟩ :=
    Fin.ext (show (m.1 + 1) % ((k a).1 + 1) = m.1 + 1 from Nat.mod_eq_of_lt (Nat.add_lt_add_right m.2 1))
  rwa [hcyc] at h1

lemma sum_k_add_p_eq_totalLen {p l : ℕ} (k : Fin p → Fin l) :
    (∑ a : Fin p, (k a).1) + p = totalLen k := by
  unfold totalLen
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

lemma totalLen_ge_p {p l : ℕ} (k : Fin p → Fin l) : p ≤ totalLen k := by
  have := sum_k_add_p_eq_totalLen k; omega

lemma sum_k_eq_totalLen_sub {p l : ℕ} (k : Fin p → Fin l) :
    ∑ a : Fin p, (k a).1 = totalLen k - p := by
  have := sum_k_add_p_eq_totalLen k; omega

/-- Telescoping sum identity for step increments on `Fin (K + 1)`. -/
private lemma telescope_steps {K : ℕ} (f : Fin (K + 1) → ℤ) (j : Fin (K + 1)) :
    f 0 + ∑ m ∈ Finset.univ.filter (fun m : Fin K => m.1 < j.1),
      (f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩) = f j := by
  rcases j with ⟨jv, hjv⟩
  induction jv with
  | zero => simp
  | succ jv ih =>
    have hjv' : jv < K + 1 := by omega
    have hflt : Finset.univ.filter (fun m : Fin K => m.1 < jv + 1) =
        insert ⟨jv, by omega⟩ (Finset.univ.filter (fun m : Fin K => m.1 < jv)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hnot : (⟨jv, by omega⟩ : Fin K) ∉ Finset.univ.filter (fun m : Fin K => m.1 < jv) := by simp
    rw [hflt, Finset.sum_insert hnot]
    have hih := ih hjv'
    linarith

private lemma telescope_steps_between {K : ℕ} (f : Fin (K + 1) → ℤ) {j₁ j₂ : Fin (K + 1)} (hle : j₁.1 ≤ j₂.1) :
    f j₁ + ∑ m ∈ Finset.univ.filter (fun m : Fin K => j₁.1 ≤ m.1 ∧ m.1 < j₂.1),
      (f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩) = f j₂ := by
  have hdisj : Disjoint (Finset.univ.filter (fun m : Fin K => m.1 < j₁.1))
      (Finset.univ.filter (fun m : Fin K => j₁.1 ≤ m.1 ∧ m.1 < j₂.1)) := by
    rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
  have hunion : Finset.univ.filter (fun m : Fin K => m.1 < j₁.1) ∪
      Finset.univ.filter (fun m : Fin K => j₁.1 ≤ m.1 ∧ m.1 < j₂.1) =
      Finset.univ.filter (fun m : Fin K => m.1 < j₂.1) := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h1 := telescope_steps f j₁
  have h2 := telescope_steps f j₂
  rw [← hunion, Finset.sum_union hdisj] at h2
  linarith

/-- Constructive finite box `BoxZ B k L` covering `{z : Zall B k | maxStep k z.1 ≤ L}`. -/
def BoxZ {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l) (L : ℕ) : Finset (Zall B k) :=
  (Finset.univ : Finset ((Fin p → {x // x ∈ B}) × (∀ a : Fin p, Fin (k a).1 → {v // v ∈ linfBall d 0 L}))).image
    fun q =>
      ⟨fun u =>
        let s := (blockEquiv k).symm u
        fun i => (q.1 s.1).1 i +
          ∑ m ∈ Finset.univ.filter (fun m : Fin (k s.1).1 => m.1 < s.2.1), (q.2 s.1 m).1 i,
       fun a => by
        dsimp only
        rw [Equiv.symm_apply_apply]
        have heq : (fun i : Fin d => (q.1 a).1 i +
            ∑ m ∈ Finset.univ.filter (fun m : Fin (k a).1 => m.1 < (0 : Fin ((k a).1 + 1)).1), (q.2 a m).1 i) = (q.1 a).1 := by
          funext i; simp
        rw [heq]; exact (q.1 a).2⟩

lemma mem_BoxZ_of_maxStep_le {d p l : ℕ} {B : Finset (Lat d)} {k : Fin p → Fin l} {L : ℕ}
    {z : Zall B k} (hz : maxStep k z.1 ≤ L) : z ∈ BoxZ B k L := by
  unfold BoxZ; rw [Finset.mem_image]
  let x0 : Fin p → {x // x ∈ B} := fun a => ⟨z.1 (blockEquiv k ⟨a, 0⟩), z.2 a⟩
  let steps : ∀ a : Fin p, Fin (k a).1 → {v // v ∈ linfBall d 0 L} := fun a m =>
    ⟨fun i => z.1 (blockEquiv k ⟨a, ⟨m.1 + 1, by omega⟩⟩) i - z.1 (blockEquiv k ⟨a, ⟨m.1, by omega⟩⟩) i,
      sub_mem_linfBall_zero_iff.mpr ((linfDist_step_le_maxStep k z.1 a m).trans hz)⟩
  refine ⟨(x0, steps), Finset.mem_univ _, Subtype.ext (funext fun u => funext fun i => ?_)⟩
  dsimp only [x0, steps]
  have htel := telescope_steps (fun j : Fin ((k ((blockEquiv k).symm u).1).1 + 1) =>
    z.1 (blockEquiv k ⟨((blockEquiv k).symm u).1, j⟩) i) ((blockEquiv k).symm u).2
  simpa using htel

lemma card_BoxZ_le {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l) (L : ℕ) :
    (BoxZ B k L).card ≤ B.card ^ p * (2 * L + 1) ^ ((totalLen k - p) * d) := by
  unfold BoxZ
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  have h1 : (∏ _a : Fin p, Fintype.card {x // x ∈ B}) = B.card ^ p := by
    simp [Fintype.card_coe]
  have h2 : (∏ a : Fin p, Fintype.card (Fin (k a).1 → {v // v ∈ linfBall d 0 L})) =
      (2 * L + 1) ^ ((totalLen k - p) * d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_linfBall]
    have hpow : ∀ a : Fin p, ((2 * L + 1) ^ d) ^ (k a).1 = (2 * L + 1) ^ ((k a).1 * d) := fun a => by
      rw [← pow_mul]; congr 1; exact mul_comm _ _
    simp_rw [hpow, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, sum_k_eq_totalLen_sub]
  rw [h1, h2]

/-- Constructive finite covering for Case 2a (`a₁ = a₂`, `j₁.1 < j₂.1`). -/
def Close2aZ {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l) (L Rδ : ℕ)
    (a₁ : Fin p) (j₁ j₂ : Fin ((k a₁).1 + 1)) (hj : j₁.1 < j₂.1) : Finset (Zall B k) :=
  let s₀ : Σ a : Fin p, Fin (k a).1 := ⟨a₁, ⟨j₂.1 - 1, by omega⟩⟩
  (Finset.univ : Finset ((Fin p → {x // x ∈ B}) ×
      (∀ s : (Σ a : Fin p, Fin (k a).1), {v : Lat d // v ∈ if s = s₀ then linfBall d 0 Rδ else linfBall d 0 L}))).image
    fun q =>
      ⟨fun u =>
        let s := (blockEquiv k).symm u
        if ha : s.1 = a₁ then
          if hj2 : s.2.1 < j₂.1 then
            fun i => (q.1 a₁).1 i +
              ∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => m.1 < s.2.1), (q.2 ⟨a₁, m⟩).1 i
          else
            fun i => (q.1 a₁).1 i +
              (∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => m.1 < j₁.1), (q.2 ⟨a₁, m⟩).1 i) +
              (q.2 s₀).1 i +
              ∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => j₂.1 ≤ m.1 ∧ m.1 < s.2.1), (q.2 ⟨a₁, m⟩).1 i
        else
          fun i => (q.1 s.1).1 i +
            ∑ m ∈ Finset.univ.filter (fun m : Fin (k s.1).1 => m.1 < s.2.1), (q.2 ⟨s.1, m⟩).1 i,
       fun a => by
        dsimp only
        rw [Equiv.symm_apply_apply]
        by_cases ha : a = a₁
        · subst ha
          have hj0 : (0 : Fin ((k a).1 + 1)).1 < j₂.1 := by change 0 < j₂.1; omega
          simp only [↓reduceDIte, hj0]
          have heq : (fun i : Fin d => (q.1 a).1 i +
              ∑ m ∈ Finset.univ.filter (fun m : Fin (k a).1 => m.1 < (0 : Fin ((k a).1 + 1)).1), (q.2 ⟨a, m⟩).1 i) =
              (q.1 a).1 := by funext i; simp
          rw [heq]; exact (q.1 a).2
        · simp only [ha, ↓reduceDIte]
          have heq : (fun i : Fin d => (q.1 a).1 i +
              ∑ m ∈ Finset.univ.filter (fun m : Fin (k a).1 => m.1 < (0 : Fin ((k a).1 + 1)).1), (q.2 ⟨a, m⟩).1 i) =
              (q.1 a).1 := by funext i; simp
          rw [heq]; exact (q.1 a).2⟩

lemma mem_Close2aZ_of {d p l : ℕ} {B : Finset (Lat d)} {k : Fin p → Fin l} {L Rδ : ℕ}
    {a₁ : Fin p} {j₁ j₂ : Fin ((k a₁).1 + 1)} (hj : j₁.1 < j₂.1)
    {z : Zall B k} (hL : maxStep k z.1 ≤ L)
    (hclose : linfDist (z.1 (blockEquiv k ⟨a₁, j₁⟩)) (z.1 (blockEquiv k ⟨a₁, j₂⟩)) ≤ Rδ) :
    z ∈ Close2aZ B k L Rδ a₁ j₁ j₂ hj := by
  unfold Close2aZ; rw [Finset.mem_image]
  let s₀ : Σ a : Fin p, Fin (k a).1 := ⟨a₁, ⟨j₂.1 - 1, by omega⟩⟩
  let x0 : Fin p → {x // x ∈ B} := fun a => ⟨z.1 (blockEquiv k ⟨a, 0⟩), z.2 a⟩
  let steps : ∀ s : (Σ a : Fin p, Fin (k a).1), {v : Lat d // v ∈ if s = s₀ then linfBall d 0 Rδ else linfBall d 0 L} :=
    fun s =>
      if hs : s = s₀ then
        ⟨fun i => z.1 (blockEquiv k ⟨a₁, j₂⟩) i - z.1 (blockEquiv k ⟨a₁, j₁⟩) i,
          by simp only [hs, ↓reduceIte]; exact sub_mem_linfBall_zero_iff.mpr hclose⟩
      else
        ⟨fun i => z.1 (blockEquiv k ⟨s.1, ⟨s.2.1 + 1, by omega⟩⟩) i - z.1 (blockEquiv k ⟨s.1, ⟨s.2.1, by omega⟩⟩) i,
          by simp only [hs, ↓reduceIte]; exact sub_mem_linfBall_zero_iff.mpr ((linfDist_step_le_maxStep k z.1 s.1 s.2).trans hL)⟩
  refine ⟨(x0, steps), Finset.mem_univ _, Subtype.ext (funext fun u => funext fun i => ?_)⟩
  dsimp only
  set s := (blockEquiv k).symm u with hs_def
  have hu_eq : u = blockEquiv k s := by rw [hs_def, Equiv.apply_symm_apply]
  have hsteps_ne : ∀ (a : Fin p) (m : Fin (k a).1), (⟨a, m⟩ : Σ a : Fin p, Fin (k a).1) ≠ s₀ →
      (steps ⟨a, m⟩).1 i = z.1 (blockEquiv k ⟨a, ⟨m.1 + 1, by omega⟩⟩) i - z.1 (blockEquiv k ⟨a, ⟨m.1, by omega⟩⟩) i :=
    fun a m hne => by dsimp only [steps]; simp only [hne, ↓reduceDIte]
  have hsteps_s0 : (steps s₀).1 i = z.1 (blockEquiv k ⟨a₁, j₂⟩) i - z.1 (blockEquiv k ⟨a₁, j₁⟩) i := by
    dsimp only [steps]; simp only [↓reduceDIte]
  by_cases ha : s.1 = a₁
  · simp only [ha, ↓reduceDIte]
    have hse : s = ⟨a₁, ha ▸ s.2⟩ := by rcases s with ⟨a, j⟩; dsimp only at ha; subst ha; rfl
    by_cases hj2 : s.2.1 < j₂.1
    · simp only [hj2, ↓reduceDIte]
      have hcongr : (∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => m.1 < s.2.1), (steps ⟨a₁, m⟩).1 i) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => m.1 < (ha ▸ s.2 : Fin ((k a₁).1 + 1)).1),
            (z.1 (blockEquiv k ⟨a₁, ⟨m.1 + 1, by omega⟩⟩) i - z.1 (blockEquiv k ⟨a₁, ⟨m.1, by omega⟩⟩) i) := by
        have hv : (ha ▸ s.2 : Fin ((k a₁).1 + 1)).1 = s.2.1 := by rcases s with ⟨a, j⟩; dsimp only at ha; subst ha; rfl
        rw [hv]
        refine Finset.sum_congr rfl fun m hm => hsteps_ne a₁ m ?_
        intro heq
        have hm_eq : m.1 = j₂.1 - 1 := by
          have := congrArg (fun t : Σ a : Fin p, Fin (k a).1 => t.2.1) heq; exact this
        have hm_lt := (Finset.mem_filter.mp hm).2
        omega
      rw [hcongr]
      have htel := telescope_steps (fun j : Fin ((k a₁).1 + 1) => z.1 (blockEquiv k ⟨a₁, j⟩) i) (ha ▸ s.2)
      have hz_rhs : z.1 u i = z.1 (blockEquiv k ⟨a₁, ha ▸ s.2⟩) i := by conv_lhs => rw [hu_eq, hse]
      rw [hz_rhs]; exact htel
    · simp only [hj2, ↓reduceDIte]
      have hcongr1 : (∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => m.1 < j₁.1), (steps ⟨a₁, m⟩).1 i) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => m.1 < j₁.1),
            (z.1 (blockEquiv k ⟨a₁, ⟨m.1 + 1, by omega⟩⟩) i - z.1 (blockEquiv k ⟨a₁, ⟨m.1, by omega⟩⟩) i) :=
        Finset.sum_congr rfl fun m hm => hsteps_ne a₁ m (fun heq => by
          have hm_eq : m.1 = j₂.1 - 1 := congrArg (fun t : Σ a : Fin p, Fin (k a).1 => t.2.1) heq
          have hm_lt := (Finset.mem_filter.mp hm).2; omega)
      have hv : (ha ▸ s.2 : Fin ((k a₁).1 + 1)).1 = s.2.1 := by rcases s with ⟨a, j⟩; dsimp only at ha; subst ha; rfl
      have hcongr2 : (∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => j₂.1 ≤ m.1 ∧ m.1 < s.2.1), (steps ⟨a₁, m⟩).1 i) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => j₂.1 ≤ m.1 ∧ m.1 < (ha ▸ s.2 : Fin ((k a₁).1 + 1)).1),
            (z.1 (blockEquiv k ⟨a₁, ⟨m.1 + 1, by omega⟩⟩) i - z.1 (blockEquiv k ⟨a₁, ⟨m.1, by omega⟩⟩) i) := by
        rw [hv]
        refine Finset.sum_congr rfl fun m hm => hsteps_ne a₁ m (fun heq => by
          have hm_eq : m.1 = j₂.1 - 1 := congrArg (fun t : Σ a : Fin p, Fin (k a).1 => t.2.1) heq
          have hm_ge := (Finset.mem_filter.mp hm).2.1; omega)
      rw [hcongr1, hcongr2, hsteps_s0]
      have htel1 := telescope_steps (fun j : Fin ((k a₁).1 + 1) => z.1 (blockEquiv k ⟨a₁, j⟩) i) j₁
      have htel2 := telescope_steps_between (fun j : Fin ((k a₁).1 + 1) => z.1 (blockEquiv k ⟨a₁, j⟩) i)
        (j₁ := j₂) (j₂ := ha ▸ s.2) (by rw [hv]; omega)
      have hz_rhs : z.1 u i = z.1 (blockEquiv k ⟨a₁, ha ▸ s.2⟩) i := by conv_lhs => rw [hu_eq, hse]
      rw [hz_rhs]; dsimp only [x0]; linarith
  · simp only [ha, ↓reduceDIte]
    have hcongr : (∑ m ∈ Finset.univ.filter (fun m : Fin (k s.1).1 => m.1 < s.2.1), (steps ⟨s.1, m⟩).1 i) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (k s.1).1 => m.1 < s.2.1),
          (z.1 (blockEquiv k ⟨s.1, ⟨m.1 + 1, by omega⟩⟩) i - z.1 (blockEquiv k ⟨s.1, ⟨m.1, by omega⟩⟩) i) :=
      Finset.sum_congr rfl fun m _ => hsteps_ne s.1 m (fun heq => ha (congrArg Sigma.fst heq))
    rw [hcongr]
    have htel := telescope_steps (fun j : Fin ((k s.1).1 + 1) => z.1 (blockEquiv k ⟨s.1, j⟩) i) s.2
    have hz_rhs : z.1 u i = z.1 (blockEquiv k ⟨s.1, s.2⟩) i := by rw [hu_eq]
    rw [hz_rhs]; exact htel

lemma card_Close2aZ_le {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l) (L Rδ : ℕ)
    (a₁ : Fin p) (j₁ j₂ : Fin ((k a₁).1 + 1)) (hj : j₁.1 < j₂.1) :
    (Close2aZ B k L Rδ a₁ j₁ j₂ hj).card ≤
      B.card ^ p * (2 * Rδ + 1) ^ d * (2 * L + 1) ^ ((totalLen k - p - 1) * d) := by
  unfold Close2aZ
  refine Finset.card_image_le.trans ?_
  let s₀ : Σ a : Fin p, Fin (k a).1 := ⟨a₁, ⟨j₂.1 - 1, by omega⟩⟩
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  have h1 : (∏ _a : Fin p, Fintype.card {x // x ∈ B}) = B.card ^ p := by simp [Fintype.card_coe]
  have hcard_sig : Fintype.card (Σ a : Fin p, Fin (k a).1) = totalLen k - p := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_k_eq_totalLen_sub k
  have h2 : (∏ s : (Σ a : Fin p, Fin (k a).1),
      Fintype.card {v : Lat d // v ∈ if s = s₀ then linfBall d 0 Rδ else linfBall d 0 L}) =
      (2 * Rδ + 1) ^ d * (2 * L + 1) ^ ((totalLen k - p - 1) * d) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
    have hs0 : Fintype.card {v : Lat d // v ∈ if s₀ = s₀ then linfBall d 0 Rδ else linfBall d 0 L} = (2 * Rδ + 1) ^ d := by
      simp [Fintype.card_coe, card_linfBall]
    have hrest : (∏ s ∈ Finset.univ.erase s₀,
        Fintype.card {v : Lat d // v ∈ if s = s₀ then linfBall d 0 Rδ else linfBall d 0 L}) =
        (2 * L + 1) ^ ((totalLen k - p - 1) * d) := by
      have hterm : ∀ s ∈ Finset.univ.erase s₀,
          Fintype.card {v : Lat d // v ∈ if s = s₀ then linfBall d 0 Rδ else linfBall d 0 L} = (2 * L + 1) ^ d :=
        fun s hs => by simp [(Finset.mem_erase.mp hs).1, Fintype.card_coe, card_linfBall]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hcard_sig, ← pow_mul]; congr 1; exact mul_comm _ _
    rw [hs0, hrest]
  rw [h1, h2]; ring_nf; exact le_rfl

/-- Constructive finite covering for Case 2b (`a₁ ≠ a₂`). -/
def Close2bZ {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l) (L Rδ : ℕ)
    (a₁ a₂ : Fin p) (ha : a₁ ≠ a₂) (j₁ : Fin ((k a₁).1 + 1)) (j₂ : Fin ((k a₂).1 + 1)) :
    Finset (Fin (totalLen k) → Lat d) :=
  (Finset.univ : Finset (({a : Fin p // a ≠ a₂} → {x // x ∈ B}) ×
      {v : Lat d // v ∈ linfBall d 0 Rδ} ×
      (∀ a : Fin p, Fin (k a).1 → {v : Lat d // v ∈ linfBall d 0 L}))).image
    fun q u =>
      let s := (blockEquiv k).symm u
      if hs2 : s.1 = a₂ then
        let anchor : Lat d := fun i =>
          (q.1 ⟨a₁, ha⟩).1 i +
            (∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => m.1 < j₁.1), (q.2.2 a₁ m).1 i) +
            q.2.1.1 i
        if j₂.1 ≤ s.2.1 then
          fun i => anchor i +
            ∑ m ∈ Finset.univ.filter (fun m : Fin (k a₂).1 => j₂.1 ≤ m.1 ∧ m.1 < s.2.1), (q.2.2 a₂ m).1 i
        else
          fun i => anchor i -
            ∑ m ∈ Finset.univ.filter (fun m : Fin (k a₂).1 => s.2.1 ≤ m.1 ∧ m.1 < j₂.1), (q.2.2 a₂ m).1 i
      else
        fun i => (q.1 ⟨s.1, hs2⟩).1 i +
          ∑ m ∈ Finset.univ.filter (fun m : Fin (k s.1).1 => m.1 < s.2.1), (q.2.2 s.1 m).1 i

lemma mem_Close2bZ_of {d p l : ℕ} {B : Finset (Lat d)} {k : Fin p → Fin l} {L Rδ : ℕ}
    {a₁ a₂ : Fin p} (ha : a₁ ≠ a₂) {j₁ : Fin ((k a₁).1 + 1)} {j₂ : Fin ((k a₂).1 + 1)}
    {z : Zall B k} (hL : maxStep k z.1 ≤ L)
    (hclose : linfDist (z.1 (blockEquiv k ⟨a₁, j₁⟩)) (z.1 (blockEquiv k ⟨a₂, j₂⟩)) ≤ Rδ) :
    z.1 ∈ Close2bZ B k L Rδ a₁ a₂ ha j₁ j₂ := by
  unfold Close2bZ; rw [Finset.mem_image]
  let x0 : {a : Fin p // a ≠ a₂} → {x // x ∈ B} := fun a => ⟨z.1 (blockEquiv k ⟨a.1, 0⟩), z.2 a.1⟩
  let δv : {v : Lat d // v ∈ linfBall d 0 Rδ} :=
    ⟨fun i => z.1 (blockEquiv k ⟨a₂, j₂⟩) i - z.1 (blockEquiv k ⟨a₁, j₁⟩) i,
      sub_mem_linfBall_zero_iff.mpr hclose⟩
  let steps : ∀ a : Fin p, Fin (k a).1 → {v : Lat d // v ∈ linfBall d 0 L} := fun a m =>
    ⟨fun i => z.1 (blockEquiv k ⟨a, ⟨m.1 + 1, by omega⟩⟩) i - z.1 (blockEquiv k ⟨a, ⟨m.1, by omega⟩⟩) i,
      sub_mem_linfBall_zero_iff.mpr ((linfDist_step_le_maxStep k z.1 a m).trans hL)⟩
  refine ⟨(x0, δv, steps), Finset.mem_univ _, funext fun u => funext fun i => ?_⟩
  set s := (blockEquiv k).symm u with hs_def
  have hu_eq : u = blockEquiv k s := by rw [hs_def, Equiv.apply_symm_apply]
  by_cases hs2 : s.1 = a₂
  · simp only [hs2, ↓reduceDIte]
    have hse : s = ⟨a₂, hs2 ▸ s.2⟩ := by rcases s with ⟨a, j⟩; dsimp only at hs2; subst hs2; rfl
    have hv : (hs2 ▸ s.2 : Fin ((k a₂).1 + 1)).1 = s.2.1 := by rcases s with ⟨a, j⟩; dsimp only at hs2; subst hs2; rfl
    have hanc : (x0 ⟨a₁, ha⟩).1 i +
        (∑ m ∈ Finset.univ.filter (fun m : Fin (k a₁).1 => m.1 < j₁.1), (steps a₁ m).1 i) + δv.1 i =
        z.1 (blockEquiv k ⟨a₂, j₂⟩) i := by
      have htel1 := telescope_steps (fun j : Fin ((k a₁).1 + 1) => z.1 (blockEquiv k ⟨a₁, j⟩) i) j₁
      dsimp only [x0, steps, δv]; linarith
    by_cases hj2 : j₂.1 ≤ s.2.1
    · simp only [hj2, ↓reduceIte]
      rw [hanc]
      have htel2 := telescope_steps_between (fun j : Fin ((k a₂).1 + 1) => z.1 (blockEquiv k ⟨a₂, j⟩) i)
        (j₁ := j₂) (j₂ := hs2 ▸ s.2) (by rw [hv]; exact hj2)
      have hz_rhs : z.1 u i = z.1 (blockEquiv k ⟨a₂, hs2 ▸ s.2⟩) i := by conv_lhs => rw [hu_eq, hse]
      rw [hz_rhs]; dsimp only [steps]; rw [← hv]; exact htel2
    · simp only [hj2, ↓reduceIte]
      rw [hanc]
      have htel2 := telescope_steps_between (fun j : Fin ((k a₂).1 + 1) => z.1 (blockEquiv k ⟨a₂, j⟩) i)
        (j₁ := hs2 ▸ s.2) (j₂ := j₂) (by rw [hv]; omega)
      have hz_rhs : z.1 u i = z.1 (blockEquiv k ⟨a₂, hs2 ▸ s.2⟩) i := by conv_lhs => rw [hu_eq, hse]
      rw [hz_rhs]; dsimp only [steps]; rw [← hv]; linarith
  · simp only [hs2, ↓reduceDIte]
    have htel := telescope_steps (fun j : Fin ((k s.1).1 + 1) => z.1 (blockEquiv k ⟨s.1, j⟩) i) s.2
    have hz_rhs : z.1 u i = z.1 (blockEquiv k ⟨s.1, s.2⟩) i := by rw [hu_eq]
    rw [hz_rhs]; exact htel

lemma card_Close2bZ_le {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l) (L Rδ : ℕ)
    (a₁ a₂ : Fin p) (ha : a₁ ≠ a₂) (j₁ : Fin ((k a₁).1 + 1)) (j₂ : Fin ((k a₂).1 + 1)) :
    (Close2bZ B k L Rδ a₁ a₂ ha j₁ j₂).card ≤
      B.card ^ (p - 1) * (2 * Rδ + 1) ^ d * (2 * L + 1) ^ ((totalLen k - p) * d) := by
  unfold Close2bZ
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  have h1 : (∏ _a : {a : Fin p // a ≠ a₂}, Fintype.card {x // x ∈ B}) = B.card ^ (p - 1) := by
    simp only [Fintype.card_coe, Finset.prod_const, Finset.card_univ]
    congr 1
    have hcard_ne : Fintype.card {a : Fin p // a ≠ a₂} = p - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact hcard_ne
  have h2 : Fintype.card {v : Lat d // v ∈ linfBall d 0 Rδ} = (2 * Rδ + 1) ^ d := by
    simp [Fintype.card_coe, card_linfBall]
  have h3 : (∏ a : Fin p, Fintype.card (Fin (k a).1 → {v : Lat d // v ∈ linfBall d 0 L})) =
      (2 * L + 1) ^ ((totalLen k - p) * d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_linfBall]
    have hpow : ∀ a : Fin p, ((2 * L + 1) ^ d) ^ (k a).1 = (2 * L + 1) ^ ((k a).1 * d) := fun a => by
      rw [← pow_mul]; congr 1; exact mul_comm _ _
    simp_rw [hpow, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, sum_k_eq_totalLen_sub]
  rw [h1, h2, h3]; ring_nf; exact le_rfl

/-! ## Section 2: Shell series summability & `r`-particle RW heat bound -/

lemma summable_poly_exp_quarter (M : ℕ) :
    Summable (fun s : ℕ => ((s + 1 : ℕ) : ℝ) ^ M * Real.exp (-((s : ℝ) / 4))) := by
  let C : ℝ := (2 : ℝ) ^ M * (4 : ℝ) ^ (M + 2) * ((M + 2).factorial : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hdom : Summable (fun s : ℕ => C * ((s : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left C
  have hle : ∀ s : ℕ, 1 ≤ s →
      ((s + 1 : ℕ) : ℝ) ^ M * Real.exp (-((s : ℝ) / 4)) ≤ C * ((s : ℝ) ^ (2 : ℝ))⁻¹ := by
    intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac : ((s : ℝ) / 4) ^ (M + 2) / ((M + 2).factorial : ℝ) ≤ Real.exp ((s : ℝ) / 4) :=
      Real.pow_div_factorial_le_exp ((s : ℝ) / 4) (by positivity) (M + 2)
    have hexp : Real.exp (-((s : ℝ) / 4)) ≤
        (4 : ℝ) ^ (M + 2) * ((M + 2).factorial : ℝ) / (s : ℝ) ^ (M + 2) := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hs_pos (M + 2))]
      have h1 : (s : ℝ) ^ (M + 2) / ((4 : ℝ) ^ (M + 2) * ((M + 2).factorial : ℝ)) ≤ Real.exp ((s : ℝ) / 4) := by
        simpa [div_pow, div_div] using hfac
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (M + 2) * ((M + 2).factorial : ℝ))).mp h1
      rw [inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
    have hpoly : ((s + 1 : ℕ) : ℝ) ^ M ≤ (2 : ℝ) ^ M * (s : ℝ) ^ M := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith [show (1 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs]) M
    calc ((s + 1 : ℕ) : ℝ) ^ M * Real.exp (-((s : ℝ) / 4))
        ≤ ((2 : ℝ) ^ M * (s : ℝ) ^ M) * ((4 : ℝ) ^ (M + 2) * ((M + 2).factorial : ℝ) / (s : ℝ) ^ (M + 2)) :=
          mul_le_mul hpoly hexp (Real.exp_nonneg _) (by positivity)
      _ = C * ((s : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          dsimp only [C]; rw [pow_add]; field_simp [hs_pos.ne']; ring
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).mpr hdom).of_nonneg_of_le (fun _ => by positivity) fun s => hle (s + 1) (by omega)

lemma exists_tail_poly_exp_lt (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℕ, 1 ≤ A ∧
      (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ M * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) ≤ η := by
  let f : ℕ → ℝ := fun s => ((s + 1 : ℕ) : ℝ) ^ M * Real.exp (-((s : ℝ) / 4))
  have hs : Summable f := summable_poly_exp_quarter M
  have htend : Filter.Tendsto (fun A : ℕ => ∑ s ∈ Finset.range A, f s) Filter.atTop (nhds (∑' s, f s)) :=
    hs.hasSum.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun A : ℕ => (∑' s, f s) - ∑ s ∈ Finset.range A, f s) Filter.atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' s, f s)).sub htend
  have hev := (Metric.tendsto_atTop.mp hsub) η hη
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have h1 := hN (max N 1) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero] at h1
  have hsplit := hs.sum_add_tsum_nat_add (max N 1)
  have hnn : 0 ≤ ∑' s : ℕ, f (s + max N 1) := tsum_nonneg fun _ => by dsimp only [f]; positivity
  have heq : (∑' s, f s) - ∑ s ∈ Finset.range (max N 1), f s = ∑' s : ℕ, f (s + max N 1) := by linarith
  rw [heq, abs_of_nonneg hnn] at h1
  exact h1.le

/-- `r`-particle independent-RW `(24a)` and `(24b)` heat bounds on `Fin r → Lat d` (no injectivity needed!). -/
lemma rw_multi_heat_bound (d r : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {β : ℝ}, 1 ≤ β → ∀ (R : RWData d) (x y : Fin r → Lat d),
        ((Measure.pi (fun _ : Fin r => R.ν)) (End_rw R β x y)).toReal ≤
          C₁ * β ^ (-(((r * d : ℕ) : ℝ) / 2)) ∧
        ((Measure.pi (fun _ : Fin r => R.ν)) (End_rw R β x y)).toReal ≤
          C₂ * β ^ (-(((r * d : ℕ) : ℝ) / 2)) *
            Real.exp (-((Finset.univ.sup fun u : Fin r => linfDist (x u) (y u) : ℕ) : ℝ) / (2 * Real.sqrt β)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hrw⟩ := rw_heat_bound d hd
  refine ⟨c₁ ^ r, c₁ ^ (r - 1) * c₂, by positivity, by positivity, fun {β} hβ R x y => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hpi : ((Measure.pi (fun _ : Fin r => R.ν)) (End_rw R β x y)).toReal =
      ∏ u : Fin r, (R.ν {ξ | rwPos R (x u) ξ β = y u}).toReal := by
    have hrect : End_rw R β x y = Set.univ.pi (fun u : Fin r => {ξ | rwPos R (x u) ξ β = y u}) := by
      ext ξ; simp [End_rw, Set.mem_pi]
    rw [hrect, Measure.pi_pi, ENNReal.toReal_prod]
  rw [hpi]
  have h1u : ∀ u : Fin r, (R.ν {ξ | rwPos R (x u) ξ β = y u}).toReal ≤ c₁ * β ^ (-((d : ℝ) / 2)) := fun u => by
    have h := (hrw R (x u) (y u) hβ0).1
    have hpow : (1 + β) ^ (-((d : ℝ) / 2)) ≤ β ^ (-((d : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos hβ0 (by linarith) (neg_nonpos.mpr (by positivity))
    exact h.trans (mul_le_mul_of_nonneg_left hpow hc₁.le)
  have hpow_r : (β ^ (-((d : ℝ) / 2))) ^ r = β ^ (-(((r * d : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_natCast (β ^ (-((d : ℝ) / 2))) r, ← Real.rpow_mul hβ0.le]
    congr 1; push_cast; ring
  constructor
  · calc ∏ u : Fin r, (R.ν {ξ | rwPos R (x u) ξ β = y u}).toReal
        ≤ ∏ _u : Fin r, (c₁ * β ^ (-((d : ℝ) / 2))) :=
          prod_le_prod_nonneg (fun _ _ => ENNReal.toReal_nonneg) (fun u _ => h1u u)
      _ = (c₁ * β ^ (-((d : ℝ) / 2))) ^ r := by simp
      _ = c₁ ^ r * β ^ (-(((r * d : ℕ) : ℝ) / 2)) := by rw [mul_pow, hpow_r]
  · have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin r)) hne
      (fun u : Fin r => linfDist (x u) (y u))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
    have h2u : (R.ν {ξ | rwPos R (x u₀) ξ β = y u₀}).toReal ≤
        c₂ * β ^ (-((d : ℝ) / 2)) *
          Real.exp (-((Finset.univ.sup fun u : Fin r => linfDist (x u) (y u) : ℕ) : ℝ) / (2 * Real.sqrt β)) := by
      have h := (hrw R (x u₀) (y u₀) hβ0).2 hβ
      rwa [hu₀]
    have hrest : (∏ u ∈ Finset.univ.erase u₀, (R.ν {ξ | rwPos R (x u) ξ β = y u}).toReal) ≤
        (c₁ * β ^ (-((d : ℝ) / 2))) ^ (r - 1) := by
      calc ∏ u ∈ Finset.univ.erase u₀, (R.ν {ξ | rwPos R (x u) ξ β = y u}).toReal
          ≤ ∏ _u ∈ Finset.univ.erase u₀, (c₁ * β ^ (-((d : ℝ) / 2))) :=
            prod_le_prod_nonneg (fun _ _ => ENNReal.toReal_nonneg) (fun u _ => h1u u)
        _ = (c₁ * β ^ (-((d : ℝ) / 2))) ^ (r - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    calc _ ≤ (c₂ * β ^ (-((d : ℝ) / 2)) *
              Real.exp (-((Finset.univ.sup fun u : Fin r => linfDist (x u) (y u) : ℕ) : ℝ) / (2 * Real.sqrt β))) *
            (c₁ * β ^ (-((d : ℝ) / 2))) ^ (r - 1) :=
          mul_le_mul h2u hrest (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity)
      _ = c₁ ^ (r - 1) * c₂ * (β ^ (-((d : ℝ) / 2))) ^ r *
            Real.exp (-((Finset.univ.sup fun u : Fin r => linfDist (x u) (y u) : ℕ) : ℝ) / (2 * Real.sqrt β)) := by
          rw [mul_pow, show (β ^ (-((d : ℝ) / 2))) ^ r = β ^ (-((d : ℝ) / 2)) * (β ^ (-((d : ℝ) / 2))) ^ (r - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hr]]
          ring
      _ = _ := by rw [hpow_r]

/-! ## Section 3: Pointwise color-sum bounds & unified 3-regime bound -/

/-- Pointwise color-summed difference bound at a single `z : Zall B k` (general and separated). -/
private lemma pointwise_color_diff_bounds {d m p l : ℕ} {β : ℝ} (hβ : 0 < β)
    (I : InterchangeData d β) (R : RWData d) (B : Finset (Lat d)) (k : Fin p → Fin l)
    (D : Fin m → Set (ℕ × (ℚ → Lat d))) (hDm : ∀ i, MeasurableSet (D i))
    (hDdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (w : (Fin (totalLen k) → Lat d) → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (z : Zall B k) :
    let r := totalLen k
    let τ := cycPerm k
    let νr := Measure.pi (fun _ : Fin r => R.ν)
    let diff (c : Fin p → Fin m) : ℝ :=
      w z.1 * ((if Function.Injective z.1
          then (I.μ (End_int I z.1 (fun u => z.1 (τ u)) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal else 0) -
        (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal)
    (∑ c : Fin p → Fin m, |diff c|) ≤
      (if Function.Injective z.1 then (I.μ (End_int I z.1 (fun u => z.1 (τ u)))).toReal else 0) +
      (νr (End_rw R β z.1 (fun u => z.1 (τ u)))).toReal ∧
    ((∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (z.1 u) (z.1 v)) →
      (∑ c : Fin p → Fin m, |diff c|) ≤
        (I.μ ((Good_int I z.1)ᶜ ∩ End_int I z.1 (fun u => z.1 (τ u)))).toReal +
        (νr ((Good_rw R β z.1)ᶜ ∩ End_rw R β z.1 (fun u => z.1 (τ u)))).toReal) := by
  intro r τ νr diff
  have hdisj_col := pairwiseDisjoint_colorEvent hDdisj k
  have hmeas_col : ∀ c : Fin p → Fin m, MeasurableSet (colorEvent D k c) := fun c => measurableSet_colorEvent hDm k c
  have hsum_int : ∀ (S : Set I.Ω), MeasurableSet S →
      (∑ c : Fin p → Fin m, (I.μ (S ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal) ≤ (I.μ S).toReal := fun S hS => by
    have hdj : (↑(Finset.univ : Finset (Fin p → Fin m)) : Set (Fin p → Fin m)).PairwiseDisjoint
        (fun c => S ∩ (pathX I z.1) ⁻¹' colorEvent D k c) := fun c1 _ c2 _ hne =>
      ((hdisj_col (Set.mem_univ c1) (Set.mem_univ c2) hne).preimage (pathX I z.1)).mono Set.inter_subset_right Set.inter_subset_right
    rw [← measure_toReal_biUnion_finset hdj (fun c _ => hS.inter ((measurable_pathX I z.1) (hmeas_col c)))]
    exact ENNReal.toReal_mono (measure_ne_top I.μ S) (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left))
  have hsum_rw : ∀ (S : Set (Fin r → R.Ξ)), MeasurableSet S →
      (∑ c : Fin p → Fin m, (νr (S ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal) ≤ (νr S).toReal := fun S hS => by
    have hdj : (↑(Finset.univ : Finset (Fin p → Fin m)) : Set (Fin p → Fin m)).PairwiseDisjoint
        (fun c => S ∩ (pathY R β z.1) ⁻¹' colorEvent D k c) := fun c1 _ c2 _ hne =>
      ((hdisj_col (Set.mem_univ c1) (Set.mem_univ c2) hne).preimage (pathY R β z.1)).mono Set.inter_subset_right Set.inter_subset_right
    rw [← measure_toReal_biUnion_finset hdj (fun c _ => hS.inter ((measurable_pathY R β z.1) (hmeas_col c)))]
    exact ENNReal.toReal_mono (measure_ne_top νr S) (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left))
  constructor
  · calc ∑ c : Fin p → Fin m, |diff c|
        ≤ ∑ c : Fin p → Fin m,
            ((if Function.Injective z.1 then (I.μ (End_int I z.1 (fun u => z.1 (τ u)) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal else 0) +
             (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal) := by
          refine Finset.sum_le_sum fun c _ => ?_
          dsimp only [diff]
          rw [abs_mul, abs_of_nonneg (hw z.1).1]
          have h1 : |(if Function.Injective z.1 then (I.μ (End_int I z.1 (fun u => z.1 (τ u)) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal else 0) -
              (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal| ≤
              (if Function.Injective z.1 then (I.μ (End_int I z.1 (fun u => z.1 (τ u)) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal else 0) +
              (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal := by
            have ha : 0 ≤ if Function.Injective z.1 then (I.μ (End_int I z.1 (fun u => z.1 (τ u)) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal else 0 := by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
            have hb : 0 ≤ (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal := ENNReal.toReal_nonneg
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          calc w z.1 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hw z.1).2 (abs_nonneg _)
            _ = _ := one_mul _
            _ ≤ _ := h1
      _ = (if Function.Injective z.1 then ∑ c : Fin p → Fin m, (I.μ (End_int I z.1 (fun u => z.1 (τ u)) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal else 0) +
          ∑ c : Fin p → Fin m, (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal := by
          rw [Finset.sum_add_distrib]; congr 1; split_ifs <;> simp
      _ ≤ _ := add_le_add (by split_ifs <;> [exact hsum_int _ (measurableSet_End_int I _ _); exact le_rfl])
            (hsum_rw _ (measurableSet_End_rw R β _ _))
  · intro hsep
    have hinj : Function.Injective z.1 := fun u v heq => by
      by_contra hne; have h2 := hsep u v hne; rw [heq, l1Dist_self] at h2; omega
    let zXr : Xr d r := ⟨z.1, hinj⟩
    have hterm_c : ∀ c : Fin p → Fin m,
        |diff c| ≤
          (I.μ (((Good_int I z.1)ᶜ ∩ End_int I z.1 (fun u => z.1 (τ u))) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal +
          (νr (((Good_rw R β z.1)ᶜ ∩ End_rw R β z.1 (fun u => z.1 (τ u))) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal := fun c => by
      let Ec : Set (Fin r → ℚ → Lat d) := {g | (∀ u : Fin r, g u 1 = z.1 (τ u)) ∧ g ∈ colorEvent D k c}
      have hEc_meas : MeasurableSet Ec := by
        have h1 : {g : Fin r → ℚ → Lat d | ∀ u : Fin r, g u 1 = z.1 (τ u)} =
            ⋂ u : Fin r, (fun g : Fin r → ℚ → Lat d => g u 1) ⁻¹' {z.1 (τ u)} := by ext g; simp
        exact (h1 ▸ MeasurableSet.iInter fun u =>
          ((measurable_pi_apply (1 : ℚ)).comp (measurable_pi_apply u)) MeasurableSet.of_discrete).inter (hmeas_col c)
      have hpreX : (pathX I z.1) ⁻¹' Ec = End_int I z.1 (fun u => z.1 (τ u)) ∩ (pathX I z.1) ⁻¹' colorEvent D k c := by
        ext ω
        change ((∀ u : Fin r, pathX I z.1 ω u 1 = z.1 (τ u)) ∧ pathX I z.1 ω ∈ colorEvent D k c) ↔
          ((∀ u : Fin r, I.π β ω (z.1 u) = z.1 (τ u)) ∧ pathX I z.1 ω ∈ colorEvent D k c)
        have h1 : ∀ u : Fin r, pathX I z.1 ω u 1 = I.π β ω (z.1 u) := fun u => by
          unfold pathX; rw [clamp01_eq_self (by norm_num) le_rfl, Rat.cast_one, one_mul]
        simp_rw [h1]
      have hpreY : (pathY R β z.1) ⁻¹' Ec = End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c := by
        ext ξ
        change ((∀ u : Fin r, pathY R β z.1 ξ u 1 = z.1 (τ u)) ∧ pathY R β z.1 ξ ∈ colorEvent D k c) ↔
          ((∀ u : Fin r, rwPos R (z.1 u) (ξ u) β = z.1 (τ u)) ∧ pathY R β z.1 ξ ∈ colorEvent D k c)
        have h1 : ∀ u : Fin r, pathY R β z.1 ξ u 1 = rwPos R (z.1 u) (ξ u) β := fun u => by
          unfold pathY; rw [clamp01_eq_self (by norm_num) le_rfl, Rat.cast_one, one_mul]
        simp_rw [h1]
      have hgood_eq := good_event_law_eq hβ I R zXr hsep hEc_meas
      have hsplitX : (I.μ ((pathX I z.1) ⁻¹' Ec)).toReal =
          (I.μ (Good_int I z.1 ∩ (pathX I z.1) ⁻¹' Ec)).toReal +
          (I.μ ((Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec)).toReal := by
        have hu : (pathX I z.1) ⁻¹' Ec =
            (Good_int I z.1 ∩ (pathX I z.1) ⁻¹' Ec) ∪ ((Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec) := by
          ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
        have hd : Disjoint (Good_int I z.1 ∩ (pathX I z.1) ⁻¹' Ec) ((Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec) :=
          Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
        conv_lhs => rw [hu]
        rw [measure_union hd (((measurableSet_Good_int I z.1).compl).inter ((measurable_pathX I z.1) hEc_meas)),
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hsplitY : (νr ((pathY R β z.1) ⁻¹' Ec)).toReal =
          (νr (Good_rw R β z.1 ∩ (pathY R β z.1) ⁻¹' Ec)).toReal +
          (νr ((Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec)).toReal := by
        have hu : (pathY R β z.1) ⁻¹' Ec =
            (Good_rw R β z.1 ∩ (pathY R β z.1) ⁻¹' Ec) ∪ ((Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec) := by
          ext ξ; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
        have hd : Disjoint (Good_rw R β z.1 ∩ (pathY R β z.1) ⁻¹' Ec) ((Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec) :=
          Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
        conv_lhs => rw [hu]
        rw [measure_union hd (((measurableSet_Good_rw R β z.1).compl).inter ((measurable_pathY R β z.1) hEc_meas)),
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      dsimp only [diff]
      simp only [hinj, ↓reduceIte]
      rw [← hpreX, ← hpreY, hsplitX, hsplitY, hgood_eq, abs_mul, abs_of_nonneg (hw z.1).1]
      have hcancel : ((νr (Good_rw R β z.1 ∩ (pathY R β z.1) ⁻¹' Ec)).toReal +
            (I.μ ((Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec)).toReal) -
          ((νr (Good_rw R β z.1 ∩ (pathY R β z.1) ⁻¹' Ec)).toReal +
            (νr ((Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec)).toReal) =
          (I.μ ((Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec)).toReal -
          (νr ((Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec)).toReal := by ring
      rw [hcancel]
      have hx0 : 0 ≤ (I.μ ((Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec)).toReal := ENNReal.toReal_nonneg
      have hy0 : 0 ≤ (νr ((Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec)).toReal := ENNReal.toReal_nonneg
      have habs : |(I.μ ((Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec)).toReal -
          (νr ((Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec)).toReal| ≤
          (I.μ ((Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec)).toReal +
          (νr ((Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec)).toReal :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hassocX : (Good_int I z.1)ᶜ ∩ (pathX I z.1) ⁻¹' Ec =
          ((Good_int I z.1)ᶜ ∩ End_int I z.1 (fun u => z.1 (τ u))) ∩ (pathX I z.1) ⁻¹' colorEvent D k c := by
        rw [hpreX, Set.inter_assoc]
      have hassocY : (Good_rw R β z.1)ᶜ ∩ (pathY R β z.1) ⁻¹' Ec =
          ((Good_rw R β z.1)ᶜ ∩ End_rw R β z.1 (fun u => z.1 (τ u))) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c := by
        rw [hpreY, Set.inter_assoc]
      calc w z.1 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hw z.1).2 (abs_nonneg _)
        _ = _ := one_mul _
        _ ≤ _ := habs
        _ = _ := by rw [hassocX, hassocY]
    calc ∑ c : Fin p → Fin m, |diff c|
        ≤ ∑ c : Fin p → Fin m,
            ((I.μ (((Good_int I z.1)ᶜ ∩ End_int I z.1 (fun u => z.1 (τ u))) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal +
             (νr (((Good_rw R β z.1)ᶜ ∩ End_rw R β z.1 (fun u => z.1 (τ u))) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal) :=
          Finset.sum_le_sum fun c _ => hterm_c c
      _ = (∑ c : Fin p → Fin m, (I.μ (((Good_int I z.1)ᶜ ∩ End_int I z.1 (fun u => z.1 (τ u))) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal) +
          (∑ c : Fin p → Fin m, (νr (((Good_rw R β z.1)ᶜ ∩ End_rw R β z.1 (fun u => z.1 (τ u))) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal) :=
          Finset.sum_add_distrib
      _ ≤ _ := add_le_add
          (hsum_int _ ((measurableSet_Good_int I z.1).compl.inter (measurableSet_End_int I _ _)))
          (hsum_rw _ ((measurableSet_Good_rw R β z.1).compl.inter (measurableSet_End_rw R β _ _)))

/-- Cardinality bound for the Case 2a (`a₁ = a₂`, `j₁ < j₂`) close set. -/
private lemma card_CloseA_le_real {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l)
    {A S Rδ : ℕ} {δ β : ℝ} (hA : 1 ≤ A) (hβ0 : 0 < β) (hδ0 : 0 < δ)
    (h2L1 : ((2 * (A * S) + 1 : ℕ) : ℝ) ≤ 3 * (A : ℝ) * Real.sqrt β)
    (h2Rδ : ((2 * Rδ + 1 : ℕ) : ℝ) ≤ (2 * δ + β ^ (-(1 / 2 : ℝ))) * Real.sqrt β)
    {CloseA : Finset (Zall B k)}
    (hsub : ∀ z ∈ CloseA, maxStep k z.1 ≤ A * S ∧
      ∃ (a : Fin p) (j₁ j₂ : Fin ((k a).1 + 1)),
        j₁.1 < j₂.1 ∧ linfDist (z.1 (blockEquiv k ⟨a, j₁⟩)) (z.1 (blockEquiv k ⟨a, j₂⟩)) ≤ Rδ) :
    (CloseA.card : ℝ) ≤
      ((totalLen k * totalLen k : ℕ) : ℝ) * ((B.card : ℝ) ^ p * (3 * (A : ℝ)) ^ ((totalLen k - p) * d) *
        (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((totalLen k - p) * d : ℕ) : ℝ) / 2)) := by
  let r := totalLen k
  have hsqrt_pow : ∀ n : ℕ, (Real.sqrt β) ^ (n * d) = β ^ (((n * d : ℕ) : ℝ) / 2) := fun n => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (β ^ (1 / 2 : ℝ)) (n * d), ← Real.rpow_mul hβ0.le]
    congr 1; ring
  let pairA (u : Fin r × Fin r) : Finset (Zall B k) :=
    let s₁ := (blockEquiv k).symm u.1; let s₂ := (blockEquiv k).symm u.2
    if h : s₁.1 = s₂.1 then
      if hj : s₁.2.1 < (h.symm ▸ s₂.2 : Fin ((k s₁.1).1 + 1)).1 then
        Close2aZ B k (A * S) Rδ s₁.1 s₁.2 (h.symm ▸ s₂.2) hj
      else ∅
    else ∅
  have hA_sub : CloseA ⊆ Finset.biUnion (Finset.univ : Finset (Fin r × Fin r)) pairA := fun z hz => by
    obtain ⟨hmax, a, j₁, j₂, hjlt, hclose⟩ := hsub z hz
    refine Finset.mem_biUnion.mpr ⟨(blockEquiv k ⟨a, j₁⟩, blockEquiv k ⟨a, j₂⟩), Finset.mem_univ _, ?_⟩
    dsimp only [pairA]
    generalize hs1 : (blockEquiv k).symm (blockEquiv k ⟨a, j₁⟩) = s1
    generalize hs2 : (blockEquiv k).symm (blockEquiv k ⟨a, j₂⟩) = s2
    have h1 : s1 = ⟨a, j₁⟩ := hs1.symm.trans (Equiv.symm_apply_apply _ _)
    have h2 : s2 = ⟨a, j₂⟩ := hs2.symm.trans (Equiv.symm_apply_apply _ _)
    subst h1; subst h2
    simp only [↓reduceDIte, hjlt]
    exact mem_Close2aZ_of hjlt hmax hclose
  have hc1 : CloseA.card ≤ ∑ u : Fin r × Fin r, (pairA u).card :=
    (Finset.card_le_card hA_sub).trans Finset.card_biUnion_le
  have hc2 : ∀ u : Fin r × Fin r, ((pairA u).card : ℝ) ≤
      (B.card : ℝ) ^ p * (3 * (A : ℝ)) ^ ((r - p) * d) *
      (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((r - p) * d : ℕ) : ℝ) / 2) := fun u => by
    dsimp only [pairA]; split_ifs with ha hj
    · have h1le : 1 ≤ r - p := by
        have hka : 1 ≤ (k ((blockEquiv k).symm u.1).1).1 := by
          have hlt : ((blockEquiv k).symm u.1).2.1 < (ha.symm ▸ ((blockEquiv k).symm u.2).2 : Fin _).1 := hj
          have hle' := (ha.symm ▸ ((blockEquiv k).symm u.2).2 : Fin _).2
          omega
        have hsum := Finset.single_le_sum (f := fun a : Fin p => (k a).1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ ((blockEquiv k).symm u.1).1)
        have := sum_k_eq_totalLen_sub k; omega
      have hc := card_Close2aZ_le B k (A * S) Rδ _ _ _ hj
      have hcr : ((Close2aZ B k (A * S) Rδ _ _ _ hj).card : ℝ) ≤
          (B.card : ℝ) ^ p * ((2 * Rδ + 1 : ℕ) : ℝ) ^ d * ((2 * (A * S) + 1 : ℕ) : ℝ) ^ ((r - p - 1) * d) := by
        exact_mod_cast hc
      have hpR : ((2 * Rδ + 1 : ℕ) : ℝ) ^ d ≤ (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * (Real.sqrt β) ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2Rδ d
      have hpL : ((2 * (A * S) + 1 : ℕ) : ℝ) ^ ((r - p - 1) * d) ≤
          (3 * (A : ℝ)) ^ ((r - p - 1) * d) * (Real.sqrt β) ^ ((r - p - 1) * d) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2L1 _
      have hA1r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have h3A_le : (3 * (A : ℝ)) ^ ((r - p - 1) * d) ≤ (3 * (A : ℝ)) ^ ((r - p) * d) :=
        pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right d (Nat.sub_le _ _))
      have hsqrt_merge : (Real.sqrt β) ^ d * (Real.sqrt β) ^ ((r - p - 1) * d) = β ^ ((((r - p) * d : ℕ) : ℝ) / 2) := by
        rw [← pow_add, show d + (r - p - 1) * d = (r - p) * d by
          have : 1 + (r - p - 1) = r - p := by omega
          calc d + (r - p - 1) * d = (1 + (r - p - 1)) * d := by ring
            _ = (r - p) * d := by rw [this]]
        exact hsqrt_pow (r - p)
      calc ((Close2aZ B k (A * S) Rδ _ _ _ hj).card : ℝ)
          ≤ (B.card : ℝ) ^ p * ((2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * (Real.sqrt β) ^ d) *
              ((3 * (A : ℝ)) ^ ((r - p) * d) * (Real.sqrt β) ^ ((r - p - 1) * d)) :=
            hcr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpR (by positivity))
              (hpL.trans (mul_le_mul_of_nonneg_right h3A_le (by positivity))) (by positivity) (by positivity))
        _ = (B.card : ℝ) ^ p * (3 * (A : ℝ)) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d *
              ((Real.sqrt β) ^ d * (Real.sqrt β) ^ ((r - p - 1) * d)) := by ring
        _ = _ := by rw [hsqrt_merge]
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
  calc (CloseA.card : ℝ) ≤ ∑ u : Fin r × Fin r, ((pairA u).card : ℝ) := by exact_mod_cast hc1
    _ ≤ ∑ _u : Fin r × Fin r, ((B.card : ℝ) ^ p * (3 * (A : ℝ)) ^ ((r - p) * d) *
          (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((r - p) * d : ℕ) : ℝ) / 2)) :=
        Finset.sum_le_sum fun u _ => hc2 u
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

/-- Cardinality bound for the Case 2b (`a₁ ≠ a₂`) close set. -/
private lemma card_CloseB_le_real {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l)
    {A S Rδ : ℕ} {δ β : ℝ} (hp2 : 2 ≤ p) (hβ0 : 0 < β) (hδ0 : 0 < δ)
    (h2L1 : ((2 * (A * S) + 1 : ℕ) : ℝ) ≤ 3 * (A : ℝ) * Real.sqrt β)
    (h2Rδ : ((2 * Rδ + 1 : ℕ) : ℝ) ≤ (2 * δ + β ^ (-(1 / 2 : ℝ))) * Real.sqrt β)
    {CloseB : Finset (Zall B k)}
    (hsub : ∀ z ∈ CloseB, maxStep k z.1 ≤ A * S ∧
      ∃ (a₁ a₂ : Fin p), a₁ ≠ a₂ ∧
        ∃ (j₁ : Fin ((k a₁).1 + 1)) (j₂ : Fin ((k a₂).1 + 1)),
          linfDist (z.1 (blockEquiv k ⟨a₁, j₁⟩)) (z.1 (blockEquiv k ⟨a₂, j₂⟩)) ≤ Rδ) :
    (CloseB.card : ℝ) ≤
      ((totalLen k * totalLen k : ℕ) : ℝ) * ((B.card : ℝ) ^ (p - 1) * (3 * (A : ℝ)) ^ ((totalLen k - p) * d) *
        (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((totalLen k - (p - 1)) * d : ℕ) : ℝ) / 2)) := by
  let r := totalLen k
  have hsqrt_pow : ∀ n : ℕ, (Real.sqrt β) ^ (n * d) = β ^ (((n * d : ℕ) : ℝ) / 2) := fun n => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (β ^ (1 / 2 : ℝ)) (n * d), ← Real.rpow_mul hβ0.le]
    congr 1; ring
  let pairB (u : Fin r × Fin r) : Finset (Fin r → Lat d) :=
    let s₁ := (blockEquiv k).symm u.1; let s₂ := (blockEquiv k).symm u.2
    if h : s₁.1 ≠ s₂.1 then Close2bZ B k (A * S) Rδ s₁.1 s₂.1 h s₁.2 s₂.2 else ∅
  have hB_sub : CloseB.image Subtype.val ⊆ Finset.biUnion (Finset.univ : Finset (Fin r × Fin r)) pairB := by
    intro v hv
    obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hmax, a₁, a₂, hne, j₁, j₂, hclose⟩ := hsub z hzB
    refine Finset.mem_biUnion.mpr ⟨(blockEquiv k ⟨a₁, j₁⟩, blockEquiv k ⟨a₂, j₂⟩), Finset.mem_univ _, ?_⟩
    dsimp only [pairB]
    generalize hs1 : (blockEquiv k).symm (blockEquiv k ⟨a₁, j₁⟩) = s1
    generalize hs2 : (blockEquiv k).symm (blockEquiv k ⟨a₂, j₂⟩) = s2
    have h1 : s1 = ⟨a₁, j₁⟩ := hs1.symm.trans (Equiv.symm_apply_apply _ _)
    have h2 : s2 = ⟨a₂, j₂⟩ := hs2.symm.trans (Equiv.symm_apply_apply _ _)
    subst h1; subst h2
    split_ifs with h'
    · exact mem_Close2bZ_of h' hmax hclose
    · exact absurd hne h'
  have hc0 : CloseB.card = (CloseB.image Subtype.val).card :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm
  have hc1 : CloseB.card ≤ ∑ u : Fin r × Fin r, (pairB u).card :=
    hc0.le.trans ((Finset.card_le_card hB_sub).trans Finset.card_biUnion_le)
  have hc2 : ∀ u : Fin r × Fin r, ((pairB u).card : ℝ) ≤
      (B.card : ℝ) ^ (p - 1) * (3 * (A : ℝ)) ^ ((r - p) * d) *
      (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((r - (p - 1)) * d : ℕ) : ℝ) / 2) := fun u => by
    dsimp only [pairB]; split_ifs with ha
    · have hc := card_Close2bZ_le B k (A * S) Rδ _ _ ha ((blockEquiv k).symm u.1).2 ((blockEquiv k).symm u.2).2
      have hcr : ((Close2bZ B k (A * S) Rδ _ _ ha ((blockEquiv k).symm u.1).2 ((blockEquiv k).symm u.2).2).card : ℝ) ≤
          (B.card : ℝ) ^ (p - 1) * ((2 * Rδ + 1 : ℕ) : ℝ) ^ d * ((2 * (A * S) + 1 : ℕ) : ℝ) ^ ((r - p) * d) := by
        exact_mod_cast hc
      have hpR : ((2 * Rδ + 1 : ℕ) : ℝ) ^ d ≤ (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * (Real.sqrt β) ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2Rδ d
      have hpL : ((2 * (A * S) + 1 : ℕ) : ℝ) ^ ((r - p) * d) ≤
          (3 * (A : ℝ)) ^ ((r - p) * d) * (Real.sqrt β) ^ ((r - p) * d) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2L1 _
      have hsqrt_merge : (Real.sqrt β) ^ d * (Real.sqrt β) ^ ((r - p) * d) = β ^ ((((r - (p - 1)) * d : ℕ) : ℝ) / 2) := by
        have hrp : p ≤ r := totalLen_ge_p k
        rw [← pow_add, show d + (r - p) * d = (r - (p - 1)) * d by
          have : 1 + (r - p) = r - (p - 1) := by omega
          calc d + (r - p) * d = (1 + (r - p)) * d := by ring
            _ = (r - (p - 1)) * d := by rw [this]]
        exact hsqrt_pow (r - (p - 1))
      calc ((Close2bZ B k (A * S) Rδ _ _ ha ((blockEquiv k).symm u.1).2 ((blockEquiv k).symm u.2).2).card : ℝ)
          ≤ (B.card : ℝ) ^ (p - 1) * ((2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * (Real.sqrt β) ^ d) *
              ((3 * (A : ℝ)) ^ ((r - p) * d) * (Real.sqrt β) ^ ((r - p) * d)) :=
            hcr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpR (by positivity)) hpL (by positivity) (by positivity))
        _ = (B.card : ℝ) ^ (p - 1) * (3 * (A : ℝ)) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d *
              ((Real.sqrt β) ^ d * (Real.sqrt β) ^ ((r - p) * d)) := by ring
        _ = _ := by rw [hsqrt_merge]
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
  calc (CloseB.card : ℝ) ≤ ∑ u : Fin r × Fin r, ((pairB u).card : ℝ) := by exact_mod_cast hc1
    _ ≤ ∑ _u : Fin r × Fin r, ((B.card : ℝ) ^ (p - 1) * (3 * (A : ℝ)) ^ ((r - p) * d) *
          (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((r - (p - 1)) * d : ℕ) : ℝ) / 2)) :=
        Finset.sum_le_sum fun u _ => hc2 u
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

/-- **Unified 3-regime bound for fixed cycle lengths `k : Fin p → Fin l`** (`fixed_k_3regime_bound`).
Bounds the `c`-summed difference between the interchange and independent-RW sums over `z`
explicitly in terms of `α := B.card * β^(-d/2)`, `A ≥ 1`, `0 < δ ≤ 1`, and `β ≥ 1`. -/
theorem fixed_k_3regime_bound {d p l : ℕ} (hd : 3 ≤ d) (hp : 1 ≤ p) (k : Fin p → Fin l) :
    let r := totalLen k
    ∃ K_L K_Ca K_Cb K_S : ℝ, 0 < K_L ∧ 0 < K_Ca ∧ 0 < K_Cb ∧ 0 < K_S ∧
      ∀ (A : ℕ), 1 ≤ A → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (β : ℝ), 1 ≤ β → 8 ≤ ⌊δ * Real.sqrt β⌋₊ →
      ∀ (I : InterchangeData d β) (R : RWData d) (B : Finset (Lat d))
        (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → Lat d))),
        (∀ i, MeasurableSet (D i)) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
        ∀ (w : (Fin r → Lat d) → ℝ), (∀ z, 0 ≤ w z ∧ w z ≤ 1) →
        let α : ℝ := (B.card : ℝ) * β ^ (-((d : ℝ) / 2))
        let τ := cycPerm k
        let νr := Measure.pi (fun _ : Fin r => R.ν)
        ∑ c : Fin p → Fin m,
          |(∑' z : Zinj B k, w z.1.1 * (I.μ (End_int I z.1.1 (fun u => z.1.1 (τ u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal) -
           (∑' z : Zall B k, w z.1 * (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal)| ≤
          α ^ p * K_L * (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) +
          α ^ p * K_Ca * (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d +
          (if 2 ≤ p then α ^ (p - 1) * K_Cb * (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d else 0) +
          (if 2 ≤ r then α ^ p * K_S * (A : ℝ) ^ ((r - p) * d) * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) else 0) := by
  intro r
  have hr1 : 1 ≤ r := hp.trans (totalLen_ge_p k)
  obtain ⟨Ci1, Ci2, hCi1, hCi2, hI_heat⟩ := interchange_heat_bound d r hd hr1
  obtain ⟨Cr1, Cr2, hCr1, hCr2, hR_heat⟩ := rw_multi_heat_bound d r hd hr1
  -- Collision constants when `2 ≤ r` (use dummy `1` when `r = 1`):
  have hcoll : ∃ Ccol : ℝ, 0 < Ccol ∧ (2 ≤ r →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (I : InterchangeData d β) (R : RWData d) (x y : Xr d r) (Rsep : ℕ), 8 ≤ Rsep →
        (∀ u v : Fin r, u ≠ v → Rsep ≤ linfDist (x.1 u) (x.1 v)) →
        (∀ u v : Fin r, u ≠ v → Rsep ≤ linfDist (y.1 u) (y.1 v)) →
        (I.μ ((Good_int I x.1)ᶜ ∩ End_int I x.1 y.1)).toReal +
          ((Measure.pi (fun _ : Fin r => R.ν)) ((Good_rw R β x.1)ᶜ ∩ End_rw R β x.1 y.1)).toReal ≤
          Ccol * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (Rsep : ℝ) ^ ((2 : ℝ) - (d : ℝ))) := by
    by_cases hr2 : 2 ≤ r
    · obtain ⟨Cci, hCci, hci⟩ := collision_prob_bound_interchange d r hd hr2
      obtain ⟨Ccr, hCcr, hcr⟩ := collision_prob_bound_rw d r hd hr2
      refine ⟨Cci + Ccr, add_pos hCci hCcr, fun _ {β} hβ I R x y Rsep hR8 hxR hyR => ?_⟩
      have h1 := hci hβ I x y Rsep hR8 hxR hyR
      have h2 := hcr hβ R x y Rsep hR8 hxR hyR
      linarith
    · exact ⟨1, one_pos, fun h => absurd h hr2⟩
  obtain ⟨Ccol, hCcol_pos, hcol_bd⟩ := hcoll
  let K_L : ℝ := (Ci2 + Cr2) * (3 : ℝ) ^ ((r - p) * d)
  let K_Ca : ℝ := (Ci1 + Cr1) * ((r * r : ℕ) : ℝ) * (3 : ℝ) ^ ((r - p) * d)
  let K_Cb : ℝ := (Ci1 + Cr1) * ((r * r : ℕ) : ℝ) * (3 : ℝ) ^ ((r - p) * d)
  let K_S : ℝ := Ccol * (3 : ℝ) ^ ((r - p) * d)
  have hrr_pos : (0 : ℝ) < ((r * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  refine ⟨K_L, K_Ca, K_Cb, K_S, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro A hA δ hδ0 hδ1 β hβ hRδ I R B m D hDm hDdisj w hw α τ νr
  have hβ0 : 0 < β := by linarith
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt_ge1 : 1 ≤ Real.sqrt β := by rw [Real.le_sqrt (by norm_num) hβ0.le]; norm_num; exact hβ
  let S : ℕ := ⌊Real.sqrt β⌋₊
  have hS_pos : 1 ≤ S := Nat.le_floor (by rw [Nat.cast_one]; exact hsqrt_ge1)
  have hS_le : (S : ℝ) ≤ Real.sqrt β := Nat.floor_le hsqrt_pos.le
  have hsqrt_lt : Real.sqrt β < (S : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsqrt_le_2S : Real.sqrt β ≤ 2 * (S : ℝ) := by
    have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
    linarith
  let Rδ : ℕ := ⌊δ * Real.sqrt β⌋₊
  -- Key scaling identities for `β`:
  have hsqrt_pow : ∀ n : ℕ, (Real.sqrt β) ^ (n * d) = β ^ (((n * d : ℕ) : ℝ) / 2) := fun n => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (β ^ (1 / 2 : ℝ)) (n * d), ← Real.rpow_mul hβ0.le]
    congr 1; ring
  have hcancel_p : ∀ (q : ℕ), q ≤ r →
      (B.card : ℝ) ^ q * β ^ ((((r - q) * d : ℕ) : ℝ) / 2) * β ^ (-(((r * d : ℕ) : ℝ) / 2)) = α ^ q := fun q hq => by
    dsimp only [α]
    rw [mul_pow, ← Real.rpow_natCast (β ^ (-((d : ℝ) / 2))) q, ← Real.rpow_mul hβ0.le,
      mul_assoc, ← Real.rpow_add hβ0]
    congr 2; push_cast [hq]; ring
  have h2L1_le : ∀ (M : ℕ), 1 ≤ M → ((2 * (M * S) + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) * Real.sqrt β := fun M hM => by
    have h1 : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := by
      have hm : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hs : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
      nlinarith
    have h2 : (M : ℝ) * (S : ℝ) ≤ (M : ℝ) * Real.sqrt β :=
      mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg M)
    push_cast; linarith
  have h2Rδ1_le : ((2 * Rδ + 1 : ℕ) : ℝ) ≤ (2 * δ + β ^ (-(1 / 2 : ℝ))) * Real.sqrt β := by
    have hRδ_le : (Rδ : ℝ) ≤ δ * Real.sqrt β := Nat.floor_le (by positivity)
    have hinv : β ^ (-(1 / 2 : ℝ)) * Real.sqrt β = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hβ0, neg_add_cancel, Real.rpow_zero]
    push_cast; nlinarith
  -- Step 1: Express LHS via a single `tsum` over `z : Zall B k` and bound by `∑' z, errZ z`!
  let Pint (z : Zall B k) (c : Fin p → Fin m) : ℝ :=
    if Function.Injective z.1 then (I.μ (End_int I z.1 (fun u => z.1 (τ u)) ∩ (pathX I z.1) ⁻¹' colorEvent D k c)).toReal else 0
  let Prw (z : Zall B k) (c : Fin p → Fin m) : ℝ :=
    (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal
  let Qint (z : Zall B k) : ℝ :=
    if Function.Injective z.1 then (I.μ (End_int I z.1 (fun u => z.1 (τ u)))).toReal else 0
  let Qrw (z : Zall B k) : ℝ := (νr (End_rw R β z.1 (fun u => z.1 (τ u)))).toReal
  let errZ (z : Zall B k) : ℝ := ∑ c : Fin p → Fin m, |w z.1 * (Pint z c - Prw z c)|
  have hQint_nn : ∀ z, 0 ≤ Qint z := fun z => by dsimp only [Qint]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hQrw_nn : ∀ z, 0 ≤ Qrw z := fun _ => ENNReal.toReal_nonneg
  -- Heat bounds on `Qint z + Qrw z`:
  have hQ_on : ∀ z : Zall B k, Qint z + Qrw z ≤ (Ci1 + Cr1) * β ^ (-(((r * d : ℕ) : ℝ) / 2)) := fun z => by
    have h1 : Qint z ≤ Ci1 * β ^ (-(((r * d : ℕ) : ℝ) / 2)) := by
      dsimp only [Qint]; split_ifs with hinj
      · have h := (hI_heat hβ0 I ⟨z.1, hinj⟩ ⟨fun u => z.1 (τ u), hinj.comp τ.injective⟩).1
        have hpow : (1 + β) ^ (-(((r * d : ℕ) : ℝ) / 2)) ≤ β ^ (-(((r * d : ℕ) : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos hβ0 (by linarith) (neg_nonpos.mpr (by positivity))
        exact h.trans (mul_le_mul_of_nonneg_left hpow hCi1.le)
      · positivity
    have h2 : Qrw z ≤ Cr1 * β ^ (-(((r * d : ℕ) : ℝ) / 2)) := (hR_heat hβ R z.1 (fun u => z.1 (τ u))).1
    linarith
  have hQ_off : ∀ z : Zall B k,
      Qint z + Qrw z ≤ (Ci2 + Cr2) * β ^ (-(((r * d : ℕ) : ℝ) / 2)) *
        Real.exp (-((maxStep k z.1 : ℝ) / (2 * Real.sqrt β))) := fun z => by
    have h1 : Qint z ≤ Ci2 * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * Real.exp (-((maxStep k z.1 : ℝ) / (2 * Real.sqrt β))) := by
      dsimp only [Qint]; split_ifs with hinj
      · have h := (hI_heat hβ0 I ⟨z.1, hinj⟩ ⟨fun u => z.1 (τ u), hinj.comp τ.injective⟩).2 hβ
        have heq : linfDistXr (⟨z.1, hinj⟩ : Xr d r) ⟨fun u => z.1 (τ u), hinj.comp τ.injective⟩ = maxStep k z.1 := rfl
        rw [heq] at h; simpa [neg_div] using h
      · positivity
    have h2 : Qrw z ≤ Cr2 * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * Real.exp (-((maxStep k z.1 : ℝ) / (2 * Real.sqrt β))) := by
      have h := (hR_heat hβ R z.1 (fun u => z.1 (τ u))).2
      simpa [maxStep, neg_div] using h
    linarith
  -- Step 2: Summability of `Qint + Qrw` over ALL `z : Zall B k` (via shell decomposition over `s : ℕ`)!
  let Shell (s : ℕ) : Finset (Zall B k) :=
    (BoxZ B k ((s + 1) * S)).filter fun z => (s = 0 ∨ s * S < maxStep k z.1) ∧ maxStep k z.1 ≤ (s + 1) * S
  have hShell_bound : ∀ s : ℕ, 1 ≤ s →
      (∑ z ∈ Shell s, (Qint z + Qrw z)) ≤
        α ^ p * K_L * (((s + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-((s : ℝ) / 4))) := fun s hs => by
    have hterm : ∀ z ∈ Shell s,
        Qint z + Qrw z ≤ (Ci2 + Cr2) * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * Real.exp (-((s : ℝ) / 4)) := fun z hz => by
      have hlt : s * S < maxStep k z.1 := by
        rcases (Finset.mem_filter.mp hz).2.1 with rfl | h'
        · omega
        · exact h'
      have hge : (s : ℝ) / 4 ≤ (maxStep k z.1 : ℝ) / (2 * Real.sqrt β) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h1 : (s : ℝ) * (S : ℝ) ≤ (maxStep k z.1 : ℝ) := by exact_mod_cast hlt.le
        have h2 : (s : ℝ) * Real.sqrt β ≤ 2 * (s : ℝ) * (S : ℝ) := by nlinarith
        linarith
      refine (hQ_off z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    have hcard : ((Shell s).card : ℝ) ≤ (B.card : ℝ) ^ p * (3 * ((s + 1 : ℕ) : ℝ)) ^ ((r - p) * d) *
        β ^ ((((r - p) * d : ℕ) : ℝ) / 2) := by
      have hc1 : (Shell s).card ≤ (BoxZ B k ((s + 1) * S)).card := Finset.card_filter_le _ _
      have hc2 : (BoxZ B k ((s + 1) * S)).card ≤ B.card ^ p * (2 * ((s + 1) * S) + 1) ^ ((r - p) * d) :=
        card_BoxZ_le B k ((s + 1) * S)
      have hc3 : ((Shell s).card : ℝ) ≤ (B.card : ℝ) ^ p * ((2 * ((s + 1) * S) + 1 : ℕ) : ℝ) ^ ((r - p) * d) := by
        exact_mod_cast hc1.trans hc2
      refine hc3.trans ?_
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) (h2L1_le (s + 1) (by omega)) ((r - p) * d)
      rw [mul_pow, hsqrt_pow (r - p)] at hpow
      calc (B.card : ℝ) ^ p * ((2 * ((s + 1) * S) + 1 : ℕ) : ℝ) ^ ((r - p) * d)
          ≤ (B.card : ℝ) ^ p * ((3 * ((s + 1 : ℕ) : ℝ)) ^ ((r - p) * d) * β ^ ((((r - p) * d : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    calc ∑ z ∈ Shell s, (Qint z + Qrw z)
        ≤ ∑ _z ∈ Shell s, ((Ci2 + Cr2) * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * Real.exp (-((s : ℝ) / 4))) :=
          Finset.sum_le_sum hterm
      _ = ((Shell s).card : ℝ) * ((Ci2 + Cr2) * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * Real.exp (-((s : ℝ) / 4))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((B.card : ℝ) ^ p * (3 * ((s + 1 : ℕ) : ℝ)) ^ ((r - p) * d) * β ^ ((((r - p) * d : ℕ) : ℝ) / 2)) *
          ((Ci2 + Cr2) * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * Real.exp (-((s : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((B.card : ℝ) ^ p * β ^ ((((r - p) * d : ℕ) : ℝ) / 2) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) *
          ((Ci2 + Cr2) * (3 : ℝ) ^ ((r - p) * d)) * (((s + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-((s : ℝ) / 4))) := by
          rw [mul_pow]; ring
      _ = α ^ p * K_L * (((s + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-((s : ℝ) / 4))) := by
          rw [hcancel_p p (totalLen_ge_p k)]
  -- Prove `Summable (fun z : Zall B k => Qint z + Qrw z)` via `ENNReal` partition over `Shell s`!
  have hcover_all : ∀ z : Zall B k, ∃ s : ℕ, z ∈ Shell s := fun z => by
    let s : ℕ := if maxStep k z.1 = 0 then 0 else (maxStep k z.1 - 1) / S
    refine ⟨s, Finset.mem_filter.mpr ⟨mem_BoxZ_of_maxStep_le ?_, ?_, ?_⟩⟩
    · dsimp only [s]; split_ifs with h0
      · omega
      · have hmod := Nat.lt_div_mul_add (a := maxStep k z.1 - 1) (b := S) (by omega)
        have : ((maxStep k z.1 - 1) / S + 1) * S = (maxStep k z.1 - 1) / S * S + S := by ring
        omega
    · dsimp only [s]; split_ifs with h0
      · left; rfl
      · by_cases hs0 : (maxStep k z.1 - 1) / S = 0
        · left; exact hs0
        · right; have hle := Nat.div_mul_le_self (maxStep k z.1 - 1) S; omega
    · dsimp only [s]; split_ifs with h0
      · omega
      · have hmod := Nat.lt_div_mul_add (a := maxStep k z.1 - 1) (b := S) (by omega)
        have : ((maxStep k z.1 - 1) / S + 1) * S = (maxStep k z.1 - 1) / S * S + S := by ring
        omega
  have hShell_fin_sum : ∀ F : Finset (Zall B k),
      (∑ z ∈ F, (Qint z + Qrw z)) ≤
        (∑ z ∈ Shell 0, (Qint z + Qrw z)) +
        α ^ p * K_L * ∑' s : ℕ, ((s + 1 + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + 1 : ℕ) : ℝ) / 4)) := by
    intro F
    let Mmax : ℕ := F.sup fun z => maxStep k z.1
    have hF_sub : F ⊆ Finset.biUnion (Finset.range (Mmax + 2)) Shell := fun z hz => by
      obtain ⟨s, hs⟩ := hcover_all z
      refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr ?_, hs⟩
      rcases (Finset.mem_filter.mp hs).2.1 with rfl | hlt
      · omega
      · have hle : maxStep k z.1 ≤ Mmax := Finset.le_sup (f := fun z : Zall B k => maxStep k z.1) hz
        have : s * 1 ≤ s * S := Nat.mul_le_mul_left s hS_pos
        omega
    have hle1 : (∑ z ∈ F, (Qint z + Qrw z)) ≤ ∑ s ∈ Finset.range (Mmax + 2), ∑ z ∈ Shell s, (Qint z + Qrw z) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun z _ _ => add_nonneg (hQint_nn z) (hQrw_nn z)).trans
        (finset_sum_biUnion_le _ _ fun z => add_nonneg (hQint_nn z) (hQrw_nn z))
    refine hle1.trans ?_
    rw [Finset.sum_range_succ']
    have htail_s : (∑ s ∈ Finset.range (Mmax + 1), ∑ z ∈ Shell (s + 1), (Qint z + Qrw z)) ≤
        α ^ p * K_L * ∑' s : ℕ, ((s + 1 + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + 1 : ℕ) : ℝ) / 4)) := by
      calc ∑ s ∈ Finset.range (Mmax + 1), ∑ z ∈ Shell (s + 1), (Qint z + Qrw z)
          ≤ ∑ s ∈ Finset.range (Mmax + 1), (α ^ p * K_L * (((s + 1 + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + 1 : ℕ) : ℝ) / 4)))) :=
            Finset.sum_le_sum fun s _ => hShell_bound (s + 1) (by omega)
        _ = α ^ p * K_L * ∑ s ∈ Finset.range (Mmax + 1), (((s + 1 + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + 1 : ℕ) : ℝ) / 4))) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ α ^ p * K_L * ∑' s : ℕ, (((s + 1 + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + 1 : ℕ) : ℝ) / 4))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact ((summable_nat_add_iff 1).mpr (summable_poly_exp_quarter ((r - p) * d))).sum_le_tsum _ fun _ _ => by positivity
    linarith
  have hQ_summ : Summable (fun z : Zall B k => Qint z + Qrw z) :=
    summable_of_sum_le (fun z => add_nonneg (hQint_nn z) (hQrw_nn z)) hShell_fin_sum
  have herr_summ : Summable errZ :=
    hQ_summ.of_nonneg_of_le (fun z => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun z => (pointwise_color_diff_bounds hβ0 I R B k D hDm hDdisj w hw z).1)
  -- Relate LHS to `∑' z : Zall B k, errZ z`!
  have hLHS_le_err : (∑ c : Fin p → Fin m,
      |(∑' z : Zinj B k, w z.1.1 * (I.μ (End_int I z.1.1 (fun u => z.1.1 (τ u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal) -
       (∑' z : Zall B k, w z.1 * (νr (End_rw R β z.1 (fun u => z.1 (τ u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal)|) ≤
      ∑' z : Zall B k, errZ z := by
    have hPint_summ : ∀ c : Fin p → Fin m, Summable (fun z : Zall B k => w z.1 * Pint z c) := fun c =>
      hQ_summ.of_nonneg_of_le
        (fun z => mul_nonneg (hw z.1).1 (by dsimp only [Pint]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))
        (fun z => by
          have h1 : Pint z c ≤ Qint z := by
            dsimp only [Pint, Qint]; split_ifs
            · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
            · exact le_rfl
          calc w z.1 * Pint z c ≤ 1 * Qint z := mul_le_mul (hw z.1).2 h1 (by dsimp only [Pint]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) zero_le_one
            _ ≤ Qint z + Qrw z := by linarith [hQrw_nn z])
    have hPrw_summ : ∀ c : Fin p → Fin m, Summable (fun z : Zall B k => w z.1 * Prw z c) := fun c =>
      hQ_summ.of_nonneg_of_le (fun z => mul_nonneg (hw z.1).1 ENNReal.toReal_nonneg) (fun z => by
        have h1 : Prw z c ≤ Qrw z := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
        calc w z.1 * Prw z c ≤ 1 * Qrw z := mul_le_mul (hw z.1).2 h1 ENNReal.toReal_nonneg zero_le_one
          _ ≤ Qint z + Qrw z := by linarith [hQint_nn z])
    have hinj_tsum : ∀ c : Fin p → Fin m,
        (∑' z : Zinj B k, w z.1.1 * (I.μ (End_int I z.1.1 (fun u => z.1.1 (τ u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal) =
        ∑' z : Zall B k, w z.1 * Pint z c := fun c => by
      let emb : Zinj B k ↪ Zall B k := ⟨fun z => ⟨z.1.1, z.2⟩, fun a b h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : Zall B k → _) h))⟩
      rw [← Function.Injective.tsum_eq emb.injective]
      · refine tsum_congr fun z => ?_
        change _ = w z.1.1 * (if Function.Injective z.1.1 then _ else 0)
        simp only [z.1.2, ↓reduceIte]; rfl
      · intro z hz_supp
        have hinj : Function.Injective z.1 := by
          by_contra hninj
          apply hz_supp
          change w z.1 * (if Function.Injective z.1 then _ else 0) = 0
          simp only [hninj, ↓reduceIte, mul_zero]
        exact ⟨⟨⟨z.1, hinj⟩, z.2⟩, rfl⟩
    have hstep_c : ∀ c : Fin p → Fin m,
        |(∑' z : Zinj B k, w z.1.1 * (I.μ (End_int I z.1.1 (fun u => z.1.1 (τ u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal) -
         (∑' z : Zall B k, w z.1 * Prw z c)| ≤ ∑' z : Zall B k, |w z.1 * (Pint z c - Prw z c)| := fun c => by
      rw [hinj_tsum c, ← (hPint_summ c).tsum_sub (hPrw_summ c)]
      have heq : (fun z : Zall B k => w z.1 * Pint z c - w z.1 * Prw z c) = fun z => w z.1 * (Pint z c - Prw z c) :=
        funext fun z => by ring
      rw [heq]
      have habs_s : Summable (fun z : Zall B k => |w z.1 * (Pint z c - Prw z c)|) :=
        herr_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
          Finset.single_le_sum (f := fun c' => |w z.1 * (Pint z c' - Prw z c')|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
      exact real_abs_tsum_le_tsum_abs habs_s
    calc ∑ c : Fin p → Fin m, _
        ≤ ∑ c : Fin p → Fin m, ∑' z : Zall B k, |w z.1 * (Pint z c - Prw z c)| := Finset.sum_le_sum fun c _ => hstep_c c
      _ = ∑' z : Zall B k, errZ z :=
          (Summable.tsum_finsetSum fun c _ => herr_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
            Finset.single_le_sum (f := fun c' => |w z.1 * (Pint z c' - Prw z c')|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)).symm
  -- Step 3: Split `∑' z : Zall B k, errZ z` into `Small` (`maxStep ≤ A * S`) and `Large` (`A * S < maxStep`)!
  let Small : Finset (Zall B k) := (BoxZ B k (A * S)).filter fun z => maxStep k z.1 ≤ A * S
  have hsplit_SL : (∑' z : Zall B k, errZ z) =
      (∑ z ∈ Small, errZ z) + ∑' z : ↑(Small : Set (Zall B k))ᶜ, errZ z.1 := by
    exact (herr_summ.sum_add_tsum_compl (s := Small)).symm
  -- Bound the `Large` regime (`z ∉ Small`, hence `A * S < maxStep k z.1`, covered by `⋃_{s ≥ 0} Shell (s + A)`)!
  have hLarge_bd : (∑' z : ↑(Small : Set (Zall B k))ᶜ, errZ z.1) ≤
      α ^ p * K_L * (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) := by
    have hs_compl : Summable (fun z : ↑(Small : Set (Zall B k))ᶜ => errZ z.1) :=
      herr_summ.subtype _
    refine hs_compl.tsum_le_of_sum_le fun F => ?_
    let Mmax : ℕ := F.sup fun z => maxStep k z.1.1
    have hF_sub : F.image Subtype.val ⊆ Finset.biUnion (Finset.range (Mmax + 1)) (fun s => Shell (s + A)) := by
      intro z hz
      obtain ⟨z', hz'F, rfl⟩ := Finset.mem_image.mp hz
      have hgt : A * S < maxStep k z'.1.1 := by
        by_contra hle
        have hle' := Nat.le_of_not_lt hle
        exact z'.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_BoxZ_of_maxStep_le hle', hle'⟩))
      obtain ⟨s, hs⟩ := hcover_all z'.1
      have hs_ge : A ≤ s := by
        have hle := (Finset.mem_filter.mp hs).2.2
        have h1 : A * S < (s + 1) * S := lt_of_lt_of_le hgt hle
        have h2 : A < s + 1 := Nat.lt_of_mul_lt_mul_right h1
        omega
      refine Finset.mem_biUnion.mpr ⟨s - A, Finset.mem_range.mpr ?_, by rwa [Nat.sub_add_cancel hs_ge]⟩
      have hlt : s * S < maxStep k z'.1.1 := by
        rcases (Finset.mem_filter.mp hs).2.1 with rfl | h'
        · omega
        · exact h'
      have hleM : maxStep k z'.1.1 ≤ Mmax := Finset.le_sup (f := fun z : ↑(Small : Set (Zall B k))ᶜ => maxStep k z.1.1) hz'F
      have : s * 1 ≤ s * S := Nat.mul_le_mul_left s hS_pos
      omega
    calc ∑ z ∈ F, errZ z.1
        = ∑ z ∈ F.image Subtype.val, errZ z := (Finset.sum_image fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ ∑ z ∈ F.image Subtype.val, (Qint z + Qrw z) :=
          Finset.sum_le_sum fun z _ => (pointwise_color_diff_bounds hβ0 I R B k D hDm hDdisj w hw z).1
      _ ≤ ∑ z ∈ Finset.biUnion (Finset.range (Mmax + 1)) (fun s => Shell (s + A)), (Qint z + Qrw z) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun z _ _ => add_nonneg (hQint_nn z) (hQrw_nn z)
      _ ≤ ∑ s ∈ Finset.range (Mmax + 1), ∑ z ∈ Shell (s + A), (Qint z + Qrw z) :=
          finset_sum_biUnion_le _ _ fun z => add_nonneg (hQint_nn z) (hQrw_nn z)
      _ ≤ ∑ s ∈ Finset.range (Mmax + 1), (α ^ p * K_L * (((s + A + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4)))) :=
          Finset.sum_le_sum fun s _ => hShell_bound (s + A) (by omega)
      _ = α ^ p * K_L * ∑ s ∈ Finset.range (Mmax + 1), (((s + A + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ α ^ p * K_L * ∑' s : ℕ, (((s + A + 1 : ℕ) : ℝ) ^ ((r - p) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left
            (((summable_nat_add_iff A).mpr (summable_poly_exp_quarter ((r - p) * d))).sum_le_tsum _ fun _ _ => by positivity)
            (by positivity)
  -- Step 4: Split `Small` into `Close` (`∃ u₁ ≠ u₂, linfDist ≤ Rδ`) and `WellSep` (`∀ u₁ ≠ u₂, Rδ < linfDist`)!
  let CloseSet : Finset (Zall B k) := Small.filter fun z => ∃ u₁ u₂ : Fin r, u₁ ≠ u₂ ∧ linfDist (z.1 u₁) (z.1 u₂) ≤ Rδ
  let SepSet : Finset (Zall B k) := Small.filter fun z => ∀ u₁ u₂ : Fin r, u₁ ≠ u₂ → Rδ < linfDist (z.1 u₁) (z.1 u₂)
  have hSmall_split : (∑ z ∈ Small, errZ z) = (∑ z ∈ CloseSet, errZ z) + (∑ z ∈ SepSet, errZ z) := by
    have hdisj : Disjoint CloseSet SepSet := by
      rw [Finset.disjoint_filter]; rintro z _ ⟨u₁, u₂, hne, hle⟩ hgt; exact absurd (hgt u₁ u₂ hne) (not_lt.mpr hle)
    have hunion : CloseSet ∪ SepSet = Small := by
      ext z; simp only [Finset.mem_union, CloseSet, SepSet, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : ∃ u₁ u₂ : Fin r, u₁ ≠ u₂ ∧ linfDist (z.1 u₁) (z.1 u₂) ≤ Rδ
        · exact Or.inl ⟨h, hc⟩
        · push Not at hc; exact Or.inr ⟨h, hc⟩
    rw [← Finset.sum_union hdisj, hunion]
  -- Step 4a: Bound `CloseSet` by Case 2a (`a₁ = a₂`) + Case 2b (`a₁ ≠ a₂`)!
  have hClose_bd : (∑ z ∈ CloseSet, errZ z) ≤
      α ^ p * K_Ca * (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d +
      (if 2 ≤ p then α ^ (p - 1) * K_Cb * (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d else 0) := by
    let CloseA := CloseSet.filter fun z => ∃ (a : Fin p) (j₁ j₂ : Fin ((k a).1 + 1)),
      j₁.1 < j₂.1 ∧ linfDist (z.1 (blockEquiv k ⟨a, j₁⟩)) (z.1 (blockEquiv k ⟨a, j₂⟩)) ≤ Rδ
    let CloseB := CloseSet.filter fun z => ∃ (a₁ a₂ : Fin p), a₁ ≠ a₂ ∧
      ∃ (j₁ : Fin ((k a₁).1 + 1)) (j₂ : Fin ((k a₂).1 + 1)),
        linfDist (z.1 (blockEquiv k ⟨a₁, j₁⟩)) (z.1 (blockEquiv k ⟨a₂, j₂⟩)) ≤ Rδ
    have hClose_sub : CloseSet ⊆ CloseA ∪ CloseB := fun z hz => by
      obtain ⟨_, u₁, u₂, hne, hle⟩ := Finset.mem_filter.mp hz
      set s₁ := (blockEquiv k).symm u₁; set s₂ := (blockEquiv k).symm u₂
      have hu1 : blockEquiv k s₁ = u₁ := Equiv.apply_symm_apply _ _
      have hu2 : blockEquiv k s₂ = u₂ := Equiv.apply_symm_apply _ _
      rw [← hu1, ← hu2] at hle hne
      by_cases ha : s₁.1 = s₂.1
      · rcases s₁ with ⟨a1, j1⟩; rcases s₂ with ⟨a2, j2⟩; dsimp only at ha; subst ha
        have hjne : j1.1 ≠ j2.1 := fun heq => hne (by congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext heq)))
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, ?_⟩)
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · exact ⟨a1, j1, j2, hlt, hle⟩
        · exact ⟨a1, j2, j1, hgt, by rw [linfDist_symm]; exact hle⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, s₁.1, s₂.1, ha, s₁.2, s₂.2, hle⟩)
    have herr_nn : ∀ z : Zall B k, 0 ≤ errZ z := fun z => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsplit_AB : (∑ z ∈ CloseSet, errZ z) ≤ (∑ z ∈ CloseA, errZ z) + (∑ z ∈ CloseB, errZ z) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hClose_sub fun z _ _ => herr_nn z).trans
        (finset_sum_union_le _ _ fun z => herr_nn z)
    -- Bound `CloseA.card`!
    have hCloseA_bd : (∑ z ∈ CloseA, errZ z) ≤
        α ^ p * K_Ca * (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d := by
      have hA_card : (CloseA.card : ℝ) ≤
          ((r * r : ℕ) : ℝ) * ((B.card : ℝ) ^ p * (3 * (A : ℝ)) ^ ((r - p) * d) *
            (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((r - p) * d : ℕ) : ℝ) / 2)) :=
        card_CloseA_le_real B k hA hβ0 hδ0 (h2L1_le A hA) h2Rδ1_le fun z hz => by
          obtain ⟨hzC, hex⟩ := Finset.mem_filter.mp hz
          exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hzC).1).2, hex⟩
      calc ∑ z ∈ CloseA, errZ z
          ≤ ∑ _z ∈ CloseA, ((Ci1 + Cr1) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) :=
            Finset.sum_le_sum fun z _ => (pointwise_color_diff_bounds hβ0 I R B k D hDm hDdisj w hw z).1.trans (hQ_on z)
        _ = (CloseA.card : ℝ) * ((Ci1 + Cr1) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((r * r : ℕ) : ℝ) * ((B.card : ℝ) ^ p * (3 * (A : ℝ)) ^ ((r - p) * d) *
              (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((r - p) * d : ℕ) : ℝ) / 2))) *
            ((Ci1 + Cr1) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right hA_card (by positivity)
        _ = ((B.card : ℝ) ^ p * β ^ ((((r - p) * d : ℕ) : ℝ) / 2) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) *
            ((Ci1 + Cr1) * ((r * r : ℕ) : ℝ) * (3 : ℝ) ^ ((r - p) * d)) *
            (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d := by rw [mul_pow]; ring
        _ = α ^ p * K_Ca * (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d := by
            rw [hcancel_p p (totalLen_ge_p k)]
    -- Bound `CloseB`!
    have hCloseB_bd : (∑ z ∈ CloseB, errZ z) ≤
        if 2 ≤ p then α ^ (p - 1) * K_Cb * (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d else 0 := by
      by_cases hp2 : 2 ≤ p
      · simp only [hp2, ↓reduceIte]
        have hB_card : (CloseB.card : ℝ) ≤
            ((r * r : ℕ) : ℝ) * ((B.card : ℝ) ^ (p - 1) * (3 * (A : ℝ)) ^ ((r - p) * d) *
              (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((r - (p - 1)) * d : ℕ) : ℝ) / 2)) :=
          card_CloseB_le_real B k hp2 hβ0 hδ0 (h2L1_le A hA) h2Rδ1_le fun z hz => by
            obtain ⟨hzC, hex⟩ := Finset.mem_filter.mp hz
            exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hzC).1).2, hex⟩
        calc ∑ z ∈ CloseB, errZ z
            ≤ ∑ _z ∈ CloseB, ((Ci1 + Cr1) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) :=
              Finset.sum_le_sum fun z _ => (pointwise_color_diff_bounds hβ0 I R B k D hDm hDdisj w hw z).1.trans (hQ_on z)
          _ = (CloseB.card : ℝ) * ((Ci1 + Cr1) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((r * r : ℕ) : ℝ) * ((B.card : ℝ) ^ (p - 1) * (3 * (A : ℝ)) ^ ((r - p) * d) *
                (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d * β ^ ((((r - (p - 1)) * d : ℕ) : ℝ) / 2))) *
              ((Ci1 + Cr1) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_right hB_card (by positivity)
          _ = ((B.card : ℝ) ^ (p - 1) * β ^ ((((r - (p - 1)) * d : ℕ) : ℝ) / 2) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) *
              ((Ci1 + Cr1) * ((r * r : ℕ) : ℝ) * (3 : ℝ) ^ ((r - p) * d)) *
              (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d := by rw [mul_pow]; ring
          _ = α ^ (p - 1) * K_Cb * (A : ℝ) ^ ((r - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d := by
              rw [hcancel_p (p - 1) (by have := totalLen_ge_p k; omega)]
      · simp only [hp2, ↓reduceIte]
        have hB_empty : CloseB = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
          obtain ⟨_, a₁, a₂, hne, _⟩ := Finset.mem_filter.mp hz
          exact hne (Fin.ext (by omega))
        rw [hB_empty, Finset.sum_empty]
    linarith
  -- Step 4b: Bound `SepSet` using `good_event_law_eq` + collision bounds!
  have hSep_bd : (∑ z ∈ SepSet, errZ z) ≤
      if 2 ≤ r then α ^ p * K_S * (A : ℝ) ^ ((r - p) * d) * (Rδ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) else 0 := by
    by_cases hr2 : 2 ≤ r
    · simp only [hr2, ↓reduceIte]
      have hterm_sep : ∀ z ∈ SepSet,
          errZ z ≤ Ccol * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (Rδ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := fun z hz => by
        have hR : ∀ u v : Fin r, u ≠ v → Rδ ≤ linfDist (z.1 u) (z.1 v) := fun u v huv =>
          ((Finset.mem_filter.mp hz).2 u v huv).le
        have hsep2 : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (z.1 u) (z.1 v) := fun u v huv =>
          (show 2 ≤ Rδ by omega).trans ((hR u v huv).trans (linfDist_le_l1Dist _ _))
        have hinj : Function.Injective z.1 := fun u v heq => by
          by_contra hne; have h2 := hsep2 u v hne; rw [heq, l1Dist_self] at h2; omega
        have hRτ : ∀ u v : Fin r, u ≠ v → Rδ ≤ linfDist (z.1 (τ u)) (z.1 (τ v)) := fun u v huv =>
          hR (τ u) (τ v) (fun h => huv (τ.injective h))
        exact ((pointwise_color_diff_bounds hβ0 I R B k D hDm hDdisj w hw z).2 hsep2).trans
          (hcol_bd hr2 hβ I R ⟨z.1, hinj⟩ ⟨fun u => z.1 (τ u), hinj.comp τ.injective⟩ Rδ hRδ hR hRτ)
      have hSep_card : (SepSet.card : ℝ) ≤ (B.card : ℝ) ^ p * (3 * (A : ℝ)) ^ ((r - p) * d) *
          β ^ ((((r - p) * d : ℕ) : ℝ) / 2) := by
        have hc1 : SepSet.card ≤ (BoxZ B k (A * S)).card :=
          (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
        have hc2 : (SepSet.card : ℝ) ≤ (B.card : ℝ) ^ p * ((2 * (A * S) + 1 : ℕ) : ℝ) ^ ((r - p) * d) := by
          exact_mod_cast hc1.trans (card_BoxZ_le B k (A * S))
        refine hc2.trans ?_
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) (h2L1_le A hA) ((r - p) * d)
        rw [mul_pow, hsqrt_pow (r - p)] at hpow
        calc (B.card : ℝ) ^ p * ((2 * (A * S) + 1 : ℕ) : ℝ) ^ ((r - p) * d)
            ≤ (B.card : ℝ) ^ p * ((3 * (A : ℝ)) ^ ((r - p) * d) * β ^ ((((r - p) * d : ℕ) : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
      calc ∑ z ∈ SepSet, errZ z
          ≤ ∑ _z ∈ SepSet, (Ccol * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (Rδ : ℝ) ^ ((2 : ℝ) - (d : ℝ))) :=
            Finset.sum_le_sum hterm_sep
        _ = (SepSet.card : ℝ) * (Ccol * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (Rδ : ℝ) ^ ((2 : ℝ) - (d : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((B.card : ℝ) ^ p * (3 * (A : ℝ)) ^ ((r - p) * d) * β ^ ((((r - p) * d : ℕ) : ℝ) / 2)) *
            (Ccol * β ^ (-(((r * d : ℕ) : ℝ) / 2)) * (Rδ : ℝ) ^ ((2 : ℝ) - (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hSep_card (by positivity)
        _ = ((B.card : ℝ) ^ p * β ^ ((((r - p) * d : ℕ) : ℝ) / 2) * β ^ (-(((r * d : ℕ) : ℝ) / 2))) *
            (Ccol * (3 : ℝ) ^ ((r - p) * d)) * (A : ℝ) ^ ((r - p) * d) * (Rδ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
            rw [mul_pow]; ring
        _ = α ^ p * K_S * (A : ℝ) ^ ((r - p) * d) * (Rδ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
            rw [hcancel_p p (totalLen_ge_p k)]
    · simp only [hr2, ↓reduceIte]
      have h0 : ∀ z ∈ SepSet, errZ z ≤ 0 := fun z _ => by
        have hsep : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (z.1 u) (z.1 v) := fun u v huv => by omega
        have h1 := (pointwise_color_diff_bounds hβ0 I R B k D hDm hDdisj w hw z).2 hsep
        have hgi : Good_int I z.1 = Set.univ := Set.eq_univ_iff_forall.mpr fun _ _ _ _ u v huv => by omega
        have hgr : Good_rw R β z.1 = Set.univ := Set.eq_univ_iff_forall.mpr fun _ _ _ _ u v huv => by omega
        simp only [hgi, hgr, Set.compl_univ, Set.empty_inter, measure_empty, ENNReal.toReal_zero, add_zero] at h1
        exact h1
      exact (Finset.sum_le_sum h0).trans (by rw [Finset.sum_const_zero])
  linarith

/-! ## Section 4: Main convergence theorems (`factorial_moment_tv_converge` & `single_site_return_converge`) -/

/-- Helper: given constants `K_L, K_Ca, K_Cb, K_S > 0`, `Cα ≥ 0`, `M : ℕ`, `d ≥ 3`, and `η > 0`,
there exist `A ≥ 1`, `0 < δ ≤ 1`, and `b > 1` so all four terms in `fixed_k_3regime_bound` sum to `≤ η`. -/
private lemma choose_A_delta_b {d M : ℕ} (hd : 3 ≤ d) {K_L K_Ca K_Cb K_S Cα1 Cα2 η : ℝ}
    (hKL : 0 < K_L) (hKCa : 0 < K_Ca) (hKCb : 0 < K_Cb) (hKS : 0 < K_S)
    (hC1 : 0 < Cα1) (hC2 : 0 < Cα2) (hη : 0 < η) :
    ∃ (A : ℕ) (δ b : ℝ), 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 < b ∧
      ∀ (β : ℝ), b ≤ β →
        8 ≤ ⌊δ * Real.sqrt β⌋₊ ∧
        Cα1 * K_L * (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ M * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) +
        Cα1 * K_Ca * (A : ℝ) ^ M * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d +
        Cα2 * K_Cb * (A : ℝ) ^ M * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d +
        Cα1 * K_S * (A : ℝ) ^ M * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) ≤ η := by
  -- Step 1: Pick `A ≥ 1` so term 1 `≤ η / 3`.
  obtain ⟨A, hA1, htailA⟩ := exists_tail_poly_exp_lt M (η := η / (3 * (Cα1 * K_L))) (by positivity)
  have hterm1 : Cα1 * K_L * (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ M * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) ≤ η / 3 := by
    calc _ ≤ (Cα1 * K_L) * (η / (3 * (Cα1 * K_L))) := mul_le_mul_of_nonneg_left htailA (by positivity)
      _ = η / 3 := by field_simp [hC1.ne', hKL.ne']
  -- Step 2: Pick `δ ∈ (0, 1]` so `(4 * δ)^d * (Cα1 * K_Ca + Cα2 * K_Cb) * A^M ≤ η / 3`.
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  let Wc : ℝ := (Cα1 * K_Ca + Cα2 * K_Cb) * (A : ℝ) ^ M
  have hWc_pos : 0 < Wc := by positivity
  let δ : ℝ := min 1 ((η / (3 * Wc)) ^ ((1 : ℝ) / (d : ℝ)) / 4)
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have h4δ_pow : (4 * δ) ^ d ≤ η / (3 * Wc) := by
    have h1 : 4 * δ ≤ (η / (3 * Wc)) ^ ((1 : ℝ) / (d : ℝ)) := by
      have := min_le_right 1 ((η / (3 * Wc)) ^ ((1 : ℝ) / (d : ℝ)) / 4)
      dsimp only [δ]; linarith
    calc (4 * δ) ^ d ≤ ((η / (3 * Wc)) ^ ((1 : ℝ) / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = (η / (3 * Wc)) ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = η / (3 * Wc) := by
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [one_div_mul_cancel hd0, Real.rpow_one]
  -- Step 3: Pick `b > 1` so for all `β ≥ b`: `β^(-1/2) ≤ 2 * δ`, `8 ≤ ⌊δ √β⌋₊`, AND term 4 `≤ η / 3`!
  let Ws : ℝ := Cα1 * K_S * (A : ℝ) ^ M
  have hWs_pos : 0 < Ws := by positivity
  let Rmin : ℝ := max 9 (3 * Ws / η)
  let b : ℝ := max 2 (max ((1 / (2 * δ)) ^ 2) ((2 * Rmin / δ) ^ 2))
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  refine ⟨A, δ, b, hA1, hδ_pos, hδ_le1, hb1, fun β hβ => ?_⟩
  have hβ0 : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hb1 hβ)
  have hsqrt_ge_inv : 1 / (2 * δ) ≤ Real.sqrt β := by
    rw [Real.le_sqrt (by positivity) hβ0.le]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hsqrt_ge_R : 2 * Rmin / δ ≤ Real.sqrt β := by
    rw [Real.le_sqrt (by positivity) hβ0.le]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hδsqrt_ge : 2 * Rmin ≤ δ * Real.sqrt β := by
    have := mul_le_mul_of_nonneg_left hsqrt_ge_R hδ_pos.le
    rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
  have hRmin_ge9 : 9 ≤ Rmin := le_max_left _ _
  have hRδ_ge8 : 8 ≤ ⌊δ * Real.sqrt β⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hRδ_ge_Rmin : Rmin ≤ (⌊δ * Real.sqrt β⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (δ * Real.sqrt β)
    linarith
  refine ⟨hRδ_ge8, ?_⟩
  have hβ_inv_le : β ^ (-(1 / 2 : ℝ)) ≤ 2 * δ := by
    have hinv : β ^ (-(1 / 2 : ℝ)) = (Real.sqrt β)⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hβ0.le]
    rw [hinv, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hβ0)]
    have := mul_le_mul_of_nonneg_left hsqrt_ge_inv (by positivity : (0 : ℝ) ≤ 2 * δ)
    rw [mul_one_div_cancel (by positivity : (2 * δ) ≠ 0)] at this
    linarith
  have hterm23 : Cα1 * K_Ca * (A : ℝ) ^ M * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d +
      Cα2 * K_Cb * (A : ℝ) ^ M * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d ≤ η / 3 := by
    have hpow : (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d ≤ (4 * δ) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    calc _ = Wc * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d := by dsimp only [Wc]; ring
      _ ≤ Wc * (4 * δ) ^ d := mul_le_mul_of_nonneg_left hpow hWc_pos.le
      _ ≤ Wc * (η / (3 * Wc)) := mul_le_mul_of_nonneg_left h4δ_pow hWc_pos.le
      _ = η / 3 := by field_simp [hWc_pos.ne']
  have hterm4 : Cα1 * K_S * (A : ℝ) ^ M * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) ≤ η / 3 := by
    have hRpos : (0 : ℝ) < (⌊δ * Real.sqrt β⌋₊ : ℝ) := by linarith
    have hRge1 : (1 : ℝ) ≤ (⌊δ * Real.sqrt β⌋₊ : ℝ) := by linarith
    have hexp_le : ((2 : ℝ) - (d : ℝ)) ≤ -1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hpow1 : (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) ≤ (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hRge1 hexp_le
    rw [Real.rpow_neg_one] at hpow1
    have hinv_le : (⌊δ * Real.sqrt β⌋₊ : ℝ)⁻¹ ≤ η / (3 * Ws) := by
      have hge : 3 * Ws / η ≤ (⌊δ * Real.sqrt β⌋₊ : ℝ) := (le_max_right _ _).trans hRδ_ge_Rmin
      rw [inv_eq_one_div, div_le_div_iff₀ hRpos (by positivity)]
      have hge' := (div_le_iff₀ hη).mp hge
      linarith
    calc Cα1 * K_S * (A : ℝ) ^ M * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ))
        = Ws * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := rfl
      _ ≤ Ws * (η / (3 * Ws)) := mul_le_mul_of_nonneg_left (hpow1.trans hinv_le) hWs_pos.le
      _ = η / 3 := by field_simp [hWs_pos.ne']
  linarith

/-- **Uniform factorial-moment TV convergence (§8.2)**! -/
theorem factorial_moment_tv_converge (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : 0 < C)
    (p l : ℕ) (hp : 1 ≤ p) (hl : 1 ≤ l) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ (β : ℝ), b ≤ β →
      ∀ (I : InterchangeData d β) (R : RWData d) (B : Finset (Lat d)),
        (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2) →
        ∀ (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → Lat d))),
          (∀ i, MeasurableSet (D i)) →
          (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
          (∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ shiftA a j ∈ D i)) →
          ∑ c : Fin p → Fin m,
            |(∫ ω, (ordCount (countNatLe I B D l ω) c : ℝ) ∂I.μ) -
              ∏ a : Fin p, rateLeR R β B D l (c a)| ≤ ε := by
  let N_k : ℕ := l ^ p
  have hNk_pos : 0 < N_k := Nat.pow_pos (by omega)
  let η : ℝ := ε / (N_k : ℝ)
  have hη_pos : 0 < η := div_pos hε (Nat.cast_pos.mpr hNk_pos)
  -- For each `k : Fin p → Fin l`, get `b_k > 1` with `c`-sum error `≤ η`!
  have hper_k : ∀ k : Fin p → Fin l, ∃ bk : ℝ, 1 < bk ∧ ∀ (β : ℝ), bk ≤ β →
      ∀ (I : InterchangeData d β) (R : RWData d) (B : Finset (Lat d)),
        (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2) →
        ∀ (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → Lat d))),
          (∀ i, MeasurableSet (D i)) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
          ∑ c : Fin p → Fin m,
            |(∑' z : Zinj B k, weightOfZ B k z.1.1 *
                (I.μ (End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal) -
             (∑' z : Zall B k, weightOfZ B k z.1 *
                ((Measure.pi (fun _ : Fin (totalLen k) => R.ν))
                  (End_rw R β z.1 (fun u => z.1 (cycPerm k u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal)| ≤ η := by
    intro k
    obtain ⟨K_L, K_Ca, K_Cb, K_S, hKL, hKCa, hKCb, hKS, h3reg⟩ := fixed_k_3regime_bound hd hp k
    obtain ⟨A, δ, bk, hA1, hδ0, hδ1, hbk1, hbk⟩ :=
      choose_A_delta_b hd (M := (totalLen k - p) * d) hKL hKCa hKCb hKS
        (Cα1 := C ^ p) (Cα2 := C ^ (p - 1)) (by positivity) (by positivity) hη_pos
    refine ⟨bk, hbk1, fun β hβ I R B hB m D hDm hDdisj => ?_⟩
    have hβ1 : 1 ≤ β := (le_of_lt hbk1).trans hβ
    have hβ0 : 0 < β := by linarith
    obtain ⟨hRδ, hsum_le⟩ := hbk β hβ
    have hα_le : (B.card : ℝ) * β ^ (-((d : ℝ) / 2)) ≤ C := by
      have hcancel : β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero]
      calc (B.card : ℝ) * β ^ (-((d : ℝ) / 2))
          ≤ (C * β ^ ((d : ℝ) / 2)) * β ^ (-((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hβ0.le _)
        _ = C := by linear_combination C * hcancel
    have hα_nn : 0 ≤ (B.card : ℝ) * β ^ (-((d : ℝ) / 2)) := by positivity
    have hw_bd : ∀ z : Fin (totalLen k) → Lat d, 0 ≤ weightOfZ B k z ∧ weightOfZ B k z ≤ 1 := fun z =>
      ⟨weightOfZ_nonneg B k z, by
        unfold weightOfZ
        refine prod_le_one_nonneg (fun a _ => by positivity) (fun a _ => ?_)
        by_cases h0 : hitsOfZ B k z a = 0
        · simp [h0]
        · exact div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_ne_zero h0) (by positivity)⟩
    have h3 := h3reg A hA1 δ hδ0 hδ1 β hβ1 hRδ I R B m D hDm hDdisj (weightOfZ B k) hw_bd
    dsimp only at h3
    have hαp : ((B.card : ℝ) * β ^ (-((d : ℝ) / 2))) ^ p ≤ C ^ p := pow_le_pow_left₀ hα_nn hα_le p
    have hαpm1 : ((B.card : ℝ) * β ^ (-((d : ℝ) / 2))) ^ (p - 1) ≤ C ^ (p - 1) := pow_le_pow_left₀ hα_nn hα_le (p - 1)
    have ht1 : ((B.card : ℝ) * β ^ (-((d : ℝ) / 2))) ^ p * K_L *
        (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ ((totalLen k - p) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) ≤
        C ^ p * K_L * (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ ((totalLen k - p) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαp hKL.le) (tsum_nonneg fun _ => by positivity)
    have ht2 : ((B.card : ℝ) * β ^ (-((d : ℝ) / 2))) ^ p * K_Ca * (A : ℝ) ^ ((totalLen k - p) * d) *
        (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d ≤
        C ^ p * K_Ca * (A : ℝ) ^ ((totalLen k - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαp hKCa.le) (by positivity)) (by positivity)
    have ht3 : (if 2 ≤ p then ((B.card : ℝ) * β ^ (-((d : ℝ) / 2))) ^ (p - 1) * K_Cb * (A : ℝ) ^ ((totalLen k - p) * d) *
          (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d else 0) ≤
        C ^ (p - 1) * K_Cb * (A : ℝ) ^ ((totalLen k - p) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d := by
      split_ifs
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαpm1 hKCb.le) (by positivity)) (by positivity)
      · positivity
    have ht4 : (if 2 ≤ totalLen k then ((B.card : ℝ) * β ^ (-((d : ℝ) / 2))) ^ p * K_S * (A : ℝ) ^ ((totalLen k - p) * d) *
          (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) else 0) ≤
        C ^ p * K_S * (A : ℝ) ^ ((totalLen k - p) * d) * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
      split_ifs
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαp hKS.le) (by positivity)) (by positivity)
      · positivity
    linarith
  choose bk hbk1 hbk_bd using hper_k
  let b : ℝ := max 2 ((Finset.univ : Finset (Fin p → Fin l)).sup' ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩ bk)
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  refine ⟨b, hb1, fun β hβ I R B hB m D hDm hDdisj hshift => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hbk_le : ∀ k : Fin p → Fin l, bk k ≤ β := fun k =>
    (Finset.le_sup' bk (Finset.mem_univ k)).trans ((le_max_right _ _).trans hβ)
  have hrew : ∀ c : Fin p → Fin m,
      |(∫ ω, (ordCount (countNatLe I B D l ω) c : ℝ) ∂I.μ) - ∏ a : Fin p, rateLeR R β B D l (c a)| ≤
      ∑ k : Fin p → Fin l,
        |(∑' z : Zinj B k, weightOfZ B k z.1.1 *
            (I.μ (End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal) -
         (∑' z : Zall B k, weightOfZ B k z.1 *
            ((Measure.pi (fun _ : Fin (totalLen k) => R.ν))
              (End_rw R β z.1 (fun u => z.1 (cycPerm k u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal)| := fun c => by
    rw [integral_ordCount_countNatLe hβ0 I B D hDm hDdisj hshift c, prod_rateLeR_eq_sum hβ0 R B D hDm c,
      ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ c : Fin p → Fin m, |(∫ ω, (ordCount (countNatLe I B D l ω) c : ℝ) ∂I.μ) - ∏ a : Fin p, rateLeR R β B D l (c a)|
      ≤ ∑ c : Fin p → Fin m, ∑ k : Fin p → Fin l,
          |(∑' z : Zinj B k, weightOfZ B k z.1.1 *
              (I.μ (End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal) -
           (∑' z : Zall B k, weightOfZ B k z.1 *
              ((Measure.pi (fun _ : Fin (totalLen k) => R.ν))
                (End_rw R β z.1 (fun u => z.1 (cycPerm k u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal)| :=
        Finset.sum_le_sum fun c _ => hrew c
    _ = ∑ k : Fin p → Fin l, ∑ c : Fin p → Fin m, _ := Finset.sum_comm
    _ ≤ ∑ _k : Fin p → Fin l, η := Finset.sum_le_sum fun k _ => hbk_bd k β (hbk_le k) I R B hB m D hDm hDdisj
    _ = ((Finset.univ : Finset (Fin p → Fin l)).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N_k : ℝ) * (ε / (N_k : ℝ)) := by simp [N_k, η]
    _ = ε := mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hNk_pos.ne')

/-- **Single-site return convergence (for §8.4 cutoff removal)**:
`β^(d/2) * |(I.μ {ω | hitI I ω {x} x x (n + 1)}).toReal - (R.ν {ξ | rwPos R x ξ ((n + 1) * β) = x}).toReal| ≤ ε`. -/
theorem single_site_return_converge (d : ℕ) (hd : 3 ≤ d) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ (β : ℝ), b ≤ β →
      ∀ (I : InterchangeData d β) (R : RWData d) (x : Lat d),
        β ^ ((d : ℝ) / 2) *
          |(I.μ {ω | hitI I ω {x} x x (n + 1)}).toReal -
            (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal| ≤ ε := by
  let kn : Fin 1 → Fin (n + 1) := fun _ => ⟨n, Nat.lt_succ_self n⟩
  have htot : totalLen kn = n + 1 := by unfold totalLen; simp [kn]
  obtain ⟨K_L, K_Ca, K_Cb, K_S, hKL, hKCa, hKCb, hKS, h3reg⟩ := fixed_k_3regime_bound hd (p := 1) le_rfl kn
  obtain ⟨A, δ, b, hA1, hδ0, hδ1, hb1, hb_bd⟩ :=
    choose_A_delta_b hd (M := (totalLen kn - 1) * d) hKL hKCa hKCb hKS
      (Cα1 := 1) (Cα2 := 1) one_pos one_pos hε
  refine ⟨b, hb1, fun β hβ I R x => ?_⟩
  have hβ1 : 1 ≤ β := (le_of_lt hb1).trans hβ
  have hβ0 : 0 < β := by linarith
  obtain ⟨hRδ, hsum_le⟩ := hb_bd β hβ
  let B : Finset (Lat d) := {x}
  let D : Fin 1 → Set (ℕ × (ℚ → Lat d)) := fun _ => Set.univ
  have hDm : ∀ i : Fin 1, MeasurableSet (D i) := fun _ => MeasurableSet.univ
  have hDdisj : ∀ i j : Fin 1, i ≠ j → Disjoint (D i) (D j) := fun i j hij => absurd (Subsingleton.elim i j) hij
  -- Identify `{ω | hitI I ω {x} x x (n + 1)}` as countable disjoint union of `End_int` over `Zinj {x} kn`!
  have hhit_eq : (I.μ {ω | hitI I ω {x} x x (n + 1)}).toReal =
      ∑' z : Zinj B kn, (I.μ (End_int I z.1.1 (fun u => z.1.1 (cycPerm kn u)) ∩
        (pathX I z.1.1) ⁻¹' colorEvent D kn (fun _ => 0))).toReal := by
    have hcol_univ : ∀ z : Zinj B kn, (pathX I z.1.1) ⁻¹' colorEvent D kn (fun _ => 0) = Set.univ := fun _ => by
      ext ω; simp [colorEvent, D]
    have hdisj : Pairwise (Function.onFun Disjoint fun z : Zinj B kn => End_int I z.1.1 (fun u => z.1.1 (cycPerm kn u))) := by
      intro z1 z2 hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
      apply hne; apply Subtype.ext; apply Subtype.ext; funext u
      conv_lhs => rw [← Equiv.apply_symm_apply (blockEquiv kn) u]
      conv_rhs => rw [← Equiv.apply_symm_apply (blockEquiv kn) u]
      rcases (blockEquiv kn).symm u with ⟨a, ⟨jv, hjv⟩⟩
      have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
      induction jv with
      | zero =>
        have h1x : z1.1.1 (blockEquiv kn ⟨0, 0⟩) = x := Finset.mem_singleton.mp (z1.2 0)
        have h2x : z2.1.1 (blockEquiv kn ⟨0, 0⟩) = x := Finset.mem_singleton.mp (z2.2 0)
        exact h1x.trans h2x.symm
      | succ jv ih =>
        have hjv' : jv < (kn 0).1 + 1 := by omega
        have hs1 := h1 (blockEquiv kn ⟨0, ⟨jv, hjv'⟩⟩)
        have hs2 := h2 (blockEquiv kn ⟨0, ⟨jv, hjv'⟩⟩)
        dsimp only at hs1 hs2
        rw [cycPerm_apply] at hs1 hs2
        have hmod : cycNext (Nat.succ_pos (kn 0).1) ⟨jv, hjv'⟩ = ⟨jv + 1, hjv⟩ := Fin.ext (Nat.mod_eq_of_lt hjv)
        rw [hmod] at hs1 hs2
        rw [← hs1, ← hs2, ih hjv']
    have hunion : {ω | hitI I ω {x} x x (n + 1)} = ⋃ z : Zinj B kn, End_int I z.1.1 (fun u => z.1.1 (cycPerm kn u)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hhit
        let f : Fin (totalLen kn) → Lat d := fun u => orbitI I ω ((blockEquiv kn).symm u).2.1 x
        have hf_inj : Function.Injective f := fun u1 u2 heq => by
          apply (blockEquiv kn).symm.injective
          set s1 := (blockEquiv kn).symm u1 with hs1
          set s2 := (blockEquiv kn).symm u2 with hs2
          have heq' : orbitI I ω s1.2.1 x = orbitI I ω s2.2.1 x := by
            dsimp only [f] at heq; rw [← hs1, ← hs2] at heq; exact heq
          have ha : s1.1 = s2.1 := Subsingleton.elim _ _
          rcases s1 with ⟨a1, j1⟩; rcases s2 with ⟨a2, j2⟩; dsimp only at ha heq'; subst ha
          have ha0 : a1 = 0 := Subsingleton.elim _ _; subst ha0
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          exact hitI_orbit_inj I ω hhit j1.2 j2.2 heq'
        refine ⟨⟨⟨f, hf_inj⟩, fun a => ?_⟩, fun u => ?_⟩
        · rw [Subsingleton.elim a 0]; dsimp only [f]; rw [Equiv.symm_apply_apply]; exact Finset.mem_singleton.mpr rfl
        · have hu : ∃ s : BlockIdx kn, blockEquiv kn s = u := ⟨(blockEquiv kn).symm u, Equiv.apply_symm_apply _ _⟩
          obtain ⟨⟨a, j⟩, rfl⟩ := hu
          dsimp only; rw [Subsingleton.elim a 0, cycPerm_apply]; dsimp only [f]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          change I.π β ω (orbitI I ω j.1 x) = orbitI I ω ((j.1 + 1) % (n + 1)) x
          rw [orbitI_mod I ω hhit.2.1]; unfold orbitI; rw [Function.iterate_succ_apply']
      · rintro ⟨z, hend⟩
        have hz0 : z.1.1 (blockEquiv kn ⟨0, 0⟩) = x := Finset.mem_singleton.mp (z.2 0)
        have horb : ∀ m : ℕ, orbitI I ω m x = z.1.1 (blockEquiv kn ⟨0, ⟨m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩) := fun m => by
          induction m with
          | zero => simp [orbitI, hz0]
          | succ m ih =>
            rw [orbitI, Function.iterate_succ_apply', ← orbitI, ih]
            have h1 := hend (blockEquiv kn ⟨0, ⟨m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩)
            dsimp only at h1; rw [cycPerm_apply] at h1; rw [h1]
            exact congrArg (fun j : Fin (n + 1) => z.1.1 (blockEquiv kn ⟨0, j⟩))
              (Fin.ext (Nat.mod_add_mod m (n + 1) 1))
        refine ⟨Nat.succ_pos n, ?_, fun m hm0 hmlt hmem => ?_⟩
        · rw [horb (n + 1)]; convert hz0; exact Nat.mod_self (n + 1)
        · have hx' : orbitI I ω m x = x := Finset.mem_singleton.mp hmem
          rw [horb m, ← hz0] at hx'
          have h1 := (blockEquiv kn).injective (z.1.2 hx')
          have h2 : (⟨m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin ((kn 0).1 + 1)) = 0 :=
            eq_of_heq (Sigma.mk.inj_iff.mp h1).2
          have h3 : m % (n + 1) = 0 := congrArg Fin.val h2
          rw [Nat.mod_eq_of_lt hmlt] at h3; omega
    simp_rw [hcol_univ, Set.inter_univ]
    rw [hunion, measure_iUnion hdisj fun z => measurableSet_End_int I z.1.1 _]
    exact ENNReal.tsum_toReal_eq fun z => measure_ne_top I.μ _
  -- Identify `(R.ν {ξ | rwPos R x ξ ((n + 1) * β) = x}).toReal` via `rw_multi_segment_law` with `f = 1`!
  have hrw_eq : (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal =
      ∑' z : Zall B kn, ((Measure.pi (fun _ : Fin (totalLen kn) => R.ν))
        (End_rw R β z.1 (fun u => z.1 (cycPerm kn u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D kn (fun _ => 0))).toReal := by
    have h1 := rw_multi_segment_law R hβ0 n x (f := fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
    have hLHS : (∫ ξ, (if rwPos R x ξ (((n : ℝ) + 1) * β) = x then (1 : ℝ) else 0) ∂R.ν) =
        (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal := by
      have hind : (fun ξ => if rwPos R x ξ (((n : ℝ) + 1) * β) = x then (1 : ℝ) else 0) =
          ({ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).indicator (fun _ => (1 : ℝ)) := by funext ξ; simp [Set.indicator]
      have hm : MeasurableSet {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x} :=
        (measurable_rwPos R x _) (MeasurableSet.singleton x)
      rw [hind, integral_indicator_const _ hm, smul_eq_mul, mul_one, Measure.real]
    rw [← hLHS, h1]
    -- Reindex `{z : Fin (n + 1) → Lat d // z 0 = x} ≃ Zall B kn`!
    let e : {z : Fin (n + 1) → Lat d // z 0 = x} ≃ Zall B kn :=
      { toFun := fun z => ⟨fun u => z.1 ((blockEquiv kn).symm u).2, fun a => by
          dsimp only; rw [Subsingleton.elim a 0, Equiv.symm_apply_apply]; exact Finset.mem_singleton.mpr z.2⟩
        invFun := fun z => ⟨fun j => z.1 (blockEquiv kn ⟨0, j⟩), Finset.mem_singleton.mp (z.2 0)⟩
        left_inv := fun z => Subtype.ext (funext fun j => by dsimp only; rw [Equiv.symm_apply_apply])
        right_inv := fun z => Subtype.ext (funext fun u => by
          dsimp only
          generalize hs : (blockEquiv kn).symm u = s
          have hu : u = blockEquiv kn s := hs.symm ▸ (Equiv.apply_symm_apply (blockEquiv kn) u).symm
          rcases s with ⟨a, j⟩
          have ha : a = 0 := Subsingleton.elim a 0; subst ha
          rw [hu]) }
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun z => ?_
    have hind : (fun ξ' : Fin (n + 1) → R.Ξ =>
        if ∀ j : Fin (n + 1), rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos n) j) then (1 : ℝ) else 0) =
        (End_rw R β z.1 (fun j => z.1 (cycNext (Nat.succ_pos n) j))).indicator (fun _ => (1 : ℝ)) := by
      funext ξ'
      by_cases h : ∀ j : Fin (n + 1), rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos n) j) <;>
        simp [Set.indicator, End_rw, h]
    rw [hind, integral_indicator_const _ (measurableSet_End_rw R β z.1 _), smul_eq_mul, mul_one, Measure.real]
    have hcol_univ : (pathY R β (e z).1) ⁻¹' colorEvent D kn (fun _ => 0) = Set.univ := by ext ξ; simp [colorEvent, D]
    rw [hcol_univ, Set.inter_univ]
    have hmeas_eq := measure_pi_blockEquiv R kn
      (fun _ : Fin 1 => End_rw R β z.1 (fun j => z.1 (cycNext (Nat.succ_pos n) j)))
      (fun _ : Fin 1 => measurableSet_End_rw R β z.1 _)
    have hprod1 : (∏ _a : Fin 1, (Measure.pi (fun _ : Fin (n + 1) => R.ν))
        (End_rw R β z.1 (fun j => z.1 (cycNext (Nat.succ_pos n) j)))) =
        (Measure.pi (fun _ : Fin (n + 1) => R.ν)) (End_rw R β z.1 (fun j => z.1 (cycNext (Nat.succ_pos n) j))) := by
      simp
    rw [hprod1] at hmeas_eq
    rw [← hmeas_eq]; congr 2
    have he_app : ∀ j : Fin (n + 1), (e z).1 (blockEquiv kn ⟨0, j⟩) = z.1 j := fun j => by
      change z.1 ((blockEquiv kn).symm (blockEquiv kn ⟨0, j⟩)).2 = z.1 j
      rw [Equiv.symm_apply_apply]
    ext ξ
    change (∀ a : Fin 1, ∀ j : Fin (n + 1), rwPos R (z.1 j) (ξ (blockEquiv kn ⟨a, j⟩)) β = z.1 (cycNext (Nat.succ_pos n) j)) ↔
      (∀ u : Fin (totalLen kn), rwPos R ((e z).1 u) (ξ u) β = (e z).1 (cycPerm kn u))
    constructor
    · intro h u
      have hu : ∃ s : BlockIdx kn, blockEquiv kn s = u := ⟨(blockEquiv kn).symm u, Equiv.apply_symm_apply _ _⟩
      obtain ⟨⟨a, j⟩, rfl⟩ := hu
      rw [Subsingleton.elim a 0, cycPerm_apply, he_app j, he_app (cycNext (Nat.succ_pos n) j)]
      exact h 0 j
    · intro h a j
      rw [Subsingleton.elim a 0]
      have h1 := h (blockEquiv kn ⟨0, j⟩)
      rw [cycPerm_apply, he_app j, he_app (cycNext (Nat.succ_pos n) j)] at h1
      exact h1
  -- Apply `fixed_k_3regime_bound` with `w = fun _ => 1` and multiply by `β^(d/2)`!
  have h3 := h3reg A hA1 δ hδ0 hδ1 β hβ1 hRδ I R B 1 D hDm hDdisj (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  dsimp only at h3
  have hLHS_eq : (∑ c : Fin 1 → Fin 1,
      |(∑' z : Zinj B kn, (1 : ℝ) * (I.μ (End_int I z.1.1 (fun u => z.1.1 (cycPerm kn u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D kn c)).toReal) -
       (∑' z : Zall B kn, (1 : ℝ) * ((Measure.pi (fun _ : Fin (totalLen kn) => R.ν))
         (End_rw R β z.1 (fun u => z.1 (cycPerm kn u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D kn c)).toReal)|) =
      |(I.μ {ω | hitI I ω {x} x x (n + 1)}).toReal - (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal| := by
    have huniq : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ => 0} := by
      ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext a; exact Subsingleton.elim (c a) 0
    rw [huniq, Finset.sum_singleton]
    simp_rw [one_mul]
    rw [hhit_eq, hrw_eq]
  rw [hLHS_eq] at h3
  have hBcard : (B.card : ℝ) = 1 := by simp [B]
  simp only [hBcard, one_mul, pow_one, show ¬ (2 ≤ (1 : ℕ)) by omega, ↓reduceIte, add_zero] at h3
  have hcancel : β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hβ0.le ((d : ℝ) / 2))
  have hterm4_le : (if 2 ≤ totalLen kn then 1 * K_S * (A : ℝ) ^ ((totalLen kn - 1) * d) * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) else 0) ≤
      1 * K_S * (A : ℝ) ^ ((totalLen kn - 1) * d) * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
    split_ifs <;> [exact le_rfl; positivity]
  have hcb_nn : 0 ≤ (1 : ℝ) * K_Cb * (A : ℝ) ^ ((totalLen kn - 1) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d := by positivity
  calc β ^ ((d : ℝ) / 2) * |(I.μ {ω | hitI I ω {x} x x (n + 1)}).toReal - (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal|
      ≤ 1 * K_L * (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ ((totalLen kn - 1) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) +
        1 * K_Ca * (A : ℝ) ^ ((totalLen kn - 1) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d +
        (if 2 ≤ totalLen kn then 1 * K_S * (A : ℝ) ^ ((totalLen kn - 1) * d) * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ)) else 0) := by
          refine hmul.trans_eq ?_
          split_ifs
          · linear_combination
              (K_L * (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ ((totalLen kn - 1) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) +
               K_Ca * (A : ℝ) ^ ((totalLen kn - 1) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d +
               K_S * (A : ℝ) ^ ((totalLen kn - 1) * d) * (⌊δ * Real.sqrt β⌋₊ : ℝ) ^ ((2 : ℝ) - (d : ℝ))) * hcancel
          · linear_combination
              (K_L * (∑' s : ℕ, ((s + A + 1 : ℕ) : ℝ) ^ ((totalLen kn - 1) * d) * Real.exp (-(((s + A : ℕ) : ℝ) / 4))) +
               K_Ca * (A : ℝ) ^ ((totalLen kn - 1) * d) * (2 * δ + β ^ (-(1 / 2 : ℝ))) ^ d) * hcancel
    _ ≤ ε := by linarith

end
end TothPTL