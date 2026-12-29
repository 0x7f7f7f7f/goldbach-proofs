import Conjectures.Collatz.InverseUniformGrowth.G094
import Mathlib.Analysis.SpecialFunctions.Pow.Real
section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset Real

 
def PowerAt (μ : ℕ → ℝ) (P : ℕ) (C : ℝ) (b : ℕ) : Prop :=
  ∀ x : ℕ, ((b - x : ℕ) : ℝ) ≤ C * (1 + mass μ x b) ^ P

theorem powerAt_mono {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {P b : ℕ} {C D : ℝ} (h : PowerAt μ P C b) (hCD : C ≤ D) : PowerAt μ P D b := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right hCD
    (pow_nonneg (add_nonneg zero_le_one (mass_nonneg hμ x b)) P))

 
theorem gap_root {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {P b : ℕ} {C : ℝ} (hP : P ≠ 0) (hC : 0 ≤ C) (h : PowerAt μ P C b) (x : ℕ) :
    ((b - x : ℕ) : ℝ) ^ (P : ℝ)⁻¹ ≤ C ^ (P : ℝ)⁻¹ * (1 + mass μ x b) := by
  have hbase := add_nonneg zero_le_one (mass_nonneg hμ x b)
  have ht := rpow_le_rpow (by positivity) (h x) (by positivity : 0 ≤ (P : ℝ)⁻¹)
  rwa [mul_rpow hC (pow_nonneg hbase P), pow_rpow_inv_natCast hbase hP] at ht

 
theorem sum_mass_disjoint {ι : Type*} {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (S : Finset ι) (x b : ι → ℕ) {N : ℕ}
    (hdis : (↑S : Set ι).PairwiseDisjoint (fun i => Ioc (x i) (b i)))
    (hN : ∀ i ∈ S, b i ≤ N) :
    ∑ i ∈ S, mass μ (x i) (b i) ≤ mass μ 0 N := by
  unfold mass
  rw [← sum_biUnion hdis]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
  intro t ht
  obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp ht
  exact Ioc_subset_Ioc (Nat.zero_le _) (hN i hi) hi'

theorem sum_gap_powers {ι : Type*} {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (S : Finset ι) (x b : ι → ℕ) {N P : ℕ} {C : ℝ} (hP : P ≠ 0) (hC : 0 ≤ C)
    (hdis : (↑S : Set ι).PairwiseDisjoint (fun i => Ioc (x i) (b i)))
    (hN : ∀ i ∈ S, b i ≤ N) (h : ∀ i ∈ S, PowerAt μ P C (b i)) :
    (∑ i ∈ S, ((b i - x i : ℕ) : ℝ) ^ (P : ℝ)⁻¹) ≤
      C ^ (P : ℝ)⁻¹ * ((S.card : ℝ) + mass μ 0 N) := by
  calc
    _ ≤ ∑ i ∈ S, C ^ (P : ℝ)⁻¹ * (1 + mass μ (x i) (b i)) :=
      sum_le_sum fun i hi => gap_root hμ hP hC (h i hi) (x i)
    _ = C ^ (P : ℝ)⁻¹ * ((S.card : ℝ) + ∑ i ∈ S, mass μ (x i) (b i)) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (sum_mass_disjoint hμ S x b hdis hN) _) (rpow_nonneg hC _)

 
theorem successive_disjoint (x : ℕ → ℕ) (hx : Monotone x) (q : ℕ) :
    (↑(range q) : Set ℕ).PairwiseDisjoint (fun i => Ioc (x i) (x (i + 1))) := by
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  intro t hti htj
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hti
  obtain ⟨h₃, h₄⟩ := mem_Ioc.mp htj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (h₃.not_ge (h₂.trans (hx (Nat.succ_le_of_lt h))))
  · exact (h₁.not_ge (h₄.trans (hx (Nat.succ_le_of_lt h))))

theorem sum_successive_powers {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (x : ℕ → ℕ) (hx : Monotone x) (q : ℕ) {P : ℕ} {C : ℝ} (hP : P ≠ 0) (hC : 0 ≤ C)
    (h : ∀ i < q, PowerAt μ P C (x (i + 1))) :
    (∑ i ∈ range q, ((x (i + 1) - x i : ℕ) : ℝ) ^ (P : ℝ)⁻¹) ≤
      C ^ (P : ℝ)⁻¹ * ((q : ℝ) + mass μ 0 (x q)) := by
  simpa only [card_range] using sum_gap_powers hμ (range q) x (fun i => x (i + 1))
    hP hC (successive_disjoint x hx q)
    (fun _ hi => hx (Nat.succ_le_of_lt (mem_range.mp hi))) (fun i hi => h i (mem_range.mp hi))

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset

 
theorem covered_mass {μ W : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hW : ∀ i, 0 ≤ W i)
    {D : ℝ} (hD : 0 ≤ D) {N : ℕ} {S : Finset ℕ} (hS : ∀ b ∈ S, b ≤ N)
    (hwit : ∀ b ∈ S, ∃ x < b, D * mass μ x b ≤ mass W x b) :
    D * (∑ b ∈ S, μ b) ≤ mass W 0 N := by
  induction N using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty, mul_zero]
      exact mass_nonneg hW _ _
    let b := S.max' hne
    have hb : b ∈ S := S.max'_mem hne
    have hbN := hS b hb
    obtain ⟨x, hxb, hx⟩ := hwit b hb
    let L := S.filter fun i => i ≤ x
    let R := S.filter fun i => ¬ i ≤ x
    have hleft : D * (∑ i ∈ L, μ i) ≤ mass W 0 x :=
      ih x (hxb.trans_le hbN) (fun _ hi => (mem_filter.mp hi).2)
        (fun i hi => hwit i (mem_filter.mp hi).1)
    have hright : (∑ i ∈ R, μ i) ≤ mass μ x b := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
      intro i hi
      obtain ⟨hiS, hix⟩ := mem_filter.mp hi
      exact mem_Ioc.mpr ⟨lt_of_not_ge hix, S.le_max' i hiS⟩
    have hsplit : (∑ i ∈ L, μ i) + (∑ i ∈ R, μ i) = ∑ i ∈ S, μ i :=
      sum_filter_add_sum_filter_not S (fun i => i ≤ x) μ
    rw [← hsplit, mul_add]
    calc
      _ ≤ mass W 0 x + mass W x b := by
        exact add_le_add hleft ((mul_le_mul_of_nonneg_left hright hD).trans hx)
      _ = mass W 0 b := mass_add (Nat.zero_le _) hxb.le
      _ ≤ mass W 0 N := mass_mono hW le_rfl hbN

 
def Controlled (μ W : ℕ → ℝ) (D : ℝ) (b : ℕ) : Prop :=
  ∀ x < b, mass W x b ≤ D * mass μ x b

 
def controlledSet (μ W : ℕ → ℝ) (D : ℝ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (Controlled μ W D)

theorem mem_controlledSet {μ W : ℕ → ℝ} {D : ℝ} {S : Finset ℕ} {b : ℕ} :
    b ∈ controlledSet μ W D S ↔ b ∈ S ∧ Controlled μ W D b := by
  classical
  exact mem_filter

theorem controlledSet_subset (μ W : ℕ → ℝ) (D : ℝ) (S : Finset ℕ) :
    controlledSet μ W D S ⊆ S := fun _ h => (mem_controlledSet.mp h).1

theorem controlled_loss {μ W : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hW : ∀ i, 0 ≤ W i)
    {D : ℝ} (hD : 0 ≤ D) {N : ℕ} {S : Finset ℕ} (hS : ∀ b ∈ S, b ≤ N) :
    D * (∑ b ∈ S \ controlledSet μ W D S, μ b) ≤ mass W 0 N := by
  apply covered_mass hμ hW hD (fun b h => hS b (mem_sdiff.mp h).1)
  intro b hb
  have hbad : ¬ Controlled μ W D b :=
    fun h => (mem_sdiff.mp hb).2 (mem_controlledSet.mpr ⟨(mem_sdiff.mp hb).1, h⟩)
  unfold Controlled at hbad
  push Not at hbad
  obtain ⟨x, hx, h⟩ := hbad
  exact ⟨x, hx, h.le⟩

theorem controlled_budget {μ W : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hW : ∀ i, 0 ≤ W i)
    {D loss : ℝ} (hD : 0 < D) {N : ℕ} {S : Finset ℕ} (hS : ∀ b ∈ S, b ≤ N)
    (hbudget : mass W 0 N ≤ D * loss) :
    (∑ b ∈ S \ controlledSet μ W D S, μ b) ≤ loss :=
  (mul_le_mul_iff_right₀ hD).mp ((controlled_loss hμ hW hD.le hS).trans hbudget)

theorem controlled_window {μ W : ℕ → ℝ} {D : ℝ} {b : ℕ}
    (h : Controlled μ W D b) (r : ℕ) : mass W (b - r) b ≤ D * mass μ (b - r) b := by
  rcases (Nat.sub_le b r).eq_or_lt with he | hl
  · simp [he, mass]
  · exact h _ hl

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset Real

 
def badSet (μ : ℕ → ℝ) (S : Finset ℕ) (ε : ℝ) (a : ℕ) : Finset ℕ :=
  S.filter fun b => exp (ε * a) < (radius μ b a : ℝ)

theorem mem_badSet {μ : ℕ → ℝ} {S : Finset ℕ} {ε : ℝ} {a b : ℕ} :
    b ∈ badSet μ S ε a ↔ b ∈ S ∧ exp (ε * a) < (radius μ b a : ℝ) := mem_filter

 
theorem fixed_row_mass {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ i, μ i ≤ B) (S : Finset ℕ) (a c : ℕ) :
    (∑ b ∈ S with c ∈ Ioc (b - radius μ b a) b, μ b) ≤ (a : ℝ) + B := by
  let T := S.filter fun b => c ∈ Ioc (b - radius μ b a) b
  change (∑ b ∈ T, μ b) ≤ _
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]
    positivity
  let b := T.max' hne
  have hb : b ∈ T := T.max'_mem hne
  have hc := (mem_Ioc.mp (mem_filter.mp hb).2).1
  refine le_trans ?_ (radius_mass_le hB hcap b a)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
  intro i hi
  have hi' := (mem_Ioc.mp (mem_filter.mp hi).2).2
  exact mem_Ioc.mpr ⟨hc.trans_le hi', T.le_max' i hi⟩

 
theorem row_cover {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ i, μ i ≤ B) {a : ℕ} (ha : B ≤ (a : ℝ)) {S R : Finset ℕ}
    (h : ∀ b ∈ S, ∃ c ∈ R, c ∈ Ioc (b - radius μ b a) b) :
    (∑ b ∈ S, μ b) ≤ ∑ _c ∈ R, 2 * (a : ℝ) := by
  calc
    _ ≤ ∑ b ∈ S, ∑ c ∈ R, if c ∈ Ioc (b - radius μ b a) b then μ b else 0 := by
      refine sum_le_sum ?_
      intro b hb
      obtain ⟨c, hc, hw⟩ := h b hb
      have ht := single_le_sum (f := fun i => if i ∈ Ioc (b - radius μ b a) b then μ b else 0)
        (s := R) (fun _ _ => by split <;> first | exact hμ _ | exact le_rfl) hc
      simpa only [ite_eq_left hw] using ht
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro c _
      rw [← sum_filter]
      exact (fixed_row_mass hμ hB hcap S a c).trans (by linarith)

 
theorem dyadic_row_charge {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (J : Finset ℕ)
    (h : ∀ j ∈ J, ε * (↑(2 ^ j : ℕ) : ℝ) / 2 ≤ L) :
    (∑ j ∈ J, 2 * (↑(2 ^ j : ℕ) : ℝ)) ≤ (8 / ε) * L := by
  rcases J.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]
    positivity
  let k := J.max' hne
  have hk : ε * (2 : ℝ) ^ k / 2 ≤ L := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h k (J.max'_mem hne)
  have hsub : J ⊆ range (k + 1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (J.le_max' j hj))
  calc
    _ ≤ ∑ j ∈ range (k + 1), 2 * (↑(2 ^ j : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      simp only [Nat.cast_pow, Nat.cast_ofNat, ← mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hε, pow_succ]
      linarith


 
def RowWitnesses (μ L : ℕ → ℝ) (S R J : Finset ℕ) (ε : ℝ) : Prop :=
  ∀ j ∈ J, ∀ b ∈ badSet μ S ε (2 ^ j), ∃ c ∈ R,
    c ∈ Ioc (b - radius μ b (2 ^ j)) b ∧ ε * (↑(2 ^ j : ℕ) : ℝ) / 2 ≤ L c

 
theorem bad_scale_sum {μ L : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) {B ε : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ i, μ i ≤ B) (hε : 0 < ε) {S R J : Finset ℕ}
    (ha : ∀ j ∈ J, B ≤ (↑(2 ^ j : ℕ) : ℝ)) (hL : ∀ c ∈ R, 0 ≤ L c)
    (hwit : RowWitnesses μ L S R J ε) :
    (∑ j ∈ J, ∑ b ∈ badSet μ S ε (2 ^ j), μ b) ≤ (8 / ε) * ∑ c ∈ R, L c := by
  calc
    _ ≤ ∑ j ∈ J, ∑ c ∈ R,
        if ε * (↑(2 ^ j : ℕ) : ℝ) / 2 ≤ L c then 2 * (↑(2 ^ j : ℕ) : ℝ) else 0 := by
      refine sum_le_sum ?_
      intro j hj
      rw [← sum_filter]
      refine row_cover hμ hB hcap (ha j hj) ?_
      intro b hb
      obtain ⟨c, hc, hwin, hrow⟩ := hwit j hj b hb
      exact ⟨c, mem_filter.mpr ⟨hc, hrow⟩, hwin⟩
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum ?_
      intro c hc
      rw [← sum_filter]
      exact dyadic_row_charge hε (hL c hc) _ (fun _ hj => (mem_filter.mp hj).2)

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset Real

 
theorem common_seed {μ : ℕ → ℝ} {S J : Finset ℕ} {ε loss : ℝ}
    (hJ : J.Nonempty) (hbad : (∑ j ∈ J, ∑ b ∈ badSet μ S ε (2 ^ j), μ b) ≤ J.card * loss) :
    ∃ j ∈ J, ∃ E ⊆ S, (∑ b ∈ S \ E, μ b) ≤ loss ∧
      ∀ b ∈ E, (radius μ b (2 ^ j) : ℝ) ≤ exp (ε * (↑(2 ^ j : ℕ) : ℝ)) := by
  have hsum : (∑ j ∈ J, ∑ b ∈ badSet μ S ε (2 ^ j), μ b) ≤ ∑ _j ∈ J, loss := by
    simpa only [sum_const, nsmul_eq_mul] using hbad
  obtain ⟨j, hj, hj'⟩ := exists_le_of_sum_le hJ hsum
  let T := badSet μ S ε (2 ^ j)
  refine ⟨j, hj, S \ T, sdiff_subset, ?_, ?_⟩
  · have heq : S \ (S \ T) = T := by
      ext b
      change b ∈ S \ (S \ badSet μ S ε (2 ^ j)) ↔ b ∈ badSet μ S ε (2 ^ j)
      simp only [mem_sdiff, mem_badSet]
      tauto
    rw [heq]
    exact hj'
  · intro b hb
    have hh := mem_sdiff.mp hb
    exact not_lt.mp fun h => hh.2 (mem_badSet.mpr ⟨hh.1, h⟩)

theorem combine_losses {μ : ℕ → ℝ} {S T E : Finset ℕ} (ht : T ⊆ S) (he : E ⊆ T)
    {x y : ℝ} (h₁ : (∑ b ∈ S \ T, μ b) ≤ x) (h₂ : (∑ b ∈ T \ E, μ b) ≤ y) :
    (∑ b ∈ S \ E, μ b) ≤ x + y := by
  have hs := sum_sdiff (f := μ) ht
  have ht' := sum_sdiff (f := μ) he
  have he' := sum_sdiff (f := μ) (Subset.trans he ht)
  linarith


 
theorem select_endpoints {μ W L : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hW : ∀ i, 0 ≤ W i)
    {ε B D loss : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (hcap : ∀ i, μ i ≤ B) (hD : 0 < D)
    {S R J : Finset ℕ} {N : ℕ} (hJ : J.Nonempty) (hS : ∀ b ∈ S, b ≤ N)
    (ha : ∀ j ∈ J, B ≤ (↑(2 ^ j : ℕ) : ℝ)) (hL : ∀ c ∈ R, 0 ≤ L c)
    (hWloss : mass W 0 N ≤ D * loss)
    (hLloss : (8 / ε) * (∑ c ∈ R, L c) ≤ J.card * loss)
    (hwit : RowWitnesses μ L (controlledSet μ W D S) R J ε) :
    ∃ j ∈ J, ∃ E ⊆ S, (∑ b ∈ S \ E, μ b) ≤ 2 * loss ∧
      ∀ b ∈ E, Controlled μ W D b ∧
        (radius μ b (2 ^ j) : ℝ) ≤ exp (ε * (↑(2 ^ j : ℕ) : ℝ)) := by
  have h₁ := controlled_budget hμ hW hD hS hWloss
  have h₂ := bad_scale_sum hμ hB hcap hε ha hL hwit
  obtain ⟨j, hj, E, he, hl, hr⟩ := common_seed hJ (h₂.trans hLloss)
  have ht := controlledSet_subset μ W D S
  refine ⟨j, hj, E, Subset.trans he ht, ?_, fun b hb => ?_⟩
  · rw [two_mul]
    exact combine_losses ht he h₁ hl
  · exact ⟨(mem_controlledSet.mp (he hb)).2, hr b hb⟩


 
theorem uniform_power {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K)
    {J : Finset ℕ} (hJ : J.Nonempty)
    (hstart : ∀ j ∈ J, K ≤ exp (ε * (↑(2 ^ j : ℕ) : ℝ))) :
    ∃ P : ℕ, 2 ≤ P ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (μ W L : ℕ → ℝ) (B D loss : ℝ) (S R : Finset ℕ) (N : ℕ),
      (∀ i, 0 ≤ μ i) → (∀ i, 0 ≤ W i) → 0 ≤ B → (∀ i, μ i ≤ B) → 0 < D →
      (∀ b ∈ S, b ≤ N) → (∀ j ∈ J, B ≤ (↑(2 ^ j : ℕ) : ℝ)) → (∀ c ∈ R, 0 ≤ L c) →
      mass W 0 N ≤ D * loss → (8 / ε) * (∑ c ∈ R, L c) ≤ J.card * loss →
      RowWitnesses μ L (controlledSet μ W D S) R J ε →
      (∀ b ∈ S, Controlled μ W D b → ∀ j ∈ J, WindowStep μ b ε K (2 ^ j)) →
      ∃ E ⊆ S, (∑ b ∈ S \ E, μ b) ≤ 2 * loss ∧ ∀ b ∈ E, PowerAt μ P C b := by
  obtain ⟨P, hP, hp⟩ := integer_exponent K
  let top := J.max' hJ
  refine ⟨P, hP, exp (ε * (↑(2 ^ top : ℕ) : ℝ)) * 2 ^ P, by positivity, ?_⟩
  intro μ W L B D loss S R N hμ hW hB hcap hD hS ha hL h₁ h₂ hwit hs
  obtain ⟨j, hj, E, he, hl, hseed⟩ :=
    select_endpoints hμ hW hε hB hcap hD hJ hS ha hL h₁ h₂ hwit
  refine ⟨E, he, hl, ?_⟩
  intro b hb
  obtain ⟨hc, hr⟩ := hseed b hb
  have hwindow : PowerAt μ P (exp (ε * (↑(2 ^ j : ℕ) : ℝ)) * 2 ^ P) b :=
    window_span hμ (one_le_pow₀ (by decide)) hK (hstart j hj) hr (hs b (he hb) hc j hj) hp
  refine powerAt_mono hμ hwindow (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hε.le
  exact Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ 2) (J.le_max' j hj))

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset Real


 
def LengthCover (W L : ℕ → ℝ) (R : Finset ℕ) (b : ℕ) : Prop :=
  ∀ r ≤ b, (r : ℝ) ≤ mass W (b - r) b +
    ∑ c ∈ R with c ∈ Ioc (b - r) b, exp (L c)

theorem controlled_radius_mass {μ W : ℕ → ℝ} {b a : ℕ} {B D : ℝ}
    (hc : Controlled μ W D b) (hD : 0 ≤ D) (hB : 0 ≤ B) (hcap : ∀ i, μ i ≤ B)
    (ha : B ≤ (a : ℝ)) : mass W (b - radius μ b a) b ≤ 2 * D * a := by
  calc
    _ ≤ D * mass μ (b - radius μ b a) b := controlled_window hc _
    _ ≤ D * ((a : ℝ) + B) := mul_le_mul_of_nonneg_left (radius_mass_le hB hcap b a) hD
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ha hD]

 
theorem short_rows {W L : ℕ → ℝ} {R : Finset ℕ} {b r : ℕ} {γ T H : ℝ}
    (hW : ∀ i, 0 ≤ W i) (hγ : 0 < γ) (hrow : ∀ c ∈ R, γ ≤ W c)
    (hlen : LengthCover W L R b) (hr : r ≤ b) (hm : mass W (b - r) b ≤ H)
    (hshort : ∀ c ∈ R, c ∈ Ioc (b - r) b → L c ≤ T) :
    (r : ℝ) ≤ H + H / γ * exp T := by
  let U := R.filter fun c => c ∈ Ioc (b - r) b
  have hc : (U.card : ℝ) ≤ H / γ := by
    apply (le_div_iff₀ hγ).mpr
    calc
      _ = ∑ _c ∈ U, γ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ U, W c := sum_le_sum fun c h => hrow c (mem_filter.mp h).1
      _ ≤ mass W (b - r) b :=
        sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun i _ _ => hW i)
      _ ≤ H := hm
  refine (hlen r hr).trans (add_le_add hm ?_)
  calc
    _ ≤ ∑ _c ∈ U, exp T := by
      refine sum_le_sum ?_
      intro c h
      exact exp_le_exp.mpr (hshort c (mem_filter.mp h).1 (mem_filter.mp h).2)
    _ = (U.card : ℝ) * exp T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (exp_pos _).le

 
theorem rowWitnesses_of_lengthCover {μ W L : ℕ → ℝ} {S R J : Finset ℕ}
    {B D ε γ : ℝ} (hW : ∀ i, 0 ≤ W i) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hcap : ∀ i, μ i ≤ B) (hγ : 0 < γ) (hrow : ∀ c ∈ R, γ ≤ W c)
    (hlen : ∀ b ∈ S, LengthCover W L R b)
    (ha : ∀ j ∈ J, B ≤ (↑(2 ^ j : ℕ) : ℝ))
    (hscale : ∀ j ∈ J, let a : ℝ := ↑(2 ^ j : ℕ)
      2 * D * a + (2 * D * a) / γ * exp (ε * a / 2) ≤ exp (ε * a)) :
    RowWitnesses μ L (controlledSet μ W D S) R J ε := by
  intro j hj b hb
  obtain ⟨hb', hbad⟩ := mem_badSet.mp hb
  obtain ⟨hbS, hc⟩ := mem_controlledSet.mp hb'
  have hm := controlled_radius_mass hc hD hB hcap (ha j hj)
  by_contra! hshort
  apply hbad.not_ge
  refine le_trans (short_rows hW hγ hrow (hlen b hbS) (radius_le μ b _) hm ?_) (hscale j hj)
  intro c hc hwin
  exact (hshort c hc hwin).le

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset Real

 
def factor (M t : ℕ) : ℕ := 16 ^ M * t

theorem factor_succ (M t : ℕ) : factor (M + 1) t = 16 * factor M t := by
  simp only [factor, pow_succ', mul_assoc]

theorem factor_mono (t : ℕ) : Monotone (fun M => factor M t) := by
  intro i j hij
  exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide : 1 ≤ 16) hij)

theorem le_factor (M t : ℕ) : t ≤ factor M t := by
  have h := factor_mono t (Nat.zero_le M)
  simpa only [factor, pow_zero, one_mul] using h

 
theorem light_annulus {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i)
    {b M t r : ℕ} {a D : ℝ} (ha : 0 ≤ a) (hm : M ≠ 0) (hM : 64 * D ≤ (M : ℝ))
    (hbudget : mass W (b - factor M t * r) b ≤ 2 * D * a) :
    ∃ u : ℕ, t * r ≤ u ∧ 16 * u ≤ factor M t * r ∧
      mass W (b - 16 * u) (b - u) ≤ a / 32 := by
  let F := fun j => mass W (b - factor j t * r) b
  have hs : (∑ i ∈ range M, (F (i + 1) - F i)) ≤ ∑ _i ∈ range M, a / 32 := by
    rw [sum_range_sub, sum_const, nsmul_eq_mul, card_range]
    have h₁ : F M ≤ 2 * D * a := hbudget
    have h₂ : 0 ≤ F 0 := mass_nonneg hW _ _
    linarith [mul_le_mul_of_nonneg_right hM ha]
  obtain ⟨j, hj, h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm) hs
  have h₁ := Nat.mul_le_mul_right r (le_factor j t)
  have h₂ := Nat.mul_le_mul_right r (factor_mono t (Nat.succ_le_of_lt (mem_range.mp hj)))
  change factor (j + 1) t * r ≤ factor M t * r at h₂
  rw [factor_succ, mul_assoc] at h₂
  refine ⟨factor j t * r, h₁, h₂, ?_⟩
  unfold F at h
  rw [factor_succ, mul_assoc] at h
  have hi : b - 16 * (factor j t * r) ≤ b - factor j t * r := by omega
  have he := mass_add (μ := W) hi (Nat.sub_le _ _)
  linarith


 
theorem failure_budget {μ W : ℕ → ℝ} {a b K r : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hc : Controlled μ W D b) (hK : 1 ≤ K) (hr : radius μ b a = r)
    (hfail : K * r < radius μ b (2 * a)) :
    K * r < b ∧ (a : ℝ) ≤ mass μ (b - r) b ∧ mass W (b - K * r) b ≤ 2 * D * a := by
  have hkb := hfail.trans_le (radius_le μ b (2 * a))
  have hrk : r ≤ K * r := by simpa only [one_mul] using Nat.mul_le_mul_right r hK
  have hhit : (a : ℝ) ≤ mass μ (b - r) b := by
    have h := radius_spec μ b a
    rw [hr] at h
    exact (h.resolve_left (ne_of_lt (hrk.trans_lt hkb))).2.2
  have hrp : 1 ≤ r := hr ▸ radius_pos μ (by omega : 1 ≤ b) a
  have hmiss : mass μ (b - K * r) b ≤ (↑(2 * a : ℕ) : ℝ) := by
    apply le_of_not_gt
    intro h
    exact hfail.not_ge (radius_min (Or.inr ⟨hrp.trans hrk, hkb.le, h.le⟩))
  refine ⟨hkb, hhit, (controlled_window hc _).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hmiss hD).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset Real


 
def AnnulusCharge (μ W : ℕ → ℝ) (b a₀ M t : ℕ) (κ : ℝ) : Prop :=
  ∀ a ≥ a₀, ∀ r : ℕ, (a : ℝ) / 2 ≤ r → factor M t * r < b →
    ∀ u : ℕ, t * r ≤ u → 16 * u ≤ factor M t * r →
    mass W (b - 16 * u) (b - u) ≤ (a : ℝ) / 32 →
    mass μ (b - r) b ≤ 3 * (a : ℝ) / 64 + 2 * log (1 + 2 * factor M t * r) + κ

theorem annulus_cost_lt {K r a₀ a : ℕ} {ε κ : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 32)
    (hslack : 2 * log (1 + 2 * (K : ℝ)) + κ < 57 * (a₀ : ℝ) / 64)
    (ha : a₀ ≤ a) (hr : (r : ℝ) ≤ exp (ε * a)) :
    3 * (a : ℝ) / 64 + 2 * log (1 + 2 * K * r) + κ < (a : ℝ) := by
  have he : 1 ≤ exp (ε * a) := one_le_exp (by positivity)
  have hk : 1 + 2 * (K : ℝ) * r ≤ (1 + 2 * K) * exp (ε * a) := by
    linarith [mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 2 * K)]
  have hlog := log_le_log (by positivity) hk
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
  linarith [Nat.cast_le (α := ℝ) |>.mpr ha,
    mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg (α := ℝ) a)]


 
theorem windowStep_of_annulusCharge {μ W : ℕ → ℝ} {b a₀ M t : ℕ} {ε B D κ : ℝ}
    (hW : ∀ i, 0 ≤ W i) (hD : 0 ≤ D) (hc : Controlled μ W D b)
    (hm : M ≠ 0) (hM : 64 * D ≤ (M : ℝ)) (ht : 1 ≤ t)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 32) (hB : 2 * B ≤ (a₀ : ℝ))
    (hunit : ∀ r ≤ b, mass μ (b - r) b ≤ (r : ℝ) + B)
    (hslack : 2 * log (1 + 2 * (factor M t : ℝ)) + κ < 57 * (a₀ : ℝ) / 64)
    (hcharge : AnnulusCharge μ W b a₀ M t κ) :
    WindowStep μ b ε (factor M t : ℝ) a₀ := by
  intro a ha hr
  change (radius μ b a : ℝ) ≤ exp (ε * a) at hr
  change (radius μ b (2 * a) : ℝ) ≤ (factor M t : ℝ) * radius μ b a
  rw [← Nat.cast_mul, Nat.cast_le]
  by_contra! hfail
  have hK := ht.trans (le_factor M t)
  obtain ⟨hb, hhit, hbudget⟩ := failure_budget hD hc hK rfl hfail
  have hlarge : (a : ℝ) / 2 ≤ (radius μ b a : ℝ) := by
    linarith [hunit _ (radius_le μ b a), Nat.cast_le (α := ℝ) |>.mpr ha]
  obtain ⟨u, hlow, hhigh, hlight⟩ :=
    light_annulus hW (Nat.cast_nonneg a) hm hM hbudget
  have hcst := hcharge a ha _ hlarge hb u hlow hhigh hlight
  exact (annulus_cost_lt hε hε' hslack ha hr).not_ge (hhit.trans hcst)

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset

 
def timed (F : ℕ → ℝ) (τ : ℕ → ℕ) (n t : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 n, if τ j = t then gain F j else 0

theorem timed_nonneg (F : ℕ → ℝ) (τ : ℕ → ℕ) (n t : ℕ) : 0 ≤ timed F τ n t := by
  exact sum_nonneg fun j _ => by split <;> first | exact gain_nonneg _ _ | exact le_rfl

theorem timed_at {τ : ℕ → ℕ} {n j : ℕ} (hτ : StrictMonoOn τ (Set.Iic n))
    (hj : j ∈ Ioc 0 n) (F : ℕ → ℝ) : timed F τ n (τ j) = gain F j := by
  rw [timed, sum_eq_single_of_mem j hj]
  · simp
  intro i hi hij
  have hne : τ i ≠ τ j := fun h =>
    hij (hτ.injOn (mem_Ioc.mp hi).2 (mem_Ioc.mp hj).2 h)
  simp [hne]

theorem timed_cap {τ : ℕ → ℕ} {n : ℕ} {F v : ℕ → ℝ} {B : ℝ}
    (hτ : StrictMonoOn τ (Set.Iic n)) (hB : 0 ≤ B)
    (hv : ∀ j ∈ Ioc 0 n, v j ≤ B)
    (hF : ∀ j ∈ Ioc 0 n, F j ≤ F (j - 1) + v j) (t : ℕ) :
    timed F τ n t ≤ B := by
  by_cases h : ∃ j ∈ Ioc 0 n, τ j = t
  · obtain ⟨j, hj, rfl⟩ := h
    rw [timed_at hτ hj]
    exact (gain_le_max (hF j hj)).trans (max_le (hv j hj) hB)
  · push Not at h
    have hz : timed F τ n t = 0 := sum_eq_zero fun j hj => by simp [h j hj]
    rwa [hz]

 
theorem timed_mass {τ : ℕ → ℕ} {n a b : ℕ} (hτ : StrictMonoOn τ (Set.Iic n))
    (hab : a ≤ b) (hbn : b ≤ n) (F : ℕ → ℝ) :
    mass (timed F τ n) (τ a) (τ b) = running F b - running F a := by
  have hfilter : (Ioc 0 n).filter (fun j => τ j ∈ Ioc (τ a) (τ b)) = Ioc a b := by
    ext j
    constructor
    · intro h
      obtain ⟨hj, hj'⟩ := mem_filter.mp h
      have hjn : j ≤ n := (mem_Ioc.mp hj).2
      obtain ⟨hx, hy⟩ := mem_Ioc.mp hj'
      exact mem_Ioc.mpr ⟨(hτ.lt_iff_lt (hab.trans hbn) hjn).mp hx,
        (hτ.le_iff_le hjn hbn).mp hy⟩
    · intro h
      obtain ⟨hx, hy⟩ := mem_Ioc.mp h
      have hjn := hy.trans hbn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hx, hjn⟩,
        mem_Ioc.mpr ⟨(hτ.lt_iff_lt (hab.trans hbn) hjn).mpr hx,
          (hτ.le_iff_le hjn hbn).mpr hy⟩⟩
  unfold mass timed
  rw [sum_comm]
  simp only [sum_ite_eq]
  rw [← sum_filter, hfilter]
  exact mass_gain hab

theorem timed_charge {τ : ℕ → ℕ} {n a j : ℕ} {F : ℕ → ℝ} {C : ℝ}
    (hτ : StrictMonoOn τ (Set.Iic n)) (haj : a ≤ j) (hj : j ∈ Ioc 0 n)
    (h : 0 < timed F τ n (τ j)) (hjump : F j ≤ F a + C) :
    mass (timed F τ n) (τ a) (τ j) ≤ C := by
  rw [timed_at hτ hj] at h
  rw [timed_mass hτ haj (mem_Ioc.mp hj).2]
  exact record_charge h hjump

theorem timed_total {τ : ℕ → ℕ} {n : ℕ} {F : ℕ → ℝ}
    (hτ : StrictMonoOn τ (Set.Iic n)) (ht : τ 0 = 0) (hF : F 0 = 0) :
    F n ≤ mass (timed F τ n) 0 (τ n) := by
  have h := timed_mass hτ (Nat.zero_le n) le_rfl F
  rw [ht, running, hF, sub_zero] at h
  rw [h]
  exact le_running F n

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset Real




 
theorem finite_windows {ε D γ B κ : ℝ} {a₀ M t : ℕ} {J : Finset ℕ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 32) (hD : 0 < D) (hγ : 0 < γ)
    (hB : 0 ≤ B) (hB₀ : 2 * B ≤ (a₀ : ℝ))
    (hm : M ≠ 0) (hM : 64 * D ≤ (M : ℝ)) (ht : 1 ≤ t)
    (hstart : (factor M t : ℝ) ≤ exp (ε * a₀))
    (hslack : 2 * log (1 + 2 * (factor M t : ℝ)) + κ < 57 * (a₀ : ℝ) / 64)
    (hJ : J.Nonempty) (hseed : ∀ j ∈ J, a₀ ≤ 2 ^ j)
    (hscale : ∀ j ∈ J, let a : ℝ := ↑(2 ^ j : ℕ)
      2 * D * a + (2 * D * a) / γ * exp (ε * a / 2) ≤ exp (ε * a)) :
    ∃ P : ℕ, 2 ≤ P ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (μ W L : ℕ → ℝ) (loss : ℝ) (S R : Finset ℕ) (N : ℕ),
      (∀ i, 0 ≤ μ i) → (∀ i, 0 ≤ W i) → (∀ i, μ i ≤ B) →
      (∀ b ∈ S, b ≤ N) → (∀ c ∈ R, 0 ≤ L c) → (∀ c ∈ R, γ ≤ W c) →
      mass W 0 N ≤ D * loss → (8 / ε) * (∑ c ∈ R, L c) ≤ J.card * loss →
      (∀ b ∈ S, ∀ r ≤ b, mass μ (b - r) b ≤ (r : ℝ) + B) →
      (∀ b ∈ S, LengthCover W L R b) → (∀ b ∈ S, AnnulusCharge μ W b a₀ M t κ) →
      ∃ E ⊆ S, (∑ b ∈ S \ E, μ b) ≤ 2 * loss ∧
        (∑ b ∈ S, μ b) - 2 * loss ≤ ∑ b ∈ E, μ b ∧
        (∀ b ∈ E, PowerAt μ P C b) ∧
        ∀ {ι : Type} (I : Finset ι) (x b : ι → ℕ),
          (↑I : Set ι).PairwiseDisjoint (fun i => Ioc (x i) (b i)) →
          (∀ i ∈ I, b i ∈ E) →
          (∑ i ∈ I, ((b i - x i : ℕ) : ℝ) ^ (P : ℝ)⁻¹) ≤
            C ^ (P : ℝ)⁻¹ * ((I.card : ℝ) + mass μ 0 N) := by
  have hK : 1 ≤ (factor M t : ℝ) := by exact_mod_cast ht.trans (le_factor M t)
  have hstep : ∀ j ∈ J, (factor M t : ℝ) ≤ exp (ε * (↑(2 ^ j : ℕ) : ℝ)) := by
    intro j hj
    exact hstart.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hseed j hj)) hε.le))
  obtain ⟨P, hP, C, hC, hmain⟩ := uniform_power hε hK hJ hstep
  refine ⟨P, hP, C, hC, ?_⟩
  intro μ W L loss S R N hμ hW hcap hS hL hrow h₁ h₂ hunit hlen hcharge
  have ha : ∀ j ∈ J, B ≤ (↑(2 ^ j : ℕ) : ℝ) :=
    fun j hj => le_trans (by linarith : B ≤ (a₀ : ℝ)) (Nat.cast_le.mpr (hseed j hj))
  have hwit := rowWitnesses_of_lengthCover hW hD.le hB hcap hγ hrow hlen ha hscale
  have hdouble : ∀ b ∈ S, Controlled μ W D b → ∀ j ∈ J,
      WindowStep μ b ε (factor M t : ℝ) (2 ^ j) := by
    intro b hb hc j hj a hja
    exact windowStep_of_annulusCharge hW hD.le hc hm hM ht hε.le hε' hB₀
      (hunit b hb) hslack (hcharge b hb) a ((hseed j hj).trans hja)
  obtain ⟨E, he, hl, hs⟩ :=
    hmain μ W L B D loss S R N hμ hW hB hcap hD hS ha hL h₁ h₂ hwit hdouble
  refine ⟨E, he, hl, ?_, hs, ?_⟩
  · linarith [sum_sdiff (f := μ) he]
  · intro ι I x b hdis hb
    exact sum_gap_powers hμ I x b (by omega) hC.le hdis
      (fun i hi => hS _ (he (hb i hi))) (fun i hi => hs _ (hb i hi))

end Ternary.PowerWindows
end
end
