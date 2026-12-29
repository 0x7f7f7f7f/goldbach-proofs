import Mathlib
import Conjectures.TriangleLogSaving.Zd04
import Conjectures.TriangleLogSaving.Ze02

noncomputable section

namespace Uz03Proof

open MeasureTheory Finset Filter Topology ZetaWindow HalfLog
open scoped Classical Real

/-! ### Part 1: Core definitions, ker vector space, uniqueness from Ze02, and rapid cardinal basis -/

def mom (j : ℕ) (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, x ^ (2 * j) * f x

def pos (f : ℝ → ℝ) : Prop := ker f ∧ (∀ x : ℝ, 0 < f x) ∧ mom 0 f = 1

def away (M : Finset ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ M → f (node n) = 0

def basisProp (W : (ℝ → ℝ) → Prop) (d : ℕ) : Prop :=
  ∃ b : Fin d → (ℝ → ℝ), LinearIndependent ℝ b ∧
    ∀ h : ℝ → ℝ, W h ↔ h ∈ Submodule.span ℝ (Set.range b)

lemma ker_zero : ker (0 : ℝ → ℝ) := by
  obtain ⟨b, hb, _⟩ := HalfLog.positive_kernel
  have h := HalfLog.Collision.scale hb 0
  have heq : (fun x : ℝ => (0 : ℝ) * b x) = (0 : ℝ → ℝ) := by ext x; simp
  rwa [heq] at h

lemma ker_add {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) : ker (f + g) :=
  HalfLog.Collision.add hf hg

lemma ker_smul {f : ℝ → ℝ} (a : ℝ) (hf : ker f) : ker (a • f) :=
  HalfLog.Collision.scale hf a

lemma ker_neg {f : ℝ → ℝ} (hf : ker f) : ker (-f) := by
  have h := ker_smul (-1 : ℝ) hf
  have heq : (-1 : ℝ) • f = -f := by ext x; simp
  rwa [heq] at h

lemma ker_sub {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) : ker (f - g) := by
  rw [sub_eq_add_neg]
  exact ker_add hf (ker_neg hg)

lemma mom_zero_fun (j : ℕ) : mom j (0 : ℝ → ℝ) = 0 := by
  simp [mom]

lemma mom_add {f g : ℝ → ℝ} (hf : ker f) (hg : ker g) (j : ℕ) :
    mom j (f + g) = mom j f + mom j g :=
  HalfLog.Collision.moment_add hf hg j

lemma mom_smul (a : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    mom j (a • f) = a * mom j f :=
  HalfLog.Collision.moment_scale f a j

lemma ker_unique_of_nodes {f : ℝ → ℝ} (hf : ker f)
    (hz : ∀ n : ℕ, 1 ≤ n → f (node n) = 0) : f = 0 := by
  obtain ⟨α, C, hα, hC, hze⟩ := Conjectures.TriangleLogSaving.Ze02
  obtain ⟨C0, hC0, hb0⟩ := hf.2.1.2 0
  obtain ⟨C1, hC1, hb1⟩ := hf.2.1.2 1
  obtain ⟨C2, hC2, hb2⟩ := hf.2.1.2 2
  let B : ℝ := max C0 (max C1 C2)
  have hB : 0 < B := lt_of_lt_of_le hC0 (le_max_left _ _)
  let g : ℝ → ℝ := B⁻¹ • f
  have hg : ker g := ker_smul B⁻¹ hf
  have hg_bd : ∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, |iteratedDeriv j g x| ≤ Real.exp (-|x|) := by
    intro j hj x
    have hmul : iteratedDeriv j g x = B⁻¹ * iteratedDeriv j f x := by
      change iteratedDeriv j (fun y => B⁻¹ * f y) x = _
      rw [iteratedDeriv_const_mul_field]
    rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hB)]
    have hCj : |iteratedDeriv j f x| ≤ B * Real.exp (-|x|) := by
      interval_cases j
      · exact (hb0 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · exact (hb1 x).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
      · exact (hb2 x).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
    calc
      B⁻¹ * |iteratedDeriv j f x| ≤ B⁻¹ * (B * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left hCj (inv_pos.mpr hB).le
      _ = Real.exp (-|x|) := by field_simp [hB.ne']
  have hsmall : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∫ x : ℝ, |g x|) ≤ C * δ ^ α := by
    intro δ hδ hδ1
    refine hze δ hδ hδ1 g hg hg_bd fun n hn => ?_
    change |B⁻¹ * f (node n)| ≤ δ
    rw [hz n hn, mul_zero, abs_zero]
    exact hδ.le
  have hint_abs : Integrable (fun x : ℝ => |g x|) := (HalfLog.Collision.integrable hg).abs
  have hcont_abs : Continuous (fun x : ℝ => |g x|) := (hg.2.1.1 0).continuous.abs
  have hint0 : (∫ x : ℝ, |g x|) = 0 := by
    by_contra hne
    have hnn : 0 ≤ ∫ x : ℝ, |g x| := integral_nonneg fun x => abs_nonneg _
    have hpos : 0 < ∫ x : ℝ, |g x| := lt_of_le_of_ne hnn (Ne.symm hne)
    set I := ∫ x : ℝ, |g x|
    let t : ℝ := (I / (2 * C)) ^ α⁻¹
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hpos (by positivity)) _
    let δ : ℝ := min 1 t
    have hδ_pos : 0 < δ := lt_min zero_lt_one ht_pos
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_let : δ ≤ t := min_le_right _ _
    have hpow : δ ^ α ≤ I / (2 * C) := by
      calc
        δ ^ α ≤ t ^ α := Real.rpow_le_rpow hδ_pos.le hδ_let hα.le
        _ = I / (2 * C) := Real.rpow_inv_rpow (div_pos hpos (by positivity)).le hα.ne'
    have h1 := hsmall δ hδ_pos hδ_le1
    have h2 : C * δ ^ α ≤ C * (I / (2 * C)) := mul_le_mul_of_nonneg_left hpow hC.le
    have h3 : C * (I / (2 * C)) = I / 2 := by field_simp [hC.ne']
    linarith
  ext x
  by_contra hfx
  have hgx : |g x| ≠ 0 := by
    rw [abs_ne_zero]
    exact mul_ne_zero (inv_pos.mpr hB).ne' hfx
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hcont_abs hint_abs
    (fun y => abs_nonneg _) hgx
  linarith

def rapidKer (f : ℝ → ℝ) : Prop :=
  ker f ∧ ∀ j : ℕ, ∀ a : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-a * |x|)

lemma rapidKer_zero : rapidKer (0 : ℝ → ℝ) := by
  refine ⟨ker_zero, fun j a => ⟨1, zero_lt_one, fun x => ?_⟩⟩
  have h0 : iteratedDeriv j (0 : ℝ → ℝ) x = 0 := iteratedDeriv_const_zero
  rw [h0, abs_zero]
  positivity

lemma rapidKer_add {f g : ℝ → ℝ} (hf : rapidKer f) (hg : rapidKer g) :
    rapidKer (f + g) := by
  refine ⟨ker_add hf.1 hg.1, fun j a => ?_⟩
  obtain ⟨Cf, hCf, hbf⟩ := hf.2 j a
  obtain ⟨Cg, hCg, hbg⟩ := hg.2 j a
  refine ⟨Cf + Cg, by linarith, fun x => ?_⟩
  have hadd : iteratedDeriv j (f + g) x = iteratedDeriv j f x + iteratedDeriv j g x :=
    iteratedDeriv_add (hf.1.2.1.1 j).contDiffAt (hg.1.2.1.1 j).contDiffAt
  rw [hadd]
  calc
    |iteratedDeriv j f x + iteratedDeriv j g x|
      ≤ |iteratedDeriv j f x| + |iteratedDeriv j g x| := abs_add_le _ _
    _ ≤ Cf * Real.exp (-a * |x|) + Cg * Real.exp (-a * |x|) := add_le_add (hbf x) (hbg x)
    _ = (Cf + Cg) * Real.exp (-a * |x|) := by ring

lemma rapidKer_smul (c : ℝ) {f : ℝ → ℝ} (hf : rapidKer f) : rapidKer (c • f) := by
  refine ⟨ker_smul c hf.1, fun j a => ?_⟩
  obtain ⟨Cf, hCf, hbf⟩ := hf.2 j a
  refine ⟨(|c| + 1) * Cf, by positivity, fun x => ?_⟩
  have hmul : iteratedDeriv j (c • f) x = c * iteratedDeriv j f x := by
    change iteratedDeriv j (fun y => c * f y) x = _
    rw [iteratedDeriv_const_mul_field]
  rw [hmul, abs_mul]
  calc
    |c| * |iteratedDeriv j f x| ≤ (|c| + 1) * (Cf * Real.exp (-a * |x|)) :=
      mul_le_mul (by linarith) (hbf x) (abs_nonneg _) (by positivity)
    _ = ((|c| + 1) * Cf) * Real.exp (-a * |x|) := by ring

lemma rapidKer_sub {f g : ℝ → ℝ} (hf : rapidKer f) (hg : rapidKer g) :
    rapidKer (f - g) := by
  rw [sub_eq_add_neg]
  have hneg : -g = (-1 : ℝ) • g := by ext x; simp
  rw [hneg]
  exact rapidKer_add hf (rapidKer_smul (-1) hg)

lemma rapidKer_sum {ι : Type*} (s : Finset ι) (F : ι → (ℝ → ℝ))
    (hF : ∀ i ∈ s, rapidKer (F i)) : rapidKer (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using rapidKer_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rapidKer_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma packet_rapidKer (k : ℕ) : rapidKer (HalfLog.packet (HalfLog.centered k)) := by
  refine ⟨HalfLog.centered_kernel k, ?_⟩
  have hf := HalfLog.flat_centered k
  have hs := HalfLog.centered_sym k hf (HalfLog.arcInt_centered k)
  exact HalfLog.Regular.packet_bound hf hs

lemma exists_rapid_cardinal : ∀ k : ℕ, 1 ≤ k →
    ∃ f : ℝ → ℝ, rapidKer f ∧ f (node k) = 1 ∧
      ∀ n : ℕ, 1 ≤ n → n ≠ k → f (node n) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let P : ℝ → ℝ := HalfLog.packet (HalfLog.centered k)
    have hP : rapidKer P := packet_rapidKer k
    have hP_diag : P (node k) = Real.exp (node k / 2) * 4 := by
      simpa only [P, ite_true] using HalfLog.packet_node hk le_rfl
    have hP_gt : ∀ n : ℕ, k < n → P (node n) = 0 := by
      intro n hkn
      have hne : k ≠ n := hkn.ne
      simpa only [P, hne, ite_false] using HalfLog.packet_node hk hkn.le
    let ψ : ℕ → (ℝ → ℝ) := fun m =>
      if hm : 1 ≤ m ∧ m < k then (ih m hm.2 hm.1).choose else 0
    have hψ_rk : ∀ m ∈ Finset.Ico 1 k, rapidKer (ψ m) := by
      intro m hm
      have hmk : 1 ≤ m ∧ m < k := Finset.mem_Ico.mp hm
      simp only [ψ, hmk]
      exact (ih m hmk.2 hmk.1).choose_spec.1
    have hψ_diag : ∀ m ∈ Finset.Ico 1 k, ψ m (node m) = 1 := by
      intro m hm
      have hmk : 1 ≤ m ∧ m < k := Finset.mem_Ico.mp hm
      simp only [ψ, hmk]
      exact (ih m hmk.2 hmk.1).choose_spec.2.1
    have hψ_off : ∀ m ∈ Finset.Ico 1 k, ∀ n : ℕ, 1 ≤ n → n ≠ m → ψ m (node n) = 0 := by
      intro m hm n hn hnm
      have hmk : 1 ≤ m ∧ m < k := Finset.mem_Ico.mp hm
      simp only [ψ, hmk]
      exact (ih m hmk.2 hmk.1).choose_spec.2.2 n hn hnm
    let S : ℝ → ℝ := ∑ m ∈ Finset.Ico 1 k, P (node m) • ψ m
    have hS_rk : rapidKer S :=
      rapidKer_sum _ _ fun m hm => rapidKer_smul _ (hψ_rk m hm)
    let g : ℝ → ℝ := P - S
    have hg_rk : rapidKer g := rapidKer_sub hP hS_rk
    have hS_eval : ∀ x : ℝ, S x = ∑ m ∈ Finset.Ico 1 k, P (node m) * ψ m x := by
      intro x
      simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hg_diag : g (node k) = Real.exp (node k / 2) * 4 := by
      change P (node k) - S (node k) = _
      rw [hS_eval, Finset.sum_eq_zero, sub_zero, hP_diag]
      intro m hm
      have hmk : 1 ≤ m ∧ m < k := Finset.mem_Ico.mp hm
      rw [hψ_off m hm k hk hmk.2.ne', mul_zero]
    have hg_pos : 0 < g (node k) := by
      rw [hg_diag]
      positivity
    let f : ℝ → ℝ := (g (node k))⁻¹ • g
    refine ⟨f, rapidKer_smul _ hg_rk, ?_, fun n hn hnk => ?_⟩
    · change (g (node k))⁻¹ * g (node k) = 1
      exact inv_mul_cancel₀ hg_pos.ne'
    · change (g (node k))⁻¹ * (P (node n) - S (node n)) = 0
      rw [hS_eval]
      rcases lt_or_gt_of_ne hnk with hlt | hgt
      · have hn_mem : n ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hn, hlt⟩
        have hsum : (∑ m ∈ Finset.Ico 1 k, P (node m) * ψ m (node n)) = P (node n) := by
          rw [Finset.sum_eq_single n]
          · rw [hψ_diag n hn_mem, mul_one]
          · intro m hm hmn
            rw [hψ_off m hm n hn hmn.symm, mul_zero]
          · intro hnot
            exact absurd hn_mem hnot
        rw [hsum, sub_self, mul_zero]
      · rw [hP_gt n hgt, Finset.sum_eq_zero, sub_zero, mul_zero]
        intro m hm
        have hmk : 1 ≤ m ∧ m < k := Finset.mem_Ico.mp hm
        have hmn : n ≠ m := (lt_trans hmk.2 hgt).ne'
        rw [hψ_off m hm n hn hmn, mul_zero]

def cardFun (k : ℕ) : ℝ → ℝ :=
  if hk : 1 ≤ k then (exists_rapid_cardinal k hk).choose else 0

lemma cardFun_rapidKer {k : ℕ} (hk : 1 ≤ k) : rapidKer (cardFun k) := by
  simp only [cardFun, hk, ↓reduceDIte]
  exact (exists_rapid_cardinal k hk).choose_spec.1

lemma cardFun_diag {k : ℕ} (hk : 1 ≤ k) : cardFun k (node k) = 1 := by
  simp only [cardFun, hk, ↓reduceDIte]
  exact (exists_rapid_cardinal k hk).choose_spec.2.1

lemma cardFun_off {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hnk : n ≠ k) :
    cardFun k (node n) = 0 := by
  simp only [cardFun, hk, ↓reduceDIte]
  exact (exists_rapid_cardinal k hk).choose_spec.2.2 n hn hnk

lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (F : ι → (ℝ → ℝ)) (j : ℕ)
    (hF : ∀ i ∈ s, ContDiff ℝ j (F i)) (x : ℝ) :
    iteratedDeriv j (∑ i ∈ s, F i) x = ∑ i ∈ s, iteratedDeriv j (F i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact iteratedDeriv_const_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_cd : ContDiff ℝ j (∑ i ∈ s, F i) := by
      have h1 : (∑ i ∈ s, F i) = fun y => ∑ i ∈ s, F i y := by
        ext y; simp
      rw [h1]
      exact ContDiff.sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [iteratedDeriv_add (hF a (Finset.mem_insert_self a s)).contDiffAt hsum_cd.contDiffAt,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma subK_add_closed {M : Finset ℕ} {f g : ℝ → ℝ}
    (hf : f ∈ {u : ℝ → ℝ | ker u ∧ away M u}) (hg : g ∈ {u : ℝ → ℝ | ker u ∧ away M u}) :
    f + g ∈ {u : ℝ → ℝ | ker u ∧ away M u} := by
  refine ⟨ker_add hf.1 hg.1, fun n hn hnm => ?_⟩
  change f (node n) + g (node n) = 0
  rw [hf.2 n hn hnm, hg.2 n hn hnm, add_zero]

def subK (M : Finset ℕ) : Submodule ℝ (ℝ → ℝ) :=
  { carrier := {f | ker f ∧ away M f}, add_mem' := subK_add_closed,
    zero_mem' := ⟨ker_zero, fun _ _ _ => rfl⟩,
    smul_mem' := by
      rintro a f ⟨hf, haf⟩
      refine ⟨ker_smul a hf, fun n hn hnm => ?_⟩
      change a * f (node n) = 0
      rw [haf n hn hnm, mul_zero] }

private lemma subW_add_closed {M : Finset ℕ} {f g : ℝ → ℝ}
    (hf : f ∈ {u : ℝ → ℝ | ker u ∧ mom 0 u = 0 ∧ away M u})
    (hg : g ∈ {u : ℝ → ℝ | ker u ∧ mom 0 u = 0 ∧ away M u}) :
    f + g ∈ {u : ℝ → ℝ | ker u ∧ mom 0 u = 0 ∧ away M u} := by
  refine ⟨ker_add hf.1 hg.1, ?_, fun n hn hnm => ?_⟩
  · rw [mom_add hf.1 hg.1 0, hf.2.1, hg.2.1, add_zero]
  · change f (node n) + g (node n) = 0
    rw [hf.2.2 n hn hnm, hg.2.2 n hn hnm, add_zero]

def subW (M : Finset ℕ) : Submodule ℝ (ℝ → ℝ) :=
  { carrier := {f | ker f ∧ mom 0 f = 0 ∧ away M f}, add_mem' := subW_add_closed,
    zero_mem' := ⟨ker_zero, mom_zero_fun 0, fun _ _ _ => rfl⟩,
    smul_mem' := by
      rintro a f ⟨hf, hmf, haf⟩
      refine ⟨ker_smul a hf, ?_, fun n hn hnm => ?_⟩
      · rw [mom_smul, hmf, mul_zero]
      · change a * f (node n) = 0
        rw [haf n hn hnm, mul_zero] }

lemma expand_in_cardFun {M : Finset ℕ} (hM : ∀ n ∈ M, 1 ≤ n)
    {h : ℝ → ℝ} (hh : ker h) (ha : away M h) :
    h = ∑ k ∈ M, h (node k) • cardFun k := by
  let S : ℝ → ℝ := ∑ k ∈ M, h (node k) • cardFun k
  have hS_ker : ker S :=
    (rapidKer_sum M _ fun k hk => rapidKer_smul _ (cardFun_rapidKer (hM k hk))).1
  have hsub : ker (h - S) := ker_sub hh hS_ker
  have hz : ∀ n : ℕ, 1 ≤ n → (h - S) (node n) = 0 := by
    intro n hn
    change h (node n) - S (node n) = 0
    have hSe : S (node n) = ∑ k ∈ M, h (node k) * cardFun k (node n) := by
      simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hSe]
    by_cases hnM : n ∈ M
    · have hsum : (∑ k ∈ M, h (node k) * cardFun k (node n)) = h (node n) := by
        rw [Finset.sum_eq_single n]
        · rw [cardFun_diag (hM n hnM), mul_one]
        · intro k hk hkn
          rw [cardFun_off (hM k hk) hn hkn.symm, mul_zero]
        · intro hnot
          exact absurd hnM hnot
      rw [hsum, sub_self]
    · rw [ha n hn hnM, Finset.sum_eq_zero, sub_self]
      intro k hk
      have hnk : n ≠ k := fun heq => hnM (heq ▸ hk)
      rw [cardFun_off (hM k hk) hn hnk, mul_zero]
  exact sub_eq_zero.mp (ker_unique_of_nodes hsub hz)

def evalK (M : Finset ℕ) : subK M →ₗ[ℝ] (M → ℝ) where
  toFun h k := h.1 (node k.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalK_bijective {M : Finset ℕ} (hM : ∀ n ∈ M, 1 ≤ n) :
    Function.Bijective (evalK M) := by
  constructor
  · intro h₁ h₂ heq
    apply Subtype.ext
    have hsub : ker (h₁.1 - h₂.1) := ker_sub h₁.2.1 h₂.2.1
    have hz : ∀ n : ℕ, 1 ≤ n → (h₁.1 - h₂.1) (node n) = 0 := by
      intro n hn
      change h₁.1 (node n) - h₂.1 (node n) = 0
      by_cases hnm : n ∈ M
      · have hk := congrFun heq ⟨n, hnm⟩
        dsimp only [evalK, LinearMap.coe_mk, AddHom.coe_mk] at hk
        linarith
      · rw [h₁.2.2 n hn hnm, h₂.2.2 n hn hnm, sub_self]
    exact sub_eq_zero.mp (ker_unique_of_nodes hsub hz)
  · intro a
    let f : ℝ → ℝ := ∑ k ∈ M.attach, a k • cardFun k.1
    have hf_ker : ker f :=
      (rapidKer_sum M.attach _ fun k _ => rapidKer_smul _ (cardFun_rapidKer (hM k.1 k.2))).1
    have hf_away : away M f := by
      intro n hn hnm
      simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnk : n ≠ k.1 := fun heq => hnm (heq ▸ k.2)
      rw [cardFun_off (hM k.1 k.2) hn hnk, mul_zero]
    refine ⟨⟨f, hf_ker, hf_away⟩, ?_⟩
    ext ⟨n, hnM⟩
    dsimp only [evalK, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨n, hnM⟩]
    · rw [cardFun_diag (hM n hnM), mul_one]
    · intro k _ hkn
      have hnk : n ≠ k.1 := fun heq => hkn (Subtype.ext heq.symm)
      rw [cardFun_off (hM k.1 k.2) (hM n hnM) hnk, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_attach M ⟨n, hnM⟩) hnot

def mom0K (M : Finset ℕ) : subK M →ₗ[ℝ] ℝ where
  toFun h := mom 0 h.1
  map_add' h₁ h₂ := mom_add h₁.2.1 h₂.2.1 0
  map_smul' a h := by simp [mom_smul]

lemma subW_basis_and_dim {M : Finset ℕ} (hM : ∀ n ∈ M, 1 ≤ n) :
    ∃ d : ℕ, M.card ≤ d + 1 ∧ d ≤ M.card ∧
      basisProp (fun h => ker h ∧ mom 0 h = 0 ∧ away M h) d := by
  let eK : subK M ≃ₗ[ℝ] (M → ℝ) := LinearEquiv.ofBijective (evalK M) (evalK_bijective hM)
  have : FiniteDimensional ℝ (subK M) := eK.symm.finiteDimensional
  have hrankK : Module.finrank ℝ (subK M) = M.card := by
    rw [eK.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  let eW : subW M ≃ₗ[ℝ] LinearMap.ker (mom0K M) :=
    { toFun := fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, h.2.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hleWK : subW M ≤ subK M := fun _ h => ⟨h.1, h.2.2⟩
  have : FiniteDimensional ℝ (subW M) :=
    FiniteDimensional.of_injective (Submodule.inclusion hleWK) (Submodule.inclusion_injective hleWK)
  let d : ℕ := Module.finrank ℝ (subW M)
  have hrankW : d = Module.finrank ℝ (LinearMap.ker (mom0K M)) := eW.finrank_eq
  have hrt := LinearMap.finrank_range_add_finrank_ker (mom0K M)
  have hr_le : Module.finrank ℝ (LinearMap.range (mom0K M)) ≤ 1 := by
    calc
      Module.finrank ℝ (LinearMap.range (mom0K M)) ≤ Module.finrank ℝ ℝ :=
        Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℝ
  refine ⟨d, by omega, by omega, ?_⟩
  let B := Module.finBasis ℝ (subW M)
  refine ⟨fun i => (B i : ℝ → ℝ), ?_, fun h => ?_⟩
  · exact B.linearIndependent.map' (subW M).subtype (Submodule.ker_subtype _)
  · constructor
    · intro hh
      have hmem : (⟨h, hh⟩ : subW M) ∈ Submodule.span ℝ (Set.range B) := by
        rw [B.span_eq]; trivial
      have hmap := Submodule.mem_map_of_mem (f := (subW M).subtype) hmem
      rw [Submodule.map_span] at hmap
      have hrng : (subW M).subtype '' Set.range B = Set.range (fun i => (B i : ℝ → ℝ)) := by
        ext x; simp
      rwa [hrng] at hmap
    · intro hh
      have hle : Submodule.span ℝ (Set.range (fun i => (B i : ℝ → ℝ))) ≤ subW M := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (B i).2
      exact hle hh

lemma uniform_rapid_bound {M : Finset ℕ} (hM : ∀ n ∈ M, 1 ≤ n) :
    ∃ CM : ℝ, 0 < CM ∧ ∀ h : ℝ → ℝ, ker h → away M h → ∀ η : ℝ, 0 < η →
      (∑ n ∈ M, (h (node n)) ^ 2) ≤ η ^ 2 →
      ∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, |iteratedDeriv j h x| ≤ CM * η * Real.exp (-5 * |x|) := by
  have hcard_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, |iteratedDeriv j (cardFun k) x| ≤ C * Real.exp (-5 * |x|) := by
    intro k hk
    obtain ⟨C0, hC0, h0⟩ := (cardFun_rapidKer hk).2 0 5
    obtain ⟨C1, hC1, h1⟩ := (cardFun_rapidKer hk).2 1 5
    obtain ⟨C2, hC2, h2⟩ := (cardFun_rapidKer hk).2 2 5
    refine ⟨max C0 (max C1 C2), lt_of_lt_of_le hC0 (le_max_left _ _), fun j hj x => ?_⟩
    interval_cases j
    · exact (h0 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · exact (h1 x).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
    · exact (h2 x).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
  let Ck : ℕ → ℝ := fun k => if hk : 1 ≤ k then (hcard_bd k hk).choose else 0
  have hCk_pos : ∀ k ∈ M, 0 < Ck k := fun k hk => by
    simp only [Ck, hM k hk, ↓reduceDIte]
    exact (hcard_bd k (hM k hk)).choose_spec.1
  have hCk_bd : ∀ k ∈ M, ∀ j ≤ 2, ∀ x : ℝ,
      |iteratedDeriv j (cardFun k) x| ≤ Ck k * Real.exp (-5 * |x|) := fun k hk => by
    simp only [Ck, hM k hk, ↓reduceDIte]
    exact (hcard_bd k (hM k hk)).choose_spec.2
  let CM : ℝ := 1 + ∑ k ∈ M, Ck k
  have hCM_pos : 0 < CM := by
    have hnn : 0 ≤ ∑ k ∈ M, Ck k := Finset.sum_nonneg fun k hk => (hCk_pos k hk).le
    linarith
  refine ⟨CM, hCM_pos, fun h hh ha η hη hsq j hj x => ?_⟩
  have hexp := expand_in_cardFun hM hh ha
  have hcd : ∀ k ∈ M, ContDiff ℝ j (h (node k) • cardFun k) := fun k hk => by
    change ContDiff ℝ j (fun y => h (node k) • cardFun k y)
    exact ((cardFun_rapidKer (hM k hk)).1.2.1.1 j).const_smul (h (node k))
  have hderiv : iteratedDeriv j h x =
      ∑ k ∈ M, h (node k) * iteratedDeriv j (cardFun k) x := by
    conv_lhs => rw [hexp]
    rw [iteratedDeriv_finset_sum M _ j hcd x]
    refine Finset.sum_congr rfl fun k _ => ?_
    change iteratedDeriv j (fun y => h (node k) * cardFun k y) x = _
    rw [iteratedDeriv_const_mul_field]
  rw [hderiv]
  calc
    |∑ k ∈ M, h (node k) * iteratedDeriv j (cardFun k) x|
      ≤ ∑ k ∈ M, |h (node k) * iteratedDeriv j (cardFun k) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ M, Ck k * η * Real.exp (-5 * |x|) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [abs_mul]
      have hhk_sq : (h (node k)) ^ 2 ≤ η ^ 2 :=
        (Finset.single_le_sum (fun m _ => sq_nonneg (h (node m))) hk).trans hsq
      have hhk_le : |h (node k)| ≤ η := by
        have h1 : |h (node k)| ≤ |η| := sq_le_sq.mp hhk_sq
        rwa [abs_of_pos hη] at h1
      calc
        |h (node k)| * |iteratedDeriv j (cardFun k) x|
          ≤ η * (Ck k * Real.exp (-5 * |x|)) :=
            mul_le_mul hhk_le (hCk_bd k hk j hj x) (abs_nonneg _) hη.le
        _ = Ck k * η * Real.exp (-5 * |x|) := by ring
    _ = (∑ k ∈ M, Ck k) * η * Real.exp (-5 * |x|) := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ CM * η * Real.exp (-5 * |x|) := by
      have h1 : (∑ k ∈ M, Ck k) ≤ CM := by dsimp only [CM]; linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 hη.le) (Real.exp_pos _).le

/-! ### Part 2: Elementary hyperbolic inequalities and the sech-power kernel s_N -/

lemma abs_sinh_le_cosh (u : ℝ) : |Real.sinh u| ≤ Real.cosh u := by
  have hsq : Real.sinh u ^ 2 ≤ Real.cosh u ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq u
    linarith
  have h1 : |Real.sinh u| ≤ |Real.cosh u| := sq_le_sq.mp hsq
  rwa [abs_of_pos (Real.cosh_pos u)] at h1

lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u),
    div_le_one (Real.cosh_pos u)]
  exact abs_sinh_le_cosh u

lemma cosh_add_le (a b : ℝ) : Real.cosh (a + b) ≤ Real.cosh a * Real.exp |b| := by
  rw [Real.cosh_add]
  have h1 : Real.sinh a * Real.sinh b ≤ Real.cosh a * |Real.sinh b| := by
    calc
      Real.sinh a * Real.sinh b ≤ |Real.sinh a * Real.sinh b| := le_abs_self _
      _ = |Real.sinh a| * |Real.sinh b| := abs_mul _ _
      _ ≤ Real.cosh a * |Real.sinh b| :=
        mul_le_mul_of_nonneg_right (abs_sinh_le_cosh a) (abs_nonneg _)
  have h2 : |Real.sinh b| = Real.sinh |b| := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb)]
    · rw [abs_of_nonpos hb, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb)]
  have h3 : Real.cosh b = Real.cosh |b| := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_nonpos hb, Real.cosh_neg]
  calc
    Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b
      ≤ Real.cosh a * Real.cosh b + Real.cosh a * |Real.sinh b| := by linarith
    _ = Real.cosh a * (Real.cosh |b| + Real.sinh |b|) := by rw [h2, h3]; ring
    _ = Real.cosh a * Real.exp |b| := by rw [Real.cosh_add_sinh]

lemma cosh_sub_le (a b : ℝ) : Real.cosh (a - b) ≤ Real.cosh a * Real.exp |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using cosh_add_le a (-b)

lemma cosh_le_cosh_sub_mul_exp (a b : ℝ) :
    Real.cosh a ≤ Real.cosh (a - b) * Real.exp |b| := by
  have h := cosh_add_le (a - b) b
  rwa [sub_add_cancel] at h

lemma inv_cosh_sub_le (a b : ℝ) :
    (Real.cosh (a - b))⁻¹ ≤ (Real.cosh a)⁻¹ * Real.exp |b| := by
  have hc1 := Real.cosh_pos a
  have hc2 := Real.cosh_pos (a - b)
  rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div, div_le_div_iff₀ hc2 hc1, one_mul,
    mul_comm]
  exact cosh_le_cosh_sub_mul_exp a b

lemma inv_cosh_mul_exp_neg_le (a b : ℝ) :
    (Real.cosh a)⁻¹ * Real.exp (-|b|) ≤ (Real.cosh (a - b))⁻¹ := by
  have hc1 := Real.cosh_pos a
  have hc2 := Real.cosh_pos (a - b)
  rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div, div_le_div_iff₀ hc1 hc2, one_mul,
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos |b|), mul_comm]
  exact cosh_sub_le a b

lemma exp_abs_le_two_cosh (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [Real.cosh_eq]
  have h1 : Real.exp u + Real.exp (-u) = 2 * ((Real.exp u + Real.exp (-u)) / 2) := by ring
  rw [← h1]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
  · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]

lemma cosh_le_exp_abs (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

lemma abs_sinh_le_mul_exp (u : ℝ) : |Real.sinh u| ≤ |u| * Real.exp |u| := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.exp t := by
    intro t ht
    rw [Real.sinh_eq]
    have h1 : 1 - 2 * t ≤ Real.exp (-2 * t) := by
      have := Real.add_one_le_exp (-2 * t)
      linarith
    have h2 : Real.exp t - Real.exp (-t) = Real.exp t * (1 - Real.exp (-2 * t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have h3 : Real.exp t * (1 - Real.exp (-2 * t)) ≤ Real.exp t * (2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos t).le
    linarith
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]
    exact hnonneg u hu
  · rw [abs_of_nonpos hu, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hu), ← Real.sinh_neg]
    exact hnonneg (-u) (neg_nonneg.mpr hu)

def sechPow (N : ℕ) (t : ℝ) : ℝ := (Real.cosh (t / (N : ℝ)) ^ N)⁻¹

def sechPow1 (N : ℕ) (t : ℝ) : ℝ := -Real.tanh (t / (N : ℝ)) * sechPow N t

def sechPow2 (N : ℕ) (t : ℝ) : ℝ :=
  ((Real.tanh (t / (N : ℝ))) ^ 2 - ((N : ℝ) * (Real.cosh (t / (N : ℝ))) ^ 2)⁻¹) * sechPow N t

lemma sechPow_pos (N : ℕ) (t : ℝ) : 0 < sechPow N t :=
  inv_pos.mpr (pow_pos (Real.cosh_pos _) N)

lemma sechPow_even (N : ℕ) (t : ℝ) : sechPow N (-t) = sechPow N t := by
  unfold sechPow
  rw [neg_div, Real.cosh_neg]

lemma sechPow_cont (N : ℕ) : Continuous (sechPow N) := by
  unfold sechPow
  refine Continuous.inv₀ ?_ fun t => (pow_pos (Real.cosh_pos _) N).ne'
  exact (Real.continuous_cosh.comp (continuous_id.div_const _)).pow N

lemma continuous_tanh_local : Continuous Real.tanh := by
  have heq : Real.tanh = fun u => Real.sinh u / Real.cosh u :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh fun u => (Real.cosh_pos u).ne'

lemma sechPow1_cont (N : ℕ) : Continuous (sechPow1 N) := by
  unfold sechPow1
  exact ((continuous_tanh_local.comp (continuous_id.div_const _)).neg).mul (sechPow_cont N)

lemma sechPow2_cont (N : ℕ) : Continuous (sechPow2 N) := by
  unfold sechPow2
  have h1 : Continuous (fun t : ℝ => (Real.tanh (t / (N : ℝ))) ^ 2) :=
    (continuous_tanh_local.comp (continuous_id.div_const _)).pow 2
  have h2 : Continuous (fun t : ℝ => ((N : ℝ) * (Real.cosh (t / (N : ℝ))) ^ 2)⁻¹) := by
    by_cases hN : (N : ℝ) = 0
    · simp [hN]; exact continuous_const
    · refine Continuous.inv₀ ?_ fun t =>
        mul_ne_zero hN (pow_pos (Real.cosh_pos _) 2).ne'
      exact continuous_const.mul ((Real.continuous_cosh.comp (continuous_id.div_const _)).pow 2)
  exact (h1.sub h2).mul (sechPow_cont N)

lemma sechPow_le_exp {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    sechPow N t ≤ (2 : ℝ) ^ N * Real.exp (-|t|) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : Real.exp (|t| / (N : ℝ)) ≤ 2 * Real.cosh (t / (N : ℝ)) := by
    have habs : |t / (N : ℝ)| = |t| / (N : ℝ) := by
      rw [abs_div, abs_of_pos hNpos]
    rw [← habs]
    exact exp_abs_le_two_cosh (t / (N : ℝ))
  have hpow : Real.exp |t| ≤ (2 : ℝ) ^ N * Real.cosh (t / (N : ℝ)) ^ N := by
    have hl : (Real.exp (|t| / (N : ℝ))) ^ N = Real.exp |t| := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hNpos.ne']
    rw [← hl, ← mul_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 N
  unfold sechPow
  rw [Real.exp_neg, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (Real.cosh_pos _) N) (Real.exp_pos |t|), one_mul]
  exact hpow

lemma exp_le_sechPow {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Real.exp (-|t|) ≤ sechPow N t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : Real.cosh (t / (N : ℝ)) ≤ Real.exp (|t| / (N : ℝ)) := by
    have habs : |t / (N : ℝ)| = |t| / (N : ℝ) := by
      rw [abs_div, abs_of_pos hNpos]
    rw [← habs]
    exact cosh_le_exp_abs (t / (N : ℝ))
  have hpow : Real.cosh (t / (N : ℝ)) ^ N ≤ Real.exp |t| := by
    have hr : (Real.exp (|t| / (N : ℝ))) ^ N = Real.exp |t| := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hNpos.ne']
    rw [← hr]
    exact pow_le_pow_left₀ (Real.cosh_pos _).le h1 N
  unfold sechPow
  rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos |t|) (pow_pos (Real.cosh_pos _) N)]
  exact hpow

lemma sechPow_le_one (N : ℕ) (t : ℝ) : sechPow N t ≤ 1 := by
  unfold sechPow
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _))

lemma abs_sechPow1_le (N : ℕ) (t : ℝ) : |sechPow1 N t| ≤ sechPow N t := by
  unfold sechPow1
  rw [abs_mul, abs_neg, abs_of_pos (sechPow_pos N t)]
  calc
    |Real.tanh (t / (N : ℝ))| * sechPow N t ≤ 1 * sechPow N t :=
      mul_le_mul_of_nonneg_right (abs_tanh_le_one _) (sechPow_pos N t).le
    _ = sechPow N t := one_mul _

lemma abs_sechPow2_le {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    |sechPow2 N t| ≤ 2 * sechPow N t := by
  unfold sechPow2
  rw [abs_mul, abs_of_pos (sechPow_pos N t)]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ht1 : (Real.tanh (t / (N : ℝ))) ^ 2 ≤ 1 := by
    have := abs_tanh_le_one (t / (N : ℝ))
    nlinarith [abs_nonneg (Real.tanh (t / (N : ℝ))), sq_abs (Real.tanh (t / (N : ℝ)))]
  have hc1 : 1 ≤ (N : ℝ) * (Real.cosh (t / (N : ℝ))) ^ 2 := by
    have hc : 1 ≤ (Real.cosh (t / (N : ℝ))) ^ 2 := one_le_pow₀ (Real.one_le_cosh _)
    nlinarith
  have hinv1 : ((N : ℝ) * (Real.cosh (t / (N : ℝ))) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hc1
  have hinv0 : 0 ≤ ((N : ℝ) * (Real.cosh (t / (N : ℝ))) ^ 2)⁻¹ := by positivity
  have hbound : |(Real.tanh (t / (N : ℝ))) ^ 2 - ((N : ℝ) * (Real.cosh (t / (N : ℝ))) ^ 2)⁻¹| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (Real.tanh (t / (N : ℝ)))]
  exact mul_le_mul_of_nonneg_right hbound (sechPow_pos N t).le

lemma hasDerivAt_sechPow {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    HasDerivAt (sechPow N) (sechPow1 N t) t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let u : ℝ := t / (N : ℝ)
  have hu : HasDerivAt (fun y : ℝ => y / (N : ℝ)) (1 / (N : ℝ)) t :=
    (hasDerivAt_id' t).div_const (N : ℝ)
  have hc : HasDerivAt (fun y : ℝ => Real.cosh (y / (N : ℝ))) (Real.sinh u * (1 / (N : ℝ))) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cosh u).comp t hu
  have hp : HasDerivAt (fun y : ℝ => Real.cosh (y / (N : ℝ)) ^ N)
      ((N : ℝ) * Real.cosh u ^ (N - 1) * (Real.sinh u * (1 / (N : ℝ)))) t :=
    hc.pow N
  have hinv := hp.inv (pow_pos (Real.cosh_pos u) N).ne'
  have hfun : sechPow N = (fun y : ℝ => Real.cosh (y / (N : ℝ)) ^ N)⁻¹ := by
    ext y; rfl
  rw [hfun]
  convert hinv using 1
  unfold sechPow1 sechPow
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc0 : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hpow : Real.cosh u ^ N = Real.cosh u ^ (N - 1) * Real.cosh u := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  dsimp only [u] at *
  rw [hpow]
  field_simp [hc0, hN0]

lemma hasDerivAt_tanh_div {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    HasDerivAt (fun y : ℝ => Real.tanh (y / (N : ℝ)))
      (((N : ℝ) * (Real.cosh (t / (N : ℝ))) ^ 2)⁻¹) t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let u : ℝ := t / (N : ℝ)
  have hu : HasDerivAt (fun y : ℝ => y / (N : ℝ)) (1 / (N : ℝ)) t :=
    (hasDerivAt_id' t).div_const (N : ℝ)
  have hs : HasDerivAt (fun y : ℝ => Real.sinh (y / (N : ℝ))) (Real.cosh u * (1 / (N : ℝ))) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sinh u).comp t hu
  have hc : HasDerivAt (fun y : ℝ => Real.cosh (y / (N : ℝ))) (Real.sinh u * (1 / (N : ℝ))) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cosh u).comp t hu
  have hdiv := hs.div hc (Real.cosh_pos u).ne'
  have heq : ((fun y : ℝ => Real.sinh (y / (N : ℝ))) / fun y : ℝ => Real.cosh (y / (N : ℝ))) =
      fun y : ℝ => Real.tanh (y / (N : ℝ)) := by
    ext y; exact (Real.tanh_eq_sinh_div_cosh _).symm
  rw [heq] at hdiv
  convert hdiv using 1
  have hcs := Real.cosh_sq_sub_sinh_sq u
  have hc0 : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  dsimp only [u] at *
  field_simp [hc0, hN0]
  linarith

lemma hasDerivAt_sechPow1 {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    HasDerivAt (sechPow1 N) (sechPow2 N t) t := by
  have h1 := (hasDerivAt_tanh_div hN t).neg
  have h2 := hasDerivAt_sechPow hN t
  have hmul := h1.mul h2
  have hfun : sechPow1 N = (-(fun y : ℝ => Real.tanh (y / (N : ℝ)))) * sechPow N := by
    ext y; rfl
  rw [hfun]
  convert hmul using 1
  unfold sechPow1 sechPow2
  dsimp only [Pi.neg_apply]
  ring

lemma sechPow_shift_upper {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    sechPow N (x - y) ≤ sechPow N x * Real.exp |y| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (Real.cosh ((x - y) / (N : ℝ)))⁻¹ ≤
      (Real.cosh (x / (N : ℝ)))⁻¹ * Real.exp (|y| / (N : ℝ)) := by
    rw [sub_div]
    have habs : |y / (N : ℝ)| = |y| / (N : ℝ) := by rw [abs_div, abs_of_pos hNpos]
    rw [← habs]
    exact inv_cosh_sub_le (x / (N : ℝ)) (y / (N : ℝ))
  unfold sechPow
  rw [← inv_pow, ← inv_pow]
  have hpow := pow_le_pow_left₀ (inv_pos.mpr (Real.cosh_pos _)).le h1 N
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hcancel : (N : ℝ) * (|y| / (N : ℝ)) = |y| := by field_simp [hNpos.ne']
  rwa [hcancel] at hpow

lemma sechPow_shift_lower {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    sechPow N x * Real.exp (-|y|) ≤ sechPow N (x - y) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (Real.cosh (x / (N : ℝ)))⁻¹ * Real.exp (-(|y| / (N : ℝ))) ≤
      (Real.cosh ((x - y) / (N : ℝ)))⁻¹ := by
    rw [sub_div]
    have habs : |y / (N : ℝ)| = |y| / (N : ℝ) := by rw [abs_div, abs_of_pos hNpos]
    rw [← habs]
    exact inv_cosh_mul_exp_neg_le (x / (N : ℝ)) (y / (N : ℝ))
  unfold sechPow
  rw [← inv_pow, ← inv_pow]
  have hpow := pow_le_pow_left₀ (by positivity) h1 N
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hcancel : (N : ℝ) * -(|y| / (N : ℝ)) = -|y| := by field_simp [hNpos.ne']
  rwa [hcancel] at hpow

lemma tanh_sub_eq (a b : ℝ) :
    Real.tanh a - Real.tanh b = Real.sinh (a - b) / (Real.cosh a * Real.cosh b) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
  have ha := (Real.cosh_pos a).ne'
  have hb := (Real.cosh_pos b).ne'
  field_simp [ha, hb]

/-! ### Part 3: Convolution g_N = sechPow N * phi, its kernel membership, and strict log-concavity -/

def convPhi (N : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t : ℝ, sechPow N t * g (x - t)

lemma phi_pos (x : ℝ) : 0 < phi x :=
  (Real.exp_pos _).trans_le (phi_lower x)

private lemma phi_bounded (j : ℕ) : ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv j phi x| ≤ C := by
  obtain ⟨C, _, h⟩ := decay_super (phi_decay j) 0
  exact ⟨C, fun x => by simpa using h x⟩

private lemma sechPow_int {N : ℕ} (hN : 1 ≤ N) : Integrable (sechPow N) := by
  refine (HalfLog.Positive.tail_int.const_mul ((2 : ℝ) ^ N)).mono'
    (sechPow_cont N).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (sechPow_pos N t)]
  exact sechPow_le_exp hN t

private lemma conv_deriv_integrand_bound {N j : ℕ} {C : ℝ}
    (h : ∀ y, |iteratedDeriv j phi y| ≤ C) (x t : ℝ) :
    ‖sechPow N t * iteratedDeriv j phi (x - t)‖ ≤ sechPow N t * C := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sechPow_pos N t)]
  exact mul_le_mul_of_nonneg_left (h _) (sechPow_pos N t).le

private lemma conv_deriv_integrand_int {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ => sechPow N t * iteratedDeriv j phi (x - t)) := by
  have hc := ContDiff.continuous_iteratedDeriv' j (phi_smooth j)
  obtain ⟨C, h⟩ := phi_bounded j
  refine ((sechPow_int hN).mul_const C).mono' ?_
    (ae_of_all _ (conv_deriv_integrand_bound h x))
  exact ((sechPow_cont N).mul (hc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable

private lemma convPhi_deriv {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (x : ℝ) :
    HasDerivAt (convPhi N (iteratedDeriv j phi))
      (convPhi N (iteratedDeriv (j + 1) phi) x) x := by
  let F (n : ℕ) (y t : ℝ) := sechPow N t * iteratedDeriv n phi (y - t)
  obtain ⟨C, h⟩ := phi_bounded (j + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F j) (F' := F (j + 1)) (s := Set.univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun y => (conv_deriv_integrand_int hN j y).aestronglyMeasurable)
    (conv_deriv_integrand_int hN j x) (conv_deriv_integrand_int hN (j + 1) x).aestronglyMeasurable
    (ae_of_all _ fun t y _ => conv_deriv_integrand_bound h y t)
    ((sechPow_int hN).mul_const C) ?_).2
  refine ae_of_all _ fun t y _ => ?_
  have hd := ContDiff.differentiable_iteratedDeriv' j (phi_smooth (j + 1))
  have he := (hd (y - t)).hasDerivAt.comp y ((hasDerivAt_id' y).sub_const t)
  simpa only [F, iteratedDeriv_succ, Function.comp_def, mul_one] using he.const_mul (sechPow N t)

private lemma convPhi_iterated {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    iteratedDeriv j (convPhi N phi) = convPhi N (iteratedDeriv j phi) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (convPhi_deriv hN j x).deriv

private lemma sech_tail_localized {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ y, |g y| ≤ C * Real.exp (-2 * |y|)) (x t : ℝ) :
    |sechPow N t * g (x - t)| ≤
      (2 : ℝ) ^ N * C * HalfLog.Positive.expTail x * HalfLog.Positive.expTail (x - t) := by
  rw [abs_mul, abs_of_pos (sechPow_pos N t)]
  have h1 := sechPow_le_exp hN t
  have h2 := HalfLog.Positive.tail_localized hC h x t
  rw [abs_mul, abs_of_pos (HalfLog.Positive.tail_pos t)] at h2
  calc
    sechPow N t * |g (x - t)|
      ≤ ((2 : ℝ) ^ N * HalfLog.Positive.expTail t) * |g (x - t)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = (2 : ℝ) ^ N * (HalfLog.Positive.expTail t * |g (x - t)|) := by ring
    _ ≤ (2 : ℝ) ^ N * (C * HalfLog.Positive.expTail x * HalfLog.Positive.expTail (x - t)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 : ℝ) ^ N * C * HalfLog.Positive.expTail x * HalfLog.Positive.expTail (x - t) := by
        ring

lemma convPhi_reg {N : ℕ} (hN : 1 ≤ N) : reg (convPhi N phi) := by
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j (convPhi N phi)) := by
    rw [convPhi_iterated hN]
    exact fun x => (convPhi_deriv hN j x).differentiableAt
  constructor
  · intro l
    exact contDiff_nat_iff_iteratedDeriv.mpr
      ⟨fun j _ => (hd j).continuous, fun j _ => hd j⟩
  intro j
  obtain ⟨C, hC, h⟩ := decay_super (phi_decay j) 2
  refine ⟨2 * (2 : ℝ) ^ N * C, by positivity, fun x => ?_⟩
  rw [convPhi_iterated hN, convPhi, ← Real.norm_eq_abs]
  have htail_mass : (∫ t : ℝ, HalfLog.Positive.expTail t) = 2 := by
    unfold HalfLog.Positive.expTail
    rw [integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero, mul_one]
  calc
    _ ≤ ∫ t : ℝ, (2 : ℝ) ^ N * C * HalfLog.Positive.expTail x *
          HalfLog.Positive.expTail (x - t) := by
      refine norm_integral_le_of_norm_le
        ((HalfLog.Positive.tail_int.comp_sub_left x).const_mul _) ?_
      exact ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]
        exact sech_tail_localized hN hC h x t
    _ = _ := by
      rw [integral_const_mul, integral_sub_left_eq_self, htail_mass]
      unfold HalfLog.Positive.expTail
      ring

lemma convPhi_sym (N : ℕ) : sym (convPhi N phi) := by
  intro x
  unfold convPhi
  rw [← integral_neg_eq_self (fun t : ℝ => sechPow N t * phi (-x - t)) volume]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [sechPow_even, show -x - -t = -(x - t) by ring, phi_sym]

private lemma phi_vanish_local : vanish phi := by
  apply (vanish_iff (trans_diff phi_cont phi_env) (trans_deriv phi_cont phi_env)).mpr
  exact ⟨fun _ => 1, differentiable_const _, fun s => by simp [phi_transform]⟩

private def mixedN (N : ℕ) (s : ℂ) (j : ℕ) (x t : ℝ) : ℂ :=
  (x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * x) * ((sechPow N t * phi (x - t) : ℝ) : ℂ)

private lemma strip_bound_local {s : ℂ} (hs : zero s) (j : ℕ) (x : ℝ) :
    ‖(x : ℂ) ^ j * Complex.exp ((s - 1 / 2) * x)‖ ≤
      4 ^ j * (j.factorial : ℝ) * Real.exp (3 * |x| / 4) := by
  have hr : ((s - 1 / 2) * (x : ℂ)).re ≤ |x| / 2 := by
    have ha : |s.re - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show (s - 1 / 2).re = s.re - 1 / 2 by norm_num]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x)]
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hp := Real.pow_div_factorial_le_exp (x := |x| / 4) (by positivity) j
  rw [div_pow, div_le_iff₀ hfac, div_le_iff₀ (by positivity)] at hp
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  refine (mul_le_mul hp (Real.exp_le_exp.mpr hr) (Real.exp_pos _).le (by positivity)).trans ?_
  rw [show 3 * |x| / 4 = |x| / 4 + |x| / 2 by ring, Real.exp_add]
  exact le_of_eq (by ring)

private lemma split_tail_local (x t : ℝ) :
    Real.exp (3 * |x| / 4) * HalfLog.Positive.expTail x * HalfLog.Positive.expTail (x - t) ≤
      Real.exp (-|x| / 8) * Real.exp (-|t| / 8) := by
  unfold HalfLog.Positive.expTail
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htri := abs_sub_le t x 0
  simp only [sub_zero, abs_sub_comm t x] at htri
  linarith [abs_nonneg (x - t)]

private lemma mixedN_integrable {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : zero s) (j : ℕ) :
    Integrable (Function.uncurry (mixedN N s j)) (volume.prod volume) := by
  obtain ⟨C, hC, h⟩ := decay_super phi_env 2
  have h8 : Integrable (fun x : ℝ => Real.exp (-|x| / 8)) := by
    simpa only [HalfLog.Positive.expTail, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      neg_div] using HalfLog.Positive.tail_int.comp_div (R := 8) (by norm_num)
  have hc : Continuous (Function.uncurry (mixedN N s j)) := by
    have ht := sechPow_cont N
    have hp := phi_cont
    unfold Function.uncurry mixedN
    fun_prop
  let A := 4 ^ j * (j.factorial : ℝ)
  refine ((h8.mul_prod h8).const_mul (A * ((2 : ℝ) ^ N * C))).mono'
    hc.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  rintro ⟨x, t⟩
  dsimp only [Function.uncurry, mixedN]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ A * Real.exp (3 * |x| / 4) *
          ((2 : ℝ) ^ N * C * HalfLog.Positive.expTail x * HalfLog.Positive.expTail (x - t)) :=
      mul_le_mul (strip_bound_local hs j x) (sech_tail_localized hN hC h x t)
        (abs_nonneg _) (by positivity)
    _ = A * ((2 : ℝ) ^ N * C) *
          (Real.exp (3 * |x| / 4) * HalfLog.Positive.expTail x *
            HalfLog.Positive.expTail (x - t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (split_tail_local x t) (by unfold A; positivity)

private lemma translatedN_zero (N : ℕ) {s : ℂ} (hs : zero s) {j : ℕ}
    (hj : j < analyticOrderNatAt riemannZeta s) (t : ℝ) :
    (∫ x : ℝ, mixedN N s j x t) = 0 := by
  let coeff (k : ℕ) : ℂ :=
    (t : ℂ) ^ (j - k) * (j.choose k : ℂ) * Complex.exp ((s - 1 / 2) * t) * sechPow N t
  let term (k : ℕ) (y : ℝ) : ℂ :=
    coeff k * ((y : ℂ) ^ k * Complex.exp ((s - 1 / 2) * y) * phi y)
  have hi (k : ℕ) : Integrable (term k) :=
    (decay_integrable phi_cont phi_env s k).const_mul (coeff k)
  have he (y : ℝ) :
      mixedN N s j (y + t) t = ∑ k ∈ Finset.range (j + 1), term k y := by
    unfold mixedN
    rw [add_sub_cancel_right, Complex.ofReal_add, mul_add (s - 1 / 2), Complex.exp_add,
      Complex.ofReal_mul, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold term coeff
    ring
  rw [← integral_add_right_eq_self _ t]
  simp_rw [he]
  rw [integral_finsetSum _ (f := term) (fun k _ => hi k)]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  unfold term
  rw [integral_const_mul]
  change coeff k * J phi s k = 0
  rw [(phi_vanish_local s hs).2 k (lt_of_le_of_lt hkj hj), mul_zero]

lemma convPhi_vanish {N : ℕ} (hN : 1 ≤ N) : vanish (convPhi N phi) := by
  intro s hs
  refine ⟨(phi_vanish_local s hs).1, fun j hj => ?_⟩
  calc
    J (convPhi N phi) s j = ∫ x : ℝ, ∫ t : ℝ, mixedN N s j x t := by
      unfold J convPhi mixedN
      simp_rw [integral_const_mul, integral_complex_ofReal]
    _ = ∫ t : ℝ, ∫ x : ℝ, mixedN N s j x t := integral_integral_swap (mixedN_integrable hN hs j)
    _ = 0 := by simp [translatedN_zero N hs hj]

lemma convPhi_ker {N : ℕ} (hN : 1 ≤ N) : ker (convPhi N phi) :=
  ⟨convPhi_sym N, convPhi_reg hN, convPhi_vanish hN⟩

lemma phi_weighted_integrable (a : ℝ) :
    Integrable (fun y : ℝ => Real.exp (a * |y|) * phi y) := by
  obtain ⟨C, hC, h⟩ := decay_super phi_env (|a| + 1)
  refine (HalfLog.Positive.tail_int.const_mul C).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul phi_cont).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (a * |y|) * |phi y|
      ≤ Real.exp (a * |y|) * (C * Real.exp (-(|a| + 1) * |y|)) :=
        mul_le_mul_of_nonneg_left (h y) (Real.exp_pos _).le
    _ = C * Real.exp ((a - |a| - 1) * |y|) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ C * HalfLog.Positive.expTail y := by
        unfold HalfLog.Positive.expTail
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        nlinarith [le_abs_self a, abs_nonneg y]

lemma phi_sq_weighted_integrable (a : ℝ) :
    Integrable (fun y : ℝ => y ^ 2 * Real.exp (a * |y|) * phi y) := by
  obtain ⟨C, hC, h⟩ := decay_super phi_env (|a| + 3)
  refine (HalfLog.Positive.tail_int.const_mul (2 * C)).mono'
    ((((continuous_id.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul phi_cont).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_pos (Real.exp_pos _)]
  have hsq : y ^ 2 ≤ 2 * Real.exp (2 * |y|) := by
    have h1 := Real.pow_div_factorial_le_exp (x := |y|) (abs_nonneg y) 2
    have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [h2, hfac, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at h1
    have h3 : Real.exp |y| ≤ Real.exp (2 * |y|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg y])
    linarith
  calc
    y ^ 2 * Real.exp (a * |y|) * |phi y|
      ≤ (2 * Real.exp (2 * |y|)) * Real.exp (a * |y|) * (C * Real.exp (-(|a| + 3) * |y|)) := by
        refine mul_le_mul ?_ (h y) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = (2 * C) * Real.exp ((a - |a| - 1) * |y|) := by
        have hrew : (2 * Real.exp (2 * |y|)) * Real.exp (a * |y|) *
            (C * Real.exp (-(|a| + 3) * |y|)) =
            (2 * C) * (Real.exp (2 * |y|) * Real.exp (a * |y|) *
              Real.exp (-(|a| + 3) * |y|)) := by ring
        rw [hrew, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ (2 * C) * HalfLog.Positive.expTail y := by
        unfold HalfLog.Positive.expTail
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [le_abs_self a, abs_nonneg y]

lemma phi_integrable : Integrable phi := by
  obtain ⟨C, _, h⟩ := decay_super phi_env 1
  refine (HalfLog.Positive.tail_int.const_mul C).mono' phi_cont.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  unfold HalfLog.Positive.expTail
  simpa only [neg_one_mul] using h y

lemma convPhi_eq_shift (N : ℕ) (x : ℝ) :
    convPhi N phi x = ∫ y : ℝ, sechPow N (x - y) * phi y := by
  unfold convPhi
  rw [← integral_sub_left_eq_self (fun y : ℝ => sechPow N (x - y) * phi y) volume x]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [sub_sub_cancel]

lemma convPhi_pos (N : ℕ) (x : ℝ) : 0 < convPhi N phi x := by
  rw [convPhi_eq_shift]
  have hint : Integrable (fun y : ℝ => sechPow N (x - y) * phi y) := by
    refine phi_integrable.mono'
      (((sechPow_cont N).comp (continuous_const.sub continuous_id)).mul phi_cont).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sechPow_pos N _), abs_of_pos (phi_pos y)]
    exact (mul_le_mul_of_nonneg_right (sechPow_le_one N (x - y)) (phi_pos y).le).trans_eq (one_mul _)
  have hcont : Continuous (fun y : ℝ => sechPow N (x - y) * phi y) :=
    ((sechPow_cont N).comp (continuous_const.sub continuous_id)).mul phi_cont
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun y => (mul_pos (sechPow_pos N _) (phi_pos y)).le)
    (mul_pos (sechPow_pos N (x - 0)) (phi_pos 0)).ne'

def g1N (N : ℕ) (x : ℝ) : ℝ := ∫ y : ℝ, sechPow1 N (x - y) * phi y

def g2N (N : ℕ) (x : ℝ) : ℝ := ∫ y : ℝ, sechPow2 N (x - y) * phi y

private lemma sech_shift_int (N : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ => sechPow N (x - y) * phi y) := by
  refine phi_integrable.mono'
    (((sechPow_cont N).comp (continuous_const.sub continuous_id)).mul phi_cont).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sechPow_pos N _), abs_of_pos (phi_pos y)]
  calc
    sechPow N (x - y) * phi y ≤ 1 * phi y :=
      mul_le_mul_of_nonneg_right (sechPow_le_one N _) (phi_pos y).le
    _ = phi y := one_mul _

private lemma sech1_shift_int (N : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ => sechPow1 N (x - y) * phi y) := by
  refine phi_integrable.mono'
    (((sechPow1_cont N).comp (continuous_const.sub continuous_id)).mul phi_cont).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos y)]
  calc
    |sechPow1 N (x - y)| * phi y ≤ sechPow N (x - y) * phi y :=
      mul_le_mul_of_nonneg_right (abs_sechPow1_le N _) (phi_pos y).le
    _ ≤ 1 * phi y := mul_le_mul_of_nonneg_right (sechPow_le_one N _) (phi_pos y).le
    _ = phi y := one_mul _

private lemma sech2_shift_int {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    Integrable (fun y : ℝ => sechPow2 N (x - y) * phi y) := by
  refine (phi_integrable.const_mul 2).mono'
    (((sechPow2_cont N).comp (continuous_const.sub continuous_id)).mul phi_cont).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos y)]
  calc
    |sechPow2 N (x - y)| * phi y ≤ (2 * sechPow N (x - y)) * phi y :=
      mul_le_mul_of_nonneg_right (abs_sechPow2_le hN _) (phi_pos y).le
    _ ≤ (2 * 1) * phi y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sechPow_le_one N _) (by norm_num)) (phi_pos y).le
    _ = 2 * phi y := by ring

lemma hasDerivAt_convPhi_g1 {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    HasDerivAt (convPhi N phi) (g1N N x) x := by
  have heq : convPhi N phi = fun z : ℝ => ∫ y : ℝ, sechPow N (z - y) * phi y :=
    funext (convPhi_eq_shift N)
  rw [heq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => sechPow N (z - y) * phi y)
    (F' := fun z y => sechPow1 N (z - y) * phi y)
    (s := Set.univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun z => (sech_shift_int N z).aestronglyMeasurable)
    (sech_shift_int N x) (sech1_shift_int N x).aestronglyMeasurable
    (ae_of_all _ fun y z _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos y)]
      calc
        |sechPow1 N (z - y)| * phi y ≤ sechPow N (z - y) * phi y :=
          mul_le_mul_of_nonneg_right (abs_sechPow1_le N _) (phi_pos y).le
        _ ≤ 1 * phi y := mul_le_mul_of_nonneg_right (sechPow_le_one N _) (phi_pos y).le
        _ = phi y := one_mul _)
    phi_integrable ?_).2
  refine ae_of_all _ fun y z _ => ?_
  have hd := (hasDerivAt_sechPow hN (z - y)).comp z ((hasDerivAt_id' z).sub_const y)
  simpa only [Function.comp_def, mul_one] using hd.mul_const (phi y)

lemma hasDerivAt_g1_g2 {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    HasDerivAt (g1N N) (g2N N x) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => sechPow1 N (z - y) * phi y)
    (F' := fun z y => sechPow2 N (z - y) * phi y)
    (s := Set.univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun z => (sech1_shift_int N z).aestronglyMeasurable)
    (sech1_shift_int N x) (sech2_shift_int hN x).aestronglyMeasurable
    (ae_of_all _ fun y z _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos y)]
      calc
        |sechPow2 N (z - y)| * phi y ≤ (2 * sechPow N (z - y)) * phi y :=
          mul_le_mul_of_nonneg_right (abs_sechPow2_le hN _) (phi_pos y).le
        _ ≤ (2 * 1) * phi y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sechPow_le_one N _) (by norm_num)) (phi_pos y).le
        _ = 2 * phi y := by ring)
    (phi_integrable.const_mul 2) ?_).2
  refine ae_of_all _ fun y z _ => ?_
  have hd := (hasDerivAt_sechPow1 hN (z - y)).comp z ((hasDerivAt_id' z).sub_const y)
  simpa only [Function.comp_def, mul_one] using hd.mul_const (phi y)

lemma deriv_convPhi_eq {N : ℕ} (hN : 1 ≤ N) : deriv (convPhi N phi) = g1N N :=
  funext fun x => (hasDerivAt_convPhi_g1 hN x).deriv

lemma iteratedDeriv2_convPhi_eq {N : ℕ} (hN : 1 ≤ N) :
    iteratedDeriv 2 (convPhi N phi) = g2N N := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_convPhi_eq hN]
  exact funext fun x => (hasDerivAt_g1_g2 hN x).deriv

lemma kernel_pointwise_upper {N : ℕ} (hN : 1 ≤ N) (x y z : ℝ) :
    sechPow2 N (x - y) * sechPow N (x - z) + sechPow N (x - y) * sechPow2 N (x - z) -
      2 * sechPow1 N (x - y) * sechPow1 N (x - z)
      ≤ ((2 / (N : ℝ) ^ 2) *
            ((y ^ 2 * Real.exp (5 * |y|)) * Real.exp (5 * |z|) +
              Real.exp (5 * |y|) * (z ^ 2 * Real.exp (5 * |z|))) -
          ((N : ℝ)⁻¹ * (Real.exp (-3 * |y|) * Real.exp (-|z|) +
            Real.exp (-|y|) * Real.exp (-3 * |z|)))) *
        (sechPow N x ^ 2 * (Real.cosh (x / (N : ℝ)) ^ 2)⁻¹) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  let α : ℝ := (x - y) / (N : ℝ)
  let β : ℝ := (x - z) / (N : ℝ)
  let Sx : ℝ := sechPow N x
  let Cx : ℝ := (Real.cosh (x / (N : ℝ)))⁻¹
  have hCx_pos : 0 < Cx := inv_pos.mpr (Real.cosh_pos _)
  have hCx_le1 : Cx ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have hSx_pos : 0 < Sx := sechPow_pos N x
  have hident :
      sechPow2 N (x - y) * sechPow N (x - z) + sechPow N (x - y) * sechPow2 N (x - z) -
        2 * sechPow1 N (x - y) * sechPow1 N (x - z) =
      sechPow N (x - y) * sechPow N (x - z) *
        ((Real.tanh α - Real.tanh β) ^ 2 -
          ((N : ℝ) * Real.cosh α ^ 2)⁻¹ - ((N : ℝ) * Real.cosh β ^ 2)⁻¹) := by
    unfold sechPow1 sechPow2
    dsimp only [α, β]
    ring
  rw [hident, tanh_sub_eq α β]
  have hdiff : α - β = (z - y) / (N : ℝ) := by
    dsimp only [α, β]; ring
  rw [hdiff]
  -- Bound the positive term
  have hinv_α : (Real.cosh α)⁻¹ ≤ Cx * Real.exp |y| := by
    have h1 : (Real.cosh α)⁻¹ ≤ Cx * Real.exp (|y| / (N : ℝ)) := by
      dsimp only [α, Cx]
      rw [sub_div]
      have habs : |y / (N : ℝ)| = |y| / (N : ℝ) := by rw [abs_div, abs_of_pos hNpos]
      rw [← habs]
      exact inv_cosh_sub_le (x / (N : ℝ)) (y / (N : ℝ))
    have h2 : |y| / (N : ℝ) ≤ |y| := div_le_self (abs_nonneg y) hN1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCx_pos.le)
  have hinv_β : (Real.cosh β)⁻¹ ≤ Cx * Real.exp |z| := by
    have h1 : (Real.cosh β)⁻¹ ≤ Cx * Real.exp (|z| / (N : ℝ)) := by
      dsimp only [β, Cx]
      rw [sub_div]
      have habs : |z / (N : ℝ)| = |z| / (N : ℝ) := by rw [abs_div, abs_of_pos hNpos]
      rw [← habs]
      exact inv_cosh_sub_le (x / (N : ℝ)) (z / (N : ℝ))
    have h2 : |z| / (N : ℝ) ≤ |z| := div_le_self (abs_nonneg z) hN1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCx_pos.le)
  have hsinh_sq : Real.sinh ((z - y) / (N : ℝ)) ^ 2 ≤
      (2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) * (Real.exp (2 * |y|) * Real.exp (2 * |z|)) := by
    have h1 := abs_sinh_le_mul_exp ((z - y) / (N : ℝ))
    have h2 : Real.sinh ((z - y) / (N : ℝ)) ^ 2 ≤
        (|(z - y) / (N : ℝ)| * Real.exp |(z - y) / (N : ℝ)|) ^ 2 := by
      rw [← sq_abs (Real.sinh _)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : |(z - y) / (N : ℝ)| ^ 2 ≤ (2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) := by
      rw [sq_abs, div_pow]
      have hzy : (z - y) ^ 2 ≤ 2 * (y ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (z + y)]
      have hdiv := div_le_div_of_nonneg_right hzy (sq_nonneg (N : ℝ))
      linarith [show 2 * (y ^ 2 + z ^ 2) / (N : ℝ) ^ 2 = (2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) by ring]
    have h4 : (Real.exp |(z - y) / (N : ℝ)|) ^ 2 ≤ Real.exp (2 * |y|) * Real.exp (2 * |z|) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have habs : |(z - y) / (N : ℝ)| ≤ |y| + |z| := by
        rw [abs_div, abs_of_pos hNpos]
        exact (div_le_self (abs_nonneg _) hN1).trans (by
          have := abs_sub z y
          linarith)
      linarith
    calc
      Real.sinh ((z - y) / (N : ℝ)) ^ 2
        ≤ |(z - y) / (N : ℝ)| ^ 2 * (Real.exp |(z - y) / (N : ℝ)|) ^ 2 := by
          simpa only [mul_pow] using h2
      _ ≤ ((2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2)) * (Real.exp (2 * |y|) * Real.exp (2 * |z|)) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
  have hpos_term :
      sechPow N (x - y) * sechPow N (x - z) *
        (Real.sinh ((z - y) / (N : ℝ)) / (Real.cosh α * Real.cosh β)) ^ 2 ≤
      (2 / (N : ℝ) ^ 2) *
        ((y ^ 2 * Real.exp (5 * |y|)) * Real.exp (5 * |z|) +
          Real.exp (5 * |y|) * (z ^ 2 * Real.exp (5 * |z|))) *
        (Sx ^ 2 * Cx ^ 2) := by
    have hsy : sechPow N (x - y) ≤ Sx * Real.exp |y| := sechPow_shift_upper hN x y
    have hsz : sechPow N (x - z) ≤ Sx * Real.exp |z| := sechPow_shift_upper hN x z
    have hca : (Real.cosh α ^ 2)⁻¹ ≤ Cx ^ 2 * Real.exp (2 * |y|) := by
      rw [← inv_pow]
      have h := pow_le_pow_left₀ (inv_pos.mpr (Real.cosh_pos α)).le hinv_α 2
      rw [mul_pow, ← Real.exp_nat_mul] at h
      simpa only [Nat.cast_ofNat] using h
    have hcb : (Real.cosh β ^ 2)⁻¹ ≤ Cx ^ 2 * Real.exp (2 * |z|) := by
      rw [← inv_pow]
      have h := pow_le_pow_left₀ (inv_pos.mpr (Real.cosh_pos β)).le hinv_β 2
      rw [mul_pow, ← Real.exp_nat_mul] at h
      simpa only [Nat.cast_ofNat] using h
    have hrew : (Real.sinh ((z - y) / (N : ℝ)) / (Real.cosh α * Real.cosh β)) ^ 2 =
        Real.sinh ((z - y) / (N : ℝ)) ^ 2 * (Real.cosh α ^ 2)⁻¹ * (Real.cosh β ^ 2)⁻¹ := by
      rw [div_pow, mul_pow, div_eq_mul_inv, mul_inv, mul_assoc]
    rw [hrew]
    have hprod1 :
        sechPow N (x - y) * sechPow N (x - z) *
          (Real.sinh ((z - y) / (N : ℝ)) ^ 2 * (Real.cosh α ^ 2)⁻¹ * (Real.cosh β ^ 2)⁻¹)
          ≤ (Sx * Real.exp |y|) * (Sx * Real.exp |z|) *
            (((2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) * (Real.exp (2 * |y|) * Real.exp (2 * |z|))) *
              (Cx ^ 2 * Real.exp (2 * |y|)) * (Cx ^ 2 * Real.exp (2 * |z|))) := by
      refine mul_le_mul (mul_le_mul hsy hsz (sechPow_pos N _).le (by positivity))
        (mul_le_mul (mul_le_mul hsinh_sq hca (by positivity) (by positivity))
          hcb (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hCx4 : Cx ^ 2 * Cx ^ 2 ≤ Cx ^ 2 := by
      have hsq : Cx ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg Cx]
    have hexp5y : Real.exp |y| * Real.exp (2 * |y|) * Real.exp (2 * |y|) = Real.exp (5 * |y|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp5z : Real.exp |z| * Real.exp (2 * |z|) * Real.exp (2 * |z|) = Real.exp (5 * |z|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hcoeff_nn : 0 ≤ (2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) *
        Real.exp (5 * |y|) * Real.exp (5 * |z|) * Sx ^ 2 := by positivity
    calc
      sechPow N (x - y) * sechPow N (x - z) *
          (Real.sinh ((z - y) / (N : ℝ)) ^ 2 * (Real.cosh α ^ 2)⁻¹ * (Real.cosh β ^ 2)⁻¹)
        ≤ (Sx * Real.exp |y|) * (Sx * Real.exp |z|) *
            (((2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) * (Real.exp (2 * |y|) * Real.exp (2 * |z|))) *
              (Cx ^ 2 * Real.exp (2 * |y|)) * (Cx ^ 2 * Real.exp (2 * |z|))) := hprod1
      _ = ((2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) *
            (Real.exp |y| * Real.exp (2 * |y|) * Real.exp (2 * |y|)) *
            (Real.exp |z| * Real.exp (2 * |z|) * Real.exp (2 * |z|)) * Sx ^ 2) *
          (Cx ^ 2 * Cx ^ 2) := by ring
      _ = ((2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) *
            Real.exp (5 * |y|) * Real.exp (5 * |z|) * Sx ^ 2) * (Cx ^ 2 * Cx ^ 2) := by
          rw [hexp5y, hexp5z]
      _ ≤ ((2 / (N : ℝ) ^ 2) * (y ^ 2 + z ^ 2) *
            Real.exp (5 * |y|) * Real.exp (5 * |z|) * Sx ^ 2) * Cx ^ 2 :=
          mul_le_mul_of_nonneg_left hCx4 hcoeff_nn
      _ = (2 / (N : ℝ) ^ 2) *
            ((y ^ 2 * Real.exp (5 * |y|)) * Real.exp (5 * |z|) +
              Real.exp (5 * |y|) * (z ^ 2 * Real.exp (5 * |z|))) *
            (Sx ^ 2 * Cx ^ 2) := by ring
  -- Bound the two negative terms from below
  have hca_low : Cx ^ 2 * Real.exp (-2 * |y|) ≤ (Real.cosh α ^ 2)⁻¹ := by
    have h1 : Cx * Real.exp (-|y|) ≤ (Real.cosh α)⁻¹ := by
      have h0 : Cx * Real.exp (-(|y| / (N : ℝ))) ≤ (Real.cosh α)⁻¹ := by
        dsimp only [α, Cx]
        rw [sub_div]
        have habs : |y / (N : ℝ)| = |y| / (N : ℝ) := by rw [abs_div, abs_of_pos hNpos]
        rw [← habs]
        exact inv_cosh_mul_exp_neg_le (x / (N : ℝ)) (y / (N : ℝ))
      have h2 : -|y| ≤ -(|y| / (N : ℝ)) := neg_le_neg (div_le_self (abs_nonneg y) hN1)
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCx_pos.le).trans h0
    rw [← inv_pow]
    have h := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, ← Real.exp_nat_mul] at h
    simpa only [Nat.cast_ofNat, mul_neg, neg_mul] using h
  have hcb_low : Cx ^ 2 * Real.exp (-2 * |z|) ≤ (Real.cosh β ^ 2)⁻¹ := by
    have h1 : Cx * Real.exp (-|z|) ≤ (Real.cosh β)⁻¹ := by
      have h0 : Cx * Real.exp (-(|z| / (N : ℝ))) ≤ (Real.cosh β)⁻¹ := by
        dsimp only [β, Cx]
        rw [sub_div]
        have habs : |z / (N : ℝ)| = |z| / (N : ℝ) := by rw [abs_div, abs_of_pos hNpos]
        rw [← habs]
        exact inv_cosh_mul_exp_neg_le (x / (N : ℝ)) (z / (N : ℝ))
      have h2 : -|z| ≤ -(|z| / (N : ℝ)) := neg_le_neg (div_le_self (abs_nonneg z) hN1)
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hCx_pos.le).trans h0
    rw [← inv_pow]
    have h := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, ← Real.exp_nat_mul] at h
    simpa only [Nat.cast_ofNat, mul_neg, neg_mul] using h
  have hneg1 :
      (N : ℝ)⁻¹ * (Real.exp (-3 * |y|) * Real.exp (-|z|)) * (Sx ^ 2 * Cx ^ 2) ≤
      sechPow N (x - y) * sechPow N (x - z) * ((N : ℝ) * Real.cosh α ^ 2)⁻¹ := by
    rw [mul_inv]
    have h1 : (Sx * Real.exp (-|y|)) * (Sx * Real.exp (-|z|)) *
        ((N : ℝ)⁻¹ * (Cx ^ 2 * Real.exp (-2 * |y|))) ≤
        sechPow N (x - y) * sechPow N (x - z) * ((N : ℝ)⁻¹ * (Real.cosh α ^ 2)⁻¹) :=
      mul_le_mul
        (mul_le_mul (sechPow_shift_lower hN x y) (sechPow_shift_lower hN x z)
          (mul_nonneg hSx_pos.le (Real.exp_pos _).le) (sechPow_pos N _).le)
        (mul_le_mul_of_nonneg_left hca_low (inv_pos.mpr hNpos).le)
        (mul_nonneg (inv_pos.mpr hNpos).le (mul_nonneg (sq_nonneg Cx) (Real.exp_pos _).le))
        (mul_nonneg (sechPow_pos N _).le (sechPow_pos N _).le)
    have hexp : Real.exp (-|y|) * Real.exp (-2 * |y|) = Real.exp (-3 * |y|) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : (Sx * Real.exp (-|y|)) * (Sx * Real.exp (-|z|)) *
        ((N : ℝ)⁻¹ * (Cx ^ 2 * Real.exp (-2 * |y|))) =
        (N : ℝ)⁻¹ * (Real.exp (-3 * |y|) * Real.exp (-|z|)) * (Sx ^ 2 * Cx ^ 2) := by
      rw [← hexp]; ring
    linarith
  have hneg2 :
      (N : ℝ)⁻¹ * (Real.exp (-|y|) * Real.exp (-3 * |z|)) * (Sx ^ 2 * Cx ^ 2) ≤
      sechPow N (x - y) * sechPow N (x - z) * ((N : ℝ) * Real.cosh β ^ 2)⁻¹ := by
    rw [mul_inv]
    have h1 : (Sx * Real.exp (-|y|)) * (Sx * Real.exp (-|z|)) *
        ((N : ℝ)⁻¹ * (Cx ^ 2 * Real.exp (-2 * |z|))) ≤
        sechPow N (x - y) * sechPow N (x - z) * ((N : ℝ)⁻¹ * (Real.cosh β ^ 2)⁻¹) :=
      mul_le_mul
        (mul_le_mul (sechPow_shift_lower hN x y) (sechPow_shift_lower hN x z)
          (mul_nonneg hSx_pos.le (Real.exp_pos _).le) (sechPow_pos N _).le)
        (mul_le_mul_of_nonneg_left hcb_low (inv_pos.mpr hNpos).le)
        (mul_nonneg (inv_pos.mpr hNpos).le (mul_nonneg (sq_nonneg Cx) (Real.exp_pos _).le))
        (mul_nonneg (sechPow_pos N _).le (sechPow_pos N _).le)
    have hexp : Real.exp (-|z|) * Real.exp (-2 * |z|) = Real.exp (-3 * |z|) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : (Sx * Real.exp (-|y|)) * (Sx * Real.exp (-|z|)) *
        ((N : ℝ)⁻¹ * (Cx ^ 2 * Real.exp (-2 * |z|))) =
        (N : ℝ)⁻¹ * (Real.exp (-|y|) * Real.exp (-3 * |z|)) * (Sx ^ 2 * Cx ^ 2) := by
      rw [← hexp]; ring
    linarith
  have hCx_sq : Cx ^ 2 = (Real.cosh (x / (N : ℝ)) ^ 2)⁻¹ := by
    dsimp only [Cx]; rw [inv_pow]
  rw [← hCx_sq]
  dsimp only [Sx] at hpos_term hneg1 hneg2 ⊢
  linarith

lemma integral_weighted_phi_pos (a : ℝ) :
    0 < ∫ y : ℝ, Real.exp (a * |y|) * phi y := by
  have hcont : Continuous (fun y : ℝ => Real.exp (a * |y|) * phi y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul phi_cont
  exact integral_pos_of_integrable_nonneg_ne_zero hcont (phi_weighted_integrable a)
    (fun y => (mul_pos (Real.exp_pos _) (phi_pos y)).le)
    (mul_pos (Real.exp_pos _) (phi_pos 0)).ne'

lemma exists_strictly_logconcave_witness :
    ∃ p : ℝ → ℝ, pos p ∧ ∃ A c c_p C_p : ℝ,
      1 ≤ A ∧ 0 < c ∧ 0 < c_p ∧ 0 < C_p ∧
      (∀ x : ℝ, c_p * Real.exp (-|x|) ≤ p x) ∧
      (∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, |iteratedDeriv j p x| ≤ C_p * Real.exp (-|x|)) ∧
      (∀ x : ℝ, iteratedDeriv 2 p x * p x - (deriv p x) ^ 2 ≤
        -2 * c * (p x) ^ 2 / (Real.cosh (x / A)) ^ 2) := by
  let I_m3 : ℝ := ∫ y : ℝ, Real.exp (-3 * |y|) * phi y
  let I_m1 : ℝ := ∫ y : ℝ, Real.exp (-|y|) * phi y
  let I_p1 : ℝ := ∫ y : ℝ, Real.exp |y| * phi y
  let I_p5 : ℝ := ∫ y : ℝ, Real.exp (5 * |y|) * phi y
  let I_sq5 : ℝ := ∫ y : ℝ, y ^ 2 * Real.exp (5 * |y|) * phi y
  have hI_m3 : 0 < I_m3 := integral_weighted_phi_pos (-3)
  have hI_m1 : 0 < I_m1 := by
    simpa only [neg_one_mul] using integral_weighted_phi_pos (-1)
  have hI_p1 : 0 < I_p1 := by
    simpa only [one_mul] using integral_weighted_phi_pos 1
  have hI_p5 : 0 < I_p5 := integral_weighted_phi_pos 5
  have hI_sq5 : 0 ≤ I_sq5 := integral_nonneg fun y => by
    have := phi_pos y; positivity
  let I_neg : ℝ := I_m3 * I_m1
  let I_pos : ℝ := 4 * I_sq5 * I_p5
  have hI_neg : 0 < I_neg := mul_pos hI_m3 hI_m1
  have hI_pos : 0 ≤ I_pos := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (I_pos / I_neg)
  let N : ℕ := max 1 N0
  have hN : 1 ≤ N := le_max_left 1 N0
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_gt : I_pos / I_neg < (N : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 1 N0)
  have hbalance : I_pos / (N : ℝ) ^ 2 ≤ I_neg / (N : ℝ) := by
    have h1 : I_pos < (N : ℝ) * I_neg := by
      rwa [div_lt_iff₀ hI_neg] at hN_gt
    rw [div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
    nlinarith
  let g : ℝ → ℝ := convPhi N phi
  have hg_ker : ker g := convPhi_ker hN
  have hg_pos : ∀ x : ℝ, 0 < g x := convPhi_pos N
  have hg_int : Integrable g := HalfLog.Collision.integrable hg_ker
  have hg_cont : Continuous g := (hg_ker.2.1.1 0).continuous
  let Ig : ℝ := ∫ x : ℝ, g x
  have hIg_pos : 0 < Ig :=
    integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int
      (fun x => (hg_pos x).le) (hg_pos 0).ne'
  -- Step A: Upper and lower bounds on g
  have h_int_p1 : Integrable (fun y : ℝ => Real.exp |y| * phi y) := by
    simpa only [one_mul] using phi_weighted_integrable 1
  have h_int_m1 : Integrable (fun y : ℝ => Real.exp (-|y|) * phi y) := by
    simpa only [neg_one_mul] using phi_weighted_integrable (-1)
  have hg_upper : ∀ x : ℝ, g x ≤ sechPow N x * I_p1 := by
    intro x
    change convPhi N phi x ≤ _
    rw [convPhi_eq_shift]
    have hint_u : Integrable (fun y : ℝ => (sechPow N x * Real.exp |y|) * phi y) :=
      (h_int_p1.const_mul (sechPow N x)).congr (ae_of_all _ fun y => by ring)
    calc
      ∫ y : ℝ, sechPow N (x - y) * phi y
        ≤ ∫ y : ℝ, (sechPow N x * Real.exp |y|) * phi y := by
          refine integral_mono (sech_shift_int N x) hint_u fun y => ?_
          exact mul_le_mul_of_nonneg_right (sechPow_shift_upper hN x y) (phi_pos y).le
      _ = sechPow N x * I_p1 := by
          have heq : (fun y : ℝ => (sechPow N x * Real.exp |y|) * phi y) =
              fun y : ℝ => sechPow N x * (Real.exp |y| * phi y) := by ext y; ring
          rw [heq, integral_const_mul]
  have hg_lower : ∀ x : ℝ, I_m1 * Real.exp (-|x|) ≤ g x := by
    intro x
    change _ ≤ convPhi N phi x
    rw [convPhi_eq_shift]
    have h1 : ∀ y : ℝ, Real.exp (-|x|) * (Real.exp (-|y|) * phi y) ≤
        sechPow N (x - y) * phi y := by
      intro y
      have htri : |x - y| ≤ |x| + |y| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
      have hexp : Real.exp (-|x|) * Real.exp (-|y|) ≤ sechPow N (x - y) := by
        rw [← Real.exp_add]
        exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_le_sechPow hN (x - y))
      have := mul_le_mul_of_nonneg_right hexp (phi_pos y).le
      linarith [show Real.exp (-|x|) * (Real.exp (-|y|) * phi y) =
        Real.exp (-|x|) * Real.exp (-|y|) * phi y by ring]
    have hint_l : Integrable (fun y : ℝ => Real.exp (-|x|) * (Real.exp (-|y|) * phi y)) :=
      h_int_m1.const_mul _
    calc
      I_m1 * Real.exp (-|x|) = Real.exp (-|x|) * I_m1 := mul_comm _ _
      _ = ∫ y : ℝ, Real.exp (-|x|) * (Real.exp (-|y|) * phi y) := (integral_const_mul _ _).symm
      _ ≤ ∫ y : ℝ, sechPow N (x - y) * phi y := integral_mono hint_l (sech_shift_int N x) h1
  -- Step B: Log-concavity of g via 1D iterated integrals
  have hg_logconc : ∀ x : ℝ,
      iteratedDeriv 2 g x * g x - (deriv g x) ^ 2 ≤
        -(I_neg / (2 * (N : ℝ) * I_p1 ^ 2)) * (g x) ^ 2 / (Real.cosh (x / (N : ℝ))) ^ 2 := by
    intro x
    rw [show iteratedDeriv 2 g x = g2N N x from congrFun (iteratedDeriv2_convPhi_eq hN) x,
        show deriv g x = g1N N x from congrFun (deriv_convPhi_eq hN) x]
    let W : ℝ := sechPow N x ^ 2 * (Real.cosh (x / (N : ℝ)) ^ 2)⁻¹
    have hW_pos : 0 < W := mul_pos (pow_pos (sechPow_pos N x) 2)
      (inv_pos.mpr (pow_pos (Real.cosh_pos _) 2))
    let f0 (y : ℝ) := sechPow N (x - y) * phi y
    let f1 (y : ℝ) := sechPow1 N (x - y) * phi y
    let f2 (y : ℝ) := sechPow2 N (x - y) * phi y
    have hf0 : Integrable f0 := sech_shift_int N x
    have hf1 : Integrable f1 := sech1_shift_int N x
    have hf2 : Integrable f2 := sech2_shift_int hN x
    have hprod_id : ∀ (u v : ℝ → ℝ),
        (∫ y : ℝ, u y) * (∫ z : ℝ, v z) = ∫ y : ℝ, ∫ z : ℝ, u y * v z := by
      intro u v
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [integral_const_mul]
    have hLHS : 2 * (g2N N x * g x - (g1N N x) ^ 2) =
        ∫ y : ℝ, ∫ z : ℝ,
          (sechPow2 N (x - y) * sechPow N (x - z) +
            sechPow N (x - y) * sechPow2 N (x - z) -
            2 * sechPow1 N (x - y) * sechPow1 N (x - z)) * (phi y * phi z) := by
      have hg_eq : g x = ∫ y : ℝ, f0 y := convPhi_eq_shift N x
      have h1 : g2N N x * g x = ∫ y : ℝ, ∫ z : ℝ, f2 y * f0 z := by
        rw [hg_eq]; exact hprod_id f2 f0
      have h2 : g x * g2N N x = ∫ y : ℝ, ∫ z : ℝ, f0 y * f2 z := by
        rw [hg_eq]; exact hprod_id f0 f2
      have h3 : g1N N x * g1N N x = ∫ y : ℝ, ∫ z : ℝ, f1 y * f1 z := hprod_id f1 f1
      have h2eq : 2 * (g2N N x * g x - (g1N N x) ^ 2) =
          (g2N N x * g x + g x * g2N N x) - 2 * (g1N N x * g1N N x) := by ring
      rw [h2eq, h1, h2, h3]
      have houter_f2 : Integrable (fun y : ℝ => ∫ z : ℝ, f2 y * f0 z) := by
        simpa only [integral_const_mul] using hf2.mul_const (∫ z : ℝ, f0 z)
      have houter_f0 : Integrable (fun y : ℝ => ∫ z : ℝ, f0 y * f2 z) := by
        simpa only [integral_const_mul] using hf0.mul_const (∫ z : ℝ, f2 z)
      have houter_f1 : Integrable (fun y : ℝ => ∫ z : ℝ, f1 y * f1 z) := by
        simpa only [integral_const_mul] using hf1.mul_const (∫ z : ℝ, f1 z)
      have houter_add : Integrable (fun y : ℝ =>
          (∫ z : ℝ, f2 y * f0 z) + (∫ z : ℝ, f0 y * f2 z)) := houter_f2.add houter_f0
      have houter_mul : Integrable (fun y : ℝ =>
          2 * (∫ z : ℝ, f1 y * f1 z)) := houter_f1.const_mul 2
      rw [← integral_add houter_f2 houter_f0, ← integral_const_mul,
        ← integral_sub houter_add houter_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hi_add : Integrable (fun z : ℝ => f2 y * f0 z + f0 y * f2 z) :=
        (hf0.const_mul (f2 y)).add (hf2.const_mul (f0 y))
      have hi_mul : Integrable (fun z : ℝ => 2 * (f1 y * f1 z)) :=
        (hf1.const_mul (f1 y)).const_mul 2
      rw [← integral_add (hf0.const_mul (f2 y)) (hf2.const_mul (f0 y)),
        ← integral_const_mul, ← integral_sub hi_add hi_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [f0, f1, f2]
      ring
    -- Define the separated upper bound R(y, z)
    let a1 (y : ℝ) := y ^ 2 * Real.exp (5 * |y|) * phi y
    let b1 (y : ℝ) := Real.exp (5 * |y|) * phi y
    let a2 (y : ℝ) := Real.exp (-3 * |y|) * phi y
    let b2 (y : ℝ) := Real.exp (-|y|) * phi y
    have ha1 : Integrable a1 := phi_sq_weighted_integrable 5
    have hb1 : Integrable b1 := phi_weighted_integrable 5
    have ha2 : Integrable a2 := phi_weighted_integrable (-3)
    have hb2 : Integrable b2 := by
      simpa only [neg_one_mul] using phi_weighted_integrable (-1)
    let R (y z : ℝ) : ℝ :=
      ((2 / (N : ℝ) ^ 2) * (a1 y * b1 z + b1 y * a1 z) -
        (N : ℝ)⁻¹ * (a2 y * b2 z + b2 y * a2 z)) * W
    have hR_inner_int (y : ℝ) : Integrable (fun z : ℝ => R y z) := by
      have h1 : Integrable (fun z : ℝ => a1 y * b1 z + b1 y * a1 z) :=
        (hb1.const_mul _).add (ha1.const_mul _)
      have h2 : Integrable (fun z : ℝ => a2 y * b2 z + b2 y * a2 z) :=
        (hb2.const_mul _).add (ha2.const_mul _)
      exact ((h1.const_mul _).sub (h2.const_mul _)).mul_const W
    have hR_inner_val (y : ℝ) :
        (∫ z : ℝ, R y z) =
          ((2 / (N : ℝ) ^ 2) * (a1 y * I_p5 + b1 y * I_sq5) -
            (N : ℝ)⁻¹ * (a2 y * I_m1 + b2 y * I_m3)) * W := by
      dsimp only [R]
      rw [integral_mul_const]
      congr 1
      have h1 : Integrable (fun z : ℝ => a1 y * b1 z + b1 y * a1 z) :=
        (hb1.const_mul _).add (ha1.const_mul _)
      have h2 : Integrable (fun z : ℝ => a2 y * b2 z + b2 y * a2 z) :=
        (hb2.const_mul _).add (ha2.const_mul _)
      rw [integral_sub (h1.const_mul _) (h2.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_add (hb1.const_mul _) (ha1.const_mul _),
        integral_add (hb2.const_mul _) (ha2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have hR_outer_int : Integrable (fun y : ℝ => ∫ z : ℝ, R y z) := by
      simp_rw [hR_inner_val]
      have h1 : Integrable (fun y : ℝ => a1 y * I_p5 + b1 y * I_sq5) :=
        (ha1.mul_const _).add (hb1.mul_const _)
      have h2 : Integrable (fun y : ℝ => a2 y * I_m1 + b2 y * I_m3) :=
        (ha2.mul_const _).add (hb2.mul_const _)
      exact ((h1.const_mul _).sub (h2.const_mul _)).mul_const W
    have hR_total :
        (∫ y : ℝ, ∫ z : ℝ, R y z) = (I_pos / (N : ℝ) ^ 2 - 2 * I_neg / (N : ℝ)) * W := by
      simp_rw [hR_inner_val]
      rw [integral_mul_const]
      congr 1
      have h1 : Integrable (fun y : ℝ => a1 y * I_p5 + b1 y * I_sq5) :=
        (ha1.mul_const _).add (hb1.mul_const _)
      have h2 : Integrable (fun y : ℝ => a2 y * I_m1 + b2 y * I_m3) :=
        (ha2.mul_const _).add (hb2.mul_const _)
      rw [integral_sub (h1.const_mul _) (h2.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_add (ha1.mul_const _) (hb1.mul_const _),
        integral_add (ha2.mul_const _) (hb2.mul_const _),
        integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
      dsimp only [I_pos, I_neg, I_sq5, I_p5, I_m3, I_m1, a1, b1, a2, b2]
      ring
    have hL_inner_int (y : ℝ) : Integrable (fun z : ℝ =>
        (sechPow2 N (x - y) * sechPow N (x - z) +
          sechPow N (x - y) * sechPow2 N (x - z) -
          2 * sechPow1 N (x - y) * sechPow1 N (x - z)) * (phi y * phi z)) := by
      have heq : (fun z : ℝ =>
          (sechPow2 N (x - y) * sechPow N (x - z) +
            sechPow N (x - y) * sechPow2 N (x - z) -
            2 * sechPow1 N (x - y) * sechPow1 N (x - z)) * (phi y * phi z)) =
          fun z : ℝ => f2 y * f0 z + f0 y * f2 z - 2 * (f1 y * f1 z) := by
        ext z; dsimp only [f0, f1, f2]; ring
      rw [heq]
      exact ((hf0.const_mul _).add (hf2.const_mul _)).sub ((hf1.const_mul _).const_mul 2)
    have hL_outer_int : Integrable (fun y : ℝ => ∫ z : ℝ,
        (sechPow2 N (x - y) * sechPow N (x - z) +
          sechPow N (x - y) * sechPow2 N (x - z) -
          2 * sechPow1 N (x - y) * sechPow1 N (x - z)) * (phi y * phi z)) := by
      have heq : (fun y : ℝ => ∫ z : ℝ,
          (sechPow2 N (x - y) * sechPow N (x - z) +
            sechPow N (x - y) * sechPow2 N (x - z) -
            2 * sechPow1 N (x - y) * sechPow1 N (x - z)) * (phi y * phi z)) =
          fun y : ℝ => f2 y * (∫ z : ℝ, f0 z) + f0 y * (∫ z : ℝ, f2 z) -
            2 * (f1 y * (∫ z : ℝ, f1 z)) := by
        ext y
        have hinner : (fun z : ℝ =>
            (sechPow2 N (x - y) * sechPow N (x - z) +
              sechPow N (x - y) * sechPow2 N (x - z) -
              2 * sechPow1 N (x - y) * sechPow1 N (x - z)) * (phi y * phi z)) =
            fun z : ℝ => f2 y * f0 z + f0 y * f2 z - 2 * (f1 y * f1 z) := by
          ext z; dsimp only [f0, f1, f2]; ring
        have hi_add : Integrable (fun z : ℝ => f2 y * f0 z + f0 y * f2 z) :=
          (hf0.const_mul _).add (hf2.const_mul _)
        have hi_mul : Integrable (fun z : ℝ => 2 * (f1 y * f1 z)) :=
          (hf1.const_mul _).const_mul 2
        rw [hinner, integral_sub hi_add hi_mul,
          integral_add (hf0.const_mul _) (hf2.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [heq]
      exact ((hf2.mul_const _).add (hf0.mul_const _)).sub ((hf1.mul_const _).const_mul 2)
    have hmono : 2 * (g2N N x * g x - (g1N N x) ^ 2) ≤ ∫ y : ℝ, ∫ z : ℝ, R y z := by
      rw [hLHS]
      refine integral_mono hL_outer_int hR_outer_int fun y => ?_
      refine integral_mono (hL_inner_int y) (hR_inner_int y) fun z => ?_
      have hpw := mul_le_mul_of_nonneg_right (kernel_pointwise_upper hN x y z)
        (mul_pos (phi_pos y) (phi_pos z)).le
      refine hpw.trans_eq ?_
      dsimp only [R, a1, b1, a2, b2, W]
      ring
    rw [hR_total] at hmono
    have hW_bound : 2 * (g2N N x * g x - (g1N N x) ^ 2) ≤ -(I_neg / (N : ℝ)) * W := by
      refine hmono.trans ?_
      have h2div : 2 * I_neg / (N : ℝ) = 2 * (I_neg / (N : ℝ)) := by ring
      exact mul_le_mul_of_nonneg_right (by linarith [hbalance, h2div]) hW_pos.le
    have hgx_sq : (g x) ^ 2 / (Real.cosh (x / (N : ℝ))) ^ 2 ≤ I_p1 ^ 2 * W := by
      have h1 : (g x) ^ 2 ≤ (sechPow N x * I_p1) ^ 2 :=
        pow_le_pow_left₀ (hg_pos x).le (hg_upper x) 2
      have h2 := div_le_div_of_nonneg_right h1 (pow_pos (Real.cosh_pos (x / (N : ℝ))) 2).le
      refine h2.trans_eq ?_
      dsimp only [W]
      rw [mul_pow, div_eq_mul_inv]
      ring
    have hcoeff_pos : 0 < I_neg / (2 * (N : ℝ) * I_p1 ^ 2) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hgx_sq hcoeff_pos.le
    have hsimp : I_neg / (2 * (N : ℝ) * I_p1 ^ 2) * (I_p1 ^ 2 * W) =
        (I_neg / (2 * (N : ℝ))) * W := by
      field_simp [hI_p1.ne', hN_pos.ne']
    have hassoc : -(I_neg / (2 * (N : ℝ) * I_p1 ^ 2)) * (g x) ^ 2 /
          (Real.cosh (x / (N : ℝ))) ^ 2 =
        -(I_neg / (2 * (N : ℝ) * I_p1 ^ 2) * ((g x) ^ 2 / (Real.cosh (x / (N : ℝ))) ^ 2)) := by
      ring
    have hW2 : (I_neg / (2 * (N : ℝ))) * W = (1 / 2 : ℝ) * ((I_neg / (N : ℝ)) * W) := by ring
    linarith
  -- Step C: Normalize p = Ig⁻¹ • g
  let p : ℝ → ℝ := Ig⁻¹ • g
  have hp_ker : ker p := ker_smul Ig⁻¹ hg_ker
  have hp_pos : ∀ x : ℝ, 0 < p x := fun x => mul_pos (inv_pos.mpr hIg_pos) (hg_pos x)
  have hp_mom0 : mom 0 p = 1 := by
    change ∫ x : ℝ, x ^ (2 * 0) * (Ig⁻¹ * g x) = 1
    simp only [mul_zero, pow_zero, one_mul, integral_const_mul]
    exact inv_mul_cancel₀ hIg_pos.ne'
  obtain ⟨C0, hC0, hb0⟩ := hp_ker.2.1.2 0
  obtain ⟨C1, hC1, hb1⟩ := hp_ker.2.1.2 1
  obtain ⟨C2, hC2, hb2⟩ := hp_ker.2.1.2 2
  let C_p : ℝ := max C0 (max C1 C2)
  have hC_p : 0 < C_p := lt_of_lt_of_le hC0 (le_max_left _ _)
  let c : ℝ := I_neg / (4 * (N : ℝ) * I_p1 ^ 2)
  have hc : 0 < c := by positivity
  refine ⟨p, ⟨hp_ker, hp_pos, hp_mom0⟩, (N : ℝ), c, Ig⁻¹ * I_m1, C_p,
    hN_real, hc, mul_pos (inv_pos.mpr hIg_pos) hI_m1, hC_p, ?_, ?_, ?_⟩
  · intro x
    change Ig⁻¹ * I_m1 * Real.exp (-|x|) ≤ Ig⁻¹ * g x
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg_lower x) (inv_pos.mpr hIg_pos).le
  · intro j hj x
    interval_cases j
    · exact (hb0 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · exact (hb1 x).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
    · exact (hb2 x).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
  · intro x
    have hp1 : deriv p x = Ig⁻¹ * deriv g x := by
      change deriv (fun y => Ig⁻¹ * g y) x = _
      rw [deriv_const_mul _ ((hg_ker.2.1.1 1).differentiable one_ne_zero x)]
    have hp2 : iteratedDeriv 2 p x = Ig⁻¹ * iteratedDeriv 2 g x := by
      change iteratedDeriv 2 (fun y => Ig⁻¹ * g y) x = _
      rw [iteratedDeriv_const_mul_field]
    rw [hp1, hp2]
    have hsc := mul_le_mul_of_nonneg_left (hg_logconc x) (pow_pos (inv_pos.mpr hIg_pos) 2).le
    have hL : (Ig⁻¹) ^ 2 * (iteratedDeriv 2 g x * g x - (deriv g x) ^ 2) =
        Ig⁻¹ * iteratedDeriv 2 g x * (Ig⁻¹ * g x) - (Ig⁻¹ * deriv g x) ^ 2 := by ring
    have hR : (Ig⁻¹) ^ 2 *
        (-(I_neg / (2 * (N : ℝ) * I_p1 ^ 2)) * (g x) ^ 2 / (Real.cosh (x / (N : ℝ))) ^ 2) =
        -2 * c * (Ig⁻¹ * g x) ^ 2 / (Real.cosh (x / (N : ℝ))) ^ 2 := by
      dsimp only [c]; ring
    change Ig⁻¹ * iteratedDeriv 2 g x * (Ig⁻¹ * g x) - (Ig⁻¹ * deriv g x) ^ 2 ≤
      -2 * c * (Ig⁻¹ * g x) ^ 2 / (Real.cosh (x / (N : ℝ))) ^ 2
    linarith

/-! ### Part 4: Second derivative of log and perturbation stability -/

lemma iteratedDeriv2_log {f : ℝ → ℝ} (hcd : ContDiff ℝ (2 : ℕ) f)
    (hpos : ∀ t : ℝ, 0 < f t) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.log (f t)) x =
      (iteratedDeriv 2 f x * f x - (deriv f x) ^ 2) / (f x) ^ 2 := by
  have hdiff1 : ∀ t : ℝ, DifferentiableAt ℝ f t :=
    fun t => (hcd.differentiable (by norm_num)).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (deriv f) x := by
    have hd1 : Differentiable ℝ (iteratedDeriv 1 f) :=
      ContDiff.differentiable_iteratedDeriv' 1 hcd
    rw [iteratedDeriv_one] at hd1
    exact hd1.differentiableAt
  have hd1 : deriv (fun t : ℝ => Real.log (f t)) = fun t : ℝ => deriv f t / f t := by
    ext t
    exact ((hdiff1 t).hasDerivAt.log (hpos t).ne').deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hdiv := hdiff2.hasDerivAt.div (hdiff1 x).hasDerivAt (hpos x).ne'
  change deriv (deriv f / f) x = _
  rw [hdiv.deriv]
  have h2 : deriv (deriv f) x = iteratedDeriv 2 f x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  ring

lemma perturbation_stability {p : ℝ → ℝ} {A c c_p C_p : ℝ}
    (hp : pos p) (hA : 1 ≤ A) (hc : 0 < c) (hc_p : 0 < c_p) (hC_p : 0 < C_p)
    (hp_low : ∀ x : ℝ, c_p * Real.exp (-|x|) ≤ p x)
    (hp_bd : ∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, |iteratedDeriv j p x| ≤ C_p * Real.exp (-|x|))
    (hp_lc : ∀ x : ℝ, iteratedDeriv 2 p x * p x - (deriv p x) ^ 2 ≤
      -2 * c * (p x) ^ 2 / (Real.cosh (x / A)) ^ 2)
    {M : Finset ℕ} (hM : ∀ n ∈ M, 1 ≤ n) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ → ℝ, (ker h ∧ mom 0 h = 0 ∧ away M h) →
      (∑ n ∈ M, (h (node n)) ^ 2) ≤ η ^ 2 →
      pos (p + h) ∧ ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ => Real.log (p t + h t)) x ≤
        -c / (Real.cosh (x / A)) ^ 2 := by
  obtain ⟨CM, hCM, hbd⟩ := uniform_rapid_bound hM
  let η1 : ℝ := min 1 (c_p / 4)
  let η2 : ℝ := ((63 / 400 : ℝ) * c * c_p ^ 2) / (4 * C_p + 2)
  let η : ℝ := (min η1 η2) / CM
  have hη1 : 0 < η1 := lt_min zero_lt_one (by positivity)
  have hη2 : 0 < η2 := by positivity
  have hη : 0 < η := div_pos (lt_min hη1 hη2) hCM
  have hCMη_le1 : CM * η ≤ 1 := by
    dsimp only [η]
    rw [mul_div_cancel₀ _ hCM.ne']
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hCMη_le_cp : CM * η ≤ c_p / 4 := by
    dsimp only [η]
    rw [mul_div_cancel₀ _ hCM.ne']
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hCMη_le_err : (4 * C_p + 2) * (CM * η) ≤ (63 / 400 : ℝ) * c * c_p ^ 2 := by
    have hle : CM * η ≤ η2 := by
      dsimp only [η]
      rw [mul_div_cancel₀ _ hCM.ne']
      exact min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 4 * C_p + 2)
    have h2 : (4 * C_p + 2) * η2 = (63 / 400 : ℝ) * c * c_p ^ 2 := by
      dsimp only [η2]
      field_simp [show (4 * C_p + 2 : ℝ) ≠ 0 by linarith]
    linarith
  refine ⟨η, hη, fun h ⟨hh_ker, hh_mom, hh_away⟩ hsq => ?_⟩
  have hh_bd : ∀ j ≤ 2, ∀ x : ℝ, |iteratedDeriv j h x| ≤ CM * η * Real.exp (-5 * |x|) :=
    hbd h hh_ker hh_away η hη hsq
  have hh0 : ∀ x : ℝ, |h x| ≤ CM * η * Real.exp (-5 * |x|) := fun x => by
    simpa only [iteratedDeriv_zero] using hh_bd 0 (by omega) x
  have hh1 : ∀ x : ℝ, |deriv h x| ≤ CM * η * Real.exp (-5 * |x|) := fun x => by
    simpa only [iteratedDeriv_one] using hh_bd 1 (by omega) x
  have hh2 : ∀ x : ℝ, |iteratedDeriv 2 h x| ≤ CM * η * Real.exp (-5 * |x|) :=
    fun x => hh_bd 2 le_rfl x
  have hp0 : ∀ x : ℝ, |p x| ≤ C_p * Real.exp (-|x|) := fun x => by
    simpa only [iteratedDeriv_zero] using hp_bd 0 (by omega) x
  have hp1 : ∀ x : ℝ, |deriv p x| ≤ C_p * Real.exp (-|x|) := fun x => by
    simpa only [iteratedDeriv_one] using hp_bd 1 (by omega) x
  have hp2 : ∀ x : ℝ, |iteratedDeriv 2 p x| ≤ C_p * Real.exp (-|x|) :=
    fun x => hp_bd 2 le_rfl x
  have hf_ker : ker (p + h) := ker_add hp.1 hh_ker
  have hf_lower : ∀ x : ℝ, (3 / 4 : ℝ) * p x ≤ (p + h) x := by
    intro x
    have hexp5 : Real.exp (-5 * |x|) ≤ Real.exp (-|x|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    have h1 : |h x| ≤ (c_p / 4) * Real.exp (-|x|) := by
      calc
        |h x| ≤ CM * η * Real.exp (-5 * |x|) := hh0 x
        _ ≤ (c_p / 4) * Real.exp (-|x|) :=
          mul_le_mul hCMη_le_cp hexp5 (Real.exp_pos _).le (by positivity)
    have h2 : |h x| ≤ p x / 4 := by linarith [hp_low x]
    have h3 : -(p x / 4) ≤ h x := (abs_le.mp h2).1
    change (3 / 4 : ℝ) * p x ≤ p x + h x
    linarith
  have hf_upper : ∀ x : ℝ, (p + h) x ≤ (5 / 4 : ℝ) * p x := by
    intro x
    have hexp5 : Real.exp (-5 * |x|) ≤ Real.exp (-|x|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    have h1 : |h x| ≤ (c_p / 4) * Real.exp (-|x|) := by
      calc
        |h x| ≤ CM * η * Real.exp (-5 * |x|) := hh0 x
        _ ≤ (c_p / 4) * Real.exp (-|x|) :=
          mul_le_mul hCMη_le_cp hexp5 (Real.exp_pos _).le (by positivity)
    have h2 : h x ≤ p x / 4 := (abs_le.mp (by linarith [hp_low x])).2
    change p x + h x ≤ (5 / 4 : ℝ) * p x
    linarith
  have hf_pos : ∀ x : ℝ, 0 < (p + h) x := fun x =>
    lt_of_lt_of_le (mul_pos (by norm_num) (hp.2.1 x)) (hf_lower x)
  have hf_mom0 : mom 0 (p + h) = 1 := by
    rw [mom_add hp.1 hh_ker 0, hp.2.2, hh_mom, add_zero]
  refine ⟨⟨hf_ker, hf_pos, hf_mom0⟩, fun x => ?_⟩
  have hlog := iteratedDeriv2_log (hf_ker.2.1.1 2) hf_pos x
  change iteratedDeriv 2 (fun t : ℝ => Real.log ((p + h) t)) x ≤ _
  rw [hlog, div_le_iff₀ (pow_pos (hf_pos x) 2)]
  -- Compute (p+h)''(p+h) - ((p+h)')^2
  have hd1 : deriv (p + h) x = deriv p x + deriv h x :=
    deriv_add ((hp.1.2.1.1 1).differentiable one_ne_zero x)
      ((hh_ker.2.1.1 1).differentiable one_ne_zero x)
  have hd2 : iteratedDeriv 2 (p + h) x = iteratedDeriv 2 p x + iteratedDeriv 2 h x :=
    iteratedDeriv_add (hp.1.2.1.1 2).contDiffAt (hh_ker.2.1.1 2).contDiffAt
  have hexpand :
      iteratedDeriv 2 (p + h) x * (p + h) x - (deriv (p + h) x) ^ 2 =
      (iteratedDeriv 2 p x * p x - (deriv p x) ^ 2) +
      (iteratedDeriv 2 p x * h x + iteratedDeriv 2 h x * p x +
        iteratedDeriv 2 h x * h x - 2 * deriv p x * deriv h x - (deriv h x) ^ 2) := by
    rw [hd1, hd2]; simp only [Pi.add_apply]; ring
  rw [hexpand]
  -- Bound the perturbation error E
  have hE_le :
      iteratedDeriv 2 p x * h x + iteratedDeriv 2 h x * p x +
        iteratedDeriv 2 h x * h x - 2 * deriv p x * deriv h x - (deriv h x) ^ 2 ≤
      (4 * C_p + 2) * (CM * η) * Real.exp (-4 * |x|) := by
    have hexp6 : Real.exp (-|x|) * Real.exp (-5 * |x|) ≤ Real.exp (-4 * |x|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    have hexp10 : Real.exp (-5 * |x|) * Real.exp (-5 * |x|) ≤ Real.exp (-4 * |x|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
    have hCMη_nn : 0 ≤ CM * η := by positivity
    have hsq_cm : (CM * η) * (CM * η) ≤ CM * η := by nlinarith
    have ht1 : iteratedDeriv 2 p x * h x ≤ C_p * (CM * η) * Real.exp (-4 * |x|) := by
      calc
        iteratedDeriv 2 p x * h x ≤ |iteratedDeriv 2 p x * h x| := le_abs_self _
        _ = |iteratedDeriv 2 p x| * |h x| := abs_mul _ _
        _ ≤ (C_p * Real.exp (-|x|)) * (CM * η * Real.exp (-5 * |x|)) :=
            mul_le_mul (hp2 x) (hh0 x) (abs_nonneg _) (by positivity)
        _ = C_p * (CM * η) * (Real.exp (-|x|) * Real.exp (-5 * |x|)) := by ring
        _ ≤ C_p * (CM * η) * Real.exp (-4 * |x|) :=
            mul_le_mul_of_nonneg_left hexp6 (by positivity)
    have ht2 : iteratedDeriv 2 h x * p x ≤ C_p * (CM * η) * Real.exp (-4 * |x|) := by
      calc
        iteratedDeriv 2 h x * p x ≤ |iteratedDeriv 2 h x * p x| := le_abs_self _
        _ = |iteratedDeriv 2 h x| * |p x| := abs_mul _ _
        _ ≤ (CM * η * Real.exp (-5 * |x|)) * (C_p * Real.exp (-|x|)) :=
            mul_le_mul (hh2 x) (hp0 x) (abs_nonneg _) (by positivity)
        _ = C_p * (CM * η) * (Real.exp (-|x|) * Real.exp (-5 * |x|)) := by ring
        _ ≤ C_p * (CM * η) * Real.exp (-4 * |x|) :=
            mul_le_mul_of_nonneg_left hexp6 (by positivity)
    have ht3 : iteratedDeriv 2 h x * h x ≤ (CM * η) * Real.exp (-4 * |x|) := by
      calc
        iteratedDeriv 2 h x * h x ≤ |iteratedDeriv 2 h x * h x| := le_abs_self _
        _ = |iteratedDeriv 2 h x| * |h x| := abs_mul _ _
        _ ≤ (CM * η * Real.exp (-5 * |x|)) * (CM * η * Real.exp (-5 * |x|)) :=
            mul_le_mul (hh2 x) (hh0 x) (abs_nonneg _) (by positivity)
        _ = ((CM * η) * (CM * η)) * (Real.exp (-5 * |x|) * Real.exp (-5 * |x|)) := by ring
        _ ≤ (CM * η) * Real.exp (-4 * |x|) :=
            mul_le_mul hsq_cm hexp10 (by positivity) hCMη_nn
    have ht4 : -(2 * deriv p x * deriv h x) ≤ 2 * C_p * (CM * η) * Real.exp (-4 * |x|) := by
      calc
        -(2 * deriv p x * deriv h x) ≤ |2 * deriv p x * deriv h x| := neg_le_abs _
        _ = 2 * (|deriv p x| * |deriv h x|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
        _ ≤ 2 * ((C_p * Real.exp (-|x|)) * (CM * η * Real.exp (-5 * |x|))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hp1 x) (hh1 x) (abs_nonneg _) (by positivity)) (by norm_num)
        _ = 2 * C_p * (CM * η) * (Real.exp (-|x|) * Real.exp (-5 * |x|)) := by ring
        _ ≤ 2 * C_p * (CM * η) * Real.exp (-4 * |x|) :=
            mul_le_mul_of_nonneg_left hexp6 (by positivity)
    have ht5 : -((deriv h x) ^ 2) ≤ (CM * η) * Real.exp (-4 * |x|) := by
      have hnn : 0 ≤ (CM * η) * Real.exp (-4 * |x|) := by positivity
      linarith [sq_nonneg (deriv h x)]
    linarith
  -- Compare main term and margin
  have hcosh_le : (Real.cosh (x / A)) ^ 2 ≤ Real.exp (2 * |x|) := by
    have hApos : 0 < A := by linarith
    have h1 : Real.cosh (x / A) ≤ Real.exp |x| := by
      have h2 := cosh_le_exp_abs (x / A)
      have h3 : |x / A| ≤ |x| := by
        rw [abs_div, abs_of_pos hApos]
        exact div_le_self (abs_nonneg x) hA
      exact h2.trans (Real.exp_le_exp.mpr h3)
    have hsq := pow_le_pow_left₀ (Real.cosh_pos _).le h1 2
    rw [← Real.exp_nat_mul] at hsq
    simpa only [Nat.cast_ofNat] using hsq
  have hmargin : (63 / 400 : ℝ) * c * c_p ^ 2 * Real.exp (-4 * |x|) ≤
      (7 / 25 : ℝ) * c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 := by
    have hf_sq : (9 / 16 : ℝ) * c_p ^ 2 * Real.exp (-2 * |x|) ≤ ((p + h) x) ^ 2 := by
      have h1 : (3 / 4 : ℝ) * c_p * Real.exp (-|x|) ≤ (p + h) x := by
        have := hf_lower x
        have := hp_low x
        nlinarith
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      refine le_trans ?_ hsq
      have he : (Real.exp (-|x|)) ^ 2 = Real.exp (-2 * |x|) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      refine le_of_eq ?_
      calc
        (9 / 16 : ℝ) * c_p ^ 2 * Real.exp (-2 * |x|)
          = (9 / 16 : ℝ) * c_p ^ 2 * (Real.exp (-|x|)) ^ 2 := by rw [he]
        _ = ((3 / 4 : ℝ) * c_p * Real.exp (-|x|)) ^ 2 := by ring
    have hinv : Real.exp (-2 * |x|) ≤ ((Real.cosh (x / A)) ^ 2)⁻¹ := by
      rw [show (-2 * |x|) = -(2 * |x|) by ring, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) (pow_pos (Real.cosh_pos _) 2)]
      exact hcosh_le
    have hprod := mul_le_mul hf_sq hinv (Real.exp_pos _).le (sq_nonneg _)
    have he4 : Real.exp (-2 * |x|) * Real.exp (-2 * |x|) = Real.exp (-4 * |x|) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : (9 / 16 : ℝ) * c_p ^ 2 * Real.exp (-4 * |x|) ≤
        ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 := by
      have hrew : (9 / 16 : ℝ) * c_p ^ 2 * Real.exp (-2 * |x|) * Real.exp (-2 * |x|) =
          (9 / 16 : ℝ) * c_p ^ 2 * Real.exp (-4 * |x|) := by
        rw [mul_assoc, he4]
      rw [← hrew]
      simpa only [← div_eq_mul_inv] using hprod
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (7 / 25 : ℝ) * c)
    linarith [show (7 / 25 : ℝ) * c * ((9 / 16 : ℝ) * c_p ^ 2 * Real.exp (-4 * |x|)) =
        (63 / 400 : ℝ) * c * c_p ^ 2 * Real.exp (-4 * |x|) by ring,
      show (7 / 25 : ℝ) * c * (((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2) =
        (7 / 25 : ℝ) * c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 by ring]
  have hmain : -2 * c * (p x) ^ 2 / (Real.cosh (x / A)) ^ 2 ≤
      -c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 -
      (7 / 25 : ℝ) * c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 := by
    have hsq : ((p + h) x) ^ 2 ≤ (25 / 16 : ℝ) * (p x) ^ 2 := by
      have h1 := pow_le_pow_left₀ (hf_pos x).le (hf_upper x) 2
      linarith [show ((5 / 4 : ℝ) * p x) ^ 2 = (25 / 16 : ℝ) * (p x) ^ 2 by ring]
    have hnum : (32 / 25 : ℝ) * ((p + h) x) ^ 2 ≤ 2 * (p x) ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum hc.le) (pow_pos (Real.cosh_pos (x / A)) 2).le
    have hL : c * ((32 / 25 : ℝ) * ((p + h) x) ^ 2) / (Real.cosh (x / A)) ^ 2 =
        c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 +
        (7 / 25 : ℝ) * c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 := by ring
    have hR : c * (2 * (p x) ^ 2) / (Real.cosh (x / A)) ^ 2 =
        2 * c * (p x) ^ 2 / (Real.cosh (x / A)) ^ 2 := by ring
    linarith [show -2 * c * (p x) ^ 2 / (Real.cosh (x / A)) ^ 2 =
        -(2 * c * (p x) ^ 2 / (Real.cosh (x / A)) ^ 2) by ring,
      show -c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 =
        -(c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2) by ring]
  have hE_le_margin : (4 * C_p + 2) * (CM * η) * Real.exp (-4 * |x|) ≤
      (63 / 400 : ℝ) * c * c_p ^ 2 * Real.exp (-4 * |x|) :=
    mul_le_mul_of_nonneg_right hCMη_le_err (Real.exp_pos _).le
  have hfinal_rhs : -c / (Real.cosh (x / A)) ^ 2 * ((p + h) x) ^ 2 =
      -c * ((p + h) x) ^ 2 / (Real.cosh (x / A)) ^ 2 := by ring
  linarith [hp_lc x]

end Uz03Proof

theorem Conjectures.TriangleLogSaving.Uz03 : (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let reg := fun f : ℝ → ℝ =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * Real.exp (-|x|)
let ker := fun f => sym f ∧ reg f ∧ vanish f
let node := fun n : ℕ => Real.log (n:ℝ) / 2
let mom := fun j (f : ℝ → ℝ) => ∫ x : ℝ, x^(2*(j:ℕ))*f x
let pos := fun f => ker f ∧ (∀ x, 0 < f x) ∧ mom 0 f = 1
let away := fun (M : Finset ℕ) (f : ℝ → ℝ) =>
 ∀ n : ℕ, 1 ≤ n → n ∉ M → f (node n) = 0
let basis := fun (W : (ℝ → ℝ) → Prop) (d : ℕ) =>
 ∃ b : Fin d → (ℝ → ℝ), LinearIndependent ℝ b ∧
 (∀ h : ℝ → ℝ, W h ↔ h ∈ Submodule.span ℝ (Set.range b))
∃ p, pos p ∧ ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
∀ M : Finset ℕ, 2 ≤ M.card → (∀ n ∈ M, 1 ≤ n) →
let W := fun h => ker h ∧ mom 0 h = 0 ∧ away M h
(∃ d : ℕ, M.card ≤ d+1 ∧ d ≤ M.card ∧ basis W d) ∧
(∃ η : ℝ, 0 < η ∧ ∀ h, W h → (∑ n ∈ M, (h (node n))^2) ≤ η^2 →
 pos (p+h) ∧ ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ => Real.log (p t + h t)) x ≤
  -c/(Real.cosh (x/A))^2)) := by
  obtain ⟨p, hp, A, c, c_p, C_p, hA, hc, hc_p, hC_p, hp_low, hp_bd, hp_lc⟩ :=
    Uz03Proof.exists_strictly_logconcave_witness
  refine ⟨p, hp, A, c, by linarith, hc, fun M _ hM => ?_⟩
  exact ⟨Uz03Proof.subW_basis_and_dim hM,
    Uz03Proof.perturbation_stability hp hA hc hc_p hC_p hp_low hp_bd hp_lc hM⟩
