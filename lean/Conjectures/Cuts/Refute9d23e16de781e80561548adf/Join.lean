import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Finset Filter Topology

namespace P61

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def GoodWords (obs : (ℕ → Bool) → ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ ε : ℝ, 0 < ε →
    ∃ (L : ℕ) (u : ℕ → Bool), 0 < L ∧
      ∀ (w : ℕ → Bool) (a : ℕ), (∀ i < L, w (a + i) = u i) →
        ∀ k : ℤ, k ≠ 0 → k.natAbs ≤ N →
          ‖∑ i ∈ range L, e (k * obs w (a + i))‖ ≤ ε * L

namespace Join

private def level (L : ℕ → ℕ) (a : ℕ) :=
  Nat.findGreatest (fun j => j * L j ≤ a) a

private theorem level_spec (L : ℕ → ℕ) (a : ℕ) :
    level L a * L (level L a) ≤ a :=
  Nat.findGreatest_spec (P := fun j => j * L j ≤ a) (Nat.zero_le a) (by simp)

private theorem level_ge (L : ℕ → ℕ) (N : ℕ) {a : ℕ} (ha : max N (N * L N) ≤ a) :
    N ≤ level L a :=
  Nat.le_findGreatest (P := fun j => j * L j ≤ a)
    (max_le_iff.mp ha).1 (max_le_iff.mp ha).2

private def cut (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => cut D i + D (cut D i)

private theorem cut_mono {D : ℕ → ℕ} (hD : ∀ a, 0 < D a) : StrictMono (cut D) :=
  strictMono_nat_of_lt_succ fun i => Nat.lt_add_of_pos_right (hD (cut D i))

private def owner (D : ℕ → ℕ) (n : ℕ) :=
  Nat.findGreatest (fun i => cut D i ≤ n) n

private theorem owner_le (D : ℕ → ℕ) (n : ℕ) : cut D (owner D n) ≤ n :=
  Nat.findGreatest_spec (P := fun i => cut D i ≤ n) (Nat.zero_le n) (Nat.zero_le n)

private theorem owner_ge {D : ℕ → ℕ} (hD : ∀ a, 0 < D a) {i n : ℕ}
    (hi : cut D i ≤ n) : i ≤ owner D n :=
  Nat.le_findGreatest (P := fun t => cut D t ≤ n) (((cut_mono hD).id_le i).trans hi) hi

private theorem owner_lt {D : ℕ → ℕ} (hD : ∀ a, 0 < D a) (n : ℕ) :
    n < cut D (owner D n + 1) := by
  by_contra! h
  exact (Nat.not_succ_le_self _) (owner_ge hD h)

private theorem concat {D : ℕ → ℕ} (hD : ∀ a, 0 < D a) (u : ℕ → ℕ → Bool) :
    ∃ w : ℕ → Bool, ∀ i, ∀ t < D (cut D i), w (cut D i + t) = u (cut D i) t := by
  refine ⟨fun n => u (cut D (owner D n)) (n - cut D (owner D n)), ?_⟩
  intro i t ht
  have he : owner D (cut D i + t) = i := by
    apply le_antisymm _ (owner_ge hD (Nat.le_add_right _ _))
    apply Nat.le_of_lt_succ
    apply (cut_mono hD).lt_iff_lt.mp
    exact (owner_le D _).trans_lt (Nat.add_lt_add_left ht _)
  simp only [he, Nat.add_sub_cancel_left]

private theorem sum_bound {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1) (n : ℕ) :
    ‖∑ t ∈ range n, z t‖ ≤ n := by
  simpa [hz] using norm_sum_le (range n) z

private theorem at_cut {D : ℕ → ℕ} (hD : ∀ a, 0 < D a) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ = 1) {δ : ℝ} (hδ : 0 < δ) (C : ℕ)
    (h : ∀ i, C ≤ cut D i →
      ‖∑ t ∈ range (D (cut D i)), z (cut D i + t)‖ ≤ δ * D (cut D i)) (i : ℕ) :
    ‖∑ t ∈ range (cut D i), z t‖ ≤ (cut D C : ℝ) + δ * cut D i := by
  induction i with
  | zero => simp [cut]
  | succ i ih =>
    by_cases hi : i < C
    · refine (sum_bound hz _).trans (le_add_of_le_of_nonneg ?_ (by positivity))
      exact_mod_cast (cut_mono hD).monotone hi
    have h' := h i (le_trans (le_of_not_gt hi) ((cut_mono hD).id_le i))
    rw [cut, sum_range_add, Nat.cast_add, mul_add, ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add ih h')

private theorem between_cuts {D : ℕ → ℕ} (hD : ∀ a, 0 < D a) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ = 1) {δ : ℝ} (hδ : 0 < δ) (C : ℕ)
    (h : ∀ i, C ≤ cut D i →
      ‖∑ t ∈ range (D (cut D i)), z (cut D i + t)‖ ≤ δ * D (cut D i) ∧
      (D (cut D i) : ℝ) ≤ δ * cut D i) (n : ℕ) (hn : cut D C ≤ n) :
    ‖∑ t ∈ range n, z t‖ ≤ (cut D C : ℝ) + δ * n + δ * n := by
  let i := owner D n
  let r := n - cut D i
  have hi : cut D i ≤ n := owner_le D n
  have ht : n < cut D i + D (cut D i) := owner_lt hD n
  have he : cut D i + r = n := Nat.add_sub_of_le hi
  have hr : r ≤ D (cut D i) := by omega
  have hC : C ≤ cut D i := le_trans (owner_ge hD hn) ((cut_mono hD).id_le i)
  have hbound := at_cut hD hz hδ C (fun j hj => (h j hj).1) i
  have hmul : δ * (cut D i : ℝ) ≤ δ * n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hδ.le
  have hlast : ‖∑ t ∈ range r, z (cut D i + t)‖ ≤ δ * n := by
    refine (sum_bound (z := fun t => z (cut D i + t)) (fun _ => hz _) r).trans ?_
    exact le_trans (by exact_mod_cast hr : (r : ℝ) ≤ D (cut D i)) ((h i hC).2.trans hmul)
  calc
    _ = ‖(∑ t ∈ range (cut D i), z t) + ∑ t ∈ range r, z (cut D i + t)‖ := by
      rw [← sum_range_add, he]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      (hbound.trans (add_le_add le_rfl hmul)) hlast)

private theorem avg_zero {D : ℕ → ℕ} (hD : ∀ a, 0 < D a) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ = 1)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ i, C ≤ cut D i →
      ‖∑ t ∈ range (D (cut D i)), z (cut D i + t)‖ ≤ δ * D (cut D i) ∧
      (D (cut D i) : ℝ) ≤ δ * cut D i) :
    Tendsto (fun n : ℕ => (∑ t ∈ range n, z t) / (n : ℂ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨C, hC⟩ := h _ hδ
  have hsmall : ∀ᶠ n : ℕ in atTop, (cut D C : ℝ) / n < ε / 3 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop (cut D C), eventually_gt_atTop 0, hsmall] with n hn hp hs
  have hp' : 0 < (n : ℝ) := by exact_mod_cast hp
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hp']
  refine (between_cuts hD hz hδ C hC n hn).trans_lt ?_
  linarith [(div_lt_iff₀ hp').mp hs]

end Join

open Join in

theorem join_words {obs : (ℕ → Bool) → ℕ → ℝ} (h : GoodWords obs) :
    ∃ w : ℕ → Bool, ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, e (k * obs w i)) / (n : ℂ)) atTop (𝓝 0) := by
  choose L u hL hu using fun j : ℕ =>
    h (j + 1) (Nat.succ_pos _) (1 / ((j : ℝ) + 1)) (by positivity)
  let D := fun a => L (level L a)
  have hD : ∀ a, 0 < D a := fun a => hL (level L a)
  obtain ⟨w, hw⟩ := concat hD (fun a => u (level L a))
  refine ⟨w, fun k hk => avg_zero hD (z := fun i => e (k * obs w i)) (fun _ => norm_e _) ?_⟩
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let N := max (m + 1) k.natAbs
  refine ⟨max N (N * L N), fun i hi => ?_⟩
  let a := cut D i
  let j := level L a
  have hN : N ≤ j := level_ge L N hi
  have hj : m + 1 ≤ j := (le_max_left _ _).trans hN
  have hj' : (m : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have hsmall : 1 / (j : ℝ) ≤ δ :=
    (one_div_le_one_div_of_le (by positivity) hj').trans hm.le
  constructor
  · have hk' : k.natAbs ≤ j + 1 := le_trans ((le_max_right _ _).trans hN) (Nat.le_succ _)
    have hjp : 0 < (j : ℝ) := by linarith
    have he : 1 / ((j : ℝ) + 1) ≤ δ :=
      (one_div_le_one_div_of_le hjp (by linarith)).trans hsmall
    exact (hu j w a (hw i) k hk hk').trans
      (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  · have he : (j : ℝ) * L j ≤ a := by exact_mod_cast level_spec L a
    have hjp : 0 < (j : ℝ) := by linarith
    calc
      (D a : ℝ) = 1 / (j : ℝ) * (j * (L j : ℝ)) := by
        rw [← mul_assoc, one_div, inv_mul_cancel₀ hjp.ne', one_mul]
      _ ≤ δ * a := mul_le_mul hsmall he (by positivity) hδ.le

end P61
