import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.PulseGeometry

namespace GS03Support.PacketAux.Wave
noncomputable section
open Finset TH TH.SeedAux
open scoped Classical

variable {m N : ℕ} {Z : ℝ} {b c : Key}
variable (W : Wave m N Z)

def cost (t : ℕ) (b : Key) := Z^2 / 500000 + if b ∈ W.bad t then 2 * Z^2 else 0

private lemma budget (hm : 1000000000 ≤ m) (t : ℕ) :
    (∑ b ∈ keys m, W.cost t b) ≤ (m : ℝ)*Z^2 / 10000 := by
  have hb : (((keys m) ∩ W.bad t).card : ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card inter_subset_right).trans (W.bad_le t)
  have hc : ((keys m).card : ℝ) = m * (2 : ℝ) := by
    simp [keys]
  have hm' : (1000000000 : ℝ) ≤ m := by exact_mod_cast hm
  unfold cost
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter]
  simp only [sum_const, nsmul_eq_mul, hc]
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg Z),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg Z), sq_nonneg Z]

private lemma cheap (t : ℕ) (b : Key) : Z^2 / 500000 ≤ W.cost t b := by
  apply le_add_of_nonneg_right
  split <;> positivity

private lemma small_amplitude (hc : c ∈ keys m) (d : ℕ) (hd : 1000000*d ≤ (W.p c).w) :
    2 * Z * ((W.p c).a * d) ≤ Z^2 / 500000 := by
  have hZ : 0 ≤ Z := (W.weight c) ▸ mul_nonneg (W.fit hc).amp (Nat.cast_nonneg _)
  have hd' : (1000000 : ℝ) * d ≤ ((W.p c).w : ℝ) := by exact_mod_cast hd
  have hsmall := mul_le_mul_of_nonneg_left hd' (W.fit hc).amp
  rw [W.weight] at hsmall
  nlinarith only [mul_le_mul_of_nonneg_left hsmall hZ]

private lemma different (hb : b ∈ keys m) (hc : c ∈ keys m) (hbc : b.1 < c.1) (t : ℕ) :
    |cross N t (W.p b) (W.p c)| ≤ Z^2 / 500000 := by
  refine (cross_osc (W.fit hb) (W.fit hc) t).trans ?_
  rw [W.weight]
  apply W.small_amplitude hc
  exact (Nat.mul_le_mul_right _ (by decide : 1000000 ≤ 10000000)).trans (W.gap _ _ hbc)

private lemma row_bound (t : ℕ) (hb : b ∈ keys m) :
    -W.cost t b ≤ W.r t b ∧ W.r t b ≤ W.r N b + W.cost t b ∧
      ((4*t ≤ 3*N ∨ 5*N ≤ 4*t) → W.r t b ≤ W.cost t b) := by
  have hre := W.reference_nonneg hb
  have he := W.cheap t b
  have hcase (h : |W.r t b| ≤ W.cost t b) :
      -W.cost t b ≤ W.r t b ∧ W.r t b ≤ W.r N b + W.cost t b ∧
        ((4*t ≤ 3*N ∨ 5*N ≤ 4*t) → W.r t b ≤ W.cost t b) := by
    have h' := abs_le.mp h
    exact ⟨h'.1, h'.2.trans (le_add_of_nonneg_left hre), fun _ => h'.2⟩
  by_cases h : ∃ c ∈ keys m, Touch t (W.p b) (W.p c)
  · obtain ⟨c,hc,htc⟩ := h
    have hrow := W.chosen hb hc htc
    by_cases hbad : b ∈ W.bad t
    · apply hcase
      rw [hrow, cost, ite_eq_left hbad]
      refine (cross_bound (W.fit hb) (W.fit hc) t).trans ?_
      rw [W.weight, W.weight]
      nlinarith [sq_nonneg Z]
    rcases lt_trichotomy b.1 c.1 with hbc | hbc | hbc
    · apply hcase
      rw [hrow]
      exact (W.different hb hc hbc t).trans he
    · have hmate : c = mate b := by
        have hne : b ≠ c := by
          intro h
          subst c
          exact hbad (mem_union_left _ (mem_filter.mpr ⟨hb, htc⟩))
        rcases b with ⟨i,b⟩
        rcases c with ⟨j,c⟩
        change i = j at hbc
        subst j
        cases b <;> cases c <;> simp_all only [mate, ne_eq, not_true_eq_false, Bool.not_true,
          Bool.not_false]
      subst c
      have hn := W.near hb htc
      have hw : 1000000 * Nat.dist t N ≤ W.w b.1 := by
        by_contra! hu
        apply hbad
        refine mem_union_right _ (mem_product.mpr ⟨?_, mem_univ _⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (index_lt hb), hn.1, hu.le⟩
      have hl : |W.r t b - W.r N b| ≤ W.cost t b := by
        rw [hrow, W.reference hb]
        refine (cross_lip (W.fit hb) (W.fit (mate_mem hb)) t).trans ?_
        rw [W.weight]
        exact (W.small_amplitude (mate_mem hb) _ hw).trans he
      have hbnd := abs_le.mp hl
      exact ⟨by linarith, by linarith, fun h => (hn.2 h).elim⟩
    · apply hcase
      rw [hrow, cross_comm (W.fit hb) (W.fit hc)]
      exact (W.different hc hb hbc t).trans he
  · push Not at h
    apply hcase
    have hz : W.r t b = 0 := by
      refine sum_eq_zero fun c hc => ?_
      by_contra hn
      exact h c hc (cross_touch (W.fit hc) hn)
    rw [hz, abs_zero]
    exact (by positivity : 0 ≤ Z^2 / 500000).trans he

theorem controls (hm : 1000000000 ≤ m) (t : ℕ) :
    -((m : ℝ)*Z^2 / 10000) ≤ S (sheet (keys m) W.p) N t ∧
    S (sheet (keys m) W.p) N t ≤ S (sheet (keys m) W.p) N N + (m : ℝ)*Z^2 / 10000 ∧
    ((4*t ≤ 3*N ∨ 5*N ≤ 4*t) →
      |S (sheet (keys m) W.p) N t| ≤ (m : ℝ)*Z^2 / 10000) := by
  rw [sum_rows W.layout, sum_rows W.layout]
  have hlo : -((m : ℝ)*Z^2 / 10000) ≤ ∑ b ∈ keys m, W.r t b := by
    refine (neg_le_neg (W.budget hm t)).trans ?_
    rw [← sum_neg_distrib]
    exact sum_le_sum fun _ hb => (W.row_bound t hb).1
  refine ⟨hlo, ?_, fun ho => abs_le.mpr ⟨hlo, ?_⟩⟩
  · have h := sum_le_sum (s := keys m) (fun b hb => (W.row_bound t hb).2.1)
    rw [sum_add_distrib] at h
    exact h.trans (add_le_add_right (W.budget hm t) _)
  · exact (sum_le_sum (s := keys m) (fun b hb => (W.row_bound t hb).2.2 ho)).trans
      (W.budget hm t)

end
end GS03Support.PacketAux.Wave
