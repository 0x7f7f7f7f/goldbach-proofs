import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Sandwich

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1. Uses the quotient map and estimates
-- of the ShiftedSieve argument of dhw1225, 2e79e8c715, Apache-2.0.

/-! # Uniform estimates for the congruence classes used in the Selberg sieve -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Quartic7.Sieve
open Quartic7.Field Supply Semi LogGrid
def Uniform (C R : ℝ) (s : Finset Quad) (V E : ℝ) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (π : Quad →+ G),
    (∀ g, ∃ z, π z = g ∧ ‖z‖ ≤ C*R) → ∀ w,
      |(Fintype.card G:ℝ) * ((s.filter fun x => π x = w).card:ℝ) - V| ≤ E

theorem to_window :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : Level} {Z : ℕ} {R V E : ℝ} {s : Finset Quad}, 0 < M →
      1 ≤ R → (idx M:ℝ) * (Z:ℝ)^2 ≤ R^4 → Uniform C R s V E → Window M Z s V E := by
  obtain ⟨C,hC,h⟩ := near_level
  refine ⟨C,hC,?_⟩
  intro M Z R V E s hm hr hs hu q hp ho hq w
  let _ : Finite (O ⧸ modulus M) :=
    (modulus M).finiteQuotientOfFreeOfNeBot (modulus_ne hm)
  let _ := Fintype.ofFinite (O ⧸ modulus M)
  let _ : ∀ P : q, Fintype (O ⧸ P.val) := residueFintype hp
  have hh : (period q:ℝ) ≤ (Z:ℝ)^2 := by rw [sq]; exact_mod_cast hq
  have hb := hu (levelReduce M q) (h M q hm hp ho R hr
    ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans hs)) w
  rw [Fintype.card_prod,level_card,residue_card,Nat.cast_mul] at hb
  convert hb using 1
  congr 5
  ext
  simp


variable {t C : ℝ} {v : Space}

theorem uniform_boundary {K ε : ℝ} (ht : t^4 = 7) (hC : 1 ≤ C)
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ Y R : ℝ, 1 ≤ R → A*R ≤ Y →
      ∀ Ω, BoundaryEstimate Ω K ε →
        Uniform C R (lattice t Ω Y) (vol Ω * Y^4) (A * Y^3 * R) := by
  let J := ‖(equiv ht).toContinuousLinearMap‖
  have hJ : 0 ≤ J := norm_nonneg _
  have hc := zero_lt_one.trans_le hC
  have hx := radius_pos ht 1
  let B := radius ht 1 + J*C
  have hB : 0 < B := by unfold B; positivity
  let A := max (4*B/ε) (2*K*B)
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨A,hA,?_⟩
  intro Y R hr hY Ω h G _ _ π hπ w
  have hR := zero_lt_one.trans_le hr
  have hy : 0 < Y := (mul_pos hA hR).trans_le hY
  let r := B*R/Y
  have hrr : 0 < r := by unfold r; positivity
  have heq : r*Y = B*R := div_mul_cancel₀ _ hy.ne'

  have hε' : 2*r < ε := by
    rw [← mul_lt_mul_iff_left₀ hy,mul_assoc,heq]
    have hm := (mul_le_mul_of_nonneg_right (show 4*B/ε ≤ A from le_max_left _ _) hR.le).trans hY
    rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hm
    linarith only [hm,mul_pos hB hR]
  have hsharp : ∀ g, ∃ z, π z = g ∧ ‖emb t z‖ < r*Y := by
    intro g
    obtain ⟨z,hz,hz'⟩ := hπ g
    refine ⟨z,hz,(emb_le_norm ht _).trans_lt ((mul_le_mul_of_nonneg_left hz' hJ).trans_lt ?_)⟩
    rw [heq,← mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_left _ hx) hR
  have hb' : radius ht 1 ≤ r*Y := by
    rw [heq]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hJ hc.le)) (le_mul_of_one_le_right hB.le hr)

  refine (h.count ht hy hrr hε' hb' π hsharp w).trans ?_
  calc
    _ = (2*K*B)*Y^3*R := by unfold r; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hR.le

lemma uniform_angular (ht : t^4 = 7) (hv : solid v) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ Y R : ℝ, 1 ≤ R → A*R ≤ Y →
      ∀ u ∈ square 0 1, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Uniform C R (lattice t (cell (chart v u) δ) Y)
        (vol (cell (chart v u) δ) * Y^4) (A * Y^3 * R) := by
  obtain ⟨K,ε,hK,hε,h⟩ := cell_boundary_estimate hv
  obtain ⟨A,hA,hh⟩ := uniform_boundary ht hC hK hε
  exact ⟨A,hA,fun Y R hr hy u hu δ hd hd' => hh Y R hr hy _ (h u hu δ hd hd')⟩

lemma class_chart_count (ht : t^4 = 7) (hv : solid v) {m : Level} (hm : 0 < m) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, ∀ w : Residue.Ring m,
      ∀ u ∈ square 0 1, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      vol (cell (chart v u) δ) * Y^4 / (idx m:ℝ) - A*Y^3 ≤
        ((lattice t (cell (chart v u) δ) Y).filter fun x => Residue.res m x = w).card := by
  obtain ⟨K,ε,hK,hε,h⟩ := cell_boundary_estimate hv
  obtain ⟨A,hA,hh⟩ := count_class hm ht hK hε
  refine ⟨A,hA,?_⟩
  filter_upwards [hh] with Y hY w u hu δ hd hd'
  exact hY _ (h u hu δ hd hd') w

end Quartic7.Sieve
