import Mathlib
import Conjectures.Bsd.ClosureHwDCoverWeightJoint

/- The reward coefficient Rb against D.
Each step term is capped by Omega times
3 + 2 H / 3 times D, using m at most b m
and min ell times the b m product at most D.
Omega, H, step count and D or K are outside
inputs; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwRbDCoverJointAux

lemma bm_nonneg (q : Strip) : 0 ≤ q.b * q.m :=
  mul_nonneg (le_trans zero_le_one q.bank_one) q.weight.le

lemma m_le_bm (q : Strip) : q.m ≤ q.b * q.m := by
  have h := mul_le_mul_of_nonneg_right q.bank_one q.weight.le
  simpa using h

end ClosureHwRbDCoverJointAux

open ClosureHwRbDCoverJointAux in
theorem Conjectures.Bsd.ClosureHwRbDCoverJoint :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ Ω H : ℝ, 0 ≤ Ω → (∀ a : E, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q ≤ Ω) → L.d.η ^ 2 ≤ H → 0 ≤ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) ≤ ((Finset.univ : Finset E).card : ℝ) * Ω * (3 + 2 * H / 3) * (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) ∧ (0 < L.cover → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * Ω * (3 + 2 * H / 3) * ((∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover)) ∧ (∀ M : ℝ, 0 < L.cover → (∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2) / Real.sqrt L.cover ≤ M → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * Ω * (3 + 2 * H / 3) * M) ∧ ∀ K : ℝ, 0 ≤ K → (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) → 0 < L.cover → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((Finset.univ : Finset E).card : ℝ) * Ω * (3 + 2 * H / 3) * (Real.sqrt 2 * K)) := by
  intro I E _ _ S L hL Ω H hΩ hweight hη
  set Dv : ℝ := ∑ j, (L.slot j).ℓ * ((L.slot j).b * (L.slot j).m) ^ 2 with hDdef
  set Rb : ℝ := ∑ a, weight (L.step a).q *
      min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ *
      (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
        (2 + 2 * (L.d.η ^ 2 / 3)) *
          ((L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m)) with hRbdef
  have hH_nonneg : (0 : ℝ) ≤ H :=
    le_trans (sq_nonneg _) hη
  have hcoef_nonneg : (0 : ℝ) ≤ 3 + 2 * H / 3 := by
    linarith only [hH_nonneg]
  have hD_nonneg : (0 : ℝ) ≤ Dv :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (L.slot j).pos.le (sq_nonneg _)
  have hterm_nonneg : ∀ a : E, (0 : ℝ) ≤ weight (L.step a).q *
      min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ *
      (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
        (2 + 2 * (L.d.η ^ 2 / 3)) *
          ((L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m)) := by
    intro a
    have h1 : (0 : ℝ) ≤ (L.slot (L.step a).low).m *
          (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).m *
          (L.slot (L.step a).high).b :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (L.slot (L.step a).low).weight.le
        (le_trans zero_le_one (L.slot (L.step a).low).bank_one))
        (L.slot (L.step a).high).weight.le)
        (le_trans zero_le_one (L.slot (L.step a).high).bank_one)
    have h2 : (0 : ℝ) ≤ (2 + 2 * (L.d.η ^ 2 / 3)) *
          ((L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m) := by
      refine mul_nonneg ?_ (mul_nonneg
        (L.slot (L.step a).low).weight.le
        (L.slot (L.step a).high).weight.le)
      have h : (0 : ℝ) ≤ L.d.η ^ 2 / 3 :=
        div_nonneg (sq_nonneg _) (by norm_num)
      linarith only [h]
    exact mul_nonneg (mul_nonneg (weight_pos (L.step a).q).le
      (le_min (L.slot (L.step a).low).pos.le
        (L.slot (L.step a).high).pos.le)) (by linarith only [h1, h2])
  have hRb_nonneg : (0 : ℝ) ≤ Rb :=
    Finset.sum_nonneg fun a _ => hterm_nonneg a
  have hterm_le : ∀ a : E, weight (L.step a).q *
      min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ *
      (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
          (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
        (2 + 2 * (L.d.η ^ 2 / 3)) *
          ((L.slot (L.step a).low).m *
            (L.slot (L.step a).high).m)) ≤
      Ω * (3 + 2 * H / 3) * Dv := by
    intro a
    set x : ℝ := (L.slot (L.step a).low).b * (L.slot (L.step a).low).m with hx
    set y : ℝ := (L.slot (L.step a).high).b * (L.slot (L.step a).high).m with hy
    set e1 : ℝ := (L.slot (L.step a).low).ℓ with he1
    set e2 : ℝ := (L.slot (L.step a).high).ℓ with he2
    have hx_nonneg : (0 : ℝ) ≤ x := bm_nonneg _
    have hy_nonneg : (0 : ℝ) ≤ y := bm_nonneg _
    have he1_pos : (0 : ℝ) < e1 := (L.slot (L.step a).low).pos
    have he2_pos : (0 : ℝ) < e2 := (L.slot (L.step a).high).pos
    have hmin_nonneg : (0 : ℝ) ≤ min e1 e2 :=
      le_min he1_pos.le he2_pos.le
    have hsingle1 : e1 * x ^ 2 ≤ Dv :=
      Finset.single_le_sum (fun j _ =>
        mul_nonneg (L.slot j).pos.le (sq_nonneg _))
        (Finset.mem_univ (L.step a).low)
    have hsingle2 : e2 * y ^ 2 ≤ Dv :=
      Finset.single_le_sum (fun j _ =>
        mul_nonneg (L.slot j).pos.le (sq_nonneg _))
        (Finset.mem_univ (L.step a).high)
    have hmin_xy : min e1 e2 * (x * y) ≤ Dv := by
      have hxy : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
        have h := sq_nonneg (x - y)
        nlinarith only [h]
      have h1 : min e1 e2 * (2 * (x * y)) ≤
          min e1 e2 * (x ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left hxy hmin_nonneg
      have h2 : min e1 e2 * x ^ 2 ≤ e1 * x ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left e1 e2) (sq_nonneg x)
      have h3 : min e1 e2 * y ^ 2 ≤ e2 * y ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right e1 e2) (sq_nonneg y)
      have heq : min e1 e2 * (x ^ 2 + y ^ 2) =
          min e1 e2 * x ^ 2 + min e1 e2 * y ^ 2 := by ring
      have heq2 : min e1 e2 * (2 * (x * y)) =
          2 * (min e1 e2 * (x * y)) := by ring
      linarith only [h1, h2, h3, heq, heq2, hsingle1, hsingle2]
    have hmprod : (L.slot (L.step a).low).m *
          (L.slot (L.step a).high).m ≤ x * y :=
      mul_le_mul (m_le_bm _) (m_le_bm _)
        (L.slot (L.step a).high).weight.le hx_nonneg
    have hc_nonneg : (0 : ℝ) ≤ 2 + 2 * (L.d.η ^ 2 / 3) := by
      have h : (0 : ℝ) ≤ L.d.η ^ 2 / 3 :=
        div_nonneg (sq_nonneg _) (by norm_num)
      linarith only [h]
    have hbracket : ((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m) ≤
        (3 + 2 * H / 3) * (x * y) := by
      have h1 : (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m) ≤
          (2 + 2 * (L.d.η ^ 2 / 3)) * (x * y) :=
        mul_le_mul_of_nonneg_left hmprod hc_nonneg
      have hxy_nonneg : (0 : ℝ) ≤ x * y :=
        mul_nonneg hx_nonneg hy_nonneg
      have h2 : (3 + 2 * (L.d.η ^ 2 / 3)) * (x * y) ≤
          (3 + 2 * H / 3) * (x * y) := by
        refine mul_le_mul_of_nonneg_right ?_ hxy_nonneg
        linarith only [hη]
      have heq : (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b = x * y := by ring
      have heq2 : x * y + (2 + 2 * (L.d.η ^ 2 / 3)) * (x * y) =
          (3 + 2 * (L.d.η ^ 2 / 3)) * (x * y) := by ring
      linarith only [h1, h2, heq, heq2]
    have hbracket_nonneg : (0 : ℝ) ≤
        ((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m) := by
      have h1 : (0 : ℝ) ≤ (L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b :=
        mul_nonneg (mul_nonneg (mul_nonneg
          (L.slot (L.step a).low).weight.le
          (le_trans zero_le_one (L.slot (L.step a).low).bank_one))
          (L.slot (L.step a).high).weight.le)
          (le_trans zero_le_one (L.slot (L.step a).high).bank_one)
      have h2 : (0 : ℝ) ≤ (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m) :=
        mul_nonneg hc_nonneg (mul_nonneg
          (L.slot (L.step a).low).weight.le
          (L.slot (L.step a).high).weight.le)
      linarith only [h1, h2]
    have hmin_bracket : min e1 e2 *
          (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
            (2 + 2 * (L.d.η ^ 2 / 3)) *
              ((L.slot (L.step a).low).m *
                (L.slot (L.step a).high).m)) ≤
        (3 + 2 * H / 3) * Dv := by
      have h1 := mul_le_mul_of_nonneg_left hbracket hmin_nonneg
      have h2 : min e1 e2 * ((3 + 2 * H / 3) * (x * y)) =
          (3 + 2 * H / 3) * (min e1 e2 * (x * y)) := by ring
      have h3 := mul_le_mul_of_nonneg_left hmin_xy hcoef_nonneg
      linarith only [h1, h2, h3]
    have hweight_nonneg : (0 : ℝ) ≤ weight (L.step a).q :=
      (weight_pos (L.step a).q).le
    have hmin_bracket_nonneg : (0 : ℝ) ≤ min e1 e2 *
        (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m)) :=
      mul_nonneg hmin_nonneg hbracket_nonneg
    calc weight (L.step a).q * min e1 e2 *
          (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
            (2 + 2 * (L.d.η ^ 2 / 3)) *
              ((L.slot (L.step a).low).m *
                (L.slot (L.step a).high).m))
        = weight (L.step a).q * (min e1 e2 *
          (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b *
              (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) +
            (2 + 2 * (L.d.η ^ 2 / 3)) *
              ((L.slot (L.step a).low).m *
                (L.slot (L.step a).high).m))) := by ring
      _ ≤ Ω * ((3 + 2 * H / 3) * Dv) :=
          mul_le_mul (hweight a) hmin_bracket
            hmin_bracket_nonneg hΩ
      _ = Ω * (3 + 2 * H / 3) * Dv := by ring
  have hRb_le : Rb ≤ ((Finset.univ : Finset E).card : ℝ) *
      Ω * (3 + 2 * H / 3) * Dv := by
    calc Rb ≤ ∑ _a : E, Ω * (3 + 2 * H / 3) * Dv :=
          Finset.sum_le_sum fun a _ => hterm_le a
      _ = ((Finset.univ : Finset E).card : ℝ) *
            Ω * (3 + 2 * H / 3) * Dv := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hcoef_total_nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset E).card : ℝ) * Ω * (3 + 2 * H / 3) :=
    mul_nonneg (mul_nonneg (by positivity) hΩ) hcoef_nonneg
  have hratio : 0 < L.cover → Rb / Real.sqrt L.cover ≤
      ((Finset.univ : Finset E).card : ℝ) * Ω * (3 + 2 * H / 3) *
        (Dv / Real.sqrt L.cover) := by
    intro hcover
    have hsqrt_pos : (0 : ℝ) < Real.sqrt L.cover :=
      Real.sqrt_pos.mpr hcover
    have hsqrt_ne : Real.sqrt L.cover ≠ 0 := hsqrt_pos.ne'
    rw [div_le_iff₀ hsqrt_pos]
    have heq : ((Finset.univ : Finset E).card : ℝ) * Ω *
          (3 + 2 * H / 3) * (Dv / Real.sqrt L.cover) *
          Real.sqrt L.cover =
        ((Finset.univ : Finset E).card : ℝ) * Ω *
          (3 + 2 * H / 3) * Dv := by
      field_simp <;> ring
    linarith only [hRb_le, heq]
  refine ⟨hRb_nonneg, hRb_le, hratio, fun M hcover hM => ?_,
    fun K hK hcap hcover => ?_⟩
  · exact (hratio hcover).trans
      (mul_le_mul_of_nonneg_left hM hcoef_total_nonneg)
  · have hD_K := (Conjectures.Bsd.ClosureHwDCoverWeightJoint L hL).2.2.2.2.2.2.2.2.2.1
      K hK hcap
    have hsqrt_pos : (0 : ℝ) < Real.sqrt L.cover :=
      Real.sqrt_pos.mpr hcover
    have hD_ratio : Dv / Real.sqrt L.cover ≤ Real.sqrt 2 * K := by
      rw [div_le_iff₀ hsqrt_pos]
      have hsqrt2 : Real.sqrt (2 * L.cover) =
          Real.sqrt 2 * Real.sqrt L.cover :=
        Real.sqrt_mul (by norm_num) L.cover
      rw [hsqrt2] at hD_K
      have heq : Real.sqrt 2 * K * Real.sqrt L.cover =
          K * (Real.sqrt 2 * Real.sqrt L.cover) := by ring
      linarith only [hD_K, heq, hDdef]
    exact (hratio hcover).trans
      (mul_le_mul_of_nonneg_left hD_ratio hcoef_total_nonneg)
