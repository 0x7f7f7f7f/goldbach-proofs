import Mathlib
import Conjectures.Bsd.ClosureHwHypothesesConverged
import Conjectures.Bsd.ClosureHwCoverPosSource
import Conjectures.Bsd.ClosureHwLegalInjectiveRoute
import Conjectures.Bsd.ClosureHwJointExternals

/- Ret in S assembly audit.  Legality already
places the return prime inside S, so the image
cardinality plus one is at most the size of a
finite S and the assembly bounds improve the
factor from the size of S to that size
minus one.  Finiteness of S is not proved and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwRetInSAssembly :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.ret.p ∈ S ∧ S.Nonempty ∧ (S.Finite → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) + 1 ≤ (S.ncard : ℝ) ∧ 1 ≤ (S.ncard : ℝ) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 * ((S.ncard : ℝ) - 1)) ∧ ∀ ε C P : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → L.cost ≤ C * (L.d.N : ℝ) → (L.ret.p.val : ℝ) ≤ P → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (C / (ε * Real.log 200))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1)) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨-, hedges, -, -, -, hcardE, -⟩ :=
    Conjectures.Bsd.ClosureHwLegalInjectiveRoute L hL
  have hret : L.ret.p ∈ S := hL.prime
  have hmem : ∀ p ∈ Finset.univ.image
        (fun a : E => (L.step a).q.1),
      p ∈ S ∧ p ≠ L.ret.p := by
    intro p hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    exact hedges a
  have himg_succ : S.Finite →
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) + 1 ≤
        (S.ncard : ℝ) := by
    intro hS
    have hsub2 : (↑(insert L.ret.p (Finset.univ.image
          (fun a : E => (L.step a).q.1))) :
        Set Nat.Primes) ⊆ S := by
      intro p hp
      rw [Finset.coe_insert, Set.mem_insert_iff] at hp
      rcases hp with rfl | hp
      · exact hret
      · exact (hmem p (Finset.mem_coe.mp hp)).1
    have h := Set.ncard_le_ncard hsub2 hS
    rw [Set.ncard_coe_finset] at h
    have hnotmem : L.ret.p ∉ Finset.univ.image
        (fun a : E => (L.step a).q.1) := by
      intro hp
      exact (hmem L.ret.p hp).2 rfl
    rw [Finset.card_insert_of_notMem hnotmem] at h
    have h' : (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card + 1 : ℕ) : ℝ) ≤
        (S.ncard : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith only [h']
  have hfinite_part : S.Finite →
      (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) + 1 ≤
        (S.ncard : ℝ) ∧ 1 ≤ (S.ncard : ℝ) ∧
        ((Finset.univ : Finset E).card : ℝ) ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 *
            ((S.ncard : ℝ) - 1) := by
    intro hS
    have himg := himg_succ hS
    have himg_nonneg : (0 : ℝ) ≤
        (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hM : (((Finset.univ.image
          (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤
        (S.ncard : ℝ) - 1 := by linarith only [himg]
    refine ⟨himg, by linarith only [himg, himg_nonneg], ?_⟩
    exact le_trans hcardE
      (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
  refine ⟨hret, ⟨L.ret.p, hret⟩, hfinite_part,
    fun ε C P hε hge hslot hS hcost hP => ?_⟩
  obtain ⟨hRbJ, hWJ, -, hcardJ, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwJointExternals L hL ε C P
      hε hge hslot hS hcost hP
  have hcover : 0 < L.cover :=
    ((Conjectures.Bsd.ClosureHwCoverPosSource L hL).2.2.1
      hslot).2.2.2
  have himg := himg_succ hS
  have hM : (((Finset.univ.image
        (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤
      (S.ncard : ℝ) - 1 := by linarith only [himg]
  have hM_nonneg : (0 : ℝ) ≤ (S.ncard : ℝ) - 1 :=
    le_trans (Nat.cast_nonneg _) hM
  obtain ⟨-, -, -, -, -, -, hcardE2, hRb, -, -⟩ :=
    Conjectures.Bsd.ClosureHwHypothesesConverged L hL
      ε ((S.ncard : ℝ) - 1) hε hge hcover hM
  have hlogp_le : logp L.ret.p ≤ Real.log P := by
    unfold logp
    apply Real.log_le_log _ hP
    exact_mod_cast L.ret.p.property.pos
  have hbase_nonneg : (0 : ℝ) ≤
      (2 * logp L.ret.p) / ε :=
    div_nonneg (mul_nonneg (by norm_num)
      (logp_pos L.ret.p).le) hε.le
  have hbase : (2 * logp L.ret.p) / ε ≤
      (2 * Real.log P) / ε := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _
      (inv_nonneg.mpr hε.le)
    linarith only [hlogp_le]
  have hA : ((2 * logp L.ret.p) / ε) ^ 2 ≤
      ((2 * Real.log P) / ε) ^ 2 :=
    pow_le_pow_left₀ hbase_nonneg hbase 2
  have hN_pos : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hK0_le : Real.sqrt
        (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)) ≤
      Real.sqrt (C / (ε * Real.log 200)) := by
    apply Real.sqrt_le_sqrt
    have hlog200 : (0 : ℝ) < Real.log 200 :=
      Real.log_pos (by norm_num)
    have hcostN_C : L.cost / (L.d.N : ℝ) ≤ C :=
      (div_le_iff₀ hN_pos).mpr hcost
    have heq : L.cost / ((L.d.N : ℝ) * ε * Real.log 200) =
        (L.cost / (L.d.N : ℝ)) / (ε * Real.log 200) := by
      rw [div_div]
      congr 1
      ring
    rw [heq, div_le_div_iff_of_pos_right
      (mul_pos hε hlog200)]
    exact hcostN_C
  have hcoef_mono :
      (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) ≤
        (2 * Real.exp (-1)) * (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (C / (ε * Real.log 200))) := by
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (mul_nonneg (by norm_num)
        (Real.exp_pos _).le) (by norm_num))
    exact mul_le_mul_of_nonneg_left hK0_le
      (Real.sqrt_nonneg 2)
  have hcoef_nonneg : (0 : ℝ) ≤
      (2 * Real.exp (-1)) * (451 / 150) *
        (Real.sqrt 2 *
          Real.sqrt (L.cost /
            ((L.d.N : ℝ) * ε * Real.log 200))) :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (by norm_num))
      (mul_nonneg (Real.sqrt_nonneg 2)
        (Real.sqrt_nonneg _))
  have hRb' : (∑ a, weight (L.step a).q *
        min (L.slot (L.step a).low).ℓ
          (L.slot (L.step a).high).ℓ *
        (((L.slot (L.step a).low).m *
            (L.slot (L.step a).low).b *
            (L.slot (L.step a).high).m *
            (L.slot (L.step a).high).b) +
          (2 + 2 * (L.d.η ^ 2 / 3)) *
            ((L.slot (L.step a).low).m *
              (L.slot (L.step a).high).m))) /
        Real.sqrt L.cover ≤
      ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) *
        (2 * Real.exp (-1)) * (451 / 150) *
        (Real.sqrt 2 *
          Real.sqrt (C / (ε * Real.log 200))) := by
    refine hRb.trans ?_
    have h1 : ((2 * logp L.ret.p) / ε) ^ 2 *
          ((S.ncard : ℝ) - 1) ≤
        ((2 * Real.log P) / ε) ^ 2 *
          ((S.ncard : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hA hM_nonneg
    have h := mul_le_mul h1 hcoef_mono hcoef_nonneg
      (mul_nonneg (sq_nonneg _) hM_nonneg)
    have heq1 : ((2 * logp L.ret.p) / ε) ^ 2 *
          ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) *
          (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (L.cost /
              ((L.d.N : ℝ) * ε * Real.log 200))) =
        (((2 * logp L.ret.p) / ε) ^ 2 *
          ((S.ncard : ℝ) - 1)) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (L.cost /
                ((L.d.N : ℝ) * ε * Real.log 200)))) := by ring
    have heq2 : ((2 * Real.log P) / ε) ^ 2 *
          ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) *
          (451 / 150) *
          (Real.sqrt 2 *
            Real.sqrt (C / (ε * Real.log 200))) =
        (((2 * Real.log P) / ε) ^ 2 *
          ((S.ncard : ℝ) - 1)) *
          ((2 * Real.exp (-1)) * (451 / 150) *
            (Real.sqrt 2 *
              Real.sqrt (C / (ε * Real.log 200)))) := by ring
    linarith only [h, heq1, heq2]
  have hcardE' : ((Finset.univ : Finset E).card : ℝ) ≤
      ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) :=
    le_trans hcardE2
      (mul_le_mul_of_nonneg_right hA hM_nonneg)
  exact ⟨hRb', hWJ, hcardJ, hcardE'⟩
