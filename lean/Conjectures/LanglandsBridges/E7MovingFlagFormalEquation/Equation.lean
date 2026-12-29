import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Transfer
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Splitting
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerEval
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerCheck
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerLast
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerTan
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.LedgerSimple
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ReadSum

noncomputable section
open scoped Classical
namespace EMF

open Word in
theorem chart_formula {A : Type} [CommRing A] (S : Finset L) (l : L → A)
    (hS : ∀ r, r ∈ S ↔ out r) (x y : T → A) :
    evalH S l (x 16) ((chartWord x y).foldl step (E A (e 6))) = chart l x y := by
  obtain ⟨hs, ha, hl, ht, hh⟩ := ledger_rows
  rw [evalH, sum_out hS]
  simp only [eval_tape, hs, ha, hl, ht, hh, read_high, read_tan, read_last]
  rw [read_simple, ledger_quad]
  rfl

theorem equation {K : Type} [Field K] [IsAlgClosed K] [CharP K 3]
    (S : Finset L) (b : J → L) (l : L → PowerSeries K)
    (hS : ∀ r, r ∈ S ↔ out r)
    (hb : ∀ r, r ∈ Set.range b ↔ r ∈ S ∧ r 5 = 1)
    (h : lzero l theta ≠ 0 ∨ c₁ (lzero l) ≠ 0 ∨ c₂ (lzero l) ≠ 0) :
    ∃ (φ : O K ≃ₐ[K] O K) (u : O K), IsUnit u ∧
      φ (evalH S (via l leg) leg ((original K b).foldl step (E (O K) (e 6)))) =
        u * (mixed uvar + chi ^ 2 * leg ^ orderOfLeg l) := by
  obtain ⟨a, c, φ, u, hu, hφ⟩ := split_moving l h
  obtain ⟨ψ, hψ⟩ := raw_to_chart S b l hS hb a c
  refine ⟨ψ.trans φ, u, hu, ?_⟩
  rw [AlgEquiv.trans_apply, hψ, chart_formula S _ hS]
  exact hφ

theorem expressed {K : Type} [Field K] [IsAlgClosed K] [CharP K 3]
    (S : Finset L) (b : J → L) (l : L → PowerSeries K)
    (hS : ∀ r, r ∈ S ↔ out r)
    (hb : ∀ r, r ∈ Set.range b ↔ r ∈ S ∧ r 5 = 1)
    (v : V (O K)) (hv : v = (original K b).foldl step (E (O K) (e 6)))
    (h : lzero l theta ≠ 0 ∨ c₁ (lzero l) ≠ 0 ∨ c₂ (lzero l) ≠ 0) :
    ∃ (φ : O K ≃ₐ[K] O K) (u : O K), IsUnit u ∧
      φ (evalH S (via l leg) leg v) =
        u * (mixed uvar + chi ^ 2 * leg ^ orderOfLeg l) := by
  rw [hv]
  exact equation S b l hS hb h

end EMF
