import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBudgetCoversMono :
    (∀ (d e : Conjectures.Bsd.MegaC14C15.Bill) (x : Conjectures.Bsd.SeedC03.KB), (Conjectures.Bsd.MegaC14C15.Budget.Covers d x → d ≤ e → Conjectures.Bsd.MegaC14C15.Budget.Covers e x) ∧ (Conjectures.Bsd.MegaC14C15.Budget.Covers d x → 0 ≤ e → Conjectures.Bsd.MegaC14C15.Budget.Covers (d + e) x) ∧ (Conjectures.Bsd.MegaC14C15.Budget.Covers d x → Conjectures.Bsd.MegaC14C15.Budget.Covers e x → Conjectures.Bsd.MegaC14C15.Budget.Covers (d ⊔ e) x)) := by
  intro d e x
  have mono : ∀ {a b : Bill}, Budget.Covers a x → a ≤ b →
      Budget.Covers b x := by
    intro a b ha hab q v
    show v.abs x ≤ Real.exp (b v)
    exact le_trans (ha v) (Real.exp_le_exp.mpr (hab v))
  refine ⟨fun h hde => mono h hde, ?_, ?_⟩
  · intro h he
    apply mono h
    intro q u
    show d u ≤ d u + e u
    have hu : (0 : ℝ) ≤ e u := he u
    linarith
  · intro hd he q v
    show v.abs x ≤ Real.exp ((d ⊔ e) v)
    have hmax : (d ⊔ e) v = max (d v) (e v) := rfl
    rw [hmax]
    rcases le_total (d v) (e v) with hle | hle
    · rw [max_eq_right hle]
      exact he v
    · rw [max_eq_left hle]
      exact hd v
