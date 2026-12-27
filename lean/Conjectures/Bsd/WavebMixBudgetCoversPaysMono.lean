import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBudgetCoversPaysMono :
    ((∀ (b c : Conjectures.Bsd.MegaC14C15.Bill) (x : Conjectures.Bsd.SeedC03.KB), b ≤ c → Conjectures.Bsd.MegaC14C15.Budget.Covers b x → Conjectures.Bsd.MegaC14C15.Budget.Covers c x) ∧ (∀ (d d' : Conjectures.Bsd.MegaC14C15.Bill) (s : ℕ → Set Conjectures.Bsd.SeedC03.KB), d ≤ d' → Conjectures.Bsd.MegaC14C15.Budget.Pays d s → Conjectures.Bsd.MegaC14C15.Budget.Pays d' s) ∧ (∀ (d : Conjectures.Bsd.MegaC14C15.Bill) (s t : ℕ → Set Conjectures.Bsd.SeedC03.KB), (∀ D, s D ⊆ t D) → Conjectures.Bsd.MegaC14C15.Budget.Pays d t → Conjectures.Bsd.MegaC14C15.Budget.Pays d s) ∧ (∀ (g g' : Conjectures.Bsd.SeedC03.Ground) (s : ℕ → Set Conjectures.Bsd.SeedC03.KB), g ≤ g' → Conjectures.Bsd.MegaC14C15.Budget.Based g s → Conjectures.Bsd.MegaC14C15.Budget.Based g' s) ∧ (∀ D : ℕ, 0 ≤ Conjectures.Bsd.MegaC14C15.Budget.dsq D ∧ (D ≠ 0 → 0 < Conjectures.Bsd.MegaC14C15.Budget.dsq D))) := by
  have hmono : ∀ (b c : Conjectures.Bsd.MegaC14C15.Bill) (x : Conjectures.Bsd.SeedC03.KB), b ≤ c →
      Conjectures.Bsd.MegaC14C15.Budget.Covers b x → Conjectures.Bsd.MegaC14C15.Budget.Covers c x := by
    intro b c x hbc hx q v
    exact le_trans (hx v) (Real.exp_le_exp.mpr (hbc v))
  have hdsq : ∀ D : ℕ, 0 ≤ Conjectures.Bsd.MegaC14C15.Budget.dsq D := by
    intro D
    show 0 ≤ (D : ℝ) ^ 2
    positivity
  refine ⟨hmono, ?_, ?_, ?_, fun D => ⟨hdsq D, fun hD => ?_⟩⟩
  · intro d d' s hd hp ε hε
    filter_upwards [hp ε hε] with D hD
    obtain ⟨e, he0, hedeg, hcov⟩ := hD
    refine ⟨e, he0, hedeg, fun x hx => hmono _ _ x ?_ (hcov x hx)⟩
    intro q v
    show Conjectures.Bsd.MegaC14C15.Budget.dsq D * (d v + e v) ≤ Conjectures.Bsd.MegaC14C15.Budget.dsq D * (d' v + e v)
    have hv := hd v
    have hmul := mul_le_mul_of_nonneg_left
      (show d v + e v ≤ d' v + e v by linarith) (hdsq D)
    exact hmul
  · intro d s t hst hp ε hε
    filter_upwards [hp ε hε] with D hD
    obtain ⟨e, he0, hedeg, hcov⟩ := hD
    exact ⟨e, he0, hedeg, fun x hx => hcov x (hst D hx)⟩
  · intro g g' s hg hb
    obtain ⟨Fn, hFn, hs⟩ := hb
    exact ⟨Fn, le_trans hFn hg, hs⟩
  · show 0 < (D : ℝ) ^ 2
    positivity
