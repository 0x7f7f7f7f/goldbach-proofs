import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Analysis
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Boost
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Count
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.WittBound

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv 2612.0205v1, Theorem 36.14(2), pp. 2020–2022.

   The normal-word coordinates and the rate of their transition matrix
   come from the verified AdjointCyclicCartanGrowth proof by @blhqqqqq,
   Goldbach Proofs, Apache 2.0, commit 30cb9dbf11cc8538702d3a4ceb47b34fe27e4885.
   The private parallel proof of Theorem 37.4 supplied the Dynkin operator
   and the proofs of the normal basis. Here the tilted inequalities use
   real exponential weights. Only one torus direction is required. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ

theorem target (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (C : Submodule K (V8 K)) (H : GroupSet K)
    (_hrank : Module.finrank K C = 8)
    (hc : ∀ x ∈ C, ∀ y ∈ C, ⁅x,y⁆ = 0)
    (hd : ∀ x ∈ C, Submodule.span K {y : V8 K | ∃ c : K, ⁅x,y⁆ = c • y} = ⊤)
    (hH : ∀ g : Auto K, (∀ x ∈ C, g x = x) → (g,1) ∈ H) :
    Filter.limsup (fun n : ℕ => (residue (fixed H) n : ℝ) ^ (n : ℝ)⁻¹)
      Filter.atTop = rate (h K (X8 K)) ∧ Real.sqrt (7562 / 58) ≤ rate (h K (X8 K)) := by
  obtain ⟨f,hf⟩ := exists_model K
  obtain ⟨S,hS,hb⟩ := reduce_fixed hf C H hc hd hH
  rw [R_eq K]
  refine ⟨?_,le_trans ?_ R_ge⟩
  · exact final_growth R width R_ge width_pos countQ (residue (fixed H))
      mass (fun t n => character hf n t) (witt hf)
      count_upper (residue_upper hf _) mass_nonneg boosted
      (Representation.layer_estimate hS _ hb) (witt_estimate hf) (witt_conv hf)
  · rw [Real.sqrt_le_iff]
    norm_num

end ATQ
