import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Asymptotic
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Dynkin
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Endpoint
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Groebner
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Hub
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.PBW

section
/- Transfer the growth of homogeneous Lie dimensions to the diagonal of
   the rank function. The analytic limit depends only on weights ≥ 2. -/
noncomputable section
namespace EPR
open Filter PBW
variable {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra K D]

def series (K : Type) [Field K] [Algebra K D] (X : U → D) (n : ℕ) :=
  Module.finrank K ↥(words K X n)

theorem growth (X : U → D) (hX : Universal K X)
    (he : ∀ n : ℕ, (n:ℝ) * series K X n =
      ∑ d ∈ Finset.range (n+1), ghost (sizes K X) d * series K X (n-d)) :
    ∃ (h : ℕ → ℕ → ℕ) (B : ℝ), 1 < B ∧ B + B⁻¹ = (9 + Real.sqrt 13)/2 ∧
      Tendsto (fun r : ℕ => (h r r:ℝ)*r/B^r) atTop (nhds 1) ∧
      ∀ r : ℕ, 2 ≤ r → RankConclusion K h r := by
  have hp : ∀ i, gbDen i = Asymp.den i := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  obtain ⟨B, hB, heq, hlim⟩ := asymptotic (sizes K X) (series K X) gbDen hp
    (gb_convolution X hX) (sizes_bound K X) he
  obtain ⟨h,hd,hr⟩ := rank_endpoints K
  refine ⟨h,B,hB,heq,hlim.congr' ?_,hr⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with r hmin
  have hh : sizes K X r = dims K r :=
    le_antisymm (OS.dims_lower X hX hmin) (Dyn.dims_upper X hX hmin)
  rw [hh,hd r hmin]

end EPR
end
end
