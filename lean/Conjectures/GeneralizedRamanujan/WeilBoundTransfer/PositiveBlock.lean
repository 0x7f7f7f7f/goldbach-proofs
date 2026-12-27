import Conjectures.GeneralizedRamanujan.WeilBoundTransfer.FullBlockDet
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.GlobalPeriodToLocalGeneric
import Conjectures.GeneralizedRamanujan.SmoothCentralDescent
import Conjectures.GeneralizedRamanujan.UnitaryCoefficientRecovery

namespace ResearchSupport.Defs.Ramanujan
noncomputable section
open MeasureTheory
variable {W H : Type} [Group W] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [T2Space H]

/-- A single nonzero invariant weight space suffices when the Frobenius
operator on it is a positive real twist of a unit-determinant-norm operator. -/
def PositiveBlock (φ : W × DeligneSL →* H) : Prop :=
  ∃ (n r : ℕ) (A : H →* SqC n) (D : W × DeligneSL →* SqC r)
    (i : Matrix (Fin n) (Fin r) ℂ) (p : Matrix (Fin r) (Fin n) ℂ)
    (w : W) (s : DeligneSL) (Q b : ℝ) (z : ℂ) (T : SqC r),
    0 < r ∧ Continuous A ∧ p * i = 1 ∧ (∀ t, A (φ t) * i = i * D t) ∧
    1 < Q ∧ 0 < b ∧ ‖z‖ = Q ^ (-b) ∧ ‖T.det‖ = 1 ∧ D (w,s) = z • T

theorem noPositiveBlock {φ : W × DeligneSL →* H}
    (hc : IsCompact (closure (Set.range fun w : W => φ (w, 1)))) :
    ¬ PositiveBlock φ := by
  rintro ⟨n,r,A,D,i,p,w,s,Q,b,z,T,hr,ha,hi,hd,hQ,hb,hz,ht,h⟩
  have hu := fullBlockDet φ A D i p hc ha hi hd w s
  rw [h, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, ht, mul_one] at hu
  have hlt : ‖z‖ < 1 := hz.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hQ (neg_neg_of_pos hb))
  exact (pow_lt_one₀ (norm_nonneg z) hlt hr.ne').ne hu

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The outstanding representation-theoretic implication is explicit.
It must be proved for the actual local correspondence and the Haar measure. -/
theorem recoverCoefficients (φ : W × DeligneSL →* H)
    (hc : IsCompact (closure (Set.range fun w : W => φ (w, 1))))
    (π τ : G →* Module.End ℂ V) (χ : G →* ℂˣ)
    (μ : @Measure (G ⧸ Subgroup.center G) (borel _))
    (ho : IsOpen (χ.ker : Set G)) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1)
    (he : ∀ g x, τ g x = (χ g : ℂ) • π g x)
    (hz : HasUnitaryCenter τ)
    (classification : letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
      ∀ x y, SmoothVector τ x → SmoothVector τ y → ∀ c, IsLocallyConstant c →
        Descends τ x y c → ∀ ε : ℝ, 0 < ε →
        ¬ MemLp c (ENNReal.ofReal (2 + ε)) μ → PositiveBlock φ) :
    CoefficientBound π μ := by
  let : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  apply (Conjectures.GeneralizedRamanujan.UnitaryCoefficientRecovery G V π τ χ μ ho hu he).2.mpr
  intro x y hx hy
  obtain ⟨ζ,hζ,hτ⟩ := hz
  obtain ⟨c,⟨hl,hd⟩,_⟩ :=
    Conjectures.GeneralizedRamanujan.SmoothCentralDescent G V τ ζ x y hx hζ hτ
  refine ⟨c,hd,fun ε hε => ?_⟩
  by_contra h
  exact noPositiveBlock hc (classification x y hx hy c hl hd ε hε h)

end
end ResearchSupport.Defs.Ramanujan
