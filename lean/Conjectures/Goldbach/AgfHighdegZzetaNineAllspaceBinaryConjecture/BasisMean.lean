import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.MarkedCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PolynomialCM

/-! Convexity of the physical and quadratic bounds under an average of the
three distinct orientations. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace NineCM.Fejer
open Edge Supply NineCM.Field Beam

variable {M T R E N : ℕ} [NeZero N] {D ζ K : ℝ} {x : O} {F : Grid N → ℂ}

theorem energy_three (b : Fin 3 → Freq N → ℝ) (h : ∀ i, Energy M T D F (b i)) :
    Energy M T D F (fun ξ => mean (fun i => b i ξ)) := by
  let f (i : Fin 3) (ξ : Freq N) := ‖(b i ξ:ℂ) * Cubic81.Fejer.wave F ξ‖^2
  have hh (i : Fin 3) : (𝔼 ξ, f i ξ) ≤ share M T * (D*rate M T)^2 := h i
  calc
    _ ≤ 𝔼 ξ, (1/3:ℝ)*(f 0 ξ + f 1 ξ + f 2 ξ) := by
      refine expect_le_expect fun ξ _ => ?_
      simp only [f,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rw [← add_mul, ← add_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold mean
      linarith only [sq_nonneg (b 0 ξ-b 1 ξ),sq_nonneg (b 1 ξ-b 2 ξ),
        sq_nonneg (b 0 ξ-b 2 ξ)]
    _ ≤ _ := by
      rw [← mul_expect,expect_add_distrib,expect_add_distrib]
      linarith only [hh 0,hh 1,hh 2]

theorem weight_three (b : Fin 3 → Freq N → ℝ) (F : Grid N → ℂ) (y : Grid N) :
    applyWeight F (fun ξ => mean (fun i => b i ξ)) y =
      (1/3:ℂ)*(applyWeight F (b 0) y+applyWeight F (b 1) y+applyWeight F (b 2) y) := by
  simp only [applyWeight,synth,Pi.mul_apply,mean]
  rw [← expect_add_distrib,← expect_add_distrib,mul_expect]
  apply expect_congr rfl
  intro ξ _
  push_cast
  ring

theorem basis_three (b : Fin 3 → Freq N → ℝ)
    (h : ∀ i, BasisData R T M E x ζ K D F (b i)) :
    BasisData R T M E x ζ K D F (fun ξ => mean (fun i => b i ξ)) := by
  refine ⟨energy_three b (fun i => (h i).energy),?_,(h 0).spread⟩
  intro v hv
  have hq := (((h 0).slide v hv).add ((h 1).slide v hv)).add ((h 2).slide v hv)
  have he : (fun y => applyWeight F (fun ξ => mean (fun i => b i ξ)) (y-v)) =
      (1/3:ℂ) • ((fun y => applyWeight F (b 0) (y-v)) + (fun y => applyWeight F (b 1) (y-v)) +
      (fun y => applyWeight F (b 2) (y-v))) := funext fun y => weight_three b F (y-v)
  rw [he]
  exact (hq.scale (1/3:ℂ)).mono (by norm_num; linarith)

theorem joint_basis_late (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N] [DecidableEq (Residue.Ring M)],
    32*T < N → ∀ {R E : ℕ} [NeZero E] {t η ζ K D : ℝ} {z : Triple} {x : O},
    (∀ i, Packet.Control R T M E N t η ζ K D (orient z i) x) →
    BasisData R T M E x ζ K D (Packet.single N M T (Ideal.Quotient.mk (modulus M) x))
      (Beam.score t η z E T) := by
  filter_upwards [basis_late hm] with T hs
  intro N _ _ hn R E _ t η ζ K D z x hp
  exact basis_three (fun i => Packet.score t η T E (orient z i)) (fun i => hs hn (hp i))

end NineCM.Fejer
end
