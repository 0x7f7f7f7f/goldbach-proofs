import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Shape
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Build
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Burn
import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Signs

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]

/- Multiplicities for the cycle-prism specialization of Sebastian Sonntag's
   reduction. The two omitted differences give the two choices of shift. -/

def total (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ σ ∈ (univ : Finset (Perm p)).filter (fun σ => Function.Injective (diff σ)),
    (Equiv.Perm.sign σ : ℤ)

private theorem signed (ho : Odd p) :
    ∑ F ∈ stationary p, HE2weight p F = -2 * total p := by
  let A := (univ : Finset (Perm p × ZMod p × ZMod p)).filter
    (fun z => Fit z.1 z.2.1 z.2.2)
  have fit {z : Perm p × ZMod p × ZMod p} (h : z ∈ A) := (mem_filter.mp h).2
  calc
    _ = ∑ z ∈ A, -(Equiv.Perm.sign z.1 : ℤ) := by
      symm
      refine sum_bij (fun z _ => train z.1 z.2.1 z.2.2) (fun z h => build ho (fit h)) ?_ ?_ ?_
      · rintro ⟨σ,t,d⟩ _ ⟨τ,v,f⟩ _ he
        obtain ⟨hd,hf⟩ := train_inj_aux ho he
        obtain ⟨hs,ht⟩ := fan_inj ho hf
        exact Prod.ext hs (Prod.ext ht hd)
      · intro F hf
        obtain ⟨M,t,d,hd,hp,hl,hr,ha,hu,he⟩ := shape ho F hf
        obtain ⟨σ,hσ,rfl⟩ := recognize ho M t d hd hp hl hr ha hu
        exact ⟨(σ,t,d),mem_filter.mpr ⟨mem_univ _,hσ⟩,he.symm⟩
      · exact fun z h => (signs ho _ _ _ (fit h)).symm
    _ = _ := by
      unfold A total
      rw [sum_filter, Fintype.sum_prod_type,sum_filter,mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      dsimp only
      rw [← sum_filter,sum_const, Prism.count]
      split <;> simp [two_mul]

theorem trace (ho : Odd p) :
    (LecCross.PF (en p) (ord p) (graph p) (p+1) : ZMod p) = ((-2 * total p : ℤ) : ZMod p) := by
  rw [burn ho,← signed ho,Int.cast_sum]
end Prism
