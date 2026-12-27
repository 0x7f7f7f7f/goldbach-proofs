import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BeamScales

/- Transverse detection at any common height, including at the full volume. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace NineCM.Beam
open Fejer Edge

variable {N M : ℕ} [NeZero N] {z : Triple} {R C H κ d V a η : ℝ}

def cost (z : Triple) (η : ℝ) (f : Fin 3 → Cubic81.Edge.Freq N → ℝ) (ξ : Freq N) :=
  mark η (mean (fun i => f i (view (orient z i) ξ)))

lemma joint_capture (hz : z ≠ 0) (hη : regular η) (hκ : 0 < κ) (hd : 0 < d)
    (hV : 0 < V) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (h : ∀ k v, ‖point (orient z k) v‖ ≤ C * ‖v‖) (hc : 0 ≤ C)
    (hN : 4*(C*(2*R)) < (N:ℝ)) {D : ℝ}
    (hD : cuts d * (2*(C*(2*R)+C*(2*R))) ≤ 2*D)
    (hf : 3*cuts d ≤ κ*H) (hl : 32*V/d^2 ≤ H)
    {f : Fin 3 → Cubic81.Edge.Freq N → ℝ}
    (hr : ∀ i ξ, f i ξ ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ (i : Fin 3) (b : ℝ), ∃ J,
      Cubic81.Fejer.Captured M R (H/2) b (focus κ d) (d/2) V
        (fun ξ => mark η (f i ξ)) J) :
    ∃ J, Captured M D H a κ d (16*V) (cost z η f) J := by
  choose J hJ using ht
  let first (p : Fin 3 × ℤ) := (p.2:ℝ)*d
  let second (p : Fin 3 × ℤ) := 2*a-first p
  let W (p : Fin 3 × ℤ) (ξ : Freq N) :=
    J p.1 (first p) (view (orient z p.1) ξ) *
      J (p.1+1) (second p) (view (orient z (p.1+1)) ξ)
  have hW (p : Fin 3 × ℤ) (_ : p ∈ trials d) :
      Screen M (C*(2*R)+C*(2*R)) (exp (a*H)) (exp (2*(focus κ d*H))) (W p) := by
    have h1 := hJ p.1 (first p)
    have h2 := hJ (p.1+1) (second p)
    constructor
    · intro ξ
      obtain ⟨hu,hv⟩ := h1.range (view (orient z p.1) ξ)
      obtain ⟨hu',hv'⟩ := h2.range (view (orient z (p.1+1)) ξ)
      exact ⟨mul_nonneg hu hu',(mul_le_of_le_one_left hu' hv).trans hv'⟩
    have hi : p.1 ≠ p.1+1 := by omega
    have ht' := paired_spread hz hi h hc hN (exp_pos _).le (exp_pos _).le h1.spread h2.spread
    rw [←exp_add,←exp_add,show first p*(H/2)+second p*(H/2) = a*H by unfold second;ring,
      show 2*(focus κ d*(H/2))+2*(focus κ d*(H/2)) = 2*(focus κ d*H) by ring] at ht'
    simp only [W,Complex.ofReal_mul]
    exact ht'
  have hpos := focus_pos hκ d
  obtain ⟨U,hU,hmax⟩ := screen_union (trials d) (exp_pos _) (by positivity)
    (Real.one_le_exp (by positivity)) hW
  refine ⟨U,fun ξ => hU.range ξ,?_,(hU.mono hD (focus_cost hκ hH hf)).spread⟩
  intro ξ ha
  let x (i : Fin 3) := f i (view (orient z i) ξ)
  have hx (i) : x i ∈ Set.Icc (0:ℝ) 1 := hr i _
  obtain ⟨i,hi⟩ := mark_pair hη hx
  change a+3*d ≤ mark η (mean x) at ha
  obtain ⟨p,hp,h1,h2⟩ := threshold_pair hd (mark_range hη (hx i))
    (show 2*(a+3*d) ≤ mark η (x i) + mark η (x (i+1)) by linarith)
  have hm := hmax (i,p) (mem_product.mpr ⟨mem_univ _,hp⟩) ξ
  let P := J i ((p:ℝ)*d) (view (orient z i) ξ)
  let Q := J (i+1) (2*a-(p:ℝ)*d) (view (orient z (i+1)) ξ)
  change P*Q ≤ U ξ at hm
  have hP : 1-P ≤ 4*exp (-((d/2)^2/(2*V))*(H/2)) :=
    (hJ i _).upper _ h1
  have hQ : 1-Q ≤ 4*exp (-((d/2)^2/(2*V))*(H/2)) :=
    (hJ (i+1) _).upper _ h2
  have he : 0 ≤ (1-P)*(1-Q) :=
    mul_nonneg (sub_nonneg.mpr ((hJ i _).range _).2)
      (sub_nonneg.mpr ((hJ (i+1) _).range _).2)
  exact (show 1-U ξ ≤ 2*(4*exp (-((d/2)^2/(2*V))*(H/2))) by
    linarith only [hm,hP,hQ,he]).trans (loss_cost hd hV hl)

end NineCM.Beam
end
