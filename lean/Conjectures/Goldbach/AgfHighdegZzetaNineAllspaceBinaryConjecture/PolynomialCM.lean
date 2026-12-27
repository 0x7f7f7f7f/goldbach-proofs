import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PolyCM

/- A single complexity bound, independent of the arithmetic labels. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace NineCM.Beam
open Fejer Edge Orders
variable {N M E : ℕ} [NeZero N] [NeZero E]
  {t η r L B u C : ℝ} {z : Triple}

lemma poly_pull (h : ∀ v, ‖point z v‖ ≤ C * ‖v‖) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hL : C*L ≤ r)
    {f g p : Cubic81.Edge.Freq N → ℝ} (hp : Cubic81.Fejer.PolynomialInput L B u f p g) :
    PolynomialInput r B u (fun ξ => f (view z ξ)) (fun ξ => p (view z ξ))
      (fun ξ => g (view z ξ)) := by
  refine ⟨hr,hp.budget,(tame_view h hc hp.amplitude).mono hL le_rfl,
    fun ξ => hp.bound _,?_,fun ξ => hp.range _,fun ξ => hp.accuracy _⟩
  have hm := tame_view h hc hp.level.tame
  rw [mul_left_comm] at hm
  exact hm.mono (mul_le_mul_of_nonneg_left hL hp.budget) le_rfl

lemma poly_mean (hη : regular η) {f g p : Fin 3 → Freq N → ℝ}
    (h : ∀ i, PolynomialInput r B (u/2) (f i) (p i) (g i))
    (hg : ∀ i ξ, g i ξ ∈ Set.Icc (0:ℝ) 1) :
    PolynomialInput r (3*B+3) u (fun ξ => mean (fun i => f i ξ))
      (fun ξ => mark η (mean fun i => p i ξ))
      (fun ξ => mark η (mean fun i => g i ξ)) := by
  have hr := (h 0).radius
  have hb := (h 0).budget
  refine ⟨hr, by positivity,Tame.mean (f:=f) (fun i => (h i).amplitude),
    fun ξ => mean_bounds fun i => (h i).bound ξ,
    (TameReal.mean (f:=p) (fun i => (h i).level)).mark hη hr hb,
    fun ξ => mark_range hη (mean_bounds fun i => (h i).range ξ),?_⟩
  intro ξ
  apply (mark_lipschitz hη (mean_bounds fun i => (h i).range ξ)
      (mean_bounds fun i => hg i ξ)).trans
  have he := mean_error (x:=fun i => p i ξ) (y:=fun i => g i ξ)
    (fun i => (h i).accuracy ξ)
  linarith only [he]

theorem approximate (r : Root t) (hη : regular η) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (E : ℕ) [NeZero E] (z : Triple),
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N →
      ∀ j : Fin 3 → Label E, ∃ p : Freq N → ℝ,
        PolynomialInput (2*(T:ℝ)^(1-η)) B u (score t η z E T) p (probe t η z E T j) := by
  obtain ⟨B,hB,h⟩ := raw_poly r hη (half_pos hu) (by linarith)
  refine ⟨3*B+3,by positivity,?_⟩
  intro E _ z
  obtain ⟨C,hC,hc⟩ := point_short z
  filter_upwards [h E,capacity hη C 1] with T ht hL N _ hN j
  choose p hp using fun i => ht N (j i)
  have hh := fun i => poly_pull (hc i) (zero_le_one.trans hC)
    (by positivity) (hL N hN).2.2 (hp i)
  have ha := poly_mean hη hh (fun _ _ => single_range _ _)
  refine ⟨fun ξ => mark η (mean (fun i => p i (view (orient z i) ξ))),?_⟩
  rw [probe_eq]
  unfold score
  simp only [value,packet_view]
  exact ha

end NineCM.Beam
end
