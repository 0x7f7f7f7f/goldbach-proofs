import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Angle
import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Theta
import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Profile
import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Slice

namespace Long173.Combine
open Real Filter Topology

theorem upper : ∀ b : ℝ, 1 < b → ∃ M R C δ : ℝ, 1 ≤ M ∧ 1 ≤ R ∧ 0 < C ∧ 0 < δ ∧
    ∀ a σ p : ℝ, M ≤ a → R ≤ p → G a σ p ≤ b*Real.sqrt (2/(p*a)) ∧
      (R ≤ p*mass a σ → G a σ p ≤ b*Real.sqrt (2/(p*a))*(C*(p*mass a σ)^(-δ))) := by
  intro b hb
  obtain ⟨K,hK,hg⟩ := Theta.bounds
  obtain ⟨D,hD,hbuild⟩ := Peak.build K (by linarith)
  obtain ⟨ε,hε,hε',R,hR,hv⟩ := Slice.upper b hb
  obtain ⟨C,δ,hC,hδ,hest⟩ := Angle.concentration D hD
  obtain ⟨s,hs⟩ := eventually_atTop.1 hest
  obtain ⟨u,hu⟩ := eventually_atTop.1 (hg.and (hbuild ε hε hε'))
  refine ⟨max (max 128 R) u, max R s, C,δ,by grind, by grind,hC,hδ,?_⟩
  intro a σ p ha hp
  have ha1 : 128 ≤ a := by grind
  have ha2 : R ≤ a := by grind
  have hp1 : R ≤ p := by grind
  have ha0 : 0 < a := by linarith
  have hp0 : 0 < p := by linarith
  have hb0 : 0 < b := by linarith
  have hmass : 0 < mass a σ := by unfold mass q; positivity
  obtain ⟨h1,h2⟩ := hu a (by grind)
  obtain ⟨H,W,hp'⟩ := h2 σ (h1 σ)
  have h := hv a σ p ha2 hp1 H W hp'.1 hp'.2.2.2.2.2
  constructor
  · exact h.trans (mul_le_of_le_one_right (by positivity) (Angle.easy hp'.1 p))
  · intro ht
    have hh := hs (p*mass a σ) ((le_max_right _ _).trans ht) p (mass a σ) hp0 hmass rfl
      H hp'.1 hp'.2.1 hp'.2.2.1 (Theta.witness a σ D ε ha1 hε hε' H W hp')
    exact h.trans (mul_le_mul_of_nonneg_left hh (by positivity))
end Long173.Combine
