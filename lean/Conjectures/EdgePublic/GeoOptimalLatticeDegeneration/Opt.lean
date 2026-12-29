import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Defs

namespace Long173.Opt
open Filter Topology

theorem conclude (G0 : ℝ → ℝ → ℝ → ℝ)
    (heq : ∀ a σ p : ℝ, 0 < a → 0 ≤ p → G0 a σ p = G a σ p)
    (hlo : ∃ a : ℝ → ℝ, (∀ᶠ p : ℝ in atTop, 0 < a p ∧ |(1:ℝ)/2| ≤ 1/2 ∧
      1 ≤ (1/2:ℝ)^2+(a p)^2) ∧ Tendsto (fun p => G (a p) (1/2) p * unit p) atTop (𝓝 1))
    (hup : (∀ b : ℝ, 1 < b → ∀ᶠ p : ℝ in atTop, ∀ a σ : ℝ,
      (0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2) → G a σ p * unit p ≤ b) ∧
    (∀ M : ℝ, 1 ≤ M → ∀ᶠ p : ℝ in atTop, ∀ a σ : ℝ,
      (0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2) → a ≤ M → G a σ p * unit p ≤ 1/2)) :
(let reduced := fun a σ : ℝ => 0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2

let norm := fun β : ℝ => Real.sqrt (β*Real.log β/(4*Real.pi))
let opt := fun β => sSup {u : ℝ | ∃ a σ, reduced a σ ∧ u = G0 a σ β}
Filter.Tendsto (fun β => opt β*norm β) Filter.atTop (nhds 1) ∧
∀ a σ : ℕ → ℝ, (∀ n, reduced (a n) (σ n)) →
∀ p : ℕ → ℝ, Filter.Tendsto p Filter.atTop Filter.atTop →
 Filter.Tendsto (fun n => G0 (a n) (σ n) (p n)*norm (p n)) Filter.atTop (nhds 1) →
 Filter.Tendsto a Filter.atTop Filter.atTop) := by
  intro reduced norm opt
  obtain ⟨a₀, ha₀, hlim⟩ := hlo
  have hbound (b : ℝ) (hb : 1 < b) : ∀ᶠ p : ℝ in atTop,
      G (a₀ p) (1/2) p * unit p ≤ opt p * norm p ∧ opt p * norm p ≤ b := by
    filter_upwards [hup.1 b hb, ha₀, eventually_gt_atTop (1:ℝ)] with p hu hred hp
    have hp0 := zero_lt_one.trans hp
    have hn : 0 < norm p := by
      have hlog := Real.log_pos hp
      unfold norm
      positivity
    let S := {u : ℝ | ∃ a σ, reduced a σ ∧ u = G0 a σ p}
    have haS : G (a₀ p) (1/2) p ∈ S :=
      ⟨a₀ p, 1/2, hred, (heq _ _ _ hred.1 hp0.le).symm⟩
    have hS : ∀ u ∈ S, u ≤ b / norm p := by
      rintro u ⟨a, σ, ha, rfl⟩
      rw [le_div_iff₀ hn, heq a σ p ha.1 hp0.le]
      exact hu a σ ha
    have hsup : sSup S ≤ b / norm p := csSup_le ⟨_, haS⟩ hS
    have hlow : G (a₀ p) (1/2) p ≤ sSup S := le_csSup ⟨b / norm p, hS⟩ haS
    exact ⟨mul_le_mul_of_nonneg_right hlow hn.le, (le_div_iff₀ hn).mp hsup⟩
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro u hu
      filter_upwards [hbound 2 (by norm_num), hlim.eventually (lt_mem_nhds hu)] with p h hp
      exact lt_of_lt_of_le hp h.1
    · intro b hb
      obtain ⟨b', hb', hlt⟩ := exists_between hb
      filter_upwards [hbound b' hb'] with p hp using lt_of_le_of_lt hp.2 hlt
  · intro a σ hred p hp hg
    apply tendsto_atTop.2
    intro M
    filter_upwards [hp.eventually (hup.2 (max 1 M) (le_max_left _ _)),
      hp.eventually (eventually_ge_atTop 0),
      hg.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn hpn hgn
    by_contra! h
    have hsmall := hn (a n) (σ n) (hred n) (h.le.trans (le_max_right _ _))
    change 1/2 < G0 (a n) (σ n) (p n) * norm (p n) at hgn
    rw [heq _ _ _ (hred n).1 hpn] at hgn
    exact (not_lt_of_ge hsmall) hgn

end Long173.Opt
