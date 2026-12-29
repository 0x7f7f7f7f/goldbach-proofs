import Conjectures.TriangleLogSaving.Ec03.Many
import Conjectures.TriangleLogSaving.Ec03.Calibrate
import Conjectures.TriangleLogSaving.Ec03.Q

open Real Finset Filter
noncomputable section
namespace EC03

def Both (U R Y : ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    ∃ D : Finset (ℕ × ℕ), (∀ v ∈ D, Isolated R Y σ v.1 v.2) ∧
        (U:ℝ)^1901 ≤ ∑ v ∈ D, (v.1:ℝ)⁻¹

theorem both_large : ∀ᶠ s : ℕ in atTop, let U := ((2:ℕ)^2000)^s
    Both U (2^U) (2^(U^1000)) :=
  isolated_supply

private theorem at_scale {U R Y Z d P N : ℕ} [Fact P.Prime]
    (a : Params U R Y Z d P) (hU : Both U R Y) (hN : N ≤ Y) (hm : MixAt U Z) :
    Many N := by
  obtain ⟨D,hd,hD⟩ := hU (-1) (Or.inr rfl)
  obtain ⟨E,he,hE⟩ := hU 1 (Or.inl rfl)
  obtain ⟨z,hz⟩ := select a (D:=D) (E:=E) ⟨hd,hD⟩ ⟨he,hE⟩ hm
  exact hz.many hN

theorem plentiful : ∀ N : ℕ, Many N := by
  intro N
  have h₀ : 1 < (2:ℕ)^2000 := one_lt_pow₀ (by decide) (by decide)
  have h : Tendsto (fun s : ℕ => ((2:ℕ)^2000)^s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h₀
  obtain ⟨s,hb,⟨P,hp,a⟩,hm,hn⟩ :=
    (both_large.and (h.eventually (calibrate.and
      (mix_eventually.and (eventually_ge_atTop N))))).exists
  have : Fact P.Prime := ⟨hp⟩
  exact at_scale a hb (hn.trans (Mert.scale_base _ 1000 (by decide)).2) hm

end EC03
