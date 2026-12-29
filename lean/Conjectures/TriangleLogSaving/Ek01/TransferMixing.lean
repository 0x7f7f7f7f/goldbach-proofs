import Conjectures.TriangleLogSaving.Ek01.TransferMoments
import Conjectures.TriangleLogSaving.Ek01.TransferScale
import Conjectures.TriangleLogSaving.Ek01.FreqPurity

/-!
The main term and the two centered terms. The progression is fixed first,
then the two summed errors become small as the scale tends to infinity.
-/

open Filter Finset
open scoped BigOperators

noncomputable section
namespace EK01

open Transfer

theorem mixing (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ Y : ℕ in atTop,
    let Z := (32*k) ^ 16
    ∀ (P : ℕ) [Fact P.Prime], 100 * Y ^ 2000 < P →
    ∀ (F G H K ν : ZMod P → ℝ),
      (∀ x, 0 ≤ F x ∧ F x ≤ 4 * ν x) →
      (∀ x, 0 ≤ G x ∧ G x ≤ 4 * (kernel Z x * ν x)) →
      (∀ x, 0 ≤ H x ∧ H x ≤ 1) →
      (∀ x, 0 ≤ K x ∧ K x ≤ 1) →
      (∀ x, 0 ≤ ν x ∧ ν x ≤ 10 ^ 14 * Real.log Y) →
      c ≤ (𝔼 x, F x) → (𝔼 x, F x) ≤ 4 →
      c ≤ (𝔼 x, G x) → (𝔼 x, G x) ≤ 4 →
      c ≤ (𝔼 x, H x) → c ≤ (𝔼 x, K x) →
      (∀ i, ‖coeff (fun x => H x - (𝔼 t, H t)) i‖ ≤ 1000 / (Y : ℝ)) →
      (∀ i, ‖coeff (fun x => K x - (𝔼 t, K t)) i‖ ≤ 1000 / (Y : ℝ)) →
      cube (fun x => ν x - 1) ≤ (1 / (Y : ℝ) ^ 4) ^ 8 →
      cube (fun x => kernel Z x * (ν x - 1)) ≤ (1 / (Y : ℝ) ^ 4) ^ 8 →
      ∃ z : ℕ, Z ≤ z ∧ z ≤ 2 * Z ∧ 10 * (z + 2) ≤ 11 * Z ∧ z % Q = 3 ∧ c ^ 4 / 2 ≤ count4 F G (form H K z) := by
  obtain ⟨k, hk, S, hs, hsize⟩ := many_slopes c hc
  let Z := (32*k) ^ 16
  have hZ : 2 ≤ Z := (show 2 ≤ 32*k by omega).trans (Nat.le_self_pow (by decide) _)
  have hz₁ : 1 ≤ Z := le_trans (by decide) hZ
  have hS (z : ℕ) (hz : z ∈ S) : Z ≤ z ∧ z ≤ 2 * Z := ⟨(hs z hz).1, (hs z hz).2.1⟩
  refine ⟨k, hk, ?_⟩
  filter_upwards [ample_scale S.card Z] with Y hscale
  obtain ⟨hbound, hB, ht, hf⟩ := hscale
  intro Z' P inst hp F G H K ν hF hG hH hK hν hcF heF hcG heG hcH hcK hcoeffH hcoeffK hu hv
  have hP : 40 * Z ^ 2 < P := lt_of_le_of_lt hbound hp
  have he : 0 ≤ 1 / (Y : ℝ) ^ 4 := div_nonneg (hc.le.trans hc') (by positivity)
  have hm := moment_bound Z S hZ hP hS hB he hF hG heF heG hν hu hv ht
  have hbox (A B : ZMod P → ℝ) (hA : ∀ x, |A x| ≤ 1) (hB' : ∀ x, |B x| ≤ 1)
      (hsmall : (∀ i, ‖coeff A i‖ ≤ 1000 / (Y : ℝ)) ∨
        (∀ i, ‖coeff B i‖ ≤ 1000 / (Y : ℝ))) :
      (∑ z ∈ S, box (kernel Z) (form A B z)) ≤ 11 := by
    refine (purity_sum_le Z S hz₁ hP hS A B hA hB' _ hsmall).trans ?_
    exact (add_le_add le_rfl hf).trans (by norm_num : (10 : ℝ) + 1 ≤ 11)
  have h₁ := center_unit hH
  have h₂ (x : ZMod P) : |K x| ≤ 1 := (abs_of_nonneg (hK x).1).trans_le (hK x).2
  have h₃ (_ : ZMod P) : |𝔼 x, H x| ≤ 1 :=
    (abs_of_nonneg (mean_unit hH).1).trans_le (mean_unit hH).2
  have h₄ := center_unit hK
  have hleft := hm (centered H) K h₁ h₂ (hbox _ _ h₁ h₂ (Or.inl hcoeffH))
  have hright := hm (fun _ => 𝔼 x, H x) (centered K) h₃ h₄ (hbox _ _ h₃ h₄ (Or.inr hcoeffK))
  obtain ⟨z, hz, hcount⟩ := select_count F G H K hc hcF hcG hcH hcK S hsize hleft hright
  exact ⟨z, (hs z hz).1, (hs z hz).2.1, (hs z hz).2.2.1, (hs z hz).2.2.2, hcount⟩

end EK01
