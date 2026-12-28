import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Signed02
-- SPDX-License-Identifier: Apache-2.0

@[local simp] private theorem modulusCastSigned03 (n : ℕ) : (n : ZMod n) = 0 := ZMod.natCast_self n

/- Source module RedTeamBHeckeSignedResidual. -/
namespace SignedDelta
open HeckeSigned Filter

def HeckeSigned.smallEnergy : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → (∑ q ∈ block n, variance n q) ≤ quota n

theorem HeckeSigned.of_sign_fiber_variance (h : (
by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k % q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      (∑ q ∈ Finset.Ioc Q (2*Q), ∑ r ∈ Finset.range q,
        (∑ p ∈ F n q r, w p)^2/((F n q r).card:ℝ))
          ≤ C*(n:ℝ)*(Q:ℝ)/(Real.log n)^4)) : smallEnergy := by
  obtain ⟨C,_,N,_,hc⟩ := h
  filter_upwards [eventually_ge_atTop N, eventually_quota C 4 (by decide)] with n hn he hEven
  exact le_trans (hc n hn hEven) he

def HeckeSigned.issued : Prop :=
    (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let w := fun (s : Bool) (p : ℕ) =>
      if p.Prime ∧ decide (0 ≤ tau p) = s then Real.log p else 0
    let F := fun n q r : ℕ => (Finset.range (n+1)).filter (fun k => k % q=r)
    let avg := fun (s : Bool) (n q k : ℕ) =>
      let D := F n q (k % q)
      (∑ i ∈ D, w s i)/(D.card:ℝ)
    let G := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), avg s n q k * avg t n q (n-k)
    let E := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), (w s k - avg s n q k) * (w t (n-k) - avg t n q (n-k))
    (∀ n : ℕ, 4 ≤ n → Even n → (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) →
      ∀ q : ℕ, 0 < q → ∀ s t : Bool, E s t n q = -(G s t n q)) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      let ok := fun q : ℕ => ∀ s t : Bool, (n:ℝ)/16 < G s t n q ∧
        ((¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) → E s t n q = -(G s t n q))
      (((Finset.Ioc Q (2*Q)).filter (fun q => ¬ ok q)).card : ℝ) ≤ (Q:ℝ)/Real.log (Real.log n))

open scoped Classical in
def HeckeSigned.common : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    (((block n).filter (fun q => ¬ goodAt n q)).card:ℝ) ≤
      (base n:ℝ) / Real.log (Real.log n)

theorem HeckeSigned.of_common (h : common) : HeckeSigned.issued := by
  classical
  unfold HeckeSigned.issued
  intro tau' w F av G E
  constructor
  · intro n _ _ hm q hq s t
    exact cancelling n q hq hm s t
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨N, ?_⟩
  intro n hn he Q ok
  have eq : (Finset.Ioc Q (2*Q)).filter (fun q => ¬ ok q) =
      (block n).filter (fun q => ¬ goodAt n q) := by
    ext q
    simp only [Finset.mem_filter]
    exact Iff.rfl
  rw [eq]
  exact hN n hn he

theorem HeckeSigned.sufficient (h : smallEnergy) : HeckeSigned.issued := by
  apply HeckeSigned.of_common
  unfold HeckeSigned.common
  filter_upwards [eventually_ge_atTop (4:ℕ), unsigned_quota,h] with n hn hu hv he
  exact exceptional hn he hu (hv he)

theorem HeckeSigned.of_mean (h : MeanAP signed) : HeckeSigned.issued := by
  apply HeckeSigned.sufficient
  unfold HeckeSigned.smallEnergy
  obtain ⟨C,_,hC⟩ := rate_of_mean h signed_l2
  filter_upwards [hC,eventually_quota C 2 le_rfl] with n hn hc he
  exact le_trans (hn he) hc

theorem HeckeSigned.of_eight (h : firstEight) : HeckeSigned.issued :=
  HeckeSigned.of_common h.positive

theorem HeckeSigned.of_eight_uniform (h : firstEightUniform) : HeckeSigned.issued :=
  HeckeSigned.of_eight h.toMean

theorem HeckeSigned.of_tiny_twists (h : Small.EightTwists) : HeckeSigned.issued :=
  HeckeSigned.of_common (Small.positive h.minorants)

theorem HeckeSigned.of_tiny_minorants (h : ∀ s, Small.Estimate (fluct s)) : HeckeSigned.issued :=
  HeckeSigned.of_common (Small.positive h)

theorem HeckeSigned.of_tiny_sign (h : Small.Estimate signed) : HeckeSigned.issued := by
  apply HeckeSigned.sufficient
  have hb (p : ℕ) : |signed p| ≤ 1 * GoldbachMajorArc.primeWeight p := by
    unfold signed GoldbachMajorArc.primeWeight
    split_ifs <;> simp [abs_of_nonneg (Real.log_natCast_nonneg p)]
  unfold HeckeSigned.smallEnergy
  filter_upwards [h.pay zero_lt_one hb] with n hn he
  change (∑ q ∈ block n, projEnergy signed n q) ≤ quota n
  exact (le_mul_of_one_le_left
    (Finset.sum_nonneg fun q _ => proj_nonneg signed n q) (by norm_num : (1:ℝ) ≤ 46875)).trans
      (hn he)
end SignedDelta

/- Source module HeckeResearch.OBTwist. -/
namespace SignedDelta
/-! Fourier transfer for the very small moduli in the signed estimate. -/

namespace HeckeSigned.Small
open Finset Filter
open scoped Classical Topology
noncomputable section

def APBound (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ D n → ∀ b < d,
    |∑ p ∈ range (n+1) with p % d = b, f p| ≤ (n:ℝ) / D n ^ 2

theorem APBound.estimate {f : ℕ → ℝ} (h : APBound f) : Estimate f := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h] with n hn _
  intro d hd hu χ _
  have hp := NeZero.pos d
  have hD : 0 < D n := (Nat.cast_pos.mpr hp).trans_le hu
  rw [tw, ← sum_fiberwise_of_maps_to (t := range d) (g := fun k => k % d)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hp))]
  calc
    _ ≤ ∑ b ∈ range d, (n:ℝ) / D n ^ 2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      have he : (∑ p ∈ range (n+1) with p % d = b, χ p * (f p:ℂ)) =
          χ b * ((∑ p ∈ range (n+1) with p % d = b, f p:ℝ):ℂ) := by
        rw [Complex.ofReal_sum,mul_sum]
        refine sum_congr rfl fun p hp' => ?_
        rw [← (mem_filter.mp hp').2, ZMod.natCast_mod]
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans
        (hn d hp hu b (mem_range.mp hb))
    _ = d * ((n:ℝ) / D n ^ 2) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ D n * ((n:ℝ) / D n ^ 2) := by gcongr
    _ = _ := by field_simp

end
end HeckeSigned.Small
end SignedDelta

