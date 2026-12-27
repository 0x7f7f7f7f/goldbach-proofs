import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.GraphFour
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.QuadSieve

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from UpperMoments in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Application to the actual unit packets. The constant in the fourth
moment is independent of the chosen level and residue class.
-/

open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Sieve
open Qrt2.Field Qrt2.Supply Qrt2.Orders Qrt2.Fejer

lemma share_rate_cost {M T : ℕ} (hm : 0 < M) (ht : 1 < T) (C : ℝ) (J : ℕ) :
    C * boxVolume J M / (primeDensity (primesAbove M) * log T)^4 =
      (C * (4 * dedekindZeta_residue K)^4) * (rate M T)^4 * share M J := by
  have hl := log_pos (show 1 < (T:ℝ) by exact_mod_cast ht)
  have hp := proportion_pos hm
  have hk := dedekindZeta_residue_pos K
  rw [actual_density hm]
  change C * share M J / (proportion M * log T)^4 = _
  unfold rate constant
  field_simp

lemma cell_support {T M : ℕ} [DecidableEq (Residue.Ring M)]
    (x : O) (y : Triple)
    (hy : (if y ∈ Cell.part (Residue.res M) (primeBox T) (Ideal.Quotient.mk (modulus M) x)
      then (1:ℝ) else 0) ≠ 0) :
    ofTriple y - x ∈ modulus M ∧ good y ∧ T < nval y := by
  split at hy
  · rename_i h
    obtain ⟨h,hx⟩ := mem_filter.mp h
    obtain ⟨_,hg,hn⟩ := primeBox_mem.mp h
    refine ⟨Ideal.Quotient.eq.mp hx,hg,?_⟩
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) T).trans_lt hn
  contradiction

theorem satellites_fourth {t η ζ : ℝ} (r : Root t) (hη : regular η)
    {z : Triple} (hz : z ≠ 0) (hζ : 0 < ζ) (hζ' : ζ < 4) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, orderLoss R ζ B →
      ∀ᶠ T : ℕ in atTop, ∀ [DecidableEq (Residue.Ring (mainModulus R))]
        (J : ℕ), T ≤ J → ∀ (a : Label (exponent R)) (x : Residue.Ring (mainModulus R)),
        (∑ y ∈ box3 J, (𝔼 u ∈ satellites t η T (exponent R) a z,
          if y-u ∈ Cell.part (Residue.res (mainModulus R)) (primeBox T) x
          then (1:ℝ) else 0)^4) ≤
            C * (rate (mainModulus R) T)^4 * share (mainModulus R) J := by
  obtain ⟨D,hD,hf⟩ := r.satellites_uniform hη
  obtain ⟨C,hC,h⟩ := fourth_bound (B:=B) hD.le (half_pos hζ)
  have hk := dedekindZeta_residue_pos K
  refine ⟨C * (4 * dedekindZeta_residue K)^4,by positivity,?_⟩
  filter_upwards [goodAt.fixed_avoid hz] with R hz'
  intro hbud
  have hm := mainModulus_pos R
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  filter_upwards [hf (exponent R) (exponent_even R) ζ hζ' z hz (Supply.period (mainModulus R)),
    h _ hm,eventually_gt_atTop 1] with T hT hb ht
  intro _ J hJ a x
  obtain ⟨δ,hd,hδ,hu⟩ := hT
  obtain ⟨hmany,hshort,hbound⟩ := hu a
  obtain ⟨w,hw⟩ := satellites_class t η T _ (exponent_even R) a z _
    ((poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R))
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  let f (y : Triple) : ℝ := if y ∈ Cell.part (Residue.res (mainModulus R)) (primeBox T)
      (Ideal.Quotient.mk (modulus (mainModulus R)) x) then 1 else 0
  rw [← share_rate_cost hm ht]
  refine hb J hJ (sharpPrimes R ζ T) _ _
    (fun P hP => (mem_sharpPrimes.mp hP).1.prime) (fun P hP => (mem_sharpPrimes.mp hP).1.outside)
    (fun _ => Covers.above_prime hm) (actual_cover R ζ T) (excluded_low hbud)
    _ δ x w f hmany hshort (fun u hu => Ideal.Quotient.eq.mp (hw u hu)) hd hδ ?_
    (fun y => by unfold f; split <;> norm_num) (cell_support x)
  intro P hP _ _
  have hp := (mem_sharpPrimes.mp hP).1
  exact hbound P (Ideal.isPrime_of_prime hp.prime) hp.prime.ne_zero
    (hz' ζ P hp) hp.2.2

end Qrt2.Sieve

end
end
