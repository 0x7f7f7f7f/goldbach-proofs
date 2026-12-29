import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalParameters
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateExpansion
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.IsogenyReduction
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLocations

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.RationalDisk in the Goldbach archive (Apache-2.0).

section DiskRationalParameter

/-! A rational Tate pair gives the two specified values at one ground-field parameter. -/

open TateCurvesTheta

namespace MazurTate

variable {ℓ p : ℕ} [Fact ℓ.Prime] {a b : ℚ}

private theorem specialize_ground (u : TateParameter ℚ_[ℓ]) (hu : u.tateJ = (a : ℚ_[ℓ])) :
    TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] (u.q : ℚ_[ℓ])) = algebraMap ℚ ℂ_[ℓ] a := by
  have he := specialize_j (u.baseChange ℂ_[ℓ])
  rw [TateParameter.baseChange_q_coe, ← u.algebraMap_tateJ ℂ_[ℓ], hu] at he
  exact he.trans ((algebraMap ℚ_[ℓ] ℂ_[ℓ]).map_rat_algebraMap a)

theorem PairAt.disk_parameter (h : PairAt ℓ p a b) :
    ∃ T : ℚ_[ℓ], T ≠ 0 ∧ ‖T‖ < 1 ∧
      TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] T) = algebraMap ℚ ℂ_[ℓ] a ∧
      TateUnit.j ((algebraMap ℚ_[ℓ] ℂ_[ℓ] T) ^ p) = algebraMap ℚ ℂ_[ℓ] b := by
  obtain ⟨u, v, hu, hv, huv⟩ := h
  refine ⟨u.q, u.q.ne_zero, u.norm_lt_one, specialize_ground u hu, ?_⟩
  rw [← map_pow, ← Units.val_pow_eq_pow_val, huv]
  exact specialize_ground v hv

end MazurTate

end DiskRationalParameter

section DiskRationalIntegral

/-!
Transport the rational modular equation from ℓ to p. If the first
coordinate has a p-adic pole then both kinds of p-neighbours do as well.
The stable line on the curve of the second coordinate then yields a
rational pair at p in one of the two orientations.
-/

open WeierstrassCurve
open PhiPrime (Φ intEval Φ_monic map_eval_intEval)

namespace MazurTate

variable {ℓ p : ℕ} [Fact ℓ.Prime] [hp : Fact p.Prime] {a b : ℚ}

theorem PairAt.modular_equation (h : PairAt ℓ p a b) :
    ((Φ p).map (intEval a)).eval b = 0 := by
  obtain ⟨T, hT₀, hT, ha, hb⟩ := h.disk_parameter
  have hz₀ := (map_ne_zero (algebraMap ℚ_[ℓ] ℂ_[ℓ])).mpr hT₀
  have hz : ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] T‖ < 1 := by rwa [norm_algebraMap']
  apply (algebraMap ℚ ℂ_[ℓ]).injective
  rw [map_eval_intEval, map_zero, ← ha, ← hb]
  exact PhiDisk.power_root ℓ p hz₀ hz

theorem PairAt.right_pole (h : PairAt ℓ p a b) (ha : 1 < ‖(a : ℂ_[p])‖) : p ∣ b.den := by
  obtain ⟨z, ⟨hz₀, hz, hj⟩, _⟩ := disk_param ha
  have he : ((Φ p).map (intEval (TateUnit.j z))).eval (algebraMap ℚ ℂ_[p] b) = 0 := by
    rw [hj]
    change ((Φ p).map (intEval (algebraMap ℚ ℂ_[p] a))).eval (algebraMap ℚ ℂ_[p] b) = 0
    rw [← map_eval_intEval, h.modular_equation, map_zero]
  have hr : algebraMap ℚ ℂ_[p] b ∈ ((Φ p).map (intEval (TateUnit.j z))).roots :=
    (Polynomial.mem_roots ((Φ_monic p).map _).ne_zero).mpr he
  have hb : 1 < ‖algebraMap ℚ ℂ_[p] b‖ := by
    rcases PhiDisk.norm_branches p p hz₀ hz hr with hlarge | hsmall
    · rw [← hj] at ha
      exact ha.trans hlarge.2.2
    · exact hsmall.2.1
  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p] ℂ_[p], norm_algebraMap'] at hb
  exact pole_iff.mpr hb

theorem PairAt.integral_at_level (h : PairAt ℓ p a b) (hℓ : 2 < ℓ) (hmin : 23 ≤ p)
    (hexcl : ∀ x y : ℚ, ¬ PairAt p p x y) : ‖(a : ℂ_[p])‖ ≤ 1 := by
  by_contra! ha
  have hod := hp.out.odd_of_ne_two (by omega)
  obtain ⟨P, ho, hs⟩ := h.stable hℓ hp.out hod
  have hd : p ∣ (ofJ b).j.den := by
    rw [ofJ_j]
    exact h.right_pole ha
  obtain ⟨c, hc⟩ := pair_of_isogeny (ℓ := p) (E := ofJ b) (P := P)
    hs ho hp.out hod (by omega) hd
  exact hc.elim (hexcl _ c) (hexcl c _)

end MazurTate

end DiskRationalIntegral

section DiskRationalLocation

/-!
The rational evaluation of the two-cusp ring restricts to the affine
kernel defining a site of degree one in the chosen cusp disk.
-/

open CuspField Curve ColemanLog DiskPoint
open CuspField.ClassicalJ (model relation expansion_x)
open scoped Classical

namespace MazurTate

variable {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] {a b : ℚ}

private theorem located_of_values {E : Type} [Field E] [Algebra ℚ E]
    (D : Model p E) (r : Relation p D.x D.y)
    (hJ : D.e D.x = PhiPrime.JOver ℚ) (hΦ : r.poly = PhiPrime.Φ p)
    {z : ℂ_[ℓ]} (hz₀ : z ≠ 0) (hz : ‖z‖ < 1)
    (ha : TateUnit.j z = algebraMap ℚ ℂ_[ℓ] a)
    (hb : TateUnit.j (z ^ p) = algebraMap ℚ ℂ_[ℓ] b) :
    ∃ P : Place ℚ E, P.deg = 1 ∧ CuspZeros.located D r P (⟨z, hz⟩ : Disk ℓ) := by
  obtain ⟨P, hd, _, _, _, he⟩ := rational_of_eval D r hz₀ hz hJ hΦ ha hb
  refine ⟨P.pt, hd, (CuspZeros.located_closed D r P (z := ⟨z, hz⟩)).mpr ⟨hz₀, ?_⟩⟩
  intro f
  have hv : P.pt.1 (f : E) ≤ 1 := f.property P.pt (P.off_cusps r).1
  change D.evalR r hz₀ hz (affineMap D r f) = 0 ↔ P.pt.1 (f : E) < 1
  rw [he, map_eq_zero_iff _ (algebraMap ℚ ℂ_[ℓ]).injective]
  exact P.pt.value_eq_zero_iff hd hv

/-- A ground-field parameter representing a rational pair determines
a degree-one place, with this same parameter as its site. -/
theorem located_of_parameter {T : ℚ_[ℓ]} (hT₀ : T ≠ 0) (hT : ‖T‖ < 1)
    (ha : TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] T) = algebraMap ℚ ℂ_[ℓ] a)
    (hb : TateUnit.j ((algebraMap ℚ_[ℓ] ℂ_[ℓ] T) ^ p) = algebraMap ℚ ℂ_[ℓ] b) :
    ∃ P : Place ℚ (CuspField.ClassicalJ.K p), P.deg = 1 ∧
      CuspZeros.located (model p) (relation p) P
        (⟨algebraMap ℚ_[ℓ] ℂ_[ℓ] T, by rwa [norm_algebraMap']⟩ : Disk ℓ) := by
  exact located_of_values (model p) (relation p) (expansion_x p) rfl
    ((map_ne_zero (algebraMap ℚ_[ℓ] ℂ_[ℓ])).mpr hT₀) (by rwa [norm_algebraMap']) ha hb

theorem PairAt.disk_place (h : PairAt ℓ p a b) :
    ∃ (T : ℚ_[ℓ]) (_ : T ≠ 0) (hT : ‖T‖ < 1),
      TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] T) = algebraMap ℚ ℂ_[ℓ] a ∧
      TateUnit.j ((algebraMap ℚ_[ℓ] ℂ_[ℓ] T) ^ p) = algebraMap ℚ ℂ_[ℓ] b ∧
      ∃ P : Place ℚ (CuspField.ClassicalJ.K p), P.deg = 1 ∧
        CuspZeros.located (model p) (relation p) P
          (⟨algebraMap ℚ_[ℓ] ℂ_[ℓ] T, by rwa [norm_algebraMap']⟩ : Disk ℓ) := by
  obtain ⟨T, hT₀, hT, ha, hb⟩ := h.disk_parameter
  exact ⟨T, hT₀, hT, ha, hb, located_of_parameter hT₀ hT ha hb⟩

end MazurTate

end DiskRationalLocation
