import Mathlib

namespace DenLeast

open Polynomial

variable {K I : Type} [Field K]

/-- Common polynomial denominators of a family of formal series. -/
def denominators (v : I → PowerSeries K) : Ideal K[X] := by
  refine ⟨⟨⟨{p | ∀ i, ∃ u : K[X], (p : PowerSeries K) * v i = u}, ?_⟩, ?_⟩, ?_⟩
  · intro p q hp hq i
    obtain ⟨a, ha⟩ := hp i
    obtain ⟨b, hb⟩ := hq i
    exact ⟨a + b, by rw [coe_add, add_mul, ha, hb, coe_add]⟩
  · intro i
    exact ⟨0, by rw [coe_zero, zero_mul]⟩
  · intro r p hp i
    obtain ⟨a, ha⟩ := hp i
    exact ⟨r * a, by rw [smul_eq_mul, coe_mul, mul_assoc, ha, coe_mul]⟩

/-- A factor X can always be removed, since it also divides each numerator. -/
theorem cancel_X (v : I → PowerSeries K) (p : K[X])
    (h : X * p ∈ denominators v) : p ∈ denominators v := by
  intro i
  obtain ⟨u, hu⟩ := h i
  rw [coe_mul, coe_X, mul_assoc] at hu
  have hx : X ∣ u := by
    rw [X_dvd_iff, ← constantCoeff_coe, ← hu, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  obtain ⟨q, rfl⟩ := hx
  rw [coe_mul, coe_X] at hu
  exact ⟨q, mul_left_cancel₀ PowerSeries.X_ne_zero hu⟩

/-- The adjugate computes polynomial numerators over the common determinant. -/
theorem det_mem [Fintype I] [DecidableEq I] (M : Matrix I I K[X])
    (v : I → PowerSeries K) (w : I → K[X])
    (hv : (M.map Polynomial.toPowerSeries).mulVec v = fun i => (w i).toPowerSeries) :
    M.det ∈ denominators v := by
  let φ : K[X] →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom
  change (M.map φ).mulVec v = φ ∘ w at hv
  intro i
  refine ⟨M.adjugate.mulVec w i, ?_⟩
  change φ M.det * v i = φ (M.adjugate.mulVec w i)
  rw [RingHom.map_mulVec, ← hv, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    Matrix.adjugate_mul, Matrix.map_smul' φ _ _ (map_mul φ),
    Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- The monic generator of a nonzero X-saturated ideal has nonzero constant term. -/
theorem canonical (J : Ideal K[X]) (a : K[X]) (ha : a ≠ 0) (haJ : a ∈ J)
    (hs : ∀ p, X * p ∈ J → p ∈ J) :
    ∃! d : K[X], d.Monic ∧ d ∣ a ∧ d.eval 0 ≠ 0 ∧ ∀ p, d ∣ p ↔ p ∈ J := by
  classical
  let g := Submodule.IsPrincipal.generator J
  let d := normalize g
  have hd (p : K[X]) : d ∣ p ↔ p ∈ J :=
    normalize_dvd_iff.trans (Submodule.IsPrincipal.mem_iff_generator_dvd J).symm
  have hda := (hd a).mpr haJ
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero ha (normalize_dvd_iff.mp hda)
  have hm : d.Monic := monic_normalize hg
  have h0 : d.eval 0 ≠ 0 := by
    intro h
    obtain ⟨p, hp⟩ : X ∣ d := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero d).trans h)
    have hdJ := (hd d).mp (dvd_refl d)
    have hpJ := hs p (hp ▸ hdJ)
    obtain ⟨q, hq⟩ := (hd p).mpr hpJ
    have h1 : 1 = X * q := mul_left_cancel₀ hm.ne_zero <| calc
      d * 1 = d := mul_one _
      _ = X * p := hp
      _ = X * (d * q) := by rw [hq]
      _ = d * (X * q) := mul_left_comm _ _ _
    simpa using congrArg (fun f : K[X] => f.eval 0) h1
  refine ⟨d, ⟨hm, hda, h0, hd⟩, ?_⟩
  rintro e ⟨he, _, _, hE⟩
  exact dvd_antisymm_of_normalize_eq he.normalize_eq_self hm.normalize_eq_self
    ((hE d).mpr ((hd d).mp (dvd_refl d))) ((hd e).mpr ((hE e).mp (dvd_refl e)))

end DenLeast

theorem Conjectures.Liuxiv.SeriesLeastDenominator : (∀ (K I : Type) [Field K] [Fintype I] [DecidableEq I]
  (M : Matrix I I (Polynomial K)) (v : I → PowerSeries K) (w : I → Polynomial K),
  M.det ≠ 0 →
  (M.map Polynomial.toPowerSeries).mulVec v = (fun i => (w i).toPowerSeries) →
  ∃! d : Polynomial K, d.Monic ∧ d ∣ M.det ∧ d.eval 0 ≠ 0 ∧
    ∀ p : Polynomial K, d ∣ p ↔
      ∀ i, ∃ u : Polynomial K, p.toPowerSeries * v i = u.toPowerSeries) := by
  intro K I _ _ _ M v w hdet hv
  exact DenLeast.canonical (DenLeast.denominators v) M.det hdet
    (DenLeast.det_mem M v w hv) (DenLeast.cancel_X v)
