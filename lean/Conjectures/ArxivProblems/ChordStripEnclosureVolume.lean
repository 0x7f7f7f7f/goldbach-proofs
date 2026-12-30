import Mathlib

def sdet (a b : EuclideanSpace ℝ (Fin 2)) : ℝ := a 0 * b 1 - a 1 * b 0

lemma sdet_self (a : EuclideanSpace ℝ (Fin 2)) : sdet a a = 0 := by
  simp [sdet]; ring

lemma sdet_anti (a b : EuclideanSpace ℝ (Fin 2)) : sdet a b = -sdet b a := by
  simp [sdet]; ring

lemma sdet_sumr (a b c : EuclideanSpace ℝ (Fin 2)) :
    sdet a (b + c) = sdet a b + sdet a c := by
  simp [sdet]; ring

lemma sdet_smulr (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sdet a (t • b) = t * sdet a b := by
  simp [sdet]; ring

lemma sdet_smull (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sdet (t • a) b = t * sdet a b := by
  simp [sdet]; ring

lemma sdet_subr (a b c : EuclideanSpace ℝ (Fin 2)) :
    sdet a (b - c) = sdet a b - sdet a c := by
  simp [sdet]; ring

lemma sdet_cramer (u v w : EuclideanSpace ℝ (Fin 2)) :
    sdet v w • u = sdet u w • v - sdet u v • w := by
  ext i
  fin_cases i <;> simp [sdet] <;> ring

lemma sdet_inj {u v w z : EuclideanSpace ℝ (Fin 2)} (hD : sdet u v ≠ 0)
    (hu : sdet u w = sdet u z) (hv : sdet v w = sdet v z) : w = z := by
  have h1 : sdet u (w - z) = 0 := by rw [sdet_subr, hu, sub_self]
  have h2 : sdet v (w - z) = 0 := by rw [sdet_subr, hv, sub_self]
  have hc := sdet_cramer u v (w - z)
  rw [h2, h1] at hc
  simp only [zero_smul, zero_sub] at hc
  have h3 : w - z = 0 := by
    have h4 : sdet u v • (w - z) = 0 := neg_eq_zero.mp hc.symm
    exact (smul_eq_zero.mp h4).resolve_left hD
  exact sub_eq_zero.mp h3

lemma para_mem {a b y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ parallelepiped ![a, b] ↔
      ∃ s t : ℝ, s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧ y = s • a + t • b := by
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w 0, w 1, ⟨hw.1 0, hw.2 0⟩, ⟨hw.1 1, hw.2 1⟩, by
      simp [Fin.sum_univ_two]⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨![s, t], ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · simpa using hs.1
      · simpa using ht.1
    · intro i
      fin_cases i
      · simpa using hs.2
      · simpa using ht.2
    · simp [Fin.sum_univ_two]

lemma para_volume (a b : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume (parallelepiped ![a, b]) =
      ENNReal.ofReal |sdet a b| := by
  rw [← OrthonormalBasis.addHaar_eq_volume (EuclideanSpace.basisFun (Fin 2) ℝ),
    MeasureTheory.Measure.addHaar_parallelepiped]
  congr 1
  congr 1
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
    EuclideanSpace.basisFun, sdet]
  ring

lemma volume_image_translate (c : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume ((fun y => c + y) '' s) = MeasureTheory.volume s := by
  have himage : (fun y => c + y) '' s = (fun y => -c + y) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨-c + y, hy, by module⟩
  rw [himage]
  exact MeasureTheory.measure_preimage_add MeasureTheory.volume (-c) s

lemma strip_volume {u v : EuclideanSpace ℝ (Fin 2)} {a b c d : ℝ}
    (hD : 0 < sdet u v) (hab : a ≤ b) (hcd : c ≤ d) :
    MeasureTheory.volume
        {x : EuclideanSpace ℝ (Fin 2) |
          a ≤ sdet u x ∧ sdet u x ≤ b ∧ c ≤ sdet v x ∧ sdet v x ≤ d} =
      ENNReal.ofReal ((b - a) * (d - c) / sdet u v) := by
  set D : ℝ := sdet u v with hDdef
  have hDne : D ≠ 0 := ne_of_gt hD
  set x0 : EuclideanSpace ℝ (Fin 2) := (-c / D) • u + (a / D) • v with hx0def
  set p : EuclideanSpace ℝ (Fin 2) := (-(d - c) / D) • u with hpdef
  set q : EuclideanSpace ℝ (Fin 2) := ((b - a) / D) • v with hqdef
  have hux0 : sdet u x0 = a := by
    rw [hx0def, sdet_sumr, sdet_smulr, sdet_smulr, sdet_self, mul_zero,
      zero_add, ← hDdef]
    field_simp
  have hvx0 : sdet v x0 = c := by
    rw [hx0def, sdet_sumr, sdet_smulr, sdet_smulr, sdet_self, mul_zero]
    simp only [sdet_anti v u, ← hDdef]
    field_simp
    ring
  have hup : sdet u p = 0 := by
    rw [hpdef, sdet_smulr, sdet_self, mul_zero]
  have hvp : sdet v p = d - c := by
    rw [hpdef, sdet_smulr, sdet_anti v u, ← hDdef]
    field_simp
  have huq : sdet u q = b - a := by
    rw [hqdef, sdet_smulr, ← hDdef]
    field_simp
  have hvq : sdet v q = 0 := by
    rw [hqdef, sdet_smulr, sdet_self, mul_zero]
  have hdetu : ∀ s t : ℝ, sdet u (x0 + (s • p + t • q)) = a + t * (b - a) := by
    intro s t
    rw [sdet_sumr, hux0, sdet_sumr, sdet_smulr, hup, sdet_smulr, huq]
    ring
  have hdetv : ∀ s t : ℝ, sdet v (x0 + (s • p + t • q)) = c + s * (d - c) := by
    intro s t
    rw [sdet_sumr, hvx0, sdet_sumr, sdet_smulr, hvp, sdet_smulr, hvq]
    ring
  have hset : {x : EuclideanSpace ℝ (Fin 2) |
        a ≤ sdet u x ∧ sdet u x ≤ b ∧ c ≤ sdet v x ∧ sdet v x ≤ d} =
      (fun y => x0 + y) '' parallelepiped ![p, q] := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      set t : ℝ := if b = a then 0 else (sdet u x - a) / (b - a) with htdef
      set s : ℝ := if d = c then 0 else (sdet v x - c) / (d - c) with hsdef
      have htI : t ∈ Set.Icc 0 1 := by
        by_cases hba : b = a
        · rw [htdef, if_pos hba]
          exact ⟨le_refl 0, zero_le_one⟩
        · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba))
          rw [htdef, if_neg hba]
          exact ⟨div_nonneg (by linarith) (le_of_lt hpos),
            (div_le_one hpos).mpr (by linarith)⟩
      have hsI : s ∈ Set.Icc 0 1 := by
        by_cases hdc : d = c
        · rw [hsdef, if_pos hdc]
          exact ⟨le_refl 0, zero_le_one⟩
        · have hpos : 0 < d - c := sub_pos.mpr (lt_of_le_of_ne hcd (Ne.symm hdc))
          rw [hsdef, if_neg hdc]
          exact ⟨div_nonneg (by linarith) (le_of_lt hpos),
            (div_le_one hpos).mpr (by linarith)⟩
      have hteq : a + t * (b - a) = sdet u x := by
        by_cases hba : b = a
        · rw [htdef, if_pos hba]
          simp [hba]
          linarith
        · rw [htdef, if_neg hba]
          field_simp
          ring
      have hseq : c + s * (d - c) = sdet v x := by
        by_cases hdc : d = c
        · rw [hsdef, if_pos hdc]
          simp [hdc]
          linarith
        · rw [hsdef, if_neg hdc]
          field_simp
          ring
      refine ⟨s • p + t • q, ?_, ?_⟩
      · rw [para_mem]
        exact ⟨s, t, hsI, htI, rfl⟩
      · exact sdet_inj hDne (by rw [hdetu, hteq]) (by rw [hdetv, hseq])
    · rintro ⟨y, hy, rfl⟩
      rw [para_mem] at hy
      obtain ⟨s, t, hsI, htI, rfl⟩ := hy
      change a ≤ sdet u (x0 + (s • p + t • q)) ∧
        sdet u (x0 + (s • p + t • q)) ≤ b ∧
        c ≤ sdet v (x0 + (s • p + t • q)) ∧
        sdet v (x0 + (s • p + t • q)) ≤ d
      rw [hdetu, hdetv]
      have hba0 : 0 ≤ b - a := by linarith
      have hdc0 : 0 ≤ d - c := by linarith
      refine ⟨by nlinarith [mul_nonneg htI.1 hba0],
        by nlinarith [mul_le_mul_of_nonneg_right htI.2 hba0],
        by nlinarith [mul_nonneg hsI.1 hdc0],
        by nlinarith [mul_le_mul_of_nonneg_right hsI.2 hdc0]⟩
  rw [hset, volume_image_translate, para_volume]
  congr 1
  have hpq : sdet p q = -((b - a) * (d - c) / D) := by
    rw [hpdef, hqdef, sdet_smull, sdet_smulr, ← hDdef]
    field_simp
  rw [hpq, abs_neg, abs_of_nonneg]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hD)

theorem chord_strip_enclosure_volume :
    ∀ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (u v : EuclideanSpace ℝ (Fin 2)),
      S.Nonempty →
      0 < u 0 * v 1 - u 1 * v 0 →
      ∃ a b c d : ℝ,
        a ≤ b ∧ c ≤ d ∧
        convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          {x : EuclideanSpace ℝ (Fin 2) |
            a ≤ u 0 * x 1 - u 1 * x 0 ∧ u 0 * x 1 - u 1 * x 0 ≤ b ∧
            c ≤ v 0 * x 1 - v 1 * x 0 ∧ v 0 * x 1 - v 1 * x 0 ≤ d} ∧
        (∃ p ∈ S, u 0 * p 1 - u 1 * p 0 = a) ∧
        (∃ p ∈ S, u 0 * p 1 - u 1 * p 0 = b) ∧
        (∃ p ∈ S, v 0 * p 1 - v 1 * p 0 = c) ∧
        (∃ p ∈ S, v 0 * p 1 - v 1 * p 0 = d) ∧
        MeasureTheory.volume
            {x : EuclideanSpace ℝ (Fin 2) |
              a ≤ u 0 * x 1 - u 1 * x 0 ∧ u 0 * x 1 - u 1 * x 0 ≤ b ∧
              c ≤ v 0 * x 1 - v 1 * x 0 ∧ v 0 * x 1 - v 1 * x 0 ≤ d} =
          ENNReal.ofReal ((b - a) * (d - c) / (u 0 * v 1 - u 1 * v 0)) := by
  intro S u v hS hD
  obtain ⟨pa, hpa, hamin⟩ := Finset.exists_min_image S (sdet u) hS
  obtain ⟨pb, hpb, hbmax⟩ := Finset.exists_max_image S (sdet u) hS
  obtain ⟨pc, hpc, hcmin⟩ := Finset.exists_min_image S (sdet v) hS
  obtain ⟨pd, hpd, hdmax⟩ := Finset.exists_max_image S (sdet v) hS
  refine ⟨sdet u pa, sdet u pb, sdet v pc, sdet v pd,
    hamin pb hpb, hcmin pd hpd, ?_, ⟨pa, hpa, rfl⟩, ⟨pb, hpb, rfl⟩,
    ⟨pc, hpc, rfl⟩, ⟨pd, hpd, rfl⟩, ?_⟩
  · apply convexHull_min
    · intro x hx
      rw [Finset.mem_coe] at hx
      exact ⟨hamin x hx, hbmax x hx, hcmin x hx, hdmax x hx⟩
    · intro x hx y hy α β hα hβ hαβ
      have hlinu : sdet u (α • x + β • y) = α * sdet u x + β * sdet u y := by
        rw [sdet_sumr, sdet_smulr, sdet_smulr]
      have hlinv : sdet v (α • x + β • y) = α * sdet v x + β * sdet v y := by
        rw [sdet_sumr, sdet_smulr, sdet_smulr]
      have hx' : sdet u pa ≤ sdet u x ∧ sdet u x ≤ sdet u pb ∧
          sdet v pc ≤ sdet v x ∧ sdet v x ≤ sdet v pd := hx
      have hy' : sdet u pa ≤ sdet u y ∧ sdet u y ≤ sdet u pb ∧
          sdet v pc ≤ sdet v y ∧ sdet v y ≤ sdet v pd := hy
      show sdet u pa ≤ sdet u (α • x + β • y) ∧
        sdet u (α • x + β • y) ≤ sdet u pb ∧
        sdet v pc ≤ sdet v (α • x + β • y) ∧
        sdet v (α • x + β • y) ≤ sdet v pd
      rw [hlinu, hlinv]
      have hka : α * sdet u pa + β * sdet u pa = sdet u pa := by
        linear_combination sdet u pa * hαβ
      have hkb : α * sdet u pb + β * sdet u pb = sdet u pb := by
        linear_combination sdet u pb * hαβ
      have hkc : α * sdet v pc + β * sdet v pc = sdet v pc := by
        linear_combination sdet v pc * hαβ
      have hkd : α * sdet v pd + β * sdet v pd = sdet v pd := by
        linear_combination sdet v pd * hαβ
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [hka, hkb, hkc, hkd,
          mul_le_mul_of_nonneg_left hx'.1 hα,
          mul_le_mul_of_nonneg_left hy'.1 hβ,
          mul_le_mul_of_nonneg_left hx'.2.1 hα,
          mul_le_mul_of_nonneg_left hy'.2.1 hβ,
          mul_le_mul_of_nonneg_left hx'.2.2.1 hα,
          mul_le_mul_of_nonneg_left hy'.2.2.1 hβ,
          mul_le_mul_of_nonneg_left hx'.2.2.2 hα,
          mul_le_mul_of_nonneg_left hy'.2.2.2 hβ]
  · exact strip_volume hD (hamin pb hpb) (hcmin pd hpd)

theorem Conjectures.ArxivProblems.ChordStripEnclosureVolume : (∀ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (u v : EuclideanSpace ℝ (Fin 2)),
      S.Nonempty →
      0 < u 0 * v 1 - u 1 * v 0 →
      ∃ a b c d : ℝ,
        a ≤ b ∧ c ≤ d ∧
        convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          {x : EuclideanSpace ℝ (Fin 2) |
            a ≤ u 0 * x 1 - u 1 * x 0 ∧ u 0 * x 1 - u 1 * x 0 ≤ b ∧
            c ≤ v 0 * x 1 - v 1 * x 0 ∧ v 0 * x 1 - v 1 * x 0 ≤ d} ∧
        (∃ p ∈ S, u 0 * p 1 - u 1 * p 0 = a) ∧
        (∃ p ∈ S, u 0 * p 1 - u 1 * p 0 = b) ∧
        (∃ p ∈ S, v 0 * p 1 - v 1 * p 0 = c) ∧
        (∃ p ∈ S, v 0 * p 1 - v 1 * p 0 = d) ∧
        MeasureTheory.volume
            {x : EuclideanSpace ℝ (Fin 2) |
              a ≤ u 0 * x 1 - u 1 * x 0 ∧ u 0 * x 1 - u 1 * x 0 ≤ b ∧
              c ≤ v 0 * x 1 - v 1 * x 0 ∧ v 0 * x 1 - v 1 * x 0 ≤ d} =
          ENNReal.ofReal ((b - a) * (d - c) / (u 0 * v 1 - u 1 * v 0))) :=
  chord_strip_enclosure_volume
