import Mathlib

def qdet (a b : EuclideanSpace ℝ (Fin 2)) : ℝ := a 0 * b 1 - a 1 * b 0

lemma qdet_self (a : EuclideanSpace ℝ (Fin 2)) : qdet a a = 0 := by
  simp [qdet]; ring

lemma qdet_anti (a b : EuclideanSpace ℝ (Fin 2)) : qdet a b = -qdet b a := by
  simp [qdet]; ring

lemma qdet_sub_right (a b c : EuclideanSpace ℝ (Fin 2)) :
    qdet a (b - c) = qdet a b - qdet a c := by
  simp [qdet]; ring

lemma qdet_sub_left (a b c : EuclideanSpace ℝ (Fin 2)) :
    qdet (a - b) c = qdet a c - qdet b c := by
  simp [qdet]; ring

lemma qdet_smul_right (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    qdet a (t • b) = t * qdet a b := by
  simp [qdet]; ring

lemma qdet_smul_left (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    qdet (t • a) b = t * qdet a b := by
  simp [qdet]; ring

lemma qdet_cramer (u v w : EuclideanSpace ℝ (Fin 2)) :
    qdet v w • u = qdet u w • v - qdet u v • w := by
  ext i
  fin_cases i <;> simp [qdet] <;> ring

lemma qdet_parallel {u v w : EuclideanSpace ℝ (Fin 2)} (huv : qdet u v ≠ 0)
    (hvw : qdet v w = 0) : w = (qdet u w / qdet u v) • v := by
  have hc := qdet_cramer w u v
  rw [qdet_anti w v, hvw] at hc
  simp only [neg_zero, zero_smul, zero_sub, qdet_anti w u] at hc
  have hmul : qdet u v • w = qdet u w • v := by rw [hc]; module
  ext i
  have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hmul
  simp only [PiLp.smul_apply, smul_eq_mul] at hi
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [huv]
  linarith [hi]

lemma qdet_eq_zero_parallel {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (h : qdet v w = 0) : ∃ t : ℝ, w = t • v := by
  by_cases h1 : v 1 ≠ 0
  · refine ⟨qdet (EuclideanSpace.single 0 1) w / qdet (EuclideanSpace.single 0 1) v, ?_⟩
    apply qdet_parallel _ h
    simp [qdet, h1]
  · have h0 : v 0 ≠ 0 := by
      intro hv0
      apply hv
      ext i
      fin_cases i
      · simpa using hv0
      · simpa using not_not.mp h1
    refine ⟨qdet (EuclideanSpace.single 1 1) w / qdet (EuclideanSpace.single 1 1) v, ?_⟩
    apply qdet_parallel _ h
    simp [qdet, h0]

lemma tri_combo_mem {A B C : EuclideanSpace ℝ (Fin 2)} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    (1 - s - t) • A + s • B + t • C ∈
      convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hA : A ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hB : B ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hC : C ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))
  by_cases h0 : s + t = 0
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    rw [hs0, ht0]
    simpa using hA
  · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have hBC := hconv hB hC (div_nonneg hs (le_of_lt hpos))
      (div_nonneg ht (le_of_lt hpos)) (by field_simp [ne_of_gt hpos])
    have hmem := hconv hA hBC (by linarith : 0 ≤ 1 - (s + t)) (le_of_lt hpos)
      (by ring)
    convert hmem using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ s (ne_of_gt hpos),
      mul_div_cancel₀ t (ne_of_gt hpos)]
    module

lemma tri_combo_of_mem {A B C y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      y = (1 - s - t) • A + s • B + t • C := by
  have hU : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | ∃ s t : ℝ,
      0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ y = (1 - s - t) • A + s • B + t • C} := by
    intro x hx z hz a b ha hb hab
    obtain ⟨sx, tx, hsx, htx, hstx, rfl⟩ := hx
    obtain ⟨sz, tz, hsz, htz, hstz, rfl⟩ := hz
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine ⟨a * sx + (1 - a) * sz, a * tx + (1 - a) * tz, by positivity,
      by positivity, by nlinarith [mul_le_mul_of_nonneg_left hstx ha,
        mul_le_mul_of_nonneg_left hstz (by linarith : (0:ℝ) ≤ 1 - a)], ?_⟩
    module
  have hsub : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | ∃ s t : ℝ,
        0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ y = (1 - s - t) • A + s • B + t • C} := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, 0, le_refl 0, le_refl 0, by norm_num, by simp⟩
    · exact ⟨1, 0, by norm_num, le_refl 0, by norm_num, by simp⟩
    · exact ⟨0, 1, le_refl 0, by norm_num, by norm_num, by simp⟩
  exact convexHull_min hsub hU hy

lemma para_mem {a b y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ parallelepiped ![a, b] ↔
      ∃ s t : ℝ, s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧ y = s • a + t • b := by
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w 0, w 1, ⟨hw.1 0, hw.2 0⟩, ⟨hw.1 1, hw.2 1⟩, by simp [Fin.sum_univ_two]⟩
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
      ENNReal.ofReal |qdet a b| := by
  rw [← OrthonormalBasis.addHaar_eq_volume (EuclideanSpace.basisFun (Fin 2) ℝ),
    MeasureTheory.Measure.addHaar_parallelepiped]
  congr 1
  congr 1
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun, qdet]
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

lemma volume_image_sub_const (c : EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume ((fun y => c - y) '' s) = MeasureTheory.volume s := by
  have himage : (fun y => c - y) '' s = (fun y => c + y) '' ((fun y => -y) '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, ⟨x, hx, rfl⟩, by module⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by module⟩
  rw [himage, volume_image_translate]
  have h := MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume
    (-LinearMap.id) s
  simpa using h

lemma volume_union_of_inter_null {s t : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hinter : MeasureTheory.volume (s ∩ t) = 0) :
    MeasureTheory.volume (s ∪ t) =
      MeasureTheory.volume s + MeasureTheory.volume t := by
  have hunion : s ∪ t = s ∪ (t \ s) := by
    ext y
    simp only [Set.mem_union, Set.mem_diff]
    tauto
  have hdisj : Disjoint s (t \ s) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext y
    simp [and_comm, and_left_comm]
  have hdiff : MeasureTheory.volume (t \ s) = MeasureTheory.volume t := by
    apply le_antisymm (MeasureTheory.measure_mono Set.diff_subset)
    have hle : MeasureTheory.volume t ≤
        MeasureTheory.volume (t \ s) + MeasureTheory.volume (t ∩ s) := by
      have h := MeasureTheory.measure_union_le (t \ s) (t ∩ s) (μ := MeasureTheory.volume)
      rwa [Set.diff_union_inter] at h
    have hinter' : MeasureTheory.volume (t ∩ s) = 0 := by
      rwa [Set.inter_comm] 
    rw [hinter'] at hle
    simpa using hle
  rw [hunion, MeasureTheory.measure_union hdisj (ht.diff hs), hdiff]

lemma segment_volume_zero (A B : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume (segment ℝ A B) = 0 := by
  apply MeasureTheory.measure_mono_null
    (t := (fun y => A + y) '' parallelepiped ![B - A, 0])
  · intro y hy
    rw [segment_eq_image] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    refine ⟨θ • (B - A), ?_, ?_⟩
    · rw [para_mem]
      exact ⟨θ, 0, hθ, by simp, by simp⟩
    · show A + θ • (B - A) = (1 - θ) • A + θ • B
      module
  · rw [volume_image_translate, para_volume]
    simp [qdet]

lemma tri_volume (p q r : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.volume (convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal (|qdet (q - p) (r - p)| / 2) := by
  set a := q - p with ha
  set b := r - p with hb
  have htrans : convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun y => p + y) '' convexHull ℝ ({0, a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y
    constructor
    · intro hy
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := tri_combo_of_mem hy
      refine ⟨(1 - s - t) • (0 : EuclideanSpace ℝ (Fin 2)) + s • a + t • b,
        tri_combo_mem hs ht hst, ?_⟩
      simp only [smul_zero, zero_add]
      rw [ha, hb]
      module
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := tri_combo_of_mem hz
      have heq : p + ((1 - s - t) • (0 : EuclideanSpace ℝ (Fin 2)) + s • a + t • b) =
          (1 - s - t) • p + s • q + t • r := by
        simp only [smul_zero, zero_add]
        rw [ha, hb]
        module
      show p + ((1 - s - t) • (0 : EuclideanSpace ℝ (Fin 2)) + s • a + t • b) ∈
        convexHull ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))
      rw [heq]
      exact tri_combo_mem hs ht hst
  rw [htrans, volume_image_translate]
  by_cases hdet : qdet a b = 0
  · rw [hdet]
    simp only [abs_zero, zero_div, ENNReal.ofReal_zero]
    apply MeasureTheory.measure_mono_null (t := parallelepiped ![a, b])
    · intro y hy
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := tri_combo_of_mem hy
      rw [para_mem]
      exact ⟨s, t, ⟨hs, by linarith⟩, ⟨ht, by linarith⟩, by simp⟩
    · rw [para_volume, hdet]
      simp
  · set T0 := convexHull ℝ ({0, a, b} : Set (EuclideanSpace ℝ (Fin 2))) with hT0
    set T1 := convexHull ℝ ({a + b, a, b} : Set (EuclideanSpace ℝ (Fin 2))) with hT1
    have hT0sub : T0 ⊆ parallelepiped ![a, b] := by
      intro y hy
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := tri_combo_of_mem hy
      rw [para_mem]
      exact ⟨s, t, ⟨hs, by linarith⟩, ⟨ht, by linarith⟩, by simp⟩
    have hT1sub : T1 ⊆ parallelepiped ![a, b] := by
      intro y hy
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := tri_combo_of_mem hy
      rw [para_mem]
      refine ⟨1 - t, 1 - s, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
      module
    have hpara : parallelepiped ![a, b] = T0 ∪ T1 := by
      apply Set.Subset.antisymm
      · intro y hy
        rw [para_mem] at hy
        obtain ⟨s, t, hs, ht, rfl⟩ := hy
        by_cases hst : s + t ≤ 1
        · left
          have heq : s • a + t • b =
              (1 - s - t) • (0 : EuclideanSpace ℝ (Fin 2)) + s • a + t • b := by simp
          rw [heq]
          exact tri_combo_mem hs.1 ht.1 hst
        · right
          have heq : s • a + t • b =
              (1 - (1 - t) - (1 - s)) • (a + b) + (1 - t) • a + (1 - s) • b := by
            module
          rw [heq]
          exact tri_combo_mem (by linarith [ht.2]) (by linarith [hs.2]) (by linarith)
      · exact Set.union_subset hT0sub hT1sub
    have hT1vol : MeasureTheory.volume T1 = MeasureTheory.volume T0 := by
      have himage : T1 = (fun y => a + b - y) '' T0 := by
        ext y
        constructor
        · intro hy
          obtain ⟨s, t, hs, ht, hst, rfl⟩ := tri_combo_of_mem hy
          refine ⟨(1 - t - s) • (0 : EuclideanSpace ℝ (Fin 2)) + t • a + s • b,
            tri_combo_mem ht hs (by linarith), ?_⟩
          show a + b - ((1 - t - s) • (0 : EuclideanSpace ℝ (Fin 2)) + t • a + s • b) =
            (1 - s - t) • (a + b) + s • a + t • b
          simp only [smul_zero, zero_add]
          module
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨s, t, hs, ht, hst, rfl⟩ := tri_combo_of_mem hz
          have heq : a + b - ((1 - s - t) • (0 : EuclideanSpace ℝ (Fin 2)) + s • a + t • b) =
              (1 - t - s) • (a + b) + t • a + s • b := by
            simp only [smul_zero, zero_add]
            module
          show a + b - ((1 - s - t) • (0 : EuclideanSpace ℝ (Fin 2)) + s • a + t • b) ∈ T1
          rw [heq]
          exact tri_combo_mem ht hs (by linarith)
      rw [himage, volume_image_sub_const]
    have hinter : MeasureTheory.volume (T0 ∩ T1) = 0 := by
      apply MeasureTheory.measure_mono_null _ (segment_volume_zero a b)
      rintro y ⟨hy0, hy1⟩
      obtain ⟨s, t, hs, ht, hst, hy0eq⟩ := tri_combo_of_mem hy0
      obtain ⟨s', t', hs', ht', hst', hy1eq⟩ := tri_combo_of_mem hy1
      have hy0' : y = s • a + t • b := by rw [hy0eq]; simp
      have hy1' : y = (1 - t') • a + (1 - s') • b := by
        rw [hy1eq]; module
      have hseq : s = 1 - t' := by
        have h1 : qdet y b = s * qdet a b := by
          rw [hy0']
          simp [qdet]
          ring
        have h2 : qdet y b = (1 - t') * qdet a b := by
          rw [hy1']
          simp [qdet]
          ring
        have h3 : s * qdet a b = (1 - t') * qdet a b := by rw [← h1, h2]
        exact mul_right_cancel₀ hdet h3
      have hteq : t = 1 - s' := by
        have h1 : qdet a y = t * qdet a b := by
          rw [hy0']
          simp [qdet]
          ring
        have h2 : qdet a y = (1 - s') * qdet a b := by
          rw [hy1']
          simp [qdet]
          ring
        have h3 : t * qdet a b = (1 - s') * qdet a b := by rw [← h1, h2]
        exact mul_right_cancel₀ hdet h3
      have hsum : s + t = 1 := by linarith
      rw [segment_eq_image]
      refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
      show (1 - t) • a + t • b = y
      have hthis : (1 - t) = s := by linarith
      rw [hthis, hy0']
    have hmeas0 : MeasurableSet T0 := by
      apply IsCompact.measurableSet
      apply Set.Finite.isCompact_convexHull
      simp
    have hmeas1 : MeasurableSet T1 := by
      apply IsCompact.measurableSet
      apply Set.Finite.isCompact_convexHull
      simp
    have hsumvol : MeasureTheory.volume T0 + MeasureTheory.volume T0 =
        ENNReal.ofReal |qdet a b| := by
      have h := volume_union_of_inter_null hmeas0 hmeas1 hinter
      rw [← hpara, para_volume, hT1vol] at h
      exact h.symm
    have hfin : MeasureTheory.volume T0 ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (MeasureTheory.measure_mono hT0sub)
      rw [para_volume]
      exact ENNReal.ofReal_ne_top
    have hcand : ENNReal.ofReal (|qdet a b| / 2) + ENNReal.ofReal (|qdet a b| / 2) =
        ENNReal.ofReal |qdet a b| := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have huniq : MeasureTheory.volume T0 = ENNReal.ofReal (|qdet a b| / 2) := by
      have h2 : (2 : ENNReal) * MeasureTheory.volume T0 =
          2 * ENNReal.ofReal (|qdet a b| / 2) := by
        rw [two_mul, two_mul, hsumvol, hcand]
      exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2
    exact huniq

lemma split_mem {X : Fin 4 → EuclideanSpace ℝ (Fin 2)} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ ≤ 1)
    (hD : 0 ≤ qdet (X 1 - X 0) (X 2 - X 0))
    (hE : 0 ≤ qdet (X 2 - X 0) (X 3 - X 0))
    (hF : 0 ≤ qdet (X 1 - X 0) (X 3 - X 0))
    (hG : qdet (X 1 - X 0) (X 3 - X 0) ≤
      qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0))
    (hDE : 0 < qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0)) :
    X 0 + (α • (X 1 - X 0) + β • (X 2 - X 0) + γ • (X 3 - X 0)) ∈
      convexHull ℝ ({X 0, X 1, X 2} : Set (EuclideanSpace ℝ (Fin 2))) ∪
        convexHull ℝ ({X 0, X 2, X 3} : Set (EuclideanSpace ℝ (Fin 2))) := by
  set a := X 1 - X 0 with ha
  set b := X 2 - X 0 with hb
  set c := X 3 - X 0 with hc
  set D := qdet a b with hDdef
  set E := qdet b c with hEdef
  set F := qdet a c with hFdef
  have mem012 : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      X 0 + (s • a + t • b) ∈
        convexHull ℝ ({X 0, X 1, X 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s t hs ht hst
    have heq : X 0 + (s • a + t • b) = (1 - s - t) • X 0 + s • X 1 + t • X 2 := by
      rw [ha, hb]
      module
    rw [heq]
    exact tri_combo_mem hs ht hst
  have mem023 : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      X 0 + (s • b + t • c) ∈
        convexHull ℝ ({X 0, X 2, X 3} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s t hs ht hst
    have heq : X 0 + (s • b + t • c) = (1 - s - t) • X 0 + s • X 2 + t • X 3 := by
      rw [hb, hc]
      module
    rw [heq]
    exact tri_combo_mem hs ht hst
  by_cases hcase : γ * E ≤ α * D ∧ 0 < D
  · obtain ⟨hγE, hDpos⟩ := hcase
    left
    have hs : 0 ≤ (α * D - γ * E) / D :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    have ht : 0 ≤ (β * D + γ * F) / D :=
      div_nonneg (by positivity) (le_of_lt hDpos)
    have hst : (α * D - γ * E) / D + (β * D + γ * F) / D ≤ 1 := by
      have hnum : (α * D - γ * E) + (β * D + γ * F) ≤ D := by
        nlinarith [mul_le_mul_of_nonneg_left hG hγ,
          mul_le_mul_of_nonneg_right hsum (le_of_lt hDpos)]
      have hdiv := (div_le_one hDpos).mpr hnum
      convert hdiv using 1
      field_simp
    have hpoint : α • a + β • b + γ • c =
        ((α * D - γ * E) / D) • a + ((β * D + γ * F) / D) • b := by
      have hcramer : D • c = -E • a + F • b := by
        have h := qdet_cramer c a b
        rw [show qdet a b = D from rfl, show qdet c b = -E by
          rw [hEdef, qdet_anti], show qdet c a = -F by rw [hFdef, qdet_anti]] at h
        rw [h]
        module
      have hmul : D • (α • a + β • b + γ • c) =
          (α * D - γ * E) • a + (β * D + γ * F) • b := by
        have hγc : γ • (D • c) = γ • (-E • a + F • b) := by rw [hcramer]
        calc D • (α • a + β • b + γ • c)
            = (α * D) • a + (β * D) • b + γ • (D • c) := by module
          _ = (α * D - γ * E) • a + (β * D + γ * F) • b := by
              rw [hγc]; module
      have h := congr_arg (fun z => D⁻¹ • z) hmul
      simp only [smul_add, smul_smul, inv_mul_cancel_left₀ (ne_of_gt hDpos)] at h
      rw [h]
      congr 1 <;> rw [div_eq_mul_inv] <;> module
    rw [hpoint]
    exact mem012 _ _ hs ht hst
  · right
    have hγE : α * D ≤ γ * E := by
      by_cases hDpos : 0 < D
      · by_contra hcon
        exact hcase ⟨le_of_not_ge hcon, hDpos⟩
      · have hD0 : D = 0 := le_antisymm (le_of_not_gt hDpos) hD
        rw [hD0, mul_zero]
        positivity
    by_cases hEpos : 0 < E
    · have hs : 0 ≤ (α * F + β * E) / E :=
        div_nonneg (by positivity) (le_of_lt hEpos)
      have ht : 0 ≤ (γ * E - α * D) / E :=
        div_nonneg (by linarith) (le_of_lt hEpos)
      have hst : (α * F + β * E) / E + (γ * E - α * D) / E ≤ 1 := by
        have hnum : (α * F + β * E) + (γ * E - α * D) ≤ E := by
          nlinarith [mul_le_mul_of_nonneg_left hG hα,
            mul_le_mul_of_nonneg_right hsum (le_of_lt hEpos)]
        have hdiv := (div_le_one hEpos).mpr hnum
        convert hdiv using 1
        field_simp
      have hpoint : α • a + β • b + γ • c =
          ((α * F + β * E) / E) • b + ((γ * E - α * D) / E) • c := by
        have hcramer : E • a = F • b - D • c := qdet_cramer a b c
        have hmul : E • (α • a + β • b + γ • c) =
            (α * F + β * E) • b + (γ * E - α * D) • c := by
          have hαa : α • (E • a) = α • (F • b - D • c) := by rw [hcramer]
          calc E • (α • a + β • b + γ • c)
              = α • (E • a) + (β * E) • b + (γ * E) • c := by module
            _ = (α * F + β * E) • b + (γ * E - α * D) • c := by
                rw [hαa]; module
        have h := congr_arg (fun z => E⁻¹ • z) hmul
        simp only [smul_add, smul_smul, inv_mul_cancel_left₀ (ne_of_gt hEpos)] at h
        rw [h]
        congr 1 <;> rw [div_eq_mul_inv] <;> module
      rw [hpoint]
      exact mem023 _ _ hs ht hst
    · have hE0 : E = 0 := le_antisymm (le_of_not_gt hEpos) hE
      have hDpos : 0 < D := by linarith
      have hα0 : α = 0 := by
        have h : α * D ≤ 0 := by rw [hE0, mul_zero] at hγE; exact hγE
        exact le_antisymm (by
          by_contra hcon
          have : 0 < α * D := mul_pos (lt_of_le_of_ne hα (Ne.symm (fun hα0 => hcon (by rw [hα0])))) hDpos
          linarith) hα
      rw [hα0]
      simp only [zero_smul, zero_add]
      exact mem023 β γ hβ hγ (by linarith)

lemma quad_degenerate_volume {X : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hD0 : qdet (X 1 - X 0) (X 2 - X 0) = 0)
    (hE0 : qdet (X 2 - X 0) (X 3 - X 0) = 0)
    (hF0 : qdet (X 1 - X 0) (X 3 - X 0) = 0) :
    MeasureTheory.volume (convexHull ℝ (Set.range X)) = 0 := by
  set a := X 1 - X 0 with ha
  set b := X 2 - X 0 with hb
  set c := X 3 - X 0 with hc
  obtain ⟨v, hv, hpar⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
      ∀ k : Fin 4, ∃ t : ℝ, X k = X 0 + t • v := by
    by_cases hav : a ≠ 0
    · obtain ⟨lb, hlb⟩ := qdet_eq_zero_parallel hav hD0
      obtain ⟨lc, hlc⟩ := qdet_eq_zero_parallel hav hF0
      refine ⟨a, hav, ?_⟩
      intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
        fin_cases k <;> decide
      rcases hk with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [ha]; module⟩
      · exact ⟨lb, by rw [hb] at hlb; rw [← hlb]; module⟩
      · exact ⟨lc, by rw [hc] at hlc; rw [← hlc]; module⟩
    · by_cases hbv : b ≠ 0
      · have ha0 : a = 0 := not_not.mp hav
        obtain ⟨lc, hlc⟩ := qdet_eq_zero_parallel hbv hE0
        refine ⟨b, hbv, ?_⟩
        intro k
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
          fin_cases k <;> decide
        rcases hk with rfl | rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨0, by rw [ha] at ha0; rw [sub_eq_zero.mp ha0]; simp⟩
        · exact ⟨1, by rw [hb]; module⟩
        · exact ⟨lc, by rw [hc] at hlc; rw [← hlc]; module⟩
      · by_cases hcv : c ≠ 0
        · have ha0 : a = 0 := not_not.mp hav
          have hb0 : b = 0 := not_not.mp hbv
          refine ⟨c, hcv, ?_⟩
          intro k
          have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
            fin_cases k <;> decide
          rcases hk with rfl | rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨0, by rw [ha] at ha0; rw [sub_eq_zero.mp ha0]; simp⟩
          · exact ⟨0, by rw [hb] at hb0; rw [sub_eq_zero.mp hb0]; simp⟩
          · exact ⟨1, by rw [hc]; module⟩
        · have ha0 : a = 0 := not_not.mp hav
          have hb0 : b = 0 := not_not.mp hbv
          have hc0 : c = 0 := not_not.mp hcv
          refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
          · intro hsing
            have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hsing
            simp at hcoord
          · intro k
            have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
              fin_cases k <;> decide
            rcases hk with rfl | rfl | rfl | rfl
            · exact ⟨0, by simp⟩
            · exact ⟨0, by rw [ha] at ha0; rw [sub_eq_zero.mp ha0]; simp⟩
            · exact ⟨0, by rw [hb] at hb0; rw [sub_eq_zero.mp hb0]; simp⟩
            · exact ⟨0, by rw [hc] at hc0; rw [sub_eq_zero.mp hc0]; simp⟩
  set s := AffineSubspace.mk' (X 0) (Submodule.span ℝ {v}) with hsdef
  have hsub : convexHull ℝ (Set.range X) ⊆ s := by
    apply convexHull_min _ s.convex
    rintro y ⟨k, rfl⟩
    obtain ⟨t, ht⟩ := hpar k
    rw [ht, hsdef]
    apply AffineSubspace.mem_mk'.mpr
    simpa [vsub_eq_sub] using
      Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton v))
  have hsne : s ≠ ⊤ := by
    intro hstop
    have hdir : s.direction = ⊤ := by
      rw [hstop]
      exact AffineSubspace.direction_top ℝ _ _
    rw [hsdef, AffineSubspace.direction_mk'] at hdir
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 2), qdet v w ≠ 0 := by
      by_cases h1 : v 1 ≠ 0
      · exact ⟨EuclideanSpace.single 0 1, by simp [qdet, h1]⟩
      · have h0 : v 0 ≠ 0 := by
          intro hv0
          apply hv
          ext i
          fin_cases i
          · simpa using hv0
          · simpa using not_not.mp h1
        exact ⟨EuclideanSpace.single 1 1, by simp [qdet, h0]⟩
    have hwspan : w ∈ Submodule.span ℝ {v} := by rw [hdir]; trivial
    rw [Submodule.mem_span_singleton] at hwspan
    obtain ⟨t, ht⟩ := hwspan
    apply hw
    rw [← ht, qdet_smul_right, qdet_self, mul_zero]
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume s hsne)

lemma quad_union {X : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ qdet (X 1 - X 0) (X 2 - X 0))
    (hE : 0 ≤ qdet (X 2 - X 0) (X 3 - X 0))
    (hF : 0 ≤ qdet (X 1 - X 0) (X 3 - X 0))
    (hG : qdet (X 1 - X 0) (X 3 - X 0) ≤
      qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0))
    (hDEpos : 0 < qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0)) :
    convexHull ℝ (Set.range X) =
      convexHull ℝ ({X 0, X 1, X 2} : Set (EuclideanSpace ℝ (Fin 2))) ∪
        convexHull ℝ ({X 0, X 2, X 3} : Set (EuclideanSpace ℝ (Fin 2))) := by
  set a := X 1 - X 0 with ha
  set b := X 2 - X 0 with hb
  set c := X 3 - X 0 with hc
  apply Set.Subset.antisymm
  · have hUconv : Convex ℝ
        (convexHull ℝ ({X 0, X 1, X 2} : Set (EuclideanSpace ℝ (Fin 2))) ∪
          convexHull ℝ ({X 0, X 2, X 3} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      intro x hx y hy s t hs ht hst
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · left
        exact convex_convexHull ℝ _ hx hy hs ht hst
      · obtain ⟨αx, βx, hαx, hβx, hsumx, hxeq⟩ := tri_combo_of_mem hx
        obtain ⟨βy, γy, hβy, hγy, hsumy, hyeq⟩ := tri_combo_of_mem hy
        have hx' : x = X 0 + (αx • a + βx • b + 0 • c) := by
          rw [hxeq, ha, hb]
          module
        have hy' : y = X 0 + (0 • a + βy • b + γy • c) := by
          rw [hyeq, hb, hc]
          module
        have hpoint : s • x + t • y =
            X 0 + ((s * αx) • a + (s * βx + t * βy) • b + (t * γy) • c) := by
          rw [hx', hy']
          have ht' : t = 1 - s := by linarith
          subst ht'
          module
        rw [hpoint, ha, hb, hc]
        exact split_mem (by positivity) (by positivity) (by positivity)
          (by nlinarith [mul_le_mul_of_nonneg_left hsumx hs,
            mul_le_mul_of_nonneg_left hsumy ht]) hD hE hF hG hDEpos
      · obtain ⟨βx, γx, hβx, hγx, hsumx, hxeq⟩ := tri_combo_of_mem hx
        obtain ⟨αy, βy, hαy, hβy, hsumy, hyeq⟩ := tri_combo_of_mem hy
        have hx' : x = X 0 + (0 • a + βx • b + γx • c) := by
          rw [hxeq, hb, hc]
          module
        have hy' : y = X 0 + (αy • a + βy • b + 0 • c) := by
          rw [hyeq, ha, hb]
          module
        have hpoint : s • x + t • y =
            X 0 + ((t * αy) • a + (s * βx + t * βy) • b + (s * γx) • c) := by
          rw [hx', hy']
          have ht' : t = 1 - s := by linarith
          subst ht'
          module
        rw [hpoint, ha, hb, hc]
        exact split_mem (by positivity) (by positivity) (by positivity)
          (by nlinarith [mul_le_mul_of_nonneg_left hsumx hs,
            mul_le_mul_of_nonneg_left hsumy ht]) hD hE hF hG hDEpos
      · right
        exact convex_convexHull ℝ _ hx hy hs ht hst
    apply convexHull_min _ hUconv
    rintro y ⟨k, rfl⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      fin_cases k <;> decide
    rcases hk with rfl | rfl | rfl | rfl
    · left; exact subset_convexHull ℝ _ (by simp)
    · left; exact subset_convexHull ℝ _ (by simp)
    · left; exact subset_convexHull ℝ _ (by simp)
    · right; exact subset_convexHull ℝ _ (by simp)
  · apply Set.union_subset
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · exact subset_convexHull ℝ _ ⟨2, rfl⟩
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨2, rfl⟩
      · exact subset_convexHull ℝ _ ⟨3, rfl⟩

lemma quad_inter_null {X : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ qdet (X 1 - X 0) (X 2 - X 0))
    (hE : 0 ≤ qdet (X 2 - X 0) (X 3 - X 0)) :
    MeasureTheory.volume
      (convexHull ℝ ({X 0, X 1, X 2} : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ ({X 0, X 2, X 3} : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  set a := X 1 - X 0 with ha
  set b := X 2 - X 0 with hb
  set c := X 3 - X 0 with hc
  by_cases hDpos : 0 < qdet a b
  · apply MeasureTheory.measure_mono_null _ (segment_volume_zero (X 0) (X 2))
    rintro y ⟨hy0, hy1⟩
    obtain ⟨α, β, hα, hβ, hsum, hyeq⟩ := tri_combo_of_mem hy0
    obtain ⟨β', γ, hβ', hγ, hsum', hyeq'⟩ := tri_combo_of_mem hy1
    have hy' : y = X 0 + (α • a + β • b) := by
      rw [hyeq, ha, hb]
      module
    have hy'' : y = X 0 + (β' • b + γ • c) := by
      rw [hyeq', hb, hc]
      module
    have hα0 : α = 0 := by
      have h1 : qdet b (y - X 0) = -α * qdet a b := by
        rw [hy', ha, hb]
        simp [qdet]
        ring
      have h2 : qdet b (y - X 0) = γ * qdet b c := by
        rw [hy'', hb, hc]
        simp [qdet]
        ring
      have h3 : α * qdet a b + γ * qdet b c = 0 := by linarith
      have h4 : α * qdet a b = 0 := by
        have h5 : 0 ≤ γ * qdet b c := mul_nonneg hγ hE
        have h6 : 0 ≤ α * qdet a b := mul_nonneg hα hD
        linarith
      exact (mul_eq_zero.mp h4).resolve_right (ne_of_gt hDpos)
    rw [hα0] at hy'
    rw [segment_eq_image]
    refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
    show (1 - β) • X 0 + β • X 2 = y
    rw [hy', ha, hb]
    module
  · have hD0 : qdet (X 1 - X 0) (X 2 - X 0) = 0 :=
      le_antisymm (le_of_not_gt hDpos) hD
    apply MeasureTheory.measure_mono_null Set.inter_subset_left
    rw [tri_volume, hD0]
    simp

theorem chord_convex_quad_shoelace_volume :
    ∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ k, 0 ≤ (X (k + 1) - X k) 0 * (X (k + 2) - X (k + 1)) 1 -
        (X (k + 1) - X k) 1 * (X (k + 2) - X (k + 1)) 0) →
      MeasureTheory.volume (convexHull ℝ (Set.range X)) =
        ENNReal.ofReal ((∑ k, (X k 0 * X (k + 1) 1 - X k 1 * X (k + 1) 0)) / 2) := by
  intro X hX
  have h0 := hX 0
  have h1 := hX 1
  have h2 := hX 2
  have h3 := hX 3
  have e01 : (0 : Fin 4) + 1 = 1 := by decide
  have e02 : (0 : Fin 4) + 2 = 2 := by decide
  have e11 : (1 : Fin 4) + 1 = 2 := by decide
  have e12 : (1 : Fin 4) + 2 = 3 := by decide
  have e21 : (2 : Fin 4) + 1 = 3 := by decide
  have e22 : (2 : Fin 4) + 2 = 0 := by decide
  have e31 : (3 : Fin 4) + 1 = 0 := by decide
  have e32 : (3 : Fin 4) + 2 = 1 := by decide
  rw [e01, e02] at h0
  rw [e11, e12] at h1
  rw [e21, e22] at h2
  rw [e31, e32] at h3
  have hD : 0 ≤ qdet (X 1 - X 0) (X 2 - X 0) := by
    have h : qdet (X 1 - X 0) (X 2 - X 1) = qdet (X 1 - X 0) (X 2 - X 0) := by
      simp [qdet]
      ring
    rw [← h]
    exact h0
  have hE : 0 ≤ qdet (X 2 - X 0) (X 3 - X 0) := by
    have h : qdet (X 3 - X 2) (X 0 - X 3) = qdet (X 2 - X 0) (X 3 - X 0) := by
      simp [qdet]
      ring
    have h2' : 0 ≤ qdet (X 3 - X 2) (X 0 - X 3) := h2
    rwa [h] at h2'
  have hF : 0 ≤ qdet (X 1 - X 0) (X 3 - X 0) := by
    have h : qdet (X 0 - X 3) (X 1 - X 0) = qdet (X 1 - X 0) (X 3 - X 0) := by
      simp [qdet]
      ring
    have h3' : 0 ≤ qdet (X 0 - X 3) (X 1 - X 0) := h3
    rwa [h] at h3'
  have hG : qdet (X 1 - X 0) (X 3 - X 0) ≤
      qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0) := by
    have h : qdet (X 2 - X 1) (X 3 - X 2) =
        qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0) -
          qdet (X 1 - X 0) (X 3 - X 0) := by
      simp [qdet]
      ring
    have h1' : 0 ≤ qdet (X 2 - X 1) (X 3 - X 2) := h1
    rw [h] at h1'
    linarith
  have hshoe : (∑ k, (X k 0 * X (k + 1) 1 - X k 1 * X (k + 1) 0)) =
      qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0) := by
    rw [Fin.sum_univ_four]
    simp only [e01, e11, e21, e31]
    simp only [qdet, PiLp.sub_apply]
    ring
  rw [hshoe]
  by_cases hDE : qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0) = 0
  · have hD0 : qdet (X 1 - X 0) (X 2 - X 0) = 0 := by linarith
    have hE0 : qdet (X 2 - X 0) (X 3 - X 0) = 0 := by linarith
    have hF0 : qdet (X 1 - X 0) (X 3 - X 0) = 0 := by linarith
    rw [hDE]
    simp only [zero_div, ENNReal.ofReal_zero]
    exact quad_degenerate_volume hD0 hE0 hF0
  · have hDEpos : 0 < qdet (X 1 - X 0) (X 2 - X 0) + qdet (X 2 - X 0) (X 3 - X 0) :=
      lt_of_le_of_ne (by linarith) (Ne.symm hDE)
    have hmeas0 : MeasurableSet
        (convexHull ℝ ({X 0, X 1, X 2} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      apply IsCompact.measurableSet
      apply Set.Finite.isCompact_convexHull
      simp
    have hmeas1 : MeasurableSet
        (convexHull ℝ ({X 0, X 2, X 3} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      apply IsCompact.measurableSet
      apply Set.Finite.isCompact_convexHull
      simp
    rw [quad_union hD hE hF hG hDEpos,
      volume_union_of_inter_null hmeas0 hmeas1 (quad_inter_null hD hE),
      tri_volume, tri_volume, abs_of_nonneg hD, abs_of_nonneg hE,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring

theorem Conjectures.ArxivProblems.ChordConvexQuadShoelaceVolume : (∀ (X : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ k, 0 ≤ (X (k + 1) - X k) 0 * (X (k + 2) - X (k + 1)) 1 -
        (X (k + 1) - X k) 1 * (X (k + 2) - X (k + 1)) 0) →
      MeasureTheory.volume (convexHull ℝ (Set.range X)) =
        ENNReal.ofReal ((∑ k, (X k 0 * X (k + 1) 1 - X k 1 * X (k + 1) 0)) / 2)) :=
  chord_convex_quad_shoelace_volume
