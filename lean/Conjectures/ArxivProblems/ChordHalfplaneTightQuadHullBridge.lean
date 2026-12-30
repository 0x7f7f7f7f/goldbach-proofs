import Mathlib

def chordDet (a b : EuclideanSpace ℝ (Fin 2)) : ℝ := a 0 * b 1 - a 1 * b 0

lemma dself (a : EuclideanSpace ℝ (Fin 2)) : chordDet a a = 0 := by
  simp [chordDet]; ring

lemma danti (a b : EuclideanSpace ℝ (Fin 2)) : chordDet a b = -chordDet b a := by
  simp [chordDet]; ring

lemma dsubr (a b c : EuclideanSpace ℝ (Fin 2)) :
    chordDet a (b - c) = chordDet a b - chordDet a c := by
  simp [chordDet]; ring

lemma dsumr (a b c : EuclideanSpace ℝ (Fin 2)) :
    chordDet a (b + c) = chordDet a b + chordDet a c := by
  simp [chordDet]; ring

lemma dsuml (a b c : EuclideanSpace ℝ (Fin 2)) :
    chordDet (a + b) c = chordDet a c + chordDet b c := by
  simp [chordDet]; ring

lemma dsmulr (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordDet a (t • b) = t * chordDet a b := by
  simp [chordDet]; ring

lemma dsmull (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chordDet (t • a) b = t * chordDet a b := by
  simp [chordDet]; ring

lemma dnegr (a b : EuclideanSpace ℝ (Fin 2)) : chordDet a (-b) = -chordDet a b := by
  simp [chordDet]; ring

lemma dcramer (u v w : EuclideanSpace ℝ (Fin 2)) :
    chordDet v w • u = chordDet u w • v - chordDet u v • w := by
  ext i
  fin_cases i <;> simp [chordDet] <;> ring

lemma dparallel {u v w : EuclideanSpace ℝ (Fin 2)} (huv : chordDet u v ≠ 0)
    (hvw : chordDet v w = 0) : w = (chordDet u w / chordDet u v) • v := by
  have hc := dcramer w u v
  rw [danti w v, hvw] at hc
  simp only [neg_zero, zero_smul, zero_sub, danti w u] at hc
  have hmul : chordDet u v • w = chordDet u w • v := by rw [hc]; module
  ext i
  have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hmul
  simp only [PiLp.smul_apply, smul_eq_mul] at hi
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [huv]
  linarith [hi]

lemma dcone {u : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ k : Fin 4, 0 < chordDet (u k) (u (k + 1)))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ∀ k : Fin 4, 0 ≤ chordDet (u k) v) :
    v = 0 := by
  have h01 : 0 < chordDet (u 0) (u 1) := hu 0
  have h12 : 0 < chordDet (u 1) (u 2) := hu 1
  have h23 : 0 < chordDet (u 2) (u 3) := hu 2
  have h30 : 0 < chordDet (u 3) (u 0) := hu 3
  have hv0 : 0 ≤ chordDet (u 0) v := hv 0
  have hv1 : 0 ≤ chordDet (u 1) v := hv 1
  have hv2 : 0 ≤ chordDet (u 2) v := hv 2
  have hv3 : 0 ≤ chordDet (u 3) v := hv 3
  have hvec_zero : ∀ a b : EuclideanSpace ℝ (Fin 2), chordDet a b ≠ 0 →
      chordDet a v = 0 → chordDet b v = 0 → v = 0 := by
    intro a b hab hav hbv
    have hc := dcramer v a b
    rw [danti v b, danti v a, hav, hbv] at hc
    simp only [neg_zero, zero_smul, sub_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_left hab
  by_cases hs02 : chordDet (u 0) (u 2) ≤ 0
  · have hcomb : chordDet (u 1) (u 2) • u 0 + (-chordDet (u 0) (u 2)) • u 1 +
        chordDet (u 0) (u 1) • u 2 = 0 := by
      rw [dcramer (u 0) (u 1) (u 2)]; module
    have h0 := congr_arg (fun w => chordDet w v) hcomb
    rw [dsuml, dsuml, dsmull, dsmull, dsmull] at h0
    rw [show chordDet (0 : EuclideanSpace ℝ (Fin 2)) v = 0 by simp [chordDet]] at h0
    have h0v : chordDet (u 0) v = 0 := by nlinarith
    have h2v : chordDet (u 2) v = 0 := by nlinarith
    by_cases hs02_eq : chordDet (u 0) (u 2) = 0
    · have hv_eq := dparallel (show chordDet (u 1) (u 0) ≠ 0 by
        rw [danti]; exact neg_ne_zero.mpr (ne_of_gt h01)) h0v
      have h3v := congr_arg (chordDet (u 3)) hv_eq
      rw [dsmulr, danti (u 1) (u 0)] at h3v
      have hmul : chordDet (u 3) v * chordDet (u 0) (u 1) =
          -chordDet (u 1) v * chordDet (u 3) (u 0) := by
        have hne : chordDet (u 0) (u 1) ≠ 0 := ne_of_gt h01
        field_simp at h3v; linarith
      have hd1 : chordDet (u 1) v = 0 := by nlinarith
      rw [hd1, zero_div, zero_smul] at hv_eq; exact hv_eq
    · exact hvec_zero (u 0) (u 2) hs02_eq h0v h2v
  · have hs02_pos : 0 < chordDet (u 0) (u 2) := lt_of_not_ge hs02
    have hcomb : chordDet (u 3) (u 0) • u 2 + chordDet (u 0) (u 2) • u 3 +
        chordDet (u 2) (u 3) • u 0 = 0 := by
      rw [dcramer (u 2) (u 3) (u 0), danti (u 2) (u 0)]; module
    have h0 := congr_arg (fun w => chordDet w v) hcomb
    rw [dsuml, dsuml, dsmull, dsmull, dsmull] at h0
    rw [show chordDet (0 : EuclideanSpace ℝ (Fin 2)) v = 0 by simp [chordDet]] at h0
    exact hvec_zero (u 2) (u 3) (ne_of_gt h23) (by nlinarith) (by nlinarith)

noncomputable def chordInter (P1 u1 P2 u2 : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  P1 + (chordDet (P2 - P1) u2 / chordDet u1 u2) • u1

lemma inter_left {P1 u1 P2 u2 : EuclideanSpace ℝ (Fin 2)} :
    chordDet u1 (chordInter P1 u1 P2 u2 - P1) = 0 := by
  simp [chordInter, dsmulr, dself]

lemma inter_right {P1 u1 P2 u2 : EuclideanSpace ℝ (Fin 2)}
    (h : chordDet u1 u2 ≠ 0) :
    chordDet u2 (chordInter P1 u1 P2 u2 - P2) = 0 := by
  unfold chordInter
  rw [show P1 + (chordDet (P2 - P1) u2 / chordDet u1 u2) • u1 - P2 =
      -(P2 - P1) + (chordDet (P2 - P1) u2 / chordDet u1 u2) • u1 by abel,
    dsumr, dnegr, dsmulr, danti u2 u1, danti u2 (P2 - P1)]
  field_simp [h]; ring

lemma vertices_in {K : Set (EuclideanSpace ℝ (Fin 2))}
    {u P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hPK : ∀ k : Fin 4, P k ∈ K)
    (hSupp : ∀ k : Fin 4, ∀ Y ∈ K, 0 ≤ chordDet (u k) (Y - P k))
    (hu : ∀ k : Fin 4, 0 < chordDet (u k) (u (k + 1))) (k m : Fin 4) :
    0 ≤ chordDet (u m) (chordInter (P k) (u k) (P (k + 1)) (u (k + 1)) - P m) := by
  set X := chordInter (P k) (u k) (P (k + 1)) (u (k + 1)) with hXdef
  have hXl : chordDet (u k) (X - P k) = 0 := inter_left
  have hXr : chordDet (u (k + 1)) (X - P (k + 1)) = 0 :=
    inter_right (ne_of_gt (hu k))
  have hcases : m = k ∨ m = k + 1 ∨ m = k + 2 ∨ m = k + 3 := by
    fin_cases k <;> fin_cases m <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [hXl]
  · rw [hXr]
  · have hpar : chordDet (u (k + 1)) (P (k + 1) - X) = 0 := by
      rw [show P (k + 1) - X = -(X - P (k + 1)) by abel, dnegr, hXr, neg_zero]
    have ht_eq := dparallel (ne_of_gt (hu k)) hpar
    set t := chordDet (u k) (P (k + 1) - X) / chordDet (u k) (u (k + 1)) with htdef
    have ht_nn : 0 ≤ t := div_nonneg (by
      rw [show P (k + 1) - X = (P (k + 1) - P k) - (X - P k) by abel,
        dsubr, hXl, sub_zero]
      exact hSupp k (P (k + 1)) (hPK (k + 1))) (le_of_lt (hu k))
    rw [show X - P (k + 2) = (P (k + 1) - P (k + 2)) - t • u (k + 1) by
        rw [← ht_eq]; abel,
      dsubr, dsmulr, danti (u (k + 2)) (u (k + 1))]
    have h2 : 0 < chordDet (u (k + 1)) (u (k + 2)) := by
      have htmp := hu (k + 1)
      rwa [show (k + 1) + 1 = k + 2 by fin_cases k <;> decide] at htmp
    nlinarith [hSupp (k + 2) (P (k + 1)) (hPK (k + 1)), ht_nn, h2]
  · have hs_eq := dparallel (show chordDet (u (k + 1)) (u k) ≠ 0 by
      rw [danti]; exact neg_ne_zero.mpr (ne_of_gt (hu k))) hXl
    set s := chordDet (u (k + 1)) (X - P k) / chordDet (u (k + 1)) (u k) with hsdef
    have hs_nn : 0 ≤ s := by
      rw [hsdef, danti (u (k + 1)) (u k)]
      have hnum : chordDet (u (k + 1)) (X - P k) ≤ 0 := by
        rw [show X - P k = (X - P (k + 1)) - (P k - P (k + 1)) by abel,
          dsubr, hXr, zero_sub]
        linarith [hSupp (k + 1) (P k) (hPK k)]
      exact div_nonneg_of_nonpos hnum (by linarith [hu k])
    rw [show X - P (k + 3) = (P k - P (k + 3)) + s • u k by rw [← hs_eq]; abel,
      dsumr, dsmulr]
    have h2 : 0 < chordDet (u (k + 3)) (u k) := by
      have htmp := hu (k + 3)
      rwa [show (k + 3) + 1 = k by fin_cases k <;> decide] at htmp
    nlinarith [hSupp (k + 3) (P k) (hPK k), hs_nn, h2]

lemma tri_mem {A B C Y : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < chordDet (B - A) (C - A))
    (h1 : chordDet (Y - A) (B - A) ≤ 0)
    (h2 : chordDet (Y - B) (C - B) ≤ 0)
    (h3 : chordDet (Y - C) (A - C) ≤ 0) :
    Y ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hD : chordDet (B - A) (C - A) ≠ 0 := ne_of_gt h
  have hsum : chordDet (Y - A) (B - A) + chordDet (Y - B) (C - B) +
      chordDet (Y - C) (A - C) = -chordDet (B - A) (C - A) := by
    simp [chordDet]; ring
  set s := -chordDet (Y - C) (A - C) / chordDet (B - A) (C - A) with hsdef
  set t := -chordDet (Y - A) (B - A) / chordDet (B - A) (C - A) with htdef
  have hs : 0 ≤ s := div_nonneg (by linarith) (le_of_lt h)
  have ht : 0 ≤ t := div_nonneg (by linarith) (le_of_lt h)
  have hst : s + t ≤ 1 := by
    have hst_eq : s + t = (-chordDet (Y - C) (A - C) -
        chordDet (Y - A) (B - A)) / chordDet (B - A) (C - A) := by
      rw [hsdef, htdef]; field_simp [hD]; ring
    rw [hst_eq, div_le_one h]
    linarith
  have hYeq : Y = (1 - s - t) • A + s • B + t • C := by
    have hD' : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0 := by
      simpa [chordDet] using hD
    ext i
    fin_cases i <;> simp [hsdef, htdef, chordDet] <;> field_simp [hD'] <;> ring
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
    rw [hYeq, hs0, ht0]
    simpa using hA
  · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have hBC := hconv hB hC (div_nonneg hs (le_of_lt hpos))
      (div_nonneg ht (le_of_lt hpos)) (by field_simp [ne_of_gt hpos])
    have hmem := hconv hA hBC (by linarith : 0 ≤ 1 - (s + t)) (le_of_lt hpos)
      (by ring)
    rw [hYeq]
    convert hmem using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ s (ne_of_gt hpos),
      mul_div_cancel₀ t (ne_of_gt hpos)]
    module

lemma seg_mem {u : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {A B Y : EuclideanSpace ℝ (Fin 2)} {La Lb : ℝ}
    (hAB : B - A = La • u 2) (hrel : La • u 2 + Lb • u 0 = 0)
    (hLa : 0 < La) (hLb_nn : 0 ≤ Lb)
    (hu12 : 0 < chordDet (u 1) (u 2)) (hu23 : 0 < chordDet (u 2) (u 3))
    (hY0 : 0 ≤ chordDet (u 0) (Y - A)) (hY1 : 0 ≤ chordDet (u 1) (Y - A))
    (hY2 : 0 ≤ chordDet (u 2) (Y - A)) (hY3 : 0 ≤ chordDet (u 3) (Y - B)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Y = (1 - t) • A + t • B := by
  have hLb : 0 < Lb := by
    by_contra hle
    have h0 : Lb = 0 := le_antisymm (le_of_not_gt hle) hLb_nn
    rw [h0] at hrel
    have hrel' : La • u 2 = 0 := by simpa using hrel
    have hu2 : u 2 = 0 := (smul_eq_zero.mp hrel').resolve_left (ne_of_gt hLa)
    rw [hu2] at hu12; simp [chordDet] at hu12
  have hpar : chordDet (u 2) (Y - A) = 0 := by
    have h0 := congr_arg (fun w => chordDet w (Y - A)) hrel
    rw [dsuml, dsmull, dsmull] at h0
    rw [show chordDet (0 : EuclideanSpace ℝ (Fin 2)) (Y - A) = 0 by
      simp [chordDet]] at h0
    nlinarith
  have hYs := dparallel (ne_of_gt hu12) hpar
  set s := chordDet (u 1) (Y - A) / chordDet (u 1) (u 2) with hsdef
  have hs0 : 0 ≤ s := div_nonneg hY1 (le_of_lt hu12)
  have hs1 : s ≤ La := by
    have hsub : Y - B = (s - La) • u 2 := by
      calc Y - B = (Y - A) - (B - A) := by abel
        _ = s • u 2 - La • u 2 := by rw [hYs, hAB]
        _ = (s - La) • u 2 := by module
    rw [hsub, dsmulr, danti (u 3) (u 2)] at hY3
    nlinarith
  refine ⟨s / La, div_nonneg hs0 (le_of_lt hLa), (div_le_one hLa).mpr hs1, ?_⟩
  have ht : (s / La) • (B - A) = Y - A := by
    rw [hAB, smul_smul, div_mul_cancel₀ s (ne_of_gt hLa), hYs]
  calc Y = A + (Y - A) := by abel
    _ = A + (s / La) • (B - A) := by rw [← ht]
    _ = (1 - s / La) • A + (s / La) • B := by module

theorem chord_halfplane_tight_quad_hull_bridge :
    ∀ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (u P : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ k, P k ∈ convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2)))) →
      (∀ k, ∀ Y ∈ convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ u k 0 * (Y - P k) 1 - u k 1 * (Y - P k) 0) →
      (∀ k, 0 < u k 0 * u (k + 1) 1 - u k 1 * u (k + 1) 0) →
      ∃ (n : Fin 4 → EuclideanSpace ℝ (Fin 2)) (b : Fin 4 → ℝ)
        (X : Fin 4 → EuclideanSpace ℝ (Fin 2)),
        (∀ k, n k ≠ 0) ∧
        (∀ k, inner ℝ (n k) (u k) = 0) ∧
        convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b k} ∧
        (∀ k, ∃ Y ∈ convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))),
          inner ℝ (n k) Y = b k) ∧
        {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b k} =
          convexHull ℝ (Set.range X) ∧
        (∀ b' : Fin 4 → ℝ, (∀ k, b k ≤ b' k) →
          MeasureTheory.volume
              {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b k} ≤
            MeasureTheory.volume
              {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b' k}) ∧
        MeasureTheory.volume
            {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b k} ≠ ⊤ := by
  intro S u P hP hSupp0 hu0
  have hSupp : ∀ k, ∀ Y ∈ convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ chordDet (u k) (Y - P k) := fun k Y hY => hSupp0 k Y hY
  have hu : ∀ k, 0 < chordDet (u k) (u (k + 1)) := fun k => hu0 k
  set X : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun k => chordInter (P k) (u k) (P (k + 1)) (u (k + 1)) with hXdef
  have hXl : ∀ k : Fin 4, chordDet (u k) (X k - P k) = 0 := fun _ => inter_left
  have hXr : ∀ k : Fin 4, chordDet (u (k + 1)) (X k - P (k + 1)) = 0 :=
    fun k => inter_right (ne_of_gt (hu k))
  have hXin : ∀ m k : Fin 4, 0 ≤ chordDet (u k) (X m - P k) :=
    fun m k => vertices_in hP hSupp hu m k
  set L : Fin 4 → ℝ :=
    fun k => chordDet (u k) (X (k + 1) - X k) / chordDet (u k) (u (k + 1)) with hLdef
  have hL_nn : ∀ k : Fin 4, 0 ≤ L k := fun k => div_nonneg (by
    rw [show X (k + 1) - X k = (X (k + 1) - P k) - (X k - P k) by abel,
      dsubr, hXl k, sub_zero]
    exact hXin (k + 1) k) (le_of_lt (hu k))
  have hEdge : ∀ k : Fin 4, X (k + 1) - X k = L k • u (k + 1) := fun k =>
    dparallel (ne_of_gt (hu k)) (by
      rw [show X (k + 1) - X k = (X (k + 1) - P (k + 1)) - (X k - P (k + 1)) by abel,
        dsubr, hXl (k + 1), hXr k, sub_zero])
  have hE0 : X 1 - X 0 = L 0 • u 1 := hEdge 0
  have hE1 : X 2 - X 1 = L 1 • u 2 := hEdge 1
  have hE2 : X 3 - X 2 = L 2 • u 3 := hEdge 2
  have hE3 : X 0 - X 3 = L 3 • u 0 := hEdge 3
  have hu01 : 0 < chordDet (u 0) (u 1) := hu 0
  have hu12 : 0 < chordDet (u 1) (u 2) := hu 1
  have hu23 : 0 < chordDet (u 2) (u 3) := hu 2
  have hu30 : 0 < chordDet (u 3) (u 0) := hu 3
  have ha_eq : chordDet (X 1 - X 0) (X 2 - X 0) =
      L 0 * L 1 * chordDet (u 1) (u 2) := by
    rw [show X 2 - X 0 = (X 1 - X 0) + (X 2 - X 1) by abel, dsumr, dself,
      zero_add, hE0, hE1, dsmull, dsmulr]; ring
  have hb_eq : chordDet (X 2 - X 0) (X 3 - X 0) =
      L 2 * L 3 * chordDet (u 3) (u 0) := by
    rw [show chordDet (X 2 - X 0) (X 3 - X 0) =
        chordDet (X 3 - X 2) (X 0 - X 3) by simp [chordDet]; ring,
      hE2, hE3, dsmull, dsmulr]; ring
  have ha_nn : 0 ≤ chordDet (X 1 - X 0) (X 2 - X 0) := by
    rw [ha_eq]; exact mul_nonneg (mul_nonneg (hL_nn 0) (hL_nn 1)) (le_of_lt hu12)
  have hb_nn : 0 ≤ chordDet (X 2 - X 0) (X 3 - X 0) := by
    rw [hb_eq]; exact mul_nonneg (mul_nonneg (hL_nn 2) (hL_nn 3)) (le_of_lt hu30)
  have hHalf : ∀ Y : EuclideanSpace ℝ (Fin 2),
      (∀ k : Fin 4, 0 ≤ chordDet (u k) (Y - P k)) →
      Y ∈ convexHull ℝ (Set.range X) := by
    intro Y hY
    have hYl : ∀ k : Fin 4, 0 ≤ chordDet (u k) (Y - X k) := fun k => by
      rw [show Y - X k = (Y - P k) - (X k - P k) by abel, dsubr, hXl k, sub_zero]
      exact hY k
    have hYr : ∀ k : Fin 4, 0 ≤ chordDet (u (k + 1)) (Y - X k) := fun k => by
      rw [show Y - X k = (Y - P (k + 1)) - (X k - P (k + 1)) by abel,
        dsubr, hXr k, sub_zero]
      exact hY (k + 1)
    have hYr0 : 0 ≤ chordDet (u 1) (Y - X 0) := hYr 0
    have hYr1 : 0 ≤ chordDet (u 2) (Y - X 1) := hYr 1
    have hYr2 : 0 ≤ chordDet (u 3) (Y - X 2) := hYr 2
    have hYr3 : 0 ≤ chordDet (u 0) (Y - X 3) := hYr 3
    have htriA : 0 < chordDet (X 1 - X 0) (X 2 - X 0) →
        chordDet (X 2 - X 0) (Y - X 0) ≤ 0 →
        Y ∈ convexHull ℝ ({X 0, X 1, X 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hpos hdiag
      refine tri_mem hpos ?_ ?_ ?_
      · rw [danti, hE0, dsmull]; nlinarith [hL_nn 0, hYr0]
      · rw [danti, hE1, dsmull]; nlinarith [hL_nn 1, hYr1]
      · rw [show chordDet (Y - X 2) (X 0 - X 2) =
            chordDet (X 2 - X 0) (Y - X 0) by simp [chordDet]; ring]
        exact hdiag
    have htriB : 0 < chordDet (X 2 - X 0) (X 3 - X 0) →
        0 ≤ chordDet (X 2 - X 0) (Y - X 0) →
        Y ∈ convexHull ℝ ({X 0, X 2, X 3} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hpos hdiag
      refine tri_mem hpos ?_ ?_ ?_
      · rw [danti]; linarith
      · rw [danti, hE2, dsmull]; nlinarith [hL_nn 2, hYr2]
      · rw [danti, hE3, dsmull]; nlinarith [hL_nn 3, hYr3]
    have hA_sub : convexHull ℝ ({X 0, X 1, X 2} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (Set.range X) :=
      convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
    have hB_sub : convexHull ℝ ({X 0, X 2, X 3} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (Set.range X) :=
      convexHull_mono (by rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)
    have hdiag_ge : chordDet (X 1 - X 0) (X 2 - X 0) = 0 →
        0 ≤ chordDet (X 2 - X 0) (Y - X 0) := by
      intro ha0; rw [ha_eq] at ha0
      rcases mul_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_right (ne_of_gt hu12))
        with h0 | h1
      · have hX1 : X 1 = X 0 := sub_eq_zero.mp (by rw [hE0, h0, zero_smul])
        rw [← hX1, hE1, dsmull]; exact mul_nonneg (hL_nn 1) hYr1
      · have hX2 : X 2 = X 1 := sub_eq_zero.mp (by rw [hE1, h1, zero_smul])
        rw [hX2, hE0, dsmull]; exact mul_nonneg (hL_nn 0) hYr0
    have hdiag_le : chordDet (X 2 - X 0) (X 3 - X 0) = 0 →
        chordDet (X 2 - X 0) (Y - X 0) ≤ 0 := by
      intro hb0; rw [hb_eq] at hb0
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right (ne_of_gt hu30))
        with h2 | h3
      · have hX3 : X 3 = X 2 := sub_eq_zero.mp (by rw [hE2, h2, zero_smul])
        rw [show chordDet (X 2 - X 0) (Y - X 0) =
            -chordDet (X 0 - X 3) (Y - X 3) by
            rw [hX3]; simp [chordDet]; ring, hE3, dsmull]
        nlinarith [hL_nn 3, hYr3]
      · have hX0 : X 0 = X 3 := sub_eq_zero.mp (by rw [hE3, h3, zero_smul])
        rw [show chordDet (X 2 - X 0) (Y - X 0) =
            -chordDet (X 3 - X 2) (Y - X 2) by
            rw [hX0]; simp [chordDet]; ring, hE2, dsmull]
        nlinarith [hL_nn 2, hYr2]
    rcases lt_or_eq_of_le ha_nn with ha_pos | ha_zero
    · rcases lt_or_eq_of_le hb_nn with hb_pos | hb_zero
      · rcases le_total (chordDet (X 2 - X 0) (Y - X 0)) 0 with hle | hge
        · exact hA_sub (htriA ha_pos hle)
        · exact hB_sub (htriB hb_pos hge)
      · exact hA_sub (htriA ha_pos (hdiag_le hb_zero.symm))
    · rcases lt_or_eq_of_le hb_nn with hb_pos | hb_zero
      · exact hB_sub (htriB hb_pos (hdiag_ge ha_zero.symm))
      · have hall_eq : X 0 = X 1 ∧ X 1 = X 2 ∧ X 2 = X 3 →
            Y ∈ convexHull ℝ (Set.range X) := by
          rintro ⟨h01, h12, h23⟩
          have hv : ∀ k : Fin 4, 0 ≤ chordDet (u k) (Y - X 0) := fun k => by
            have hXk : X k = X 0 := by
              fin_cases k
              · rfl
              · exact h01.symm
              · exact h12.symm.trans h01.symm
              · exact h23.symm.trans (h12.symm.trans h01.symm)
            rw [← hXk]; exact hYl k
          rw [sub_eq_zero.mp (dcone hu hv)]
          exact subset_convexHull ℝ _ ⟨0, rfl⟩
        have hsumL : L 0 • u 1 + L 1 • u 2 + L 2 • u 3 + L 3 • u 0 = 0 := by
          rw [← hE0, ← hE1, ← hE2, ← hE3]; abel
        have h01 : L 0 = 0 ∨ L 1 = 0 :=
          mul_eq_zero.mp ((mul_eq_zero.mp (ha_eq ▸ ha_zero.symm)).resolve_right
            (ne_of_gt hu12))
        have h23 : L 2 = 0 ∨ L 3 = 0 :=
          mul_eq_zero.mp ((mul_eq_zero.mp (hb_eq ▸ hb_zero.symm)).resolve_right
            (ne_of_gt hu30))
        rcases h01 with hL0 | hL1 <;> rcases h23 with hL2 | hL3
        · have hX10 : X 1 = X 0 := sub_eq_zero.mp (by rw [hE0, hL0, zero_smul])
          have hX32 : X 3 = X 2 := sub_eq_zero.mp (by rw [hE2, hL2, zero_smul])
          by_cases hL1_0 : L 1 = 0
          · exact hall_eq ⟨hX10.symm,
              (sub_eq_zero.mp (by rw [hE1, hL1_0, zero_smul])).symm, hX32.symm⟩
          · rcases seg_mem (u := u) (by rw [← hX10]; exact hE1)
              (by rw [hL0, hL2, zero_smul, zero_smul] at hsumL
                  simpa using hsumL)
              (lt_of_le_of_ne (hL_nn 1) (Ne.symm hL1_0)) (hL_nn 3) hu12 hu23
              (hYl 0) hYr0 (by rw [← hX10]; exact hYr1) hYr2 with ⟨t, ht0, ht1, rfl⟩
            have hX0m : X 0 ∈ convexHull ℝ (Set.range X) :=
              subset_convexHull ℝ _ ⟨0, rfl⟩
            have hX2m : X 2 ∈ convexHull ℝ (Set.range X) :=
              subset_convexHull ℝ _ ⟨2, rfl⟩
            exact convex_convexHull ℝ _ hX0m hX2m (by linarith) ht0 (by ring)
        · have hrel : L 1 • u 2 + L 2 • u 3 = 0 := by
            rw [hL0, hL3, zero_smul, zero_smul] at hsumL
            simpa using hsumL
          have hL2_0 : L 2 = 0 := by
            have h0 := congr_arg (chordDet (u 2)) hrel
            rw [dsumr, dsmulr, dself, mul_zero, zero_add, dsmulr] at h0
            rw [show chordDet (u 2) (0 : EuclideanSpace ℝ (Fin 2)) = 0 by
              simp [chordDet]] at h0
            exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hu23)
          have hL1_0 : L 1 = 0 := by
            rw [hL2_0] at hrel
            have hrel' : L 1 • u 2 = 0 := by simpa using hrel
            by_contra hne
            have hu2 : u 2 = 0 := (smul_eq_zero.mp hrel').resolve_left hne
            rw [hu2] at hu12; simp [chordDet] at hu12
          exact hall_eq ⟨(sub_eq_zero.mp (by rw [hE0, hL0, zero_smul])).symm,
            (sub_eq_zero.mp (by rw [hE1, hL1_0, zero_smul])).symm,
            (sub_eq_zero.mp (by rw [hE2, hL2_0, zero_smul])).symm⟩
        · have hrel : L 0 • u 1 + L 3 • u 0 = 0 := by
            rw [hL1, hL2, zero_smul, zero_smul] at hsumL
            simpa using hsumL
          have hL0_0 : L 0 = 0 := by
            have h0 := congr_arg (chordDet (u 0)) hrel
            rw [dsumr, dsmulr, dsmulr, dself, mul_zero] at h0
            rw [show chordDet (u 0) (0 : EuclideanSpace ℝ (Fin 2)) = 0 by
              simp [chordDet]] at h0
            have h0' : L 0 * chordDet (u 0) (u 1) = 0 := by simpa using h0
            exact (mul_eq_zero.mp h0').resolve_right (ne_of_gt hu01)
          have hL3_0 : L 3 = 0 := by
            rw [hL0_0] at hrel
            have hrel' : L 3 • u 0 = 0 := by simpa using hrel
            by_contra hne
            have hu0v : u 0 = 0 := (smul_eq_zero.mp hrel').resolve_left hne
            rw [hu0v] at hu01; simp [chordDet] at hu01
          exact hall_eq ⟨(sub_eq_zero.mp (by rw [hE0, hL0_0, zero_smul])).symm,
            (sub_eq_zero.mp (by rw [hE1, hL1, zero_smul])).symm,
            (sub_eq_zero.mp (by rw [hE2, hL2, zero_smul])).symm⟩
        · have hX21 : X 2 = X 1 := sub_eq_zero.mp (by rw [hE1, hL1, zero_smul])
          have hX03 : X 0 = X 3 := sub_eq_zero.mp (by rw [hE3, hL3, zero_smul])
          by_cases hL0_0 : L 0 = 0
          · have hX10 : X 1 = X 0 := sub_eq_zero.mp (by rw [hE0, hL0_0, zero_smul])
            exact hall_eq ⟨hX10.symm, hX21.symm, by rw [hX21, hX10, hX03]⟩
          · set u' : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![u 3, u 0, u 1, u 2] with hu'def
            rcases seg_mem (u := u') hE0
              (by rw [hL1, hL3, zero_smul, zero_smul] at hsumL
                  simpa [hu'def] using hsumL)
              (lt_of_le_of_ne (hL_nn 0) (Ne.symm hL0_0)) (hL_nn 2) hu01 hu12
              (by rw [hX03]; exact hYl 3) (hYl 0) hYr0 hYr1 with ⟨t, ht0, ht1, rfl⟩
            have hX0m : X 0 ∈ convexHull ℝ (Set.range X) :=
              subset_convexHull ℝ _ ⟨0, rfl⟩
            have hX1m : X 1 ∈ convexHull ℝ (Set.range X) :=
              subset_convexHull ℝ _ ⟨1, rfl⟩
            exact convex_convexHull ℝ _ hX0m hX1m (by linarith) ht0 (by ring)
  have hQeq : {x : EuclideanSpace ℝ (Fin 2) | ∀ k,
        inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) x ≤
          inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2))
            (P k)} =
      convexHull ℝ (Set.range X) := by
    apply Set.Subset.antisymm
    · intro Y hY
      apply hHalf
      intro k
      have hk := hY k
      have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
          inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) x =
            -chordDet (u k) x := by
        intro x
        simp [PiLp.inner_apply, Fin.sum_univ_two, chordDet]
        ring
      rw [hinner Y, hinner (P k)] at hk
      rw [dsubr]
      linarith
    · apply convexHull_min
      · rintro _ ⟨m, rfl⟩ k
        have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
            inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) x =
              -chordDet (u k) x := by
          intro x
          simp [PiLp.inner_apply, Fin.sum_univ_two, chordDet]
          ring
        rw [hinner (X m), hinner (P k)]
        have hge := hXin m k
        rw [dsubr] at hge
        linarith
      · intro x hx y hy a b ha hb hab k
        have hxk := hx k
        have hyk := hy k
        have hlin : inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2))
            (a • x + b • y) =
            a * inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) x +
              b * inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) y := by
          have hmap := map_add (innerSL ℝ (WithLp.toLp 2 ![u k 1, -u k 0] :
              EuclideanSpace ℝ (Fin 2))) (a • x) (b • y)
          simp only [map_smul, smul_eq_mul] at hmap
          simpa using hmap
        rw [hlin]
        calc a * inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) x +
              b * inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) y
            ≤ a * inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) (P k) +
              b * inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) (P k) := by
              gcongr
          _ = inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) (P k) := by
              linear_combination
                inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) (P k) * hab
  refine ⟨fun k => WithLp.toLp 2 ![u k 1, -u k 0],
    fun k => inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) (P k), X,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hc0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hk
    have hc1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hk
    simp only [PiLp.zero_apply] at hc0 hc1
    simp at hc0
    simp at hc1
    have hdet : chordDet (u k) (u (k + 1)) = 0 := by
      simp [chordDet, hc0, hc1]
    linarith [hu k]
  · intro k
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · intro Y hY k
    show inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) Y ≤
      inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) (P k)
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
        inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) x =
          -chordDet (u k) x := by
      intro x
      simp [PiLp.inner_apply, Fin.sum_univ_two, chordDet]
      ring
    rw [hinner Y, hinner (P k)]
    have hge := hSupp k Y hY
    rw [dsubr] at hge
    linarith
  · intro k
    exact ⟨P k, hP k, rfl⟩
  · exact hQeq
  · intro b' hb'
    apply MeasureTheory.measure_mono
    intro Y hY k
    exact le_trans (hY k) (hb' k)
  · have hcompact : IsCompact (convexHull ℝ (Set.range X)) :=
      (Set.finite_range X).isCompact_convexHull (𝕜 := ℝ)
    show MeasureTheory.volume {x : EuclideanSpace ℝ (Fin 2) | ∀ k,
        inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2)) x ≤
          inner ℝ (WithLp.toLp 2 ![u k 1, -u k 0] : EuclideanSpace ℝ (Fin 2))
            (P k)} ≠ ⊤
    rw [hQeq]
    exact hcompact.measure_lt_top.ne

theorem Conjectures.ArxivProblems.ChordHalfplaneTightQuadHullBridge :
    (∀ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (u P : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ k, P k ∈ convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2)))) →
      (∀ k, ∀ Y ∈ convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ u k 0 * (Y - P k) 1 - u k 1 * (Y - P k) 0) →
      (∀ k, 0 < u k 0 * u (k + 1) 1 - u k 1 * u (k + 1) 0) →
      ∃ (n : Fin 4 → EuclideanSpace ℝ (Fin 2)) (b : Fin 4 → ℝ)
        (X : Fin 4 → EuclideanSpace ℝ (Fin 2)),
        (∀ k, n k ≠ 0) ∧
        (∀ k, inner ℝ (n k) (u k) = 0) ∧
        convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b k} ∧
        (∀ k, ∃ Y ∈ convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))),
          inner ℝ (n k) Y = b k) ∧
        {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b k} =
          convexHull ℝ (Set.range X) ∧
        (∀ b' : Fin 4 → ℝ, (∀ k, b k ≤ b' k) →
          MeasureTheory.volume
              {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b k} ≤
            MeasureTheory.volume
              {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b' k}) ∧
        MeasureTheory.volume
            {x : EuclideanSpace ℝ (Fin 2) | ∀ k, inner ℝ (n k) x ≤ b k} ≠ ⊤) :=
  chord_halfplane_tight_quad_hull_bridge
