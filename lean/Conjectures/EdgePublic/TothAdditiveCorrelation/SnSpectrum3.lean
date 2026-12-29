import Conjectures.EdgePublic.TothAdditiveCorrelation.SnSpectrum2

namespace TothAddCorrProof
noncomputable section
open scoped Classical

lemma ss_mulDeltaLR_Z_w6_eq_Rseq (n : ℕ) :
    ss_mulDeltaL (ss_mulDeltaR (ss_toT6 (ss_Z ss_w6 n))) = ss_Rseq n := by
  suffices h : (fun m => ss_mulDeltaL (ss_mulDeltaR (ss_toT6 (ss_Z ss_w6 m)))) = ss_Rseq by
    exact congr_fun h n
  apply ss_conv6_unique ss_Dseq_zero
  funext m
  have hlhs : ss_conv6 ss_Dseq (fun k => ss_mulDeltaL (ss_mulDeltaR (ss_toT6 (ss_Z ss_w6 k)))) m =
      ss_mulDeltaL (ss_mulDeltaR (ss_toT6 (ss_Nseq m))) := by
    simp only [ss_conv6, ss_act6_mulDeltaL, ss_act6_mulDeltaR, ← ss_mulDeltaL_sum, ← ss_mulDeltaR_sum]
    change ss_mulDeltaL (ss_mulDeltaR (ss_conv6 ss_Dseq (fun k => ss_toT6 (ss_Z ss_w6 k)) m)) = _
    rw [ss_conv6_toT6, ss_conv_Dseq_Z_w6]
  rw [hlhs]
  apply ss_actL_P_injective
  apply ss_actR_P_injective
  have hlhs2 : ss_actR ss_P_poly (ss_actL ss_P_poly (ss_mulDeltaL (ss_mulDeltaR (ss_toT6 (ss_Nseq m))))) =
      ss_toT6 ((ss_x1 - ss_x2) * (ss_u1 - ss_u2) * ss_Nseq m) := by
    have hL : ss_actL ss_P_poly (ss_mulDeltaL (ss_mulDeltaR (ss_toT6 (ss_Nseq m)))) =
        ss_actL (ss_X0 - ss_X1) (ss_mulDeltaR (ss_toT6 (ss_Nseq m))) := by
      ext t1 t2; exact congr_fun (ss_act_P_mulDelta _) t1
    rw [hL, ← ss_act6_embedL, ss_act6_mulDeltaR, ← ss_act6_embedR]
    have hR : ss_act6 (ss_embedR ss_P_poly) (ss_mulDeltaR (ss_act6 (ss_embedL (ss_X0 - ss_X1)) (ss_toT6 (ss_Nseq m)))) =
        ss_act6 (ss_embedR (ss_X0 - ss_X1)) (ss_act6 (ss_embedL (ss_X0 - ss_X1)) (ss_toT6 (ss_Nseq m))) := by
      rw [ss_act6_embedR, ss_act6_embedR]
      ext t1 t2; exact congr_fun (ss_act_P_mulDelta _) t2
    rw [hR, ss_act6_toT6, ss_act6_toT6]
    congr 1
    rw [map_sub, map_sub, ss_embedL_X.1, ss_embedL_X.2.1, ss_embedR_X.1, ss_embedR_X.2.1,
      ← mul_assoc, mul_comm (ss_u1 - ss_u2)]
  have hactRseq : ∀ k : ℕ, ss_actR ss_P_poly (ss_actL ss_P_poly (ss_Rseq k)) =
      ss_toT6 ((ss_x1 - ss_y) * (ss_x2 - ss_y) * ((ss_u1 - ss_v) * (ss_u2 - ss_v)) * ss_T12_poly k +
        (ss_x1 - ss_y) * (ss_u1 - ss_v) * ss_geomSeq (ss_x1 * ss_u1) k -
        (ss_x1 - ss_y) * (ss_u2 - ss_v) * ss_geomSeq (ss_x1 * ss_u2) k -
        (ss_x2 - ss_y) * (ss_u1 - ss_v) * ss_geomSeq (ss_x2 * ss_u1) k +
        (ss_x2 - ss_y) * (ss_u2 - ss_v) * ss_geomSeq (ss_x2 * ss_u2) k) := by
    intro k
    have hL_add : ∀ W₁ W₂ : ss_T6, ss_actL ss_P_poly (W₁ + W₂) = ss_actL ss_P_poly W₁ + ss_actL ss_P_poly W₂ := by
      intro W₁ W₂; ext t1 t2; exact congr_fun (ss_act_map_add ss_P_poly _ _) t1
    have hL_sub : ∀ W₁ W₂ : ss_T6, ss_actL ss_P_poly (W₁ - W₂) = ss_actL ss_P_poly W₁ - ss_actL ss_P_poly W₂ := by
      intro W₁ W₂; ext t1 t2; exact congr_fun (ss_act_map_sub ss_P_poly _ _) t1
    have hR_add : ∀ W₁ W₂ : ss_T6, ss_actR ss_P_poly (W₁ + W₂) = ss_actR ss_P_poly W₁ + ss_actR ss_P_poly W₂ := by
      intro W₁ W₂; ext t1 t2; exact congr_fun (ss_act_map_add ss_P_poly _ _) t2
    have hR_sub : ∀ W₁ W₂ : ss_T6, ss_actR ss_P_poly (W₁ - W₂) = ss_actR ss_P_poly W₁ - ss_actR ss_P_poly W₂ := by
      intro W₁ W₂; ext t1 t2; exact congr_fun (ss_act_map_sub ss_P_poly _ _) t2
    have hL_div2 : ∀ W : ss_T6, ss_actL ss_P_poly (ss_divL2 W) = ss_actL (ss_X0 - ss_X2) W := by
      intro W; ext t1 t2
      simp only [ss_actL, ss_divL2, ss_P_poly, ss_act_mul, ss_act_X1_sub_X2_div2]
    have hL_div1 : ∀ W : ss_T6, ss_actL ss_P_poly (ss_divL1 W) = ss_actL (ss_X1 - ss_X2) W := by
      intro W; ext t1 t2
      simp only [ss_actL, ss_divL1, ss_P_poly, mul_comm (ss_X0 - ss_X2), ss_act_mul, ss_act_X0_sub_X2_div1]
    have hR_div2 : ∀ W : ss_T6, ss_actR ss_P_poly (ss_divR2 W) = ss_actR (ss_X0 - ss_X2) W := by
      intro W; ext t1 t2
      simp only [ss_actR, ss_divR2, ss_P_poly, ss_act_mul, ss_act_X1_sub_X2_div2]
    have hR_div1 : ∀ W : ss_T6, ss_actR ss_P_poly (ss_divR1 W) = ss_actR (ss_X1 - ss_X2) W := by
      intro W; ext t1 t2
      simp only [ss_actR, ss_divR1, ss_P_poly, mul_comm (ss_X0 - ss_X2), ss_act_mul, ss_act_X0_sub_X2_div1]
    have hLR_comm : ∀ (Q : ss_P3) (W : ss_T6), ss_actL Q (ss_divR2 W) = ss_divR2 (ss_actL Q W) := by
      intro Q W; ext ⟨a, b, d⟩ ⟨a', b', d'⟩
      simp only [ss_actL, ss_divR2, ss_act, ss_div2, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
    have hLR_comm1 : ∀ (Q : ss_P3) (W : ss_T6), ss_actL Q (ss_divR1 W) = ss_divR1 (ss_actL Q W) := by
      intro Q W; ext ⟨a, b, d⟩ ⟨a', b', d'⟩
      simp only [ss_actL, ss_divR1, ss_act, ss_div1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
    have hP_L : ss_embedL ss_P_poly = (ss_x1 - ss_y) * (ss_x2 - ss_y) := by
      rw [ss_P_poly, map_mul, map_sub, map_sub, ss_embedL_X.1, ss_embedL_X.2.1, ss_embedL_X.2.2]
    have hP_R : ss_embedR ss_P_poly = (ss_u1 - ss_v) * (ss_u2 - ss_v) := by
      rw [ss_P_poly, map_mul, map_sub, map_sub, ss_embedR_X.1, ss_embedR_X.2.1, ss_embedR_X.2.2]
    have hL0 : ss_embedL (ss_X0 - ss_X2) = ss_x1 - ss_y := by
      rw [map_sub, ss_embedL_X.1, ss_embedL_X.2.2]
    have hL1 : ss_embedL (ss_X1 - ss_X2) = ss_x2 - ss_y := by
      rw [map_sub, ss_embedL_X.2.1, ss_embedL_X.2.2]
    have hR0 : ss_embedR (ss_X0 - ss_X2) = ss_u1 - ss_v := by
      rw [map_sub, ss_embedR_X.1, ss_embedR_X.2.2]
    have hR1 : ss_embedR (ss_X1 - ss_X2) = ss_u2 - ss_v := by
      rw [map_sub, ss_embedR_X.2.1, ss_embedR_X.2.2]
    simp only [ss_Rseq, hL_add, hL_sub, hR_add, hR_sub, hL_div1, hL_div2, hLR_comm, hLR_comm1,
      hR_div1, hR_div2]
    simp only [← ss_act6_embedL, ← ss_act6_embedR, ss_act6_toT6, ← ss_toT6_add, ← ss_toT6_sub]
    rw [hP_L, hP_R, hL0, hL1, hR0, hR1]
    simp only [ss_geomSeq]
    apply congr_arg ss_toT6
    have hring : ∀ {R : Type} [CommRing R] (A B C D E F G H I J K : R),
        B * (A * G) + E * (C * H) - F * (C * I) - E * (D * J) + F * (D * K) =
        A * B * G + C * E * H - C * F * I - D * E * J + D * F * K := by
      intro R _ A B C D E F G H I J K; ring
    exact hring (R := ss_P6) _ _ _ _ _ _ _ _ _ _ _
  rw [hlhs2, ← ss_act6_embedL, ← ss_act6_embedR, ss_act6_conv6, ss_act6_conv6]
  simp only [ss_act6_embedL, ss_act6_embedR, hactRseq, ss_conv6_toT6]
  exact congr_arg ss_toT6 (ss_super_cauchy_poly_eq m).symm

lemma ss_div1_toT6_eq_zero_of_zero_deg0 (P : ss_P6)
    (hP : ∀ m ∈ P.support, m 0 = 0) (a b d a' b' d' : ℕ) :
    ss_divL1 (ss_toT6 P) ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') = 0 := by
  simp only [ss_divL1, ss_div1]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [ss_toT6]
  split_ifs with hnn
  · by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mpr hne
    have h0 := hP _ hmem
    simp at h0; omega
  · rfl

lemma ss_div2_toT6_eq_zero_of_zero_deg1 (P : ss_P6)
    (hP : ∀ m ∈ P.support, m 1 = 0) (a b d a' b' d' : ℕ) :
    ss_divL2 (ss_toT6 P) ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') = 0 := by
  simp only [ss_divL2, ss_div2]
  refine Finset.sum_eq_zero fun q _ => ?_
  simp only [ss_toT6]
  split_ifs with hnn
  · by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mpr hne
    have h1 := hP _ hmem
    simp at h1; omega
  · rfl

lemma ss_divR_divL_comm (W : ss_T6) :
    (∀ t1 t2, ss_divL2 (ss_divR2 W) t1 t2 = ss_divR2 (ss_divL2 W) t1 t2) ∧
    (∀ t1 t2, ss_divL2 (ss_divR1 W) t1 t2 = ss_divR1 (ss_divL2 W) t1 t2) ∧
    (∀ t1 t2, ss_divL1 (ss_divR2 W) t1 t2 = ss_divR2 (ss_divL1 W) t1 t2) ∧
    (∀ t1 t2, ss_divL1 (ss_divR1 W) t1 t2 = ss_divR1 (ss_divL1 W) t1 t2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro ⟨a, b, d⟩ ⟨a', b', d'⟩; simp [ss_divL1, ss_divL2, ss_divR1, ss_divR2, ss_div1, ss_div2]; exact Finset.sum_comm)

lemma ss_toT6_pows (p0 p1 p2 p3 p4 p5 a b d a' b' d' : ℕ) :
    ss_toT6 (ss_x1 ^ p0 * ss_x2 ^ p1 * ss_y ^ p2 * ss_u1 ^ p3 * ss_u2 ^ p4 * ss_v ^ p5)
      ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') =
      if a = p0 ∧ b = p1 ∧ d = p2 ∧ a' = p3 ∧ b' = p4 ∧ d' = p5 then 1 else 0 := by
  let e : Fin 6 →₀ ℕ := Finsupp.single 0 p0 + Finsupp.single 1 p1 + Finsupp.single 2 p2 +
    Finsupp.single 3 p3 + Finsupp.single 4 p4 + Finsupp.single 5 p5
  have hmon : ss_x1 ^ p0 * ss_x2 ^ p1 * ss_y ^ p2 * ss_u1 ^ p3 * ss_u2 ^ p4 * ss_v ^ p5 =
      MvPolynomial.monomial e 1 := by
    simp only [e, ss_x1, ss_x2, ss_y, ss_u1, ss_u2, ss_v, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmon, ss_toT6_monomial]
  have h0 : e 0 = p0 := by simp [e]
  have h1 : e 1 = p1 := by simp [e]
  have h2 : e 2 = p2 := by simp [e]
  have h3 : e 3 = p3 := by simp [e]
  have h4 : e 4 = p4 := by simp [e]
  have h5 : e 5 = p5 := by simp [e]
  rw [h0, h1, h2, h3, h4, h5]
  simp only [Nat.cast_inj]

lemma ss_chi_orthonormal {n a b d a' b' d' : ℕ}
    (hab : b < a) (hab' : b' < a') (hsum : a + b + d + 1 = n) (hsum' : a' + b' + d' + 1 = n) :
    snExpect (n := n) (fun σ => ss_chi a b d σ * ss_chi a' b' d' σ) =
      if a = a' ∧ b = b' ∧ d = d' then 1 else 0 := by
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ss_embedL (ss_G σ) * ss_embedR (ss_G σ) = ss_cycleProd ss_w6 σ := fun σ => by
    simp only [ss_G, ss_cycleProd, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun O _ => ?_
    simp only [ss_w6, ss_p, map_add, map_sub, map_pow, ss_embedL_X.1, ss_embedL_X.2.1,
      ss_embedL_X.2.2, ss_embedR_X.1, ss_embedR_X.2.1, ss_embedR_X.2.2]
  have hE : snExpect (n := n) (fun σ => ss_chi a b d σ * ss_chi a' b' d' σ) =
      ss_mulDeltaL (ss_mulDeltaR (ss_toT6 (ss_Z ss_w6 n))) ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') := by
    have hsmulL : ∀ (c : ℝ) (W : ss_T6), ss_mulDeltaL (c • W) = c • ss_mulDeltaL W := by
      intro c W; ext t1 t2; exact congr_fun (ss_mulDelta_smul c (fun s => W s t2)) t1
    have hsmulR : ∀ (c : ℝ) (W : ss_T6), ss_mulDeltaR (c • W) = c • ss_mulDeltaR W := by
      intro c W; ext t1 t2; exact congr_fun (ss_mulDelta_smul c (fun s => W t1 s)) t2
    simp only [ss_Z, ss_toT6_smul, ss_toT6_sum, hsmulR, hsmulL, ss_mulDeltaR_sum, ss_mulDeltaL_sum,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, snExpect, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hprod σ]
    have hsep : ss_mulDeltaL (ss_mulDeltaR (ss_toT6 (ss_embedL (ss_G σ) * ss_embedR (ss_G σ))))
        ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') =
        ss_chi a b d σ * ss_chi a' b' d' σ := by
      have h1 : ∀ t1 : ℤ × ℤ × ℕ,
          ss_mulDeltaR (ss_toT6 (ss_embedL (ss_G σ) * ss_embedR (ss_G σ))) t1 ((a' : ℤ), (b' : ℤ), d') =
            ss_toT3 (ss_G σ) t1 * ss_chi a' b' d' σ := fun t1 => by
        simp only [ss_mulDeltaR, ss_chi]
        have hf : (fun s => ss_toT6 (ss_embedL (ss_G σ) * ss_embedR (ss_G σ)) t1 s) =
            (ss_toT3 (ss_G σ) t1) • ss_toT3 (ss_G σ) := by
          ext s; exact ss_toT6_embedL_mul_embedR (ss_G σ) (ss_G σ) t1 s
        rw [hf, ss_mulDelta_smul, Pi.smul_apply, smul_eq_mul]
      simp only [ss_mulDeltaL]
      have hf2 : (fun s => ss_mulDeltaR (ss_toT6 (ss_embedL (ss_G σ) * ss_embedR (ss_G σ))) s
          ((a' : ℤ), (b' : ℤ), d')) = (ss_chi a' b' d' σ) • ss_toT3 (ss_G σ) := by
        ext s; rw [h1 s, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hf2, ss_mulDelta_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    exact hsep.symm
  rw [hE, ss_mulDeltaLR_Z_w6_eq_Rseq n]
  simp only [ss_Rseq, Pi.add_apply, Pi.sub_apply]
  have hz3 : ss_divL2 (ss_divR2 (ss_toT6 ((ss_x1 * ss_u1) ^ n))) ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') = 0 := by
    rw [(ss_divR_divL_comm _).1]
    simp only [ss_divR2, ss_div2]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hdeg : ∀ m ∈ ((ss_x1 * ss_u1) ^ n).support, m 1 = 0 := by
      intro m hm
      have hmon : (ss_x1 * ss_u1) ^ n = MvPolynomial.monomial (Finsupp.single 0 n + Finsupp.single 3 n) 1 := by
        simp only [ss_x1, ss_u1, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmon] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      rw [heq]; simp
    have hnat : (b' : ℤ) + 1 + (q : ℤ) = ((b' + 1 + q : ℕ) : ℤ) := by push_cast; ring
    rw [hnat]; exact ss_div2_toT6_eq_zero_of_zero_deg1 _ hdeg a b d a' (b' + 1 + q) (d' - q)
  have hz4 : ss_divL2 (ss_divR1 (ss_toT6 ((ss_x1 * ss_u2) ^ n))) ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') = 0 := by
    rw [(ss_divR_divL_comm _).2.1]
    simp only [ss_divR1, ss_div1]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hdeg : ∀ m ∈ ((ss_x1 * ss_u2) ^ n).support, m 1 = 0 := by
      intro m hm
      have hmon : (ss_x1 * ss_u2) ^ n = MvPolynomial.monomial (Finsupp.single 0 n + Finsupp.single 4 n) 1 := by
        simp only [ss_x1, ss_u2, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmon] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      rw [heq]; simp
    have hnat : (a' : ℤ) + 1 + (p : ℤ) = ((a' + 1 + p : ℕ) : ℤ) := by push_cast; ring
    rw [hnat]; exact ss_div2_toT6_eq_zero_of_zero_deg1 _ hdeg a b d (a' + 1 + p) b' (d' - p)
  have hz5 : ss_divL1 (ss_divR2 (ss_toT6 ((ss_x2 * ss_u1) ^ n))) ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') = 0 := by
    rw [(ss_divR_divL_comm _).2.2.1]
    simp only [ss_divR2, ss_div2]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hdeg : ∀ m ∈ ((ss_x2 * ss_u1) ^ n).support, m 0 = 0 := by
      intro m hm
      have hmon : (ss_x2 * ss_u1) ^ n = MvPolynomial.monomial (Finsupp.single 1 n + Finsupp.single 3 n) 1 := by
        simp only [ss_x2, ss_u1, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmon] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      rw [heq]; simp
    have hnat : (b' : ℤ) + 1 + (q : ℤ) = ((b' + 1 + q : ℕ) : ℤ) := by push_cast; ring
    rw [hnat]; exact ss_div1_toT6_eq_zero_of_zero_deg0 _ hdeg a b d a' (b' + 1 + q) (d' - q)
  have hz6 : ss_divL1 (ss_divR1 (ss_toT6 ((ss_x2 * ss_u2) ^ n))) ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') = 0 := by
    rw [(ss_divR_divL_comm _).2.2.2]
    simp only [ss_divR1, ss_div1]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hdeg : ∀ m ∈ ((ss_x2 * ss_u2) ^ n).support, m 0 = 0 := by
      intro m hm
      have hmon : (ss_x2 * ss_u2) ^ n = MvPolynomial.monomial (Finsupp.single 1 n + Finsupp.single 4 n) 1 := by
        simp only [ss_x2, ss_u2, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmon] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      rw [heq]; simp
    have hnat : (a' : ℤ) + 1 + (p : ℤ) = ((a' + 1 + p : ℕ) : ℤ) := by push_cast; ring
    rw [hnat]; exact ss_div1_toT6_eq_zero_of_zero_deg0 _ hdeg a b d (a' + 1 + p) b' (d' - p)
  rw [hz3, hz4, hz5, hz6, add_zero, sub_zero, sub_zero, add_zero]
  simp only [ss_T12_poly, ss_toT6_sub, Pi.sub_apply]
  have hT1_eval : ss_toT6 (ss_conv (ss_geomSeq (ss_x1 * ss_u1))
      (ss_conv (ss_geomSeq (ss_x2 * ss_u2)) (ss_shiftSeq (ss_geomSeq (ss_y * ss_v)))) n)
      ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') =
      if a = a' ∧ b = b' ∧ d = d' then 1 else 0 := by
    simp only [ss_conv, ss_geomSeq, ss_shiftSeq, Finset.mul_sum, ss_toT6_sum, Finset.sum_apply]
    have hterm : ∀ i j : ℕ,
        ss_toT6 ((ss_x1 * ss_u1) ^ i * ((ss_x2 * ss_u2) ^ j *
          if n - i - j = 0 then 0 else (ss_y * ss_v) ^ (n - i - j - 1)))
          ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') =
        if n - i - j ≠ 0 ∧ a = i ∧ b = j ∧ d = n - i - j - 1 ∧
           a' = i ∧ b' = j ∧ d' = n - i - j - 1 then 1 else 0 := by
      intro i j
      by_cases h0 : n - i - j = 0
      · simp [h0, ss_toT6_zero]
      · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        have heq : (ss_x1 * ss_u1) ^ i * ((ss_x2 * ss_u2) ^ j * (ss_y * ss_v) ^ (n - i - j - 1)) =
            ss_x1 ^ i * ss_x2 ^ j * ss_y ^ (n - i - j - 1) * ss_u1 ^ i * ss_u2 ^ j * ss_v ^ (n - i - j - 1) := by
          simp only [mul_pow]; ring
        rw [heq]
        exact ss_toT6_pows i j (n - i - j - 1) i j (n - i - j - 1) a b d a' b' d'
    have hcongr1 : ∀ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n - i + 1),
          ss_toT6 ((ss_x1 * ss_u1) ^ i * ((ss_x2 * ss_u2) ^ j *
            if n - i - j = 0 then 0 else (ss_y * ss_v) ^ (n - i - j - 1)))
            ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') =
        if a = i ∧ a' = i ∧ b = b' ∧ d = d' then 1 else 0 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [Finset.sum_congr rfl (fun j _ => hterm i j)]
      by_cases hcond : a = i ∧ a' = i ∧ b = b' ∧ d = d'
      · simp only [hcond, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp [hcond]; omega
        · intro j _ hjb
          split_ifs with h
          · exfalso; omega
          · rfl
        · intro hb; simp only [Finset.mem_range] at hb; exfalso; omega
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso; exact hcond ⟨h.2.1, h.2.2.2.2.1, h.2.2.1.trans h.2.2.2.2.2.1.symm,
            h.2.2.2.1.trans h.2.2.2.2.2.2.symm⟩
        · rfl
    rw [Finset.sum_congr rfl hcongr1]
    by_cases heq : a = a' ∧ b = b' ∧ d = d'
    · simp only [heq, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp [heq]
      · intro i _ hia
        split_ifs with h
        · exfalso; omega
        · rfl
      · intro ha; simp only [Finset.mem_range] at ha; exfalso; omega
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · exfalso; exact heq ⟨h.1.trans h.2.1.symm, h.2.2.1, h.2.2.2⟩
      · rfl
  have hT2_eval : ss_toT6 (ss_conv (ss_geomSeq (ss_x1 * ss_u2))
      (ss_conv (ss_geomSeq (ss_x2 * ss_u1)) (ss_shiftSeq (ss_geomSeq (ss_y * ss_v)))) n)
      ((a : ℤ), (b : ℤ), d) ((a' : ℤ), (b' : ℤ), d') = 0 := by
    simp only [ss_conv, ss_geomSeq, ss_shiftSeq, Finset.mul_sum, ss_toT6_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h0 : n - i - j = 0
    · simp [h0, ss_toT6_zero]
    · simp only [h0, ↓reduceIte]
      have heq : (ss_x1 * ss_u2) ^ i * ((ss_x2 * ss_u1) ^ j * (ss_y * ss_v) ^ (n - i - j - 1)) =
          ss_x1 ^ i * ss_x2 ^ j * ss_y ^ (n - i - j - 1) * ss_u1 ^ j * ss_u2 ^ i * ss_v ^ (n - i - j - 1) := by
        simp only [mul_pow]; ring
      rw [heq, ss_toT6_pows i j (n - i - j - 1) j i (n - i - j - 1) a b d a' b' d']
      split_ifs with h
      · exfalso; omega
      · rfl
  rw [hT1_eval, hT2_eval, sub_zero]

/-! ### Section 6: Parseval completeness and exact finite-n formula for `snCov` -/

def ss_triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)).filter fun t =>
    t.2.1 < t.1 ∧ t.1 + t.2.1 + t.2.2 + 1 = n

lemma ss_mem_triples {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ ss_triples n ↔ t.2.1 < t.1 ∧ t.1 + t.2.1 + t.2.2 + 1 = n := by
  simp only [ss_triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨⟨by omega, by omega, by omega⟩, h⟩

lemma ss_sum_inner_sq_eq (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ∑ t ∈ ss_triples n,
      (((if k = n - t.1 then (1 : ℝ) else 0) - (if k = n - t.2.1 then (1 : ℝ) else 0)) / (k : ℝ)) ^ 2 =
    1 / (k : ℝ) - if 2 * k ≤ n then 0 else 1 / (k : ℝ) ^ 2 := by
  have hterm : ∀ t ∈ ss_triples n,
      (((if k = n - t.1 then (1 : ℝ) else 0) - (if k = n - t.2.1 then (1 : ℝ) else 0)) / (k : ℝ)) ^ 2 =
      (if k = n - t.1 then 1 / (k : ℝ) ^ 2 else 0) +
      (if k = n - t.2.1 then 1 / (k : ℝ) ^ 2 else 0) := by
    intro t ht
    rw [ss_mem_triples] at ht
    by_cases h1 : k = n - t.1
    · have h2 : n - t.1 ≠ n - t.2.1 := by omega
      simp [h1, h2]
    · by_cases h2 : k = n - t.2.1
      · have h1' : n - t.2.1 ≠ n - t.1 := by omega
        simp [h2, h1', div_pow]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  -- Count 1: t ∈ ss_triples n with k = n - t.1
  have hcnt1 : ((ss_triples n).filter fun t => k = n - t.1).card = min (n - k) k := by
    have hbij : ((ss_triples n).filter fun t => k = n - t.1).card =
        (Finset.range (min (n - k) k)).card := by
      refine Finset.card_bij (fun t _ => t.2.1) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, ss_mem_triples] at ht
        simp only [Finset.mem_range, lt_min_iff]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, ss_mem_triples] at ht₁ ht₂
        rcases t₁ with ⟨a₁, b₁, d₁⟩; rcases t₂ with ⟨a₂, b₂, d₂⟩
        simp only at heq ht₁ ht₂
        have ha : a₁ = a₂ := by omega
        have hd : d₁ = d₂ := by omega
        subst ha; subst heq; subst hd; rfl
      · intro b hb
        simp only [Finset.mem_range, lt_min_iff] at hb
        refine ⟨(n - k, b, k - 1 - b), ?_, rfl⟩
        simp only [Finset.mem_filter, ss_mem_triples]; omega
    rw [hbij, Finset.card_range]
  -- Count 2: t ∈ ss_triples n with k = n - t.2.1
  have hcnt2 : ((ss_triples n).filter fun t => k = n - t.2.1).card = k - (n - k + 1) := by
    have hbij : ((ss_triples n).filter fun t => k = n - t.2.1).card =
        (Finset.Ico (n - k + 1) k).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, ss_mem_triples] at ht
        simp only [Finset.mem_Ico]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, ss_mem_triples] at ht₁ ht₂
        rcases t₁ with ⟨a₁, b₁, d₁⟩; rcases t₂ with ⟨a₂, b₂, d₂⟩
        simp only at heq ht₁ ht₂
        have hb : b₁ = b₂ := by omega
        have hd : d₁ = d₂ := by omega
        subst heq; subst hb; subst hd; rfl
      · intro a ha
        simp only [Finset.mem_Ico] at ha
        refine ⟨(a, n - k, k - 1 - a), ?_, rfl⟩
        simp only [Finset.mem_filter, ss_mem_triples]; omega
    rw [hbij, Nat.card_Ico]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    hcnt1, hcnt2]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  by_cases h2k : 2 * k ≤ n
  · have hmin : min (n - k) k = k := min_eq_right (by omega)
    have hsub : k - (n - k + 1) = 0 := by omega
    simp only [hmin, hsub, h2k, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, sub_zero]
    field_simp
  · have hmin : min (n - k) k = n - k := min_eq_left (by omega)
    have htot : ((n - k : ℕ) : ℝ) + ((k - (n - k + 1) : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have hnat : (n - k) + (k - (n - k + 1)) + 1 = k := by omega
      have hcast : ((n - k : ℕ) : ℝ) + ((k - (n - k + 1) : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast hnat
      linarith
    simp only [hmin, h2k, ↓reduceIte, ← add_mul, htot]
    field_simp

lemma ss_snExpect_add {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => f σ + g σ) = snExpect f + snExpect g := by
  simp only [snExpect, Finset.sum_add_distrib, add_div]

lemma ss_snExpect_sub {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => f σ - g σ) = snExpect f - snExpect g := by
  simp only [snExpect, Finset.sum_sub_distrib, sub_div]

lemma ss_snExpect_const_mul {n : ℕ} (c : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => c * f σ) = c * snExpect f := by
  simp only [snExpect, ← Finset.mul_sum, mul_div_assoc]

lemma ss_snExpect_const {n : ℕ} (c : ℝ) :
    snExpect (n := n) (fun _ => c) = c := by
  simp only [snExpect, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_div_cancel_left₀ c hne

lemma ss_snExpect_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    snExpect (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, snExpect (f i) := by
  simp only [snExpect, Finset.sum_div]
  rw [Finset.sum_comm]

lemma ss_fullCycleCount_parseval {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) (σ : Equiv.Perm (Fin n)) :
    (ss_fullCycleCount k σ : ℝ) - 1 / (k : ℝ) =
      ∑ t ∈ ss_triples n,
        (((if k = n - t.1 then (1 : ℝ) else 0) - (if k = n - t.2.1 then (1 : ℝ) else 0)) / (k : ℝ)) *
          ss_chi t.1 t.2.1 t.2.2 σ := by
  let c : ℕ × ℕ × ℕ → ℝ := fun t =>
    ((if k = n - t.1 then (1 : ℝ) else 0) - (if k = n - t.2.1 then (1 : ℝ) else 0)) / (k : ℝ)
  let f : Equiv.Perm (Fin n) → ℝ := fun τ => (ss_fullCycleCount k τ : ℝ) - 1 / (k : ℝ)
  let proj : Equiv.Perm (Fin n) → ℝ := fun τ => ∑ t ∈ ss_triples n, c t * ss_chi t.1 t.2.1 t.2.2 τ
  have h_inner : ∀ t ∈ ss_triples n, snExpect (fun τ => f τ * ss_chi t.1 t.2.1 t.2.2 τ) = c t := by
    intro t ht
    rw [ss_mem_triples] at ht
    have hsub : (fun τ : Equiv.Perm (Fin n) => f τ * ss_chi t.1 t.2.1 t.2.2 τ) =
        fun τ => (ss_fullCycleCount k τ : ℝ) * ss_chi t.1 t.2.1 t.2.2 τ -
          (1 / (k : ℝ)) * ss_chi t.1 t.2.1 t.2.2 τ := by
      ext τ; simp only [f]; ring
    rw [hsub, ss_snExpect_sub, ss_snExpect_const_mul, ss_expect_chi, mul_zero, sub_zero]
    exact ss_expect_fullCycleCount_chi hk1 hk2 ht.2
  have h_fproj : snExpect (fun τ => f τ * proj τ) = ∑ t ∈ ss_triples n, c t ^ 2 := by
    have hrew : (fun τ : Equiv.Perm (Fin n) => f τ * proj τ) =
        fun τ => ∑ t ∈ ss_triples n, c t * (f τ * ss_chi t.1 t.2.1 t.2.2 τ) := by
      ext τ; simp only [proj, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hrew, ss_snExpect_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [ss_snExpect_const_mul, h_inner t ht, pow_two]
  have h_proj2 : snExpect (fun τ => proj τ ^ 2) = ∑ t ∈ ss_triples n, c t ^ 2 := by
    have hrew : (fun τ : Equiv.Perm (Fin n) => proj τ ^ 2) =
        fun τ => ∑ t ∈ ss_triples n, ∑ t' ∈ ss_triples n,
          (c t * c t') * (ss_chi t.1 t.2.1 t.2.2 τ * ss_chi t'.1 t'.2.1 t'.2.2 τ) := by
      ext τ; simp only [proj, pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
    rw [hrew, ss_snExpect_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [ss_snExpect_sum]
    have hinner : ∀ t' ∈ ss_triples n,
        snExpect (n := n) (fun τ => (c t * c t') * (ss_chi t.1 t.2.1 t.2.2 τ * ss_chi t'.1 t'.2.1 t'.2.2 τ)) =
        if t = t' then c t ^ 2 else 0 := by
      intro t' ht'
      rw [ss_mem_triples] at ht ht'
      rw [ss_snExpect_const_mul, ss_chi_orthonormal ht.1 ht'.1 ht.2 ht'.2]
      by_cases heq : t = t'
      · subst heq; simp [pow_two]
      · have hne : ¬ (t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ t.2.2 = t'.2.2) := by
          intro h; apply heq
          rcases t with ⟨a, b, d⟩; rcases t' with ⟨a', b', d'⟩
          simp only at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        simp [heq, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]; simp [ht]
  have h_f2 : snExpect (fun τ => f τ ^ 2) = ∑ t ∈ ss_triples n, c t ^ 2 := by
    have hrew : (fun τ : Equiv.Perm (Fin n) => f τ ^ 2) =
        fun τ => (ss_fullCycleCount k τ : ℝ) ^ 2 - (2 / (k : ℝ)) * (ss_fullCycleCount k τ : ℝ) +
          1 / (k : ℝ) ^ 2 := by
      ext τ; simp only [f]; ring
    rw [hrew, ss_snExpect_add, ss_snExpect_sub, ss_snExpect_const_mul, ss_snExpect_const,
      ss_expect_fullCycleCount_sq hk1 hk2, ss_expect_fullCycleCount hk1 hk2,
      ss_sum_inner_sq_eq n k hk1 hk2]
    split_ifs <;> ring
  have h_diff_sq : snExpect (fun τ => (f τ - proj τ) ^ 2) = 0 := by
    have hrew : (fun τ : Equiv.Perm (Fin n) => (f τ - proj τ) ^ 2) =
        fun τ => f τ ^ 2 - 2 * (f τ * proj τ) + proj τ ^ 2 := by
      ext τ; ring
    rw [hrew, ss_snExpect_add, ss_snExpect_sub, ss_snExpect_const_mul, h_f2, h_fproj, h_proj2]
    ring
  rw [snExpect, div_eq_zero_iff] at h_diff_sq
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsum0 : ∑ τ : Equiv.Perm (Fin n), (f τ - proj τ) ^ 2 = 0 :=
    h_diff_sq.resolve_right hfact_ne
  have hpt0 : (f σ - proj σ) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => sq_nonneg _)).mp hsum0 σ (Finset.mem_univ σ)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hpt0)

lemma ss_snTransp_add {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    snTransp (fun σ => f σ + g σ) = fun σ => snTransp f σ + snTransp g σ := by
  ext σ; simp only [snTransp, Finset.sum_add_distrib, add_div]

lemma ss_snTransp_const_mul {n : ℕ} (c : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    snTransp (fun σ => c * f σ) = fun σ => c * snTransp f σ := by
  ext σ; simp only [snTransp, ← Finset.mul_sum, mul_div_assoc]

lemma ss_snTransp_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    snTransp (n := n) (fun _ => c) = fun _ => c := by
  ext σ
  simp only [snTransp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp

lemma ss_snTransp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    snTransp (fun σ => ∑ i ∈ s, f i σ) = fun σ => ∑ i ∈ s, snTransp (f i) σ := by
  induction s using Finset.induction_on with
  | empty => ext σ; simp [snTransp]
  | insert x s hx ih =>
    ext σ
    simp only [Finset.sum_insert hx]
    rw [ss_snTransp_add, ih]

lemma ss_snTransp_iter_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (j : ℕ) :
    ((snTransp (n := n))^[j] (fun _ => c)) = fun _ => c := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, ss_snTransp_const hn]

lemma ss_snTransp_iter_chi {n : ℕ} (a b d j : ℕ) :
    ((snTransp (n := n))^[j] (ss_chi a b d)) =
      fun σ => (((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - ((d : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2)) ^ j * ss_chi a b d σ := by
  induction j with
  | zero => ext σ; simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ss_snTransp_const_mul]
    ext σ; rw [ss_snTransp_chi, pow_succ]; ring

lemma ss_snTransp_iter_add {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) (j : ℕ) :
    (snTransp^[j] (fun σ => f σ + g σ)) = fun σ => (snTransp^[j] f) σ + (snTransp^[j] g) σ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ss_snTransp_add]
    ext σ; simp only [Function.iterate_succ_apply']

lemma ss_snTransp_iter_const_mul {n : ℕ} (c : ℝ) (f : Equiv.Perm (Fin n) → ℝ) (j : ℕ) :
    (snTransp^[j] (fun σ => c * f σ)) = fun σ => c * (snTransp^[j] f) σ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ss_snTransp_const_mul]
    ext σ; simp only [Function.iterate_succ_apply']

lemma ss_snTransp_iter_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) (j : ℕ) :
    (snTransp^[j] (fun σ => ∑ i ∈ s, f i σ)) = fun σ => ∑ i ∈ s, (snTransp^[j] (f i)) σ := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ((snTransp (n := n))^[j] (fun _ => (0 : ℝ))) = fun _ => 0 := by
      induction j with
      | zero => rfl
      | succ j ihj => rw [Function.iterate_succ_apply', ihj]; ext σ; simp [snTransp]
    simpa using h0
  | insert x s hx ih =>
    ext σ
    simp only [Finset.sum_insert hx]
    rw [ss_snTransp_iter_add, ih]

lemma ss_tsum_exp_div (x : ℝ) :
    ∑' j : ℕ, x ^ j / (j.factorial : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma ss_summable_exp_div (x : ℝ) :
    Summable (fun j : ℕ => x ^ j / (j.factorial : ℝ)) := by
  have h := NormedSpace.expSeries_div_summable (𝔸 := ℝ) x
  simpa using h

lemma ss_snSemi_const {n : ℕ} (hn : 1 ≤ n) (t c : ℝ) (σ : Equiv.Perm (Fin n)) :
    snSemi t (fun _ => c) σ = c := by
  simp only [snSemi, ss_snTransp_iter_const hn, tsum_mul_right, ss_tsum_exp_div, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma ss_snSemi_chi {n : ℕ} (t : ℝ) (a b d : ℕ) (σ : Equiv.Perm (Fin n)) :
    let μ := ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - ((d : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2)
    snSemi t (ss_chi a b d) σ = Real.exp (-t * (1 - μ)) * ss_chi a b d σ := by
  intro μ
  simp only [snSemi, ss_snTransp_iter_chi]
  have hrew : (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (μ ^ j * ss_chi a b d σ)) =
      fun j : ℕ => ((t * μ) ^ j / (j.factorial : ℝ)) * ss_chi a b d σ := by
    ext j; rw [mul_pow]; ring
  rw [hrew, tsum_mul_right, ss_tsum_exp_div, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma ss_snSemi_lincomb {n : ℕ} (hn : 1 ≤ n) (t c₀ : ℝ) (coef : ℕ × ℕ × ℕ → ℝ) (σ : Equiv.Perm (Fin n)) :
    snSemi t (fun τ => c₀ + ∑ u ∈ ss_triples n, coef u * ss_chi u.1 u.2.1 u.2.2 τ) σ =
      c₀ + ∑ u ∈ ss_triples n,
        coef u * Real.exp (-t * (1 - ((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 - ((u.2.2 : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2))) *
          ss_chi u.1 u.2.1 u.2.2 σ := by
  have hsum_term : ∀ j : ℕ,
      t ^ j / (j.factorial : ℝ) *
        (snTransp^[j] (fun τ => c₀ + ∑ u ∈ ss_triples n, coef u * ss_chi u.1 u.2.1 u.2.2 τ)) σ =
      (t ^ j / (j.factorial : ℝ) * c₀) +
        ∑ u ∈ ss_triples n, (coef u * ss_chi u.1 u.2.1 u.2.2 σ) *
          ((t * (((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 - ((u.2.2 : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2))) ^ j /
            (j.factorial : ℝ)) := by
    intro j
    rw [ss_snTransp_iter_add, ss_snTransp_iter_const hn, ss_snTransp_iter_sum]
    simp_rw [ss_snTransp_iter_const_mul, ss_snTransp_iter_chi]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_pow]; ring
  simp only [snSemi, hsum_term]
  have hs0 : Summable (fun j : ℕ => t ^ j / (j.factorial : ℝ) * c₀) :=
    (ss_summable_exp_div t).mul_right c₀
  have hsu : ∀ u ∈ ss_triples n, Summable (fun j : ℕ =>
      (coef u * ss_chi u.1 u.2.1 u.2.2 σ) *
        ((t * (((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 - ((u.2.2 : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2))) ^ j /
          (j.factorial : ℝ))) := fun u _ =>
    (ss_summable_exp_div _).mul_left _
  rw [Summable.tsum_add hs0 (summable_sum hsu), Summable.tsum_finsetSum hsu]
  simp_rw [tsum_mul_right, tsum_mul_left, ss_tsum_exp_div]
  rw [mul_add, Finset.mul_sum, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have hexp : Real.exp (-t) *
      Real.exp (t * (((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 - ((u.2.2 : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2))) =
      Real.exp (-t * (1 - ((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 - ((u.2.2 : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-t) *
        (coef u * ss_chi u.1 u.2.1 u.2.2 σ *
          Real.exp (t * (((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 - ((u.2.2 : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2))))
      = coef u * (Real.exp (-t) *
          Real.exp (t * (((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 - ((u.2.2 : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2)))) *
          ss_chi u.1 u.2.1 u.2.2 σ := by ring
    _ = _ := by rw [hexp]

def ss_pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 < p.2 ∧ n + 1 ≤ p.1 + p.2

lemma ss_mem_pairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ ss_pairs n ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n ∧ n + 1 ≤ p.1 + p.2 := by
  simp only [ss_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega

lemma ss_addF_expand {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) :
    snAddF (n := n) g σ - snExpect (n := n) (snAddF (n := n) g) =
      ∑ u ∈ ss_triples n,
        (((if 2 ≤ n - u.1 then g (((n - u.1 : ℕ) : ℝ) / (n : ℝ)) else 0) -
          g (((n - u.2.1 : ℕ) : ℝ) / (n : ℝ))) / (n : ℝ)) * ss_chi u.1 u.2.1 u.2.2 σ := by
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have haddF_eq : ∀ τ : Equiv.Perm (Fin n),
      snAddF (n := n) g τ =
        ∑ k ∈ Finset.Icc 2 n, ((k : ℝ) / (n : ℝ)) * g ((k : ℝ) / (n : ℝ)) * (ss_fullCycleCount k τ : ℝ) := by
    intro τ
    rw [snAddF, hIcc, Finset.sum_insert (by simp), ss_cycleCount_eq_zero_of_one, Nat.cast_zero,
      mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [ss_cycleCount_eq_fullCycleCount hk.1]
  have hmean : snExpect (n := n) (snAddF (n := n) g) =
      ∑ k ∈ Finset.Icc 2 n, ((k : ℝ) / (n : ℝ)) * g ((k : ℝ) / (n : ℝ)) * (1 / (k : ℝ)) := by
    have hfn : snAddF (n := n) g = fun τ =>
        ∑ k ∈ Finset.Icc 2 n, ((k : ℝ) / (n : ℝ)) * g ((k : ℝ) / (n : ℝ)) * (ss_fullCycleCount k τ : ℝ) :=
      funext haddF_eq
    rw [hfn, ss_snExpect_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [ss_snExpect_const_mul, ss_expect_fullCycleCount (by omega) hk.2]
  rw [haddF_eq σ, hmean, ← Finset.sum_sub_distrib]
  have hsub : ∀ k ∈ Finset.Icc 2 n,
      ((k : ℝ) / (n : ℝ)) * g ((k : ℝ) / (n : ℝ)) * (ss_fullCycleCount k σ : ℝ) -
        ((k : ℝ) / (n : ℝ)) * g ((k : ℝ) / (n : ℝ)) * (1 / (k : ℝ)) =
      ∑ u ∈ ss_triples n,
        (g ((k : ℝ) / (n : ℝ)) / (n : ℝ)) *
          ((if k = n - u.1 then (1 : ℝ) else 0) - (if k = n - u.2.1 then (1 : ℝ) else 0)) *
          ss_chi u.1 u.2.1 u.2.2 σ := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_sub, ss_fullCycleCount_parseval (by omega) hk.2 σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [ss_mem_triples] at hu
  rw [← Finset.sum_mul]
  congr 1
  have hsplit : ∑ k ∈ Finset.Icc 2 n,
      (g ((k : ℝ) / (n : ℝ)) / (n : ℝ)) *
        ((if k = n - u.1 then (1 : ℝ) else 0) - (if k = n - u.2.1 then (1 : ℝ) else 0)) =
      (∑ k ∈ Finset.Icc 2 n, if k = n - u.1 then g ((k : ℝ) / (n : ℝ)) / (n : ℝ) else 0) -
      (∑ k ∈ Finset.Icc 2 n, if k = n - u.2.1 then g ((k : ℝ) / (n : ℝ)) / (n : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [hsplit]
  have hsum1 : (∑ k ∈ Finset.Icc 2 n, if k = n - u.1 then g ((k : ℝ) / (n : ℝ)) / (n : ℝ) else 0) =
      if 2 ≤ n - u.1 then g (((n - u.1 : ℕ) : ℝ) / (n : ℝ)) / (n : ℝ) else 0 := by
    rw [Finset.sum_ite_eq']
    have hiff : n - u.1 ∈ Finset.Icc 2 n ↔ 2 ≤ n - u.1 := by simp only [Finset.mem_Icc]; omega
    simp [hiff]
  have hsum2 : (∑ k ∈ Finset.Icc 2 n, if k = n - u.2.1 then g ((k : ℝ) / (n : ℝ)) / (n : ℝ) else 0) =
      g (((n - u.2.1 : ℕ) : ℝ) / (n : ℝ)) / (n : ℝ) := by
    rw [Finset.sum_ite_eq']
    have hmem : n - u.2.1 ∈ Finset.Icc 2 n := by simp only [Finset.mem_Icc]; omega
    simp [hmem]
  rw [hsum1, hsum2]
  split_ifs <;> ring

lemma ss_eig_factor {n a b d : ℕ} (hn : 1 ≤ n) (hsum : a + b + d + 1 = n) :
    1 - ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - ((d : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2) =
      2 * (((n - a : ℕ) : ℝ) / (n : ℝ)) * (((n - b : ℕ) : ℝ) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have ha : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
  have hb : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := Nat.cast_sub (by omega)
  have hns : (n : ℝ) = (a : ℝ) + (b : ℝ) + (d : ℝ) + 1 := by exact_mod_cast hsum.symm
  rw [ha, hb, hns]
  have hne' : (a : ℝ) + (b : ℝ) + (d : ℝ) + 1 ≠ 0 := by rw [← hns]; exact hn_ne
  field_simp
  ring

lemma ss_snCov_eq_sum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (g h : ℝ → ℝ) :
    snCov (n := n) t g h =
      ∑ p ∈ ss_pairs n,
        (((if 2 ≤ p.1 then g ((p.1 : ℝ) / (n : ℝ)) else 0) - g ((p.2 : ℝ) / (n : ℝ))) *
         ((if 2 ≤ p.1 then h ((p.1 : ℝ) / (n : ℝ)) else 0) - h ((p.2 : ℝ) / (n : ℝ))) *
         Real.exp (-2 * t * ((p.1 : ℝ) / (n : ℝ)) * ((p.2 : ℝ) / (n : ℝ)))) / ((n : ℝ) ^ 2) := by
  let cg : ℕ × ℕ × ℕ → ℝ := fun u =>
    ((if 2 ≤ n - u.1 then g (((n - u.1 : ℕ) : ℝ) / (n : ℝ)) else 0) -
      g (((n - u.2.1 : ℕ) : ℝ) / (n : ℝ))) / (n : ℝ)
  let ch : ℕ × ℕ × ℕ → ℝ := fun u =>
    ((if 2 ≤ n - u.1 then h (((n - u.1 : ℕ) : ℝ) / (n : ℝ)) else 0) -
      h (((n - u.2.1 : ℕ) : ℝ) / (n : ℝ))) / (n : ℝ)
  let lam : ℕ × ℕ × ℕ → ℝ := fun u =>
    Real.exp (-t * (1 - ((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 - ((u.2.2 : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2)))
  have h_h : snAddF (n := n) h = fun τ =>
      snExpect (n := n) (snAddF (n := n) h) +
        ∑ u ∈ ss_triples n, ch u * ss_chi u.1 u.2.1 u.2.2 τ := by
    ext τ
    have := ss_addF_expand hn h τ
    linarith
  have h_semi : ∀ σ : Equiv.Perm (Fin n),
      snSemi (n := n) t (snAddF (n := n) h) σ - snExpect (n := n) (snAddF (n := n) h) =
        ∑ u ∈ ss_triples n, ch u * lam u * ss_chi u.1 u.2.1 u.2.2 σ := by
    intro σ
    have h1 := ss_snSemi_lincomb hn t (snExpect (n := n) (snAddF (n := n) h)) ch σ
    rw [← h_h] at h1
    rw [h1]; simp only [lam]; ring
  have hcov : snCov (n := n) t g h = ∑ u ∈ ss_triples n, cg u * (ch u * lam u) := by
    simp only [snCov, ss_addF_expand hn g, h_semi]
    have hexp : (fun σ : Equiv.Perm (Fin n) =>
        (∑ u ∈ ss_triples n, cg u * ss_chi u.1 u.2.1 u.2.2 σ) *
        (∑ v ∈ ss_triples n, ch v * lam v * ss_chi v.1 v.2.1 v.2.2 σ)) =
        fun σ => ∑ u ∈ ss_triples n, ∑ v ∈ ss_triples n,
          (cg u * (ch v * lam v)) * (ss_chi u.1 u.2.1 u.2.2 σ * ss_chi v.1 v.2.1 v.2.2 σ) := by
      ext σ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hexp, ss_snExpect_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [ss_snExpect_sum]
    have hinner : ∀ v ∈ ss_triples n,
        snExpect (n := n) (fun σ => (cg u * (ch v * lam v)) *
          (ss_chi u.1 u.2.1 u.2.2 σ * ss_chi v.1 v.2.1 v.2.2 σ)) =
        if u = v then cg u * (ch u * lam u) else 0 := by
      intro v hv
      rw [ss_mem_triples] at hu hv
      rw [ss_snExpect_const_mul, ss_chi_orthonormal hu.1 hv.1 hu.2 hv.2]
      by_cases heq : u = v
      · subst heq; simp
      · have hne : ¬ (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) := by
          intro h; apply heq
          rcases u with ⟨a, b, d⟩; rcases v with ⟨a', b', d'⟩
          simp only at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        simp [heq, hne]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]; simp [hu]
  rw [hcov]
  refine Finset.sum_bij (fun u _ => (n - u.1, n - u.2.1)) ?_ ?_ ?_ ?_
  · intro u hu
    rw [ss_mem_triples] at hu; rw [ss_mem_pairs]; omega
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [ss_mem_triples] at hu₁ hu₂
    rcases u₁ with ⟨a₁, b₁, d₁⟩; rcases u₂ with ⟨a₂, b₂, d₂⟩
    simp only [Prod.mk.injEq] at heq hu₁ hu₂
    have ha : a₁ = a₂ := by omega
    have hb : b₁ = b₂ := by omega
    have hd : d₁ = d₂ := by omega
    subst ha; subst hb; subst hd; rfl
  · intro p hp
    rw [ss_mem_pairs] at hp
    refine ⟨(n - p.1, n - p.2, p.1 + p.2 - n - 1), ?_, ?_⟩
    · rw [ss_mem_triples]; simp only; omega
    · simp only; exact Prod.ext (by omega) (by omega)
  · intro u hu
    rw [ss_mem_triples] at hu
    simp only [cg, ch, lam]
    rw [ss_eig_factor hn hu.2]
    have hmul : -t * (2 * (((n - u.1 : ℕ) : ℝ) / (n : ℝ)) * (((n - u.2.1 : ℕ) : ℝ) / (n : ℝ))) =
        -2 * t * (((n - u.1 : ℕ) : ℝ) / (n : ℝ)) * (((n - u.2.1 : ℕ) : ℝ) / (n : ℝ)) := by ring
    rw [hmul]; ring

/-! ### Section 7: Lipschitz 1D-then-1D Riemann sum convergence to `corrKernel` -/

lemma ss_poly_bound_lip (p : Polynomial ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x| ≤ M) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |p.eval x - p.eval y| ≤ L * |x - y|) := by
  let M : ℝ := ∑ m ∈ p.support, |p.coeff m|
  let L : ℝ := ∑ m ∈ p.support, (m : ℝ) * |p.coeff m|
  refine ⟨M, L, Finset.sum_nonneg (fun _ _ => abs_nonneg _),
    Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)), ?_, ?_⟩
  · intro x hx
    rw [Polynomial.eval_eq_sum]
    calc |p.sum fun m a => a * x ^ m|
        ≤ ∑ m ∈ p.support, |p.coeff m * x ^ m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ p.support, |p.coeff m| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul, abs_pow, abs_of_nonneg hx.1]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  · intro x hx y hy
    have hpow_lip : ∀ m : ℕ, |x ^ m - y ^ m| ≤ (m : ℝ) * |x - y| := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : x ^ (m + 1) - y ^ (m + 1) = (x - y) * x ^ m + y * (x ^ m - y ^ m) := by
          rw [pow_succ, pow_succ]; ring
        rw [hstep]
        calc |(x - y) * x ^ m + y * (x ^ m - y ^ m)|
            ≤ |(x - y) * x ^ m| + |y * (x ^ m - y ^ m)| := abs_add_le _ _
          _ = |x - y| * x ^ m + y * |x ^ m - y ^ m| := by
              rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
          _ ≤ |x - y| * 1 + 1 * ((m : ℝ) * |x - y|) := by
              gcongr
              · exact pow_le_one₀ hx.1 hx.2
              · exact hy.2
          _ = ((m + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum,
      ← Finset.sum_sub_distrib]
    calc |∑ m ∈ p.support, (p.coeff m * x ^ m - p.coeff m * y ^ m)|
        ≤ ∑ m ∈ p.support, |p.coeff m * x ^ m - p.coeff m * y ^ m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ p.support, (m : ℝ) * |p.coeff m| * |x - y| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← mul_sub, abs_mul]
          calc |p.coeff m| * |x ^ m - y ^ m|
              ≤ |p.coeff m| * ((m : ℝ) * |x - y|) := by gcongr; exact hpow_lip m
            _ = (m : ℝ) * |p.coeff m| * |x - y| := by ring
      _ = L * |x - y| := by rw [← Finset.sum_mul]

lemma ss_exp_lip_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have hle : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := by
    intro a b hab hb
    have h1 : 1 + (a - b) ≤ Real.exp (a - b) := by linarith [Real.add_one_le_exp (a - b)]
    have h2 : 1 - Real.exp (a - b) ≤ b - a := by linarith
    have heb : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
    have hnonneg : 0 ≤ 1 - Real.exp (a - b) := by
      have : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hfac : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring
    rw [hfac]
    calc Real.exp b * (1 - Real.exp (a - b))
        ≤ 1 * (1 - Real.exp (a - b)) := by gcongr
      _ ≤ b - a := by linarith
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hle u v huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hle v u hvu hu

lemma ss_kernel_bound_lip (g h : Polynomial ℝ) (t : ℝ) (ht : 0 ≤ t) :
    let F : ℝ → ℝ → ℝ := fun x y => (g.eval x - g.eval y) * (h.eval x - h.eval y) * Real.exp (-2 * t * x * y)
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |F x y| ≤ M) ∧
      (∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
       ∀ x₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
        |F x₁ y₁ - F x₂ y₂| ≤ L * (|x₁ - x₂| + |y₁ - y₂|)) := by
  intro F
  obtain ⟨Mg, Lg, hMg, hLg, hgB, hgL⟩ := ss_poly_bound_lip g
  obtain ⟨Mh, Lh, hMh, hLh, hhB, hhL⟩ := ss_poly_bound_lip h
  let M : ℝ := 4 * Mg * Mh
  let L : ℝ := 2 * Mh * Lg + 2 * Mg * Lh + 8 * Mg * Mh * t
  refine ⟨M, L, by positivity, by positivity, ?_, ?_⟩
  · intro x hx y hy
    have hdg : |g.eval x - g.eval y| ≤ 2 * Mg := by
      calc |g.eval x - g.eval y| ≤ |g.eval x| + |g.eval y| := abs_sub _ _
        _ ≤ Mg + Mg := add_le_add (hgB x hx) (hgB y hy)
        _ = 2 * Mg := by ring
    have hdh : |h.eval x - h.eval y| ≤ 2 * Mh := by
      calc |h.eval x - h.eval y| ≤ |h.eval x| + |h.eval y| := abs_sub _ _
        _ ≤ Mh + Mh := add_le_add (hhB x hx) (hhB y hy)
        _ = 2 * Mh := by ring
    have he : |Real.exp (-2 * t * x * y)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hnn : 0 ≤ 2 * t * x * y := mul_nonneg (mul_nonneg (by positivity) hx.1) hy.1
      linarith
    simp only [F, abs_mul]
    calc |g.eval x - g.eval y| * |h.eval x - h.eval y| * |Real.exp (-2 * t * x * y)|
        ≤ (2 * Mg) * (2 * Mh) * 1 := by gcongr
      _ = M := by ring
  · intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂
    have hdg1 : |g.eval x₁ - g.eval y₁| ≤ 2 * Mg := by
      linarith [abs_sub (g.eval x₁) (g.eval y₁), hgB x₁ hx₁, hgB y₁ hy₁]
    have hdg2 : |g.eval x₂ - g.eval y₂| ≤ 2 * Mg := by
      linarith [abs_sub (g.eval x₂) (g.eval y₂), hgB x₂ hx₂, hgB y₂ hy₂]
    have hdh1 : |h.eval x₁ - h.eval y₁| ≤ 2 * Mh := by
      linarith [abs_sub (h.eval x₁) (h.eval y₁), hhB x₁ hx₁, hhB y₁ hy₁]
    have hdh2 : |h.eval x₂ - h.eval y₂| ≤ 2 * Mh := by
      linarith [abs_sub (h.eval x₂) (h.eval y₂), hhB x₂ hx₂, hhB y₂ hy₂]
    have hneg1 : -2 * t * x₁ * y₁ ≤ 0 := by
      have : 0 ≤ 2 * t * x₁ * y₁ := mul_nonneg (mul_nonneg (by positivity) hx₁.1) hy₁.1; linarith
    have hneg2 : -2 * t * x₂ * y₂ ≤ 0 := by
      have : 0 ≤ 2 * t * x₂ * y₂ := mul_nonneg (mul_nonneg (by positivity) hx₂.1) hy₂.1; linarith
    have he1 : |Real.exp (-2 * t * x₁ * y₁)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; exact hneg1
    have he2 : |Real.exp (-2 * t * x₂ * y₂)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; exact hneg2
    have hgd : |(g.eval x₁ - g.eval y₁) - (g.eval x₂ - g.eval y₂)| ≤ Lg * (|x₁ - x₂| + |y₁ - y₂|) := by
      have : (g.eval x₁ - g.eval y₁) - (g.eval x₂ - g.eval y₂) =
          (g.eval x₁ - g.eval x₂) - (g.eval y₁ - g.eval y₂) := by ring
      rw [this]
      calc |(g.eval x₁ - g.eval x₂) - (g.eval y₁ - g.eval y₂)|
          ≤ |g.eval x₁ - g.eval x₂| + |g.eval y₁ - g.eval y₂| := abs_sub _ _
        _ ≤ Lg * |x₁ - x₂| + Lg * |y₁ - y₂| := add_le_add (hgL x₁ hx₁ x₂ hx₂) (hgL y₁ hy₁ y₂ hy₂)
        _ = Lg * (|x₁ - x₂| + |y₁ - y₂|) := by ring
    have hhd : |(h.eval x₁ - h.eval y₁) - (h.eval x₂ - h.eval y₂)| ≤ Lh * (|x₁ - x₂| + |y₁ - y₂|) := by
      have : (h.eval x₁ - h.eval y₁) - (h.eval x₂ - h.eval y₂) =
          (h.eval x₁ - h.eval x₂) - (h.eval y₁ - h.eval y₂) := by ring
      rw [this]
      calc |(h.eval x₁ - h.eval x₂) - (h.eval y₁ - h.eval y₂)|
          ≤ |h.eval x₁ - h.eval x₂| + |h.eval y₁ - h.eval y₂| := abs_sub _ _
        _ ≤ Lh * |x₁ - x₂| + Lh * |y₁ - y₂| := add_le_add (hhL x₁ hx₁ x₂ hx₂) (hhL y₁ hy₁ y₂ hy₂)
        _ = Lh * (|x₁ - x₂| + |y₁ - y₂|) := by ring
    have hed : |Real.exp (-2 * t * x₁ * y₁) - Real.exp (-2 * t * x₂ * y₂)| ≤
        2 * t * (|x₁ - x₂| + |y₁ - y₂|) := by
      calc |Real.exp (-2 * t * x₁ * y₁) - Real.exp (-2 * t * x₂ * y₂)|
          ≤ |-2 * t * x₁ * y₁ - (-2 * t * x₂ * y₂)| := ss_exp_lip_nonpos hneg1 hneg2
        _ = 2 * t * |x₁ * y₁ - x₂ * y₂| := by
            have : -2 * t * x₁ * y₁ - (-2 * t * x₂ * y₂) = -(2 * t) * (x₁ * y₁ - x₂ * y₂) := by ring
            rw [this, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        _ ≤ 2 * t * (|x₁ - x₂| + |y₁ - y₂|) := by
            gcongr
            have : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring
            rw [this]
            calc |(x₁ - x₂) * y₁ + x₂ * (y₁ - y₂)|
                ≤ |(x₁ - x₂) * y₁| + |x₂ * (y₁ - y₂)| := abs_add_le _ _
              _ = |x₁ - x₂| * y₁ + x₂ * |y₁ - y₂| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hy₁.1, abs_of_nonneg hx₂.1]
              _ ≤ |x₁ - x₂| * 1 + 1 * |y₁ - y₂| := by gcongr; exact hy₁.2; exact hx₂.2
              _ = |x₁ - x₂| + |y₁ - y₂| := by ring
    set t1 : ℝ := ((g.eval x₁ - g.eval y₁) - (g.eval x₂ - g.eval y₂)) * (h.eval x₁ - h.eval y₁) * Real.exp (-2 * t * x₁ * y₁)
    set t2 : ℝ := (g.eval x₂ - g.eval y₂) * ((h.eval x₁ - h.eval y₁) - (h.eval x₂ - h.eval y₂)) * Real.exp (-2 * t * x₁ * y₁)
    set t3 : ℝ := (g.eval x₂ - g.eval y₂) * (h.eval x₂ - h.eval y₂) * (Real.exp (-2 * t * x₁ * y₁) - Real.exp (-2 * t * x₂ * y₂))
    have hsplit : F x₁ y₁ - F x₂ y₂ = t1 + t2 + t3 := by simp only [F, t1, t2, t3]; ring
    rw [hsplit]
    have ht1 : |t1| ≤ 2 * Mh * Lg * (|x₁ - x₂| + |y₁ - y₂|) := by
      simp only [t1, abs_mul]
      calc |(g.eval x₁ - g.eval y₁) - (g.eval x₂ - g.eval y₂)| * |h.eval x₁ - h.eval y₁| * |Real.exp (-2 * t * x₁ * y₁)|
          ≤ (Lg * (|x₁ - x₂| + |y₁ - y₂|)) * (2 * Mh) * 1 := by gcongr
        _ = 2 * Mh * Lg * (|x₁ - x₂| + |y₁ - y₂|) := by ring
    have ht2 : |t2| ≤ 2 * Mg * Lh * (|x₁ - x₂| + |y₁ - y₂|) := by
      simp only [t2, abs_mul]
      calc |g.eval x₂ - g.eval y₂| * |(h.eval x₁ - h.eval y₁) - (h.eval x₂ - h.eval y₂)| * |Real.exp (-2 * t * x₁ * y₁)|
          ≤ (2 * Mg) * (Lh * (|x₁ - x₂| + |y₁ - y₂|)) * 1 := by gcongr
        _ = 2 * Mg * Lh * (|x₁ - x₂| + |y₁ - y₂|) := by ring
    have ht3 : |t3| ≤ 8 * Mg * Mh * t * (|x₁ - x₂| + |y₁ - y₂|) := by
      simp only [t3, abs_mul]
      calc |g.eval x₂ - g.eval y₂| * |h.eval x₂ - h.eval y₂| * |Real.exp (-2 * t * x₁ * y₁) - Real.exp (-2 * t * x₂ * y₂)|
          ≤ (2 * Mg) * (2 * Mh) * (2 * t * (|x₁ - x₂| + |y₁ - y₂|)) := by gcongr
        _ = 8 * Mg * Mh * t * (|x₁ - x₂| + |y₁ - y₂|) := by ring
    calc |t1 + t2 + t3| ≤ |t1 + t2| + |t3| := abs_add_le _ _
      _ ≤ (|t1| + |t2|) + |t3| := by gcongr; exact abs_add_le t1 t2
      _ ≤ 2 * Mh * Lg * (|x₁ - x₂| + |y₁ - y₂|) + 2 * Mg * Lh * (|x₁ - x₂| + |y₁ - y₂|) +
          8 * Mg * Mh * t * (|x₁ - x₂| + |y₁ - y₂|) := by linarith
      _ = L * (|x₁ - x₂| + |y₁ - y₂|) := by ring

lemma ss_abs_intervalIntegral_le {a b C : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Set.uIoc a b, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * |b - a| := by
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) (f := f)
      (fun x hx => by simpa only [Real.norm_eq_abs] using h x hx)

lemma ss_riemann_bound (g h : Polynomial ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |∑ p ∈ ss_pairs n,
          ((g.eval ((p.1 : ℝ) / (n : ℝ)) - g.eval ((p.2 : ℝ) / (n : ℝ))) *
           (h.eval ((p.1 : ℝ) / (n : ℝ)) - h.eval ((p.2 : ℝ) / (n : ℝ))) *
           Real.exp (-2 * t * ((p.1 : ℝ) / (n : ℝ)) * ((p.2 : ℝ) / (n : ℝ)))) / ((n : ℝ) ^ 2) -
        corrKernel (fun x => g.eval x) (fun x => h.eval x) t| ≤ C / (n : ℝ) := by
  let F : ℝ → ℝ → ℝ := fun x y =>
    (g.eval x - g.eval y) * (h.eval x - h.eval y) * Real.exp (-2 * t * x * y)
  obtain ⟨M, L, hM, hL, hFB, hFL⟩ := ss_kernel_bound_lip g h t ht
  refine ⟨M + 2 * L, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => g.eval p.1 - g.eval p.2) :=
      (g.continuous.comp continuous_fst).sub (g.continuous.comp continuous_snd)
    have h2 : Continuous (fun p : ℝ × ℝ => h.eval p.1 - h.eval p.2) :=
      (h.continuous.comp continuous_fst).sub (h.continuous.comp continuous_snd)
    have h3 : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * t * p.1 * p.2)) :=
      Real.continuous_exp.comp (((continuous_const.mul continuous_fst).mul continuous_snd))
    exact (h1.mul h2).mul h3
  have hFy_int : ∀ x a b : ℝ, IntervalIntegrable (F x) MeasureTheory.volume a b := fun x a b =>
    (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  -- Rewrite double sum over ss_pairs n as ∑ k1 ∈ Icc 1 n, ∑ k2 ∈ Icc (max k1 (n - k1) + 1) n
  have hsum_eq : ∑ p ∈ ss_pairs n, F ((p.1 : ℝ) / (n : ℝ)) ((p.2 : ℝ) / (n : ℝ)) / ((n : ℝ) ^ 2) =
      ∑ k₁ ∈ Finset.Icc 1 n,
        (1 / (n : ℝ)) * ((1 / (n : ℝ)) *
          ∑ k₂ ∈ Finset.Icc (max k₁ (n - k₁) + 1) n, F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ))) := by
    rw [ss_pairs, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    simp only [Finset.mem_Icc] at hk₁
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 n).filter (fun k₂ => k₁ < k₂ ∧ n + 1 ≤ k₁ + k₂) =
        Finset.Icc (max k₁ (n - k₁) + 1) n := by
      ext k₂; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  -- Bound the inner y-integral difference for any k₁ ∈ Icc 1 n and x ∈ [(k₁-1)/n, k₁/n]!
  have hinner_err : ∀ k₁ ∈ Finset.Icc 1 n, ∀ x ∈ Set.Icc (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ)) ((k₁ : ℝ) / (n : ℝ)),
      |(1 / (n : ℝ)) * ∑ k₂ ∈ Finset.Icc (max k₁ (n - k₁) + 1) n, F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) -
        ∫ y in (max x (1 - x))..1, F x y| ≤ (M + 2 * L) / (n : ℝ) := by
    intro k₁ hk₁ x hx
    simp only [Finset.mem_Icc] at hk₁
    set m := max k₁ (n - k₁)
    have hm_le : m ≤ n := by omega
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hx.1,
      le_trans hx.2 ((div_le_one hn_pos).mpr (by exact_mod_cast hk₁.2))⟩
    have hk1_01 : ((k₁ : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hk₁.2)⟩
    have hxk1 : |x - (k₁ : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
      have hsub : ((k₁ - 1 : ℕ) : ℝ) / (n : ℝ) = (k₁ : ℝ) / (n : ℝ) - 1 / (n : ℝ) := by
        rw [Nat.cast_sub hk₁.1, Nat.cast_one, sub_div]
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hmax_close : |max x (1 - x) - (m : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
      have hm_eq : (m : ℝ) / (n : ℝ) = max ((k₁ : ℝ) / (n : ℝ)) (1 - (k₁ : ℝ) / (n : ℝ)) := by
        have h1 : 1 - (k₁ : ℝ) / (n : ℝ) = ((n - k₁ : ℕ) : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub hk₁.2, sub_div, div_self (ne_of_gt hn_pos)]
        rw [h1]
        change ((max k₁ (n - k₁) : ℕ) : ℝ) / (n : ℝ) = _
        rw [Nat.cast_max, max_div_div_right (le_of_lt hn_pos)]
      rw [hm_eq]
      have h2 : |(1 - x) - (1 - (k₁ : ℝ) / (n : ℝ))| ≤ 1 / (n : ℝ) := by
        have : (1 - x) - (1 - (k₁ : ℝ) / (n : ℝ)) = -(x - (k₁ : ℝ) / (n : ℝ)) := by ring
        rw [this, abs_neg]; exact hxk1
      exact le_trans (abs_max_sub_max_le_max x (1 - x) ((k₁ : ℝ) / (n : ℝ)) (1 - (k₁ : ℝ) / (n : ℝ)))
        (max_le hxk1 h2)
    -- Split ∫_{max x (1-x)}^1 = ∫_{max x (1-x)}^{m/n} + ∫_{m/n}^1
    have hsplit_y : ∫ y in (max x (1 - x))..1, F x y =
        (∫ y in (max x (1 - x))..((m : ℝ) / (n : ℝ)), F x y) +
        (∫ y in ((m : ℝ) / (n : ℝ))..1, F x y) :=
      (intervalIntegral.integral_add_adjacent_intervals (hFy_int x _ _) (hFy_int x _ _)).symm
    -- Bound |∫_{max x (1-x)}^{m/n} F x y| ≤ M / n
    have herr_bdry : |∫ y in (max x (1 - x))..((m : ℝ) / (n : ℝ)), F x y| ≤ M / (n : ℝ) := by
      have h1 := ss_abs_intervalIntegral_le (f := F x) (C := M)
        (a := max x (1 - x)) (b := (m : ℝ) / (n : ℝ)) (fun y hy => by
          have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
            have ha0 : (0 : ℝ) ≤ max x (1 - x) := le_max_of_le_left hx01.1
            have ha1 : max x (1 - x) ≤ 1 := max_le hx01.2 (by linarith [hx01.1])
            have hb0 : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by positivity
            have hb1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_le)
            exact ⟨le_trans (le_min ha0 hb0) (le_of_lt hy.1), le_trans hy.2 (max_le ha1 hb1)⟩
          exact hFB x hx01 y hy01)
      calc |∫ y in (max x (1 - x))..((m : ℝ) / (n : ℝ)), F x y|
          ≤ M * |(m : ℝ) / (n : ℝ) - max x (1 - x)| := h1
        _ = M * |max x (1 - x) - (m : ℝ) / (n : ℝ)| := by rw [abs_sub_comm]
        _ ≤ M * (1 / (n : ℝ)) := by gcongr
        _ = M / (n : ℝ) := by ring
    -- Split ∫_{m/n}^1 into sum over k₂ ∈ Icc (m+1) n!
    have hsplit_sum : ∫ y in ((m : ℝ) / (n : ℝ))..1, F x y =
        ∑ k₂ ∈ Finset.Icc (m + 1) n, ∫ y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)), F x y := by
      have hsub := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ => ((m + j : ℕ) : ℝ) / (n : ℝ)) (n := n - m) (f := F x) (μ := MeasureTheory.volume)
        (fun j _ => hFy_int x _ _)
      have ha0 : ((m + 0 : ℕ) : ℝ) / (n : ℝ) = (m : ℝ) / (n : ℝ) := by simp
      have ha1 : ((m + (n - m) : ℕ) : ℝ) / (n : ℝ) = 1 := by
        rw [Nat.add_sub_of_le hm_le, div_self (ne_of_gt hn_pos)]
      rw [ha0, ha1] at hsub
      rw [← hsub]
      refine Finset.sum_bij (fun j _ => m + j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro k₂ hk₂; simp only [Finset.mem_Icc] at hk₂
        refine ⟨k₂ - m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; simp only [Nat.add_sub_cancel]; congr 1
    -- Bound each k₂ piece!
    have herr_sum : |(1 / (n : ℝ)) * ∑ k₂ ∈ Finset.Icc (m + 1) n, F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) -
        ∑ k₂ ∈ Finset.Icc (m + 1) n, ∫ y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)), F x y| ≤
        2 * L / (n : ℝ) := by
      have hterm_eq : ∀ k₂ ∈ Finset.Icc (m + 1) n,
          (1 / (n : ℝ)) * F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) =
            ∫ _y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)),
              F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) := by
        intro k₂ hk₂
        simp only [Finset.mem_Icc] at hk₂
        rw [intervalIntegral.integral_const, smul_eq_mul]
        congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div]; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm_eq, ← Finset.sum_sub_distrib]
      calc |∑ k₂ ∈ Finset.Icc (m + 1) n,
              ((∫ _y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)),
                  F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ))) -
               (∫ y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)), F x y))|
          ≤ ∑ k₂ ∈ Finset.Icc (m + 1) n,
              |(∫ _y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)),
                  F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ))) -
               (∫ y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)), F x y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k₂ ∈ Finset.Icc (m + 1) n, (2 * L / (n : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k₂ hk₂ => ?_
            simp only [Finset.mem_Icc] at hk₂
            rw [← intervalIntegral.integral_sub intervalIntegrable_const (hFy_int x _ _)]
            have hle_ab : ((k₂ - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (k₂ : ℝ) / (n : ℝ) := by
              gcongr; exact_mod_cast Nat.sub_le k₂ 1
            have hsub_len : (k₂ : ℝ) / (n : ℝ) - ((k₂ - 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div]; ring
            have hbound := ss_abs_intervalIntegral_le (C := 2 * L / (n : ℝ))
              (a := ((k₂ - 1 : ℕ) : ℝ) / (n : ℝ)) (b := (k₂ : ℝ) / (n : ℝ))
              (f := fun y => F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) - F x y) (fun y hy => by
                rw [Set.uIoc_of_le hle_ab] at hy
                have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) (le_of_lt hy.1),
                  le_trans hy.2 ((div_le_one hn_pos).mpr (by exact_mod_cast hk₂.2))⟩
                have hk2_01 : ((k₂ : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hk₂.2)⟩
                have hyk2 : |(k₂ : ℝ) / (n : ℝ) - y| ≤ 1 / (n : ℝ) := by
                  rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1, hsub_len]
                calc |F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) - F x y|
                    ≤ L * (|(k₁ : ℝ) / (n : ℝ) - x| + |(k₂ : ℝ) / (n : ℝ) - y|) :=
                      hFL _ hk1_01 _ hk2_01 x hx01 y hy01
                  _ ≤ L * (1 / (n : ℝ) + 1 / (n : ℝ)) := by
                      gcongr; rw [abs_sub_comm]; exact hxk1
                  _ = 2 * L / (n : ℝ) := by ring)
            calc |∫ y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)),
                    (F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) - F x y)|
                ≤ (2 * L / (n : ℝ)) * |(k₂ : ℝ) / (n : ℝ) - ((k₂ - 1 : ℕ) : ℝ) / (n : ℝ)| := hbound
              _ = 2 * L / (n : ℝ) ^ 2 := by rw [hsub_len, abs_of_pos (by positivity)]; ring
        _ = ((Finset.Icc (m + 1) n).card : ℝ) * (2 * L / (n : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 * L / (n : ℝ) ^ 2) := by
            have hcard : (Finset.Icc (m + 1) n).card ≤ n := by rw [Nat.card_Icc]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 2 * L / (n : ℝ) := by field_simp
    rw [hsplit_y, hsplit_sum]
    have htri : (1 / (n : ℝ)) * ∑ k₂ ∈ Finset.Icc (max k₁ (n - k₁) + 1) n, F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) -
        ((∫ y in (max x (1 - x))..((m : ℝ) / (n : ℝ)), F x y) +
          ∑ k₂ ∈ Finset.Icc (m + 1) n, ∫ y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)), F x y) =
        ((1 / (n : ℝ)) * ∑ k₂ ∈ Finset.Icc (m + 1) n, F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) -
          ∑ k₂ ∈ Finset.Icc (m + 1) n, ∫ y in (((k₂ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)), F x y) -
        (∫ y in (max x (1 - x))..((m : ℝ) / (n : ℝ)), F x y) := by ring
    rw [htri]
    calc |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ 2 * L / (n : ℝ) + M / (n : ℝ) := add_le_add herr_sum herr_bdry
      _ = (M + 2 * L) / (n : ℝ) := by ring
  -- Now integrate the x-variable over [0, 1] by splitting into n subintervals!
  let G : ℝ → ℝ := fun x => ∫ y in (max x (1 - x))..1, F x y
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let K : ℝ := M + L + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨ε / (2 * K), by positivity, fun x' hx' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hsplit : G x' - G x =
        (∫ y in (max x' (1 - x'))..(max x (1 - x)), F x' y) +
        (∫ y in (max x (1 - x))..1, (F x' y - F x y)) := by
      simp only [G]
      rw [intervalIntegral.integral_sub (hFy_int x' _ _) (hFy_int x _ _)]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hFy_int x' (max x' (1 - x')) (max x (1 - x))) (hFy_int x' (max x (1 - x)) 1)
      linarith
    rw [hsplit]
    have h1 : |∫ y in (max x' (1 - x'))..(max x (1 - x)), F x' y| ≤ M * |x' - x| := by
      have hb := ss_abs_intervalIntegral_le (C := M) (f := F x')
        (a := max x' (1 - x')) (b := max x (1 - x)) (fun y hy => by
          have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
            have ha0 : 0 ≤ max x' (1 - x') := le_max_of_le_left hx'.1
            have ha1 : max x' (1 - x') ≤ 1 := max_le hx'.2 (by linarith [hx'.1])
            have hb0 : 0 ≤ max x (1 - x) := le_max_of_le_left hx.1
            have hb1 : max x (1 - x) ≤ 1 := max_le hx.2 (by linarith [hx.1])
            exact ⟨le_trans (le_min ha0 hb0) (le_of_lt hy.1), le_trans hy.2 (max_le ha1 hb1)⟩
          exact hFB x' hx' y hy01)
      have hmax : |max x (1 - x) - max x' (1 - x')| ≤ |x' - x| := by
        have h1' : |(1 - x) - (1 - x')| = |x' - x| := by
          have : (1 - x) - (1 - x') = x' - x := by ring
          rw [this]
        calc |max x (1 - x) - max x' (1 - x')|
            ≤ max |x - x'| |(1 - x) - (1 - x')| := abs_max_sub_max_le_max _ _ _ _
          _ = |x' - x| := by rw [abs_sub_comm x x', h1', max_self]
      calc |∫ y in (max x' (1 - x'))..(max x (1 - x)), F x' y|
          ≤ M * |max x (1 - x) - max x' (1 - x')| := hb
        _ ≤ M * |x' - x| := by gcongr
    have h2 : |∫ y in (max x (1 - x))..1, (F x' y - F x y)| ≤ L * |x' - x| := by
      have hle : max x (1 - x) ≤ 1 := max_le hx.2 (by linarith [hx.1])
      have hb := ss_abs_intervalIntegral_le (C := L * |x' - x|)
        (f := fun y => F x' y - F x y) (a := max x (1 - x)) (b := 1) (fun y hy => by
          rw [Set.uIoc_of_le hle] at hy
          have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (le_max_of_le_left hx.1) (le_of_lt hy.1), hy.2⟩
          have hstep := hFL x' hx' y hy01 x hx y hy01
          rw [sub_self, abs_zero, add_zero] at hstep
          exact hstep)
      have hlen : |1 - max x (1 - x)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [le_max_left x (1 - x), hx.1]
      calc |∫ y in (max x (1 - x))..1, (F x' y - F x y)|
          ≤ (L * |x' - x|) * |1 - max x (1 - x)| := hb
        _ ≤ (L * |x' - x|) * 1 := by gcongr
        _ = L * |x' - x| := mul_one _
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ M * |x' - x| + L * |x' - x| := add_le_add h1 h2
      _ = (M + L) * |x' - x| := by ring
      _ ≤ K * |x' - x| := by gcongr; linarith
      _ < K * (ε / (2 * K)) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hG_int : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable G MeasureTheory.volume a b := fun a b ha hb =>
    (hG_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsplit_x : corrKernel (fun x => g.eval x) (fun x => h.eval x) t =
      ∑ k₁ ∈ Finset.Icc 1 n, ∫ x in (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₁ : ℝ) / (n : ℝ)), G x := by
    have hsub := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j : ℝ) / (n : ℝ)) (n := n) (f := G) (μ := MeasureTheory.volume)
      (fun j hj => hG_int _ _ ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast le_of_lt hj)⟩
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hj)⟩)
    simp only [Nat.cast_zero, zero_div, div_self (ne_of_gt hn_pos)] at hsub
    rw [corrKernel, ← hsub]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k₁ hk₁; simp only [Finset.mem_Icc] at hk₁
      exact ⟨k₁ - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; simp
  rw [hsum_eq, hsplit_x]
  have hconst_x : ∀ k₁ ∈ Finset.Icc 1 n,
      (1 / (n : ℝ)) * ((1 / (n : ℝ)) *
        ∑ k₂ ∈ Finset.Icc (max k₁ (n - k₁) + 1) n, F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ))) =
      ∫ _x in (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₁ : ℝ) / (n : ℝ)),
        ((1 / (n : ℝ)) *
          ∑ k₂ ∈ Finset.Icc (max k₁ (n - k₁) + 1) n, F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ))) := by
    intro k₁ hk₁
    simp only [Finset.mem_Icc] at hk₁
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    rw [Nat.cast_sub hk₁.1, Nat.cast_one, sub_div]; ring
  rw [Finset.sum_congr rfl hconst_x, ← Finset.sum_sub_distrib]
  calc |∑ k₁ ∈ Finset.Icc 1 n,
          ((∫ _x in (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₁ : ℝ) / (n : ℝ)),
              ((1 / (n : ℝ)) * ∑ k₂ ∈ Finset.Icc (max k₁ (n - k₁) + 1) n,
                F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)))) -
           (∫ x in (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₁ : ℝ) / (n : ℝ)), G x))|
      ≤ ∑ k₁ ∈ Finset.Icc 1 n,
          |(∫ _x in (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₁ : ℝ) / (n : ℝ)),
              ((1 / (n : ℝ)) * ∑ k₂ ∈ Finset.Icc (max k₁ (n - k₁) + 1) n,
                F ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)))) -
           (∫ x in (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₁ : ℝ) / (n : ℝ)), G x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k₁ ∈ Finset.Icc 1 n, ((M + 2 * L) / (n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun k₁ hk₁ => ?_
        simp only [Finset.mem_Icc] at hk₁
        have ha01 : (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast le_trans (Nat.sub_le k₁ 1) hk₁.2)⟩
        have hb01 : ((k₁ : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hk₁.2)⟩
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (hG_int _ _ ha01 hb01)]
        have hle_ab : ((k₁ - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (k₁ : ℝ) / (n : ℝ) := by
          gcongr; exact_mod_cast Nat.sub_le k₁ 1
        have hsub_len : (k₁ : ℝ) / (n : ℝ) - ((k₁ - 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          rw [Nat.cast_sub hk₁.1, Nat.cast_one, sub_div]; ring
        have hbd := ss_abs_intervalIntegral_le (C := (M + 2 * L) / (n : ℝ))
          (a := ((k₁ - 1 : ℕ) : ℝ) / (n : ℝ)) (b := (k₁ : ℝ) / (n : ℝ))
          (fun x hx => by
            rw [Set.uIoc_of_le hle_ab] at hx
            exact hinner_err k₁ (Finset.mem_Icc.mpr hk₁) x ⟨le_of_lt hx.1, hx.2⟩)
        calc |∫ x in (((k₁ - 1 : ℕ) : ℝ) / (n : ℝ))..((k₁ : ℝ) / (n : ℝ)), _|
            ≤ ((M + 2 * L) / (n : ℝ)) * |(k₁ : ℝ) / (n : ℝ) - ((k₁ - 1 : ℕ) : ℝ) / (n : ℝ)| := hbd
          _ = (M + 2 * L) / (n : ℝ) ^ 2 := by rw [hsub_len, abs_of_pos (by positivity)]; ring
    _ = (M + 2 * L) / (n : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; field_simp

theorem sn_cov_limit (g h : Polynomial ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Filter.Tendsto (fun n : ℕ => snCov (n := n) t (fun x => g.eval x) (fun x => h.eval x))
      Filter.atTop (nhds (corrKernel (fun x => g.eval x) (fun x => h.eval x) t)) := by
  obtain ⟨C, hC, hRiem⟩ := ss_riemann_bound g h t ht
  obtain ⟨Mg, _, hMg, _, hgB, _⟩ := ss_poly_bound_lip g
  obtain ⟨Mh, _, hMh, _, hhB, _⟩ := ss_poly_bound_lip h
  let D : ℝ := C + 5 * Mg * Mh
  have hbound : ∀ n : ℕ, 2 ≤ n →
      |snCov (n := n) t (fun x => g.eval x) (fun x => h.eval x) -
        corrKernel (fun x => g.eval x) (fun x => h.eval x) t| ≤ D / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [ss_snCov_eq_sum hn1]
    set S_trunc : ℝ := ∑ p ∈ ss_pairs n,
      (((if 2 ≤ p.1 then g.eval ((p.1 : ℝ) / (n : ℝ)) else 0) - g.eval ((p.2 : ℝ) / (n : ℝ))) *
       ((if 2 ≤ p.1 then h.eval ((p.1 : ℝ) / (n : ℝ)) else 0) - h.eval ((p.2 : ℝ) / (n : ℝ))) *
       Real.exp (-2 * t * ((p.1 : ℝ) / (n : ℝ)) * ((p.2 : ℝ) / (n : ℝ)))) / ((n : ℝ) ^ 2)
    set S_full : ℝ := ∑ p ∈ ss_pairs n,
      ((g.eval ((p.1 : ℝ) / (n : ℝ)) - g.eval ((p.2 : ℝ) / (n : ℝ))) *
       (h.eval ((p.1 : ℝ) / (n : ℝ)) - h.eval ((p.2 : ℝ) / (n : ℝ))) *
       Real.exp (-2 * t * ((p.1 : ℝ) / (n : ℝ)) * ((p.2 : ℝ) / (n : ℝ)))) / ((n : ℝ) ^ 2)
    have hdiff_one : |S_trunc - S_full| ≤ 5 * Mg * Mh / (n : ℝ) := by
      simp only [S_trunc, S_full, ← Finset.sum_sub_distrib]
      have honly : ∀ p ∈ ss_pairs n, p ≠ (1, n) →
          (((if 2 ≤ p.1 then g.eval ((p.1 : ℝ) / (n : ℝ)) else 0) - g.eval ((p.2 : ℝ) / (n : ℝ))) *
           ((if 2 ≤ p.1 then h.eval ((p.1 : ℝ) / (n : ℝ)) else 0) - h.eval ((p.2 : ℝ) / (n : ℝ))) *
           Real.exp (-2 * t * ((p.1 : ℝ) / (n : ℝ)) * ((p.2 : ℝ) / (n : ℝ)))) / ((n : ℝ) ^ 2) -
          ((g.eval ((p.1 : ℝ) / (n : ℝ)) - g.eval ((p.2 : ℝ) / (n : ℝ))) *
           (h.eval ((p.1 : ℝ) / (n : ℝ)) - h.eval ((p.2 : ℝ) / (n : ℝ))) *
           Real.exp (-2 * t * ((p.1 : ℝ) / (n : ℝ)) * ((p.2 : ℝ) / (n : ℝ)))) / ((n : ℝ) ^ 2) = 0 := by
        intro p hp hne
        rw [ss_mem_pairs] at hp
        have h2 : 2 ≤ p.1 := by
          by_contra hlt; apply hne; exact Prod.ext (by omega) (by omega)
        simp [h2]
      rw [Finset.sum_eq_single (1, n) honly (fun hnot => by
        exfalso; apply hnot; rw [ss_mem_pairs]; omega)]
      simp only [Nat.not_ofNat_le_one, ↓reduceIte, Nat.cast_one, zero_sub, div_self (ne_of_gt hn_pos)]
      have h01 : (1 / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hn1)⟩
      have h101 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have he : |Real.exp (-2 * t * (1 / (n : ℝ)) * 1)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        nlinarith
      have hnum : |((-g.eval 1) * (-h.eval 1) - (g.eval (1 / (n : ℝ)) - g.eval 1) * (h.eval (1 / (n : ℝ)) - h.eval 1)) *
          Real.exp (-2 * t * (1 / (n : ℝ)) * 1)| ≤ 5 * Mg * Mh := by
        rw [abs_mul]
        have h1 : |(-g.eval 1) * (-h.eval 1)| ≤ Mg * Mh := by
          rw [neg_mul_neg, abs_mul]; exact mul_le_mul (hgB 1 h101) (hhB 1 h101) (abs_nonneg _) hMg
        have h2 : |(g.eval (1 / (n : ℝ)) - g.eval 1) * (h.eval (1 / (n : ℝ)) - h.eval 1)| ≤ 4 * Mg * Mh := by
          rw [abs_mul]
          have ha : |g.eval (1 / (n : ℝ)) - g.eval 1| ≤ 2 * Mg := by
            linarith [abs_sub (g.eval (1 / (n : ℝ))) (g.eval 1), hgB _ h01, hgB 1 h101]
          have hb : |h.eval (1 / (n : ℝ)) - h.eval 1| ≤ 2 * Mh := by
            linarith [abs_sub (h.eval (1 / (n : ℝ))) (h.eval 1), hhB _ h01, hhB 1 h101]
          calc |g.eval (1 / (n : ℝ)) - g.eval 1| * |h.eval (1 / (n : ℝ)) - h.eval 1|
              ≤ (2 * Mg) * (2 * Mh) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
            _ = 4 * Mg * Mh := by ring
        calc |(-g.eval 1) * (-h.eval 1) - (g.eval (1 / (n : ℝ)) - g.eval 1) * (h.eval (1 / (n : ℝ)) - h.eval 1)| *
              |Real.exp (-2 * t * (1 / (n : ℝ)) * 1)|
            ≤ (Mg * Mh + 4 * Mg * Mh) * 1 := by
              gcongr; exact le_trans (abs_sub _ _) (add_le_add h1 h2)
          _ = 5 * Mg * Mh := by ring
      have hsub_eq : (-g.eval 1 * -h.eval 1 * Real.exp (-2 * t * (1 / (n : ℝ)) * 1)) / ((n : ℝ) ^ 2) -
          ((g.eval (1 / (n : ℝ)) - g.eval 1) * (h.eval (1 / (n : ℝ)) - h.eval 1) *
            Real.exp (-2 * t * (1 / (n : ℝ)) * 1)) / ((n : ℝ) ^ 2) =
          ((-g.eval 1 * -h.eval 1 - (g.eval (1 / (n : ℝ)) - g.eval 1) * (h.eval (1 / (n : ℝ)) - h.eval 1)) *
            Real.exp (-2 * t * (1 / (n : ℝ)) * 1)) / ((n : ℝ) ^ 2) := by ring
      rw [hsub_eq, abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
      calc _ ≤ (5 * Mg * Mh) / ((n : ℝ) ^ 2) := by gcongr
        _ ≤ (5 * Mg * Mh) / (n : ℝ) := by
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            gcongr; nlinarith
    have hR := hRiem n hn1
    have htri : |S_trunc - corrKernel (fun x => g.eval x) (fun x => h.eval x) t| ≤
        |S_trunc - S_full| + |S_full - corrKernel (fun x => g.eval x) (fun x => h.eval x) t| :=
      abs_sub_le S_trunc S_full _
    calc |S_trunc - corrKernel (fun x => g.eval x) (fun x => h.eval x) t|
        ≤ 5 * Mg * Mh / (n : ℝ) + C / (n : ℝ) := le_trans htri (add_le_add hdiff_one hR)
      _ = D / (n : ℝ) := by simp only [D]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (D / ε)
  refine ⟨max N 2, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hD_lt : D / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : D / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
    linarith [(div_lt_iff₀ hε).mp h1]
  exact lt_of_le_of_lt (hbound n hn2) hD_lt

end
end TothAddCorrProof
