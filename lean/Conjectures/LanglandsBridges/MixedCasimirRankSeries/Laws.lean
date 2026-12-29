import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Poly
import Conjectures.LanglandsBridges.MixedCasimirRankSeries.Part

open scoped BigOperators
open Classical

namespace MixedCasimirRankSeries

-- ============================================================================
-- Main proofs of First Law and Second Law
-- ============================================================================

lemma first_law (c d : ℕ → ℕ → ℕ)
    (hcard : ∀ m l : ℕ, (c m l : ℚ) =
      ∑ P : PartAll m l, (-1 : ℚ) ^ (m + l - P.val.card) *
        ∏ B : ↥P.val, (d B.val.1.card B.val.2.card : ℚ)) :
    ∀ m l : ℕ, 0 < m + l →
      let I := rectPos m l
      let A := ∑ z ∈ I, MvPolynomial.C ((c z.1 z.2 : ℚ) / fac z.1 z.2) * mon z.1 z.2
      let logA := ∑ k ∈ Finset.range (m + l),
        MvPolynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * A ^ (k + 1)
      MvPolynomial.lcoeff ℚ (ix m l) logA =
        (-1 : ℚ) ^ (m + l - 1) * (d m l : ℚ) / fac m l := by
  intro m l hml
  dsimp only
  rw [MvPolynomial.lcoeff_apply]
  let I := rectPos m l
  let u : ℕ × ℕ → ℚ := fun z => (-1 : ℚ) ^ (z.1 + z.2 - 1) * (d z.1 z.2 : ℚ)
  let U : MvPolynomial (Fin 2) ℚ :=
    ∑ z ∈ I, MvPolynomial.C (u z / fac z.1 z.2) * mon z.1 z.2
  let A : MvPolynomial (Fin 2) ℚ :=
    ∑ z ∈ I, MvPolynomial.C ((c z.1 z.2 : ℚ) / fac z.1 z.2) * mon z.1 z.2
  have hU0 : U.coeff 0 = 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hzpos : 0 < z.1 + z.2 := (mem_rectPos_iff.mp hz).2.2
    have hne : ix z.1 z.2 ≠ 0 := by
      intro h0
      have a0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
      have a1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
      simp [ix] at a0 a1
      omega
    simp [mon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, hne]
  have hUk : ∀ (k i j : ℕ), i ≤ m → j ≤ l →
      (U ^ k).coeff (ix i j) =
        ((Nat.factorial k : ℚ) / fac i j) *
          ∑ P ∈ Finset.univ.filter (fun P : PartAll i j => P.val.card = k),
            ∏ B : ↥P.val, u (B.val.1.card, B.val.2.card) := by
    intro k i j hi hj
    have hpow : U ^ k =
        ∑ s : Fin k → ↥I,
          MvPolynomial.C (∏ r : Fin k, (u (s r).val / fac (s r).val.1 (s r).val.2)) *
            mon (∑ r : Fin k, (s r).val.1) (∑ r : Fin k, (s r).val.2) := by
      rw [show U = ∑ z : ↥I, MvPolynomial.C (u z.val / fac z.val.1 z.val.2) * mon z.val.1 z.val.2 from
        (Finset.sum_coe_sort I _).symm]
      rw [Fintype.sum_pow]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
      congr 1
      have hmon_prod : ∀ (k : ℕ) (s : Fin k → ↥I),
          (∏ r : Fin k, mon (s r).val.1 (s r).val.2) =
          mon (∑ r : Fin k, (s r).val.1) (∑ r : Fin k, (s r).val.2) := by
        intro k'
        induction k' with
        | zero => intro _; simp [mon_zero]
        | succ k' ih =>
          intro s'
          rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, ← mon_mul]
          congr 1
          exact ih (fun r => s' r.succ)
      exact hmon_prod k s
    rw [hpow, MvPolynomial.coeff_sum]
    have hterm : ∀ s : Fin k → ↥I,
        (MvPolynomial.C (∏ r : Fin k, (u (s r).val / fac (s r).val.1 (s r).val.2)) *
          mon (∑ r : Fin k, (s r).val.1) (∑ r : Fin k, (s r).val.2)).coeff (ix i j) =
        if (∑ r : Fin k, (s r).val.1) = i ∧ (∑ r : Fin k, (s r).val.2) = j then
          (∏ r : Fin k, u (s r).val) / (∏ r : Fin k, fac (s r).val.1 (s r).val.2)
        else 0 := by
      intro s
      rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial, Finset.prod_div_distrib]
      simp only [ix_eq_iff]
      split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_filter]
    have hfac_ne : fac i j ≠ 0 := fac_ne_zero i j
    have hsum_ord :
        (∑ s ∈ Finset.univ.filter (fun s : Fin k → ↥I =>
            (∑ r : Fin k, (s r).val.1) = i ∧ (∑ r : Fin k, (s r).val.2) = j),
          (∏ r : Fin k, u (s r).val) / (∏ r : Fin k, fac (s r).val.1 (s r).val.2) * fac i j) =
        ∑ B : OrdPart i j k, ∏ r : Fin k, u ((B.val r).1.card, (B.val r).2.card) := by
      have hterm2 : ∀ s ∈ Finset.univ.filter (fun s : Fin k → ↥I =>
            (∑ r : Fin k, (s r).val.1) = i ∧ (∑ r : Fin k, (s r).val.2) = j),
          (∏ r : Fin k, u (s r).val) / (∏ r : Fin k, fac (s r).val.1 (s r).val.2) * fac i j =
          ∑ B ∈ Finset.univ.filter (fun B : OrdPart i j k =>
              ∀ r, ((B.val r).1.card, (B.val r).2.card) = (s r).val),
            ∏ r : Fin k, u ((B.val r).1.card, (B.val r).2.card) := by
        intro s hs
        have hss := (Finset.mem_filter.mp hs).2
        have hpos : ∀ r : Fin k, 0 < (s r).val.1 + (s r).val.2 :=
          fun r => (mem_rectPos_iff.mp (s r).property).2.2
        have hcnt := card_ordPart_of_sizes i j k (fun r => (s r).val) hpos hss.1 hss.2
        have hprod_ne : (∏ r : Fin k, fac (s r).val.1 (s r).val.2) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r _ => fac_ne_zero _ _
        have hconst : ∀ B ∈ Finset.univ.filter (fun B : OrdPart i j k =>
              ∀ r, ((B.val r).1.card, (B.val r).2.card) = (s r).val),
            (∏ r : Fin k, u ((B.val r).1.card, (B.val r).2.card)) = ∏ r : Fin k, u (s r).val := by
          intro B hB
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [(Finset.mem_filter.mp hB).2 r]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← hcnt]
        field_simp
      rw [Finset.sum_congr rfl hterm2]
      let toS : OrdPart i j k → (Fin k → ↥I) := fun B r =>
        ⟨((B.val r).1.card, (B.val r).2.card),
          mem_rectPos_iff.mpr
            ⟨le_trans (by simpa using Finset.card_le_univ (B.val r).1) hi,
             le_trans (by simpa using Finset.card_le_univ (B.val r).2) hj,
             B.property.1 r⟩⟩
      have hmaps : ∀ B : OrdPart i j k,
          toS B ∈ Finset.univ.filter (fun s : Fin k → ↥I =>
            (∑ r : Fin k, (s r).val.1) = i ∧ (∑ r : Fin k, (s r).val.2) = j) := by
        intro B
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · have h1 := (partAll_sum_cards (ordToPartAll B)).1
          rw [← h1]
          symm
          refine Finset.sum_bij (fun x _ => (Finset.mem_image.mp x.property).choose) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ heq
            have hx1 := (Finset.mem_image.mp x₁.property).choose_spec.2
            have hx2 := (Finset.mem_image.mp x₂.property).choose_spec.2
            exact Subtype.ext (hx1.symm.trans (by rw [heq]; exact hx2))
          · intro r _
            refine ⟨⟨B.val r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩, Finset.mem_univ _, ?_⟩
            exact ordPart_injective B (Finset.mem_image.mp (Finset.mem_image_of_mem _ (Finset.mem_univ r))).choose_spec.2
          · intro x _
            have hx := (Finset.mem_image.mp x.property).choose_spec.2
            dsimp only [toS]
            rw [hx]
        · have h2 := (partAll_sum_cards (ordToPartAll B)).2
          rw [← h2]
          symm
          refine Finset.sum_bij (fun x _ => (Finset.mem_image.mp x.property).choose) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ heq
            have hx1 := (Finset.mem_image.mp x₁.property).choose_spec.2
            have hx2 := (Finset.mem_image.mp x₂.property).choose_spec.2
            exact Subtype.ext (hx1.symm.trans (by rw [heq]; exact hx2))
          · intro r _
            refine ⟨⟨B.val r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩, Finset.mem_univ _, ?_⟩
            exact ordPart_injective B (Finset.mem_image.mp (Finset.mem_image_of_mem _ (Finset.mem_univ r))).choose_spec.2
          · intro x _
            have hx := (Finset.mem_image.mp x.property).choose_spec.2
            dsimp only [toS]
            rw [hx]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.filter (fun s : Fin k → ↥I =>
          (∑ r : Fin k, (s r).val.1) = i ∧ (∑ r : Fin k, (s r).val.2) = j))
        (g := toS) (fun B _ => hmaps B)]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext B
      simp [toS, funext_iff, Subtype.ext_iff]
    have hord_to_part :
        (∑ B : OrdPart i j k, ∏ r : Fin k, u ((B.val r).1.card, (B.val r).2.card)) =
        (Nat.factorial k : ℚ) *
          ∑ P ∈ Finset.univ.filter (fun P : PartAll i j => P.val.card = k),
            ∏ B : ↥P.val, u (B.val.1.card, B.val.2.card) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.filter (fun P : PartAll i j => P.val.card = k))
        (g := ordToPartAll) (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ordToPartAll_card B⟩)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hPk : P.val.card = k := (Finset.mem_filter.mp hP).2
      have hconst : ∀ B ∈ Finset.univ.filter (fun B : OrdPart i j k => ordToPartAll B = P),
          (∏ r : Fin k, u ((B.val r).1.card, (B.val r).2.card)) =
          ∏ b : ↥P.val, u (b.val.1.card, b.val.2.card) := by
        intro B hB
        have hBP : (ordToPartAll B).val = P.val := congrArg Subtype.val (Finset.mem_filter.mp hB).2
        refine Finset.prod_bij
          (fun r _ => ⟨B.val r, by rw [← hBP]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ _ r₂ _ h => ordPart_injective B (congrArg Subtype.val h))
          (fun b _ => by
            have hb : b.val ∈ (ordToPartAll B).val := by rw [hBP]; exact b.property
            obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hb
            exact ⟨r, Finset.mem_univ _, Subtype.ext hr⟩)
          (fun _ _ => rfl)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfib_card : (Finset.univ.filter (fun B : OrdPart i j k => ordToPartAll B = P)).card =
          Nat.factorial k := by
        have hcard_eq : Fintype.card (Fin k ≃ ↥P.val) = Nat.factorial k := by
          rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hPk])), Fintype.card_fin]
        rw [← hcard_eq, ← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨B, hB⟩ =>
              have hBP : (ordToPartAll B).val = P.val := congrArg Subtype.val (Finset.mem_filter.mp hB).2
              Equiv.ofBijective
                (fun r => ⟨B.val r, by rw [← hBP]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
                ((Fintype.bijective_iff_injective_and_card _).mpr
                  ⟨fun r₁ r₂ h => ordPart_injective B (congrArg Subtype.val h), by simp [hPk]⟩)
            invFun := fun e =>
              ⟨⟨fun r => (e r).val,
                fun r => P.property.1 (e r).val (e r).property,
                fun a => by
                  obtain ⟨b, hb, huniq⟩ := P.property.2.1 a
                  refine ⟨e.symm b, by simpa using hb, fun r hr => ?_⟩
                  have hrb : e r = b := huniq (e r) hr
                  exact (e.symm_apply_apply r).symm.trans (congrArg e.symm hrb),
                fun a => by
                  obtain ⟨b, hb, huniq⟩ := P.property.2.2 a
                  refine ⟨e.symm b, by simpa using hb, fun r hr => ?_⟩
                  have hrb : e r = b := huniq (e r) hr
                  exact (e.symm_apply_apply r).symm.trans (congrArg e.symm hrb)⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                 apply Subtype.ext; ext x
                 simp only [ordToPartAll, Finset.mem_image, Finset.mem_univ, true_and]
                 constructor
                 · rintro ⟨r, rfl⟩; exact (e r).property
                 · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩
            left_inv := fun ⟨B, _⟩ => by apply Subtype.ext; apply Subtype.ext; funext r; rfl
            right_inv := fun e => by apply Equiv.ext; intro r; rfl }
      rw [hfib_card]
    have hmul_div : (∑ s ∈ Finset.univ.filter (fun s : Fin k → ↥I =>
            (∑ r : Fin k, (s r).val.1) = i ∧ (∑ r : Fin k, (s r).val.2) = j),
          (∏ r : Fin k, u (s r).val) / (∏ r : Fin k, fac (s r).val.1 (s r).val.2)) * fac i j =
        (Nat.factorial k : ℚ) *
          ∑ P ∈ Finset.univ.filter (fun P : PartAll i j => P.val.card = k),
            ∏ B : ↥P.val, u (B.val.1.card, B.val.2.card) := by
      rw [Finset.sum_mul, hsum_ord, hord_to_part]
    have hfinal : ((Nat.factorial k : ℚ) *
          ∑ P ∈ Finset.univ.filter (fun P : PartAll i j => P.val.card = k),
            ∏ B : ↥P.val, u (B.val.1.card, B.val.2.card)) / fac i j =
        (∑ s ∈ Finset.univ.filter (fun s : Fin k → ↥I =>
            (∑ r : Fin k, (s r).val.1) = i ∧ (∑ r : Fin k, (s r).val.2) = j),
          (∏ r : Fin k, u (s r).val) / (∏ r : Fin k, fac (s r).val.1 (s r).val.2)) := by
      rw [← hmul_div, mul_div_cancel_right₀ _ hfac_ne]
    rw [← hfinal]
    ring
  have hAgreeA : AgreeLe m l A (Polynomial.aeval U (expPoly (m + l) - 1)) := by
    intro i j hi hj
    rw [map_sub, map_one]
    have haeval_exp : Polynomial.aeval U (expPoly (m + l)) =
        ∑ k ∈ Finset.range (m + l + 1), MvPolynomial.C ((Nat.factorial k : ℚ)⁻¹) * U ^ k := by
      unfold expPoly
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [MvPolynomial.algebraMap_eq]
    rw [haeval_exp, MvPolynomial.coeff_sub]
    conv_rhs => rw [MvPolynomial.coeff_sum]
    have hsum_exp : (∑ k ∈ Finset.range (m + l + 1),
        (MvPolynomial.C ((Nat.factorial k : ℚ)⁻¹) * U ^ k).coeff (ix i j)) =
        (c i j : ℚ) / fac i j := by
      have hterm : ∀ k ∈ Finset.range (m + l + 1),
          (MvPolynomial.C ((Nat.factorial k : ℚ)⁻¹) * U ^ k).coeff (ix i j) =
          (1 / fac i j) *
            ∑ P ∈ Finset.univ.filter (fun P : PartAll i j => P.val.card = k),
              ∏ B : ↥P.val, u (B.val.1.card, B.val.2.card) := by
        intro k _
        rw [MvPolynomial.coeff_C_mul, hUk k i j hi hj]
        have hkf : (Nat.factorial k : ℚ) ≠ 0 := by positivity
        field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hpart : (∑ k ∈ Finset.range (m + l + 1),
          ∑ P ∈ Finset.univ.filter (fun P : PartAll i j => P.val.card = k),
            ∏ B : ↥P.val, u (B.val.1.card, B.val.2.card)) =
          ∑ P : PartAll i j, ∏ B : ↥P.val, u (B.val.1.card, B.val.2.card) := by
        exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.range (m + l + 1)) (g := fun P : PartAll i j => P.val.card)
          (f := fun P : PartAll i j => ∏ B : ↥P.val, u (B.val.1.card, B.val.2.card))
          (fun P _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (partAll_card_le P) (by omega))))
      rw [hpart]
      have hu_eq : ∀ P : PartAll i j,
          (∏ B : ↥P.val, u (B.val.1.card, B.val.2.card)) =
          (-1 : ℚ) ^ (i + j - P.val.card) * ∏ B : ↥P.val, (d B.val.1.card B.val.2.card : ℚ) := by
        intro P
        simp only [u, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, partAll_block_sum_sub_one]
      simp_rw [hu_eq, ← hcard i j]
      ring
    rw [hsum_exp]
    by_cases hij : 0 < i + j
    · have hmem : (i, j) ∈ I := mem_rectPos_iff.mpr ⟨hi, hj, hij⟩
      have hAcoeff : A.coeff (ix i j) = (c i j : ℚ) / fac i j := by
        unfold A
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (i, j)]
        · rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial]; simp
        · intro z _ hne
          rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial]
          simp only [ix_eq_iff]
          have : ¬ (z.1 = i ∧ z.2 = j) := fun ⟨a, b⟩ => hne (Prod.ext a b)
          simp [this]
        · intro hnot; exfalso; exact hnot hmem
      have hne0 : ix i j ≠ 0 := by
        intro h0
        have a0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
        have a1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
        simp [ix] at a0 a1
        omega
      simp [hAcoeff, MvPolynomial.coeff_one, hne0.symm]
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      have hA0 : A.coeff (ix 0 0) = 0 := by
        unfold A
        rw [ix_zero, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hzpos : 0 < z.1 + z.2 := (mem_rectPos_iff.mp hz).2.2
        have hne : ix z.1 z.2 ≠ 0 := by
          intro h0
          have a0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
          have a1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
          simp [ix] at a0 a1; omega
        simp [mon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, hne]
      have hc0 : (c 0 0 : ℚ) = 1 := by
        rw [hcard 0 0]
        let P0 : PartAll 0 0 := ⟨∅, by simp, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
        have huniq : (Finset.univ : Finset (PartAll 0 0)) = {P0} := by
          ext P
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          apply Subtype.ext
          rw [Finset.eq_empty_iff_forall_notMem]
          intro B hB
          have hpos := P.property.1 B hB
          have h1 : B.1 = ∅ := Finset.eq_empty_of_isEmpty B.1
          have h2 : B.2 = ∅ := Finset.eq_empty_of_isEmpty B.2
          simp [h1, h2] at hpos
        rw [huniq, Finset.sum_singleton]
        simp [P0]
      rw [hA0, hc0, ix_zero]
      simp [fac]
  have hlog_eq : AgreeLe m l
      (∑ k ∈ Finset.range (m + l), MvPolynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * A ^ (k + 1))
      (Polynomial.aeval U (logPoly (m + l))) := by
    unfold logPoly
    rw [map_sum]
    refine agreeLe_sum fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact agreeLe_smul _ (agreeLe_pow hAgreeA (k + 1))
  rw [hlog_eq m l (le_refl m) (le_refl l), aeval_logPoly_coeff hml U hU0]
  unfold U
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (m, l)]
  · simp [mon, u, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  · intro z _ hne
    rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial]
    simp only [ix_eq_iff]
    have : ¬ (z.1 = m ∧ z.2 = l) := fun ⟨a, b⟩ => hne (Prod.ext a b)
    simp [this]
  · intro hnot
    exfalso; apply hnot
    exact mem_rectPos_iff.mpr ⟨le_refl m, le_refl l, hml⟩

lemma second_law (c h : ℕ → ℕ → ℕ) (hc00 : c 0 0 = 1)
    (havg : ∀ i j : ℕ, (c i j : ℚ) =
      ∑ P : PartAll i j,
        (∏ z ∈ rectPos i j, (fac z.1 z.2) ^ (typeOf P z) *
          (if (z.1 + z.2) % 2 = 0
           then (-1 : ℚ) ^ (typeOf P z) * ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : ℚ) - (r : ℚ))
           else ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : ℚ) + (r : ℚ)))) / fac i j) :
    ∀ m l : ℕ, 0 < m + l →
      let I := rectPos m l
      let B := 1 + ∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2
      let factors := fun t : ℕ => ∏ z ∈ I,
        if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (h z.1 z.2) else 1
      MvPolynomial.lcoeff ℚ (ix m l) (B * factors 1) =
        MvPolynomial.lcoeff ℚ (ix m l) (factors 0) := by
  intro m l hml
  dsimp only
  rw [MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
  let I := rectPos m l
  let N := m + l
  let B : MvPolynomial (Fin 2) ℚ := 1 + ∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2
  let wType : (ℕ × ℕ) → ℕ → ℚ := fun z k =>
    if (z.1 + z.2) % 2 = 0 then wEven (h z.1 z.2) k else wOdd (h z.1 z.2) k
  let polyOf : (ℕ × ℕ) → MvPolynomial (Fin 2) ℚ := fun z =>
    if (z.1 + z.2) % 2 = 0 then Polynomial.aeval (mon z.1 z.2) (evenPoly (h z.1 z.2) N)
    else Polynomial.aeval (mon z.1 z.2) (oddPoly (h z.1 z.2) N)
  let Q : MvPolynomial (Fin 2) ℚ := ∏ z ∈ I, polyOf z
  have hBQ : AgreeLe m l B Q := by
    intro i j hi hj
    have hBcoeff : B.coeff (ix i j) = (c i j : ℚ) := by
      have hadd : B.coeff (ix i j) = (1 : MvPolynomial (Fin 2) ℚ).coeff (ix i j) +
          (∑ z ∈ I, MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2).coeff (ix i j) := by
        simp [B]
      rw [hadd, MvPolynomial.coeff_sum]
      by_cases hij : 0 < i + j
      · have hne0 : ix i j ≠ 0 := by
          intro h0
          have a0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
          have a1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
          simp [ix] at a0 a1; omega
        have hmem : (i, j) ∈ I := mem_rectPos_iff.mpr ⟨hi, hj, hij⟩
        simp only [MvPolynomial.coeff_one, hne0.symm, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (i, j)]
        · rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial]; simp
        · intro z _ hne
          rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial]
          simp only [ix_eq_iff]
          have : ¬ (z.1 = i ∧ z.2 = j) := fun ⟨a, b⟩ => hne (Prod.ext a b)
          simp [this]
        · intro hnot; exfalso; exact hnot hmem
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        simp only [ix_zero, MvPolynomial.coeff_one, ↓reduceIte]
        have hs0 : (∑ z ∈ I, (MvPolynomial.C (c z.1 z.2 : ℚ) * mon z.1 z.2).coeff 0) = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have hzpos : 0 < z.1 + z.2 := (mem_rectPos_iff.mp hz).2.2
          have hne : ix z.1 z.2 ≠ 0 := by
            intro h0
            have a0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
            have a1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
            simp [ix] at a0 a1; omega
          rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial]
          simp [hne]
        rw [hs0, add_zero, hc00, Nat.cast_one]
    rw [hBcoeff]
    have hpoly_eq : ∀ z : ↥I, polyOf z.val =
        ∑ k : Fin (N + 1), MvPolynomial.C (wType z.val k.val) * (mon z.val.1 z.val.2) ^ k.val := by
      intro z
      unfold polyOf wType
      split_ifs
      · unfold evenPoly
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [MvPolynomial.algebraMap_eq]
      · unfold oddPoly
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [MvPolynomial.algebraMap_eq]
    have hQexp : Q = ∑ κ : ↥I → Fin (N + 1),
        MvPolynomial.C (∏ z : ↥I, wType z.val (κ z).val) *
          mon (∑ z : ↥I, (κ z).val * z.val.1) (∑ z : ↥I, (κ z).val * z.val.2) := by
      unfold Q
      rw [← Finset.prod_coe_sort I polyOf]
      simp_rw [hpoly_eq]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
      congr 1
      have hmon_prod : ∀ (S : Finset ↥I),
          (∏ z ∈ S, (mon z.val.1 z.val.2) ^ (κ z).val) =
          mon (∑ z ∈ S, (κ z).val * z.val.1) (∑ z ∈ S, (κ z).val * z.val.2) := by
        intro S
        induction S using Finset.induction with
        | empty => simp [mon_zero]
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, mon_pow, mon_mul]
      exact hmon_prod Finset.univ
    rw [hQexp, MvPolynomial.coeff_sum]
    have hQterm : ∀ κ : ↥I → Fin (N + 1),
        (MvPolynomial.C (∏ z : ↥I, wType z.val (κ z).val) *
          mon (∑ z : ↥I, (κ z).val * z.val.1) (∑ z : ↥I, (κ z).val * z.val.2)).coeff (ix i j) =
        if (∑ z : ↥I, (κ z).val * z.val.1) = i ∧ (∑ z : ↥I, (κ z).val * z.val.2) = j then
          ∏ z : ↥I, wType z.val (κ z).val
        else 0 := by
      intro κ
      rw [MvPolynomial.coeff_C_mul, mon, MvPolynomial.coeff_monomial]
      simp only [ix_eq_iff]
      split_ifs <;> simp
    simp_rw [hQterm, ← Finset.sum_filter]
    rw [havg i j]
    let Iij := rectPos i j
    have hsub : Iij ⊆ I := by
      intro z hz
      have ⟨h1, h2, h3⟩ := mem_rectPos_iff.mp hz
      exact mem_rectPos_iff.mpr ⟨le_trans h1 hi, le_trans h2 hj, h3⟩
    let toK : PartAll i j → (↥I → Fin (N + 1)) := fun P z =>
      ⟨typeOf P z.val, Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _)
        (by simpa [Fintype.card_coe] using le_trans (partAll_card_le P) (by omega)))⟩
    have htoK_mem : ∀ P : PartAll i j,
        toK P ∈ Finset.univ.filter (fun κ : ↥I → Fin (N + 1) =>
          (∑ z : ↥I, (κ z).val * z.val.1) = i ∧ (∑ z : ↥I, (κ z).val * z.val.2) = j) := by
      intro P
      rw [Finset.mem_filter]
      have hzero_out : ∀ z ∈ I, z ∉ Iij → typeOf P z = 0 := by
        intro z _ hznot
        unfold typeOf blkFiber
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B _ heq
        apply hznot
        rw [← heq]
        exact partAll_blk_mem_rectPos P B
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have h1 := (typeOf_sum_mul P).1
        rw [← h1, Finset.sum_coe_sort I (fun z => typeOf P z * z.1)]
        symm
        exact Finset.sum_subset hsub (fun z hzI hznot => by rw [hzero_out z hzI hznot, zero_mul])
      · have h2 := (typeOf_sum_mul P).2
        rw [← h2, Finset.sum_coe_sort I (fun z => typeOf P z * z.2)]
        symm
        exact Finset.sum_subset hsub (fun z hzI hznot => by rw [hzero_out z hzI hznot, zero_mul])
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := toK) (fun P _ => htoK_mem P)]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    have hκs := (Finset.mem_filter.mp hκ).2
    have hκ_out : ∀ z : ↥I, z.val ∉ Iij → (κ z).val = 0 := by
      intro z hznot
      by_contra hne
      have hpos : 1 ≤ (κ z).val := Nat.pos_of_ne_zero hne
      have hz1 : z.val.1 ≤ (κ z).val * z.val.1 := Nat.le_mul_of_pos_left _ hpos
      have hz2 : z.val.2 ≤ (κ z).val * z.val.2 := Nat.le_mul_of_pos_left _ hpos
      have hle1 : (κ z).val * z.val.1 ≤ i := by
        rw [← hκs.1]
        exact Finset.single_le_sum (f := fun z : ↥I => (κ z).val * z.val.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
      have hle2 : (κ z).val * z.val.2 ≤ j := by
        rw [← hκs.2]
        exact Finset.single_le_sum (f := fun z : ↥I => (κ z).val * z.val.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
      have hzpos : 0 < z.val.1 + z.val.2 := (mem_rectPos_iff.mp z.property).2.2
      apply hznot
      exact mem_rectPos_iff.mpr ⟨le_trans hz1 hle1, le_trans hz2 hle2, hzpos⟩
    let κext : ℕ × ℕ → ℕ := fun z => if hz : z ∈ I then (κ ⟨z, hz⟩).val else 0
    have hκm : (∑ z ∈ Iij, κext z * z.1) = i := by
      rw [← hκs.1]
      have h1 : (∑ z ∈ Iij, κext z * z.1) = ∑ z ∈ I, κext z * z.1 := by
        refine Finset.sum_subset hsub fun z hzI hznot => ?_
        simp [κext, hzI, hκ_out ⟨z, hzI⟩ hznot]
      rw [h1, ← Finset.sum_coe_sort I (fun z => κext z * z.1)]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [κext, z.property]
    have hκl : (∑ z ∈ Iij, κext z * z.2) = j := by
      rw [← hκs.2]
      have h1 : (∑ z ∈ Iij, κext z * z.2) = ∑ z ∈ I, κext z * z.2 := by
        refine Finset.sum_subset hsub fun z hzI hznot => ?_
        simp [κext, hzI, hκ_out ⟨z, hzI⟩ hznot]
      rw [h1, ← Finset.sum_coe_sort I (fun z => κext z * z.2)]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [κext, z.property]
    have hcnt := card_partAll_of_type i j κext hκm hκl
    have hfilt_eq : Finset.univ.filter (fun P : PartAll i j => toK P = κ) =
        Finset.univ.filter (fun P : PartAll i j => ∀ z ∈ Iij, typeOf P z = κext z) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hP z hz
        have := congrFun hP ⟨z, hsub hz⟩
        simpa [toK, κext, hsub hz, Fin.ext_iff] using this
      · intro hP
        funext z
        apply Fin.ext
        by_cases hz : z.val ∈ Iij
        · have := hP z.val hz
          simpa [toK, κext, z.property] using this
        · have h0 : typeOf P z.val = 0 := by
            unfold typeOf blkFiber
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro B _ heq
            exact hz (heq ▸ partAll_blk_mem_rectPos P B)
          simpa [toK, hκ_out z hz] using h0
    have hconst : ∀ P ∈ Finset.univ.filter (fun P : PartAll i j => toK P = κ),
        (∏ z ∈ Iij, (fac z.1 z.2) ^ (typeOf P z) *
          (if (z.1 + z.2) % 2 = 0
           then (-1 : ℚ) ^ (typeOf P z) * ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : ℚ) - (r : ℚ))
           else ∏ r ∈ Finset.range (typeOf P z), ((h z.1 z.2 : ℚ) + (r : ℚ)))) / fac i j =
        (∏ z ∈ Iij, ((Nat.factorial (κext z) : ℚ) * (fac z.1 z.2) ^ (κext z)) * wType z (κext z)) / fac i j := by
      intro P hP
      have hPt : ∀ z ∈ Iij, typeOf P z = κext z :=
        (Finset.mem_filter.mp (hfilt_eq ▸ hP)).2
      congr 1
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [hPt z hz]
      have hkf : (Nat.factorial (κext z) : ℚ) ≠ 0 := by positivity
      unfold wType wEven wOdd
      split_ifs <;> field_simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfilt_eq]
    rw [Finset.prod_mul_distrib]
    have hfac_ne : fac i j ≠ 0 := fac_ne_zero i j
    have hlhs : ((Finset.univ.filter (fun P : PartAll i j => ∀ z ∈ Iij, typeOf P z = κext z)).card : ℚ) *
        (((∏ z ∈ Iij, (Nat.factorial (κext z) : ℚ) * (fac z.1 z.2) ^ (κext z)) *
          ∏ z ∈ Iij, wType z (κext z)) / fac i j) =
        ∏ z ∈ Iij, wType z (κext z) := by
      calc ((Finset.univ.filter (fun P : PartAll i j => ∀ z ∈ Iij, typeOf P z = κext z)).card : ℚ) *
            (((∏ z ∈ Iij, (Nat.factorial (κext z) : ℚ) * (fac z.1 z.2) ^ (κext z)) *
              ∏ z ∈ Iij, wType z (κext z)) / fac i j)
          = (((Finset.univ.filter (fun P : PartAll i j => ∀ z ∈ Iij, typeOf P z = κext z)).card : ℚ) *
              (∏ z ∈ Iij, (Nat.factorial (κext z) : ℚ) * (fac z.1 z.2) ^ (κext z))) *
              (∏ z ∈ Iij, wType z (κext z)) / fac i j := by ring
        _ = fac i j * (∏ z ∈ Iij, wType z (κext z)) / fac i j := by rw [hcnt]
        _ = ∏ z ∈ Iij, wType z (κext z) := mul_div_cancel_left₀ _ hfac_ne
    rw [hlhs]
    have hprod_ext : (∏ z ∈ Iij, wType z (κext z)) = ∏ z ∈ I, wType z (κext z) := by
      refine Finset.prod_subset hsub fun z hzI hznot => ?_
      have h0 : κext z = 0 := by simp [κext, hzI, hκ_out ⟨z, hzI⟩ hznot]
      rw [h0]
      unfold wType
      split_ifs <;> simp [wEven_zero_right, wOdd_zero_right]
    rw [hprod_ext, ← Finset.prod_coe_sort I (fun z => wType z (κext z))]
    refine Finset.prod_congr rfl fun z _ => ?_
    simp [κext, z.property]
  let factors := fun t : ℕ => ∏ z ∈ I,
    if (z.1 + z.2) % 2 = t then (1 - mon z.1 z.2) ^ (h z.1 z.2) else 1
  have hQ_mul : AgreeLe m l (Q * factors 1) (factors 0) := by
    unfold Q factors
    rw [← Finset.prod_mul_distrib]
    refine agreeLe_prod fun z hz => ?_
    have hzpos : 0 < z.1 + z.2 := (mem_rectPos_iff.mp hz).2.2
    unfold polyOf
    rcases Nat.mod_two_eq_zero_or_one (z.1 + z.2) with hpar | hpar
    · simp only [hpar, ↓reduceIte, zero_ne_one, mul_one]
      have h1 := aeval_mon_agreeLe_of_coeff_eq (m := m) (l := l) hzpos
        ((1 - Polynomial.X : Polynomial ℚ) ^ (h z.1 z.2))
        (evenPoly (h z.1 z.2) N)
        (coeff_one_sub_X_pow_eq_evenPoly (h z.1 z.2) N)
      have h2 : Polynomial.aeval (mon z.1 z.2) ((1 - Polynomial.X : Polynomial ℚ) ^ (h z.1 z.2)) =
          (1 - mon z.1 z.2) ^ (h z.1 z.2) := by simp
      rw [h2] at h1
      exact agreeLe_symm h1
    · simp only [hpar, one_ne_zero, ↓reduceIte]
      have h1 := aeval_mon_agreeLe_of_coeff_eq (m := m) (l := l) hzpos
        ((1 - Polynomial.X : Polynomial ℚ) ^ (h z.1 z.2) * oddPoly (h z.1 z.2) N)
        (1 : Polynomial ℚ)
        (fun n hn => by
          rw [coeff_one_sub_X_pow_mul_oddPoly (h z.1 z.2) N n hn, Polynomial.coeff_one])
      have h2 : Polynomial.aeval (mon z.1 z.2)
          ((1 - Polynomial.X : Polynomial ℚ) ^ (h z.1 z.2) * oddPoly (h z.1 z.2) N) =
          (1 - mon z.1 z.2) ^ (h z.1 z.2) * Polynomial.aeval (mon z.1 z.2) (oddPoly (h z.1 z.2) N) := by
        simp
      have h3 : Polynomial.aeval (mon z.1 z.2) (1 : Polynomial ℚ) = 1 := by simp
      rw [h2, h3, mul_comm] at h1
      exact h1
  have hfinal := agreeLe_trans (agreeLe_mul hBQ (agreeLe_refl m l (factors 1))) hQ_mul
  exact hfinal m l (le_refl m) (le_refl l)

end MixedCasimirRankSeries
