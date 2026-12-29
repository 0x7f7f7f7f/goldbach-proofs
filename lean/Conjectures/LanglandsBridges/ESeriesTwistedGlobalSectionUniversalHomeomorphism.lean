import Mathlib

open scoped BigOperators

namespace Conjectures.LanglandsBridges.ESeriesTwistedHelper

/-- In characteristic 2, `(x + y) ^ 2 = x ^ 2 + y ^ 2`. -/
lemma add_sq_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
    _ = x ^ 2 + 0 * x * y + y ^ 2 := by rw [h2]
    _ = x ^ 2 + y ^ 2 := by ring

lemma add_pow4_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  have h1 : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
  rw [h1, add_sq_char2, add_sq_char2]
  ring

lemma add_pow8_char2 {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 8 = x ^ 8 + y ^ 8 := by
  have h1 : (x + y) ^ 8 = ((x + y) ^ 4) ^ 2 := by ring
  rw [h1, add_pow4_char2, add_sq_char2]
  ring

lemma sum_pow4_char2 {R ι : Type*} [CommRing R] [CharP R 2] (s : Finset ι) (g : ι → R) :
    (∑ i ∈ s, g i) ^ 4 = ∑ i ∈ s, (g i) ^ 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow4_char2, ih]

/-- For a univariate polynomial ring `R[X]` and `c : R`, `g = X^2 + C c` is monic of degree 2,
and every `p : R[X]` has a unique representation `p = q₀.comp g + q₁.comp g * X`. -/
lemma existsUnique_rep_sq_add_C {R : Type*} [CommRing R] [IsDomain R] (c : R)
    (p : Polynomial R) :
    ∃! q : Fin 2 → Polynomial R,
      p = (q 0).comp (Polynomial.X ^ 2 + Polynomial.C c) +
          (q 1).comp (Polynomial.X ^ 2 + Polynomial.C c) * Polynomial.X := by
  let g : Polynomial R := Polynomial.X ^ 2 + Polynomial.C c
  have hg_monic : g.Monic := by
    have hX2 : (Polynomial.X ^ 2 : Polynomial R).Monic := Polynomial.monic_X_pow 2
    have hdeg : (Polynomial.C c : Polynomial R).degree < (Polynomial.X ^ 2 : Polynomial R).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast)
    exact hX2.add_of_left hdeg
  have hg_natDeg : g.natDegree = 2 := by
    have hdeg : (Polynomial.C c : Polynomial R).natDegree < (Polynomial.X ^ 2 : Polynomial R).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  -- Existence by strong induction on `p.natDegree`
  have hex : ∀ n : ℕ, ∀ f : Polynomial R, f.natDegree ≤ n →
      ∃ q : Fin 2 → Polynomial R, f = (q 0).comp g + (q 1).comp g * Polynomial.X := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f hf
      by_cases hlt : f.natDegree < 2
      · refine ⟨fun i => Polynomial.C (f.coeff i.val), ?_⟩
        ext k
        simp only [Polynomial.C_comp, Polynomial.coeff_add, Polynomial.coeff_C,
          Polynomial.coeff_C_mul_X]
        match k with
        | 0 => simp
        | 1 => simp
        | k + 2 =>
          have h0 : f.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h0]
      · have hge2 : 2 ≤ f.natDegree := by omega
        let f₁ := f /ₘ g
        let f₀ := f %ₘ g
        have hdiv : f₀ + g * f₁ = f := Polynomial.modByMonic_add_div f g
        have hf₀_lt : f₀.natDegree < 2 := by
          by_cases hf₀ : f₀ = 0
          · simp [hf₀]
          · have hdeg := Polynomial.degree_modByMonic_lt f hg_monic
            rw [Polynomial.degree_eq_natDegree hf₀, Polynomial.degree_eq_natDegree hg_ne,
              hg_natDeg] at hdeg
            exact_mod_cast hdeg
        have hf₁_lt : f₁.natDegree < n := by
          have h1 : f₁.natDegree = f.natDegree - g.natDegree :=
            Polynomial.natDegree_divByMonic f hg_monic
          omega
        rcases ih f₁.natDegree hf₁_lt f₁ le_rfl with ⟨q₁, hq₁⟩
        refine ⟨fun i => Polynomial.C (f₀.coeff i.val) + q₁ i * Polynomial.X, ?_⟩
        have hf₀_eq : f₀ = Polynomial.C (f₀.coeff 0) + Polynomial.C (f₀.coeff 1) * Polynomial.X := by
          ext k
          simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            have h0 : f₀.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [h0]
        conv_lhs => rw [← hdiv, hf₀_eq, hq₁]
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          Fin.val_zero, Fin.val_one]
        ring
  rcases hex p.natDegree p le_rfl with ⟨q, hq⟩
  refine ⟨q, hq, ?_⟩
  -- Uniqueness: `a.comp g + b.comp g * X = 0 → a = 0 ∧ b = 0`
  intro q' hq'
  have hzero : (q' 0 - q 0).comp g + (q' 1 - q 1).comp g * Polynomial.X = 0 := by
    simp only [Polynomial.sub_comp]
    have hsub : ((q' 0).comp g + (q' 1).comp g * Polynomial.X) -
        ((q 0).comp g + (q 1).comp g * Polynomial.X) = 0 := by rw [← hq', ← hq, sub_self]
    linear_combination hsub
  have hcomp_deg : ∀ a : Polynomial R, a ≠ 0 → (a.comp g).natDegree = 2 * a.natDegree := by
    intro a ha
    rw [Polynomial.natDegree_comp, hg_natDeg, mul_comm]
  have hcomp_ne : ∀ a : Polynomial R, a ≠ 0 → a.comp g ≠ 0 := by
    intro a ha h0
    have hlc : (a.comp g).leadingCoeff = a.leadingCoeff * g.leadingCoeff ^ a.natDegree :=
      Polynomial.leadingCoeff_comp (by rw [hg_natDeg]; omega)
    rw [h0, Polynomial.leadingCoeff_zero, hg_monic.leadingCoeff, one_pow, mul_one] at hlc
    exact Polynomial.leadingCoeff_ne_zero.mpr ha hlc.symm
  have hboth : q' 0 - q 0 = 0 ∧ q' 1 - q 1 = 0 := by
    set a := q' 0 - q 0
    set b := q' 1 - q 1
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact ⟨ha, hb⟩
      · rw [ha, Polynomial.zero_comp, zero_add] at hzero
        have hbn : b.comp g ≠ 0 := hcomp_ne b hb
        have hX : (b.comp g * Polynomial.X).coeff ((b.comp g).natDegree + 1) = (b.comp g).leadingCoeff := by
          rw [Polynomial.coeff_mul_X, Polynomial.leadingCoeff]
        rw [hzero, Polynomial.coeff_zero] at hX
        exact absurd hX.symm (Polynomial.leadingCoeff_ne_zero.mpr hbn)
    · by_cases hb : b = 0
      · rw [hb, Polynomial.zero_comp, zero_mul, add_zero] at hzero
        exact absurd hzero (hcomp_ne a ha)
      · -- Both `a ≠ 0` and `b ≠ 0`: `natDegree (a.comp g) = 2 * a.natDegree` (even)
        -- while `natDegree (b.comp g * X) = 2 * b.natDegree + 1` (odd), so they cannot cancel!
        have hda : (a.comp g).natDegree = 2 * a.natDegree := hcomp_deg a ha
        have hdb : (b.comp g * Polynomial.X).natDegree = 2 * b.natDegree + 1 := by
          rw [Polynomial.natDegree_mul_X (hcomp_ne b hb), hcomp_deg b hb]
        have hne_deg : (a.comp g).natDegree ≠ (b.comp g * Polynomial.X).natDegree := by omega
        have heq_neg : a.comp g = -(b.comp g * Polynomial.X) := eq_neg_of_add_eq_zero_left hzero
        have hdeg_eq : (a.comp g).natDegree = (b.comp g * Polynomial.X).natDegree := by
          rw [heq_neg, Polynomial.natDegree_neg]
        exact absurd hdeg_eq hne_deg
  funext i
  fin_cases i
  · exact sub_eq_zero.mp hboth.1
  · exact sub_eq_zero.mp hboth.2

/-- General 1-variable monic quadratic extension on `MvPolynomial I k`:
replacing `X i₀ ↦ X i₀ ^ 2 + c` (where `c` does not depend on `i₀`) yields a free basis `{1, X i₀}`. -/
lemma existsUnique_rep_mv_sq_add {k I : Type*} [Field k] [DecidableEq I]
    (i₀ : I) (c : MvPolynomial {j : I // j ≠ i₀} k) (p : MvPolynomial I k) :
    let e : I ≃ Option {j : I // j ≠ i₀} :=
      { toFun := fun j => if h : j = i₀ then none else some ⟨j, h⟩
        invFun := fun o => o.elim i₀ Subtype.val
        left_inv := fun j => by by_cases h : j = i₀ <;> simp [h]
        right_inv := fun o => by cases o with | none => simp | some x => simp [x.property] }
    let cA : MvPolynomial I k := MvPolynomial.rename Subtype.val c
    let ψ : MvPolynomial I k →ₐ[k] MvPolynomial I k :=
      MvPolynomial.aeval (Function.update MvPolynomial.X i₀ (MvPolynomial.X i₀ ^ 2 + cA))
    ∃! q : Fin 2 → MvPolynomial I k, p = ∑ r : Fin 2, ψ (q r) * MvPolynomial.X i₀ ^ r.val := by
  intro e cA ψ
  -- Transport along `E : MvPolynomial I k ≃ₐ[k] Polynomial (MvPolynomial {j // j ≠ i₀} k)`
  let E : MvPolynomial I k ≃ₐ[k] Polynomial (MvPolynomial {j : I // j ≠ i₀} k) :=
    (MvPolynomial.renameEquiv k e).trans (MvPolynomial.optionEquivLeft k {j : I // j ≠ i₀})
  have hE_X_i₀ : E (MvPolynomial.X i₀) = Polynomial.X := by
    simp [E, e, MvPolynomial.optionEquivLeft_X_none]
  have hE_X_ne : ∀ j : {j : I // j ≠ i₀}, E (MvPolynomial.X j.val) = Polynomial.C (MvPolynomial.X j) := by
    intro j
    simp [E, e, j.property, MvPolynomial.optionEquivLeft_X_some]
  have hE_cA : E cA = Polynomial.C c := by
    have hcomp : E.toAlgHom.comp (MvPolynomial.rename Subtype.val) =
        Polynomial.CAlgHom.comp (AlgHom.id k _) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [hE_X_ne]
    exact AlgHom.congr_fun hcomp c
  have hE_ψ : ∀ f : MvPolynomial I k, E (ψ f) = (E f).comp (Polynomial.X ^ 2 + Polynomial.C c) := by
    intro f
    let lhs : MvPolynomial I k →ₐ[k] Polynomial (MvPolynomial {j : I // j ≠ i₀} k) :=
      E.toAlgHom.comp ψ
    let rhs : MvPolynomial I k →ₐ[k] Polynomial (MvPolynomial {j : I // j ≠ i₀} k) :=
      (Polynomial.aeval (Polynomial.X ^ 2 + Polynomial.C c)).restrictScalars k |>.comp E.toAlgHom
    have hEq : lhs = rhs := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i₀
      · subst hj
        simp [lhs, rhs, ψ, hE_X_i₀, hE_cA, Polynomial.aeval_X]
      · simp only [lhs, rhs, ψ, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          MvPolynomial.aeval_X, Function.update_of_ne hj]
        change E (MvPolynomial.X (⟨j, hj⟩ : {x : I // x ≠ i₀}).val) =
          Polynomial.aeval (Polynomial.X ^ 2 + Polynomial.C c) (E (MvPolynomial.X (⟨j, hj⟩ : {x : I // x ≠ i₀}).val))
        rw [hE_X_ne, Polynomial.aeval_C]
        rfl
    have h1 := AlgHom.congr_fun hEq f
    have haeval_comp : ∀ q : Polynomial (MvPolynomial {j : I // j ≠ i₀} k),
        Polynomial.aeval (Polynomial.X ^ 2 + Polynomial.C c) q =
          q.comp (Polynomial.X ^ 2 + Polynomial.C c) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, Polynomial.add_comp, ih₁, ih₂]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
          Polynomial.X_comp]
        rfl
    exact h1.trans (haeval_comp (E f))
  -- Apply `existsUnique_rep_sq_add_C` to `E p`!
  rcases existsUnique_rep_sq_add_C c (E p) with ⟨Q, hQ, hQuniq⟩
  refine ⟨fun r => E.symm (Q r), ?_, ?_⟩
  · apply E.injective
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      map_add, map_mul, hE_ψ, hE_ψ, E.apply_symm_apply, E.apply_symm_apply, hE_X_i₀]
    exact hQ
  · intro q' hq'
    have hQ' : E p = (E (q' 0)).comp (Polynomial.X ^ 2 + Polynomial.C c) +
        (E (q' 1)).comp (Polynomial.X ^ 2 + Polynomial.C c) * Polynomial.X := by
      have h1 := congrArg E hq'
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
        map_add, map_mul, hE_ψ, hE_ψ, hE_X_i₀] at h1
      exact h1
    have hEqQ := hQuniq (fun r => E (q' r)) hQ'
    funext r
    have hr := congrFun hEqQ r
    exact E.injective (by rw [E.apply_symm_apply]; exact hr)

/-- Chained free basis for finitely many commuting monic quadratic substitutions
`X (idx j) ↦ X (idx j) ^ 2 + corr j` (where each `corr j` depends only on variables outside `range idx`). -/
lemma existsUnique_rep_fin_sq_add {k I : Type*} [Field k] [DecidableEq I] {d : ℕ}
    (idx : Fin d ↪ I) (corr : Fin d → MvPolynomial I k)
    (hcorr : ∀ j : Fin d, ∃ c : MvPolynomial {x : I // x ∉ Set.range idx} k,
      corr j = MvPolynomial.rename Subtype.val c)
    (p : MvPolynomial I k) :
    let ψ : MvPolynomial I k →ₐ[k] MvPolynomial I k :=
      MvPolynomial.aeval (fun x : I =>
        if h : ∃ j : Fin d, idx j = x then MvPolynomial.X x ^ 2 + corr h.choose else MvPolynomial.X x)
    ∃! q : (Fin d → Fin 2) → MvPolynomial I k,
      p = ∑ m : Fin d → Fin 2, ψ (q m) * ∏ j : Fin d, MvPolynomial.X (idx j) ^ (m j).val := by
  classical
  -- Prove by induction on `n ≤ d` for the first `n` indices!
  have hmain : ∀ n : ℕ, (hn : n ≤ d) →
      let ψn : MvPolynomial I k →ₐ[k] MvPolynomial I k :=
        MvPolynomial.aeval (fun x : I =>
          if h : ∃ j : Fin n, idx ⟨j.val, by omega⟩ = x then
            MvPolynomial.X x ^ 2 + corr ⟨h.choose.val, by omega⟩
          else MvPolynomial.X x)
      ∀ f : MvPolynomial I k,
        ∃! q : (Fin n → Fin 2) → MvPolynomial I k,
          f = ∑ m : Fin n → Fin 2, ψn (q m) *
            ∏ j : Fin n, MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val := by
    intro n
    induction n with
    | zero =>
      intro _ ψ0 f
      have hψ0 : ψ0 = AlgHom.id k (MvPolynomial I k) := by
        apply MvPolynomial.algHom_ext
        intro x
        simp [ψ0]
      refine ⟨fun _ => f, ?_, ?_⟩
      · simp [hψ0]
      · intro q' hq'
        have h1 : q' (@default (Fin 0 → Fin 2) Unique.instInhabited) = f := by
          rw [Fintype.sum_unique, hψ0, AlgHom.id_apply, Finset.univ_eq_empty, Finset.prod_empty,
            mul_one] at hq'
          exact hq'.symm
        funext m
        rw [Subsingleton.elim m (@default (Fin 0 → Fin 2) Unique.instInhabited)]
        exact h1
    | succ n ih =>
      intro hnd ψsn f
      let ψn : MvPolynomial I k →ₐ[k] MvPolynomial I k :=
        MvPolynomial.aeval (fun x : I =>
          if h : ∃ j : Fin n, idx ⟨j.val, by omega⟩ = x then
            MvPolynomial.X x ^ 2 + corr ⟨h.choose.val, by omega⟩
          else MvPolynomial.X x)
      let j₀ : Fin d := ⟨n, hnd⟩
      let i₀ : I := idx j₀
      rcases hcorr j₀ with ⟨c₀, hc₀⟩
      let c₀' : MvPolynomial {x : I // x ≠ i₀} k :=
        MvPolynomial.rename (fun x => ⟨x.val, fun heq => x.property ⟨j₀, heq.symm⟩⟩) c₀
      have hc₀'_eq : MvPolynomial.rename Subtype.val c₀' = corr j₀ := by
        rw [hc₀, MvPolynomial.rename_rename]; rfl
      let ψ_step : MvPolynomial I k →ₐ[k] MvPolynomial I k :=
        MvPolynomial.aeval (Function.update MvPolynomial.X i₀ (MvPolynomial.X i₀ ^ 2 + MvPolynomial.rename Subtype.val c₀'))
      -- Factor `ψsn = ψ_step.comp ψn`!
      have hfix_c : ∀ j : Fin d, ψ_step (corr j) = corr j := by
        intro j
        rcases hcorr j with ⟨cj, hcj⟩
        rw [hcj]
        have hcomp : ψ_step.comp (MvPolynomial.rename (Subtype.val : {x : I // x ∉ Set.range idx} → I)) =
            MvPolynomial.rename (Subtype.val : {x : I // x ∉ Set.range idx} → I) := by
          apply MvPolynomial.algHom_ext
          intro x
          have hne : x.val ≠ i₀ := fun heq => x.property ⟨j₀, heq.symm⟩
          simp [ψ_step, hne]
        exact AlgHom.congr_fun hcomp cj
      have hcomp_ψ : ψsn = ψ_step.comp ψn := by
        apply MvPolynomial.algHom_ext
        intro x
        simp only [AlgHom.comp_apply, ψsn, ψn, MvPolynomial.aeval_X]
        by_cases h1 : ∃ j : Fin n, idx ⟨j.val, by omega⟩ = x
        · have h1' : ∃ j : Fin (n + 1), idx ⟨j.val, by omega⟩ = x :=
            ⟨⟨h1.choose.val, by omega⟩, h1.choose_spec⟩
          have hch_eq : (⟨h1'.choose.val, by omega⟩ : Fin d) = ⟨h1.choose.val, by omega⟩ :=
            idx.injective (h1'.choose_spec.trans h1.choose_spec.symm)
          have hx_ne : x ≠ i₀ := by
            intro heq
            have hidx := idx.injective (h1.choose_spec.trans heq)
            have : h1.choose.val = n := congrArg Fin.val hidx
            omega
          simp only [h1, h1', ↓reduceDIte, hch_eq, map_add, map_pow, hfix_c]
          simp only [ψ_step, MvPolynomial.aeval_X, Function.update_of_ne hx_ne]
        · by_cases hx : x = i₀
          · subst hx
            have h1' : ∃ j : Fin (n + 1), idx ⟨j.val, by omega⟩ = i₀ :=
              ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
            have hch_eq : (⟨h1'.choose.val, by omega⟩ : Fin d) = j₀ :=
              idx.injective h1'.choose_spec
            rw [dif_neg h1, dif_pos h1', hch_eq]
            simp only [ψ_step, MvPolynomial.aeval_X, Function.update_self, hc₀'_eq]
          · have h1' : ¬ ∃ j : Fin (n + 1), idx ⟨j.val, by omega⟩ = x := by
              rintro ⟨j, hj⟩
              by_cases hjn : j.val < n
              · exact h1 ⟨⟨j.val, hjn⟩, hj⟩
              · have hjeq : j.val = n := by omega
                apply hx
                rw [← hj]
                exact congrArg idx (Fin.ext hjeq)
            simp only [h1, h1', ↓reduceDIte, ψ_step, MvPolynomial.aeval_X,
              Function.update_of_ne hx]
      have hψ_step_fix_prod : ∀ m : Fin n → Fin 2,
          ψ_step (∏ j : Fin n, MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val) =
            ∏ j : Fin n, MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val := by
        intro m
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        have hne : idx ⟨j.val, by omega⟩ ≠ i₀ := by
          intro heq
          have : j.val = n := congrArg Fin.val (idx.injective heq)
          omega
        simp [ψ_step, hne]
      -- Step 1: Decompose `f` along `ψ_step` (`r : Fin 2`)
      rcases existsUnique_rep_mv_sq_add i₀ c₀' f with ⟨g, hg, hguniq⟩
      -- Step 2: Decompose each `g r` along `ψn` (`m : Fin n → Fin 2`)
      choose qn hqn hqn_uniq using fun r : Fin 2 => ih (by omega) (g r)
      -- Combine `(m : Fin n → Fin 2, r : Fin 2)` into `Fin (n + 1) → Fin 2`
      refine ⟨fun m => qn (m (Fin.last n)) (Fin.init m), ?_, ?_⟩
      · have hsplit : ∀ (q' : (Fin (n + 1) → Fin 2) → MvPolynomial I k),
            (∑ m : Fin (n + 1) → Fin 2, ψsn (q' m) *
              ∏ j : Fin (n + 1), MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val) =
            ∑ r : Fin 2, ψ_step (∑ m : Fin n → Fin 2, ψn (q' (Fin.snoc m r)) *
              ∏ j : Fin n, MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val) *
              MvPolynomial.X i₀ ^ r.val := by
          intro q'
          -- Split `Fin (n + 1) → Fin 2 ≃ (Fin n → Fin 2) × Fin 2`
          let eFin : ((Fin n → Fin 2) × Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
            { toFun := fun p => Fin.snoc p.1 p.2
              invFun := fun m => (Fin.init m, m (Fin.last n))
              left_inv := fun ⟨m, r⟩ => by
                ext j
                · simp [Fin.init_snoc]
                · simp [Fin.snoc_last]
              right_inv := fun m => Fin.snoc_init_self m }
          rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul, hψ_step_fix_prod, hcomp_ψ, AlgHom.comp_apply, Fin.prod_univ_castSucc]
          simp only [eFin, Equiv.coe_fn_mk, Fin.val_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
            Fin.val_last, i₀, j₀, mul_assoc]
        dsimp only
        rw [hsplit]
        have hinner : ∀ r : Fin 2,
            (∑ m : Fin n → Fin 2, ψn (qn ((Fin.snoc (α := fun _ => Fin 2) m r) (Fin.last n))
              (Fin.init (Fin.snoc (α := fun _ => Fin 2) m r))) *
              ∏ j : Fin n, MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val) = g r := by
          intro r
          simp only [Fin.snoc_last, Fin.init_snoc]
          exact (hqn r).symm
        simp_rw [hinner]
        exact hg
      · intro q' hq'
        have hsplit : (∑ m : Fin (n + 1) → Fin 2, ψsn (q' m) *
              ∏ j : Fin (n + 1), MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val) =
            ∑ r : Fin 2, ψ_step (∑ m : Fin n → Fin 2, ψn (q' (Fin.snoc m r)) *
              ∏ j : Fin n, MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val) *
              MvPolynomial.X i₀ ^ r.val := by
          let eFin : ((Fin n → Fin 2) × Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
            { toFun := fun p => Fin.snoc p.1 p.2
              invFun := fun m => (Fin.init m, m (Fin.last n))
              left_inv := fun ⟨m, r⟩ => by
                ext j
                · simp [Fin.init_snoc]
                · simp [Fin.snoc_last]
              right_inv := fun m => Fin.snoc_init_self m }
          rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul, hψ_step_fix_prod, hcomp_ψ, AlgHom.comp_apply, Fin.prod_univ_castSucc]
          simp only [eFin, Equiv.coe_fn_mk, Fin.val_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
            Fin.val_last, i₀, j₀, mul_assoc]
        rw [hsplit] at hq'
        have hg_eq := hguniq (fun r => ∑ m : Fin n → Fin 2, ψn (q' (Fin.snoc m r)) *
          ∏ j : Fin n, MvPolynomial.X (idx ⟨j.val, by omega⟩) ^ (m j).val) hq'
        funext m
        have hrm := congrFun hg_eq (m (Fin.last n))
        have hqm_eq := hqn_uniq (m (Fin.last n)) (fun m' => q' (Fin.snoc m' (m (Fin.last n)))) hrm.symm
        have hfinal := congrFun hqm_eq (Fin.init m)
        simpa only [Fin.snoc_init_self] using hfinal
  simpa using hmain d le_rfl p

/-- Pure monomial power map on `MvPolynomial I k`: `X i ↦ X i ^ deg i` (with `deg i > 0`)
has free basis `{∏ i, X i ^ (m i).val | m : ∀ i, Fin (deg i)}`. -/
lemma existsUnique_rep_monomial_pow {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
    (deg : I → ℕ) (hdeg : ∀ i, 0 < deg i) (p : MvPolynomial I k) :
    let ψ : MvPolynomial I k →ₐ[k] MvPolynomial I k :=
      MvPolynomial.aeval (fun i => MvPolynomial.X i ^ deg i)
    ∃! q : (∀ i : I, Fin (deg i)) → MvPolynomial I k,
      p = ∑ m : ∀ i : I, Fin (deg i), ψ (q m) * ∏ i : I, MvPolynomial.X i ^ (m i).val := by
  classical
  intro ψ
  -- Compute `(ψ f * ∏ i, X i ^ (m i).val).coeff e`!
  have hψ_mon : ∀ (e : I →₀ ℕ) (c : k),
      ψ (MvPolynomial.monomial e c) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => e i * deg i)) c := by
    intro e c
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq]
    rw [Finsupp.prod, map_prod]
    have hterm : ∀ i ∈ e.support, ψ (MvPolynomial.X i ^ e i) =
        MvPolynomial.monomial (Finsupp.single i (e i * deg i)) (1 : k) := by
      intro i _
      rw [map_pow, MvPolynomial.aeval_X, ← pow_mul, mul_comm (deg i), MvPolynomial.X_pow_eq_monomial]
    rw [Finset.prod_congr rfl hterm]
    have hprod_mon : ∀ (s : Finset I) (g : I → (I →₀ ℕ)),
        (∏ i ∈ s, (MvPolynomial.monomial (g i) (1 : k))) = MvPolynomial.monomial (∑ i ∈ s, g i) 1 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]
    rw [hprod_mon, MvPolynomial.C_mul_monomial, mul_one]
    refine congrArg (fun d => MvPolynomial.monomial d c) ?_
    ext i
    have hsum_app : ∀ (s : Finset I) (g : I → (I →₀ ℕ)), (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_app]
    change (∑ j ∈ e.support, (Finsupp.single j (e j * deg j)) i) = e i * deg i
    by_cases hi : i ∈ e.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Finsupp.single_apply, hji]
      · intro h; exact absurd hi h
    · have h0 : e i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun heq => hi (heq ▸ hj)
      simp [Finsupp.single_apply, hji]
  have hprod_X : ∀ m : ∀ i : I, Fin (deg i),
      (∏ i : I, (MvPolynomial.X i : MvPolynomial I k) ^ (m i).val) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (m i).val)) 1 := by
    intro m
    simp_rw [MvPolynomial.X_pow_eq_monomial]
    have hprod_mon : ∀ (s : Finset I) (g : I → (I →₀ ℕ)),
        (∏ i ∈ s, (MvPolynomial.monomial (g i) (1 : k))) = MvPolynomial.monomial (∑ i ∈ s, g i) 1 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]
    rw [hprod_mon]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : k)) ?_
    ext i
    have hsum_app : ∀ (s : Finset I) (g : I → (I →₀ ℕ)), (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_app]
    change (∑ j : I, (Finsupp.single j (m j).val) i) = (m i).val
    simp [Finsupp.single_apply]
  have hcoeff_term : ∀ (f : MvPolynomial I k) (m : ∀ i : I, Fin (deg i)) (e : I →₀ ℕ),
      (ψ f * ∏ i : I, MvPolynomial.X i ^ (m i).val).coeff e =
        if ∀ i, HMod.hMod (e i) (deg i) = (m i).val then
          f.coeff (Finsupp.equivFunOnFinite.symm (fun i => e i / deg i))
        else 0 := by
    intro f m e
    rw [hprod_X]
    -- Expand `f = ∑ d ∈ f.support, monomial d (f.coeff d)`
    conv_lhs => rw [f.as_sum]
    rw [map_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm : ∀ d ∈ f.support,
        (ψ (MvPolynomial.monomial d (f.coeff d)) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (m i).val)) 1).coeff e =
        if d = Finsupp.equivFunOnFinite.symm (fun i => e i / deg i) ∧
            ∀ i, HMod.hMod (e i) (deg i) = (m i).val then f.coeff d else 0 := by
      intro d _
      rw [hψ_mon, MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm (fun i => d i * deg i) +
            Finsupp.equivFunOnFinite.symm (fun i => (m i).val) = e ↔
          d = Finsupp.equivFunOnFinite.symm (fun i => e i / deg i) ∧
            ∀ i, HMod.hMod (e i) (deg i) = (m i).val := by
        constructor
        · intro heq
          have hi : ∀ i, d i * deg i + (m i).val = e i := fun i => by
            have := congrArg (fun x : I →₀ ℕ => x i) heq
            exact this
          refine ⟨?_, fun i => ?_⟩
          · ext i
            change d i = e i / deg i
            rw [← hi i, mul_comm (d i) (deg i), Nat.mul_add_div (hdeg i), Nat.div_eq_of_lt (m i).isLt, add_zero]
          · rw [← hi i, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (m i).isLt]
        · rintro ⟨hd, hm⟩
          ext i
          change d i * deg i + (m i).val = e i
          have hdi : d i = e i / deg i := congrArg (fun x : I →₀ ℕ => x i) hd
          rw [hdi, ← hm i, mul_comm]
          exact Nat.div_add_mod (e i) (deg i)
      simp [hiff]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hm
    · simp only [hm, and_true]
      by_cases hmem : Finsupp.equivFunOnFinite.symm (fun i => e i / deg i) ∈ f.support
      · rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm (fun i => e i / deg i))]
        · simp
        · intro d _ hne; simp [hne]
        · intro h; exact absurd hmem h
      · have h0 : f.coeff (Finsupp.equivFunOnFinite.symm (fun i => e i / deg i)) = 0 :=
          MvPolynomial.notMem_support_iff.mp hmem
        rw [h0]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hne : d ≠ Finsupp.equivFunOnFinite.symm (fun i => e i / deg i) := fun heq => hmem (heq ▸ hd)
        simp [hne]
    · simp [hm]
  -- Define the unique `q m` directly by its coefficients!
  let q₀ : (∀ i : I, Fin (deg i)) → MvPolynomial I k := fun m =>
    ∑ e ∈ p.support.filter (fun e => ∀ i, HMod.hMod (e i) (deg i) = (m i).val),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => e i / deg i)) (p.coeff e)
  have hq₀_coeff : ∀ (m : ∀ i : I, Fin (deg i)) (d : I →₀ ℕ),
      (q₀ m).coeff d =
        p.coeff (Finsupp.equivFunOnFinite.symm (fun i => d i * deg i + (m i).val)) := by
    intro m d
    let e₀ : I →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d i * deg i + (m i).val)
    simp only [q₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hiff : ∀ e : I →₀ ℕ, (∀ i, HMod.hMod (e i) (deg i) = (m i).val) →
        (Finsupp.equivFunOnFinite.symm (fun i => e i / deg i) = d ↔ e = e₀) := by
      intro e hm
      constructor
      · intro hd
        ext i
        change e i = d i * deg i + (m i).val
        have hdi : e i / deg i = d i := congrArg (fun x : I →₀ ℕ => x i) hd
        rw [← hdi, ← hm i, mul_comm]
        exact (Nat.div_add_mod (e i) (deg i)).symm
      · intro he
        subst he
        ext i
        change (d i * deg i + (m i).val) / deg i = d i
        rw [mul_comm (d i) (deg i), Nat.mul_add_div (hdeg i), Nat.div_eq_of_lt (m i).isLt, add_zero]
    have he₀_mod : ∀ i, HMod.hMod (e₀ i) (deg i) = (m i).val := fun i => by
      change HMod.hMod (d i * deg i + (m i).val) (deg i) = (m i).val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (m i).isLt]
    by_cases hmem : e₀ ∈ p.support
    · have hmem' : e₀ ∈ p.support.filter (fun e => ∀ i, HMod.hMod (e i) (deg i) = (m i).val) :=
        Finset.mem_filter.mpr ⟨hmem, he₀_mod⟩
      rw [Finset.sum_eq_single e₀]
      · simp [(hiff e₀ he₀_mod).mpr rfl]; rfl
      · intro e he hne
        have hm := (Finset.mem_filter.mp he).2
        simp [hiff e hm, hne]
      · intro h; exact absurd hmem' h
    · have h0 : p.coeff e₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun e he => ?_
      have hm := (Finset.mem_filter.mp he).2
      have hne : e ≠ e₀ := fun heq => hmem (heq ▸ (Finset.mem_filter.mp he).1)
      simp [hiff e hm, hne]
  refine ⟨q₀, ?_, ?_⟩
  · ext e
    rw [MvPolynomial.coeff_sum]
    simp_rw [hcoeff_term]
    let m₀ : ∀ i : I, Fin (deg i) := fun i => ⟨HMod.hMod (e i) (deg i), Nat.mod_lt _ (hdeg i)⟩
    rw [Finset.sum_eq_single m₀]
    · have hm₀ : ∀ i, HMod.hMod (e i) (deg i) = (m₀ i).val := fun _ => rfl
      rw [if_pos hm₀, hq₀_coeff]
      refine congrArg (fun d => p.coeff d) ?_
      ext i
      change e i = e i / deg i * deg i + HMod.hMod (e i) (deg i)
      rw [mul_comm]
      exact (Nat.div_add_mod (e i) (deg i)).symm
    · intro m _ hmne
      have hnot : ¬ ∀ i, HMod.hMod (e i) (deg i) = (m i).val := by
        intro hall
        apply hmne
        funext i
        exact Fin.ext (hall i).symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ m₀) h
  · intro q' hq'
    funext m
    ext d
    rw [hq₀_coeff]
    let e₀ : I →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d i * deg i + (m i).val)
    have h1 := congrArg (fun f : MvPolynomial I k => f.coeff e₀) hq'
    rw [MvPolynomial.coeff_sum] at h1
    simp_rw [hcoeff_term] at h1
    have he₀_mod : ∀ i, HMod.hMod (e₀ i) (deg i) = (m i).val := fun i => by
      change HMod.hMod (d i * deg i + (m i).val) (deg i) = (m i).val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (m i).isLt]
    rw [Finset.sum_eq_single m] at h1
    · rw [if_pos he₀_mod] at h1
      have hd_eq : Finsupp.equivFunOnFinite.symm (fun i => e₀ i / deg i) = d := by
        ext i
        change (d i * deg i + (m i).val) / deg i = d i
        rw [mul_comm (d i) (deg i), Nat.mul_add_div (hdeg i), Nat.div_eq_of_lt (m i).isLt, add_zero]
      rw [hd_eq] at h1
      exact h1.symm
    · intro m' _ hmne
      have hnot : ¬ ∀ i, HMod.hMod (e₀ i) (deg i) = (m' i).val := by
        intro hall
        apply hmne
        funext i
        exact Fin.ext ((he₀_mod i).symm.trans (hall i)).symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ m) h

/-- Over an algebraically closed field of characteristic 2, every element has a square root. -/
lemma exists_sq_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (v : K) :
    ∃ u : K, u ^ 2 = v := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C v : Polynomial K).degree ≠ 0 := by
    have h1 : (Polynomial.X ^ 2 - Polynomial.C v : Polynomial K).degree = 2 := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg]
      have hlt : (Polynomial.C (-v) : Polynomial K).degree < (Polynomial.X ^ 2 : Polynomial K).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast)
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]; rfl
    rw [h1]; decide
  rcases IsAlgClosed.exists_root _ hdeg with ⟨u, hu⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hu
  exact ⟨u, hu⟩

end Conjectures.LanglandsBridges.ESeriesTwistedHelper

open Conjectures.LanglandsBridges.ESeriesTwistedHelper

theorem Conjectures.LanglandsBridges.ESeriesTwistedGlobalSectionUniversalHomeomorphism : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (a b c d e y z : ℕ),
      let Y := Fin y
      let D := Fin d ⊕ Fin e
      let U := Fin a ⊕ Fin b ⊕ Fin c ⊕ Y
      let V := U ⊕ D
      let I := V ⊕ Fin z
      let A := MvPolynomial I k
      let low := fun u : U => (Sum.inl (Sum.inl u) : I)
      let mid := fun i : D => (Sum.inl (Sum.inr i) : I)
      let high := fun j : Fin z => (Sum.inr j : I)
      let X := fun i : I => (MvPolynomial.X i : A)
      let r := fun i : Fin a => X (low (Sum.inl i))
      let s := fun i : Fin b => X (low (Sum.inr (Sum.inl i)))
      let h := fun i : Y => X (low (Sum.inr (Sum.inr (Sum.inr i))))
      let w : U → ℕ := Sum.elim (fun _ => 8)
        (Sum.elim (fun _ => 4) (Sum.elim (fun _ => 2) (fun _ => 1)))
      let t : D → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
      ∀ (M N : D → Fin a → Y → k) (P : D → Fin b → Y → k)
        (B : Fin z → MvPolynomial V k),
        let corr := fun j : D =>
          (∑ i : Fin a, ∑ u : Y,
            (algebraMap k A (M j i u) * r i ^ 2 +
             algebraMap k A (N j i u) * r i ^ 4) * h u) +
          (∑ i : Fin b, ∑ u : Y, algebraMap k A (P j i u) * s i ^ 2 * h u)
        let f : I → A := Sum.elim
          (Sum.elim (fun i : U => X (low i) ^ w i)
            (fun j : D => X (mid j) ^ t j + corr j))
          (fun j : Fin z =>
            X (high j) + MvPolynomial.rename (fun i : V => (Sum.inl i : I)) (B j))
        let φ : A →ₐ[k] A := MvPolynomial.aeval f
        let J := (Fin a → Fin 8) × (Fin b → Fin 4) × (Fin c → Fin 2) × (Fin d → Fin 2)
        let mon := fun m : J =>
          (∏ i : Fin a, r i ^ (m.1 i).val) *
          (∏ i : Fin b, s i ^ (m.2.1 i).val) *
          (∏ i : Fin c, X (low (Sum.inr (Sum.inr (Sum.inl i)))) ^ (m.2.2.1 i).val) *
          (∏ i : Fin d, X (mid (Sum.inl i)) ^ (m.2.2.2 i).val)
        Function.Injective φ ∧
        (∀ p : A, ∃! q : J → A, p = ∑ m : J, φ (q m) * mon m) ∧
        (∀ p : A, ∃ q : A, φ q = p ^ 8) ∧
        (∀ l : Y → k, φ (∑ i : Y, algebraMap k A (l i) * h i) =
          ∑ i : Y, algebraMap k A (l i) * h i) ∧
        (∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K],
          Function.Bijective (fun x : I → K =>
            fun i : I => MvPolynomial.aeval x (f i)))) := by
  intro k _ _ _ a b c d e y z Y D U V I A low mid high X r s h w t M N P B corr f φ J mon
  -- ============================================================================
  -- Factor `φ = φ_high ∘ₐ φ_e ∘ₐ φ_d ∘ₐ φ_low`
  -- ============================================================================
  let degLow : I → ℕ := Sum.elim (Sum.elim w (fun _ => 1)) (fun _ => 1)
  have hdegLow_pos : ∀ i : I, 0 < degLow i := by
    rintro ((u | j) | j)
    · rcases u with ia | ib | ic | iy <;> simp [degLow, w]
    · simp [degLow]
    · simp [degLow]
  let φ_low : A →ₐ[k] A := MvPolynomial.aeval (fun i : I => X i ^ degLow i)
  let idxD : Fin d ↪ I := ⟨fun j => mid (Sum.inl j), fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))⟩
  let φ_d : A →ₐ[k] A := MvPolynomial.aeval (fun x : I =>
    if hx : ∃ j : Fin d, idxD j = x then X x ^ 2 + corr (Sum.inl hx.choose) else X x)
  let φ_e : A →ₐ[k] A := MvPolynomial.aeval (Sum.elim
    (Sum.elim (fun u => X (low u))
      (Sum.elim (fun j => X (mid (Sum.inl j))) (fun j => X (mid (Sum.inr j)) + corr (Sum.inr j))))
    (fun j => X (high j)))
  let φ_e_inv : A →ₐ[k] A := MvPolynomial.aeval (Sum.elim
    (Sum.elim (fun u => X (low u))
      (Sum.elim (fun j => X (mid (Sum.inl j))) (fun j => X (mid (Sum.inr j)) - corr (Sum.inr j))))
    (fun j => X (high j)))
  let φ_high : A →ₐ[k] A := MvPolynomial.aeval (Sum.elim
    (fun v => X (Sum.inl v))
    (fun j => X (high j) + MvPolynomial.rename (fun i : V => (Sum.inl i : I)) (B j)))
  let φ_high_inv : A →ₐ[k] A := MvPolynomial.aeval (Sum.elim
    (fun v => X (Sum.inl v))
    (fun j => X (high j) - MvPolynomial.rename (fun i : V => (Sum.inl i : I)) (B j)))
  -- Basic `aeval_X` lemmas (bypassing `let A` opacity!)
  have hφ_X : ∀ i : I, φ (X i) = f i := fun i => MvPolynomial.aeval_X f i
  have hφ_low_X : ∀ i : I, φ_low (X i) = X i ^ degLow i := fun i => MvPolynomial.aeval_X _ i
  have hφ_d_X : ∀ x : I, φ_d (X x) =
      if hx : ∃ j : Fin d, idxD j = x then X x ^ 2 + corr (Sum.inl hx.choose) else X x :=
    fun x => MvPolynomial.aeval_X _ x
  have hφ_e_X : ∀ x : I, φ_e (X x) = (Sum.elim
      (Sum.elim (fun u => X (low u))
        (Sum.elim (fun j => X (mid (Sum.inl j))) (fun j => X (mid (Sum.inr j)) + corr (Sum.inr j))))
      (fun j => X (high j))) x := fun x => MvPolynomial.aeval_X _ x
  have hφ_e_inv_X : ∀ x : I, φ_e_inv (X x) = (Sum.elim
      (Sum.elim (fun u => X (low u))
        (Sum.elim (fun j => X (mid (Sum.inl j))) (fun j => X (mid (Sum.inr j)) - corr (Sum.inr j))))
      (fun j => X (high j))) x := fun x => MvPolynomial.aeval_X _ x
  have hφ_high_X : ∀ x : I, φ_high (X x) = (Sum.elim
      (fun v => X (Sum.inl v))
      (fun j => X (high j) + MvPolynomial.rename (fun i : V => (Sum.inl i : I)) (B j))) x :=
    fun x => MvPolynomial.aeval_X _ x
  have hφ_high_inv_X : ∀ x : I, φ_high_inv (X x) = (Sum.elim
      (fun v => X (Sum.inl v))
      (fun j => X (high j) - MvPolynomial.rename (fun i : V => (Sum.inl i : I)) (B j))) x :=
    fun x => MvPolynomial.aeval_X _ x
  -- Helper: `φ_high` and `φ_high_inv` fix `rename Sum.inl _`
  have hφ_high_fix_V : ∀ g : MvPolynomial V k,
      φ_high (MvPolynomial.rename Sum.inl g) = MvPolynomial.rename Sum.inl g := by
    intro g
    have hcomp : φ_high.comp (MvPolynomial.rename Sum.inl) = MvPolynomial.rename Sum.inl := by
      apply MvPolynomial.algHom_ext; intro v
      rw [AlgHom.comp_apply, MvPolynomial.rename_X]
      exact hφ_high_X (Sum.inl v)
    exact AlgHom.congr_fun hcomp g
  have hφ_high_inv_fix_V : ∀ g : MvPolynomial V k,
      φ_high_inv (MvPolynomial.rename Sum.inl g) = MvPolynomial.rename Sum.inl g := by
    intro g
    have hcomp : φ_high_inv.comp (MvPolynomial.rename Sum.inl) = MvPolynomial.rename Sum.inl := by
      apply MvPolynomial.algHom_ext; intro v
      rw [AlgHom.comp_apply, MvPolynomial.rename_X]
      exact hφ_high_inv_X (Sum.inl v)
    exact AlgHom.congr_fun hcomp g
  have hφ_high_left : ∀ p : A, φ_high_inv (φ_high p) = p := by
    intro p
    have hcomp : φ_high_inv.comp φ_high = AlgHom.id k A := by
      apply MvPolynomial.algHom_ext
      rintro (v | j)
      · change φ_high_inv (φ_high (X (Sum.inl v))) = X (Sum.inl v)
        rw [hφ_high_X]; exact hφ_high_inv_X (Sum.inl v)
      · change φ_high_inv (φ_high (X (high j))) = X (high j)
        rw [hφ_high_X]
        change φ_high_inv (X (high j) + MvPolynomial.rename Sum.inl (B j)) = X (high j)
        rw [map_add, hφ_high_inv_X, hφ_high_inv_fix_V]
        change (X (high j) - MvPolynomial.rename Sum.inl (B j)) + MvPolynomial.rename Sum.inl (B j) = X (high j)
        exact sub_add_cancel _ _
    exact AlgHom.congr_fun hcomp p
  have hφ_high_right : ∀ p : A, φ_high (φ_high_inv p) = p := by
    intro p
    have hcomp : φ_high.comp φ_high_inv = AlgHom.id k A := by
      apply MvPolynomial.algHom_ext
      rintro (v | j)
      · change φ_high (φ_high_inv (X (Sum.inl v))) = X (Sum.inl v)
        rw [hφ_high_inv_X]; exact hφ_high_X (Sum.inl v)
      · change φ_high (φ_high_inv (X (high j))) = X (high j)
        rw [hφ_high_inv_X]
        change φ_high (X (high j) - MvPolynomial.rename Sum.inl (B j)) = X (high j)
        rw [map_sub, hφ_high_X, hφ_high_fix_V]
        change (X (high j) + MvPolynomial.rename Sum.inl (B j)) - MvPolynomial.rename Sum.inl (B j) = X (high j)
        exact add_sub_cancel_right _ _
    exact AlgHom.congr_fun hcomp p
  -- Helper: `corr j` is fixed by `φ_e`, `φ_e_inv`, `φ_high`, `φ_high_inv`, `φ_d`
  have hcorr_fix : ∀ (ψ : A →ₐ[k] A),
      (∀ u : U, ψ (X (low u)) = X (low u)) → ∀ j : D, ψ (corr j) = corr j := by
    intro ψ hψ j
    simp only [corr, map_add, map_sum, map_mul, map_pow, AlgHom.commutes, r, s, h, hψ]
  have hφ_e_fix_low : ∀ u : U, φ_e (X (low u)) = X (low u) := fun u => by rw [hφ_e_X]; rfl
  have hφ_e_inv_fix_low : ∀ u : U, φ_e_inv (X (low u)) = X (low u) := fun u => by rw [hφ_e_inv_X]; rfl
  have hφ_high_fix_low : ∀ u : U, φ_high (X (low u)) = X (low u) := fun u => by rw [hφ_high_X]; rfl
  have hφ_e_left : ∀ p : A, φ_e_inv (φ_e p) = p := by
    intro p
    have hcomp : φ_e_inv.comp φ_e = AlgHom.id k A := by
      apply MvPolynomial.algHom_ext
      rintro ((u | (jd | je)) | jz)
      · change φ_e_inv (φ_e (X (low u))) = X (low u)
        rw [hφ_e_fix_low, hφ_e_inv_fix_low]
      · change φ_e_inv (φ_e (X (mid (Sum.inl jd)))) = X (mid (Sum.inl jd))
        rw [hφ_e_X]; exact hφ_e_inv_X (mid (Sum.inl jd))
      · change φ_e_inv (φ_e (X (mid (Sum.inr je)))) = X (mid (Sum.inr je))
        rw [hφ_e_X]
        change φ_e_inv (X (mid (Sum.inr je)) + corr (Sum.inr je)) = X (mid (Sum.inr je))
        rw [map_add, hφ_e_inv_X, hcorr_fix φ_e_inv hφ_e_inv_fix_low]
        change (X (mid (Sum.inr je)) - corr (Sum.inr je)) + corr (Sum.inr je) = X (mid (Sum.inr je))
        exact sub_add_cancel _ _
      · change φ_e_inv (φ_e (X (high jz))) = X (high jz)
        rw [hφ_e_X]; exact hφ_e_inv_X (high jz)
    exact AlgHom.congr_fun hcomp p
  have hφ_e_right : ∀ p : A, φ_e (φ_e_inv p) = p := by
    intro p
    have hcomp : φ_e.comp φ_e_inv = AlgHom.id k A := by
      apply MvPolynomial.algHom_ext
      rintro ((u | (jd | je)) | jz)
      · change φ_e (φ_e_inv (X (low u))) = X (low u)
        rw [hφ_e_inv_fix_low, hφ_e_fix_low]
      · change φ_e (φ_e_inv (X (mid (Sum.inl jd)))) = X (mid (Sum.inl jd))
        rw [hφ_e_inv_X]; exact hφ_e_X (mid (Sum.inl jd))
      · change φ_e (φ_e_inv (X (mid (Sum.inr je)))) = X (mid (Sum.inr je))
        rw [hφ_e_inv_X]
        change φ_e (X (mid (Sum.inr je)) - corr (Sum.inr je)) = X (mid (Sum.inr je))
        rw [map_sub, hφ_e_X, hcorr_fix φ_e hφ_e_fix_low]
        change (X (mid (Sum.inr je)) + corr (Sum.inr je)) - corr (Sum.inr je) = X (mid (Sum.inr je))
        exact add_sub_cancel_right _ _
      · change φ_e (φ_e_inv (X (high jz))) = X (high jz)
        rw [hφ_e_inv_X]; exact hφ_e_X (high jz)
    exact AlgHom.congr_fun hcomp p
  -- Verify `φ = φ_high.comp (φ_e.comp (φ_d.comp φ_low))`
  have hφ_factor : φ = φ_high.comp (φ_e.comp (φ_d.comp φ_low)) := by
    apply MvPolynomial.algHom_ext
    rintro ((u | (jd | je)) | jz)
    · have hnot : ¬ ∃ j : Fin d, idxD j = low u := by rintro ⟨j, hj⟩; cases hj
      change φ (X (low u)) = φ_high (φ_e (φ_d (φ_low (X (low u)))))
      rw [hφ_X, hφ_low_X, map_pow, map_pow, map_pow, hφ_d_X, dif_neg hnot,
        hφ_e_fix_low, hφ_high_fix_low]; rfl
    · have hex : ∃ j : Fin d, idxD j = mid (Sum.inl jd) := ⟨jd, rfl⟩
      have hch : hex.choose = jd := idxD.injective hex.choose_spec
      change φ (X (mid (Sum.inl jd))) = φ_high (φ_e (φ_d (φ_low (X (mid (Sum.inl jd))))))
      rw [hφ_X, hφ_low_X]
      have hdeg1 : degLow (mid (Sum.inl jd)) = 1 := rfl
      rw [hdeg1, pow_one, hφ_d_X, dif_pos hex, hch, map_add, map_pow, map_add, map_pow,
        hcorr_fix φ_e hφ_e_fix_low, hcorr_fix φ_high hφ_high_fix_low]
      have hme : φ_e (X (mid (Sum.inl jd))) = X (mid (Sum.inl jd)) := by rw [hφ_e_X]; rfl
      have hmh : φ_high (X (mid (Sum.inl jd))) = X (mid (Sum.inl jd)) := by rw [hφ_high_X]; rfl
      rw [hme, hmh]; rfl
    · have hnot : ¬ ∃ j : Fin d, idxD j = mid (Sum.inr je) := by rintro ⟨j, hj⟩; cases hj
      change φ (X (mid (Sum.inr je))) = φ_high (φ_e (φ_d (φ_low (X (mid (Sum.inr je))))))
      rw [hφ_X, hφ_low_X]
      have hdeg1 : degLow (mid (Sum.inr je)) = 1 := rfl
      rw [hdeg1, pow_one, hφ_d_X, dif_neg hnot, hφ_e_X]
      change X (mid (Sum.inr je)) ^ 1 + corr (Sum.inr je) = φ_high (X (mid (Sum.inr je)) + corr (Sum.inr je))
      rw [pow_one, map_add, hcorr_fix φ_high hφ_high_fix_low]
      have hmh : φ_high (X (mid (Sum.inr je))) = X (mid (Sum.inr je)) := by rw [hφ_high_X]; rfl
      rw [hmh]
    · have hnot : ¬ ∃ j : Fin d, idxD j = high jz := by rintro ⟨j, hj⟩; cases hj
      change φ (X (high jz)) = φ_high (φ_e (φ_d (φ_low (X (high jz)))))
      rw [hφ_X, hφ_low_X]
      have hdeg1 : degLow (high jz) = 1 := rfl
      rw [hdeg1, pow_one, hφ_d_X, dif_neg hnot]
      have hhe : φ_e (X (high jz)) = X (high jz) := by rw [hφ_e_X]; rfl
      rw [hhe, hφ_high_X]; rfl
  -- ============================================================================
  -- Part 2: `∀ p : A, ∃! q : J → A, p = ∑ m : J, φ (q m) * mon m`
  -- ============================================================================
  have hpart2 : ∀ p : A, ∃! q : J → A, p = ∑ m : J, φ (q m) * mon m := by
    intro p
    -- Define equivalence `J_low ≃ (∀ i : I, Fin (degLow i))`
    let J_low := (Fin a → Fin 8) × (Fin b → Fin 4) × (Fin c → Fin 2)
    let eLow : J_low ≃ (∀ i : I, Fin (degLow i)) :=
      { toFun := fun m i => match i with
          | Sum.inl (Sum.inl (Sum.inl ia)) => m.1 ia
          | Sum.inl (Sum.inl (Sum.inr (Sum.inl ib))) => m.2.1 ib
          | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl ic)))) => m.2.2 ic
          | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr _)))) => ⟨0, by simp [degLow, w]⟩
          | Sum.inl (Sum.inr _) => ⟨0, by simp [degLow]⟩
          | Sum.inr _ => ⟨0, by simp [degLow]⟩
        invFun := fun g =>
          (fun ia => g (low (Sum.inl ia)),
           fun ib => g (low (Sum.inr (Sum.inl ib))),
           fun ic => g (low (Sum.inr (Sum.inr (Sum.inl ic)))))
        left_inv := fun ⟨ma, mb, mc⟩ => rfl
        right_inv := fun g => by
          funext i
          rcases i with (((ia | ib | ic | iy) | jd) | jz) <;> try rfl
          all_goals (apply Fin.ext; simp only [Fin.val_zero]; exact (Nat.lt_one_iff.mp (g _).isLt).symm) }
    let monLow : J_low → A := fun m =>
      (∏ i : Fin a, r i ^ (m.1 i).val) *
      (∏ i : Fin b, s i ^ (m.2.1 i).val) *
      (∏ i : Fin c, X (low (Sum.inr (Sum.inr (Sum.inl i)))) ^ (m.2.2 i).val)
    have hmonLow_eq : ∀ m : J_low,
        (∏ i : I, X i ^ (eLow m i).val) = monLow m := by
      intro ⟨ma, mb, mc⟩
      simp only [I, V, U, D, Fintype.prod_sum_type, eLow, Equiv.coe_fn_mk, Fin.val_zero, pow_zero,
        Finset.prod_const_one, mul_one, monLow, r, s, low, X, mul_assoc]
    have hmon_split : ∀ m : J,
        mon m = monLow (m.1, m.2.1, m.2.2.1) * ∏ j : Fin d, X (idxD j) ^ (m.2.2.2 j).val := by
      intro ⟨ma, mb, mc, md⟩; rfl
    have hφ_d_fix_low : ∀ m : J_low, φ_d (monLow m) = monLow m := by
      intro ⟨ma, mb, mc⟩
      have hfix : ∀ u : U, φ_d (X (low u)) = X (low u) := fun u => by
        have hnot : ¬ ∃ j : Fin d, idxD j = low u := by rintro ⟨j, hj⟩; cases hj
        rw [hφ_d_X, dif_neg hnot]
      simp only [monLow, map_mul, map_prod, map_pow, r, s, hfix]
    have hφ_e_fix_mon : ∀ m : J, φ_e (mon m) = mon m := by
      intro ⟨ma, mb, mc, md⟩
      simp only [mon, map_mul, map_prod, map_pow, r, s, hφ_e_fix_low]
      have hfixd : ∀ j : Fin d, φ_e (X (mid (Sum.inl j))) = X (mid (Sum.inl j)) := fun j => by
        rw [hφ_e_X]; rfl
      simp only [hfixd]
    have hφ_high_fix_mon : ∀ m : J, φ_high (mon m) = mon m := by
      intro ⟨ma, mb, mc, md⟩
      simp only [mon, map_mul, map_prod, map_pow, r, s, hφ_high_fix_low]
      have hfixd : ∀ j : Fin d, φ_high (X (mid (Sum.inl j))) = X (mid (Sum.inl j)) := fun j => by
        rw [hφ_high_X]; rfl
      simp only [hfixd]
    -- Show `corr (Sum.inl j)` depends only on variables outside `range idxD`
    have hcorr_D : ∀ j : Fin d, ∃ c' : MvPolynomial {x : I // x ∉ Set.range idxD} k,
        corr (Sum.inl j) = MvPolynomial.rename Subtype.val c' := by
      intro j
      let incl : U → {x : I // x ∉ Set.range idxD} :=
        fun u => ⟨low u, by rintro ⟨jd, hjd⟩; cases hjd⟩
      refine ⟨(∑ i : Fin a, ∑ u : Y,
          (MvPolynomial.C (M (Sum.inl j) i u) * MvPolynomial.X (incl (Sum.inl i)) ^ 2 +
           MvPolynomial.C (N (Sum.inl j) i u) * MvPolynomial.X (incl (Sum.inl i)) ^ 4) *
            MvPolynomial.X (incl (Sum.inr (Sum.inr (Sum.inr u))))) +
        (∑ i : Fin b, ∑ u : Y,
          MvPolynomial.C (P (Sum.inl j) i u) * MvPolynomial.X (incl (Sum.inr (Sum.inl i))) ^ 2 *
            MvPolynomial.X (incl (Sum.inr (Sum.inr (Sum.inr u))))), ?_⟩
      simp only [corr, map_add, map_sum, map_mul, map_pow, MvPolynomial.rename_C,
        MvPolynomial.rename_X, MvPolynomial.algebraMap_eq, incl, r, s, h, X]
      rfl
    -- Apply `φ_e_inv (φ_high_inv p)` -> `existsUnique_rep_fin_sq_add` -> `existsUnique_rep_monomial_pow`
    let p₁ : A := φ_e_inv (φ_high_inv p)
    rcases existsUnique_rep_fin_sq_add idxD (fun j => corr (Sum.inl j)) hcorr_D p₁ with ⟨gD, hgD, hgD_uniq⟩
    choose gLow hgLow hgLow_uniq using fun md : Fin d → Fin 2 =>
      existsUnique_rep_monomial_pow degLow hdegLow_pos (gD md)
    let eJ : J ≃ J_low × (Fin d → Fin 2) :=
      { toFun := fun m => ((m.1, m.2.1, m.2.2.1), m.2.2.2)
        invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    have hsum_rewrite : ∀ q : J → A,
        (∑ m : J, φ (q m) * mon m) =
        φ_high (φ_e (∑ md : Fin d → Fin 2,
          φ_d (∑ ml : J_low, φ_low (q (ml.1, ml.2.1, ml.2.2, md)) * monLow ml) *
            ∏ j : Fin d, X (idxD j) ^ (md j).val)) := by
      intro q
      rw [← Equiv.sum_comp eJ.symm, Fintype.sum_prod_type_right]
      simp only [map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun md _ => ?_
      refine Finset.sum_congr rfl fun ml _ => ?_
      rw [hφ_factor]
      simp only [AlgHom.comp_apply, hφ_d_fix_low, hmon_split, eJ, Equiv.coe_fn_symm_mk]
      have hmid_e : φ_e (∏ j : Fin d, X (idxD j) ^ (md j).val) = ∏ j : Fin d, X (idxD j) ^ (md j).val := by
        rw [map_prod]; refine Finset.prod_congr rfl fun j _ => by rw [map_pow, hφ_e_X]; rfl
      have hmid_h : φ_high (∏ j : Fin d, X (idxD j) ^ (md j).val) = ∏ j : Fin d, X (idxD j) ^ (md j).val := by
        rw [map_prod]; refine Finset.prod_congr rfl fun j _ => by rw [map_pow, hφ_high_X]; rfl
      have hlow_e : φ_e (monLow ml) = monLow ml := by
        simp only [monLow, map_mul, map_prod, map_pow, r, s, hφ_e_fix_low]
      have hlow_h : φ_high (monLow ml) = monLow ml := by
        simp only [monLow, map_mul, map_prod, map_pow, r, s, hφ_high_fix_low]
      rw [hmid_e, hmid_h, hlow_e, hlow_h]
      ring
    refine ⟨fun m => gLow m.2.2.2 (eLow (m.1, m.2.1, m.2.2.1)), ?_, ?_⟩
    · dsimp only
      rw [hsum_rewrite]
      have hinner : ∀ md : Fin d → Fin 2,
          (∑ ml : J_low, φ_low (gLow md (eLow (ml.1, ml.2.1, ml.2.2))) * monLow ml) = gD md := by
        intro md
        have h1 : gD md = ∑ ml : J_low, φ_low (gLow md (eLow ml)) * monLow ml := by
          rw [hgLow md, ← Equiv.sum_comp eLow]
          exact Finset.sum_congr rfl fun ml _ => by rw [hmonLow_eq]
        exact h1.symm
      rw [show (∑ md : Fin d → Fin 2,
          φ_d (∑ ml : J_low, φ_low (gLow md (eLow (ml.1, ml.2.1, ml.2.2))) * monLow ml) *
            ∏ j : Fin d, X (idxD j) ^ (md j).val) =
          ∑ md : Fin d → Fin 2, φ_d (gD md) * ∏ j : Fin d, X (idxD j) ^ (md j).val from
        Finset.sum_congr rfl fun md _ => by rw [hinner md]]
      rw [← hgD, hφ_e_right, hφ_high_right]
    · intro q' hq'
      rw [hsum_rewrite] at hq'
      have hp1 : p₁ = ∑ md : Fin d → Fin 2,
          φ_d (∑ ml : J_low, φ_low (q' (ml.1, ml.2.1, ml.2.2, md)) * monLow ml) *
            ∏ j : Fin d, X (idxD j) ^ (md j).val := by
        have h1 := congrArg (fun x => φ_e_inv (φ_high_inv x)) hq'
        simpa only [hφ_high_left, hφ_e_left] using h1
      have hgd_eq := hgD_uniq (fun md => ∑ ml : J_low, φ_low (q' (ml.1, ml.2.1, ml.2.2, md)) * monLow ml) hp1
      funext m
      have hmd := congrFun hgd_eq m.2.2.2
      have hlow_rep : gD m.2.2.2 = ∑ ml' : ∀ i : I, Fin (degLow i),
          φ_low (q' ((eLow.symm ml').1, (eLow.symm ml').2.1, (eLow.symm ml').2.2, m.2.2.2)) *
            ∏ i : I, X i ^ (ml' i).val := by
        rw [← Equiv.sum_comp eLow]
        simp only [Equiv.symm_apply_apply, hmonLow_eq]
        exact hmd.symm
      have hglow_eq := hgLow_uniq m.2.2.2
        (fun ml' => q' ((eLow.symm ml').1, (eLow.symm ml').2.1, (eLow.symm ml').2.2, m.2.2.2)) hlow_rep
      have hfinal := congrFun hglow_eq (eLow (m.1, m.2.1, m.2.2.1))
      simpa only [Equiv.symm_apply_apply] using hfinal
  -- ============================================================================
  -- Part 1: `Function.Injective φ` (immediate from Part 2!)
  -- ============================================================================
  have hpart1 : Function.Injective φ := by
    intro p₁ p₂ hEq
    have h0 : φ (p₁ - p₂) = 0 := by rw [map_sub, hEq, sub_self]
    let m0 : J := (fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩,
      fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩)
    have hmon0 : mon m0 = 1 := by simp [mon, m0]
    rcases hpart2 0 with ⟨q, _, hquniq⟩
    have hq1 : (fun m => if m = m0 then p₁ - p₂ else 0) = q :=
      hquniq _ (by
        dsimp only
        symm
        rw [Finset.sum_eq_single m0]
        · simp [h0, hmon0]
        · intro m _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ m0) h)
    have hq2 : (fun _ : J => (0 : A)) = q :=
      hquniq _ (by simp)
    have hdiff : p₁ - p₂ = 0 := by
      have := congrFun (hq1.trans hq2.symm) m0
      simpa using this
    exact sub_eq_zero.mp hdiff
  -- ============================================================================
  -- Part 3: `∀ p : A, ∃ q : A, φ q = p ^ 8`
  -- ============================================================================
  have hpart3 : ∀ p : A, ∃ q : A, φ q = p ^ 8 := by
    have h_low_r : ∀ i : Fin a, φ (r i) = r i ^ 8 := fun i => by rw [show r i = X _ from rfl, hφ_X]; rfl
    have h_low_s : ∀ i : Fin b, φ (s i) = s i ^ 4 := fun i => by rw [show s i = X _ from rfl, hφ_X]; rfl
    have h_low_c : ∀ i : Fin c, φ (X (low (Sum.inr (Sum.inr (Sum.inl i))))) =
        X (low (Sum.inr (Sum.inr (Sum.inl i)))) ^ 2 := fun i => by rw [hφ_X]; rfl
    have h_low_h : ∀ i : Y, φ (h i) = h i := fun i => by
      rw [show h i = X _ from rfl, hφ_X]; exact pow_one _
    have hcorr4 : ∀ j : D, ∃ q : A, φ q = corr j ^ 4 := by
      intro j
      refine ⟨(∑ i : Fin a, ∑ u : Y,
          (algebraMap k A (M j i u ^ 4) * r i +
           algebraMap k A (N j i u ^ 4) * r i ^ 2) * h u ^ 4) +
        (∑ i : Fin b, ∑ u : Y,
          algebraMap k A (P j i u ^ 4) * s i ^ 2 * h u ^ 4), ?_⟩
      simp only [corr, add_pow4_char2, sum_pow4_char2, mul_pow, map_add, map_sum, map_mul,
        map_pow, AlgHom.commutes, h_low_r, h_low_s, h_low_h, ← pow_mul]
    have hgen_V : ∀ v : V, ∃ q : A, φ q = X (Sum.inl v) ^ 8 := by
      rintro ((ia | ib | ic | iy) | (jd | je))
      · exact ⟨r ia, h_low_r ia⟩
      · exact ⟨s ib ^ 2, by rw [map_pow, h_low_s]; ring⟩
      · exact ⟨X (low (Sum.inr (Sum.inr (Sum.inl ic)))) ^ 4, by rw [map_pow, h_low_c]; ring⟩
      · exact ⟨h iy ^ 8, by rw [map_pow, h_low_h]⟩
      · rcases hcorr4 (Sum.inl jd) with ⟨qc, hqc⟩
        refine ⟨X (mid (Sum.inl jd)) ^ 4 + qc, ?_⟩
        have hmid : φ (X (mid (Sum.inl jd))) = X (mid (Sum.inl jd)) ^ 2 + corr (Sum.inl jd) := by
          rw [hφ_X]; rfl
        rw [map_add, map_pow, hmid, hqc, add_pow4_char2]
        have h2 : (2 : A) = 0 := CharP.cast_eq_zero A 2
        calc (X (mid (Sum.inl jd)) ^ 2) ^ 4 + corr (Sum.inl jd) ^ 4 + corr (Sum.inl jd) ^ 4
            = X (mid (Sum.inl jd)) ^ 8 + 2 * corr (Sum.inl jd) ^ 4 := by ring
          _ = X (mid (Sum.inl jd)) ^ 8 + 0 * corr (Sum.inl jd) ^ 4 := by rw [h2]
          _ = X (mid (Sum.inl jd)) ^ 8 := by ring
      · rcases hcorr4 (Sum.inr je) with ⟨qc, hqc⟩
        refine ⟨X (mid (Sum.inr je)) ^ 8 + qc ^ 2, ?_⟩
        have hmid : φ (X (mid (Sum.inr je))) = X (mid (Sum.inr je)) + corr (Sum.inr je) := by
          rw [hφ_X]; change X (mid (Sum.inr je)) ^ 1 + corr (Sum.inr je) = _; rw [pow_one]
        rw [map_add, map_pow, map_pow, hmid, hqc, add_pow8_char2]
        have h2 : (2 : A) = 0 := CharP.cast_eq_zero A 2
        calc X (mid (Sum.inr je)) ^ 8 + corr (Sum.inr je) ^ 8 + (corr (Sum.inr je) ^ 4) ^ 2
            = X (mid (Sum.inr je)) ^ 8 + 2 * corr (Sum.inr je) ^ 8 := by ring
          _ = X (mid (Sum.inr je)) ^ 8 + 0 * corr (Sum.inr je) ^ 8 := by rw [h2]
          _ = X (mid (Sum.inr je)) ^ 8 := by ring
    have hV_all : ∀ g : MvPolynomial V k, ∃ q : A, φ q = (MvPolynomial.rename Sum.inl g) ^ 8 := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c0 =>
        refine ⟨MvPolynomial.C (c0 ^ 8), ?_⟩
        rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          MvPolynomial.algebraMap_eq, map_pow]
      | add g₁ g₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨q₁, hq₁⟩; rcases ih₂ with ⟨q₂, hq₂⟩
        exact ⟨q₁ + q₂, by rw [map_add, map_add, hq₁, hq₂, add_pow8_char2]⟩
      | mul_X g₁ v ih₁ =>
        rcases ih₁ with ⟨q₁, hq₁⟩; rcases hgen_V v with ⟨qv, hqv⟩
        exact ⟨q₁ * qv, by rw [map_mul, map_mul, MvPolynomial.rename_X, hq₁, hqv, mul_pow]⟩
    have hgen_I : ∀ i : I, ∃ q : A, φ q = X i ^ 8 := by
      rintro (v | jz)
      · exact hgen_V v
      · rcases hV_all (B jz) with ⟨qb, hqb⟩
        refine ⟨X (high jz) ^ 8 + qb, ?_⟩
        have hhi : φ (X (high jz)) = X (high jz) + MvPolynomial.rename Sum.inl (B jz) := by
          rw [hφ_X]; rfl
        rw [map_add, map_pow, hhi, hqb, add_pow8_char2]
        have h2 : (2 : A) = 0 := CharP.cast_eq_zero A 2
        calc X (high jz) ^ 8 + (MvPolynomial.rename Sum.inl (B jz)) ^ 8 +
              (MvPolynomial.rename Sum.inl (B jz)) ^ 8
            = X (high jz) ^ 8 + 2 * (MvPolynomial.rename Sum.inl (B jz)) ^ 8 := by ring
          _ = X (high jz) ^ 8 + 0 * (MvPolynomial.rename Sum.inl (B jz)) ^ 8 := by rw [h2]
          _ = X (high jz) ^ 8 := by ring
    intro p
    induction p using MvPolynomial.induction_on with
    | C c0 =>
      refine ⟨MvPolynomial.C (c0 ^ 8), ?_⟩
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, map_pow]
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨q₁, hq₁⟩; rcases ih₂ with ⟨q₂, hq₂⟩
      exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂, add_pow8_char2]⟩
    | mul_X p₁ i ih₁ =>
      rcases ih₁ with ⟨q₁, hq₁⟩; rcases hgen_I i with ⟨qi, hqi⟩
      exact ⟨q₁ * qi, by rw [map_mul, hq₁, hqi, mul_pow]⟩
  -- ============================================================================
  -- Part 4: `φ` fixes linear combinations of `h`
  -- ============================================================================
  have hpart4 : ∀ l : Y → k, φ (∑ i : Y, algebraMap k A (l i) * h i) =
      ∑ i : Y, algebraMap k A (l i) * h i := by
    intro l
    simp only [map_sum, map_mul, AlgHom.commutes]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hhi : φ (h i) = h i := by rw [show h i = X _ from rfl, hφ_X]; exact pow_one _
    rw [hhi]
  -- ============================================================================
  -- Part 5: Bijectivity on `K`-points for any algebraically closed `k`-algebra `K`
  -- ============================================================================
  have hpart5 : ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K],
      Function.Bijective (fun x : I → K => fun i : I => MvPolynomial.aeval x (f i)) := by
    intro K _ _ _
    letI : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
    have haeval_X' : ∀ (x : I → K) (i : I), MvPolynomial.aeval x (X i) = x i :=
      fun x i => MvPolynomial.aeval_X x i
    have hsq_inj : ∀ u v : K, u ^ 2 = v ^ 2 → u = v := by
      intro u v huv
      have h0 : (u - v) ^ 2 = 0 := by
        rw [sub_eq_add_neg, add_sq_char2, neg_sq, huv]
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc v ^ 2 + v ^ 2 = 2 * v ^ 2 := by ring
          _ = 0 * v ^ 2 := by rw [h2]
          _ = 0 := zero_mul _
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
    have hpow4_inj : ∀ u v : K, u ^ 4 = v ^ 4 → u = v := fun u v h4 =>
      hsq_inj u v (hsq_inj (u ^ 2) (v ^ 2) (by linear_combination h4))
    have hpow8_inj : ∀ u v : K, u ^ 8 = v ^ 8 → u = v := fun u v h8 =>
      hpow4_inj u v (hsq_inj (u ^ 4) (v ^ 4) (by linear_combination h8))
    have haeval_alg : ∀ (x : I → K) (c : k), MvPolynomial.aeval x (algebraMap k A c) = algebraMap k K c :=
      fun x c => AlgHom.commutes (MvPolynomial.aeval x) c
    have hcorr_eq : ∀ (x y : I → K), (∀ u : U, x (low u) = y (low u)) →
        ∀ j : D, MvPolynomial.aeval x (corr j) = MvPolynomial.aeval y (corr j) := by
      intro x y hxy j
      simp only [corr, map_add, map_sum, map_mul, map_pow, haeval_alg, r, s, h, haeval_X', hxy]
    have hB_eq : ∀ (x y : I → K), (∀ v : V, x (Sum.inl v) = y (Sum.inl v)) →
        ∀ j : Fin z, MvPolynomial.aeval x (MvPolynomial.rename Sum.inl (B j)) =
          MvPolynomial.aeval y (MvPolynomial.rename Sum.inl (B j)) := by
      intro x y hxy j
      rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
      have hfun : x ∘ Sum.inl = y ∘ Sum.inl := funext hxy
      rw [hfun]
    constructor
    · -- Injectivity
      intro x y hxy
      have hlow : ∀ u : U, x (low u) = y (low u) := by
        rintro (ia | ib | ic | iy)
        · have h1 := congrFun hxy (low (Sum.inl ia))
          simp only [f, low, w, X, Sum.elim_inl, map_pow, MvPolynomial.aeval_X] at h1
          exact hpow8_inj _ _ h1
        · have h1 := congrFun hxy (low (Sum.inr (Sum.inl ib)))
          simp only [f, low, w, X, Sum.elim_inl, Sum.elim_inr, map_pow, MvPolynomial.aeval_X] at h1
          exact hpow4_inj _ _ h1
        · have h1 := congrFun hxy (low (Sum.inr (Sum.inr (Sum.inl ic))))
          simp only [f, low, w, X, Sum.elim_inl, Sum.elim_inr, map_pow, MvPolynomial.aeval_X] at h1
          exact hsq_inj _ _ h1
        · have h1 := congrFun hxy (low (Sum.inr (Sum.inr (Sum.inr iy))))
          simpa only [f, low, w, X, Sum.elim_inl, Sum.elim_inr, pow_one, MvPolynomial.aeval_X] using h1
      have hmid : ∀ j : D, x (mid j) = y (mid j) := by
        rintro (jd | je)
        · have h1 := congrFun hxy (mid (Sum.inl jd))
          simp only [f, mid, t, X, Sum.elim_inl, Sum.elim_inr, map_add, map_pow, MvPolynomial.aeval_X] at h1
          rw [hcorr_eq x y hlow (Sum.inl jd)] at h1
          exact hsq_inj _ _ (add_right_cancel h1)
        · have h1 := congrFun hxy (mid (Sum.inr je))
          simp only [f, mid, t, X, Sum.elim_inl, Sum.elim_inr, pow_one, map_add, MvPolynomial.aeval_X] at h1
          rw [hcorr_eq x y hlow (Sum.inr je)] at h1
          exact add_right_cancel h1
      have hV : ∀ v : V, x (Sum.inl v) = y (Sum.inl v) := fun v => by
        rcases v with u | j
        · exact hlow u
        · exact hmid j
      funext i
      rcases i with v | jz
      · exact hV v
      · have h1 := congrFun hxy (high jz)
        simp only [f, high, X, Sum.elim_inr, map_add, MvPolynomial.aeval_X] at h1
        rw [hB_eq x y hV jz] at h1
        exact add_right_cancel h1
    · -- Surjectivity
      intro y
      -- Step 1: Solve `low` coordinates using roots in `K`
      have hroot4 : ∀ v : K, ∃ u : K, u ^ 4 = v := fun v => by
        rcases exists_sq_eq_of_isAlgClosed v with ⟨w1, hw1⟩
        rcases exists_sq_eq_of_isAlgClosed w1 with ⟨u, hu⟩
        exact ⟨u, by rw [← hw1, ← hu]; ring⟩
      have hroot8 : ∀ v : K, ∃ u : K, u ^ 8 = v := fun v => by
        rcases exists_sq_eq_of_isAlgClosed v with ⟨w1, hw1⟩
        rcases hroot4 w1 with ⟨u, hu⟩
        exact ⟨u, by rw [← hw1, ← hu]; ring⟩
      choose xa hxa using fun i : Fin a => hroot8 (y (low (Sum.inl i)))
      choose xb hxb using fun i : Fin b => hroot4 (y (low (Sum.inr (Sum.inl i))))
      choose xc hxc using fun i : Fin c => exists_sq_eq_of_isAlgClosed (y (low (Sum.inr (Sum.inr (Sum.inl i)))))
      let xU : U → K := Sum.elim xa (Sum.elim xb (Sum.elim xc (fun i => y (low (Sum.inr (Sum.inr (Sum.inr i)))))))
      let x0 : I → K := Sum.elim (Sum.elim xU (fun _ => 0)) (fun _ => 0)
      -- Step 2: Solve `mid` coordinates
      choose xd hxd using fun j : Fin d =>
        exists_sq_eq_of_isAlgClosed (y (mid (Sum.inl j)) - MvPolynomial.aeval x0 (corr (Sum.inl j)))
      let xD : D → K := Sum.elim xd (fun j => y (mid (Sum.inr j)) - MvPolynomial.aeval x0 (corr (Sum.inr j)))
      let xV : V → K := Sum.elim xU xD
      let x1 : I → K := Sum.elim xV (fun _ => 0)
      -- Step 3: Solve `high` coordinates
      let x : I → K := Sum.elim xV (fun j => y (high j) - MvPolynomial.aeval x1 (MvPolynomial.rename Sum.inl (B j)))
      refine ⟨x, ?_⟩
      have hx_low : ∀ u : U, x (low u) = x0 (low u) := fun _ => rfl
      have hx_V : ∀ v : V, x (Sum.inl v) = x1 (Sum.inl v) := fun _ => rfl
      funext i
      rcases i with (((ia | ib | ic | iy) | (jd | je)) | jz)
      · simp only [f, low, w, X, Sum.elim_inl, map_pow, MvPolynomial.aeval_X, x, xV, xU, hxa]
      · simp only [f, low, w, X, Sum.elim_inl, Sum.elim_inr, map_pow, MvPolynomial.aeval_X, x, xV, xU, hxb]
      · simp only [f, low, w, X, Sum.elim_inl, Sum.elim_inr, map_pow, MvPolynomial.aeval_X, x, xV, xU, hxc]
      · simp only [f, low, w, X, Sum.elim_inl, Sum.elim_inr, pow_one, MvPolynomial.aeval_X, x, xV, xU]
      · simp only [f, mid, t, X, Sum.elim_inl, Sum.elim_inr, map_add, map_pow, MvPolynomial.aeval_X]
        rw [hcorr_eq x x0 hx_low (Sum.inl jd)]
        change xd jd ^ 2 + MvPolynomial.aeval x0 (corr (Sum.inl jd)) = y (mid (Sum.inl jd))
        rw [hxd, sub_add_cancel]
      · simp only [f, mid, t, X, Sum.elim_inl, Sum.elim_inr, pow_one, map_add, MvPolynomial.aeval_X]
        rw [hcorr_eq x x0 hx_low (Sum.inr je)]
        change (y (mid (Sum.inr je)) - MvPolynomial.aeval x0 (corr (Sum.inr je))) +
          MvPolynomial.aeval x0 (corr (Sum.inr je)) = y (mid (Sum.inr je))
        rw [sub_add_cancel]
      · simp only [f, high, X, Sum.elim_inr, map_add, MvPolynomial.aeval_X]
        rw [hB_eq x x1 hx_V jz]
        change (y (high jz) - MvPolynomial.aeval x1 (MvPolynomial.rename Sum.inl (B jz))) +
          MvPolynomial.aeval x1 (MvPolynomial.rename Sum.inl (B jz)) = y (high jz)
        rw [sub_add_cancel]
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩
