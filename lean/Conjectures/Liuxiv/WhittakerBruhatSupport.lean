import Mathlib

theorem Conjectures.Liuxiv.WhittakerBruhatSupport : (∀ (K : Type) [Field K] (n : ℕ) (ψ : K → ℂ) (χ : (Fin n → K) → ℂ),
  ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) → (∃ t, ψ t ≠ 1) → χ 1 = 1 →
  let I := Fin n
  let M := Matrix I I K
  let B := fun b : M => (∀ i j, j < i → b i j = 0) ∧ ∀ i, b i i ≠ 0
  let U := fun u : M => B u ∧ ∀ i, u i i = 1
  let psiU := fun u : M => ψ (∑ i : I, ∑ j : I, if i.val + 1 = j.val then u i j else 0)
  let P := fun w : Equiv.Perm I =>
    Matrix.of fun i j : I => if i = w j then (1 : K) else 0
  ∀ f : M → ℂ,
    (∀ b g, B b → f (b * g) = χ (fun i => b i i) * f g) →
    (∀ g u, U u → f (g * u) = psiU u * f g) →
    (∀ (w : Equiv.Perm I), f (P w) ≠ 0 → w = Fin.revPerm) ∧
    (∀ b u (w : Equiv.Perm I), B b → U u →
      f (b * P w * u) =
        if w = Fin.revPerm then χ (fun i => b i i) * f (P Fin.revPerm) * psiU u else 0) ∧
    (∀ g : M, (∃ b u, ∃ w : Equiv.Perm I, B b ∧ U u ∧ g = b * P w * u) →
      f g ≠ 0 → ∃! p : M × M, B p.1 ∧ U p.2 ∧ g = p.1 * P Fin.revPerm * p.2)) := by
  intro K _ n ψ χ _hψ0 _hψadd ⟨t, ht⟩ hχ1 I M B U psiU P f hfB hfU
  have h1' : ∀ w : Equiv.Perm I, f (P w) ≠ 0 → w = Fin.revPerm := by
    intro w hfw
    by_contra hwne
    have hex : ∃ (i : I) (hi : i.val + 1 < n), w i < w ⟨i.val + 1, hi⟩ := by
      by_contra hno
      have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
          (w ⟨k + 1, hk⟩).val < (w ⟨k, Nat.lt_of_succ_lt hk⟩).val := by
        intro k hk
        have hnotlt : ¬ w ⟨k, Nat.lt_of_succ_lt hk⟩ < w ⟨k + 1, hk⟩ := fun h =>
          hno ⟨⟨k, Nat.lt_of_succ_lt hk⟩, hk, h⟩
        have hne : w ⟨k, Nat.lt_of_succ_lt hk⟩ ≠ w ⟨k + 1, hk⟩ := fun heq => by
          have hveq := congrArg Fin.val (w.injective heq)
          dsimp at hveq
          omega
        exact lt_of_le_of_ne (not_lt.mp hnotlt) (fun h => hne (Fin.ext h.symm))
      have hub : ∀ k (hk : k < n), (w ⟨k, hk⟩).val ≤ n - 1 - k := by
        intro k
        induction k with
        | zero => intro hk; have := (w ⟨0, hk⟩).isLt; omega
        | succ k ih =>
          intro hk
          have := hstep k hk
          have := ih (Nat.lt_of_succ_lt hk)
          omega
      have hlb : ∀ k (hk : k < n), k ≤ (w ⟨n - 1 - k, by omega⟩).val := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hs := hstep (n - 1 - (k + 1)) (by omega)
          have hidx : (⟨n - 1 - (k + 1) + 1, by omega⟩ : I) = ⟨n - 1 - k, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx] at hs
          have := ih (Nat.lt_of_succ_lt hk)
          omega
      apply hwne
      ext i
      have hu := hub i.val i.isLt
      have hl := hlb (n - 1 - i.val) (by omega)
      have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : I) = i := by
        ext; dsimp; omega
      rw [hidx] at hl
      change (w i).val = (Fin.revPerm i).val
      rw [Fin.revPerm_apply, Fin.val_rev]
      have hu' : (w i).val ≤ n - 1 - i.val := by
        simpa [Fin.mk_val] using hu
      have hl' : n - 1 - i.val ≤ (w i).val := by
        exact hl
      omega
    obtain ⟨i, hi, hlt⟩ := hex
    let j : I := ⟨i.val + 1, hi⟩
    let u : M := 1 + Matrix.single i j t
    let b : M := 1 + Matrix.single (w i) (w j) t
    have hBu : B u := by
      refine ⟨fun r c hcr => ?_, fun r => ?_⟩
      · have hne : r ≠ c := ne_of_gt hcr
        have hnot : ¬ (i = r ∧ j = c) := fun ⟨hr, hc⟩ => by
          subst hr; subst hc; exact not_lt_of_gt hcr (by change i.val < i.val + 1; omega)
        change (1 : Matrix I I K) r c + Matrix.single i j t r c = 0
        simp [Matrix.one_apply, Matrix.single_apply, hne, hnot]
      · have hnot : ¬ (i = r ∧ j = r) := fun ⟨hr, hc⟩ => by
          have := congrArg Fin.val (hr.trans hc.symm); dsimp [j] at this; omega
        change (1 : Matrix I I K) r r + Matrix.single i j t r r ≠ 0
        simp [Matrix.one_apply, Matrix.single_apply, hnot]
    have hUu : U u := by
      refine ⟨hBu, fun r => ?_⟩
      have hnot : ¬ (i = r ∧ j = r) := fun ⟨hr, hc⟩ => by
        have := congrArg Fin.val (hr.trans hc.symm); dsimp [j] at this; omega
      change (1 : Matrix I I K) r r + Matrix.single i j t r r = 1
      simp [Matrix.one_apply, Matrix.single_apply, hnot]
    have hBb : B b := by
      refine ⟨fun r c hcr => ?_, fun r => ?_⟩
      · have hne : r ≠ c := ne_of_gt hcr
        have hnot : ¬ (w i = r ∧ w j = c) := fun ⟨hr, hc⟩ => by
          subst hr; subst hc; exact not_lt_of_gt hcr hlt
        change (1 : Matrix I I K) r c + Matrix.single (w i) (w j) t r c = 0
        simp [Matrix.one_apply, Matrix.single_apply, hne, hnot]
      · have hnot : ¬ (w i = r ∧ w j = r) := fun ⟨hr, hc⟩ =>
          ne_of_lt hlt (hr.trans hc.symm)
        change (1 : Matrix I I K) r r + Matrix.single (w i) (w j) t r r ≠ 0
        simp [Matrix.one_apply, Matrix.single_apply, hnot]
    have hbdiag : (fun r => b r r) = 1 := by
      ext r
      have hnot : ¬ (w i = r ∧ w j = r) := fun ⟨hr, hc⟩ =>
        ne_of_lt hlt (hr.trans hc.symm)
      change (1 : Matrix I I K) r r + Matrix.single (w i) (w j) t r r = 1
      simp [Matrix.one_apply, Matrix.single_apply, hnot]
    have hpsi : psiU u = ψ t := by
      have hsum : (∑ r : I, ∑ c : I, if r.val + 1 = c.val then u r c else 0) = t := by
        have : ∀ r c : I,
            (if r.val + 1 = c.val then u r c else 0) = if i = r ∧ j = c then t else 0 := by
          intro r c
          by_cases hrc : r.val + 1 = c.val
          · have hne : r ≠ c := fun h => by subst h; omega
            rw [ite_eq_left hrc]
            change (1 : Matrix I I K) r c + Matrix.single i j t r c = if i = r ∧ j = c then t else 0
            simp [Matrix.one_apply, Matrix.single_apply, hne]
          · have hnot : ¬ (i = r ∧ j = c) := fun ⟨hr, hc⟩ => by
              subst hr; subst hc; exact hrc rfl
            simp [hrc, hnot]
        simp_rw [this]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · simp
        · intro r _ hr; apply Finset.sum_eq_zero; intro c _; simp [Ne.symm hr]
        · simp
      simp [psiU, hsum]
    have hcomm : b * P w = P w * u := by
      ext r c
      have hl : (Matrix.single (w i) (w j) t * P w) r c = if w i = r ∧ j = c then t else 0 := by
        simp [Matrix.mul_apply, Matrix.single_apply, P, w.injective.eq_iff, eq_comm]
      have hr : (P w * Matrix.single i j t) r c = if w i = r ∧ j = c then t else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · by_cases h1 : r = w i <;> by_cases h2 : c = j <;> simp [Matrix.single_apply, P, h1, h2, eq_comm]
        · intro k _ hk; simp [Matrix.single_apply, Ne.symm hk]
        · simp
      rw [show b * P w = P w + Matrix.single (w i) (w j) t * P w by
            simp only [b, add_mul, one_mul],
          show P w * u = P w + P w * Matrix.single i j t by
            simp only [u, mul_add, mul_one]]
      change P w r c + (Matrix.single (w i) (w j) t * P w) r c =
             P w r c + (P w * Matrix.single i j t) r c
      rw [hl, hr]
    have heq : f (P w) = ψ t * f (P w) := by
      calc f (P w) = χ (fun r => b r r) * f (P w) := by rw [hbdiag, hχ1, one_mul]
        _ = f (b * P w) := (hfB b (P w) hBb).symm
        _ = f (P w * u) := by rw [hcomm]
        _ = psiU u * f (P w) := hfU (P w) u hUu
        _ = ψ t * f (P w) := by rw [hpsi]
    have hzero : (ψ t - 1) * f (P w) = 0 := by
      linear_combination -heq
    exact hfw ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht))
  have h2 : ∀ b u (w : Equiv.Perm I), B b → U u →
      f (b * P w * u) =
        if w = Fin.revPerm then χ (fun i => b i i) * f (P Fin.revPerm) * psiU u else 0 := by
    intro b u w hb hu
    rw [hfU (b * P w) u hu, hfB b (P w) hb]
    by_cases hw : w = Fin.revPerm
    · subst hw; simp only [ite_true]; ring
    · have hf0 : f (P w) = 0 := by
        by_contra h
        exact hw (h1' w h)
      simp [hw, hf0]
  have hupper_mul : ∀ m₁ m₂ : M,
      (∀ i j, j < i → m₁ i j = 0) → (∀ i j, j < i → m₂ i j = 0) →
      ∀ i j, j < i → (m₁ * m₂) i j = 0 := by
    intro m₁ m₂ hm₁ hm₂ i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · simp [hm₁ i k hki]
    · simp [hm₂ k j (lt_of_lt_of_le hji (not_lt.mp hki))]
  have hdiag_mul : ∀ m₁ m₂ : M,
      (∀ i j, j < i → m₁ i j = 0) → (∀ i j, j < i → m₂ i j = 0) →
      ∀ i, (m₁ * m₂) i i = m₁ i i * m₂ i i := by
    intro m₁ m₂ hm₁ hm₂ i
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · simp [hm₁ i k hlt]
      · simp [hm₂ k i hgt]
    · simp
  have hB_isUnit_det : ∀ m : M, B m → IsUnit m.det := by
    intro m hm
    have hbt : m.BlockTriangular id := fun i j hji => hm.1 i j hji
    rw [Matrix.det_of_isUpperTriangular hbt]
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hm.2 i)).isUnit
  have hB_inv_upper : ∀ m : M, B m → ∀ i j, j < i → m⁻¹ i j = 0 := by
    intro m hm
    have hmul : m * m⁻¹ = 1 := Matrix.mul_nonsing_inv m (hB_isUnit_det m hm)
    have haux : ∀ d : ℕ, ∀ i j : I, n - i.val = d → j < i → m⁻¹ i j = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i j hd hji
        have hentry : (m * m⁻¹) i j = 0 := by
          rw [hmul, Matrix.one_apply_ne (ne_of_gt hji)]
        rw [Matrix.mul_apply] at hentry
        rw [Finset.sum_eq_single i] at hentry
        · exact (mul_eq_zero.mp hentry).resolve_left (hm.2 i)
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · simp [hm.1 i k hlt]
          · have hklt : n - k.val < d := by
              have hki' : i.val < k.val := hgt
              have hk' : k.val < n := k.isLt
              omega
            simp [ih (n - k.val) hklt k j rfl (lt_trans hji hgt)]
        · simp
    exact fun i j hji => haux (n - i.val) i j rfl hji
  have hB_inv_diag : ∀ m : M, B m → ∀ i, m⁻¹ i i = (m i i)⁻¹ := by
    intro m hm i
    have hmul : m * m⁻¹ = 1 := Matrix.mul_nonsing_inv m (hB_isUnit_det m hm)
    have hdm := hdiag_mul m m⁻¹ hm.1 (hB_inv_upper m hm) i
    rw [hmul, Matrix.one_apply_eq] at hdm
    exact eq_inv_of_mul_eq_one_right hdm.symm
  have hB_inv : ∀ m : M, B m → B m⁻¹ := by
    intro m hm
    refine ⟨hB_inv_upper m hm, fun i => ?_⟩
    rw [hB_inv_diag m hm i]
    exact inv_ne_zero (hm.2 i)
  have hU_inv : ∀ m : M, U m → U m⁻¹ := by
    intro m hm
    refine ⟨hB_inv m hm.1, fun i => ?_⟩
    rw [hB_inv_diag m hm.1 i, hm.2 i, inv_one]
  have hPrev_sq : P Fin.revPerm * P Fin.revPerm = 1 := by
    ext i j
    have hrev : ∀ x : I, Fin.revPerm (Fin.revPerm x) = x := fun x => by
      simp [Fin.revPerm_apply, Fin.rev_rev]
    simp [Matrix.mul_apply, P, Matrix.one_apply, hrev]
  have h3 : ∀ g : M, (∃ b u, ∃ w : Equiv.Perm I, B b ∧ U u ∧ g = b * P w * u) →
      f g ≠ 0 → ∃! p : M × M, B p.1 ∧ U p.2 ∧ g = p.1 * P Fin.revPerm * p.2 := by
    intro g ⟨b, u, w, hb, hu, hg⟩ hfg
    have hw : w = Fin.revPerm := by
      by_contra hne
      rw [hg, h2 b u w hb hu, ite_eq_right hne] at hfg
      exact hfg rfl
    subst hw
    refine ⟨(b, u), ⟨hb, hu, hg⟩, ?_⟩
    rintro ⟨b', u'⟩ ⟨hb', hu', hg'⟩
    have heq : b' * P Fin.revPerm * u' = b * P Fin.revPerm * u := hg'.symm.trans hg
    have hbinv_mul : b⁻¹ * b = 1 := Matrix.nonsing_inv_mul b (hB_isUnit_det b hb)
    have hbmul_inv : b * b⁻¹ = 1 := Matrix.mul_nonsing_inv b (hB_isUnit_det b hb)
    have hu'mul_inv : u' * u'⁻¹ = 1 := Matrix.mul_nonsing_inv u' (hB_isUnit_det u' hu'.1)
    have hkey : b⁻¹ * b' = P Fin.revPerm * (u * u'⁻¹) * P Fin.revPerm := by
      calc b⁻¹ * b'
          = b⁻¹ * b' * (P Fin.revPerm * P Fin.revPerm) := by rw [hPrev_sq, mul_one]
        _ = b⁻¹ * (b' * P Fin.revPerm * (u' * u'⁻¹)) * P Fin.revPerm := by
            rw [hu'mul_inv, mul_one]
            simp only [mul_assoc]
        _ = b⁻¹ * (b' * P Fin.revPerm * u') * u'⁻¹ * P Fin.revPerm := by
            simp only [mul_assoc]
        _ = b⁻¹ * (b * P Fin.revPerm * u) * u'⁻¹ * P Fin.revPerm := by rw [heq]
        _ = (b⁻¹ * b) * (P Fin.revPerm * (u * u'⁻¹) * P Fin.revPerm) := by
            simp only [mul_assoc]
        _ = P Fin.revPerm * (u * u'⁻¹) * P Fin.revPerm := by rw [hbinv_mul, one_mul]
    have hconj : ∀ (m : M) (i j : I),
        (P Fin.revPerm * m * P Fin.revPerm) i j = m (Fin.revPerm i) (Fin.revPerm j) := by
      intro m i j
      have hleft : ∀ a b : I, (P Fin.revPerm * m) a b = m (Fin.revPerm a) b := by
        intro a b
        rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.revPerm a)]
        · have hrev : a = Fin.revPerm (Fin.revPerm a) := by
            rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev]
          change (if a = Fin.revPerm (Fin.revPerm a) then (1 : K) else 0) * m (Fin.revPerm a) b = _
          rw [ite_eq_left hrev, one_mul]
        · intro k _ hk
          have hne : a ≠ Fin.revPerm k := fun h => hk (by
            rw [h, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev])
          change (if a = Fin.revPerm k then (1 : K) else 0) * m k b = 0
          rw [ite_eq_right hne, zero_mul]
        · simp
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.revPerm j)]
      · rw [hleft]
        change m (Fin.revPerm i) (Fin.revPerm j) *
               (if Fin.revPerm j = Fin.revPerm j then (1 : K) else 0) = _
        rw [ite_eq_left rfl, mul_one]
      · intro k _ hk
        change (P Fin.revPerm * m) i k * (if k = Fin.revPerm j then (1 : K) else 0) = 0
        rw [ite_eq_right hk, mul_zero]
      · simp
    have hL_upper : ∀ i j, j < i → (b⁻¹ * b') i j = 0 :=
      hupper_mul b⁻¹ b' (hB_inv_upper b hb) hb'.1
    have hR_upper : ∀ i j, j < i → (u * u'⁻¹) i j = 0 :=
      hupper_mul u u'⁻¹ hu.1.1 (hB_inv_upper u' hu'.1)
    have hR_diag : ∀ i, (u * u'⁻¹) i i = 1 := by
      intro i
      rw [hdiag_mul u u'⁻¹ hu.1.1 (hB_inv_upper u' hu'.1) i, hu.2 i, (hU_inv u' hu').2 i, mul_one]
    have hbb_one : b⁻¹ * b' = 1 := by
      ext i j
      rw [Matrix.one_apply]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp only [ne_of_lt hlt, ite_false]
        rw [hkey, hconj]
        apply hR_upper
        rw [Fin.lt_def, Fin.revPerm_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_rev]
        have hi_lt : i.val < n := i.isLt
        have hj_lt : j.val < n := j.isLt
        have hij : i.val < j.val := hlt
        omega
      · simp only [ite_true]
        rw [hkey, hconj, hR_diag]
      · simp only [ne_of_gt hgt, ite_false]
        exact hL_upper i j hgt
    have hb_eq : b' = b := by
      calc b' = 1 * b' := (one_mul b').symm
        _ = (b * b⁻¹) * b' := by rw [hbmul_inv]
        _ = b * (b⁻¹ * b') := Matrix.mul_assoc b b⁻¹ b'
        _ = b * 1 := by rw [hbb_one]
        _ = b := mul_one b
    have hu_eq : u' = u := by
      rw [hb_eq] at heq
      calc u' = 1 * u' := (one_mul u').symm
        _ = (P Fin.revPerm * P Fin.revPerm) * u' := by rw [hPrev_sq]
        _ = P Fin.revPerm * (b⁻¹ * b) * P Fin.revPerm * u' := by
            rw [hbinv_mul, mul_one]
        _ = P Fin.revPerm * b⁻¹ * (b * P Fin.revPerm * u') := by
            simp only [mul_assoc]
        _ = P Fin.revPerm * b⁻¹ * (b * P Fin.revPerm * u) := by rw [heq]
        _ = P Fin.revPerm * (b⁻¹ * b) * P Fin.revPerm * u := by
            simp only [mul_assoc]
        _ = (P Fin.revPerm * P Fin.revPerm) * u := by rw [hbinv_mul, mul_one]
        _ = u := by rw [hPrev_sq, one_mul]
    exact Prod.ext hb_eq hu_eq
  exact ⟨h1', h2, h3⟩
