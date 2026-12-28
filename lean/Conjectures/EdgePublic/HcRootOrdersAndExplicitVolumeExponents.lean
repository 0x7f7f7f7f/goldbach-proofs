import Mathlib

namespace Orders101

open MvPowerSeries Finsupp

theorem preserve : ∀ {σ τ : Type} [Fintype σ] {F K : Type} [Field F] [Field K]
    (u : MvPowerSeries σ F →+* MvPowerSeries τ K),
    (∀ R, MvPowerSeries.constantCoeff R = 0 → MvPowerSeries.constantCoeff (u R) = 0) →
    ∀ P, MvPowerSeries.order P ≤ MvPowerSeries.order (u P) := by
  classical
  intro σ τ _ F K _ _ u hu P
  apply ENat.forall_natCast_le_iff_le.mp
  intro n
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    intro hP
    have hz : constantCoeff P = 0 := by
      apply one_le_order_iff_constCoeff_eq_zero.mp
      exact le_trans (by simp) hP
    have hidx (m : σ →₀ ℕ) (hm : m ≠ 0) : ∃ i, single i 1 ≤ m := by
      obtain ⟨i, hi⟩ := support_nonempty_iff.mpr hm
      exact ⟨i, single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp hi))⟩
    let pick := fun m : σ →₀ ℕ => if h : m = 0 then (none : Option σ) else some ((hidx m h).choose)
    let R : σ → MvPowerSeries σ F := fun i d =>
      if pick (single i 1 + d) = some i then coeff (single i 1 + d) P else 0
    have hcoeff (i : σ) (d : σ →₀ ℕ) : coeff d (R i) =
        if pick (single i 1 + d) = some i then coeff (single i 1 + d) P else 0 := rfl
    have hdecomp : P = ∑ i, X i * R i := by
      apply MvPowerSeries.ext
      intro m
      rw [map_sum]
      by_cases hm : m = 0
      · subst m
        simp [hz]
      let i := (hidx m hm).choose
      have hi : single i 1 ≤ m := (hidx m hm).choose_spec
      have hp : pick m = some i := by simp [pick,hm,i]
      rw [Finset.sum_eq_single i]
      · rw [X, coeff_monomial_mul, ite_eq_left hi, one_mul, hcoeff, add_tsub_cancel_of_le hi, ite_eq_left hp]
      · intro j _ hj
        rw [X, coeff_monomial_mul]
        split
        · rename_i h
          rw [hcoeff,add_tsub_cancel_of_le h, ite_eq_right (by rw [hp]; simp [Ne.symm hj]),mul_zero]
        · rfl
      · simp
    have hR (i : σ) : (n : ENat) ≤ order (R i) := by
      apply nat_le_order
      intro d hd
      rw [hcoeff]
      split
      · apply coeff_of_lt_order
        apply lt_of_lt_of_le _ hP
        rw [map_add, degree_single]
        exact_mod_cast (show 1 + degree d < n.succ by omega)
      · rfl
    rw [hdecomp, map_sum]
    apply nat_le_order
    intro m hm
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul]
    apply coeff_of_lt_order
    have hx : 1 ≤ order (u (X i)) := one_le_order_iff_constCoeff_eq_zero.mpr (hu _ (constantCoeff_X i))
    refine lt_of_lt_of_le ?_ ((add_le_add hx (ih _ (hR i))).trans le_order_mul)
    rw [add_comm]
    exact_mod_cast hm

end Orders101

namespace Orders101

theorem partTwo (preserve : ∀ {σ τ : Type} [Fintype σ] {F K : Type} [Field F] [Field K]
    (u : MvPowerSeries σ F →+* MvPowerSeries τ K),
    (∀ R, MvPowerSeries.constantCoeff R = 0 → MvPowerSeries.constantCoeff (u R) = 0) →
    ∀ P, MvPowerSeries.order P ≤ MvPowerSeries.order (u P)) : (∀ (F : Type) [Field F] [DecidableEq F] (d r m : ℕ)
      (Δ : MvPowerSeries (Fin d) F)
      (slice : MvPowerSeries (Fin d) F →+* MvPowerSeries (Fin r) F)
      (root : Fin m → MvPowerSeries (Fin r) F)
      (coroot oddDir : Fin m → MvPowerSeries (Fin r) F →+* PowerSeries F)
      (a : Fin m → Fin r → ℤ),
      let even := Finset.univ.filter (fun i => ∀ j, (2:ℤ) ∣ a i j)
      (∀ R, MvPowerSeries.constantCoeff (slice R) = MvPowerSeries.constantCoeff R) →
      slice Δ = ∏ i, root i →
      (∀ i R, PowerSeries.constantCoeff (coroot i R) = MvPowerSeries.constantCoeff R ∧
        PowerSeries.constantCoeff (oddDir i R) = MvPowerSeries.constantCoeff R) →
      (∀ i, MvPowerSeries.constantCoeff (root i) = 0 →
        coroot i (root i) = 1-(1+PowerSeries.X)^2 ∧
        (i ∉ even → ∃ j, ¬ (2:ℤ) ∣ a i j ∧
          PowerSeries.coeff 1 (oddDir i (root i)) = -(a i j:F))) →
      (1-(1+PowerSeries.X)^2 : PowerSeries F).order = (if (2:F)=0 then 2 else 1) ∧
      (slice Δ).order = ∑ i, (root i).order ∧
      Δ.order ≤ (slice Δ).order ∧
      (slice Δ).order ≤ ((m+even.card:ℕ):ENat) ∧
      Δ.order ≤ ((2*m:ℕ):ENat) ∧
      ((2:F) ≠ 0 → Δ.order ≤ (m:ENat))) := by
  classical
  intro F _ _ d r m Δ slice root coroot oddDir a even hslice hprod hconst hdir
  have hexp : (1-(1+PowerSeries.X)^2 : PowerSeries F) =
      -(PowerSeries.X + PowerSeries.X + PowerSeries.X^2) := by ring
  have hcoef (n : ℕ) : PowerSeries.coeff n (1-(1+PowerSeries.X)^2 : PowerSeries F) =
      -((if n=1 then 1 else 0) + (if n=1 then 1 else 0) + (if n=2 then 1 else 0)) := by
    rw [hexp, map_neg, map_add, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hord : (1-(1+PowerSeries.X)^2 : PowerSeries F).order =
      (if (2:F)=0 then 2 else 1) := by
    by_cases h2 : (2:F) = 0
    · rw [ite_eq_left h2, ← Nat.cast_ofNat (R := ENat) (n := 2), PowerSeries.order_eq_nat]
      refine ⟨by simp [hcoef], ?_⟩
      intro i hi
      interval_cases i <;> simp [hcoef, one_add_one_eq_two, h2]
    · rw [ite_eq_right h2, ← Nat.cast_one (R := ENat), PowerSeries.order_eq_nat]
      refine ⟨by simp [hcoef, one_add_one_eq_two, h2], ?_⟩
      intro i hi
      interval_cases i
      simp [hcoef]
  have hsum : (slice Δ).order = ∑ i, (root i).order := by
    rw [hprod, MvPowerSeries.order_prod]
  have hle : Δ.order ≤ (slice Δ).order :=
    preserve slice (fun R h => (hslice R).trans h) Δ
  have hrestrict (u : MvPowerSeries (Fin r) F →+* PowerSeries F)
      (hu : ∀ R, PowerSeries.constantCoeff (u R) = MvPowerSeries.constantCoeff R)
      (i : Fin m) : (root i).order ≤ (u (root i)).order := by
    rw [PowerSeries.order_eq_order]
    exact preserve (τ := Unit) u (fun R h => (hu R).trans h) (root i)
  have hone (i : Fin m) : (root i).order ≤ (if (2:F)=0 then 2 else 1) := by
    by_cases hi : MvPowerSeries.constantCoeff (root i) = 0
    · have hs := hrestrict (coroot i) (fun R => (hconst i R).1) i
      rwa [(hdir i hi).1, hord] at hs
    · rw [not_ne_iff.mp (mt MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hi)]
      exact zero_le
  have heach (i : Fin m) :
      (root i).order ≤ 1 + (if i ∈ even then (1 : ENat) else 0) := by
    by_cases he : i ∈ even
    · rw [ite_eq_left he, one_add_one_eq_two]
      apply (hone i).trans
      split <;> norm_num
    rw [ite_eq_right he, add_zero]
    by_cases h2 : (2:F) = 0
    · by_cases hi : MvPowerSeries.constantCoeff (root i) = 0
      · obtain ⟨j, hj, hcoeff⟩ := (hdir i hi).2 he
        have ha : a i j = 2 * (a i j / 2) + 1 := by omega
        have hcast : (a i j : F) = 1 := by
          have hd := congrArg (fun t : ℤ => (t : F)) ha
          push_cast at hd
          simpa [h2] using hd
        apply (hrestrict (oddDir i) (fun R => (hconst i R).2) i).trans
        rw [← Nat.cast_one (R := ENat)]
        exact PowerSeries.order_le 1 (by rw [hcoeff, hcast]; simp)
      · rw [not_ne_iff.mp (mt MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hi)]
        exact zero_le
    · simpa only [ite_eq_right h2] using hone i
  have hbound : (slice Δ).order ≤ ((m+even.card:ℕ):ENat) := by
    rw [hsum]
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => heach i)).trans_eq ?_
    simp [Finset.sum_add_distrib]
  refine ⟨hord, hsum, hle, hbound, ?_, ?_⟩
  · apply (hle.trans hbound).trans
    have hc : even.card ≤ m := by simpa using Finset.card_le_univ even
    exact Nat.cast_le.mpr (by omega)
  · intro h2
    apply hle.trans
    rw [hsum]
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hone i)).trans_eq ?_
    simp [h2]

end Orders101

namespace Orders101

theorem partSix :
(∀ (Z H F : Type) [TopologicalSpace Z] [TopologicalSpace H]
      [TopologicalSpace F] [T2Space F] [Zero F] (K : Set Z) (H₀ : Set H)
      (I : Type) (coeff : I → Z × H → F) (deg : I → ℕ) (B : ℕ)
      (Ω : ℕ → Set Z),
      IsCompact K → IsCompact H₀ → (∀ i, Continuous (coeff i)) →
      (∀ z ∈ K, ∀ h ∈ H₀, ∃ i, deg i ≤ B ∧ coeff i (z,h) ≠ 0) →
      (∀ U : Set Z, IsOpen U → K ⊆ U → ∃ L, ∀ l ≥ L, Ω l ⊆ U) →
      ∃ J : Finset I, ∃ L, ∀ l ≥ L, ∀ z ∈ Ω l, ∀ h ∈ H₀,
        ∃ i ∈ J, deg i ≤ B ∧ coeff i (z,h) ≠ 0) := by
  classical
  intro Z H F _ _ _ _ _ K H₀ I coeff deg B Ω hK hH hc hcov hΩ
  let A : I → Set (Z × H) := fun i => {p | deg i ≤ B ∧ coeff i p ≠ 0}
  have hopen (i : I) : IsOpen (A i) :=
    isOpen_const.inter (isOpen_ne_fun (hc i) continuous_const)
  have hsub : K ×ˢ H₀ ⊆ ⋃ i, A i := by
    rintro ⟨z, h⟩ ⟨hz, hh⟩
    obtain ⟨i, hi⟩ := hcov z hz h hh
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨J, hJ⟩ := (hK.prod hH).elim_finite_subcover A hopen hsub
  have ho : IsOpen (⋃ i ∈ J, A i) := isOpen_biUnion fun i _ => hopen i
  obtain ⟨u, v, hu, _, hKu, hHv, huv⟩ := generalized_tube_lemma hK hH ho hJ
  obtain ⟨L, hL⟩ := hΩ u hu hKu
  refine ⟨J, L, ?_⟩
  intro l hl z hz h hh
  have hp : (z,h) ∈ u ×ˢ v := ⟨hL l hl hz, hHv hh⟩
  obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.mp (huv hp)
  exact ⟨i, hi, hmem⟩

theorem partSeven :
∀ (I T : Type) [Fintype I] (a : I → ℕ) (B : ℕ) (q : ℝ)
      (c : I → ℝ) (M : I → ℝ) (b : T → ℝ)
      (localVol : I → T → ℕ → ℝ) (V : T → ℕ → ℝ),
      0 < B → 1 < q → (∀ t, 0 ≤ b t) →
      (∀ i, a i ≤ B ∧ 0 ≤ M i) →
      (∀ i t n, localVol i t n ≤ M i ∧
        (a i = 0 → c i < n → localVol i t n = 0) ∧
        (0 < a i → localVol i t n ≤ M i*q^(-((n:ℝ)-c i)/a i))) →
      (∀ t n, V t n ≤ b t * ∑ i, localVol i t n) →
      ∃ C : ℝ, 0<C ∧ ∀ t n, V t n ≤ C*q^(-(n:ℝ)/B)*b t := by
  classical
  intro I T _ a B q c M b localVol V hB hq hb ha hloc hV
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  let D : I → ℝ := fun i => M i * q ^ (c i / (B : ℝ))
  have hD (i : I) : 0 ≤ D i := mul_nonneg (ha i).2 (Real.rpow_nonneg hq0.le _)
  have hbound (i : I) (t : T) (n : ℕ) :
      localVol i t n ≤ D i * q ^ (-(n : ℝ) / B) := by
    obtain ⟨h₁, h₂, h₃⟩ := hloc i t n
    unfold D
    rw [mul_assoc, ← Real.rpow_add hq0, ← add_div, ← sub_eq_add_neg]
    rcases le_or_gt (n : ℝ) (c i) with hn | hn
    · have hp := Real.one_le_rpow hq.le (div_nonneg (sub_nonneg.mpr hn) hB0.le)
      exact h₁.trans (le_mul_of_one_le_right (ha i).2 hp)
    rcases Nat.eq_zero_or_pos (a i) with hz | hp
    · rw [h₂ hz hn]
      exact mul_nonneg (ha i).2 (Real.rpow_nonneg hq0.le _)
    apply (h₃ hp).trans
    apply mul_le_mul_of_nonneg_left _ (ha i).2
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    rw [← neg_sub (n : ℝ) (c i), neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sub_nonneg.mpr hn.le)
      (by exact_mod_cast hp) (by exact_mod_cast (ha i).1))
  have hn : 0 ≤ ∑ i, D i := Finset.sum_nonneg (fun i _ => hD i)
  refine ⟨(∑ i, D i) + 1, by positivity, ?_⟩
  intro t n
  apply (hV t n).trans
  rw [mul_comm _ (b t)]
  apply mul_le_mul_of_nonneg_left _ (hb t)
  calc
    ∑ i, localVol i t n ≤ ∑ i, D i * q ^ (-(n : ℝ) / B) :=
      Finset.sum_le_sum (fun i _ => hbound i t n)
    _ = (∑ i, D i) * q ^ (-(n : ℝ) / B) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hq0.le _)

end Orders101

namespace Orders101

theorem partOne (preserve : ∀ {σ τ : Type} [Fintype σ] {F K : Type} [Field F] [Field K]
    (u : MvPowerSeries σ F →+* MvPowerSeries τ K),
    (∀ R, MvPowerSeries.constantCoeff R = 0 → MvPowerSeries.constantCoeff (u R) = 0) →
    ∀ P, MvPowerSeries.order P ≤ MvPowerSeries.order (u P)) : (∀ (F K : Type) [Field F] [Field K] (φ : F →+* K) (d s : ℕ)
      (P Q : MvPowerSeries (Fin d) F)
      (u : MvPowerSeries (Fin d) F →+* MvPowerSeries (Fin s) K),
      (P*Q).order = P.order+Q.order ∧
      (MvPowerSeries.map φ P).order = P.order ∧
      ((∀ R, MvPowerSeries.constantCoeff (u R) = φ (MvPowerSeries.constantCoeff R)) →
        P.order ≤ (u P).order)) := by
  intro F K _ _ φ d s P Q u
  refine ⟨MvPowerSeries.order_mul _ _, le_antisymm ?_ (MvPowerSeries.le_order_map φ), ?_⟩
  · apply MvPowerSeries.le_order
    intro d hd
    have h := MvPowerSeries.coeff_of_lt_order hd
    rw [MvPowerSeries.coeff_map] at h
    exact φ.injective (h.trans (map_zero φ).symm)
  · intro hc
    apply preserve u _ P
    intro R hR
    rw [hc,hR,map_zero]

theorem partThree : (∀ (r : ℕ) (a : Fin r → ℤ) (w : (Fin r → ℤ) ≃+ (Fin r → ℤ)),
      (∃ i, a i = 1) → ¬ (∃ b, w a = (2:ℤ) • b)) := by
  rintro r a w ⟨i,hi⟩ ⟨b,hb⟩
  have eq := congrArg w.symm hb
  rw [AddEquiv.symm_apply_apply,map_zsmul] at eq
  have h := congrFun eq i
  rw [hi,Pi.smul_apply,smul_eq_mul] at h
  omega

theorem partFour : (∀ (r : ℕ) (i j : Fin r), i ≠ j →
      ¬ (∃ b : Fin r → ℤ, (fun k => (if k=i then (1:ℤ) else 0) -
        (if k=j then 1 else 0)) = (2:ℤ) • b)) := by
  rintro r i j hne ⟨b,hb⟩
  have h := congrFun hb i
  simp [hne] at h
  omega

theorem partFive : (∀ (X : Type) (f : ℕ → X → ℝ) (M : ℝ) (N : ℕ),
      (∀ n ≤ N, ∀ x, |f n x| ≤ M) → (∀ n ≥ N, f n = f N) →
      ∀ n x, |f n x| ≤ M) := by
  intro X f M N hcut hstab n x
  rcases le_total n N with h|h
  · exact hcut n h x
  · rw [hstab n h]
    exact hcut N le_rfl x

end Orders101

open Orders101

theorem Conjectures.EdgePublic.HcRootOrdersAndExplicitVolumeExponents : (by
  classical
  exact ((∀ (F K : Type) [Field F] [Field K] (φ : F →+* K) (d s : ℕ)
      (P Q : MvPowerSeries (Fin d) F)
      (u : MvPowerSeries (Fin d) F →+* MvPowerSeries (Fin s) K),
      (P*Q).order = P.order+Q.order ∧
      (MvPowerSeries.map φ P).order = P.order ∧
      ((∀ R, MvPowerSeries.constantCoeff (u R) = φ (MvPowerSeries.constantCoeff R)) →
        P.order ≤ (u P).order)) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] (d r m : ℕ)
      (Δ : MvPowerSeries (Fin d) F)
      (slice : MvPowerSeries (Fin d) F →+* MvPowerSeries (Fin r) F)
      (root : Fin m → MvPowerSeries (Fin r) F)
      (coroot oddDir : Fin m → MvPowerSeries (Fin r) F →+* PowerSeries F)
      (a : Fin m → Fin r → ℤ),
      let even := Finset.univ.filter (fun i => ∀ j, (2:ℤ) ∣ a i j)
      (∀ R, MvPowerSeries.constantCoeff (slice R) = MvPowerSeries.constantCoeff R) →
      slice Δ = ∏ i, root i →
      (∀ i R, PowerSeries.constantCoeff (coroot i R) = MvPowerSeries.constantCoeff R ∧
        PowerSeries.constantCoeff (oddDir i R) = MvPowerSeries.constantCoeff R) →
      (∀ i, MvPowerSeries.constantCoeff (root i) = 0 →
        coroot i (root i) = 1-(1+PowerSeries.X)^2 ∧
        (i ∉ even → ∃ j, ¬ (2:ℤ) ∣ a i j ∧
          PowerSeries.coeff 1 (oddDir i (root i)) = -(a i j:F))) →
      (1-(1+PowerSeries.X)^2 : PowerSeries F).order = (if (2:F)=0 then 2 else 1) ∧
      (slice Δ).order = ∑ i, (root i).order ∧
      Δ.order ≤ (slice Δ).order ∧
      (slice Δ).order ≤ ((m+even.card:ℕ):ENat) ∧
      Δ.order ≤ ((2*m:ℕ):ENat) ∧
      ((2:F) ≠ 0 → Δ.order ≤ (m:ENat))) ∧
    (∀ (r : ℕ) (a : Fin r → ℤ) (w : (Fin r → ℤ) ≃+ (Fin r → ℤ)),
      (∃ i, a i = 1) → ¬ (∃ b, w a = (2:ℤ) • b)) ∧
    (∀ (r : ℕ) (i j : Fin r), i ≠ j →
      ¬ (∃ b : Fin r → ℤ, (fun k => (if k=i then (1:ℤ) else 0) -
        (if k=j then 1 else 0)) = (2:ℤ) • b)) ∧
    (∀ (X : Type) (f : ℕ → X → ℝ) (M : ℝ) (N : ℕ),
      (∀ n ≤ N, ∀ x, |f n x| ≤ M) → (∀ n ≥ N, f n = f N) →
      ∀ n x, |f n x| ≤ M) ∧
    (∀ (Z H F : Type) [TopologicalSpace Z] [TopologicalSpace H]
      [TopologicalSpace F] [T2Space F] [Zero F] (K : Set Z) (H₀ : Set H)
      (I : Type) (coeff : I → Z × H → F) (deg : I → ℕ) (B : ℕ)
      (Ω : ℕ → Set Z),
      IsCompact K → IsCompact H₀ → (∀ i, Continuous (coeff i)) →
      (∀ z ∈ K, ∀ h ∈ H₀, ∃ i, deg i ≤ B ∧ coeff i (z,h) ≠ 0) →
      (∀ U : Set Z, IsOpen U → K ⊆ U → ∃ L, ∀ l ≥ L, Ω l ⊆ U) →
      ∃ J : Finset I, ∃ L, ∀ l ≥ L, ∀ z ∈ Ω l, ∀ h ∈ H₀,
        ∃ i ∈ J, deg i ≤ B ∧ coeff i (z,h) ≠ 0) ∧
    ∀ (I T : Type) [Fintype I] (a : I → ℕ) (B : ℕ) (q : ℝ)
      (c : I → ℝ) (M : I → ℝ) (b : T → ℝ)
      (localVol : I → T → ℕ → ℝ) (V : T → ℕ → ℝ),
      0 < B → 1 < q → (∀ t, 0 ≤ b t) →
      (∀ i, a i ≤ B ∧ 0 ≤ M i) →
      (∀ i t n, localVol i t n ≤ M i ∧
        (a i = 0 → c i < n → localVol i t n = 0) ∧
        (0 < a i → localVol i t n ≤ M i*q^(-((n:ℝ)-c i)/a i))) →
      (∀ t n, V t n ≤ b t * ∑ i, localVol i t n) →
      ∃ C : ℝ, 0<C ∧ ∀ t n, V t n ≤ C*q^(-(n:ℝ)/B)*b t)) := by
  exact ⟨partOne preserve, partTwo preserve, partThree, partFour, partFive, partSix, partSeven⟩
