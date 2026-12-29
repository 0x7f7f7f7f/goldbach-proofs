import Mathlib

-- e005-s8201. Route credit: bangbangcow, RationalFamilyExteriorTrace.lean
-- (Apache-2.0, c9ae742309d36355e3325656e9673da4832f88b8), via the review notes.
open scoped Matrix

private lemma collectPowers {I : Type} [Fintype I] (x : ℂˣ) (f : I → ℤ) :
    ∏ i, x ^ f i = x ^ (∑ i, f i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

private lemma rootN (x : ℂˣ) (n : ℕ) (hn : 0 < n) : ∃ y : ℂˣ, y ^ n = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hn
  have h : z ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z h, Units.ext (by simpa using hz)⟩

private lemma rootZ (n : ℤ) (hn : n ≠ 0) (x : ℂˣ) : ∃ y : ℂˣ, y ^ n = x := by
  cases n with
  | ofNat n => change (n : ℤ) ≠ 0 at hn; simpa using rootN x n (by omega)
  | negSucc n =>
    obtain ⟨y, hy⟩ := rootN x⁻¹ (n+1) (by omega)
    exact ⟨y, by rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast, hy, inv_inv]⟩

set_option maxHeartbeats 2000000 in
private lemma torusResult {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ) :
    let p := fun x : Fin d → ℂˣ => fun i => ∏ j, x j ^ C i j
    Set.Finite {x | p x = 1} → C.det ≠ 0 ∧ Function.Surjective p := by
  intro p hf
  have hd : C.det ≠ 0 := by
    intro he
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    let b : ℂˣ := Units.mk0 2 (by norm_num)
    let g := fun t : ℤ => fun j => (b ^ t) ^ v j
    have hg : Function.Injective g := by
      intro t u h
      have hh : b ^ (t * v i) = b ^ (u * v i) := by
        rw [zpow_mul, zpow_mul]; exact congrFun h i
      have hn := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) hh
      simp [b, norm_zpow] at hn
      exact hn.resolve_right hi
    apply (Set.infinite_range_of_injective hg).not_finite
    apply hf.subset
    rintro _ ⟨t, rfl⟩
    change p (g t) = 1
    funext k
    have hk : ∑ j, C k j * v j = 0 := congrFun hz k
    simp only [p, g, ← zpow_mul (b ^ t), mul_comm (v _) (C k _), collectPowers, hk,
      zpow_zero, Pi.one_apply]
  refine ⟨hd, fun x => ?_⟩
  choose y hy using fun i => rootZ C.det hd (x i)
  refine ⟨fun j => ∏ k, y k ^ C.adjugate j k, ?_⟩
  funext i
  simp only [p, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  have h (k : Fin d) : ∑ j, C.adjugate j k * C i j = C.det * (1 : Matrix _ _ ℤ) i k := by
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      mul_comm (C i _) _] using congrArg (fun M : Matrix (Fin d) (Fin d) ℤ => M i k)
        (Matrix.mul_adjugate C)
  simp only [collectPowers, h, Matrix.one_apply]
  rw [Finset.prod_eq_single i]
  · simp [hy]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private lemma signedMinors {m : ℕ} (D : Matrix (Fin m) (Fin m) ℂ) :
    (1-D).det = ∑ s : Finset (Fin m), (-1 : ℂ)^s.card *
      (D.submatrix (fun i : ↥s => i.1) (fun i : ↥s => i.1)).det := by
  classical
  rw [sub_eq_add_neg, add_comm]
  let W := (Matrix.detRowAlternating : (Fin m → ℂ) [⋀^Fin m]→ₗ[ℂ] ℂ)
  change W ((-D).row + (1 : Matrix (Fin m) (Fin m) ℂ).row) = _
  rw [W.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  refine (Matrix.det_piecewise_one_eq_submatrix_det (-D) s).trans ?_
  change (-(D.submatrix (fun i : ↥s => i.1) (fun i : ↥s => i.1))).det = _
  rw [Matrix.det_neg, Fintype.card_coe]

set_option maxHeartbeats 5000000 in
theorem Conjectures.LanglandsBridges.RegularVacuumReturnBothDirections : (by
  classical
  exact
    ∀ (d m q n : ℕ) (Z P : Type) [Group Z] [Group P] [Fintype P]
      (π : Z →* P) (α : Z ≃* Z) (a : P ≃* P)
      (ι : (Fin d → ℂˣ) →* Z) (C : Matrix (Fin d) (Fin d) ℤ)
      (A D : Matrix (Fin m) (Fin m) ℂ),
      let pow := fun x : Fin d → ℂˣ => fun i => ∏ j, x j ^ C i j
      let J := Finset (Fin m)
      1 < q → 0 < n → Function.Surjective π →
      (∀ z, π (α z) = a (π z)) →
      (∀ z, (π z = 1 ↔ ∃ x, ι x = z)) →
      (∀ x, ι (pow x) = ι x * (α (ι x))⁻¹) →
      Set.Finite {x : Fin d → ℂˣ | pow x = 1} →
      (∀ v : Fin m → ℂ, ∀ b : ℂ, (v ≠ 0 → (A^n).mulVec v = b • v →
        ‖b‖ = (q : ℝ)^n ∨ ‖b‖ = ((q : ℝ)^n)⁻¹)) →
      (D = A ∨ (D*A = 1 ∧ A*D = 1)) →
      C.det ≠ 0 ∧ Function.Surjective pow ∧
      (∀ z, (π z = 1 → ∃ w, π w = 1 ∧ w * (α w)⁻¹ = z)) ∧
      (∀ v : Fin m → ℂ, (A.mulVec v = v → v = 0)) ∧
      ∀ (R : Z →* Matrix J J ℂ) (K : Matrix J J ℂ)
        (Y : Type) [Fintype Y] (deg : Y → ℤ) (T : Matrix Y Y ℂ)
        (L : (Y → ℂ) →ₗ[ℂ] (P → J → ℂ)),
        (∀ z, (π z = 1 → ∀ i j, (i ≠ j → R z i j = 0))) →
        (∀ z, K * R z = R (α z) * K) →
        (∀ s : J, K s s =
          (D.submatrix (fun i : ↥s => i.1) (fun i : ↥s => i.1)).det) →
        Function.Injective L →
        (∀ v, (v ∈ LinearMap.range L ↔
          ∀ z g, v (π z * g) = (R z).mulVec (v g))) →
        (∀ v g, L (T.mulVec v) (a g) = K.mulVec (L v g)) →
        (∀ v g s, L (fun y => (-1 : ℂ)^(deg y) * v y) g s =
          (-1 : ℂ)^s.card * L v g s) →
        let str := ∑ y, (-1 : ℂ)^(deg y) * T y y
        str = (1-D).det ∧ str ≠ 0 ∧
        ∀ (O : Type) (b : O → ℕ) (o : O) (τ : O → O),
          let H := fun i => Fin (b i) → ℂ
          ∀ (u : H o) (β θ : ∀ i, H i ≃ₗ[ℂ] H (τ i))
            (F : O → Type) (h : ∀ i, F i → H o →ₗ[ℂ] H i)
            (k : ∀ i, F i → H (τ o) →ₗ[ℂ] H (τ i))
            (B : Y → O) (e : ∀ y, H (B y)) (c : ∀ y, H (B y) →ₗ[ℂ] ℂ)
            (r : ∀ y, H (τ (B y)) →ₗ[ℂ] H (B y)) (l : ℤ),
            u ≠ 0 → (∀ v : H o, ∃ t : ℂ, v = t • u) →
            (∀ i (v : H i), ∃ f : F i, h i f u = v) →
            (∀ i f v, β i (h i f v) = k i f (β o v)) →
            (∀ i f v, θ i (h i f v) = k i f (θ o v)) →
            (∀ y, T y y = c y (r y (β (B y) (e y)))) →
            (∑ y, (-1 : ℂ)^(deg y + l) * c y (r y (θ (B y) (e y)))) ≠ 0) := by
  classical
  intro d m q n Z P _ _ _ π α a ι C A D pow J hq hn hp ha hker hpow hfin hspec hD
  obtain ⟨hd, hs⟩ := torusResult C hfin
  have lang (z : Z) (hz : π z = 1) : ∃ w, π w = 1 ∧ w * (α w)⁻¹ = z := by
    obtain ⟨x, rfl⟩ := (hker z).mp hz
    obtain ⟨y, hy⟩ := hs x
    exact ⟨ι y, (hker _).mpr ⟨y, rfl⟩, (hpow y).symm.trans (congrArg ι hy)⟩
  have fixed (v : Fin m → ℂ) (hv : A.mulVec v = v) : v = 0 := by
    by_contra h
    have iter (j : ℕ) : (A^j).mulVec v = v := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
    have gt : 1 < (q : ℝ)^n := one_lt_pow₀ (by exact_mod_cast hq) hn.ne'
    have hb := hspec v 1 h (by simpa using iter n)
    rw [norm_one] at hb
    rcases hb with he | he
    · exact gt.ne he
    · exact (inv_lt_one_of_one_lt₀ gt).ne he.symm
  refine ⟨hd, hs, lang, fixed, ?_⟩
  intro R K Y _ deg T L diag intertw minors inj ran trans sign str
  have equiv (v : Y → ℂ) := (ran (L v)).mp ⟨v, rfl⟩
  let E : (Y → ℂ) →ₗ[ℂ] (J → ℂ) := (LinearMap.proj 1).comp L
  have eval (v : Y → ℂ) (z : Z) : L v (π z) = (R z).mulVec (E v) := by
    change L v (π z) = (R z).mulVec (L v 1)
    simpa only [mul_one] using equiv v z 1
  have ei : Function.Injective E := by
    intro u v he
    apply inj
    funext g
    obtain ⟨z, rfl⟩ := hp g
    rw [eval, eval, he]
  obtain ⟨G, hg⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ei)
  have ge (v : Y → ℂ) : G (E v) = v := DFunLike.congr_fun hg v
  have de (z : Z) (hz : π z = 1) (s : J) (v : J → ℂ) :
      (R z).mulVec v s = R z s s * v s := by
    change ∑ j, R z s j * v j = _
    exact Fintype.sum_eq_single s fun j hj => by rw [diag z hz s j hj.symm, zero_mul]
  let good := fun s : J => ∀ z, π z = 1 → R z s s = 1
  have supportE (s : J) (bad : ¬ good s) (v : Y → ℂ) : E v s = 0 := by
    by_contra he
    apply bad
    intro z hz
    apply mul_right_cancel₀ he
    rw [one_mul, ← de z hz, ← eval, hz]
    rfl
  have supportK (s : J) (bad : ¬ good s) : K s s = 0 := by
    by_contra he
    apply bad
    intro z hz
    obtain ⟨w, hw, rfl⟩ := lang z hz
    have hw' : π (α w) = 1 := by rw [ha, hw, map_one]
    have eq := congrArg (fun M : Matrix J J ℂ => M s s) (intertw w)
    simp only [Matrix.mul_apply] at eq
    rw [Fintype.sum_eq_single s (fun j hj => by rw [diag w hw j s hj, mul_zero]),
      Fintype.sum_eq_single s (fun j hj => by rw [diag _ hw' s j hj.symm, zero_mul]),
      mul_comm (K s s)] at eq
    have same := mul_right_cancel₀ he eq
    have rel : R (w * (α w)⁻¹) * R (α w) = R w := by rw [← map_mul]; simp
    have unit : R ((α w)⁻¹) * R (α w) = 1 := by rw [← map_mul]; simp
    have nz : R (α w) s s ≠ 0 := by
      have h := congrArg (fun M : Matrix J J ℂ => M s s) unit
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
      rw [Fintype.sum_eq_single s (fun j hj => by rw [diag _ hw' j s hj, mul_zero])] at h
      exact right_ne_zero_of_mul_eq_one h
    apply mul_right_cancel₀ nz
    have hr := congrArg (fun M : Matrix J J ℂ => M s s) rel
    simp only [Matrix.mul_apply] at hr
    rw [Fintype.sum_eq_single s (fun j hj => by rw [diag _ hw' j s hj, mul_zero])] at hr
    rw [one_mul, hr, same]
  have lift (s : J) (hs' : good s) : E (G (Pi.single s 1)) = Pi.single s 1 := by
    let x : J → ℂ := Pi.single s 1
    have inv (z : Z) (hz : π z = 1) : (R z).mulVec x = x := by
      funext j
      rw [de z hz]
      by_cases hj : j = s
      · subst j; rw [hs' z hz, one_mul]
      · simp [x, hj]
    have agree (z w : Z) (he : π z = π w) : (R z).mulVec x = (R w).mulVec x := by
      have h := inv (w⁻¹ * z) (by rw [map_mul, map_inv, he, inv_mul_cancel])
      calc
        _ = (R w * R (w⁻¹ * z)).mulVec x := by rw [← map_mul]; simp
        _ = _ := by rw [← Matrix.mulVec_mulVec, h]
    choose f hf using hp
    let V := fun g => (R (f g)).mulVec x
    have hr : V ∈ LinearMap.range L := by
      apply (ran V).mpr
      intro z g
      unfold V
      rw [Matrix.mulVec_mulVec, ← map_mul]
      exact agree _ _ (by rw [hf, map_mul, hf])
    obtain ⟨v, hv⟩ := hr
    have hx : E v = x := by
      change L v 1 = x
      rw [hv]
      exact inv _ (hf 1)
    change E (G x) = x
    rw [← hx, ge]
  let U := (Matrix.diagonal (fun y => (-1 : ℂ)^(deg y))).mulVecLin.comp T.mulVecLin
  have ue (v : Y → ℂ) (s : J) : E (U v) s = (-1 : ℂ)^s.card * K.mulVec (E v) s := by
    have ht := trans v 1
    rw [map_one] at ht
    change L ((Matrix.diagonal _).mulVec (T.mulVec v)) 1 s = _
    rw [show (Matrix.diagonal (fun y => (-1 : ℂ)^(deg y))).mulVec (T.mulVec v) =
      fun y => (-1 : ℂ)^(deg y) * T.mulVec v y from funext (Matrix.mulVec_diagonal _ _), sign, ht]
    rfl
  have traceEq : str = ∑ s : Finset (Fin m), (-1 : ℂ)^s.card * K s s := by
    calc
      str = (LinearMap.toMatrix' (G.comp (E.comp U))).trace := by
        rw [← LinearMap.comp_assoc, hg, LinearMap.id_comp]
        apply Finset.sum_congr rfl
        intro y _
        rw [Matrix.diag_apply, LinearMap.toMatrix'_apply]
        simp [U, Matrix.mulVec_diagonal, Matrix.col_apply]
      _ = (LinearMap.toMatrix' ((E.comp U).comp G)).trace := by
        rw [LinearMap.toMatrix'_comp, Matrix.trace_mul_comm, ← LinearMap.toMatrix'_comp]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Matrix.diag_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
          LinearMap.comp_apply]
        by_cases h : good s
        · rw [ue, lift s h, Matrix.mulVec_single_one, Matrix.col_apply]
        · rw [supportE s h, supportK s h, mul_zero]
  have total : str = (1-D).det := by
    rw [traceEq, signedMinors]
    exact Finset.sum_congr rfl fun s _ => congrArg (_ * ·) (minors s)
  have nz : str ≠ 0 := by
    rw [total]
    intro he
    obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    apply hv
    apply fixed
    rcases hD with rfl | ⟨_, had⟩
    · exact h.symm
    · calc
        A.mulVec v = A.mulVec (D.mulVec v) := congrArg A.mulVec h
        _ = v := by rw [Matrix.mulVec_mulVec, had, Matrix.one_mulVec]
  refine ⟨total, nz, ?_⟩
  intro O b o τ H u β θ F h k B e c r l hu span gen natB natT entries
  obtain ⟨t, ht⟩ := span ((β o).symm (θ o u))
  have ho : θ o u = t • β o u := by
    simpa using congrArg (β o) ht
  have nt : t ≠ 0 := by
    intro he
    apply hu
    apply (θ o).injective
    rw [ho, he, zero_smul, map_zero]
  have scalar (i : O) (v : H i) : θ i v = t • β i v := by
    obtain ⟨f, rfl⟩ := gen i v
    rw [natT, ho, map_smul, natB]
  convert mul_ne_zero (mul_ne_zero (show (-1 : ℂ)^l ≠ 0 by exact zpow_ne_zero _ (by norm_num)) nt) nz using 1
  unfold str
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [entries, scalar, map_smul, map_smul, smul_eq_mul, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  ring
