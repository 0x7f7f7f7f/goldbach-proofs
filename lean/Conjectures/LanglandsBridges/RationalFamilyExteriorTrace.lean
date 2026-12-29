import Mathlib

theorem rtTrace {E Y J : Type} [Field E] [Fintype Y] [Fintype J] [DecidableEq J]
    (T : Matrix Y Y E) (K : Matrix J J E) (U : (Y → E) →ₗ[E] (J → E))
    (d : Y → E) (e : J → E) (hi : Function.Injective U)
    (hj : ∀ j : J, (∃ v, U v = Pi.single j 1) ∨ (K j j = 0 ∧ ∀ v, U v j = 0))
    (ht : ∀ v, U (T.mulVec v) = K.mulVec (U v))
    (hd : ∀ v j, U (fun i => d i * v i) j = e j * U v j) :
    (∑ i, d i * T i i) = ∑ j, e j * K j j := by
  classical
  obtain ⟨M,hM⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let A : (Y → E) →ₗ[E] (Y → E) := (Matrix.diagonal d).toLin'.comp T.toLin'
  have hA (v : Y → E) : A v = fun i => d i * T.mulVec v i := by
    ext i
    simp [A,Matrix.mulVec_diagonal]
  have hh : M.comp (U.comp A) = A := by rw [← LinearMap.comp_assoc,hM,LinearMap.id_comp]
  calc
    _ = (LinearMap.toMatrix' A).trace := by
      rw [Matrix.trace]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.diag_apply,LinearMap.toMatrix'_apply,hA,Matrix.mulVec_single_one]
      rfl
    _ = (LinearMap.toMatrix' ((U.comp A).comp M)).trace := by
      conv_lhs => rw [← hh,LinearMap.toMatrix'_comp,Matrix.trace_mul_comm]
      simp only [LinearMap.toMatrix'_comp]
    _ = _ := by
      rw [Matrix.trace]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.diag_apply,LinearMap.toMatrix'_apply,LinearMap.comp_apply,LinearMap.comp_apply]
      rcases hj j with ⟨v,hv⟩|⟨hz,hz'⟩
      · have ht' : M (U v) = v := LinearMap.congr_fun hM v
        rw [← hv,ht',hA,hd,ht,hv,Matrix.mulVec_single_one]
        rfl
      · rw [hz',hz,mul_zero]

theorem rtNZ {E : Type} [Field E] {m : ℕ} (A D : Matrix (Fin m) (Fin m) E)
    (ha : ∀ v, A.mulVec v = v → v = 0)
    (hd : D = A ∨ (D * A = 1 ∧ A * D = 1)) : (1 - D).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hz
  apply hv
  apply ha
  rcases hd with rfl|⟨_,h'⟩
  · exact hz.symm
  · calc
      _ = A.mulVec (D.mulVec v) := congrArg _ hz
      _ = v := by rw [Matrix.mulVec_mulVec,h',Matrix.one_mulVec]

theorem rtGrp {E Y J Z P : Type} [Field E] [Fintype J] [DecidableEq J] [Group Z] [Group P] (π : Z →* P) (α : Z ≃* Z) (a : P ≃* P) (R : Z →* Matrix J J E) (K : Matrix J J E) (L : (Y → E) →ₗ[E] (P → J → E)) (hs : Function.Surjective π) (ha : ∀ z, π (α z) = a (π z)) (hw : ∀ z, π z = 1 → ∃ w, π w = 1 ∧ w * (α w)⁻¹ = z) (hd : ∀ z, π z = 1 → ∀ i j, i ≠ j → R z i j = 0) (hK : ∀ z, K * R z = R (α z) * K) (hl : Function.Injective L) (hr : ∀ v, v ∈ LinearMap.range L ↔ (∀ z g, v (π z * g) = (R z).mulVec (v g))) : Function.Injective (fun v => L v 1) ∧ ∀ j : J, (∃ v, L v 1 = Pi.single j 1) ∨ (K j j = 0 ∧ ∀ v, L v 1 j = 0) := by
  classical
  have hv (v : Y → E) (z : Z) : L v (π z) = (R z).mulVec (L v 1) := by
    simpa using (hr _).mp (LinearMap.mem_range_self L v) z 1
  constructor
  · intro x y he
    change L x 1 = L y 1 at he
    apply hl
    funext g
    obtain ⟨z,rfl⟩ := hs g
    rw [hv,hv,he]
  intro j
  by_cases h : ∀ z, π z = 1 → R z j j = 1
  · left
    let u : J → E := Pi.single j 1
    have hu (z) (hz : π z = 1) : (R z).mulVec u = u := by
      rw [show u = Pi.single j 1 from rfl,Matrix.mulVec_single_one]
      funext i
      by_cases hij : i = j
      · subst i
        simpa [Matrix.col] using h z hz
      · simp [Matrix.col,hd z hz i j hij,Pi.single_apply,hij]
    have hs₁ := hs
    choose f hf using hs₁
    let v : P → J → E := fun g => (R (f g)).mulVec u
    have he (z : Z) : v (π z) = (R z).mulVec u := by
      have ht := hu (z⁻¹ * f (π z)) (by rw [map_mul,map_inv,hf,inv_mul_cancel])
      calc
        _ = (R z).mulVec ((R (z⁻¹ * f (π z))).mulVec u) := by
          rw [Matrix.mulVec_mulVec, ← map_mul,mul_inv_cancel_left]
        _ = _ := by rw [ht]
    have hi : v ∈ LinearMap.range L := by
      apply (hr v).mpr
      intro z g
      obtain ⟨l,rfl⟩ := hs g
      rw [← map_mul,he,he,map_mul,Matrix.mulVec_mulVec]
    obtain ⟨x,hx⟩ := hi
    refine ⟨x,?_⟩
    rw [hx]
    exact hu (f 1) (hf 1)
  right
  push Not at h
  obtain ⟨z,hz,hz'⟩ := h
  have hm (z : Z) (hz : π z = 1) (B : Matrix J J E) :
      (R z * B) j j = R z j j * B j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro i _ hi
      rw [hd z hz j i (Ne.symm hi),zero_mul]
    · simp
  have hn (z : Z) (hz : π z = 1) (B : Matrix J J E) :
      (B * R z) j j = B j j * R z j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro i _ hi
      rw [hd z hz i j hi,mul_zero]
    · simp
  constructor
  · obtain ⟨w,hp,rfl⟩ := hw z hz
    have hp' : π (α w) = 1 := by rw [ha,hp,map_one]
    have hq : π ((α w)⁻¹) = 1 := by rw [map_inv,hp',inv_one]
    have he := congrArg (fun M : Matrix J J E => M j j) (hK w)
    change (K * R w) j j = (R (α w) * K) j j at he
    rw [hn w hp, hm _ hp',mul_comm (R _ j j)] at he
    by_contra hh
    have e := mul_left_cancel₀ hh he
    apply hz'
    rw [map_mul,hn _ hq,e,← hn _ hq,← map_mul,mul_inv_cancel,map_one,Matrix.one_apply_eq]
  intro v
  have e := congrFun (hv v z) j
  rw [hz,Matrix.mulVec,dotProduct,Finset.sum_eq_single j] at e
  · apply (mul_eq_zero.mp (show (R z j j - 1) * L v 1 j = 0 by
      rw [sub_mul,one_mul,sub_eq_zero]; exact e.symm)).resolve_left (sub_ne_zero.mpr hz')
  · intro i _ hi
    simp [hd z hz j i (Ne.symm hi)]
  · simp

theorem rtDet {E : Type} [Field E] [CharZero E] {m : ℕ} (D : Matrix (Fin m) (Fin m) E) :
    (∑ s : Finset (Fin m), (-1:E)^s.card *
      (D.submatrix (fun i : ↥s => i.1) (fun i : ↥s => i.1)).det) = (1 - D).det := by
  classical
  rw [sub_eq_add_neg, add_comm]
  let A := (Matrix.detRowAlternating : ((Fin m) → E) [⋀^(Fin m)]→ₗ[E] E)
  change _ = A ((fun i => (-D) i) + (fun i => (1 : Matrix (Fin m) (Fin m) E) i))
  rw [A.map_add_univ]
  refine Finset.sum_congr rfl ?_
  intro s _
  have h := Matrix.det_piecewise_one_eq_submatrix_det (-D) s
  simp only [Matrix.submatrix_neg, Pi.neg_apply, Matrix.det_neg, Fintype.card_coe] at h
  exact h.symm



set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.RationalFamilyExteriorTrace : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (O : Type) (n : O → ℕ)
      (o : O) (τ : O → O),
      let H := fun i : O => Fin (n i) → E
      ∀ (u : H o) (β θ : ∀ i, H i ≃ₗ[E] H (τ i))
        (F : O → Type) (h : ∀ i, F i → H o →ₗ[E] H i)
        (k : ∀ i, F i → H (τ o) →ₗ[E] H (τ i)),
        u ≠ 0 → (∀ v : H o, ∃ a : E, v = a • u) →
        (∀ i (v : H i), ∃ f : F i, h i f u = v) →
        (∀ i (f : F i) (v : H o), β i (h i f v) = k i f (β o v)) →
        (∀ i (f : F i) (v : H o), θ i (h i f v) = k i f (θ o v)) →
        ∀ (Y W : Type) [Fintype Y] (d : Y → ℤ) (l : ℤ)
          (B : Y → O) (e : ∀ y, H (B y)) (c : ∀ y, H (B y) →ₗ[E] E)
          (r : ∀ y, H (τ (B y)) →ₗ[E] H (B y)) (T : Matrix Y Y E)
          (t : W → E) (s₀ s₁ : Finset W),
          (∀ y, T y y = c y (r y (β (B y) (e y)))) →
          (∑ y, (-1 : E) ^ (d y + l) * c y (r y (θ (B y) (e y)))) =
            (∑ w ∈ s₀, t w) - (∑ w ∈ s₁, t w) →
          (((∑ y, (-1 : E) ^ d y * T y y) ≠ 0 → ∃ w, t w ≠ 0) ∧
           (∀ (m : ℕ) (Z P : Type) [Group Z] [Group P] [Fintype P]
              (π : Z →* P) (α : Z ≃* Z) (a : P ≃* P)
              (A D : Matrix (Fin m) (Fin m) E),
              let J := Finset (Fin m)
              ∀ (R : Z →* Matrix J J E) (K : Matrix J J E)
                (L : (Y → E) →ₗ[E] (P → J → E)),
                Function.Surjective π → (∀ z, π (α z) = a (π z)) →
                (∀ z, π z = 1 → ∃ w, π w = 1 ∧ w * (α w)⁻¹ = z) →
                (∀ z, π z = 1 → ∀ i j, i ≠ j → R z i j = 0) →
                (∀ z, K * R z = R (α z) * K) →
                (∀ v, A.mulVec v = v → v = 0) →
                (D = A ∨ (D * A = 1 ∧ A * D = 1)) →
                (∀ s : Finset (Fin m), K s s =
                  (D.submatrix (fun i : ↥s => i.1) (fun i : ↥s => i.1)).det) →
                Function.Injective L →
                (∀ v, v ∈ LinearMap.range L ↔
                  (∀ z g, v (π z * g) = (R z).mulVec (v g))) →
                (∀ v g, L (T.mulVec v) (a g) = K.mulVec (L v g)) →
                (∀ v g (s : Finset (Fin m)),
                  L (fun y => (-1 : E) ^ d y * v y) g s =
                    (-1 : E) ^ s.card * L v g s) →
                (∑ y, (-1 : E) ^ d y * T y y) = (1 - D).det ∧
                (∃ w, t w ≠ 0)))) := by
  classical
  intro E _ _ O n o τ H u β θ F h k hu hsp hgen hb ht Y W _ d l B e c r T t s₀ s₁ hT hs
  have hdet : (∑ y, (-1 : E) ^ d y * T y y) ≠ 0 → ∃ w, t w ≠ 0 := by
    intro hn
    obtain ⟨a,ha⟩ := hsp ((β o).symm (θ o u))
    have h0 : θ o u = a • β o u := by
      simpa using congrArg (β o) ha
    have an : a ≠ 0 := by
      intro he
      apply hu
      apply (θ o).injective
      rw [h0,he,zero_smul,map_zero]
    have hi (i : O) (v : H i) : θ i v = a • β i v := by
      obtain ⟨f,rfl⟩ := hgen i v
      rw [hb,ht,h0,map_smul]
    by_contra! ht'
    apply (mul_ne_zero (mul_ne_zero an (zpow_ne_zero l (neg_ne_zero.mpr (one_ne_zero : (1:E) ≠ 0)))) hn)
    rw [Finset.mul_sum]
    refine Eq.trans (b := ∑ y, (-1 : E) ^ (d y + l) * c y (r y (θ (B y) (e y)))) ?_ ?_
    · apply Finset.sum_congr rfl
      intro y _
      rw [hi,map_smul,map_smul,smul_eq_mul,hT,zpow_add₀ (by norm_num : (-1:E) ≠ 0)]
      ring
    · rw [hs]
      simp [ht']
  refine ⟨hdet,?_⟩
  intro m Z P _ _ _ π α a A D J R K L hπ hα hw hd hK ha hD hk hL hr hLt hLd
  obtain ⟨hi,hj⟩ := rtGrp π α a R K L hπ hα hw hd hK hL hr
  let U := (LinearMap.proj (1 : P) : (P → J → E) →ₗ[E] (J → E)).comp L
  have ht' (v) : U (T.mulVec v) = K.mulVec (U v) := by
    have hh := hLt v 1
    rw [map_one] at hh
    exact hh
  have eq := rtTrace T K U (fun y => (-1 : E) ^ d y) (fun s : Finset (Fin m) => (-1 : E) ^ s.card)
    hi hj ht' (fun v j => hLd v 1 j)
  have he : (∑ y, (-1 : E) ^ d y * T y y) = (1 - D).det := by
    rw [eq, ← rtDet D]
    apply Finset.sum_congr rfl
    intro s _
    rw [hk]
  refine ⟨he,hdet ?_⟩
  rw [he]
  exact rtNZ A D ha hD


