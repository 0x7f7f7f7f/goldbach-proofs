import Mathlib

namespace TemperedTwistAux

open Matrix

theorem frobenius_inertia_generate {W A : Type} [Group W] [CommGroup A] (recip : W →* A)
    (deg : A →* Multiplicative ℤ) (Φ : W) (hΦ : deg (recip Φ) = Multiplicative.ofAdd (1 : ℤ))
    (H : Subgroup W) (h1 : (deg.comp recip).ker ≤ H) (h2 : Φ ∈ H) (w : W) : w ∈ H := by
  have hw : w * Φ ^ (-(Multiplicative.toAdd (deg (recip w)))) ∈ H := by
    apply h1
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_mul, map_zpow, map_zpow, hΦ]
    apply Multiplicative.toAdd.injective
    simp
  have h3 := H.mul_mem hw (H.zpow_mem h2 (Multiplicative.toAdd (deg (recip w))))
  simpa using h3

theorem isDiag_mul_of_isDiag {n : ℕ} {D E : Matrix (Fin n) (Fin n) ℂ} (hD : D.IsDiag)
    (hE : E.IsDiag) : (D * E).IsDiag := by
  rw [← hD.diagonal_diag, ← hE.diagonal_diag, diagonal_mul_diagonal]
  exact isDiag_diagonal _

theorem isDiag_of_mul_eq_one {n : ℕ} {D E : Matrix (Fin n) (Fin n) ℂ} (hD : D.IsDiag)
    (h : D * E = 1) : E.IsDiag := by
  rw [← Matrix.inv_eq_right_inv h, ← hD.diagonal_diag, inv_diagonal]
  exact isDiag_diagonal _

theorem place_characters {n : ℕ} (hn : 0 < n) {W A : Type} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (recip : W →* A) (deg : A →* Multiplicative ℤ) (Φ : W) (r : W →* Matrix (Fin n) (Fin n) ℂ)
    (hsurj : Function.Surjective recip) (hopen : IsOpenMap recip)
    (hΦ : deg (recip Φ) = Multiplicative.ofAdd (1 : ℤ)) (hun : IsOpen (deg.ker : Set A))
    (hrk : IsOpen (r ⁻¹' {1} : Set W))
    (hcomm : ∀ w ∈ recip.ker,
      w ∈ closure (↑(Subgroup.closure {z : W | ∃ a b, z = a*b*a⁻¹*b⁻¹}) : Set W))
    (m : ℕ) (hm : 0 < m)
    (hin : ∀ w ∈ (deg.comp recip).ker, (r w).det ^ m = 1 ∧
      ∃ s : ℂˣ, r w = (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    (B C : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) (hBC : B * C = 1) (hCB : C * B = 1)
    (hBΦ : B * r Φ * C = diagonal z) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ (η : Fin n → A →* ℂˣ) (ξ : A →* ℂˣ),
      (∀ i, IsOpen ((η i).ker : Set A) ∧ ∀ x, ‖(η i x : ℂ)‖ = 1) ∧
      (∃ B C : Matrix (Fin n) (Fin n) ℂ, B * C = 1 ∧ C * B = 1 ∧
        ∀ w, B * r w * C = diagonal (fun i => (η i (recip w) : ℂ))) ∧
      IsOpen (ξ.ker : Set A) ∧ (Set.range ξ).Finite ∧
      (∀ w ∈ (deg.comp recip).ker, (ξ (recip w) : ℂ) • r w = 1) ∧
      ∀ i, (∀ x ∈ deg.ker, ξ x * η i x = 1) ∧ ∀ x, ‖((ξ x * η i x : ℂˣ) : ℂ)‖ = 1 := by
  classical
  let ψ : W →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun w => B * r w * C
      map_one' := by simp [hBC]
      map_mul' := fun x y => by
        show B * r (x * y) * C = B * r x * C * (B * r y * C)
        rw [map_mul]
        calc B * (r x * r y) * C = B * r x * (C * B) * r y * C := by
              rw [hCB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = B * r x * C * (B * r y * C) := by simp only [Matrix.mul_assoc] }
  have hψ : ∀ w, ψ w = B * r w * C := fun w => rfl
  have hinS : ∀ w ∈ (deg.comp recip).ker, ∃ s : ℂˣ,
      r w = (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      ψ w = (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ (s : ℂ) ^ (n * m) = 1 := by
    intro w hw
    obtain ⟨hdet, s, hs⟩ := hin w hw
    refine ⟨s, hs, ?_, ?_⟩
    · rw [hψ, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hBC]
    · rw [hs, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul] at hdet
      exact hdet
  have hnorm_s : ∀ s : ℂ, s ^ (n * m) = 1 → ‖s‖ = 1 := by
    intro s hs
    have h := congrArg (fun x : ℂ => ‖x‖) hs
    simp only [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_ne_zero hn.ne' hm.ne')).1 h
  let H : Subgroup W :=
    { carrier := {w | (ψ w).IsDiag}
      mul_mem' := fun {x y} hx hy => by
        show (ψ (x * y)).IsDiag
        rw [map_mul]
        exact isDiag_mul_of_isDiag hx hy
      one_mem' := by
        show (ψ 1).IsDiag
        rw [map_one]
        exact isDiag_one
      inv_mem' := fun {x} hx => by
        show (ψ x⁻¹).IsDiag
        refine isDiag_of_mul_eq_one hx ?_
        rw [← map_mul, mul_inv_cancel, map_one] }
  have hdiag : ∀ w, (ψ w).IsDiag := by
    intro w
    refine frobenius_inertia_generate recip deg Φ hΦ H ?_ ?_ w
    · intro x hx
      obtain ⟨s, -, hs, -⟩ := hinS x hx
      show (ψ x).IsDiag
      rw [hs]
      exact isDiag_smul_one _ _
    · show (ψ Φ).IsDiag
      rw [hψ, hBΦ]
      exact isDiag_diagonal _
  let χ0 : Fin n → W →* ℂ := fun i =>
    { toFun := fun w => ψ w i i
      map_one' := by simp
      map_mul' := fun x y => by
        show ψ (x * y) i i = ψ x i i * ψ y i i
        rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single i]
        · intro j _ hj
          rw [hdiag x (Ne.symm hj), zero_mul]
        · intro h
          exact absurd (Finset.mem_univ i) h }
  let χ : Fin n → W →* ℂˣ := fun i => (χ0 i).toHomUnits
  have hχ : ∀ i w, (χ i w : ℂ) = ψ w i i := fun i w => rfl
  have hχin : ∀ x ∈ (deg.comp recip).ker, ∃ s : ℂˣ, (∀ i, χ i x = s) ∧
      (s : ℂ) ^ (n * m) = 1 ∧ r x = (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro x hx
    obtain ⟨s, hr, hs, hp⟩ := hinS x hx
    refine ⟨s, fun i => ?_, hp, hr⟩
    apply Units.ext
    rw [hχ, hs]
    simp
  have hkerχ : ∀ i, IsOpen ((χ i).ker : Set W) := by
    intro i
    refine Subgroup.isOpen_mono (H₁ := r.ker) ?_ (by rw [MonoidHom.coe_ker]; exact hrk)
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    apply Units.ext
    rw [hχ, hψ, hx, Matrix.mul_one, hBC, Units.val_one, Matrix.one_apply_eq]
  have hker : ∀ i, recip.ker ≤ (χ i).ker := by
    intro i w hw
    have hcl : IsClosed (((χ i).ker : Subgroup W) : Set W) :=
      Subgroup.isClosed_of_isOpen _ (hkerχ i)
    have hle : Subgroup.closure {z : W | ∃ a b, z = a*b*a⁻¹*b⁻¹} ≤ (χ i).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_cancel_comm,
        mul_inv_cancel]
    exact closure_minimal (fun x hx => hle hx) hcl (hcomm w hw)
  let η : Fin n → A →* ℂˣ := fun i => recip.liftOfSurjective hsurj ⟨χ i, hker i⟩
  have hη : ∀ i w, η i (recip w) = χ i w := fun i w =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w
  let U1 : Subgroup ℂˣ :=
    { carrier := {u | ‖(u : ℂ)‖ = 1}
      mul_mem' := fun {x y} hx hy => by
        show ‖((x * y : ℂˣ) : ℂ)‖ = 1
        rw [Units.val_mul, norm_mul, hx, hy, mul_one]
      one_mem' := by
        show ‖((1 : ℂˣ) : ℂ)‖ = 1
        simp
      inv_mem' := fun {x} hx => by
        show ‖((x⁻¹ : ℂˣ) : ℂ)‖ = 1
        rw [Units.val_inv_eq_inv_val, norm_inv, hx, inv_one] }
  have hχnorm : ∀ i w, ‖(χ i w : ℂ)‖ = 1 := by
    intro i w
    refine frobenius_inertia_generate recip deg Φ hΦ (U1.comap (χ i)) ?_ ?_ w
    · intro x hx
      obtain ⟨s, hsχ, hsp, -⟩ := hχin x hx
      show ‖(χ i x : ℂ)‖ = 1
      rw [hsχ i]
      exact hnorm_s _ hsp
    · show ‖(χ i Φ : ℂ)‖ = 1
      rw [hχ, hψ, hBΦ, diagonal_apply_eq]
      exact hz i
  have hηnorm : ∀ i x, ‖(η i x : ℂ)‖ = 1 := by
    intro i x
    obtain ⟨w, rfl⟩ := hsurj x
    rw [hη]
    exact hχnorm i w
  have hηopen : ∀ i, IsOpen ((η i).ker : Set A) := by
    intro i
    have e : ((η i).ker : Set A) = recip '' ((χ i).ker : Set W) := by
      ext x
      constructor
      · intro hx
        obtain ⟨w, rfl⟩ := hsurj x
        refine ⟨w, ?_, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker] at hx ⊢
        rwa [hη] at hx
      · rintro ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker] at hw ⊢
        rwa [hη]
    rw [e]
    exact hopen _ (hkerχ i)
  let i0 : Fin n := ⟨0, hn⟩
  let c : ℂˣ := χ i0 Φ
  have hcnorm : ‖(c : ℂ)‖ = 1 := hχnorm i0 Φ
  let ξ : A →* ℂˣ := (η i0)⁻¹ * (zpowersHom ℂˣ c).comp deg
  have hξ : ∀ x, ξ x = (η i0 x)⁻¹ * c ^ (Multiplicative.toAdd (deg x)) := fun x => rfl
  have hξin : ∀ x ∈ (deg.comp recip).ker, ξ (recip x) = (χ i0 x)⁻¹ := by
    intro x hx
    have hdx : deg (recip x) = 1 := MonoidHom.mem_ker.1 hx
    rw [hξ, hη, hdx, toAdd_one, zpow_zero, mul_one]
  have hξopen : IsOpen (ξ.ker : Set A) := by
    refine Subgroup.isOpen_mono (H₁ := (η i0).ker ⊓ deg.ker) ?_ ?_
    · intro x hx
      rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hx
      rw [MonoidHom.mem_ker, hξ, hx.1, hx.2]
      simp
    · rw [Subgroup.coe_inf]
      exact (hηopen i0).inter hun
  have hNZ : NeZero (n * m) := ⟨Nat.mul_ne_zero hn.ne' hm.ne'⟩
  have hξroot : ∀ w, ξ (recip w) ∈ rootsOfUnity (n * m) ℂ := by
    intro w
    refine frobenius_inertia_generate recip deg Φ hΦ
      ((rootsOfUnity (n * m) ℂ).comap (ξ.comp recip)) ?_ ?_ w
    · intro x hx
      obtain ⟨s, hsχ, hsp, -⟩ := hχin x hx
      show ξ (recip x) ∈ rootsOfUnity (n * m) ℂ
      have hsu : s ^ (n * m) = 1 := Units.ext (by simpa using hsp)
      rw [mem_rootsOfUnity, hξin x hx, hsχ i0, inv_pow, hsu, inv_one]
    · show ξ (recip Φ) ∈ rootsOfUnity (n * m) ℂ
      rw [mem_rootsOfUnity, hξ, hη, hΦ, toAdd_ofAdd, zpow_one]
      show ((χ i0 Φ)⁻¹ * χ i0 Φ) ^ (n * m) = 1
      rw [inv_mul_cancel, one_pow]
  have hfinR : (rootsOfUnity (n * m) ℂ : Set ℂˣ).Finite := by
    haveI : NeZero (n * m) := hNZ
    have h : Finite (rootsOfUnity (n * m) ℂ) := inferInstance
    exact Set.finite_coe_iff.mp (by rwa [SetLike.coe_sort_coe])
  have hξfin : (Set.range ξ).Finite := by
    refine Set.Finite.subset hfinR ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := hsurj x
    exact hξroot w
  have hξr : ∀ w ∈ (deg.comp recip).ker, (ξ (recip w) : ℂ) • r w = 1 := by
    intro w hw
    obtain ⟨s, hsχ, -, hrs⟩ := hχin w hw
    rw [hξin w hw, hsχ i0, hrs, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ s.ne_zero,
      one_smul]
  refine ⟨η, ξ, fun i => ⟨hηopen i, hηnorm i⟩, ⟨B, C, hBC, hCB, ?_⟩, hξopen, hξfin, hξr,
    fun i => ⟨?_, ?_⟩⟩
  · intro w
    have e : (fun i => (η i (recip w) : ℂ)) = fun i => ψ w i i := by
      funext i
      rw [hη, hχ]
    rw [e, ← hψ]
    exact ((hdiag w).diagonal_diag).symm
  · intro x hx
    obtain ⟨w, rfl⟩ := hsurj x
    have hw : w ∈ (deg.comp recip).ker := MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 hx)
    obtain ⟨s, hsχ, -, -⟩ := hχin w hw
    rw [hξin w hw, hη, hsχ i0, hsχ i, inv_mul_cancel]
  · intro x
    rw [Units.val_mul, norm_mul, hξ, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      Units.val_zpow_eq_zpow_val, norm_zpow, hηnorm i0 x, hηnorm i x, hcnorm]
    simp

theorem induced_section {n : ℕ} {S : Type} [Fintype S] {A : S → Type} [∀ v, CommGroup (A v)]
    [∀ v, TopologicalSpace (A v)]
    (U : ∀ v, Subgroup (A v)) (ξ : ∀ v, A v →* ℂˣ) (η : ∀ v, Fin n → A v →* ℂˣ)
    (hξopen : ∀ v, IsOpen ((ξ v).ker : Set (A v)))
    (hξη : ∀ v i, ∀ x ∈ U v, ξ v x * η v i x = 1)
    {G : Type} [Group G] [TopologicalSpace G] (P K : Subgroup G)
    (d : ∀ v, G →* A v) (a : ∀ v, Fin n → ↥P →* A v) (δ : ↥P →* ℂˣ)
    (hK : IsOpen (K : Set G)) (hd : ∀ v, Continuous (d v))
    (hPK : ∀ g : G, ∃ b : ↥P, ∃ k ∈ K, g = b.val * k)
    (hPKδ : ∀ b : ↥P, (b.val ∈ K → δ b = 1 ∧ ∀ v i, a v i b ∈ U v))
    (hda : ∀ b : ↥P, ∀ v, d v b.val = ∏ i, a v i b) :
    ∃ f : G → ℂ,
      ((∀ b : ↥P, ∀ g, f (b.val * g) = ((δ b : ℂ) * ∏ v, ∏ i, (η v i (a v i b) : ℂ)) * f g) ∧
        ∃ K' : Subgroup G, IsOpen (K' : Set G) ∧ ∀ k ∈ K', ∀ g, f (g * k) = f g) ∧
      f 1 = 1 ∧ (∀ k ∈ K, ∀ g, (∏ v, (ξ v (d v k) : ℂ)) * f (g * k) = f g) := by
  classical
  let tw : G →* ℂˣ :=
    { toFun := fun g => ∏ v, ξ v (d v g)
      map_one' := by simp
      map_mul' := fun x y => by simp only [map_mul, Finset.prod_mul_distrib] }
  let wt : ↥P →* ℂˣ :=
    { toFun := fun b => δ b * ∏ v, ∏ i, η v i (a v i b)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, Finset.prod_mul_distrib]
        exact mul_mul_mul_comm _ _ _ _ }
  have htw : ∀ g, ((tw g : ℂˣ) : ℂ) = ∏ v, (ξ v (d v g) : ℂ) := fun g => by
    show ((∏ v, ξ v (d v g) : ℂˣ) : ℂ) = _
    rw [Units.coe_prod]
  have hwt : ∀ b, ((wt b : ℂˣ) : ℂ) = (δ b : ℂ) * ∏ v, ∏ i, (η v i (a v i b) : ℂ) := fun b => by
    show ((δ b * ∏ v, ∏ i, η v i (a v i b) : ℂˣ) : ℂ) = _
    simp only [Units.val_mul, Units.coe_prod]
  have hcan : ∀ p : ↥P, p.val ∈ K → wt p * tw p.val = 1 := by
    intro p hp
    obtain ⟨hδ, hU⟩ := hPKδ p hp
    show (δ p * ∏ v, ∏ i, η v i (a v i p)) * ∏ v, ξ v (d v p.val) = 1
    rw [hδ, one_mul, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro v _
    rw [hda p v, map_prod (ξ v), ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [mul_comm]
    exact hξη v i _ (hU v i)
  have hwd : ∀ (b b' : ↥P) (k k' : G), k ∈ K → k' ∈ K → b.val * k = b'.val * k' →
      wt b * (tw k)⁻¹ = wt b' * (tw k')⁻¹ := by
    intro b b' k k' hk hk' heq
    have hpv : (b'⁻¹ * b).val = k' * k⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← heq,
        mul_inv_cancel_right]
    have hpK : (b'⁻¹ * b).val ∈ K := by
      rw [hpv]
      exact K.mul_mem hk' (K.inv_mem hk)
    have h1 := hcan _ hpK
    have hk'eq : k' = (b'⁻¹ * b).val * k := by rw [hpv, inv_mul_cancel_right]
    have hbeq : b = b' * (b'⁻¹ * b) := by rw [mul_inv_cancel_left]
    rw [hk'eq, map_mul tw, mul_inv, ← mul_assoc, ← eq_inv_of_mul_eq_one_left h1, ← map_mul wt,
      ← hbeq]
  choose bf kf hkf hg using hPK
  let f : G → ℂ := fun g => ((wt (bf g) * (tw (kf g))⁻¹ : ℂˣ) : ℂ)
  have hfu : ∀ (b : ↥P) (k : G), k ∈ K → ∀ g, g = b.val * k →
      f g = ((wt b * (tw k)⁻¹ : ℂˣ) : ℂ) := by
    intro b k hk g hgk
    show ((wt (bf g) * (tw (kf g))⁻¹ : ℂˣ) : ℂ) = _
    rw [hwd (bf g) b (kf g) k (hkf g) hk (by rw [← hg g, ← hgk])]
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro b g
    have e1 := hfu (b * bf g) (kf g) (hkf g) (b.val * g)
      (by rw [Subgroup.coe_mul, mul_assoc, ← hg g])
    rw [e1, ← hwt]
    show ((wt (b * bf g) * (tw (kf g))⁻¹ : ℂˣ) : ℂ) =
      (wt b : ℂ) * ((wt (bf g) * (tw (kf g))⁻¹ : ℂˣ) : ℂ)
    rw [← Units.val_mul, map_mul wt, mul_assoc]
  · refine ⟨K ⊓ ⨅ v, (ξ v).ker.comap (d v), ?_, ?_⟩
    · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
      refine hK.inter (isOpen_iInter_of_finite fun v => ?_)
      rw [Subgroup.coe_comap]
      exact (hξopen v).preimage (hd v)
    · intro k hk g
      rw [Subgroup.mem_inf, Subgroup.mem_iInf] at hk
      have htk : tw k = 1 := by
        show ∏ v, ξ v (d v k) = 1
        exact Finset.prod_eq_one fun v _ => (hk.2 v)
      rw [hfu (bf g) (kf g * k) (K.mul_mem (hkf g) hk.1) (g * k) (by rw [← mul_assoc, ← hg g])]
      show ((wt (bf g) * (tw (kf g * k))⁻¹ : ℂˣ) : ℂ) = ((wt (bf g) * (tw (kf g))⁻¹ : ℂˣ) : ℂ)
      rw [map_mul tw, htk, mul_one]
  · rw [hfu 1 1 K.one_mem 1 (by simp)]
    simp
  · intro k hk g
    rw [hfu (bf g) (kf g * k) (K.mul_mem (hkf g) hk) (g * k) (by rw [← mul_assoc, ← hg g]),
      ← htw]
    show ((tw k : ℂˣ) : ℂ) * ((wt (bf g) * (tw (kf g * k))⁻¹ : ℂˣ) : ℂ) =
      ((wt (bf g) * (tw (kf g))⁻¹ : ℂˣ) : ℂ)
    rw [← Units.val_mul, map_mul tw]
    congr 1
    rw [mul_inv, mul_left_comm, mul_left_comm (tw k), mul_inv_cancel, mul_one]

end TemperedTwistAux

open TemperedTwistAux in
theorem Conjectures.LanglandsBridges.SplitScalarRamificationTemperedTwist : (by
  classical
  exact
    ∀ (n : ℕ), 0 < n →
      let M := Matrix (Fin n) (Fin n) ℂ
      ∀ (S : Type) [Fintype S] (W A : S → Type)
        [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
        [∀ v, IsTopologicalGroup (W v)]
        [∀ v, CommGroup (A v)] [∀ v, TopologicalSpace (A v)]
        [∀ v, IsTopologicalGroup (A v)]
        (recip : ∀ v, W v →* A v)
        (deg : ∀ v, A v →* Multiplicative ℤ) (Φ : ∀ v, W v)
        (r : ∀ v, W v →* M),
        let un := fun v => (deg v).ker
        let inert := fun v => ((deg v).comp (recip v)).ker
        let X := ∀ v, A v →* ℂˣ
        let Y := ∀ v, Fin n → A v →* ℂˣ
        let unitary := fun η : Y => ∀ v i, IsOpen ((η v i).ker : Set (A v)) ∧
          ∀ a, ‖(η v i a : ℂ)‖ = 1
        let matchR := fun η : Y => ∀ v, ∃ B C : M, B*C = 1 ∧ C*B = 1 ∧
          ∀ w, B * r v w * C = Matrix.diagonal (fun i => (η v i (recip v w) : ℂ))
        (∀ v, Function.Surjective (recip v) ∧ IsOpenMap (recip v) ∧
          deg v (recip v (Φ v)) = Multiplicative.ofAdd (1 : ℤ) ∧
          IsOpen (un v : Set (A v)) ∧ IsOpen ((r v) ⁻¹' {1} : Set (W v))) →
        (∀ v, ∀ w ∈ (recip v).ker,
          w ∈ closure (↑(Subgroup.closure {z : W v |
            ∃ a b, z = a*b*a⁻¹*b⁻¹}) : Set (W v))) →
        (∀ v, ∃ m : ℕ, 0 < m ∧ ∀ w ∈ inert v,
          (r v w).det ^ m = 1 ∧ ∃ z : ℂˣ, r v w = (z : ℂ) • (1 : M)) →
        (∀ v, ∃ (B C : M) (z : Fin n → ℂ), B*C = 1 ∧ C*B = 1 ∧
          B * r v (Φ v) * C = Matrix.diagonal z ∧ ∀ i, ‖z i‖ = 1) →
        ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
          [AddCommGroup V] [Module ℂ V] (P K : Subgroup G)
          (d : ∀ v, G →* A v) (a : ∀ v, Fin n → ↥P →* A v)
          (δ : ↥P →* ℂˣ) (π : G →* Module.End ℂ V),
          let wt := fun (η : Y) (b : ↥P) =>
            (δ b : ℂ) * ∏ v, ∏ i, (η v i (a v i b) : ℂ)
          let ind := fun (η : Y) (f : G → ℂ) =>
            (∀ b : ↥P, ∀ g, f (b.val*g) = wt η b * f g) ∧
            ∃ K' : Subgroup G, IsOpen (K' : Set G) ∧ ∀ k ∈ K', ∀ g, f (g*k) = f g
          let twist := fun (ξ : X) (g : G) => ∏ v, (ξ v (d v g) : ℂ)
          IsOpen (K : Set G) → (∀ v, Continuous (d v)) →
          (∀ g : G, ∃ b : ↥P, ∃ k ∈ K, g = b.val*k) →
          (∀ v k, (k ∈ K → d v k ∈ un v)) →
          (∀ b : ↥P, (b.val ∈ K → δ b = 1 ∧ ∀ v i, a v i b ∈ un v)) →
          (∀ b : ↥P, ∀ v, d v b.val = ∏ i, a v i b) →
          (∀ η, unitary η → matchR η →
            ∃ T : (G → ℂ) →ₗ[ℂ] V, ∀ f, ind η f →
              (T f = 0 → f = 0) ∧ ∀ g, π g (T f) = T (fun h => f (h*g))) →
          ∃ (ξ : X) (η : Y) (f : G → ℂ) (u : V),
            unitary η ∧ matchR η ∧
            (∀ v, IsOpen ((ξ v).ker : Set (A v)) ∧ (Set.range (ξ v)).Finite ∧
              (∀ w ∈ inert v, (ξ v (recip v w) : ℂ) • r v w = 1) ∧
              ∀ i, (∀ a ∈ un v, ξ v a * η v i a = 1) ∧
                ∀ a, ‖((ξ v a * η v i a : ℂˣ) : ℂ)‖ = 1) ∧
            ind η f ∧ f 1 = 1 ∧ (∀ k ∈ K, ∀ g, twist ξ k * f (g*k) = f g) ∧
            u ≠ 0 ∧ ∀ k ∈ K, π k u = (twist ξ k)⁻¹ • u) := by
  intro n hn M S _ W A _ _ _ _ _ _ recip deg Φ r un inert X Y unitary matchR h1 h2 h3 h4
    G V _ _ _ _ _ P K d a δ π wt ind twist hK hd hPK hdK hPKδ hda hT
  classical
  have hplace : ∀ v, ∃ (η : Fin n → A v →* ℂˣ) (ξ : A v →* ℂˣ),
      (∀ i, IsOpen ((η i).ker : Set (A v)) ∧ ∀ x, ‖(η i x : ℂ)‖ = 1) ∧
      (∃ B C : Matrix (Fin n) (Fin n) ℂ, B * C = 1 ∧ C * B = 1 ∧
        ∀ w, B * r v w * C = Matrix.diagonal (fun i => (η i (recip v w) : ℂ))) ∧
      IsOpen (ξ.ker : Set (A v)) ∧ (Set.range ξ).Finite ∧
      (∀ w ∈ ((deg v).comp (recip v)).ker, (ξ (recip v w) : ℂ) • r v w = 1) ∧
      ∀ i, (∀ x ∈ (deg v).ker, ξ x * η i x = 1) ∧ ∀ x, ‖((ξ x * η i x : ℂˣ) : ℂ)‖ = 1 := by
    intro v
    obtain ⟨hs, ho, hΦ, hun, hrk⟩ := h1 v
    obtain ⟨m, hm, hin⟩ := h3 v
    obtain ⟨B, C, z, hBC, hCB, hBΦ, hz⟩ := h4 v
    exact place_characters hn (recip v) (deg v) (Φ v) (r v) hs ho hΦ hun hrk (h2 v) m hm hin
      B C z hBC hCB hBΦ hz
  choose η ξ hη hmatch hξo hξf hξr hξη using hplace
  obtain ⟨f, hfind, hf1, hfK⟩ := induced_section (fun v => (deg v).ker) ξ η hξo
    (fun v i => (hξη v i).1) P K d a δ hK hd hPK hPKδ hda
  have hun' : unitary η := fun v i => hη v i
  have hm' : matchR η := hmatch
  obtain ⟨T, hTf⟩ := hT η hun' hm'
  refine ⟨ξ, η, f, T f, hun', hm', fun v => ⟨hξo v, hξf v, hξr v, hξη v⟩, hfind, hf1, hfK,
    ?_, ?_⟩
  · intro h0
    have e := congrFun ((hTf f hfind).1 h0) 1
    rw [hf1] at e
    simp at e
  · intro k hk
    rw [(hTf f hfind).2 k]
    have hne : twist ξ k ≠ 0 := by
      show (∏ v, (ξ v (d v k) : ℂ)) ≠ 0
      exact Finset.prod_ne_zero_iff.2 fun v _ => (ξ v (d v k)).ne_zero
    have hfun : (fun h => f (h * k)) = (twist ξ k)⁻¹ • f := by
      funext h
      have e := hfK k hk h
      rw [Pi.smul_apply, smul_eq_mul, ← e, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hfun, map_smul]
