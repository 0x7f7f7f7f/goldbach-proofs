import Mathlib

-- Reused from the verified Jordan flags proof by allezgavin (GPT-6.3-Astra, Codex).
namespace RayJFlag

variable {F : Type*} [NontriviallyNormedField F] {a : ℕ}

/-- Build integral columns and their integral duals in descending weight order.
The last equivalence tracks the spans at every level of the filtration. -/
private theorem integralFrame (O : Subring F) (hO : ∀ x : F, x ∈ O ↔ ‖x‖ ≤ 1)
    (b : Module.Basis (Fin a) F (Fin a → F)) (w : Fin a → ℤ) (s : Finset (Fin a)) :
    ∃ (v : Fin a → Fin a → F) (r : Fin a → (Fin a → F) →ₗ[F] F),
      (∀ i ∈ s, ∀ l, v i l ∈ O) ∧
      (∀ i ∈ s, ∀ x : Fin a → F, (∀ l, x l ∈ O) → r i x ∈ O) ∧
      (∀ i ∈ s, ∀ j ∈ s, r i (v j) = if i = j then 1 else 0) ∧
      ∀ (k : ℤ) (U : Submodule F (Fin a → F)),
        (∀ i ∈ s, k ≤ w i → b i ∈ U) ↔ (∀ i ∈ s, k ≤ w i → v i ∈ U) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst s
    exact ⟨0, 0, by simp⟩
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image w hs
  let t := s.erase j
  obtain ⟨v, r, hv, hr, hrv, hspan⟩ := ih t (Finset.erase_ssubset hj)
  have ht : t ⊆ s := Finset.erase_subset _ _
  let P : (Fin a → F) →ₗ[F] (Fin a → F) :=
    LinearMap.id - ∑ i ∈ t, (r i).smulRight (v i)
  have hP (x : Fin a → F) : P x = x - ∑ i ∈ t, (r i x) • v i := by
    simp only [P, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply]
  have hPv (i) (hi : i ∈ t) : P (v i) = 0 := by
    rw [hP, Finset.sum_eq_single_of_mem i hi]
    · simp [hrv i hi i hi]
    · intro l hl hne
      simp [hrv l hl i hi, hne]
  have hrP (i) (hi : i ∈ t) (x) : r i (P x) = 0 := by
    rw [hP, map_sub, map_sum, Finset.sum_eq_single_of_mem i hi]
    · simp [hrv i hi i hi]
    · intro l hl hne
      simp [hrv i hi l hl, Ne.symm hne]
  have hn : P (b j) ≠ 0 := by
    have hvk := (hspan (w j) (LinearMap.ker (b.coord j))).mp (by
      intro i hi _
      simp [LinearMap.mem_ker, Module.Basis.coord_apply,
        Finset.ne_of_mem_erase hi])
    intro he
    rw [hP] at he
    have hm : b j ∈ LinearMap.ker (b.coord j) := by
      rw [sub_eq_zero.mp he]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (hvk i hi (hmin i (ht hi)))
    simp [LinearMap.mem_ker, Module.Basis.coord_apply] at hm
  obtain ⟨l, hl, hmax⟩ := Finset.univ.exists_max_image (fun l => ‖P (b j) l‖)
    ⟨j, Finset.mem_univ _⟩
  let c := P (b j) l
  have hc : c ≠ 0 := by
    intro he
    apply hn
    funext i
    apply norm_le_zero_iff.mp
    exact (hmax i (Finset.mem_univ _)).trans (by change ‖c‖ ≤ 0; simp [he])
  let u := c⁻¹ • P (b j)
  let d : (Fin a → F) →ₗ[F] F := (LinearMap.proj l).comp P
  have hu (i) : u i ∈ O := by
    rw [hO]
    change ‖c⁻¹ * P (b j) i‖ ≤ 1
    rw [← div_eq_inv_mul, norm_div, div_le_one (norm_pos_iff.mpr hc)]
    exact hmax i (Finset.mem_univ _)
  have hd (x : Fin a → F) (hx : ∀ i, x i ∈ O) : d x ∈ O := by
    change P x l ∈ O
    rw [hP, Pi.sub_apply, Finset.sum_apply]
    exact O.sub_mem (hx l) (O.sum_mem fun i hi => O.mul_mem (hr i hi x hx) (hv i hi l))
  have hdu : d u = 1 := by
    have hp : P u = u := by
      rw [hP, Finset.sum_eq_zero (fun i hi => by simp [u, hrP i hi]), sub_zero]
    change P u l = 1
    rw [hp]
    exact inv_mul_cancel₀ hc
  refine ⟨fun i => if i = j then u else v i, fun i => if i = j then d else r i,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    split
    · exact hu
    · exact hv i (Finset.mem_erase_of_ne_of_mem (by assumption) hi)
  · intro i hi
    dsimp only
    split
    · exact hd
    · exact hr i (Finset.mem_erase_of_ne_of_mem (by assumption) hi)
  · intro i hi m hm
    by_cases h : i = j
    · subst i
      by_cases h' : m = j
      · subst m
        simp [hdu]
      · have hdm : d (v m) = 0 := by
          change P (v m) l = 0
          rw [hPv m (Finset.mem_erase_of_ne_of_mem h' hm)]
          rfl
        simp [h', Ne.symm h', hdm]
    · have hit : i ∈ t := Finset.mem_erase_of_ne_of_mem h hi
      by_cases h' : m = j
      · subst m
        simp [h, u, hrP i hit]
      · simp [h, h', hrv i hit m (Finset.mem_erase_of_ne_of_mem h' hm)]
  · intro k U
    have hold (h : ∀ i ∈ t, k ≤ w i → v i ∈ U) (hkj : k ≤ w j) :
        (∑ i ∈ t, (r i (b j)) • v i) ∈ U :=
      U.sum_mem fun i hi => U.smul_mem _ (h i hi (hkj.trans (hmin i (ht hi))))
    constructor
    · intro hb i hi hk
      have h := (hspan k U).mp (fun m hm => hb m (ht hm))
      dsimp only
      split
      · next he =>
          subst i
          apply U.smul_mem
          rw [hP]
          exact U.sub_mem (hb j hj hk) (hold h hk)
      · next he => exact h i (Finset.mem_erase_of_ne_of_mem he hi) hk
    · intro h i hi hk
      have ho : ∀ m ∈ t, k ≤ w m → v m ∈ U := by
        intro m hm hkm
        simpa [Finset.ne_of_mem_erase hm] using h m (ht hm) hkm
      by_cases he : i = j
      · subst i
        have hu' : u ∈ U := by simpa using h j hj hk
        have hp := U.smul_mem c hu'
        rw [show c • u = P (b j) from smul_inv_smul₀ hc _, hP] at hp
        simpa using U.add_mem hp (hold ho hk)
      · exact (hspan k U).mpr ho i (Finset.mem_erase_of_ne_of_mem he hi) hk

private theorem dualEval (r : (Fin a → F) →ₗ[F] F) (x : Fin a → F) :
    (∑ i, r (Pi.single i 1) * x i) = r x := by
  have hx : (∑ i, x i • (Pi.single i 1 : Fin a → F)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = r (∑ i, x i • (Pi.single i 1 : Fin a → F)) := by
      simp [map_sum, mul_comm]
    _ = _ := by rw [hx]

private theorem integralMulBound [IsUltrametricDist F] (A B : Matrix (Fin a) (Fin a) F)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : ∀ i j, ‖A i j‖ ≤ C)
    (hB : ∀ i j, ‖B i j‖ ≤ D) (i j : Fin a) :
    ‖(A * B) i j‖ ≤ C * D := by
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC hD)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hC

theorem lattice : ∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
 (O:Subring F) (π:F), (∀ x:F, x∈O ↔ ‖x‖≤1) →
 0<‖π‖ → ‖π‖<1 → (∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) →
 ∀ (a:ℕ) (b:Module.Basis (Fin a) F (Fin a → F)) (w:Fin a → ℤ),
 let M := Matrix (Fin a) (Fin a) F
 let fil := fun k:ℤ => Submodule.span F {v | ∃ i, k≤w i ∧ v=b i}
 let L := {v:Fin a → F | ∀ i,v i∈O}
 (∀ (k:ℤ) (c:O) (v:Fin a → F), c≠0 → v∈L → (c:F) • v∈fil k → v∈fil k) ∧
 ∃ (A:Mˣ) (p:Equiv.Perm (Fin a)),
 (∀ i j, (A:M) i j∈O ∧ (↑A⁻¹:M) i j∈O) ∧
 (∀ k, fil k=Submodule.span F {v | ∃ i, k≤w (p i) ∧ v=fun j => (A:M) j i}) ∧
 ∀ (Z:M) (m:ℕ), (∀ i j, ‖Z i j‖≤‖π‖^(-(m:ℤ))) →
 (∀ k v, v∈fil k → Z.mulVec v∈fil k) →
 (∀ i j, ((↑A⁻¹:M)*Z*(A:M)) i j≠0 → w (p j)≤w (p i)) ∧
 ∀ s:ℝ, 0≤ s → ∀ i j,
 ‖((↑A⁻¹:M)*Z*(A:M)) i j‖*‖π‖^(s*(w (p i):ℝ)-s*(w (p j):ℝ))≤‖π‖^(-(m:ℤ)) := by
  intro F _ _ _ O π hO hπ hπ1 _ a b w M fil L
  constructor
  · intro k c v hc _ h
    have hc' : (c : F) ≠ 0 := fun he => hc (Subtype.ext he)
    simpa [inv_smul_smul₀ hc'] using (fil k).smul_mem (c : F)⁻¹ h
  obtain ⟨v, r, hv, hr, hrv, hspan⟩ := integralFrame O hO b w Finset.univ
  let X : Matrix (Fin a) (Fin a) F := Matrix.of fun i j => v j i
  let Y : Matrix (Fin a) (Fin a) F := Matrix.of fun i j => r i (Pi.single j 1)
  have hYX : Y * X = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (dualEval (r i) (v j)).trans (hrv i (Finset.mem_univ _) j (Finset.mem_univ _))
  let A : Mˣ := ⟨X, Y, mul_eq_one_comm.mp hYX, hYX⟩
  have hX (i j) : X i j ∈ O := hv j (Finset.mem_univ _) i
  have hY (i j) : Y i j ∈ O := by
    apply hr i (Finset.mem_univ _) (Pi.single j 1)
    intro l
    rw [Pi.single_apply]
    split
    · exact O.one_mem
    · exact O.zero_mem
  have hfil (k : ℤ) : fil k = Submodule.span F {x | ∃ i, k ≤ w i ∧ x = v i} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨i, hi, rfl⟩
      exact (hspan k (Submodule.span F {x | ∃ i, k ≤ w i ∧ x = v i})).mpr (fun m _ hm =>
        Submodule.subset_span ⟨m, hm, rfl⟩) i (Finset.mem_univ _) hi
    · apply Submodule.span_le.mpr
      rintro x ⟨i, hi, rfl⟩
      exact (hspan k (fil k)).mp (fun m _ hm =>
        Submodule.subset_span ⟨m, hm, rfl⟩) i (Finset.mem_univ _) hi
  refine ⟨A, Equiv.refl _, fun i j => ⟨hX i j, hY i j⟩, hfil, ?_⟩
  intro Z m hZ hpres
  have hwt (i j) (hne : (Y * Z * X) i j ≠ 0) : w j ≤ w i := by
    by_contra h
    have hk : fil (w j) ≤ LinearMap.ker (r i) := by
      rw [hfil]
      apply Submodule.span_le.mpr
      rintro x ⟨l, hl, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hrv i (Finset.mem_univ _) l (Finset.mem_univ _),
        ite_eq_right (show i ≠ l by rintro rfl; exact h hl)]
    have hj : v j ∈ fil (w j) := by
      rw [hfil]
      exact Submodule.subset_span ⟨j, le_rfl, rfl⟩
    apply hne
    rw [mul_assoc, Matrix.mul_apply]
    exact (dualEval (r i) (Z.mulVec (v j))).trans
      (LinearMap.mem_ker.mp (hk (hpres _ _ hj)))
  refine ⟨hwt, ?_⟩
  intro s hs i j
  change ‖(Y * Z * X) i j‖ * ‖π‖ ^ (s * (w i : ℝ) - s * (w j : ℝ)) ≤ ‖π‖ ^ (-(m : ℤ))
  let C := ‖π‖ ^ (-(m : ℤ))
  have hC : 0 ≤ C := (zpow_pos hπ _).le
  by_cases h : (Y * Z * X) i j = 0
  · rw [h, norm_zero, zero_mul]
    exact hC
  have hYZ : ∀ l k, ‖(Y * Z) l k‖ ≤ C := by
    simpa using integralMulBound Y Z 1 C zero_le_one hC
      (fun l k => (hO _).mp (hY l k)) hZ
  have htot : ‖(Y * Z * X) i j‖ ≤ C := by
    simpa using integralMulBound (Y * Z) X C 1 hC zero_le_one hYZ
      (fun l k => (hO _).mp (hX l k)) i j
  have hle : (w j : ℝ) ≤ w i := by exact_mod_cast hwt i j h
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one hπ.le hπ1.le
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hle hs)))).trans htot

end RayJFlag
