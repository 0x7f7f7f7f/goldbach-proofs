import Mathlib

set_option maxHeartbeats 8000000 in
theorem Conjectures.EdgePublic.HcCentralPeriodsAndApartmentCertificates : (by
  classical
  exact ((∀ (G Γ : Type) [Group G] [Group Γ] [Fintype Γ] (a d : ℕ),
      let X := Fin a → ℤ
      let Y := Fin d → ℤ
      ∀ (σ : Γ →* (X ≃ₗ[ℤ] X)) (τ : Γ →* (Y ≃ₗ[ℤ] Y))
        (f : X →ₗ[ℤ] Y) (ν : G → Y),
      Function.Injective f →
      (∀ y, ∃ n : ℕ, 0 < n ∧ ∃ x, f x = n • y) →
      (∀ g x, f (σ g x) = τ g (f x)) →
      (∀ g h, ν (g*h) = ν g + ν h) →
      (∀ g h, τ h (ν g) = ν g) →
      let A := {x : X // ∀ g, σ g x = x}
      ∀ ξ : A → G, (∀ x, ν (ξ x) = f x.val) →
      Set.InjOn ν (Set.range ξ) ∧ Function.Injective (ν ∘ ξ) ∧
      (∀ y : Y, (∀ g, τ g y = y) → ∃ n : ℕ, 0 < n ∧ ∃ x, ν (ξ x) = n • y) ∧
      ∃ R : Finset G, ∀ g, ∃ h ∈ R, ∃ x, ν g = ν h + ν (ξ x)) ∧
    (∀ (F Ω : Type) [Field F] [DecidableEq Ω] (v : AddValuation F (WithTop ℝ))
      (n s d : ℕ),
      let X := Fin s → ℝ
      let V := Fin d → ℝ
      let Z := Fin s → ℤ
      let M := Matrix (Fin n) (Fin n) F
      ∀ (π : X →ₗ[ℝ] V) (l : V →ₗ[ℝ] X) (ω : Fin n → Ω)
        (μ : Fin n → X →ₗ[ℝ] ℝ) (b : Fin n → ℚ) (Φ : Set (X →ₗ[ℝ] ℝ)),
      (∀ x, π (l x) = x) →
      (∀ x, (π x = 0 ↔ (∀ α ∈ Φ, α x = 0))) →
      (∀ i j, ω i = ω j → ∀ x, π x = 0 → μ i x = μ j x) →
      let B : Set M := {N | ∀ i j, ω i ≠ ω j → N i j = 0}
      (∀ α ∈ Φ, ∃ N ∈ B, N ≠ 0 ∧ ∀ i j, N i j ≠ 0 → μ i - μ j = α) →
      let w := fun (x : X) (N : M) => (Finset.univ : Finset (Fin n × Fin n)).inf
        (fun ij => if ω ij.1 = ω ij.2 then v (N ij.1 ij.2) +
          (((b ij.1 : ℝ) + μ ij.1 x - ((b ij.2 : ℝ) + μ ij.2 x) : ℝ) : WithTop ℝ) else ⊤)
      let J := {ij : Fin n × Fin n // ω ij.1 = ω ij.2 ∧ μ ij.1 ≠ μ ij.2}
      let ψ := fun ij : J => (μ ij.val.1 - μ ij.val.2).comp l
      (∀ N ∈ B, ∀ P ∈ B, N + P ∈ B ∧ N * P ∈ B) ∧
      (∀ x, ∀ N ∈ B, (w x N = ⊤ ↔ N = 0)) ∧
      (∀ x, ∀ N ∈ B, ∀ P ∈ B, min (w x N) (w x P) ≤ w x (N+P) ∧
        w x N + w x P ≤ w x (N*P)) ∧
      (∀ x, ∀ N ∈ B, ∀ a : F, a • N ∈ B ∧ w x (a • N) = v a + w x N) ∧
      (∀ x y, π x = π y → ∀ N ∈ B, w x N = w y N) ∧
      (∀ j, ψ j ≠ 0) ∧ Submodule.span ℝ (Set.range ψ) = ⊤ ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        (ρ : G →* Mˣ) (S I : Subgroup G) (t : Z → G) (m h : ℕ)
        (r : Fin m → G) (A : Fin m → V →ₗ[ℝ] V)
        (u : Fin m → Fin d → ℚ) (j : Fin h → J) (a : Fin h → ℚ),
      let T := fun z : Z => π (fun i => (z i : ℝ))
      let aff := fun k x => A k x + (fun i => (u k i : ℝ))
      let C := {x : V | ∀ k, ψ (j k) x ≤ (a k : ℝ)}
      let send := fun (g : G) (x y : V) => ∀ N ∈ B,
        w (l x) ((↑(ρ g⁻¹) : M) * N * (↑(ρ g) : M)) = w (l y) N
      let step := fun x y : V => (∃ k, y = aff k x) ∨ (∃ z, y = x - T z)
      let cert := IsOpen (I : Set G) ∧ IsCompact (I : Set G) ∧
        (∃ k, r k = 1) ∧ (∀ k, r k ∈ Subgroup.normalizer (S : Set G)) ∧
        (∀ z, t z ∈ S) ∧ (∀ z z', t (z+z') = t z * t z') ∧
        (∀ k z, ∃ z', r k * t z * (r k)⁻¹ = t z' ∧ A k (T z) = T z') ∧
        (∀ k i j', ∃ q : ℚ, (A k (Pi.single i 1)) j' = (q:ℝ)) ∧
        (∀ k i, ∃ q : ℚ, ψ (j k) (Pi.single i 1) = (q:ℝ)) ∧
        0 ∈ C ∧ IsClosed C ∧ (∃ L : ℝ, ∀ x ∈ C, ∀ i, |x i| ≤ L) ∧
        (∀ k x, send (r k) x (aff k x)) ∧ (∀ z x, send (t z) x (x - T z)) ∧
        (∀ g ∈ I, ∀ x ∈ C, send g x x) ∧
        (∀ y, ∃ x ∈ C, Relation.ReflTransGen step x y) ∧
        (∀ g : G, ∃ k z, ∃ i ∈ I, ∃ i' ∈ I, g = i * t z * r k * i')
      (∀ g, (↑(ρ g) : M) ∈ B) → cert →
      IsCompact C ∧
      (∀ y, ∃ x ∈ C, ∃ g : G, send g x y ∧ ∀ z ∈ I, send (g*z*g⁻¹) y y)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [T2Space G] (H : Subgroup G),
      IsClosed (H : Set G) →
      ∀ (μ : MeasureTheory.Measure H) [μ.IsHaarMeasure] (U : Subgroup H),
      IsOpen (U : Set H) → IsCompact (U : Set H) →
      let e := (μ (U : Set H))⁻¹ • μ.restrict (U : Set H)
      MeasureTheory.IsProbabilityMeasure e ∧
      MeasureTheory.IsProbabilityMeasure (e.map H.subtype) ∧
      (∀ u ∈ U, e.map (fun h => u*h) = e) ∧
      e.map H.subtype (H.subtype '' (U : Set H)) = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (z : R),
      (p:R) * z = 1 → ∀ (U V : Type) [Fintype U] [Fintype V] (k l : ℕ),
      Fintype.card U = p^k → Fintype.card V = p^(k+l) →
      ∀ f : V → U, (∀ u, Nat.card {v // f v = u} = p^l) →
      z^k * (∑ _ : U, (1:R)) = 1 ∧
      ∀ a : U → R, z^(k+l) * (∑ v : V, a (f v)) = z^k * ∑ u, a u))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G Γ _ _ _ a d X Y σ τ f ν inj full equiv _ fixed A ξ hξ
    have unique : Function.Injective (ν ∘ ξ) := by
      intro x y he
      apply Subtype.ext
      apply inj
      simpa only [Function.comp_apply, hξ] using he
    have liftFix (y : Y) (hy : ∀ g, τ g y = y) (x : X) (hx : f x = y) :
        ∃ t, ν (ξ t) = y := by
      refine ⟨⟨x, fun g => inj ?_⟩, (hξ _).trans hx⟩
      rw [equiv, hx, hy]
    refine ⟨?_, unique, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
      exact congrArg ξ (unique he)
    · intro y hy
      obtain ⟨n, hn, x, hx⟩ := full y
      exact ⟨n, hn, liftFix _ (fun g => by rw [map_nsmul, hy]) x hx⟩
    let e := Pi.basisFun ℤ (Fin d)
    choose m hm xm hxm using fun i => full (e i)
    let D := ∏ i, m i
    have pos : 0 < D := Finset.prod_pos fun i _ => hm i
    let _ : NeZero D := ⟨pos.ne'⟩
    have allD (y : Y) : D • y ∈ LinearMap.range f := by
      have hb (i : Fin d) : D • e i ∈ LinearMap.range f := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
        exact ⟨c • xm i, by rw [map_nsmul, hxm, smul_smul, mul_comm, ← hc]⟩
      rw [← e.sum_repr y]
      rw [Finset.smul_sum]
      apply Submodule.sum_mem
      intro i _
      rw [smul_comm]
      exact Submodule.smul_mem _ _ (hb i)
    let key : G → Fin d → ZMod D := fun g i => (ν g i : ZMod D)
    let rep : Set.range key → G := fun t => t.property.choose
    refine ⟨(Set.finite_range rep).toFinset, fun g => ?_⟩
    let t : Set.range key := ⟨key g, g, rfl⟩
    let h := rep t
    have hk : key h = key g := t.property.choose_spec
    refine ⟨h, ((Set.finite_range rep).mem_toFinset).mpr ⟨t, rfl⟩, ?_⟩
    have div (i : Fin d) : (D : ℤ) ∣ ν g i - ν h i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact congrFun hk.symm i
    choose y hy using div
    have hd : ν g - ν h = D • y := by
      funext i
      change ν g i - ν h i = D • y i
      rw [nsmul_eq_mul, hy]
    obtain ⟨x, hx⟩ := allD y
    obtain ⟨z, hz⟩ := liftFix (ν g - ν h) (fun k => by rw [map_sub, fixed, fixed]) x (hx.trans hd.symm)
    exact ⟨z, by rw [hz, add_sub_cancel]⟩
  · intro F Ω _ _ v n s d X V Z M π l ω μ b Φ sectionπ kerπ same B roots w J ψ
    have mulB (N : M) (hn : N ∈ B) (P : M) (hp : P ∈ B) : N * P ∈ B := by
      intro i j hij
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : ω i = ω k
      · rw [hp k j (fun e => hij (h.trans e)), mul_zero]
      · rw [hn i k h, zero_mul]
    let q (x : X) (i j : Fin n) : WithTop ℝ :=
      ↑((b i : ℝ) + μ i x - ((b j : ℝ) + μ j x))
    have low (x : X) (N : M) (hn : N ∈ B) (i j : Fin n) :
        w x N ≤ v (N i j) + q x i j := by
      by_cases h : ω i = ω j
      · unfold w
        exact (Finset.inf_le (b := (i,j)) (Finset.mem_univ _)).trans (by simp [h, q])
      · simp [hn i j h, v.map_zero]
    have bound (x : X) (N : M) (c : WithTop ℝ)
        (hc : ∀ i j, c ≤ v (N i j) + q x i j) : c ≤ w x N := by
      apply Finset.le_inf
      rintro ⟨i,j⟩ _
      split
      · exact hc i j
      · exact le_top
    have plus (a b : F) (c t : WithTop ℝ)
        (ha : c ≤ v a + t) (hb : c ≤ v b + t) : c ≤ v (a+b) + t := by
      apply le_trans _ (add_le_add_left (v.map_add a b) t)
      rcases le_total (v a) (v b) with h|h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro N hn P hp
      exact ⟨fun i j h => by change N i j + P i j = 0; rw [hn i j h, hp i j h, add_zero], mulB N hn P hp⟩
    · intro x N hn
      constructor
      · intro hw
        ext i j
        change N i j = 0
        by_contra he
        have ht := low x N hn i j
        rw [hw, top_le_iff] at ht
        have hv : v (N i j) ≠ ⊤ := by
          intro h
          have bad := v.map_mul (N i j) (N i j)⁻¹
          simp [mul_inv_cancel₀ he, v.map_one, h] at bad
        simp [q, hv] at ht
      · rintro rfl
        exact top_unique (bound x 0 _ (by intro i j; change ⊤ ≤ v 0 + q x i j; simp))
    · intro x N hn P hp
      constructor
      · apply bound
        intro i j
        exact plus _ _ _ _ (min_le_of_left_le (low x N hn i j))
          (min_le_of_right_le (low x P hp i j))
      · apply bound
        intro i j
        rw [Matrix.mul_apply]
        generalize (Finset.univ : Finset (Fin n)) = S
        induction S using Finset.induction_on with
        | empty => simp [v.map_zero]
        | @insert k S hk ih =>
          rw [Finset.sum_insert hk]
          apply plus _ _ _ _ _ ih
          have hq : q x i j = q x i k + q x k j := by
            unfold q
            rw [← WithTop.coe_add]
            congr 1
            ring
          rw [v.map_mul, hq, add_add_add_comm]
          exact add_le_add (low x N hn i k) (low x P hp k j)
    · intro x N hn a
      have ha : a • N ∈ B := by
        intro i j h
        change a * N i j = 0
        rw [hn i j h, mul_zero]
      refine ⟨ha, le_antisymm ?_ ?_⟩
      · by_cases h : (Finset.univ : Finset (Fin n × Fin n)).Nonempty
        · unfold w
          obtain ⟨⟨i,j⟩, _, he⟩ := Finset.exists_mem_eq_inf _ h
            (fun ij : Fin n × Fin n => if ω ij.1 = ω ij.2 then
              v (N ij.1 ij.2) + q x ij.1 ij.2 else ⊤)
          change w x (a • N) ≤ v a + Finset.univ.inf
            (fun ij : Fin n × Fin n => if ω ij.1 = ω ij.2 then
              v (N ij.1 ij.2) + q x ij.1 ij.2 else ⊤)
          rw [he]
          split
          · rw [← add_assoc, ← v.map_mul]
            exact low x (a • N) ha i j
          · simp
        · simp [w, Finset.not_nonempty_iff_eq_empty.mp h]
      · apply bound
        intro i j
        rw [Matrix.smul_apply, smul_eq_mul, v.map_mul, add_assoc]
        exact add_le_add_right (low x N hn i j) _
    · intro x y h N _
      unfold w
      apply Finset.inf_congr rfl
      rintro ⟨i,j⟩ _
      simp only
      split
      next hij =>
        have he := same i j hij (x-y) (by rw [map_sub, h, sub_self])
        rw [map_sub, map_sub] at he
        have eq : (b i : ℝ) + μ i x - ((b j : ℝ) + μ j x) =
            (b i : ℝ) + μ i y - ((b j : ℝ) + μ j y) := by linarith
        rw [eq]
      · rfl
    · rintro ⟨⟨i,j⟩, hij, hne⟩ hz
      apply hne
      apply LinearMap.ext
      intro x
      change μ i x = μ j x
      have he := same i j hij (x - l (π x)) (by rw [map_sub, sectionπ, sub_self])
      rw [map_sub, map_sub] at he
      have hh := LinearMap.congr_fun hz (π x)
      change μ i (l (π x)) - μ j (l (π x)) = 0 at hh
      linarith
    · let W : Submodule ℝ (Module.Dual ℝ V) := Submodule.span ℝ (Set.range ψ)
      have hw : W.dualCoannihilator = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        change x = 0
        rw [← sectionπ x]
        apply (kerπ _).mpr
        intro α hα
        obtain ⟨N, hn, nz, supp⟩ := roots α hα
        have ex : ∃ i j, N i j ≠ 0 := by
          by_contra! h
          exact nz (Matrix.ext fun i j => h i j)
        obtain ⟨i,j,hij⟩ := ex
        rw [← supp i j hij]
        by_cases he : μ i = μ j
        · simp [he]
        let t : J := ⟨(i,j), by exact of_not_not fun h => hij (hn i j h), he⟩
        exact (Submodule.mem_dualCoannihilator x).mp hx (ψ t)
          (Submodule.subset_span (Set.mem_range_self t))
      change W = ⊤
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hw,
        Submodule.dualAnnihilator_bot]
    · intro G _ _ _ ρ S I t m h r A u j a T aff C send step cert hb hc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, closed, ⟨L, bdd⟩, hr, ht, hi, cover, _⟩ := hc
      have compose (g k : G) (x y z : V) (hg : send g x y) (hk : send k y z) :
          send (k*g) x z := by
        intro N hn
        rw [mul_inv_rev, map_mul, map_mul, Units.val_mul, Units.val_mul]
        rw [← hk N hn, ← hg _ (mulB _ (mulB _ (hb k⁻¹) N hn) _ (hb k))]
        simp only [mul_assoc]
      have inverse (g : G) (x y : V) (hg : send g x y) : send g⁻¹ y x := by
        intro N hn
        rw [inv_inv, ← hg _ (mulB _ (mulB _ (hb g) N hn) _ (hb g⁻¹))]
        rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel,
          map_one, Units.val_one, one_mul, mul_assoc, ← Units.val_mul, ← map_mul,
          inv_mul_cancel, map_one, Units.val_one, mul_one]
      constructor
      · apply IsCompact.of_isClosed_subset
          (isCompact_Icc (a := fun _ : Fin d => -L) (b := fun _ => L)) closed
        exact fun x hx => ⟨fun i => (abs_le.mp (bdd x hx i)).1,
          fun i => (abs_le.mp (bdd x hx i)).2⟩
      intro y
      obtain ⟨x,hx,path⟩ := cover y
      have reach (z : V) (p : Relation.ReflTransGen step x z) : ∃ g, send g x z := by
        induction p with
        | refl => exact ⟨1, fun N _ => by simp⟩
        | tail _ edge ih =>
          obtain ⟨g,hg⟩ := ih
          rcases edge with ⟨k,rfl⟩ | ⟨z,rfl⟩
          · exact ⟨_, compose _ _ _ _ _ hg (hr k _)⟩
          · exact ⟨_, compose _ _ _ _ _ hg (ht z _)⟩
      obtain ⟨g,hg⟩ := reach y path
      refine ⟨x,hx,g,hg,fun z hz => ?_⟩
      exact compose _ _ _ _ _ (inverse g x y hg) (compose _ _ _ _ _ (hi z hz x hx) hg)
  · intro G _ _ _ _ _ _ H hH μ _ U ho hc e
    have pos : μ (U : Set H) ≠ 0 := (ho.measure_pos μ ⟨1, U.one_mem⟩).ne'
    have fin := hc.measure_lt_top (μ := μ)
    have hu : e Set.univ = 1 := by
      simp [e, MeasureTheory.Measure.restrict_apply,
        ENNReal.inv_mul_cancel pos fin.ne]
    have emb : MeasurableEmbedding H.subtype :=
      hH.isClosedEmbedding_subtypeVal.measurableEmbedding
    refine ⟨⟨hu⟩, ⟨by rw [emb.map_apply, Set.preimage_univ, hu]⟩, ?_, ?_⟩
    · intro u hu'
      have hm : Measurable (fun h : H => u*h) := (continuous_const.mul continuous_id).measurable
      have he : (fun h : H => u*h) ⁻¹' (U : Set H) = U := by
        ext h
        exact U.mul_mem_cancel_left hu'
      have hr := MeasureTheory.Measure.restrict_map (μ := μ) hm ho.measurableSet
      rw [he, MeasureTheory.map_mul_left_eq_self] at hr
      unfold e
      rw [MeasureTheory.Measure.map_smul _ hm.aemeasurable, ← hr]
    · rw [emb.map_apply, Set.preimage_image_eq _ emb.injective]
      simp [e,
        MeasureTheory.Measure.restrict_apply ho.measurableSet, ENNReal.inv_mul_cancel pos fin.ne]
  · intro p _ R _ z hz U V _ _ k l hu _ f hf
    have inv (n : ℕ) : z^n * (p:R)^n = 1 := by
      rw [mul_comm, ← mul_pow, hz, one_pow]
    constructor
    · simpa [hu] using inv k
    intro a
    have fiber (u : U) : (∑ v : {v // f v = u}, a (f v.val)) = (p:R)^l * a u := by
      have hc : Fintype.card {v // f v = u} = p^l := by
        simpa only [Nat.card_eq_fintype_card] using hf u
      calc
        _ = ∑ _v : {v // f v = u}, a u := Finset.sum_congr rfl fun v _ => congrArg a v.property
        _ = _ := by simp [hc, nsmul_eq_mul]
    rw [← Fintype.sum_fiberwise f (fun v => a (f v))]
    simp_rw [fiber]
    rw [← Finset.mul_sum, pow_add, ← mul_assoc, mul_assoc (z^k) (z^l), inv, mul_one]
