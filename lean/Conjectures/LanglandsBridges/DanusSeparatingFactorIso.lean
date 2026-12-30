import Mathlib

theorem Conjectures.LanglandsBridges.DanusSeparatingFactorIso : (by
  classical
  exact
    ∀ (A B V : Type) [Group A] [Group B] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (A × B) V) (v : V) (p : Module.End ℂ V),
      let L := fun x : V => Submodule.span ℂ (Set.range (fun a : A => ρ (a,1) x))
      let Y := Submodule.span ℂ (Set.range (fun b : B => ρ (1,b) v))
      ∀ m : ↥(L v) →ₗ[ℂ] ↥Y →ₗ[ℂ] V,
      (∀ (x : ↥(L v)) (y : ↥Y) (a : A) (b : B),
        x.val = ρ (a,1) v → y.val = ρ (1,b) v → m x y = ρ (a,b) v) →
      Function.Surjective (TensorProduct.lift m) →
      (∀ b : B, Commute p (ρ (1,b))) →
      (∀ a : A, ∃ c : ℂ, p (ρ (a,1) v) = c • v) →
      (∀ x ∈ L v, x ≠ 0 → ∃ a : A, p (ρ (a,1) x) ≠ 0) →
      ∃ e : TensorProduct ℂ (↥(L v)) (↥Y) ≃ₗ[ℂ] V,
        ∀ x y, e (TensorProduct.tmul ℂ x y) = m x y) := by
  intro A B V _ _ _ _ ρ v p L Y m hm hsurj hcomm hsc hsep
  classical
  have hmul : ∀ (g h : A × B) (x : V), ρ g (ρ h x) = ρ (g * h) x := by
    intro g h x; rw [map_mul]; rfl
  have hA : ∀ (a a' : A) y, ρ (a, 1) (ρ (a', 1) y) = ρ (a * a', 1) y := by
    intro a a' y; rw [hmul]; simp
  have hpc : ∀ b x, p (ρ (1, b) x) = ρ (1, b) (p x) := fun b x => LinearMap.congr_fun (hcomm b).eq x
  have hst : ∀ z, z ∈ L v → ∀ a : A, ρ (a, 1) z ∈ L v := by
    intro z hz a
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨a', rfl⟩ := hz; exact Submodule.subset_span ⟨a * a', (hA a a' v).symm⟩
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact (L v).add_mem hu hw
    | smul t u _ hu => rw [map_smul]; exact (L v).smul_mem t hu
  let act : A → ↥(L v) →ₗ[ℂ] ↥(L v) := fun a => (ρ (a, 1)).restrict fun z hz => hst z hz a
  have indL : ∀ (P : ↥(L v) → Prop), (∀ a, P ⟨ρ (a, 1) v, Submodule.subset_span ⟨a, rfl⟩⟩) →
      P 0 → (∀ x y, P x → P y → P (x + y)) → (∀ (t : ℂ) x, P x → P (t • x)) → ∀ x, P x := by
    intro P h1 h0 h2 h3 ⟨x, hx⟩
    have : ∀ y ∈ L v, ∃ z : ↥(L v), z.val = y ∧ P z := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨a, rfl⟩ := hy; exact ⟨_, rfl, h1 a⟩
      | zero => exact ⟨0, rfl, h0⟩
      | add u w _ _ hu hw =>
        obtain ⟨z1, rfl, e1⟩ := hu; obtain ⟨z2, rfl, e2⟩ := hw; exact ⟨z1 + z2, rfl, h2 _ _ e1 e2⟩
      | smul t u _ hu => obtain ⟨z, rfl, e⟩ := hu; exact ⟨t • z, rfl, h3 _ _ e⟩
    obtain ⟨z, hz, hP⟩ := this x hx
    rwa [show (⟨x, hx⟩ : ↥(L v)) = z from Subtype.ext hz.symm]
  have indY : ∀ (P : ↥Y → Prop), (∀ b, P ⟨ρ (1, b) v, Submodule.subset_span ⟨b, rfl⟩⟩) →
      P 0 → (∀ x y, P x → P y → P (x + y)) → (∀ (t : ℂ) x, P x → P (t • x)) → ∀ x, P x := by
    intro P h1 h0 h2 h3 ⟨x, hx⟩
    have : ∀ y ∈ Y, ∃ z : ↥Y, z.val = y ∧ P z := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨b, rfl⟩ := hy; exact ⟨_, rfl, h1 b⟩
      | zero => exact ⟨0, rfl, h0⟩
      | add u w _ _ hu hw =>
        obtain ⟨z1, rfl, e1⟩ := hu; obtain ⟨z2, rfl, e2⟩ := hw; exact ⟨z1 + z2, rfl, h2 _ _ e1 e2⟩
      | smul t u _ hu => obtain ⟨z, rfl, e⟩ := hu; exact ⟨t • z, rfl, h3 _ _ e⟩
    obtain ⟨z, hz, hP⟩ := this x hx
    rwa [show (⟨x, hx⟩ : ↥Y) = z from Subtype.ext hz.symm]
  have hact : ∀ a x y, ρ (a, 1) (m x y) = m (act a x) y := by
    intro a
    refine indL (fun x => ∀ y, ρ (a, 1) (m x y) = m (act a x) y) (fun a' => ?_) (by simp)
      (fun x y hx hy z => by simp [hx, hy]) (fun t x hx z => by simp [hx])
    refine indY (fun y => ρ (a, 1) (m _ y) = m (act a _) y) (fun b => ?_) (by simp)
      (fun x y hx hy => by simp [hx, hy]) (fun t x hx => by simp [hx])
    rw [hm _ _ a' b rfl rfl, hm (act a ⟨ρ (a', 1) v, Submodule.subset_span ⟨a', rfl⟩⟩) _ (a * a') b (hA a a' v) rfl, hmul]
    simp
  have hline : ∀ x : ↥(L v), ∃ c : ℂ, p x.val = c • v := by
    refine indL (fun x => ∃ c : ℂ, p x.val = c • v) hsc ⟨0, by simp⟩ ?_ ?_
    · rintro x y ⟨c1, h1⟩ ⟨c2, h2⟩
      exact ⟨c1 + c2, by rw [Submodule.coe_add, map_add, h1, h2, add_smul]⟩
    · rintro t x ⟨c1, h1⟩
      exact ⟨t * c1, by rw [Submodule.coe_smul, map_smul, h1, mul_smul]⟩
  have hpm : ∀ x : ↥(L v), ∃ c : ℂ, p x.val = c • v ∧ ∀ y : ↥Y, p (m x y) = c • y.val := by
    refine indL (fun x => ∃ c : ℂ, p x.val = c • v ∧ ∀ y : ↥Y, p (m x y) = c • y.val)
      (fun a => ?_) ⟨0, by simp, by simp⟩ ?_ ?_
    · obtain ⟨c, hc⟩ := hsc a
      refine ⟨c, hc, indY (fun y => p (m _ y) = c • y.val) (fun b => ?_) (by simp)
        (fun x y hx hy => by simp [hx, hy]) (fun t x hx => by simp [hx, smul_comm t c])⟩
      rw [hm _ _ a b rfl rfl, show (a, b) = ((1 : A), b) * (a, 1) by simp, ← hmul, hpc, hc, map_smul]
    · rintro x y ⟨c1, h1, k1⟩ ⟨c2, h2, k2⟩
      exact ⟨c1 + c2, by rw [Submodule.coe_add, map_add, h1, h2, add_smul],
        fun z => by simp [k1, k2, add_smul]⟩
    · rintro t x ⟨c1, h1, k1⟩
      exact ⟨t * c1, by rw [Submodule.coe_smul, map_smul, h1, mul_smul],
        fun z => by simp [k1, mul_smul]⟩
  choose c hc1 hc2 using hpm
  let bs := Module.Basis.ofVectorSpace ℂ ↥Y
  let eqv := TensorProduct.equivFinsuppOfBasisRight (M := ↥(L v)) bs
  have hinj : Function.Injective (TensorProduct.lift m) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    by_contra ht0
    let f := eqv t
    have hf : f ≠ 0 := fun h => ht0 (eqv.map_eq_zero_iff.1 h)
    have htf : t = f.sum fun i x => TensorProduct.tmul ℂ x (bs i) := by
      rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply bs f]
      exact (eqv.symm_apply_apply t).symm
    obtain ⟨i0, hi0⟩ := Finsupp.support_nonempty_iff.2 hf
    have hx0 : (f i0).val ≠ 0 := fun h => Finsupp.mem_support_iff.1 hi0 (Subtype.ext h)
    obtain ⟨a, ha⟩ := hsep _ (f i0).2 hx0
    have hsum : ∑ i ∈ f.support, c (act a (f i)) • bs i = 0 := by
      apply Subtype.ext
      have := congrArg (fun z => p (ρ (a, 1) z)) ht
      simp only [map_zero] at this
      rw [Submodule.coe_zero, ← this]
      conv_rhs => rw [htf]
      simp only [Finsupp.sum, map_sum, TensorProduct.lift.tmul, hact, hc2, Submodule.coe_sum,
        Submodule.coe_smul]
    have := linearIndependent_iff'.1 bs.linearIndependent f.support _ hsum i0 hi0
    apply ha
    change p (act a (f i0)).val = 0
    rw [hc1, this, zero_smul]
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun x y => rfl⟩
