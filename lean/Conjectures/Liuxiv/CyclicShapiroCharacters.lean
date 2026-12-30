import Mathlib

theorem Conjectures.Liuxiv.CyclicShapiroCharacters : (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) [NeZero n],
  let X := ZMod n
  ∀ (p : G →* Multiplicative X) (s : X → G),
    (∀ i, IsOpen {g | (p g).toAdd = i}) → s 0 = 1 → (∀ i, (p (s i)).toAdd = i) →
    ∀ χ : p.ker →* ℂˣ, Continuous χ →
    let Z := fun z : G → X → ℂˣ =>
      (∀ i, Continuous fun g => z g i) ∧
      (∀ g h i, z (g*h) i = z g i * z h (i + (p g).toAdd)) ∧
      ∀ h : p.ker, z h.val 0 = χ h
    (∃! z, Z z ∧ ∀ i, z (s i) 0 = 1) ∧
    (∀ z z', Z z → Z z' →
      ∃! b : X → ℂˣ, b 0 = 1 ∧
        ∀ g i, z' g i = (b i)⁻¹ * z g i * b (i + (p g).toAdd)) ∧
    (∀ z, Z z → ∀ g, (p g).toAdd = 1 →
      ∃ h : p.ker, h.val = g^n ∧ ∏ i : X, z g i = χ h)) := by
  intro G _ _ _ n _ X p s hs hs0 hsi χ hχ Z
  let kOf : G → ZMod n → p.ker := fun g i =>
    ⟨s i * g * (s (i + (p g).toAdd))⁻¹, by
      change p (s i * g * (s (i + (p g).toAdd))⁻¹) = 1
      apply Multiplicative.toAdd.injective
      simp [map_mul, map_inv, hsi]⟩
  have hkOf_mul : ∀ g h i, kOf (g * h) i = kOf g i * kOf h (i + (p g).toAdd) := by
    intro g h i
    ext
    simp only [kOf, Subgroup.coe_mul, map_mul, toAdd_mul, mul_assoc, inv_mul_cancel_left, add_assoc]
  have hkOf_ker : ∀ h : p.ker, kOf h.val 0 = h := by
    intro h
    ext
    have hp : p h.val = 1 := h.property
    simp [kOf, hs0, hp]
  have hkOf_s : ∀ i, kOf (s i) 0 = 1 := by
    intro i
    ext
    simp [kOf, hs0, hsi]
  have key_eq : ∀ g i, s i * g = (kOf g i).val * s (i + (p g).toAdd) := by
    intro g i
    simp [kOf, mul_assoc]
  have cocycle_key : ∀ z : G → ZMod n → ℂˣ,
      (∀ g h i, z (g * h) i = z g i * z h (i + (p g).toAdd)) →
      (∀ h : p.ker, z h.val 0 = χ h) →
      ∀ g i, z (s i) 0 * z g i = χ (kOf g i) * z (s (i + (p g).toAdd)) 0 := by
    intro z hmul hker g i
    have h1 : z (s i * g) 0 = z (s i) 0 * z g i := by
      simpa [hsi] using hmul (s i) g 0
    have h2 : z ((kOf g i).val * s (i + (p g).toAdd)) 0 =
        χ (kOf g i) * z (s (i + (p g).toAdd)) 0 := by
      have hp : p (kOf g i).val = 1 := (kOf g i).property
      simpa [hp, hker] using hmul (kOf g i).val (s (i + (p g).toAdd)) 0
    rw [← h1, key_eq g i, h2]
  refine ⟨?_, ?_, ?_⟩
  · let z₀ : G → ZMod n → ℂˣ := fun g i => χ (kOf g i)
    have hz₀_Z :
        (∀ i, Continuous fun g => z₀ g i) ∧
        (∀ g h i, z₀ (g * h) i = z₀ g i * z₀ h (i + (p g).toAdd)) ∧
        ∀ h : p.ker, z₀ h.val 0 = χ h := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [continuous_iff_continuousAt]
        intro g
        let j := (p g).toAdd
        let U : Set G := {g' | (p g').toAdd = j}
        have hU : IsOpen U := hs j
        have hgU : g ∈ U := rfl
        let f : U → p.ker := fun x =>
          ⟨s i * x.val * (s (i + j))⁻¹, by
            change p (s i * x.val * (s (i + j))⁻¹) = 1
            have hx : (p x.val).toAdd = j := x.property
            apply Multiplicative.toAdd.injective
            simp [map_mul, map_inv, hsi, hx]⟩
        have hf_cont : Continuous f := by
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_const.mul continuous_subtype_val).mul continuous_const)
        have hcomp_cont : Continuous (fun x : U => χ (f x)) := hχ.comp hf_cont
        have h_eq : ∀ x : U, z₀ x.val i = χ (f x) := by
          intro x
          apply congrArg χ
          ext
          have hx : (p x.val).toAdd = j := x.property
          simp [kOf, f, hx]
        have hcontOn : ContinuousOn (fun g' => z₀ g' i) U := by
          rw [continuousOn_iff_continuous_domRestrict]
          have : U.domRestrict (fun g' => z₀ g' i) = fun x : U => χ (f x) := funext h_eq
          rw [this]
          exact hcomp_cont
        exact hcontOn.continuousAt (hU.mem_nhds hgU)
      · intro g h i
        simp [z₀, hkOf_mul, map_mul]
      · intro h
        simp [z₀, hkOf_ker]
    have hz₀_norm : ∀ i, z₀ (s i) 0 = 1 := by
      intro i
      simp [z₀, hkOf_s]
    refine ⟨z₀, ⟨hz₀_Z, hz₀_norm⟩, ?_⟩
    intro z ⟨⟨_, hmul, hker⟩, hnorm⟩
    funext g i
    have hk := cocycle_key z hmul hker g i
    simpa [z₀, hnorm] using hk
  · intro z z' ⟨_, hmul, hker⟩ ⟨_, hmul', hker'⟩
    let b : ZMod n → ℂˣ := fun i => z' (s i) 0 * (z (s i) 0)⁻¹
    have hz1 : z 1 0 = 1 := by
      simpa using hker 1
    have hz'1 : z' 1 0 = 1 := by
      simpa using hker' 1
    refine ⟨b, ⟨?_, ?_⟩, ?_⟩
    · simp [b, hs0, hz1, hz'1]
    · intro g i
      have hk := cocycle_key z hmul hker g i
      have hk' := cocycle_key z' hmul' hker' g i
      have hchi : χ (kOf g i) = z (s i) 0 * z g i * (z (s (i + (p g).toAdd)) 0)⁻¹ :=
        eq_mul_inv_of_mul_eq hk.symm
      rw [hchi] at hk'
      have h1 : z' g i = (z' (s i) 0)⁻¹ *
          (z (s i) 0 * z g i * (z (s (i + (p g).toAdd)) 0)⁻¹ * z' (s (i + (p g).toAdd)) 0) :=
        eq_inv_mul_of_mul_eq hk'
      rw [h1]
      dsimp only [b]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
      ext
      simp only [Units.val_mul]
      ring
    · intro b' ⟨hb0, hrel⟩
      funext i
      have h := hrel (s i) 0
      simp only [hb0, inv_one, one_mul, zero_add, hsi] at h
      exact eq_mul_inv_of_mul_eq (by rw [mul_comm]; exact h.symm)
  · intro z ⟨_, hmul, hker⟩ g hg
    have hp_pow : ∀ m : ℕ, (p (g ^ m)).toAdd = (m : ZMod n) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, map_mul, toAdd_mul, ih, hg, Nat.cast_succ]
    have hpow_ker : g ^ n ∈ p.ker := by
      change p (g ^ n) = 1
      apply Multiplicative.toAdd.injective
      simp
    refine ⟨⟨g ^ n, hpow_ker⟩, rfl, ?_⟩
    have hprod_range : ∀ m : ℕ, ∏ j ∈ Finset.range m, z g (j : ZMod n) = z (g ^ m) 0 := by
      intro m
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.prod_empty, pow_zero]
        simpa using (hker 1).symm
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, pow_succ, hmul (g ^ m) g 0, zero_add, hp_pow]
    let e : Fin n ≃ ZMod n :=
      { toFun := fun j => (j.val : ZMod n)
        invFun := fun i => ⟨i.val, i.val_lt⟩
        left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        right_inv := fun i => ZMod.natCast_zmod_val i }
    have hprod_eq : ∏ i : ZMod n, z g i = ∏ j ∈ Finset.range n, z g (j : ZMod n) := by
      rw [← Fintype.prod_equiv e (fun j => z g (j.val : ZMod n)) (fun i => z g i) (fun _ => rfl)]
      exact Fin.prod_univ_eq_prod_range (fun j => z g (j : ZMod n)) n
    rw [hprod_eq, hprod_range n]
    exact hker ⟨g ^ n, hpow_ker⟩
