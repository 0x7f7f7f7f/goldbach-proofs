import Mathlib

theorem Conjectures.LanglandsBridges.TopRootShearAndSingleTraceSupport : (by
  classical
  exact
    (∀ n : Fin 8 → ℕ,
      let a := fun j => (n j : ℤ)
      let u := -2*a 0-a 1+a 3+2*a 4+3*a 5+a 6+3*a 7
      let v := -a 0+a 2+a 3+a 4+2*a 5+a 7
      let q := n 4+n 5+n 6+n 7
      let w := (u,v)
      0 < n 0 →
      ((w = (0,0) ∨ w = (2,1) ∨ w = (3,2)) → 0 < q) ∧
      ((w = (-1,0) ∨ w = (0,1) ∨ w = (1,1)) → 0 < q+n 3) ∧
      (w = (1,0) → 0 < n 6+n 7 ∧
        (q = 1 → n 7 = 1 ∧ n 0 = 1 ∧ n 1+n 2+n 3 = 0)) ∧
      (w = (3,1) → 0 < n 6+n 7 ∧ 2 ≤ q)) ∧
    (∀ (R U V : Type) [CommRing R]
      [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V],
      let Q := U × R × V
      ∀ (Z : Submodule R U) (A : Q →ₗ[R] U) (a v : Q →ₗ[R] R)
        (B : Q →ₗ[R] ((R × V) →ₗ[R] V)) (m : V →ₗ[R] R),
        (∀ u ∈ Z, A (u,0,0) = 0 ∧ a (u,0,0) = 0 ∧
          v (u,0,0) = 0 ∧ B (u,0,0) = 0) →
        let S := fun q : Q => q.1 + A q
        let P := fun q : Q => (1 + a q)*q.2.1 + m q.2.2
        let Y := fun q : Q => q.2.2 + B q q.2
        (∀ (ρ b y : R) (u : U) (X : V),
          let h := -b + ρ*y
          let δ : Q := (u,h,ρ • X)
          let q : Q := (ρ • u,ρ*h,ρ^2 • X)
          let u' := u + A δ
          let y' := y + m X + a δ*h + v δ
          let X' := X + B δ (h,ρ • X)
          S q = ρ • u' ∧ Y q = ρ^2 • X' ∧
          P q + ρ*(b+v q) = ρ^2*y' ∧
          (ρ = 0 → b = 0 → u ∈ Z → u' = u ∧ X' = X ∧ y' = y + m X)) ∧
        (∀ (ρ b e p : R) (s u : U) (X : V) (l : U →ₗ[R] R),
          let q : Q := (s,p,X)
          let h := v - b • a
          let c : Q := (0,1,0)
          let k := 1 + a q + ρ * h c + l (A c)
          let u' := u + A (u,-b,0)
          let e' := k*e - h (u,-b,0)
          IsUnit k →
          ∃! f : (U →ₗ[R] R) × (V →ₗ[R] R),
            (∀ x, k * f.1 x = l (x + A (x,0,0)) + ρ*h (x,0,0)) ∧
            (∀ x, k * f.2 x = m x + l (A (0,0,x)) + ρ*h (0,0,x)) ∧
            P q + ρ*(b+v q) + l (S q - ρ • u') + ρ^2*e' =
              k * (p + ρ*b + f.1 (s - ρ • u) + ρ^2*e + f.2 X) ∧
            (ρ = 0 → b = 0 → p = 0 → s = 0 → X = 0 → l = 0 → u ∈ Z →
              k = 1 ∧ f.1 = 0 ∧ f.2 = m ∧ u' = u ∧ e' = e)) ∧
        (Function.Bijective (fun x : U => x + A (x,0,0)) →
          (∀ (c : U → R) (d : U → V), Function.Bijective (fun q : Q =>
            (q.1 + A (q.1,0,0), q.2.1 + m q.2.2 + c q.1, q.2.2 + d q.1))) ∧
          (∀ (c : (U →ₗ[R] R) → (V →ₗ[R] R))
            (l : U →ₗ[R] R) (r : V →ₗ[R] R),
              ∃! f : (U →ₗ[R] R) × (V →ₗ[R] R),
                (∀ x, f.1 (x + A (x,0,0)) = l x) ∧ f.2 + c f.1 = r))) ∧
    (∀ (k V E : Type) [Field k] [CharP k 3] [AddCommGroup V] [Module k V]
      [Field E] [CharZero E] (X : V),
      X ≠ 0 →
      (∃ l : k →ₗ[k] (V →ₗ[k] k), ∀ t, (l t) X = t) ∧
      ∀ (C D P H : Type) [AddCommGroup C] [Module E C] [AddCommGroup D] [Module E D]
        [AddCommGroup P] [Module E P] [AddCommGroup H] [Module E H]
        (edge : D →ₗ[E] C) (forget : C →ₗ[E] P) (deck : C →ₗ[E] C)
        (embed : H →ₗ[E] C) (ζ : E),
        (ζ^3 = 1 → ζ ≠ 1 → Function.Injective embed →
          LinearMap.range edge = LinearMap.ker forget →
          (∀ d, deck (edge d) = edge d) → (∀ c, forget (deck c) = forget c) →
          (∀ x, deck (embed x) = ζ • embed x) → ∀ x : H, x = 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [Prod.mk.injEq]
    intro h0
    refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ⟨?_, fun hq => ⟨?_, ?_, ?_⟩⟩,
      fun hw => ⟨?_, ?_⟩⟩ <;> omega
  · intro R U V _ _ _ _ _ Q Z A a v B m hZ S P Y
    have dec : ∀ φ : Q →ₗ[R] R, ∀ (x : U) (r : R) (z : V),
        φ (x, r, z) = φ (x, 0, 0) + r * φ (0, 1, 0) + φ (0, 0, z) := by
      intro φ x r z
      have e : ((x, r, z) : Q) = ((x, 0, 0) : Q) + r • ((0, 1, 0) : Q) + ((0, 0, z) : Q) := by
        ext <;> simp
      rw [e, map_add, map_add, map_smul, smul_eq_mul]
    have decA : ∀ (x : U) (r : R) (z : V),
        A (x, r, z) = A (x, 0, 0) + r • A (0, 1, 0) + A (0, 0, z) := by
      intro x r z
      have e : ((x, r, z) : Q) = ((x, 0, 0) : Q) + r • ((0, 1, 0) : Q) + ((0, 0, z) : Q) := by
        ext <;> simp
      rw [e, map_add, map_add, map_smul]
    refine ⟨?_, ?_, ?_⟩
    · intro ρ b y u X h δ q u' y' X'
      have hq : q = ρ • δ := by
        show ((ρ • u, ρ * h, ρ ^ 2 • X) : Q) = ρ • ((u, h, ρ • X) : Q)
        ext <;> simp [pow_two, mul_smul]
      have hhd : h = -b + ρ * y := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · show q.1 + A q = ρ • (u + A δ)
        rw [hq, map_smul, smul_add]
        rfl
      · show q.2.2 + B q q.2 = ρ ^ 2 • (X + B δ (h, ρ • X))
        have e2 : q.2 = ρ • ((h, ρ • X) : R × V) := by
          show ((ρ * h, ρ ^ 2 • X) : R × V) = ρ • ((h, ρ • X) : R × V)
          ext <;> simp [pow_two, mul_smul]
        have e3 : q.2.2 = ρ ^ 2 • X := rfl
        rw [e3, e2, hq]
        simp only [map_smul, LinearMap.smul_apply, smul_add, pow_two, mul_smul]
      · show (1 + a q) * (ρ * h) + m (ρ ^ 2 • X) + ρ * (b + v q) =
          ρ ^ 2 * (y + m X + a δ * h + v δ)
        rw [hq]
        simp only [map_smul, smul_eq_mul]
        rw [hhd]
        ring
      · intro hρ hb hu
        obtain ⟨h1, h2, h3, h4⟩ := hZ u hu
        have hh : h = 0 := by rw [hhd, hρ, hb]; simp
        have hδ : δ = ((u, 0, 0) : Q) := by
          show ((u, h, ρ • X) : Q) = ((u, 0, 0) : Q)
          rw [hh, hρ, zero_smul]
        refine ⟨?_, ?_, ?_⟩
        · show u + A δ = u
          rw [hδ, h1, add_zero]
        · show X + B δ (h, ρ • X) = X
          rw [hδ, h4, LinearMap.zero_apply, add_zero]
        · show y + m X + a δ * h + v δ = y + m X
          rw [hδ, h2, h3, hh]
          ring
    · intro ρ b e p s u X l q h c k u' e' hk
      have sub1 : ∀ φ : Q →ₗ[R] R, ∀ (x y : U),
          φ (x - ρ • y, 0, 0) = φ (x, 0, 0) - ρ * φ (y, 0, 0) := by
        intro φ x y
        have e : ((x - ρ • y, 0, 0) : Q) = ((x, 0, 0) : Q) - ρ • ((y, 0, 0) : Q) := by
          ext <;> simp
        rw [e, map_sub, map_smul, smul_eq_mul]
      have subA : ∀ (x y : U), A (x - ρ • y, 0, 0) = A (x, 0, 0) - ρ • A (y, 0, 0) := by
        intro x y
        have e : ((x - ρ • y, 0, 0) : Q) = ((x, 0, 0) : Q) - ρ • ((y, 0, 0) : Q) := by
          ext <;> simp
        rw [e, map_sub, map_smul]
      let f1 : U →ₗ[R] R := (↑hk.unit⁻¹ : R) •
        (l ∘ₗ (LinearMap.id + A ∘ₗ LinearMap.inl R U (R × V)) +
          ρ • (h ∘ₗ LinearMap.inl R U (R × V)))
      let f2 : V →ₗ[R] R := (↑hk.unit⁻¹ : R) •
        (m + l ∘ₗ A ∘ₗ LinearMap.inr R U (R × V) ∘ₗ LinearMap.inr R R V +
          ρ • (h ∘ₗ LinearMap.inr R U (R × V) ∘ₗ LinearMap.inr R R V))
      have hf1 : ∀ x, k * f1 x = l (x + A (x, 0, 0)) + ρ * h (x, 0, 0) := by
        intro x
        show k * ((↑hk.unit⁻¹ : R) * (l (x + A (x, 0, 0)) + ρ * h (x, 0, 0))) = _
        rw [← mul_assoc, hk.mul_val_inv, one_mul]
      have hf2 : ∀ x, k * f2 x = m x + l (A (0, 0, x)) + ρ * h (0, 0, x) := by
        intro x
        show k * ((↑hk.unit⁻¹ : R) * (m x + l (A (0, 0, x)) + ρ * h (0, 0, x))) = _
        rw [← mul_assoc, hk.mul_val_inv, one_mul]
      refine ⟨(f1, f2), ⟨hf1, hf2, ?_, ?_⟩, ?_⟩
      · have H1 := hf1 (s - ρ • u)
        have H2 := hf2 X
        have hk' : k = 1 + a q + ρ * h (0, 1, 0) + l (A (0, 1, 0)) := rfl
        have G1 : l (S q - ρ • u') = l (s - ρ • u) + l (A (s - ρ • u, 0, 0)) +
            (p + ρ * b) * l (A (0, 1, 0)) + l (A (0, 0, X)) := by
          show l (s + A (s, p, X) - ρ • (u + A (u, -b, 0))) = _
          rw [decA s p X, decA u (-b) 0, subA s u]
          have hA0 : A ((0 : U), (0 : R), (0 : V)) = 0 := map_zero A
          rw [hA0]
          simp only [map_add, map_sub, map_smul, smul_eq_mul, add_zero]
          ring
        have G2 : h q = v q - b * a q := by
          show (v - b • a) q = v q - b * a q
          rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        have G3 : h q = h (s, 0, 0) + p * h (0, 1, 0) + h (0, 0, X) := dec h s p X
        have G4 : h (s - ρ • u, 0, 0) = h (s, 0, 0) - ρ * h (u, 0, 0) := sub1 h s u
        have G5 : h (u, -b, 0) = h (u, 0, 0) - b * h (0, 1, 0) := by
          rw [dec h u (-b) 0]
          have h0 : h ((0 : U), (0 : R), (0 : V)) = 0 := map_zero h
          rw [h0]
          ring
        have G6 : l (s - ρ • u + A (s - ρ • u, 0, 0)) =
            l (s - ρ • u) + l (A (s - ρ • u, 0, 0)) := map_add l _ _
        rw [G6, G4] at H1
        show (1 + a q) * p + m X + ρ * (b + v q) + l (S q - ρ • u') +
            ρ ^ 2 * (k * e - h (u, -b, 0)) =
          k * (p + ρ * b + f1 (s - ρ • u) + ρ ^ 2 * e + f2 X)
        rw [G1, G5]
        linear_combination -H1 - H2 - (p + ρ * b) * hk' - ρ * G2 + ρ * G3
      · intro hρ hb hp hs hX hl hu
        obtain ⟨h1, h2, h3, h4⟩ := hZ u hu
        have hk1 : k = 1 := by
          show 1 + a (s, p, X) + ρ * h (0, 1, 0) + l (A (0, 1, 0)) = 1
          rw [hρ, hp, hs, hX, hl]
          simp
          exact map_zero a
        refine ⟨hk1, ?_, ?_, ?_, ?_⟩
        · ext x
          have hx := hf1 x
          rw [hk1, one_mul, hl, hρ] at hx
          simpa using hx
        · ext x
          have hx := hf2 x
          rw [hk1, one_mul, hl, hρ] at hx
          simpa using hx
        · show u + A (u, -b, 0) = u
          rw [hb, neg_zero, h1, add_zero]
        · show k * e - h (u, -b, 0) = e
          rw [hk1, hb, neg_zero, one_mul]
          have hu0 : h (u, 0, 0) = 0 := by
            show (v - b • a) (u, 0, 0) = 0
            rw [LinearMap.sub_apply, LinearMap.smul_apply, h2, h3, smul_zero, sub_zero]
          rw [hu0, sub_zero]
      · rintro ⟨g1, g2⟩ ⟨hg1, hg2, -, -⟩
        have e1 : g1 = f1 := by
          ext x
          apply hk.mul_left_cancel
          rw [hf1 x]
          exact hg1 x
        have e2 : g2 = f2 := by
          ext x
          apply hk.mul_left_cancel
          rw [hf2 x]
          exact hg2 x
        rw [e1, e2]
    · intro hbij
      refine ⟨?_, ?_⟩
      · intro c d
        constructor
        · intro q1 q2 hq
          simp only [Prod.mk.injEq] at hq
          obtain ⟨h1, h2, h3⟩ := hq
          have e1 : q1.1 = q2.1 := hbij.1 h1
          rw [e1] at h2 h3
          have e3 : q1.2.2 = q2.2.2 := add_right_cancel h3
          rw [e3] at h2
          have e2 : q1.2.1 = q2.2.1 := add_right_cancel (add_right_cancel h2)
          exact Prod.ext e1 (Prod.ext e2 e3)
        · intro t
          obtain ⟨x, hx⟩ := hbij.2 t.1
          refine ⟨(x, t.2.1 - m (t.2.2 - d x) - c x, t.2.2 - d x), ?_⟩
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · exact hx
          · show t.2.1 - m (t.2.2 - d x) - c x + m (t.2.2 - d x) + c x = t.2.1
            abel
          · show t.2.2 - d x + d x = t.2.2
            exact sub_add_cancel _ _
      · intro c l r
        let φ : U →ₗ[R] U := LinearMap.id + A ∘ₗ LinearMap.inl R U (R × V)
        have hφ : Function.Bijective φ := hbij
        let Eφ := LinearEquiv.ofBijective φ hφ
        let g1 : U →ₗ[R] R := l ∘ₗ Eφ.symm.toLinearMap
        have hg1 : ∀ x, g1 (x + A (x, 0, 0)) = l x := by
          intro x
          show l (Eφ.symm (φ x)) = l x
          rw [show φ x = Eφ x from rfl, LinearEquiv.symm_apply_apply]
        refine ⟨(g1, r - c g1), ⟨hg1, sub_add_cancel r (c g1)⟩, ?_⟩
        rintro ⟨f1, f2⟩ ⟨hf1, hf2⟩
        have e1 : f1 = g1 := by
          ext y
          obtain ⟨x, hx⟩ := hφ.2 y
          rw [← hx]
          show f1 (x + A (x, 0, 0)) = g1 (x + A (x, 0, 0))
          rw [hg1]
          exact hf1 x
        have e2 : f2 = r - c g1 := by
          rw [← e1]
          exact eq_sub_of_add_eq hf2
        rw [e1, e2]
  · intro k V E _ _ _ _ _ _ X hX
    refine ⟨?_, ?_⟩
    · obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[k] k, φ X ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hX ((Module.forall_dual_apply_eq_zero_iff k X).mp hcon)
      refine ⟨LinearMap.toSpanSingleton k (V →ₗ[k] k) ((φ X)⁻¹ • φ), fun t => ?_⟩
      simp [hφ]
    · intro C D P H _ _ _ _ _ _ _ _ edge forget deck embed ζ _ hζ1 hinj hrange hde hfd hdm x
      have hz : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ1
      have h1 : forget (embed x) = 0 := by
        have h2 := hfd (embed x)
        rw [hdm, map_smul] at h2
        have h3 : (ζ - 1) • forget (embed x) = 0 := by
          rw [sub_smul, one_smul, h2, sub_self]
        exact (smul_eq_zero.mp h3).resolve_left hz
      have hmem : embed x ∈ LinearMap.range edge := by
        rw [hrange]
        exact LinearMap.mem_ker.mpr h1
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp hmem
      have h4 : deck (embed x) = embed x := by rw [← hd, hde]
      rw [hdm] at h4
      have h5 : (ζ - 1) • embed x = 0 := by
        rw [sub_smul, one_smul, h4, sub_self]
      have h6 : embed x = 0 := (smul_eq_zero.mp h5).resolve_left hz
      exact hinj (h6.trans (map_zero embed).symm)
