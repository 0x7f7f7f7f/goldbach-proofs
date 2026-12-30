import Mathlib

theorem Conjectures.LanglandsBridges.DanusBalancedEvaluationDescent : (by
  classical
  exact
    ∀ (k B A : Type) [Field k] [CommRing A] [Algebra k A]
      [CommRing B] [Algebra k B] (j : A →ₐ[k] B) (p : A →ₐ[k] k)
      (D : B ≃ₐ[k] B) (S : B →ₗ[k] k),
      let I := Ideal.map j.toRingHom (RingHom.ker p.toRingHom)
      (∀ a, D (j a) = j a) → (∀ b a, S (b * j a) = p a * S b) →
      (∀ b c, S (b * D c) = S (b * c)) →
      ∃ d : (B ⧸ I) ≃ₐ[k] (B ⧸ I), ∃ t : (B ⧸ I) →ₗ[k] k,
        (∀ b, d (Ideal.Quotient.mk I b) = Ideal.Quotient.mk I (D b)) ∧
        (∀ b, t (Ideal.Quotient.mk I b) = S b) ∧
        ∀ x y, t (x * d y) = t (x * y)) := by
  intro k B A _ _ _ _ _ j p D S I hD hS hcomp
  have hDj : (D : B →+* B).comp j.toRingHom = j.toRingHom :=
    RingHom.ext hD
  have hI : I = I.map (D : B →+* B) := by
    unfold I
    rw [Ideal.map_map, hDj]
  have hmul : ∀ x ∈ I, ∀ b, S (b * x) = 0 := by
    intro x hx
    unfold I Ideal.map Ideal.span at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
        obtain ⟨a, ha, rfl⟩ := h
        change p a = 0 at ha
        intro b
        change S (b * j a) = 0
        rw [hS, ha, zero_mul]
    | zero => intro b; rw [mul_zero, map_zero]
    | add _ _ _ _ hx hy =>
        intro b
        rw [mul_add, map_add, hx, hy, add_zero]
    | smul c x _ hx =>
        intro b
        rw [smul_eq_mul, ← mul_assoc, hx]
  have hker : I.restrictScalars k ≤ LinearMap.ker S := by
    intro x hx
    exact LinearMap.mem_ker.mpr (by simpa only [one_mul] using hmul x hx 1)
  let d := Ideal.quotientEquivAlg I I D hI
  let t : (B ⧸ I) →ₗ[k] k := (I.restrictScalars k).liftQ S hker
  refine ⟨d, t, fun _ => rfl, fun _ => rfl, ?_⟩
  intro x y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact hcomp b c
