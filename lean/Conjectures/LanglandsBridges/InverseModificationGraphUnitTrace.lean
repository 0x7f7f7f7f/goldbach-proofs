import Mathlib

private theorem imSchur {E G J : Type} [Field E] [IsAlgClosed E] [Group G]
    [Fintype J] [DecidableEq J] [Nonempty J] (σ : G →* Matrix J J E)
    (hir : ∀ v : J → E, v ≠ 0 → Submodule.span E (Set.range fun g => (σ g).mulVec v) = ⊤)
    (A : Matrix J J E) (ha : ∀ g, A * σ g = σ g * A) :
    ∃ c : E, A = c • (1 : Matrix J J E) := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hev : A.mulVec v = c • v := hv.apply_eq_smul
  have ht : ⊤ ≤ Module.End.eigenspace A.mulVecLin c := by
    rw [← hir v hv.2]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ha, ← Matrix.mulVec_mulVec,
      hev, Matrix.mulVec_smul]
  refine ⟨c, Matrix.ext_of_mulVec_single fun i => ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp (ht (Submodule.mem_top))

private theorem imDual {E J : Type} [Field E] [Fintype J] [DecidableEq J]
    (h : Matrix J J E →ₗ[E] E) : ∃ A, ∀ M, h M = Matrix.trace (M * A) := by
  let A : Matrix J J E := Matrix.of fun i j => h (Matrix.single j i 1)
  refine ⟨A, fun M => ?_⟩
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_single_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change h (Matrix.single i j (M i j)) = M i j • h (Matrix.single i j 1)
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem Conjectures.LanglandsBridges.InverseModificationGraphUnitTrace : (by
  classical
  exact
    ∀ (E G C : Type) [Field E] [CharZero E] [IsAlgClosed E]
      [Group G] [CategoryTheory.Category.{0} C]
      (I R J P : Type) [AddCommGroup I] [Module E I]
      [AddCommGroup R] [Module E R] [AddCommGroup J] [Module E J]
      [AddCommGroup P] [Module E P],
      let B := Matrix (Fin 133) (Fin 133) E
      let V := Fin 133 → E
      ∀ (σ : G →* B) (s : B →ₗ[E] E)
        (stalk : (B →ₗ[E] E) →ₗ[E] (I →ₗ[E] E))
        (openI : P →ₗ[E] I) (openR : P →ₗ[E] R) (openJ : P →ₗ[E] J)
        (inc : I →ₗ[E] R) (graph : R →ₗ[E] J) (top : J →ₗ[E] E)
        (tr : P →ₗ[E] E),
        let act := fun g (M : B) => σ g * M * σ (g⁻¹)
        let toUnit := fun h : B →ₗ[E] E => ∀ g M, h (act g M) = h M
        let fromUnit := fun f : E →ₗ[E] B => ∀ g t, act g (f t) = f t
        (∀ v : V, (v ≠ 0 →
          Submodule.span E (Set.range fun g : G => (σ g).mulVec v) = ⊤)) →
        toUnit s → stalk s = top.comp (graph.comp inc) →
        inc.comp openI = openR → graph.comp openR = openJ →
        top.comp openJ = tr → Function.Surjective tr →
        Function.Surjective ((stalk s).comp openI) ∧
        (∀ h, (toUnit h → ∃! a : E, ∀ M, h M = a * Matrix.trace M / 133)) ∧
        (∀ f, (fromUnit f → ∃! a : E, ∀ t, f t = (a*t) • (1 : B))) ∧
        ∃ (a : E) (u : E →ₗ[E] B),
          a ≠ 0 ∧ (∀ M, s M = a * Matrix.trace M / 133) ∧
          fromUnit u ∧ (∀ t, u t = (t/a) • (1 : B)) ∧ s.comp u = LinearMap.id ∧
          ∀ (T H : C)
            (one : Module.End E E → Quiver.Hom T T)
            (out : (B →ₗ[E] E) → Quiver.Hom H T)
            (put : (E →ₗ[E] B) → Quiver.Hom T H),
            (one LinearMap.id = CategoryTheory.CategoryStruct.id T →
             (∀ f h, (fromUnit f → toUnit h →
               CategoryTheory.CategoryStruct.comp (put f) (out h) = one (h.comp f))) →
             CategoryTheory.CategoryStruct.comp (put u) (out s) =
               CategoryTheory.CategoryStruct.id T)) := by
  intro E G C _ _ _ _ _ I R J P _ _ _ _ _ _ _ _
  dsimp only
  intro σ s stalk openI openR openJ inc graph top tr hir hs hs' hi hr hj ht
  let B := Matrix (Fin 133) (Fin 133) E
  have surj : Function.Surjective ((stalk s).comp openI) := by
    rw [hs', LinearMap.comp_assoc, LinearMap.comp_assoc, hi, hr, hj]
    exact ht
  have unit (g : G) : σ g * σ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have left (h : B →ₗ[E] E) (hh : ∀ g M, h (σ g * M * σ g⁻¹) = h M) :
      ∃! a : E, ∀ M, h M = a * Matrix.trace M / 133 := by
    obtain ⟨A, hA⟩ := imDual h
    have comm (g : G) : A * σ g = σ g * A := by
      apply Matrix.ext_iff_trace_mul_left.mpr
      intro M
      have haux : h (σ g * M) = h (M * σ g) := by
        have h' := hh g (M * σ g)
        rwa [← mul_assoc, mul_assoc (σ g * M), unit, mul_one] at h'
      rw [← mul_assoc, Matrix.trace_mul_cycle, ← hA, ← mul_assoc, ← hA, haux]
    obtain ⟨c,hc⟩ := imSchur σ hir A comm
    have main (M : B) : h M = c * Matrix.trace M := by
      rw [hA, hc, mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul]
    refine ⟨h 1, ?_, ?_⟩
    · intro M
      rw [main, main, Matrix.trace_one, Fintype.card_fin]
      push_cast
      field_simp
    · intro a ha
      have h' := ha 1
      rw [Matrix.trace_one, Fintype.card_fin] at h'
      push_cast at h'
      field_simp at h'
      exact h'.symm
  have right (f : E →ₗ[E] B) (hf : ∀ g t, σ g * f t * σ g⁻¹ = f t) :
      ∃! a : E, ∀ t, f t = (a*t) • (1 : B) := by
    have comm (g : G) : f 1 * σ g = σ g * f 1 := by
      calc
        _ = (σ g * f 1 * σ g⁻¹) * σ g := congrArg (· * σ g) (hf g 1).symm
        _ = _ := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one σ, mul_one]
    obtain ⟨a, ha⟩ := imSchur σ hir _ comm
    refine ⟨a, ?_, ?_⟩
    · intro t
      rw [show f t = t • f 1 by rw [← map_smul, smul_eq_mul, mul_one], ha, smul_smul, mul_comm]
    · intro b hb
      have hh := congrArg (fun M : B => M 0 0) ((hb 1).symm.trans ha)
      simpa [B] using hh
  refine ⟨surj, left, right, ?_⟩
  obtain ⟨a, ha, _⟩ := left s hs
  have hne : a ≠ 0 := by
    intro h
    have sz : s = 0 := LinearMap.ext fun M => by simp [ha M, h]
    obtain ⟨x,hx⟩ := surj 1
    simp [sz] at hx
  let u := LinearMap.smulRight (LinearMap.id : E →ₗ[E] E) (a⁻¹ • (1 : B))
  have hu (t : E) : u t = (t/a) • (1 : B) := by
    rw [div_eq_mul_inv, ← smul_smul]
    rfl
  have hf (g : G) (t : E) : σ g * u t * σ g⁻¹ = u t := by
    rw [hu, mul_smul_comm, smul_mul_assoc, mul_one, unit]
  have he : s.comp u = LinearMap.id := by
    apply LinearMap.ext
    intro t
    rw [LinearMap.comp_apply, ha, hu, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      LinearMap.id_apply, smul_eq_mul]
    push_cast
    field_simp
  refine ⟨a, u, hne, ha, hf, hu, he, ?_⟩
  intro T H one out put h1 hcomp
  exact (hcomp u s hf hs).trans ((congrArg one he).trans h1)
