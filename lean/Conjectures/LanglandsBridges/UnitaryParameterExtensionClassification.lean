import Mathlib
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Frozen
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Classify

theorem Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification : (by
  classical
  exact
    ∀ (Γ ι K k : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [Field K] [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k]
      [Algebra.IsAlgebraic K k] [TopologicalSpace k] [IsTopologicalRing k]
      (H : Subgroup Γ) (s : Γ) (τ : H →* H) (u : H) (I : ι → Subgroup Γ)
      (n : ℕ) (r : H →* Matrix (Fin n) (Fin n) k),
      0 < n → IsOpen (H : Set Γ) → s ∉ H →
      (∀ g : Γ, g ∈ H ∨ g * s⁻¹ ∈ H) →
      (∀ h : H, (τ h : Γ) = s * (h : Γ) * s⁻¹) → (u : Γ) = s * s →
      Set.Finite {i : ι | ¬ (I i ≤ H)} →
      (∀ i j : Fin n, Continuous (fun h : H => r h i j)) →
      (∃ L : Subalgebra K k, FiniteDimensional K L ∧
        ∀ (h : H) (i j : Fin n), r h i j ∈ L) →
      Set.Finite {i : ι | ∃ h : H, (h : Γ) ∈ I i ∧ r h ≠ 1} →
      let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
      let ε : k := (-1 : k) ^ (n - 1)
      let J : M n := Matrix.of (fun i j : Fin n =>
        if i.val + j.val + 1 = n then (-1 : k) ^ i.val else 0)
      let θ : M n → M n := fun x => J * Matrix.transpose (x⁻¹) * J⁻¹
      let act : Γ → M n → M n := fun g x => if g ∈ H then x else θ x
      let van : M n → MvPolynomial (Fin n × Fin n) k → k :=
        fun x p => MvPolynomial.eval (fun ij : Fin n × Fin n => x ij.1 ij.2) p
      let red : Prop :=
        ∀ N : Submonoid (M n),
          (∀ x ∈ N, x⁻¹ ∈ N ∧ (x - 1) ^ n = 0 ∧
            (∀ p, (∀ h : H, van (r h) p = 0) → van x p = 0)) →
          (∀ (x : M n), x ∈ N → ∀ h : H, r h * x * r (h⁻¹) ∈ N) →
          ∀ x ∈ N, x = 1
      let param : (Γ → M n) → Prop := fun P =>
        red ∧ (∀ g, IsUnit (P g)) ∧ (∀ h : H, P h = r h) ∧
        (∀ g h, P (g * h) = P g * act g (P h)) ∧
        (∀ i j : Fin n, Continuous (fun g => P g i j)) ∧
        (∃ L : Subalgebra K k, FiniteDimensional K L ∧
          ∀ (g : Γ) (i j : Fin n), P g i j ∈ L) ∧
        Set.Finite {i : ι | ∃ g ∈ I i, g ∉ H ∨ P g ≠ 1}
      let inter : (Γ → M n) → (Γ → M n) → Set (M n) := fun P Q =>
        {x | IsUnit x ∧ ∀ g, x * P g = Q g * act g x}
      let stable := fun (m : ℕ) (a : H → M m) (U : Submodule k (Fin m → k)) =>
        ∀ (h : H) (v : Fin m → k), v ∈ U → Matrix.mulVec (a h) v ∈ U
      let ss : Prop := ∀ U, stable n r U →
        ∃ V, stable n r V ∧ IsCompl U V
      let irr := fun (m : ℕ) (a : H → M m) =>
        ∀ U, stable m a U → U = ⊥ ∨ U = ⊤
      let dual := fun (m : ℕ) (a : H → M m) (h : H) =>
        Matrix.transpose (a ((τ h)⁻¹))
      let mult := fun (m : ℕ) (a : H → M m) =>
        Module.finrank k (Submodule.span k
          {X : Matrix (Fin n) (Fin m) k | ∀ h : H, r h * X = X * a h})
      let sign := fun (m : ℕ) (a : H → M m) (c : k) =>
        ∃ B : M m, IsUnit B ∧
          (∀ h, Matrix.transpose (a h) * B * a (τ h) = B) ∧
          Matrix.transpose B = c • (B * a u)
      (∀ P, param P → ss ∧ ∀ Q, param Q → (inter P Q).Nonempty) ∧
      (ss → ((∃ P, param P) ↔
        (∀ m : ℕ, 0 < m → ∀ a : H →* M m, irr m a →
          mult m a = mult m (dual m a) ∧ (sign m a (-ε) → Even (mult m a))))) ∧
      (∀ P, param P →
        ((inter P P).Finite ↔
          (∀ m : ℕ, 0 < m → ∀ a : H →* M m, irr m a →
            mult m a ≠ 0 → mult m a = 1 ∧ sign m a ε)))) := by
  classical
  intro Γ ι K k _ _ _ _ _ _ _ _ _ _ _ H s τ u I n r
    _hn ho hout hcover hconj hu hi hc hf hram
    M ε J θ act van red param inter stable ss irr dual mult sign
  have d : UPEC.IndexData H s τ u := ⟨hout, hcover, hconj, hu⟩
  have hm (m : ℕ) (a : H → M m) : mult m a = UPEC.Mult r a :=
    UPEC.frozen_mult r a
  have hp (m : ℕ) (a : H → M m) (c : k) :
      sign m a c ↔ UPEC.Sign τ u a c := UPEC.frozen_sign τ u a c
  simp only [hm, hp]
  exact UPEC.classify d ho hi hc hf hram
