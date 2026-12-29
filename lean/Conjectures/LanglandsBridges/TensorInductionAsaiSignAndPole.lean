import Mathlib
import Conjectures.LanglandsBridges.TensorInductionAsaiSignAndPole.Proof

set_option maxHeartbeats 3500000 in


theorem Conjectures.LanglandsBridges.TensorInductionAsaiSignAndPole : (by
  classical
  exact
    ∀ (G : Type) [Group G] (H J : Subgroup G) (s Φ : G)
      (t : ↥H →* ↥H) (u : ↥H) (n q : ℕ),
      let I := Fin n
      let M := Matrix I I ℂ
      let asai := fun (a b : M) (inert : Bool) =>
        Matrix.of fun (i j : I × I) =>
          if inert then a i.1 j.2 * b i.2 j.1 else a i.1 j.1 * b i.2 j.2
      0 < n → 1 < q → s ∉ H → (∀ g, g ∈ H ∨ g*s⁻¹ ∈ H) →
      (∀ h, (t h).val = s*h.val*s⁻¹) → u.val = s*s →
      (∀ g : G, ∃ h ∈ J, ∃ d : ℤ, g = h*Φ^d) →
      ∀ (α : ↥H →* M) (B : M) (δ : ℂ),
        IsUnit B → (∀ h, (α h).transpose * B * α (t h) = B) →
        B.transpose = δ • (B * α u) → (δ = 1 ∨ δ = -1) →
        (∀ C : M, ((∀ h, C * α h = α h * C) → ∃ c : ℂ, C = c • (1 : M))) →
        (∀ (χ : ↥H →* ℂˣ),
          ((∀ h, χ h * χ (t h) = 1) → χ u = -1 →
            let β := fun h => (χ h : ℂ) • α h
            (∀ h, (β h).transpose * B * β (t h) = B) ∧
              B.transpose = (-δ) • (B * β u))) ∧
        ∀ (e : ℂ), (e = 1 ∨ e = -1) →
          ∀ (R : G →* Module.End ℂ M)
            (d : ℕ) (L : Fin d → ℂ) (v : Fin d → M),
            (∀ h : ↥H, ∀ A, R h.val⁻¹ A = (α h).transpose * A * α (t h)) →
            (∀ A, R s⁻¹ A = e • (A * α u).transpose) →
            LinearIndependent ℂ v →
            (∀ A, ((∀ g ∈ J, R g A = A) ↔ A ∈ Submodule.span ℂ (Set.range v))) →
            (∀ i, R Φ⁻¹ (v i) = L i • v i ∧ ‖L i‖ = 1) →
            let fixed := Submodule.span ℂ {A : M | ∀ g, R g A = A}
            Module.finrank ℂ ↥fixed = (if e = δ then 1 else 0) ∧
            ((∃ A : M, A ≠ 0 ∧ ∀ g, R g A = A) ↔ e = δ) ∧
            ((∃ f : M →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ g A, f (R g A) = f A) ↔ e = δ) ∧
            let N := n*n
            ∀ (m : ℕ → ℕ) (inert : ∀ j, Fin (m j) → Bool)
              (a b : ∀ j, Fin (m j) → I → ℂ)
              (eig : ∀ j, Fin (m j) → Fin N → ℂ)
              (h₀ h₁ : ℕ) (A : Fin h₀ → ℂ) (C : Fin h₁ → ℂ),
              (∀ j x i, ‖a j x i‖ = 1 ∧ ‖b j x i‖ = 1) →
              (∀ j x i, eig j x i ≠ 0) →
              (∀ j x (z : ℂ),
                let D := Matrix.diagonal (a j x)
                let T := if inert j x then e • asai D 1 true
                  else asai D (Matrix.diagonal (b j x)) false
                (∏ i, (1 - z * eig j x i)) = Matrix.det (1 - z • T)) →
              h₀ ≤ N → (∀ i, ‖A i‖ < q) → (∀ i, ‖C i‖ < q) →
              (∀ l : ℕ, (0 < l →
                (∑ j ∈ Finset.Icc 1 l, if j ∣ l then
                  (j : ℂ) * ∑ x : Fin (m j), ∑ i, eig j x i ^ (l/j)
                 else 0) =
                (∑ i, A i ^ l) - (∑ i, C i ^ l) + ∑ i, ((q : ℂ) * L i) ^ l)) →
              let X := (PowerSeries.X : PowerSeries ℂ)
              let z := (q : ℂ)⁻¹
              let F : PowerSeries ℂ := PowerSeries.mk fun k =>
                PowerSeries.coeff k
                  (∏ j ∈ Finset.Icc 1 k, ∏ x : Fin (m j), ∏ i : Fin N,
                    (1 - PowerSeries.C (eig j x i) * X ^ j)⁻¹)
              let series := fun P : Polynomial ℂ => PowerSeries.mk fun i => P.coeff i
              (∀ j x i, ‖eig j x i‖ = 1) ∧
                ∃ P Q : Polynomial ℂ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
                  F * series Q = series P ∧ Polynomial.eval z P ≠ 0 ∧
                  Q.rootMultiplicity z = (if e = δ then 1 else 0)) := by
  classical
  intro G _ H J s Φ t u n q I M asai hn hq _ hcov _ _ hc α B δ hB hi hb hδ hschur
  refine ⟨LiuAsai.twist hi hb,?_⟩
  intro e he R d L v hr hs hl hj hf fixed
  have pp : LiuAsai.Pair H s t u α B δ e R := ⟨hn,hcov,hB,hi,hb,hδ,he,hschur,hr,hs⟩
  refine ⟨pp.rank,pp.criterion,pp.dual,?_⟩
  intro N m inert a b eig h₀ h₁ A C hab hne hdet _ ha hC hghost X z F series
  have hnrm (j) (x) (i) : ‖eig j x i‖=1 :=
    LiuAsai.norm_eig (a j x) (b j x) he (inert j x) (eig j x) (hab j x) (hne j x) (hdet j x) i
  refine ⟨hnrm,?_⟩
  have hrank : (Finset.univ.filter fun i => L i=1).card=(if e=δ then 1 else 0) :=
    (LiuAsai.count hc hl hj hf).symm.trans pp.rank
  rw [←hrank]
  exact LiuAsai.finish L eig A C hq (fun i => (hf i).2) hnrm ha hC hghost
