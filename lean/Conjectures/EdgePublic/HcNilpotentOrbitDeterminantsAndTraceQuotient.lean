import Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient.Central
import Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient.Chart
import Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient.Bound
import Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient.Proper
import Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient.Descent

theorem Conjectures.EdgePublic.HcNilpotentOrbitDeterminantsAndTraceQuotient : (by
  classical
  exact (∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (p a : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    let J : M := fun i j => if j.val = i.val + 1 then 1 else 0
    let Ad := fun (g : Mˣ) (X : M) => (g : M) * X * ((g⁻¹ : Mˣ) : M)
    let O := Set.range (fun g : Mˣ => Ad g J)
    let P := (powMonoidHom (α := Fˣ) a).range
    let Q := Fˣ ⧸ P
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace F E]
      (j : M →L[F] E), Function.Surjective j →
      j.ker = Submodule.span F ({(1 : M)} : Set M) →
    (∀ g : Mˣ, (g : M) * J = J * (g : M) ↔
       (∃ c : Fin a → F, (∀ i, i.val = 0 → c i ≠ 0) ∧
        (g : M) = ∑ i, c i • J ^ i.val ∧
        ∀ i, i.val = 0 → (Matrix.GeneralLinearGroup.det g : F) = (c i) ^ a)) ∧
    (∀ X : O, ∃ U : Set O, IsOpen U ∧ X ∈ U ∧
      ∃ s : U → Mˣ, Continuous s ∧ ∀ Y : U, Ad (s Y) J = Y.val.val) ∧
    (∃ δ : O → Q, Continuous δ ∧
      (∀ g : Mˣ, δ ⟨Ad g J, ⟨g, rfl⟩⟩ =
        QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) ∧
      (∀ b : Fˣ, ∃ d : Mˣ,
        (∀ i j, (d : M) i j =
          if i = j then (b : F) ^ (2 * (a - 1 - i.val)) else 0) ∧
        Ad d J = (b : F) ^ 2 • J ∧
        Matrix.GeneralLinearGroup.det d = b ^ (a * (a - 1))) ∧
      ∀ (b : Fˣ) (X : O), ∃ h : (b : F) ^ 2 • X.val ∈ O,
        δ ⟨(b : F) ^ 2 • X.val, h⟩ = δ X) ∧
    (let nj := fun X : {X : M // IsNilpotent X} => j X.val;
      Function.Injective nj ∧ Topology.IsClosedEmbedding nj ∧ IsProperMap nj ∧
      IsClosed (Set.range nj)) ∧
    (∃ s : E →L[F] M, j.comp s = ContinuousLinearMap.id F E ∧
      ∀ K : Set E, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
        ∀ X : M, IsNilpotent X → j X ∈ K →
          ∃ z : F, X = s (j X) + z • (1 : M) ∧ ‖z‖ ≤ C ∧
            Matrix.det (s (j X) + z • (1 : M)) = 0))) := by
  classical
  intro F _ _ _ p a _ _ ha hp M J Ad O P Q E _ _ j hsur hker
  have hc := NilOrb.central F p a ha hp
  have hs := NilOrb.sectional F p a ha hp
  have hb := NilOrb.bound F p a ha hp E j hsur hker
  exact ⟨hc,hs,NilOrb.descend F p a ha hp hc hs,
    NilOrb.proper F p a ha hp E j hsur hker hb,hb⟩
