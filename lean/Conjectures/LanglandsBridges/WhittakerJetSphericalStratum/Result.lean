import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Stratum

noncomputable section
open scoped Classical
namespace WJS.Data

theorem result (D : Data) {k : Type} [Field k] [Infinite k] (law : D.Jacobi)
    (l : D.H → ℤ) (M : ℕ) (hl : l ≠ 0) (hp : ∀ q, 0 ≤ D.deg l (D.e q))
    (hm : ∀ i, D.deg l (D.a i) ≤ (M : ℤ)) (he : ∃ i, D.deg l (D.a i) = (M : ℤ))
    (A : D.J → PowerSeries k)
    (hA : ∀ j, PowerSeries.coeff 0 (A j) ≠ 0 ↔ D.ht (D.root j) = 1) :
    let X := D.stratum l A M
    let dim := fun n => Module.finrank k ↥(Submodule.span k (D.K l A n))
    let v := M-1
    let Y := (fun x => drop x v) '' X
    2 ≤ M ∧ (X.Nonempty →
      (∀ x ∈ X, D.firstZero x) ∧
      ClosedSet X ∧ ClosedSet Y ∧
      (∃ f : D.I → MvPolynomial (Grid M D.I) k, ∀ y ∈ Y, ∀ u : D.I → k,
        put y v u ∈ X ↔ (fun i => u i - MvPolynomial.eval y (f i)) ∈ D.K l A v) ∧
      1 ≤ dim v ∧ (↑(dim v : ENat) : WithBot ENat) ≤ dimension X ∧
      dimension X ≤ (↑((∑ j ∈ Finset.Ico 1 M, dim j : ℕ) : ENat) : WithBot ENat)) := by
  intro X dim v Y
  have hM := D.two_le l hl M hp hm
  refine ⟨hM,fun hx => ⟨fun _ h => D.first l A law hM hp hA h,?_⟩⟩
  have ht : X = tower (D.block l A) (D.rhs l A M) := D.is_tower l A law hM hp hm hA
  have hd : dim = fun n => nullity (D.block l A n) := funext (D.rank_eq l A)
  have hY : Y = Tower.base (D.block l A) (D.rhs l A M) := by
    dsimp only [Y]
    rw [ht]
    rfl
  rw [ht] at hx
  rw [hY,ht,hd,D.K_eq l A v]
  exact ⟨Tower.closed _ (D.regular_rhs l A M), Tower.closed_base _ hM (D.regular_rhs l A M),
    Tower.translate _ hM (D.regular_rhs l A M), D.terminal l A hM he hA,
    Tower.lower _ hM hx, Tower.upper _ (D.regular_rhs l A M)⟩

end WJS.Data
