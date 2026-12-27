import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Assembly

theorem Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko : (by
  classical
  exact
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
     ∃ D : V → V → Prop, ((∀ u v, D u v → T.Adj u v) ∧ (∀ u v, T.Adj u v → (D u v ↔ ¬ D v u))) ∧
     ∀ (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W] (A : W → W → Prop),
     (∀ x, ¬ A x x) → (∀ x y, x ≠ y → (A x y ↔ ¬ A y x)) →
     (Set.ncard {f : V → W | ∀ u v, D u v → A (f u) (f v)} : ℝ) / (Fintype.card W : ℝ)^Fintype.card V ≤ (1/2 : ℝ)^T.edgeFinset.card) := by
  intro V _ _ T _ ht
  exact Arbor.tree_of_tables Arbor.Wide.all_tables
    (Arbor.LowOE.point_of_v Arbor.LowOE.v_real) T ht
