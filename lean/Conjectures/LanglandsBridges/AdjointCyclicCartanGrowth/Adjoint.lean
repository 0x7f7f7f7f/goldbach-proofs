import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CyclicGrowth
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreGraph
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RepTransfer
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.ConeBasis
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.HilbertCone

noncomputable section
open scoped Classical
namespace ACG

theorem adjoint_growth (K : Type) [Field K] [CharZero K] :
    39 < rate (h K (X8 K)) ∧
    (∀ n : ℕ, 2 ≤ n → c K (X8 K) n = Module.finrank K (T K (X8 K) n)) ∧
    Est (rate (h K (X8 K))) (c K (X8 K)) := by
  obtain ⟨B,hb⟩ := cone_basis K
  let _ : FiniteDimensional K (V8 K) := Module.Finite.of_basis B
  obtain ⟨hR,N,hN⟩ := cyclic_bound growth_data hb
  rw [h_eq_numH hb]
  refine ⟨lt_of_lt_of_le (by norm_num : (39 : ℝ) < 40) hR, dual_eq (K := K) (X8 K),
    max 2 N, ?_⟩
  intro n hn
  have h2 := (le_max_left 2 N).trans hn
  rw [dual_eq (K := K) (X8 K) n h2, finrank_T B _ n h2]
  exact hN n ((le_max_right _ _).trans hn)

end ACG
