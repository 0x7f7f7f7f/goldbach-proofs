import Conjectures.LanglandsBridges.TenParameterContactChart.NormalSolution
import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeHom
import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeNormal
import Conjectures.LanglandsBridges.TenParameterContactChart.TailHessian
import Conjectures.LanglandsBridges.TenParameterContactChart.CriticalSection

noncomputable section
open scoped Classical
namespace TC
open Change Calc

theorem canonical (R : Type) [CommRing R] (hR : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R)) :
    Normal (wt₀ β₀ γ₀) (potential (R := R) β₀ γ₀) := by
  have hc (j : Fin 10) : wt₀ β₀ γ₀ (.inl (c₀ j)) + 6 * a j + 10 * b j = 30 := by
    rw [c₀_eq,wt₀_beta]
    exact c₀_degree j
  exact normal_solution R hR (wt₀ β₀ γ₀) (wt₀_pos β₀ γ₀ γ₀_pos)
    γ₀_height_x γ₀_height_y (potential β₀ γ₀)
    (potential_hom β₀ γ₀ β₀_pos (fun i => (γ₀_pos i).1)) (hessian_unit R hR)
    c₀ c₀_injective hc (Calc.section_exists R)

theorem all_orders (R : Type) [CommRing R] (hR : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R))
    (β : Fin 120 → L) (γ : Fin 57 → L) (wt : I → ℕ)
    (hrβ : Set.range β = {a | pos a}) (hrγ : Set.range γ = {a | pos a ∧ 0 < a 7})
    (hd : ∀ i : Fin 8, wt (.inl (Fin.castAdd 120 i)) = 1)
    (hb : ∀ i : Fin 120, wt (.inl (Fin.natAdd 8 i)) = ht (β i) + 1)
    (hv : ∀ i, wt (.inr i) = ht (γ i)) :
    Normal wt (potential (R := R) β γ) := by
  rw [wt₀_eq β γ wt hd hb hv]
  exact normal_order hR β β₀ γ γ₀ hrβ hrγ β₀_injective β₀_pos γ₀_injective γ₀_pos γ₀_last
    (canonical R hR)

end TC
