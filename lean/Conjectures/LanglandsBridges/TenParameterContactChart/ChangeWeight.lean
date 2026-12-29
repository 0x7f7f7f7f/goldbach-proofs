import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeBridge
import Conjectures.LanglandsBridges.TenParameterContactChart.Weighted

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Change

variable (β : Fin 120 → L) (γ : Fin 57 → L)

def wt₀ : I → ℕ := Sum.elim
  (Fin.addCases (m := 8) (n := 120) (motive := fun _ => ℕ) (fun _ => 1)
    (fun i => ht (β i) + 1))
  (fun i => ht (γ i))

theorem wt₀_cartan (i : Fin 8) : wt₀ β γ (.inl (Fin.castAdd 120 i)) = 1 := by
  simp [wt₀]

theorem wt₀_beta (i : Fin 120) : wt₀ β γ (.inl (Fin.natAdd 8 i)) = ht (β i) + 1 := by
  simp [wt₀]

theorem wt₀_gamma (i : Fin 57) : wt₀ β γ (.inr i) = ht (γ i) := rfl

theorem wt₀_eq (wt : I → ℕ)
    (hd : ∀ i : Fin 8, wt (.inl (Fin.castAdd 120 i)) = 1)
    (hb : ∀ i : Fin 120, wt (.inl (Fin.natAdd 8 i)) = ht (β i) + 1)
    (hv : ∀ i, wt (.inr i) = ht (γ i)) : wt = wt₀ β γ := by
  funext i
  rcases i with i | i
  · refine Fin.addCases (m := 8) (n := 120) ?_ ?_ i
    · intro j
      rw [hd, wt₀_cartan]
    · intro j
      rw [hb, wt₀_beta]
  · exact hv i

theorem wt₀_pos (hγ : ∀ i, pos (γ i) ∧ 0 < γ i 7) (i : I) : 0 < wt₀ β γ i := by
  rcases i with i | i
  · refine Fin.addCases (m := 8) (n := 120) ?_ ?_ i
    · intro j
      rw [wt₀_cartan]
      decide
    · intro j
      rw [wt₀_beta]
      exact Nat.succ_pos _
  · rw [wt₀_gamma, ht, Int.pos_iff_toNat_pos.symm]
    exact Finset.sum_pos' (fun j _ => (hγ i).1.2 j) ⟨7, Finset.mem_univ _, (hγ i).2⟩

theorem ht_cast {a : L} (ha : pos a) : (ht a : ℤ) = EIC.ht a :=
  Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => ha.2 i)

theorem ht_theta : EIC.ht θ = 29 := by decide +kernel

theorem ht_simple (i : Fin 8) : EIC.ht (e i) = 1 := by simp [EIC.ht, e]

end TC.Change
