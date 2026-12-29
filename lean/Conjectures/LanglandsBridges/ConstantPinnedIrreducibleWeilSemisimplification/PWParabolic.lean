import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWEigenbasis
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWLowest

/-! A positive commutator weight contradicts nondegeneracy of the trace
pairing once the whole group preserves the weight filtration. -/

noncomputable section
namespace PW
open UPEC (Mat Vec matRep)

namespace Fil
open Module (Basis)
variable {k G : Type} [Field k] [Group G] {n : ℕ}

theorem tangent_preserves (b : Basis (Fin n) k (Vec k n))
    (ρ : Representation k G (Vec k n)) (K : Subgroup G)
    (r : Fin n → ℚ)
    (hρ : ∀ g, ∀ i j, r i < r j → LinearMap.toMatrix b b (ρ g) i j = 0)
    (y : Module.End k (Vec k n)) (hy : y ∈ tangent ρ K) :
    ∀ i j, r i < r j → LinearMap.toMatrix b b y i j = 0 := by
  classical
  intro i j hij
  let S := UPEC.closedSubspace k {v : Vec k n | ∀ l, r l < r j → b.repr v l = 0}
    (by simp)
    (fun {_ _} hu hv l hl => by simp [hu l hl, hv l hl])
    (fun c {_} hu l hl => by simp [hu l hl])
  have hb : b j ∈ S := by
    intro l hl
    have h : l ≠ j := fun h => hl.ne (congrArg r h)
    simp [h]
  have hs (g : K) (v : Vec k n) (hv : v ∈ S) : (ρ.comp K.subtype) g v ∈ S := by
    intro l hl
    change b.repr (ρ g v) l = 0
    rw [← congrFun (LinearMap.toMatrix_mulVec_repr b b (ρ g) v) l]
    change (∑ t : Fin n, LinearMap.toMatrix b b (ρ g) l t * b.repr v t) = 0
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : r t < r j
    · exact mul_eq_zero_of_right _ (hv t ht)
    · exact mul_eq_zero_of_left (hρ g l t (hl.trans_le (le_of_not_gt ht))) _
  obtain ⟨X, rfl⟩ := UPEC.mem_tangSpace.mp hy
  rw [LinearMap.toMatrix_apply]
  exact X.stable (ρ.comp K.subtype) S hs hb i hij

theorem trace_zero [CharZero k] (b : Basis (Fin n) k (Vec k n)) (D : Module.End k (Vec k n))
    (μ : Fin n → k) (hd : LinearMap.toMatrix b b D = Matrix.diagonal μ)
    (f : k →ₗ[ℚ] ℚ) (x y : Module.End k (Vec k n))
    (hx : ∃ a : k, 0 < f a ∧ D*x-x*D=a • x)
    (hy : ∀ i j, f (μ i) < f (μ j) → LinearMap.toMatrix b b y i j = 0) :
    LinearMap.trace k (Vec k n) (x*y) = 0 := by
  obtain ⟨a, ha, h⟩ := hx
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hne : LinearMap.toMatrix b b x i j = 0
  · rw [hne, zero_mul]
  · have he := coord b D x μ hd a h i j hne
    rw [← he, map_sub, sub_pos] at ha
    rw [hy j i ha, mul_zero]

end Fil

theorem parabolic_false {k G : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group G] {n : ℕ} (A : G →* Mat k n) (K Y : Subgroup G)
    (hK : ∀ x : Mat k n, (∀ p, van A (K : Set G) p → ev p x = 0) → ∃ g ∈ K, A g = x)
    (hpar : ∀ P w, co A K P w → (∀ g ∈ Y, par A P w g) → ∀ g : G, par A P w g)
    (U : Submodule k (Module.End k (Vec k n))) (D : Module.End k (Vec k n))
    (f : k →ₗ[ℚ] ℚ)
    (hD : D ∈ tangent (matRep A) K)
    (hdiag : (⨆ μ : k, D.eigenspace μ) = ⊤)
    (hle : U ≤ tangent (matRep A) K)
    (hnil : NilSpace U)
    (hY : ∀ g ∈ Y, matRep A g * D * matRep A g⁻¹ - D ∈ U)
    (hU : U ≤ Submodule.span k {x | ∃ a : k, (0 < f a ∨ a = 0) ∧ D*x-x*D=a • x})
    (hpos : ∃ x ∈ U, x ≠ 0 ∧ ∃ a : k, 0 < f a ∧ D*x-x*D=a • x)
    (htr : ∀ x ∈ tangent (matRep A) K,
      (∀ y ∈ tangent (matRep A) K, LinearMap.trace k (Vec k n) (x*y) = 0) → x = 0) :
    False := by
  obtain ⟨b, μ, he⟩ := Fil.basis_exists D hdiag
  have hd := Fil.diag_eq b D μ he
  obtain ⟨w, hco, hw⟩ := Fil.co_weights A K hK D hD b μ he f
  have hpres (g : G) (hg : g ∈ Y) : par A (Fil.cols b) w g := by
    have hinv : matRep A g⁻¹ * matRep A g = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have ht := Fil.preserve b D μ hd f _ _ hinv (hnil _ (hY g hg)) (hU (hY g hg))
    intro i j hij
    rw [Fil.change]
    exact ht i j ((hw i j).mp hij)
  have hall (g : G) (i j) (hij : f (μ i) < f (μ j)) :
      LinearMap.toMatrix b b (matRep A g) i j = 0 := by
    have h := hpar _ _ hco hpres g i j ((hw i j).mpr hij)
    rw [Fil.change] at h
    exact h
  obtain ⟨x, hx, hx0, hxpos⟩ := hpos
  apply hx0
  apply htr x (hle hx)
  intro y hy
  exact Fil.trace_zero b D μ hd f x y hxpos
    (Fil.tangent_preserves b (matRep A) K (fun i => f (μ i)) hall y hy)

end PW
