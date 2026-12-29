import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Chart
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Scaling

noncomputable section
open scoped Classical
namespace ECO

-- Restrict the linear map to the coordinate hyperplane before taking a left inverse.
private theorem inverse_on_slice {I J k : Type} [Fintype I] [Fintype J] [Field k]
    (A : Matrix J I k) (q : I)
    (h : ∀ x : I → k, x q = 0 → (∀ j, ∑ i, A j i * x i = 0) → x = 0) :
    ∃ P : I → J → k, ∀ x : I → k, x q = 0 →
      ∀ i, ∑ j, P i j * (∑ l, A j l * x l) = x i := by
  let V := LinearMap.ker (LinearMap.proj q : (I → k) →ₗ[k] k)
  let T := A.mulVecLin.domRestrict V
  have hT : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply Subtype.ext
    exact h v.val v.property (congrFun (LinearMap.mem_ker.mp hv))
  obtain ⟨U, hU⟩ := T.exists_leftInverse_of_injective hT
  let L := V.subtype.comp U
  refine ⟨LinearMap.toMatrix' L, ?_⟩
  intro x hx i
  change (LinearMap.toMatrix' L).mulVec (A.mulVec x) i = x i
  rw [LinearMap.toMatrix'_mulVec]
  have hi : U (T ⟨x, hx⟩) = ⟨x, hx⟩ := DFunLike.congr_fun hU _
  exact congrArg (fun v : V => v.val i) hi

variable {p r n : ℕ}

theorem get_project {a : Fin n → Vec r} {k : Type} [Field k] {q : Fin n}
    (ha : Good p a) (hr : RankOK a p k q) : ∃ P : Fin n → Slot r n → k, Project a p q P := by
  obtain ⟨P, hP⟩ := inverse_on_slice (Matrix.of fun j i => tangent a k p i j) q hr
  refine ⟨fun i j => if wt a i = ow a j then P i j else 0,
    fun _ _ h => ite_eq_right h, ?_⟩
  intro x hx i _
  let y : Fin n → k := fun l => if wt a i = wt a l then x l else 0
  have hy : y q = 0 := by simp [y, hx]
  have hyi : y i = x i := by simp [y]
  refine Eq.trans ?_ ((hP y hy i).trans hyi)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.of_apply]
  by_cases hl : wt a l = ow a j
  · by_cases hj : wt a i = ow a j <;> simp [y, hl, hj]
  · rw [tangent_support ha k l j hl, zero_mul, zero_mul, mul_zero, mul_zero]

end ECO
