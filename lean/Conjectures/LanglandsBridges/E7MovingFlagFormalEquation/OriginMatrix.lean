import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Moving

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K] {B : Matrix U U K} {q : (J → K) → K}

private theorem axis_quad {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι K) (i : ι) :
    quad C (Pi.single i 1) = C i i := by
  simp [quad, Pi.single_apply, mul_ite]

private theorem axes_quad {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι K) (i j : ι) :
    quad C (Pi.single i 1 + Pi.single j 1) = C i i + C i j + (C j i + C j j) := by
  simp [quad, Pi.single_apply, mul_add, mul_ite, Finset.sum_add_distrib]
  ring

private theorem xy_origin [CharP K 3] (hs : B.transpose = B)
    (hq : ∀ v : U → K, quad B v = mixed v + q (right v)) (i j : J) :
    B (.inl i) (.inr j) = if i = j then -1 else 0 := by
  have hq0 : q 0 = 0 := by simpa [quad, mixed, show right (0 : U → K) = 0 from rfl] using (hq 0).symm
  have hi := hq (Pi.single (.inl i) 1)
  have hj := hq (Pi.single (.inr j) 1)
  have hij := hq (Pi.single (.inl i) 1 + Pi.single (.inr j) 1)
  rw [axis_quad] at hi hj
  rw [axes_quad] at hij
  have h₁ : right (Pi.single (.inl i) (1 : K)) = 0 := by
    funext z
    simp [right]
  have h₂ : right (Pi.single (.inl i) (1 : K) + Pi.single (.inr j) 1) =
      right (Pi.single (.inr j) (1 : K)) := by
    funext z
    simp [right, Pi.single_apply]
  rw [h₁, hq0] at hi
  rw [h₂] at hij
  simp [mixed, Pi.single_apply, mul_ite] at hi hj hij
  have hsymm : B (.inr j) (.inl i) = B (.inl i) (.inr j) :=
    congrArg (fun M : Matrix U U K => M (.inl i) (.inr j)) hs
  rw [hi, hj, hsymm] at hij
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [show (if i = j then (-1 : K) else 0) = -(if j = i then 1 else 0) by
    split
    next h => simp [h]
    next h => simp [Ne.symm h]]
  linear_combination B (.inl i) (.inr j) * h3 - hij

private theorem right_quad (hq : ∀ v : U → K, quad B v = mixed v + q (right v)) (y : J → K) :
    q y = ∑ i : J, ∑ j : J, B (.inr i) (.inr j) * y i * y j := by
  simpa [quad, mixed, Fintype.sum_sum_type, show right (Sum.elim 0 y) = y from rfl] using
    (hq (Sum.elim 0 y)).symm

theorem origin_matrix {K : Type} [Field K] [CharP K 3] {B : Matrix U U K}
    (hs : B.transpose = B)
    (hp : ∃ q : (J → K) → K, ∀ v : U → K, quad B v = mixed v + q (right v)) :
    (∀ i j : J, B (.inl i) (.inr j) = if i = j then -1 else 0) ∧
    ∃ M : Matrix U U K, IsUnit M.det ∧ ∀ v : U → K, quad B v = mixed (M.mulVec v) := by
  obtain ⟨q,hq⟩ := hp
  let C : Matrix J J K := B.submatrix Sum.inr Sum.inr
  refine ⟨xy_origin hs hq, Matrix.fromBlocks 1 C 0 1, ?_, ?_⟩
  · simp
  intro v
  rw [hq, right_quad hq, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    Matrix.one_mulVec, zero_add]
  simp only [mixed, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_right_comm _ _ _

end EMF
