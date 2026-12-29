import Conjectures.TriangleLogSaving.Hd04.RFBound

open Finset
noncomputable section
namespace HD04.Rect

variable {ι α : Type}

private theorem pairing (q : Rect ι) (E : Finset α) (f : α → ℝ)
    (g : α → ι → ℝ) (F : ι → ℝ)
    (h : ∀ i ∈ q.pts, (∑ e ∈ E, g e i * f e) = F i) :
    (∑ e ∈ E, q.diff (g e) * f e) = q.diff F := by
  simp only [diff, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [h q.a (mem_pts.mpr (.inl rfl)), h q.b (mem_pts.mpr (.inr (.inl rfl))),
    h q.c (mem_pts.mpr (.inr (.inr (.inl rfl)))),
    h q.e (mem_pts.mpr (.inr (.inr (.inr rfl))))]

private theorem double_pairing (q : Rect ι) (r : ι → Rect α) (E : Finset α)
    (f : α → ℝ) (hp : ∀ i ∈ q.pts, (r i).In E) :
    (∑ e ∈ E, q.diff (fun i => (r i).diff (delta e)) * f e) =
      q.diff (fun i => (r i).diff f) := by
  classical
  refine pairing q E f (fun e i => (r i).diff (delta e)) (fun i => (r i).diff f) ?_
  intro i hi
  refine pairing (r i) E f delta f ?_
  intro j hj
  have hje : j ∈ E := (hp i hi).subset hj
  simp [delta, ite_mul, hje]

/-- Orient every double difference to contribute positively to the target,
while annihilating all tests with vanishing double differences. -/
theorem flow (Q : Finset (Rect ι)) (r : ι → Rect α) (E : Finset α) (v : α → ℝ)
    (hsep : Sep Q) (hp : ∀ q ∈ Q, ∀ i ∈ q.pts, (r i).In E)
    (hinj : ∀ q ∈ Q, ∀ a ∈ q.pts, ∀ q' ∈ Q, ∀ b ∈ q'.pts,
      ((r a).a = (r b).a ∨ (r a).b = (r b).b ∨ (r a).c = (r b).c ∨ (r a).e = (r b).e) →
        a = b)
    (hv : ∀ q ∈ Q, 1 ≤ |q.diff (fun i => (r i).diff v)|) :
    ∃ x : α → ℝ, (∀ e ∈ E, |x e| ≤ 16) ∧
      (∀ f : α → ℝ, (∀ q ∈ Q, q.diff (fun i => (r i).diff f) = 0) →
        (∑ e ∈ E, x e * f e) = 0) ∧ (Q.card:ℝ) ≤ ∑ e ∈ E, x e * v e := by
  let σ (q : Rect ι) := if 0 ≤ q.diff (fun i => (r i).diff v) then (1:ℝ) else -1
  have hσ (q : Rect ι) : |σ q| ≤ 1 := by
    unfold σ
    split <;> norm_num
  let x (e : α) := ∑ q ∈ Q, σ q * q.diff (fun i => (r i).diff (delta e))
  have paired (f : α → ℝ) :
      (∑ e ∈ E, x e * f e) = ∑ q ∈ Q, σ q * q.diff (fun i => (r i).diff f) := by
    simp only [x, Finset.sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun q hq => ?_)
    simp only [mul_assoc, ← Finset.mul_sum, double_pairing q r E f (hp q hq)]
  refine ⟨x, fun e _ => contribution_bound hsep hinj σ hσ e, ?_, ?_⟩
  · intro f hf
    rw [paired]
    exact sum_eq_zero (fun q hq => by rw [hf q hq, mul_zero])
  · rw [paired]
    calc
      (Q.card:ℝ) = ∑ _q ∈ Q, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun q hq => ?_
        refine (hv q hq).trans_eq ?_
        unfold σ
        split
        · next h => rw [abs_of_nonneg h, one_mul]
        · next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]

end HD04.Rect
