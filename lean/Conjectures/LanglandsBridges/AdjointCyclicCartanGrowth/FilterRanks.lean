import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Quadrics
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Membership
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.DefMembership
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.FilteredRank
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Leading

noncomputable section
open scoped Classical
namespace ACG

variable {A X K : Type} [Field K] {n : ℕ} {f : List A → K}

private theorem layer_cost_rotate (b : A → ℕ) (w : List A) (i : ℕ) :
    costW b (w.rotate i) = costW b w := ((w.rotate_perm i).map b).sum_eq

private theorem layer_deg (b : A → ℕ) (d : ℕ) (hf : deg n f) :
    deg n (fun w => if costW b w = d then f w else 0) := by
  intro w hw
  exact hf w (fun h => hw (by simp [h]))

private theorem layer_sing (b : A → ℕ) (d : ℕ) (hf : sing n f) :
    sing n (fun w => if costW b w = d then f w else 0) := by
  intro w
  simp only [layer_cost_rotate]
  split
  · exact hf w
  · exact (mul_zero _).symm

private theorem layer_cycsum (b : A → ℕ) (d : ℕ) (hf : cycsum K n f) :
    cycsum K n (fun w => if costW b w = d then f w else 0) := by
  intro w hw
  by_cases h : costW b w = d
  · simpa only [layer_cost_rotate, h, ite_true] using hf w hw
  · simp only [layer_cost_rotate, ite_eq_right h, mul_zero, Finset.sum_const_zero]

private theorem layer_tail [Fintype A] [DecidableEq A]
    {N : A → A → Prop} {b : A → ℕ} {q : A → X → K} (hb : BasisOK N b q)
    (hf : ∀ x, good q (fun w => f (x :: w))) (d : ℕ)
    (hz : ∀ w, costW b w < d → f w = 0) :
    tail N (fun w => if costW b w = d then f w else 0) := by
  intro x
  have hc (w : List A) : costW b (x :: w) = b x + costW b w := rfl
  by_cases hx : b x ≤ d
  · have he (w : List A) : costW b (x :: w) = d ↔ costW b w = d - b x := by
      rw [hc]
      omega
    simp only [he]
    apply leading_graph hb (hf x) (d - b x)
    intro w hw
    exact hz (x :: w) (by rw [hc]; omega)
  · have he (w : List A) : costW b (x :: w) ≠ d := by rw [hc]; omega
    simp only [he, ite_false]
    exact fun _ _ _ _ _ => zero_add _

theorem filter_ranks {A X K : Type} [Fintype A] [DecidableEq A] [Field K]
    {N : A → A → Prop} {b : A → ℕ} {q : A → X → K} (hb : BasisOK N b q) (n : ℕ) :
    Module.finrank K (DefTrace q n) ≤ Module.finrank K (GraphTrace K N n) ∧
    Module.finrank K (DefCocycle q n) ≤ Module.finrank K (Cocycle K N n) := by
  constructor
  · apply filtered_le (costW b)
    intro f hf d hz
    obtain ⟨hd, hg, hs⟩ := mem_defTrace.mp hf
    exact mem_graphTrace.mpr
      ⟨layer_deg b d hd, leading_graph hb hg d hz, layer_sing b d hs⟩
  · apply filtered_le (costW b)
    intro f hf d hz
    obtain ⟨hd, hg, hc⟩ := mem_defCocycle.mp hf
    exact mem_cocycle.mpr
      ⟨layer_deg b d hd, layer_tail hb hg d hz, layer_cycsum b d hc⟩

end ACG
