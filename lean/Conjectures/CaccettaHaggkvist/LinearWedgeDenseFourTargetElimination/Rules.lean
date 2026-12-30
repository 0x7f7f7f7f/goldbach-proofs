import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Flow
import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Cascade
import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Sub

noncomputable section
open Finset
open scoped Classical
namespace FourD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r T H K : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

private theorem hit_walk {F E : Finset V} {a : ℕ} {v y : V}
    (hf : extOut D F ⊆ row D v) (h : hit D F E a) (hy : y ∈ E) :
    ∃ t, 1 ≤ t ∧ t ≤ a ∧ walk D t v y := by
  obtain ⟨_, t, ht, z, hz, hw⟩ := mem_filter.mp (h.2 y hy).1
  have hzv : D v z := (mem_filter.mp (hf hz)).2
  have first : walk D 1 v z := by
    refine ⟨fun i => if i = 0 then v else z, rfl, by simp, ?_⟩
    intro i hi
    have : i = 0 := by omega
    simpa [this] using hzv
  exact ⟨1 + t, by omega, by omega, link first hw⟩

theorem get_rules (hs : ∀ x, ¬ D x x)
    (hc : ∀ n, 2 ≤ n → n ≤ q → ¬ cycle D n)
    (hv : validWit D M w)
    (full : ∀ F ∈ M, ∃ v ∈ F, extOut D F ⊆ row D v) :
    rules D M w T q := by
  refine ⟨?_, ?_, fun h d => cascade hv h d, ?_⟩
  · intro F hF
    obtain ⟨v, hvF, _⟩ := full F hF
    exact ⟨v, hvF⟩
  · intro F E a h
    obtain ⟨ha, _, hw⟩ := h
    have hl := (hv.1 (extOut D F) (a+1) E (by omega) hw).2.1
    rw [Nat.add_sub_cancel] at hl
    exact ⟨ha, fun x hx => mem_sdiff.mp (hl hx)⟩
  · intro F E hF hE a b ha hb
    obtain ⟨v, hvF, hf⟩ := full F hF
    obtain ⟨y, hyE, he⟩ := full E hE
    obtain ⟨i, hi, hia, hw⟩ := hit_walk hf ha hyE
    obtain ⟨j, hj, hjb, hz⟩ := hit_walk he hb hvF
    exact lt_of_lt_of_le (FourD.over hs hc (link hw hz) (by omega)) (Nat.add_le_add hia hjb)

end FourD
