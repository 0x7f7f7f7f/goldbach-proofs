import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Sections
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Small

noncomputable section
namespace ERL
namespace Saturation

variable {k : Type} [Field k]

private theorem lattice (d : ℕ) (v : L → F k) :
    InLat (mu d) v ↔
      bounded ⟨d % 3, by omega⟩ (-2 * ((d / 3 : ℕ) : ℤ)) (v ∘ key) := by
  constructor
  · intro h i
    rw [shifts_eq, Function.comp_apply, ← sub_eq_add_neg, ← mu_ip d (outside i)]
    exact h _ (outside i)
  · intro h b hb
    obtain ⟨i, rfl⟩ := cover hb
    have hi := h i
    rw [shifts_eq, Function.comp_apply, ← sub_eq_add_neg] at hi
    rw [mu_ip d (outside i)]
    exact hi

private theorem section_exists {c : F k} (hc : Exact 1 c)
    (r : Fin 3) (q : ℤ) (n : J → F k) (h : bounded r q (mat c n)) :
    ∃ v, bounded r q v ∧ mat c v = mat c n := by
  fin_cases r
  · exact ⟨_, bound0 hc q _ h, image0 hc.ne n⟩
  · exact ⟨_, bound1 hc q _ h, image1 hc.ne n⟩
  · exact ⟨_, bound2 hc q _ h, image2 hc.ne n⟩

end Saturation

open Saturation in
theorem saturated {k : Type} [Field k] (d : ℕ) {c : O k} (hc : PowerSeries.order c = 1)
    (n : L → F k) (hn : InLat (mu d) (drift (inc k c) n)) :
    ∃ v : L → F k, InLat (mu d) v ∧
      ∀ b, out b → drift (inc k c) v b = drift (inc k c) n b := by
  rw [lattice, drift_mat] at hn
  obtain ⟨w, hw, he⟩ := section_exists (exact_order_one hc) _ _ _ hn
  refine ⟨Function.extend key w 0, ?_, ?_⟩
  · rwa [lattice, Function.extend_comp inject]
  · intro b hb
    obtain ⟨i, rfl⟩ := cover hb
    have heq : drift (inc k c) (Function.extend key w 0) ∘ key =
        drift (inc k c) n ∘ key := by
      rw [drift_mat, Function.extend_comp inject, he, drift_mat]
    exact congrFun heq i

end ERL
