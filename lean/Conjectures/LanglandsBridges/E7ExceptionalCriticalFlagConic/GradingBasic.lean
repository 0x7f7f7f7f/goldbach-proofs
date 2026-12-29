import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Operators

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [CommRing K] {S : Finset L} {a : L} {m n : Space K}

theorem top_zero (K : Type) [CommRing K] : top (0 : Space K) :=
  ⟨rfl, fun a _ => coord_zero a⟩

theorem top_add (hm : top m) (hn : top n) : top (m + n) := by
  constructor
  · rw [Prod.fst_add, hm.1, hn.1, zero_add]
  · intro b hb
    rw [coord_add, hm.2 b hb, hn.2 b hb, zero_add]

theorem top_smul (t : K) (hn : top n) : top (t • n) := by
  constructor
  · rw [Prod.smul_fst, hn.1, smul_zero]
  · intro b hb
    rw [coord_smul, hn.2 b hb, mul_zero]

theorem top_neg (hn : top n) : top (-n) := by
  simpa using top_smul (-1 : K) hn

theorem top_sub (hm : top m) (hn : top n) : top (m - n) := by
  rw [sub_eq_add_neg]
  exact top_add hm (top_neg hn)

theorem top_rv (K : Type) [CommRing K] (ha : out a) : top (rv K a) := by
  refine ⟨rfl, fun b hb => ?_⟩
  by_cases h : Rt b
  · rw [coord_rv _ _ h, ite_eq_right (fun he : b = a => hb (he.symm ▸ ha))]
  · exact coord_not _ h

theorem top_sum {α : Type} (s : Finset α) (g : α → Space K)
    (h : ∀ i ∈ s, top (g i)) : top (∑ i ∈ s, g i) := by
  constructor
  · rw [Prod.fst_sum]
    exact Finset.sum_eq_zero (fun i hi => (h i hi).1)
  · intro b hb
    rw [coord_sum]
    exact Finset.sum_eq_zero (fun i hi => (h i hi).2 b hb)

theorem top_rad (hS : table S) (l : L → K) : top (rad S l) :=
  top_sum S _ (fun b hb => top_smul _ (top_rv K ((hS b).mp hb)))

theorem coord_rad (hS : table S) (l : L → K) (ha : out a) : coord (rad S l) a = l a := by
  rw [rad, coord_sum, Finset.sum_eq_single a]
  · rw [coord_smul, coord_rv _ _ ha.1, ite_eq_left rfl, mul_one]
  · intro b _ hb
    rw [coord_smul, coord_rv _ _ ha.1, ite_eq_right hb.symm, mul_zero]
  · exact fun h => (h ((hS a).mpr ha)).elim

theorem top_decomp (hS : table S) (hn : top n) : n = rad S (coord n) := by
  apply space_ext
  · intro i
    rw [hn.1, (top_rad hS (coord n)).1]
  · intro b _
    by_cases hb : out b
    · exact (coord_rad hS (coord n) hb).symm
    · rw [hn.2 b hb, (top_rad hS (coord n)).2 b hb]

theorem top_levi (_ha : Rt a) (hz : a 6 = 0) (hn : top n) : top (rootOp K a n) := by
  have hna : ¬out (-a) := by simp [out, hz]
  constructor
  · funext i
    change -(coord n (-a) * (a i : K)) = 0
    rw [hn.2 _ hna, zero_mul, neg_zero]
  · intro b hb
    by_cases hr : Rt b
    · have hba : ¬out (b - a) := by
        intro h
        apply hb
        exact ⟨hr, by simpa [hz] using h.2⟩
      rw [coord_rootOp a n hr, hn.1, charge_zero, neg_zero, ite_self, hn.2 _ hba,
        mul_zero, zero_add]
    · exact coord_not _ hr

end EFC
