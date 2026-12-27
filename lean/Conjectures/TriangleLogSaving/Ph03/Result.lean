import Mathlib
import Conjectures.TriangleLogSaving.Ph03.Count
import Conjectures.TriangleLogSaving.Pb04.SwResult
import Conjectures.TriangleLogSaving.Ow05.Choose

namespace F.SixProbe
open Finset

theorem runs (m : ℕ) {j : ℕ} (hj : j < 2) :
    lin (paint m) (fun x => (z j x : ℝ)) = (coeff m j : ℝ) := by
  have hc : (coeff m j : ℝ) = ∑ x ∈ D,
      if m.testBit x then -(z j x : ℝ) else z j x := by
    rw [coeff_eq m (by omega)]
    push_cast
    rfl
  rw [hc]
  apply sum_congr rfl
  intro x hx
  simp only [paint,mem_filter,hx,true_and]

theorem alive (m : ℕ) {j : ℕ} (hj : j < 2) (hn : coeff m j ≠ 0) :
    Nine.live (paint m) := by
  refine ⟨fun x => (z j x : ℝ),?_,?_⟩
  · intro C hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    have hax := good_axis (show j < 28 by omega)
    have lb := dim_data.2.1 j hax hj
    have ub : i < 175 := mem_range.mp (mem_sdiff.mp hi).1
    have z0 := table.2 i hi j hax (by omega)
    change lin (paint (code i)) _ = 0
    rw [runs (code i) hj,z0,Int.cast_zero]
  rw [runs m hj]
  exact_mod_cast hn


theorem active {C : Finset ℕ} {i : ℕ} (hx : Axis C i) (h : slot i = 18) :
    Nine.live C := by
  have hw := checked i hx.1
  simp only [check,Bool.and_eq_true,if_pos h] at hw
  have he : Nine.live (paint (extra i)) := by
    have t : byteAt (scan (extra i)) 0 ≠ mid ∨ byteAt (scan (extra i)) 1 ≠ mid := by
      simpa [witness] using hw.2
    rcases t with t|t
    · apply alive _ (j := 0) (by decide)
      unfold coeff
      omega
    apply alive _ (j := 1) (by decide)
    unfold coeff
    omega
  obtain ⟨d,hd,hn⟩ := he
  exact ⟨d,hd,fun hh => hn ((flip_at hx d).mp hh)⟩

open scoped Classical

theorem lower : ∀ H ∈ (E.powersetCard 15).filter Nine.admiss, 6 ≤ (Nine.act H).card := by
  intro H h
  obtain ⟨hE,hG⟩ := mem_filter.mp h
  have had : F.admissible H :=
    ⟨fun C hc => ⟨(mem_filter.mp (hG.1 hc)).2.1,(mem_filter.mp (hG.1 hc)).2.2.1⟩,hG.2⟩
  obtain ⟨a,ha⟩ := Cup.encode had
  have rd := Cup.prep had ha
  have sz := (card_image_of_injOn ha.1).trans (mem_powersetCard.mp hE).2
  refine (bound (H.image a) sz rd (six ha had.2.2.2 rd)).trans ?_
  refine le_trans (b := ((Nine.act H).image a).card) (card_le_card ?_) card_image_le
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hC,active (ha.2 _ hC) ht⟩)

theorem attain : ∃ H ∈ (E.powersetCard 15).filter Nine.admiss, (Nine.act H).card = 6 := by
  obtain ⟨_,he,hc⟩ := F.Switch.conclusion
  have hn : (F.Switch.adj.filter fun H => (Nine.act H).card ≠ 7).Nonempty := by
    rw [he]
    exact insert_nonempty _ _
  obtain ⟨H,ht⟩ := hn
  obtain ⟨ha,hne⟩ := mem_filter.mp ht
  exact ⟨H,(mem_filter.mp ha).1,(hc H ha).resolve_right hne⟩

end F.SixProbe
