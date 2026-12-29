import Conjectures.TriangleLogSaving.Wp02.Reindex
import Conjectures.TriangleLogSaving.Wp02.Geo
noncomputable section
namespace WLo
open Real MeasureTheory
open scoped Classical

open Finset

theorem clipped :
    ∃ C : ℝ, 0 < C ∧ ∀ (X x a K : ℝ) (s : Finset ℕ) (f : ℕ → ℝ) (m i l : ℕ),
      16 ≤ X → 1 ≤ log X → 1 ≤ x → 1 ≤ a → 1 ≤ K →
      |log x - log X| ≤ a → (l:ℝ)+1 ≤ a → (i:ℝ) ≤ a →
      (∀ j ∈ s, j ≤ m+i) → s ⊆ J X →
      (∀ j ∈ s, f (min j m+l+1) ≤ K*(log X+a)^2) →
      Wk (log x) (J x) f K →
      Wk (log X) s (fun j => f (min j m+l+1)) (C*K*a^4) := by
  obtain ⟨C,hC,h⟩ := reindex
  refine ⟨C+44,by positivity,?_⟩
  intro X x a K s f m i l hx hL hx' ha hK he hl hi hj hs hb hw
  let u := s.filter (fun j => j ≤ m)
  let v := s.filter (fun j => m < j)
  have hp := h X x a K u f (fun j => j+l+1) hx hx' ha hK he
    (by
      intro j _
      push_cast
      rw [show (j:ℝ)+l+1-j = l+1 by ring,abs_of_nonneg (by positivity)]
      exact hl)
    (fun _ _ _ _ h' => by dsimp at h'; omega)
    (fun _ hy => hs (mem_filter.mp hy).1)
    (by
      intro j hju
      obtain ⟨hjs,hjm⟩ := mem_filter.mp hju
      simpa only [min_eq_left hjm] using hb j hjs)
    (fun _ => hw)
  intro t ht
  let bad := v.filter fun j => t < f (min j m+l+1)
  have hb' : (bad.card:ℝ) ≤ 44*K*a^4 * D (log X) t := by
    by_cases hv : bad.Nonempty
    · obtain ⟨j,hj'⟩ := hv
      obtain ⟨hmem,hhi⟩ := mem_filter.mp hj'
      have hv' := ri_pay hL ha hK ht (hhi.le.trans (hb _ (mem_filter.mp hmem).1))
      have hin : bad ⊆ Ioc m (m+i) := by
        intro k hk
        obtain ⟨hks,hkm⟩ := mem_filter.mp (mem_filter.mp hk).1
        exact mem_Ioc.mpr ⟨hkm,hj k hks⟩
      have hc : bad.card ≤ i := by simpa using card_le_card hin
      exact (Nat.cast_le.mpr hc).trans (hi.trans ((by linarith : a ≤ 22*a).trans hv'))
    · rw [not_nonempty_iff_eq_empty.mp hv, card_empty, Nat.cast_zero]
      have : 0 < K := by linarith
      exact mul_nonneg (by positivity) (Dnn (by linarith) ht)
  have hh : s.filter (fun j => t < f (min j m+l+1)) ⊆
      u.filter (fun j => t < f (j+l+1)) ∪ bad := by
    intro j hjs
    obtain ⟨hjs,htj⟩ := mem_filter.mp hjs
    rcases le_or_gt j m with hm|hm
    · exact mem_union.mpr (.inl <| mem_filter.mpr ⟨mem_filter.mpr ⟨hjs,hm⟩,by
        simpa only [min_eq_left hm] using htj⟩)
    · exact mem_union.mpr (.inr <| mem_filter.mpr ⟨mem_filter.mpr ⟨hjs,hm⟩,htj⟩)
  have hz : count s (fun j => f (min j m+l+1)) t ≤ count u (fun j => f (j+l+1)) t + bad.card := by
    unfold count
    exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
  exact (hz.trans (add_le_add (hp t ht) hb')).trans_eq (by ring)

end WLo
