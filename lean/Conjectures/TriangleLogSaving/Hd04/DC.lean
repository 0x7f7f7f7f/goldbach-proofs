import Conjectures.TriangleLogSaving.Hd04.DCLocal
import Conjectures.TriangleLogSaving.Hd04.DCBound

open Finset Filter Real

namespace HD04.DC

theorem clean (A : ℝ) (ha : 0 < A) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ Y : ℕ in atTop,
      ∀ (d : ℕ) (D : Finset ℕ) (S : Finset (ℕ × ℕ)),
      2*Y^125 ≤ d → Thin Y d D →
      (∀ x ∈ S, 0 < x.1 ∧ x.1 ≤ 2*Y^2000 ∧ 0 < x.2 ∧ x.2 ≤ 2*Y^2000 ∧
        (∃ t ∈ D, t ∣ x.1) ∧ (∃ s ∈ D, s ∣ x.2)) →
      A*(Y:ℝ)^4000 ≤ (S.card:ℝ)*(log Y)^2 →
      ∃ T : Finset (ℕ × ℕ), T ⊆ S ∧
        (A/2)*(Y:ℝ)^4000 ≤ (T.card:ℝ)*(log Y)^2 ∧
        ∀ x ∈ T, Nat.gcd x.1 x.2 ≤ H ∧
          ∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ x.1 ∧ ¬p ∣ x.2 := by
  have hc : 0 < A/4096 := by positivity
  obtain ⟨H,hH,hu⟩ := ((eventually_ge_atTop (1:ℕ)).and (inv_eventually _ hc)).exists
  refine ⟨H,hH,?_⟩
  filter_upwards [band_small _ hc] with R hr
  filter_upwards [inv_eventually _ hc, thin_mass, eventually_ge_atTop (2:ℕ),
    eventually_gt_atTop (4*R)] with Y hy' hw hy hR
  intro d D S hd hD hs hl
  let F := bad (2*Y^2000) H R D
  refine ⟨S \ F,sdiff_subset,?_,?_⟩
  · have hbad : (F.card:ℝ)*(log Y)^2 ≤ (A/2)*(Y:ℝ)^4000 :=
      total_bound ha hH hy hu hr hy' hd hD (hw d D hd hD)
    have hsub : S ⊆ (S \ F) ∪ F := by
      intro x hx
      by_cases h : x ∈ F
      · exact mem_union.mpr (Or.inr h)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,h⟩))
    have hle := (Nat.cast_le.mpr (card_le_card hsub)).trans (card_union_bound _ _)
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (log Y))
    linarith only [hbad,hmul,hl]
  · intro x hx
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    obtain ⟨u1,u2,v1,v2,ut,vs⟩ := hs x hx'
    have hpr : ∀ t ∈ D, t.Prime ∧ 4*R < t := fun t ht =>
      ⟨(hD.shape t ht).2.2,hR.trans_le (thin_size hy hd hD t ht)⟩
    exact outside_bad hpr u1 u2 v1 v2 ut vs hn

end HD04.DC
