import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneBound
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Brice Pouly, https://github.com/Vulkin-prog/kloosterman-complements-lean
Apache-2.0. Ported to version 4.36.0 with explicit equality of lift phases. -/
/- KloostermanComplements.ColumnBound -/
section
/-! # Proposition 2.1 with the two coordinate ratios and the orthogonal projection -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {d r : ℕ} {σ κ h b T : ℝ} {v u : Point}

/-- The choice may even vary with the input column. -/
def Allowed (T : ℝ) (v u : Point) (t : ℝ) : Prop :=
  (T ≤ |(v.1:ℝ)| ∧ t = (u.1:ℝ) / v.1) ∨
  (T ≤ |(v.2:ℝ)| ∧ t = (u.2:ℝ) / v.2) ∨
  (T ≤ size v ∧ t = ((dot v u:ℤ):ℝ) / (dot v v:ℤ))

theorem Allowed.row {t : ℝ} (ht : 0 < T) (h : Allowed T v u t) :
    ∃ o, Observed T o v ∧ t = position o v u := by
  rcases h with ⟨hl,he⟩|⟨hl,he⟩|⟨hl,he⟩
  · exact ⟨(1,0), observe_first hl, he.trans (coordinate_position v u).1.symm⟩
  · exact ⟨(0,1), observe_second hl, he.trans (coordinate_position v u).2.symm⟩
  exact ⟨v,observe_self ht hl,he⟩

/-- The box may first be cut by any convex region. Only prescribed residues
actually arising in the sum are required to be compatible. -/
def ColumnBound (r : ℕ) (h b σ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (Y : ℝ) (d : ℕ) [NeZero d] (k D : ℤ)
    (l : Fin r → Point) (f : Fin r → ℤ → ℂ) (A : Residue d → ℂ)
    (β : Residue d → Residue d) (w : Point → Point) (t : Point → ℝ)
    (s : Finset Point),
    1 ≤ Y → (d:ℝ) ≤ Y^b → 1 ≤ |k*D| → |((k*D:ℤ):ℝ)| ≤ Y^(2-κ) →
    (∀ i, l i ≠ 0) → (∀ i, size (l i) ≤ Y^(1/12:ℝ)) →
    small f → (∀ a, ‖A a‖ ≤ 1) → Filled s → s ⊆ square (2*(Y^h*Y)) →
    (∀ v ∈ visible s, det v (w v) = D ∧ red d (w v) = β (red d v)) →
    (∀ v ∈ visible s, Allowed (Y/Y^h) v (w v) (t v)) →
    ‖∑ v ∈ visible s, A (red d v) * additive ((k:ℝ)/d*t v) * factor l f v‖ ≤ C * Y^(2-σ)

lemma columns_eq (k : ℤ) (s : Finset Point) (A : Residue d → ℂ) (l : Fin r → Point)
    (f : Fin r → ℤ → ℂ) (o g : Point → Point) (t : Point → ℝ)
    (h : ∀ v ∈ visible s, t v = position (o v) v (g v)) :
    (∑ v ∈ visible s, A (red d v) * additive ((k:ℝ)/d*t v) * factor l f v) =
    ∑ v ∈ visible s, A (red d v) * liftPhase k d (o v) v (g v) * factor l f v := by
  refine sum_congr rfl fun v hv => ?_
  rw [h v hv,liftPhase,Int.cast_natCast]

set_option maxHeartbeats 300000 in
theorem PowerBound.columns (H : PowerBound r h b σ κ) : ColumnBound r h b σ κ := by
  obtain ⟨C,hC,H⟩ := H
  refine ⟨C,hC,?_⟩
  intro Y d _ k D l f A β w t s hy hd hk hk' h₀ hu hf ha hs hS hw ht
  have hy' : 0 < Y := by linarith
  obtain ⟨g,hg,hgw⟩ := extend_rule hw
  have ex (v : Point) : ∃ o, v ∈ visible s →
      Observed (Y/Y^h) o v ∧ t v = position o v (w v) := by
    by_cases hm : v ∈ visible s
    · obtain ⟨o,he⟩ := (ht v hm).row (by positivity)
      exact ⟨o,fun _ => he⟩
    exact ⟨0,fun h => (hm h).elim⟩
  let F : Data d r := ⟨D,k,g,fun v => (ex v).choose,l,f,A,hg,hf,ha⟩
  have hc : k*D ≠ 0 := abs_pos.mp (by omega)
  have he : s ⊆ square (2*Y^(1+h)) := by
    intro x hx
    apply size_le.mp
    apply (size_le.mpr (hS hx)).trans
    rw [Real.rpow_add hy',Real.rpow_one,mul_comm (Y^h)]
  have ho : ∀ v ∈ visible s, Observed (Y^(1-h)) (F.o v) v := by
    rw [Real.rpow_sub hy',Real.rpow_one]
    exact fun v hv => ((ex v).choose_spec hv).1
  have hfg (v : Point) (hv : v ∈ visible s) :
      t v = position (F.o v) v (g v) := by
    rw [hgw v hv]
    exact ((ex v).choose_spec hv).2
  rw [columns_eq k s A l f F.o g t hfg]
  exact H F hy hd hc hk' hu h₀ hs he ho

/-- Proposition 2.1 at exactly the exponents in the published statement. -/
theorem proposition_2_1 (hr : 0 < r) :
    ColumnBound r (rho r/16) (1/12) (rho r) (5*rho r/2) :=
  (column_original hr).columns

theorem proposition_2_1_stronger (hr : 0 < r) :
    ColumnBound r (columnGain r/16) (1/12) (columnGain r) (41*invOrder r/200) :=
  (column_gain hr).columns

theorem proposition_2_1_range (hr : 0 < r) (hs : 0 < σ)
    (hσ : σ*(216+105*invOrder r) < 40*invOrder r) (hk : 5*σ/4 < κ) :
    ColumnBound r (σ/16) (1/12) σ κ := (column_range hr hs hσ hk).columns

end Plane

end
end
end Complements
end
