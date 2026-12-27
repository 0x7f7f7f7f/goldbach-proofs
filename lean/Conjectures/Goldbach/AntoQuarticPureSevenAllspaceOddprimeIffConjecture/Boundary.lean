import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ChartControl
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Strip
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProductLattice

-- SPDX-License-Identifier: Apache-2.0

/-!
# Boundary estimates uniform over the shrinking cells of a patch
-/
noncomputable section
open MeasureTheory Metric
namespace Quartic7.Semi

structure BoundaryEstimate (Ω : Set Space) (C ε : ℝ) : Prop where
  bounded : Bornology.IsBounded Ω
  outer : ∀ r : ℝ, 0 < r → r < ε → vol (thickening r Ω) ≤ vol Ω + C*r
  inner : ∀ r : ℝ, 0 < r → r < ε → ∃ Q : Set Space, thickening r Q ⊆ Ω ∧ vol Ω - C*r ≤ vol Q

variable {v u : Space} {a b K ε r : ℝ}

lemma chart_pad (hu : u ∈ square 0 1) (hk : 0 < K)
    (hl : ∀ s ∈ square 0 2, ∀ y : Space, dist y (chart v s) < ε →
      ∃ d : Space, chart v (s+d) = y ∧ ‖d‖ ≤ K * dist y (chart v s))
    (ha : 0 ≤ a) (hb : b ≤ 1) (hr : 0 < r) (hr' : r < ε) :
    thickening r (chart (chart v u) '' rect a b) ⊆
      chart (chart v u) '' rect (a-K*r) (b+K*r) := by
  intro y hy
  obtain ⟨x,⟨s,hs,rfl⟩,hd⟩ := mem_thickening_iff.mp hy
  rw [← chart_add] at hd
  have hsu : u+s ∈ square 0 2 := by
    constructor
    · exact fun i => add_nonneg (hu.1 i) (ha.trans (mem_rect.mp hs i).1)
    · intro i
      have h₁ : u i ≤ 1 := hu.2 i
      have h₂ : s i ≤ 1 := (mem_rect.mp hs i).2.le.trans hb
      change u i + s i ≤ 2
      linarith
  obtain ⟨d,he,hb'⟩ := hl _ hsu y (hd.trans hr')
  refine ⟨s+d,mem_rect.mpr fun i => ?_,?_⟩
  · have hg : ‖d‖ ≤ K*r := hb'.trans (mul_le_mul_of_nonneg_left hd.le hk.le)
    have hi := (norm_le_pi_norm d i).trans hg
    rw [Real.norm_eq_abs,abs_le] at hi
    rw [Pi.add_apply]
    obtain ⟨hs₁,hs₂⟩ := mem_rect.mp hs i
    constructor <;> linarith only [hi,hs₁,hs₂]
  rw [← chart_add,← add_assoc,he]

lemma rect_image_bounded (w : Space) (a b : ℝ) :
    Bornology.IsBounded (chart w '' rect a b) :=
  ((square_compact a b).image (chart_cont w)).isBounded.subset (Set.image_mono (rect_sub a b))

open LogGrid

lemma cell_boundary_estimate (hv : solid v) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ u ∈ square 0 1, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      BoundaryEstimate (cell (chart v u) δ) C ε := by
  obtain ⟨K,e,hk,he,h⟩ := chart_lift hv
  have hp := penalty_pos hv
  refine ⟨2*K*penalty v,min e (1/K),by positivity,by positivity,?_⟩
  intro u hu δ hδ huδ
  have hbound (r : ℝ) (hr : r < min e (1/K)) : K*r < 1 :=
    (lt_div_iff₀' hk).mp (lt_min_iff.mp hr).2
  refine ⟨cell_bounded (solid_chart hv _) _,?_,?_⟩
  · intro r hr hr'
    have hb := hbound r hr'
    have hkr := mul_pos hk hr
    have hx := chart_pad hu hk h le_rfl huδ hr (lt_min_iff.mp hr').1
    have he' := vol_mono hx (rect_image_bounded _ _ _)
    have hm := chart_strip hv hu (a:=0-K*r) (b:=0) (c:=δ) (d:=δ+K*r)
      (by linarith) (by linarith) (by linarith) (by linarith)
    unfold cell
    exact he'.trans (by linarith only [hm])
  intro r hr hr'
  have hkr := mul_pos hk hr
  refine ⟨chart (chart v u) '' rect (K*r) (δ-K*r),?_,?_⟩
  · have hx := chart_pad hu hk h hkr.le (show δ-K*r ≤ 1 by linarith)
      hr (lt_min_iff.mp hr').1
    rwa [sub_self,sub_add_cancel] at hx
  have hm := chart_strip hv hu (a:=0) (b:=K*r) (c:=δ-K*r) (d:=δ)
    (by norm_num) (by linarith) hkr.le (sub_le_self _ hkr.le)
  unfold cell
  linarith only [hm]

lemma logOffset_sq {p : Digits} {m : ℕ} {δ : ℝ} (hp : p ∈ digits m)
    (hd : 0 ≤ δ) (hsm : m*δ ≤ (1:ℝ)) : logOffset δ p ∈ square 0 1 := by
  constructor
  · intro i
    change 0 ≤ (p i:ℝ)*δ
    positivity
  exact fun i => (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mem_digits.mp hp i).le : (p i:ℝ) ≤ m) hd).trans hsm

lemma slab_boundary_estimate (hv : solid v) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (m : ℕ) (δ : ℝ), 0 < δ → m*δ ≤ (1:ℝ) →
      ∀ p ∈ digits m, BoundaryEstimate (slab v δ p) C ε := by
  obtain ⟨C,ε,hC,hε,h⟩ := cell_boundary_estimate hv
  refine ⟨C,ε,hC,hε,?_⟩
  intro m δ hd hsm p hp
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := mem_digits.mp hp 0; omega)
  exact h _ (logOffset_sq hp hd.le hsm) δ hd ((le_mul_of_one_le_left hd.le hm).trans hsm)

end Quartic7.Semi
