import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.ProductLattice

-- SPDX-License-Identifier: Apache-2.0

/-!
A boundary estimate uniform in the position and width of a subcell. The
multiplicative chart can distort the volume of a boundary strip by a fixed
factor. We apply the distortion estimate to the strip itself.
-/
noncomputable section
open MeasureTheory Metric
open scoped Classical
namespace Quartic3.Semi
open LogGrid

structure Border (C : ℝ) (W : Set Space) : Prop where
  bd : Bornology.IsBounded W
  bounds : ∀ r : ℝ, 0 < r → C * r ≤ 1 →
    vol (thickening r W) ≤ vol W + C*r ∧
    ∃ U : Set Space, thickening r U ⊆ W ∧ vol W ≤ vol U + C*r

theorem vol_nonneg (W : Set Space) : 0 ≤ vol W :=
  div_nonneg measureReal_nonneg covol_pos.le

lemma vol_union_le (U V : Set Space) : vol (U ∪ V) ≤ vol U + vol V := by
  rw [vol,vol,vol,←add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) covol_pos.le

def outerRect (u : Space) (δ b : ℝ) := rect (fun i => u i - b) (δ+2*b)
def innerRect (u : Space) (δ b : ℝ) := rect (fun i => u i + b) (max (δ-2*b) 0)

variable {u : Space} {δ b L r C K B a : ℝ} {f : Space → Space}

lemma rect_outer (hb : 0 ≤ b) : rect u δ ⊆ outerRect u δ b := by
  intro x hx
  refine mem_rect.mpr fun i => ?_
  have h := mem_rect.mp hx i
  constructor <;> linarith only [h.1,h.2,hb]

lemma inner_bounds {x : Space} (hx : x ∈ innerRect u δ b) (i : Fin 4) :
    u i + b ≤ x i ∧ x i < u i + δ - b := by
  have h := mem_rect.mp hx i
  rcases le_total (δ-2*b) 0 with ht|ht
  · rw [max_eq_right ht] at h
    exfalso
    linarith only [h.1,h.2]
  rw [max_eq_left ht] at h
  exact ⟨h.1,by linarith only [h.2]⟩

lemma inner_rect (hb : 0 ≤ b) : innerRect u δ b ⊆ rect u δ := by
  intro x hx
  refine mem_rect.mpr fun i => ?_
  have h := inner_bounds hx i
  constructor <;> linarith only [h.1,h.2,hb]

private lemma fourth_diff {x y z : ℝ} (hy : 0 ≤ y) (h : y ≤ x)
    (hx : x ≤ z) (hb : x-y ≤ 2*b) :
    x^4-y^4 ≤ 8*z^3*b := by
  have h₀ := hy.trans h
  have h₁ : x^3+x^2*y+x*y^2+y^3 ≤ 4*z^3 := by
    calc
      _ ≤ z^3+z^2*z+z*z^2+z^3 := by
        have := h.trans hx
        have hz := h₀.trans hx
        gcongr
      _ = _ := by ring
  calc
    x^4-y^4 = (x-y)*(x^3+x^2*y+x*y^2+y^3) := by ring
    _ ≤ (2*b)*(4*z^3) :=
      mul_le_mul hb h₁ (by positivity) ((sub_nonneg.mpr h).trans hb)
    _ = _ := by ring

lemma shell_cost (hδ : 0 ≤ δ) (hB : δ ≤ B) (hb : 0 ≤ b) (hb' : b ≤ 1) (u : Space) :
    volume.real (outerRect u δ b \ rect u δ) ≤ 8*(B+2)^3*b ∧
    volume.real (rect u δ \ innerRect u δ b) ≤ 8*(B+2)^3*b := by
  rw [measureReal_sdiff (rect_outer hb) (rect_measurable ..) (rect_bounded ..).measure_lt_top.ne,
    measureReal_sdiff (inner_rect hb) (rect_measurable ..) (rect_bounded ..).measure_lt_top.ne,
    innerRect,outerRect,rect_volume _ (by positivity : 0 ≤ δ+2*b),rect_volume _ hδ,
    rect_volume _ (le_max_right _ _)]
  constructor
  · exact fourth_diff hδ (by linarith) (by linarith) (by linarith)
  exact fourth_diff (le_max_right _ _) (max_le (by linarith) hδ) (by linarith)
    (by linarith only [le_max_left (δ-2*b) 0])

private theorem image_border (hb : 0 ≤ b) (_hr : 0 < r)
    (hh : ∀ s ∈ rect u δ, closedBall (f s) r ⊆ f '' closedBall s b) :
    thickening r (f '' rect u δ) ⊆ f '' outerRect u δ b ∧
    thickening r (f '' innerRect u δ b) ⊆ f '' rect u δ := by
  constructor
  · intro x hx
    obtain ⟨_,⟨s,hs,rfl⟩,hd⟩ := mem_thickening_iff.mp hx
    obtain ⟨y,hy,rfl⟩ := hh s hs (mem_closedBall.mpr hd.le)
    refine ⟨y,mem_rect.mpr fun i => ?_,rfl⟩
    have h := (dist_le_pi_dist y s i).trans (mem_closedBall.mp hy)
    rw [Real.dist_eq,abs_le] at h
    have he := mem_rect.mp hs i
    constructor <;> linarith only [h.1,h.2,he.1,he.2]
  intro x hx
  obtain ⟨_,⟨s,hs,rfl⟩,hd⟩ := mem_thickening_iff.mp hx
  obtain ⟨y,hy,rfl⟩ := hh s (inner_rect hb hs) (mem_closedBall.mpr hd.le)
  refine ⟨y,mem_rect.mpr fun i => ?_,rfl⟩
  have h := (dist_le_pi_dist y s i).trans (mem_closedBall.mp hy)
  rw [Real.dist_eq,abs_le] at h
  have he := inner_bounds hs i
  constructor <;> linarith only [h.1,h.2,he.1,he.2]

private theorem vol_image_cost {S T : Set Space} (h : S ⊆ T) (hb : Bornology.IsBounded (f '' T)) :
    vol (f '' T) ≤ vol (f '' S) + vol (f '' (T \ S)) := by
  refine (vol_mono (U:=(f '' S) ∪ f '' (T \ S))
    ((hb.subset (Set.image_mono h)).union (hb.subset (Set.image_mono Set.sdiff_subset))) ?_).trans
      (vol_union_le _ _)
  rintro _ ⟨x,hx,rfl⟩
  by_cases h' : x ∈ S
  · exact Or.inl ⟨x,h',rfl⟩
  exact Or.inr ⟨x,⟨hx,h'⟩,rfl⟩

def borderCost (L K B a : ℝ) := 1 + L / a + K*8*(B+2)^3*L

lemma borderCost_pos (hL : 0 < L) (hK : 0 < K) (hB : 0 < B) (ha : 0 < a) :
    0 < borderCost L K B a := by unfold borderCost; positivity

theorem border_of_rect (hδ : 0 ≤ δ) (hB : δ ≤ B) (hL : 0 < L) (hK : 0 < K)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hbd : ∀ U : Set Space, Bornology.IsBounded U → Bornology.IsBounded (f '' U))
    (hvol : ∀ b, 0 ≤ b → b ≤ a → ∀ U ⊆ outerRect u δ b, vol (f '' U) ≤ K * volume.real U)
    (hcov : ∀ r, 0 < r → L*r ≤ a → ∀ s ∈ rect u δ, closedBall (f s) r ⊆ f '' closedBall s (L*r)) :
    Border (borderCost L K B a) (f '' rect u δ) := by
  have hb₀ := hδ.trans hB
  have hbase := hbd _ (rect_bounded u δ)
  refine ⟨hbase,?_⟩
  intro r hr hc
  have h₁ : L/a ≤ borderCost L K B a := by
    unfold borderCost
    linarith only [show 0 ≤ K*8*(B+2)^3*L by positivity]
  have h₂ : K*8*(B+2)^3*L ≤ borderCost L K B a :=
    le_add_of_nonneg_left (by positivity)
  have hb : L*r ≤ a := by
    have h := (mul_le_mul_of_nonneg_right h₁ hr.le).trans hc
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,one_mul] at h
    exact h
  have hb' := mul_pos hL hr
  obtain ⟨hup,hlo⟩ := image_border hb'.le hr (hcov r hr hb)
  obtain ⟨h₃,h₄⟩ := shell_cost hδ hB hb'.le (hb.trans ha') u
  have hh (U : Set Space) (hU : U ⊆ outerRect u δ (L*r))
      (h : volume.real U ≤ 8*(B+2)^3*(L*r)) : vol (f '' U) ≤ borderCost L K B a * r :=
    (hvol _ hb'.le hb U hU).trans ((mul_le_mul_of_nonneg_left h hK.le).trans
      ((by ring : K*(8*(B+2)^3*(L*r)) = K*8*(B+2)^3*L*r).le.trans
        (mul_le_mul_of_nonneg_right h₂ hr.le)))
  have hbo : Bornology.IsBounded (f '' outerRect u δ (L*r)) := hbd _ (rect_bounded ..)
  refine ⟨(vol_mono hbo hup).trans ((vol_image_cost (rect_outer hb'.le) hbo).trans
      (add_le_add le_rfl (hh _ Set.sdiff_subset h₃))),_,hlo,?_⟩
  exact (vol_image_cost (inner_rect hb'.le) hbase).trans
    (add_le_add le_rfl (hh _ (Set.sdiff_subset.trans (rect_outer hb'.le)) h₄))

theorem rect_border (u : Space) (hδ : 0 ≤ δ) (hB : δ ≤ B) :
    Border (borderCost 1 (1/covol) B 1) (rect u δ) := by
  have h : Border (borderCost 1 (1/covol) B 1) (id '' rect u δ) := by
    refine border_of_rect hδ hB zero_lt_one (one_div_pos.mpr covol_pos) zero_lt_one le_rfl
      (fun U hU => by simpa) ?_ ?_
    · intro _ _ _ U _
      rw [Set.image_id,vol,one_div,div_eq_mul_inv,mul_comm]
    intro r _ _ s _
    simp
  rwa [Set.image_id] at h

def curveCost {v : Space} (hv : solid v) :=
  borderCost (spread hv) (2*size v/covol) 1 (chartRadius/2)

lemma curveCost_pos {v : Space} (hv : solid v) : 0 < curveCost hv :=
  borderCost_pos (spread_pos hv) (div_pos (mul_pos (by norm_num) hv) covol_pos)
    zero_lt_one (half_pos chartScale.positive)

theorem curve_border {v : Space} (hv : solid v) (hδ : 0 ≤ δ)
    (hu : ∀ i, 0 ≤ u i ∧ u i+δ ≤ chartRadius/4) :
    Border (curveCost hv) (curve v '' rect u δ) := by
  have hb : δ ≤ 1 := by linarith only [(hu 0).1,(hu 0).2,chartScale.small]
  have h₀ := chartScale.positive
  refine border_of_rect hδ hb (spread_pos hv) (div_pos (mul_pos (by norm_num) hv) covol_pos)
    (half_pos h₀) (by linarith only [chartScale.small]) (fun _ => curve_bounded _) ?_ ?_
  · intro b hb hb' U hU
    have h : U ⊆ closedBall 0 chartRadius := by
      intro x hx
      rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg h₀.le]
      intro i
      have hx' := mem_rect.mp (hU hx) i
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith only [h₀,hb',(hu i).1,(hu i).2,hx'.1,hx'.2]
    refine (curve_mass v h).2.trans ?_
    rw [div_mul_eq_mul_div,mul_assoc,← mul_div_assoc]
    gcongr
    · exact covol_pos.le
    · exact mul_nonneg (size_nonneg v) measureReal_nonneg
    · norm_num
  intro r hr h s hs
  apply curve_covers hv hr.le
  have h' : ‖s‖ ≤ chartRadius/4 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hs' := mem_rect.mp hs i
    rw [Real.norm_eq_abs,abs_of_nonneg ((hu i).1.trans hs'.1)]
    exact hs'.2.le.trans (hu i).2
  linarith only [h₀,h,h']

end Quartic3.Semi
end
