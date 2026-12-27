import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.MicroBlocks
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProductGrid

-- SPDX-License-Identifier: Apache-2.0
-- Adapted to a quartic field with two real places and a complex place,
-- from dhw1225's AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715),
-- under Apache-2.0, retaining the original module credits.

/-! # Subdivision and volume comparison of polar cells -/
noncomputable section
namespace Quartic7.LogGrid
open Semi Finset Real
open scoped Classical BigOperators

variable {v w x y : Space} {r δ : ℝ} {m k : ℕ} {p q : Digits}

def logOffset (δ : ℝ) (p : Digits) : Space := fun i => p i * δ
def corner (v : Space) (δ : ℝ) (p : Digits) : Space := chart v (logOffset δ p)
def slab (v : Space) (δ : ℝ) (p : Digits) : Set Space := cell (corner v δ p) δ

lemma solid_one : solid base := solid_base
lemma solid_corner (hv : solid v) (δ : ℝ) (p : Digits) : solid (corner v δ p) :=
  solid_chart hv _

lemma mem_slab :
    y ∈ slab v δ p ↔ ∃ s : Space,
      (∀ i, s i ∈ Set.Ico (p i * δ) ((p i + 1)*δ)) ∧ chart v s = y := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨logOffset δ p+s,fun i => ?_,chart_add _ _ _⟩
    simp only [Pi.add_apply,logOffset,Set.mem_Ico,add_mul,one_mul]
    exact ⟨le_add_of_nonneg_right (mem_rect.mp hs i).1,add_lt_add_right (mem_rect.mp hs i).2 _⟩
  rintro ⟨s,hs,rfl⟩
  refine ⟨s-logOffset δ p,mem_rect.mpr fun i => ?_,?_⟩
  · rw [Pi.sub_apply,logOffset]
    obtain ⟨hl,hu⟩ := hs i
    exact ⟨sub_nonneg.mpr hl,by linarith⟩
  rw [corner,← chart_add,add_sub_cancel]

lemma slab_rect {s : Space} (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (hs : ∀ i, s i ∈ Set.Ico (p i * δ) ((p i + 1)*δ)) : s ∈ rect 0 (m*δ) := by
  refine mem_rect.mpr fun i => ⟨le_trans (by positivity) (hs i).1,(hs i).2.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp i) hδ

lemma slab_sub (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    slab v δ p ⊆ cell v (m*δ) := by
  intro y hy
  obtain ⟨s,hs,rfl⟩ := mem_slab.mp hy
  exact ⟨s,slab_rect hδ hp hs,rfl⟩

lemma slab_of_mem (hδ : 0 < δ) (hy : y ∈ cell v (m*δ)) :
    ∃ p ∈ digits m, y ∈ slab v δ p := by
  obtain ⟨s,hs,rfl⟩ := hy
  have hh := mem_rect.mp hs
  let p : Digits := fun i => ⌊s i/δ⌋₊
  have hq (i) := div_nonneg (hh i).1 hδ.le
  refine ⟨p,mem_digits.mpr fun i => ?_,mem_slab.mpr ⟨s,fun i => ⟨?_,?_⟩,rfl⟩⟩
  · exact (Nat.floor_lt (hq i)).mpr ((div_lt_iff₀ hδ).mpr (hh i).2)
  · exact (le_div_iff₀ hδ).mp (Nat.floor_le (hq i))
  exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)

lemma slab_unique (hv : solid v) (hδ : 0 < δ) (hm : m*δ ≤ (3:ℝ))
    (hp' : p ∈ digits m) (hq' : q ∈ digits m)
    (hp : y ∈ slab v δ p) (hq : y ∈ slab v δ q) : p = q := by
  obtain ⟨s,hs,rfl⟩ := mem_slab.mp hp
  obtain ⟨t,ht,he⟩ := mem_slab.mp hq
  have hh := chart_inj hv (rect_principal (by norm_num) hm (slab_rect hδ.le hq' ht))
    (rect_principal (by norm_num) hm (slab_rect hδ.le hp' hs)) he
  subst t
  funext i
  have h₁ : (p i:ℝ) < q i+1 := lt_of_mul_lt_mul_right ((hs i).1.trans_lt (ht i).2) hδ.le
  have h₂ : (q i:ℝ) < p i+1 := lt_of_mul_lt_mul_right ((ht i).1.trans_lt (hs i).2) hδ.le
  norm_cast at h₁ h₂
  omega

lemma corner_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    corner v δ (first k p+q) = corner (corner v (k*δ) p) δ q := by
  simp only [corner,← chart_add]
  congr 1
  ext i
  simp only [logOffset,Pi.add_apply,first]
  push_cast
  ring

lemma slab_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    slab v δ (first k p+q) = slab (corner v (k*δ) p) δ q := by
  rw [slab,corner_first]; rfl


lemma slab_coupled {a : Digits} (hδ : 0 < δ)
    (ha : a ∈ digits 2) (hx : x ∈ slab base δ p)
    (hy : y ∈ slab v δ q) {z : Space} (hz : z ∈ slab v δ (a+p+q)) :
    ∃ s : Space, z = chart (cmul x y) s ∧ ‖s‖ ≤ 2*δ := by
  obtain ⟨u,hu,rfl⟩ := mem_slab.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_slab.mp hy
  obtain ⟨t,ht,rfl⟩ := mem_slab.mp hz
  refine ⟨t-(u+w),?_,?_⟩
  · rw [chart_mul,base_cmul,← chart_add,add_sub_cancel]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨hu,hu'⟩ := hu i
  obtain ⟨hw,hw'⟩ := hw i
  obtain ⟨ht,ht'⟩ := ht i
  simp only [Pi.add_apply,Nat.cast_add] at ht ht'
  have hb : (a i:ℝ) ≤ 1 := by
    exact_mod_cast (show a i ≤ 1 from Nat.le_of_lt_succ (mem_digits.mp ha i))
  rw [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hu,hu',hw,hw',ht,ht',
    mul_le_mul_of_nonneg_right hb hδ.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (a i)) hδ.le]

def tiny (r : ℝ) : Prop := 0 < r ∧ r ≤ 10^(-30:ℤ)

lemma exp_tiny (hr : r ≤ 1002 * (10:ℝ)^(-30:ℤ)) :
    exp (8*r) ≤ 1+1/10^24 := by
  have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (-(8*r))) (exp_pos (8*r)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hi
  norm_num at hr
  linarith only [hi,mul_le_mul_of_nonneg_right hr (exp_pos (8*r)).le]


lemma volume_squeeze (hv : solid v) (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (ht : m*δ ≤ (3:ℝ)) :
    simpleVol v δ ≤ vol (slab v δ p) ∧
      vol (slab v δ p) ≤ simpleVol v δ * exp (8*(m*δ)) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from Nat.succ_le_of_lt
    (lt_of_le_of_lt (Nat.zero_le _) (mem_digits.mp hp 0)))
  have hδ' := le_mul_of_one_le_left hδ hm
  have h := cell_squeeze (solid_corner hv δ p) hδ (hδ'.trans ht)
  have he : simpleVol (corner v δ p) δ = simpleVol v δ * exp (rate (logOffset δ p)) := by
    rw [simpleVol,corner,weight_chart,simpleVol]
    ring
  rw [he] at h
  have hl : ∀ i, 0 ≤ logOffset δ p i := by intro i; unfold logOffset; positivity
  have hu : ∀ i, logOffset δ p i ≤ m*δ :=
    fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_digits.mp hp i).le) hδ
  refine ⟨(le_mul_of_one_le_right (simple_nonneg v hδ)
    (one_le_exp_iff.mpr ?_)).trans h.1,h.2.trans ?_⟩
  · unfold rate
    linarith [hl 0,hl 1,hl 2]
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (simple_nonneg v hδ)
  unfold rate
  linarith only [hu 0,hu 1,hu 2,hδ']

lemma scale_simple (v : Space) (δ : ℝ) (m : ℕ) :
    simpleVol v δ * m^4 = simpleVol v (m*δ) := by
  unfold simpleVol
  ring

lemma volume_compare (hv : solid v) (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (ht : (m:ℝ)*δ ≤ 1002 * (10:ℝ)^(-30:ℤ)) :
    vol (slab v δ p) * (m:ℝ)^4 ≤ (1+1/10^24) * vol (cell v (m*δ)) ∧
    vol (cell v (m*δ)) ≤ (1+1/10^24) * (vol (slab v δ p) * (m:ℝ)^4) := by
  have h3 : (m:ℝ)*δ ≤ 3 := ht.trans (by norm_num)
  have h := volume_squeeze hv hδ hp h3
  have hy := cell_squeeze hv (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hδ) h3
  have hs := simple_nonneg v hδ
  have he := exp_tiny ht
  rw [← scale_simple] at hy
  constructor
  · apply (mul_le_mul_of_nonneg_right h.2 (by positivity : 0 ≤ (m:ℝ)^4)).trans
    rw [mul_comm (simpleVol v δ),mul_assoc]
    exact mul_le_mul he hy.1 (by positivity) (by positivity)
  apply hy.2.trans
  have he := (exp_le_exp.mpr (show 4*((m:ℝ)*δ) ≤ 8*(m*δ) by
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hδ])).trans he
  rw [mul_comm]
  exact mul_le_mul he (mul_le_mul_of_nonneg_right h.1 (by positivity)) (by positivity)
    (by positivity)


variable {t : ℝ} {V : Finset Space}
structure Layout (t r : ℝ) (V : Finset Space) : Prop where
  small : tiny r
  solid : ∀ v ∈ V, Semi.solid v
  separate : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → Disjoint (cell u (1002*r)) (cell v (1002*r))
  inside : patch V (1002*r) ⊆ body t
  large : 15.8 ≤ vol (patch V (1000*r))

theorem Layout.window (h : Layout t r V) :
    GoodWindow t (exp r - 1) (patch V (1000*r)) := by
  have hr := h.small.1
  have hw := patch_regular h.solid (1000*r)
  refine ⟨sub_pos.mpr (one_lt_exp_iff.mpr hr),?_,hw.bounded,hw.boundary,hw.away,
    lt_of_lt_of_le (by norm_num) h.large,?_⟩
  · have hx := h.small.2
    have ht := exp_tiny (show r ≤ 1002 * (10:ℝ)^(-30:ℤ) by linarith only [hr,hx])
    linarith only [ht,exp_le_exp.mpr (show r ≤ 8*r by linarith only [hr])]
  intro x hx y hy
  obtain ⟨v,hv,hy⟩ := mem_patch.mp hy
  rw [cube_cell] at hx
  have hm := cell_mul hx hy
  rw [base_cmul] at hm
  exact h.inside (mem_patch.mpr ⟨v,hv,cell_mono v (by linarith only [hr]) hm⟩)


theorem exists_layout {t : ℝ} (ht : t^4 = 7) : ∃ r V, Layout t r V := by
  obtain ⟨r,V,h,h',hs,hd,hi,hl⟩ := exists_patch ht (by positivity : (0:ℝ) < 10^(-30:ℤ))
  exact ⟨r,V,⟨⟨h,h'⟩,hs,hd,hi,hl⟩⟩

end Quartic7.LogGrid
