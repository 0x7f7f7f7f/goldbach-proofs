import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.MicroBlocks
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.ProductGrid

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ProductLattice, revision 2e79e8c715.

/-!
Exact subdivision of half-open multiplicative cubes. The addition in the
angular coordinate can be done before taking the complex exponential.
-/

noncomputable section
namespace Quartic3.LogGrid
open Semi Finset Real Metric
open scoped Classical BigOperators

variable {v w x y : Space} {r δ : ℝ} {m k : ℕ} {p q : Digits}

def baseLog (δ : ℝ) (p : Digits) : Space := fun i => p i * δ

def corner (v : Space) (δ : ℝ) (p : Digits) := curve v (baseLog δ p)

def slab (v : Space) (δ : ℝ) (p : Digits) : Set Space := cell (corner v δ p) δ

lemma solid_one : solid ident := solid_ident

lemma solid_corner (hv : solid v) (δ : ℝ) (p : Digits) : solid (corner v δ p) :=
  curve_solid hv _

lemma slab_rect (v : Space) (δ : ℝ) (p : Digits) :
    slab v δ p = curve v '' rect (baseLog δ p) δ := curve_rect .. 

lemma mem_slab :
    y ∈ slab v δ p ↔ ∃ s : Space, (∀ i, p i * δ ≤ s i ∧ s i < (p i + 1)*δ) ∧ curve v s = y := by
  rw [slab_rect]
  simp only [Set.mem_image,mem_rect,baseLog,add_mul,one_mul]

lemma rect_sub (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    rect (baseLog δ p) δ ⊆ rect 0 (m*δ) := by
  intro y hy
  refine mem_rect_zero.mpr fun i => ?_
  obtain ⟨ha,hb⟩ := mem_rect.mp hy i
  unfold baseLog at ha hb
  refine ⟨le_trans (by positivity) ha, hb.trans_le ?_⟩
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp i) hδ

lemma slab_sub (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    slab v δ p ⊆ cell v (m*δ) := by
  rw [slab_rect]
  exact Set.image_mono (rect_sub hδ hp)

lemma slab_of_mem (hδ : 0 < δ) (hy : y ∈ cell v (m*δ)) :
    ∃ p ∈ digits m, y ∈ slab v δ p := by
  obtain ⟨s,hs,rfl⟩ := mem_cell.mp hy
  let p : Digits := fun i => ⌊s i/δ⌋₊
  have hq (i) := div_nonneg (hs i).1 hδ.le
  refine ⟨p,mem_digits.mpr fun i => ?_,mem_slab.mpr ⟨s,fun i => ⟨?_,?_⟩,rfl⟩⟩
  · exact (Nat.floor_lt (hq i)).mpr ((div_lt_iff₀ hδ).mpr (hs i).2)
  · exact (le_div_iff₀ hδ).mp (Nat.floor_le (hq i))
  exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)

lemma slab_unique (hv : solid v) (hδ : 0 < δ)
    (hp' : p ∈ digits m) (hq' : q ∈ digits m) (hsmall : m*δ ≤ 1)
    (hp : y ∈ slab v δ p) (hq : y ∈ slab v δ q) : p = q := by
  obtain ⟨s,hs,rfl⟩ := mem_slab.mp hp
  obtain ⟨t,ht,he⟩ := mem_slab.mp hq
  have hh : t = s := by
    apply curve_inj hv he
    have h₁ : ((p 3:ℝ)+1)*δ ≤ m*δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp' 3) hδ.le
    have h₂ : ((q 3:ℝ)+1)*δ ≤ m*δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hq' 3) hδ.le
    have hs' : 0 ≤ s 3 := (by positivity : 0 ≤ (p 3:ℝ)*δ).trans (hs 3).1
    have ht' : 0 ≤ t 3 := (by positivity : 0 ≤ (q 3:ℝ)*δ).trans (ht 3).1
    rw [abs_lt]
    constructor <;> linarith only [hs',ht',(hs 3).2,(ht 3).2,h₁,h₂,hsmall,Real.pi_gt_three]
  subst t
  funext i
  have h₁ : (p i:ℝ) < q i+1 := lt_of_mul_lt_mul_right ((hs i).1.trans_lt (ht i).2) hδ.le
  have h₂ : (q i:ℝ) < p i+1 := lt_of_mul_lt_mul_right ((ht i).1.trans_lt (hs i).2) hδ.le
  norm_cast at h₁ h₂
  omega

lemma corner_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    corner v δ (first k p+q) = corner (corner v (k*δ) p) δ q := by
  rw [corner,corner,corner,←curve_add]
  apply congrArg (curve v)
  funext i
  simp only [baseLog, Pi.add_apply, first]
  push_cast
  ring

lemma slab_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    slab v δ (first k p+q) = slab (corner v (k*δ) p) δ q := by
  rw [slab,corner_first]; rfl

lemma slab_coupled {a : Digits} (hδ : 0 < δ)
    (ha : a ∈ digits 2) (hx : x ∈ slab ident δ p)
    (hy : y ∈ slab v δ q) {z : Space} (hz : z ∈ slab v δ (a+p+q)) :
    ∃ s t : Space, times x y = curve v s ∧ z = curve v t ∧ ‖s-t‖ ≤ 2*δ := by
  obtain ⟨u,hu,rfl⟩ := mem_slab.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_slab.mp hy
  obtain ⟨t,ht,rfl⟩ := mem_slab.mp hz
  refine ⟨u+w,t,by rw [curve_mul,ident_times],rfl,?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hu := hu i
  have hw := hw i
  have ht := ht i
  simp only [Pi.add_apply,Nat.cast_add] at ht
  have hb : (a i:ℝ) ≤ 1 := by
    exact_mod_cast (show a i ≤ 1 from Nat.le_of_lt_succ (mem_digits.mp ha i))
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply,abs_le]
  constructor <;> linarith only [hu.1,hu.2,hw.1,hw.2,ht.1,ht.2,
    mul_le_mul_of_nonneg_right hb hδ.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (a i)) hδ.le]

lemma volume_compare (hv : solid v) (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (ht : (m:ℝ)*δ ≤ chartRadius/4) :
    vol (slab v δ p) * (m:ℝ)^4 ≤ (1+1/10^24) * vol (cell v (m*δ)) ∧
    vol (cell v (m*δ)) ≤ (1+1/10^24) * (vol (slab v δ p) * (m:ℝ)^4) := by
  have ht' : (m:ℝ)*δ ≤ chartRadius := by linarith only [ht,chartScale.positive]
  have hs : rect (baseLog δ p) δ ⊆ closedBall 0 chartRadius :=
    fun _ hx => mem_closedBall_zero_iff.mpr ((rect_norm (rect_sub hδ hp hx)).trans ht')
  have h := cell_squeeze v _ hδ hs
  have hy := cell_base v (show 0 ≤ (m:ℝ)*δ by positivity) ht'
  let V := size v * ((m:ℝ)*δ)^4 / covol
  have he : size v * δ ^ 4 / covol * (m:ℝ)^4 = V := by unfold V; ring
  have h₁ := mul_le_mul_of_nonneg_right h.1 (by positivity : 0 ≤ (m:ℝ)^4)
  have h₂ := mul_le_mul_of_nonneg_right h.2 (by positivity : 0 ≤ (m:ℝ)^4)
  rw [mul_assoc,he] at h₁
  rw [mul_assoc (1+1/10^26:ℝ),he] at h₂
  have hn : 0 ≤ V := div_nonneg (mul_nonneg hv.le (by positivity)) covol_pos.le
  change (1-1/10^26) * V ≤ _ ∧ _ ≤ (1+1/10^26) * V at hy
  unfold slab corner
  constructor <;> linarith only [h₁,h₂,hy.1,hy.2,hn]

end Quartic3.LogGrid
end
