import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.CellsCM
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.MicroBlocks
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Exponential subdivision, adapted from ProductLattice in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
namespace Quartic5.LogGrid
open Semi Finset
open scoped Classical BigOperators Pointwise

variable {v w x y : Space} {r δ : ℝ} {m k : ℕ} {p q : Digits}

def base (δ : ℝ) (p : Digits) : Space := fun i => p i * δ
def corner (v : Space) (δ : ℝ) (p : Digits) := chart v (base δ p)
def slab (v : Space) (δ : ℝ) (p : Digits) := cell (corner v δ p) δ

lemma solid_corner (hv : solid v) (δ : ℝ) (p : Digits) : solid (corner v δ p) :=
  chart_solid hv _

lemma slab_eq : slab v δ p = chart v '' blockBox (base δ p) δ := cell_shift ..

lemma mem_slab :
    y ∈ slab v δ p ↔
      ∃ x : Space, (∀ i, x i ∈ Set.Ico (p i * δ) ((p i + 1)*δ)) ∧ chart v x = y := by
  rw [slab_eq]
  simp only [Set.mem_image,block_iff,base,Set.mem_Ico,add_mul,one_mul]

lemma small_block (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    blockBox (base δ p) δ ⊆ blockBox 0 (m*δ) := by
  intro x hx
  apply block_zero.mpr
  intro i
  obtain ⟨h₁,h₂⟩ := block_iff.mp hx i
  have h : ((p i:ℝ)+1)*δ ≤ m*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp i) hδ
  rw [add_mul,one_mul] at h
  exact ⟨(mul_nonneg (Nat.cast_nonneg (p i)) hδ).trans h₁,h₂.trans_le h⟩

lemma slab_sub (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m) :
    slab v δ p ⊆ cell v (m*δ) := by
  rw [slab_eq]
  exact Set.image_mono (small_block hδ hp)

lemma slab_of_mem (hδ : 0 < δ) (hy : y ∈ cell v (m*δ)) :
    ∃ p ∈ digits m, y ∈ slab v δ p := by
  obtain ⟨s,hs,rfl⟩ := hy
  have h := block_zero.mp hs
  let p : Digits := fun i => ⌊s i/δ⌋₊
  have hq (i) := div_nonneg (h i).1 hδ.le
  refine ⟨p,mem_digits.mpr fun i => ?_,mem_slab.mpr ⟨s,fun i => ⟨?_,?_⟩,rfl⟩⟩
  · exact (Nat.floor_lt (hq i)).mpr ((div_lt_iff₀ hδ).mpr (h i).2)
  · exact (le_div_iff₀ hδ).mp (Nat.floor_le (hq i))
  exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)

lemma slab_unique (hv : solid v) (hδ : 0 < δ)
    (hr : tiny r) (hh : m*δ ≤ 2000*r) (ha : p ∈ digits m) (hb : q ∈ digits m)
    (hp : y ∈ slab v δ p) (hq : y ∈ slab v δ q) : p = q := by
  rw [slab_eq] at hp hq
  obtain ⟨s,hs,rfl⟩ := hp
  obtain ⟨t,ht,he⟩ := hq
  have hts := chart_inj hv (hr.cut _ ((block_norm (small_block hδ.le hb ht)).trans hh))
    (hr.cut _ ((block_norm (small_block hδ.le ha hs)).trans hh)) he
  subst t
  funext i
  obtain ⟨hl,hu⟩ := block_iff.mp hs i
  obtain ⟨hl',hu'⟩ := block_iff.mp ht i
  unfold base at hl hl' hu hu'
  have h₁ : (p i:ℝ) < q i+1 := lt_of_mul_lt_mul_right (by rw [add_mul,one_mul];exact hl.trans_lt hu') hδ.le
  have h₂ : (q i:ℝ) < p i+1 := lt_of_mul_lt_mul_right (by rw [add_mul,one_mul];exact hl'.trans_lt hu) hδ.le
  norm_cast at h₁ h₂
  omega

lemma corner_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    corner v δ (first k p+q) = corner (corner v (k*δ) p) δ q := by
  unfold corner
  rw [← chart_add]
  congr 1
  funext i
  simp only [base,first,Pi.add_apply,Nat.cast_add,Nat.cast_mul]
  ring

lemma slab_first (v : Space) (δ : ℝ) (k : ℕ) (p q : Digits) :
    slab v δ (first k p+q) = slab (corner v (k*δ) p) δ q := by
  rw [slab,corner_first]; rfl

lemma slab_coupled {a : Digits} (hδ : 0 < δ)
    (ha : a ∈ digits 2) (hx : x ∈ slab unity δ p)
    (hy : y ∈ slab v δ q) {z : Space} (hz : z ∈ slab v δ (a+p+q)) :
    ∃ s t : Space, times x y = chart v s ∧ z = chart v t ∧ ‖s-t‖ ≤ 2*δ ∧
      s ∈ blockBox (base δ p) δ + blockBox (base δ q) δ := by
  obtain ⟨u,hu,rfl⟩ := mem_slab.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_slab.mp hy
  obtain ⟨t,ht,rfl⟩ := mem_slab.mp hz
  refine ⟨u+w,t,by rw [chart_mul,one_times],rfl,?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    obtain ⟨h₁,h₂⟩ := hu i
    obtain ⟨h₃,h₄⟩ := hw i
    obtain ⟨h₅,h₆⟩ := ht i
    simp only [Pi.add_apply,Nat.cast_add] at h₅ h₆
    have hb : (a i:ℝ) ≤ 1 := by
      exact_mod_cast (show a i ≤ 1 from Nat.le_of_lt_succ (mem_digits.mp ha i))
    rw [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,
      mul_le_mul_of_nonneg_right hb hδ.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (a i)) hδ.le]
  · exact ⟨u,block_iff.mpr (by simpa only [base,Set.mem_Ico,add_mul,one_mul] using hu),
      w,block_iff.mpr (by simpa only [base,Set.mem_Ico,add_mul,one_mul] using hw),rfl⟩

lemma scale_simple (v : Space) (δ : ℝ) (m : ℕ) :
    simpleVol v δ * (m:ℝ)^4 = simpleVol v (m*δ) := by
  unfold simpleVol
  ring

lemma volume_squeeze (v : Space) (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (hr : tiny r) (ht : (m:ℝ)*δ ≤ 2000*r) :
    (1-fluct)*simpleVol v δ ≤ vol (slab v δ p) ∧
      vol (slab v δ p) ≤ (1+fluct)*simpleVol v δ := by
  rw [slab_eq]
  simpa only [simpleVol,block_measure _ hδ] using
    volume_chart v hr (block_measurable (base δ p) δ)
      (fun _ hx => (block_norm (small_block hδ hp hx)).trans ht)

lemma volume_compare {v : Space} (_hv : solid v) (hδ : 0 ≤ δ) (hp : p ∈ digits m)
    (hr : tiny r) (ht : (m:ℝ)*δ ≤ 2000*r) :
    vol (slab v δ p) * (m:ℝ)^4 ≤ (1+1/10^31) * vol (cell v (m*δ)) ∧
    vol (cell v (m*δ)) ≤ (1+1/10^31) * (vol (slab v δ p) * (m:ℝ)^4) := by
  have h := volume_squeeze v hδ hp hr ht
  have hy := cell_volume v hr (by positivity) ht
  have he : 1+fluct ≤ (1+1/10^31)*(1-fluct) := by norm_num [fluct]
  have hx := mul_le_mul_of_nonneg_right he (simple_nonneg v (by positivity : 0 ≤ (m:ℝ)*δ))
  rw [← scale_simple] at hy hx
  have hm : 0 ≤ (m:ℝ)^4 := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h.2 hm,hx,hy.1]
  linarith only [mul_le_mul_of_nonneg_right h.1 hm,hx,hy.2]

end Quartic5.LogGrid
end
