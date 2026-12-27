import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.PerturbCM
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BlockRim
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SlabsCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Uniform estimates for the boundary layer of a logarithmic microcell,
and a translation independent version for ordinary coefficient cubes. -/

open Finset Metric MeasureTheory
open scoped Classical
noncomputable section
namespace Quartic5.Sieve
open Semi LogGrid

structure Shape (L J b d δ : ℝ) (Ω : Set Space) : Prop where
  bounded : Bornology.IsBounded Ω
  volume : b * δ^4 ≤ vol Ω
  rim : ∀ ε ∈ Set.Ioc (0:ℝ) d, 2*(L*ε) ≤ δ → Rim Ω ε (J*ε)

lemma box_shape (a : Space) : Shape 2 800000 1 1 4 (blockBox a 4) := by
  refine ⟨block_bounded ..,by rw [block_measure _ (by norm_num),one_mul],?_⟩
  intro ε he h
  have h' := image_rim (a:=a) id (by norm_num : (0:ℝ) ≤ 1) he.1.le (by norm_num : (0:ℝ) ≤ 2)
    h le_rfl (fun S hs => by simpa using hs) (fun S _ _ => by simp)
    (fun x _ y hy => ⟨y,rfl,by rw [← dist_eq_norm]; simpa only [id_eq,two_mul] using hy.le⟩)
  norm_num at h'
  exact h'

private lemma larger_block {δ h r : ℝ} {m : ℕ} {p : Digits} (hδ : 0 < δ)
    (hp : p ∈ digits m) (hs : (m:ℝ)*δ ≤ 1002*r) (hb : 2*h ≤ δ)
    {x : Space} (hx : x ∈ blockBox (padded (base δ p) h) (δ+2*h)) :
    ‖x‖ ≤ 2000*r := by
  have hm : 1 ≤ (m:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (mem_digits.mp hp 0))
  have hh : δ ≤ 1002*r := (le_mul_of_one_le_left hδ.le hm).trans hs
  have hr : 0 < r := by linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  obtain ⟨h₁,h₂⟩ := block_iff.mp hx i
  dsimp [padded,base] at h₁ h₂
  have hu : ((p i:ℝ)+1)*δ ≤ m*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast mem_digits.mp hp i) hδ.le
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [h₁,h₂,hb,hu,hs,hh,hr,
    show 0 ≤ (p i:ℝ)*δ by positivity]

theorem slab_shapes {r : ℝ} {v : Space} (hr : tiny r) (hv : solid v) :
    ∃ L > 0, ∃ J > 0, ∃ b > 0, ∃ d > 0, ∀ {m : ℕ} {p : Digits} {δ : ℝ}, 0 < δ →
      p ∈ digits m → (m:ℝ)*δ ≤ 1002*r → Shape L J b d δ (slab v δ p) := by
  obtain ⟨L,hl,d,hd,hi⟩ := perturb_chart hr hv
  have hj := jac_pos hv
  have hf : 0 < 1-fluct := by linarith only [fluct_small]
  have hf' := fluct_pos
  refine ⟨L,hl,400000*((1+fluct)*jac v)*L,by positivity,(1-fluct)*jac v,
    by positivity,d,hd,?_⟩
  intro m p δ hδ hp hs
  have hs' : (m:ℝ)*δ ≤ 2000*r := by linarith only [hr.pos,hs]
  refine ⟨cell_bounded (solid_corner hv _ _) _,?_,?_⟩
  · rw [mul_assoc]
    exact (volume_squeeze v hδ.le hp hr hs').1
  intro ε he h
  have hm : 1 ≤ (m:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (mem_digits.mp hp 0))
  have hu : δ ≤ 4 := by
    have h₂ := (le_mul_of_one_le_left hδ.le hm).trans hs
    have h₃ := hr.small
    norm_num at h₃
    linarith only [h₂,h₃]
  rw [slab_eq]
  apply image_rim (chart v) (by positivity) he.1.le hl.le h hu (fun _ hs => chart_bounded v hs)
  · intro S hS hS'
    rw [mul_assoc]
    exact (volume_chart v hr hS' (fun _ hx => larger_block hδ hp hs h (hS hx))).2
  exact fun x hx => hi ε he x ((block_norm (small_block hδ.le hp hx)).trans hs')

end Quartic5.Sieve
end
