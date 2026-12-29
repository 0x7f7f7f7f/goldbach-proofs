import Conjectures.TriangleLogSaving.Ek04.Divisibility
import Conjectures.TriangleLogSaving.Ek04.FreqKernel
import Conjectures.TriangleLogSaving.Ek04.TransferSupport

open Finset Real Filter
open scoped BigOperators
noncomputable section
namespace EK04

variable {U R Y Z d P j k : ℕ} {σ : ℤ} {D : Finset (ℕ × ℕ)}
variable {S : Finset ℕ}

structure Abundant (U R Y : ℕ) (σ : ℤ) (D : Finset (ℕ × ℕ)) : Prop where
  marks : Marked R Y σ D
  big : (U:ℝ)^1901 ≤ ∑ v ∈ D, (v.1:ℝ)⁻¹

structure Useful (U R Y : ℕ) (S : Finset ℕ) : Prop where
  ns : NarrowSet Y R S
  size : 3200 * (1/(U:ℝ)^99) ≤ mass S

lemma Abundant.useful (a : Params U R Y Z d P) (w : Abundant U R Y σ D)
    (l : Levels j k) : Useful U R Y (roster R Y d j D) :=
  ⟨roster_set a l w.marks, roster_mass a l w.marks w.big⟩

variable [Fact P.Prime]

def view (Y A : ℕ) (S : Finset ℕ) (x : ZMod P) := (A:ℝ) * slice (Y^2000) A S x

lemma view_pos {A : ℕ} {x : ZMod P} (hv : 0 < view Y A S x) :
    slab (Y^2000) A x.val ∧ 0 < mults S x := by
  have hs := pos_of_mul_pos_right hv (Nat.cast_nonneg A)
  unfold slice at hs
  split at hs
  · exact ⟨by assumption,hs⟩
  exact (lt_irrefl _ hs).elim

namespace Useful
variable (h : Useful U R Y S) (a : Params U R Y Z d P)
include h a

lemma limits (x : ZMod P) (A : ℕ) :
    0 ≤ view Y A S x ∧ view Y A S x ≤ (A:ℝ) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg A) (slice_nonneg _ _ _ _),?_⟩
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    ((slice_le _ _ _ x).trans (h.ns.one a x))

lemma first (x : ZMod P) :
    0 ≤ view Y 1 S x ∧ view Y 1 S x ≤ 1 := by simpa using h.limits a x 1

lemma second (x : ZMod P) :
    0 ≤ view Y Z S x ∧ view Y Z S x ≤ 4*kernel Z x := by
  obtain ⟨hl,hu⟩ := h.limits a x Z
  refine ⟨hl,?_⟩
  by_cases hx : slab (Y^2000) Z x.val
  · have hm : 50*Z*x.val ≤ P := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 50 hx.2.1).trans (by
        rw [← mul_assoc]
        exact a.sc.plow.le)
    exact hu.trans (by linarith only [kernel_lower Z x hm])
  · have hz : view Y Z S x = 0 := by simp [view,slice,hx]
    rw [hz]
    exact mul_nonneg (by norm_num) (kernel_nonneg _ _)

lemma plain (x : ZMod P) : 0 ≤ mults S x ∧ mults S x ≤ 1 :=
  ⟨mults_nonneg _ _,h.ns.one a x⟩

lemma avg (A : ℕ) (ha : 1 ≤ A) (hz : A ≤ Z) :
    1/(U:ℝ)^99 ≤ (𝔼 x : ZMod P, view Y A S x) := by
  have hl := (slice_bounds (Y^2000) A S (a.sc.ypow _) ha a.sc.plow a.sc.pup
    (fun _ hm => ⟨h.ns.odd a hm,h.ns.size a hm hz⟩)).1
  unfold view
  rw [← mul_expect]
  exact le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 3200)).mpr
    (by rw [mul_comm]; exact h.size)) hl

lemma avg_plain : 1/(U:ℝ)^99 ≤ (𝔼 x : ZMod P, mults S x) := by
  refine (h.avg a 1 le_rfl a.sc.zone).trans ?_
  apply expect_le_expect
  intro x _
  simpa only [view,Nat.cast_one,one_mul] using slice_le (Y^2000) 1 S x

end Useful

def pool (Y R Z d z : ℕ) (D E : Finset (ℕ × ℕ)) : Finset (ZMod P × ZMod P) :=
  survivors (view Y 1 (roster R Y d 415 D)) (view Y Z (roster R Y d 495 D))
    (mults (roster R Y d 415 E)) (mults (roster R Y d 495 E)) z

end EK04
