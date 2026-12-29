import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Bounded
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Feature

noncomputable section
open scoped Classical
namespace MCV

variable {c : Cub ℚ}

private def regular (c : Cub ℚ) (f : Func) : Prop :=
  ∃ d : ℕ, 0 < d ∧ detF ^ d ∈ cubicAlg c ∧ detF ^ d * f ∈ cubicAlg c

private theorem regular_of_mem (hd : DualPower c) {f : Func} (hf : f ∈ cubicAlg c) :
    regular c (fun A => f (A⁻¹).transpose) := by
  obtain ⟨k, hk, hm, ht⟩ := hd
  let S := cubicAlg c
  unfold cubicAlg at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    exact ⟨k, hk, hm, ht z⟩
  | algebraMap r => exact ⟨k, hk, hm, S.mul_mem hm (S.algebraMap_mem r)⟩
  | add f g _ _ h₁ h₂ =>
    obtain ⟨d, hd, md, nd⟩ := h₁
    obtain ⟨e, he, me, ne⟩ := h₂
    refine ⟨d+e, by omega, ?_, ?_⟩
    · rw [pow_add]; exact S.mul_mem md me
    · let F : Func := fun A => f (A⁻¹).transpose
      let G : Func := fun A => g (A⁻¹).transpose
      change detF ^ (d+e) * (F + G) ∈ S
      rw [pow_add, mul_add, mul_right_comm, mul_assoc _ _ G]
      exact S.add_mem (S.mul_mem nd me) (S.mul_mem md ne)
  | mul f g _ _ h₁ h₂ =>
    obtain ⟨d, hd, md, nd⟩ := h₁
    obtain ⟨e, he, me, ne⟩ := h₂
    refine ⟨d+e, by omega, ?_, ?_⟩
    · rw [pow_add]; exact S.mul_mem md me
    · let F : Func := fun A => f (A⁻¹).transpose
      let G : Func := fun A => g (A⁻¹).transpose
      change detF ^ (d+e) * (F * G) ∈ S
      rw [pow_add, mul_mul_mul_comm]
      exact S.mul_mem nd ne

abbrev OnGL := (Mat ℚ)ˣ → ℚ

def along (c : Cub ℚ) (f : OnGL) : Prop :=
  ∃ (d : ℕ) (u : Func), 0 < d ∧ detF ^ d ∈ cubicAlg c ∧ Bounded c u ∧
    ∀ A : (Mat ℚ)ˣ, u A = (A : Mat ℚ).det^d * f A

theorem along.pair {u v : Func} (hd : DualPower c)
    (hu : Bounded c u) (hv : v ∈ cubicAlg c) :
    along c (fun A => u A * v ((A : Mat ℚ)⁻¹).transpose) := by
  obtain ⟨d, hd, h, hm⟩ := regular_of_mem hd hv
  refine ⟨d, _, hd, h, hu.mul hm, ?_⟩
  intro A
  change u A * ((A : Mat ℚ).det ^ d * _) = _
  rw [mul_left_comm]

theorem along.add {f g : OnGL} (hf : along c f) (hg : along c g) : along c (f + g) := by
  obtain ⟨d, u, hd, md, hu, hfu⟩ := hf
  obtain ⟨e, v, he, me, hv, hgv⟩ := hg
  refine ⟨d+e, _, by omega, ?_, (hu.mul me).add (hv.mul md), ?_⟩
  · rw [pow_add]
    exact (cubicAlg c).mul_mem md me
  · intro A
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, hfu A, hgv A, detF, pow_add]
    ring

theorem along.smul {f : OnGL} (hf : along c f) (a : ℚ) : along c (a • f) := by
  obtain ⟨d, u, hd, md, hu, hfu⟩ := hf
  refine ⟨d, _, hd, md, hu.mul ((cubicAlg c).algebraMap_mem a), ?_⟩
  intro A
  change u A * a = (A : Mat ℚ).det^d * (a * f A)
  rw [hfu]
  ring

theorem along.one (hf : along c 1) : Saturates c := by
  obtain ⟨d, u, hd, md, hu, h⟩ := hf
  have he : u * detF^d = detF ^ (d+d) := by
    funext A
    change u A * A.det^d = A.det^(d+d)
    rw [pow_add]
    by_cases ha : A.det = 0
    · simp [ha, zero_pow hd.ne']
    have ha' : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha)
    have hu' : u A = A.det^d * 1 := h ha'.unit
    rw [hu', mul_one]
  have hm := hu.mul md
  rw [he] at hm
  exact hm.saturates (by omega)

end MCV
