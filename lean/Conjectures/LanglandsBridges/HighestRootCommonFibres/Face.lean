import Conjectures.LanglandsBridges.HighestRootCommonFibres.CompactOps
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Roots

noncomputable section
open scoped Classical
namespace HRC
open EIC (L Rt ip x Op ip_comm)
open ERL (F Intg intg_one)

variable {n : ℕ} {k : Type} [Field k]

theorem small_le_Kgrp (hn : n = 2 ∨ n = 3) : Agroup n k ≤ Kgrp k := by
  apply Submonoid.closure_le.mpr
  rintro g ⟨a,b,hab,z,hz,rfl⟩
  exact x_mem_Kgrp (Aroot_rt hn hab) hz

theorem small_inverse (hn : n = 2 ∨ n = 3) {g : Op (F k)} (hg : g ∈ Agroup n k) :
    ∃ f ∈ Agroup n k, f * g = 1 := by
  induction hg using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨a,b,hab,z,hz,rfl⟩ := h
    refine ⟨x (Aroot a b) (-z), Submonoid.subset_closure ⟨a,b,hab,-z,hz.neg,rfl⟩, ?_⟩
    rw [EIC.x_add _ (Aroot_rt hn hab), neg_add_cancel, EIC.x_zero]
  | one => exact ⟨1, (Agroup n k).one_mem, mul_one _⟩
  | mul g h _ _ ig ih =>
    obtain ⟨u,hu,hug⟩ := ig
    obtain ⟨v,hv,hvh⟩ := ih
    refine ⟨v * u, (Agroup n k).mul_mem hv hu, ?_⟩
    rw [mul_assoc, ← mul_assoc u, hug, one_mul, hvh]

private theorem rep_small {a b : Fin n} (hab : a ≠ b) :
    rep (Aroot a b) (1 : F k) ∈ Agroup n k := by
  have hx : x (Aroot a b) (1 : F k) ∈ Agroup n k :=
    Submonoid.subset_closure ⟨a,b,hab,1,intg_one,rfl⟩
  have hy : x (Aroot b a) (1 : F k) ∈ Agroup n k :=
    Submonoid.subset_closure ⟨b,a,hab.symm,1,intg_one,rfl⟩
  rw [rep, inv_one, show -Aroot a b = Aroot b a from neg_sub (xi a) (xi b)]
  exact (Agroup n k).mul_mem ((Agroup n k).mul_mem hx hy) hx

-- A reflection in the small group carries the chosen step to any root on the face.
theorem small_reflection (k : Type) [Field k] (hn : n = 2 ∨ n = 3) (i j : Fin n) :
    ∃ p ∈ Agroup n k, scale k (beta i) * p = p * scale k (gamma i j) := by
  let : NeZero n := ⟨by omega⟩
  have he : beta i = gamma i 0 := by rw [beta,gamma,xi_zero hn]
  by_cases h : (0 : Fin n) = j
  · subst j
    exact ⟨1, (Agroup n k).one_mem, by rw [mul_one,one_mul,he]⟩
  have hi : ip (Aroot 0 j) (beta i) = 1 := by
    rw [ip_comm,he,gamma_Aroot hn,ite_eq_left rfl,ite_eq_right h,sub_zero]
  have hr : EIC.refl (Aroot 0 j) (beta i) = gamma i j := by
    rw [EIC.refl, hi, one_smul, ← gamma_sub hn i, he, sub_sub_cancel]
  refine ⟨rep (Aroot 0 j) 1, rep_small h, ?_⟩
  rw [scale_rep _ (Aroot_rt hn h) one_ne_zero, hr]

end HRC
