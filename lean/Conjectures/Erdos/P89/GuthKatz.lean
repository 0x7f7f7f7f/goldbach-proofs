import Mathlib
import Conjectures.Erdos.P89.Tucker
import Conjectures.Erdos.P89.Incidence

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Adapted by Price from Ali Uyar and contributors, lefttosolve2/open-math-agents,
revision a3c0a846f03c683d26c9a163a5392861cf84d3c1.
Elekes–Sharir reduction credited to @marcusbuffett. Reflection by bUbUsHeD.
-/

set_option maxHeartbeats 2000000 in
theorem OMA.odd_zero (m : ℕ) : OddZero m := by
  intro F hf ho
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ => 1, ?_, funext fun i => Fin.elim0 i⟩
    intro h
    have := congrFun h 0
    norm_num at this
  · let g := fun x : Fin m → ℝ => F (CubeSphere.proj x)
    have hg : Continuous g := hf.comp CubeSphere.continuous_proj
    obtain ⟨x, -, hgx⟩ := borsukUlam_cube hm g hg.continuousOn (fun y hy => by
      dsimp [g]
      rw [CubeSphere.proj_neg_of_norm_eq_one hy, ho])
    refine ⟨CubeSphere.proj x, ?_, hgx⟩
    intro h
    have := CubeSphere.norm_proj x
    rw [h, norm_zero] at this
    norm_num at this

set_option maxHeartbeats 2000000 in
theorem OMA.rich_points : RichPointBound :=
  rich_of_borsuk_ulam odd_zero

set_option maxHeartbeats 2000000 in
theorem OMA.energy : EnergyBound := energy_of_incidence rich_points

set_option maxHeartbeats 2000000 in
theorem OMA.sparse_points : OMA.SparsePointBound :=
  OMA.sparse_of_borsuk_ulam_and_planar_incidence OMA.odd_zero
    (OMA.planar_incidence_of_szemeredi_trotter (OMA.szemeredi_trotter_of_borsuk_ulam OMA.odd_zero))
