import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Edge

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open scoped Classical
noncomputable section

lemma top_agreement {x y : ℝ} {g : V → ℤ} {v : V} (hne : ∃ z, g z ≠ 0)
    (h : ∀ z, (if x = max x y then g (z + v) else 0) =
      if y = max x y then g z else 0) : ∀ z, g (z + v) = g z := by
  obtain ⟨z,hz⟩ := hne
  rcases lt_trichotomy x y with he|he|he
  · have e := h z
    simp only [max_eq_right he.le, ite_eq_right he.ne, ite_true] at e
    exact (hz e.symm).elim
  · simpa only [he, max_self, ite_true] using h
  · have e := h (z-v)
    simp only [max_eq_left he.le, ite_eq_right he.ne, ite_true, sub_add_cancel] at e
    exact (hz e).elim

namespace Board
variable {I : Type} [Fintype I] {D : Board I} {T : Set V}

theorem no_grid (ht : localSet T) (he : exactCover T D.box) (hg : fullGrid T) : False := by
  obtain ⟨E,hE⟩ := sight ht he hg
  obtain ⟨p,q,hpq,ef⟩ := E.side_ends (center T)
  let u := pt 0 (q-p)
  let v := pt (1-D.w.a) 0
  let g := fun z => center T z - center T (z-u)
  have hne : ∃ z, g z ≠ 0 := by
    by_contra! hz
    have hp : Period T u := by
      apply Period.of_center_eq
      intro z
      simpa only [g, add_sub_cancel_right, sub_eq_zero] using hz (z+u)
    rcases hpq with h|h
    · exact no_gap ht he hg (.inr h) hp
    · have en : -u = pt 0 (p-q) := by apply pt_ext <;> simp [u]
      exact no_gap ht he hg (.inl h) (en ▸ hp.neg : Period T (pt 0 (p-q)))
  let L := 66150 + D.w.a
  let R : ℝ := 66150 + 1
  have hp : ∀ z, g (z+v) = g z := by
    apply top_agreement (x := E.X L) (y := E.X R) hne
    intro z
    have e := D.sides_equal E ht he hg hE (z + pt R p)
    rw [ef _ L (le_max_left _ _), ef _ R (le_max_right _ _)] at e
    rw [show z + pt R p - pt L p = z+v by apply pt_ext <;> simp [L,R,v]; ring,
        show z + pt R p - pt L q = z+v-u by apply pt_ext <;> simp [L,R,u,v] <;> ring,
        show z + pt R p - pt R q = z-u by apply pt_ext <;> simp [u]; ring, add_sub_cancel_right] at e
    exact e
  obtain ⟨n,hn,hm⟩ := torsion_of_sparse (sparse_diff (hg.sparse ht) u) hne hp
  have en : n • v = pt (n * (1-D.w.a)) 0 := by
    apply pt_ext <;> simp [v,nsmul_eq_mul]
  rw [en] at hm
  exact no_width ht he n hn hm

theorem impossible (hd : apart D.box) (htiles : tiles T (region D.box))
    (hg : fullGrid T) : False := by
  have : Nonempty I := ⟨D.last⟩
  have ht := tiles_local htiles
  exact no_grid ht (tiles_exact htiles ht hd) hg

end Board
end
end TilingPlane
