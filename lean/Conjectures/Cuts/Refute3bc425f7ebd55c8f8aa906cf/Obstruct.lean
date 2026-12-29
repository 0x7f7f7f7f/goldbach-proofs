import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Periods

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Function
open scoped Classical
noncomputable section

namespace Board
variable {I : Type} [Fintype I] {D : Board I} {T : Set V}

theorem no_width (ht : localSet T) (he : exactCover T D.box)
    (n : ℕ) (hn : 0 < n) : ¬Period T (pt (n * (1-D.w.a)) 0) := by
  intro hp
  let s : ℝ := n * (1 - D.w.a)
  have hs : 0 < s := mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr D.w.lt)
  obtain ⟨⟨p,_⟩,_,_⟩ := he 0 0
  obtain ⟨m,hm⟩ := (existsUnique_sub_zsmul_mem_Ico hs (p.val 0) 0).exists
  rw [zero_add] at hm
  let q : T := ⟨p.val - m • pt s 0, (hp.zmul m).sub_mem p⟩
  let y := q.val 1 + D.y D.last
  let count (a b : ℝ) :=
    (bandRow ht (u := 1) (v := 0) (by decide) y a b).count s
  let u := ∑ i, count (D.y i) (D.y i + 1)
  let v := (∑ i, count (D.base i) (D.z i + 1)) + count 11026 (11026 + D.w.a)
  have hu : 0 < u := by
    apply Finset.sum_pos'
    · exact fun i _ => band_count_nonneg _ _ _ _ _ _
    have hy : y - q.val 1 ∈ Set.Ico (D.y D.last) (D.y D.last + 1) := by
      simp [y]
    exact ⟨D.last, Finset.mem_univ _,band_count_pos ht (u := 1) (v := 0)
      (by decide) y _ _ hs q hy hm⟩
  have hrow := section_mass ht (u := 1) (v := 0) (by decide)
    (fun i => (D.box i).flip) y (cross_cover he y) hp hs rfl rfl
  have e : (u : ℝ)*D.w.a + (v : ℝ)*(1-D.w.a) = n*(1-D.w.a) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Rect.flip, box, add_zero,
      ← Finset.sum_mul, add_sub_cancel_left, add_sub_add_left_eq_sub] at hrow
    simpa only [u,v,count,Int.cast_sum,Int.cast_add,add_mul,s] using hrow
  exact hu.ne' (D.w.scaled_eq u v n e)

theorem all_heights (ht : localSet T) (he : exactCover T D.box)
    (hg : fullGrid T) {h : ℝ} (hp : Period T (pt 0 h)) : ∃ m : ℤ, h = 14 * (m : ℝ) := by
  obtain ⟨v,hv,hx⟩ := hg.right
  rcases lt_trichotomy h 0 with hl|hl|hl
  · have e : Period T (pt 0 (-h)) := by
      rw [show pt 0 (-h) = -pt 0 h by apply pt_ext <;> simp]
      exact hp.neg
    obtain ⟨m,hm⟩ := D.vertical_divides ht he hv hx (neg_pos.mpr hl) e
    exact ⟨-m, by push_cast; linarith⟩
  · exact ⟨0,by simp [hl]⟩
  exact D.vertical_divides ht he hv hx hl hp

theorem no_gap (ht : localSet T) (he : exactCover T D.box)
    (hg : fullGrid T) {s : ℝ} (hs : s = 11025 ∨ s = 11026) :
    ¬Period T (pt 0 s) := by
  intro hp
  obtain ⟨m,hm⟩ := all_heights ht he hg hp
  rcases hs with rfl|rfl
  · have h : (11025 : ℤ) = 14 * m := by exact_mod_cast hm
    omega
  have h : (11026 : ℤ) = 14 * m := by exact_mod_cast hm
  omega

theorem weight_exists (ht : localSet T) (he : exactCover T D.box)
    (hg : fullGrid T) :
    ∃ w : V →+ ℝ, periods T ≤ w.ker ∧ w (pt 0 1) = 0 ∧ w (pt 0 D.w.a) = 1 := by
  let P := periods T ⊔ AddSubgroup.zmultiples (pt 0 1)
  have e : pt 0 D.w.a ∉ saturate P := by
    rintro ⟨m,hm,hk⟩
    obtain ⟨v,hv,b,hb,eq⟩ := AddSubgroup.mem_sup.mp hk
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    have hp : Period T (pt 0 (m * D.w.a - k)) := by
      have es : pt 0 (m * D.w.a - k) = v := by
        rw [eq_sub_iff_add_eq.mpr eq]
        apply pt_ext <;> simp only [Pi.sub_apply, Pi.smul_apply, pt_x, pt_y] <;>
          simp [zsmul_eq_mul,nsmul_eq_mul]
      rw [es]
      exact hv
    obtain ⟨j,hj⟩ := all_heights ht he hg hp
    have hh : m * D.w.a - k = ((14*j : ℤ) : ℝ) := by rw [hj];push_cast;rfl
    have hh' := congrArg D.w.w hh
    rw [map_sub, map_natural_mul,D.w.split,D.w.on_int,D.w.on_int] at hh'
    exact (Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0) (by linarith)
  obtain ⟨w,hw,hα⟩ := separate_vector _ e
  refine ⟨w,?_,?_,hα⟩
  · intro v hv
    exact hw v (saturated_mem ((show periods T ≤ P from le_sup_left) hv))
  exact hw _ (saturated_mem (show pt 0 1 ∈ P from
    (show AddSubgroup.zmultiples (pt 0 1) ≤ P from le_sup_right)
      (AddSubgroup.mem_zmultiples _)))

end Board
end
end TilingPlane
