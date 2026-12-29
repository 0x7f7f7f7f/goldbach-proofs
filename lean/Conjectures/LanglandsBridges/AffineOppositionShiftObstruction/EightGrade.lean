import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.EightRoots
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Graded

noncomputable section
namespace Shift.Eight
open EIC

abbrev K (k : Type) [Field k] := LaurentSeries k
variable {k : Type} [Field k] {d e : ℤ} {v w : Space (K k)} {b c : Space k}

structure VG (d : ℤ) (v : Space (K k)) (b : Space k) : Prop where
  h : ∀ i : I, Gr 30 d (v.1 i) (b.1 i)
  r : ∀ a : L, Rt a → Gr 30 (d + ht a) (coord v a) (coord b a)

theorem VG.coefficient (h : VG d v b) (a : L) :
    Gr 30 (d + ht a) (EIC.coord v a) (EIC.coord b a) := by
  by_cases ha : Rt a
  · exact h.r a ha
  · rw [coord_not _ ha,coord_not _ ha]
    exact Gr.zero _ _

theorem VG.unique (hv : VG d v b) (hv' : VG d v c) : b = c :=
  space_ext (fun i => (hv.h i).same (hv'.h i)) (fun a ha => (hv.r a ha).same (hv'.r a ha))

theorem VG.add (hv : VG d v b) (hw : VG d w c) : VG d (v+w) (b+c) := by
  refine ⟨fun i => (hv.h i).add (hw.h i),fun a ha => ?_⟩
  rw [coord_add,coord_add]
  exact (hv.r a ha).add (hw.r a ha)

theorem VG.smul {x : K k} {y : k} (hv : VG d v b) (hx : Gr 30 e x y) :
    VG (e + d) (x • v) (y • b) := by
  refine ⟨fun i => hx.mul (hv.h i) (by decide),fun a ha => ?_⟩
  rw [coord_smul,coord_smul]
  exact hx.mulEq (hv.r a ha) (by decide) (by omega)

theorem VG.sum {J : Type} (s : Finset J) {f : J → Space (K k)} {g : J → Space k}
    (h : ∀ i ∈ s, VG d (f i) (g i)) : VG d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · intro i
    simp only [Prod.fst_sum,Finset.sum_apply]
    exact Gr.sum _ (fun j hj => (h j hj).h i)
  · intro a ha
    rw [coord_sum,coord_sum]
    exact Gr.sum _ (fun j hj => (h j hj).r a ha)

theorem gr_charge {f : I → K k} {g : I → k} (h : ∀ i, Gr 30 d (f i) (g i)) (a : L) :
    Gr 30 d (charge a f) (charge a g) := by
  unfold charge
  apply Gr.sum
  intro i _
  exact (Gr.cast (by decide : (0:ℤ) < 30) _).mulEq (h i) (by decide) (zero_add _)

theorem vg_rv (k : Type) [Field k] (a : L) :
    VG (-ht a) (rv (K k) a) (rv k a) := by
  refine ⟨fun _ => Gr.zero _ _,fun b hb => ?_⟩
  rw [coord_rv _ _ hb,coord_rv _ _ hb]
  by_cases h : b = a
  · subst b
    simp only [ite_true,neg_add_cancel]
    exact Gr.one (by decide)
  · simp only [ite_eq_right h]
    exact Gr.zero _ _

theorem vg_rootOp (hv : VG e v b) (a : L) :
    VG (e - ht a) (rootOp (K k) a v) (rootOp k a b) := by
  constructor
  · intro i
    have h := hv.coefficient (-a)
    rw [ht_neg, ← sub_eq_add_neg] at h
    exact (h.mulEq (Gr.cast (by decide) (a i)) (by decide) (add_zero _)).neg
  · intro l hl
    rw [coord_rootOp _ _ hl,coord_rootOp _ _ hl]
    apply Gr.add
    · by_cases he : l = a
      · subst l
        simp only [ite_true,sub_add_cancel]
        exact (gr_charge hv.h a).neg
      · simp only [ite_eq_right he]
        exact Gr.zero _ _
    · have hs : Gr 30 0 (sign (K k) a (l-a)) (sign k a (l-a)) := by
        unfold sign
        split
        · exact Gr.one (by decide)
        · exact (Gr.one (by decide)).neg
      exact hs.mulEq (hv.coefficient (l-a)) (by decide) (by rw [ht_sub]; omega)

theorem VG.bracket (hv : VG d v b) (hw : VG e w c) :
    VG (d+e) (EIC.ad v w) (EIC.ad b c) := by
  simp only [EIC.ad,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply]
  apply VG.add
  · refine ⟨fun _ => Gr.zero _ _,fun l hl => ?_⟩
    rw [coord_rt _ hl,coord_rt _ hl]
    exact (gr_charge hv.h l).mulEq (by
      simpa only [coord_rt _ hl] using hw.r l hl) (by decide) (by omega)
  · apply VG.sum
    intro a _
    have h₁ := hv.r _ a.property
    rw [coord_rt _ a.property,coord_rt _ a.property] at h₁
    convert (vg_rootOp hw a.val).smul h₁ using 1
    omega

end Shift.Eight
