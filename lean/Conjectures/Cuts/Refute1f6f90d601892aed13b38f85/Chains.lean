import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Layers

/-
SPDX-License-Identifier: Apache-2.0
The points where there is an infinite chain of losses have small projection.
-/

namespace M0356
open Set Filter Topology PiNat

theorem continuous_step_val : Continuous (fun z : Step × Pt => z.1.val z.2) := by
  apply continuous_locally
  rintro ⟨u,p⟩
  have ef : ∀ᶠ z : Step × Pt in 𝓝 (u,p), z.1 = u :=
    fixed_eventually continuous_fst (u,p)
  have ev : ∀ᶠ z : Step × Pt in 𝓝 (u,p), u.val z.2 = u.val p :=
    (continuous_snd.tendsto (u,p)).eventually (u.val_eventually p)
  filter_upwards [ef,ev] with z e v
  rwa [e]

namespace Layer

variable {A : Palette} (B : Layer A)

private abbrev Data := Pt × (ℕ → Step) × (ℕ → ℕ)

private def atLink (i : ℕ) : Set Data :=
  {x | B.link x.1 (x.2.1 i) (x.2.1 (i+1)) (x.2.2 i) (x.2.2 (i+1))}

private theorem link_open (i : ℕ) : IsOpen (B.atLink i) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hold (j : ℕ) : ∀ᶠ y : Data in 𝓝 x, y.2.1 j = x.2.1 j :=
    fixed_eventually ((continuous_apply j).comp (continuous_fst.comp continuous_snd)) x
  have num (j : ℕ) : ∀ᶠ y : Data in 𝓝 x, y.2.2 j = x.2.2 j :=
    fixed_eventually ((continuous_apply j).comp (continuous_snd.comp continuous_snd)) x
  have sp := (continuous_fst.tendsto x).eventually
    (Lift.locally x.1 (x.2.2 i) (x.2.1 i) (x.2.1 (i+1)))
  have dp := (continuous_fst.tendsto x).eventually
    (show ∀ᶠ y in 𝓝 x.1, y ∈ cylinder x.1 (x.2.2 (i+1)) from cylinder_mem _ _)
  filter_upwards [hold i,hold (i+1),num i,num (i+1),sp,dp] with y a b c d l cy
  change B.link y.1 (y.2.1 i) (y.2.1 (i+1)) (y.2.2 i) (y.2.2 (i+1))
  rw [a,b,c,d]
  exact ⟨hx.1,l.mpr hx.2.1,hx.2.2.1,by rw [mem_cylinder_iff_eq.mp cy]; exact hx.2.2.2⟩

def infiniteLoss : Set Pt := {p | ∃ u m, B.chain p u m}

theorem thin_infiniteLoss : Thin B.infiniteLoss := by
  let S := ⋂ i, B.atLink i
  have : PolishSpace Data := by constructor
  have : PolishSpace S := (IsGδ.iInter_of_isOpen B.link_open).polishSpace
  let c (x : S) := x.val.1
  have chain (x : S) : B.chain x.val.1 x.val.2.1 x.val.2.2 := mem_iInter.mp x.property
  have eq : B.infiniteLoss = range c := by
    ext p
    constructor
    · rintro ⟨u,m,h⟩
      exact ⟨⟨(p,u,m),mem_iInter.mpr h⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,_,chain x⟩
  rw [eq]
  by_contra big
  let f (_ : Unit) (n : ℕ) (x : S) := (x.val.2.1 n).val (c x)
  let g (_ : Unit) (x : S) := peak x.val.2.1 (c x)
  have cc : Continuous c := continuous_fst.comp continuous_subtype_val
  have cf (a : Unit) (n : ℕ) : Continuous (f a n) :=
    continuous_step_val.comp (((continuous_apply n).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk cc)
  obtain ⟨x,hx⟩ := A.select_limits c cc big f cf g
    (fun _ x => (B.run_of_chain (chain x)).tending (c x))
  exact B.chain_forbidden (chain x) (hx ())

end Layer
end M0356