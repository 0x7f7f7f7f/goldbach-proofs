import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Escape

/-
SPDX-License-Identifier: Apache-2.0

Keeping one endpoint and bringing the other inward by a rational step.
Each operation can also enforce any given local condition on the real
parameter. In particular the height interval can be halved.
-/

noncomputable section
namespace SplitGraph.Box
open Set Topology Filter PiNat

variable {d : Detector}

def value (A : Box d) (t : ℚ) (z : ℝ) := d.h ((A.test t).atPos z)

theorem value_cont (A : Box d) (t : ℚ) : Continuous (A.value t) :=
  d.cont.comp (A.test t).cont

theorem move_left (A : Box d) (t : ℚ) (at' : (A.a : ℝ) < t) (tb : (t : ℝ) < A.b)
    {z : ℝ} (hz : z ∈ Ioo A.l A.r) (hv : A.value t z < A.H)
    {P : ℝ → Prop} (hp : ∀ᶠ w in 𝓝 z, P w) :
    ∃ B : Box d, B.Refines A ∧ B.a = t ∧ B.b = A.b ∧ ∀ w ∈ B.base, P w := by
  obtain ⟨L,vl,lh⟩ := exists_between hv
  let u := A.test t
  obtain ⟨k,h⟩ := open_stable_eq ((isOpen_Iio (a := L)).preimage d.cont)
    (show u.atPos z ∈ d.h ⁻¹' Iio L from vl) d.p
  obtain ⟨l,r,lr,f⟩ := interval (((inside hz).and hp).and h)
  let m := max k A.m
  have sub : Icc l r ⊆ A.base := fun _ e => (f _ e).1.1
  let B : Box d := ⟨l,r,lr,m,u,t,A.b,tb,L,A.H,lh,by
    intro y hy s eq
    have h' : read y d.p = read (u.atPos z) d.p :=
      eq.trans (A.test_in t (self_mem_cylinder d.p A.m)).symm
    exact le_of_lt ((f _ hy).2 y rfl (s.restrict (le_max_left ..)) h'),
    fun y hy s => A.high y (sub hy) ((A.test_same t).trans (s.restrict (le_max_right ..)))⟩
  refine ⟨B,⟨sub,Icc_subset_Icc at'.le le_rfl,le_max_right ..,A.test_same _,?_⟩,
    rfl,rfl,fun _ e => (f _ e).1.2⟩
  intro q hq _
  exact (A.test_in t hq).symm ▸ (show (t : ℝ) ∈ A.band from ⟨at'.le,tb.le⟩)

theorem move_right (A : Box d) (t : ℚ) (at' : (A.a : ℝ) < t) (tb : (t : ℝ) < A.b)
    {z : ℝ} (hz : z ∈ Ioo A.l A.r) (hv : A.L < A.value t z)
    {P : ℝ → Prop} (hp : ∀ᶠ w in 𝓝 z, P w) :
    ∃ B : Box d, B.Refines A ∧ B.a = A.a ∧ B.b = t ∧ ∀ w ∈ B.base, P w := by
  obtain ⟨H,lh,vh⟩ := exists_between hv
  let u := A.test t
  obtain ⟨k,h⟩ := open_stable_eq ((isOpen_Ioi (a := H)).preimage d.cont)
    (show u.atPos z ∈ d.h ⁻¹' Ioi H from vh) d.p
  obtain ⟨l,r,lr,f⟩ := interval (((inside hz).and hp).and h)
  let m := max k A.m
  have sub : Icc l r ⊆ A.base := fun _ e => (f _ e).1.1
  let B : Box d := ⟨l,r,lr,m,u,A.a,t,at',A.L,H,lh,
    fun y hy s => A.low y (sub hy) ((A.test_same t).trans (s.restrict (le_max_right ..))), by
    intro y hy s eq
    have h' : read y d.p = read (u.atPos z) d.p :=
      eq.trans (A.test_in t (self_mem_cylinder d.p A.m)).symm
    exact le_of_lt ((f _ hy).2 y rfl (s.restrict (le_max_left ..)) h')⟩
  refine ⟨B,⟨sub,Icc_subset_Icc le_rfl tb.le,le_max_right ..,A.test_same _,?_⟩,
    rfl,rfl,fun _ e => (f _ e).1.2⟩
  intro q hq _
  exact (A.test_in t hq).symm ▸ (show (t : ℝ) ∈ A.band from ⟨at'.le,tb.le⟩)

theorem half (A : Box d) :
    ∃ B : Box d, B.Refines A ∧ B.width ≤ A.width / 2 := by
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr A.lr
  let t : ℚ := (A.a + A.b) / 2
  have e : (t : ℝ) = ((A.a : ℝ) + A.b) / 2 := by simp [t]
  have at' : (A.a : ℝ) < t := by linarith [A.ab]
  have tb : (t : ℝ) < A.b := by linarith [A.ab]
  have hp : ∀ᶠ _ in 𝓝 z, True := Eventually.of_forall fun _ => trivial
  rcases lt_or_ge (A.value t z) A.H with h | h
  · obtain ⟨B,r,l,b,-⟩ := A.move_left t at' tb hz h hp
    refine ⟨B,r,?_⟩
    unfold width
    rw [l,b,e]
    linarith
  · obtain ⟨B,r,l,b,-⟩ := A.move_right t at' tb hz (A.lh.trans_le h) hp
    refine ⟨B,r,?_⟩
    unfold width
    rw [l,b,e]
    linarith

end SplitGraph.Box
