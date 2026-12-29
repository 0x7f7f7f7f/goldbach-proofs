import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Boxes

/-
SPDX-License-Identifier: Apache-2.0

Starting at the low endpoint, change the middle of a small cylinder
to the high endpoint. This leaves the prescribed layer. Freeze this
failure on a still smaller cylinder and on a parameter interval.
-/

noncomputable section
namespace SplitGraph.Box
open Set Topology Filter PiNat

variable {d : Detector}

theorem test_same (A : Box d) (t : ℚ) : Same d.p A.m A.u.eval (A.test t).eval :=
  A.u.put_same _ _ _

theorem test_in (A : Box d) (t : ℚ) {q : K} (hq : q ∈ cylinder d.p A.m) :
    (A.test t).eval q = (t : ℝ) := A.u.put_in _ _ _ hq

theorem inside {l r z : ℝ} (hz : z ∈ Ioo l r) :
    ∀ᶠ w in 𝓝 z, w ∈ Icc l r :=
  (Icc_mem_nhds hz.1 hz.2 : Icc l r ∈ 𝓝 z)

theorem escape (A : Box d) (n : ℕ) :
    ∃ B : Box d, B.Refines A ∧ A.m < B.m ∧ B.avoids n := by
  obtain ⟨z,zl,zr⟩ := exists_between A.lr
  have hz : z ∈ A.base := ⟨zl.le,zr.le⟩
  let u := A.test A.a
  have low : d.h (u.atPos z) < A.H :=
    (A.low (u.atPos z) hz (A.test_same _) (A.u.put_center _ _ _)).trans_lt A.lh
  obtain ⟨k,t⟩ := (d.test n).localize (u.atPos z) (Iio A.H) isOpen_Iio low
  let i := max k (A.m + 1)
  have mi : A.m < i := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
  let v := u.put d.p i A.b
  have ev : Same d.p i u.eval v.eval := u.put_same _ _ _
  have av : Same d.p A.m A.u.eval v.eval :=
    (A.test_same _).trans (ev.restrict mi.le)
  have high : A.H ≤ d.h (v.atPos z) :=
    A.high (v.atPos z) hz av (u.put_center _ _ _)
  have out : v.atPos z ∉ d.F n := by
    have h := t.self_of_nhds (v.atPos z) rfl (ev.restrict (le_max_left k (A.m+1)))
    exact h.resolve_right high.not_gt
  obtain ⟨j,g⟩ := (d.test n).miss _ out
  obtain ⟨l,r,lr,f⟩ := interval ((inside (show z ∈ Ioo A.l A.r from ⟨zl,zr⟩)).and g)
  let m := max i j
  have mm : A.m < m := mi.trans_le (le_max_left ..)
  let B : Box d := ⟨l,r,lr,m,v,A.a,A.b,A.ab,A.L,A.H,A.lh,
    fun y hy s => A.low y (f _ hy).1 (av.trans (s.restrict mm.le)),
    fun y hy s => A.high y (f _ hy).1 (av.trans (s.restrict mm.le))⟩
  refine ⟨B,⟨fun _ h => (f _ h).1,Subset.rfl,mm.le,av,?_⟩,mm,?_⟩
  · intro q hq _
    by_cases h : q ∈ cylinder d.p i
    · rw [show B.u.eval q = _ from u.put_in d.p i A.b h]
      exact right_mem_Icc.mpr A.ab.le
    · rw [show B.u.eval q = u.eval q from (ev q h).symm, show u.eval q = _ from A.test_in A.a hq]
      exact left_mem_Icc.mpr A.ab.le
  · intro y hy
    exact (f _ hy.1).2 y rfl (hy.2.restrict (le_max_right ..))

end SplitGraph.Box
