import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Detector
import Mathlib.Topology.Piecewise

/-
SPDX-License-Identifier: Apache-2.0

An interval of parameters and a cylinder of possible changes to the
background function. Two levels of the observable remain separated.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter TopologicalSpace PiNat

theorem cyl_clopen (p : K) (m : ℕ) : IsClopen (cylinder p m) := by
  refine ⟨?_,isOpen_cylinder _ _ _⟩
  rw [cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

open scoped Classical
def Step.put (u : Step) (p : K) (m : ℕ) (a : ℚ) : Step :=
  ⟨(cylinder p m).piecewise (fun _ => (a : ℝ)) u.val, by
    apply continuous_piecewise _ continuous_const.continuousOn u.property.1.continuousOn
    rw [(cyl_clopen p m).frontier_eq]
    simp, by
    intro q
    by_cases h : q ∈ cylinder p m
    · exact ⟨a,piecewise_eq_of_mem _ _ _ h⟩
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact u.property.2 q⟩

theorem Step.put_in (u : Step) (p : K) (m : ℕ) (a : ℚ) {q : K}
    (h : q ∈ cylinder p m) : (u.put p m a).eval q = (a : ℝ) :=
  piecewise_eq_of_mem _ (fun _ => (a : ℝ)) u.val h

theorem Step.put_center (u : Step) (p : K) (m : ℕ) (a : ℚ) :
    (u.put p m a).eval p = (a : ℝ) := u.put_in p m a (self_mem_cylinder p m)

theorem Step.put_same (u : Step) (p : K) (m : ℕ) (a : ℚ) :
    Same p m u.eval (u.put p m a).eval := fun _ h =>
  (piecewise_eq_of_notMem _ (fun _ => (a : ℝ)) u.val h).symm

theorem interval {z : ℝ} {P : ℝ → Prop} (e : ∀ᶠ t in 𝓝 z, P t) :
    ∃ l r : ℝ, l < r ∧ ∀ t ∈ Icc l r, P t := by
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨z,z+ε/2, by linarith, fun t ht => sub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2]

structure Box (d : Detector) where
  l : ℝ
  r : ℝ
  lr : l < r
  m : ℕ
  u : Step
  a : ℚ
  b : ℚ
  ab : (a : ℝ) < (b : ℝ)
  L : ℝ
  H : ℝ
  lh : L < H
  low : ∀ y : Y, pos y ∈ Icc l r → Same d.p m u.eval (read y) →
    read y d.p = (a : ℝ) → d.h y ≤ L
  high : ∀ y : Y, pos y ∈ Icc l r → Same d.p m u.eval (read y) →
    read y d.p = (b : ℝ) → H ≤ d.h y

namespace Box
variable {d : Detector}

def base (A : Box d) := Icc A.l A.r
def band (A : Box d) := Icc (A.a : ℝ) (A.b : ℝ)
def width (A : Box d) := (A.b : ℝ) - (A.a : ℝ)
def test (A : Box d) (t : ℚ) := A.u.put d.p A.m t

def exterior (A : Box d) (y : Y) : Prop :=
  pos y ∈ A.base ∧ Same d.p A.m A.u.eval (read y)

def avoids (A : Box d) (n : ℕ) : Prop := ∀ y, A.exterior y → y ∉ d.F n
def clear (A : Box d) (n : ℕ) : Prop :=
  ∀ z ∈ A.base, Safe n A.a A.b z

theorem width_pos (A : Box d) : 0 < A.width := sub_pos.mpr A.ab

structure Refines (B A : Box d) : Prop where
  base_sub : B.base ⊆ A.base
  band_sub : B.band ⊆ A.band
  length : A.m ≤ B.m
  same : Same d.p A.m A.u.eval B.u.eval
  bounds : ∀ q ∈ cylinder d.p A.m, q ∉ cylinder d.p B.m → B.u.eval q ∈ A.band

variable {A B C : Box d}

theorem Refines.refl (A : Box d) : A.Refines A :=
  ⟨Subset.rfl,Subset.rfl,le_rfl,fun _ _ => rfl,fun _ h hn => (hn h).elim⟩

theorem Refines.trans (h : C.Refines B) (g : B.Refines A) : C.Refines A := by
  refine ⟨h.base_sub.trans g.base_sub, h.band_sub.trans g.band_sub,
    g.length.trans h.length,g.same.trans (h.same.restrict g.length),?_⟩
  intro q hq nq
  by_cases qb : q ∈ cylinder d.p B.m
  · exact g.band_sub (h.bounds q qb nq)
  · rw [←h.same q qb]
    exact g.bounds q hq qb

theorem Refines.narrow (h : B.Refines A) : B.width ≤ A.width := by
  have ha := (h.band_sub (left_mem_Icc.mpr B.ab.le)).1
  have hb := (h.band_sub (right_mem_Icc.mpr B.ab.le)).2
  exact sub_le_sub hb ha

theorem Refines.outer (h : B.Refines A) {y : Y} (hy : B.exterior y) : A.exterior y :=
  ⟨h.base_sub hy.1,h.same.trans (hy.2.restrict h.length)⟩

theorem Refines.away (h : B.Refines A) {n : ℕ} (e : A.avoids n) : B.avoids n :=
  fun _ hy => e _ (h.outer hy)

theorem start (d : Detector) : ∃ A : Box d, A.width = 1 := by
  have op := isOpen_lt d.cont (continuous_const (y := (1/2 : ℝ)))
  have lo : zero.atPos 0 ∈ {y | d.h y < 1/2} := by
    change d.h _ < _
    rw [d.low]
    exact half_pos (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨m,e⟩ := open_stable_eq op lo d.p
  obtain ⟨l,r,lr,h⟩ := interval e
  let A : Box d := ⟨l,r,lr,m,zero,0,1,by norm_num,1/2,1,by norm_num,
    fun y hy s f => le_of_lt (h _ hy y rfl s (by change read y d.p = 0; simpa using f)),
    fun y _ _ f => (d.high y (by simpa using f)).ge⟩
  exact ⟨A,by simp [width,A]⟩

end Box
end SplitGraph
