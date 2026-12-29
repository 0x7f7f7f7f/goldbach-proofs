import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Guide
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.RationalCut

/-
SPDX-License-Identifier: Apache-2.0
A small change of crossing time suffices to obtain two neighboring rational
steps on opposite sides of a clopen separation of the frontier.
-/
namespace SepDims359
open Set PiNat

theorem vertical_zero_bump (D : Coloring) (z : Step) (p : Pt) (m : ℕ) :
    vertical D (z.bump p m 0) = vertical D z := by
  funext t
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply ContinuousMap.ext
  intro y
  change (z.bump p m 0).val y = z.val y
  simp [Step.bump_val]

namespace Wall
variable {D : Coloring} {B : Wall D}

structure State (g : B.Guide) (W : Set D.space) where
  z : Step
  t : ℝ
  cross : B.Crossing z t
  safe : g.point ∉ D.K t
  inside : vertical D z t ∈ W

variable (g : B.Guide) {W Z : Set D.space}
  (sp : Split B.border (reading g.point) 0 1 W Z)

include sp in
theorem initial_state : Nonempty (State g W) := by
  have l : ((0 : ℚ) : ℝ) ∈ B.L Step.start := by
    rw [Rat.cast_zero]
    exact B.zero _
  have r : ((1 : ℚ) : ℝ) ∈ B.R Step.start := by
    rw [Rat.cast_one]
    exact B.one _
  have h := (g.fit _ _ _ l r).2
  exact ⟨⟨Step.start,g.time Step.start 0 1,h,g.safe _ _ _,
    sp.small _ (B.on_border h) (Step.start_val g.point).le⟩⟩

private theorem nearby_times (s : State g W) (m : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ k ≥ m, ∃ f : ℚ → ℝ, f 0 = s.t ∧ ∀ d : ℚ,
      B.Crossing (s.z.bump g.point k d) (f d) ∧ g.point ∉ D.K (f d) ∧ dist (f d) s.t ≤ ε := by
  obtain ⟨a,b,l,r,close⟩ := B.near_crossing s.cross he
  obtain ⟨i,hi⟩ := g.sl s.z a l
  obtain ⟨j,hj⟩ := g.sr s.z b r
  let k := max m (max i j)
  let f (d : ℚ) := if d = 0 then s.t else g.time (s.z.bump g.point k d) a b
  refine ⟨k,le_max_left _ _,f,by simp [f],?_⟩
  intro d
  by_cases h : d = 0
  · subst d
    have eq : B.Crossing (s.z.bump g.point k 0) s.t := by
      unfold Crossing L R
      rw [vertical_zero_bump]
      exact s.cross
    simpa only [f,ite_eq_left rfl,dist_self] using And.intro eq (And.intro s.safe he.le)
  · have l' : (a : ℝ) ∈ B.L (s.z.bump g.point k d) :=
      hi k (le_max_of_le_right (le_max_left _ _)) d
    have r' : (b : ℝ) ∈ B.R (s.z.bump g.point k d) :=
      hj k (le_max_of_le_right (le_max_right _ _)) d
    obtain ⟨between,cross⟩ := g.fit _ _ _ l' r'
    simp only [f,ite_eq_right h]
    exact ⟨cross,g.safe _ _ _,close _ between⟩

private theorem adjacent {z : Step} {p : Pt} {k : ℕ} {a b : ℚ} (ab : a ≤ b)
    {ε : ℝ} (width : (b : ℝ) - a ≤ ε) :
    ∀ y, dist ((z.bump p k a).val y) ((z.bump p k b).val y) ≤ ε := by
  have le : (a : ℝ) ≤ b := by exact_mod_cast ab
  intro y
  rw [Step.bump_val,Step.bump_val]
  split
  · rw [Real.dist_eq,abs_of_nonpos (by linarith)]
    linarith
  · rw [dist_self]
    linarith

include sp in
theorem advance (s : State g W) (m : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ s' : State g W, Lift g.point m s.z s'.z ∧ dist s'.t s.t ≤ ε ∧
      ∃ v : Step, ∃ r : ℝ, vertical D v r ∈ Z ∧ dist r s.t ≤ ε ∧
        ∀ y, dist (s'.z.val y) (v.val y) ≤ ε := by
  have low : s.z.val g.point < 1 := by
    by_contra! big
    exact disjoint_left.mp sp.dis s.inside (sp.large _ (B.on_border s.cross) big)
  obtain ⟨k,mk,f,f0,info⟩ := nearby_times g s m ε he
  let q := 1 - s.z.read g.point
  have eq : s.z.val g.point + (q : ℝ) = 1 := by simp [q,Step.val]
  have hq : 0 < q := by
    have : 0 < (q : ℝ) := by linarith
    exact_mod_cast this
  let P (a : ℚ) := vertical D (s.z.bump g.point k a) (f a) ∈ W
  have yes : P 0 := by
    unfold P
    rw [f0,vertical_zero_bump]
    exact s.inside
  have no : ¬ P q := by
    have big : 1 ≤ (s.z.bump g.point k q).val g.point := by
      rw [Step.bump_center,eq]
    exact fun h => disjoint_left.mp sp.dis h (sp.large _ (B.on_border (info q).1) big)
  obtain ⟨a,b,ha,ab,hb,width,inside,outside⟩ := rational_cut P q hq yes no ε he
  have aq : (a : ℝ) ≤ q := by exact_mod_cast ab.trans hb
  have l := Lift.bump s.z g.point k ha (by linarith)
  have l' := (Lift.refl low.le m).trans l mk
  exact ⟨⟨s.z.bump g.point k a,f a,(info a).1,(info a).2.1,inside⟩,
    l',(info a).2.2,s.z.bump g.point k b,f b,
    (sp.cover (B.on_border (info b).1)).resolve_left outside,
    (info b).2.2,adjacent ab width⟩

end Wall
end SepDims359
