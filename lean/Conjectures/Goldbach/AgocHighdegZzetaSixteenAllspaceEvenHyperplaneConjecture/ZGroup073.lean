import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup072

-- SPDX-License-Identifier: Apache-2.0

section
-- PivotFees
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable (p : ProductData) {x y v : ℝ}

/-- The only score range where the two independent ray estimates can both
lose their margin. -/
def critical (x : ℝ) := 1/8-2*p.θ ≤ x ∧ x ≤ 1/8+p.θ/4
def missed (v : ℝ) : ℝ := if 1-p.mesh ≤ v then 0 else 1
def finePay (x : ℝ) : ℝ := (1+2*p.θ)*(x-p.mesh)

lemma theta_tiny : p.θ ≤ 1/100000000000 := by linarith only [p.little,p.small]
lemma mesh_tiny : p.mesh ≤ p.θ/1000000 := by
  have hd := mul_le_mul_of_nonneg_left p.small p.gain.le
  linarith only [p.ht,p.cut,hd,p.gain]

lemma fine_miss (h : p.critical x) :
    p.finePay x - 8*p.θ ≤ p.finePay (1/8-3*p.θ-2*p.mesh) := by
  have hl : 0 ≤ 1+2*p.θ := by linarith only [p.gain]
  have h₁ : x-(1/8-3*p.θ-2*p.mesh) ≤ 4*p.θ := by linarith only [h.2,p.mesh_tiny,p.gain]
  have h₂ : 1+2*p.θ ≤ 2 := by linarith only [p.gl]
  unfold finePay
  linarith only [mul_le_mul_of_nonneg_left h₁ hl,mul_le_mul_of_nonneg_right h₂ p.gain.le]

lemma critical_gain (h : p.critical x) :
    x+2*p.mesh ≤ p.rate*(p.finePay x-8*p.θ*(200*p.θ)) := by
  have hb : 1/10 ≤ x-p.mesh := by linarith only [h.1,p.mesh_tiny,p.theta_tiny]
  have hr : 0 ≤ 1-p.θ := by linarith only [p.gl]
  have h₁ : 1+p.θ/2 ≤ p.rate*(1+2*p.θ) := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_left p.gl p.gain.le,
      mul_pos p.gain p.gap.pos,p.gap.pos]
  have h₂ : p.rate ≤ 2 := by unfold rate;linarith only [p.gain,p.gap.fine]
  have h₃ : p.rate*(8*p.θ*(200*p.θ)) ≤ p.θ/1000 := by
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg p.θ),
      mul_le_mul_of_nonneg_left p.theta_tiny p.gain.le,p.gain]
  unfold finePay
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x-p.mesh by linarith only [hb]),
    mul_le_mul_of_nonneg_left hb p.gain.le,p.mesh_tiny,p.gain,h₃]

lemma pivot_bounds (h : p.critical x) (hy : y ≤ x+2*p.mesh) :
    y ≤ 1-p.σ/2 ∧ p.waste^2 ≤ 1/8-3*p.θ ∧ 1/8-3*p.θ ≤ x := by
  have hw : p.waste^2/2 ≤ 1/2000 := p.ms
  exact ⟨by linarith only [hy,h.2,p.mesh_tiny,p.theta_tiny,p.small],
    by linarith only [hw,p.theta_tiny],by linarith only [h.1,p.gain]⟩

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- PivotGate
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Sixteen.WedgeGrid (localValue)
namespace ProductData
variable {p : ProductData} {c : Tariff p} {x y v : ℝ}
  {R : Type} [Fintype R] [Nonempty R] {f : R → c.Index → ℝ}

structure Rounds (c : Tariff p) (y : ℝ) (f : R → c.Index → ℝ) : Prop where
  span : ∀ r i, f r i ∈ Set.Icc (0:ℝ) 1
  live : ∀ r i, f r i ≠ 0 → c.x i ≤ y
  full : ∀ r i, ¬ p.critical (c.x i) → c.x i+p.mesh ≤ y → 1-p.mesh ≤ f r i
  pivot : ∀ i, p.critical (c.x i) → c.x i+p.mesh ≤ y →
    (𝔼 r, p.missed (f r i)) ≤ 200*p.θ

namespace Rounds
variable (h : Rounds c y f)
include h

omit [Nonempty R] in
lemma off (hy : y ≤ 1-p.σ/2) (r : R) (i : c.Index) :
    (1+2*p.θ)*(c.x i*f r i) ≤ localValue c.pay (stagger (f r)) := by
  rw [← mul_assoc]
  have hn : 0 ≤ 1+2*p.θ := by linarith only [p.gain]
  refine stagger_floor (h.span r) c.low i (mul_nonneg hn (c.xp i).le) ?_
  intro j hj hnz
  rw [Tariff.pay,label,ite_eq_left (((h.live r j hnz).trans hy))]
  exact mul_le_mul_of_nonneg_left (c.decreasing hj) hn

omit [Nonempty R] in
lemma pay (hy : y ≤ 1-p.σ/2) (r : R) (i : c.Index)
    (hg : 1-p.mesh ≤ f r i) :
    p.finePay (c.x i) ≤ localValue c.pay (stagger (f r)) := by
  refine le_trans ?_ (h.off hy r i)
  unfold finePay
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [p.gain])
  linarith only [mul_le_mul_of_nonneg_left hg (c.xp i).le,
    mul_le_of_le_one_left p.hp.le (c.upper i)]

omit [Nonempty R] in
lemma alternate (i : c.Index) (hc : p.critical (c.x i)) (hi : c.x i+p.mesh ≤ y)
    (hj : y ≤ c.x i+2*p.mesh) (r : R) :
    p.finePay (c.x i) - 8*p.θ ≤ localValue c.pay (stagger (f r)) := by
  obtain ⟨hy,hb,ht⟩ := p.pivot_bounds hc hj
  obtain ⟨j,hl,hu⟩ := c.locates _ hb (by linarith only [p.gain])
  have ha : ¬p.critical (c.x j) := fun hh => by linarith only [hl,hh.1,p.hp,p.gain]
  have hg := h.full r j ha (by linarith only [hl,hi,ht,p.hp])
  refine (p.fine_miss hc).trans (le_trans ?_ (h.pay hy r j hg))
  unfold finePay
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) (by linarith only [p.gain])

lemma cover (i : c.Index) (hc : p.critical (c.x i)) (hi : c.x i+p.mesh ≤ y)
    (hj : y ≤ c.x i+2*p.mesh) :
    y ≤ p.rate*(𝔼 r, localValue c.pay (stagger (f r))) := by
  refine hj.trans ((p.critical_gain hc).trans (mul_le_mul_of_nonneg_left ?_ p.rl))
  have hr := h.pivot i hc hi
  refine le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hr (by linarith only [p.gain])) _) ?_
  rw [mul_expect,← expect_const (univ_nonempty (α:=R)) (p.finePay (c.x i)),
    ← expect_sub_distrib]
  refine expect_le_expect fun r _ => ?_
  unfold missed
  split
  next hg =>
    rw [mul_zero,sub_zero]
    exact h.pay (p.pivot_bounds hc hj).1 r i hg
  rw [mul_one]
  exact h.alternate i hc hi hj r

end Rounds
end ProductData

end
end Sixteen.Front.Bridge

end

section
-- PivotTotal
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Sixteen.WedgeGrid (localValue)
namespace ProductData.Rounds
variable {p : ProductData} {c : Tariff p} {x y v : ℝ}
  {R : Type} [Fintype R] [Nonempty R] {f : R → c.Index → ℝ}
  (h : Rounds c y f)
include h

omit [Nonempty R] in
lemma ordinary (i : c.Index) (hc : ¬ p.critical (c.x i)) (hi : c.x i+p.mesh ≤ y)
    (hj : y ≤ c.x i+2*p.mesh) (g : p.Gated p.crown y v) (r : R) :
    y ≤ p.rate * localValue c.pay (stagger (f r)) + p.fee*(p.crown*v) := by
  have hg : p.Gated (c.x i) y (f r i) :=
    ⟨h.span r i,h.live r i,h.full r i hc⟩
  have hx := hg.cost (c.lower i) (c.upper i) hi hj
  have hl := mul_nonneg (c.xp i).le (h.span r i).1
  by_cases ho : y ≤ 1-p.σ/2
  · refine hx.trans (le_add_of_le_of_nonneg ?_ (mul_nonneg p.fl
      (mul_nonneg p.crown_pos.le g.range.1)))
    exact (mul_le_mul_of_nonneg_right p.off_rate hl).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.off ho r i) p.rl)
  have hv : 1-p.σ ≤ v := by
    have hh : p.crown+p.mesh ≤ y := by unfold crown; linarith only [ho,p.hs]
    linarith only [p.hs,p.pos,g.full hh]
  have hu : c.x i * f r i ≤ localValue c.pay (stagger (f r)) :=
    stagger_floor (h.span r) c.low i (c.xp i).le fun j hji _ =>
      (c.decreasing hji).trans (c.floor j)
  have hw : p.crown*(1-p.σ)*(c.x i*f r i) ≤ p.crown*v :=
    (mul_le_of_le_one_right (mul_nonneg p.crown_pos.le p.crown_pos.le)
      ((mul_le_of_le_one_right (c.xp i).le (h.span r i).2).trans (c.upper i))).trans
        (mul_le_mul_of_nonneg_left hv p.crown_pos.le)
  refine hx.trans ((mul_le_mul_of_nonneg_right p.peak_rate hl).trans ?_)
  rw [add_mul,mul_assoc p.fee]
  exact add_le_add (mul_le_mul_of_nonneg_left hu p.rl) (mul_le_mul_of_nonneg_left hw p.fl)

lemma balance (g : p.Gated p.crown y v) (ht : y ≤ 1) :
    y ≤ p.rate * (𝔼 r, localValue c.pay (stagger (f r))) +
      p.fee*(p.crown*v) + min y (p.waste^2) := by
  have hv := mul_nonneg p.fl (mul_nonneg p.crown_pos.le g.range.1)
  rcases le_total (p.waste^2) y with hy|hy
  · rw [min_eq_right hy]
    refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
    obtain ⟨i,hi,hj⟩ := c.locates y hy ht
    by_cases hc : p.critical (c.x i)
    · exact le_add_of_le_of_nonneg (h.cover i hc hi hj) hv
    rw [mul_expect,← expect_const (univ_nonempty (α:=R)) (p.fee*(p.crown*v)),
      ← expect_add_distrib,← expect_const (univ_nonempty (α:=R)) y]
    exact expect_le_expect fun r _ => h.ordinary i hc hi hj g r
  rw [min_eq_left hy]
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg p.rl
    (expect_nonneg fun r _ => sum_nonneg fun i _ =>
      mul_nonneg (c.low i) (stagger_nn (h.span r) i))) hv)

end ProductData.Rounds

end
end Sixteen.Front.Bridge

end

section
-- PivotEarn
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Sixteen.WedgeGrid (localValue)
namespace ProductData.Board
variable {p : ProductData} {c : Tariff p} {n : ℕ} [Fintype (Γ n)]
  {R : Type} [Fintype R] [Nonempty R] {y : Dual (Γ n) → ℝ}
  {b : R → Board c y}

theorem select (h : ∀ ξ, Rounds c (y ξ) (fun r => (b r).f ξ))
    (hy : ∀ ξ, y ξ ≤ 1) (P : Γ n → ℂ) :
    ∃ r, (b r).Earned P := by
  obtain ⟨r,_,hr⟩ := exists_le_of_le_expect (univ_nonempty (α:=R))
    (le_refl (𝔼 r, collected c.pay (b r).ψ P))
  refine ⟨r,?_⟩
  unfold Earned
  refine le_trans ?_ (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hr p.rl) _) _)
  unfold collected Slide.floorCost pool
  rw [expect_comm]
  simp_rw [← Finset.expect_mul]
  rw [mul_expect,mul_expect,mul_expect,← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  have he := (h ξ).balance ((b r).peak ξ) (hy ξ)
  simpa only [Board.ψ,add_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖fiberFourier P ξ‖)

end ProductData.Board

end
end Sixteen.Front.Bridge

end

section
-- PivotMiss
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable {p : ProductData} {v x y : ℝ} {R : Type} [Fintype R] [Nonempty R]
  {f g a : R → ℝ}

lemma missed_nn (p : ProductData) (v : ℝ) : p.missed v ∈ Set.Icc (0:ℝ) 1 := by
  unfold missed
  split <;> simp

lemma no_miss (p : ProductData) (h : 1-p.mesh ≤ v) : p.missed v = 0 := ite_eq_left h

lemma local_misses (hy : 1/8-2*p.θ ≤ y)
    (ha : y ≤ 𝔼 r, a r) (ht : ∀ r, a r ≤ 1)
    (hg : ∀ r, 0 ≤ g r) (h₁ : ∀ r, 1/8+p.θ ≤ a r → 1/2 ≤ g r)
    (hf : ∀ r, 1/10 ≤ a r → 1-p.mesh ≤ f r) (h₂ : (𝔼 r, g r) ≤ p.θ) :
    (𝔼 r, p.missed (f r)) ≤ 200*p.θ := by
  have hl : (𝔼 r, a r) + 1/40*(𝔼 r, p.missed (f r)) ≤ 1/8+p.θ + 2*(𝔼 r, g r) := by
    rw [mul_expect,mul_expect,← expect_add_distrib,
      ← expect_const (univ_nonempty (α:=R)) (1/8+p.θ),← expect_add_distrib]
    refine expect_le_expect fun r _ => ?_
    rcases le_total (a r) (1/10) with h|h
    · linarith only [h,(p.missed_nn (f r)).2,p.gain,hg r]
    rw [p.no_miss (hf r h),mul_zero,add_zero]
    rcases le_total (a r) (1/8+p.θ) with h|h
    · linarith only [h,hg r]
    linarith only [h₁ r h,ht r,p.gain]
  linarith only [hy,ha,hl,h₂]

lemma no_misses (p : ProductData) (h : ∀ r, 1-p.mesh ≤ f r) :
    (𝔼 r, p.missed (f r)) ≤ 200*p.θ := by
  simp_rw [fun r => p.no_miss (h r)]
  rw [expect_const univ_nonempty]
  linarith only [p.gain]

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- PivotDeck
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable {p : ProductData} {P : Deck} {U : Batch} {d τ : ℝ} {b : ℕ}
  {w : P.W.I → P.S.I → ℝ}

lemma raised (h : P.Accurate U d τ) (hd : 0 < d)
    (hw : ∀ i j, w i j ∈ Set.Icc (0:ℝ) 1)
    (hl : d ≤ 𝔼 i, 𝔼 j, w i j) (b : ℕ) :
    1 - vote b (splitDraw w) ≤ (1-d^2/2)^b := by
  have he : d^2/2 ≤ 𝔼 t, splitDraw w t := by
    linarith only [splitDraw_mean hw,h.2.1,pow_le_pow_left₀ hd.le hl 2]
  unfold vote
  rw [sub_sub_cancel]
  exact pow_le_pow_left₀
    (sub_nonneg.mpr (expect_le univ_nonempty fun t _ => (splitDraw_bound hw t).2))
    (sub_le_sub_left he 1) _

open WedgeGrid
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {ξ : AddChar G ℂ} {x : ℝ} {f : P.W.I × P.S.I → ℝ}

theorem pivot_deck (h : P.Accurate U d τ) (hd : 0 < d) (he : d ≤ p.θ)
    (hh : p.critical x) (hy : x ≤ U.intensity φ z ξ)
    (hw : ∀ i j, w i j ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ i j, 1/8+p.θ ≤ P.V.intensity φ (z*(P.scale i j:O)) ξ → 1/2 ≤ w i j)
    (ha : ∀ r : P.W.I × P.S.I,
      1/10 ≤ P.V.intensity φ (z*(P.scale r.1 r.2:O)) ξ → 1-p.mesh ≤ f r)
    (hc : 1 - vote b (splitDraw w) ≤ (1-d^2/2)^b → ∀ r, 1-p.mesh ≤ f r) :
    (𝔼 r, p.missed (f r)) ≤ 200*p.θ := by
  rcases le_total d (𝔼 i, 𝔼 j, w i j) with hl|hl
  · exact p.no_misses (hc (raised h hd hw hl _))
  refine local_misses (hh.1.trans hy)
    (a:=fun r : P.W.I × P.S.I => P.V.intensity φ (z*(P.scale r.1 r.2:O)) ξ)
    (g:=fun r => w r.1 r.2) ?_ (fun _ => Batch.intensity_le _ _ _ _)
    (fun r => (hw _ _).1) (fun r => hg _ _) ha ?_
  · rw [univ_pairs]
    exact h.mean _ _ _
  rw [univ_pairs]
  exact hl.trans he

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- SideStat
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Project.Beside
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Sixteen.Front.Sieve Sixteen.WedgeWalk
variable {A J : Row} {g : Row → ℝ} {D k n s q : ℕ} {L r ε m δ t : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
  {F : Ideal O → Type} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : V → ∀ P, F P}


def stat (A : Row) (g : Row → ℝ) (x : ↥A.powerset) := g x.val

lemma stat_mean (A : Row) (g : Row → ℝ) :
    avg (atomLaw A) (stat A g) = selMean A g := by
  exact sum_attach A.powerset (fun a => selLaw A a * g a)

lemma stat_fourth (hs : RangeInfo A L) (hg : Centered A D L g) :
    avg (atomLaw A) (fun x => (stat A g x)^4) ≤ 2*L^walkPower 2 := by
  let l : Slot 2 → Unit := fun _ => ()
  have hu := independent_cost hs hg false l
  have hi : selIndependent A (walk A g false l) =
      avg (atomLaw A) (fun x => (stat A g x)^4) := by
    unfold selIndependent avg
    let e : (Unit → ↥A.powerset) ≃ ↥A.powerset :=
      ⟨fun f => f (),fun v _ => v,fun f => funext fun x => by cases x; rfl,fun _ => rfl⟩
    refine Fintype.sum_equiv e _ _ fun f => ?_
    simp [e,atomLaw,stat,walk,model,l]
    left
    ring
  rw [← hi]
  exact (le_abs_self _).trans hu

def swap4 : Slot 2 ≃ Fin 4 :=
  Fintype.equivOfCardEq (by simp [Slot])

def track (l : Fin 4 → V) (s : Slot 2) := l (swap4 s)

omit [Fintype V] in
lemma grouping (X Y : V → ℝ) (l : Fin 4 → V) :
    (∏ i, X (l i)) = model false X Y (track l) := by
  rw [← Equiv.prod_comp swap4 (fun i => X (l i)),Fintype.prod_prod_type]
  simp [model,track,prod_mul_distrib]
  ring

lemma fourth (A : Row) (g : Row → ℝ) (l : Fin 4 → V) :
    selIndependent A (walk A g false (track l)) =
      avg (repeatLaw (atomLaw A)) (fun x => ∏ i, stat A g (x (l i))) := by
  unfold selIndependent avg
  exact sum_congr rfl fun x _ => congrArg ((∏ v, selLaw A (x v).val) * ·)
    (grouping (fun v => stat A g (x v)) (fun _ => variance A g) l).symm

end
end Sixteen.Front.Project.Beside

end

section
-- SideGate
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Project.Beside
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Sixteen.Front.Sieve Sixteen.WedgeWalk
variable {A J : Row} {g : Row → ℝ} {D k n s q : ℕ} {L r ε m δ t : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
  {F : Ideal O → Type} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : V → ∀ P, F P}


def guard (y : V → ∀ P, F P) (z : PrimeDraw F J) (v : V) : ℝ :=
  if ∀ P, z P ≠ y v P.val then 1 else 0

lemma guard_bound (z : PrimeDraw F J) (v : V) : |guard y z v| ≤ 1 := by
  unfold guard
  split <;> simp

lemma guard_product (y : V → ∀ P, F P) (z : PrimeDraw F J) (l : Fin 4 → V) :
    (∏ k, guard y z (l k)) = miss (unitTargets (univ.image (track l)) y) z := by
  by_cases h : ∀ P, z P ∉ unitTargets (univ.image (track l)) y P.val
  · rw [miss,ite_eq_left h]
    refine prod_eq_one fun k _ => ?_
    rw [guard,ite_eq_left]
    intro P he
    have ht : l k ∈ univ.image (track l) :=
      mem_image.mpr ⟨swap4.symm k,mem_univ _,by simp [track]⟩
    exact h P (mem_image.mpr ⟨_,ht,he.symm⟩)
  rw [miss,ite_eq_right h]
  push Not at h
  obtain ⟨P,hP⟩ := h
  obtain ⟨v,hv,he⟩ := mem_image.mp hP
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  refine prod_eq_zero (mem_univ (swap4 i)) (ite_eq_right ?_)
  exact fun ht => ht P he.symm

def idealX (A : Row) (g : Row → ℝ) (y : V → ∀ P, F P) (z : PrimeDraw F J)
    (x : V → ↥A.powerset) (v : V) := guard y z v * stat A g (x v)

lemma ideal_moment (J A : Row) (g : Row → ℝ) (y : V → ∀ P, F P) (l : Fin 4 → V) :
    avg (drawLaw F J) (fun z => avg (repeatLaw (atomLaw A)) (fun x =>
      ∏ i, idealX A g y z x (l i))) =
    noHitMass F (unitTargets (univ.image (track l)) y) J *
      selIndependent A (walk A g false (track l)) := by
  simp only [idealX,prod_mul_distrib,guard_product,avg_factor,← fourth]
  rw [← miss_mass]
  simp only [avg,Finset.sum_mul,mul_assoc]

def flatPrice (N : ℕ) (r L : ℝ) :=
  (N:ℝ)*(penalty 1 r * (2^4*(2*L^walkPower 2)))

theorem ideal_price (hp : Compression H r) (hs : RangeInfo A L)
    (hg : Centered A D L g) (y : V → ∀ P, F P) (J : Row) :
    avg (drawLaw F J) (fun z => avg (repeatLaw (atomLaw A))
      (fun x => pulse H (idealX A g y z x) 4)) ≤ flatPrice (Fintype.card V) r L := by
  exact (Law.draw F J).avg_le fun z =>
    independent_trace (s:=1) hp (Law.atom hs.prime)
      ((stat_mean A g).trans hg.mean) (guard_bound (y:=y) z) (stat_fourth hs hg)

end
end Sixteen.Front.Project.Beside

end

section
-- SideMoment
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Project.Beside
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Sixteen.Front.Sieve Sixteen.WedgeWalk
variable {A J : Row} {g : Row → ℝ} {D k n s q : ℕ} {L r ε m δ t : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
  {F : Ideal O → Type} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : V → ∀ P, F P}


variable [Fintype (Γ n)] {B M H₀ : ℕ} {d : V × Unit → O}

def target (d : V × Unit → O) (v : V) := aim d (v,())

def realX (n : ℕ) [Fintype (Γ n)] (A J : Row) (g : Row → ℝ) (d : V × Unit → O) :=
  placeX J A g (readPlaces (n:=n)) (target d)

theorem transfer (hq : 1 ≤ q) (hr : Regime n A J D 2 k H₀ B M L ε m)
    (hd : Clear A d) (hg : Centered A D L g) (l : Fin 4 → V) :
    |(∑ x, uniform n x * ∏ i, realX n A J g d x (l i)) -
      avg (drawLaw ResField J) (fun z => avg (repeatLaw (atomLaw A))
        (fun u => ∏ i, idealX A g (target d) z u (l i)))| ≤
    L^walkPower 2 * strongGap L 2 k q ε m := by
  have h := hr.sample hd
  have hy (p) (hp : p ∈ A) : Function.Injective (fun v => target d v p) :=
    fun v w e => congrArg Prod.fst (h.injective p hp e)
  rw [ideal_moment]
  have h₁ := walk_compare (a:=readPlaces (n:=n)) hq h.large.scale h.large.prime
    h.large.size h.small.prime h.small.size h.separate hg h.size hy h.nn h.err h.price
    h.size_nn h.count false (track l)
  have he : (∑ x, uniform n x * ∏ i, realX n A J g d x (l i)) =
      models false univ (uniform n) (placeX J A g readPlaces (target d))
        (placeY J A g readPlaces (target d)) (track l) := by
    exact sum_congr rfl fun x _ => congrArg (uniform n x * ·)
      (grouping (realX n A J g d x)
        (placeY J A g (readPlaces (n:=n)) (target d) x) l)
  rw [he]
  exact h₁

def price (N : ℕ) (r L : ℝ) (k q : ℕ) (ε m : ℝ) :=
  flatPrice N r L + (N:ℝ)^4 * (L^walkPower 2 * strongGap L 2 k q ε m)

theorem moment [Nonempty V] (hq : 1 ≤ q) (hr : Regime n A J D 2 k H₀ B M L ε m)
    (hd : Clear A d) (hp : Compression H r) (hg : Centered A D L g) :
    (∑ x, uniform n x * ‖pinch H (realX n A J g d x)‖^4) ≤
      price (Fintype.card V) r L k q ε m := by
  refine le_trans (b:=∑ x, uniform n x * pulse H (realX n A J g d x) 4) ?_ ?_
  · exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (trace_even (pinch_hermitian _ _) 2) ((hr.sample hd).nn x hx)
  exact (pulse_compare hp (transfer hq hr hd hg)).trans
    (add_le_add_left (ideal_price hp hr.large hg (target d) J) _)

end
end Sixteen.Front.Project.Beside

end

section
-- SideCost
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Project.Beside
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Sixteen.Front.Sieve Sixteen.WedgeWalk
variable {A J : Row} {g : Row → ℝ} {D k n s q : ℕ} {L r ε m δ t : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
  {F : Ideal O → Type} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : V → ∀ P, F P}


lemma op_sq (H : Matrix V V ℂ) (h : V → ℂ) {a : ℝ} (ha : ‖H‖ ≤ a) :
    sqVol (H *ᵥ h) ≤ a^2 * sqVol h := by
  let p : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm h
  let l : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm (H *ᵥ p)
  have hb : ‖l‖ ≤ a*‖p‖ := (H.l2_opNorm_mulVec p).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have he := pow_le_pow_left₀ (norm_nonneg l) hb 2
  rw [mul_pow,l.norm_sq_eq,p.norm_sq_eq] at he
  exact he

lemma project_cost {X : V → ℝ} (hh : ‖pinch H X‖ ≤ δ) (h k : V → ℂ) :
    ‖form X (H *ᵥ h) (H *ᵥ k)‖ ≤ δ/2*(sqVol h+sqVol k) := by
  have he : form X (H *ᵥ h) (H *ᵥ k) = star h ⬝ᵥ (pinch H X *ᵥ k) := by
    rw [pinch,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec]
    simp [form,dotProduct,diagX,Matrix.mulVec_diagonal]
  rw [he]
  exact dot_scaled h _ k ((norm_nonneg _).trans hh) (op_sq _ _ hh)

lemma local_cost {X : V → ℝ} {R C T : ℝ}
    (hp : Compression H r) (hh : ‖pinch H X‖ ≤ δ) (hx : ∀ v, |X v| ≤ R)
    (hC : 0 ≤ C) (hT : 0 < T) (hr : R^2 ≤ C*T) (h k : V → ℂ) :
    ‖form X h k‖ ≤ (δ/2+T)*(sqVol h+sqVol k) +
      C*(sqVol (spill H h)+sqVol (spill H k)) := by
  have hm := project_cost hh h k
  have hc := op_sq H h hp.norm
  rw [one_pow,one_mul] at hc
  rw [form_split X h k (H *ᵥ h) (H *ᵥ k)]
  refine (norm_add_le _ _).trans ?_
  rw [form_swap X (H *ᵥ h) (k-H *ᵥ k)]
  refine (add_le_add (norm_add_le _ _)
    (form_price (k-H *ᵥ k) (H *ᵥ h) hx hC hT hr)).trans ?_
  unfold spill
  linarith only [hm,form_price (h-H *ᵥ h) k hx hC hT hr,mul_le_mul_of_nonneg_left hc hT.le]

end
end Sixteen.Front.Project.Beside

end

section
-- SideGlobal
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Project.Beside
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Sixteen.Front.Sieve Sixteen.WedgeWalk
variable {A J : Row} {g : Row → ℝ} {D k n s q : ℕ} {L r ε m δ t : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
  {F : Ideal O → Type} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : V → ∀ P, F P}


variable {G : Type} [AddCommGroup G] [Fintype G] {α : V → G}
  {f u : G → ℂ} {R C T R₁ R₂ Z η : ℝ} {X : G → ℝ} {S : Finset G}

def translated (α : V → G) (X : G → ℝ) (x : G) (v : V) := X (x+α v)

lemma sliding (α : V → G) (X : G → ℝ) (f u : G → ℂ) :
    (Fintype.card V:ℝ)*‖form X f u‖ ≤
    ∑ x, ‖form (translated α X x) (slide α f x) (slide α u x)‖ := by
  refine le_trans ?_ (norm_sum_le _ _)
  have h (v : V) : ∑ x, star (slide α f x v) *
      ((translated α X x v:ℂ)*slide α u x v) = form X f u :=
    Equiv.sum_comp (Equiv.addRight _) (fun x => star (f x) * ((X x:ℂ)*u x))
  unfold form
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  exact le_rfl

lemma total_slide (α : V → G) (f : G → ℂ) :
    ∑ x, sqVol (slide α f x) = Fintype.card V * sqVol f := by
  unfold sqVol
  rw [sum_comm]
  have h (v : V) : ∑ x, ‖slide α f x v‖^2 = ∑ x, ‖f x‖^2 :=
    Equiv.sum_comp (Equiv.addRight _) (fun x => ‖f x‖^2)
  simp [h]

def bill (a C : ℝ) (H : Matrix V V ℂ) (h k : V → ℂ) :=
  a*(sqVol h+sqVol k)+C*(sqVol (spill H h)+sqVol (spill H k))

lemma sum_bill (hf : Captured H α f η R₁) (hu : Captured H α u η R₂)
    (a : ℝ) (hc : 0 ≤ C) :
    (∑ x, bill a C H (slide α f x) (slide α u x)) ≤
    Fintype.card V * ((a+C*η)*(sqVol f+sqVol u)+C*(R₁+R₂)) := by
  simp only [bill,sum_add_distrib,← Finset.mul_sum,total_slide]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add hf hu) hc) _).trans_eq ?_
  ring

theorem control [Nonempty V] (hp : Compression H r)
    (hx : ∀ x, |X x| ≤ R) (hf : Bounded f Z) (hu : Bounded u Z)
    (hd : 0 ≤ δ) (hC : 0 ≤ C) (hT : 0 < T) (hr : R^2 ≤ C*T)
    (hf' : Captured H α f η R₁) (hu' : Captured H α u η R₂)
    (h : ∀ x ∉ S, ‖pinch H (translated α X x)‖ ≤ δ) :
    ‖form X f u‖ ≤ (δ/2+T+C*η)*(sqVol f+sqVol u)+C*(R₁+R₂)+S.card*(Z*(R*Z)) := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card V:ℝ) by positivity)
  have hb := add_le_add_left (sum_bill hf' hu' (δ/2+T) hC)
    ((S.card:ℝ)*(Fintype.card V*(Z*(R*Z))))
  refine (sliding α X f u).trans (le_trans ?_ (hb.trans_eq (by ring)))
  rw [← nsmul_eq_mul,← sum_const,show S = univ.filter (· ∈ S) from by simp, sum_filter]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split
  · refine (form_trivial (fun _ => hx _) (fun _ => hf _) (fun _ => hu _)).trans
      (le_add_of_nonneg_left ?_)
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (sqVol_nonneg _) (sqVol_nonneg _)))
      (mul_nonneg hC (add_nonneg (sqVol_nonneg _) (sqVol_nonneg _)))
  next he =>
    rw [add_zero]
    exact local_cost hp (h x he) (fun _ => hx _) hC hT hr _ _

end
end Sixteen.Front.Project.Beside

end

section
-- SideTail
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Project.Beside
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Sixteen.Front.Sieve Sixteen.WedgeWalk
variable {A J : Row} {g : Row → ℝ} {D k n s q : ℕ} {L r ε m δ t : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
  {F : Ideal O → Type} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : V → ∀ P, F P}


variable [Fintype (Γ n)] {B M H₀ W l j : ℕ} {d : V × Unit → O} {α : V → O} {c : O}
  {f h : Γ n → ℂ} {R C T R₁ R₂ Z η : ℝ}

def fail (H : Matrix V V ℂ) (A J : Row) (g : Row → ℝ) (d : V × Unit → O)
    (δ : ℝ) (x : Γ n) : Prop := δ ≤ ‖pinch H (realX n A J g d x)‖

theorem tail [Nonempty V] (hq : 1 ≤ q) (hr : Regime n A J D 2 k H₀ B M L ε m)
    (hd : Clear A d) (hp : Compression H r) (hg : Centered A D L g) (hδ : 0 < δ) :
    (↑(univ.filter (fail (n:=n) H A J g d δ)).card:ℝ) ≤
      (Fintype.card (Γ n):ℝ) * (price (Fintype.card V) r L k q ε m / δ^4) := by
  have he := (tail_markov (s:=2) univ (uniform n) ((hr.sample hd).nn)
    (fun x => ‖pinch H (realX n A J g d x)‖) (fail H A J g d δ) hδ.le
    (fun _ _ hs => hs)).trans (moment hq hr hd hp hg)
  simp only [uniform,sum_const,nsmul_eq_mul] at he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Γ n))) using 1
  field_simp

abbrev origin0 := (fun _ : Unit => (0:O))

def holes (H : Matrix V V ℂ) (A J : Row) (g : Row → ℝ)
    (α : V → O) (c : O) (n : ℕ) [Fintype (Γ n)] (δ : ℝ) : Finset (Γ n) :=
  univ.filter (fun x => ¬ Interior α origin0 x) ∪
    univ.filter (fail H A J g (offsets α origin0 c) δ)

lemma outside (ha : ∀ p ∈ A, Prime p) (hj : ∀ p ∈ J, Prime p)
    (x : Γ n) (hx : x ∉ holes H A J g α c n δ) :
    ‖pinch H (translated (onGrid n α) (tiled A J g c) x)‖ ≤ δ := by
  simp only [holes,mem_union,mem_filter,mem_univ,true_and,not_or,not_not,fail] at hx
  have he : translated (onGrid n α) (tiled A J g c) x =
      realX n A J g (offsets α origin0 c) x := by
    funext v
    have h := congrFun (sheet_eq ha hj g hx.1 c) (v,())
    simp only [realSheet,translated,onGrid,origin0,map_zero,add_zero] at h ⊢
    rw [h]
    simp only [realX,placeX,unitAvoids,largeHits,target]
    congr 1
  rw [he]
  exact le_of_not_ge hx.2

lemma count [Nonempty V] (hq : 1 ≤ q) (hr : Regime n A J D 2 k H₀ B M L ε m)
    (hd : Clear A (offsets α origin0 c)) (hp : Compression H r)
    (hg : Centered A D L g) (hδ : 0 < δ) (hw : ∀ v, CMGold.ht (α v) ≤ W) :
    (↑(holes H A J g α c n δ).card:ℝ) ≤ (Fintype.card (Γ n):ℝ) *
      (64*W/n + price (Fintype.card V) r L k q ε m / δ^4) := by
  unfold holes
  have he := margin (n:=n) (W:=W) α origin0 (fun v _ => by simpa [origin0] using hw v)
  rw [mul_add]
  refine le_trans ?_ (add_le_add he (tail hq hr hd hp hg hδ))
  exact_mod_cast card_union_le _ _

end
end Sixteen.Front.Project.Beside

end

section
-- SideBound
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Project.Beside
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Sixteen.Front.Sieve Sixteen.WedgeWalk
variable {A J : Row} {g : Row → ℝ} {D k n s q : ℕ} {L r ε m δ t : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
  {F : Ideal O → Type} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : V → ∀ P, F P}


variable [Fintype (Γ n)] {B M H₀ W l j : ℕ} {d : V × Unit → O} {α : V → O} {c : O}
  {f h : Γ n → ℂ} {R C T R₁ R₂ Z η : ℝ}

lemma tiled_cost [Nonempty V] (hq : 1 ≤ q) (hr : Regime n A J D 2 k H₀ B M L ε m)
    (hd : Clear A (offsets α origin0 c)) (hp : Compression H r)
    (hg : Centered A D L g) (hδ : 0 < δ) (hw : ∀ v, CMGold.ht (α v) ≤ W)
    (hX : ∀ x : Γ n, |tiled A J g c x| ≤ R) (hf : Bounded f Z) (hh : Bounded h Z)
    (hC : 0 ≤ C) (hT : 0 < T) (hR : R^2 ≤ C*T)
    (hf' : Captured H (onGrid n α) f η R₁) (h₁ : Captured H (onGrid n α) h η R₂) :
    ‖form (tiled A J g c) f h‖ ≤
      (δ/2+T+C*η)*(sqVol f+sqVol h)+C*(R₁+R₂) +
      Fintype.card (Γ n) * (64*W/n +
        price (Fintype.card V) r L k q ε m / δ^4) * (Z*(R*Z)) := by
  have hz : 0 ≤ Z := (norm_nonneg _).trans (hf 0)
  have hx : 0 ≤ R := (abs_nonneg _).trans (hX 0)
  refine (control hp hX hf hh hδ.le hC hT hR hf' h₁
    (outside hr.large.prime hr.small.prime)).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (count hq hr hd hp hg hδ hw)
    (by positivity)) _

def slip (V : Type) [Fintype V] (n W : ℕ) (r L : ℝ) (k q : ℕ)
    (ε m δ : ℝ) (l : ℕ) :=
  64*W/n + price (Fintype.card V) r L k q ε m / δ^4 + discarded V Unit l m

theorem pruned [Nonempty V] {a : Row → ℝ}
    (hr : Regime n A J D 2 k H₀ B M L ε m)
    (hq : 1 ≤ q) (hd : Function.Injective (offsets α origin0 c))
    (hx : ∀ x y, nrm (offsets α origin0 c y - offsets α origin0 c x) ≤ 2^l)
    (hc : Band A D (L^32) a) (hg : Centered A D L (blend A a ram))
    (hp : Compression H r) (hδ : 0 < δ) (hw : ∀ v, CMGold.ht (α v) ≤ W)
    (hsize : ∀ p ∈ A, Ideal.absNorm p < H₀^8) (hj : Few A n c j)
    (hf : Bounded f Z) (hh : Bounded h Z)
    (hC : 0 ≤ C) (hT : 0 < T) (hR : (L^64 * 17^j)^2 ≤ C*T)
    (hf' : Captured H (onGrid n α) f η R₁) (h₁ : Captured H (onGrid n α) h η R₂) :
    ‖form (tiled A J (blend A a ram) c) f h‖ ≤
      (δ/2+T+C*η)*(sqVol f+sqVol h)+C*(R₁+R₂) +
      Fintype.card (Γ n) * slip V n W r L k q ε m δ l * (Z^2 * (L^64 * 17^j)) := by
  let b := offsets α origin0 c
  have hs := screened_sub A b
  have hq' := hr.subset hs
  have hg' := hg.subset hr.large hc hs
  have h₂ := (hr.rare hsize c).form_bound hr.large hj hr.floor hc hs J hf hh
  have h₃ := tiled_cost hq hq' (screened_clear hr.large.prime b) hp hg' hδ hw
    ((hj.subset hs).bound hg' J) hf hh hC hT hR hf' h₁
  have h₄ : 48 * (↑(A \ screened A b).card:ℝ) * m ≤ discarded V Unit l m := by
    rw [discarded,mul_assoc 48 _ (l:ℝ)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hr.age
    exact_mod_cast screened_cost hr.large.prime hd hx
  refine h₂.trans ((add_le_add_left h₃ _).trans ?_)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄
      (Nat.cast_nonneg (Fintype.card (Γ n)))) (by positivity : 0 ≤ L^64 * 17^j)) (sq_nonneg Z)) _).trans_eq ?_
  unfold slip
  ring

end
end Sixteen.Front.Project.Beside

end

section
-- SideRay
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Project.Beside
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Sixteen.Front.Sieve Sixteen.WedgeWalk
variable {A J : Row} {g : Row → ℝ} {D k n s q : ℕ} {L r ε m δ t : ℝ}
  {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ}
  {F : Ideal O → Type} [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
  {y : V → ∀ P, F P}


open High
variable [Fintype (Γ n)] {B M H₀ W l j : ℕ} {d : V × Unit → O} {α : V → O} {c : O}
  {f h : Γ n → ℂ} {R C T R₁ R₂ Z η : ℝ}
variable {N : ℕ} [Fintype (Γ N)] {z : O} {u : Oˣ} {P : Matrix (Γ N) (Γ N) ℂ}
  {E₁ E₂ K' : ℝ}

lemma full_level {D₁ D₂ : ℕ} (hA : RangeInfo A L)
    (hd : 1 ≤ D₁) (he : 1 ≤ D₂) (hx : D₁*D₂ ≤ D)
    (hs : SmallPart n A J c D L f h K') :
    ‖form (tiled A J (selCentered A D₁ D₂) c) f h‖ ≤ K' := by
  obtain ⟨a,ha⟩ := expansion_exists hA hd he
  have hr : blend A a ram = blend A (cut a D) ram := by
    funext X
    refine sum_congr rfl fun e hn => ?_
    by_cases hb : a e = 0
    · simp [cut,hb]
    rw [cut,ite_eq_left ((ha.coeff.level e hn hb).trans hx)]
  rw [ha.eq,hr]
  exact hs _ (ha.coeff.restrict (by positivity) D)
    (ha.project ((show 1 ≤ D₁*D₂ from Nat.mul_pos hd he).trans hx))

lemma straight (hz : z ≠ 0) (u : Oˣ) (c : O) :
    Function.Injective (offsets (ray N z u) origin0 c) := by
  rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ h
  have he : z*(u:O)*lift x = z*(u:O)*lift y := add_right_cancel (add_right_cancel h)
  have := lift_inj N (mul_left_cancel₀ (mul_ne_zero hz u.ne_zero) he)
  rw [this]

lemma near (hu : Short N W z u) (hl : (geoConst K * (4*W))^8 ≤ 2^l)
    (c : O) (x y : Γ N × Unit) :
    nrm (offsets (ray N z u) origin0 c y - offsets (ray N z u) origin0 c x) ≤ 2^l := by
  simp only [offsets,origin0,add_zero,add_sub_add_right_eq_sub]
  have hb := (ht_sub_le _ _).trans (add_le_add (hu y.1) (hu x.1))
  have hc := nrm_le_ht (ray N z u y.1 - ray N z u x.1)
  rw [deg_eq,cone_degree] at hc
  have he := hc.trans ((pow_le_pow_left₀
    (mul_nonneg (geoConst_pos K).le (ht_nonneg _))
    (mul_le_mul_of_nonneg_left (hb.trans (show (W:ℝ)+W ≤ 4*W by linarith)) (geoConst_pos K).le) 8).trans hl)
  exact_mod_cast he

set_option maxHeartbeats 600000 in
theorem same (hr : Regime n A J D 2 k H₀ B M L ε m)
    (hz : z ≠ 0) (hl : (geoConst K * (4*W))^8 ≤ 2^l)
    (hq : 1 ≤ q) (hp : Compression P r) (hδ : 0 < δ)
    (hsize : ∀ p ∈ A, Ideal.absNorm p < H₀^8) (hj : Few A n c j)
    (hC : 0 ≤ C) (hT : 0 < T) (hη : 0 ≤ η) (hR : (L^64 * 17^j)^2 ≤ C*T)
    (hf : ReadyRay f W z P η R₁ u) (hh : ReadyRay h W z P η R₂ u)
    (hbf : Bounded f Z) (hbh : Bounded h Z) (hef : sqVol f ≤ E₁) (heh : sqVol h ≤ E₂)
    (hbudget : (δ/2+T+C*η)*(E₁+E₂)+C*(R₁+R₂) +
      Fintype.card (Γ n) * slip (Γ N) n W r L k q ε m δ l *
        (Z^2 * (L^64 * 17^j)) ≤ K') :
    SmallPart n A J c D L f h K' := by
  intro a hc hg
  have he := pruned hr hq (straight hz u c) (near hf.1 hl c) hc hg hp hδ hf.1 hsize hj
    hbf hbh hC hT hR hf.2 hh.2
  exact he.trans ((add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add hef heh) (by positivity : 0 ≤ δ/2+T+C*η)) _) _).trans hbudget)

end
end Sixteen.Front.Project.Beside

end

section
-- Prices
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Placement
namespace ProductData.Board

variable {m n T h j B E N : ℕ} [Fintype (Γ n)]
  {z : O} {J : Ideal O} [Fintype (O ⧸ J)] {hj : J ≤ frozenLevel m}
  {π₀ : Γ n →+ (O ⧸ J)} {p : ProductData} {c : Tariff p}
  {ε δ u C : ℝ} {S : Finset ℕ} {q : Cluster m z ε δ u C T h S}
  {i : Vertex} {U : Batch} {J₀ J₁ : Row} {D : c.Index → ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 620000 in
theorem paid (b : Board c (U.intensity (gridMap n) z))
    (he : b.Earned (datum q n j i))
    (hg : h+2*j ≤ n)
    (hs : sqVol (datum q n j i) = mass (q.F n) i)
    (ha : Access (J₀ ∪ J₁) B E N (Real.log (shellX T)) p.α)
    (hr : Receipt (selUpper B E) J₀ J₁ D (Placement.base q j i)
      c.pay b.ψ (datum q n j i) q.density p.d)
    (hv : Scalar (selUpper B E) J₀ J₁ N (Placement.base q j i)
      p.crown b.v (datum q n j i) q.density p.d)
    (hl : Slide.floorCost (U.intensity (gridMap n) z) (datum q n j i) (p.waste^2)
        ≤ p.d/20*(q.density*mass (q.F n) i))
    (hc : sqVol (through (fun ξ => p.crown*b.v ξ) (datum q n j i)) ≤
      2001/1000*q.density*mass (q.F n) i → regulated q π₀ hj j i (fun ξ => p.crown*b.v ξ)) :
    Paid q hj π₀ p.α p.d p.σ U i := by
  have hh : p.d ≤ 16*p.σ := by linarith only [p.dl,p.pos]
  refine ⟨Unit,inferInstance,(),(fun _ => p.crown),(fun ξ _ => b.v ξ),
    (fun _ => N),J₀,J₁,B,E,j,_,hg,ha,b.dial,scalar_ledger p.reward.pos
      (Receipt.mono hv hh),?_,hc⟩
  intro hbound
  rw [← hs] at hbound hl ⊢
  rw [← datum_pool j]
  exact b.deduct he hr hbound hl

end ProductData.Board

end
end Sixteen.Front.Bridge

end

section
-- Provision
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Sixteen.WedgeGrid (Margin selLog selLog_atTop selLog_bounds)
namespace ProductData
variable (p : ProductData) {N M Y : ℕ} {t : ℝ}

def margin : Margin :=
  ⟨p.d/100000,div_pos p.gap.pos (by norm_num),by linarith only [p.gap.fine]⟩

lemma margin_cost : 35*p.margin.u ≤ p.d := by
  change 35*(p.d/100000) ≤ p.d
  linarith only [p.gap.pos]

def last (t : ℝ) := depth p.margin 1 t
def crownLevel (t : ℝ) := depth p.margin p.crown t

lemma last_stop (t : ℝ) : (p.last t:ℝ) ≤ exp (selLog t/2) := by
  apply (Nat.floor_le (exp_pos _).le).trans
  apply exp_le_exp.mpr
  have hn : 0 ≤ selLog t := log_natCast_nonneg _
  linarith only [mul_nonneg hn p.margin.pos.le]

lemma last_big : ∀ᶠ t : ℝ in atTop, exp (selLog t/5) ≤ p.last t := by
  filter_upwards [p.margin.div_bounds (show (0:ℝ) < 2*1 by norm_num),
    selLog_atTop.eventually (eventually_ge_atTop 0)] with t h ht
  have hp : 0 < (p.last t:ℝ) := by exact_mod_cast (show 0 < p.last t from h.1)
  rw [← Real.le_log_iff_exp_le hp]
  exact le_trans (by linarith only [ht,mul_le_mul_of_nonneg_left p.margin.small ht]) h.2

lemma part_row (Y : ℕ) (hn : N ≤ M) : micro Y N ∪ selUpper N M ⊆ selPrimes M := by
  intro P hP
  rw [selPrimes_mem]
  rcases mem_union.mp hP with h|h
  · obtain ⟨hp,hx⟩ := selPrimes_mem.mp (mem_sdiff.mp (mem_filter.mp h).1).1
    exact ⟨hp,hx.trans hn⟩
  exact ⟨(selUpper_mem.mp h).1,(selUpper_mem.mp h).2.2⟩

lemma access : ∀ᶠ t : ℝ in atTop, ∀ {N M : ℕ} (Y : ℕ), N ≤ M →
    M ≤ exp (p.α*selLog t) →
    Access (micro Y N ∪ selUpper N M) M (p.last t) (p.crownLevel t) (selLog t) p.α := by
  filter_upwards [p.last_big,p.margin.div_bounds (mul_pos (by norm_num : (0:ℝ) < 2)
    p.crown_pos),selLog_atTop.eventually ((eventually_gt_atTop 0).and p.ample)]
    with t h h₁ h₂ N M Y hn hm
  exact ⟨p.run.tiny,h₂.1,part_row Y hn,hm,h,p.last_stop t,h₁.1,
    (Nat.cast_le.mpr (depth_mono p.margin t p.crown_top)).trans (p.last_stop t),h₂.2⟩

lemma row_subset (Y : ℕ) (hn : N ≤ M) (hm : M ≤ p.last t) :
    large p.margin M t ∪ (micro Y N ∪ selUpper N M) ⊆ selPrimes (p.last t) := by
  intro P h
  rcases mem_union.mp h with h'|h'
  · exact (mem_sdiff.mp h').1
  obtain ⟨hp,hx⟩ := selPrimes_mem.mp (part_row Y hn h')
  exact selPrimes_mem.mpr ⟨hp,hx.trans hm⟩

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Balance
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable (p : ProductData) (ι : Type) [Fintype ι] {b : ℝ}

def tolerance (b : ℝ) := p.d*b/(1000*((Fintype.card ι:ℝ)^2+1))

lemma toll_pos (hb : 0 < b) : 0 < p.tolerance ι b := by
  have := p.gap.pos
  unfold tolerance
  positivity

lemma toll_bound (hb : 0 < b) :
    1000*((Fintype.card ι:ℝ)^2+1)*p.tolerance ι b = p.d*b :=
  mul_div_cancel₀ _ (by positivity)

lemma toll_le (hb : 0 < b) (hb' : b ≤ 1) : p.tolerance ι b ≤ p.d := by
  linarith only [p.toll_bound ι hb,p.toll_pos ι hb,
    mul_nonneg (sq_nonneg (Fintype.card ι:ℝ)) (p.toll_pos ι hb).le,
    mul_le_of_le_one_right p.gap.pos.le hb']

variable {μ V α ρ X W : ℝ}

set_option maxHeartbeats 850000 in
lemma price_components (hb : 0 < b) (hb' : b ≤ 1)
    (hm : 0 < μ) (hV : 0 ≤ V) (hX : 0 < X) (hu : X ≤ 1)
    (ha : 0 ≤ α) (hr : 0 ≤ ρ)
    (h₁ : V*X*b ≤ 3*μ) (h₂ : V*α*ρ*b ≤ 3*μ) :
    (Fintype.card ι:ℝ)^2 * V * (17*(p.tolerance ι b*X) +
      α*(p.tolerance ι b*ρ + ρ*(16*(p.tolerance ι b*X)))) +
      (Fintype.card ι:ℝ)^2 * (p.tolerance ι b*μ) ≤ p.d*μ := by
  let N := (Fintype.card ι:ℝ)^2
  let η := p.tolerance ι b
  have ht : 0 < η := p.toll_pos ι hb
  have hn : 0 ≤ N := sq_nonneg _
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ N*η by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ N*η by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (show V*α*ρ*b*X ≤ V*α*ρ*b from
    mul_le_of_le_one_right (by positivity) hu) (show 0 ≤ N*η by positivity)
  have h₆ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ N*η*μ by positivity)
  have h₇ : 1000*(N+1)*η = p.d*b := p.toll_bound ι hb
  apply le_of_mul_le_mul_right _ hb
  change (N*V*(17*(η*X)+α*(η*ρ+ρ*(16*(η*X))))+N*(η*μ))*b ≤ _
  linarith only [h₃,h₄,h₅,h₆,congrArg (· * μ) h₇,
    show 0 ≤ N*η*μ by positivity,mul_pos ht hm]

set_option maxHeartbeats 580000 in
lemma balance (J₁ : Row) (k : ℕ) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : 0 < μ) (hV : 0 ≤ V) (hX : 0 < X) (hu : X ≤ 1)
    (ha : 0 ≤ Strip.average k J₁) (hr : 0 ≤ ρ) (hw : 0 ≤ W)
    (h₁ : V*X*b ≤ 3*μ) (h₂ : V*Strip.average k J₁*ρ*b ≤ 3*μ) :
    let η := p.tolerance ι b
    errors ι J₁ k ρ V (4*W) (η*X) (η*X*W) (η*ρ*W) (η*μ*W) ≤ p.d*μ*W := by
  dsimp only
  unfold errors debits
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (p.price_components ι hb hb' hm hV hX hu ha hr h₁ h₂) hw)
  exact le_of_eq (by ring)

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Enclosure
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Angles (flatWidth flatWidth_pos Flat)
open Placement Seats
open Sixteen.WedgeGrid (selLog selLog_atTop selLog_bounds)

def sizeLog (t : ℝ) := 16*t^100

namespace ProductData
variable (p : ProductData) (s : Zoom) {t ε : ℝ} {m n j k : ℕ} {z : O}

lemma ceiling :
    ∀ᶠ t : ℝ in atTop, (flatWidth p.center*(8*(scaleT t:ℝ)))^8 ≤ exp (sizeLog t) := by
  have hc : 0 < 8*flatWidth p.center := mul_pos (by norm_num) (flatWidth_pos _)
  filter_upwards [scaleT_log,(tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
    (eventually_ge_atTop (log (8*flatWidth p.center)))] with t h hx
  have ht : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr h.1
  rw [mul_left_comm,← mul_assoc]
  rw [← log_le_iff_le_exp (by positivity : 0 < (8*flatWidth p.center*(scaleT t:ℝ))^8),
    log_pow,log_mul hc.ne' ht.ne',sizeLog]
  push_cast
  linarith only [hx,h.2.2]

lemma last_small :
    ∀ᶠ t : ℝ in atTop, (p.last t:ℝ) < (Angles.portion*(8*(scaleT t:ℝ)))^8 := by
  filter_upwards [scaleT_log,scaleT_atTop.eventually (eventually_gt_atTop 2048)]
    with t h hx
  have hT : 2048 < (scaleT t:ℝ) := by exact_mod_cast hx
  have ht : 0 < (scaleT t:ℝ) := by linarith
  have h₁ : 8*(scaleT t:ℝ) < (Angles.portion*(8*(scaleT t:ℝ)))^2 := by
    unfold Angles.portion
    linarith only [mul_lt_mul_of_pos_right hT ht]
  apply (p.last_stop t).trans_lt
  have he : exp (selLog t/2) = (8*(scaleT t:ℝ))^4 := by
    rw [selLog,shellX,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow,
      show ((8:ℕ):ℝ)*log (8*(scaleT t:ℝ))/2 = ((4:ℕ):ℝ)*log (8*(scaleT t:ℝ)) by
        push_cast;ring,← log_pow,exp_log (by positivity)]
  rw [he,show (8:ℕ)=2*4 by decide,pow_mul]
  exact pow_lt_pow_left₀ h₁ (by positivity) (by decide)

lemma padding (m k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {ε : ℝ} {z : O} (q : Flat m z ε p.center (scaleT t)),
      0 < ε → ε ≤ 1/100000 → seated q → ∀ g : Grid q, ∀ j, gridSide Angles.portion (scaleT t) + 2*j ≤ g.n → ∀ i,
      Located g.n (gridSide Angles.portion (scaleT t)) j (s.B t) k q.n (site z q.b₀ i)
        Angles.portion (flatWidth p.center) (8*scaleT t) Angles.portion (sizeLog t) := by
  filter_upwards [p.ceiling,s.scale,scaleT_atTop.eventually (gridSide_bounds Angles.portion_pos),
    scaleT_log,scaleT_atTop.eventually (eventually_ge_atTop
      (64*(frozenLevel m).absNorm)),s.beats (show (11:ℝ) < 13 by norm_num) (2*k)]
    with t hc h hh ht hm hb ε z q he he' hs g j hj i
  have hx : (0:ℝ) < scaleT t := Nat.cast_pos.mpr ht.1
  refine ⟨hh.1,hj,?_,q.hbal,Angles.portion_pos,flatWidth_pos _,by positivity,hc⟩
  have hg := (g.hi.trans (mul_le_mul_of_nonneg_right
    (show 1+ε ≤ 1+1/100000 by linarith) (Nat.cast_nonneg _)))
  have hn : (64:ℝ)*(frozenLevel m).absNorm ≤ scaleT t := by exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_left h.2.2.2.2.2.2 (Nat.cast_nonneg (α:=ℝ) k)
  have hq := hh.2.2
  unfold Angles.portion at *
  linarith only [hg,hn,hp,hq,h.1,hb,hs i,hx]

end ProductData

end
end Sixteen.Front.Bridge

end
