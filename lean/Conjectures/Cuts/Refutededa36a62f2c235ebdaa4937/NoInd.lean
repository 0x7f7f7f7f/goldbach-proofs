import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Motion
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Convergence
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Times

/-
SPDX-License-Identifier: Apache-2.0
Any proposed separator of the vertical levels has positive-dimensional frontier.
-/
namespace SepDims359
open Set Filter Topology PiNat

private theorem time_perturbation {a b : ℕ → ℝ} {t : ℝ}
    (lim : Tendsto a atTop (𝓝 t)) (small : ∀ n, dist (b n) (a n) ≤ rad n) :
    Tendsto b atTop (𝓝 t) := by
  rw [Metric.tendsto_nhds] at lim ⊢
  intro ε ep
  filter_upwards [lim _ (half_pos ep),rad_zero.eventually (gt_mem_nhds (half_pos ep))]
    with i hi he
  exact (dist_triangle _ (a i) _).trans_lt (by linarith [small i])

private theorem map_perturbation {u v : ℕ → Step} {f : Pt → ℝ}
    (lim : TendstoUniformly (fun n => (u n).val) f atTop)
    (small : ∀ n y, dist ((u (n+1)).val y) ((v n).val y) ≤ rad n) :
    TendstoUniformly (fun n => (v n).val) f atTop := by
  rw [Metric.tendstoUniformly_iff] at lim ⊢
  intro ε ep
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (lim _ (half_pos ep)),
    rad_zero.eventually (gt_mem_nhds (half_pos ep))] with i hi he
  intro y
  have d : dist (f y) ((u (i+1)).val y) < ε/2 := hi y
  exact (dist_triangle _ ((u (i+1)).val y) _).trans_lt (by linarith [small i y])

private theorem common_limit {D : Coloring} {p : Pt} {u : ℕ → Step} {t : ℝ}
    (r : Run p u id) (safe : p ∉ D.K t) :
    (t,(⟨peak u,r.continuous_peak⟩ : MapR)) ∈ D.space := by
  have rational (y : Pt) (yp : y ≠ p) : RationalAt ⟨peak u,r.continuous_peak⟩ y :=
    r.rational_off yp
  have eq (y : Pt) (h : ¬ RationalAt ⟨peak u,r.continuous_peak⟩ y) : y = p :=
    Classical.byContradiction (fun yp => h (rational y yp))
  exact ⟨fun y hy z hz => (eq y hy).trans (eq z hz).symm,
    fun y hy => rational y (fun yp => safe (yp ▸ hy))⟩

private theorem limits_conflict {D : Coloring} {p : Pt} {u v : ℕ → Step}
    {a b : ℕ → ℝ} {t : ℝ} {W Z : Set D.space} (cw : IsClosed W) (cz : IsClosed Z)
    (dis : Disjoint W Z) (r : Run p u id) (safe : p ∉ D.K t)
    (lim : Tendsto a atTop (𝓝 t)) (left : ∀ n, vertical D (u n) (a n) ∈ W)
    (right : ∀ n, vertical D (v n) (b n) ∈ Z)
    (near : ∀ n, dist (b n) (a n) ≤ rad n)
    (small : ∀ n y, dist ((u (n+1)).val y) ((v n).val y) ≤ rad n) : False := by
  let f : MapR := ⟨peak u,r.continuous_peak⟩
  let x : D.space := ⟨(t,f),common_limit r safe⟩
  have ul : Tendsto (fun n => vertical D (u n) (a n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr (lim.prodMk_nhds (uniform_to_map u f r.uniform))
  have vl : Tendsto (fun n => vertical D (v n) (b n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr ((time_perturbation lim near).prodMk_nhds
      (uniform_to_map v f (map_perturbation r.uniform small)))
  exact disjoint_left.mp dis (cw.mem_of_tendsto ul (Eventually.of_forall left))
    (cz.mem_of_tendsto vl (Eventually.of_forall right))

namespace Wall

theorem impossible {D : Coloring} (B : Wall D) : False := by
  classical
  obtain ⟨g⟩ := B.guide_exists
  obtain ⟨W,Z,sp⟩ := B.separate _ (reading_continuous D g.point) 0 1 zero_lt_one
  obtain ⟨s₀⟩ := initial_state g sp
  choose move good using fun (n k : ℕ) (s : State g W) =>
    advance g sp s n (rate n k) (rate_pos _ _)
  let s (x : Pt) : ℕ → State g W :=
    Nat.rec (motive := fun _ => State g W) s₀ (fun n prev => move n (x n) prev)
  have step (x : Pt) (n : ℕ) : s x (n+1) = move n (x n) (s x n) := rfl
  have finite_read (i : ℕ) (x y : Pt) (h : y ∈ cylinder x i) : s y i = s x i := by
    induction i with
    | zero => rfl
    | succ n ih =>
      rw [step,step,h n (Nat.lt_succ_self _),ih (cylinder_anti _ n.le_succ h)]
  let a (n : ℕ) (x : Pt) := (s x n).t
  have same (n x y) (e : y ∈ cylinder x n) : a n y = a n x :=
    congrArg State.t (finite_read n x y e)
  have jump (n : ℕ) (x : Pt) : dist (a (n+1) x) (a n x) ≤ rate n (x n) :=
    (good n (x n) (s x n)).2.1
  obtain ⟨x,t,safe,lim⟩ := good_time D g.point a same jump (fun i x => (s x i).safe)
  let u (n : ℕ) := (s x n).z
  have r : Run g.point u id := ⟨strictMono_id,fun n => (good n (x n) (s x n)).1⟩
  choose v b right d h using fun n => (good n (x n) (s x n)).2.2
  exact limits_conflict (a := fun n => a n x) sp.cw sp.cz sp.dis r safe lim
    (fun n => (s x n).inside) right (fun n => (d n).trans (rate_le _ _))
    (fun n y => (h n y).trans (rate_le _ _))

end Wall

theorem Coloring.not_ind (D : Coloring) : ¬ IndBound 2 D.space := by
  intro h
  obtain ⟨B⟩ := wall_of_ind D h
  exact B.impossible

end SepDims359
