import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Steps

/-
SPDX-License-Identifier: Apache-2.0
A monotone sequence of rational updates changes only one possible irrational
value in its uniform limit. The other values stabilize after finite time.
-/

namespace SepDims359
open Set Topology Filter PiNat
open Ishiki.M1M3.CompactOpenPairTests

structure Run (p : Pt) (u : ℕ → Step) (m : ℕ → ℕ) : Prop where
  increasing : StrictMono m
  change : ∀ n, Lift p (m n) (u n) (u (n+1))

noncomputable def peak (u : ℕ → Step) (y : Pt) : ℝ := ⨆ n, (u n).val y

theorem uniform_to_map (u : ℕ → Step) (f : MapR)
    (lim : TendstoUniformly (fun n => (u n).val) f atTop) :
    Tendsto (fun n => (u n).fn) atTop (𝓝 f) := by
  rw [(neighborhood_basis f).tendsto_right_iff]
  rintro ⟨K,i⟩ _
  have he : 0 < (1/2 : ℝ)^i := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp lim _ he] with n hn
  intro y _
  exact (dist_comm _ _).trans_lt (hn y)

namespace Run

variable {p : Pt} {u : ℕ → Step} {m : ℕ → ℕ}

theorem mono (r : Run p u m) (y : Pt) : Monotone (fun n => (u n).val y) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp ((r.change n).grow y)

theorem le_one (r : Run p u m) (i : ℕ) : (u i).val p ≤ 1 :=
  (r.mono p (Nat.le_succ i)).trans (r.change i).cap

theorem jump (r : Run p u m) {i j : ℕ} (ij : i ≤ j) :
    Lift p (m i) (u i) (u j) := by
  induction j,ij using Nat.le_induction with
  | base => exact Lift.refl (r.le_one i) _
  | succ j h ih => exact ih.trans (r.change j) (r.increasing.monotone h)

theorem bounded (r : Run p u m) (y : Pt) : BddAbove (range (fun n => (u n).val y)) := by
  refine ⟨(u 0).val y + (1 - (u 0).val p),?_⟩
  rintro _ ⟨j,rfl⟩
  linarith [(r.jump (Nat.zero_le j)).bound y,r.le_one j]

theorem tending (r : Run p u m) (y : Pt) :
    Tendsto (fun n => (u n).val y) atTop (𝓝 (peak u y)) :=
  tendsto_atTop_ciSup (r.mono y) (r.bounded y)

theorem tight (r : Run p u m) (y : Pt) (i : ℕ) :
    dist (peak u y) ((u i).val y) ≤ peak u p - (u i).val p := by
  have le : (u i).val y ≤ peak u y := le_ciSup (r.bounded y) i
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
  apply le_of_tendsto_of_tendsto ((r.tending y).sub_const _) ((r.tending p).sub_const _)
  exact (eventually_ge_atTop i).mono fun _ h => (r.jump h).bound y

theorem uniform (r : Run p u m) :
    TendstoUniformly (fun n => (u n).val) (peak u) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε ep
  have h : peak u p - ε < peak u p := sub_lt_self _ ep
  filter_upwards [(r.tending p).eventually (lt_mem_nhds h)] with n hn
  intro y
  exact (r.tight y n).trans_lt (by linarith)

theorem frozen (r : Run p u m) (i : ℕ) (y : Pt) (out : y ∉ cylinder p (m i)) :
    peak u y = (u i).val y := by
  have ev : (fun n => (u n).val y) =ᶠ[atTop] (fun _ => (u i).val y) :=
    (eventually_ge_atTop i).mono fun n hn => (r.jump hn).fixed y out
  exact tendsto_nhds_unique ((r.tending y).congr' ev) tendsto_const_nhds

theorem continuous_peak (r : Run p u m) : Continuous (peak u) :=
  r.uniform.continuous (Eventually.frequently (Eventually.of_forall
    (fun n => continuous_locally (u n).val_eventually)))

theorem rational_off (r : Run p u m) {y : Pt} (yp : y ≠ p) :
    ∃ q : ℚ, (q : ℝ) = peak u y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp yp
  have out : y ∉ cylinder p (m (i+1)) := fun h =>
    hi (h i (lt_of_lt_of_le (Nat.lt_succ_self i) (r.increasing.id_le (i+1))))
  exact ⟨(u (i+1)).read y,(r.frozen _ _ out).symm⟩

end Run
end SepDims359
