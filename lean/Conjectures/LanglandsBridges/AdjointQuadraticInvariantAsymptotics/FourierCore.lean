import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierTrace
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.FourierGap
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Psi

/-!
Normalize by the positive eigenvector of the core. Negating each letter
reverses the edges. This gives an invariant measure whose drift is zero.
The reversal argument and the diagonal change of basis are adapted from
AdjointCyclicCartanGrowth.CoreGraph and .Normalized by @blhqqqqq,
Goldbach Proofs, Apache-2.0, commit 30cb9dbf11cc8538702d3a4ceb47b34fe27e4885.
-/
noncomputable section
open scoped Classical
open Filter Topology ACG EIC
namespace AQ.Walk

abbrev Node := ↥ACG.core

def toral (a : I) : Node :=
  ⟨.inr a, mem_core.mpr (by change (0 : ℤ).natAbs ≤ 23; decide)⟩

local instance instNode : Nonempty Node := ⟨toral 0⟩

def graph : Matrix Node Node ℝ := matN Std core

theorem rad_pos : 0 < R :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 40) (rate_positive_eigen growth_data).1

def u : Node → ℝ := (rate_positive_eigen growth_data).2.choose

theorem u_pos : ∀ i, 0 < u i := (rate_positive_eigen growth_data).2.choose_spec.1

theorem u_eq : graph.mulVec u = R • u := (rate_positive_eigen growth_data).2.choose_spec.2

def flow := normMat graph R u

theorem stochastic : Mixing flow := by
  refine ⟨?_, normMat_rows graph rad_pos u_pos u_eq, ?_⟩
  · simpa only [pow_one, flow] using normMat_nonneg graph (mat_nonneg Std core) rad_pos u_pos 1
  obtain ⟨d, hd, h⟩ := mat_primitive growth_data
  exact ⟨d, hd, normMat_pos graph h rad_pos u_pos⟩

private def flipL : Letter → Letter
  | .inl a => .inl ⟨-a.val, rt_neg a.property⟩
  | .inr i => .inr i

private theorem flipL_twice (x : Letter) : flipL (flipL x) = x := by
  rcases x with a | i
  · exact congrArg Sum.inl (Subtype.ext (neg_neg a.val))
  · rfl

private theorem flipL_mem (x : Letter) : flipL x ∈ core ↔ x ∈ core := by
  rcases x with a | i
  · rw [mem_core, mem_core]
    change (ht (-a.val)).natAbs ≤ 23 ↔ (ht a.val).natAbs ≤ 23
    rw [ht_neg, Int.natAbs_neg]
  · rfl

private theorem flipL_std {x y : Letter} (h : Std x y) : Std (flipL y) (flipL x) := by
  rcases x with a | i <;> rcases y with b | j
  · change precedes a.val b.val at h
    change precedes (-b.val) (-a.val)
    refine ⟨neg_le_neg h.1, ?_⟩
    rcases h.2 with hb | ha | ⟨t, ha, hb⟩ | hip
    · exact .inr (.inl (by rwa [neg_neg]))
    · exact .inl ha
    · exact .inr (.inr (.inl ⟨t, neg_pos.mpr hb, neg_lt_zero.mpr ha⟩))
    · exact .inr (.inr (.inr (by rwa [ip_neg_left, ip_neg_right, neg_neg, ip_comm])))
  · exact neg_lt_zero.mpr h
  · exact neg_pos.mpr h
  · exact h

def revNode : Node ≃ Node where
  toFun i := ⟨flipL i.val, (flipL_mem i.val).mpr i.property⟩
  invFun i := ⟨flipL i.val, (flipL_mem i.val).mpr i.property⟩
  left_inv i := Subtype.ext (flipL_twice i.val)
  right_inv i := Subtype.ext (flipL_twice i.val)

theorem rev_rev (i : Node) : revNode (revNode i) = i := revNode.left_inv i

theorem rev_wt (i : Node) : wtL (revNode i).val = -wtL i.val := by
  change wtL (flipL i.val) = -wtL i.val
  rcases i.val with a | k
  · rfl
  · exact (neg_zero : -(0 : L) = 0).symm

theorem rev_graph (i j : Node) : graph (revNode j) (revNode i) = graph i j := by
  have h : Std (revNode j).val (revNode i).val ↔ Std i.val j.val := by
    refine ⟨fun he => ?_, flipL_std⟩
    change Std (flipL j.val) (flipL i.val) at he
    simpa only [flipL_twice] using flipL_std he
  simp only [graph, matN, Matrix.of_apply, h]

def mass (i : Node) : ℝ := u i * u (revNode i)

theorem mass_pos (i : Node) : 0 < mass i := mul_pos (u_pos _) (u_pos _)

theorem invariant_mass (j : Node) : ∑ i, mass i * flow i j = mass j := by
  calc
    _ = ∑ i, graph (revNode j) (revNode i) * u (revNode i) * u j / R := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rev_graph, mass, flow, normMat, Matrix.of_apply]
      field_simp [(u_pos i).ne', rad_pos.ne']
    _ = graph.mulVec u (revNode j) * u j / R := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
      exact congrArg (fun x : ℝ => x * u j / R)
        (Equiv.sum_comp revNode (fun k => graph (revNode j) k * u k))
    _ = mass j := by
      rw [u_eq, Pi.smul_apply, smul_eq_mul, mass]
      field_simp [rad_pos.ne']

theorem invariant_sum (v : Node → ℝ) :
    ∑ i, mass i * flow.mulVec v i = ∑ i, mass i * v i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, invariant_mass]

def ang (x : Ang) (a : L) : ℝ := ∑ i, (a i : ℝ) * x i

def drift (x : Ang) (i : Node) := ang x (wtL i.val)

theorem no_drift (x : Ang) : ∑ i, mass i * drift x i = 0 := by
  have hs := Equiv.sum_comp revNode (fun i => mass i * drift x i)
  have hneg (i : Node) : mass (revNode i) * drift x (revNode i) = -(mass i * drift x i) := by
    simp only [mass, rev_rev, drift, rev_wt, ang, Pi.neg_apply, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib, mul_neg]
    rw [mul_comm (u (revNode i))]
  simp only [hneg, Finset.sum_neg_distrib] at hs
  linarith only [hs]

theorem solve_drift (x : Ang) : ∃ b : Node → ℝ, flow.mulVec (drift x + b) = b := by
  obtain ⟨b, c, hb⟩ := stochastic.poisson (flow.mulVec (drift x))
  have he (i : Node) : flow.mulVec (drift x + b) i = b i + c := by
    rw [Matrix.mulVec_add, Pi.add_apply, add_comm, hb]
  have h := invariant_sum (drift x + b)
  simp only [he, Pi.add_apply, mul_add, Finset.sum_add_distrib, no_drift, zero_add,
    ← Finset.sum_mul] at h
  have hpos : 0 < ∑ i, mass i := Finset.sum_pos (fun _ _ => mass_pos _) Finset.univ_nonempty
  have hc : c = 0 := (mul_eq_zero.mp (show (∑ i, mass i) * c = 0 by linarith only [h])).resolve_left
    hpos.ne'
  exact ⟨b, funext fun i => by rw [he, hc, add_zero]⟩

end AQ.Walk
