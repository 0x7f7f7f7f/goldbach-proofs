import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Steps
import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Thin

/-
SPDX-License-Identifier: Apache-2.0
A limit can be read continuously after adjoining the value and a convergence
modulus. Thus the selection property holds for countably many pointwise limits.
-/

namespace M0356
open Set Filter Topology

noncomputable def tol (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

theorem tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem Palette.select_limits (A : Palette) {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    (c : Z → Pt) (cc : Continuous c) (large : ¬ Thin (range c))
    {I : Type} [Countable I] [Nonempty I]
    (f : I → ℕ → Z → ℝ) (cf : ∀ i n, Continuous (f i n))
    (g : I → Z → ℝ) (lim : ∀ i z, Tendsto (fun n => f i n z) atTop (𝓝 (g i z))) :
    ∃ z, ∀ i, A.ok (c z) (g i z) := by
  classical
  obtain ⟨d,hd⟩ := Countable.exists_injective_nat I
  let e := Function.invFun d
  have ed : ∀ i, e (d i) = i := Function.leftInverse_invFun hd
  let D := Z × (ℕ → ℝ) × (ℕ → ℕ → ℕ)
  let G (i k n : ℕ) : Set D :=
    {a | n < a.2.2 i k} ∪ {a | dist (f (e i) n a.1) (a.2.1 i) ≤ tol k}
  let S := ⋂ i, ⋂ k, ⋂ n, G i k n
  have cs : IsClosed S := by
    refine isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun n => ?_
    have cm : Continuous (fun a : D => a.2.2 i k) :=
      (continuous_apply k).comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_snd))
    have ct : Continuous (fun a : D => a.2.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    exact ((isClosed_discrete (Ioi n)).preimage cm).union
      (isClosed_le (((cf _ _).comp continuous_fst).dist ct) continuous_const)
  have : PolishSpace D := by constructor
  have : PolishSpace S := cs.polishSpace
  let π (x : S) := c x.val.1
  have lπ : ¬ Thin (range π) := by
    intro bad
    apply large
    apply bad.mono
    rintro _ ⟨z,rfl⟩
    choose M hM using fun i k => Metric.tendsto_atTop.mp (lim (e i) z) (tol k) (tol_pos k)
    refine ⟨⟨(z, fun i => g (e i) z, M),?_⟩,rfl⟩
    apply mem_iInter.mpr
    intro i
    apply mem_iInter.mpr
    intro k
    apply mem_iInter.mpr
    intro n
    rcases lt_or_ge n (M i k) with h|h
    · exact Or.inl h
    · exact Or.inr (hM i k n h).le
  obtain ⟨x,hx⟩ := A.select π (cc.comp (continuous_fst.comp continuous_subtype_val))
    lπ (fun i x => x.val.2.1 i) (fun i => (continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  have hlim (i : ℕ) : Tendsto (fun n => f (e i) n x.val.1) atTop (𝓝 (x.val.2.1 i)) := by
    rw [Metric.tendsto_atTop]
    intro ε ep
    obtain ⟨k,hk⟩ := (tol_zero.eventually (gt_mem_nhds ep)).exists
    refine ⟨x.val.2.2 i k,?_⟩
    intro n hn
    have a : x.val ∈ G i k n := mem_iInter.mp (mem_iInter₂.mp x.property i k) n
    exact lt_of_le_of_lt (a.resolve_left (not_lt_of_ge hn)) hk
  refine ⟨x.val.1,fun i => ?_⟩
  have eq : x.val.2.1 (d i) = g i x.val.1 := by
    have h := tendsto_nhds_unique (hlim (d i)) (lim (e (d i)) x.val.1)
    rwa [ed] at h
  rw [← eq]
  exact hx (d i)

end M0356