import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.IshApproximation
import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.IshFusion
import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.IshStratification

/-
SPDX-License-Identifier: Apache-2.0
Definitions for the counterexample to Problem 356 in Open Problems in Topology II.
-/

namespace M0356
open Set TopologicalSpace Topology Filter
open Ishiki Ishiki.M1M3
open CompactOpenScattered CountableTopologyNetworks CompactTestNetworks

abbrev Pt := ℕ → ℕ
abbrev MapR := C(Pt,ℝ)

/-- Small sets in Baire space may be covered by countably many compacta. -/
def Thin (A : Set Pt) : Prop :=
  ∃ K : ℕ → Set Pt, (∀ n, IsCompact (K n)) ∧ A ⊆ ⋃ n, K n

/-- Restrictions on the point values of continuous functions. -/
structure Palette where
  ok : Pt → ℝ → Prop
  rat : ∀ p (q : ℚ), ok p q
  gap : ∀ K : Set Pt, IsCompact K → ∀ a b : ℝ, a < b →
    ∃ t ∈ Ioo a b, ∀ p ∈ K, ¬ ok p t
  select : ∀ {Z : Type} [TopologicalSpace Z] [PolishSpace Z] (c : Z → Pt),
    Continuous c → ¬ Thin (range c) →
    ∀ h : ℕ → Z → ℝ, (∀ n, Continuous (h n)) → ∃ z, ∀ n, ok (c z) (h n z)

def Palette.space (A : Palette) : Set MapR := {f | ∀ p, A.ok p (f p)}

def CPBasis (X : Type) [TopologicalSpace X] (P : Set X → Prop) : Prop :=
  ∃ B : ℕ → Set (Set X), IsTopologicalBasis (⋃ n, B n) ∧
    (∀ n, ∀ F ⊆ B n, closure (⋃₀ F) = ⋃ U ∈ F, closure U) ∧
    ∀ n, ∀ U ∈ B n, P U

def DimBound (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (𝓤 : Set (Set X)), 𝓤.Finite → (∀ U ∈ 𝓤, IsOpen U) → ⋃₀ 𝓤 = univ →
    ∃ 𝓥 : Set (Set X), 𝓥.Finite ∧ (∀ V ∈ 𝓥, IsOpen V) ∧ ⋃₀ 𝓥 = univ ∧
      (∀ V ∈ 𝓥, ∃ U ∈ 𝓤, V ⊆ U) ∧ ∀ x : X, {V ∈ 𝓥 | x ∈ V}.encard ≤ (n + 1 : ℕ)

/-- Apply Ishiki's hereditary M₁ argument in the exact unindexed formulation. -/
theorem hasMOne (A : Palette) : T3Space A.space ∧ CPBasis A.space (fun _ => True) := by
  obtain ⟨G⟩ := stratification (Y := Pt) (E := ℝ)
  obtain ⟨S⟩ := restrictStrat G A.space
  obtain ⟨N⟩ := compact_open_network (Y := Pt) (E := ℝ)
  obtain ⟨B, cp, op, base⟩ :=
    sigmaCP_of_wap S (hereditary_weak_approximation A.space) (restrict N A.space)
  refine ⟨inferInstance, B, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, ?_,
    fun _ _ _ => trivial⟩
  · intro V hv
    obtain ⟨n, hn⟩ := mem_iUnion.mp hv
    exact op n V hn
  · intro x U xu ou
    obtain ⟨n, V, hv, xv, vu⟩ := base x U ou xu
    exact ⟨V, mem_iUnion.mpr ⟨n, hv⟩, xv, vu⟩
  · intro n F sub
    let J := {i : B n | i.val ∈ F}
    have eq : ⋃₀ F = ⋃ i ∈ J, (i : Set A.space) := by
      ext x
      simp only [mem_sUnion, mem_iUnion]
      exact ⟨fun ⟨V,h,xv⟩ => ⟨⟨V,sub h⟩,h,xv⟩,
        fun ⟨V,h,xv⟩ => ⟨V.val,h,xv⟩⟩
    rw [eq, cp n J]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨V,h,xv⟩ => ⟨V.val,h,xv⟩, fun ⟨V,h,xv⟩ => ⟨⟨V,sub h⟩,h,xv⟩⟩

end M0356