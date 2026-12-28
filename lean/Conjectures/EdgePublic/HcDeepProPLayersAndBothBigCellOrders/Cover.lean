import Mathlib

noncomputable section
open Finset MeasureTheory Set Filter Topology
open scoped Classical
namespace Deep

theorem decompose {G X O : Type} [Group G] (N : Subgroup G) [MulAction N X]
    (C : Set X) (J : X → Subgroup G) (U L D : O → Subgroup G)
    (hc : ∀ x, ∃ a : N, ∃ y ∈ C, x=a • y)
    (hj : ∀ a : N, ∀ x g, g ∈ J x ↔ a.val*g*a.val⁻¹ ∈ J (a • x))
    (ht : ∀ (a : N) (o : O), ∃ o' : O,
      (∀ g, g ∈ U o ↔ a.val*g*a.val⁻¹ ∈ U o') ∧
      (∀ g, g ∈ L o ↔ a.val*g*a.val⁻¹ ∈ L o') ∧
      (∀ g, g ∈ D o ↔ a.val*g*a.val⁻¹ ∈ D o'))
    (hbase : ∀ x ∈ C, ∀ o, ∀ g ∈ J x, ∃ u ∈ U o, ∃ l ∈ L o, ∃ z ∈ D o, g=u*l*z)
    (hs : ∀ x o, ∀ u ∈ U o, ∀ l ∈ L o, ∀ z ∈ D o,
      u*l*z ∈ J x ↔ u ∈ J x ∧ l ∈ J x ∧ z ∈ J x) :
    ∀ x o g, g ∈ J x → ∃ u ∈ J x, ∃ l ∈ J x, ∃ z ∈ J x,
      u ∈ U o ∧ l ∈ L o ∧ z ∈ D o ∧ g=u*l*z := by
  intro x o g hg
  obtain ⟨a,y,hy,rfl⟩ := hc x
  obtain ⟨o',hu,hl,hz⟩ := ht a⁻¹ o
  let c := fun z : G => a.val*z*a.val⁻¹
  have e (z : G) : (a⁻¹:N).val*c z*(a⁻¹:N).val⁻¹ = z := by
    simp [c,mul_assoc]
  have hh : a.val⁻¹*g*a.val ∈ J y := (hj a y _).mpr (by simpa [mul_assoc] using hg)
  obtain ⟨u,hu',l,hl',z,hz',eq⟩ := hbase y hy o' _ hh
  have hu'' := (hu (c u)).mpr (by rwa [e])
  have hl'' := (hl (c l)).mpr (by rwa [e])
  have hz'' := (hz (c z)).mpr (by rwa [e])
  have hf : g = c u*c l*c z := by
    calc
      _ = c (a.val⁻¹*g*a.val) := by simp [c,mul_assoc]
      _ = _ := by rw [eq];simp [c,mul_assoc]
  obtain ⟨a₁,a₂,a₃⟩ := (hs _ o _ hu'' _ hl'' _ hz'').mp (hf ▸ hg)
  exact ⟨_,a₁,_,a₂,_,a₃,hu'',hl'',hz'',hf⟩

end Deep
