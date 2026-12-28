import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Quotient

noncomputable section
open Finset
open scoped Classical
namespace JumpMax

theorem polar (p h r : ℕ) [Fact p.Prime] (B : Fin h → Fin r → ℚ_[p]) :
    let E := Fin r → ℚ_[p]
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    let L := Z ⊔ Submodule.span ℤ_[p] (Set.range B)
    let integral := fun x : ℚ_[p] => ∃ u : ℤ_[p], (u : ℚ_[p]) = x
    let good := fun x : E => x ∈ Z ∧ ∀ i, integral (B i ⬝ᵥ x)
    let dual := Submodule.span ℤ_[p] {x : E | good x}
    ∀ x, (x ∈ dual ↔ good x) ∧ (x ∈ dual ↔ ∀ y ∈ L, integral (y ⬝ᵥ x)) := by
  intro E Z L integral good dual
  have plus {a b : ℚ_[p]} (ha : integral a) (hb : integral b) : integral (a + b) := by
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, rfl⟩
  have scale (c : ℤ_[p]) {a : ℚ_[p]} (ha : integral a) : integral (c • a) := by
    obtain ⟨u, rfl⟩ := ha
    exact ⟨c * u, rfl⟩
  have span_test (x : E) (s : Set E) (hs : ∀ y ∈ s, integral (y ⬝ᵥ x))
      (y : E) (hy : y ∈ Submodule.span ℤ_[p] s) : integral (y ⬝ᵥ x) := by
    induction hy using Submodule.span_induction with
    | mem z hz => exact hs z hz
    | zero => rw [zero_dotProduct]; exact ⟨0, rfl⟩
    | add u v _ _ hu hv => rw [add_dotProduct]; exact plus hu hv
    | smul c u _ hu => rw [smul_dotProduct]; exact scale c hu
  intro x
  have eqv : x ∈ dual ↔ good x := by
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hy
      | zero =>
        refine ⟨Z.zero_mem, fun i => ?_⟩
        rw [dotProduct_zero]
        exact ⟨0, rfl⟩
      | add u v _ _ hu hv =>
        refine ⟨Z.add_mem hu.1 hv.1, fun i => ?_⟩
        rw [dotProduct_add]
        exact plus (hu.2 i) (hv.2 i)
      | smul c u _ hu =>
        refine ⟨Z.smul_mem c hu.1, fun i => ?_⟩
        rw [dotProduct_smul]
        exact scale c (hu.2 i)
    · exact fun hx => Submodule.subset_span hx
  refine ⟨eqv, eqv.trans ?_⟩
  constructor
  · rintro ⟨hx, hB⟩ y hy
    obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_dotProduct]
    refine plus (span_test x _ ?_ z hz) (span_test x _ ?_ v hv)
    · rintro _ ⟨i, rfl⟩
      rw [single_dotProduct, one_mul]
      exact (std x).mp hx i
    · rintro _ ⟨i, rfl⟩
      exact hB i
  · intro hL
    constructor
    · apply (std x).mpr
      intro i
      have hz : (Pi.single i 1 : E) ∈ Z := Submodule.subset_span ⟨i, rfl⟩
      have hi := hL _ (Submodule.mem_sup_left hz)
      rw [single_dotProduct, one_mul] at hi
      exact hi
    · exact fun i => hL _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))

end JumpMax
