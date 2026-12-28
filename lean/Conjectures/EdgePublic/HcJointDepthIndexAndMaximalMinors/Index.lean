import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Quotient
import Conjectures.EdgePublic.HcJointDepthIndexAndMaximalMinors.Smith

noncomputable section
open Finset
open Matrix hiding zpow_neg
open scoped Classical
namespace JumpMax

theorem index (p r : ℕ) [Fact p.Prime] (Y : Matrix (Fin r) (Fin r) ℚ_[p])
    (hY : Y.det ≠ 0) (hint : ∀ i j, ‖Y⁻¹ i j‖ ≤ 1)
    (S T : Submodule ℤ_[p] (Fin r → ℚ_[p]))
    (hs : ∀ x : Fin r → ℤ_[p], (incl p r x) ᵥ* Y ∈ S)
    (hs' : ∀ z ∈ S, ∃ x : Fin r → ℤ_[p], (incl p r x) ᵥ* Y = z)
    (ht : ∀ x, x ∈ T ↔ ∀ y ∈ S, ∃ z : ℤ_[p], (z : ℚ_[p]) = y ⬝ᵥ x) :
    let Z := Submodule.span ℤ_[p] (Set.range fun i : Fin r =>
        (Pi.single i 1 : Fin r → ℚ_[p]))
    let Q := fun (A B : Submodule ℤ_[p] (Fin r → ℚ_[p])) => ↥A ⧸ (B.comap A.subtype)
    ∃ m : ℕ, Nat.card (Q Z T) = p ^ m ∧ Nat.card (Q S Z) = p ^ m ∧ ‖Y.det‖ = (p : ℝ)^m := by
  intro Z Q
  let D : Matrix (Fin r) (Fin r) ℤ_[p] := Matrix.of fun i j => ⟨Y⁻¹ i j,hint i j⟩
  have hY' := isUnit_iff_ne_zero.mpr hY
  have hl : D.map PadicInt.Coe.ringHom * Y = 1 := Y.nonsing_inv_mul hY'
  have hr : Y * D.map PadicInt.Coe.ringHom = 1 := Y.mul_nonsing_inv hY'
  have hd : (D.det : ℚ_[p]) * Y.det = 1 := by
    change PadicInt.Coe.ringHom D.det * Y.det = 1
    rw [RingHom.map_det]
    change (D.map PadicInt.Coe.ringHom).det * Y.det = 1
    rw [← det_mul,hl,det_one]
  have hd0 : D.det ≠ 0 := by
    intro h
    rw [h] at hd
    simp at hd
  refine ⟨D.det.valuation,?_,?_,?_⟩
  · have hz (x : Fin r → ℤ_[p]) : incl p r x ∈ Z :=
      (std _).mpr fun i => ⟨x i,rfl⟩
    have hz' (z) (hz : z ∈ Z) : ∃ x, incl p r x = z := by
      choose x hx using (std _).mp hz
      exact ⟨x,funext hx⟩
    refine (quotient Z T D Y hl hr (incl p r) hz hz' ?_).trans (smith p r D hd0)
    intro x
    rw [ht]
    constructor
    · intro h i
      have h0 : incl p r (Pi.single i 1) = Pi.single i (1 : ℚ_[p]) := by
        ext j
        change (((Pi.single i (1 : ℤ_[p]) : Fin r → ℤ_[p]) j : ℤ_[p]) : ℚ_[p]) = _
        by_cases h : j = i <;> simp [h]
      have hx := h _ (hs (Pi.single i 1))
      rw [← dotProduct_mulVec,h0,single_dotProduct,one_mul] at hx
      exact hx
    · intro h y hy
      choose v hv using h
      obtain ⟨u,rfl⟩ := hs' y hy
      refine ⟨u ⬝ᵥ v,?_⟩
      rw [← dotProduct_mulVec]
      change PadicInt.Coe.ringHom (∑ i, u i * v i) = _
      rw [map_sum]
      exact sum_congr rfl fun i _ => by rw [map_mul]; exact congrArg (fun t => (u i : ℚ_[p]) * t) (hv i)
  · let g := (Yᵀ.mulVecLin.restrictScalars ℤ_[p]).comp (incl p r)
    have g_eq (x) : g x = incl p r x ᵥ* Y := mulVec_transpose Y _
    have hl' : Dᵀ.map PadicInt.Coe.ringHom * Yᵀ = 1 := by
      change (D.map PadicInt.Coe.ringHom)ᵀ * Yᵀ = 1
      rw [← transpose_mul,hr,transpose_one]
    have hr' : Yᵀ * Dᵀ.map PadicInt.Coe.ringHom = 1 := by
      change Yᵀ * (D.map PadicInt.Coe.ringHom)ᵀ = 1
      rw [← transpose_mul,hl,transpose_one]
    refine (quotient S Z Dᵀ Yᵀ hl' hr' g (fun x => (g_eq x).symm ▸ hs x) ?_ ?_).trans ?_
    · simpa only [g_eq] using hs'
    · exact fun x => std (g x)
    · rw [smith p r Dᵀ (by rwa [det_transpose]),det_transpose]
  · have h := congrArg norm hd
    rw [norm_mul,PadicInt.norm_coe,PadicInt.norm_eq_zpow_neg_valuation hd0,
      zpow_neg,zpow_natCast,norm_one] at h
    have hp : 0 < p := (Fact.out : p.Prime).pos
    symm
    exact (inv_mul_eq_one₀ (by positivity)).mp h

end JumpMax
