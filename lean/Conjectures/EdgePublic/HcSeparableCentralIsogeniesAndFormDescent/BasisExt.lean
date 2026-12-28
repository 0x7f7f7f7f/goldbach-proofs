import Mathlib

namespace IsoDesc

theorem basisext : (∀ (p r s:ℕ) [Fact p.Prime] (χ:Fin s → Fin r → ℤ),
 LinearIndependent (ZMod p) (fun i j => (χ i j:ZMod p)) →
 ∃ hs:s≤r,∃ v:Fin r → Fin r → ℤ,
 (∀ i:Fin s,v (Fin.castLE hs i)=χ i) ∧
 Matrix.det (fun i j:Fin r => (v j i:ZMod p))≠0) := by
  intro p r s _ χ hχ
  have hs : s ≤ r := by simpa using hχ.fintype_card_le_finrank
  have extend (n : ℕ) (hsn : s ≤ n) (hn : n ≤ r) :
      ∃ w : Fin n → Fin r → ℤ, (∀ i, w (Fin.castLE hsn i) = χ i) ∧
        LinearIndependent (ZMod p) (fun i j => (w i j : ZMod p)) := by
    induction n, hsn using Nat.le_induction with
    | base => exact ⟨χ, fun _ => rfl, hχ⟩
    | succ n hsn ih =>
      obtain ⟨w, hw, hl⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hl (by
        simpa using (show n < r from hn))
      let z : Fin r → ℤ := fun j => (x j).val
      let v : Fin (n+1) → Fin r → ℤ := Fin.snoc w z
      refine ⟨v, fun i => ?_, ?_⟩
      · change v (Fin.castLE hsn i).castSucc = χ i
        simp only [v, Fin.snoc_castSucc, hw]
      · have he : (fun i j => (v i j : ZMod p)) =
            Fin.snoc (fun i j => (w i j : ZMod p)) x := by
          funext i j
          cases i using Fin.lastCases with
          | last => simp [v, z]
          | cast i => simp [v]
        rw [he]
        exact hx
  obtain ⟨v, hv, hl⟩ := extend r hs le_rfl
  refine ⟨hs, v, hv, ?_⟩
  let A : Matrix (Fin r) (Fin r) (ZMod p) := Matrix.of (fun i j => (v j i : ZMod p))
  change A.det ≠ 0
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  exact hl

end IsoDesc
