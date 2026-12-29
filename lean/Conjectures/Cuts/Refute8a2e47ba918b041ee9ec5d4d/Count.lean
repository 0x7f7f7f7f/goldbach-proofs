import Mathlib
import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Family

-- SPDX-License-Identifier: Apache-2.0

open EllipticCurveRank Family22 Polynomial

namespace CurveCensus

noncomputable def pool (N : ℕ) : Set (ℤ × ℤ) := by
  classical
  exact
    let good := fun E : ℤ × ℤ => (∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ E.1 ∧ (p ^ 6 : ℤ) ∣ E.2)) ∧ 4 * E.1 ^ 3 + 27 * E.2 ^ 2 ≠ 0
    let rank := fun E : ℤ × ℤ => Module.finrank ℤ (WeierstrassCurve.Affine.Point ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := E.1, a₆ := E.2} : WeierstrassCurve.Affine ℚ))
    let F := fun H : ℕ => {E : ℤ × ℤ | good E ∧ max (4 * E.1.natAbs ^ 3) (27 * E.2.natAbs ^ 2) ≤ H}
    {E ∈ F N | 21 ≤ rank E}

lemma finite_pool (H : ℕ) : (pool H).Finite := by
  have h := Set.finite_Icc (-(H:ℤ)) (H:ℤ)
  apply (h.prod h).subset
  rintro ⟨a,b⟩ ⟨⟨_,hz⟩,_⟩
  change max (4 * a.natAbs ^ 3) (27 * b.natAbs ^ 2) ≤ H at hz
  have ha := (Nat.le_pow (a := a.natAbs) (by decide : 0 < 3)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (max_le_iff.mp hz).1)
  have hb := (Nat.le_pow (a := b.natAbs) (by decide : 0 < 2)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 27)).trans (max_le_iff.mp hz).2)
  change (-(H:ℤ) ≤ a ∧ a ≤ H) ∧ (-(H:ℤ) ≤ b ∧ b ≤ H)
  omega

noncomputable def cap : ℕ := max (ap^3).natDegree (bp^2).natDegree

lemma root_limit (p q : ℤ[X]) (a b : ℤ) :
    (p * C b - C a * q).roots.toFinset.card ≤ max p.natDegree q.natDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le _ _).trans (max_le_max (natDegree_mul_C_le p b)
      (natDegree_C_mul_le a q))))

lemma count (N H : ℕ) (E : ℕ → RatEllipticCurve)
    (hr : ∀ i < N, coords (E i) ∈ pool H)
    (hs : ∀ i < N, param i ∈ (fibre (E i)).roots) :
    N ≤ cap * (pool H).ncard := by
  classical
  let T := (Finset.range N).image E
  have hT : T.card ≤ (pool H).ncard := by
    rw [← Finset.card_image_of_injective T coords_injective, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (finite_pool H)
    intro y hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact hr i (Finset.mem_range.mp hi)
  apply le_trans _ (Nat.mul_le_mul_left cap hT)
  rw [← Finset.card_range N]
  apply Finset.card_le_mul_card_image_of_maps_to (f := E) (fun _ hi => Finset.mem_image_of_mem E hi)
  intro e _
  apply le_trans _ (show (fibre e).roots.toFinset.card ≤ cap from
    root_limit (ap^3) (bp^2) (e.A^3) (e.B^2))
  apply Finset.card_le_card_of_injOn (fun i : ℕ => param i)
  · intro i hi
    obtain ⟨hi0, rfl⟩ := Finset.mem_filter.mp hi
    exact Multiset.mem_toFinset.mpr (hs i (Finset.mem_range.mp hi0))
  · intro i _ j _ h
    exact Int.ofNat_injective (param_inj h)

end CurveCensus
