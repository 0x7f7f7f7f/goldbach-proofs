import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Exits
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.TwoList

noncomputable section
open scoped Classical
namespace EIC

namespace FirstArith

private def r₁ : L := ![2,1,1,0,2,2,2,1]
private def r₂ : L := ![2,1,1,1,2,2,1,1]
private def r₃ : L := ![2,1,2,1,2,1,1,1]
private def r₄ : L := ![2,1,2,1,2,2,1,0]
private def r₅ : L := ![3,1,2,1,2,1,1,0]

private def y : L := ![2,1,2,1,2,2,1,1]
private def z : L := ![3,1,2,1,2,1,1,1]
private def u : L := ![3,1,2,1,2,2,1,0]
private def v : L := ![3,2,2,1,2,1,1,0]

variable {K : Type} [Field K] {c : K} {X Z : Space K}

private theorem rows [CharP K 3]
    (hz : ∀ b : L, Rt b → 0 < ht b → coord Z b =
      (if b = beta then c else 0) + ∑ i : I, (xiCoeff b i : K) * coord X (b + e i)) :
    coord Z r₁ = coord X pivot ∧
      coord X pivot + c = coord Z r₂ + coord Z r₃ + coord Z r₄ + coord Z r₅ + coord Z beta := by
  have row (b : L) (hb : Rt b ∧ 0 < ht b ∧ b ≠ beta) :
      coord Z b = ((exits b).map (fun p => (p.2 : K) * coord X p.1)).sum := by
    rw [hz b hb.1 hb.2.1, ite_eq_right hb.2.2, zero_add, sum_xiCoeff]
  have e₁ : exits r₁ = [(pivot,1)] := by decide +kernel
  have e₂ : exits r₂ = [(y,1), (pivot,1)] := by decide +kernel
  have e₃ : exits r₃ = [(z,-1), (y,1)] := by decide +kernel
  have e₄ : exits r₄ = [(u,-1), (y,1)] := by decide +kernel
  have e₅ : exits r₅ = [(v,-1), (u,1), (z,1)] := by decide +kernel
  have e₆ : exits beta = [(v,1)] := by decide +kernel
  constructor
  · rw [row r₁ (by decide +kernel), e₁]
    simp
  · rw [row r₂ (by decide +kernel), row r₃ (by decide +kernel), row r₄ (by decide +kernel),
        row r₅ (by decide +kernel), hz beta (by decide +kernel) (by decide +kernel),
        sum_xiCoeff, e₂, e₃, e₄, e₅, e₆]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
      Int.cast_neg, neg_one_mul, one_mul, add_zero, ite_true]
    have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
    linear_combination -(coord X y) * h3

end FirstArith

open FirstArith in
theorem first_arith {K : Type} [Field K] [CharP K 3] (κ : I → ℕ) (c : K)
    (hc : c ≠ 0) (X Z : Space K)
    (hz : ∀ b : L, Rt b → 0 < ht b → coord Z b =
      (if b = beta then c else 0) + ∑ i : I, (xiCoeff b i : K) * coord X (b + e i))
    (hcut : cut κ 1 Z) :
    let h := 6 * κ 0 + 3 * κ 1 + 4 * κ 2 + 2 * κ 3 +
      5 * κ 4 + 4 * κ 5 + 3 * κ 6 + 2 * κ 7
    (2 ≤ κ 3 → coord X pivot = -c) ∧
      (κ 3 ≤ 1 → κ 7 = 0 → 7 ≤ h →
        ∃ m : ℕ, 0 < m ∧
          κ = ![0,0,0,(if h % 3 = 2 then 1 else 0),0,
                (if h % 3 = 1 then 1 else 0),m,0]) := by
  intro h
  obtain ⟨hr, hs⟩ := rows hz
  have hcommon (hm : 2 ≤ κ 3 ∨ (κ 7 = 0 ∧ 7 ≤ h)) : coord X pivot + c = coord Z beta := by
    dsimp only [h] at hm
    have h₂ := hcut r₂ (by decide +kernel) (by simp [wt, Fin.sum_univ_eight, r₂]; omega)
    have h₃ := hcut r₃ (by decide +kernel) (by simp [wt, Fin.sum_univ_eight, r₃]; omega)
    have h₄ := hcut r₄ (by decide +kernel) (by simp [wt, Fin.sum_univ_eight, r₄]; omega)
    have h₅ := hcut r₅ (by decide +kernel) (by simp [wt, Fin.sum_univ_eight, r₅]; omega)
    simpa only [h₂, h₃, h₄, h₅, zero_add] using hs
  constructor
  · intro h3
    have hb := hcut beta (by decide +kernel) (by simp [wt, Fin.sum_univ_eight, beta]; omega)
    exact eq_neg_of_add_eq_zero_left ((hcommon (.inl h3)).trans hb)
  · intro h3 h7 hh
    have hu := hcommon (.inr ⟨h7, hh⟩)
    dsimp only [h] at hh
    have h₁ := hcut r₁ (by decide +kernel) (by simp [wt, Fin.sum_univ_eight, r₁]; omega)
    have hb : wt κ beta ≤ 1 := by
      by_contra! hn
      have hβ := hcut beta (by decide +kernel) hn
      exact hc (by simpa only [← hr, h₁, hβ, zero_add] using hu)
    simp [wt, Fin.sum_univ_eight, beta] at hb
    have hk₀ : κ 0 = 0 := by omega
    have hk₁ : κ 1 = 0 := by omega
    have hk₂ : κ 2 = 0 := by omega
    have hk₄ : κ 4 = 0 := by omega
    refine ⟨κ 6, by omega, ?_⟩
    have hm : h % 3 = 2 * κ 3 + κ 5 := by
      have he : h = 2 * κ 3 + κ 5 + 3 * (κ 5 + κ 6) := by dsimp only [h]; omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    funext i
    fin_cases i <;> simp [hm] <;> (try split) <;> omega

end EIC
