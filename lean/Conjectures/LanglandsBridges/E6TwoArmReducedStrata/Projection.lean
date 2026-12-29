import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Transport
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Indices

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

namespace Projection

variable {k : Type} [Field k] {a b : ℕ} {τ : Fin 6 → ℕ} {f : Coord k}

/- Each root in the middle arm is the sum of precisely four cross-arm pairs. -/
private def pairs : Fin 8 → Finset (Fin 8 × Fin 8) :=
  ![{(0,3), (1,2), (2,1), (3,0)},
    {(0,5), (1,4), (4,1), (5,0)},
    {(0,6), (2,4), (4,2), (6,0)},
    {(0,7), (3,4), (5,2), (6,1)},
    {(1,6), (2,5), (4,3), (7,0)},
    {(1,7), (3,5), (5,3), (7,1)},
    {(2,7), (3,6), (6,3), (7,2)},
    {(4,7), (5,6), (6,5), (7,4)}]

set_option maxHeartbeats 10000000 in
private theorem pair_filter : ∀ i : Fin 8,
    Finset.univ.filter (fun p : Fin 8 × Fin 8 => xR p.1 + zR p.2 = wR i) = pairs i := by
  decide +kernel

private theorem pair_sum (x r : Vec k) (i : Fin 8) :
    (∑ p : Fin 8, ∑ q : Fin 8, if xR p + zR q = wR i then x p * r q else 0) =
      br x r i := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter, pair_filter]
  fin_cases i <;> simp [pairs, br, Finset.sum_insert] <;> abel

private theorem reindex_sum (p : Fin 8 → D) (s : List D)
    (hm : ∀ r, r ∈ s ↔ ∃ i, r = p i) (hi : Function.Injective p) (F : D → Pol k) :
    ∑ r ∈ s.toFinset, F r = ∑ i, F (p i) := by
  have hs : s.toFinset = Finset.univ.image p := by
    ext r
    simp only [List.mem_toFinset, hm, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun _ => eq_comm
  rw [hs, Finset.sum_image hi.injOn]

private theorem corr_wR (a b : ℕ) (τ : Fin 6 → ℕ) (f : Coord k) (i : Fin 8) :
    corr a b τ f (wR i) =
      br (coX (full a b τ) f - coX (short a b) f) (coZ (short a b) f) i := by
  have hw : wR i ∈ ws := (mem_ws _).mpr ⟨i, rfl⟩
  rw [corr, reindex_sum xR xs mem_xs xR_injective]
  simp_rw [reindex_sum zR zs mem_zs zR_injective]
  simp only [hw, true_and]
  exact pair_sum (coX (full a b τ) f - coX (short a b) f) (coZ (short a b) f) i

private theorem corr_outside (a b : ℕ) (τ : Fin 6 → ℕ) (f : Coord k) {p : D}
    (hp : p ∉ ws) : corr a b τ f p = 0 := by
  simp [corr, hp]

private theorem coeff_zero_of_supp (hf : supp (full a b τ) f) (p : D) :
    f (p,0) = 0 :=
  not_ne_iff.mp fun h => Nat.lt_irrefl 0 (hf p 0 h).2.1

private theorem corr_const (hf : supp (full a b τ) f) (r : D) :
    (corr a b τ f r).coeff 0 = 0 := by
  rw [← constantCoeff_apply, corr, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro q _
  split
  · rw [map_mul, constantCoeff_apply (jet (short a b) f q), coeff_jet,
      coeff_zero_of_supp hf, ite_self, mul_zero]
  · exact map_zero _

private theorem proj_supp (hf : supp (full a b τ) f) : supp (short a b) (proj a b τ f) := by
  intro p j hj
  simp only [proj] at hj
  by_cases hlt : j < short a b p
  · rw [ite_eq_left hlt] at hj
    refine ⟨?_, ?_, hlt⟩
    · by_cases hp : p ∈ ws
      · exact (mem_roots _).mpr (Or.inr (Or.inl ((mem_ws p).mp hp)))
      · rw [corr_outside a b τ f hp, coeff_zero, add_zero] at hj
        exact (hf p j hj).1
    · apply Nat.pos_of_ne_zero
      rintro rfl
      exact hj (by rw [coeff_zero_of_supp hf, corr_const hf, zero_add])
  · exact (hj (ite_eq_right hlt)).elim

private theorem proj_jet_outside (a b : ℕ) (τ : Fin 6 → ℕ) (f : Coord k) {p : D}
    (hp : p ∉ ws) : jet (short a b) (proj a b τ f) p = jet (short a b) f p := by
  ext j
  rw [coeff_jet, coeff_jet]
  simp only [proj, corr_outside a b τ f hp, coeff_zero, add_zero]
  split <;> rfl

private theorem side_cong (hf : supp (full a b τ) f) (p : D) :
    Cong (short a b p) (jet (full a b τ) f p) (jet (short a b) f p) := by
  rw [congr_iff]
  intro j hj
  rw [hf.coeff, coeff_jet, ite_eq_left hj]

private theorem proj_cong (hf : supp (full a b τ) f) (p : D) :
    Cong (short a b p) (jet (short a b) (proj a b τ f) p)
      (jet (full a b τ) f p + corr a b τ f p) := by
  rw [congr_iff]
  intro j hj
  rw [coeff_jet, ite_eq_left hj, coeff_add, hf.coeff]
  exact ite_eq_left hj

end Projection

open Projection

theorem projection {k : Type} [Field k] [CharP k 2] {a b : ℕ} {τ : Fin 6 → ℕ}
    {f : Coord k} (hf : supp (full a b τ) f)
    (hg : good a b (coX (full a b τ) f) (coW (full a b τ) f) (coZ (full a b τ) f)) :
    supp (short a b) (proj a b τ f) ∧ good a b (coX (short a b) (proj a b τ f))
      (coW (short a b) (proj a b τ f)) (coZ (short a b) (proj a b τ f)) := by
  have hx : coX (short a b) (proj a b τ f) = coX (short a b) f := by
    funext i
    apply proj_jet_outside
    rintro hp
    obtain ⟨j, hj⟩ := (mem_ws _).mp hp
    exact xR_ne_wR i j hj
  have hr : coZ (short a b) (proj a b τ f) = coZ (short a b) f := by
    funext i
    apply proj_jet_outside
    rintro hp
    obtain ⟨j, hj⟩ := (mem_ws _).mp hp
    exact wR_ne_zR j i hj.symm
  refine ⟨proj_supp hf, ?_⟩
  rw [hx, hr]
  apply transport hg
  · intro i
    simpa only [short_xR, coX] using side_cong hf (xR i)
  · intro i
    simpa only [short_zR, coZ] using side_cong hf (zR i)
  · intro i
    simpa only [short_wR, corr_wR, Pi.add_apply, coW] using proj_cong hf (wR i)

end ETS
