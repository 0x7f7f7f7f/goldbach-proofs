import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Peak
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Incidence

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! A square identity at the leaves. No division by a polynomial is needed. -/
noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open scoped Classical

def energy (m : ℕ) (E G S T : R[X]) :=
  m • (G*G) - (G*E*S + G*E*S) + E*E*(S*S - (G*T + G*T))

theorem energy_near {n b : ℕ} (hn : 4 ≤ n) (m : ℕ) {E G S T G' S' T' : R[X]}
    (he : E.natDegree = b) (hg : Near b n G G') (hs : Near b (n-1) S S')
    (ht : Near b (n-2) T T') :
    Near b (n+n) (energy m E G S T) (energy m E G' S' T') := by
  have e : Near b 1 E E := Near.self (by decide) (by rw [he,Nat.mul_one])
  have l := (hg.mul e).mul hs
  rw [show n+1+(n-1) = n+n by omega] at l
  have p := hg.mul ht
  rw [show n+(n-2) = n-1+(n-1) by omega] at p
  have r := (e.mul e).mul ((hs.mul hs).sub (p.add p))
  rw [show 1+1+(n-1+(n-1)) = n+n by omega] at r
  exact (((hg.mul hg).nsmul m).sub (l.add l)).add r

private theorem sum_sq {ι : Type} (s : Multiset ι) (f : ι → R[X]) (G E : R[X]) :
    over s (fun z => (G-E*f z)^2) =
      s.card • (G*G) - (G*E*over s f + G*E*over s f) +
      E*E*over s (fun z => f z^2) := by
  have hh : s.card • (G*G) = over s (fun _ => G*G) := by
    rw [over,Multiset.map_const',Multiset.sum_replicate]
  rw [hh]
  unfold over
  simp only [← Multiset.sum_map_mul_left, ← Multiset.sum_map_add, ← Multiset.sum_map_sub]
  apply over_congr
  intro z _
  ring

variable {P : Pack} {B : RTree}

theorem energy_eq (hn : 4 ≤ P.size) (ρ : RTree → RTree) (E : R[X]) :
    energy P.tips.card E (P.whole ρ) (P.leaves ρ) (P.double ρ) =
    over P.tips (fun z => (P.whole ρ - E*body ρ z.1)^2) := by
  have hh : (P.leaves ρ)^2 - P.whole ρ * 2 * P.double ρ =
      over P.tips (fun z => (body ρ z.1)^2) := by
    rw [leaves_eq]
    have hx := leaf_variance_three P (by omega) (body ρ) (body_add ρ)
    change _ = over (P.sides 1) (fun t => body ρ t ^ 2) at hx
    exact hx.trans (over_map P.tips Prod.fst (fun t => body ρ t ^ 2))
  rw [sum_sq P.tips (fun z => body ρ z.1),← hh]
  change _ = P.tips.card • (P.whole ρ * P.whole ρ) -
    (P.whole ρ*E*P.leaves ρ + P.whole ρ*E*P.leaves ρ) + _
  unfold energy
  ring

theorem ref_energy (hn : 4 ≤ P.size) (B : RTree) :
    energy P.tips.card B.L (P.whole (fun _ => B)) (P.leaves (fun _ => B))
      (P.double (fun _ => B)) = 0 := by
  rw [energy_eq hn]
  apply over_zero
  intro z hz
  obtain ⟨he,hz'⟩ := tip_spec hz
  rw [whole, ← he, body_add, body_const B z.2, hz', pow_one, mul_comm,
    sub_self, zero_pow (by decide)]

theorem Comparison.tip_bound (h : P.Comparison B) (hn : 4 ≤ P.size)
    {z : Bag × Bag} (hz : z ∈ P.tips) :
    let F := P.whole id - B.L * body id z.1
    F.natDegree + F.natDegree ≤ B.order * (P.size + P.size - 1) := by
  have he := (energy_near hn P.tips.card B.L_degree (h.whole_near (by omega))
    (h.leaves_near (by omega)) (h.double_near hn)).estimate
  rw [ref_energy hn,sub_zero,energy_eq hn] at he
  exact square_degree he hz

theorem Comparison.tip_small (h : P.Comparison B) (hn : 4 ≤ P.size)
    {z : Bag × Bag} (hz : z ∈ P.tips) {A : RTree} (ha : z.2 = {A}) :
    (A.L-B.L).natDegree + (A.L-B.L).natDegree ≤ B.order := by
  by_cases he : A.L - B.L = 0
  · simp [he]
  have e : P.whole id - B.L * body id z.1 = body id z.1 * (A.L-B.L) := by
    rw [whole, ← (tip_spec hz).1, ha, body_add, body_single, id_eq, mul_sub,
      mul_comm B.L]
  have hl := h.tip_bound hn hz
  dsimp only at hl
  rw [e, natDegree_mul (body_monic ..).ne_zero he, fill_tip h.fit hz] at hl
  rw [show P.size + P.size - 1 = (P.size-1)+(P.size-1)+1 by omega,
    Nat.mul_add,Nat.mul_add,Nat.mul_one] at hl
  omega

theorem Comparison.tip_zero (h : P.Comparison B) (hn : 4 ≤ P.size)
    {k : ℕ} (hk : k+k < B.order) {z : Bag × Bag} (hz : z ∈ P.tips) :
    over z.2 (delta B k) = 0 := by
  obtain ⟨A,ha⟩ := Multiset.card_eq_one.mp (tip_spec hz).2
  have he := h.tip_small hn hz ha
  rw [ha,over,Multiset.map_singleton,Multiset.sum_singleton,delta,
    coeff_eq_zero_of_natDegree_lt (by omega)]

end StanleyRed.Decoration.Pack
