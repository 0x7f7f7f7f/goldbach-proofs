import Conjectures.LanglandsBridges.MinusculeResidueProfileIsomorphism.Cartesian
import Conjectures.LanglandsBridges.MinusculeResidueProfileIsomorphism.Profiles

/- The three-point relation and its extension from the central grades. -/

/- Three-point consistency. All arguments here work over an arbitrary
   characteristic-zero field once the listed identities of the cubic hold. -/
noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K]

def infSim (A : U → U → K) (d : K) : Prop :=
  ∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k + A k t * C i j t)) = d * C i j k

structure CubicFacts (K : Type) [Field K] : Prop where
  hh : ∀ (x : V K) (i : U), 3 * h (h x) i = 4 * N x * x i
  tr : ∀ (A : U → U → K) (d : K), infSim A d → (∑ i, A i i) = 9 * d
  stab : ∀ (A : U → U → K) (d : K), infSim A d ↔
    ∀ x : V K, 3 * (∑ i, ∑ j, x i * A i j * h x j) = d * N x

theorem infSim.scale {A : U → U → K} {d : K} (ha : infSim A d) (t : K) :
    infSim (fun i j => t * A i j) (t * d) := by
  intro i j k
  rw [mul_assoc, ← ha i j k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [CharZero K]

theorem CubicFacts.hh_div (F : CubicFacts K) (x : V K) (i : U) :
    h (h x) i = (4 / 3 * N x) * x i := by
  linear_combination F.hh x i / 3

theorem CubicFacts.N_h (F : CubicFacts K) (x : V K) : N (h x) = (4 / 3 * N x) * N x := by
  conv_lhs => unfold N
  conv_rhs => rhs; unfold N
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.hh_div]
  ring

theorem stab_transpose (F : CubicFacts K) (A : U → U → K) (d : K) (ha : infSim A d) :
    infSim (fun i j => A j i) d := by
  have H (x : V K) :
      3 * (∑ i, ∑ j, h x i * A j i * h (h x) j) = d * N (h x) := by
    rw [F.N_h x, Finset.sum_comm]
    calc
      _ = (4 / 3 * N x) * (3 * (∑ i, ∑ j, x i * A i j * h x j)) := by
        simp only [Finset.mul_sum, F.hh_div]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [(F.stab A d).mp ha x]; ring
  apply (F.stab _ d).mpr
  let f (x : V K) := 3 * (∑ i, ∑ j, x i * A j i * h x j) - d * N x
  have hp : ∃ P : MvPolynomial U K, ∀ x, MvPolynomial.eval x P = f x := by
    refine ⟨3 * (∑ i, ∑ j, MvPolynomial.X i * MvPolynomial.C (A j i) * h_poly j) -
      MvPolynomial.C d * N_poly, ?_⟩
    intro x
    simp only [f, map_sub, map_mul, map_sum, map_ofNat, MvPolynomial.eval_X,
      MvPolynomial.eval_C, eval_h_poly, eval_N_poly]
  have hz (x : V K) : N x ^ 3 * f x = 0 := by
    have he : h (h x) = (4 / 3 * N x) • x := funext (F.hh_div x)
    have hzero := H (h x)
    rw [he, N_smul] at hzero
    have scale : (∑ i, ∑ j, ((4 / 3 * N x) • x) i * A j i * h ((4 / 3 * N x) • x) j) =
        (4 / 3 * N x) ^ 3 * (∑ i, ∑ j, x i * A j i * h x j) := by
      simp only [h_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [scale] at hzero
    dsimp only [f]
    linear_combination 27 * hzero / 64
  intro x
  exact sub_eq_zero.mp (N_pow_cancel 3 hp hz x)


omit [CharZero K] in
/-- The xxx Jacobi identities are precisely the infinitesimal stabilizer
    equations. The trace assertion is needed when two distinguished ends meet. -/
theorem triple_same (R : U → U → K)
    (J : ∀ i j k, b (R k) i j + b (R i) j k + b (R j) k i = 0) : infSim R 0 := by
  intro i j k
  rw [zero_mul, ← J i j k]
  simp only [b, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [C₁₂ i t k, C₂₃ t i k, C₂₃ i j t, C₁₂ i t j]
  ring

omit [CharZero K] in
/-- Multiply xxy Jacobi by xᵢ xⱼ and sum the two equal mixed terms. -/
theorem triple_row (q : V K) (D : U → U → K)
    (J : ∀ i j, b q i j + D i j + D j i = 0) (x : V K) :
    (∑ t, q t * h x t) + 2 * (∑ i, ∑ j, x i * D i j * x j) = 0 := by
  have swapped : (∑ i, ∑ j, D j i * x i * x j) =
      ∑ i, ∑ j, x i * D i j * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← b_contract, two_mul, ← swapped]
  conv_lhs => rhs; lhs; rw [swapped]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  linear_combination x i * x j * J i j

theorem triple_contract (F : CubicFacts K) (Q : U → U → K)
    (A : U → U → U → K) (d : V K) (ha : ∀ i, infSim (A i) (d i))
    (J : ∀ i j k, b (Q k) i j + A i k j + A j k i = 0) (x : V K) :
    (∑ k, ∑ t, Q k t * h x k * h x t) * 3 + 2 * N x * (∑ i, d i * x i) = 0 := by
  have E (i : U) : 3 * (∑ k, ∑ j, x i * A i k j * x j * h x k) = d i * N x * x i := by
    have H := (F.stab _ _).mp (stab_transpose F (A i) (d i) (ha i)) x
    rw [← H, Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have J' (k : U) : (∑ t, Q k t * h x k * h x t) * 3 +
      (∑ i, 2 * (3 * ∑ j, x i * A i k j * x j * h x k)) = 0 := by
    have H := triple_row (Q k) (fun i j => A i k j) (fun i j => J i j k) x
    calc
      _ = ((∑ t, Q k t * h x t) +
          2 * (∑ i, ∑ j, x i * A i k j * x j)) * (3 * h x k) := by
        rw [add_mul]
        congr 1
        · simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [H, zero_mul]
  have H := Finset.sum_eq_zero (s := Finset.univ) (fun k _ => J' k)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm
    (f := fun k i => 2 * (3 * ∑ j, x i * A i k j * x j * h x k))] at H
  rw [← H]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.mul_sum, E]
  ring

/-- The xxy equations force both the symmetric yy row and its coefficient.
    No division by a coordinate or by a possibly vanishing norm is involved. -/
theorem triple_mixed (F : CubicFacts K) (Q : U → U → K)
    (A : U → U → U → K) (d : V K) (ha : ∀ i, infSim (A i) (d i))
    (J : ∀ i j k, b (Q k) i j + A i k j + A j k i = 0) :
    ∀ i j, Q i j + Q j i = -b d i j := by
  let R (i j : U) := Q i j + Q j i + b d i j
  have comm (i j : U) : R i j = R j i := by
    unfold R
    rw [add_comm (Q i j), b_comm d i j]
  have zero (x : V K) : (∑ i, ∑ j, R i j * h x i * h x j) = 0 := by
    have symm : (∑ i, ∑ j, Q j i * h x i * h x j) = ∑ i, ∑ j, Q i j * h x i * h x j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have bsum : (∑ i, d i * h (h x) i) = (4 / 3 * N x) * ∑ i, d i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [F.hh_div]; ring
    simp only [R, add_mul, Finset.sum_add_distrib, symm, b_contract, bsum]
    linear_combination 2 * triple_contract F Q A d ha J x / 3
  intro i j
  exact eq_neg_of_add_eq_zero_left (quad_h_injective F.hh R comm zero i j)

end MinRes
end

/- A normalized row records a pair residue with the third colour fixed.
   The first quadratic block is divided by 10 so both diagonal blocks use b. -/
noncomputable section
open scoped Classical
namespace MinRes

structure TriRow (K : Type) [Field K] where
  L : V K
  R : V K
  A : U → U → K
  d : K
  sim : infSim A d

namespace TriRow

variable {K : Type} [Field K]

def e (p : TriRow K) : M K := pack p.R ((10 : K) • p.L) p.A

theorem e_raw (p : TriRow K) : raw (fun _ _ => True) p.e :=
  ⟨p.R, (10 : K) • p.L, p.A, p.d, p.sim, fun _ _ _ => rfl⟩

theorem smul_b (a : K) (v : V K) (i j : U) : b (a • v) i j = a * b v i j := by
  simp only [b, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem e_comm (p : TriRow K) (a b' : W) : p.e a b' = p.e b' a := by
  by_cases he : g a = g b'
  · unfold e pack
    rw [ite_eq_left (le_of_eq he), ite_eq_left (le_of_eq he.symm)]
    unfold B
    simp only [he, b_comm ((10 : K) • p.L) (idx a) (idx b'), b_comm p.R (idx a) (idx b')]
    rcases lt_or_eq_of_le (g_le b') with hlt | h3
    · interval_cases g b' <;> simp
    · simp [h3]
  · rcases lt_or_gt_of_ne he with h | h
    · exact (ite_eq_left h.le).trans (ite_eq_right (not_le.mpr h)).symm
    · exact (ite_eq_right (not_le.mpr h)).trans (ite_eq_left h.le).symm

variable [CharZero K]

theorem of_raw {D : M K} (hr : raw (fun a b => mid a ∧ mid b) D) :
    ∃ p : TriRow K, ∀ a b, mid a → mid b → p.e a b = D a b := by
  obtain ⟨v, l, A, d, hA, hm⟩ := hr
  refine ⟨⟨(10 : K)⁻¹ • l, v, A, d, hA⟩, ?_⟩
  intro a b ha hb
  change pack v ((10 : K) • ((10 : K)⁻¹ • l)) A a b = D a b
  rw [show (10 : K) • ((10 : K)⁻¹ • l) = l by
    rw [smul_inv_smul₀ (by norm_num : (10 : K) ≠ 0)]]
  exact (hm a b ⟨ha, hb⟩).symm

theorem e11 (p : TriRow K) (i j : U) : p.e (w₁ i) (w₁ j) = b p.L i j := by
  rw [e, pack_11, smul_b]
  ring

theorem e02 (p : TriRow K) (i : U) : p.e 0 (w₂ i) = -2 * p.L i := by
  rw [raw_02 p.e_raw, e11, b_rec]

theorem e03 (F : CubicFacts K) (p : TriRow K) : p.e 0 55 = -3 * p.d := by
  rw [e, pack_03, F.tr _ _ p.sim]
  ring

omit [CharZero K] in
theorem e22 (p : TriRow K) (i j : U) : p.e (w₂ i) (w₂ j) = b p.R i j := by
  rw [e, pack_22]

omit [CharZero K] in
theorem e12 (p : TriRow K) (i j : U) : p.e (w₁ i) (w₂ j) = p.A j i := by
  rw [e, pack_12]

omit [CharZero K] in
theorem e21 (p : TriRow K) (i j : U) : p.e (w₂ i) (w₁ j) = p.A i j := by
  rw [e_comm, e12]

omit [CharZero K] in
theorem e13 (p : TriRow K) (i : U) : p.e (w₁ i) 55 = -3 * p.R i / 2 := by
  rw [e, pack_13]

omit [CharZero K] in
theorem e00 (p : TriRow K) : p.e 0 0 = 0 := by norm_num [e, pack, B]

omit [CharZero K] in
theorem e01 (p : TriRow K) (i : U) : p.e 0 (w₁ i) = 0 := by norm_num [e, pack, B]

omit [CharZero K] in
theorem e23 (p : TriRow K) (i : U) : p.e (w₂ i) 55 = 0 := by norm_num [e, pack, B]

omit [CharZero K] in
theorem e33 (p : TriRow K) : p.e 55 55 = 0 := by norm_num [e, pack, B]


omit [CharZero K] in
theorem e10 (p : TriRow K) (i : U) : p.e (w₁ i) 0 = 0 := by rw [e_comm, e01]

theorem e20 (p : TriRow K) (i : U) : p.e (w₂ i) 0 = -2 * p.L i := by rw [e_comm, e02]

theorem e30 (F : CubicFacts K) (p : TriRow K) : p.e 55 0 = -3 * p.d := by rw [e_comm, e03 F]

omit [CharZero K] in
theorem e31 (p : TriRow K) (i : U) : p.e 55 (w₁ i) = -3 * p.R i / 2 := by rw [e_comm, e13]

omit [CharZero K] in
theorem e32 (p : TriRow K) (i : U) : p.e 55 (w₂ i) = 0 := by rw [e_comm, e23]

def cyc (p : W → TriRow K) (a b c : W) : Prop :=
  (p c).e a b + (p a).e b c + (p b).e c a = 0

def central (p : W → TriRow K) : Prop :=
  ∀ a b c : W, mid a → mid b → mid c → cyc p a b c

variable {p : W → TriRow K}

theorem central.left_stab (hp : central p) :
    infSim (fun i => (p (w₁ i)).L) 0 := by
  apply triple_same
  intro i j k
  simpa only [cyc, e11] using hp _ _ _ (mid_w₁ i) (mid_w₁ j) (mid_w₁ k)

omit [CharZero K] in
theorem central.right_stab (hp : central p) :
    infSim (fun i => (p (w₂ i)).R) 0 := by
  apply triple_same
  intro i j k
  simpa only [cyc, e22] using hp _ _ _ (mid_w₂ i) (mid_w₂ j) (mid_w₂ k)

theorem central.xxy (hp : central p) (F : CubicFacts K) :
    ∀ i j, (p (w₂ i)).L j + (p (w₂ j)).L i = -b (fun s => (p (w₁ s)).d) i j := by
  apply triple_mixed F (fun i => (p (w₂ i)).L) (fun i => (p (w₁ i)).A)
    (fun i => (p (w₁ i)).d) (fun i => (p (w₁ i)).sim)
  intro i j k
  simpa only [cyc, e11, e12, e21] using hp _ _ _ (mid_w₁ i) (mid_w₁ j) (mid_w₂ k)

theorem central.yyx (hp : central p) (F : CubicFacts K) :
    ∀ i j, (p (w₁ i)).R j + (p (w₁ j)).R i = -b (fun s => (p (w₂ s)).d) i j := by
  apply triple_mixed F (fun i => (p (w₁ i)).R) (fun i k j => (p (w₂ i)).A j k)
    (fun i => (p (w₂ i)).d) (fun i => stab_transpose F _ _ (p (w₂ i)).sim)
  intro i j k
  simpa only [cyc, e22, e12, e21] using hp _ _ _ (mid_w₂ i) (mid_w₂ j) (mid_w₁ k)

/-- Complete the two extreme rows. Products 2 · 3/2 and 9 / 3 must agree. -/
def left (hp : central p) (F : CubicFacts K) : TriRow K where
  L := 0
  R := (-2 : K) • (fun i => (p (w₁ i)).d)
  A := fun i j => 2 * (p (w₁ j)).L i
  d := 0
  sim := by simpa only [mul_zero] using (stab_transpose F _ _ hp.left_stab).scale 2

def right (hp : central p) : TriRow K where
  L := (-3 / 2 : K) • (fun i => (p (w₂ i)).d)
  R := 0
  A := fun i j => 3 / 2 * (p (w₂ i)).R j
  d := 0
  sim := by simpa only [mul_zero] using hp.right_stab.scale (3 / 2)

def completed (hp : central p) (F : CubicFacts K) (a : W) : TriRow K :=
  if a = 0 then left hp F else if a = 55 then right hp else p a

theorem completed_mid (hp : central p) (F : CubicFacts K) {a : W} (ha : mid a) :
    completed hp F a = p a := by
  have hn : a ≠ 0 := fun h => not_mid_zero (h ▸ ha)
  have hl : a ≠ 55 := fun h => not_mid_last (h ▸ ha)
  rw [completed, ite_eq_right hn, ite_eq_right hl]

theorem completed_zero (hp : central p) (F : CubicFacts K) :
    completed hp F 0 = left hp F := by rw [completed, ite_eq_left rfl]

theorem completed_last (hp : central p) (F : CubicFacts K) :
    completed hp F 55 = right hp := by
  rw [completed, ite_eq_right (by decide : (55 : W) ≠ 0), ite_eq_left rfl]

end TriRow
end MinRes
end

/- The local extension on all 56 colours. The scalar in the mixed xxy
   identity is also the scalar that forces consistency with two endpoints. -/
noncomputable section
open scoped Classical
namespace MinRes
namespace TriRow

variable {K : Type} [Field K] [CharZero K] {p : W → TriRow K}

theorem completed_one (hp : central p) (F : CubicFacts K) (i : U) :
    completed hp F (w₁ i) = p (w₁ i) := completed_mid hp F (mid_w₁ i)

theorem completed_two (hp : central p) (F : CubicFacts K) (i : U) :
    completed hp F (w₂ i) = p (w₂ i) := completed_mid hp F (mid_w₂ i)

omit [CharZero K] in
theorem b_zero_row (i j : U) : b (0 : V K) i j = 0 := by simp [b]

theorem cyc_zero (hp : central p) (F : CubicFacts K) (a b' : W) :
    cyc (completed hp F) 0 a b' := by
  rcases W_cases a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    rcases W_cases b' with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    simp [cyc, completed_zero, completed_one, completed_two, completed_last, left, right,
      e00, e01, e02, e03 F, e10, e11, e12, e13, e20, e21, e22, e23, e30 F, e31, e32, e33,
      b_zero_row, smul_b, -neg_smul] <;> ring_nf
  linear_combination -2 * hp.xxy F i j

theorem cyc_last (hp : central p) (F : CubicFacts K) (a b' : W) :
    cyc (completed hp F) 55 a b' := by
  rcases W_cases a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    rcases W_cases b' with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    simp [cyc, completed_zero, completed_one, completed_two, completed_last, left, right,
      e00, e01, e02, e03 F, e10, e11, e12, e13, e20, e21, e22, e23, e30 F, e31, e32, e33,
      b_zero_row, smul_b, -neg_smul] <;> ring_nf
  linear_combination -3 * hp.yyx F i j / 2

omit [CharZero K] in
theorem cyc.rotate {a b c : W} (h : cyc p a b c) : cyc p b c a := by
  unfold cyc at h ⊢
  linear_combination h

theorem cases_three (a : W) : a = 0 ∨ a = 55 ∨ mid a := by
  rcases W_cases a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> simp

theorem completed_cyc (hp : central p) (F : CubicFacts K) (a b c : W) :
    cyc (completed hp F) a b c := by
  rcases cases_three a with rfl | rfl | ha
  · exact cyc_zero hp F _ _
  · exact cyc_last hp F _ _
  rcases cases_three b with rfl | rfl | hb
  · exact (cyc_zero hp F c a).rotate.rotate
  · exact (cyc_last hp F c a).rotate.rotate
  rcases cases_three c with rfl | rfl | hc
  · exact (cyc_zero hp F a b).rotate
  · exact (cyc_last hp F a b).rotate
  unfold cyc
  rw [completed_mid hp F ha, completed_mid hp F hb, completed_mid hp F hc]
  exact hp _ _ _ ha hb hc

end TriRow

variable {K : Type} [Field K] [CharZero K]

/-- Any central three-point residue extends to full pair residues satisfying
    the three-term relation, with the original 54-colour restriction fixed. -/
theorem extend_triangle (F : CubicFacts K) (T : W → W → W → K)
    (_hs : ∀ i j k, mid i → mid j → mid k → T i j k = T j i k)
    (hj : ∀ i j k, mid i → mid j → mid k → T i j k + T j k i + T k i j = 0)
    (hr : ∀ k, mid k → raw (fun i j => mid i ∧ mid j) (fun i j => T i j k)) :
    ∃ S : W → W → W → K,
      (∀ i j k, mid i → mid j → mid k → S i j k = T i j k) ∧
      (∀ i j k, S i j k = S j i k) ∧
      (∀ i j k, S i j k + S j k i + S k i j = 0) ∧
      ∀ k, raw (fun _ _ => True) (fun i j => S i j k) := by
  have hrow (k : W) : ∃ q : TriRow K, ∀ i j, mid i → mid j → mid k → q.e i j = T i j k := by
    by_cases hk : mid k
    · obtain ⟨q, hq⟩ := TriRow.of_raw (hr k hk)
      exact ⟨q, fun i j hi hj _ => hq i j hi hj⟩
    · obtain ⟨q, _⟩ := TriRow.of_raw (hr _ (mid_w₁ 0))
      exact ⟨q, fun _ _ _ _ h => (hk h).elim⟩
  choose p hp using hrow
  have hc : TriRow.central p := by
    intro i j k hi hj' hk
    unfold TriRow.cyc
    rw [hp _ _ _ hi hj' hk, hp _ _ _ hj' hk hi, hp _ _ _ hk hi hj']
    exact hj i j k hi hj' hk
  refine ⟨fun a b c => (TriRow.completed hc F c).e a b, ?_, ?_, ?_, ?_⟩
  · intro i j k hi hj' hk
    change (TriRow.completed hc F k).e i j = T i j k
    rw [TriRow.completed_mid hc F hk]
    exact hp k i j hi hj' hk
  · exact fun _ _ _ => TriRow.e_comm _ _ _
  · exact TriRow.completed_cyc hc F
  · exact fun _ => TriRow.e_raw _

end MinRes
end

/- A frame fixes the three sites, the colours outside them, and the common
   tail of the contraction word. The surviving vertex is always a. -/
noncomputable section
open scoped Classical
namespace MinRes
open EdgeOps

variable {K : Type} [Field K] {r m : ℕ}

theorem edgeOn_dead_swap {S : Finset (I r)} {f : Words r → K}
    (hf : f ∈ edgeOn S m) {x y : I r} (hx : x ∉ S) (hy : y ∉ S) (H : Words r) :
    f (H.map (Prod.map (Equiv.swap x y) (Equiv.swap x y))) = f H := by
  unfold edgeOn at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w, _, hs, rfl⟩ := hg
    have fix (i : I r) (hi : i ∈ S) : Equiv.swap x y i = i := by
      have ha : i ≠ x := fun he => hx (he ▸ hi)
      have hb : i ≠ y := fun he => hy (he ▸ hi)
      simp [Equiv.swap_apply_def, ha, hb]
    have hw : w.map (Prod.map (Equiv.swap x y) (Equiv.swap x y)) = w := by
      have heq : w.map (Prod.map (Equiv.swap x y) (Equiv.swap x y)) = w.map id := by
        apply List.map_congr_left
        rintro ⟨i,j⟩ h
        obtain ⟨hi, hj⟩ := hs _ h
        exact Prod.ext (fix i hi) (fix j hj)
      simpa using heq
    have h := congrFun (eval_perm (K := K) (Equiv.swap x y) H) w
    rw [Function.comp_apply, hw] at h
    exact h
  | zero => rfl
  | add f g _ _ ihf ihg => simp only [Pi.add_apply, ihf, ihg]
  | smul a f _ ih => simp only [Pi.smul_apply, ih]

structure TriFrame (r : ℕ) where
  c : I r → W
  a : I r
  b : I r
  u : I r
  H : List (G r)
  hab : a ≠ b
  hau : a ≠ u
  hbu : b ≠ u

namespace TriFrame

variable (s : TriFrame r)

def paint (i j k : W) : I r → W := recolor (Function.update s.c s.u k) (s.a, s.b) i j

@[simp] theorem at_a (i j k : W) : s.paint i j k s.a = i := by
  simp [paint, recolor, s.hab]

@[simp] theorem at_b (i j k : W) : s.paint i j k s.b = j := by simp [paint, recolor]

@[simp] theorem at_u (i j k : W) : s.paint i j k s.u = k := by
  simp [paint, recolor, s.hau.symm, s.hbu.symm]

theorem away (i j k : W) {v : I r} (ha : v ≠ s.a) (hb : v ≠ s.b) (hu : v ≠ s.u) :
    s.paint i j k v = s.c v := by simp [paint, recolor, ha, hb, hu]

theorem paint_self : s.paint (s.c s.a) (s.c s.b) (s.c s.u) = s.c := by
  simp [paint, recolor]

theorem paint_ab (i j k x y : W) :
    recolor (s.paint i j k) (s.a, s.b) x y = s.paint x y k := by
  funext t
  by_cases ha : t = s.a
  · subst t; simp [recolor, s.hab]
  by_cases hb : t = s.b
  · subst t; simp [recolor]
  simp [paint, recolor, ha, hb]

theorem paint_au (i j k x y : W) :
    recolor (s.paint i j k) (s.a, s.u) x y = s.paint x j y := by
  funext t
  by_cases ha : t = s.a
  · subst t; simp [recolor, s.hau]
  by_cases hu : t = s.u
  · subst t; simp [recolor]
  by_cases hb : t = s.b
  · subst t; simp [recolor, ha, hu]
  simp [paint, recolor, ha, hb, hu]

theorem paint_bu (i j k x y : W) :
    recolor (s.paint i j k) (s.b, s.u) x y = s.paint i x y := by
  funext t
  by_cases hb : t = s.b
  · subst t; simp [recolor, s.hbu]
  by_cases hu : t = s.u
  · subst t; simp [recolor]
  by_cases ha : t = s.a
  · subst t; simp [recolor, hb, hu]
  simp [paint, recolor, ha, hb, hu]

theorem perm_ab (i j k : W) :
    s.paint i j k ∘ (Equiv.swap s.a s.b).symm = s.paint j i k := by
  funext t
  by_cases ha : t = s.a
  · subst t; simp
  by_cases hb : t = s.b
  · subst t; simp
  simp [paint, recolor, Equiv.swap_apply_def, ha, hb]

theorem perm_bu (i j k : W) :
    s.paint i j k ∘ (Equiv.swap s.b s.u).symm = s.paint i k j := by
  funext t
  by_cases hb : t = s.b
  · subst t; simp
  by_cases hu : t = s.u
  · subst t; simp
  by_cases ha : t = s.a
  · subst t; simp [Equiv.swap_apply_def, s.hab, s.hau]
  simp [paint, recolor, Equiv.swap_apply_def, ha, hb, hu]

def first (X : Y K r) (i j k : W) : K :=
  X (s.paint i j k) ((s.a,s.b)::(s.a,s.u)::s.H)
def second (X : Y K r) (i j k : W) : K :=
  X (s.paint i j k) ((s.a,s.u)::(s.a,s.b)::s.H)
def third (X : Y K r) (i j k : W) : K :=
  X (s.paint i j k) ((s.b,s.u)::(s.a,s.b)::s.H)

theorem sum_zero {X : Y K r} (he : ∀ c, X c ∈ edge (r-1)) (i j k : W) :
    s.first X i j k + s.second X i j k + s.third X i j k = 0 := by
  unfold first second third
  rw [edge_fork (he _) s.hab s.hau s.hbu]
  ring

end TriFrame
end MinRes
end

/- Identities for the three possible first contractions in a fixed frame.
   The swap of b with u only changes two labels already eliminated in the tail. -/
noncomputable section
open scoped Classical
namespace MinRes.TriFrame

variable {K : Type} [Field K] {r m : ℕ} {X : Y K r} (s : TriFrame r)

theorem low_au (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u)) {i k : W}
    (hi : mid i) (hk : mid k) : cost (s.paint i (s.c s.b) k) ≤ m := by
  have h' := s.paint_au (s.c s.a) (s.c s.b) (s.c s.u) i k
  rw [s.paint_self] at h'
  have h := cost_recolor_lt s.c (s.a,s.u) hi hk (fun hh => hu hh.2)
  rw [h', hc] at h
  exact Nat.le_of_lt_succ h

theorem low_bu (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u)) {j k : W}
    (hj : mid j) (hk : mid k) : cost (s.paint (s.c s.a) j k) ≤ m := by
  have h' := s.paint_bu (s.c s.a) (s.c s.b) (s.c s.u) j k
  rw [s.paint_self] at h'
  have h := cost_recolor_lt s.c (s.b,s.u) hj hk (fun hh => hu hh.2)
  rw [h', hc] at h
  exact Nat.le_of_lt_succ h

theorem low (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u)) {i j k : W}
    (hi : mid i) (hj : mid j) (hk : mid k) : cost (s.paint i j k) ≤ m := by
  have h := cost_recolor_le (s.paint i (s.c s.b) k) (s.a,s.b) hi hj
  rw [s.paint_ab] at h
  exact h.trans (s.low_au hc hu hi hk)

theorem high_star (hx : Stage m X) (hc : cost s.c = m + 1)
    (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (s.c a)) → GoodAt X c' s.u)
    {i j : W} (hi : mid i) (hj : mid j) : GoodAt X (s.paint i j (s.c s.u)) s.u := by
  by_cases hp : mid (s.c s.a) ∧ mid (s.c s.b)
  · apply hs
    intro t
    by_cases ha : t = s.a
    · subst t; simp [hi, hp.1]
    by_cases hb : t = s.b
    · subst t; simp [hj, hp.2]
    simp [paint, recolor, ha, hb]
  · have h' := s.paint_ab (s.c s.a) (s.c s.b) (s.c s.u) i j
    rw [s.paint_self] at h'
    have h := cost_recolor_lt s.c (s.a,s.b) hi hj hp
    rw [h', hc] at h
    exact fun v hv => hx.pairs _ (Nat.le_of_lt_succ h) (v,s.u) hv

theorem swap_first (hx : Stage m X) {i j k : W} (hcost : cost (s.paint i j k) ≤ m) :
    s.first X i j k = s.first X j i k := by
  have h := hx.perm _ hcost (Equiv.swap s.a s.b) ((s.a,s.b)::(s.a,s.u)::s.H)
  rw [s.perm_ab, List.map_cons] at h
  change X _ ((Equiv.swap s.a s.b s.a, Equiv.swap s.a s.b s.b) :: _) = _ at h
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, edge_swap_first (hx.mem _)] at h
  exact h.symm

theorem second_first (hx : Stage m X) {i j k : W} (hcost : cost (s.paint i j k) ≤ m) :
    s.second X i j k = s.first X i k j := by
  have h := hx.perm _ hcost (Equiv.swap s.b s.u) ((s.a,s.u)::(s.a,s.b)::s.H)
  rw [s.perm_bu, List.map_cons, List.map_cons] at h
  let σ := Equiv.swap s.b s.u
  change X _ ((σ s.a, σ s.u)::(σ s.a, σ s.b)::s.H.map (Prod.map σ σ)) = _ at h
  have ha : σ s.a = s.a := by simp [σ, Equiv.swap_apply_def, s.hab, s.hau]
  have hb : σ s.b = s.u := Equiv.swap_apply_left _ _
  have hu : σ s.u = s.b := Equiv.swap_apply_right _ _
  rw [ha, hb, hu] at h
  have e : X (s.paint i k j) ∈ edgeOn Finset.univ (r-1) := by
    rw [edgeOn_univ]; exact hx.mem _
  have et := edgeOn_cons (edgeOn_cons e (s.a,s.b)) (s.a,s.u)
  have ht := edgeOn_dead_swap et (x := s.b) (y := s.u) (by simp) (by simp) s.H
  exact h.symm.trans ht

theorem third_second (hx : Stage m X) {i j k : W} (hcost : cost (s.paint i j k) ≤ m) :
    s.third X i j k = s.second X j i k := by
  have h := hx.perm _ hcost (Equiv.swap s.a s.b) ((s.b,s.u)::(s.a,s.b)::s.H)
  rw [s.perm_ab, List.map_cons, List.map_cons] at h
  let σ := Equiv.swap s.a s.b
  change X _ ((σ s.b, σ s.u)::(σ s.a, σ s.b)::s.H.map (Prod.map σ σ)) = _ at h
  have ha : σ s.a = s.b := Equiv.swap_apply_left _ _
  have hb : σ s.b = s.a := Equiv.swap_apply_right _ _
  have hu : σ s.u = s.u := by simp [σ, Equiv.swap_apply_def, s.hau.symm, s.hbu.symm]
  rw [ha, hb, hu] at h
  have e : X (s.paint j i k) ∈ edgeOn Finset.univ (r-1) := by
    rw [edgeOn_univ]; exact hx.mem _
  have et := edgeOn_cons e (s.a,s.u)
  exact h.symm.trans (edge_swap_first (edgeOn_le_edge _ _ et) s.a s.b s.H)

end MinRes.TriFrame
end

/- At low cost the three branches arise from one middle-colour triangle.
   Its full extension will be compared to each of the actual branches. -/
noncomputable section
open scoped Classical
namespace MinRes.TriFrame

variable {K : Type} [Field K] {r m : ℕ} {X : Y K r} (s : TriFrame r)

structure Model (X : Y K r) (S : W → W → W → K) : Prop where
  full : ∀ k, raw (fun _ _ => True) (fun i j => S i j k)
  sum : ∀ i j k, S i j k + S i k j + S j k i = 0
  one : ∀ i j k, mid i → mid j → mid k → S i j k = s.first X i j k
  two : ∀ i j k, mid i → mid j → mid k → S i k j = s.second X i j k
  three : ∀ i j k, mid i → mid j → mid k → S j k i = s.third X i j k

theorem middle_raw (hx : Stage m X) (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u))
    (k : W) (hk : mid k) :
    raw (fun i j => mid i ∧ mid j) (fun i j => s.first X i j k) := by
  have ht := s.low hc hu (mid_w₁ 0) (mid_w₁ 0) hk
  have hp := hx.pairs _ ht (s.a,s.b) s.hab ((s.a,s.u)::s.H)
  refine raw_restrict hp.mid_raw (fun _ _ h => h) ?_
  intro i j _
  simp only [first, residue, paint_ab]

variable [CharZero K]

theorem make_model (F : CubicFacts K) (hx : Stage m X)
    (hc : cost s.c = m + 1) (hu : ¬mid (s.c s.u)) :
    ∃ S : W → W → W → K, s.Model X S := by
  have hs (i j k : W) (hi : mid i) (hj : mid j) (hk : mid k) :
      s.first X i j k = s.first X j i k := s.swap_first hx (s.low hc hu hi hj hk)
  have hj (i j k : W) (hi : mid i) (hj : mid j) (hk : mid k) :
      s.first X i j k + s.first X j k i + s.first X k i j = 0 := by
    have ht := s.low hc hu hi hj hk
    have he := s.sum_zero hx.mem i j k
    rw [s.second_first hx ht, s.third_second hx ht,
      s.second_first hx (s.low hc hu hj hi hk), hs i k j hi hk hj] at he
    linear_combination he
  obtain ⟨S,hM,hSym,hJac,hR⟩ :=
    extend_triangle F (s.first X) hs hj (s.middle_raw hx hc hu)
  refine ⟨S,hR,?_,hM,?_,?_⟩
  · intro i j k
    rw [hSym i k j]
    linear_combination hJac i j k
  · intro i j k hi hj' hk
    rw [s.second_first hx (s.low hc hu hi hj' hk)]
    exact hM _ _ _ hi hk hj'
  · intro i j k hi hj' hk
    rw [s.third_second hx (s.low hc hu hi hj' hk), s.second_first hx (s.low hc hu hj' hi hk)]
    exact hM _ _ _ hj' hk hi

variable {s : TriFrame r} {S : W → W → W → K} {i j k : W}

theorem Model.first_step (M : s.Model X S)
    (h : Paired X (s.paint i j k) (s.a,s.b) ((s.a,s.u)::s.H)) (hk : mid k) :
    S i j k = s.first X i j k := by
  have ht := h.determined (M.full k) (by
    intro x y hx hy
    rw [residue, paint_ab]
    exact M.one x y k hx hy hk)
  simp only [at_a, at_b] at ht
  exact ht

theorem Model.second_step (M : s.Model X S)
    (h : Paired X (s.paint i j k) (s.a,s.u) ((s.a,s.b)::s.H))
    (hM : ∀ x y, mid x → mid y → S x y j = s.second X x j y) :
    S i k j = s.second X i j k := by
  have ht := h.determined (M.full j) (by
    intro x y hx hy
    rw [residue, paint_au]
    exact hM x y hx hy)
  simp only [at_a, at_u] at ht
  exact ht

theorem Model.third_step (M : s.Model X S)
    (h : Paired X (s.paint i j k) (s.b,s.u) ((s.a,s.b)::s.H))
    (hM : ∀ x y, mid x → mid y → S x y i = s.third X i x y) :
    S j k i = s.third X i j k := by
  have ht := h.determined (M.full i) (by
    intro x y hx hy
    rw [residue, paint_bu]
    exact hM x y hx hy)
  simp only [at_b, at_u] at ht
  exact ht

end MinRes.TriFrame
end

/- On a fork, first recover the sides with a central spectator. Their
   three-term relation gives the side with an arbitrary spectator. The
   prescribed star can then determine both of the incident branches. -/
noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K] [CharZero K] {r m : ℕ} {X : Y K r}

namespace TriFrame
variable {s : TriFrame r} {S : W → W → W → K}

theorem Model.au_center (M : s.Model X S) (hx : Stage m X)
    (hc : cost s.c = m+1) (hu : ¬mid (s.c s.u)) (j : W) (hj : mid j ∨ j = s.c s.b)
    (i k : W) (hi : mid i) (hk : mid k) : S i k j = s.second X i j k := by
  rcases hj with h | rfl
  · exact M.two i j k hi h hk
  have hp := hx.pairs _ (s.low_au hc hu hi hk)
  have h₁ := M.first_step (hp (s.a,s.b) s.hab ((s.a,s.u)::s.H)) hk
  have h₃ := M.third_step (hp (s.b,s.u) s.hbu ((s.a,s.b)::s.H))
    (fun x y hX hY => M.three i x y hi hX hY)
  linear_combination M.sum i (s.c s.b) k - s.sum_zero hx.mem i (s.c s.b) k - h₁ - h₃

theorem Model.bu_center (M : s.Model X S) (hx : Stage m X)
    (hc : cost s.c = m+1) (hu : ¬mid (s.c s.u)) (i : W) (hi : mid i ∨ i = s.c s.a)
    (j k : W) (hj : mid j) (hk : mid k) : S j k i = s.third X i j k := by
  rcases hi with h | rfl
  · exact M.three i j k h hj hk
  have hp := hx.pairs _ (s.low_bu hc hu hj hk)
  have h₁ := M.first_step (hp (s.a,s.b) s.hab ((s.a,s.u)::s.H)) hk
  have h₂ := M.second_step (hp (s.a,s.u) s.hau ((s.a,s.b)::s.H))
    (fun x y hX hY => M.two x j y hX hj hY)
  linear_combination M.sum (s.c s.a) j k - s.sum_zero hx.mem (s.c s.a) j k - h₁ - h₂

theorem Model.match_first (M : s.Model X S) (hx : Stage m X)
    (hc : cost s.c = m+1) (hu : ¬mid (s.c s.u)) {i j k : W}
    (hi : mid i ∨ i = s.c s.a) (hj : mid j ∨ j = s.c s.b)
    (hg : GoodAt X (s.paint i j k) s.u) : S i j k = s.first X i j k := by
  have h₂ := M.second_step (hg s.a s.hau _) (M.au_center hx hc hu j hj)
  have h₃ := M.third_step (hg s.b s.hbu _) (M.bu_center hx hc hu i hi)
  linear_combination M.sum i j k - s.sum_zero hx.mem i j k - h₂ - h₃

theorem fork_paired (s : TriFrame r) (F : CubicFacts K) (hx : Stage m X)
    (hc : cost s.c = m+1) (hu : ¬mid (s.c s.u))
    (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (s.c a)) → GoodAt X c' s.u) :
    Paired X s.c (s.a,s.b) ((s.a,s.u)::s.H) := by
  obtain ⟨S, M⟩ := s.make_model F hx hc hu
  apply paired_iff.mpr
  refine ⟨_, M.full (s.c s.u), ?_, ?_⟩
  · intro i j hi hj
    have h := M.match_first hx hc hu (Or.inl hi) (Or.inl hj) (s.high_star hx hc hs hi hj)
    simpa only [first, paint, Function.update_eq_self, residue] using h
  · have hs' : GoodAt X (s.paint (s.c s.a) (s.c s.b) (s.c s.u)) s.u := by
      rw [s.paint_self]
      exact hs _ (fun _ => Iff.rfl)
    have h := M.match_first hx hc hu (Or.inr rfl) (Or.inr rfl) hs'
    rw [first, paint_self] at h
    exact h

end TriFrame

theorem next_fork (F : CubicFacts K) (hx : Next m X) (c : I r → W)
    (hc : cost c = m+1) (u : I r) (hu : ¬mid (c u))
    (hs : ∀ c', (∀ a, mid (c' a) ↔ mid (c a)) → GoodAt X c' u)
    {a b : I r} (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u) (H : List (G r)) :
    Paired X c (a,b) ((a,u)::H) :=
  TriFrame.fork_paired ⟨c,a,b,u,H,hab,hau,hbu⟩ F hx.old hc hu hs

end MinRes
end
