import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Residue

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from nero-oss, sub_2851c817f28b1d2167001ed8166a90f7.
-- Rebased the imports to incorporate the family in the quantitative result.

/- Adapted from the proof by kent234535, Left to Solve PR 396532.
   https://github.com/lefttosolve2/open-math-agents/pull/396532
   Revision eb8d500bdd6cbdc9129d2c4b7875a22bc0e632b9.
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Model declarations from google-deepmind/formal-conjectures,
   Copyright 2025 The Formal Conjectures Authors.
   Apache License 2.0. See LICENSE in the repository root.
   https://www.apache.org/licenses/LICENSE-2.0
   Changes for Goldbach by nero-oss: split modules, isolate the model,
   retain the integral scaling witness and use the frozen pair statement. -/

open scoped nonZeroDivisors NumberField
open EllipticCurveRank WeierstrassCurve Polynomial
namespace Family22


lemma reduce_model (a b : ℤ) (ha : a ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0) :
    ∃ (E : RatEllipticCurve) (u : ℤ), u ≠ 0 ∧ a = u^4 * E.A ∧ b = u^6 * E.B := by
  induction a using (measure (fun a : ℤ => a.natAbs)).wf.induction generalizing b with
  | h a ih =>
    by_cases hred : ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ a ∧ (p ^ 6 : ℤ) ∣ b)
    · exact ⟨⟨a,b,hred,hd⟩, 1, by decide, by simp, by simp⟩
    push Not at hred
    obtain ⟨p,hp,⟨a',h1⟩,⟨b',h2⟩⟩ := hred
    have ha' : a' ≠ 0 := by intro h; simp [h] at h1; exact ha h1
    have hd' : 4*a'^3 + 27*b'^2 ≠ 0 := by
      intro h
      apply hd
      rw [h1,h2]
      linear_combination (p : ℤ)^12 * h
    have hlt : a'.natAbs < a.natAbs := by
      rw [h1, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr ha') (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨E,u,hu,hA,hB⟩ := ih a' hlt b' ha' hd'
    refine ⟨E, p * u, mul_ne_zero (by exact_mod_cast hp.ne_zero) hu, ?_, ?_⟩
    · rw [h1, hA]; ring
    · rw [h2, hB]; ring

lemma scaled_ns (E : RatEllipticCurve) [Fact (Irreducible (cubicRat E.A E.B))]
    (u X Y : ℤ) (hu : u ≠ 0)
    (he : Y^2 = X^3 + u^4 * E.A * X + u^6 * E.B) :
    E.toWeierstrass.Nonsingular ((X : ℚ) / (u : ℚ)^2) ((Y : ℚ) / (u : ℚ)^3) := by
  have heq : E.toWeierstrass.Equation ((X : ℚ) / (u : ℚ)^2) ((Y : ℚ) / (u : ℚ)^3) := by
    rw [short_equation_iff]
    have h : (Y : ℚ)^2 = (X : ℚ)^3 + (u : ℚ)^4 * E.A * X + (u : ℚ)^6 * E.B := by
      exact_mod_cast he
    have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
    field_simp
    linear_combination h
  have hy := short_y_ne_zero_of_no_root E (no_rat_root_of_irreducible E) heq
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, Or.inr ?_⟩
  simp only [RatEllipticCurve.toWeierstrass]
  intro h; exact hy (by linarith)
lemma indep (E22 : RatEllipticCurve) [Fact (Irreducible (cubicRat E22.A E22.B))]
    (P22 : Fin 22 → E22.toWeierstrass.Point)
    (mod2Descent_P22 : ∀ j, ∃ f : E22.toWeierstrass.Point →+ ZMod 2,
      ∀ i, f (P22 i) = M22 j i) : 22 ≤ E22.rank := by
  have : Module.Finite ℤ E22.toWeierstrass.Point := mordell_weil_of_irreducible E22
  suffices LinearIndependent ℤ P22 by
    simpa only [RatEllipticCurve.rank, Fintype.card_fin] using this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices ∀ N : ℕ, ∀ c : Fin 22 → ℤ, (∑ i : Fin 22, (c i).natAbs) ≤ N →
      (∑ i : Fin 22, c i • P22 i) = 0 → ∀ i : Fin 22, c i = 0 from
    this (∑ i : Fin 22, (c i).natAbs) c le_rfl hc
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro c hN hsum
    by_cases hall0 : ∀ i : Fin 22, c i = 0
    · exact hall0
    · push Not at hall0
      obtain ⟨i₀, hi₀⟩ := hall0
      have hrow : ∀ j : Fin 22, (∑ i : Fin 22, (c i : ZMod 2) * M22 j i) = 0 := by
        intro j
        obtain ⟨f, hf⟩ := mod2Descent_P22 j
        have hf0 := congr_arg f hsum
        rw [map_zero, map_sum] at hf0
        have hterm : ∀ i : Fin 22, f (c i • P22 i) = (c i : ZMod 2) * M22 j i := by
          intro i
          rw [map_zsmul, hf i, zsmul_eq_mul]
        simpa only [hterm] using hf0
      have heven : ∀ a : Fin 22, 2 ∣ c a := by
        intro a
        have hca : (c a : ZMod 2) = 0 := by
          have hcomb : (∑ j : Fin 22, Minv22 a j * (∑ i : Fin 22, (c i : ZMod 2) * M22 j i)) = 0 := by
            simp only [hrow, mul_zero, Finset.sum_const_zero]
          have hswap : (∑ j : Fin 22, Minv22 a j * (∑ i : Fin 22, (c i : ZMod 2) * M22 j i)) =
              ∑ i : Fin 22, (c i : ZMod 2) * (∑ j : Fin 22, Minv22 a j * M22 j i) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hswap] at hcomb
          simp_rw [matrix_inv_zmod2] at hcomb
          simpa using hcomb
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c a) 2).mp hca
      let c' : Fin 22 → ℤ := fun i => c i / 2
      have hc_eq : ∀ i : Fin 22, c i = 2 * c' i := fun i => by
        obtain ⟨k, hk⟩ := heven i
        simp only [c', hk, Int.mul_ediv_cancel_left k (by norm_num : (2 : ℤ) ≠ 0)]
      have hsum2 : (2 : ℤ) • (∑ i : Fin 22, c' i • P22 i) = 0 := by
        rw [Finset.smul_sum]
        convert hsum using 2 with i _
        rw [← mul_smul, ← hc_eq i]
      have hsum' : (∑ i : Fin 22, c' i • P22 i) = 0 :=
        short_no_two_torsion E22 (no_rat_root_of_irreducible E22) _ hsum2
      have hlt : (∑ i : Fin 22, (c' i).natAbs) < ∑ i : Fin 22, (c i).natAbs := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · have h1 := hc_eq i; omega
        · have h1 := hc_eq i₀; omega
      have hc'0 := ih (∑ i : Fin 22, (c' i).natAbs) (lt_of_lt_of_le hlt hN) c' le_rfl hsum'
      intro i
      rw [hc_eq i, hc'0 i, mul_zero]


/- 有限个同余条件同时控制二下降同态。 -/
lemma specialized (a b : ℤ) (x y : Fin 22 → ℤ)
    (he : ∀ i, y i ^ 2 = x i ^ 3 + a * x i + b)
    (ha41 : (a : ZMod 41) = a7) (hb41 : (b : ZMod 41) = b7)
    (ha : ∀ j, (a : ZMod (pTable j)) = a7)
    (hb : ∀ j, (b : ZMod (pTable j)) = b7)
    (hx : ∀ j i, (x i : ZMod (pTable j)) = x7 i) :
    ∃ E : RatEllipticCurve, 21 < E.rank ∧ E.A ≠ 0 ∧ a^3 * E.B^2 = E.A^3 * b^2 ∧
      (∃ u : ℤ, u ≠ 0 ∧ a = u^4 * E.A ∧ b = u^6 * E.B) := by
  have han : a ≠ 0 := by
    intro h; apply coeff7; rw [← ha41, h, Int.cast_zero]
  have hdn : 4*a^3+27*b^2 ≠ 0 := by
    intro h; apply delta7
    rw [← ha41, ← hb41]
    simpa using congrArg (Int.cast : ℤ → ZMod 41) h
  obtain ⟨E,u,hu,heA,heB⟩ := reduce_model a b han hdn
  refine ⟨E, ?_, fun h => han (by rw [heA,h,mul_zero]), (by rw [heA,heB]; ring), ⟨u,hu,heA,heB⟩⟩
  have aeq (p : ℕ) (h : (a : ZMod p) = a7) : (a7 : ZMod p) = (u : ZMod p)^4 * E.A := by
    rw [← h, heA, Int.cast_mul, Int.cast_pow]
  have beq (p : ℕ) (h : (b : ZMod p) = b7) : (b7 : ZMod p) = (u : ZMod p)^6 * E.B := by
    rw [← h, heB, Int.cast_mul, Int.cast_pow]
  have hirr : Fact (Irreducible (cubicRat E.A E.B)) := by
    refine ⟨irreducible_cubicRat_of_mod (p := 41) ?_⟩
    intro z hz
    apply noroot7 ((u : ZMod 41)^2 * z)
    rw [aeq 41 ha41, beq 41 hb41]
    linear_combination (u : ZMod 41)^6 * hz
  have ns (i : Fin 22) := scaled_ns E u (x i) (y i) hu (by rw [← heA,← heB]; exact he i)
  let P : Fin 22 → E.toWeierstrass.Point := fun i => .some _ _ (ns i)
  change 22 ≤ E.rank
  apply indep E P
  intro j
  let p := pTable j
  have hp : Fact p.Prime := ⟨pTable_prime j⟩
  have ha' := aeq p (ha j)
  have hb' := beq p (hb j)
  have hd := good7 j
  rw [ha', hb'] at hd
  have hu' : (u : ZMod p) ≠ 0 := by
    intro h; apply hd; rw [h]; ring
  have hD : (discInt E : ZMod p) ≠ 0 := by
    simp only [discInt, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_pow, neg_ne_zero]
    intro h; apply hd
    linear_combination (u : ZMod p)^12 * h
  let r := (rTable j : ZMod p) / (u : ZMod p)^2
  have hrr : (u : ZMod p)^2 * r = rTable j := mul_div_cancel₀ _ (pow_ne_zero _ hu')
  have hr : r^3 + (E.A : ZMod p)*r + E.B = 0 := by
    have h := root7 j
    rw [ha', hb', ← hrr] at h
    apply mul_left_cancel₀ (pow_ne_zero 6 hu')
    rw [mul_zero]
    linear_combination h
  refine ⟨mod2Descent E (pTable_ne_two j) r hr hD, fun i => ?_⟩
  have hne : (x i : ZMod p) - (u : ZMod p)^2 * r ≠ 0 := by
    rw [hrr, hx j i]
    exact diff7 j i
  unfold P
  rw [mod2_scaled E (pTable_ne_two j) r hr hD u (x i) hu (ns i) hne, hrr, hx j i]
  exact char7 j i

/- 任意一个约化模型只会在有限多个参数处出现。 -/
noncomputable def fibre (E : RatEllipticCurve) : ℤ[X] :=
  ap^3 * C (E.B^2) - C (E.A^3) * bp^2

lemma eval_pair (c d : ℕ → ℤ) (m n : ℕ) (A B t : ℤ) :
    ((pol c m)^3 * C (B^2) - C (A^3) * (pol d n)^2).eval t =
      polyVal c t m ^ 3 * B^2 - A^3 * polyVal d t n ^ 2 := by
  simp only [eval_sub, eval_mul, eval_pow, eval_C, pol_eval]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
lemma fibre_eval (E : RatEllipticCurve) (t : ℤ) :
    (fibre E).eval t = aa t ^ 3 * E.B^2 - E.A^3 * bb t ^ 2 := by
  unfold fibre ap bp aa bb
  exact eval_pair ca cb 449 673 E.A E.B t

lemma fibre_ne (E : RatEllipticCurve) (hA : E.A ≠ 0) : fibre E ≠ 0 := by
  intro h
  have h7 := fibre_eval E 7
  have h8 := fibre_eval E 8
  rw [h, eval_zero, a7eq, b7eq] at h7
  rw [h, eval_zero] at h8
  apply different
  apply mul_left_cancel₀ (pow_ne_zero 3 hA)
  linear_combination a7^3 * h8 - aa 8 ^ 3 * h7

def param (n : ℤ) : ℤ := 7 + (Nat.factorial 151 : ℤ) * n

lemma param_inj : Function.Injective param := by
  have h : (Nat.factorial 151 : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos 151).ne'
  exact fun _ _ e => mul_left_cancel₀ h (add_left_cancel e)

lemma param_mod (n : ℤ) {p : ℕ} (h : 0 < p) (hl : p ≤ 151) :
    (param n : ZMod p) = ((7 : ℤ) : ZMod p) := by
  have hm := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_factorial h hl)
  rw [param, Int.cast_add, Int.cast_mul, Int.cast_natCast, hm, zero_mul, add_zero]

lemma poly_mod (c : ℕ → ℤ) (d : ℕ) (s t : ℤ) {p : ℕ}
    (h : (s : ZMod p) = t) : (polyVal c s d : ZMod p) = polyVal c t d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [polyVal, polyVal, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, ih, h]

lemma pTable_le : ∀ j, pTable j ≤ 151 := by decide

lemma family (n : ℤ) : ∃ E : RatEllipticCurve, 21 < E.rank ∧ E.A ≠ 0 ∧
    param n ∈ (fibre E).roots ∧
    ∃ u : ℤ, u ≠ 0 ∧ aa (param n) = u^4 * E.A ∧ bb (param n) = u^6 * E.B := by
  have h41 := param_mod n (p := 41) (by decide) (by decide)
  have hp (j) := param_mod n (pTable_prime j).pos (pTable_le j)
  have ha {p : ℕ} (h : (param n : ZMod p) = ((7 : ℤ) : ZMod p)) :
      (aa (param n) : ZMod p) = a7 := by
    rw [← a7eq]; exact poly_mod ca 449 _ _ h
  have hb {p : ℕ} (h : (param n : ZMod p) = ((7 : ℤ) : ZMod p)) :
      (bb (param n) : ZMod p) = b7 := by
    rw [← b7eq]; exact poly_mod cb 673 _ _ h
  have hx (j i) : (xx (param n) i : ZMod (pTable j)) = x7 i := by
    rw [← x7eq]; exact poly_mod (cx i) 225 _ _ (hp j)
  obtain ⟨E,hE,hA,he,hscale⟩ := specialized _ _ _ _ (point_eq (param n))
    (ha h41) (hb h41) (fun j => ha (hp j)) (fun j => hb (hp j)) hx
  refine ⟨E,hE,hA,(mem_roots (fibre_ne E hA)).mpr ?_,hscale⟩
  rw [IsRoot, fibre_eval, he, sub_self]

end Family22
