import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.MarkedSpaces
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.SectionGap
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.SeriesMeasure
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Lengths

/- A cofinal sequence of dimensions evaluated within one time limit. -/

noncomputable section

open Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1 (scriptQbits scriptIdx)
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1.ScaleSeq (Q QN Qbits)
open W2.ScaleExt
open XTR.Player (qn_repr_at q_mod moderate_slack real_le_iff real_add_nat
  powTwo_sum real_mul_nat scaleOf_mod q_ge_two)
open scoped Classical

namespace WriteObstruction

/-- At indices m ≥ i + 1, the exponent m^(i+1) is at most 2^(m^2). -/
private theorem clock_bits_small (i : ℕ) : XTR.locTier.Mod (hnatToReal (Qbits i)) := by
  have bound : Qbits i ≤ QN 1 := by
    rw [qn_repr_at]
    simp only [Qbits, scriptQbits, scriptIdx, hyMap_germ]
    apply (hyPred₂_iff (· ≤ ·)).mpr
    have large : ∀ᶠ s in base Stage.first, i + 1 ≤ s.idx :=
      (ShelfModel.idx_ge (fun _ => i + 1)).mono fun _ h => h
    refine large.mono fun s hs => Nat.pow_le_pow_right (by decide) ?_
    calc
      s.idx ^ (i + 1) ≤ (2 ^ s.idx) ^ (i + 1) :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (s.idx * (i + 1)) := (pow_mul ..).symm
      _ ≤ 2 ^ (s.idx ^ 2) := by
        rw [sq]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)
  exact XTR.nat_moderate bound (q_mod (i := 1) (by decide))

private def clockSteps (b : Hy ℕ) : ℕ → Hy ℕ
  | 0 => b
  | k + 1 => clockSteps b k + b

private theorem clock_steps_spec (i k : ℕ) :
    XTR.locTier.Mod (hnatToReal (clockSteps (Qbits i) k)) ∧
    hnatToReal (SAM.powTwo (clockSteps (Qbits i) k)) = Q i ^ (k + 1) := by
  induction k with
  | zero =>
    rw [pow_one]
    exact ⟨clock_bits_small i, rfl⟩
  | succ k ih =>
    rw [clockSteps, real_add_nat, powTwo_sum, real_mul_nat, ih.2, pow_succ _ (k + 1)]
    exact ⟨mod_add ih.1 (clock_bits_small i), rfl⟩

private theorem clock_ledger (x : Hy ℝ) :
    XTR.ledgerD.Mod x ↔ ∃ n : ℕ, |x| ≤ Q 510000000 ^ n := by
  have h := q_ge_two 510000000
  rw [XTR.ledgerD, W3.XTR.ledgerD, W3.XTR.qScale, scaleOf_mod]
  unfold W1.Grow Growth.Grow
  simp only [abs_one, mul_one, abs_of_nonneg (le_trans (by norm_num) h), max_eq_right h]

theorem clock_exists : ∃ a : ℕ → Hy ℕ, (∀ k, (a k + a k) < XTR.iterCap) ∧
    (∀ k, XTR.ledgerD.Mod (hnatToReal (hyMap (fun m : ℕ => 2^m) (a k)))) ∧
    (∀ x : Hy ℝ, XTR.ledgerD.Mod x → ∃ k, x < hnatToReal (hyMap (fun m : ℕ => 2^m) (a k))) := by
  have h : 1 < Q 510000000 := lt_of_lt_of_le (by norm_num) (q_ge_two _)
  refine ⟨clockSteps (Qbits 510000000), ?_, ?_, ?_⟩
  · intro k
    have m := (clock_steps_spec 510000000 k).1
    rw [← not_le, ← real_le_iff, real_add_nat]
    exact not_le.mpr ((lt_add_one _).trans_le
      (moderate_slack 680000000 (mod_add (mod_add m m) (mod_one _))))
  · intro k
    rw [clock_ledger, ← SAM.powTwo, (clock_steps_spec 510000000 k).2]
    exact ⟨k + 1, (abs_of_nonneg (pow_nonneg (zero_le_one.trans h.le) _)).le⟩
  · intro x hx
    obtain ⟨k, hk⟩ := (clock_ledger x).mp hx
    refine ⟨k, ?_⟩
    rw [← SAM.powTwo, (clock_steps_spec 510000000 k).2]
    exact ((le_abs_self x).trans hk).trans_lt (pow_lt_pow_right₀ h (Nat.lt_succ_self k))

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

open FiniteModel

namespace DeckConstruction

/-- Both dimensions are polynomially bounded in the exponential clock size. -/
lemma finiteRow (m : ℕ) (p : Pattern) (c : Challenge p) (ht : p.t = 2 * m)
    (lo : 2 ^ m ≤ finrank ℚ p.D.val) (hi : finrank ℚ p.D.val ≤ 4 ^ m) :
    ∃ z : Board, z.p.t = m + m ∧
      1 ≤ P751.Std.dim (boardD z) ∧
      ((2 ^ m : ℕ) : ℝ) ≤ P751.Std.dim (boardD z) ∧
      P751.Std.dim (boardD z) ≤ ((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) ∧
      P751.Std.dim (boardB z) ≤
        (((2 ^ m : ℕ) : ℝ) + ((2 ^ m : ℕ) : ℝ)) * P751.Std.dim (boardD z) := by
  have hpow : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_pow m 2 (by decide)
  have hd : finrank ℚ p.D.val ≤ 2 ^ m * 2 ^ m := by
    rw [← mul_pow]
    exact hi
  have ht' : p.t + 2 ≤ 2 ^ m + 2 ^ m := by
    have hm := Nat.lt_two_pow_self (n := m)
    omega
  have hb := c.size.trans (Nat.mul_le_mul_right _ ht')
  refine ⟨⟨p, c⟩, ht.trans (two_mul m), ?_, ?_, ?_, ?_⟩
  all_goals simp only [P751.Std.dim, boardD, boardB]
  · exact_mod_cast hpow.trans lo
  · exact_mod_cast lo
  · exact_mod_cast hd
  · exact_mod_cast hb

lemma clockRow (H : Scale) (a : Hy ℕ) (ha : a + a < XTR.iterCap)
    (hm : H.Mod (hnatToReal (hyMap (fun m : ℕ => 2 ^ m) a)))
    (patterns : ∀ m : ℕ, ∃ p : Pattern, p.t = 2*m ∧ p.k = m ∧
      2^m ≤ finrank ℚ p.D.val ∧ finrank ℚ p.D.val ≤ 4^m)
    (lifts : ∀ p : Pattern, Nonempty (Challenge p)) :
    ∃ z : Hy Board, Short z ∧ H.Mod (dim (firstSpace z)) ∧ H.Mod (dim (secondSpace z)) ∧
      1 ≤ dim (firstSpace z) ∧
      hnatToReal (hyMap (fun m : ℕ => 2 ^ m) a) ≤ dim (firstSpace z) := by
  obtain ⟨j, v, rfl⟩ := hy_single_germ a
  choose p ht _hk lo hi using patterns
  choose b bt bp bl bd bb using fun m =>
    finiteRow m (p m) (Classical.choice (lifts (p m))) (ht m) (lo m) (hi m)
  let z := germ j (fun s => b (v s))
  let r := hnatToReal (hyMap (fun m : ℕ => 2 ^ m) (germ j v))
  have he : hyMap (fun y : Board => y.p.t) z = germ j v + germ j v := by
    rw [gadd]
    simp only [z, hyMap_germ, germ_eq]
    exact Eventually.of_forall fun s => bt (v s)
  have hp : 1 ≤ dim (firstSpace z) := by
    have e : (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) := (germ_const j 1).symm
    rw [e]
    simp only [z, firstSpace, dim, hyMap_germ, gle]
    exact Eventually.of_forall fun s => bp (v s)
  have hl : r ≤ dim (firstSpace z) := by
    simp only [z, r, hnatToReal, firstSpace, dim, hyMap_germ, gle]
    exact Eventually.of_forall fun s => bl (v s)
  have hd : dim (firstSpace z) ≤ r * r := by
    simp only [z, r, hnatToReal, firstSpace, dim, hyMap_germ, gmul, gle]
    exact Eventually.of_forall fun s => bd (v s)
  have hb : dim (secondSpace z) ≤ (r + r) * dim (firstSpace z) := by
    simp only [z, r, hnatToReal, firstSpace, secondSpace, dim, hyMap_germ, gadd, gmul, gle]
    exact Eventually.of_forall fun s => bb (v s)
  have left := mod_le (mod_mul hm hm) (dpos _) hd
  have right := mod_le (mod_mul (mod_add hm hm) left) (dpos _) hb
  exact ⟨z, by unfold Short; rwa [he], left, right, hp, hl⟩

lemma capacityPos {H : Scale} {z : ℕ → Hy Board} (n : ℕ)
    (hl : H.Mod (dim (firstSpace (z n)))) (hr : H.Mod (dim (secondSpace (z n))))
    (hp : 1 ≤ dim (firstSpace (z n))) : 0 < capacity H z n := by
  have l := P751.compare (mod_one H) hl hp
  have r := P751.compare (mod_zero H) hr (dpos _)
  rw [show res H 1 = 1 from res_val (1 : H.R)] at l
  rw [show res H 0 = 0 from res_val (0 : H.R)] at r
  exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le l) r

end DeckConstruction

theorem deck_exists
    (patterns : ∀ m : ℕ, ∃ p : Pattern, p.t = 2*m ∧ p.k = m ∧
      2^m ≤ finrank ℚ p.D.val ∧ finrank ℚ p.D.val ≤ 4^m)
    (lifts : ∀ p : Pattern, Nonempty (Challenge p))
    (weights : ∀ (G : Scale) (u : ℕ → G.R), (∀ n, 0 < u n) → Nonempty (Weighting G u))
    (clocks : ∃ a : ℕ → Hy ℕ, (∀ k, (a k + a k) < XTR.iterCap) ∧
      (∀ k, XTR.ledgerD.Mod (hnatToReal (hyMap (fun m : ℕ => 2^m) (a k)))) ∧
      (∀ x : Hy ℝ, XTR.ledgerD.Mod x → ∃ k, x < hnatToReal (hyMap (fun m : ℕ => 2^m) (a k)))) :
    ∃ d : Deck XTR.ledgerD, (∀ n, Short (d.z n)) ∧ Wide XTR.ledgerD d.z := by
  obtain ⟨a, ha, hm, hw⟩ := clocks
  choose z hs hl hr hp hwide using fun k =>
    DeckConstruction.clockRow XTR.ledgerD (a k) (ha k) (hm k) patterns lifts
  have hu (n : ℕ) : 0 < capacity XTR.ledgerD z n :=
    DeckConstruction.capacityPos n (hl n) (hr n) (hp n)
  obtain ⟨w⟩ := weights XTR.ledgerD _ hu
  refine ⟨⟨z, hl, hr, w⟩, hs, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := hw x hx
  exact ⟨k, hk.trans_le (hwide k)⟩

end WriteObstruction

end
