import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2
   and extended with original hyperfinite sum and scale utilities. -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open scoped Classical

/-! ## 1. Scale and residue helpers -/

abbrev Deep (G : Scale) : Prop := ledgerD ≤ G

def pOne (G : Scale) : G.R := res G (W1.ScaleSeq.Q 509040000)
def pTwo (G : Scale) : G.R := res G (W1.ScaleSeq.Q 509030000)

theorem res_add_of_mod {G : Scale} {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) :
    res G (x + y) = res G x + res G y := by
  apply res_of_eqMod
  change G.Tiny (x + y - ((res G x).val + (res G y).val))
  rw [show x + y - ((res G x).val + (res G y).val) =
    (x - (res G x).val) + (y - (res G y).val) by ring]
  exact tiny_add (res_approx hx) (res_approx hy)

theorem res_neg_of_mod {G : Scale} {x : Hy ℝ} (hx : G.Mod x) :
    res G (-x) = -(res G x) := by
  apply res_of_eqMod
  change G.Tiny (-x - -(res G x).val)
  rw [show -x - -(res G x).val = -(x - (res G x).val) by ring]
  exact tiny_neg (res_approx hx)

theorem res_sub_of_mod {G : Scale} {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) :
    res G (x - y) = res G x - res G y := by
  rw [sub_eq_add_neg, res_add_of_mod hx (mod_neg hy), res_neg_of_mod hy, sub_eq_add_neg]

theorem res_mul_of_mod {G : Scale} {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) :
    res G (x * y) = res G x * res G y := by
  apply res_of_eqMod
  change G.Tiny (x * y - (res G x).val * (res G y).val)
  rw [show x * y - (res G x).val * (res G y).val =
    (x - (res G x).val) * y + (res G x).val * (y - (res G y).val) by ring]
  exact tiny_add (tiny_mul_mod (res_approx hx) hy)
    (by rw [mul_comm]; exact tiny_mul_mod (res_approx hy) (mod_mem (res G x).property))

theorem res_zero (G : Scale) : res G 0 = 0 := res_val (0 : G.R)
theorem res_one (G : Scale) : res G 1 = 1 := res_val (1 : G.R)

theorem res_mono {G : Scale} {x y : Hy ℝ} (hx : G.Mod x) (hy : G.Mod y) (h : x ≤ y) :
    res G x ≤ res G y := by
  by_contra hn
  have hp : 0 < (res G x).val - (res G y).val := sub_pos.mpr (lt_of_not_ge hn : res G y < res G x)
  apply nontiny_mem (G.coefficient.sub_mem (res G x).property (res G y).property) hp.ne'
  apply tiny_of_abs_le (tiny_add (tiny_neg (res_approx hx)) (res_approx hy))
  change |(res G x).val - (res G y).val| ≤ |-(x - (res G x).val) + (y - (res G y).val)|
  rw [abs_of_pos hp]
  exact le_trans (by linarith only [h]) (le_abs_self _)

theorem res_nonneg_of_mod {G : Scale} {x : Hy ℝ} (hx : G.Mod x) (h : 0 ≤ x) :
    0 ≤ res G x := by
  rw [← res_zero G]
  exact res_mono (mod_zero G) hx h

theorem res_inv_of_nontiny {G : Scale} {x : Hy ℝ} (hx : G.Mod x) (hn : ¬ G.Tiny x) :
    res G x⁻¹ = (res G x)⁻¹ := by
  have hi : G.Mod x⁻¹ := mod_inv_of_nontiny hn
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hn
    have h00 : G.Tiny ((0 : Hy ℝ) - 0) := eqMod_refl 0
    rw [sub_zero] at h00
    exact hn h00
  have hmul : res G x * res G x⁻¹ = 1 := by
    rw [← res_mul_of_mod hx hi, mul_inv_cancel₀ hx0, res_one]
  exact eq_inv_of_mul_eq_one_right hmul

theorem q_mod_of_deep {G : Scale} (hG : Deep G) {i : ℕ} (hi : i < 510000000) :
    G.Mod (W1.ScaleSeq.Q i) :=
  mod_up hG (q_mod (j := 510000000) (hj := le_rfl) hi)

theorem q_much_of_lt {i j : ℕ} (hij : i < j) :
    W1.Much (W1.ScaleSeq.Q i) 1 (W1.ScaleSeq.Q j) := by
  intro ⟨n, hn⟩
  rw [abs_one, mul_one] at hn
  have hqj : 2 ≤ W1.ScaleSeq.Q j := q_ge_two j
  have hqi : 2 ≤ W1.ScaleSeq.Q i := q_ge_two i
  have hpos_i : 0 ≤ W1.ScaleSeq.Q i := le_trans (by norm_num) hqi
  have hpos_j : 0 ≤ W1.ScaleSeq.Q j := le_trans (by norm_num) hqj
  rw [abs_of_nonneg hpos_i, abs_of_nonneg hpos_j, max_eq_right hqi] at hn
  have hlt : W1.ScaleSeq.Q i ^ n < W1.ScaleSeq.Q j := by
    have hr := qn_repr_at i
    have hs := qn_repr_at j
    change hnatToReal (W1.ScaleSeq.QN i) ^ n < hnatToReal (W1.ScaleSeq.QN j)
    rw [hr, hs, hnatToReal, hnatToReal, hyMap_germ, hyMap_germ]
    have hpow : germ Stage.first (fun s => ((2 ^ (2 ^ (s.idx ^ (i + 1))) : ℕ) : ℝ)) ^ n =
        germ Stage.first (fun s => ((2 ^ (2 ^ (s.idx ^ (i + 1))) : ℕ) : ℝ) ^ n) := by
      change hyMap (fun x : ℝ => x ^ n) _ = _
      rw [hyMap_germ]
    rw [hpow]
    apply (hyPred₂_iff (· < ·)).mpr
    have he : ∀ᶠ s in base Stage.first, max 2 (n + 2) ≤ s.idx :=
      (ShelfModel.idx_ge (fun _ => max 2 (n + 2))).mono fun _ h => h
    filter_upwards [he] with s hs
    have h2 : 2 ≤ s.idx := (le_max_left _ _).trans hs
    have hn2 : n + 2 ≤ s.idx := (le_max_right _ _).trans hs
    have hpos_s : 0 < s.idx := by omega
    norm_cast
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    have h1 : 2 ^ (s.idx ^ (i + 1)) * n < 2 ^ (s.idx ^ (i + 1) + s.idx) := by
      rw [pow_add 2]
      have hns : n < 2 ^ s.idx := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
      exact Nat.mul_lt_mul_of_pos_left hns (Nat.two_pow_pos _)
    refine h1.trans_le (Nat.pow_le_pow_right (by decide) ?_)
    have hstep : s.idx ^ (i + 1) + s.idx ≤ s.idx ^ (i + 2) := by
      have hle1 : s.idx ≤ s.idx ^ (i + 1) := by
        simpa using Nat.pow_le_pow_right hpos_s (show 1 ≤ i + 1 by omega)
      calc
        s.idx ^ (i + 1) + s.idx ≤ s.idx ^ (i + 1) + s.idx ^ (i + 1) := Nat.add_le_add_left hle1 _
        _ = s.idx ^ (i + 1) * 2 := (Nat.mul_two _).symm
        _ ≤ s.idx ^ (i + 1) * s.idx := Nat.mul_le_mul_left _ h2
        _ = s.idx ^ (i + 2) := (pow_succ _ _).symm
    exact hstep.trans (Nat.pow_le_pow_right hpos_s (by omega))
  exact (not_le_of_gt hlt) hn

theorem q_inv_much_of_lt {i j : ℕ} (hij : i < j) :
    W1.Much (W1.ScaleSeq.Q i) (W1.ScaleSeq.Q j)⁻¹ 1 := by
  intro ⟨n, hn⟩
  apply q_much_of_lt hij
  refine ⟨n, ?_⟩
  rw [abs_one, abs_inv] at hn
  have hqj : 0 < W1.ScaleSeq.Q j := lt_of_lt_of_le (by norm_num) (q_ge_two j)
  rw [abs_of_pos hqj] at hn ⊢
  rw [abs_one, mul_one]
  have h1 := mul_le_mul_of_nonneg_right hn hqj.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hqj.ne', mul_one] at h1
  exact h1

theorem much_of_le_mul {p x y : Hy ℝ} (hx : W1.Much p x 1) (hy : W1.Grow p y 1) :
    W1.Much p (x * y) 1 := by
  intro ⟨n, hn⟩
  obtain ⟨m, hm⟩ := hy
  rw [abs_one, mul_one] at hm
  rw [abs_one] at hn
  apply hx
  refine ⟨n + m, ?_⟩
  rw [abs_one, pow_add]
  have h0 : (0 : Hy ℝ) ≤ max 2 |p| := le_trans (by norm_num) (le_max_left _ _)
  have h2 : |x * y| ≤ |x| * max 2 |p| ^ m := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  have h3 := hn.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 n))
  linarith [show max 2 |p| ^ n * (|x| * max 2 |p| ^ m) = max 2 |p| ^ n * max 2 |p| ^ m * |x| by ring]

theorem much_add {p x y : Hy ℝ} (hx : W1.Much p x 1) (hy : W1.Much p y 1) :
    W1.Much p (x + y) 1 := by
  intro ⟨n, hn⟩
  rw [abs_one] at hn
  have h2 : (2 : Hy ℝ) ≤ max 2 |p| := le_max_left _ _
  have h0 : (0 : Hy ℝ) ≤ max 2 |p| := le_trans (by norm_num) h2
  rcases le_total |x| |y| with h | h
  · apply hy
    refine ⟨n + 1, ?_⟩
    rw [abs_one, pow_succ]
    have hxy : |x + y| ≤ 2 * |y| := (abs_add_le x y).trans (by linarith)
    calc
      1 ≤ max 2 |p| ^ n * |x + y| := hn
      _ ≤ max 2 |p| ^ n * (2 * |y|) := mul_le_mul_of_nonneg_left hxy (pow_nonneg h0 n)
      _ = max 2 |p| ^ n * 2 * |y| := by ring
      _ ≤ max 2 |p| ^ n * max 2 |p| * |y| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 n)) (abs_nonneg _)
  · apply hx
    refine ⟨n + 1, ?_⟩
    rw [abs_one, pow_succ]
    have hxy : |x + y| ≤ 2 * |x| := (abs_add_le x y).trans (by linarith)
    calc
      1 ≤ max 2 |p| ^ n * |x + y| := hn
      _ ≤ max 2 |p| ^ n * (2 * |x|) := mul_le_mul_of_nonneg_left hxy (pow_nonneg h0 n)
      _ = max 2 |p| ^ n * 2 * |x| := by ring
      _ ≤ max 2 |p| ^ n * max 2 |p| * |x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 n)) (abs_nonneg _)

theorem much_of_abs_le {p x y : Hy ℝ} (hy : W1.Much p y 1) (h : |x| ≤ |y|) :
    W1.Much p x 1 := by
  intro ⟨n, hn⟩
  apply hy
  refine ⟨n, hn.trans ?_⟩
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (le_trans (by norm_num) (le_max_left 2 |p|)) n)

theorem much_neg {p x : Hy ℝ} (hx : W1.Much p x 1) : W1.Much p (-x) 1 :=
  much_of_abs_le hx (by rw [abs_neg])

theorem much_zero (p : Hy ℝ) : W1.Much p 0 1 := by
  intro ⟨n, hn⟩
  simp at hn
  exact not_le_of_gt (by norm_num : (0 : Hy ℝ) < 1) hn

theorem much_change {p q x : Hy ℝ} (hp : W1.Grow q p 1) (hx : W1.Much q x 1) :
    W1.Much p x 1 := by
  intro ⟨n, hn⟩
  apply hx
  exact ErXtrClean.XTR.Lab.change_growth hp ⟨n, hn⟩

theorem grow_mul {p x y : Hy ℝ} (hx : W1.Grow p x 1) (hy : W1.Grow p y 1) :
    W1.Grow p (x * y) 1 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  rw [abs_one, mul_one] at hm hn
  refine ⟨m + n, ?_⟩
  rw [abs_one, mul_one, pow_add, abs_mul]
  exact mul_le_mul hm hn (abs_nonneg _) (pow_nonneg (le_trans (by norm_num) (le_max_left 2 |p|)) m)

theorem grow_add {p x y : Hy ℝ} (hx : W1.Grow p x 1) (hy : W1.Grow p y 1) :
    W1.Grow p (x + y) 1 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  rw [abs_one, mul_one] at hm hn
  have h2 : (2 : Hy ℝ) ≤ max 2 |p| := le_max_left _ _
  have h1 : (1 : Hy ℝ) ≤ max 2 |p| := le_trans (by norm_num) h2
  refine ⟨max m n + 1, ?_⟩
  rw [abs_one, mul_one, pow_succ]
  have hm' : |x| ≤ max 2 |p| ^ max m n := hm.trans (pow_le_pow_right₀ h1 (le_max_left m n))
  have hn' : |y| ≤ max 2 |p| ^ max m n := hn.trans (pow_le_pow_right₀ h1 (le_max_right m n))
  calc
    |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ max 2 |p| ^ max m n + max 2 |p| ^ max m n := add_le_add hm' hn'
    _ = max 2 |p| ^ max m n * 2 := by ring
    _ ≤ max 2 |p| ^ max m n * max 2 |p| :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_trans (by norm_num) h1) _)

theorem grow_of_abs_le {p x y : Hy ℝ} (hy : W1.Grow p y 1) (h : |x| ≤ |y|) :
    W1.Grow p x 1 := by
  obtain ⟨n, hn⟩ := hy
  exact ⟨n, h.trans hn⟩

theorem grow_one (p : Hy ℝ) : W1.Grow p 1 1 := ⟨0, by simp⟩
theorem grow_zero (p : Hy ℝ) : W1.Grow p 0 1 := ⟨0, by simp⟩

/-! ## 2. Hyperfinite integer segment `ZSeg a b` via `HFin` -/

def zsegLen (a b : Hy ℤ) : Hy ℕ :=
  hyMap₂ (fun x y : ℤ => (y - x + 1).toNat) a b

abbrev ZSeg (a b : Hy ℤ) : Obj.{0} := HFin (zsegLen a b)

def ZSeg.val {a b : Hy ℤ} (i : ZSeg a b) : Hy ℤ := a + hnatToInt (hval i)

theorem zseg_finite (a b : Hy ℤ) : HFinite (ZSeg a b) := finite_fin (zsegLen a b)

theorem zseg_card_eq {a b : Hy ℤ} (h : a ≤ b) :
    hnatToReal (hcard (ZSeg a b)) = hintToReal b - hintToReal a + 1 := by
  rw [card_fin]
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  have hle := (hyPred₂_iff (· ≤ ·)).mp h
  rw [zsegLen, hyMap₂_germ, hnatToReal, hyMap_germ, hintToReal, hintToReal, hyMap_germ, hyMap_germ]
  have h1 : (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) := (germ_const _ _).symm
  rw [h1]
  change _ = hyMap₂ (· + ·) (hyMap₂ (· - ·) _ _) _
  rw [hyMap₂_germ, hyMap₂_germ]
  apply germ_eq.mpr
  filter_upwards [hle] with k hk
  have hz : ((fb k - fa k + 1).toNat : ℤ) = fb k - fa k + 1 := Int.toNat_of_nonneg (by omega)
  exact_mod_cast hz

theorem zseg_small {G : Scale} {a b : Hy ℤ} (ha : G.Mod (hintToReal a)) (hb : G.Mod (hintToReal b)) :
    G.Small (ZSeg a b) := by
  refine ⟨(zseg_finite a b).out, ?_⟩
  change G.Mod (hnatToReal (hcard (ZSeg a b)))
  rcases le_total a b with h | h
  · rw [zseg_card_eq h]
    exact mod_add (mod_sub hb ha) (mod_one G)
  · have hlen : zsegLen a b ≤ 1 := by
      obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
      have hle := (hyPred₂_iff (· ≤ ·)).mp h
      rw [zsegLen, hyMap₂_germ, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
      exact (hyPred₂_iff (· ≤ ·)).mpr (hle.mono fun k hk => by omega)
    rw [card_fin]
    exact nat_moderate hlen (by rw [real_one_nat]; exact mod_one G)

theorem zseg_nonempty {a b : Hy ℤ} (h : a ≤ b) : Nonempty (ZSeg a b) := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  have hle := (hyPred₂_iff (· ≤ ·)).mp h
  obtain ⟨q, _, hq⟩ := reindex_of_eventually hle
  have hlen : zsegLen (germ j fa) (germ j fb) = germ q.stage (fun k => (fb (q k) - fa (q k) + 1).toNat) := by
    rw [zsegLen, hyMap₂_germ]
    exact reindexNat rfl q
  exact ⟨pack (fin_token hlen) fun k => ⟨0, by have := hq k; omega⟩⟩

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

theorem zseg_lo {a b : Hy ℤ} (i : ZSeg a b) : a ≤ ZSeg.val i := by
  unfold ZSeg.val
  obtain ⟨j, fa, fi, rfl, hfi⟩ := hy_pair_germ a (hnatToInt (hval i))
  have hnn : (0 : Hy ℤ) ≤ hnatToInt (hval i) := nat_z_nn (hval i)
  rw [← hfi, show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hnn
  have hnn' := (hyPred₂_iff (· ≤ ·)).mp hnn
  rw [← hfi]
  change germ j fa ≤ hyMap₂ (· + ·) (germ j fa) (germ j fi)
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hnn'.mono fun _ hk => by omega)

theorem zseg_hi {a b : Hy ℤ} (h : a ≤ b) (i : ZSeg a b) : ZSeg.val i ≤ b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  have hle := (hyPred₂_iff (· ≤ ·)).mp h
  have hlen : zsegLen (germ j fa) (germ j fb) = germ j (fun k => (fb k - fa k + 1).toNat) :=
    hyMap₂_germ _ _ _ _
  obtain ⟨r, xs, hx⟩ := exists_pay ((tok_payload i).trans (fin_token hlen))
  have hv := valPay (reindexNat hlen r) hx.symm
  unfold ZSeg.val
  rw [hv, hnatToInt, hyMap_germ]
  change hyMap₂ (· + ·) _ _ ≤ _
  have hfa : germ j fa = germ r.stage (fun k => fa (r k)) := reindexGerm (rfl : germ j fa = germ j fa) r
  have hfb : germ j fb = germ r.stage (fun k => fb (r k)) := reindexGerm (rfl : germ j fb = germ j fb) r
  rw [hfa, hfb, hyMap₂_germ]
  apply (hyPred₂_iff (· ≤ ·)).mpr
  have hle' : ∀ᶠ k in base r.stage, fa (r k) ≤ fb (r k) := by
    change ∀ᶠ w in full, fa (r (trim r.stage w)) ≤ fb (r (trim r.stage w))
    filter_upwards [hle, r.eqv] with w hw he
    change r (trim r.stage w) = trim j w at he
    rw [he]; exact hw
  filter_upwards [hle'] with k hk
  have hlt := (xs k).isLt
  omega

/-! ## 3. Hyperfinite residue sum `hsum` and telescoping `hsum_hFin_step` -/

private def evalSum (A : Type) (y : D.{0}) : ℝ :=
  if h : y.type = (A → ℝ) then ∑' i, cast h y.val i else 0

private theorem evalSum_mk {A : Type} (f : A → ℝ) :
    evalSum A ⟨A → ℝ, f⟩ = ∑' i, f i := by
  simp [evalSum]

def sumInternal {I : Obj.{0}} (u : Arr I (fixed ℝ)) : Hy ℝ :=
  (germEquiv ℝ).symm (G.map₂ evalSum I.token (payload u))

theorem sumAt {I : Obj.{0}} {j : Stage} {A : Sample → Type} (h : I.token = g j A)
    {u : Arr I (fixed ℝ)} {us : ∀ k, A k → ℝ} (hu : payload u = pay j us) :
    sumInternal u = germ j (fun k => ∑' i, us k i) := by
  rw [sumInternal, h, hu]
  simp only [pay, G.map₂_g, evalSum_mk]
  rfl

theorem sumInternal_eq_card_mul_mean {I : Obj.{0}} [fin : HFinite I] [ne : Nonempty I]
    (u : Arr I (fixed ℝ)) :
    sumInternal u = hnatToReal (hcard I) * meanInternal u := by
  obtain ⟨j, A, h⟩ := obj_single_tok I
  obtain ⟨r, us, eu⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  obtain ⟨q, x0, _⟩ := exists_pay ((tok_payload (Classical.choice ne)).trans (atStage h r))
  have hi := atStage (atStage h r) q
  have hu := payAt (x := u) eu.symm q
  rw [sumAt hi hu, meanAt hi hu, cardAt hi, hnatToReal, hyMap_germ]
  change _ = hyMap₂ (· * ·) _ _
  rw [hyMap₂_germ]
  apply germ_eq.mpr
  filter_upwards [(finiteAt hi).mp fin.out] with k hk
  have hne : Nonempty (A (r (q k))) := ⟨x0 k⟩
  have hpos : (Nat.card (A (r (q k))) : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := A (r (q k)))).ne'
  field_simp [hpos]

def hsum {G : Scale} {I : Obj.{0}} (f : I → G.R) : G.R :=
  if h : ∃ u, Approx f u then res G (sumInternal h.choose) else 0

theorem sumInternal_sub {I : Obj.{0}} [fin : HFinite I] (u v : Arr I (fixed ℝ)) :
    ∃ w : Arr I (fixed ℝ), (∀ i, (ieval w i : Hy ℝ) = ieval u i - ieval v i) ∧
      sumInternal w = sumInternal u - sumInternal v := by
  obtain ⟨j, A, h⟩ := obj_single_tok I
  obtain ⟨r, us, eu⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  obtain ⟨s, vs, ev⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage h r) (fixedTok ℝ r.stage)))
  have hi := atStage (atStage h r) s
  have hu := payAt (x := u) eu.symm s
  let ws := fun k i => us (s k) i - vs k i
  let w := pack (arrTok hi (fixedTok ℝ s.stage)) ws
  have hw : payload w = pay s.stage ws := payPack _ _
  refine ⟨w, ?_, ?_⟩
  · intro i
    obtain ⟨t, x, e⟩ := exists_pay ((tok_payload i).trans hi)
    have hf := fixedTok ℝ t.stage
    have hw' := fixedPay (evalPay hf (payAt hw t) e.symm)
    have hu' := fixedPay (evalPay hf (payAt hu t) e.symm)
    have hv' := fixedPay (evalPay hf (payAt (x := v) ev.symm t) e.symm)
    rw [hw', hu', hv']
    exact (hyMap₂_germ (· - ·) _ _ _).symm
  · rw [sumAt hi hw, sumAt hi hu, sumAt hi ev.symm]
    change _ = hyMap₂ (· - ·) _ _
    rw [hyMap₂_germ]
    apply germ_eq.mpr
    filter_upwards [(finiteAt hi).mp fin.out] with k hk
    let _ := Fintype.ofFinite (A (r (s k)))
    simp only [ws, tsum_fintype, Finset.sum_sub_distrib]

theorem sumInternal_add {I : Obj.{0}} [fin : HFinite I] (u v : Arr I (fixed ℝ)) :
    ∃ w : Arr I (fixed ℝ), (∀ i, (ieval w i : Hy ℝ) = ieval u i + ieval v i) ∧
      sumInternal w = sumInternal u + sumInternal v := by
  obtain ⟨j, A, h⟩ := obj_single_tok I
  obtain ⟨r, us, eu⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  obtain ⟨s, vs, ev⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage h r) (fixedTok ℝ r.stage)))
  have hi := atStage (atStage h r) s
  have hu := payAt (x := u) eu.symm s
  let ws := fun k i => us (s k) i + vs k i
  let w := pack (arrTok hi (fixedTok ℝ s.stage)) ws
  have hw : payload w = pay s.stage ws := payPack _ _
  refine ⟨w, ?_, ?_⟩
  · intro i
    obtain ⟨t, x, e⟩ := exists_pay ((tok_payload i).trans hi)
    have hf := fixedTok ℝ t.stage
    have hw' := fixedPay (evalPay hf (payAt hw t) e.symm)
    have hu' := fixedPay (evalPay hf (payAt hu t) e.symm)
    have hv' := fixedPay (evalPay hf (payAt (x := v) ev.symm t) e.symm)
    rw [hw', hu', hv']
    exact (hyMap₂_germ (· + ·) _ _ _).symm
  · rw [sumAt hi hw, sumAt hi hu, sumAt hi ev.symm]
    change _ = hyMap₂ (· + ·) _ _
    rw [hyMap₂_germ]
    apply germ_eq.mpr
    filter_upwards [(finiteAt hi).mp fin.out] with k hk
    let _ := Fintype.ofFinite (A (r (s k)))
    simp only [ws, tsum_fintype, Finset.sum_add_distrib]

theorem sumInternal_empty {I : Obj.{0}} (he : ¬ Nonempty I) (u : Arr I (fixed ℝ)) :
    sumInternal u = 0 := by
  obtain ⟨j, A, h⟩ := obj_single_tok I
  obtain ⟨r, us, eu⟩ := exists_pay ((tok_payload u).trans (arrTok h (fixedTok ℝ j)))
  have hi := atStage h r
  rw [sumAt hi eu.symm, show (0 : Hy ℝ) = germ r.stage (fun _ => 0) from (germ_const _ _).symm]
  apply germ_eq.mpr
  have hno : ∀ᶠ k in base r.stage, IsEmpty (A (r k)) := by
    by_contra hnot
    have hpos : ∀ᶠ k in base r.stage, Nonempty (A (r k)) := by
      have h1 : (∀ᶠ k in base r.stage, Nonempty (A (r k))) ∨
          (∀ᶠ k in base r.stage, ¬ Nonempty (A (r k))) :=
        (Ultrafilter.eventually_or (f := uf.map (trim r.stage))).mp
          (Eventually.of_forall fun k => Classical.em _)
      refine h1.resolve_right fun hneg => hnot (hneg.mono fun k hk => not_nonempty_iff.mp hk)
    obtain ⟨q, _, hq⟩ := reindex_of_eventually hpos
    exact he ⟨pack (atStage hi q) fun k => Classical.choice (hq k)⟩
  filter_upwards [hno] with k hk
  let _ := hk
  exact tsum_empty

theorem Approx.sum_mod {G : Scale} {I : Obj.{0}} (sm : G.Small I)
    {f : I → G.R} {u : Arr I (fixed ℝ)} (a : Approx f u) :
    G.Mod (sumInternal u) := by
  have fin : HFinite I := ⟨sm.1⟩
  by_cases hne : Nonempty I
  · rw [sumInternal_eq_card_mul_mean u]
    exact mod_mul sm.2 a.mean_mod
  · rw [sumInternal_empty hne u]
    exact mod_zero G

theorem Approx.hsum_eq {G : Scale} {I : Obj.{0}} (sm : G.Small I)
    {f : I → G.R} {u : Arr I (fixed ℝ)} (a : Approx f u) :
    hsum f = res G (sumInternal u) := by
  have fin : HFinite I := ⟨sm.1⟩
  have hex : ∃ v, Approx f v := ⟨u, a⟩
  unfold hsum
  rw [dite_eq_left hex]
  by_cases hne : Nonempty I
  · have h1 := sumInternal_eq_card_mul_mean hex.choose
    have h2 := sumInternal_eq_card_mul_mean u
    rw [h1, h2]
    have hm1 := hex.choose_spec.mean_mod
    have hm2 := a.mean_mod
    rw [res_mul_of_mod sm.2 hm1, res_mul_of_mod sm.2 hm2]
    congr 1
    exact res_of_eqMod (eqMod_trans (hex.choose_spec.unique a) (res_approx hm2))
  · rw [sumInternal_empty hne, sumInternal_empty hne]

theorem hsum_eq_card_mul_ravg {G : Scale} {I : Obj.{0}} (sm : G.Small I) [ne : Nonempty I]
    {f : I → G.R} {u : Arr I (fixed ℝ)} (a : Approx f u) :
    hsum f = res G (hnatToReal (hcard I)) * ravg f := by
  have fin : HFinite I := ⟨sm.1⟩
  rw [Approx.hsum_eq sm a, a.ravg_eq, sumInternal_eq_card_mul_mean u, res_mul_of_mod sm.2 a.mean_mod]

theorem hsum_add {G : Scale} {I : Obj.{0}} (sm : G.Small I) {f g : I → G.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    hsum (fun i => f i + g i) = hsum f + hsum g := by
  have fin : HFinite I := ⟨sm.1⟩
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  obtain ⟨w, ew, es⟩ := sumInternal_add u v
  have hw : Approx (fun i => f i + g i) w := by
    intro i
    change G.Tiny (ieval w i - ((f i).val + (g i).val))
    rw [ew i, show (ieval u i : Hy ℝ) + ieval v i - ((f i).val + (g i).val) =
      (ieval u i - (f i).val) + (ieval v i - (g i).val) by ring]
    exact tiny_add (hu i) (hv i)
  rw [Approx.hsum_eq sm hw, Approx.hsum_eq sm hu, Approx.hsum_eq sm hv, es]
  exact res_add_of_mod (Approx.sum_mod sm hu) (Approx.sum_mod sm hv)

theorem hsum_sub {G : Scale} {I : Obj.{0}} (sm : G.Small I) {f g : I → G.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    hsum (fun i => f i - g i) = hsum f - hsum g := by
  have fin : HFinite I := ⟨sm.1⟩
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  obtain ⟨w, ew, es⟩ := sumInternal_sub u v
  have hw : Approx (fun i => f i - g i) w := by
    intro i
    change G.Tiny (ieval w i - ((f i).val - (g i).val))
    rw [ew i, show (ieval u i : Hy ℝ) - ieval v i - ((f i).val - (g i).val) =
      (ieval u i - (f i).val) + -(ieval v i - (g i).val) by ring]
    exact tiny_add (hu i) (tiny_neg (hv i))
  rw [Approx.hsum_eq sm hw, Approx.hsum_eq sm hu, Approx.hsum_eq sm hv, es]
  exact res_sub_of_mod (Approx.sum_mod sm hu) (Approx.sum_mod sm hv)

theorem hsum_const {G : Scale} {I : Obj.{0}} (sm : G.Small I) (c : G.R) :
    hsum (I := I) (fun _ => c) = res G (hnatToReal (hcard I)) * c := by
  have fin : HFinite I := ⟨sm.1⟩
  obtain ⟨u, hu⟩ := approx_const I c
  by_cases hne : Nonempty I
  · rw [hsum_eq_card_mul_ravg sm hu, ravg_const]
  · rw [Approx.hsum_eq sm hu, sumInternal_empty hne, res_zero]
    have hc : hcard I = 0 := by
      obtain ⟨j, A, h⟩ := obj_single_tok I
      rw [cardAt h, show (0 : Hy ℕ) = germ j (fun _ => 0) from (germ_const _ _).symm]
      apply germ_eq.mpr
      have hno : ∀ᶠ k in base j, IsEmpty (A k) := by
        have h1 : (∀ᶠ k in base j, Nonempty (A k)) ∨ (∀ᶠ k in base j, ¬ Nonempty (A k)) :=
          (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
            (Eventually.of_forall fun k => Classical.em _)
        refine (h1.resolve_left fun hpos => ?_).mono fun k hk => not_nonempty_iff.mp hk
        obtain ⟨q, _, hq⟩ := reindex_of_eventually hpos
        exact hne ⟨pack (atStage h q) fun k => Classical.choice (hq k)⟩
      filter_upwards [hno] with k hk
      exact Nat.card_eq_zero.mpr (Or.inl hk)
    rw [hc, show hnatToReal 0 = 0 by
      change hyMap (fun n : ℕ => (n : ℝ)) (std 0) = std 0; rw [hyMap_std, Nat.cast_zero],
      res_zero, zero_mul]

theorem hsum_le {G : Scale} {I : Obj.{0}} (sm : G.Small I) {f g : I → G.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) (hle : ∀ i, f i ≤ g i) :
    hsum f ≤ hsum g := by
  have fin : HFinite I := ⟨sm.1⟩
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  by_cases hne : Nonempty I
  · rw [hsum_eq_card_mul_ravg sm hu, hsum_eq_card_mul_ravg sm hv]
    apply mul_le_mul_of_nonneg_left _ (res_nonneg_of_mod sm.2 (real_nat_nn _))
    rw [hu.ravg_eq, hv.ravg_eq]
    obtain ⟨w, ew, es⟩ := subInternal v u
    have hw : Approx (fun i => g i - f i) w := by
      intro i
      change G.Tiny (ieval w i - ((g i).val - (f i).val))
      rw [ew i, show (ieval v i : Hy ℝ) - ieval u i - ((g i).val - (f i).val) =
        (ieval v i - (g i).val) + -(ieval u i - (f i).val) by ring]
      exact tiny_add (hv i) (tiny_neg (hu i))
    have hnn : 0 ≤ res G (meanInternal w) := by
      obtain ⟨i, _, hi, _⟩ := meanInternal_bounds w
      have hge : 0 ≤ (g i - f i).val := sub_nonneg.mpr (hle i)
      have hm : G.Mod (meanInternal w) := hw.mean_mod
      by_contra hlt
      have hp : 0 < -(res G (meanInternal w)).val := neg_pos.mpr (lt_of_not_ge hlt)
      apply nontiny_mem (G.coefficient.neg_mem (res G (meanInternal w)).property) hp.ne'
      have ht := tiny_add (tiny_neg (res_approx hm)) (hw i)
      apply tiny_of_abs_le ht
      change |-(res G (meanInternal w)).val| ≤ _
      rw [abs_of_pos hp]
      have hsub : (-(meanInternal w - (res G (meanInternal w)).val)) +
          (ieval w i - (g i - f i).val) ≤ (res G (meanInternal w)).val := by
        linarith only [hi, hge]
      have hneg : -(res G (meanInternal w)).val ≤
          -((-(meanInternal w - (res G (meanInternal w)).val)) + (ieval w i - (g i - f i).val)) := by
        linarith only [hsub]
      exact hneg.trans (neg_le_abs _)
    rw [es, res_sub_of_mod hv.mean_mod hu.mean_mod] at hnn
    exact sub_nonneg.mp hnn
  · rw [Approx.hsum_eq sm hu, Approx.hsum_eq sm hv, sumInternal_empty hne, sumInternal_empty hne]

/-- Hyperfinite telescoping sum over `HFin n` (`Legal.sum_step`). -/
theorem hsum_hFin_step {G : Scale} {n : Hy ℕ} (hn : G.Mod (hnatToReal n))
    {f : Hy ℕ → G.R} {u : Arr (fixed ℕ) (fixed ℝ)} (hu : ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval u k) (f k).val) :
    hsum (I := HFin n) (fun i => f (hval i + 1) - f (hval i)) = f n - f 0 := by
  have sm : G.Small (HFin n) := ⟨(finite_fin n).out, by
    change G.Mod (hnatToReal (hcard (HFin n))); rw [card_fin]; exact hn⟩
  obtain ⟨j, ns, hne⟩ := hy_single_germ n
  obtain ⟨r, fs, efs⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℕ j) (fixedTok ℝ j)))
  have hnr : n = germ r.stage (fun k => ns (r k)) := reindexNat hne.symm r
  let ds : ∀ k, Fin (ns (r k)) → ℝ := fun k i => fs k (i.val + 1) - fs k i.val
  let d : Arr (HFin n) (fixed ℝ) := pack (arrTok (fin_token hnr) (fixedTok ℝ r.stage)) ds
  have hd : payload d = pay r.stage ds := payPack _ _
  have happrox : Approx (I := HFin n) (fun i => f (hval i + 1) - f (hval i)) d := by
    intro i
    obtain ⟨q, is, hi⟩ := exists_pay ((tok_payload i).trans (fin_token hnr))
    have hval_i : hval i = germ q.stage (fun k => (is k).val) := valPay (reindexNat hnr q) hi.symm
    have hval_s : hval i + 1 = germ q.stage (fun k => (is k).val + 1) := by
      rw [hval_i, show (1 : Hy ℕ) = germ q.stage (fun _ => 1) from (germ_const _ _).symm]
      exact hyMap₂_germ (· + ·) _ _ _
    have hlt_i : hval i < n := by
      rw [hval_i, reindexNat hnr q]
      exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => (is k).isLt)
    have hle_s : hval i + 1 ≤ n := by
      rw [hval_s, reindexNat hnr q]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Nat.succ_le_of_lt (is k).isLt)
    have ed : (ieval d i : Hy ℝ) = ieval u (hval i + 1) - ieval u (hval i) := by
      have ed1 : (ieval d i : Hy ℝ) = germ q.stage (fun k => ds (q k) (is k)) :=
        fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hd q) hi.symm)
      have eu1 : (ieval u (hval i + 1) : Hy ℝ) = germ q.stage (fun k => fs (q k) ((is k).val + 1)) :=
        fixedPay (evalPay (fixedTok ℝ q.stage) (payAt efs.symm q) (payFixed (hval i + 1) hval_s))
      have eu0 : (ieval u (hval i) : Hy ℝ) = germ q.stage (fun k => fs (q k) (is k).val) :=
        fixedPay (evalPay (fixedTok ℝ q.stage) (payAt efs.symm q) (payFixed (hval i) hval_i))
      rw [ed1, eu1, eu0]
      exact (hyMap₂_germ (· - ·) _ _ _).symm
    change G.Tiny (ieval d i - ((f (hval i + 1)).val - (f (hval i)).val))
    rw [ed, show (ieval u (hval i + 1) : Hy ℝ) - ieval u (hval i) - ((f (hval i + 1)).val - (f (hval i)).val) =
      (ieval u (hval i + 1) - (f (hval i + 1)).val) + -(ieval u (hval i) - (f (hval i)).val) by ring]
    exact tiny_add (hu _ hle_s) (tiny_neg (hu _ hlt_i.le))
  rw [Approx.hsum_eq sm happrox]
  have htel : sumInternal d = ieval u n - ieval u 0 := by
    rw [sumAt (fin_token hnr) hd]
    have eun : (ieval u n : Hy ℝ) = germ r.stage (fun k => fs k (ns (r k))) :=
      fixedPay (evalPay (fixedTok ℝ r.stage) efs.symm (payFixed n hnr))
    have eu0 : (ieval u 0 : Hy ℝ) = germ r.stage (fun k => fs k 0) :=
      fixedPay (evalPay (fixedTok ℝ r.stage) efs.symm
        (payFixed (0 : Hy ℕ) (germ_const r.stage 0).symm))
    rw [eun, eu0]
    change _ = hyMap₂ (· - ·) _ _
    rw [hyMap₂_germ]
    apply germ_eq.mpr
    refine Eventually.of_forall fun k => ?_
    simp only [ds, tsum_fintype]
    rw [Fin.sum_univ_eq_sum_range (fun t => fs k (t + 1) - fs k t) (ns (r k))]
    exact Finset.sum_range_sub (fs k) (ns (r k))
  rw [htel]
  apply res_of_eqMod
  change G.Tiny ((ieval u n : Hy ℝ) - ieval u 0 - ((f n).val - (f 0).val))
  rw [show (ieval u n : Hy ℝ) - ieval u 0 - ((f n).val - (f 0).val) =
    (ieval u n - (f n).val) + -(ieval u 0 - (f 0).val) by ring]
  have h0n : (0 : Hy ℕ) ≤ n := by
    rw [hnr, show (0 : Hy ℕ) = germ r.stage (fun _ => 0) from (germ_const _ _).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.zero_le _)
  exact tiny_add (hu n le_rfl) (tiny_neg (hu 0 h0n))

/-! ## 4. Hyperfinite `Hy ℕ` / `HFin` / `ZSeg` / `hsum` combinators -/

section HFinTools

theorem nat_zero_le (n : Hy ℕ) : (0 : Hy ℕ) ≤ n := by
  obtain ⟨j, fn, rfl⟩ := hy_single_germ n
  rw [show (0 : Hy ℕ) = germ j (fun _ => 0) from (germ_const _ _).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.zero_le _)

theorem nat_lt_succ (n : Hy ℕ) : n < n + 1 := by
  obtain ⟨j, fn, rfl⟩ := hy_single_germ n
  rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change germ j fn < hyMap₂ (· + ·) (germ j fn) (germ j (fun _ => 1))
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => Nat.lt_succ_self _)

theorem nat_le_succ (n : Hy ℕ) : n ≤ n + 1 := (nat_lt_succ n).le

theorem nat_succ_le_of_lt {a b : Hy ℕ} (h : a < b) : a + 1 ≤ b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change hyMap₂ (· + ·) (germ j fa) (germ j (fun _ => 1)) ≤ germ j fb
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp h).mono fun _ hk => Nat.succ_le_of_lt hk)

theorem nat_le_of_lt_succ {a b : Hy ℕ} (h : a < b + 1) : a ≤ b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm] at h
  change germ j fa < hyMap₂ (· + ·) (germ j fb) (germ j (fun _ => 1)) at h
  rw [hyMap₂_germ] at h
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp h).mono fun _ hk => Nat.le_of_lt_succ hk)

theorem int_add_one_le_of_lt {a b : Hy ℤ} (h : a < b) : a + 1 ≤ b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change hyMap₂ (· + ·) (germ j fa) (germ j (fun _ => 1)) ≤ germ j fb
  rw [hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp h).mono fun _ hk => by omega)

theorem hnatToInt_add_one (n : Hy ℕ) : hnatToInt (n + 1) = hnatToInt n + 1 := by
  obtain ⟨j, fn, rfl⟩ := hy_single_germ n
  rw [show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm,
    show (1 : Hy ℤ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  change hyMap (fun m : ℕ => (m : ℤ)) (hyMap₂ (· + ·) (germ j fn) (germ j (fun _ => 1))) =
    hyMap₂ (· + ·) (hyMap (fun m : ℕ => (m : ℤ)) (germ j fn)) (germ j (fun _ => 1))
  rw [hyMap₂_germ, hyMap_germ, hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => by push_cast; rfl)

instance instHFiniteHFin (n : Hy ℕ) : HFinite (HFin n) := finite_fin n
instance instHFiniteZSeg (a b : Hy ℤ) : HFinite (ZSeg a b) := zseg_finite a b
instance instHFiniteProd (A B : Obj.{0}) [HFinite A] [HFinite B] : HFinite (ProdObj A B) :=
  finite_prod

theorem internal_surjective_of_injective {X : Obj.{0}} [fin : HFinite X]
    (f : Arr X X) (hinj : Function.Injective (ieval f)) : Function.Surjective (ieval f) := by
  obtain ⟨j, α, hX⟩ := obj_single_tok X
  obtain ⟨r, fs, hfs⟩ := exists_pay ((tok_payload f).trans (arrTok hX hX))
  let hX' := atStage hX r
  have hinj_ev : ∀ᶠ s in base r.stage, Function.Injective (fs s) := by
    by_contra hnot
    have hbad : ∀ᶠ s in base r.stage, ∃ x y, fs s x = fs s y ∧ x ≠ y := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim r.stage))).mp
        (Eventually.of_forall fun s => Classical.em (Function.Injective (fs s)))
      exact (hor.resolve_left hnot).mono fun s hs => by unfold Function.Injective at hs; push Not at hs; exact hs
    obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
    let x : X := pack (atStage hX' q) (fun s => (hq s).choose)
    let y : X := pack (atStage hX' q) (fun s => (hq s).choose_spec.choose)
    have hx_pay : payload x = pay q.stage (fun s => (hq s).choose) := payPack _ _
    have hy_pay : payload y = pay q.stage (fun s => (hq s).choose_spec.choose) := payPack _ _
    have heq : ieval f x = ieval f y := payload_inj (
      (evalPay (atStage hX' q) (payAt hfs.symm q) hx_pay).trans
      ((pay_eq.mpr (Eventually.of_forall fun s => (hq s).choose_spec.choose_spec.1)).trans
        (evalPay (atStage hX' q) (payAt hfs.symm q) hy_pay).symm))
    have hne : x ≠ y := fun h => by
      obtain ⟨s, hs⟩ := (pay_eq.mp (hx_pay.symm.trans ((congrArg payload h).trans hy_pay))).exists
      exact (hq s).choose_spec.choose_spec.2 hs
    exact hne (hinj heq)
  have hsurj_ev : ∀ᶠ s in base r.stage, Function.Surjective (fs s) := by
    filter_upwards [hinj_ev, (finiteAt hX').mp fin.out] with s hsi hsf
    exact Finite.injective_iff_surjective.mp hsi
  intro y
  obtain ⟨q, ys, hys⟩ := exists_pay ((tok_payload y).trans hX')
  have hsurj_q : ∀ᶠ s in base q.stage, Function.Surjective (fs (q s)) := by
    change ∀ᶠ w in full, Function.Surjective (fs (q (trim q.stage w)))
    filter_upwards [hsurj_ev, q.eqv] with w hw he
    change q (trim q.stage w) = trim r.stage w at he
    rw [he]; exact hw
  let xs : ∀ s, α (r (q s)) := fun s =>
    if h : ∃ a, fs (q s) a = ys s then h.choose else ys s
  let x : X := pack (atStage hX' q) xs
  have hx_pay : payload x = pay q.stage xs := payPack _ _
  refine ⟨x, payload_inj ((evalPay (atStage hX' q) (payAt hfs.symm q) hx_pay).trans ?_)⟩
  refine (pay_eq.mpr (hsurj_q.mono fun s hs => ?_)).trans hys
  dsimp only [xs]
  split_ifs with h
  · exact h.choose_spec
  · exact (h (hs (ys s))).elim

theorem prod_eta {A B : Obj.{0}} [HFinite A] [HFinite B] (p : ProdObj A B) :
    zip (left p) (right p) = p := by
  obtain ⟨j, α, β, hA, hB⟩ := obj_pair_tok A B
  have hp := prodTok hA hB
  let l0 : Arr (ProdObj A B) A := pack (arrTok hp hA) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj A B) B := pack (arrTok hp hB) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay j (fun k => @Prod.fst (α k) (β k)) := payPack _ _
  have hr0 : payload r0 = pay j (fun k => @Prod.snd (α k) (β k)) := payPack _ _
  have huniq : ∀ x y : ProdObj A B, ieval l0 x = ieval l0 y → ieval r0 x = ieval r0 y → x = y := by
    intro x y hx hy
    obtain ⟨u, xs, hxs⟩ := exists_pay ((tok_payload x).trans hp)
    obtain ⟨v, ys, hys⟩ := exists_pay ((tok_payload y).trans (atStage hp u))
    have tx := payAt (x := x) hxs.symm v
    have tl := payAt (payAt hl0 u) v
    have tr := payAt (payAt hr0 u) v
    have ta := atStage (atStage hA u) v
    have tb := atStage (atStage hB u) v
    have el := pay_eq.mp ((evalPay ta tl tx).symm.trans ((congrArg payload hx).trans (evalPay ta tl hys.symm)))
    have er := pay_eq.mp ((evalPay tb tr tx).symm.trans ((congrArg payload hy).trans (evalPay tb tr hys.symm)))
    exact payload_inj (tx.trans ((pay_eq.mpr ((el.and er).mono fun _ hk => Prod.ext hk.1 hk.2)).trans hys))
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  have hinj : Function.Injective (ieval φ) := by
    intro x y hxy
    have h1 : ieval l0 x = ieval l0 y := by
      have := congrArg left hxy
      rwa [← congrFun hφ x, ← congrFun hφ y, left_zip, left_zip] at this
    have h2 : ieval r0 x = ieval r0 y := by
      have := congrArg right hxy
      rwa [← congrFun hφ x, ← congrFun hφ y, right_zip, right_zip] at this
    exact huniq x y h1 h2
  obtain ⟨q, hq⟩ := internal_surjective_of_injective φ hinj p
  rw [← hq, ← congrFun hφ q, left_zip, right_zip]

theorem zip_internal {P A B : Obj.{0}} {f : P → A} {g : P → B}
    (hf : IsInternal (A := P) f) (hg : IsInternal (A := P) g) :
    IsInternal (A := P) (B := ProdObj A B) (fun p => zip (f p) (g p)) :=
  in_zip hf hg

theorem hFin_val_lt {n : Hy ℕ} (i : HFin n) : hval i < n := by
  obtain ⟨j, fn, hn⟩ := hy_single_germ n
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hn.symm))
  rw [valPay (reindexNat hn.symm r) hxs.symm, reindexNat hn.symm r]
  exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => (xs k).isLt)

theorem hFin_val_le {n : Hy ℕ} (i : HFin (n + 1)) : hval i ≤ n :=
  nat_le_of_lt_succ (hFin_val_lt i)

theorem hFin_val_inj {n : Hy ℕ} {i j : HFin n} (h : hval i = hval j) : i = j := by
  obtain ⟨j0, fn, hn⟩ := hy_single_germ n
  obtain ⟨r1, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hn.symm))
  obtain ⟨r2, ys, hys⟩ := exists_pay ((tok_payload j).trans (atStage (fin_token hn.symm) r1))
  have h1 := valPay (reindexNat (reindexNat hn.symm r1) r2) (payAt hxs.symm r2)
  have h2 := valPay (reindexNat (reindexNat hn.symm r1) r2) hys.symm
  rw [h1, h2] at h
  have hev := germ_eq.mp h
  exact payload_inj ((payAt hxs.symm r2).trans ((pay_eq.mpr (hev.mono fun _ hk => Fin.ext hk)).trans hys))

theorem zseg_val_inj {a b : Hy ℤ} {i j : ZSeg a b} (h : ZSeg.val i = ZSeg.val j) : i = j := by
  unfold ZSeg.val at h
  have h1 : hnatToInt (hval i) = hnatToInt (hval j) := add_left_cancel h
  apply hFin_val_inj
  obtain ⟨s, fi, fj, hfi, hfj⟩ := hy_pair_germ (hval i) (hval j)
  rw [← hfi, ← hfj] at h1 ⊢
  simp only [hnatToInt, hyMap_germ] at h1
  exact germ_eq.mpr ((germ_eq.mp h1).mono fun _ hk => Int.ofNat.inj hk)

theorem hval_internal (n : Hy ℕ) : IsInternal (A := HFin n) (B := fixed ℕ) (fun i => hval i) := by
  obtain ⟨j, fn, hn⟩ := hy_single_germ n
  let a : Arr (HFin n) (fixed ℕ) := pack (arrTok (fin_token hn.symm) (fixedTok ℕ j)) (fun _ x => x.val)
  have ha : payload a = pay j (fun _ (x : Fin (fn _)) => x.val) := payPack _ _
  refine ⟨a, funext fun i => ?_⟩
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hn.symm))
  rw [fixedPay (evalPay (fixedTok ℕ r.stage) (payAt ha r) hxs.symm),
    valPay (reindexNat hn.symm r) hxs.symm]

theorem hnatToInt_internal : IsInternal (A := fixed ℕ) (B := fixed ℤ) (fun n => hnatToInt n) := by
  let a : Arr (fixed ℕ) (fixed ℤ) :=
    pack (arrTok (fixedTok ℕ Stage.first) (fixedTok ℤ Stage.first)) (fun _ n => (n : ℤ))
  have ha : payload a = pay Stage.first (fun _ (n : ℕ) => (n : ℤ)) := payPack _ _
  refine ⟨a, funext fun n => ?_⟩
  obtain ⟨r, ns, hns⟩ := exists_pay ((tok_payload (I := fixed ℕ) n).trans (fixedTok ℕ Stage.first))
  have e1 := fixedPay (evalPay (fixedTok ℤ r.stage) (payAt ha r) hns.symm)
  have e2 := fixedPay (x := (show fixed ℕ from n)) hns.symm
  rw [e1, e2, hnatToInt, hyMap_germ]

private theorem hy_add_one_germ {n : Hy ℕ} {j : Stage} {f : Sample → ℕ} (h : germ j f = n) :
    n + 1 = germ j (fun k => f k + 1) := by
  rw [← h, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
  exact hyMap₂_germ (· + ·) _ _ _

def hFinZero (n : Hy ℕ) : HFin (n + 1) := by
  let s := hy_single_germ n
  have hn1 := hy_add_one_germ s.choose_spec.choose_spec
  exact pack (fin_token hn1) (fun _ => ⟨0, Nat.zero_lt_succ _⟩)

theorem hFinZero_val (n : Hy ℕ) : hval (hFinZero n) = 0 := by
  unfold hFinZero
  let s := hy_single_germ n
  have hn1 := hy_add_one_germ s.choose_spec.choose_spec
  rw [valPay hn1 (payPack _ _)]
  exact germ_const s.choose 0

def hFinLast (n : Hy ℕ) : HFin (n + 1) := by
  let s := hy_single_germ n
  have hn1 := hy_add_one_germ s.choose_spec.choose_spec
  exact pack (fin_token hn1) (fun k => ⟨s.choose_spec.choose k, Nat.lt_succ_self _⟩)

theorem hFinLast_val (n : Hy ℕ) : hval (hFinLast n) = n := by
  unfold hFinLast
  let s := hy_single_germ n
  have hn1 := hy_add_one_germ s.choose_spec.choose_spec
  rw [valPay hn1 (payPack _ _)]
  exact s.choose_spec.choose_spec

def hFinCastArr (n : Hy ℕ) : Arr (HFin n) (HFin (n + 1)) := by
  let s := hy_single_germ n
  have hn : n = germ s.choose s.choose_spec.choose := s.choose_spec.choose_spec.symm
  have hn1 := hy_add_one_germ s.choose_spec.choose_spec
  exact pack (arrTok (fin_token hn) (fin_token hn1)) (fun _ i => i.castSucc)

def hFinCast {n : Hy ℕ} (i : HFin n) : HFin (n + 1) := ieval (hFinCastArr n) i

theorem hFinCast_internal (n : Hy ℕ) : IsInternal (A := HFin n) (B := HFin (n + 1)) hFinCast :=
  ⟨hFinCastArr n, rfl⟩

theorem hFinCast_val {n : Hy ℕ} (i : HFin n) : hval (hFinCast i) = hval i := by
  let s := hy_single_germ n
  have hn : n = germ s.choose s.choose_spec.choose := s.choose_spec.choose_spec.symm
  have hn1 := hy_add_one_germ s.choose_spec.choose_spec
  have hc : payload (hFinCastArr n) = pay s.choose (fun k (x : Fin (s.choose_spec.choose k)) => x.castSucc) := by
    unfold hFinCastArr; exact payPack _ _
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hn))
  have he := evalPay (atStage (fin_token hn1) r) (payAt hc r) hxs.symm
  change hval (ieval (hFinCastArr n) i) = hval i
  rw [valPay (reindexNat hn1 r) he, valPay (reindexNat hn r) hxs.symm]; rfl

def hFinSuccArr (n : Hy ℕ) : Arr (HFin n) (HFin (n + 1)) := by
  let s := hy_single_germ n
  have hn : n = germ s.choose s.choose_spec.choose := s.choose_spec.choose_spec.symm
  have hn1 := hy_add_one_germ s.choose_spec.choose_spec
  exact pack (arrTok (fin_token hn) (fin_token hn1)) (fun _ i => i.succ)

def hFinSucc {n : Hy ℕ} (i : HFin n) : HFin (n + 1) := ieval (hFinSuccArr n) i

theorem hFinSucc_internal (n : Hy ℕ) : IsInternal (A := HFin n) (B := HFin (n + 1)) hFinSucc :=
  ⟨hFinSuccArr n, rfl⟩

theorem hFinSucc_val {n : Hy ℕ} (i : HFin n) : hval (hFinSucc i) = hval i + 1 := by
  let s := hy_single_germ n
  have hn : n = germ s.choose s.choose_spec.choose := s.choose_spec.choose_spec.symm
  have hn1 := hy_add_one_germ s.choose_spec.choose_spec
  have hs : payload (hFinSuccArr n) = pay s.choose (fun k (x : Fin (s.choose_spec.choose k)) => x.succ) := by
    unfold hFinSuccArr; exact payPack _ _
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hn))
  have he := evalPay (atStage (fin_token hn1) r) (payAt hs r) hxs.symm
  change hval (ieval (hFinSuccArr n) i) = hval i + 1
  rw [valPay (reindexNat hn1 r) he, valPay (reindexNat hn r) hxs.symm,
    show (1 : Hy ℕ) = germ r.stage (fun _ => 1) from (germ_const _ _).symm]
  change germ r.stage (fun k => (xs k).val + 1) = hyMap₂ (· + ·) _ _
  rw [hyMap₂_germ]

theorem hFin_of_lt {n k : Hy ℕ} (h : k < n) : ∃ i : HFin n, hval i = k := by
  obtain ⟨j, fk, fn, hk, hn⟩ := hy_pair_germ k n
  have hlt : ∀ᶠ s in base j, fk s < fn s := by rw [← hk, ← hn] at h; exact (hyPred₂_iff (· < ·)).mp h
  obtain ⟨q, _, hq⟩ := reindex_of_eventually hlt
  have hnq : n = germ q.stage (fun s => fn (q s)) := reindexNat hn.symm q
  refine ⟨pack (fin_token hnq) (fun s => ⟨fk (q s), hq s⟩), ?_⟩
  rw [valPay hnq (payPack _ _)]; exact (reindexNat hk.symm q).symm

theorem hFin_embed {a b : Hy ℕ} (h : a ≤ b) :
    ∃ emb : Arr (HFin a) (HFin b), ∀ i : HFin a, hval (ieval emb i) = hval i := by
  obtain ⟨j, fa, fb, ha, hb⟩ := hy_pair_germ a b
  have hle : ∀ᶠ s in base j, fa s ≤ fb s := by rw [← ha, ← hb] at h; exact (hyPred₂_iff (· ≤ ·)).mp h
  obtain ⟨q, _, hq⟩ := reindex_of_eventually hle
  have haq : a = germ q.stage (fun s => fa (q s)) := reindexNat ha.symm q
  have hbq : b = germ q.stage (fun s => fb (q s)) := reindexNat hb.symm q
  let emb : Arr (HFin a) (HFin b) :=
    pack (arrTok (fin_token haq) (fin_token hbq)) (fun s x => ⟨x.val, lt_of_lt_of_le x.isLt (hq s)⟩)
  have hemb : payload emb = pay q.stage (fun s (x : Fin (fa (q s))) => (⟨x.val, lt_of_lt_of_le x.isLt (hq s)⟩ : Fin (fb (q s)))) :=
    payPack _ _
  refine ⟨emb, fun i => ?_⟩
  obtain ⟨r, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token haq))
  have he := evalPay (atStage (fin_token hbq) r) (payAt hemb r) hxs.symm
  rw [valPay (reindexNat hbq r) he, valPay (reindexNat haq r) hxs.symm]

theorem hsum_zero {G : Scale} {I : Obj.{0}} (sm : G.Small I) :
    hsum (I := I) (fun _ => (0 : G.R)) = 0 := by
  rw [hsum_const sm 0, mul_zero]

theorem hsum_mul_left {G : Scale} {I : Obj.{0}} (sm : G.Small I) (c : G.R)
    {f : I → G.R} (hf : ∃ u, Approx f u) :
    hsum (I := I) (fun i => c * f i) = c * hsum f := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨j, A, hI⟩ := obj_single_tok I
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok hI (fixedTok ℝ j)))
  obtain ⟨s, cs, hcs⟩ := exists_pay ((tok_payload (I := fixed ℝ) c.val).trans (fixedTok ℝ r.stage))
  let hI' := atStage (atStage hI r) s
  let w : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ s.stage)) (fun k i => cs k * us (s k) i)
  have hw_pay : payload w = pay s.stage (fun k i => cs k * us (s k) i) := payPack _ _
  have hc_eq : c.val = germ s.stage cs := fixedPay (x := (show fixed ℝ from c.val)) hcs.symm
  have hw : Approx (fun i => c * f i) w := fun i => by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) his.symm)
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt (payAt hus.symm s) q) his.symm)
    have ec := reindexGerm hc_eq q
    change G.Tiny (ieval w i - c.val * (f i).val)
    rw [e1, ← hyMap₂_germ (· * ·), ← ec, ← e2]
    change G.Tiny (c.val * ieval u i - c.val * (f i).val)
    rw [← mul_sub, mul_comm]
    exact tiny_mul_mod (hu i) (mod_mem c.property)
  have hsum_eq : sumInternal w = c.val * sumInternal u := by
    rw [sumAt hI' hw_pay, sumAt hI' (payAt hus.symm s), hc_eq]
    change _ = hyMap₂ (· * ·) _ _
    rw [hyMap₂_germ]
    apply germ_eq.mpr
    filter_upwards [(finiteAt hI').mp sm.1] with k hk
    let _ := Fintype.ofFinite (A (r (s k)))
    simp only [tsum_fintype, ← Finset.mul_sum]
  rw [Approx.hsum_eq sm hw, Approx.hsum_eq sm hu, hsum_eq]
  have hc_mod : G.Mod c.val := mod_mem c.property
  rw [res_mul_of_mod hc_mod (Approx.sum_mod sm hu), res_val]

theorem hsum_ite_eq {G : Scale} {I : Obj.{0}} (sm : G.Small I) (i0 : I) (c : G.R) :
    hsum (I := I) (fun i => if i = i0 then c else 0) = c := by
  obtain ⟨j, A, hI⟩ := obj_single_tok I
  obtain ⟨r1, x0, hx0⟩ := exists_pay ((tok_payload i0).trans hI)
  obtain ⟨r2, cs, hcs⟩ := exists_pay ((tok_payload (I := fixed ℝ) c.val).trans (fixedTok ℝ r1.stage))
  let hI' := atStage (atStage hI r1) r2
  let u : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r2.stage))
    (fun k a => if a = x0 (r2 k) then cs k else 0)
  have hu_pay : payload u = pay r2.stage (fun k a => if a = x0 (r2 k) then cs k else 0) := payPack _ _
  have hc_eq : c.val = germ r2.stage cs := fixedPay (x := (show fixed ℝ from c.val)) hcs.symm
  have hu : Approx (fun i => if i = i0 then c else 0) u := fun i => by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu_pay q) his.symm)
    have ec := reindexGerm hc_eq q
    rw [e1]
    dsimp only
    by_cases heq : i = i0
    · subst heq
      have hsame := pay_eq.mp (his.trans (payAt (payAt hx0.symm r2) q))
      have hev : germ q.stage (fun k => if is k = x0 (r2 (q k)) then cs (q k) else 0) = c.val := by
        rw [ec]; exact germ_eq.mpr (hsame.mono fun _ hk => by dsimp only; rw [ite_eq_left hk])
      rw [ite_eq_left rfl, hev]; exact eqMod_refl _
    · have hne : ∀ᶠ k in base q.stage, is k ≠ x0 (r2 (q k)) := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
          (Eventually.of_forall fun k => Classical.em (is k = x0 (r2 (q k))))
        exact hor.resolve_left fun h => heq (payload_inj (his.symm.trans ((pay_eq.mpr h).trans (payAt (payAt hx0.symm r2) q).symm)))
      have hev : germ q.stage (fun k => if is k = x0 (r2 (q k)) then cs (q k) else 0) = 0 := by
        rw [show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
        exact germ_eq.mpr (hne.mono fun _ hk => by dsimp only; rw [ite_eq_right hk])
      rw [ite_eq_right heq, hev]; exact eqMod_refl 0
  rw [Approx.hsum_eq sm hu, sumAt hI' hu_pay]
  have hsum_c : germ r2.stage (fun k => ∑' a : A (r1 (r2 k)), if a = x0 (r2 k) then cs k else 0) = c.val := by
    rw [hc_eq]
    exact germ_eq.mpr (Eventually.of_forall fun k =>
      (tsum_eq_single (x0 (r2 k)) (fun b hb => ite_eq_right hb)).trans (ite_eq_left rfl))
  rw [hsum_c]; exact res_val c

theorem hsum_single_le {G : Scale} {I : Obj.{0}} (sm : G.Small I) {f : I → G.R}
    (hf : ∃ u, Approx f u) (hnn : ∀ i, 0 ≤ f i) (i0 : I) :
    f i0 ≤ hsum f := by
  rw [← hsum_ite_eq sm i0 (f i0)]
  have hite : ∃ u, Approx (fun i : I => if i = i0 then f i0 else 0) u := by
    obtain ⟨j, A, hI⟩ := obj_single_tok I
    obtain ⟨r1, x0, hx0⟩ := exists_pay ((tok_payload i0).trans hI)
    obtain ⟨r2, cs, hcs⟩ := exists_pay ((tok_payload (I := fixed ℝ) (f i0).val).trans (fixedTok ℝ r1.stage))
    let hI' := atStage (atStage hI r1) r2
    let u : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r2.stage))
      (fun k a => if a = x0 (r2 k) then cs k else 0)
    have hu_pay : payload u = pay r2.stage (fun k a => if a = x0 (r2 k) then cs k else 0) := payPack _ _
    have hc_eq : (f i0).val = germ r2.stage cs := fixedPay (x := (show fixed ℝ from (f i0).val)) hcs.symm
    refine ⟨u, fun i => ?_⟩
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu_pay q) his.symm)
    have ec := reindexGerm hc_eq q
    rw [e1]
    dsimp only
    by_cases heq : i = i0
    · subst heq
      have hsame := pay_eq.mp (his.trans (payAt (payAt hx0.symm r2) q))
      rw [ite_eq_left rfl, show germ q.stage _ = (f i).val from by
        rw [ec]; exact germ_eq.mpr (hsame.mono fun _ hk => by dsimp only; rw [ite_eq_left hk])]
      exact eqMod_refl _
    · have hne : ∀ᶠ k in base q.stage, is k ≠ x0 (r2 (q k)) := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
          (Eventually.of_forall fun k => Classical.em (is k = x0 (r2 (q k))))
        exact hor.resolve_left fun h => heq (payload_inj (his.symm.trans ((pay_eq.mpr h).trans (payAt (payAt hx0.symm r2) q).symm)))
      rw [ite_eq_right heq, show germ q.stage _ = 0 from by
        rw [show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
        exact germ_eq.mpr (hne.mono fun _ hk => by dsimp only; rw [ite_eq_right hk])]
      exact eqMod_refl 0
  exact hsum_le sm hite hf fun i => by
    split_ifs with h
    · rw [h]
    · exact hnn i

theorem hsum_hFin_step' {G : Scale} {n : Hy ℕ} (hn : G.Mod (hnatToReal n))
    {f : HFin (n + 1) → G.R} (hf : ∃ u, Approx f u) :
    hsum (I := HFin n) (fun i => f (hFinSucc i) - f (hFinCast i)) = f (hFinLast n) - f (hFinZero n) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨j, ns, hne⟩ := hy_single_germ n
  have hn1 : n + 1 = germ j (fun k => ns k + 1) := hy_add_one_germ hne
  obtain ⟨r, fs, efs⟩ := exists_pay ((tok_payload u).trans (arrTok (fin_token hn1) (fixedTok ℝ j)))
  have hnr : n = germ r.stage (fun k => ns (r k)) := reindexNat hne.symm r
  have hn1r : n + 1 = germ r.stage (fun k => ns (r k) + 1) := reindexNat hn1 r
  let g : Hy ℕ → G.R := fun k => if h : k < n + 1 then f (hFin_of_lt h).choose else 0
  let ug : Arr (fixed ℕ) (fixed ℝ) := pack (arrTok (fixedTok ℕ r.stage) (fixedTok ℝ r.stage))
    (fun s k => if hk : k < ns (r s) + 1 then fs s ⟨k, hk⟩ else 0)
  have hug_pay : payload ug = pay r.stage (fun s k => if hk : k < ns (r s) + 1 then fs s ⟨k, hk⟩ else 0) :=
    payPack _ _
  have hg_at (x : HFin (n + 1)) : g (hval x) = f x := by
    dsimp only [g]; rw [dite_eq_left (hFin_val_lt x)]
    congr 1; exact hFin_val_inj (hFin_of_lt (hFin_val_lt x)).choose_spec
  have hug : ∀ k : Hy ℕ, k ≤ n → G.EqMod (ieval ug k) (g k).val := by
    intro k hk
    have hlt : k < n + 1 := hk.trans_lt (nat_lt_succ n)
    obtain ⟨x, hx⟩ := hFin_of_lt hlt
    have hgx : g k = f x := by rw [← hx]; exact hg_at x
    rw [hgx]
    obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload x).trans (fin_token hn1r))
    have hkv : k = germ q.stage (fun s => (xs s).val) := hx.symm.trans (valPay (reindexNat hn1r q) hxs.symm)
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hug_pay q) (payFixed k hkv))
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt efs.symm q) hxs.symm)
    have hev : (ieval ug k : Hy ℝ) = ieval u x := by
      rw [e1, e2]; exact germ_eq.mpr (Eventually.of_forall fun s => by
        dsimp only
        split_ifs with h
        · rfl
        · exact (h (xs s).isLt).elim)
    rw [hev]; exact hu x
  have htel := hsum_hFin_step hn (f := g) hug
  have h0 : g 0 = f (hFinZero n) := (congrArg g (hFinZero_val n).symm).trans (hg_at (hFinZero n))
  have hn_last : g n = f (hFinLast n) := (congrArg g (hFinLast_val n).symm).trans (hg_at (hFinLast n))
  rw [h0, hn_last] at htel
  rw [← htel]
  congr 1; funext i
  rw [← hFinSucc_val i, ← hFinCast_val i, hg_at (hFinSucc i), hg_at (hFinCast i)]

theorem hsum_hFin_init {G : Scale} {N r : Hy ℕ} (hN : G.Mod (hnatToReal N)) (hr : G.Mod (hnatToReal r))
    (emb : Arr (HFin r) (HFin N)) (hemb : ∀ i, hval (ieval emb i) = hval i)
    {f : HFin N → G.R} (hf : ∃ u, Approx f u) :
    hsum (I := HFin r) (fun i => f (ieval emb i)) =
      hsum (I := HFin N) (fun k => if hval k < r then f k else 0) := by
  have smR : G.Small (HFin r) := ⟨(finite_fin r).out, by
    change G.Mod (hnatToReal (hcard (HFin r))); rw [card_fin]; exact hr⟩
  have smN : G.Small (HFin N) := ⟨(finite_fin N).out, by
    change G.Mod (hnatToReal (hcard (HFin N))); rw [card_fin]; exact hN⟩
  obtain ⟨u, hu⟩ := hf
  obtain ⟨j0, fr, fN, hfr, hfN⟩ := hy_pair_germ r N
  obtain ⟨r1, es, hes⟩ := exists_pay ((tok_payload emb).trans (arrTok (fin_token hfr.symm) (fin_token hfN.symm)))
  obtain ⟨r2, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok (atStage (fin_token hfN.symm) r1) (fixedTok ℝ r1.stage)))
  let fr' := fun s => fr (r1 (r2 s))
  let fN' := fun s => fN (r1 (r2 s))
  have hfr' : r = germ r2.stage fr' := reindexNat (reindexNat hfr.symm r1) r2
  have hfN' : N = germ r2.stage fN' := reindexNat (reindexNat hfN.symm r1) r2
  let es' := fun s => es (r2 s)
  have hemb_ev : ∀ᶠ s in base r2.stage, ∀ i : Fin (fr' s), (es' s i).val = i.val := by
    by_contra hnot
    have hbad : ∀ᶠ s in base r2.stage, ∃ i : Fin (fr' s), (es' s i).val ≠ i.val := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
        (Eventually.of_forall fun s => Classical.em (∀ i : Fin (fr' s), (es' s i).val = i.val))
      exact (hor.resolve_left hnot).mono fun s hs => by push Not at hs; exact hs
    obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
    let i0 : HFin r := pack (atStage (fin_token hfr') q) (fun s => (hq s).choose)
    have hi0_pay : payload i0 = pay q.stage (fun s => (hq s).choose) := payPack _ _
    have h1 := hemb i0
    have hev := evalPay (atStage (fin_token hfN') q) (payAt (payAt hes.symm r2) q) hi0_pay
    rw [valPay (reindexNat hfN' q) hev, valPay (reindexNat hfr' q) hi0_pay] at h1
    obtain ⟨s, hs⟩ := (germ_eq.mp h1).exists
    exact (hq s).choose_spec hs
  let uL : Arr (HFin r) (fixed ℝ) := pack (arrTok (fin_token hfr') (fixedTok ℝ r2.stage))
    (fun s i => us s (es' s i))
  have huL_pay : payload uL = pay r2.stage (fun s i => us s (es' s i)) := payPack _ _
  let uR : Arr (HFin N) (fixed ℝ) := pack (arrTok (fin_token hfN') (fixedTok ℝ r2.stage))
    (fun s k => if k.val < fr' s then us s k else 0)
  have huR_pay : payload uR = pay r2.stage (fun s k => if k.val < fr' s then us s k else 0) := payPack _ _
  have huL : Approx (fun i => f (ieval emb i)) uL := fun i => by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hfr'))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt huL_pay q) his.symm)
    have e2 := evalPay (atStage (fin_token hfN') q) (payAt (payAt hes.symm r2) q) his.symm
    have e3 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) e2)
    rw [e1, ← e3]; exact hu (ieval emb i)
  have huR : Approx (fun k => if hval k < r then f k else 0) uR := fun k => by
    obtain ⟨q, ks, hks⟩ := exists_pay ((tok_payload k).trans (fin_token hfN'))
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt huR_pay q) hks.symm)
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) hks.symm)
    have hkv := valPay (reindexNat hfN' q) hks.symm
    rw [e1]
    dsimp only
    by_cases hlt : hval k < r
    · have hlt' : ∀ᶠ s in base q.stage, (ks s).val < fr' (q s) := by
        rw [hkv, reindexNat hfr' q] at hlt; exact (hyPred₂_iff (· < ·)).mp hlt
      rw [ite_eq_left hlt, show germ q.stage _ = ieval u k from by
        rw [e2]; exact germ_eq.mpr (hlt'.mono fun _ hk => by dsimp only; rw [ite_eq_left hk])]
      exact hu k
    · have hge' : ∀ᶠ s in base q.stage, ¬ (ks s).val < fr' (q s) := by
        have hge : r ≤ hval k := not_lt.mp hlt
        rw [hkv, reindexNat hfr' q] at hge; exact ((hyPred₂_iff (· ≤ ·)).mp hge).mono fun _ hk => not_lt.mpr hk
      rw [ite_eq_right hlt, show germ q.stage _ = 0 from by
        rw [show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
        exact germ_eq.mpr (hge'.mono fun _ hk => by dsimp only; rw [ite_eq_right hk])]
      exact eqMod_refl 0
  rw [Approx.hsum_eq smR huL, Approx.hsum_eq smN huR]
  congr 1
  rw [sumAt (fin_token hfr') huL_pay, sumAt (fin_token hfN') huR_pay]
  apply germ_eq.mpr
  filter_upwards [hemb_ev] with s hs
  simp only [tsum_fintype]
  have hle : fr' s ≤ fN' s := by
    rcases Nat.eq_zero_or_pos (fr' s) with h0 | hpos
    · omega
    · have h1 := (es' s ⟨fr' s - 1, Nat.sub_lt hpos Nat.one_pos⟩).isLt
      have h2 := hs ⟨fr' s - 1, Nat.sub_lt hpos Nat.one_pos⟩
      dsimp only [fr', fN'] at h1 h2 ⊢
      omega
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => es' s i) (fun i _ => ?_) (fun a _ b _ h => ?_) (fun b hb => ?_) (fun i _ => rfl)
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hs i]; exact i.isLt⟩
  · apply Fin.ext; rw [← hs a, ← hs b, h]
  · rw [Finset.mem_filter] at hb
    refine ⟨⟨b.val, hb.2⟩, Finset.mem_univ _, Fin.ext (hs ⟨b.val, hb.2⟩)⟩

theorem hsum_hFin_prefix {G : Scale} {N r : Hy ℕ} (hN : G.Mod (hnatToReal N)) (hr : G.Mod (hnatToReal r))
    (emb : Arr (HFin r) (HFin N)) (hemb : ∀ i, hval (ieval emb i) = hval i)
    {f : HFin N → G.R} (hf : ∃ u, Approx f u) :
    hsum (I := HFin r) (fun i => f (ieval emb i)) =
      hsum (I := HFin N) (fun k => if hval k < r then f k else 0) :=
  hsum_hFin_init hN hr emb hemb hf

theorem hsum_reindex {G : Scale} {I J : Obj.{0}} (smI : G.Small I) (smJ : G.Small J)
    (e : Arr I J) (hbij : Function.Bijective (ieval e))
    {f : J → G.R} (hf : ∃ u, Approx f u) {g : I → G.R} (hfg : ∀ i, f (ieval e i) = g i) :
    hsum f = hsum g := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨j0, A, B, hI, hJ⟩ := obj_pair_tok I J
  obtain ⟨r1, es, hes⟩ := exists_pay ((tok_payload e).trans (arrTok hI hJ))
  obtain ⟨r2, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok (atStage hJ r1) (fixedTok ℝ r1.stage)))
  let hI' := atStage (atStage hI r1) r2
  let hJ' := atStage (atStage hJ r1) r2
  let es' := fun s => es (r2 s)
  have hbij_ev : ∀ᶠ s in base r2.stage, Function.Bijective (es' s) := by
    have hinj : ∀ᶠ s in base r2.stage, Function.Injective (es' s) := by
      by_contra hnot
      have hbad : ∀ᶠ s in base r2.stage, ∃ x y, es' s x = es' s y ∧ x ≠ y := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
          (Eventually.of_forall fun s => Classical.em (Function.Injective (es' s)))
        exact (hor.resolve_left hnot).mono fun s hs => by unfold Function.Injective at hs; push Not at hs; exact hs
      obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
      let x := pack (atStage hI' q) (fun s => (hq s).choose)
      let y := pack (atStage hI' q) (fun s => (hq s).choose_spec.choose)
      have hx_pay : payload x = pay q.stage (fun s => (hq s).choose) := payPack _ _
      have hy_pay : payload y = pay q.stage (fun s => (hq s).choose_spec.choose) := payPack _ _
      have heq : ieval e x = ieval e y := payload_inj (
        (evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) hx_pay).trans
        ((pay_eq.mpr (Eventually.of_forall fun s => (hq s).choose_spec.choose_spec.1)).trans
          (evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) hy_pay).symm))
      have hne : x ≠ y := fun h => by
        obtain ⟨s, hs⟩ := (pay_eq.mp (hx_pay.symm.trans ((congrArg payload h).trans hy_pay))).exists
        exact (hq s).choose_spec.choose_spec.2 hs
      exact hne (hbij.1 heq)
    have hsurj : ∀ᶠ s in base r2.stage, Function.Surjective (es' s) := by
      by_contra hnot
      have hbad : ∀ᶠ s in base r2.stage, ∃ y, ∀ x, es' s x ≠ y := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
          (Eventually.of_forall fun s => Classical.em (Function.Surjective (es' s)))
        exact (hor.resolve_left hnot).mono fun s hs => by unfold Function.Surjective at hs; push Not at hs; exact hs
      obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
      let y0 := pack (atStage hJ' q) (fun s => (hq s).choose)
      have hy0_pay : payload y0 = pay q.stage (fun s => (hq s).choose) := payPack _ _
      obtain ⟨x, hx⟩ := hbij.2 y0
      obtain ⟨q2, xs, hxs⟩ := exists_pay ((tok_payload x).trans (atStage hI' q))
      have ex := evalPay (atStage (atStage hJ' q) q2) (payAt (payAt (payAt hes.symm r2) q) q2) hxs.symm
      obtain ⟨s, hs⟩ := (pay_eq.mp (ex.symm.trans ((congrArg payload hx).trans (payAt hy0_pay q2)))).exists
      exact (hq (q2 s)).choose_spec (xs s) hs
    exact hinj.and hsurj
  let w : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r2.stage)) (fun s x => us s (es' s x))
  have hw_pay : payload w = pay r2.stage (fun s x => us s (es' s x)) := payPack _ _
  have hw : Approx g w := fun i => by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) his.symm)
    have e2 := evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) his.symm
    have e3 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) e2)
    rw [e1, ← e3, ← hfg i]; exact hu (ieval e i)
  rw [Approx.hsum_eq smJ hu, Approx.hsum_eq smI hw]
  congr 1
  rw [sumAt hJ' hus.symm, sumAt hI' hw_pay]
  apply germ_eq.mpr
  filter_upwards [hbij_ev] with s hbs
  exact (Equiv.tsum_eq (Equiv.ofBijective (es' s) hbs) (us s)).symm

theorem hsum_prod {G : Scale} {I J : Obj.{0}} (smI : G.Small I) (smJ : G.Small J)
    {f : ProdObj I J → G.R} (hf : ∃ u, Approx f u) :
    hsum (I := I) (fun i => hsum (I := J) (fun j => f (zip i j))) = hsum f := by
  haveI : HFinite I := ⟨smI.1⟩
  haveI : HFinite J := ⟨smJ.1⟩
  obtain ⟨u, hu⟩ := hf
  obtain ⟨j0, A, B, hI, hJ⟩ := obj_pair_tok I J
  have hp := prodTok hI hJ
  let l0 : Arr (ProdObj I J) I := pack (arrTok hp hI) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj I J) J := pack (arrTok hp hJ) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay j0 (fun k => @Prod.fst (A k) (B k)) := payPack _ _
  have hr0 : payload r0 = pay j0 (fun k => @Prod.snd (A k) (B k)) := payPack _ _
  have huniq : ∀ x y : ProdObj I J, ieval l0 x = ieval l0 y → ieval r0 x = ieval r0 y → x = y := by
    intro x y hx hy
    obtain ⟨a, xs, hxs⟩ := exists_pay ((tok_payload x).trans hp)
    obtain ⟨b, ys, hys⟩ := exists_pay ((tok_payload y).trans (atStage hp a))
    have tx := payAt (x := x) hxs.symm b
    have el := pay_eq.mp ((evalPay (atStage (atStage hI a) b) (payAt (payAt hl0 a) b) tx).symm.trans
      ((congrArg payload hx).trans (evalPay (atStage (atStage hI a) b) (payAt (payAt hl0 a) b) hys.symm)))
    have er := pay_eq.mp ((evalPay (atStage (atStage hJ a) b) (payAt (payAt hr0 a) b) tx).symm.trans
      ((congrArg payload hy).trans (evalPay (atStage (atStage hJ a) b) (payAt (payAt hr0 a) b) hys.symm)))
    exact payload_inj (tx.trans ((pay_eq.mpr ((el.and er).mono fun _ hk => Prod.ext hk.1 hk.2)).trans hys))
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  have hinj : Function.Injective (ieval φ) := by
    intro x y hxy
    have h1 : ieval l0 x = ieval l0 y := by
      have := congrArg left hxy; rwa [← congrFun hφ x, ← congrFun hφ y, left_zip, left_zip] at this
    have h2 : ieval r0 x = ieval r0 y := by
      have := congrArg right hxy; rwa [← congrFun hφ x, ← congrFun hφ y, right_zip, right_zip] at this
    exact huniq x y h1 h2
  have hbij : Function.Bijective (ieval φ) := ⟨hinj, internal_surjective_of_injective φ hinj⟩
  let u' : Arr (ProdObj I J) (fixed ℝ) := icomp u φ
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u').trans (arrTok hp (fixedTok ℝ j0)))
  let hI' := atStage hI r; let hJ' := atStage hJ r
  let uI : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r.stage)) (fun s a => ∑' b, us s (a, b))
  have huI_pay : payload uI = pay r.stage (fun s a => ∑' b, us s (a, b)) := payPack _ _
  have huI : Approx (fun i => hsum (I := J) (fun j => f (zip i j))) uI := fun i => by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    let ui : Arr J (fixed ℝ) := pack (arrTok (atStage hJ' q) (fixedTok ℝ q.stage)) (fun s b => us (q s) (is s, b))
    have hui_pay : payload ui = pay q.stage (fun s b => us (q s) (is s, b)) := payPack _ _
    have hui : Approx (fun j => f (zip i j)) ui := fun j => by
      obtain ⟨q2, js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage hJ' q))
      have e1 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt hui_pay q2) hjs.symm)
      let p0 : ProdObj I J := pack (prodTok (atStage (atStage hI' q) q2) (atStage (atStage hJ' q) q2))
        (fun s => (is (q2 s), js s))
      have hp0_pay : payload p0 = pay q2.stage (fun s => (is (q2 s), js s)) := payPack _ _
      have hl_p0 : ieval l0 p0 = i := payload_inj (
        (evalPay (atStage (atStage hI' q) q2) (payAt (payAt (payAt hl0 r) q) q2) hp0_pay).trans (payAt his.symm q2).symm)
      have hr_p0 : ieval r0 p0 = j := payload_inj (
        (evalPay (atStage (atStage hJ' q) q2) (payAt (payAt (payAt hr0 r) q) q2) hp0_pay).trans hjs)
      have hphi_p0 : ieval φ p0 = zip i j := by rw [← congrFun hφ p0, hl_p0, hr_p0]
      have e2 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt (payAt hus.symm q) q2) hp0_pay)
      rw [e1, ← e2, compEval, hphi_p0]; exact hu (zip i j)
    dsimp only
    rw [Approx.hsum_eq smJ hui]
    have hev : (ieval uI i : Hy ℝ) = sumInternal ui := by
      rw [fixedPay (evalPay (fixedTok ℝ q.stage) (payAt huI_pay q) his.symm), sumAt (atStage hJ' q) hui_pay]
    rw [hev]
    exact res_approx (Approx.sum_mod smJ hui)
  have smIJ : G.Small (ProdObj I J) := ⟨(finite_prod (I := I) (J := J)).out, by
    change G.Mod (hnatToReal (hcard (ProdObj I J)))
    rw [card_prod, real_mul_nat]; exact mod_mul smI.2 smJ.2⟩
  have hu' : Approx (fun p => f (ieval φ p)) u' := fun p => by rw [compEval]; exact hu (ieval φ p)
  rw [hsum_reindex smIJ smIJ φ hbij ⟨u, hu⟩ (fun _ => rfl)]
  rw [Approx.hsum_eq smI huI, Approx.hsum_eq smIJ hu']
  congr 1
  rw [sumAt hI' huI_pay, sumAt (prodTok hI' hJ') hus.symm]
  apply germ_eq.mpr
  filter_upwards [(finiteAt hI').mp smI.1, (finiteAt hJ').mp smJ.1] with s hfi hfj
  let _ := Fintype.ofFinite (A (r s))
  let _ := Fintype.ofFinite (B (r s))
  simp only [tsum_fintype, Fintype.sum_prod_type]

theorem hsum_inj_le {G : Scale} {I J : Obj.{0}} (smI : G.Small I) (smJ : G.Small J)
    (e : Arr I J) (hinj : Function.Injective (ieval e))
    {f : J → G.R} (hf : ∃ u, Approx f u) (hnn : ∀ j, 0 ≤ f j) :
    hsum (I := I) (fun i => f (ieval e i)) ≤ hsum f := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨j0, A, B, hI, hJ⟩ := obj_pair_tok I J
  obtain ⟨r1, es, hes⟩ := exists_pay ((tok_payload e).trans (arrTok hI hJ))
  obtain ⟨r2, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok (atStage hJ r1) (fixedTok ℝ r1.stage)))
  let hI' := atStage (atStage hI r1) r2
  let hJ' := atStage (atStage hJ r1) r2
  let es' := fun s => es (r2 s)
  have hinj_ev : ∀ᶠ s in base r2.stage, Function.Injective (es' s) := by
    by_contra hnot
    have hbad : ∀ᶠ s in base r2.stage, ∃ x y, es' s x = es' s y ∧ x ≠ y := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp
        (Eventually.of_forall fun s => Classical.em (Function.Injective (es' s)))
      exact (hor.resolve_left hnot).mono fun s hs => by unfold Function.Injective at hs; push Not at hs; exact hs
    obtain ⟨q, _, hq⟩ := reindex_of_eventually hbad
    let x := pack (atStage hI' q) (fun s => (hq s).choose)
    let y := pack (atStage hI' q) (fun s => (hq s).choose_spec.choose)
    have hx_pay : payload x = pay q.stage (fun s => (hq s).choose) := payPack _ _
    have hy_pay : payload y = pay q.stage (fun s => (hq s).choose_spec.choose) := payPack _ _
    have heq : ieval e x = ieval e y := payload_inj (
      (evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) hx_pay).trans
      ((pay_eq.mpr (Eventually.of_forall fun s => (hq s).choose_spec.choose_spec.1)).trans
        (evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) hy_pay).symm))
    have hne : x ≠ y := fun h => by
      obtain ⟨s, hs⟩ := (pay_eq.mp (hx_pay.symm.trans ((congrArg payload h).trans hy_pay))).exists
      exact (hq s).choose_spec.choose_spec.2 hs
    exact hne (hinj heq)
  let g : J → G.R := fun j => if ∃ i, ieval e i = j then f j else 0
  let ug : Arr J (fixed ℝ) := pack (arrTok hJ' (fixedTok ℝ r2.stage))
    (fun s b => if ∃ a, es' s a = b then us s b else 0)
  have hug_pay : payload ug = pay r2.stage (fun s b => if ∃ a, es' s a = b then us s b else 0) := payPack _ _
  have hug : Approx g ug := fun j => by
    obtain ⟨q, js, hjs⟩ := exists_pay ((tok_payload j).trans hJ')
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hug_pay q) hjs.symm)
    have e2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) hjs.symm)
    rw [e1]
    by_cases hex : ∃ i, ieval e i = j
    · obtain ⟨i, rfl⟩ := hex
      obtain ⟨q2, is, his⟩ := exists_pay ((tok_payload i).trans (atStage hI' q))
      have hev := evalPay (atStage (atStage hJ' q) q2) (payAt (payAt (payAt hes.symm r2) q) q2) his.symm
      have hsame := pay_eq.mp (hev.symm.trans (payAt hjs.symm q2))
      have hex_ev : ∀ᶠ s in base q2.stage, ∃ a, es' (q (q2 s)) a = js (q2 s) :=
        hsame.mono fun s hs => ⟨is s, hs⟩
      have heq_g : germ q.stage (fun s => if ∃ a, es' (q s) a = js s then us (q s) (js s) else 0) =
          ieval u (ieval e i) := by
        have hL := reindexGerm (rfl : germ q.stage (fun s => if ∃ a, es' (q s) a = js s then us (q s) (js s) else 0) = _) q2
        have hR := reindexGerm e2 q2
        rw [hL, hR]
        exact germ_eq.mpr (hex_ev.mono fun _ hk => by dsimp only; rw [ite_eq_left hk])
      rw [show g (ieval e i) = f (ieval e i) from if_pos ⟨i, rfl⟩, heq_g]; exact hu (ieval e i)
    · have hno_ev : ∀ᶠ s in base q.stage, ¬ ∃ a, es' (q s) a = js s := by
        have hor := (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
          (Eventually.of_forall fun s => Classical.em (∃ a, es' (q s) a = js s))
        exact hor.resolve_left fun h => by
          obtain ⟨q2, _, hq2⟩ := reindex_of_eventually h
          let i0 := pack (atStage (atStage hI' q) q2) (fun s => (hq2 s).choose)
          have hi0_pay : payload i0 = pay q2.stage (fun s => (hq2 s).choose) := payPack _ _
          have heq : ieval e i0 = j := payload_inj (
            (evalPay (atStage (atStage hJ' q) q2) (payAt (payAt (payAt hes.symm r2) q) q2) hi0_pay).trans
            ((pay_eq.mpr (Eventually.of_forall fun s => (hq2 s).choose_spec)).trans (payAt hjs.symm q2).symm))
          exact hex ⟨i0, heq⟩
      rw [show g j = 0 from if_neg hex, show germ q.stage _ = 0 from by
        rw [show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
        exact germ_eq.mpr (hno_ev.mono fun _ hk => if_neg hk)]
      exact eqMod_refl 0
  have hle_gf : hsum g ≤ hsum f :=
    hsum_le smJ ⟨ug, hug⟩ ⟨u, hu⟩ fun j => by
      dsimp only [g]
      split_ifs
      · exact le_rfl
      · exact hnn j
  let w : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r2.stage)) (fun s x => us s (es' s x))
  have hw_pay : payload w = pay r2.stage (fun s x => us s (es' s x)) := payPack _ _
  have hw : Approx (fun i => f (ieval e i)) w := fun i => by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
    have e1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) his.symm)
    have e2 := evalPay (atStage hJ' q) (payAt (payAt hes.symm r2) q) his.symm
    have e3 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hus.symm q) e2)
    rw [e1, ← e3]; exact hu (ieval e i)
  have heq_ig : hsum (I := I) (fun i => f (ieval e i)) = hsum g := by
    rw [Approx.hsum_eq smI hw, Approx.hsum_eq smJ hug]; congr 1
    rw [sumAt hI' hw_pay, sumAt hJ' hug_pay]
    apply germ_eq.mpr
    filter_upwards [hinj_ev, (finiteAt hI').mp smI.1, (finiteAt hJ').mp smJ.1] with s hsi hfi hfj
    let _ := Fintype.ofFinite (A (r1 (r2 s)))
    let _ := Fintype.ofFinite (B (r1 (r2 s)))
    simp only [tsum_fintype]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (es' s))) (fun b _ hb => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hb
      exact if_neg hb)]
    rw [Finset.sum_image (fun a1 _ a2 _ h => hsi h)]
    exact Finset.sum_congr rfl fun a _ => (if_pos ⟨a, rfl⟩).symm
  rw [heq_ig]; exact hle_gf

/-! ## 5. General `Approx` combinators (`add`, `sub`, `mul`, `neg`, `ite`, `comp`, `hsum`) -/

section ApproxCombinators
variable {G : Scale}

theorem approx_add {I : Obj.{0}} {f g : I → G.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    ∃ w, Approx (fun i => f i + g i) w := by
  obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨u, rfl⟩ ⟨v, rfl⟩
  refine ⟨w, fun i => ?_⟩
  change G.Tiny (ieval w i - ((f i).val + (g i).val))
  rw [← congrFun hw i]
  change G.Tiny ((ieval u i : Hy ℝ) + ieval v i - ((f i).val + (g i).val))
  rw [show (ieval u i : Hy ℝ) + ieval v i - ((f i).val + (g i).val) =
    (ieval u i - (f i).val) + (ieval v i - (g i).val) by ring]
  exact tiny_add (hu i) (hv i)

theorem approx_sub {I : Obj.{0}} {f g : I → G.R}
    (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    ∃ w, Approx (fun i => f i - g i) w := by
  obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨u, rfl⟩ ⟨v, rfl⟩
  refine ⟨w, fun i => ?_⟩
  change G.Tiny (ieval w i - ((f i).val - (g i).val))
  rw [← congrFun hw i]
  change G.Tiny ((ieval u i : Hy ℝ) - ieval v i - ((f i).val - (g i).val))
  rw [show (ieval u i : Hy ℝ) - ieval v i - ((f i).val - (g i).val) =
    (ieval u i - (f i).val) + -(ieval v i - (g i).val) by ring]
  exact tiny_add (hu i) (tiny_neg (hv i))

theorem approx_mul {I : Obj.{0}} (c : G.R) {f : I → G.R} (hf : ∃ u, Approx f u) :
    ∃ w, Approx (fun i => c * f i) w := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x * y)
    (internalConst I (B := fixed ℝ) c.val) ⟨u, rfl⟩
  refine ⟨w, fun i => ?_⟩
  change G.Tiny (ieval w i - c.val * (f i).val)
  rw [← congrFun hw i]
  change G.Tiny (c.val * ieval u i - c.val * (f i).val)
  rw [← mul_sub, mul_comm]
  exact tiny_mul_mod (hu i) (mod_mem c.property)

theorem approx_neg {I : Obj.{0}} {f : I → G.R} (hf : ∃ u, Approx f u) :
    ∃ w, Approx (fun i => -f i) w := by
  simpa only [neg_one_mul] using approx_mul (-1 : G.R) hf

theorem approx_comp {I J : Obj.{0}} {f : J → G.R} (hf : ∃ u, Approx f u)
    {e : I → J} (he : IsInternal (A := I) e) :
    ∃ w, Approx (fun i => f (e i)) w := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ he
  exact ⟨w, fun i => by rw [← congrFun hw i]; exact hu (e i)⟩

private theorem truth_germ {j : Stage} {P : Sample → Prop} :
    Truth (germ j P) ↔ ∀ᶠ s in base j, P s := by
  have h1 : Truth (germ j P) ↔ germ j P = germ j (fun _ => True) := by
    unfold Truth
    rw [germ_const j True]
    constructor
    · intro h
      apply (germEquiv Prop).injective
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val (congrArg (germEquiv Prop) h)
  rw [h1, germ_eq]
  exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩

theorem approx_ite {I : Obj.{0}} {p : I → Prop}
    (hp : ∃ q : Arr I (fixed Prop), ∀ i, Truth (ieval q i) ↔ p i)
    {f g : I → G.R} (hf : ∃ u, Approx f u) (hg : ∃ v, Approx g v) :
    ∃ w, Approx (fun i => if p i then f i else g i) w := by
  obtain ⟨q, hq⟩ := hp; obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨r1, qs, hqs⟩ := exists_pay ((tok_payload q).trans (arrTok hI (fixedTok Prop j0)))
  obtain ⟨r2, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok (atStage hI r1) (fixedTok ℝ r1.stage)))
  obtain ⟨r3, vs, hvs⟩ := exists_pay ((tok_payload v).trans (arrTok (atStage (atStage hI r1) r2) (fixedTok ℝ r2.stage)))
  let hI' := atStage (atStage (atStage hI r1) r2) r3
  let w : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r3.stage))
    (fun s a => if qs (r2 (r3 s)) a then us (r3 s) a else vs s a)
  have hw_pay : payload w = pay r3.stage (fun s a => if qs (r2 (r3 s)) a then us (r3 s) a else vs s a) :=
    payPack _ _
  refine ⟨w, fun i => ?_⟩
  obtain ⟨t, is, his⟩ := exists_pay ((tok_payload i).trans hI')
  have e1 := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt hw_pay t) his.symm)
  have eqp := fixedPay (evalPay (fixedTok Prop t.stage) (payAt (payAt (payAt hqs.symm r2) r3) t) his.symm)
  have eu := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt (payAt hus.symm r3) t) his.symm)
  have ev := fixedPay (evalPay (fixedTok ℝ t.stage) (payAt hvs.symm t) his.symm)
  rw [e1]
  dsimp only
  by_cases hpi : p i
  · have ht : ∀ᶠ s in base t.stage, qs (r2 (r3 (t s))) (is s) := by
      have h1 := (hq i).mpr hpi; rw [eqp] at h1; exact truth_germ.mp h1
    rw [ite_eq_left hpi, show germ t.stage _ = ieval u i from by
      rw [eu]; exact germ_eq.mpr (ht.mono fun _ hk => by dsimp only; rw [ite_eq_left hk])]
    exact hu i
  · have hnt : ∀ᶠ s in base t.stage, ¬ qs (r2 (r3 (t s))) (is s) := by
      have hor := (Ultrafilter.eventually_or (f := uf.map (trim t.stage))).mp
        (Eventually.of_forall fun s => Classical.em (qs (r2 (r3 (t s))) (is s)))
      exact hor.resolve_left fun h => hpi ((hq i).mp (by rw [eqp]; exact truth_germ.mpr h))
    rw [ite_eq_right hpi, show germ t.stage _ = ieval v i from by
      rw [ev]; exact germ_eq.mpr (hnt.mono fun _ hk => by dsimp only; rw [ite_eq_right hk])]
    exact hv i

theorem approx_hsum {I J : Obj.{0}} (smJ : G.Small J) {f : ProdObj I J → G.R}
    (hf : ∃ u, Approx f u) :
    ∃ w, Approx (fun i : I => hsum (I := J) (fun j => f (zip i j))) w := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨j0, A, B, hI, hJ⟩ := obj_pair_tok I J
  have hp := prodTok hI hJ
  let l0 : Arr (ProdObj I J) I := pack (arrTok hp hI) (fun _ => Prod.fst)
  let r0 : Arr (ProdObj I J) J := pack (arrTok hp hJ) (fun _ => Prod.snd)
  have hl0 : payload l0 = pay j0 (fun k => @Prod.fst (A k) (B k)) := payPack _ _
  have hr0 : payload r0 = pay j0 (fun k => @Prod.snd (A k) (B k)) := payPack _ _
  obtain ⟨φ, hφ⟩ := in_zip (internal_eval l0) (internal_eval r0)
  let u' : Arr (ProdObj I J) (fixed ℝ) := icomp u φ
  obtain ⟨r, us, hus⟩ := exists_pay ((tok_payload u').trans (arrTok hp (fixedTok ℝ j0)))
  let hI' := atStage hI r; let hJ' := atStage hJ r
  let w : Arr I (fixed ℝ) := pack (arrTok hI' (fixedTok ℝ r.stage)) (fun s a => ∑' b, us s (a, b))
  have hw_pay : payload w = pay r.stage (fun s a => ∑' b, us s (a, b)) := payPack _ _
  refine ⟨w, fun i => ?_⟩
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hI')
  let ui : Arr J (fixed ℝ) := pack (arrTok (atStage hJ' q) (fixedTok ℝ q.stage)) (fun s b => us (q s) (is s, b))
  have hui_pay : payload ui = pay q.stage (fun s b => us (q s) (is s, b)) := payPack _ _
  have hui : Approx (fun j => f (zip i j)) ui := fun j => by
    obtain ⟨q2, js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage hJ' q))
    have e1 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt hui_pay q2) hjs.symm)
    let p0 : ProdObj I J := pack (prodTok (atStage (atStage hI' q) q2) (atStage (atStage hJ' q) q2))
      (fun s => (is (q2 s), js s))
    have hp0_pay : payload p0 = pay q2.stage (fun s => (is (q2 s), js s)) := payPack _ _
    have hl_p0 : ieval l0 p0 = i := payload_inj (
      (evalPay (atStage (atStage hI' q) q2) (payAt (payAt (payAt hl0 r) q) q2) hp0_pay).trans (payAt his.symm q2).symm)
    have hr_p0 : ieval r0 p0 = j := payload_inj (
      (evalPay (atStage (atStage hJ' q) q2) (payAt (payAt (payAt hr0 r) q) q2) hp0_pay).trans hjs)
    have hphi_p0 : ieval φ p0 = zip i j := by rw [← congrFun hφ p0, hl_p0, hr_p0]
    have e2 := fixedPay (evalPay (fixedTok ℝ q2.stage) (payAt (payAt hus.symm q) q2) hp0_pay)
    rw [e1, ← e2, compEval, hphi_p0]; exact hu (zip i j)
  dsimp only
  rw [Approx.hsum_eq smJ hui]
  have hev : (ieval w i : Hy ℝ) = sumInternal ui := by
    rw [fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hw_pay q) his.symm), sumAt (atStage hJ' q) hui_pay]
  rw [hev]
  exact res_approx (Approx.sum_mod smJ hui)

end ApproxCombinators

end HFinTools

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
