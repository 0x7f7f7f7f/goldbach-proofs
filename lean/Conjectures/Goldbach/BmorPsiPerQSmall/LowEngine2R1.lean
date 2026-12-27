import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine1

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

universe u

theorem spreadState_init {w0 w1 d bits : ℕ} (hbits : bits < 2 ^ (w0 * 2 ^ d)) :
    SpreadState w0 w1 d d bits bits := by
  intro i
  rw [Nat.sub_self, pow_zero]
  constructor
  · intro hb
    have hi : i < w0 * 2 ^ d := by
      by_contra! hge
      have := Nat.testBit_lt_two_pow (hbits.trans_le (Nat.pow_le_pow_right (by decide) hge))
      rw [this] at hb; exact Bool.false_ne_true hb
    exact ⟨0, Nat.one_pos, i, hi, by simp, by simpa using hb⟩
  · rintro ⟨q, hq, r, -, rfl, hb⟩
    have hq0 : q = 0 := by omega
    subst hq0; simpa using hb

theorem testBit_spMask {w0 w1 d s q r : ℕ} (hw : w0 ≤ w1) (hs : s < d)
    (hq : q < 2 ^ (d - (s + 1))) (hr : r < w0 * 2 ^ (s + 1)) :
    (spMask w0 w1 d s).testBit (w1 * 2 ^ (s + 1) * q + r) = true ↔ r < w0 * 2 ^ s := by
  unfold spMask
  have hh : Nat.shiftLeft 1 s = 2 ^ s := shiftLeft_one_eq s
  rw [hh]
  change (repK (d - 1 - s) ((1 <<< (w0 * 2 ^ s)) - 1) (w1 * (2 * 2 ^ s))).testBit (w1 * 2 ^ (s + 1) * q + r) = true ↔ _
  rw [Nat.one_shiftLeft, testBit_repK]
  have hper : w1 * (2 * 2 ^ s) = w1 * 2 ^ (s + 1) := by rw [pow_succ]; ring
  have hrlt : r < w1 * 2 ^ (s + 1) := by
    have : w0 * 2 ^ (s + 1) ≤ w1 * 2 ^ (s + 1) := Nat.mul_le_mul_right _ hw
    omega
  rw [hper]
  constructor
  · rintro ⟨t, -, hle, hb⟩
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hb
    have hqt : t = q := by
      have h1 : t ≤ q := by
        by_contra! hgt
        have : w1 * 2 ^ (s + 1) * (q + 1) ≤ w1 * 2 ^ (s + 1) * t := Nat.mul_le_mul_left _ hgt
        rw [Nat.mul_succ] at this; omega
      have h2 : q ≤ t := by
        by_contra! hlt
        have : w1 * 2 ^ (s + 1) * (t + 1) ≤ w1 * 2 ^ (s + 1) * q := Nat.mul_le_mul_left _ hlt
        rw [Nat.mul_succ] at this
        have hws : w0 * 2 ^ s ≤ w1 * 2 ^ (s + 1) := by
          have h1' : w0 * 2 ^ s ≤ w1 * 2 ^ s := Nat.mul_le_mul_right _ hw
          have h2' : w1 * 2 ^ s ≤ w1 * 2 ^ (s + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        omega
      omega
    subst hqt
    simpa only [Nat.add_sub_cancel_left] using hb
  · intro hr'
    refine ⟨q, by simpa only [show d - 1 - s = d - (s + 1) by omega] using hq, Nat.le_add_right _ _, ?_⟩
    rw [Nat.add_sub_cancel_left, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
    exact hr'

theorem spreadState_step {w0 w1 d s bits acc : ℕ} (hw : w0 ≤ w1) (hs : s < d)
    (hacc : SpreadState w0 w1 d (s + 1) bits acc) :
    let m := spMask w0 w1 d s
    let lo := Nat.land acc m
    let hi := Nat.xor acc lo
    SpreadState w0 w1 d s bits (Nat.lor lo (Nat.shiftLeft hi (Nat.mul (Nat.sub w1 w0) (Nat.shiftLeft 1 s)))) := by
  dsimp only
  set m := spMask w0 w1 d s
  set lo := Nat.land acc m
  set hi := Nat.xor acc lo
  set sh := (w1 - w0) * 2 ^ s
  have hsh : Nat.mul (Nat.sub w1 w0) (Nat.shiftLeft 1 s) = sh := by
    change (w1 - w0) * (1 <<< s) = sh; rw [Nat.one_shiftLeft]
  rw [hsh]
  have hlo : ∀ i, lo.testBit i = true ↔
      ∃ q < 2 ^ (d - (s + 1)), ∃ r < w0 * 2 ^ s,
        i = w1 * 2 ^ (s + 1) * q + r ∧ bits.testBit (w0 * 2 ^ (s + 1) * q + r) = true := by
    intro i
    change (acc &&& m).testBit i = true ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, hacc i]
    constructor
    · rintro ⟨⟨q, hq, r, hr, rfl, hb⟩, hm⟩
      rw [testBit_spMask hw hs hq hr] at hm
      exact ⟨q, hq, r, hm, rfl, hb⟩
    · rintro ⟨q, hq, r, hr, rfl, hb⟩
      have hr2 : r < w0 * 2 ^ (s + 1) := by rw [pow_succ]; nlinarith
      refine ⟨⟨q, hq, r, hr2, rfl, hb⟩, (testBit_spMask hw hs hq hr2).mpr hr⟩
  have hhi : ∀ i, hi.testBit i = true ↔
      ∃ q < 2 ^ (d - (s + 1)), ∃ r < w0 * 2 ^ s,
        i = w1 * 2 ^ (s + 1) * q + w0 * 2 ^ s + r ∧
        bits.testBit (w0 * 2 ^ (s + 1) * q + w0 * 2 ^ s + r) = true := by
    intro i
    change (acc ^^^ (acc &&& m)).testBit i = true ↔ _
    rw [Nat.testBit_xor, Nat.testBit_and]
    have hbm : (acc.testBit i ^^ (acc.testBit i && m.testBit i)) = true ↔
        acc.testBit i = true ∧ m.testBit i = false := by
      cases acc.testBit i <;> cases m.testBit i <;> decide
    rw [hbm, hacc i, Bool.eq_false_iff]
    constructor
    · rintro ⟨⟨q, hq, r, hr, rfl, hb⟩, hm⟩
      dsimp only [m] at hm
      rw [ne_eq, testBit_spMask hw hs hq hr] at hm
      have hr' : r - w0 * 2 ^ s < w0 * 2 ^ s := by
        have : w0 * 2 ^ (s + 1) = w0 * 2 ^ s + w0 * 2 ^ s := by rw [pow_succ]; ring
        omega
      refine ⟨q, hq, r - w0 * 2 ^ s, hr', by omega, ?_⟩
      simpa only [show w0 * 2 ^ (s + 1) * q + w0 * 2 ^ s + (r - w0 * 2 ^ s) = w0 * 2 ^ (s + 1) * q + r by omega] using hb
    · rintro ⟨q, hq, r, hr, rfl, hb⟩
      have hr2 : w0 * 2 ^ s + r < w0 * 2 ^ (s + 1) := by rw [pow_succ]; nlinarith
      refine ⟨⟨q, hq, w0 * 2 ^ s + r, hr2, by omega, by simpa only [Nat.add_assoc] using hb⟩, ?_⟩
      dsimp only [m]
      rw [ne_eq, Nat.add_assoc, testBit_spMask hw hs hq hr2]; omega
  intro i
  change (lo ||| (hi <<< sh)).testBit i = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, hlo i, hhi]
  have hpow : 2 ^ (d - s) = 2 * 2 ^ (d - (s + 1)) := by
    rw [show d - s = (d - (s + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
  have hsubw : w0 * 2 ^ s + (w1 - w0) * 2 ^ s = w1 * 2 ^ s := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hw]
  constructor
  · rintro (⟨q, hq, r, hr, rfl, hb⟩ | ⟨hge, q, hq, r, hr, heq, hb⟩)
    · refine ⟨2 * q, by omega, r, hr, ?_, ?_⟩
      · rw [pow_succ]; ring
      · rw [pow_succ] at hb; simpa only [show w0 * 2 ^ s * (2 * q) + r = w0 * (2 ^ s * 2) * q + r by ring] using hb
    · refine ⟨2 * q + 1, by omega, r, hr, ?_, ?_⟩
      · have hlin : w1 * 2 ^ (s + 1) * q + w1 * 2 ^ s = w1 * 2 ^ s * (2 * q + 1) := by rw [pow_succ]; ring
        have : i = w1 * 2 ^ (s + 1) * q + w0 * 2 ^ s + r + (w1 - w0) * 2 ^ s := by omega
        omega
      · rw [pow_succ] at hb
        simpa only [show w0 * 2 ^ s * (2 * q + 1) + r = w0 * (2 ^ s * 2) * q + w0 * 2 ^ s + r by ring] using hb
  · rintro ⟨q, hq, r, hr, rfl, hb⟩
    rcases Nat.even_or_odd' q with ⟨u, rfl | rfl⟩
    · left
      refine ⟨u, by omega, r, hr, ?_, ?_⟩
      · rw [pow_succ]; ring
      · rw [pow_succ]; simpa only [show w0 * (2 ^ s * 2) * u + r = w0 * 2 ^ s * (2 * u) + r by ring] using hb
    · right
      have hlin : w1 * 2 ^ (s + 1) * u + w1 * 2 ^ s = w1 * 2 ^ s * (2 * u + 1) := by rw [pow_succ]; ring
      have hge : sh ≤ w1 * 2 ^ s * (2 * u + 1) + r := by
        dsimp only [sh]
        have h1 : (w1 - w0) * 2 ^ s ≤ w1 * 2 ^ s := Nat.mul_le_mul_right _ (Nat.sub_le w1 w0)
        have h2 : w1 * 2 ^ s ≤ w1 * 2 ^ s * (2 * u + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      refine ⟨hge, u, by omega, r, hr, ?_, ?_⟩
      · dsimp only [sh]; omega
      · rw [pow_succ]
        simpa only [show w0 * (2 ^ s * 2) * u + w0 * 2 ^ s + r = w0 * 2 ^ s * (2 * u + 1) + r by ring] using hb

theorem spreadList_buildMasks {w0 w1 d stop : ℕ} (hw : w0 ≤ w1) (hstop : stop ≤ d) :
    ∀ s : ℕ, stop ≤ s → s ≤ d → ∀ bits acc : ℕ, SpreadState w0 w1 d s bits acc →
      SpreadState w0 w1 d stop bits (spreadList (buildMasks w0 w1 d stop s) acc) := by
  intro s
  induction s with
  | zero =>
    intro h1 _ bits acc hst
    have h0 : stop = 0 := by omega
    subst h0; exact hst
  | succ s ih =>
    intro h1 h2 bits acc hst
    by_cases hlt : s < stop
    · have heq : stop = s + 1 := by omega
      subst heq
      unfold buildMasks
      have hb : Nat.blt s (s + 1) = true := Nat.blt_eq.mpr (Nat.lt_succ_self s)
      rw [hb]; exact hst
    · unfold buildMasks
      have hb : Nat.blt s stop = false := Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
      rw [hb]
      dsimp only
      rw [forceNat_eq, brk_eq]
      change SpreadState w0 w1 d stop bits
        (forceNat _ fun acc' => brk (spreadList (buildMasks w0 w1 d stop s) acc'))
      rw [forceNat_eq, brk_eq]
      exact ih (by omega) (by omega) bits _ (spreadState_step hw (by omega) hst)

theorem expand13to64_16_slotSum {qp : ℕ} {f : ℕ → ℕ} (hqp : qp ≤ 16)
    (hf : ∀ r < qp, f r < 2 ^ 13) :
    expand13to64 masks13to64_16 (slotSum 13 qp f) = slotSum 64 qp f := by
  have hlt : slotSum 13 qp f < 2 ^ (13 * 2 ^ 4) :=
    (slotSum_lt hf).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 13 hqp))
  have hst := spreadList_buildMasks (w0 := 13) (w1 := 64) (d := 4) (stop := 0)
    (by decide) (by decide) 4 (by decide) (by decide) (slotSum 13 qp f) (slotSum 13 qp f)
    (spreadState_init hlt)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff]
  unfold expand13to64 masks13to64_16
  rw [hst i, slotSum_testBit (by decide : 0 < 64) (fun r hr => (hf r hr).trans (by decide))]
  simp only [Nat.sub_zero, pow_zero, Nat.mul_one]
  constructor
  · rintro ⟨q, -, r, hr, rfl, hb⟩
    rw [slotSum_testBit (by decide : 0 < 13) hf] at hb
    have hdiv13 : (13 * q + r) / 13 = q := by
      rw [Nat.mul_add_div (by decide : 0 < 13), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod13 : (13 * q + r) % 13 = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [hdiv13, hmod13] at hb
    have hr64 : r < 64 := by omega
    have hdiv64 : (64 * q + r) / 64 = q := by
      rw [Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt hr64, Nat.add_zero]
    have hmod64 : (64 * q + r) % 64 = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr64]
    rw [hdiv64, hmod64]; exact hb
  · rintro ⟨hq, hb⟩
    have hr13 : i % 64 < 13 := by
      by_contra! hge
      have := Nat.testBit_lt_two_pow ((hf (i / 64) hq).trans_le (Nat.pow_le_pow_right (by decide) hge))
      rw [this] at hb; exact Bool.false_ne_true hb
    refine ⟨i / 64, hq.trans_le hqp, i % 64, hr13, (Nat.div_add_mod i 64).symm, ?_⟩
    rw [slotSum_testBit (by decide : 0 < 13) hf]
    have hdiv13 : (13 * (i / 64) + i % 64) / 13 = i / 64 := by
      rw [Nat.mul_add_div (by decide : 0 < 13), Nat.div_eq_of_lt hr13, Nat.add_zero]
    have hmod13 : (13 * (i / 64) + i % 64) % 13 = i % 64 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr13]
    rw [hdiv13, hmod13]; exact ⟨hq, hb⟩

private def mul8_byte_okBox : PLift ((List.range 256).all (fun b =>
    Nat.beq (Nat.land (Nat.mul b c8_13) m8_13)
      (slotSum 13 8 (fun j => if b.testBit j then 1 else 0))) = true) :=
  ⟨by decide +kernel⟩

theorem mul8_byte_ok : ∀ b < 256,
    Nat.land (Nat.mul b c8_13) m8_13 =
      slotSum 13 8 (fun j => if b.testBit j then 1 else 0) := by
  have h := mul8_byte_okBox.down
  intro b hb
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h b (List.mem_range.mpr hb))

theorem poly13_spread_mul8 {d bits : ℕ} (hd : 3 ≤ d) (hbits : bits < 2 ^ (2 ^ d)) :
    Nat.land (Nat.mul (spreadList (buildMasks 1 13 d 3 d) bits) c8_13) (mask8_13 d) =
      slotSum 13 (2 ^ d) (fun i => if bits.testBit i then 1 else 0) := by
  have hst := spreadList_buildMasks (w0 := 1) (w1 := 13) (d := d) (stop := 3)
    (by decide) hd d hd (le_refl d) bits bits (spreadState_init (by simpa only [Nat.one_mul] using hbits))
  set sp := spreadList (buildMasks 1 13 d 3 d) bits
  let byte (q : ℕ) : ℕ := (bits / 2 ^ (8 * q)) % 256
  have hbyte_lt (q : ℕ) : byte q < 256 := Nat.mod_lt _ (by decide)
  have hbyte_bit (q j : ℕ) (hj : j < 8) : (byte q).testBit j = bits.testBit (8 * q + j) := by
    dsimp only [byte]
    rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hsp_eq : sp = slotSum 104 (2 ^ (d - 3)) byte := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    rw [hst i, slotSum_testBit (by decide : 0 < 104) (fun q _ => (hbyte_lt q).trans (by decide))]
    change (∃ q < 2 ^ (d - 3), ∃ r < 8, i = 104 * q + r ∧ bits.testBit (8 * q + r) = true) ↔ _
    constructor
    · rintro ⟨q, hq, r, hr, rfl, hb⟩
      have hdiv : (104 * q + r) / 104 = q := by
        rw [Nat.mul_add_div (by decide : 0 < 104), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (104 * q + r) % 104 = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod, hbyte_bit q r hr]; exact ⟨hq, hb⟩
    · rintro ⟨hq, hb⟩
      have hr8 : i % 104 < 8 := by
        by_contra! hge
        have hlt2 : byte (i / 104) < 2 ^ 8 := hbyte_lt (i / 104)
        have := Nat.testBit_lt_two_pow (hlt2.trans_le (Nat.pow_le_pow_right (by decide) hge))
        rw [this] at hb; exact Bool.false_ne_true hb
      rw [hbyte_bit (i / 104) (i % 104) hr8] at hb
      exact ⟨i / 104, hq, i % 104, hr8, (Nat.div_add_mod i 104).symm, hb⟩
  have hmul_eq : Nat.mul sp c8_13 = slotSum 104 (2 ^ (d - 3)) (fun q => byte q * c8_13) := by
    rw [hsp_eq]; exact slotSum_mul 104 (2 ^ (d - 3)) c8_13 byte
  have hmul_lt (q : ℕ) : byte q * c8_13 < 2 ^ 104 := by
    have h1 := hbyte_lt q
    have h2 : c8_13 < 2 ^ 85 := by decide
    have h3 : byte q * c8_13 < 256 * 2 ^ 85 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    exact h3.trans (by decide)
  have hm8_lt : m8_13 < 2 ^ 104 := by decide
  have hmask_eq : mask8_13 d = slotSum 104 (2 ^ (d - 3)) (fun _ => m8_13) := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    unfold mask8_13
    rw [testBit_repK, slotSum_testBit (by decide : 0 < 104) (fun _ _ => hm8_lt)]
    constructor
    · rintro ⟨t, ht, hle, hb⟩
      have hlt104 : i - 104 * t < 104 := by
        by_contra! hge
        have := Nat.testBit_lt_two_pow (hm8_lt.trans_le (Nat.pow_le_pow_right (by decide) hge))
        rw [this] at hb; exact Bool.false_ne_true hb
      have hiEq : i = 104 * t + (i - 104 * t) := by omega
      have hdiv : i / 104 = t := by
        conv_lhs => rw [hiEq]
        rw [Nat.mul_add_div (by decide : 0 < 104), Nat.div_eq_of_lt hlt104, Nat.add_zero]
      have hmod : i % 104 = i - 104 * t := by
        conv_lhs => rw [hiEq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt104]
      rw [hdiv, hmod]; exact ⟨ht, hb⟩
    · rintro ⟨hq, hb⟩
      refine ⟨i / 104, hq, Nat.mul_div_le i 104, ?_⟩
      have hsub : i - 104 * (i / 104) = i % 104 := by have := Nat.div_add_mod i 104; omega
      rw [hsub]; exact hb
  have hland : Nat.land (Nat.mul sp c8_13) (mask8_13 d) =
      slotSum 104 (2 ^ (d - 3)) (fun q => (byte q * c8_13) &&& m8_13) := by
    rw [hmul_eq, hmask_eq]
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    change ((slotSum 104 (2 ^ (d - 3)) (fun q => byte q * c8_13)) &&&
      (slotSum 104 (2 ^ (d - 3)) (fun _ => m8_13))).testBit i = true ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true,
      slotSum_testBit (by decide : 0 < 104) (fun q _ => hmul_lt q),
      slotSum_testBit (by decide : 0 < 104) (fun _ _ => hm8_lt),
      slotSum_testBit (by decide : 0 < 104) (fun q _ => Nat.and_lt_two_pow (n := 104) _ hm8_lt)]
    rw [Nat.testBit_and, Bool.and_eq_true]
    tauto
  rw [hland]
  have hbyte_slot (q : ℕ) : (byte q * c8_13) &&& m8_13 =
      slotSum 13 8 (fun j => if bits.testBit (8 * q + j) then 1 else 0) := by
    change Nat.land (Nat.mul (byte q) c8_13) m8_13 = _
    rw [mul8_byte_ok (byte q) (hbyte_lt q)]
    apply slotSum_congr; intro j hj
    simp only [hbyte_bit q j hj]
  rw [slotSum_congr (fun q _ => hbyte_slot q)]
  unfold slotSum
  have hd_eq : 2 ^ d = 8 * 2 ^ (d - 3) := by
    have : d = 3 + (d - 3) := by omega
    conv_lhs => rw [this, pow_add]
    rfl
  rw [hd_eq]
  have hfl : ∀ m : ℕ,
      (∑ q ∈ Finset.range m, (∑ j ∈ Finset.range 8, (if bits.testBit (8 * q + j) then 1 else 0) * 2 ^ (13 * j)) * 2 ^ (104 * q)) =
      ∑ i ∈ Finset.range (8 * m), (if bits.testBit i then 1 else 0) * 2 ^ (13 * i) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
      refine congrArg (_ + ·) ?_
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      have hexp : 2 ^ (13 * j) * 2 ^ (104 * m) = 2 ^ (13 * (8 * m + j)) := by
        rw [← pow_add]; congr 1; ring
      rw [Nat.mul_assoc, hexp]
  exact hfl (2 ^ (d - 3))

theorem repK_3_one_eq_slotSum {step : ℕ} (hs : 0 < step) :
    repK 3 1 step = slotSum step 8 (fun _ => 1) := by
  have h1lt : 1 < 2 ^ step := Nat.one_lt_two_pow (by omega)
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  rw [repK_one_testBit hs, slotSum_testBit hs (fun _ _ => h1lt)]
  have hbit1 : ∀ m, (1 : ℕ).testBit m = true ↔ m = 0 := fun m => by
    have : (1 : ℕ).testBit m = decide (0 = m) := by
      simpa [pow_zero] using (Nat.testBit_two_pow (n := 0) (m := m))
    rw [this, decide_eq_true_iff]; omega
  rw [hbit1]; rfl

theorem repK_mask_eq_slotSum {w W c : ℕ} (hW : 0 < W) (hw : w ≤ W) :
    repK c (Nat.sub (Nat.shiftLeft 1 w) 1) W = slotSum W (2 ^ c) (fun _ => 2 ^ w - 1) := by
  have hlt : 2 ^ w - 1 < 2 ^ W := by
    have h1 : 2 ^ w ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hw
    have h2 : 0 < 2 ^ w := Nat.two_pow_pos w
    omega
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  change (repK c ((1 <<< w) - 1) W).testBit i = true ↔ _
  rw [Nat.one_shiftLeft, testBit_repK, slotSum_testBit hW (fun _ _ => hlt)]
  constructor
  · rintro ⟨t, ht, hle, hb⟩
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hb
    have hltW : i - W * t < W := by omega
    have hiEq : i = W * t + (i - W * t) := by omega
    have hdiv : i / W = t := by
      conv_lhs => rw [hiEq]
      rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hltW, Nat.add_zero]
    have hmod : i % W = i - W * t := by
      conv_lhs => rw [hiEq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltW]
    rw [hdiv, hmod, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
    exact ⟨ht, hb⟩
  · rintro ⟨hq, hb⟩
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hb
    refine ⟨i / W, hq, Nat.mul_div_le i W, ?_⟩
    have hsub : i - W * (i / W) = i % W := by have := Nat.div_add_mod i W; omega
    rw [hsub, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]; exact hb

theorem mulSpread8_single {w x : ℕ} (hw : 0 < w) (hx : x < 2 ^ (8 * w)) :
    let sub := fun j => (x / 2 ^ (w * j)) % 2 ^ w
    let c := repK 3 1 (12 * w)
    let blkMask := slotSum (13 * w) 8 (fun _ => 2 ^ w - 1)
    Nat.land (Nat.mul x c) blkMask = slotSum (13 * w) 8 sub := by
  dsimp only
  set sub : ℕ → ℕ := fun j => (x / 2 ^ (w * j)) % 2 ^ w
  set c := repK 3 1 (12 * w)
  set blkMask := slotSum (13 * w) 8 (fun _ => 2 ^ w - 1)
  have hsub_lt : ∀ j, sub j < 2 ^ w := fun j => Nat.mod_lt _ (Nat.two_pow_pos w)
  have hsub_bit : ∀ j r, r < w → (sub j).testBit r = x.testBit (w * j + r) := by
    intro j r hr
    dsimp only [sub]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hx_eq : x = slotSum w 8 sub := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    rw [slotSum_testBit hw (fun j _ => hsub_lt j)]
    constructor
    · intro hb
      have hi : i < 8 * w := by
        by_contra! hge
        have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hge))
        rw [this] at hb; exact Bool.false_ne_true hb
      have hdiv : i / w < 8 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
      refine ⟨hdiv, ?_⟩
      rw [hsub_bit (i / w) (i % w) (Nat.mod_lt i hw), Nat.div_add_mod i w]; exact hb
    · rintro ⟨hq, hb⟩
      rw [hsub_bit (i / w) (i % w) (Nat.mod_lt i hw), Nat.div_add_mod i w] at hb; exact hb
  have hc_eq : c = ∑ k ∈ Finset.range 8, 2 ^ (12 * w * k) := by
    dsimp only [c]; rw [repK_3_one_eq_slotSum (by omega)]; unfold slotSum
    apply Finset.sum_congr rfl; intro k _; rw [Nat.one_mul]
  let g : ℕ → ℕ := fun m => if m % 12 < 8 then sub (m % 12) else 0
  have hg_lt : ∀ m < 96, g m < 2 ^ w := by
    intro m _; dsimp only [g]; split_ifs
    · exact hsub_lt _
    · exact Nat.two_pow_pos w
  have hxc_eq : Nat.mul x c = slotSum w 96 g := by
    change x * c = _
    rw [hx_eq, hc_eq]; unfold slotSum
    rw [Finset.sum_mul]
    have hsplit : ∀ j ∈ Finset.range 8,
        sub j * 2 ^ (w * j) * (∑ k ∈ Finset.range 8, 2 ^ (12 * w * k)) =
        ∑ k ∈ Finset.range 8, sub j * 2 ^ (w * (12 * k + j)) := by
      intro j _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [Nat.mul_assoc, ← pow_add]; congr 2; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    have h96 : ∑ m ∈ Finset.range 96, g m * 2 ^ (w * m) =
        ∑ k ∈ Finset.range 8, ∑ r ∈ Finset.range 12, g (12 * k + r) * 2 ^ (w * (12 * k + r)) := by
      have hgen : ∀ n : ℕ, ∑ m ∈ Finset.range (12 * n), g m * 2 ^ (w * m) =
          ∑ k ∈ Finset.range n, ∑ r ∈ Finset.range 12, g (12 * k + r) * 2 ^ (w * (12 * k + r)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [show 12 * (n + 1) = 12 * n + 12 by ring,
              Finset.sum_range_add (fun m => g m * 2 ^ (w * m)) (12 * n) 12,
              ih, Finset.sum_range_succ (n := n)]
      exact hgen 8
    rw [h96]; apply Finset.sum_congr rfl; intro k _
    rw [show Finset.range 12 = Finset.range (8 + 4) from rfl, Finset.sum_range_add]
    have hzero : ∑ r ∈ Finset.range 4, g (12 * k + (8 + r)) * 2 ^ (w * (12 * k + (8 + r))) = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      have hr4 := Finset.mem_range.mp hr
      have hmod : (12 * k + (8 + r)) % 12 = 8 + r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp only [g]; rw [hmod, ite_eq_right (by omega), Nat.zero_mul]
    rw [hzero, Nat.add_zero]
    apply Finset.sum_congr rfl; intro j hj
    have hj8 := Finset.mem_range.mp hj
    have hmod : (12 * k + j) % 12 = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [g]; rw [hmod, ite_eq_left hj8]
  have h13w : 0 < 13 * w := by omega
  have hmask_lt : 2 ^ w - 1 < 2 ^ (13 * w) := by
    have h1 : 2 ^ w ≤ 2 ^ (13 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 0 < 2 ^ w := Nat.two_pow_pos w
    omega
  have hsub_lt13 : ∀ j < 8, sub j < 2 ^ (13 * w) := fun j _ =>
    (hsub_lt j).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  change ((Nat.mul x c) &&& blkMask).testBit i = true ↔ _
  rw [hxc_eq, Nat.testBit_and, Bool.and_eq_true,
    slotSum_testBit hw hg_lt,
    slotSum_testBit h13w (fun _ _ => hmask_lt),
    slotSum_testBit h13w hsub_lt13]
  set t := i / (13 * w); set r := i % (13 * w)
  have hitr : i = 13 * w * t + r := (Nat.div_add_mod i (13 * w)).symm
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨_, hb⟩, ⟨ht8, hrw⟩⟩
    have hdivw : i / w = 13 * t := by
      have : i = w * (13 * t) + r := by rw [hitr]; ring
      conv_lhs => rw [this]
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrw, Nat.add_zero]
    have hmodw : i % w = r := by
      have : i = w * (13 * t) + r := by rw [hitr]; ring
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
    rw [hdivw, hmodw] at hb
    have hm12 : (13 * t) % 12 = t := by
      rw [show 13 * t = 12 * t + t by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [g] at hb; rw [hm12, ite_eq_left ht8] at hb
    exact ⟨ht8, hb⟩
  · rintro ⟨ht8, hb⟩
    have hrw : r < w := by
      by_contra! hge
      have := Nat.testBit_lt_two_pow ((hsub_lt t).trans_le (Nat.pow_le_pow_right (by decide) hge))
      rw [this] at hb; exact Bool.false_ne_true hb
    have hdivw : i / w = 13 * t := by
      have : i = w * (13 * t) + r := by rw [hitr]; ring
      conv_lhs => rw [this]
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrw, Nat.add_zero]
    have hmodw : i % w = r := by
      have : i = w * (13 * t) + r := by rw [hitr]; ring
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
    refine ⟨⟨by omega, ?_⟩, ⟨ht8, hrw⟩⟩
    rw [hdivw, hmodw]
    have hm12 : (13 * t) % 12 = t := by
      rw [show 13 * t = 12 * t + t by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [g]; rw [hm12, ite_eq_left ht8]; exact hb

theorem mulSpread8_step {d s bits acc : ℕ} (hs : s + 3 ≤ d)
    (hacc : SpreadState 1 13 d (s + 3) bits acc) :
    SpreadState 1 13 d s bits
      (Nat.land (Nat.mul acc (repK 3 1 (12 * 2 ^ s)))
        (repK (d - s) (Nat.sub (Nat.shiftLeft 1 (2 ^ s)) 1) (13 * 2 ^ s))) := by
  set w := 2 ^ s
  have hw : 0 < w := Nat.two_pow_pos s
  have hB : 2 ^ (s + 3) = 8 * w := by rw [pow_add]; dsimp only [w]; ring
  have h104w : 13 * 2 ^ (s + 3) = 104 * w := by rw [hB]; ring
  have h104pos : 0 < 104 * w := by omega
  let chunk : ℕ → ℕ := fun q => (bits / 2 ^ (8 * w * q)) % 2 ^ (8 * w)
  have hchunk_lt : ∀ q, chunk q < 2 ^ (8 * w) := fun q => Nat.mod_lt _ (Nat.two_pow_pos _)
  have hchunk_bit : ∀ q r, r < 8 * w → (chunk q).testBit r = bits.testBit (8 * w * q + r) := by
    intro q r hr; dsimp only [chunk]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hacc_eq : acc = slotSum (104 * w) (2 ^ (d - (s + 3))) chunk := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    rw [hacc i, slotSum_testBit h104pos (fun q _ => (hchunk_lt q).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [h104w]; simp only [Nat.one_mul, hB]
    constructor
    · rintro ⟨q, hq, r, hr, rfl, hb⟩
      have hdiv : (104 * w * q + r) / (104 * w) = q := by
        rw [Nat.mul_add_div h104pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (104 * w * q + r) % (104 * w) = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod, hchunk_bit q r hr]; exact ⟨hq, hb⟩
    · rintro ⟨hq, hb⟩
      have hr8w : i % (104 * w) < 8 * w := by
        by_contra! hge
        have := Nat.testBit_lt_two_pow ((hchunk_lt (i / (104 * w))).trans_le (Nat.pow_le_pow_right (by decide) hge))
        rw [this] at hb; exact Bool.false_ne_true hb
      rw [hchunk_bit (i / (104 * w)) (i % (104 * w)) hr8w] at hb
      exact ⟨i / (104 * w), hq, i % (104 * w), hr8w, (Nat.div_add_mod i (104 * w)).symm, hb⟩
  set c := repK 3 1 (12 * w)
  have hc_lt : c < 2 ^ (96 * w) := by
    dsimp only [c]; rw [repK_3_one_eq_slotSum (by omega)]
    have hlt := slotSum_lt (w := 12 * w) (f := fun _ => 1) (fun _ (_ : _ < 8) => Nat.one_lt_two_pow (by omega))
    simpa only [show 12 * w * 8 = 96 * w by ring] using hlt
  have hmul_lt : ∀ q, chunk q * c < 2 ^ (104 * w) := by
    intro q
    have h1 := Nat.mul_lt_mul_of_lt_of_lt (hchunk_lt q) hc_lt
    rwa [← pow_add, show 8 * w + 96 * w = 104 * w by ring] at h1
  have hmul_eq : Nat.mul acc c = slotSum (104 * w) (2 ^ (d - (s + 3))) (fun q => chunk q * c) := by
    rw [hacc_eq]; exact slotSum_mul (104 * w) (2 ^ (d - (s + 3))) c chunk
  set blkMask := slotSum (13 * w) 8 (fun _ => 2 ^ w - 1)
  have hblk_lt : blkMask < 2 ^ (104 * w) := by
    have h1 : 2 ^ w - 1 < 2 ^ (13 * w) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show w ≤ 13 * w by omega)
      have := Nat.two_pow_pos w; omega
    have hlt := slotSum_lt (w := 13 * w) (f := fun _ => 2 ^ w - 1) (fun _ (_ : _ < 8) => h1)
    simpa only [show 13 * w * 8 = 104 * w by ring] using hlt
  have hmask_eq : repK (d - s) (Nat.sub (Nat.shiftLeft 1 w) 1) (13 * w) =
      slotSum (104 * w) (2 ^ (d - (s + 3))) (fun _ => blkMask) := by
    rw [repK_mask_eq_slotSum (by omega) (by omega)]
    have hpow : 2 ^ (d - s) = 8 * 2 ^ (d - (s + 3)) := by
      rw [show d - s = 3 + (d - (s + 3)) by omega, pow_add]; rfl
    rw [hpow]
    unfold blkMask slotSum
    have hfl : ∀ m : ℕ,
        ∑ q ∈ Finset.range m, (∑ j ∈ Finset.range 8, (2 ^ w - 1) * 2 ^ (13 * w * j)) * 2 ^ (104 * w * q) =
        ∑ i ∈ Finset.range (8 * m), (2 ^ w - 1) * 2 ^ (13 * w * i) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
        refine congrArg (_ + ·) ?_
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
        rw [Nat.mul_assoc, ← pow_add]; congr 2; ring
    exact (hfl (2 ^ (d - (s + 3)))).symm
  have hland_lt : ∀ q, Nat.land (Nat.mul (chunk q) c) blkMask < 2 ^ (104 * w) := fun q => by
    change (chunk q * c) &&& blkMask < 2 ^ (104 * w)
    exact Nat.and_lt_two_pow _ hblk_lt
  have hland_eq : Nat.land (Nat.mul acc c) (repK (d - s) (Nat.sub (Nat.shiftLeft 1 w) 1) (13 * w)) =
      slotSum (104 * w) (2 ^ (d - (s + 3))) (fun q => Nat.land (Nat.mul (chunk q) c) blkMask) := by
    rw [hmul_eq, hmask_eq]
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    change ((slotSum (104 * w) (2 ^ (d - (s + 3))) (fun q => chunk q * c)) &&&
      (slotSum (104 * w) (2 ^ (d - (s + 3))) (fun _ => blkMask))).testBit i = true ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true,
      slotSum_testBit h104pos (fun q _ => hmul_lt q),
      slotSum_testBit h104pos (fun _ _ => hblk_lt),
      slotSum_testBit h104pos (fun q _ => hland_lt q)]
    change (_ ∧ _) ∧ (_ ∧ _) ↔ _ ∧ ((chunk (i / (104 * w)) * c) &&& blkMask).testBit (i % (104 * w)) = true
    rw [Nat.testBit_and, Bool.and_eq_true]; tauto
  intro i
  rw [hland_eq, slotSum_testBit h104pos (fun q _ => hland_lt q)]
  simp only [Nat.one_mul]
  have hsingle := mulSpread8_single hw (hchunk_lt (i / (104 * w)))
  dsimp only at hsingle
  rw [hsingle, slotSum_testBit (by omega : 0 < 13 * w) (fun j _ =>
    (Nat.mod_lt _ (Nat.two_pow_pos w)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hpow : 2 ^ (d - s) = 8 * 2 ^ (d - (s + 3)) := by
    rw [show d - s = 3 + (d - (s + 3)) by omega, pow_add]; rfl
  constructor
  · rintro ⟨hq, ⟨hj8, hb⟩⟩
    set q := i / (104 * w); set rem := i % (104 * w)
    set j := rem / (13 * w); set r := rem % (13 * w)
    have hrw : r < w := by
      by_contra! hge
      have := Nat.testBit_lt_two_pow ((Nat.mod_lt (chunk q / 2 ^ (w * j)) (Nat.two_pow_pos w)).trans_le (Nat.pow_le_pow_right (by decide) hge))
      rw [this] at hb; exact Bool.false_ne_true hb
    have hrem : rem = 13 * w * j + r := (Nat.div_add_mod rem (13 * w)).symm
    have hi : i = 104 * w * q + rem := (Nat.div_add_mod i (104 * w)).symm
    have hsub_b : ((chunk q / 2 ^ (w * j)) % 2 ^ w).testBit r = bits.testBit (w * (8 * q + j) + r) := by
      have hwj_lt : w * j + r < 8 * w := by
        have h1 : j ≤ 7 := by omega
        have h2 : w * j ≤ w * 7 := Nat.mul_le_mul_left _ h1
        omega
      rw [Nat.testBit_mod_two_pow, decide_eq_true hrw, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, hchunk_bit q (w * j + r) hwj_lt]
      congr 1; ring
    rw [hsub_b] at hb
    refine ⟨8 * q + j, by rw [hpow]; omega, r, hrw, ?_, hb⟩
    rw [hi, hrem]; ring
  · rintro ⟨Q, hQ, r, hrw, rfl, hb⟩
    have hQ8 : Q / 8 < 2 ^ (d - (s + 3)) := by rw [hpow] at hQ; omega
    have hj8 : Q % 8 < 8 := Nat.mod_lt Q (by decide)
    have hQeq : Q = 8 * (Q / 8) + Q % 8 := (Nat.div_add_mod Q 8).symm
    have hrem_lt : 13 * w * (Q % 8) + r < 104 * w := by
      have h1 : Q % 8 ≤ 7 := by omega
      have h2 : 13 * w * (Q % 8) ≤ 13 * w * 7 := Nat.mul_le_mul_left _ h1
      omega
    have hieq : 13 * w * Q + r = 104 * w * (Q / 8) + (13 * w * (Q % 8) + r) := by
      conv_lhs => rw [hQeq]
      ring
    have hdiv1 : (13 * w * Q + r) / (104 * w) = Q / 8 := by
      rw [hieq, Nat.mul_add_div h104pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hmod1 : (13 * w * Q + r) % (104 * w) = 13 * w * (Q % 8) + r := by
      rw [hieq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hdiv2 : (13 * w * (Q % 8) + r) / (13 * w) = Q % 8 := by
      rw [Nat.mul_add_div (by omega : 0 < 13 * w), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod2 : (13 * w * (Q % 8) + r) % (13 * w) = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv1, hmod1, hdiv2, hmod2]
    refine ⟨hQ8, hj8, ?_⟩
    have hwr_lt : w * (Q % 8) + r < 8 * w := by
      have h1 : Q % 8 ≤ 7 := by omega
      have h2 : w * (Q % 8) ≤ w * 7 := Nat.mul_le_mul_left _ h1
      omega
    rw [Nat.testBit_mod_two_pow, decide_eq_true hrw, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, hchunk_bit (Q / 8) (w * (Q % 8) + r) hwr_lt]
    have hidx : 8 * w * (Q / 8) + (w * (Q % 8) + r) = w * Q + r := by
      conv_rhs => rw [hQeq]
      ring
    rw [hidx]; exact hb

theorem split4Step_testBit {step w x : ℕ} (hw : 0 < w) (_hws : w ≤ step) (hx : x < 2 ^ (4 * w)) :
    ∀ i, (split4Step step w (2 ^ w - 1) x).testBit i = true ↔
      ∃ c < 4, ∃ r < w, i = step * c + r ∧ x.testBit (w * c + r) = true := by
  intro i
  unfold split4Step
  change (((x &&& (2 ^ w - 1)) ||| (((x >>> w) &&& (2 ^ w - 1)) <<< step)) |||
    ((((x >>> (2 * w)) &&& (2 ^ w - 1)) <<< (2 * step)) ||| ((x >>> (3 * w)) <<< (3 * step)))).testBit i = true ↔ _
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ((⟨hb, hi⟩ | ⟨hge, hb, hlt⟩) | (⟨hge, hb, hlt⟩ | ⟨hge, hb⟩))
    · exact ⟨0, by decide, i, hi, by omega, by simpa using hb⟩
    · exact ⟨1, by decide, i - step, hlt, by omega, by rwa [show w * 1 + (i - step) = w + (i - step) by omega]⟩
    · exact ⟨2, by decide, i - 2 * step, hlt, by omega, by rwa [show w * 2 + (i - 2 * step) = 2 * w + (i - 2 * step) by omega]⟩
    · by_cases hlt : i - 3 * step < w
      · exact ⟨3, by decide, i - 3 * step, hlt, by omega, by rwa [show w * 3 + (i - 3 * step) = 3 * w + (i - 3 * step) by omega]⟩
      · exfalso
        have hfalse := Nat.testBit_lt_two_pow (x := x) (i := 3 * w + (i - 3 * step))
          (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hfalse] at hb; cases hb
  · rintro ⟨c, hc, r, hr, hi, hb⟩
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
    · left; left; simp only [Nat.mul_zero, Nat.zero_add] at hi hb; exact ⟨hi ▸ hb, by omega⟩
    · left; right; simp only [Nat.mul_one] at hi hb
      exact ⟨by omega, by rwa [show w + (i - step) = w + r by omega], by omega⟩
    · right; left
      exact ⟨by omega, by rwa [show 2 * w + (i - 2 * step) = w * 2 + r by omega], by omega⟩
    · right; right
      exact ⟨by omega, by rwa [show 3 * w + (i - 3 * step) = w * 3 + r by omega]⟩

theorem spread16_noC4k_eq {bits : ℕ} (hbits : bits < 2 ^ 65536) :
    spread16_noC4k (Nat.sub (Nat.shiftLeft 1 16384) 1) (Nat.sub (Nat.shiftLeft 1 4096) 1)
      (repK 3 1 6144)  (repK 7 (Nat.sub (Nat.shiftLeft 1 512) 1) 6656)
      (repK 3 1 768)   (repK 10 (Nat.sub (Nat.shiftLeft 1 64) 1) 832)
      (repK 3 1 96)    (repK 13 (Nat.sub (Nat.shiftLeft 1 8) 1) 104)
      (mask8_13 16) bits =
    Nat.land (Nat.mul (spreadList (buildMasks 1 13 16 3 16) bits) c8_13) (mask8_13 16) := by
  have hm16 : Nat.sub (Nat.shiftLeft 1 16384) 1 = 2 ^ 16384 - 1 := two_pow_sub_one_eq 16384
  have hm4 : Nat.sub (Nat.shiftLeft 1 4096) 1 = 2 ^ 4096 - 1 := two_pow_sub_one_eq 4096
  have hq_lt (s : ℕ) : (bits >>> s) &&& (2 ^ 16384 - 1) < 2 ^ (4 * 4096) := by
    rw [show 4 * 4096 = 16384 by decide]; exact two_pow_and_lt _ 16384
  have hq3_lt : bits >>> 49152 < 2 ^ (4 * 4096) := by
    rw [show 4 * 4096 = 16384 by decide]
    exact shiftRight_lt_two_pow (by decide) hbits
  have hsp12 : SpreadState 1 13 16 12 bits
      (Nat.lor
        (Nat.lor (split4Step 53248 4096 (2 ^ 4096 - 1) (Nat.land bits (2 ^ 16384 - 1)))
                 (Nat.shiftLeft (split4Step 53248 4096 (2 ^ 4096 - 1) (Nat.land (Nat.shiftRight bits 16384) (2 ^ 16384 - 1))) 212992))
        (Nat.lor (Nat.shiftLeft (split4Step 53248 4096 (2 ^ 4096 - 1) (Nat.land (Nat.shiftRight bits 32768) (2 ^ 16384 - 1))) 425984)
                 (Nat.shiftLeft (split4Step 53248 4096 (2 ^ 4096 - 1) (Nat.shiftRight bits 49152)) 638976))) := by
    intro i
    change (((split4Step 53248 4096 (2 ^ 4096 - 1) (bits &&& (2 ^ 16384 - 1))) |||
             ((split4Step 53248 4096 (2 ^ 4096 - 1) ((bits >>> 16384) &&& (2 ^ 16384 - 1))) <<< 212992)) |||
            (((split4Step 53248 4096 (2 ^ 4096 - 1) ((bits >>> 32768) &&& (2 ^ 16384 - 1))) <<< 425984) |||
             ((split4Step 53248 4096 (2 ^ 4096 - 1) (bits >>> 49152)) <<< 638976))).testBit i = true ↔ _
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
    rw [split4Step_testBit (by decide) (by decide) (by rw [show 4 * 4096 = 16384 by decide]; exact two_pow_and_lt bits 16384),
        split4Step_testBit (by decide) (by decide) (hq_lt 16384),
        split4Step_testBit (by decide) (by decide) (hq_lt 32768),
        split4Step_testBit (by decide) (by decide) hq3_lt]
    rw [show 13 * 2 ^ 12 = 53248 by decide, show 1 * 2 ^ 12 = 4096 by decide, show 2 ^ (16 - 12) = 16 by decide]
    have htb_m (s idx : ℕ) (hidx : idx < 16384) :
        ((bits >>> s) &&& (2 ^ 16384 - 1)).testBit idx = bits.testBit (s + idx) := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hidx, Bool.and_true, Nat.testBit_shiftRight]
    have htb_0 (idx : ℕ) (hidx : idx < 16384) : (bits &&& (2 ^ 16384 - 1)).testBit idx = bits.testBit idx := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hidx, Bool.and_true]
    constructor
    · rintro ((⟨c, hc, r, hr, rfl, hb⟩ | ⟨hge, c, hc, r, hr, he, hb⟩) | (⟨hge, c, hc, r, hr, he, hb⟩ | ⟨hge, c, hc, r, hr, he, hb⟩))
      · rw [htb_0 _ (by omega)] at hb; exact ⟨c, by omega, r, hr, rfl, hb⟩
      · rw [htb_m _ _ (by omega)] at hb; exact ⟨4 + c, by omega, r, hr, by omega, by rwa [show 4096 * (4 + c) + r = 16384 + (4096 * c + r) by omega]⟩
      · rw [htb_m _ _ (by omega)] at hb; exact ⟨8 + c, by omega, r, hr, by omega, by rwa [show 4096 * (8 + c) + r = 32768 + (4096 * c + r) by omega]⟩
      · rw [Nat.testBit_shiftRight] at hb; exact ⟨12 + c, by omega, r, hr, by omega, by rwa [show 4096 * (12 + c) + r = 49152 + (4096 * c + r) by omega]⟩
    · rintro ⟨q, hq, r, hr, rfl, hb⟩
      by_cases h4 : q < 4
      · left; left; exact ⟨q, h4, r, hr, rfl, by rw [htb_0 _ (by omega)]; exact hb⟩
      · by_cases h8 : q < 8
        · left; right; refine ⟨by omega, q - 4, by omega, r, hr, by omega, ?_⟩
          rw [htb_m _ _ (by omega)]; rwa [show 16384 + (4096 * (q - 4) + r) = 4096 * q + r by omega]
        · by_cases h12 : q < 12
          · right; left; refine ⟨by omega, q - 8, by omega, r, hr, by omega, ?_⟩
            rw [htb_m _ _ (by omega)]; rwa [show 32768 + (4096 * (q - 8) + r) = 4096 * q + r by omega]
          · right; right; refine ⟨by omega, q - 12, by omega, r, hr, by omega, ?_⟩
            rw [Nat.testBit_shiftRight]; rwa [show 49152 + (4096 * (q - 12) + r) = 4096 * q + r by omega]
  have hs9  := mulSpread8_step (d := 16) (s := 9) (by decide) hsp12
  have hs6  := mulSpread8_step (d := 16) (s := 6) (by decide) hs9
  have hs3  := mulSpread8_step (d := 16) (s := 3) (by decide) hs6
  have hbits' : bits < 2 ^ (1 * 2 ^ 16) := by simpa only [Nat.one_mul, show (2 ^ 16 : ℕ) = 65536 by decide] using hbits
  have hsp3 := spreadList_buildMasks (w0 := 1) (w1 := 13) (d := 16) (stop := 3)
    (by decide) (by decide) 16 (by decide) (by decide) bits bits (spreadState_init hbits')
  unfold spread16_noC4k
  simp only [forceNat_eq, hm16, hm4]
  have heq :
      Nat.land (Nat.mul
        (Nat.land (Nat.mul
          (Nat.land (Nat.mul
            (Nat.lor
              (Nat.lor (split4Step 53248 4096 (2 ^ 4096 - 1) (Nat.land bits (2 ^ 16384 - 1)))
                       (Nat.shiftLeft (split4Step 53248 4096 (2 ^ 4096 - 1) (Nat.land (Nat.shiftRight bits 16384) (2 ^ 16384 - 1))) 212992))
              (Nat.lor (Nat.shiftLeft (split4Step 53248 4096 (2 ^ 4096 - 1) (Nat.land (Nat.shiftRight bits 32768) (2 ^ 16384 - 1))) 425984)
                       (Nat.shiftLeft (split4Step 53248 4096 (2 ^ 4096 - 1) (Nat.shiftRight bits 49152)) 638976)))
            (repK 3 1 6144))
            (repK 7 (Nat.sub (Nat.shiftLeft 1 512) 1) 6656))
          (repK 3 1 768))
          (repK 10 (Nat.sub (Nat.shiftLeft 1 64) 1) 832))
        (repK 3 1 96))
        (repK 13 (Nat.sub (Nat.shiftLeft 1 8) 1) 104) =
      spreadList (buildMasks 1 13 16 3 16) bits := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    exact (hs3 i).trans (hsp3 i).symm
  rw [heq]

theorem slotSum_nest2 (w m : ℕ) (f : ℕ → ℕ) :
    slotSum (2 * w) m (fun j => slotSum w 2 (fun k => f (2 * j + k))) = slotSum w (2 * m) f := by
  unfold slotSum
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 2 by ring,
      Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.add_zero, Finset.sum_range_succ]
    have h1 : 2 ^ (w * 0) = 1 := by simp
    have h2 : 2 ^ (w * 1) = 2 ^ w := by simp
    have h3 : 2 ^ (w * (2 * m)) = 2 ^ (2 * w * m) := by congr 1; ring
    have h4 : 2 ^ (w * (2 * m + 1)) = 2 ^ w * 2 ^ (2 * w * m) := by rw [← pow_add]; congr 1; ring
    rw [h1, h2, h3, h4]; ring

theorem slotSum_nest3 (w m : ℕ) (f : ℕ → ℕ) :
    slotSum (3 * w) m (fun j => slotSum w 3 (fun k => f (3 * j + k))) = slotSum w (3 * m) f := by
  unfold slotSum
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 3 * (m + 1) = 3 * m + 3 by ring,
      Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.add_zero, Finset.sum_range_succ]
    have h1 : 2 ^ (w * 0) = 1 := by simp
    have h2 : 2 ^ (w * 1) = 2 ^ w := by simp
    have h3 : 2 ^ (w * (3 * m)) = 2 ^ (3 * w * m) := by congr 1; ring
    have h4 : 2 ^ (w * (3 * m + 1)) = 2 ^ w * 2 ^ (3 * w * m) := by rw [← pow_add]; congr 1; ring
    have h5 : 2 ^ (w * (3 * m + 2)) = 2 ^ (w * 2) * 2 ^ (3 * w * m) := by rw [← pow_add]; congr 1; ring
    rw [h1, h2, h3, h4, h5]; ring

theorem repNBits_eq (k : ℕ) : ∀ n x s : ℕ, n < 2 ^ k →
    repNBits k n x s = slotSum s n (fun _ => x) := by
  induction k with
  | zero =>
    intro n x s hn
    have h0 : n = 0 := by simp at hn; omega
    subst h0; simp [repNBits, slotSum]
  | succ k ih =>
    intro n x s hn
    unfold repNBits
    have hdiv : Nat.div n 2 < 2 ^ k := by
      change n / 2 < 2 ^ k; rw [pow_succ'] at hn; omega
    have h2s : Nat.add s s = 2 * s := by change s + s = 2 * s; omega
    have hx2 : Nat.add x (Nat.shiftLeft x s) = slotSum s 2 (fun _ => x) := by
      change x + (x <<< s) = _
      rw [Nat.shiftLeft_eq]; unfold slotSum
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.mul_zero, pow_zero, Nat.mul_one]
    have hdiv_eq : Nat.div n 2 = n / 2 := rfl
    dsimp only
    rw [ih _ _ _ hdiv, h2s, hx2, hdiv_eq, slotSum_nest2 s (n / 2) (fun _ => x)]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hb : Nat.beq (Nat.mod n 2) 1 = false := by
        change (n % 2 == 1) = false; rw [h0]; rfl
      simp only [hb, Bool.false_eq_true, ite_false]
      have heq : 2 * (n / 2) = n := by omega
      rw [heq]
    · have hb : Nat.beq (Nat.mod n 2) 1 = true := by
        change (n % 2 == 1) = true; rw [h1]; rfl
      simp only [hb, ite_true]
      have heq : n = 1 + 2 * (n / 2) := by omega
      conv_rhs => rw [heq, slotSum_add_split]
      change x + (slotSum s (2 * (n / 2)) (fun _ => x) <<< s) = _
      rw [Nat.shiftLeft_eq]
      unfold slotSum
      rw [Finset.sum_range_one, Nat.mul_zero, pow_zero, Nat.mul_one, Nat.mul_one]

theorem mul_disjoint_two {x d : ℕ}
    (hd : ∀ i, x.testBit i = true → (x.testBit (i + d) = false ∧ (d ≤ i → x.testBit (i - d) = false))) :
    x * (1 + 2 ^ d) = x ||| (x <<< d) := by
  have h1 : x * (1 + 2 ^ d) = x + x * 2 ^ d := by ring
  rw [h1, ← Nat.shiftLeft_eq x d]
  have hand1 : x &&& (x <<< d) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    cases hx : x.testBit i with
    | false => simp
    | true =>
      by_cases hdi : d ≤ i
      · rw [decide_eq_true hdi, Bool.true_and, (hd i hx).2 hdi]; rfl
      · rw [decide_eq_false hdi]; simp
  exact (lor_eq_add_of_and_zero hand1).symm

theorem mulSpread2_step {M w S : ℕ} {f : ℕ → ℕ}
    (hw : 0 < w) (h3w : 3 * w ≤ S) (hf : ∀ i < 2 * M, f i < 2 ^ w) :
    Nat.land
      (Nat.mul
        (slotSum (2 * S) M (fun j => slotSum w 2 (fun k => f (2 * j + k))))
        (1 + 2 ^ (S - w)))
      (slotSum S (2 * M) (fun _ => 2 ^ w - 1)) =
    slotSum S (2 * M) f := by
  set d := S - w
  set x := slotSum (2 * S) M (fun j => slotSum w 2 (fun k => f (2 * j + k)))
  have hS2 : 0 < 2 * S := by omega
  have hS0 : 0 < S := by omega
  have hslot_lt (j : ℕ) (hj : j < M) : slotSum w 2 (fun k => f (2 * j + k)) < 2 ^ (2 * w) := by
    simpa only [Nat.mul_comm 2 w] using slotSum_lt (w := w) (n := 2) (fun k hk => hf (2 * j + k) (by omega))
  have hslot_ltS (j : ℕ) (hj : j < M) : slotSum w 2 (fun k => f (2 * j + k)) < 2 ^ (2 * S) :=
    (hslot_lt j hj).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hx_bit (i : ℕ) :
      x.testBit i = true ↔
        i / (2 * S) < M ∧ (i % (2 * S)) / w < 2 ∧ (f (2 * (i / (2 * S)) + (i % (2 * S)) / w)).testBit ((i % (2 * S)) % w) = true := by
    rw [slotSum_testBit hS2 hslot_ltS]
    constructor
    · rintro ⟨hj, hb⟩
      have htb := (slotSum_testBit hw (fun k hk => hf (2 * (i / (2 * S)) + k) (by omega))).mp hb
      exact ⟨hj, htb.1, htb.2⟩
    · rintro ⟨hj, hk, hb⟩
      exact ⟨hj, (slotSum_testBit hw (fun k hk' => hf (2 * (i / (2 * S)) + k) (by omega))).mpr ⟨hk, hb⟩⟩
  have hx_rem_lt (i : ℕ) (hi : x.testBit i = true) : i % (2 * S) < 2 * w := by
    obtain ⟨_, hk, _⟩ := (hx_bit i).mp hi
    have hdm := Nat.div_add_mod (i % (2 * S)) w
    have hml := Nat.mod_lt (i % (2 * S)) hw
    have hle : w * ((i % (2 * S)) / w) ≤ w * 1 := Nat.mul_le_mul_left w (by omega)
    omega
  have hdisj : ∀ i, x.testBit i = true → (x.testBit (i + d) = false ∧ (d ≤ i → x.testBit (i - d) = false)) := by
    intro i hi
    have hrem := hx_rem_lt i hi
    have hdm := Nat.div_add_mod i (2 * S)
    have hno (n : ℕ) (hrem_ge : 2 * w ≤ n % (2 * S)) : x.testBit n = false := by
      cases h : x.testBit n with
      | false => rfl
      | true => exfalso; have := hx_rem_lt n h; omega
    refine ⟨hno (i + d) ?_, fun hle => hno (i - d) ?_⟩
    · have : i + d = (2 * S) * (i / (2 * S)) + (i % (2 * S) + d) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    · have hqpos : 0 < i / (2 * S) := by
        by_contra h0
        have hq0 : i / (2 * S) = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm; omega
      have : i - d = (2 * S) * (i / (2 * S) - 1) + (2 * S + i % (2 * S) - d) := by
        have h1 : (2 * S) * (i / (2 * S)) = (2 * S) * (i / (2 * S) - 1) + 2 * S := by
          conv_lhs => rw [show i / (2 * S) = (i / (2 * S) - 1) + 1 by omega]
          rw [Nat.mul_succ]
        omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have hmul : Nat.mul x (1 + 2 ^ d) = x ||| (x <<< d) := mul_disjoint_two hdisj
  have hmask_lt : ∀ r < 2 * M, 2 ^ w - 1 < 2 ^ S := fun _ _ =>
    (Nat.sub_lt (Nat.two_pow_pos w) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hfS : ∀ r < 2 * M, f r < 2 ^ S := fun r hr =>
    (hf r hr).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  change (Nat.mul x (1 + 2 ^ d) &&& slotSum S (2 * M) (fun _ => 2 ^ w - 1)).testBit i = true ↔ _
  rw [hmul, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
    Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    slotSum_testBit hS0 hmask_lt, slotSum_testBit hS0 hfS]
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  set t := i / S; set b := i % S
  have hib : S * t + b = i := Nat.div_add_mod i S
  have hblt : b < S := Nat.mod_lt i hS0
  set j := t / 2; set k := t % 2
  have htjk : 2 * j + k = t := Nat.div_add_mod t 2
  have hk2 : k < 2 := Nat.mod_lt t (by decide)
  have hSt : S * t = (2 * S) * j + S * k := by rw [← htjk]; ring
  have hSk_cases : (k = 0 → S * k = 0) ∧ (k = 1 → S * k = S) :=
    ⟨fun h => by rw [h, Nat.mul_zero], fun h => by rw [h, Nat.mul_one]⟩
  have hdiv_w (a : ℕ) (hbw : b < w) : (a * w + b) / w = a ∧ (a * w + b) % w = b :=
    ⟨by rw [Nat.mul_comm a w, Nat.mul_add_div hw, Nat.div_eq_of_lt hbw, Nat.add_zero],
     by rw [Nat.mul_comm a w, Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]⟩
  constructor
  · rintro ⟨hbits, htM, hbw⟩
    refine ⟨htM, ?_⟩
    rcases hbits with h0 | ⟨hd1, h1⟩
    · obtain ⟨_, _, hfb⟩ := (hx_bit i).mp h0
      have hrem := hx_rem_lt i h0
      have hk0 : k = 0 := by
        rcases (show k = 0 ∨ k = 1 by omega) with h | h
        · exact h
        · exfalso; have : i = (2 * S) * j + (S + b) := by have := hSk_cases.2 h; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem; omega
      have hi2 : i = (2 * S) * j + b := by have := hSk_cases.1 hk0; omega
      have hq2 : i / (2 * S) = j := by rw [hi2, Nat.mul_add_div hS2, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr2 : i % (2 * S) = b := by rw [hi2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq2, hr2, Nat.div_eq_of_lt hbw, Nat.mod_eq_of_lt hbw] at hfb
      rwa [show 2 * j + 0 = t by omega] at hfb
    · obtain ⟨_, _, hfb⟩ := (hx_bit (i - d)).mp h1
      have hrem := hx_rem_lt (i - d) h1
      have hk1 : k = 1 := by
        rcases (show k = 0 ∨ k = 1 by omega) with h | h
        · exfalso
          have hi0 : i = (2 * S) * j + b := by have := hSk_cases.1 h; omega
          have hjpos : 0 < j := by
            by_contra hj0; have : j = 0 := by omega
            rw [this, Nat.mul_zero, Nat.zero_add] at hi0; omega
          have : i - d = (2 * S) * (j - 1) + (2 * S + b - d) := by
            have h1 : (2 * S) * j = (2 * S) * (j - 1) + 2 * S := by conv_lhs => rw [show j = (j - 1) + 1 by omega]; rw [Nat.mul_succ]
            omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem; omega
        · exact h
      have hi2 : i - d = (2 * S) * j + (1 * w + b) := by have := hSk_cases.2 hk1; omega
      have hq2 : (i - d) / (2 * S) = j := by rw [hi2, Nat.mul_add_div hS2, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr2 : (i - d) % (2 * S) = 1 * w + b := by rw [hi2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq2, hr2, (hdiv_w 1 hbw).1, (hdiv_w 1 hbw).2] at hfb
      rwa [show 2 * j + 1 = t by omega] at hfb
  · rintro ⟨htM, hfb⟩
    have hbw : b < w := by
      by_contra hge
      have := Nat.testBit_lt_two_pow ((hf t htM).trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ b)))
      rw [this] at hfb; cases hfb
    refine ⟨?_, htM, hbw⟩
    rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
    · left; rw [hx_bit]
      have hi2 : i = (2 * S) * j + b := by have := hSk_cases.1 hk0; omega
      have hq2 : i / (2 * S) = j := by rw [hi2, Nat.mul_add_div hS2, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr2 : i % (2 * S) = b := by rw [hi2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq2, hr2, Nat.div_eq_of_lt hbw, Nat.mod_eq_of_lt hbw]
      exact ⟨by omega, by decide, by rwa [show 2 * j + 0 = t by omega]⟩
    · right
      have hi2 : i - d = (2 * S) * j + (1 * w + b) := by have := hSk_cases.2 hk1; omega
      refine ⟨by have := hSk_cases.2 hk1; omega, ?_⟩
      rw [hx_bit]
      have hq2 : (i - d) / (2 * S) = j := by rw [hi2, Nat.mul_add_div hS2, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr2 : (i - d) % (2 * S) = 1 * w + b := by rw [hi2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq2, hr2, (hdiv_w 1 hbw).1, (hdiv_w 1 hbw).2]
      exact ⟨by omega, by decide, by rwa [show 2 * j + 1 = t by omega]⟩

theorem mul_disjoint_three {x d : ℕ}
    (hd : ∀ i, x.testBit i = true → (x.testBit (i + d) = false ∧ (d ≤ i → x.testBit (i - d) = false) ∧
      x.testBit (i + 2 * d) = false ∧ (2 * d ≤ i → x.testBit (i - 2 * d) = false))) :
    x * (1 + 2 ^ d + 2 ^ (2 * d)) = x ||| (x <<< d) ||| (x <<< (2 * d)) := by
  have h1 : x * (1 + 2 ^ d + 2 ^ (2 * d)) = (x + x * 2 ^ d) + x * 2 ^ (2 * d) := by ring
  rw [h1, ← Nat.shiftLeft_eq x d, ← Nat.shiftLeft_eq x (2 * d)]
  have hand1 : x &&& (x <<< d) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    cases hx : x.testBit i with
    | false => simp
    | true =>
      by_cases hdi : d ≤ i
      · rw [decide_eq_true hdi, Bool.true_and, (hd i hx).2.1 hdi]; rfl
      · rw [decide_eq_false hdi]; simp
  have hor1 : x + (x <<< d) = x ||| (x <<< d) := (lor_eq_add_of_and_zero hand1).symm
  rw [hor1]
  have hand2 : (x ||| (x <<< d)) &&& (x <<< (2 * d)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases h2 : 2 * d ≤ i
    · rw [decide_eq_true h2, Bool.true_and]
      cases hxb : x.testBit (i - 2 * d) with
      | false => simp
      | true =>
        have h1f : x.testBit i = false := by
          have := (hd (i - 2 * d) hxb).2.2.1
          rwa [show i - 2 * d + 2 * d = i by omega] at this
        have h2f : x.testBit (i - d) = false := by
          have := (hd (i - 2 * d) hxb).1
          rwa [show i - 2 * d + d = i - d by omega] at this
        rw [h1f, h2f, Bool.and_false, Bool.false_or, Bool.false_and]
    · rw [decide_eq_false h2]; simp
  exact (lor_eq_add_of_and_zero hand2).symm

theorem mulSpread3_step {M w S : ℕ} {f : ℕ → ℕ}
    (hw : 0 < w) (h4w : 4 * w ≤ S) (hf : ∀ i < 3 * M, f i < 2 ^ w) :
    Nat.land
      (Nat.mul
        (slotSum (3 * S) M (fun j => slotSum w 3 (fun k => f (3 * j + k))))
        (1 + 2 ^ (S - w) + 2 ^ (2 * (S - w))))
      (slotSum S (3 * M) (fun _ => 2 ^ w - 1)) =
    slotSum S (3 * M) f := by
  set d := S - w
  set x := slotSum (3 * S) M (fun j => slotSum w 3 (fun k => f (3 * j + k)))
  have hS3 : 0 < 3 * S := by omega
  have hS0 : 0 < S := by omega
  have hslot_lt (j : ℕ) (hj : j < M) : slotSum w 3 (fun k => f (3 * j + k)) < 2 ^ (3 * w) := by
    simpa only [Nat.mul_comm 3 w] using slotSum_lt (w := w) (n := 3) (fun k hk => hf (3 * j + k) (by omega))
  have hslot_ltS (j : ℕ) (hj : j < M) : slotSum w 3 (fun k => f (3 * j + k)) < 2 ^ (3 * S) :=
    (hslot_lt j hj).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hx_bit (i : ℕ) :
      x.testBit i = true ↔
        i / (3 * S) < M ∧ (i % (3 * S)) / w < 3 ∧ (f (3 * (i / (3 * S)) + (i % (3 * S)) / w)).testBit ((i % (3 * S)) % w) = true := by
    rw [slotSum_testBit hS3 hslot_ltS]
    constructor
    · rintro ⟨hj, hb⟩
      have htb := (slotSum_testBit hw (fun k hk => hf (3 * (i / (3 * S)) + k) (by omega))).mp hb
      exact ⟨hj, htb.1, htb.2⟩
    · rintro ⟨hj, hk, hb⟩
      exact ⟨hj, (slotSum_testBit hw (fun k hk' => hf (3 * (i / (3 * S)) + k) (by omega))).mpr ⟨hk, hb⟩⟩
  have hx_rem_lt (i : ℕ) (hi : x.testBit i = true) : i % (3 * S) < 3 * w := by
    obtain ⟨_, hk, _⟩ := (hx_bit i).mp hi
    have hdm := Nat.div_add_mod (i % (3 * S)) w
    have hml := Nat.mod_lt (i % (3 * S)) hw
    have hle : w * ((i % (3 * S)) / w) ≤ w * 2 := Nat.mul_le_mul_left w (by omega)
    omega
  have hdisj : ∀ i, x.testBit i = true → (x.testBit (i + d) = false ∧ (d ≤ i → x.testBit (i - d) = false) ∧
      x.testBit (i + 2 * d) = false ∧ (2 * d ≤ i → x.testBit (i - 2 * d) = false)) := by
    intro i hi
    have hrem := hx_rem_lt i hi
    have hdm := Nat.div_add_mod i (3 * S)
    have hno (n : ℕ) (hrem_ge : 3 * w ≤ n % (3 * S)) : x.testBit n = false := by
      cases h : x.testBit n with
      | false => rfl
      | true => exfalso; have := hx_rem_lt n h; omega
    refine ⟨hno (i + d) ?_, fun hle => hno (i - d) ?_, hno (i + 2 * d) ?_, fun hle => hno (i - 2 * d) ?_⟩
    · have : i + d = (3 * S) * (i / (3 * S)) + (i % (3 * S) + d) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    · have hqpos : 0 < i / (3 * S) := by
        by_contra h0
        have hq0 : i / (3 * S) = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm; omega
      have : i - d = (3 * S) * (i / (3 * S) - 1) + (3 * S + i % (3 * S) - d) := by
        have h1 : (3 * S) * (i / (3 * S)) = (3 * S) * (i / (3 * S) - 1) + 3 * S := by
          conv_lhs => rw [show i / (3 * S) = (i / (3 * S) - 1) + 1 by omega]
          rw [Nat.mul_succ]
        omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    · have : i + 2 * d = (3 * S) * (i / (3 * S)) + (i % (3 * S) + 2 * d) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    · have hqpos : 0 < i / (3 * S) := by
        by_contra h0
        have hq0 : i / (3 * S) = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm; omega
      have : i - 2 * d = (3 * S) * (i / (3 * S) - 1) + (3 * S + i % (3 * S) - 2 * d) := by
        have h1 : (3 * S) * (i / (3 * S)) = (3 * S) * (i / (3 * S) - 1) + 3 * S := by
          conv_lhs => rw [show i / (3 * S) = (i / (3 * S) - 1) + 1 by omega]
          rw [Nat.mul_succ]
        omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have hmul : Nat.mul x (1 + 2 ^ d + 2 ^ (2 * d)) = x ||| (x <<< d) ||| (x <<< (2 * d)) :=
    mul_disjoint_three hdisj
  have hmask_lt : ∀ r < 3 * M, 2 ^ w - 1 < 2 ^ S := fun _ _ =>
    (Nat.sub_lt (Nat.two_pow_pos w) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hfS : ∀ r < 3 * M, f r < 2 ^ S := fun r hr =>
    (hf r hr).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  change (Nat.mul x (1 + 2 ^ d + 2 ^ (2 * d)) &&& slotSum S (3 * M) (fun _ => 2 ^ w - 1)).testBit i = true ↔ _
  rw [hmul, Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_iff, decide_eq_true_iff, slotSum_testBit hS0 hmask_lt, slotSum_testBit hS0 hfS]
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  set t := i / S; set b := i % S
  have hib : S * t + b = i := Nat.div_add_mod i S
  have hblt : b < S := Nat.mod_lt i hS0
  set j := t / 3; set k := t % 3
  have htjk : 3 * j + k = t := Nat.div_add_mod t 3
  have hk3 : k < 3 := Nat.mod_lt t (by decide)
  have hSt : S * t = (3 * S) * j + S * k := by rw [← htjk]; ring
  have hSk_cases : (k = 0 → S * k = 0) ∧ (k = 1 → S * k = S) ∧ (k = 2 → S * k = 2 * S) :=
    ⟨fun h => by rw [h, Nat.mul_zero], fun h => by rw [h, Nat.mul_one], fun h => by rw [h]; ring⟩
  have hdiv_w (a : ℕ) (hbw : b < w) : (a * w + b) / w = a ∧ (a * w + b) % w = b :=
    ⟨by rw [Nat.mul_comm a w, Nat.mul_add_div hw, Nat.div_eq_of_lt hbw, Nat.add_zero],
     by rw [Nat.mul_comm a w, Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]⟩
  constructor
  · rintro ⟨hbits, htM, hbw⟩
    refine ⟨htM, ?_⟩
    rcases hbits with (h0 | ⟨hd1, h1⟩) | ⟨hd2, h2⟩
    · obtain ⟨_, _, hfb⟩ := (hx_bit i).mp h0
      have hrem := hx_rem_lt i h0
      have hk0 : k = 0 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with h | h | h
        · exact h
        · exfalso; have : i = (3 * S) * j + (S + b) := by have := hSk_cases.2.1 h; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem; omega
        · exfalso; have : i = (3 * S) * j + (2 * S + b) := by have := hSk_cases.2.2 h; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem; omega
      have hi3 : i = (3 * S) * j + b := by have := hSk_cases.1 hk0; omega
      have hq3 : i / (3 * S) = j := by rw [hi3, Nat.mul_add_div hS3, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr3 : i % (3 * S) = b := by rw [hi3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq3, hr3, Nat.div_eq_of_lt hbw, Nat.mod_eq_of_lt hbw] at hfb
      rwa [show 3 * j + 0 = t by omega] at hfb
    · obtain ⟨_, _, hfb⟩ := (hx_bit (i - d)).mp h1
      have hrem := hx_rem_lt (i - d) h1
      have hk1 : k = 1 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with h | h | h
        · exfalso
          have hi0 : i = (3 * S) * j + b := by have := hSk_cases.1 h; omega
          have hjpos : 0 < j := by
            by_contra hj0; have : j = 0 := by omega
            rw [this, Nat.mul_zero, Nat.zero_add] at hi0; omega
          have : i - d = (3 * S) * (j - 1) + (3 * S + b - d) := by
            have h1 : (3 * S) * j = (3 * S) * (j - 1) + 3 * S := by conv_lhs => rw [show j = (j - 1) + 1 by omega]; rw [Nat.mul_succ]
            omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem; omega
        · exact h
        · exfalso
          have : i - d = (3 * S) * j + (2 * S + b - d) := by have := hSk_cases.2.2 h; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem; omega
      have hi3 : i - d = (3 * S) * j + (1 * w + b) := by have := hSk_cases.2.1 hk1; omega
      have hq3 : (i - d) / (3 * S) = j := by rw [hi3, Nat.mul_add_div hS3, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr3 : (i - d) % (3 * S) = 1 * w + b := by rw [hi3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq3, hr3, (hdiv_w 1 hbw).1, (hdiv_w 1 hbw).2] at hfb
      rwa [show 3 * j + 1 = t by omega] at hfb
    · obtain ⟨_, _, hfb⟩ := (hx_bit (i - 2 * d)).mp h2
      have hrem := hx_rem_lt (i - 2 * d) h2
      have hk2 : k = 2 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with h | h | h
        · exfalso
          have hi0 : i = (3 * S) * j + b := by have := hSk_cases.1 h; omega
          have hjpos : 0 < j := by
            by_contra hj0; have : j = 0 := by omega
            rw [this, Nat.mul_zero, Nat.zero_add] at hi0; omega
          have : i - 2 * d = (3 * S) * (j - 1) + (3 * S + b - 2 * d) := by
            have h1 : (3 * S) * j = (3 * S) * (j - 1) + 3 * S := by conv_lhs => rw [show j = (j - 1) + 1 by omega]; rw [Nat.mul_succ]
            omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem; omega
        · exfalso
          have hi1 : i = (3 * S) * j + (S + b) := by have := hSk_cases.2.1 h; omega
          have hjpos : 0 < j := by
            by_contra hj0; have : j = 0 := by omega
            rw [this, Nat.mul_zero, Nat.zero_add] at hi1; omega
          have : i - 2 * d = (3 * S) * (j - 1) + (2 * S + 2 * w + b) := by
            have h1 : (3 * S) * j = (3 * S) * (j - 1) + 3 * S := by conv_lhs => rw [show j = (j - 1) + 1 by omega]; rw [Nat.mul_succ]
            omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem; omega
        · exact h
      have hi3 : i - 2 * d = (3 * S) * j + (2 * w + b) := by have := hSk_cases.2.2 hk2; omega
      have hq3 : (i - 2 * d) / (3 * S) = j := by rw [hi3, Nat.mul_add_div hS3, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr3 : (i - 2 * d) % (3 * S) = 2 * w + b := by rw [hi3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq3, hr3, (hdiv_w 2 hbw).1, (hdiv_w 2 hbw).2] at hfb
      rwa [show 3 * j + 2 = t by omega] at hfb
  · rintro ⟨htM, hfb⟩
    have hbw : b < w := by
      by_contra hge
      have := Nat.testBit_lt_two_pow ((hf t htM).trans_le (Nat.pow_le_pow_right (by decide) (by omega : w ≤ b)))
      rw [this] at hfb; cases hfb
    refine ⟨?_, htM, hbw⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with hk0 | hk1 | hk2
    · left; left; rw [hx_bit]
      have hi3 : i = (3 * S) * j + b := by have := hSk_cases.1 hk0; omega
      have hq3 : i / (3 * S) = j := by rw [hi3, Nat.mul_add_div hS3, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr3 : i % (3 * S) = b := by rw [hi3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq3, hr3, Nat.div_eq_of_lt hbw, Nat.mod_eq_of_lt hbw]
      exact ⟨by omega, by decide, by rwa [show 3 * j + 0 = t by omega]⟩
    · left; right
      have hi3 : i - d = (3 * S) * j + (1 * w + b) := by have := hSk_cases.2.1 hk1; omega
      refine ⟨by have := hSk_cases.2.1 hk1; omega, ?_⟩
      rw [hx_bit]
      have hq3 : (i - d) / (3 * S) = j := by rw [hi3, Nat.mul_add_div hS3, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr3 : (i - d) % (3 * S) = 1 * w + b := by rw [hi3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq3, hr3, (hdiv_w 1 hbw).1, (hdiv_w 1 hbw).2]
      exact ⟨by omega, by decide, by rwa [show 3 * j + 1 = t by omega]⟩
    · right
      have hi3 : i - 2 * d = (3 * S) * j + (2 * w + b) := by have := hSk_cases.2.2 hk2; omega
      refine ⟨by have := hSk_cases.2.2 hk2; omega, ?_⟩
      rw [hx_bit]
      have hq3 : (i - 2 * d) / (3 * S) = j := by rw [hi3, Nat.mul_add_div hS3, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hr3 : (i - 2 * d) % (3 * S) = 2 * w + b := by rw [hi3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq3, hr3, (hdiv_w 2 hbw).1, (hdiv_w 2 hbw).2]
      exact ⟨by omega, by decide, by rwa [show 3 * j + 2 = t by omega]⟩

theorem v4_expandSuper2754_eq (g : ℕ → ℕ) (hg : ∀ i < 2754, g i < 2 ^ 13) :
    v4_expandSuper2754 mkExpand2754Ctx
      (slotSum 10368 17 (fun b => slotSum 13 162 (fun t => g (162 * b + t)))) =
      slotSum 64 2754 g := by
  unfold v4_expandSuper2754 mkExpand2754Ctx
  simp only [forceNat_eq]
  rw [repNBits_eq 6 34 _ 5184 (by decide), repNBits_eq 7 102 _ 1728 (by decide),
      repNBits_eq 9 306 _ 576 (by decide), repNBits_eq 10 918 _ 192 (by decide),
      repNBits_eq 12 2754 _ 64 (by decide)]
  simp only [shiftLeft_one_eq]
  let g3 (j : ℕ) := slotSum 13 3 (fun k => g (3 * j + k))
  let g9 (j : ℕ) := slotSum 39 3 (fun k => g3 (3 * j + k))
  let g27 (j : ℕ) := slotSum 117 3 (fun k => g9 (3 * j + k))
  let g81 (j : ℕ) := slotSum 351 3 (fun k => g27 (3 * j + k))
  have hg3_lt : ∀ j < 918, g3 j < 2 ^ 39 := fun j hj =>
    by simpa only [show 13 * 3 = 39 by decide] using slotSum_lt (w := 13) (n := 3) (fun k hk => hg (3 * j + k) (by omega))
  have hg9_lt : ∀ j < 306, g9 j < 2 ^ 117 := fun j hj =>
    by simpa only [show 39 * 3 = 117 by decide] using slotSum_lt (w := 39) (n := 3) (fun k hk => hg3_lt (3 * j + k) (by omega))
  have hg27_lt : ∀ j < 102, g27 j < 2 ^ 351 := fun j hj =>
    by simpa only [show 117 * 3 = 351 by decide] using slotSum_lt (w := 117) (n := 3) (fun k hk => hg9_lt (3 * j + k) (by omega))
  have hg81_lt : ∀ j < 34, g81 j < 2 ^ 1053 := fun j hj =>
    by simpa only [show 351 * 3 = 1053 by decide] using slotSum_lt (w := 351) (n := 3) (fun k hk => hg27_lt (3 * j + k) (by omega))
  have hstart : slotSum 10368 17 (fun b => slotSum 13 162 (fun t => g (162 * b + t))) =
      slotSum (2 * 5184) 17 (fun b => slotSum 1053 2 (fun k => g81 (2 * b + k))) := by
    rw [show 2 * 5184 = 10368 by decide]; apply slotSum_congr; intro b _
    have e0 : slotSum 1053 2 (fun k => g81 (2 * b + k)) = slotSum 351 6 (fun u => g27 (6 * b + u)) := by
      have hsub : (fun k => g81 (2 * b + k)) = (fun k => slotSum 351 3 (fun j => g27 (6 * b + (3 * k + j)))) := by
        funext k; dsimp only [g81]; apply slotSum_congr; intro j _; exact congrArg g27 (by ring)
      rw [hsub, show (1053 : ℕ) = 3 * 351 by decide, slotSum_nest3 351 2 (fun u => g27 (6 * b + u))]
    have e1 : slotSum 351 6 (fun u => g27 (6 * b + u)) = slotSum 117 18 (fun u => g9 (18 * b + u)) := by
      have hsub : (fun u => g27 (6 * b + u)) = (fun u => slotSum 117 3 (fun j => g9 (18 * b + (3 * u + j)))) := by
        funext u; dsimp only [g27]; apply slotSum_congr; intro j _; exact congrArg g9 (by ring)
      rw [hsub, show (351 : ℕ) = 3 * 117 by decide, slotSum_nest3 117 6 (fun u => g9 (18 * b + u))]
    have e2 : slotSum 117 18 (fun u => g9 (18 * b + u)) = slotSum 39 54 (fun u => g3 (54 * b + u)) := by
      have hsub : (fun u => g9 (18 * b + u)) = (fun u => slotSum 39 3 (fun j => g3 (54 * b + (3 * u + j)))) := by
        funext u; dsimp only [g9]; apply slotSum_congr; intro j _; exact congrArg g3 (by ring)
      rw [hsub, show (117 : ℕ) = 3 * 39 by decide, slotSum_nest3 39 18 (fun u => g3 (54 * b + u))]
    have e3 : slotSum 39 54 (fun u => g3 (54 * b + u)) = slotSum 13 162 (fun t => g (162 * b + t)) := by
      have hsub : (fun u => g3 (54 * b + u)) = (fun u => slotSum 13 3 (fun j => g (162 * b + (3 * u + j)))) := by
        funext u; dsimp only [g3]; apply slotSum_congr; intro j _; exact congrArg g (by ring)
      rw [hsub, show (39 : ℕ) = 3 * 13 by decide, slotSum_nest3 13 54 (fun t => g (162 * b + t))]
    rw [e0, e1, e2, e3]
  rw [hstart]
  have hs0 := mulSpread2_step (M := 17) (w := 1053) (S := 5184) (f := g81) (by decide) (by decide) hg81_lt
  have hs1 := mulSpread3_step (M := 34) (w := 351) (S := 1728) (f := g27) (by decide) (by decide) hg27_lt
  have hs2 := mulSpread3_step (M := 102) (w := 117) (S := 576) (f := g9) (by decide) (by decide) hg9_lt
  have hs3 := mulSpread3_step (M := 306) (w := 39) (S := 192) (f := g3) (by decide) (by decide) hg3_lt
  have hs4 := mulSpread3_step (M := 918) (w := 13) (S := 64) (f := g) (by decide) (by decide) hg
  rw [show 5184 - 1053 = 4131 by decide, show 2 * 17 = 34 by decide] at hs0
  rw [show 1728 - 351 = 1377 by decide, show 2 * 1377 = 2754 by decide, show 3 * 34 = 102 by decide, show 3 * 1728 = 5184 by decide] at hs1
  rw [show 576 - 117 = 459 by decide, show 2 * 459 = 918 by decide, show 3 * 102 = 306 by decide, show 3 * 576 = 1728 by decide] at hs2
  rw [show 192 - 39 = 153 by decide, show 2 * 153 = 306 by decide, show 3 * 306 = 918 by decide, show 3 * 192 = 576 by decide] at hs3
  rw [show 64 - 13 = 51 by decide, show 2 * 51 = 102 by decide, show 3 * 918 = 2754 by decide, show 3 * 64 = 192 by decide] at hs4
  have ha (a b : ℕ) : Nat.add a b = a + b := rfl
  have hsub (a b : ℕ) : Nat.sub a b = a - b := rfl
  simp only [ha, hsub]
  rw [hs0, hs1, hs2, hs3, hs4]

theorem filter_mod_card_le {K d r : ℕ} (_hd : 0 < d) :
    ((Finset.range K).filter (fun k => k % d = r)).card ≤ K / d + 1 := by
  have hinj : Set.InjOn (fun k => k / d) ↑((Finset.range K).filter (fun k => k % d = r)) := by
    intro a ha b hb hab
    dsimp only at hab
    have hma : a % d = r := (Finset.mem_filter.mp ha).2
    have hmb : b % d = r := (Finset.mem_filter.mp hb).2
    rw [← Nat.div_add_mod a d, ← Nat.div_add_mod b d, hab, hma, hmb]
  have hmaps : Set.MapsTo (fun k => k / d) ↑((Finset.range K).filter (fun k => k % d = r))
      ↑(Finset.range (K / d + 1)) := by
    intro k hk
    have hlt : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn (fun k => k / d) hmaps hinj

theorem filter_range_add_card (K len : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (K + len)).filter P).card =
      ((Finset.range K).filter P).card + ((Finset.range len).filter (fun j => P (K + j))).card := by
  simp only [Finset.card_filter, Finset.sum_range_add]

theorem filter_range_add_sum (K len : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) :
    (∑ k ∈ (Finset.range (K + len)).filter P, f k) =
      (∑ k ∈ (Finset.range K).filter P, f k) +
      (∑ j ∈ (Finset.range len).filter (fun j => P (K + j)), f (K + j)) := by
  simp only [Finset.sum_filter, Finset.sum_range_add]

noncomputable def branchRoughSum (K qp branch r : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range K).filter (fun k => k % qp = r), roughWeight (6 * k + branch)

theorem branchRoughSum_zero (qp branch r : ℕ) : branchRoughSum 0 qp branch r = 0 := by
  simp [branchRoughSum]

theorem branchRoughSum_add (K len qp branch r : ℕ) :
    branchRoughSum (K + len) qp branch r =
      branchRoughSum K qp branch r +
      ∑ j ∈ (Finset.range len).filter (fun j => (K + j) % qp = r), roughWeight (6 * (K + j) + branch) :=
  filter_range_add_sum K len (fun k => k % qp = r) (fun k => roughWeight (6 * k + branch))

theorem branchRoughSum_fold {K d m branch r0 : ℕ} (hd : 0 < d) (hm : 0 < m) (hr0 : r0 < d) :
    (∑ t ∈ Finset.range m, branchRoughSum K (d * m) branch (r0 + d * t)) =
      branchRoughSum K d branch r0 := by
  unfold branchRoughSum
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hkd : k % d = r0
  · have htd : (k % (d * m)) / d < m := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.mul_comm m d]
      exact Nat.mod_lt k (Nat.mul_pos hd hm)
    have ht_eq : r0 + d * ((k % (d * m)) / d) = k % (d * m) := by
      have h1 : (k % (d * m)) % d = r0 := by
        rw [Nat.mod_mod_of_dvd k (dvd_mul_right d m)]; exact hkd
      have h2 := Nat.div_add_mod (k % (d * m)) d
      omega
    rw [Finset.sum_eq_single ((k % (d * m)) / d)]
    · rw [ht_eq, ite_eq_left rfl, ite_eq_left hkd]
    · intro t _ hne
      have hne' : k % (d * m) ≠ r0 + d * t := by
        intro heq
        apply hne
        have : (r0 + d * t) / d = t := by
          rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr0, Nat.zero_add]
        rw [heq, this]
      rw [ite_eq_right hne']
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr htd))
  · rw [ite_eq_right hkd]
    apply Finset.sum_eq_zero
    intro t _
    have hne : k % (d * m) ≠ r0 + d * t := by
      intro heq
      apply hkd
      have : (k % (d * m)) % d = (r0 + d * t) % d := congrArg (· % d) heq
      rw [Nat.mod_mod_of_dvd k (dvd_mul_right d m), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0] at this
      exact this
    rw [ite_eq_right hne]

theorem residueRange_eq_twoBranches (K q a : ℕ) (_hq : 0 < q) (ha : a < q) :
    (∑ n ∈ residueRange (6 * K) q a, roughWeight n) =
      (∑ k ∈ (Finset.range K).filter (fun k => (6 * k + 1) % q = a), roughWeight (6 * k + 1)) +
      (∑ k ∈ (Finset.range K).filter (fun k => (6 * k + 5) % q = a), roughWeight (6 * k + 5)) := by
  classical
  let S := (residueRange (6 * K) q a).filter (fun n => cutoff < n.minFac)
  have hS : (∑ n ∈ residueRange (6 * K) q a, roughWeight n) = ∑ n ∈ S, roughWeight n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    unfold roughWeight; split <;> rfl
  let S1 := S.filter (fun n => n % 6 = 1)
  let S5 := S.filter (fun n => n % 6 = 5)
  have hpart : S = S1 ∪ S5 := by
    ext n; simp only [S1, S5, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn; rcases roughWeight_mod_six (Finset.mem_filter.mp hn).2 with h | h
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, h⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdisj : Disjoint S1 S5 := Finset.disjoint_filter.mpr fun _ _ h1 h5 => by omega
  rw [hS, hpart, Finset.sum_union hdisj]
  have hbranch (r : ℕ) (hr : r = 1 ∨ r = 5) :
      (∑ n ∈ S.filter (fun n => n % 6 = r), roughWeight n) =
        ∑ k ∈ (Finset.range K).filter (fun k => (6 * k + r) % q = a), roughWeight (6 * k + r) := by
    let T := ((Finset.range K).filter (fun k => (6 * k + r) % q = a)).filter (fun k => cutoff < (6 * k + r).minFac)
    have hR : (∑ k ∈ (Finset.range K).filter (fun k => (6 * k + r) % q = a), roughWeight (6 * k + r)) =
        ∑ k ∈ T, roughWeight (6 * k + r) := by
      dsimp only [T]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro k _
      unfold roughWeight; split <;> rfl
    rw [hR]
    refine Finset.sum_bij' (fun n _ => n / 6) (fun k _ => 6 * k + r) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hS', h6⟩ := Finset.mem_filter.mp hn
      obtain ⟨hres, hmin⟩ := Finset.mem_filter.mp hS'
      obtain ⟨hle, hmod⟩ := mem_residueRange.mp hres
      change n % q = a % q at hmod
      rw [Nat.mod_eq_of_lt ha] at hmod
      have hne : n ≠ 6 * K := by intro e; rw [e] at h6; rcases hr with rfl | rfl <;> omega
      have hlt : n < 6 * K := by omega
      have heq : 6 * (n / 6) + r = n := by have := Nat.div_add_mod n 6; omega
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨by omega, by rwa [heq]⟩, by rwa [heq]⟩
    · intro k hk
      obtain ⟨hk1, hmin⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkr, hmod⟩ := Finset.mem_filter.mp hk1
      have hlt : k < K := Finset.mem_range.mp hkr
      simp only [S, Finset.mem_filter, mem_residueRange]
      refine ⟨⟨⟨by rcases hr with rfl | rfl <;> omega, ?_⟩, hmin⟩, by rcases hr with rfl | rfl <;> omega⟩
      change (6 * k + r) % q = a % q
      rw [Nat.mod_eq_of_lt ha]; exact hmod
    · intro n hn
      have h6 := (Finset.mem_filter.mp hn).2
      have := Nat.div_add_mod n 6; omega
    · intro k _
      rcases hr with rfl | rfl <;> omega
    · intro n hn
      have h6 := (Finset.mem_filter.mp hn).2
      have : 6 * (n / 6) + r = n := by have := Nat.div_add_mod n 6; omega
      rw [this]
  rw [hbranch 1 (Or.inl rfl), hbranch 5 (Or.inr rfl)]

theorem rawBit_extract_window {c b0 r len m : ℕ} (hm : m = 2 ^ len - 1)
    (hc : ∀ j < len, c.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (b0 + j) + r) :
    let s := Nat.xor m (Nat.land c m)
    s < 2 ^ len ∧ ∀ j < len, s.testBit j = true ↔ ∀ e ∈ seeds2160, ¬(e.1 ∣ 6 * (b0 + j) + r) := by
  subst hm
  dsimp only
  have hlt1 : 2 ^ len - 1 < 2 ^ len := Nat.sub_lt (Nat.two_pow_pos len) Nat.one_pos
  have hlt2 : (c &&& (2 ^ len - 1)) < 2 ^ len := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos len)
  refine ⟨Nat.xor_lt_two_pow hlt1 hlt2, fun j hj => ?_⟩
  change ((2 ^ len - 1) ^^^ (c &&& (2 ^ len - 1))).testBit j = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj,
    Bool.and_true, Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hc j hj]
  simp only [not_exists, not_and]

theorem splitWindow_bits_m {c b0 r halfBits hMask : ℕ} (hm : hMask = 2 ^ halfBits - 1)
    (hc : ∀ j < 2 * halfBits, c.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (b0 + j) + r) :
    (∀ j < halfBits, (Nat.land c hMask).testBit j = true ↔
      ∃ e ∈ seeds2160, e.1 ∣ 6 * (b0 + j) + r) ∧
    (∀ j < halfBits, (Nat.shiftRight c halfBits).testBit j = true ↔
      ∃ e ∈ seeds2160, e.1 ∣ 6 * ((b0 + halfBits) + j) + r) := by
  subst hm
  constructor
  · intro j hj
    change (c &&& (2 ^ halfBits - 1)).testBit j = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
    exact hc j (by omega)
  · intro j hj
    change (c >>> halfBits).testBit j = true ↔ _
    rw [Nat.testBit_shiftRight, Nat.add_assoc]
    exact hc (halfBits + j) (by omega)

theorem splitWindow_bits {c b0 r halfBits : ℕ}
    (hc : ∀ j < 2 * halfBits, c.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (b0 + j) + r) :
    (∀ j < halfBits, (Nat.land c (Nat.sub (2 ^ halfBits) 1)).testBit j = true ↔
      ∃ e ∈ seeds2160, e.1 ∣ 6 * (b0 + j) + r) ∧
    (∀ j < halfBits, (Nat.shiftRight c halfBits).testBit j = true ↔
      ∃ e ∈ seeds2160, e.1 ∣ 6 * ((b0 + halfBits) + j) + r) :=
  splitWindow_bits_m rfl hc

theorem rot_cnt_eq_len {qp len kStart s : ℕ} (hqp : 0 < qp) (hcap : len / qp + 1 < 2 ^ 13 - 1) :
    let cntGlobal (r : ℕ) := ∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = r), if s.testBit j then 1 else 0
    (∀ r < qp, cntGlobal r < 2 ^ 13) ∧
    rotW 13 qp (2 ^ (13 * qp) - 1) ((slotSum 13 len (fun i => if s.testBit i then 1 else 0)) % (2 ^ (13 * qp) - 1)) (kStart % qp) =
      slotSum 13 qp cntGlobal := by
  dsimp only
  let cntLocal (u : ℕ) := ∑ j ∈ (Finset.range len).filter (fun j => j % qp = u), if s.testBit j then 1 else 0
  let cntGlobal (r : ℕ) := ∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = r), if s.testBit j then 1 else 0
  have hcl_lt (u : ℕ) : cntLocal u < 2 ^ 13 - 1 := by
    have h1 : cntLocal u ≤ ((Finset.range len).filter (fun j => j % qp = u)).card := by
      dsimp only [cntLocal]
      calc _ ≤ ∑ _j ∈ (Finset.range len).filter (fun j => j % qp = u), 1 := Finset.sum_le_sum fun _ _ => by split <;> decide
        _ = _ := by simp
    have h2 := filter_mod_card_le (K := len) (d := qp) (r := u) hqp
    omega
  have hsh : kStart % qp < qp := Nat.mod_lt kStart hqp
  have hshift_eq (r : ℕ) (hr : r < qp) : cntLocal ((r + qp - kStart % qp) % qp) = cntGlobal r := by
    dsimp only [cntLocal, cntGlobal]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j
    simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    have hlt1 := Nat.mod_lt kStart hqp; have hlt2 := Nat.mod_lt j hqp
    set a := kStart % qp; set b := j % qp
    constructor
    · intro h1; have h2 : (a + b) % qp = r := by
        rw [h1]; by_cases hle : a ≤ r
        · rw [show (r + qp - a) % qp = r - a by rw [show r + qp - a = (r - a) + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
              show a + (r - a) = r by omega, Nat.mod_eq_of_lt hr]
        · rw [Nat.mod_eq_of_lt (by omega : r + qp - a < qp), show a + (r + qp - a) = r + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      rwa [← Nat.add_mod] at h2
    · intro h2; have hd : (a + b) % qp = r := by rw [← Nat.add_mod]; exact h2
      by_cases hle : a ≤ r
      · have hb : b = r - a := by
          by_cases hsum : a + b < qp
          · rw [Nat.mod_eq_of_lt hsum] at hd; omega
          · have : (a + b) % qp = a + b - qp := by conv_lhs => rw [show a + b = (a + b - qp) + qp by omega]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hb, show r + qp - a = (r - a) + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hb : b = r + qp - a := by
          by_cases hsum : a + b < qp
          · rw [Nat.mod_eq_of_lt hsum] at hd; omega
          · have : (a + b) % qp = a + b - qp := by conv_lhs => rw [show a + b = (a + b - qp) + qp by omega]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hb, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun r hr => ?_, ?_⟩
  · change cntGlobal r < 2 ^ 13; rw [← hshift_eq r hr]; exact (hcl_lt _).trans (by decide)
  · rw [slotSum_poly_mod hqp _ (fun u _ => hcl_lt u),
        rotW_slotSum (by decide : 0 < 13) hsh (fun u _ => (hcl_lt u).trans (by decide))]
    exact slotSum_congr hshift_eq

theorem rot_comb_eq_len {qp sh5 len kStart s1 s5 : ℕ}
    (hqp : 25 ≤ qp) (hsh5 : sh5 < qp) (hlen : len ≤ 65536) :
    let c1 (r : ℕ) := ∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = r), if s1.testBit j then 1 else 0
    let c5 (r : ℕ) := ∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = r), if s5.testBit j then 1 else 0
    let cComb (r : ℕ) := c1 r + c5 ((r + qp - sh5) % qp)
    let u1 := (slotSum 13 len (fun i => if s1.testBit i then 1 else 0)) % (2 ^ (13 * qp) - 1)
    let u5 := (slotSum 13 len (fun i => if s5.testBit i then 1 else 0)) % (2 ^ (13 * qp) - 1)
    (∀ r < qp, cComb r < 2 ^ 13) ∧
    rotW 13 qp (2 ^ (13 * qp) - 1) (Nat.add u1 (rotW 13 qp (2 ^ (13 * qp) - 1) u5 sh5)) (kStart % qp) =
      slotSum 13 qp cComb := by
  dsimp only; have hqp_pos : 0 < qp := by omega
  let l1 (u : ℕ) := ∑ j ∈ (Finset.range len).filter (fun j => j % qp = u), if s1.testBit j then 1 else 0
  let l5 (u : ℕ) := ∑ j ∈ (Finset.range len).filter (fun j => j % qp = u), if s5.testBit j then 1 else 0
  have hl_le (s : ℕ) (u : ℕ) : (∑ j ∈ (Finset.range len).filter (fun j => j % qp = u), if s.testBit j then 1 else 0) ≤ 2622 := by
    have h1 : (∑ j ∈ (Finset.range len).filter (fun j => j % qp = u), if s.testBit j then 1 else 0) ≤
        ((Finset.range len).filter (fun j => j % qp = u)).card := by
      calc _ ≤ ∑ _j ∈ (Finset.range len).filter (fun j => j % qp = u), 1 := Finset.sum_le_sum fun _ _ => by split <;> decide
        _ = _ := by simp
    have h2 := filter_mod_card_le (K := len) (d := qp) (r := u) hqp_pos
    have h3 : len / qp ≤ 65536 / qp := Nat.div_le_div_right hlen
    have h4 : 65536 / qp ≤ 65536 / 25 := Nat.div_le_div_left hqp (by decide)
    have h5 : 65536 / 25 + 1 = 2622 := by decide
    omega
  have hl1_lt (u : ℕ) : l1 u < 2 ^ 13 - 1 := (hl_le s1 u).trans_lt (by decide)
  have hl5_lt (u : ℕ) : l5 u < 2 ^ 13 - 1 := (hl_le s5 u).trans_lt (by decide)
  have hcomb_lt (u : ℕ) : l1 u + l5 ((u + qp - sh5) % qp) < 2 ^ 13 := by
    have h1 := hl_le s1 u; have h2 := hl_le s5 ((u + qp - sh5) % qp); dsimp only [l1, l5]; omega
  have hshift (s : ℕ) (r : ℕ) (hr : r < qp) :
      (∑ j ∈ (Finset.range len).filter (fun j => j % qp = (r + qp - kStart % qp) % qp), if s.testBit j then 1 else 0) =
      (∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = r), if s.testBit j then 1 else 0) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    have hlt1 := Nat.mod_lt kStart hqp_pos; have hlt2 := Nat.mod_lt j hqp_pos
    set a := kStart % qp; set b := j % qp
    constructor
    · intro h1; have h2 : (a + b) % qp = r := by
        rw [h1]; by_cases hle : a ≤ r
        · rw [show (r + qp - a) % qp = r - a by rw [show r + qp - a = (r - a) + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
              show a + (r - a) = r by omega, Nat.mod_eq_of_lt hr]
        · rw [Nat.mod_eq_of_lt (by omega : r + qp - a < qp), show a + (r + qp - a) = r + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      rwa [← Nat.add_mod] at h2
    · intro h2; have hd : (a + b) % qp = r := by rw [← Nat.add_mod]; exact h2
      by_cases hle : a ≤ r
      · have hb : b = r - a := by
          by_cases hsum : a + b < qp
          · rw [Nat.mod_eq_of_lt hsum] at hd; omega
          · have : (a + b) % qp = a + b - qp := by conv_lhs => rw [show a + b = (a + b - qp) + qp by omega]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hb, show r + qp - a = (r - a) + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hb : b = r + qp - a := by
          by_cases hsum : a + b < qp
          · rw [Nat.mod_eq_of_lt hsum] at hd; omega
          · have : (a + b) % qp = a + b - qp := by conv_lhs => rw [show a + b = (a + b - qp) + qp by omega]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hb, Nat.mod_eq_of_lt (by omega)]
  have hsub2 (r : ℕ) (hr : r < qp) : ((r + qp - kStart % qp) % qp + qp - sh5) % qp = ((r + qp - sh5) % qp + qp - kStart % qp) % qp := by
    have hk := Nat.mod_lt kStart hqp_pos; set a := kStart % qp
    have hadd_eq : (((r + qp - a) % qp + qp - sh5) % qp + (a + sh5)) % qp = (((r + qp - sh5) % qp + qp - a) % qp + (a + sh5)) % qp := by
      have step1 (x y : ℕ) (hx : x < qp) (hy : y < qp) : ((x + qp - y) % qp + y) % qp = x := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show x + qp - y + y = x + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      have lhs1 : (((r + qp - a) % qp + qp - sh5) % qp + (a + sh5)) % qp = r := by
        rw [show ((r + qp - a) % qp + qp - sh5) % qp + (a + sh5) = (((r + qp - a) % qp + qp - sh5) % qp + sh5) + a by omega,
            Nat.add_mod _ a, step1 _ sh5 (Nat.mod_lt _ hqp_pos) hsh5, Nat.add_mod_mod, Nat.mod_add_mod,
            show r + qp - a + a = r + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      have rhs1 : (((r + qp - sh5) % qp + qp - a) % qp + (a + sh5)) % qp = r := by
        rw [show ((r + qp - sh5) % qp + qp - a) % qp + (a + sh5) = (((r + qp - sh5) % qp + qp - a) % qp + a) + sh5 by omega,
            Nat.add_mod _ sh5, step1 _ a (Nat.mod_lt _ hqp_pos) hk, Nat.add_mod_mod, Nat.mod_add_mod,
            show r + qp - sh5 + sh5 = r + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      rw [lhs1, rhs1]
    have hcancel := Nat.ModEq.add_right_cancel' (a + sh5) hadd_eq
    change _ % qp = _ % qp at hcancel
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hqp_pos), Nat.mod_eq_of_lt (Nat.mod_lt _ hqp_pos)] at hcancel
  have hcm (r : ℕ) (hr : r < qp) : l1 ((r + qp - kStart % qp) % qp) + l5 (((r + qp - kStart % qp) % qp + qp - sh5) % qp) =
      (∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = r), if s1.testBit j then 1 else 0) +
      (∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = (r + qp - sh5) % qp), if s5.testBit j then 1 else 0) := by
    rw [hsub2 r hr]; exact congrArg₂ (· + ·) (hshift s1 r hr) (hshift s5 _ (Nat.mod_lt _ hqp_pos))
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [← hcm r hr]; exact hcomb_lt _
  · rw [slotSum_poly_mod hqp_pos _ (fun u _ => hl1_lt u), slotSum_poly_mod hqp_pos _ (fun u _ => hl5_lt u),
        rotW_slotSum (by decide : 0 < 13) hsh5 (fun u _ => (hl5_lt u).trans (by decide))]
    change rotW 13 qp (2 ^ (13 * qp) - 1) (slotSum 13 qp l1 + slotSum 13 qp (fun u => l5 ((u + qp - sh5) % qp))) (kStart % qp) = _
    rw [slotSum_add, rotW_slotSum (by decide : 0 < 13) (Nat.mod_lt kStart hqp_pos) (fun u _ => hcomb_lt u)]
    exact slotSum_congr hcm

def leafOk (lf : MaxModLeaf) : Bool :=
  Nat.ble 3 lf.Q && Nat.ble lf.Q 105 &&
  Nat.beq lf.phi lf.Q.totient &&
  Nat.ble 10 lf.H &&
  Nat.blt lf.bin1 17 && Nat.ble (Nat.add lf.off1 lf.H) 162 &&
  if lf.isComb then
    Nat.ble 25 lf.H && Nat.blt lf.sh5 lf.H &&
    Nat.beq (Nat.mod (Nat.add (Nat.mul 6 lf.sh5) 1) lf.Q) (Nat.mod 5 lf.Q) &&
    ((Nat.beq (Nat.mod lf.Q 2) 1 && !Nat.beq (Nat.mod lf.Q 3) 0 && Nat.beq lf.H lf.Q) ||
     (Nat.beq (Nat.mod lf.Q 4) 0 && !Nat.beq (Nat.mod lf.Q 3) 0 && Nat.beq lf.H (Nat.div lf.Q 2)))
  else
    Nat.blt lf.bin5 17 && Nat.ble (Nat.add lf.off5 lf.H) 162 &&
    ((Nat.beq (Nat.mod lf.Q 2) 1 && Nat.beq (Nat.mod lf.Q 3) 0 && Nat.beq lf.H (Nat.div lf.Q 3)) ||
     (Nat.beq (Nat.mod lf.Q 4) 0 && Nat.beq (Nat.mod lf.Q 3) 0 && Nat.beq lf.H (Nat.div lf.Q 6)))

def slicesDisjointCheck : Bool :=
  (List.range 17).all fun b =>
    (List.range 162).all fun t =>
      Nat.ble ((sliceList.filter fun sl =>
        Nat.beq sl.bin b && Nat.ble sl.off t && Nat.blt t (Nat.add sl.off sl.H)).length) 1

set_option maxRecDepth 65536 in
private def layoutOkBox : PLift ((maxModLeaves.all leafOk && slicesDisjointCheck) = true) :=
  ⟨by decide +kernel⟩

theorem maxModLeaves_ok : ∀ lf ∈ maxModLeaves, leafOk lf = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp layoutOkBox.down).1

theorem slicesDisjoint_ok : ∀ b < 17, ∀ t < 162,
    (sliceList.filter fun sl =>
      Nat.beq sl.bin b && Nat.ble sl.off t && Nat.blt t (Nat.add sl.off sl.H)).length ≤ 1 := by
  have h := (Bool.and_eq_true_iff.mp layoutOkBox.down).2
  unfold slicesDisjointCheck at h
  intro b hb t ht
  have h1 := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
  exact Nat.ble_eq.mp h2

theorem mkRemTreeGo_wf : ∀ (fuel : ℕ) (xs : List MaxModLeaf),
    0 < xs.length → xs.length ≤ 2 ^ fuel →
    (mkRemTreeGo fuel xs).wf ∧ (mkRemTreeGo fuel xs).leaves = xs := by
  intro fuel; induction fuel with
  | zero =>
    intro xs hpos hle
    match xs with
    | [] => simp at hpos
    | [lf] =>
      unfold mkRemTreeGo RemTree.wf RemTree.leaves
      exact ⟨two_pow_sub_one_eq _, rfl⟩
    | _ :: _ :: _ => simp at hle
  | succ fuel ih =>
    intro xs hpos hle
    match xs with
    | [] => simp at hpos
    | [lf] =>
      unfold mkRemTreeGo RemTree.wf RemTree.leaves
      exact ⟨two_pow_sub_one_eq _, rfl⟩
    | a :: b :: rest =>
      unfold mkRemTreeGo
      set ys := a :: b :: rest
      have hlen2 : 2 ≤ ys.length := by simp [ys]
      have hhalf_pos : 0 < ys.length / 2 := by omega
      have htake_len : (ys.take (ys.length / 2)).length = ys.length / 2 :=
        List.length_take_of_le (by omega)
      have hdrop_len : (ys.drop (ys.length / 2)).length = ys.length - ys.length / 2 :=
        List.length_drop
      have htake_le : (ys.take (ys.length / 2)).length ≤ 2 ^ fuel := by
        rw [htake_len]; rw [pow_succ'] at hle; omega
      have hdrop_le : (ys.drop (ys.length / 2)).length ≤ 2 ^ fuel := by
        rw [hdrop_len]; rw [pow_succ'] at hle; omega
      have ihL := ih (ys.take (ys.length / 2)) (by omega) htake_le
      have ihR := ih (ys.drop (ys.length / 2)) (by omega) hdrop_le
      refine ⟨⟨dvd_mul_right _ _, dvd_mul_left _ _, ihL.1, ihR.1⟩, ?_⟩
      unfold RemTree.leaves
      change (mkRemTreeGo fuel (ys.take (ys.length / 2))).leaves ++
        (mkRemTreeGo fuel (ys.drop (ys.length / 2))).leaves = ys
      rw [ihL.2, ihR.2, List.take_append_drop]

theorem mkRemTree_wf : (mkRemTree maxModLeaves).wf ∧ (mkRemTree maxModLeaves).leaves = maxModLeaves :=
  mkRemTreeGo_wf 8 maxModLeaves (by decide) (by decide)

def sliceCnt (kStart len s1 s5 : ℕ) (sl : SliceSpec) (r : ℕ) : ℕ :=
  if sl.kind = 0 then
    (∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % sl.H = r), if s1.testBit j then 1 else 0) +
    (∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % sl.H = (r + sl.H - sl.sh5) % sl.H), if s5.testBit j then 1 else 0)
  else if sl.kind = 1 then
    ∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % sl.H = r), if s1.testBit j then 1 else 0
  else
    ∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % sl.H = r), if s5.testBit j then 1 else 0

theorem sliceTerm_eq_slotSum {sl : SliceSpec} {f : ℕ → ℕ}
    (hb : sl.bin < 17) (hoff : sl.off + sl.H ≤ 162) :
    slotSum 13 sl.H f * 2 ^ sl.bitPos13 =
      slotSum 10368 17 (fun b => slotSum 13 162 (fun t =>
        if b = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H then f (t - sl.off) else 0)) := by
  symm
  unfold slotSum SliceSpec.bitPos13
  rw [Finset.sum_eq_single sl.bin]
  · have hinner : (∑ t ∈ Finset.range 162,
        (if sl.bin = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H then f (t - sl.off) else 0) * 2 ^ (13 * t)) =
        (∑ r ∈ Finset.range sl.H, f r * 2 ^ (13 * r)) * 2 ^ (13 * sl.off) := by
      have hsub : (Finset.range 162).filter (fun t => sl.off ≤ t ∧ t < sl.off + sl.H) =
          (Finset.range sl.H).image (fun r => sl.off + r) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨t - sl.off, by omega, by omega⟩
        · rintro ⟨r, hr, rfl⟩; exact ⟨by omega, by omega, by omega⟩
      have hfilt : (∑ t ∈ Finset.range 162,
          (if sl.bin = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H then f (t - sl.off) else 0) * 2 ^ (13 * t)) =
          ∑ t ∈ (Finset.range 162).filter (fun t => sl.off ≤ t ∧ t < sl.off + sl.H),
            f (t - sl.off) * 2 ^ (13 * t) := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro t _
        by_cases hc : sl.off ≤ t ∧ t < sl.off + sl.H
        · simp [hc]
        · simp [hc]
      rw [hfilt, hsub, Finset.sum_image (fun x _ y _ h => by omega), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      rw [Nat.add_sub_cancel_left, Nat.mul_assoc, ← pow_add, show 13 * (sl.off + r) = 13 * r + 13 * sl.off by ring]
    dsimp only
    rw [hinner, Nat.mul_assoc, ← pow_add, Nat.add_comm (13 * sl.off)]
  · intro b _ hne
    dsimp only
    have hz : ∀ t ∈ Finset.range 162,
        (if b = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H then f (t - sl.off) else 0) * 2 ^ (13 * t) = 0 := by
      intro t _; simp [hne]
    rw [Finset.sum_eq_zero hz, Nat.zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hb))

theorem evalAccum_eq_sum (kStart len s1 s5 : ℕ) (hlen : len ≤ 65536) :
    ∀ (t : RemTree) (x1 x5 acc : ℕ),
      t.wf →
      (∀ lf ∈ t.leaves, lf ∈ maxModLeaves) →
      x1 % t.modVal = slotSum 13 len (fun i => if s1.testBit i then 1 else 0) % t.modVal →
      x5 % t.modVal = slotSum 13 len (fun i => if s5.testBit i then 1 else 0) % t.modVal →
      t.evalAccum kStart x1 x5 acc =
        acc + ((t.leaves.flatMap leafSlices).map fun sl =>
          slotSum 13 sl.H (sliceCnt kStart len s1 s5 sl) * 2 ^ sl.bitPos13).sum := by
  intro t; induction t with
  | leaf lf m =>
    intro x1 x5 acc hwf hmem hx1 hx5
    have hlf_ok := maxModLeaves_ok lf (hmem lf (List.mem_cons_self ..))
    unfold leafOk at hlf_ok
    have hm : m = 2 ^ (13 * lf.H) - 1 := hwf
    have hH10 : 10 ≤ lf.H := by
      simp only [Bool.and_eq_true, Nat.ble_eq] at hlf_ok; omega
    have hcap : len / lf.H + 1 < 2 ^ 13 - 1 := by
      have h1 : len / lf.H ≤ 65536 / lf.H := Nat.div_le_div_right hlen
      have h2 : 65536 / lf.H ≤ 65536 / 10 := Nat.div_le_div_left hH10 (by decide)
      omega
    unfold RemTree.evalAccum RemTree.leaves RemTree.modVal at *
    have hmod1 : Nat.mod x1 m = slotSum 13 len (fun i => if s1.testBit i then 1 else 0) % (2 ^ (13 * lf.H) - 1) := by
      change x1 % m = _; rw [hx1, hm]
    have hmod5 : Nat.mod x5 m = slotSum 13 len (fun i => if s5.testBit i then 1 else 0) % (2 ^ (13 * lf.H) - 1) := by
      change x5 % m = _; rw [hx5, hm]
    cases hc : lf.isComb with
    | true =>
      rw [hc] at hlf_ok
      simp only [ite_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hlf_ok
      have hH25 : 25 ≤ lf.H := hlf_ok.2.1.1.1
      have hsh5 : lf.sh5 < lf.H := hlf_ok.2.1.1.2
      have hrc := (rot_comb_eq_len (s1 := s1) (s5 := s5) (kStart := kStart) hH25 hsh5 hlen).2
      dsimp only at hrc
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, leafSlices, hc, ite_true,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, forceNat_eq]
      change acc + (rotW 13 lf.H m (Nat.add (Nat.mod x1 m) (rotW 13 lf.H m (Nat.mod x5 m) lf.sh5)) (kStart % lf.H) <<< (10368 * lf.bin1 + 13 * lf.off1)) = _
      rw [hmod1, hmod5, hm, hrc, Nat.shiftLeft_eq]
      rfl
    | false =>
      rw [hc] at hlf_ok
      have hr1 := (rot_cnt_eq_len (s := s1) (kStart := kStart) (by omega) hcap).2
      have hr5 := (rot_cnt_eq_len (s := s5) (kStart := kStart) (by omega) hcap).2
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, leafSlices, hc, Bool.false_eq_true, ite_false,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, forceNat_eq]
      change acc + (rotW 13 lf.H m (Nat.mod x1 m) (kStart % lf.H) <<< (10368 * lf.bin1 + 13 * lf.off1)) +
        (rotW 13 lf.H m (Nat.mod x5 m) (kStart % lf.H) <<< (10368 * lf.bin5 + 13 * lf.off5)) = _
      rw [hmod1, hmod5, hm, hr1, hr5, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_assoc]
      rfl
  | node m l r ihL ihR =>
    intro x1 x5 acc hwf hmem hx1 hx5
    obtain ⟨hdl, hdr, hwfl, hwfr⟩ := hwf
    dsimp only [RemTree.evalAccum, RemTree.leaves, RemTree.modVal] at hmem hx1 hx5 ⊢
    simp only [forceNat_eq]
    have hx1L : Nat.mod x1 m % l.modVal = slotSum 13 len (fun i => if s1.testBit i then 1 else 0) % l.modVal := by
      change (x1 % m) % l.modVal = _
      rw [Nat.mod_mod_of_dvd x1 hdl, ← Nat.mod_mod_of_dvd x1 hdl, hx1, Nat.mod_mod_of_dvd _ hdl]
    have hx5L : Nat.mod x5 m % l.modVal = slotSum 13 len (fun i => if s5.testBit i then 1 else 0) % l.modVal := by
      change (x5 % m) % l.modVal = _
      rw [Nat.mod_mod_of_dvd x5 hdl, ← Nat.mod_mod_of_dvd x5 hdl, hx5, Nat.mod_mod_of_dvd _ hdl]
    have hx1R : Nat.mod x1 m % r.modVal = slotSum 13 len (fun i => if s1.testBit i then 1 else 0) % r.modVal := by
      change (x1 % m) % r.modVal = _
      rw [Nat.mod_mod_of_dvd x1 hdr, ← Nat.mod_mod_of_dvd x1 hdr, hx1, Nat.mod_mod_of_dvd _ hdr]
    have hx5R : Nat.mod x5 m % r.modVal = slotSum 13 len (fun i => if s5.testBit i then 1 else 0) % r.modVal := by
      change (x5 % m) % r.modVal = _
      rw [Nat.mod_mod_of_dvd x5 hdr, ← Nat.mod_mod_of_dvd x5 hdr, hx5, Nat.mod_mod_of_dvd _ hdr]
    have hmemL : ∀ lf ∈ l.leaves, lf ∈ maxModLeaves := fun lf h => hmem lf (List.mem_append_left _ h)
    have hmemR : ∀ lf ∈ r.leaves, lf ∈ maxModLeaves := fun lf h => hmem lf (List.mem_append_right _ h)
    rw [ihL _ _ acc hwfl hmemL hx1L hx5L, ihR _ _ _ hwfr hmemR hx1R hx5R,
        List.flatMap_append, List.map_append, List.sum_append, Nat.add_assoc]

def stepSlotFn (kStart len s1 s5 i : ℕ) : ℕ :=
  let b := i / 162
  let t := i % 162
  (sliceList.map fun sl =>
    if b = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H then sliceCnt kStart len s1 s5 sl (t - sl.off) else 0).sum

theorem slice_bounds_of_mem {sl : SliceSpec} (hsl : sl ∈ sliceList) :
    sl.bin < 17 ∧ sl.off + sl.H ≤ 162 ∧ 10 ≤ sl.H ∧ (sl.kind = 0 → 25 ≤ sl.H ∧ sl.sh5 < sl.H) := by
  unfold sliceList at hsl
  obtain ⟨lf, hlf, hmem⟩ := List.mem_flatMap.mp hsl
  have hok := maxModLeaves_ok lf hlf
  unfold leafOk at hok
  cases hc : lf.isComb with
  | true =>
    rw [hc] at hok; unfold leafSlices at hmem; rw [hc] at hmem
    simp only [ite_true, List.mem_singleton] at hmem; subst hmem
    simp only [ite_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    exact ⟨hok.1.1.2, hok.1.2, hok.1.1.1.2, fun _ => ⟨hok.2.1.1.1, hok.2.1.1.2⟩⟩
  | false =>
    rw [hc] at hok; unfold leafSlices at hmem; rw [hc] at hmem
    simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
    rcases hmem with rfl | rfl
    · exact ⟨hok.1.1.2, hok.1.2, hok.1.1.1.2, fun h => by cases h⟩
    · exact ⟨hok.2.1.1, hok.2.1.2, hok.1.1.1.2, fun h => by cases h⟩

theorem sliceCnt_lt {kStart len s1 s5 : ℕ} (hlen : len ≤ 65536) {sl : SliceSpec}
    (hsl : sl ∈ sliceList) {r : ℕ} (hr : r < sl.H) :
    sliceCnt kStart len s1 s5 sl r < 2 ^ 13 := by
  obtain ⟨-, -, hH10, hcomb⟩ := slice_bounds_of_mem hsl
  unfold sliceCnt
  by_cases h0 : sl.kind = 0
  · rw [ite_eq_left h0]
    obtain ⟨hH25, hsh5⟩ := hcomb h0
    exact (rot_comb_eq_len (s1 := s1) (s5 := s5) (kStart := kStart) hH25 hsh5 hlen).1 r hr
  · rw [ite_eq_right h0]
    have hcap : len / sl.H + 1 < 2 ^ 13 - 1 := by
      have h1 : len / sl.H ≤ 65536 / sl.H := Nat.div_le_div_right hlen
      have h2 : 65536 / sl.H ≤ 65536 / 10 := Nat.div_le_div_left hH10 (by decide)
      omega
    by_cases h1 : sl.kind = 1
    · rw [ite_eq_left h1]; exact (rot_cnt_eq_len (s := s1) (kStart := kStart) (by omega) hcap).1 r hr
    · rw [ite_eq_right h1]; exact (rot_cnt_eq_len (s := s5) (kStart := kStart) (by omega) hcap).1 r hr

theorem list_sum_filter_le_one {α : Type*} (L : List α) (p : α → Bool) (f : α → ℕ)
    (hle : (L.filter p).length ≤ 1) :
    (∀ a ∈ L, p a = true → (L.map (fun x => if p x = true then f x else 0)).sum = f a) ∧
    (∀ M, (∀ a ∈ L, p a = true → f a < M) → 0 < M →
      (L.map (fun x => if p x = true then f x else 0)).sum < M) := by
  induction L with
  | nil =>
    refine ⟨(fun _ h => by cases h), (fun M _ hM => by simpa using hM)⟩
  | cons x xs ih =>
    cases hpx : p x with
    | false =>
      have hle' : (xs.filter p).length ≤ 1 := by simpa [List.filter, hpx] using hle
      have hrec := ih hle'
      refine ⟨fun a ha hpa => ?_, fun M hf hM => ?_⟩
      · rcases List.mem_cons.mp ha with rfl | hxs
        · rw [hpx] at hpa; cases hpa
        · simp only [List.map_cons, List.sum_cons, hpx, Bool.false_eq_true, ite_false, Nat.zero_add]
          exact hrec.1 a hxs hpa
      · simp only [List.map_cons, List.sum_cons, hpx, Bool.false_eq_true, ite_false, Nat.zero_add]
        exact hrec.2 M (fun a ha hpa => hf a (List.mem_cons_of_mem _ ha) hpa) hM
    | true =>
      have hnil : xs.filter p = [] := by
        have hlen1 : (xs.filter p).length + 1 ≤ 1 := by simpa [List.filter, hpx] using hle
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hnone : ∀ y ∈ xs, p y = false := by
        intro y hy
        cases hpy : p y with
        | false => rfl
        | true =>
          have hmem : y ∈ xs.filter p := List.mem_filter.mpr ⟨hy, hpy⟩
          rw [hnil] at hmem; cases hmem
      have hrest_zero : (xs.map (fun y => if p y = true then f y else 0)).sum = 0 := by
        have hz : ∀ n ∈ xs.map (fun y => if p y = true then f y else 0), n = 0 := by
          intro n hn; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
          rw [hnone y hy]; rfl
        clear ih hle hnil hnone hpx x
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons] at hz ⊢
          rw [hz _ (List.mem_cons_self ..), Nat.zero_add]
          exact ihy (fun n hn => hz n (List.mem_cons_of_mem _ hn))
      refine ⟨fun a ha hpa => ?_, fun M hf _ => ?_⟩
      · rcases List.mem_cons.mp ha with rfl | hxs
        · simp only [List.map_cons, List.sum_cons, hpx, ite_true, hrest_zero, Nat.add_zero]
        · have := hnone a hxs; rw [this] at hpa; cases hpa
      · simp only [List.map_cons, List.sum_cons, hpx, ite_true, hrest_zero, Nat.add_zero]
        exact hf x (List.mem_cons_self ..) hpx

theorem stepSlotFn_lt {kStart len s1 s5 : ℕ} (hlen : len ≤ 65536) :
    ∀ i < 2754, stepSlotFn kStart len s1 s5 i < 2 ^ 13 := by
  intro i hi
  unfold stepSlotFn
  set b := i / 162; set t := i % 162
  have hb : b < 17 := by omega
  have ht : t < 162 := Nat.mod_lt i (by decide)
  let p (sl : SliceSpec) : Bool := Nat.beq sl.bin b && Nat.ble sl.off t && Nat.blt t (Nat.add sl.off sl.H)
  have hp_iff (sl : SliceSpec) : p sl = true ↔ b = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H := by
    dsimp only [p]; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1.symm, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1.symm, h2⟩, h3⟩
  have hmap : (sliceList.map fun sl =>
      if b = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H then sliceCnt kStart len s1 s5 sl (t - sl.off) else 0) =
      (sliceList.map fun sl => if p sl = true then sliceCnt kStart len s1 s5 sl (t - sl.off) else 0) := by
    apply List.map_congr_left; intro sl _
    by_cases hc : p sl = true
    · rw [ite_eq_left ((hp_iff sl).mp hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc ((hp_iff sl).mpr h)), ite_eq_right hc]
  dsimp only
  rw [hmap]
  exact (list_sum_filter_le_one sliceList p (fun sl => sliceCnt kStart len s1 s5 sl (t - sl.off))
    (slicesDisjoint_ok b hb t ht)).2 (2 ^ 13) (fun sl hsl hps => by
      have ⟨_, h1, h2⟩ := (hp_iff sl).mp hps
      exact sliceCnt_lt hlen hsl (by omega)) (by decide)

theorem stepSlotFn_at {kStart len s1 s5 : ℕ} {sl : SliceSpec} (hsl : sl ∈ sliceList)
    {r : ℕ} (hr : r < sl.H) :
    stepSlotFn kStart len s1 s5 (sl.slotBase + r) = sliceCnt kStart len s1 s5 sl r := by
  obtain ⟨hb, hoff, -, -⟩ := slice_bounds_of_mem hsl
  unfold stepSlotFn SliceSpec.slotBase
  have hdiv : (162 * sl.bin + sl.off + r) / 162 = sl.bin := by
    rw [Nat.add_assoc, Nat.mul_add_div (by decide : 0 < 162), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (162 * sl.bin + sl.off + r) % 162 = sl.off + r := by
    rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  dsimp only; rw [hdiv, hmod]
  let p (x : SliceSpec) : Bool := Nat.beq x.bin sl.bin && Nat.ble x.off (sl.off + r) && Nat.blt (sl.off + r) (Nat.add x.off x.H)
  have hp_iff (x : SliceSpec) : p x = true ↔ sl.bin = x.bin ∧ x.off ≤ sl.off + r ∧ sl.off + r < x.off + x.H := by
    dsimp only [p]; simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1.symm, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1.symm, h2⟩, h3⟩
  have hmap : (sliceList.map fun x =>
      if sl.bin = x.bin ∧ x.off ≤ sl.off + r ∧ sl.off + r < x.off + x.H then sliceCnt kStart len s1 s5 x (sl.off + r - x.off) else 0) =
      (sliceList.map fun x => if p x = true then sliceCnt kStart len s1 s5 x (sl.off + r - x.off) else 0) := by
    apply List.map_congr_left; intro x _
    by_cases hc : p x = true
    · rw [ite_eq_left ((hp_iff x).mp hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc ((hp_iff x).mpr h)), ite_eq_right hc]
  rw [hmap]
  have hres := (list_sum_filter_le_one sliceList p (fun x => sliceCnt kStart len s1 s5 x (sl.off + r - x.off))
    (slicesDisjoint_ok sl.bin hb (sl.off + r) (by omega))).1 sl hsl ((hp_iff sl).mpr ⟨rfl, by omega, by omega⟩)
  simpa only [Nat.add_sub_cancel_left] using hres

theorem expand_evalAccum_eq {kStart len s1 s5 : ℕ} (hlen : len ≤ 65536) :
    v4_expandSuper2754 mkExpand2754Ctx
      ((mkRemTree maxModLeaves).evalAccum kStart
        (slotSum 13 len (fun i => if s1.testBit i then 1 else 0))
        (slotSum 13 len (fun i => if s5.testBit i then 1 else 0)) 0) =
      slotSum 64 2754 (stepSlotFn kStart len s1 s5) := by
  have ⟨hwf, hlv⟩ := mkRemTree_wf
  rw [evalAccum_eq_sum kStart len s1 s5 hlen _ _ _ 0 hwf (fun lf h => hlv ▸ h) rfl rfl, Nat.zero_add, hlv]
  have hlist_sum : ∀ (L : List SliceSpec), (∀ sl ∈ L, sl.bin < 17 ∧ sl.off + sl.H ≤ 162) →
      (L.map fun sl => slotSum 13 sl.H (sliceCnt kStart len s1 s5 sl) * 2 ^ sl.bitPos13).sum =
      slotSum 10368 17 (fun b => slotSum 13 162 (fun t =>
        (L.map fun sl => if b = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H then sliceCnt kStart len s1 s5 sl (t - sl.off) else 0).sum)) := by
    intro L; induction L with
    | nil =>
      intro _; simp [slotSum]
    | cons sl rest ih =>
      intro hok
      have h1 := hok sl (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      rw [h2, sliceTerm_eq_slotSum h1.1 h1.2, slotSum_add]
      apply slotSum_congr; intro b _
      rw [slotSum_add]
  have hmain := hlist_sum sliceList (fun sl hsl =>
    let p := slice_bounds_of_mem hsl; ⟨p.1, p.2.1⟩)
  change v4_expandSuper2754 mkExpand2754Ctx
    ((sliceList.map fun sl => slotSum 13 sl.H (sliceCnt kStart len s1 s5 sl) * 2 ^ sl.bitPos13).sum) = _
  rw [hmain]
  have hcongr : slotSum 10368 17 (fun b => slotSum 13 162 (fun t =>
      (sliceList.map fun sl => if b = sl.bin ∧ sl.off ≤ t ∧ t < sl.off + sl.H then sliceCnt kStart len s1 s5 sl (t - sl.off) else 0).sum)) =
      slotSum 10368 17 (fun b => slotSum 13 162 (fun t => stepSlotFn kStart len s1 s5 (162 * b + t))) := by
    apply slotSum_congr; intro b _; apply slotSum_congr; intro t ht
    unfold stepSlotFn; dsimp only
    rw [Nat.mul_add_div (by decide : 0 < 162), Nat.div_eq_of_lt ht, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rw [hcongr]
  exact v4_expandSuper2754_eq (stepSlotFn kStart len s1 s5) (stepSlotFn_lt hlen)


theorem evalRemTreeBU_eq (kStart : ℕ) :
    ∀ (rt : RemTree) (x1 x5 acc : ℕ),
      rt.evalAccum kStart x1 x5 acc = acc + evalRemTreeBU kStart rt x1 x5
  | .leaf lf m, x1, x5, acc => by
    unfold RemTree.evalAccum evalRemTreeBU
    have haddN (a b : ℕ) : Nat.add a b = a + b := rfl
    simp only [forceNat_eq, haddN]
    cases lf.isComb
    · simp [Nat.add_assoc]
    · simp
  | .node m l r, x1, x5, acc => by
    unfold RemTree.evalAccum evalRemTreeBU
    have haddN (a b : ℕ) : Nat.add a b = a + b := rfl
    simp only [forceNat_eq, haddN]
    rw [evalRemTreeBU_eq kStart l, evalRemTreeBU_eq kStart r, Nat.add_assoc]

theorem v4_accumSuperPF_eq {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree) (maskTop5 kStart len p1 p5 : ℕ)
    (st : SuperState) (k : SuperState → Bool → α) :
    v4_accumSuperPF ctx rt maskTop5 kStart len p1 p5 st k =
      v4_accumSuperP ctx rt maskTop5 kStart len p1 p5 st k := by
  unfold v4_accumSuperPF v4_accumSuperP
  simp only [forceNat_eq, maxFast_eq]
  have hev : evalRemTreeBU kStart rt p1 p5 = rt.evalAccum kStart p1 p5 0 := by
    rw [evalRemTreeBU_eq, Nat.zero_add]
  rw [hev]

end Conjectures.Goldbach.BmorPsiPerQSmall
