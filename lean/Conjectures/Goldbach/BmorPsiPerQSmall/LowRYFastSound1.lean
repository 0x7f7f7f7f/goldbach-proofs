import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine2R3
import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine2S1
import Conjectures.Goldbach.BmorPsiPerQSmall.LowRYFast
import Mathlib.Data.List.Perm.Basic

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

noncomputable section


universe u

theorem nat_beq_self (n : ℕ) : Nat.beq n n = true := Nat.beq_eq.mpr rfl

def opqNat (x : ℕ) : ℕ := Classical.choose (⟨x, rfl⟩ : ∃ y : ℕ, y = x)
theorem opqNat_eq (x : ℕ) : opqNat x = x := Classical.choose_spec (⟨x, rfl⟩ : ∃ y : ℕ, y = x)
def maskPow2 (w : ℕ) : ℕ := opqNat (2 ^ w - 1)
theorem maskPow2_def (w : ℕ) : maskPow2 w = 2 ^ w - 1 := opqNat_eq _
def pow2Val (w : ℕ) : ℕ := opqNat (2 ^ w)
theorem pow2Val_def (w : ℕ) : pow2Val w = 2 ^ w := opqNat_eq _
theorem maskPow2_eq (w : ℕ) : 2 ^ w - 1 = maskPow2 w := (maskPow2_def w).symm
theorem sub_shl_eq_maskPow2 (w : ℕ) : Nat.sub (Nat.shiftLeft 1 w) 1 = maskPow2 w := by
  rw [maskPow2_def]; exact two_pow_sub_one_eq w
theorem testBit_maskPow2 (w i : ℕ) : (maskPow2 w).testBit i = decide (i < w) := by
  rw [maskPow2_def]; exact Nat.testBit_two_pow_sub_one w i
theorem pow2Val_add (a b : ℕ) : pow2Val a * pow2Val b = pow2Val (a + b) := by
  rw [pow2Val_def, pow2Val_def, pow2Val_def]; exact (pow_add 2 a b).symm

theorem rotW_zero_of_lt {w qp m u : ℕ} (hm : m = 2 ^ (w * qp) - 1) (hu : u < 2 ^ (w * qp)) :
    rotW w qp m u 0 = u := by
  unfold rotW
  have hw0 : Nat.mul w 0 = 0 := Nat.mul_zero w
  have hsub0 : Nat.sub qp 0 = qp := Nat.sub_zero qp
  rw [hw0, hsub0, hm]
  change ((u <<< 0) &&& (2 ^ (w * qp) - 1)) ||| (u >>> (w * qp)) = u
  rw [Nat.shiftLeft_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hu, Nat.or_zero]

theorem rotW13ZeroSkip_eq {H m u sh : ℕ} (hm : m = 2 ^ (13 * H) - 1) (hu : u < 2 ^ (13 * H)) :
    rotW13ZeroSkip H m u sh = rotW 13 H m u sh := by
  unfold rotW13ZeroSkip
  cases h0 : Nat.beq sh 0 with
  | false => rfl
  | true =>
    have hsh0 : sh = 0 := Nat.beq_eq.mp h0
    subst hsh0
    exact (rotW_zero_of_lt hm hu).symm

theorem rotW13ZeroSkip_mod_eq {H m x sh : ℕ} (hH : 0 < H) (hm : m = 2 ^ (13 * H) - 1) :
    rotW13ZeroSkip H m (Nat.mod x m) sh = rotW 13 H m (Nat.mod x m) sh := by
  have hm_pos : 0 < m := by
    rw [hm]
    have h1 : 2 ^ 1 ≤ 2 ^ (13 * H) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlt : Nat.mod x m < 2 ^ (13 * H) := by
    have h1 : x % m < m := Nat.mod_lt x hm_pos
    change x % m < 2 ^ (13 * H)
    omega
  exact rotW13ZeroSkip_eq hm hlt

theorem evalFastRemTree_eq (kStart : ℕ) :
    ∀ (rt : RemTree), rt.wf → (∀ lf ∈ rt.leaves, 0 < lf.H) →
      ∀ (x1 x5 : ℕ), evalFastRemTree kStart (mkFastRemTree rt) x1 x5 = evalRemTreeBU kStart rt x1 x5
  | .leaf lf m, hwf, hH, x1, x5 => by
    have hH0 : 0 < lf.H := hH lf (List.mem_cons_self ..)
    unfold mkFastRemTree evalRemTreeBU
    cases hc : lf.isComb with
    | true =>
      dsimp only [evalFastRemTree]
    | false =>
      dsimp only [evalFastRemTree]
      simp only [forceNat_eq]
      rw [rotW13ZeroSkip_mod_eq hH0 hwf, rotW13ZeroSkip_mod_eq hH0 hwf]
  | .node m l r, hwf, hH, x1, x5 => by
    obtain ⟨_, _, hwfl, hwfr⟩ := hwf
    unfold mkFastRemTree evalFastRemTree evalRemTreeBU
    simp only [forceNat_eq]
    rw [evalFastRemTree_eq kStart l hwfl (fun lf h => hH lf (List.mem_append_left _ h)),
        evalFastRemTree_eq kStart r hwfr (fun lf h => hH lf (List.mem_append_right _ h))]

theorem v4_accumSuperPFast_eq {α : Sort u} {fc : RYFastCtx} {pc : RYPreCtx}
    (hfc : fc = mkRYFastCtx pc) (hpc : pc = mkRYPreCtx)
    (kStart len p1 p5 : ℕ) (st : SuperState) (k : SuperState → Bool → α) :
    v4_accumSuperPFast pc.ectx fc.frt pc.kctx.maskTop5 kStart len p1 p5 st k =
      v4_accumSuperPF pc.ectx pc.rt pc.kctx.maskTop5 kStart len p1 p5 st k := by
  have hfrt : fc.frt = mkFastRemTree pc.rt := by rw [hfc]; rfl
  have hrt : pc.rt = mkRemTree maxModLeaves := by rw [hpc]; rfl
  have ⟨hwf0, hlv⟩ := mkRemTree_wf
  have hwf : pc.rt.wf := hrt ▸ hwf0
  have hH : ∀ lf ∈ pc.rt.leaves, 0 < lf.H := by
    rw [hrt, hlv]; intro lf hlf
    have hok := maxModLeaves_ok lf hlf
    unfold leafOk at hok
    simp only [Bool.and_eq_true, Nat.ble_eq] at hok
    omega
  unfold v4_accumSuperPFast v4_accumSuperPF
  simp only [forceNat_eq, hfrt]
  rw [evalFastRemTree_eq kStart pc.rt hwf hH p1 p5]

theorem fold64FastGo_eq (bits mask : ℕ) :
    ∀ (k v acc : ℕ), fold64FastGo bits mask k v acc = fold64Go bits mask k v acc
  | 0, _, _ => rfl
  | k + 1, v, acc => by
    unfold fold64FastGo fold64Go
    simp only [forceNat_eq]
    cases hk0 : Nat.beq k 0 with
    | true =>
      have hk : k = 0 := Nat.beq_eq.mp hk0
      subst hk; rfl
    | false =>
      dsimp only
      exact fold64FastGo_eq bits mask k (Nat.shiftRight v bits) (Nat.add acc (Nat.land v mask))

theorem fold64Fast_eq {d bits mask m v : ℕ}
    (hbits : bits = Nat.mul 64 d) (hmask : mask = Nat.sub (Nat.shiftLeft 1 bits) 1) :
    fold64Fast bits mask m v = fold64 d m v := by
  subst hbits hmask
  unfold fold64
  match m with
  | 0 => rfl
  | 1 =>
    unfold fold64Fast fold64Go; unfold fold64Go; simp only [forceNat_eq, nat_add_eq]; omega
  | 2 =>
    unfold fold64Fast fold64Go; unfold fold64Go; unfold fold64Go; simp only [forceNat_eq, nat_add_eq]; omega
  | 3 =>
    unfold fold64Fast fold64Go; unfold fold64Go; unfold fold64Go; unfold fold64Go; simp only [forceNat_eq, nat_add_eq]; omega
  | k + 4 =>
    unfold fold64Fast; simp only [forceNat_eq]
    rw [fold64FastGo_eq]
    conv_rhs => unfold fold64Go
    simp only [forceNat_eq]
    change _ = fold64Go _ _ (k + 3) _ (0 + _)
    rw [Nat.zero_add]

theorem fold64_one_of_masked {d raw mask : ℕ}
    (hmask : mask = Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 d)) 1) :
    Nat.land raw mask = fold64 d 1 (Nat.land raw mask) := by
  subst hmask
  unfold fold64 fold64Go
  simp only [forceNat_eq]
  change raw &&& _ = 0 + ((raw &&& _) &&& _)
  rw [Nat.zero_add, Nat.and_assoc, Nat.and_self]

theorem shr_82944_twice (x : ℕ) :
    Nat.shiftRight (Nat.shiftRight x 82944) 82944 = Nat.shiftRight x 165888 := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((x >>> 82944) >>> 82944).testBit i = (x >>> 165888).testBit i
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  congr 1; omega

theorem land_maskPow2_testBit (x w i : ℕ) :
    (Nat.land x (maskPow2 w)).testBit i = (x.testBit i && decide (i < w)) := by
  change (x &&& maskPow2 w).testBit i = _
  rw [Nat.testBit_and, testBit_maskPow2]

theorem shr_nat_testBit (x s i : ℕ) :
    (Nat.shiftRight x s).testBit i = x.testBit (s + i) := by
  change (x >>> s).testBit i = x.testBit (s + i)
  exact Nat.testBit_shiftRight x

theorem extractParentFast_eq (vec bin off Hp : ℕ)
    (hb8 : 8 ≤ bin) (hb16 : bin ≤ 16) (hoff : off + Hp ≤ 162)
    (top8Alt : ℕ) (htop : bin = 16 ∨ top8Alt = Nat.shiftRight vec 82944) :
    let s := binLocalShift bin off
    let maskHp := Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 Hp)) 1
    extractParentFast (Nat.shiftRight vec 165888) top8Alt s.1 s.2 maskHp =
      Nat.land (Nat.shiftRight (splitBins8to16 vec bin) (Nat.mul 64 off)) maskHp := by
  dsimp only
  unfold extractParentFast binLocalShift splitBins8to16
  rw [sub_shl_eq_maskPow2 10368, sub_shl_eq_maskPow2 41472, sub_shl_eq_maskPow2 20736,
      sub_shl_eq_maskPow2 (Nat.mul 64 Hp)]
  have hcases : bin = 8 ∨ bin = 9 ∨ bin = 10 ∨ bin = 11 ∨ bin = 12 ∨ bin = 13 ∨ bin = 14 ∨ bin = 15 ∨ bin = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases htop with h16 | rfl; · cases h16
    apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_false, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, decide_eq_true (show 64 * off + i < 10368 by omega),
        decide_eq_true (show 64 * off + i < 20736 by omega),
        decide_eq_true (show 64 * off + i < 41472 by omega), Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]
  · rcases htop with h16 | rfl; · cases h16
    apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_false, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, decide_eq_true (show 10368 + (64 * off + i) < 20736 by omega),
        decide_eq_true (show 10368 + (64 * off + i) < 41472 by omega), Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]
  · rcases htop with h16 | rfl; · cases h16
    apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_false, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, decide_eq_true (show 64 * off + i < 10368 by omega),
        decide_eq_true (show 20736 + (64 * off + i) < 41472 by omega), Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]
  · rcases htop with h16 | rfl; · cases h16
    apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_false, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, decide_eq_true (show 20736 + (10368 + (64 * off + i)) < 41472 by omega), Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]
  · rcases htop with h16 | rfl; · cases h16
    apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_false, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, decide_eq_true (show 64 * off + i < 10368 by omega),
        decide_eq_true (show 64 * off + i < 20736 by omega), Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]
  · rcases htop with h16 | rfl; · cases h16
    apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_false, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, decide_eq_true (show 10368 + (64 * off + i) < 20736 by omega), Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]
  · rcases htop with h16 | rfl; · cases h16
    apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_false, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, decide_eq_true (show 64 * off + i < 10368 by omega), Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]
  · rcases htop with h16 | rfl; · cases h16
    apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_false, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, decide_eq_true (show 64 * off + i < 10368 by omega), Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]
  · apply Nat.eq_of_testBit_eq; intro i
    simp +decide only [ite_true, land_maskPow2_testBit, shr_nat_testBit, nat_mul_eq, nat_add_eq, nat_sub_eq]
    by_cases hi : i < 64 * Hp
    · simp only [decide_eq_true hi, Bool.and_true]
      congr 1; omega
    · simp only [decide_eq_false hi, Bool.and_false]

theorem land_eq_of_lt_two_pow {x m W small : ℕ} (hx : x < 2 ^ W)
    (hm : Nat.land m (2 ^ W - 1) = small) : Nat.land x m = Nat.land x small := by
  have hx' : Nat.land x (2 ^ W - 1) = x := by
    change x &&& (2 ^ W - 1) = x
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hx
  calc Nat.land x m = Nat.land (Nat.land x (2 ^ W - 1)) m := by rw [hx']
    _ = Nat.land x (Nat.land m (2 ^ W - 1)) := by
        change (x &&& (2 ^ W - 1)) &&& m = x &&& (m &&& (2 ^ W - 1))
        rw [Nat.and_assoc, Nat.and_comm (2 ^ W - 1) m]
    _ = Nat.land x small := by rw [hm]

theorem spreadStep_noop {x m W sh : ℕ} (hx : x < 2 ^ W)
    (hm : Nat.land m (2 ^ W - 1) = 2 ^ W - 1) :
    let lo := Nat.land x m
    Nat.lor lo (Nat.shiftLeft (Nat.xor x lo) sh) = x := by
  dsimp only
  rw [land_eq_of_lt_two_pow hx hm]
  have hx' : Nat.land x (2 ^ W - 1) = x := by
    change x &&& (2 ^ W - 1) = x
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hx
  rw [hx']
  change x ||| ((x ^^^ x) <<< sh) = x
  rw [Nat.xor_self, Nat.zero_shiftLeft, Nat.or_zero]

def e13MasksCheck : Bool :=
  let (em3, em2, em1, em0) := extractM16Masks masks13to64_16
  (masks13to64_16 == [(408, em3), (204, em2), (102, em1), (51, em0)]) &&
  Nat.beq (Nat.land em3 (Nat.sub (Nat.shiftLeft 1 104) 1)) (Nat.sub (Nat.shiftLeft 1 104) 1) &&
  Nat.beq (Nat.land em2 (Nat.sub (Nat.shiftLeft 1 52) 1)) (Nat.sub (Nat.shiftLeft 1 52) 1) &&
  Nat.beq (Nat.land em1 (Nat.sub (Nat.shiftLeft 1 52) 1)) 0x3ffffff &&
  Nat.beq (Nat.land em0 (Nat.sub (Nat.shiftLeft 1 64) 1)) 0x1fff &&
  Nat.beq (Nat.land em0 (Nat.sub (Nat.shiftLeft 1 256) 1)) (Nat.lor 0x1fff (Nat.shiftLeft 0x1fff 128))

set_option maxRecDepth 65536 in
private def e13MasksOkBox : PLift (e13MasksCheck = true) := ⟨by decide +kernel⟩

theorem expand13to64Dispatch_eq {fc : RYFastCtx} {pc : RYPreCtx}
    (hfc : fc = mkRYFastCtx pc) (hpc : pc = mkRYPreCtx)
    {H v : ℕ} (hv : v < 2 ^ (13 * H)) :
    expand13to64Dispatch fc H v = expand13to64 masks13to64_16 v := by
  have hm16 : pc.m16 = masks13to64_16 := by rw [hpc]; rfl
  have hchk := e13MasksOkBox.down
  unfold e13MasksCheck at hchk
  rcases hEx : extractM16Masks masks13to64_16 with ⟨em3, em2, em1, em0⟩
  rw [hEx] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, two_pow_sub_one_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hlist, hm3⟩, hm2⟩, hm1⟩, hm0_64⟩, hm0_256⟩ := hchk
  have hfc_m : fc.e13_m3 = em3 ∧ fc.e13_m2 = em2 ∧ fc.e13_m1 = em1 ∧ fc.e13_m0 = em0 ∧
      fc.e13_h4_m0 = Nat.lor 0x1fff (Nat.shiftLeft 0x1fff 128) := by
    rw [hfc]; unfold mkRYFastCtx; rw [hm16, hEx]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hunroll (x : ℕ) : expand13to64 masks13to64_16 x = expand13to64Unrolled em3 em2 em1 em0 x := by
    unfold expand13to64
    rw [hlist]
    unfold spreadList expand13to64Unrolled
    simp only [forceNat_eq, brk_eq]
  rw [hunroll v]
  unfold expand13to64Dispatch
  rw [hfc_m.1, hfc_m.2.1, hfc_m.2.2.1, hfc_m.2.2.2.1, hfc_m.2.2.2.2]
  by_cases h2 : H = 2
  · subst h2
    simp only [nat_beq_self, ite_true]
    have hv26 : v < 2 ^ 26 := hv
    have hv52 : v < 2 ^ 52 := hv26.trans (by decide)
    have hv64 : v < 2 ^ 64 := hv26.trans (by decide)
    have hv104 : v < 2 ^ 104 := hv26.trans (by decide)
    have hm1_26 : Nat.land em1 (2 ^ 26 - 1) = 2 ^ 26 - 1 := by
      have h1 : Nat.land (Nat.land em1 (2 ^ 52 - 1)) (2 ^ 26 - 1) = Nat.land 0x3ffffff (2 ^ 26 - 1) := by rw [hm1]
      have h2 : Nat.land (2 ^ 52 - 1) (2 ^ 26 - 1) = 2 ^ 26 - 1 := by decide
      have h3 : Nat.land (Nat.land em1 (2 ^ 52 - 1)) (2 ^ 26 - 1) = Nat.land em1 (2 ^ 26 - 1) := by
        change (em1 &&& (2 ^ 52 - 1)) &&& (2 ^ 26 - 1) = em1 &&& (2 ^ 26 - 1)
        rw [Nat.and_assoc, show ((2 ^ 52 - 1) &&& (2 ^ 26 - 1)) = 2 ^ 26 - 1 from h2]
      rw [h3] at h1; exact h1
    unfold expand13to64Unrolled expand13to64_H2
    simp only [forceNat_eq]
    rw [spreadStep_noop hv104 hm3, spreadStep_noop hv52 hm2, spreadStep_noop hv26 hm1_26,
        land_eq_of_lt_two_pow hv64 hm0_64]
  · have hb2 : Nat.beq H 2 = false := Bool.eq_false_iff.mpr fun h => h2 (Nat.beq_eq.mp h)
    rw [hb2]; simp only [Bool.false_eq_true, ite_false]
    by_cases h4 : H = 4
    · subst h4
      simp only [nat_beq_self, ite_true]
      have hv52 : v < 2 ^ 52 := hv
      have hv104 : v < 2 ^ 104 := hv52.trans (by decide)
      unfold expand13to64Unrolled expand13to64_H4
      simp only [forceNat_eq]
      rw [spreadStep_noop hv104 hm3, spreadStep_noop hv52 hm2, land_eq_of_lt_two_pow hv52 hm1]
      set a1 := Nat.lor (Nat.land v 0x3ffffff) (Nat.shiftLeft (Nat.xor v (Nat.land v 0x3ffffff)) 102)
      have ha1_lt : a1 < 2 ^ 256 := by
        have hlo : (v &&& 0x3ffffff) < 2 ^ 256 :=
          (Nat.and_lt_two_pow v (show 0x3ffffff < 2 ^ 26 by decide)).trans (by decide)
        have hxor : (v ^^^ (v &&& 0x3ffffff)) < 2 ^ 52 :=
          Nat.xor_lt_two_pow hv52 ((Nat.and_lt_two_pow v (show 0x3ffffff < 2 ^ 26 by decide)).trans (by decide))
        have hsh : ((v ^^^ (v &&& 0x3ffffff)) <<< 102) < 2 ^ 256 := by
          rw [Nat.shiftLeft_eq]
          have : (v ^^^ (v &&& 0x3ffffff)) * 2 ^ 102 < 2 ^ 52 * 2 ^ 102 :=
            Nat.mul_lt_mul_of_pos_right hxor (by decide)
          exact this.trans (by decide)
        exact Nat.or_lt_two_pow hlo hsh
      rw [land_eq_of_lt_two_pow ha1_lt hm0_256]
    · have hb4 : Nat.beq H 4 = false := Bool.eq_false_iff.mpr fun h => h4 (Nat.beq_eq.mp h)
      rw [hb4]; rfl

theorem rotW13_lt_two_pow {H m u sh : ℕ} (_ : 0 < H) (hm : m = 2 ^ (13 * H) - 1)
    (hu : u < 2 ^ (13 * H)) :
    rotW 13 H m u sh < 2 ^ (13 * H) := by
  unfold rotW
  rw [hm]
  change (((u <<< (13 * sh)) &&& (2 ^ (13 * H) - 1)) ||| (u >>> (13 * (H - sh)))) < 2 ^ (13 * H)
  have h1 : ((u <<< (13 * sh)) &&& (2 ^ (13 * H) - 1)) < 2 ^ (13 * H) := two_pow_and_lt _ _
  have h2 : (u >>> (13 * (H - sh))) < 2 ^ (13 * H) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self u _).trans_lt hu
  exact Nat.or_lt_two_pow h1 h2

def subLeafChunk (step13 t p : ℕ) : ℕ := opqNat (Nat.land (Nat.shiftRight p (t * step13)) (maskPow2 step13))
theorem subLeafChunk_def (step13 t p : ℕ) : subLeafChunk step13 t p = Nat.land (Nat.shiftRight p (t * step13)) (maskPow2 step13) := opqNat_eq _

theorem land_add_mul_shr (x W : ℕ) :
    Nat.land x (maskPow2 W) + pow2Val W * Nat.shiftRight x W = x := by
  rw [maskPow2_def, pow2Val_def]
  change (x &&& (2 ^ W - 1)) + 2 ^ W * (x >>> W) = x
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.add_comm]
  exact Nat.div_add_mod x (2 ^ W)

theorem crt_step_eq {L K W r0 r1 x : ℕ} (hK : K = pow2Val W % L)
    (hr0 : r0 = Nat.land x (maskPow2 W) % L) (hr1 : r1 = Nat.shiftRight x W % L) :
    Nat.mod (Nat.add r0 (Nat.mul K r1)) L = x % L := by
  change (r0 + K * r1) % L = x % L
  rw [hr0, hr1, hK, Nat.add_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, land_add_mul_shr x W]

theorem subLeafChunk_split (W i p : ℕ) :
    Nat.land (subLeafChunk (2 * W) i p) (maskPow2 W) = subLeafChunk W (2 * i) p ∧
    Nat.shiftRight (subLeafChunk (2 * W) i p) W = subLeafChunk W (2 * i + 1) p := by
  simp only [subLeafChunk_def]
  constructor
  · apply Nat.eq_of_testBit_eq; intro j
    change (((p >>> (i * (2 * W))) &&& maskPow2 (2 * W)) &&& maskPow2 W).testBit j =
      ((p >>> ((2 * i) * W)) &&& maskPow2 W).testBit j
    by_cases hj : j < W
    · simp only [Nat.testBit_and, testBit_maskPow2, Nat.testBit_shiftRight,
        decide_eq_true hj, decide_eq_true (show j < 2 * W by omega), Bool.and_true]
      congr 1; ring
    · simp only [Nat.testBit_and, testBit_maskPow2, decide_eq_false hj, Bool.and_false]
  · apply Nat.eq_of_testBit_eq; intro j
    change (((p >>> (i * (2 * W))) &&& maskPow2 (2 * W)) >>> W).testBit j =
      ((p >>> ((2 * i + 1) * W)) &&& maskPow2 W).testBit j
    by_cases hj : j < W
    · simp only [Nat.testBit_and, testBit_maskPow2, Nat.testBit_shiftRight,
        decide_eq_true hj, decide_eq_true (show W + j < 2 * W by omega), Bool.and_true]
      congr 1; ring
    · simp only [Nat.testBit_and, testBit_maskPow2, Nat.testBit_shiftRight,
        decide_eq_false hj, decide_eq_false (show ¬(W + j < 2 * W) by omega), Bool.and_false]

private def shrChunk (w p : ℕ) : ℕ := opqNat (p / 2 ^ w)
private theorem shrChunk_def (w p : ℕ) : shrChunk w p = p / 2 ^ w := opqNat_eq _

private theorem shrChunk_zero (w p : ℕ) : Nat.shiftRight p w = shrChunk w p := by
  rw [shrChunk_def]; exact Nat.shiftRight_eq_div_pow p w

private theorem shrChunk_step {w1 w2 w3 : ℕ} (hw : w1 + w2 = w3) (p : ℕ) :
    Nat.shiftRight (shrChunk w1 p) w2 = shrChunk w3 p := by
  subst hw; simp only [shrChunk_def]
  change (p / 2 ^ w1) >>> w2 = p / 2 ^ (w1 + w2)
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]

private theorem shrChunk_land {W i w : ℕ} (hw : i * W = w) (p : ℕ) :
    Nat.land (shrChunk w p) (maskPow2 W) = subLeafChunk W i p := by
  subst hw; rw [shrChunk_def, subLeafChunk_def]
  have h : p / 2 ^ (i * W) = Nat.shiftRight p (i * W) := (Nat.shiftRight_eq_div_pow p (i * W)).symm
  rw [h]

private theorem subLeafChunk_zero (W p : ℕ) :
    Nat.land p (maskPow2 W) = subLeafChunk W 0 p := by
  rw [subLeafChunk_def]; rw [Nat.zero_mul]; rfl

private theorem subLeafChunk_split_at {W2 W i i0 i1 : ℕ}
    (hW : 2 * W = W2) (hi0 : 2 * i = i0) (hi1 : 2 * i + 1 = i1) (p : ℕ) :
    Nat.land (subLeafChunk W2 i p) (maskPow2 W) = subLeafChunk W i0 p ∧
    Nat.shiftRight (subLeafChunk W2 i p) W = subLeafChunk W i1 p := by
  subst hW hi0 hi1; exact subLeafChunk_split W i p

private theorem forceNat_step {α : Sort u} {a b : ℕ} (h : a = b) (f : ℕ → α) :
    forceNat a f = f b := by
  rw [h]; exact forceNat_eq b f

private theorem crt_pair_step_at {L K W W2 i i0 i1 p : ℕ}
    (hK : K = pow2Val W % L) (hW : 2 * W = W2) (hi0 : 2 * i = i0) (hi1 : 2 * i + 1 = i1) :
    Nat.mod (Nat.add (Nat.mod (subLeafChunk W i0 p) L)
      (Nat.mul K (Nat.mod (subLeafChunk W i1 p) L))) L = Nat.mod (subLeafChunk W2 i p) L := by
  subst hW hi0 hi1
  have hs := subLeafChunk_split W i p
  exact crt_step_eq hK (congrArg (· % L) hs.1.symm) (congrArg (· % L) hs.2.symm)

private theorem land_mask_eq {x m m' y : ℕ} (hm : m = m') (h : Nat.land x m' = y) :
    Nat.land x m = y := by
  subst hm; exact h

private theorem mod_land_mask_eq {x m m' y L : ℕ} (hm : m = m') (h : Nat.land x m' = y) :
    Nat.mod (Nat.land x m) L = Nat.mod y L := by
  subst hm; rw [h]

private theorem mod_shr_eq {x w y L : ℕ} (h : Nat.shiftRight x w = y) :
    Nat.mod (Nat.shiftRight x w) L = Nat.mod y L := by
  rw [h]

private theorem step_crt_fn {a b : ℕ} {f : ℕ → CrtRes} {dLog t rhs : ℕ}
    (h1 : a = b) (h2 : crtGet dLog t (f b) = rhs) :
    crtGet dLog t (forceNat a f) = rhs := by
  rw [forceNat_step h1]; exact h2

private theorem step_crt_if_pos {c : Bool} {tr el : CrtRes} {dLog t rhs : ℕ}
    (hc : c = true) (h : crtGet dLog t tr = rhs) :
    crtGet dLog t (if c then tr else el) = rhs := by
  subst hc; exact h

private theorem step_crt_if_neg {c : Bool} {tr el : CrtRes} {dLog t rhs : ℕ}
    (hc : c = false) (h : crtGet dLog t el = rhs) :
    crtGet dLog t (if c then tr else el) = rhs := by
  subst hc; exact h

section CrtOpaque


private theorem crtGet_p1 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 1 0 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = d0 := rfl

private theorem crtGet_p2_0 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 2 0 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = c0 := rfl
private theorem crtGet_p2_1 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 2 1 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = c1 := rfl
private theorem crtGet_p2_2 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 2 2 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = c2 := rfl

private theorem crtGet_p3_0 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 3 0 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = b0 := rfl
private theorem crtGet_p3_1 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 3 1 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = b1 := rfl
private theorem crtGet_p3_2 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 3 2 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = b2 := rfl
private theorem crtGet_p3_3 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 3 3 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = b3 := rfl
private theorem crtGet_p3_4 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 3 4 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = b4 := rfl
private theorem crtGet_p3_5 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 3 5 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = b5 := rfl
private theorem crtGet_p3_6 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 3 6 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = b6 := rfl

private theorem crtGet_p4_0 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 0 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a0 := rfl
private theorem crtGet_p4_1 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 1 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a1 := rfl
private theorem crtGet_p4_2 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 2 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a2 := rfl
private theorem crtGet_p4_3 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 3 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a3 := rfl
private theorem crtGet_p4_4 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 4 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a4 := rfl
private theorem crtGet_p4_5 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 5 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a5 := rfl
private theorem crtGet_p4_6 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 6 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a6 := rfl
private theorem crtGet_p4_7 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 7 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a7 := rfl
private theorem crtGet_p4_8 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 8 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a8 := rfl
private theorem crtGet_p4_9 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 9 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a9 := rfl
private theorem crtGet_p4_10 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 10 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a10 := rfl
private theorem crtGet_p4_11 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 11 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a11 := rfl
private theorem crtGet_p4_12 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 12 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a12 := rfl
private theorem crtGet_p4_13 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 13 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a13 := rfl
private theorem crtGet_p4_14 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 d0 : ℕ} :
    crtGet 4 14 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,b0,b1,b2,b3,b4,b5,b6,c0,c1,c2,d0⟩ = a14 := rfl

private theorem mod_eq_pct (a b : ℕ) : Nat.mod a b = a % b := rfl

private theorem crtGet_fin1 {t p L : ℕ} {c : CrtRes}
    (hc : crtGet 1 t c = Nat.mod (subLeafChunk 425984 t p) L) :
    crtGet 1 t c = subLeafChunk (13 * (65536 / 2 ^ 1)) t p % L := by
  have hw : (425984 : ℕ) = 13 * (65536 / 2 ^ 1) := by decide
  exact (hc.trans (mod_eq_pct _ _)).trans (congrArg (fun w => subLeafChunk w t p % L) hw)

private theorem crtGet_fin2 {t p L : ℕ} {c : CrtRes}
    (hc : crtGet 2 t c = Nat.mod (subLeafChunk 212992 t p) L) :
    crtGet 2 t c = subLeafChunk (13 * (65536 / 2 ^ 2)) t p % L := by
  have hw : (212992 : ℕ) = 13 * (65536 / 2 ^ 2) := by decide
  exact (hc.trans (mod_eq_pct _ _)).trans (congrArg (fun w => subLeafChunk w t p % L) hw)

private theorem crtGet_fin3 {t p L : ℕ} {c : CrtRes}
    (hc : crtGet 3 t c = Nat.mod (subLeafChunk 106496 t p) L) :
    crtGet 3 t c = subLeafChunk (13 * (65536 / 2 ^ 3)) t p % L := by
  have hw : (106496 : ℕ) = 13 * (65536 / 2 ^ 3) := by decide
  exact (hc.trans (mod_eq_pct _ _)).trans (congrArg (fun w => subLeafChunk w t p % L) hw)

private theorem crtGet_fin4 {t p L : ℕ} {c : CrtRes}
    (hc : crtGet 4 t c = Nat.mod (subLeafChunk 53248 t p) L) :
    crtGet 4 t c = subLeafChunk (13 * (65536 / 2 ^ 4)) t p % L := by
  have hw : (53248 : ℕ) = 13 * (65536 / 2 ^ 4) := by decide
  exact (hc.trans (mod_eq_pct _ _)).trans (congrArg (fun w => subLeafChunk w t p % L) hw)

private theorem ryFastCtx_proj_masks
    {m3 m6 m13 m26 m53 m106 m213 m426 : ℕ} {frt : FastRemTree}
    {em3 em2 em1 em0 eh4 : ℕ} {g1 g2 : List NmParentGroup} :
    let c : RYFastCtx := ⟨m3, m6, m13, m26, m53, m106, m213, m426, frt, em3, em2, em1, em0, eh4, g1, g2⟩
    c.m53k = m53 ∧ c.m106k = m106 ∧ c.m213k = m213 ∧ c.m426k = m426 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem mkRYFastCtx_eq_ctor (pc : RYPreCtx) :
    mkRYFastCtx pc =
      ⟨Nat.sub (Nat.shiftLeft 1 3328) 1,
       Nat.sub (Nat.shiftLeft 1 6656) 1,
       Nat.sub (Nat.shiftLeft 1 13312) 1,
       Nat.sub (Nat.shiftLeft 1 26624) 1,
       Nat.sub (Nat.shiftLeft 1 53248) 1,
       Nat.sub (Nat.shiftLeft 1 106496) 1,
       Nat.sub (Nat.shiftLeft 1 212992) 1,
       Nat.sub (Nat.shiftLeft 1 425984) 1,
       mkFastRemTree pc.rt,
       (extractM16Masks pc.m16).1,
       (extractM16Masks pc.m16).2.1,
       (extractM16Masks pc.m16).2.2.1,
       (extractM16Masks pc.m16).2.2.2,
       Nat.lor 0x1fff (Nat.shiftLeft 0x1fff 128),
       buildNmGroups pc.kctx.nmAll,
       buildNmGroups pc.kctx.nmSmall⟩ := by
  unfold mkRYFastCtx
  cases extractM16Masks pc.m16 with
  | mk em3 r1 =>
    cases r1 with
    | mk em2 r2 =>
      cases r2 with
      | mk em1 em0 => rfl

theorem crtGet_eq_mod {fc : RYFastCtx} {pc : RYPreCtx} (hfc : fc = mkRYFastCtx pc)
    {maxDLog L K4 K8 K16 dLog t p : ℕ}
    (hmax : maxDLog = 2 ∨ maxDLog = 3 ∨ maxDLog = 4)
    (hd1 : 1 ≤ dLog) (hdMax : dLog ≤ maxDLog) (ht : t + 1 < 2 ^ dLog)
    (hK4 : K4 = pow2Val 53248 % L) (hK8 : K8 = pow2Val 106496 % L) (hK16 : K16 = pow2Val 212992 % L) :
    crtGet dLog t (buildCrtRes fc maxDLog L K4 K8 K16 p) =
      subLeafChunk (13 * (65536 / 2 ^ dLog)) t p % L := by
  have hctor := hfc.trans (mkRYFastCtx_eq_ctor pc)
  have hproj := @ryFastCtx_proj_masks
    (Nat.sub (Nat.shiftLeft 1 3328) 1)
    (Nat.sub (Nat.shiftLeft 1 6656) 1)
    (Nat.sub (Nat.shiftLeft 1 13312) 1)
    (Nat.sub (Nat.shiftLeft 1 26624) 1)
    (Nat.sub (Nat.shiftLeft 1 53248) 1)
    (Nat.sub (Nat.shiftLeft 1 106496) 1)
    (Nat.sub (Nat.shiftLeft 1 212992) 1)
    (Nat.sub (Nat.shiftLeft 1 425984) 1)
    (mkFastRemTree pc.rt)
    (extractM16Masks pc.m16).1
    (extractM16Masks pc.m16).2.1
    (extractM16Masks pc.m16).2.2.1
    (extractM16Masks pc.m16).2.2.2
    (Nat.lor 0x1fff (Nat.shiftLeft 0x1fff 128))
    (buildNmGroups pc.kctx.nmAll)
    (buildNmGroups pc.kctx.nmSmall)
  have hm53 : fc.m53k = maskPow2 53248 :=
    ((congrArg RYFastCtx.m53k hctor).trans hproj.1).trans (sub_shl_eq_maskPow2 53248)
  have hm106 : fc.m106k = maskPow2 106496 :=
    ((congrArg RYFastCtx.m106k hctor).trans hproj.2.1).trans (sub_shl_eq_maskPow2 106496)
  have hm213 : fc.m213k = maskPow2 212992 :=
    ((congrArg RYFastCtx.m213k hctor).trans hproj.2.2.1).trans (sub_shl_eq_maskPow2 212992)
  have hm426 : fc.m426k = maskPow2 425984 :=
    ((congrArg RYFastCtx.m426k hctor).trans hproj.2.2.2).trans (sub_shl_eq_maskPow2 425984)
  have hs213_0 := subLeafChunk_split_at (W2 := 425984) (W := 212992) (i := 0) (i0 := 0) (i1 := 1) (by decide) (by decide) (by decide) p
  have hs106_0 := subLeafChunk_split_at (W2 := 212992) (W := 106496) (i := 0) (i0 := 0) (i1 := 1) (by decide) (by decide) (by decide) p
  have hs106_1 := subLeafChunk_split_at (W2 := 212992) (W := 106496) (i := 1) (i0 := 2) (i1 := 3) (by decide) (by decide) (by decide) p
  have hs106_2 := subLeafChunk_split_at (W2 := 212992) (W := 106496) (i := 2) (i0 := 4) (i1 := 5) (by decide) (by decide) (by decide) p
  have hs53_0 := subLeafChunk_split_at (W2 := 106496) (W := 53248) (i := 0) (i0 := 0) (i1 := 1) (by decide) (by decide) (by decide) p
  have hs53_1 := subLeafChunk_split_at (W2 := 106496) (W := 53248) (i := 1) (i0 := 2) (i1 := 3) (by decide) (by decide) (by decide) p
  have hs53_2 := subLeafChunk_split_at (W2 := 106496) (W := 53248) (i := 2) (i0 := 4) (i1 := 5) (by decide) (by decide) (by decide) p
  have hs53_3 := subLeafChunk_split_at (W2 := 106496) (W := 53248) (i := 3) (i0 := 6) (i1 := 7) (by decide) (by decide) (by decide) p
  have hs53_4 := subLeafChunk_split_at (W2 := 106496) (W := 53248) (i := 4) (i0 := 8) (i1 := 9) (by decide) (by decide) (by decide) p
  have hs53_5 := subLeafChunk_split_at (W2 := 106496) (W := 53248) (i := 5) (i0 := 10) (i1 := 11) (by decide) (by decide) (by decide) p
  have hs53_6 := subLeafChunk_split_at (W2 := 106496) (W := 53248) (i := 6) (i0 := 12) (i1 := 13) (by decide) (by decide) (by decide) p
  have hc2_0 := crt_pair_step_at (W := 212992) (W2 := 425984) (i := 0) (i0 := 0) (i1 := 1) (p := p) hK16 (by decide) (by decide) (by decide)
  have hc4_0 := crt_pair_step_at (W := 106496) (W2 := 212992) (i := 0) (i0 := 0) (i1 := 1) (p := p) hK8 (by decide) (by decide) (by decide)
  have hc4_1 := crt_pair_step_at (W := 106496) (W2 := 212992) (i := 1) (i0 := 2) (i1 := 3) (p := p) hK8 (by decide) (by decide) (by decide)
  have hc4_2 := crt_pair_step_at (W := 106496) (W2 := 212992) (i := 2) (i0 := 4) (i1 := 5) (p := p) hK8 (by decide) (by decide) (by decide)
  have hc8_0 := crt_pair_step_at (W := 53248) (W2 := 106496) (i := 0) (i0 := 0) (i1 := 1) (p := p) hK4 (by decide) (by decide) (by decide)
  have hc8_1 := crt_pair_step_at (W := 53248) (W2 := 106496) (i := 1) (i0 := 2) (i1 := 3) (p := p) hK4 (by decide) (by decide) (by decide)
  have hc8_2 := crt_pair_step_at (W := 53248) (W2 := 106496) (i := 2) (i0 := 4) (i1 := 5) (p := p) hK4 (by decide) (by decide) (by decide)
  have hc8_3 := crt_pair_step_at (W := 53248) (W2 := 106496) (i := 3) (i0 := 6) (i1 := 7) (p := p) hK4 (by decide) (by decide) (by decide)
  have hc8_4 := crt_pair_step_at (W := 53248) (W2 := 106496) (i := 4) (i0 := 8) (i1 := 9) (p := p) hK4 (by decide) (by decide) (by decide)
  have hc8_5 := crt_pair_step_at (W := 53248) (W2 := 106496) (i := 5) (i0 := 10) (i1 := 11) (p := p) hK4 (by decide) (by decide) (by decide)
  have hc8_6 := crt_pair_step_at (W := 53248) (W2 := 106496) (i := 6) (i0 := 12) (i1 := 13) (p := p) hK4 (by decide) (by decide) (by decide)
  have hsh638 := shrChunk_step (w1 := 425984) (w2 := 212992) (w3 := 638976) (by decide) p
  have hsh745 := shrChunk_step (w1 := 638976) (w2 := 106496) (w3 := 745472) (by decide) p
  have hld213_2 := shrChunk_land (W := 212992) (i := 2) (w := 425984) (by decide) p
  have hld106_6 := shrChunk_land (W := 106496) (i := 6) (w := 638976) (by decide) p
  have hld53_14 := shrChunk_land (W := 53248) (i := 14) (w := 745472) (by decide) p
  unfold buildCrtRes
  refine step_crt_fn (land_mask_eq hm426 (subLeafChunk_zero 425984 p)) ?_
  refine step_crt_fn (shrChunk_zero 425984 p) ?_
  refine step_crt_fn (land_mask_eq hm213 hs213_0.1) ?_
  refine step_crt_fn hs213_0.2 ?_
  refine step_crt_fn (land_mask_eq hm213 hld213_2) ?_
  rcases hmax with rfl | rfl | rfl
  · refine step_crt_if_pos (by decide) ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn hc2_0 ?_
    rcases (show dLog = 1 ∨ dLog = 2 by omega) with rfl | rfl
    · have ht0 : t = 0 := by omega
      subst ht0; exact crtGet_fin1 crtGet_p1
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact crtGet_fin2 crtGet_p2_0
      · exact crtGet_fin2 crtGet_p2_1
      · exact crtGet_fin2 crtGet_p2_2
  · refine step_crt_if_neg (by decide) ?_
    refine step_crt_fn hsh638 ?_
    refine step_crt_fn (land_mask_eq hm106 hs106_0.1) ?_
    refine step_crt_fn hs106_0.2 ?_
    refine step_crt_fn (land_mask_eq hm106 hs106_1.1) ?_
    refine step_crt_fn hs106_1.2 ?_
    refine step_crt_fn (land_mask_eq hm106 hs106_2.1) ?_
    refine step_crt_fn hs106_2.2 ?_
    refine step_crt_fn (land_mask_eq hm106 hld106_6) ?_
    refine step_crt_if_pos (by decide) ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn rfl ?_
    refine step_crt_fn hc4_0 ?_
    refine step_crt_fn hc4_1 ?_
    refine step_crt_fn hc4_2 ?_
    refine step_crt_fn hc2_0 ?_
    rcases (show dLog = 1 ∨ dLog = 2 ∨ dLog = 3 by omega) with rfl | rfl | rfl
    · have ht0 : t = 0 := by omega
      subst ht0; exact crtGet_fin1 crtGet_p1
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact crtGet_fin2 crtGet_p2_0
      · exact crtGet_fin2 crtGet_p2_1
      · exact crtGet_fin2 crtGet_p2_2
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact crtGet_fin3 crtGet_p3_0
      · exact crtGet_fin3 crtGet_p3_1
      · exact crtGet_fin3 crtGet_p3_2
      · exact crtGet_fin3 crtGet_p3_3
      · exact crtGet_fin3 crtGet_p3_4
      · exact crtGet_fin3 crtGet_p3_5
      · exact crtGet_fin3 crtGet_p3_6
  · refine step_crt_if_neg (by decide) ?_
    refine step_crt_fn hsh638 ?_
    refine step_crt_fn (land_mask_eq hm106 hs106_0.1) ?_
    refine step_crt_fn hs106_0.2 ?_
    refine step_crt_fn (land_mask_eq hm106 hs106_1.1) ?_
    refine step_crt_fn hs106_1.2 ?_
    refine step_crt_fn (land_mask_eq hm106 hs106_2.1) ?_
    refine step_crt_fn hs106_2.2 ?_
    refine step_crt_fn (land_mask_eq hm106 hld106_6) ?_
    refine step_crt_if_neg (by decide) ?_
    refine step_crt_fn hsh745 ?_
    refine step_crt_fn (mod_land_mask_eq hm53 hs53_0.1) ?_
    refine step_crt_fn (mod_shr_eq hs53_0.2) ?_
    refine step_crt_fn (mod_land_mask_eq hm53 hs53_1.1) ?_
    refine step_crt_fn (mod_shr_eq hs53_1.2) ?_
    refine step_crt_fn (mod_land_mask_eq hm53 hs53_2.1) ?_
    refine step_crt_fn (mod_shr_eq hs53_2.2) ?_
    refine step_crt_fn (mod_land_mask_eq hm53 hs53_3.1) ?_
    refine step_crt_fn (mod_shr_eq hs53_3.2) ?_
    refine step_crt_fn (mod_land_mask_eq hm53 hs53_4.1) ?_
    refine step_crt_fn (mod_shr_eq hs53_4.2) ?_
    refine step_crt_fn (mod_land_mask_eq hm53 hs53_5.1) ?_
    refine step_crt_fn (mod_shr_eq hs53_5.2) ?_
    refine step_crt_fn (mod_land_mask_eq hm53 hs53_6.1) ?_
    refine step_crt_fn (mod_shr_eq hs53_6.2) ?_
    refine step_crt_fn (mod_land_mask_eq hm53 hld53_14) ?_
    refine step_crt_fn hc8_0 ?_
    refine step_crt_fn hc8_1 ?_
    refine step_crt_fn hc8_2 ?_
    refine step_crt_fn hc8_3 ?_
    refine step_crt_fn hc8_4 ?_
    refine step_crt_fn hc8_5 ?_
    refine step_crt_fn hc8_6 ?_
    refine step_crt_fn hc4_0 ?_
    refine step_crt_fn hc4_1 ?_
    refine step_crt_fn hc4_2 ?_
    refine step_crt_fn hc2_0 ?_
    rcases (show dLog = 1 ∨ dLog = 2 ∨ dLog = 3 ∨ dLog = 4 by omega) with rfl | rfl | rfl | rfl
    · have ht0 : t = 0 := by omega
      subst ht0; exact crtGet_fin1 crtGet_p1
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact crtGet_fin2 crtGet_p2_0
      · exact crtGet_fin2 crtGet_p2_1
      · exact crtGet_fin2 crtGet_p2_2
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact crtGet_fin3 crtGet_p3_0
      · exact crtGet_fin3 crtGet_p3_1
      · exact crtGet_fin3 crtGet_p3_2
      · exact crtGet_fin3 crtGet_p3_3
      · exact crtGet_fin3 crtGet_p3_4
      · exact crtGet_fin3 crtGet_p3_5
      · exact crtGet_fin3 crtGet_p3_6
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
        t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact crtGet_fin4 crtGet_p4_0
      · exact crtGet_fin4 crtGet_p4_1
      · exact crtGet_fin4 crtGet_p4_2
      · exact crtGet_fin4 crtGet_p4_3
      · exact crtGet_fin4 crtGet_p4_4
      · exact crtGet_fin4 crtGet_p4_5
      · exact crtGet_fin4 crtGet_p4_6
      · exact crtGet_fin4 crtGet_p4_7
      · exact crtGet_fin4 crtGet_p4_8
      · exact crtGet_fin4 crtGet_p4_9
      · exact crtGet_fin4 crtGet_p4_10
      · exact crtGet_fin4 crtGet_p4_11
      · exact crtGet_fin4 crtGet_p4_12
      · exact crtGet_fin4 crtGet_p4_13
      · exact crtGet_fin4 crtGet_p4_14

end CrtOpaque

end

end Conjectures.Goldbach.BmorPsiPerQSmall
