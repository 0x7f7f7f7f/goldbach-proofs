import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine2R2

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

universe u

def SubAccInv (K H cap : ℕ) (lo1 hi1 lo5 hi5 : ℕ) : Prop :=
  ∃ gLo1 gHi1 gLo5 gHi5 : ℕ → ℕ,
    (∀ r < H, gLo1 r < cap ∧ gHi1 r < cap ∧ gLo5 r < cap ∧ gHi5 r < cap) ∧
    lo1 = slotSum 64 H gLo1 ∧ hi1 = slotSum 64 H gHi1 ∧
    lo5 = slotSum 64 H gLo5 ∧ hi5 = slotSum 64 H gHi5 ∧
    ∀ r < H,
      (gLo1 r : ℝ) ≤ (srScale : ℝ) * branchRoughSum K H 1 r ∧
      (srScale : ℝ) * branchRoughSum K H 1 r ≤ (gHi1 r : ℝ) ∧
      (gLo5 r : ℝ) ≤ (srScale : ℝ) * branchRoughSum K H 5 r ∧
      (srScale : ℝ) * branchRoughSum K H 5 r ≤ (gHi5 r : ℝ)

theorem walkSubBlocks_sound (ht : LogTableOK)
    {spFn : ℕ → ℕ} {dSub subLen mBitSub : ℕ} {skipZero : Bool}
    (hdSub : 3 ≤ dSub) (hsubLen : subLen = 2 ^ dSub) (hsub65 : subLen ≤ 65536)
    (hspFn : ∀ x < 2 ^ subLen, spFn x = Nat.land (Nat.mul (spreadList (buildMasks 1 13 dSub 3 dSub) x) c8_13) (mask8_13 dSub))
    (hmb : mBitSub = 2 ^ subLen - 1)
    (hskip : skipZero = true → subLen = 256) :
    ∀ (d kStart c1 c5 : ℕ) (s : SuperState),
      (skipZero = true ∨ 256 ≤ kStart) →
      kStart + 2 ^ d * subLen ≤ lastBlock * 65536 →
      (∀ j < 2 ^ d * subLen, c1.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (kStart + j) + 1) →
      (∀ j < 2 ^ d * subLen, c5.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (kStart + j) + 5) →
      (if skipZero && Nat.beq kStart 0 then s = ⟨0, 0⟩ else SuperSlotInv kStart s) →
      ∀ {α : Sort u} (P : α → Prop) (k : SuperState → Bool → α),
        (∀ s' ok, (ok = true → SuperSlotInv (kStart + 2 ^ d * subLen) s') → P (k s' ok)) →
        P (walkSubBlocks mkExpand2754Ctx (mkRemTree maxModLeaves)
            (slotSum 64 2754 (fun _ => 31 * 2 ^ 59)) spFn subLen mBitSub skipZero d kStart c1 c5 s k) := by
  have hsubPos : 0 < subLen := by rw [hsubLen]; exact Nat.two_pow_pos _
  intro d; induction d with
  | zero =>
    intro kStart c1 c5 s hLo hHi hc1 hc5 hInv α P k hk
    change P (if skipZero && Nat.beq kStart 0 then k s true else _)
    cases hsk : (skipZero && Nat.beq kStart 0) with
    | true =>
      rw [hsk] at hInv; simp only [ite_true] at hInv ⊢
      obtain ⟨hsz, hk0⟩ := Bool.and_eq_true_iff.mp hsk
      have hk0' : kStart = 0 := Nat.beq_eq.mp hk0
      have h256 : subLen = 256 := hskip hsz
      apply hk; intro _
      rw [hInv, hk0', pow_zero, one_mul, Nat.zero_add, h256]
      exact superSlotInv_skip_256
    | false =>
      rw [hsk] at hInv; simp only [Bool.false_eq_true, ite_false, forceNat_eq] at hInv ⊢
      have hk_ne : kStart ≠ 0 := by
        rcases hLo with hsz | hge
        · intro h0; rw [hsz, Nat.beq_eq.mpr h0] at hsk; cases hsk
        · omega
      have h1 := rawBit_extract_window hmb (fun j hj => hc1 j (by simpa only [pow_zero, one_mul] using hj))
      have h5 := rawBit_extract_window hmb (fun j hj => hc5 j (by simpa only [pow_zero, one_mul] using hj))
      have hb1 : ∀ j < subLen, (Nat.xor mBitSub (Nat.land c1 mBitSub)).testBit j = true ↔ cutoff < (6 * (kStart + j) + 1).minFac := by
        intro j hj
        by_cases hgt : cutoff < 6 * (kStart + j) + 1
        · exact (h1.2 j hj).trans (rough_branch_iff (Or.inl rfl) hgt).symm
        · have hle : 6 * (kStart + j) + 1 ≤ cutoff := by omega
          have hnr : ¬(cutoff < (6 * (kStart + j) + 1).minFac) := by
            have := Nat.minFac_le (by omega : 0 < 6 * (kStart + j) + 1); omega
          have hnot_s : (Nat.xor mBitSub (Nat.land c1 mBitSub)).testBit j = false := by
            cases h : (Nat.xor mBitSub (Nat.land c1 mBitSub)).testBit j with
            | false => rfl
            | true =>
              exfalso
              have hno := (h1.2 j hj).mp h
              have hne1 : 6 * (kStart + j) + 1 ≠ 1 := by omega
              have hmp := Nat.minFac_prime hne1
              have hmd := Nat.minFac_dvd (6 * (kStart + j) + 1)
              have h5p : 5 ≤ (6 * (kStart + j) + 1).minFac := by
                have h2 := hmp.two_le
                by_contra! hlt
                have hc : (6 * (kStart + j) + 1).minFac = 2 ∨ (6 * (kStart + j) + 1).minFac = 3 ∨ (6 * (kStart + j) + 1).minFac = 4 := by omega
                rcases hc with h' | h' | h'
                · rw [h'] at hmd; omega
                · rw [h'] at hmd; omega
                · rw [h'] at hmp; exact (by decide : ¬Nat.Prime 4) hmp
              obtain ⟨e, he, heq⟩ := seed_complete hmp h5p (Nat.le_trans (Nat.minFac_le (by omega)) hle)
              exact hno e he (heq.symm ▸ hmd)
          rw [hnot_s]; simp [hnr]
      have hb5 : ∀ j < subLen, (Nat.xor mBitSub (Nat.land c5 mBitSub)).testBit j = true ↔ cutoff < (6 * (kStart + j) + 5).minFac := by
        intro j hj
        by_cases hgt : cutoff < 6 * (kStart + j) + 5
        · exact (h5.2 j hj).trans (rough_branch_iff (Or.inr rfl) hgt).symm
        · have hle : 6 * (kStart + j) + 5 ≤ cutoff := by omega
          have hnr : ¬(cutoff < (6 * (kStart + j) + 5).minFac) := by
            have := Nat.minFac_le (by omega : 0 < 6 * (kStart + j) + 5); omega
          have hnot_s : (Nat.xor mBitSub (Nat.land c5 mBitSub)).testBit j = false := by
            cases h : (Nat.xor mBitSub (Nat.land c5 mBitSub)).testBit j with
            | false => rfl
            | true =>
              exfalso
              have hno := (h5.2 j hj).mp h
              have hne1 : 6 * (kStart + j) + 5 ≠ 1 := by omega
              have hmp := Nat.minFac_prime hne1
              have hmd := Nat.minFac_dvd (6 * (kStart + j) + 5)
              have h5p : 5 ≤ (6 * (kStart + j) + 5).minFac := by
                have h2 := hmp.two_le
                by_contra! hlt
                have hc : (6 * (kStart + j) + 5).minFac = 2 ∨ (6 * (kStart + j) + 5).minFac = 3 ∨ (6 * (kStart + j) + 5).minFac = 4 := by omega
                rcases hc with h' | h' | h'
                · rw [h'] at hmd; omega
                · rw [h'] at hmd; omega
                · rw [h'] at hmp; exact (by decide : ¬Nat.Prime 4) hmp
              obtain ⟨e, he, heq⟩ := seed_complete hmp h5p (Nat.le_trans (Nat.minFac_le (by omega)) hle)
              exact hno e he (heq.symm ▸ hmd)
          rw [hnot_s]; simp [hnr]
      have hp1 : spFn (Nat.xor mBitSub (Nat.land c1 mBitSub)) = slotSum 13 subLen (fun i => if (Nat.xor mBitSub (Nat.land c1 mBitSub)).testBit i then 1 else 0) := by
        rw [hspFn _ h1.1, hsubLen]; exact poly13_spread_mul8 hdSub (hsubLen ▸ h1.1)
      have hp5 : spFn (Nat.xor mBitSub (Nat.land c5 mBitSub)) = slotSum 13 subLen (fun i => if (Nat.xor mBitSub (Nat.land c5 mBitSub)).testBit i then 1 else 0) := by
        rw [hspFn _ h5.1, hsubLen]; exact poly13_spread_mul8 hdSub (hsubLen ▸ h5.1)
      rw [hp1, hp5]
      refine v4_accumSuperP_sound ht hsubPos hsub65 (by simpa only [pow_zero, one_mul] using hHi) hb1 hb5 hInv P k ?_
      intro s' ok hs'
      exact hk s' ok (fun h => by simpa only [pow_zero, one_mul] using hs' h)
  | succ d ih =>
    intro kStart c1 c5 s hLo hHi hc1 hc5 hInv α P k hk
    change P (let half := Nat.mul (Nat.shiftLeft 1 d) subLen
      forceNat (Nat.sub (Nat.shiftLeft 1 half) 1) fun hMask =>
      forceNat (Nat.land c1 hMask) fun c1L => forceNat (Nat.shiftRight c1 half) fun c1R =>
      forceNat (Nat.land c5 hMask) fun c5L => forceNat (Nat.shiftRight c5 half) fun c5R =>
      brk (walkSubBlocks mkExpand2754Ctx (mkRemTree maxModLeaves)
        (slotSum 64 2754 (fun _ => 31 * 2 ^ 59)) spFn subLen mBitSub skipZero d kStart c1L c5L s fun s1 ok1 =>
        if ok1 then brk (walkSubBlocks mkExpand2754Ctx (mkRemTree maxModLeaves)
          (slotSum 64 2754 (fun _ => 31 * 2 ^ 59)) spFn subLen mBitSub skipZero d (Nat.add kStart half) c1R c5R s1 k) else k s1 false))
    have hsubN (x y : ℕ) : Nat.sub x y = x - y := rfl
    have hmulN (x y : ℕ) : Nat.mul x y = x * y := rfl
    have haddN (x y : ℕ) : Nat.add x y = x + y := rfl
    dsimp only; simp only [forceNat_eq, brk_eq, shiftLeft_one_eq, hsubN, hmulN, haddN]
    have h2 : 2 ^ (d + 1) * subLen = 2 * (2 ^ d * subLen) := by rw [pow_succ]; ring
    have h1 := splitWindow_bits (halfBits := 2 ^ d * subLen) (fun j hj => hc1 j (h2 ▸ hj))
    have h5 := splitWindow_bits (halfBits := 2 ^ d * subLen) (fun j hj => hc5 j (h2 ▸ hj))
    have hhiL : kStart + 2 ^ d * subLen ≤ lastBlock * 65536 := by omega
    have hhiR : kStart + 2 ^ d * subLen + 2 ^ d * subLen ≤ lastBlock * 65536 := by omega
    have hstep : kStart + 2 ^ d * subLen + 2 ^ d * subLen = kStart + 2 ^ (d + 1) * subLen := by omega
    refine ih kStart _ _ s hLo hhiL h1.1 h5.1 hInv P _ fun s1 ok1 hs1 => ?_
    cases ok1 with
    | false => exact hk s1 false (fun h => by cases h)
    | true =>
      simp only [ite_true]
      have hne0 : Nat.beq (kStart + 2 ^ d * subLen) 0 = false :=
        Bool.eq_false_iff.mpr fun h => by
          have := Nat.beq_eq.mp h
          have : 0 < 2 ^ d * subLen := Nat.mul_pos (Nat.two_pow_pos d) hsubPos
          omega
      have hInvR : (if skipZero && Nat.beq (kStart + 2 ^ d * subLen) 0 then s1 = ⟨0, 0⟩ else SuperSlotInv (kStart + 2 ^ d * subLen) s1) := by
        simp only [hne0, Bool.and_false, Bool.false_eq_true, ite_false]; exact hs1 rfl
      have hLoR : skipZero = true ∨ 256 ≤ kStart + 2 ^ d * subLen := by
        rcases hLo with h | h; exact Or.inl h; exact Or.inr (by omega)
      exact ih (kStart + 2 ^ d * subLen) _ _ s1 hLoR hhiR h1.2 h5.2 hInvR P k
        (fun s2 ok2 hs2 => hk s2 ok2 (fun h => hstep ▸ hs2 h))

private theorem runChunk0_32to512_succ {α : Sort u} (ctx : Expand2754Ctx) (rt : RemTree) (maskTop5 : ℕ)
    (sp14 : ℕ → ℕ) (mBit14 blk nQuad : ℕ) (st : SuperState) (k : SuperState → Bool → α) :
    runChunk0_32to512 ctx rt maskTop5 sp14 mBit14 blk (nQuad + 1) st k =
    markFour2Branch 2097152 (Nat.mul blk 65536) seeds2160 fun c10 c11 c12 c13 c50 c51 c52 c53 =>
      walkSubBlocks ctx rt maskTop5 sp14 16384 mBit14 false 7 (Nat.mul blk 65536) c10 c50 st fun s1 ok1 =>
      if ok1 then walkSubBlocks ctx rt maskTop5 sp14 16384 mBit14 false 7 (Nat.mul (Nat.add blk 32) 65536) c11 c51 s1 fun s2 ok2 =>
      if ok2 then walkSubBlocks ctx rt maskTop5 sp14 16384 mBit14 false 7 (Nat.mul (Nat.add blk 64) 65536) c12 c52 s2 fun s3 ok3 =>
      if ok3 then walkSubBlocks ctx rt maskTop5 sp14 16384 mBit14 false 7 (Nat.mul (Nat.add blk 96) 65536) c13 c53 s3 fun s4 ok4 =>
      if ok4 then runChunk0_32to512 ctx rt maskTop5 sp14 mBit14 (Nat.add blk 128) nQuad s4 k else k s4 false
      else k s3 false else k s2 false else k s1 false := rfl

theorem runChunk0_32to512_sound (ht : LogTableOK)
    {sp14 : ℕ → ℕ} {mBit14 : ℕ}
    (hsp14 : ∀ x < 2 ^ 16384, sp14 x = Nat.land (Nat.mul (spreadList (buildMasks 1 13 14 3 14) x) c8_13) (mask8_13 14))
    (hmb14 : mBit14 = 2 ^ 16384 - 1) :
    ∀ (nQuad blk : ℕ) (st : SuperState),
      1 ≤ blk → blk + 128 * nQuad ≤ lastBlock →
      SuperSlotInv (blk * 65536) st →
      ∀ {α : Sort u} (P : α → Prop) (k : SuperState → Bool → α),
        (∀ s' ok, (ok = true → SuperSlotInv ((blk + 128 * nQuad) * 65536) s') → P (k s' ok)) →
        P (runChunk0_32to512 mkExpand2754Ctx (mkRemTree maxModLeaves)
            (slotSum 64 2754 (fun _ => 31 * 2 ^ 59)) sp14 mBit14 blk nQuad st k) := by
  intro nQuad; induction nQuad with
  | zero =>
    intro blk st _ _ hInv α P k hk
    change P (k st true)
    exact hk st true (fun _ => by simpa only [Nat.mul_zero, Nat.add_zero] using hInv)
  | succ nQuad ih =>
    intro blk st hLo hHi hInv α P k hk
    rw [runChunk0_32to512_succ, markFour2Branch_eq]
    have hmul' (a b : ℕ) : Nat.mul a b = a * b := rfl
    have hadd' (a b : ℕ) : Nat.add a b = a + b := rfl
    simp only [hmul', hadd']
    have h2p7 : 2 ^ 7 * 16384 = 2097152 := by decide
    have hadd_k (u : ℕ) : (blk + u) * 65536 + 2 ^ 7 * 16384 = (blk + (u + 32)) * 65536 := by ring
    have hm (u bstart : ℕ) (he : bstart = (blk + u) * 65536) (br : ℕ) (hbr : br = 1 ∨ br = 5) :
        ∀ j < 2 ^ 7 * 16384, (rawMark 2097152 bstart br seeds2160 0).testBit j = true ↔
          ∃ e ∈ seeds2160, e.1 ∣ 6 * ((blk + u) * 65536 + j) + br := by
      intro j hj; rw [← he]; exact rawMark_chunk_bits_L hbr j (h2p7 ▸ hj)
    have hhi128 : blk + 128 ≤ lastBlock := by omega
    refine walkSubBlocks_sound ht (dSub := 14) (by decide) (by decide) (by decide) hsp14 hmb14 (fun h => by cases h)
      7 (blk * 65536) _ _ st (Or.inr (by omega)) (by unfold lastBlock at *; omega)
      (fun j hj => by simpa only [Nat.add_zero] using hm 0 (blk * 65536) (by ring) 1 (Or.inl rfl) j hj)
      (fun j hj => by simpa only [Nat.add_zero] using hm 0 (blk * 65536) (by ring) 5 (Or.inr rfl) j hj)
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hInv) P _ fun s1 ok1 hs1 => ?_
    cases ok1 with | false => exact hk s1 false (fun h => by cases h) | true =>
    simp only [ite_true]
    have hs1' : SuperSlotInv ((blk + 32) * 65536) s1 := by
      have := hs1 rfl; rwa [show blk * 65536 + 2 ^ 7 * 16384 = (blk + 32) * 65536 by ring] at this
    refine walkSubBlocks_sound ht (dSub := 14) (by decide) (by decide) (by decide) hsp14 hmb14 (fun h => by cases h)
      7 ((blk + 32) * 65536) _ _ s1 (Or.inr (by omega)) (by unfold lastBlock at *; omega)
      (hm 32 _ (by ring) 1 (Or.inl rfl)) (hm 32 _ (by ring) 5 (Or.inr rfl))
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs1') P _ fun s2 ok2 hs2 => ?_
    cases ok2 with | false => exact hk s2 false (fun h => by cases h) | true =>
    simp only [ite_true]
    have hs2' : SuperSlotInv ((blk + 64) * 65536) s2 := by have := hs2 rfl; rwa [hadd_k 32] at this
    refine walkSubBlocks_sound ht (dSub := 14) (by decide) (by decide) (by decide) hsp14 hmb14 (fun h => by cases h)
      7 ((blk + 64) * 65536) _ _ s2 (Or.inr (by omega)) (by unfold lastBlock at *; omega)
      (hm 64 _ (by ring) 1 (Or.inl rfl)) (hm 64 _ (by ring) 5 (Or.inr rfl))
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs2') P _ fun s3 ok3 hs3 => ?_
    cases ok3 with | false => exact hk s3 false (fun h => by cases h) | true =>
    simp only [ite_true]
    have hs3' : SuperSlotInv ((blk + 96) * 65536) s3 := by have := hs3 rfl; rwa [hadd_k 64] at this
    refine walkSubBlocks_sound ht (dSub := 14) (by decide) (by decide) (by decide) hsp14 hmb14 (fun h => by cases h)
      7 ((blk + 96) * 65536) _ _ s3 (Or.inr (by omega)) (by unfold lastBlock at *; omega)
      (hm 96 _ (by ring) 1 (Or.inl rfl)) (hm 96 _ (by ring) 5 (Or.inr rfl))
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs3') P _ fun s4 ok4 hs4 => ?_
    cases ok4 with | false => exact hk s4 false (fun h => by cases h) | true =>
    simp only [ite_true]
    have hs4' : SuperSlotInv ((blk + 128) * 65536) s4 := by have := hs4 rfl; rwa [hadd_k 96] at this
    exact ih (blk + 128) s4 (by omega) (by omega) hs4' P k
      (fun s' ok hfin => hk s' ok (fun h => by have := hfin h; rwa [show blk + 128 + 128 * nQuad = blk + 128 * (nQuad + 1) by ring] at this))

theorem checkChunk0_0to32_sound (ht : LogTableOK) {dest : SuperState}
    (hok : checkChunk0_0to32 dest = true) : SuperSlotInv (32 * 65536) dest := by
  have hm5_eq : mkKnotCheckCtx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    unfold mkKnotCheckCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hh64_eq : mkKnotCheckCtx.h64_2754 = simdH64 2754 := by
    unfold mkKnotCheckCtx; dsimp only
    rw [simdH64_eq_slotSum, repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 63]
  have hslice_bits (c off len n br : ℕ) (hlen : off + len ≤ 2097152) (hn : n = len)
      (hc : ∀ j < 2097152, c.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (0 + j) + br) :
      ∀ j < n, (Nat.land (Nat.shiftRight c off) (Nat.sub (Nat.shiftLeft 1 len) 1)).testBit j = true ↔
        ∃ e ∈ seeds2160, e.1 ∣ 6 * (off + j) + br := by
    intro j hj
    rw [two_pow_sub_one_eq]
    change ((c >>> off) &&& (2 ^ len - 1)).testBit j = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (hn ▸ hj), Bool.and_true, Nat.testBit_shiftRight]
    simpa only [Nat.zero_add] using hc (off + j) (by omega)
  have hP : checkChunk0_0to32 dest = true → SuperSlotInv (32 * 65536) dest := by
    unfold checkChunk0_0to32; dsimp only; simp only [forceNat_eq]
    rw [markOne2Branch_eq, hm5_eq]
    set c1 := rawMark 2097152 0 1 seeds2160 0
    set c5 := rawMark 2097152 0 5 seeds2160 0
    have hc1 : ∀ j < 2097152, c1.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (0 + j) + 1 :=
      rawMark_chunk_bits_L (L := 2097152) (b0 := 0) (Or.inl rfl)
    have hc5 : ∀ j < 2097152, c5.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (0 + j) + 5 :=
      rawMark_chunk_bits_L (L := 2097152) (b0 := 0) (Or.inr rfl)
    have hmb8 := two_pow_sub_one_eq 256
    have hmb10 := two_pow_sub_one_eq 1024
    have hmb12 := two_pow_sub_one_eq 4096
    have hmb16 := two_pow_sub_one_eq 65536
    have hbit0 (c br : ℕ) (hc : ∀ j < 2097152, c.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (0 + j) + br) :
        ∀ j < 2 ^ 8 * 256, (Nat.land c (Nat.sub (Nat.shiftLeft 1 65536) 1)).testBit j = true ↔
          ∃ e ∈ seeds2160, e.1 ∣ 6 * (0 + j) + br := by
      intro j hj; rw [hmb16]; change (c &&& (2 ^ 65536 - 1)).testBit j = true ↔ _
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.and_true]
      exact hc j (by omega)
    refine walkSubBlocks_sound ht (dSub := 8) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb8 (fun _ => rfl)
      8 0 _ _ ⟨0, 0⟩ (Or.inl rfl) (by unfold lastBlock; decide)
      (hbit0 c1 1 hc1) (hbit0 c5 5 hc5) (by simp) (fun b => b = true → SuperSlotInv (32 * 65536) dest) _ fun s1 ok1 hs1 => ?_
    cases ok1 with | false => exact fun h => by cases h | true =>
    simp only [ite_true]
    have hs1' : SuperSlotInv 65536 s1 := by simpa only [show 0 + 2 ^ 8 * 256 = 65536 by decide] using hs1 rfl
    refine walkSubBlocks_sound ht (dSub := 10) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb10 (fun h => by cases h)
      6 65536 _ _ s1 (Or.inr (by decide)) (by unfold lastBlock; decide)
      (hslice_bits c1 65536 65536 _ 1 (by decide) (by decide) hc1)
      (hslice_bits c5 65536 65536 _ 5 (by decide) (by decide) hc5)
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs1') (fun b => b = true → SuperSlotInv (32 * 65536) dest) _ fun s2 ok2 hs2 => ?_
    cases ok2 with | false => exact fun h => by cases h | true =>
    simp only [ite_true]
    have hs2' : SuperSlotInv 131072 s2 := by simpa only [show 65536 + 2 ^ 6 * 1024 = 131072 by decide] using hs2 rfl
    refine walkSubBlocks_sound ht (dSub := 10) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb10 (fun h => by cases h)
      7 131072 _ _ s2 (Or.inr (by decide)) (by unfold lastBlock; decide)
      (hslice_bits c1 131072 131072 _ 1 (by decide) (by decide) hc1)
      (hslice_bits c5 131072 131072 _ 5 (by decide) (by decide) hc5)
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs2') (fun b => b = true → SuperSlotInv (32 * 65536) dest) _ fun s3 ok3 hs3 => ?_
    cases ok3 with | false => exact fun h => by cases h | true =>
    simp only [ite_true]
    have hs3' : SuperSlotInv 262144 s3 := by simpa only [show 131072 + 2 ^ 7 * 1024 = 262144 by decide] using hs3 rfl
    refine walkSubBlocks_sound ht (dSub := 12) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb12 (fun h => by cases h)
      6 262144 _ _ s3 (Or.inr (by decide)) (by unfold lastBlock; decide)
      (hslice_bits c1 262144 262144 _ 1 (by decide) (by decide) hc1)
      (hslice_bits c5 262144 262144 _ 5 (by decide) (by decide) hc5)
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs3') (fun b => b = true → SuperSlotInv (32 * 65536) dest) _ fun s4 ok4 hs4 => ?_
    cases ok4 with | false => exact fun h => by cases h | true =>
    simp only [ite_true]
    have hs4' : SuperSlotInv 524288 s4 := by simpa only [show 262144 + 2 ^ 6 * 4096 = 524288 by decide] using hs4 rfl
    refine walkSubBlocks_sound ht (dSub := 12) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb12 (fun h => by cases h)
      7 524288 _ _ s4 (Or.inr (by decide)) (by unfold lastBlock; decide)
      (hslice_bits c1 524288 524288 _ 1 (by decide) (by decide) hc1)
      (hslice_bits c5 524288 524288 _ 5 (by decide) (by decide) hc5)
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs4') (fun b => b = true → SuperSlotInv (32 * 65536) dest) _ fun s5 ok5 hs5 => ?_
    cases ok5 with | false => exact fun h => by cases h | true =>
    simp only [ite_true]
    have hs5' : SuperSlotInv 1048576 s5 := by simpa only [show 524288 + 2 ^ 7 * 4096 = 1048576 by decide] using hs5 rfl
    have hshr_bits (c br : ℕ) (hc : ∀ j < 2097152, c.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (0 + j) + br) :
        ∀ j < 2 ^ 8 * 4096, (Nat.shiftRight c 1048576).testBit j = true ↔
          ∃ e ∈ seeds2160, e.1 ∣ 6 * (1048576 + j) + br := by
      intro j hj; change (c >>> 1048576).testBit j = true ↔ _; rw [Nat.testBit_shiftRight]
      simpa only [Nat.zero_add] using hc (1048576 + j) (by omega)
    refine walkSubBlocks_sound ht (dSub := 12) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb12 (fun h => by cases h)
      8 1048576 _ _ s5 (Or.inr (by decide)) (by unfold lastBlock; decide)
      (hshr_bits c1 1 hc1) (hshr_bits c5 5 hc5)
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs5') (fun b => b = true → SuperSlotInv (32 * 65536) dest) _ fun last ok6 hslast hfin => ?_
    simp only [Bool.and_eq_true] at hfin
    have hslast' : SuperSlotInv (32 * 65536) last := by
      simpa only [show 1048576 + 2 ^ 8 * 4096 = 32 * 65536 by decide] using hslast hfin.1
    exact leSuper28_sound hh64_eq rfl hslast' hfin.2
  exact hP hok

theorem checkChunk0_128_sound (ht : LogTableOK) {baseBlk : ℕ} {st dest : SuperState}
    (hLo : 1 ≤ baseBlk) (hHi : baseBlk + 128 ≤ lastBlock)
    (hInv : SuperSlotInv (baseBlk * 65536) st) (hok : checkChunk0_128 baseBlk st dest = true) :
    SuperSlotInv ((baseBlk + 128) * 65536) dest := by
  have hm5_eq : mkKnotCheckCtx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    unfold mkKnotCheckCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hh64_eq : mkKnotCheckCtx.h64_2754 = simdH64 2754 := by
    unfold mkKnotCheckCtx; dsimp only
    rw [simdH64_eq_slotSum, repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 63]
  have hP : checkChunk0_128 baseBlk st dest = true → SuperSlotInv ((baseBlk + 128) * 65536) dest := by
    unfold checkChunk0_128; dsimp only; simp only [forceNat_eq]
    rw [hm5_eq]
    refine runChunk0_32to512_sound ht (fun _ _ => rfl) (two_pow_sub_one_eq 16384)
      1 baseBlk st hLo (by omega) hInv (fun b => b = true → SuperSlotInv ((baseBlk + 128) * 65536) dest) _ fun last ok hs hfin => ?_
    simp only [Bool.and_eq_true] at hfin
    have h1 := hs hfin.1
    rw [show baseBlk + 128 * 1 = baseBlk + 128 by omega] at h1
    exact leSuper28_sound hh64_eq rfl h1 hfin.2
  exact hP hok

theorem checkChunk0_416to512_sound (ht : LogTableOK) {st dest : SuperState}
    (hInv : SuperSlotInv (416 * 65536) st) (hok : checkChunk0_416to512 st dest = true) :
    SuperSlotInv (512 * 65536) dest := by
  have hm5_eq : mkKnotCheckCtx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    unfold mkKnotCheckCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hh64_eq : mkKnotCheckCtx.h64_2754 = simdH64 2754 := by
    unfold mkKnotCheckCtx; dsimp only
    rw [simdH64_eq_slotSum, repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 63]
  have hP : checkChunk0_416to512 st dest = true → SuperSlotInv (512 * 65536) dest := by
    unfold checkChunk0_416to512; dsimp only; simp only [forceNat_eq]
    rw [markFour2Branch_eq, hm5_eq]
    have hmul' (a b : ℕ) : Nat.mul a b = a * b := rfl
    simp only [hmul']
    have hmb14 := two_pow_sub_one_eq 16384
    have h2p7 : 2 ^ 7 * 16384 = 2097152 := by decide
    have hm (u bstart : ℕ) (he : bstart = u * 65536) (br : ℕ) (hbr : br = 1 ∨ br = 5) :
        ∀ j < 2 ^ 7 * 16384, (rawMark 2097152 bstart br seeds2160 0).testBit j = true ↔
          ∃ e ∈ seeds2160, e.1 ∣ 6 * (u * 65536 + j) + br := by
      intro j hj; rw [← he]; exact rawMark_chunk_bits_L hbr j (h2p7 ▸ hj)
    refine walkSubBlocks_sound ht (dSub := 14) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb14 (fun h => by cases h)
      7 (416 * 65536) _ _ st (Or.inr (by decide)) (by unfold lastBlock; decide)
      (hm 416 _ (by ring) 1 (Or.inl rfl)) (hm 416 _ (by ring) 5 (Or.inr rfl))
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hInv) (fun b => b = true → SuperSlotInv (512 * 65536) dest) _ fun s8 ok8 hs8 => ?_
    cases ok8 with | false => exact fun h => by cases h | true =>
    simp only [ite_true]
    have hs8' : SuperSlotInv (448 * 65536) s8 := by simpa only [show 416 * 65536 + 2 ^ 7 * 16384 = 448 * 65536 by decide] using hs8 rfl
    refine walkSubBlocks_sound ht (dSub := 14) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb14 (fun h => by cases h)
      7 (448 * 65536) _ _ s8 (Or.inr (by decide)) (by unfold lastBlock; decide)
      (hm 448 _ (by ring) 1 (Or.inl rfl)) (hm 448 _ (by ring) 5 (Or.inr rfl))
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs8') (fun b => b = true → SuperSlotInv (512 * 65536) dest) _ fun s9 ok9 hs9 => ?_
    cases ok9 with | false => exact fun h => by cases h | true =>
    simp only [ite_true]
    have hs9' : SuperSlotInv (480 * 65536) s9 := by simpa only [show 448 * 65536 + 2 ^ 7 * 16384 = 480 * 65536 by decide] using hs9 rfl
    refine walkSubBlocks_sound ht (dSub := 14) (by decide) (by decide) (by decide) (fun _ _ => rfl) hmb14 (fun h => by cases h)
      7 (480 * 65536) _ _ s9 (Or.inr (by decide)) (by unfold lastBlock; decide)
      (hm 480 _ (by ring) 1 (Or.inl rfl)) (hm 480 _ (by ring) 5 (Or.inr rfl))
      (by simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using hs9') (fun b => b = true → SuperSlotInv (512 * 65536) dest) _ fun last ok10 hslast hfin => ?_
    simp only [Bool.and_eq_true] at hfin
    have hslast' : SuperSlotInv (512 * 65536) last := by
      simpa only [show 480 * 65536 + 2 ^ 7 * 16384 = 512 * 65536 by decide] using hslast hfin.1
    exact leSuper28_sound hh64_eq rfl hslast' hfin.2
  exact hP hok


def subGroupDescValid (g : SubGroupDesc) : Bool :=
  Nat.beq g.sD (Nat.shiftLeft 1 g.dLog) &&
  Nat.blt 0 g.dLog && Nat.ble g.dLog 5 &&
  Nat.blt 0 g.H && Nat.ble g.H 16 &&
  Nat.blt 0 g.mInit && Nat.ble g.mInit 5 &&
  Nat.beq g.Hp (Nat.mul g.H g.mInit) &&
  Nat.ble 8 g.bin1 && Nat.blt g.bin1 17 &&
  Nat.ble 8 g.bin5 && Nat.blt g.bin5 17 &&
  (sliceList.any fun sl => Nat.beq sl.Q g.P && Nat.beq sl.H g.Hp && Nat.beq sl.kind 1 && Nat.beq sl.bin g.bin1 && Nat.beq sl.off g.off1) &&
  (sliceList.any fun sl => Nat.beq sl.Q g.P && Nat.beq sl.H g.Hp && Nat.beq sl.kind 2 && Nat.beq sl.bin g.bin5 && Nat.beq sl.off g.off5) &&
  Nat.blt (Nat.add (Nat.div (Nat.div 65536 g.sD) g.H) 1) (2 ^ 13 - 1) &&
  (g.qs.all fun q =>
    all78Mods.contains q &&
    Nat.blt 0 (modPeriod q) && Nat.beq (Nat.mod g.H (modPeriod q)) 0 &&
    Nat.ble (Nat.mul g.mInit (Nat.div g.H (modPeriod q))) (if modIsComb q then 5 else 10) &&
    (!modIsComb q || Nat.blt (modSh5 q) (modPeriod q)))

def ryZoneCfgValid (cfg : RYZoneCfg) : Bool :=
  budTbl64Pos cfg.tbl64 &&
  Nat.blt 0 cfg.kSupBig &&
  cfg.sgsDesc.all subGroupDescValid &&
  (!cfg.bin16Only || cfg.sgsDesc.all (fun g => Nat.beq g.bin1 16 && Nat.beq g.bin5 16))

theorem checkOneSubMod64F_eq_ite (tbl64 sD jj lo1 hi1 lo5 hi5 : ℕ) (sc : SubModCheck) :
    checkOneSubMod64F tbl64 sD jj lo1 hi1 lo5 hi5 sc =
      (let (loB, hiB) := ryBounds64 tbl64 sD jj sc.phi
       if Nat.blt hiB (Nat.shiftLeft 1 63) then
         let l1 := fold64 sc.Hq sc.m lo1
         let h1 := fold64 sc.Hq sc.m hi1
         let l5 := fold64 sc.Hq sc.m lo5
         let h5 := fold64 sc.Hq sc.m hi5
         if sc.isComb then
           let lC := Nat.add l1 (rotW 64 sc.Hq sc.mod64 l5 sc.sh5)
           let hC := Nat.add h1 (rotW 64 sc.Hq sc.mod64 h5 sc.sh5)
           simdLe64 sc.h64 (Nat.mul loB sc.copU1) (Nat.land lC sc.copF1) &&
           simdLe64 sc.h64 (Nat.land hC sc.copF1) (Nat.mul hiB sc.copU1)
         else
           simdLe64 sc.h64 (Nat.mul loB sc.copU1) (Nat.land l1 sc.copF1) &&
           simdLe64 sc.h64 (Nat.land h1 sc.copF1) (Nat.mul hiB sc.copU1) &&
           simdLe64 sc.h64 (Nat.mul loB sc.copU5) (Nat.land l5 sc.copF5) &&
           simdLe64 sc.h64 (Nat.land h5 sc.copF5) (Nat.mul hiB sc.copU5)
       else false) := by
  unfold checkOneSubMod64F ryBounds64F ryBounds64
  simp only [forceNat_eq]
  cases Nat.blt _ (Nat.shiftLeft 1 63) <;> cases sc.isComb <;> rfl

theorem checkOneSubMod64F_sound {tbl64 K sD jj H cap lo1 hi1 lo5 hi5 q : ℕ} (htbl : budTbl64Pos tbl64 = true)
    (hq : IsIndepMod q) (hsD : 0 < sD) (hK : 6 * K = knotSub sD jj)
    (hHpos : 0 < H) (hHqPos : 0 < modPeriod q) (hdiv : modPeriod q ∣ H)
    (hsh5 : modIsComb q = true → modSh5 q < modPeriod q)
    (hcap : (H / modPeriod q) * cap ≤ (if modIsComb q then 2 ^ 62 else 2 ^ 63))
    (hInv : SubAccInv K H cap lo1 hi1 lo5 hi5)
    (hok : checkOneSubMod64F tbl64 sD jj lo1 hi1 lo5 hi5 (mkSubModCheck q H) = true) :
    ∀ a < q, a.Coprime q →
      |(∑ n ∈ residueRange (knotSub sD jj) q a, roughWeight n) -
        ((knotSub sD jj : ℝ) + mValSub sD jj) / (q.totient : ℝ)| ≤ (budR64For tbl64 q.totient (jj / sD) : ℝ) := by
  obtain ⟨gLo1, gHi1, gLo5, gHi5, hgc, el1, eh1, el5, eh5, hgr⟩ := hInv
  set Hq := modPeriod q; set m := H / Hq
  have hH_eq : H = Hq * m := (Nat.mul_div_cancel' hdiv).symm
  have hmPos : 0 < m := Nat.div_pos (Nat.le_of_dvd hHpos hdiv) hHqPos
  have hcap64 : cap ≤ 2 ^ 64 := by
    have : 1 * cap ≤ m * cap := Nat.mul_le_mul_right cap hmPos
    have : m * cap ≤ 2 ^ 63 := by split_ifs at hcap <;> omega
    omega
  rw [checkOneSubMod64F_eq_ite] at hok; unfold mkSubModCheck at hok; dsimp only at hok
  rw [totientFast_eq] at hok
  cases hhiB : Nat.blt (ryBounds64 tbl64 sD jj q.totient).2 (Nat.shiftLeft 1 63) with
  | false => rw [hhiB] at hok; cases hok
  | true =>
    simp only [hhiB, ite_true] at hok
    have hhiB_lt : (ryBounds64 tbl64 sD jj q.totient).2 < 2 ^ 63 := by
      have := Nat.blt_eq.mp hhiB; rwa [shiftLeft_one_eq] at this
    have hloB_lt : (ryBounds64 tbl64 sD jj q.totient).1 < 2 ^ 63 := by
      have h1 := ryBounds64_fst_le_snd (tbl64 := tbl64) (sD := sD) (jj := jj) (phi := q.totient)
        (budR64For_pos htbl ⟨q, mod_mem_all78 hq, rfl⟩)
      omega
    have hHq_def : modPeriod q = Hq := rfl
    have hm_def : H / Hq = m := rfl
    rw [hHq_def, hm_def, el1, eh1, el5, eh5, hH_eq] at hok
    rw [fold64_sound hHqPos (fun r hr => (hgc r (hH_eq ▸ hr)).1.trans_le hcap64),
        fold64_sound hHqPos (fun r hr => (hgc r (hH_eq ▸ hr)).2.1.trans_le hcap64),
        fold64_sound hHqPos (fun r hr => (hgc r (hH_eq ▸ hr)).2.2.1.trans_le hcap64),
        fold64_sound hHqPos (fun r hr => (hgc r (hH_eq ▸ hr)).2.2.2.trans_le hcap64)] at hok
    let fL1 (r0 : ℕ) := ∑ t ∈ Finset.range m, gLo1 (r0 + Hq * t)
    let fH1 (r0 : ℕ) := ∑ t ∈ Finset.range m, gHi1 (r0 + Hq * t)
    let fL5 (r0 : ℕ) := ∑ t ∈ Finset.range m, gLo5 (r0 + Hq * t)
    let fH5 (r0 : ℕ) := ∑ t ∈ Finset.range m, gHi5 (r0 + Hq * t)
    have hsum_lt (F : ℕ → ℕ) (hF : ∀ r < H, F r < cap) (r0 : ℕ) (hr0 : r0 < Hq) :
        (∑ t ∈ Finset.range m, F (r0 + Hq * t)) < m * cap := by
      have h1 : (∑ t ∈ Finset.range m, F (r0 + Hq * t)) < ∑ _t ∈ Finset.range m, cap := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hmPos.ne')
        intro t ht
        have ht' := Finset.mem_range.mp ht
        have : r0 + Hq * t < H := by rw [hH_eq]; have := Nat.mul_le_mul_left Hq ht'; rw [Nat.mul_succ] at this; omega
        exact hF _ this
      simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using h1
    have hbr_real (r0 : ℕ) (hr0 : r0 < Hq) :
        (fL1 r0 : ℝ) ≤ (srScale : ℝ) * branchRoughSum K Hq 1 r0 ∧
        (srScale : ℝ) * branchRoughSum K Hq 1 r0 ≤ (fH1 r0 : ℝ) ∧
        (fL5 r0 : ℝ) ≤ (srScale : ℝ) * branchRoughSum K Hq 5 r0 ∧
        (srScale : ℝ) * branchRoughSum K Hq 5 r0 ≤ (fH5 r0 : ℝ) := by
      have h1 := (branchRoughSum_fold (K := K) (branch := 1) hHqPos hmPos hr0).symm
      have h5 := (branchRoughSum_fold (K := K) (branch := 5) hHqPos hmPos hr0).symm
      rw [← hH_eq] at h1 h5
      dsimp only [fL1, fH1, fL5, fH5]
      rw [h1, h5, Finset.mul_sum, Finset.mul_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum]
      refine ⟨Finset.sum_le_sum fun t ht => ?_, Finset.sum_le_sum fun t ht => ?_,
              Finset.sum_le_sum fun t ht => ?_, Finset.sum_le_sum fun t ht => ?_⟩ <;>
        (have ht' := Finset.mem_range.mp ht
         have hlt : r0 + Hq * t < H := by rw [hH_eq]; have := Nat.mul_le_mul_left Hq ht'; rw [Nat.mul_succ] at this; omega)
      · exact (hgr _ hlt).1
      · exact (hgr _ hlt).2.1
      · exact (hgr _ hlt).2.2.1
      · exact (hgr _ hlt).2.2.2
    have hval_nn (a : ℕ) : 0 ≤ ∑ n ∈ residueRange (knotSub sD jj) q a, roughWeight n :=
      Finset.sum_nonneg fun n _ => by unfold roughWeight; split; exact Real.log_nonneg (by have := Nat.minFac_le (show 0 < n by by_contra h0; simp [show n = 0 by omega, cutoff] at *); exact_mod_cast (by unfold cutoff at *; omega)); exact le_refl 0
    cases hC : modIsComb q with
    | true =>
      rw [hC] at hok hcap
      simp only [ite_true, Bool.and_eq_true] at hok hcap
      have hsh5_lt := hsh5 hC
      have hlt62 (F : ℕ → ℕ) (hF : ∀ r < H, F r < cap) (r0 : ℕ) (hr0 : r0 < Hq) :
          (∑ t ∈ Finset.range m, F (r0 + Hq * t)) < 2 ^ 62 := (hsum_lt F hF r0 hr0).trans_le hcap
      have hrotL : rotW 64 Hq (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 Hq)) 1) (slotSum 64 Hq fL5) (modSh5 q) =
          slotSum 64 Hq (fun r => fL5 ((r + Hq - modSh5 q) % Hq)) := by
        rw [two_pow_sub_one_eq]; exact rotW_slotSum (by decide) hsh5_lt
          (fun r hr => (hlt62 gLo5 (fun i hi => (hgc i hi).2.2.1) r hr).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
      have hrotH : rotW 64 Hq (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 Hq)) 1) (slotSum 64 Hq fH5) (modSh5 q) =
          slotSum 64 Hq (fun r => fH5 ((r + Hq - modSh5 q) % Hq)) := by
        rw [two_pow_sub_one_eq]; exact rotW_slotSum (by decide) hsh5_lt
          (fun r hr => (hlt62 gHi5 (fun i hi => (hgc i hi).2.2.2) r hr).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
      change simdLe64 _ _ (Nat.land (slotSum 64 Hq fL1 + rotW _ _ _ (slotSum 64 Hq fL5) (modSh5 q)) _) = true ∧
             simdLe64 _ (Nat.land (slotSum 64 Hq fH1 + rotW _ _ _ (slotSum 64 Hq fH5) (modSh5 q)) _) _ = true at hok
      rw [hrotL, slotSum_add, hrotH, slotSum_add] at hok
      have hband := simdBand_sound hloB_lt hhiB_lt
        (fun r hr => by
          have h1 := hlt62 gLo1 (fun i hi => (hgc i hi).1) r hr
          have h2 := hlt62 gLo5 (fun i hi => (hgc i hi).2.2.1) ((r + Hq - modSh5 q) % Hq) (Nat.mod_lt _ hHqPos)
          dsimp only [fL1, fL5]; omega)
        (fun r hr => by
          have h1 := hlt62 gHi1 (fun i hi => (hgc i hi).2.1) r hr
          have h2 := hlt62 gHi5 (fun i hi => (hgc i hi).2.2.2) ((r + Hq - modSh5 q) % Hq) (Nat.mod_lt _ hHqPos)
          dsimp only [fH1, fH5]; omega) hok.1 hok.2
      intro a ha hcop
      obtain ⟨r, hr, hrEq, hsum⟩ := residueRange_comb_eq (K := K) hq hC ha hcop
      have hbd := hband r hr (by change ((6 * r + 1) % q).Coprime q; rwa [hrEq])
      have hr1 := hbr_real r hr
      have hr5 := hbr_real ((r + Hq - modSh5 q) % Hq) (Nat.mod_lt _ hHqPos)
      have hloR : ((fL1 r + fL5 ((r + Hq - modSh5 q) % Hq) : ℕ) : ℝ) ≤
          (srScale : ℝ) * ∑ n ∈ residueRange (knotSub sD jj) q a, roughWeight n := by
        rw [← hK, hsum, Nat.cast_add, mul_add]; linarith only [hr1.1, hr5.2.2.1]
      have hhiR : (srScale : ℝ) * ∑ n ∈ residueRange (knotSub sD jj) q a, roughWeight n ≤
          ((fH1 r + fH5 ((r + Hq - modSh5 q) % Hq) : ℕ) : ℝ) := by
        rw [← hK, hsum, Nat.cast_add, mul_add]; linarith only [hr1.2.1, hr5.2.2.2]
      exact ryBounds64_sound hsD (Nat.totient_pos.mpr (by have := hq.1; omega)) (hval_nn a) hloR hhiR hbd.1 hbd.2
    | false =>
      rw [hC] at hok hcap
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hok hcap
      have hband1 := simdBand_sound hloB_lt hhiB_lt
        (fun r hr => (hsum_lt gLo1 (fun i hi => (hgc i hi).1) r hr).trans_le hcap)
        (fun r hr => (hsum_lt gHi1 (fun i hi => (hgc i hi).2.1) r hr).trans_le hcap) hok.1.1.1 hok.1.1.2
      have hband5 := simdBand_sound hloB_lt hhiB_lt
        (fun r hr => (hsum_lt gLo5 (fun i hi => (hgc i hi).2.2.1) r hr).trans_le hcap)
        (fun r hr => (hsum_lt gHi5 (fun i hi => (hgc i hi).2.2.2) r hr).trans_le hcap) hok.1.2 hok.2
      intro a ha hcop
      rcases residueRange_twoBr_eq (K := K) hq hC ha hcop with ⟨r, hr, hrEq, hsum⟩ | ⟨r, hr, hrEq, hsum⟩
      · have hbd := hband1 r hr (by change ((6 * r + 1) % q).Coprime q; rwa [hrEq])
        have hr1 := hbr_real r hr
        have hreq : (∑ n ∈ residueRange (knotSub sD jj) q a, roughWeight n) = branchRoughSum K Hq 1 r := by
          rw [← hK, hsum]
        rw [hreq]
        exact ryBounds64_sound hsD (Nat.totient_pos.mpr (by have := hq.1; omega))
          (by rw [← hreq]; exact hval_nn a) hr1.1 hr1.2.1 hbd.1 hbd.2
      · have hbd := hband5 r hr (by change ((6 * r + 5) % q).Coprime q; rwa [hrEq])
        have hr5 := hbr_real r hr
        have hreq : (∑ n ∈ residueRange (knotSub sD jj) q a, roughWeight n) = branchRoughSum K Hq 5 r := by
          rw [← hK, hsum]
        rw [hreq]
        exact ryBounds64_sound hsD (Nat.totient_pos.mpr (by have := hq.1; omega))
          (by rw [← hreq]; exact hval_nn a) hr5.2.2.1 hr5.2.2.2 hbd.1 hbd.2


theorem walkSubDirect64_sound (ht : LogTableOK) {tbl64 : ℕ} (htbl : budTbl64Pos tbl64 = true) {g : SubGroupDesc} (hg_ok : subGroupDescValid g = true)
    {blk s1 s5 : ℕ} (hfb : firstBlock ≤ blk) (hhi : blk + 1 ≤ lastBlock)
    (hb1 : ∀ j < 65536, s1.testBit j = true ↔ cutoff < (6 * (blk * 65536 + j) + 1).minFac)
    (hb5 : ∀ j < 65536, s5.testBit j = true ↔ cutoff < (6 * (blk * 65536 + j) + 5).minFac) :
    let step := 65536 / g.sD
    ∀ (d t p1 p5 lo1 hi1 lo5 hi5 : ℕ),
      d ≤ g.dLog → t + 2 ^ d ≤ g.sD →
      p1 = slotSum 13 (2 ^ d * step) (fun i => if s1.testBit (t * step + i) then 1 else 0) →
      p5 = slotSum 13 (2 ^ d * step) (fun i => if s5.testBit (t * step + i) then 1 else 0) →
      SubAccInv (blk * 65536 + t * step) g.H (g.mInit * 2 ^ 59 + t * 2 ^ 46) lo1 hi1 lo5 hi5 →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → ℕ → ℕ → Bool → α),
        (∀ l1 h1 l5 h5 ok,
          (ok = true →
            (t + 2 ^ d < g.sD → SubAccInv (blk * 65536 + (t + 2 ^ d) * step) g.H
              (g.mInit * 2 ^ 59 + (t + 2 ^ d) * 2 ^ 46) l1 h1 l5 h5) ∧
            ∀ u, t ≤ u → u < t + 2 ^ d → u + 1 < g.sD →
              ∀ q ∈ g.qs, ∀ a < q, a.Coprime q →
                |(∑ n ∈ residueRange (knotSub g.sD (g.sD * (blk - firstBlock) + (u + 1))) q a, roughWeight n) -
                  ((knotSub g.sD (g.sD * (blk - firstBlock) + (u + 1)) : ℝ) +
                    mValSub g.sD (g.sD * (blk - firstBlock) + (u + 1))) / (q.totient : ℝ)| ≤
                  (budR64For tbl64 q.totient ((g.sD * (blk - firstBlock) + (u + 1)) / g.sD) : ℝ)) →
          P (k l1 h1 l5 h5 ok)) →
        P (walkSubDirect64 tbl64 masks13to64_16 (mkSubGroupPre g) blk d t p1 p5 lo1 hi1 lo5 hi5 k) := by
  have hmulN (a b : ℕ) : Nat.mul a b = a * b := rfl
  have hmodN (a b : ℕ) : Nat.mod a b = a % b := rfl
  have hdivN (a b : ℕ) : Nat.div a b = a / b := rfl
  unfold subGroupDescValid at hg_ok
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, List.contains_eq_mem, hmulN, hmodN, hdivN] at hg_ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsD_eq, hdLog0⟩, hdLog5⟩, hHpos⟩, hH16⟩, hmInit0⟩, hmInit5⟩, hHpEq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hg_cap⟩, hqsOk⟩ := hg_ok
  rw [shiftLeft_one_eq] at hsD_eq
  have hsD_pos : 0 < g.sD := by rw [hsD_eq]; exact Nat.two_pow_pos _
  have hsD_le32 : g.sD ≤ 32 := by rw [hsD_eq]; exact Nat.pow_le_pow_right (by decide) hdLog5
  have hsD_dvd : g.sD ∣ 65536 := by
    rw [hsD_eq, show (65536 : ℕ) = 2 ^ 16 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
  have hsD_dvd_ks : g.sD ∣ knotStep := dvd_trans hsD_dvd (by decide)
  dsimp only
  set step := 65536 / g.sD
  have hstep_mul : step * g.sD = 65536 := Nat.div_mul_cancel hsD_dvd
  have hstep_pos : 0 < step := Nat.div_pos (by omega) hsD_pos
  have hstep_cap : step / g.H + 1 < 2 ^ 13 - 1 := hg_cap
  intro d; induction d with
  | zero =>
    intro t p1 p5 lo1 hi1 lo5 hi5 _ ht_le hp1 hp5 hInv α P k hk
    change P (Bool.rec _ (k lo1 hi1 lo5 hi5 true) (Nat.beq (Nat.add t 1) g.sD))
    by_cases hlast : t + 1 = g.sD
    · rw [show Nat.beq (Nat.add t 1) g.sD = true from Nat.beq_eq.mpr hlast]; dsimp only
      exact hk lo1 hi1 lo5 hi5 true (fun _ => ⟨fun hlt => by simp only [pow_zero] at hlt; omega, fun u hu1 hu2 hu3 => by simp only [pow_zero] at hu2; omega⟩)
    · rw [show Nat.beq (Nat.add t 1) g.sD = false from Bool.eq_false_iff.mpr fun h => hlast (Nat.beq_eq.mp h)]; dsimp only
      dsimp only [mkSubGroupPre]; simp only [forceNat_eq]
      have ht_lt : t + 1 < g.sD := by simp only [pow_zero] at ht_le; omega
      set k0 := blk * 65536 + t * step
      set a := 6 * k0 + 1
      set b := 6 * (k0 + step - 1) + 5
      have hb_le : b ≤ upper := by
        have hts : (t + 1) * step ≤ 65536 := by
          calc (t + 1) * step ≤ g.sD * step := Nat.mul_le_mul_right step ht_lt.le
            _ = 65536 := by rw [Nat.mul_comm, hstep_mul]
        have hts' : t * step + step ≤ 65536 := by rw [Nat.add_mul, Nat.one_mul] at hts; exact hts
        unfold upper lastBlock knotStep at *; dsimp only [b, k0]; omega
      have hlhi_cap : ryLogHi b ≤ 6500000000 := ryLogHi_le ht (by dsimp only [b]; omega) hb_le
      have hllo_cap : ryLogLo a ≤ 6500000000 := by
        have h := ryLogBounds ht (b := b) (by dsimp only [a]; omega) (le_refl a) (by dsimp only [a, b]; omega)
        exact (show ryLogLo a ≤ ryLogHi b by exact_mod_cast (h.1.trans h.2)).trans hlhi_cap
      set s1t := s1 >>> (t * step)
      set s5t := s5 >>> (t * step)
      have hp1' : p1 = slotSum 13 step (fun i => if s1t.testBit i then 1 else 0) := by
        rw [hp1, pow_zero, one_mul]; apply slotSum_congr; intro i _
        dsimp only [s1t]; rw [Nat.testBit_shiftRight]
      have hp5' : p5 = slotSum 13 step (fun i => if s5t.testBit i then 1 else 0) := by
        rw [hp5, pow_zero, one_mul]; apply slotSum_congr; intro i _
        dsimp only [s5t]; rw [Nat.testBit_shiftRight]
      have hrc1 := rot_cnt_eq_len (qp := g.H) (len := step) (kStart := k0) (s := s1t) hHpos hstep_cap
      have hrc5 := rot_cnt_eq_len (qp := g.H) (len := step) (kStart := k0) (s := s5t) hHpos hstep_cap
      dsimp only at hrc1 hrc5
      have hm13 : Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 g.H)) 1 = 2 ^ (13 * g.H) - 1 := two_pow_sub_one_eq _
      have hc1_eq : expand13to64 masks13to64_16 (rotW 13 g.H (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 g.H)) 1)
          (Nat.mod p1 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 g.H)) 1)) (Nat.mod k0 g.H)) =
          slotSum 64 g.H (fun r => ∑ j ∈ (Finset.range step).filter (fun j => (k0 + j) % g.H = r), if s1t.testBit j then 1 else 0) := by
        rw [hm13, hp1']; change expand13to64 masks13to64_16 (rotW 13 g.H (2 ^ (13 * g.H) - 1) (_ % _) (k0 % g.H)) = _
        rw [hrc1.2]; exact expand13to64_16_slotSum hH16 hrc1.1
      have hc5_eq : expand13to64 masks13to64_16 (rotW 13 g.H (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 g.H)) 1)
          (Nat.mod p5 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 13 g.H)) 1)) (Nat.mod k0 g.H)) =
          slotSum 64 g.H (fun r => ∑ j ∈ (Finset.range step).filter (fun j => (k0 + j) % g.H = r), if s5t.testBit j then 1 else 0) := by
        rw [hm13, hp5']; change expand13to64 masks13to64_16 (rotW 13 g.H (2 ^ (13 * g.H) - 1) (_ % _) (k0 % g.H)) = _
        rw [hrc5.2]; exact expand13to64_16_slotSum hH16 hrc5.1
      obtain ⟨gLo1, gHi1, gLo5, gHi5, hgc, el1, eh1, el5, eh5, hgr⟩ := hInv
      let c1f (r : ℕ) := ∑ j ∈ (Finset.range step).filter (fun j => (k0 + j) % g.H = r), if s1t.testBit j then 1 else 0
      let c5f (r : ℕ) := ∑ j ∈ (Finset.range step).filter (fun j => (k0 + j) % g.H = r), if s5t.testBit j then 1 else 0
      have hnext_inv : SubAccInv (blk * 65536 + (t + 1) * step) g.H
          (g.mInit * 2 ^ 59 + (t + 1) * 2 ^ 46)
          (lo1 + slotSum 64 g.H c1f * ryLogLo a) (hi1 + slotSum 64 g.H c1f * ryLogHi b)
          (lo5 + slotSum 64 g.H c5f * ryLogLo a) (hi5 + slotSum 64 g.H c5f * ryLogHi b) := by
        have hKeq : blk * 65536 + (t + 1) * step = k0 + step := by dsimp only [k0]; ring
        rw [hKeq]
        have hwin (st br r : ℕ) (hbr : br = 1 ∨ br = 5)
            (hsp : ∀ j < step, st.testBit j = true ↔ cutoff < (6 * (k0 + j) + br).minFac) :
            ((∑ j ∈ (Finset.range step).filter (fun j => (k0 + j) % g.H = r), if st.testBit j then 1 else 0 : ℕ) : ℝ) * (ryLogLo a : ℝ) ≤
              (srScale : ℝ) * (∑ j ∈ (Finset.range step).filter (fun j => (k0 + j) % g.H = r), roughWeight (6 * (k0 + j) + br)) ∧
            (srScale : ℝ) * (∑ j ∈ (Finset.range step).filter (fun j => (k0 + j) % g.H = r), roughWeight (6 * (k0 + j) + br)) ≤
              ((∑ j ∈ (Finset.range step).filter (fun j => (k0 + j) % g.H = r), if st.testBit j then 1 else 0 : ℕ) : ℝ) * (ryLogHi b : ℝ) := by
          rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          constructor <;> apply Finset.sum_le_sum <;> intro j hj
          · have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            by_cases hbit : st.testBit j = true
            · have hrough := (hsp j hjlt).mp hbit
              simp only [hbit, ite_true, Nat.cast_one, one_mul, roughWeight, hrough]
              exact (ryLogBounds ht (b := b) (by dsimp only [a]; omega) (by dsimp only [a]; rcases hbr with rfl | rfl <;> omega)
                (by dsimp only [b]; rcases hbr with rfl | rfl <;> omega)).1
            · have hnr : ¬(cutoff < (6 * (k0 + j) + br).minFac) := fun h => hbit ((hsp j hjlt).mpr h)
              unfold roughWeight; rw [ite_eq_right hbit, ite_eq_right hnr]; simp
          · have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            by_cases hbit : st.testBit j = true
            · have hrough := (hsp j hjlt).mp hbit
              simp only [hbit, ite_true, Nat.cast_one, one_mul, roughWeight, hrough]
              exact (ryLogBounds ht (a := a) (by dsimp only [a]; omega) (by dsimp only [a]; rcases hbr with rfl | rfl <;> omega)
                (by dsimp only [b]; rcases hbr with rfl | rfl <;> omega)).2
            · have hnr : ¬(cutoff < (6 * (k0 + j) + br).minFac) := fun h => hbit ((hsp j hjlt).mpr h)
              unfold roughWeight; rw [ite_eq_right hbit, ite_eq_right hnr]; simp
        have hstep_lt (j : ℕ) (hj : j < step) : t * step + j < 65536 := by
          have : (t + 1) * step ≤ g.sD * step := Nat.mul_le_mul_right step ht_lt.le
          rw [Nat.mul_comm g.sD, hstep_mul, Nat.add_mul, Nat.one_mul] at this; omega
        have hsp1 (j : ℕ) (hj : j < step) : s1t.testBit j = true ↔ cutoff < (6 * (k0 + j) + 1).minFac := by
          dsimp only [s1t, k0]; rw [Nat.testBit_shiftRight, Nat.add_assoc]; exact hb1 _ (hstep_lt j hj)
        have hsp5 (j : ℕ) (hj : j < step) : s5t.testBit j = true ↔ cutoff < (6 * (k0 + j) + 5).minFac := by
          dsimp only [s5t, k0]; rw [Nat.testBit_shiftRight, Nat.add_assoc]; exact hb5 _ (hstep_lt j hj)
        have hmul_b (c l : ℕ) (hc : c < 2 ^ 13) (hl : l ≤ 6500000000) : c * l < 2 ^ 46 := by
          have h1 : l < 2 ^ 33 := hl.trans_lt (by decide)
          have h2 : c * l < 2 ^ 13 * 2 ^ 33 := Nat.mul_lt_mul_of_lt_of_lt hc h1
          simpa only [← pow_add] using h2
        refine ⟨fun r => gLo1 r + c1f r * ryLogLo a, fun r => gHi1 r + c1f r * ryLogHi b,
                fun r => gLo5 r + c5f r * ryLogLo a, fun r => gHi5 r + c5f r * ryLogHi b,
          fun r hr => ?_, by rw [el1, slotSum_mul, slotSum_add], by rw [eh1, slotSum_mul, slotSum_add],
          by rw [el5, slotSum_mul, slotSum_add], by rw [eh5, slotSum_mul, slotSum_add], fun r hr => ?_⟩
        · have hc := hgc r hr
          have h1 := hmul_b (c1f r) (ryLogLo a) (hrc1.1 r hr) hllo_cap
          have h2 := hmul_b (c1f r) (ryLogHi b) (hrc1.1 r hr) hlhi_cap
          have h3 := hmul_b (c5f r) (ryLogLo a) (hrc5.1 r hr) hllo_cap
          have h4 := hmul_b (c5f r) (ryLogHi b) (hrc5.1 r hr) hlhi_cap
          dsimp only
          rw [show (t + 1) * 2 ^ 46 = t * 2 ^ 46 + 2 ^ 46 by ring]
          exact ⟨by omega, by omega, by omega, by omega⟩
        · have hrp := hgr r hr
          have hw1 := hwin s1t 1 r (Or.inl rfl) hsp1
          have hw5 := hwin s5t 5 r (Or.inr rfl) hsp5
          dsimp only [c1f, c5f]
          rw [branchRoughSum_add (K := k0) (len := step) (qp := g.H) (branch := 1) (r := r),
              branchRoughSum_add (K := k0) (len := step) (qp := g.H) (branch := 5) (r := r),
              mul_add (srScale : ℝ), mul_add (srScale : ℝ)]
          simp only [Nat.cast_add, Nat.cast_mul]
          exact ⟨by linarith only [hrp.1, hw1.1], by linarith only [hrp.2.1, hw1.2],
                 by linarith only [hrp.2.2.1, hw5.1], by linarith only [hrp.2.2.2, hw5.2]⟩
      have haddN (x y : ℕ) : Nat.add x y = x + y := rfl
      have hsubN (x y : ℕ) : Nat.sub x y = x - y := rfl
      have hstep_def : 65536 / g.sD = step := rfl
      have hk0_def : blk * 65536 + t * step = k0 := rfl
      have ha_def : 6 * k0 + 1 = a := rfl
      have hb_def : 6 * (k0 + step - 1) + 5 = b := rfl
      simp only [haddN, hmulN, hdivN, hsubN, shiftLeft_one_eq, hstep_def, hk0_def, ha_def, hb_def]
      simp only [hmulN, hsubN, shiftLeft_one_eq] at hc1_eq hc5_eq
      rw [hc1_eq, hc5_eq]
      apply hk; intro hok
      refine ⟨fun _ => by simpa only [pow_zero] using hnext_inv, fun u hu1 hu2 _ q hqM a ha hcop => ?_⟩
      have hu_eq : u = t := by simp only [pow_zero] at hu2; omega
      rw [hu_eq]
      have hqOk := hqsOk q hqM
      obtain ⟨⟨⟨⟨hq78, hqHpos⟩, hqHdiv⟩, hqCap⟩, hqSh5⟩ := hqOk
      have hInd : IsIndepMod q := by
        have hq78' : q ∈ all78Mods := of_decide_eq_true hq78
        unfold all78Mods at hq78'
        have hf := (List.mem_filter.mp hq78').2
        have hlt := List.mem_range.mp (List.mem_filter.mp hq78').1
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hf
        exact ⟨hf.1, by omega, hf.2⟩
      have hK_sub : 6 * (blk * 65536 + (t + 1) * step) =
          knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1)) := by
        unfold knotSub firstKnot knotStep
        have hstep6 : 6 * step = 393216 / g.sD := by
          dsimp only [step]
          have h1 : 393216 = 6 * 65536 := by decide
          rw [h1, Nat.mul_div_assoc 6 hsD_dvd]
        have hmul_fb : 393216 / g.sD * (g.sD * (blk - firstBlock)) = 393216 * (blk - firstBlock) := by
          rw [← Nat.mul_assoc, Nat.div_mul_cancel hsD_dvd_ks]
        rw [Nat.mul_add (393216 / g.sD), hmul_fb, Nat.mul_add 6,
            show 6 * ((t + 1) * step) = (6 * step) * (t + 1) by ring, hstep6,
            show 6 * (blk * 65536) = 393216 * blk by ring]
        have hfb_eq : firstBlock * 393216 + 393216 * (blk - firstBlock) = 393216 * blk := by
          rw [Nat.mul_comm firstBlock, ← Nat.mul_add, Nat.add_sub_of_le hfb]
        omega
      have hcap_bd : (g.H / modPeriod q) * (g.mInit * 2 ^ 59 + (t + 1) * 2 ^ 46) ≤
          (if modIsComb q then 2 ^ 62 else 2 ^ 63) := by
        have h1 : (g.H / modPeriod q) * (g.mInit * 2 ^ 59 + (t + 1) * 2 ^ 46) =
            (g.mInit * (g.H / modPeriod q)) * 2 ^ 59 + (g.H / modPeriod q) * (t + 1) * 2 ^ 46 := by ring
        rw [h1]
        have h2 : (g.H / modPeriod q) ≤ 10 := by
          have : 1 * (g.H / modPeriod q) ≤ g.mInit * (g.H / modPeriod q) := Nat.mul_le_mul_right _ hmInit0
          have : (if modIsComb q then 5 else 10) ≤ 10 := by split <;> decide
          omega
        have h3 : (g.H / modPeriod q) * (t + 1) ≤ 10 * 32 := Nat.mul_le_mul h2 (by omega)
        have h4 : 10 * 32 * 2 ^ 46 < 2 ^ 59 := by
          have : 10 * 32 < 2 ^ 13 := by decide
          have := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos 46)
          simpa only [← pow_add] using this
        have h5 : (g.H / modPeriod q) * (t + 1) * 2 ^ 46 < 2 ^ 59 := by
          calc (g.H / modPeriod q) * (t + 1) * 2 ^ 46 ≤ 10 * 32 * 2 ^ 46 := Nat.mul_le_mul_right _ h3
            _ < 2 ^ 59 := h4
        split_ifs at hqCap ⊢
        · have h6 : g.mInit * (g.H / modPeriod q) * 2 ^ 59 ≤ 5 * 2 ^ 59 := Nat.mul_le_mul_right _ hqCap
          have h7 : 5 * 2 ^ 59 + 2 ^ 59 ≤ 2 ^ 62 := by
            have : (5 + 1) * 2 ^ 59 ≤ 2 ^ 3 * 2 ^ 59 := Nat.mul_le_mul_right _ (by decide)
            rw [Nat.add_mul, Nat.one_mul, ← pow_add] at this; exact this
          exact (Nat.add_le_add h6 h5.le).trans h7
        · have h6 : g.mInit * (g.H / modPeriod q) * 2 ^ 59 ≤ 10 * 2 ^ 59 := Nat.mul_le_mul_right _ hqCap
          have h7 : 10 * 2 ^ 59 + 2 ^ 59 ≤ 2 ^ 63 := by
            have : (10 + 1) * 2 ^ 59 ≤ 2 ^ 4 * 2 ^ 59 := Nat.mul_le_mul_right _ (by decide)
            rw [Nat.add_mul, Nat.one_mul, ← pow_add] at this; exact this
          exact (Nat.add_le_add h6 h5.le).trans h7
      have hsh5' : modIsComb q = true → modSh5 q < modPeriod q := by
        intro hc; rw [hc] at hqSh5; simpa only [Bool.not_true, Bool.false_or, Nat.blt_eq] using hqSh5
      have hchk1 := List.all_eq_true.mp hok (mkSubModCheck q g.H) (List.mem_map.mpr ⟨q, hqM, rfl⟩)
      exact checkOneSubMod64F_sound htbl hInd hsD_pos hK_sub hHpos hqHpos (Nat.dvd_of_mod_eq_zero hqHdiv)
        hsh5' hcap_bd hnext_inv hchk1 a ha hcop
  | succ d ih =>
    intro t p1 p5 lo1 hi1 lo5 hi5 hd ht_le hp1 hp5 hInv α P k hk
    change P (let half := Nat.shiftLeft 1 d
      let halfBits := Nat.mul 13 (Nat.mul half step)
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land p1 hMask) fun p1L =>
      forceNat (Nat.shiftRight p1 halfBits) fun p1R =>
      forceNat (Nat.land p5 hMask) fun p5L =>
      forceNat (Nat.shiftRight p5 halfBits) fun p5R =>
      brk (walkSubDirect64 tbl64 masks13to64_16 (mkSubGroupPre g) blk d t p1L p5L lo1 hi1 lo5 hi5 fun l1 h1 l5 h5 ok1 =>
        Bool.rec (k l1 h1 l5 h5 false)
          (brk (walkSubDirect64 tbl64 masks13to64_16 (mkSubGroupPre g) blk d (Nat.add t half) p1R p5R l1 h1 l5 h5 k)) ok1))
    dsimp only; simp only [forceNat_eq, brk_eq, shiftLeft_one_eq]
    have hsubN (x y : ℕ) : Nat.sub x y = x - y := rfl
    have haddN (x y : ℕ) : Nat.add x y = x + y := rfl
    simp only [hsubN, hmulN, haddN]
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hsplit (s : ℕ) (p : ℕ) (hp : p = slotSum 13 (2 ^ (d + 1) * step) (fun i => if s.testBit (t * step + i) then 1 else 0)) :
        Nat.land p (2 ^ (13 * (2 ^ d * step)) - 1) =
          slotSum 13 (2 ^ d * step) (fun i => if s.testBit (t * step + i) then 1 else 0) ∧
        Nat.shiftRight p (13 * (2 ^ d * step)) =
          slotSum 13 (2 ^ d * step) (fun i => if s.testBit ((t + 2 ^ d) * step + i) then 1 else 0) := by
      have hlen2 : 2 ^ (d + 1) * step = 2 ^ d * step + 2 ^ d * step := by rw [hpow2, Nat.add_mul]
      rw [hlen2, slotSum_add_split] at hp
      have hlt : slotSum 13 (2 ^ d * step) (fun i => if s.testBit (t * step + i) then 1 else 0) <
          2 ^ (13 * (2 ^ d * step)) := slotSum_lt (fun _ _ => by split <;> decide)
      constructor
      · change p &&& (2 ^ (13 * (2 ^ d * step)) - 1) = _
        rw [hp, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      · change p >>> (13 * (2 ^ d * step)) = _
        rw [hp, Nat.shiftRight_eq_div_pow, div_add_mul_two_pow hlt]
        apply slotSum_congr; intro i _; congr 2; ring
    have hs1 := hsplit s1 p1 hp1
    have hs5 := hsplit s5 p5 hp5
    have hadd_eq : t + 2 ^ d + 2 ^ d = t + 2 ^ (d + 1) := by omega
    refine ih t _ _ lo1 hi1 lo5 hi5 (by omega) ((Nat.add_le_add_left (by rw [hpow2]; exact Nat.le_add_right _ _) t).trans ht_le) hs1.1 hs5.1 hInv P _ fun l1 h1 l5 h5 ok1 hrec1 => ?_
    cases ok1 with
    | false => exact hk l1 h1 l5 h5 false (fun h => by cases h)
    | true =>
      dsimp only
      obtain ⟨hinv1, hsub1⟩ := hrec1 rfl
      have ht_lt : t + 2 ^ d < g.sD := by have : 0 < 2 ^ d := Nat.two_pow_pos d; omega
      refine ih (t + 2 ^ d) _ _ l1 h1 l5 h5 (by omega) (by rw [hadd_eq]; exact ht_le) hs1.2 hs5.2 (hinv1 ht_lt) P k fun l2 h2 l52 h52 ok2 hrec2 => ?_
      exact hk l2 h2 l52 h52 ok2 fun hok2 => by
        obtain ⟨hinv2, hsub2⟩ := hrec2 hok2
        refine ⟨fun hlt => hadd_eq ▸ hinv2 (hadd_eq.symm ▸ hlt), fun u hu1 hu2 hu3 q hqM a ha hcop => ?_⟩
        by_cases hmid : u < t + 2 ^ d
        · exact hsub1 u hu1 hmid hu3 q hqM a ha hcop
        · exact hsub2 u (by omega) (by omega) hu3 q hqM a ha hcop


theorem checkSubKnots64F_sound (ht : LogTableOK)
    {cfg : RYZoneCfg} (hcfg : ryZoneCfgValid cfg = true)
    {blk s1 s5 : ℕ} {s : SuperState}
    (hfb : firstBlock ≤ blk) (hhi : blk + 1 ≤ lastBlock)
    (hInv : SuperSlotInv (blk * 65536) s)
    (hb1 : ∀ j < 65536, s1.testBit j = true ↔ cutoff < (6 * (blk * 65536 + j) + 1).minFac)
    (hb5 : ∀ j < 65536, s5.testBit j = true ↔ cutoff < (6 * (blk * 65536 + j) + 5).minFac)
    (hok : checkSubKnots64F cfg.tbl64 cfg.bin16Only masks13to64_16 (cfg.sgsDesc.map mkSubGroupPre) blk s
      (slotSum 13 65536 (fun i => if s1.testBit i then 1 else 0))
      (slotSum 13 65536 (fun i => if s5.testBit i then 1 else 0)) = true) :
    ∀ g ∈ cfg.sgsDesc, ∀ q ∈ g.qs, ∀ a < q, a.Coprime q →
      ∀ t, t + 1 < g.sD →
        |(∑ n ∈ residueRange (knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1))) q a, roughWeight n) -
          ((knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1)) : ℝ) +
            mValSub g.sD (g.sD * (blk - firstBlock) + (t + 1))) / (q.totient : ℝ)| ≤
          (budR64For cfg.tbl64 q.totient ((g.sD * (blk - firstBlock) + (t + 1)) / g.sD) : ℝ) := by
  unfold ryZoneCfgValid at hcfg
  simp only [Bool.and_eq_true] at hcfg
  obtain ⟨⟨⟨htbl, _⟩, hsgsValid⟩, hbin16Ok⟩ := hcfg
  obtain ⟨fLo, fHi, hf59, hsLo, hsHi, hreal⟩ := hInv
  unfold checkSubKnots64F at hok
  have hall_sgs : ∀ g ∈ cfg.sgsDesc,
      let sg := mkSubGroupPre g
      let lo1 := fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.lo g.bin1) (Nat.mul 64 g.off1)) sg.maskHp)
      let hi1 := fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.hi g.bin1) (Nat.mul 64 g.off1)) sg.maskHp)
      let lo5 := fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.lo g.bin5) (Nat.mul 64 g.off5)) sg.maskHp)
      let hi5 := fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.hi g.bin5) (Nat.mul 64 g.off5)) sg.maskHp)
      walkSubDirect64 cfg.tbl64 masks13to64_16 sg blk g.dLog 0
        (slotSum 13 65536 (fun i => if s1.testBit i then 1 else 0))
        (slotSum 13 65536 (fun i => if s5.testBit i then 1 else 0))
        lo1 hi1 lo5 hi5 (fun _ _ _ _ ok => ok) = true := by
    cases hb16 : cfg.bin16Only with
    | false =>
      rw [hb16] at hok; dsimp only at hok
      rw [withBins8to16_eq, withBins8to16_eq] at hok
      intro g hg
      have h1 := List.all_eq_true.mp hok (mkSubGroupPre g) (List.mem_map.mpr ⟨g, hg, rfl⟩)
      dsimp only [mkSubGroupPre] at h1 ⊢
      simpa only [forceNat_eq] using h1
    | true =>
      rw [hb16] at hok hbin16Ok; dsimp only at hok
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true, Nat.beq_eq] at hbin16Ok
      simp only [forceNat_eq, bin16_shift_eq] at hok
      intro g hg
      obtain ⟨hb1_16, hb5_16⟩ := hbin16Ok g hg
      have h1 := List.all_eq_true.mp hok (mkSubGroupPre g) (List.mem_map.mpr ⟨g, hg, rfl⟩)
      dsimp only [mkSubGroupPre] at h1 ⊢
      rwa [hb1_16, hb5_16]
  intro g hg q hqm a ha hcop t ht2
  have hg_ok := List.all_eq_true.mp hsgsValid g hg
  have hg_ok_copy := hg_ok
  unfold subGroupDescValid at hg_ok
  have hmulN (x y : ℕ) : Nat.mul x y = x * y := rfl
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, List.contains_eq_mem, hmulN] at hg_ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsD_eq, hdLog0⟩, hdLog5⟩, hHpos⟩, hH16⟩, hmInit0⟩, hmInit5⟩, hHpEq⟩, hbin1_8⟩, hbin1_17⟩, hbin5_8⟩, hbin5_17⟩, hEX1⟩, hEX5⟩, _⟩, _⟩ := hg_ok
  obtain ⟨sl1, hsl1, hsp1⟩ := List.any_eq_true.mp hEX1
  obtain ⟨sl5, hsl5, hsp5⟩ := List.any_eq_true.mp hEX5
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsp1 hsp5
  obtain ⟨⟨⟨⟨_, hsH1⟩, hsK1⟩, hsB1⟩, hsO1⟩ := hsp1
  obtain ⟨⟨⟨⟨_, hsH5⟩, hsK5⟩, hsB5⟩, hsO5⟩ := hsp5
  have hchkG := hall_sgs g hg
  dsimp only [mkSubGroupPre] at hchkG
  obtain ⟨hb1_17, hoff1, -, -⟩ := slice_bounds_of_mem hsl1
  obtain ⟨hb5_17, hoff5, -, -⟩ := slice_bounds_of_mem hsl5
  have hp59 : 2 ^ 59 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hextract (sl : SliceSpec) (hsl : sl ∈ sliceList) (hsH : sl.H = g.Hp) (hbin8 : 8 ≤ sl.bin) (hb17 : sl.bin < 17) (hoff : sl.off + sl.H ≤ 162) :
      fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.lo sl.bin) (Nat.mul 64 sl.off)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.Hp)) 1)) =
        slotSum 64 g.H (fun r0 => ∑ u ∈ Finset.range g.mInit, fLo (sl.slotBase + (r0 + g.H * u))) ∧
      fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.hi sl.bin) (Nat.mul 64 sl.off)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.Hp)) 1)) =
        slotSum 64 g.H (fun r0 => ∑ u ∈ Finset.range g.mInit, fHi (sl.slotBase + (r0 + g.H * u))) := by
    rw [hsLo, hsHi, splitBins8to16_eq (fun i hi => (hf59 i hi).1.trans hp59) hbin8 hb17,
        splitBins8to16_eq (fun i hi => (hf59 i hi).2.trans hp59) hbin8 hb17,
        two_pow_sub_one_eq, hmulN, hmulN,
        extract_slice_slotSum (by omega) (fun r hr => (hf59 _ (by omega)).1.trans hp59),
        extract_slice_slotSum (by omega) (fun r hr => (hf59 _ (by omega)).2.trans hp59),
        hHpEq, fold64_sound hHpos (fun r hr => (hf59 _ (by omega)).1.trans hp59),
        fold64_sound hHpos (fun r hr => (hf59 _ (by omega)).2.trans hp59)]
    constructor
    · apply slotSum_congr; intro r0 _; apply Finset.sum_congr rfl; intro u _
      apply congrArg fLo; unfold SliceSpec.slotBase; omega
    · apply slotSum_congr; intro r0 _; apply Finset.sum_congr rfl; intro u _
      apply congrArg fHi; unfold SliceSpec.slotBase; omega
  have he1 := hextract sl1 hsl1 hsH1 (hsB1.symm ▸ hbin1_8) hb1_17 hoff1
  have he5 := hextract sl5 hsl5 hsH5 (hsB5.symm ▸ hbin5_8) hb5_17 hoff5
  rw [hsB1, hsO1] at he1; rw [hsB5, hsO5] at he5
  have hinit_inv : SubAccInv (blk * 65536 + 0 * (65536 / g.sD)) g.H (g.mInit * 2 ^ 59 + 0 * 2 ^ 46)
      (fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.lo g.bin1) (Nat.mul 64 g.off1)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.Hp)) 1)))
      (fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.hi g.bin1) (Nat.mul 64 g.off1)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.Hp)) 1)))
      (fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.lo g.bin5) (Nat.mul 64 g.off5)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.Hp)) 1)))
      (fold64 g.H g.mInit (Nat.land (Nat.shiftRight (splitBins8to16 s.hi g.bin5) (Nat.mul 64 g.off5)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 g.Hp)) 1))) := by
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero, he1.1, he1.2, he5.1, he5.2]
    have hlt_sl (sl : SliceSpec) (hsl : sl ∈ sliceList) (hsH : sl.H = g.Hp) (F : ℕ → ℕ)
        (hF : ∀ i < 2754, F i < 2 ^ 59) (r0 : ℕ) (hr0 : r0 < g.H) :
        (∑ u ∈ Finset.range g.mInit, F (sl.slotBase + (r0 + g.H * u))) < g.mInit * 2 ^ 59 := by
      obtain ⟨hb17, hoff, -, -⟩ := slice_bounds_of_mem hsl
      have h1 : (∑ u ∈ Finset.range g.mInit, F (sl.slotBase + (r0 + g.H * u))) < ∑ _u ∈ Finset.range g.mInit, 2 ^ 59 := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hmInit0.ne')
        intro u hu; have hu' := Finset.mem_range.mp hu
        have hlt1 : r0 + g.H * u < g.Hp := by
          rw [hHpEq]; have := Nat.mul_le_mul_left g.H hu'; rw [Nat.mul_succ] at this; omega
        exact hF _ (by unfold SliceSpec.slotBase; omega)
      simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using h1
    refine ⟨_, _, _, _, fun r hr => ⟨hlt_sl sl1 hsl1 hsH1 fLo (fun i hi => (hf59 i hi).1) r hr,
      hlt_sl sl1 hsl1 hsH1 fHi (fun i hi => (hf59 i hi).2) r hr,
      hlt_sl sl5 hsl5 hsH5 fLo (fun i hi => (hf59 i hi).1) r hr,
      hlt_sl sl5 hsl5 hsH5 fHi (fun i hi => (hf59 i hi).2) r hr⟩, rfl, rfl, rfl, rfl, fun r hr => ?_⟩
    have hb1_eq : branchRoughSum (blk * 65536) g.H 1 r = ∑ u ∈ Finset.range g.mInit, sliceRealSum (blk * 65536) sl1 (r + g.H * u) := by
      unfold sliceRealSum; simp only [hsK1, show ¬(1 = 0) by decide, ite_false, ite_true]
      rw [hsH1, hHpEq]; exact (branchRoughSum_fold hHpos hmInit0 hr).symm
    have hb5_eq : branchRoughSum (blk * 65536) g.H 5 r = ∑ u ∈ Finset.range g.mInit, sliceRealSum (blk * 65536) sl5 (r + g.H * u) := by
      unfold sliceRealSum; simp only [hsK5, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ite_false]
      rw [hsH5, hHpEq]; exact (branchRoughSum_fold hHpos hmInit0 hr).symm
    rw [hb1_eq, hb5_eq, Finset.mul_sum, Finset.mul_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum]
    refine ⟨Finset.sum_le_sum fun u hu => ?_, Finset.sum_le_sum fun u hu => ?_,
            Finset.sum_le_sum fun u hu => ?_, Finset.sum_le_sum fun u hu => ?_⟩ <;>
      (have hu' := Finset.mem_range.mp hu
       have hlt : r + g.H * u < g.Hp := by rw [hHpEq]; have := Nat.mul_le_mul_left g.H hu'; rw [Nat.mul_succ] at this; omega)
    · exact (hreal sl1 hsl1 _ (hsH1.symm ▸ hlt)).1
    · exact (hreal sl1 hsl1 _ (hsH1.symm ▸ hlt)).2
    · exact (hreal sl5 hsl5 _ (hsH5.symm ▸ hlt)).1
    · exact (hreal sl5 hsl5 _ (hsH5.symm ▸ hlt)).2
  rw [shiftLeft_one_eq] at hsD_eq
  have hsD_dvd : g.sD ∣ 65536 := by
    rw [hsD_eq, show (65536 : ℕ) = 2 ^ 16 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
  have hlen65 : 2 ^ g.dLog * (65536 / g.sD) = 65536 := by
    rw [← hsD_eq]; exact Nat.mul_div_cancel' hsD_dvd
  have hP := walkSubDirect64_sound ht htbl hg_ok_copy hfb hhi hb1 hb5 g.dLog 0
    (slotSum 13 65536 (fun i => if s1.testBit i then 1 else 0))
    (slotSum 13 65536 (fun i => if s5.testBit i then 1 else 0)) _ _ _ _
    (le_refl _) (by omega)
    (by rw [hlen65]; apply slotSum_congr; intro i _; simp only [Nat.zero_mul, Nat.zero_add])
    (by rw [hlen65]; apply slotSum_congr; intro i _; simp only [Nat.zero_mul, Nat.zero_add])
    hinit_inv (fun b => b = true → _) (fun _ _ _ _ ok => ok)
    (fun _ _ _ _ ok hokW htrue => (hokW htrue).2 t (Nat.zero_le _) (by omega) ht2 q hqm a ha hcop)
  exact hP hchkG

theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

set_option maxRecDepth 65536 in
theorem walkPreSuper_sound (ht : LogTableOK)
    {pc : RYPreCtx} (hpc : pc = mkRYPreCtx) {sp16 : ℕ → ℕ}
    (hsp16 : ∀ x < 2 ^ 65536, sp16 x = Nat.land (Nat.mul (spreadList (buildMasks 1 13 16 3 16) x) c8_13) (mask8_13 16)) :
    ∀ (d blk c1 c5 : ℕ) (s : SuperState),
      1 ≤ blk → blk + 2 ^ d ≤ lastBlock →
      (∀ j < 2 ^ d * 65536, c1.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (blk * 65536 + j) + 1) →
      (∀ j < 2 ^ d * 65536, c5.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (blk * 65536 + j) + 5) →
      SuperSlotInv (blk * 65536) s →
      ∀ {α : Sort u} (P : α → Prop) (k : SuperState → Bool → α),
        (∀ s' ok, (ok = true → SuperSlotInv ((blk + 2 ^ d) * 65536) s') → P (k s' ok)) →
        P (walkPreSuper pc sp16 d blk c1 c5 s k) := by
  have hectx : pc.ectx = mkExpand2754Ctx := by rw [hpc]; rfl
  have hrt : pc.rt = mkRemTree maxModLeaves := by rw [hpc]; rfl
  have hm5_eq : pc.kctx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    rw [hpc]; unfold mkRYPreCtx mkKnotZoneCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hmb16 : pc.mBit16 = 2 ^ 65536 - 1 := by rw [hpc]; exact two_pow_sub_one_eq 65536
  intro d; induction d with
  | zero =>
    intro blk c1 c5 s hLo hHi hc1 hc5 hInv α P k hk
    change P (
      forceNat (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) fun s1 =>
      forceNat (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) fun s5 =>
      forceNat (sp16 s1) fun p1 =>
      forceNat (sp16 s5) fun p5 =>
      v4_accumSuperPF pc.ectx pc.rt pc.kctx.maskTop5 (Nat.mul blk 65536) 65536 p1 p5 s k)
    simp only [forceNat_eq, v4_accumSuperPF_eq, hectx, hrt, hm5_eq]
    have h1 := rawBit_extract_window hmb16 (fun j hj => hc1 j (by simpa only [pow_zero, one_mul] using hj))
    have h5 := rawBit_extract_window hmb16 (fun j hj => hc5 j (by simpa only [pow_zero, one_mul] using hj))
    have hb1 : ∀ j < 65536, (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)).testBit j = true ↔ cutoff < (6 * (blk * 65536 + j) + 1).minFac :=
      fun j hj => (h1.2 j hj).trans (rough_branch_iff (Or.inl rfl) (by unfold cutoff; omega)).symm
    have hb5 : ∀ j < 65536, (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)).testBit j = true ↔ cutoff < (6 * (blk * 65536 + j) + 5).minFac :=
      fun j hj => (h5.2 j hj).trans (rough_branch_iff (Or.inr rfl) (by unfold cutoff; omega)).symm
    have hp1 : sp16 (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) = slotSum 13 65536 (fun i => if (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)).testBit i then 1 else 0) := by
      rw [hsp16 _ h1.1]; exact poly13_spread_mul8 (d := 16) (by decide) (by rw [show (2 ^ 16 : ℕ) = 65536 by decide]; exact h1.1)
    have hp5' : sp16 (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) = slotSum 13 65536 (fun i => if (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)).testBit i then 1 else 0) := by
      rw [hsp16 _ h5.1]; exact poly13_spread_mul8 (d := 16) (by decide) (by rw [show (2 ^ 16 : ℕ) = 65536 by decide]; exact h5.1)
    rw [hp1, hp5']
    exact v4_accumSuperP_sound ht (by decide) (by decide)
      (by simp only [pow_zero] at hHi; change blk * 65536 + 65536 ≤ _; omega)
      hb1 hb5 hInv P k fun s' ok hrec => hk s' ok fun hok => by
        simpa only [pow_zero, Nat.add_mul, one_mul] using hrec hok
  | succ d ih =>
    intro blk c1 c5 s hLo hHi hc1 hc5 hInv α P k hk
    change P (let half := Nat.shiftLeft 1 d
      let halfBits := Nat.mul half 65536
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land c1 hMask) fun c1L =>
      forceNat (Nat.shiftRight c1 halfBits) fun c1R =>
      forceNat (Nat.land c5 hMask) fun c5L =>
      forceNat (Nat.shiftRight c5 halfBits) fun c5R =>
      brk (walkPreSuper pc sp16 d blk c1L c5L s fun s1 ok1 =>
        Bool.rec (k s1 false) (brk (walkPreSuper pc sp16 d (Nat.add blk half) c1R c5R s1 k)) ok1))
    dsimp only; simp only [forceNat_eq, brk_eq]
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := shiftLeft_one_eq d
    have hhb : Nat.mul (Nat.shiftLeft 1 d) 65536 = 2 ^ d * 65536 := by rw [hhalf]; rfl
    have h2 : 2 ^ (d + 1) * 65536 = 2 * (2 ^ d * 65536) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
    have h1 := splitWindow_bits (halfBits := 2 ^ d * 65536) (fun j hj => hc1 j (h2 ▸ hj))
    have h5 := splitWindow_bits (halfBits := 2 ^ d * 65536) (fun j hj => hc5 j (h2 ▸ hj))
    rw [hhb, two_pow_sub_one_eq]
    have hposd : 0 < 2 ^ d := Nat.two_pow_pos d
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hhiL : blk + 2 ^ d ≤ lastBlock := by rw [hpow2] at hHi; omega
    have hhiR : blk + 2 ^ d + 2 ^ d ≤ lastBlock := by rw [hpow2] at hHi; omega
    have hbase : blk * 65536 + 2 ^ d * 65536 = (blk + 2 ^ d) * 65536 := (Nat.add_mul blk (2 ^ d) 65536).symm
    refine ih blk _ _ s hLo hhiL h1.1 h5.1 hInv P _ fun s1 ok1 hrec1 => ?_
    cases ok1 with
    | false => exact hk s1 false (fun h => by cases h)
    | true =>
      dsimp only
      rw [hhalf, nat_add_eq]
      refine ih (blk + 2 ^ d) _ _ s1 (by omega) hhiR
        (fun j hj => by rw [← hbase]; exact h1.2 j hj)
        (fun j hj => by rw [← hbase]; exact h5.2 j hj)
        (hrec1 rfl) P k fun s2 ok2 hrec2 => ?_
      exact hk s2 ok2 fun hok2 => by simpa only [Nat.add_assoc, ← hpow2] using hrec2 hok2

private theorem runPreSuperMulti_succ {α : Sort u} (pc : RYPreCtx) (sp16 : ℕ → ℕ)
    (pats : List (ℕ × ℕ × ℕ × ℕ)) (m blk : ℕ) (s : SuperState) (k : SuperState → Bool → α) :
    runPreSuperMulti pc sp16 pats (m + 1) blk s k =
      markFourPat2Branch 2097152 (Nat.mul blk 65536) pats (fun c10 c11 c12 c13 c50 c51 c52 c53 =>
        walkPreSuper pc sp16 5 blk c10 c50 s fun s1 ok1 =>
        Bool.rec (k s1 false)
          (walkPreSuper pc sp16 5 (Nat.add blk 32) c11 c51 s1 fun s2 ok2 =>
           Bool.rec (k s2 false)
             (walkPreSuper pc sp16 5 (Nat.add blk 64) c12 c52 s2 fun s3 ok3 =>
              Bool.rec (k s3 false)
                (walkPreSuper pc sp16 5 (Nat.add blk 96) c13 c53 s3 fun s4 ok4 =>
                 Bool.rec (k s4 false) (brk (runPreSuperMulti pc sp16 pats m (Nat.add blk 128) s4 k)) ok4)
                ok3)
             ok2)
          ok1) := rfl

set_option maxRecDepth 65536 in
theorem checkPreSuperN_sound (ht : LogTableOK)
    {pc : RYPreCtx} (hpc : pc = mkRYPreCtx) {n baseBlk : ℕ} {st dest : SuperState}
    (hLo : 1 ≤ baseBlk) (hHi : baseBlk + 128 * n ≤ lastBlock)
    (hInv : SuperSlotInv (baseBlk * 65536) st)
    (hok : checkPreSuperN pc n baseBlk st dest = true) :
    SuperSlotInv ((baseBlk + 128 * n) * 65536) dest := by
  have hm5_eq : pc.kctx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    rw [hpc]; unfold mkRYPreCtx mkKnotZoneCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hh64_eq : pc.kctx.h64_2754 = simdH64 2754 := by
    rw [hpc]; unfold mkRYPreCtx mkKnotZoneCtx; dsimp only
    rw [simdH64_eq_slotSum, repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 63]
  unfold checkPreSuperN at hok
  rw [withSeedsPat_eq] at hok
  set sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512
    pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
  have hsp16 : ∀ x < 2 ^ 65536, sp16 x = Nat.land (Nat.mul (spreadList (buildMasks 1 13 16 3 16) x) c8_13) (mask8_13 16) := by
    intro x hx; dsimp only [sp16]; rw [hpc]; exact spread16_noC4k_eq hx
  have hloop : ∀ (pats : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ (b0 : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
        markFourPat2Branch 2097152 b0 pats f = markFour2Branch 2097152 b0 seeds2160 f) →
      ∀ (m blk : ℕ) (s : SuperState),
        1 ≤ blk → blk + 128 * m ≤ lastBlock → SuperSlotInv (blk * 65536) s →
        ∀ (P : Bool → Prop) (k : SuperState → Bool → Bool),
          (∀ s' ok, (ok = true → SuperSlotInv ((blk + 128 * m) * 65536) s') → P (k s' ok)) →
          P (runPreSuperMulti pc sp16 pats m blk s k) := by
    intro pats hpats m; induction m with
    | zero =>
      intro blk s _ _ hs P k hk
      exact hk s true (fun _ => by simpa using hs)
    | succ m ih =>
      intro blk s hbLo hbHi hs P k hk
      rw [runPreSuperMulti_succ, hpats, markFour2Branch_eq]
      have h2p5 : 2 ^ 5 * 65536 = 2097152 := by decide
      have hm_bits (u bstart : ℕ) (he : bstart = u * 65536) (br : ℕ) (hbr : br = 1 ∨ br = 5) :
          ∀ j < 2 ^ 5 * 65536, (rawMark 2097152 bstart br seeds2160 0).testBit j = true ↔
            ∃ e ∈ seeds2160, e.1 ∣ 6 * (u * 65536 + j) + br := by
        intro j hj; rw [← he]; exact rawMark_chunk_bits_L hbr j (h2p5 ▸ hj)
      simp only [nat_mul_eq, nat_add_eq, brk_eq]
      refine walkPreSuper_sound ht hpc hsp16 5 blk _ _ s hbLo (by omega)
        (hm_bits blk _ rfl 1 (Or.inl rfl)) (hm_bits blk _ rfl 5 (Or.inr rfl)) hs P _ fun s1 ok1 hs1 => ?_
      cases ok1 with | false => exact hk s1 false (fun h => by cases h) | true =>
      dsimp only
      refine walkPreSuper_sound ht hpc hsp16 5 (blk + 32) _ _ s1 (by omega) (by omega)
        (hm_bits (blk + 32) _ (by ring) 1 (Or.inl rfl)) (hm_bits (blk + 32) _ (by ring) 5 (Or.inr rfl))
        (by simpa only [show 2 ^ 5 = 32 by decide] using hs1 rfl) P _ fun s2 ok2 hs2 => ?_
      cases ok2 with | false => exact hk s2 false (fun h => by cases h) | true =>
      dsimp only
      refine walkPreSuper_sound ht hpc hsp16 5 (blk + 64) _ _ s2 (by omega) (by omega)
        (hm_bits (blk + 64) _ (by ring) 1 (Or.inl rfl)) (hm_bits (blk + 64) _ (by ring) 5 (Or.inr rfl))
        (by simpa only [show blk + 32 + 2 ^ 5 = blk + 64 by omega] using hs2 rfl) P _ fun s3 ok3 hs3 => ?_
      cases ok3 with | false => exact hk s3 false (fun h => by cases h) | true =>
      dsimp only
      refine walkPreSuper_sound ht hpc hsp16 5 (blk + 96) _ _ s3 (by omega) (by omega)
        (hm_bits (blk + 96) _ (by ring) 1 (Or.inl rfl)) (hm_bits (blk + 96) _ (by ring) 5 (Or.inr rfl))
        (by simpa only [show blk + 64 + 2 ^ 5 = blk + 96 by omega] using hs3 rfl) P _ fun s4 ok4 hs4 => ?_
      cases ok4 with | false => exact hk s4 false (fun h => by cases h) | true =>
      dsimp only
      refine ih (blk + 128) s4 (by omega) (by rw [Nat.mul_succ] at hbHi; omega)
        (by simpa only [show blk + 96 + 2 ^ 5 = blk + 128 by omega] using hs4 rfl) P k fun s5 ok5 hs5 => ?_
      exact hk s5 ok5 fun hok5 => by simpa only [show blk + 128 + 128 * m = blk + 128 * (m + 1) by ring] using hs5 hok5
  refine hloop _ (fun b0 f => by unfold markFourPat2Branch markFour2Branch; exact markFourPatGo_eq 2097152 b0 _ _ _ f seeds2160 0 0 0 0 0 0 0 0)
    n baseBlk st hLo hHi hInv (fun b => b = true → SuperSlotInv ((baseBlk + 128 * n) * 65536) dest) _
    (fun last ok hs hfin => ?_) hok
  simp only [Bool.and_eq_true] at hfin
  exact leSuper28_sound hh64_eq hm5_eq (hs hfin.1) hfin.2

def StepRYValid (cfg : RYZoneCfg) (bLo bHi : ℕ) : Prop :=
  (∀ j, bLo < firstBlock + j → firstBlock + j ≤ bHi →
    (∀ q a : ℕ, IsIndepMod q → q.totient < 10 → a < q → a.Coprime q →
      |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
        ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For cfg.tbl64 q.totient j : ℝ)) ∧
    ((j - cfg.jBaseSup) % cfg.kSupBig = 0 →
      ∀ q a : ℕ, IsIndepMod q → a < q → a.Coprime q →
        |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
          ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For cfg.tbl64 q.totient j : ℝ))) ∧
  (∀ blk, bLo ≤ blk → blk < bHi → firstBlock ≤ blk →
    ∀ g ∈ cfg.sgsDesc, ∀ q ∈ g.qs, ∀ a < q, a.Coprime q → ∀ t, t + 1 < g.sD →
      |(∑ n ∈ residueRange (knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1))) q a, roughWeight n) -
        ((knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1)) : ℝ) +
          mValSub g.sD (g.sD * (blk - firstBlock) + (t + 1))) / (q.totient : ℝ)| ≤
        (budR64For cfg.tbl64 q.totient ((g.sD * (blk - firstBlock) + (t + 1)) / g.sD) : ℝ))

def ClosedRYValid (cfg : RYZoneCfg) (bLo bHi : ℕ) : Prop :=
  (∀ j, bLo ≤ firstBlock + j → firstBlock + j ≤ bHi →
    (∀ q a : ℕ, IsIndepMod q → q.totient < 10 → a < q → a.Coprime q →
      |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
        ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For cfg.tbl64 q.totient j : ℝ)) ∧
    ((j - cfg.jBaseSup) % cfg.kSupBig = 0 →
      ∀ q a : ℕ, IsIndepMod q → a < q → a.Coprime q →
        |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
          ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For cfg.tbl64 q.totient j : ℝ))) ∧
  (∀ blk, bLo ≤ blk → blk < bHi → firstBlock ≤ blk →
    ∀ g ∈ cfg.sgsDesc, ∀ q ∈ g.qs, ∀ a < q, a.Coprime q → ∀ t, t + 1 < g.sD →
      |(∑ n ∈ residueRange (knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1))) q a, roughWeight n) -
        ((knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1)) : ℝ) +
          mValSub g.sD (g.sD * (blk - firstBlock) + (t + 1))) / (q.totient : ℝ)| ≤
        (budR64For cfg.tbl64 q.totient ((g.sD * (blk - firstBlock) + (t + 1)) / g.sD) : ℝ))

theorem stepRYValid_trans {cfg : RYZoneCfg} {b0 b1 b2 : ℕ}
    (h1 : StepRYValid cfg b0 b1) (h2 : StepRYValid cfg b1 b2) :
    StepRYValid cfg b0 b2 := by
  refine ⟨fun j hlo hhi => ?_, fun blk hlo hhi hfb => ?_⟩
  · by_cases hm : firstBlock + j ≤ b1
    · exact h1.1 j hlo hm
    · exact h2.1 j (by omega) hhi
  · by_cases hm : blk < b1
    · exact h1.2 blk hlo hm hfb
    · exact h2.2 blk (by omega) hhi hfb

theorem closedRYValid_trans {cfg : RYZoneCfg} {b0 b1 b2 : ℕ}
    (h1 : ClosedRYValid cfg b0 b1) (h2 : ClosedRYValid cfg b1 b2) :
    ClosedRYValid cfg b0 b2 := by
  refine ⟨fun j hlo hhi => ?_, fun blk hlo hhi hfb => ?_⟩
  · by_cases hm : firstBlock + j ≤ b1
    · exact h1.1 j hlo hm
    · exact h2.1 j (by omega) hhi
  · by_cases hm : blk < b1
    · exact h1.2 blk hlo hm hfb
    · exact h2.2 blk (by omega) hhi hfb

set_option maxRecDepth 65536 in
theorem walkSuper64F_sound (ht : LogTableOK)
    {cfg : RYZoneCfg} (hcfg : ryZoneCfgValid cfg = true)
    {pc : RYPreCtx} (hpc : pc = mkRYPreCtx)
    {sgs : List SubGroupPre} (hsgs : sgs = cfg.sgsDesc.map mkSubGroupPre)
    {sp16 : ℕ → ℕ}
    (hsp16 : ∀ x < 2 ^ 65536, sp16 x = Nat.land (Nat.mul (spreadList (buildMasks 1 13 16 3 16) x) c8_13) (mask8_13 16)) :
    ∀ (d blk c1 c5 : ℕ) (s : SuperState),
      1 ≤ blk → blk + 2 ^ d ≤ lastBlock →
      (∀ j < 2 ^ d * 65536, c1.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (blk * 65536 + j) + 1) →
      (∀ j < 2 ^ d * 65536, c5.testBit j = true ↔ ∃ e ∈ seeds2160, e.1 ∣ 6 * (blk * 65536 + j) + 5) →
      SuperSlotInv (blk * 65536) s →
      ∀ {α : Sort u} (P : α → Prop) (k : SuperState → Bool → α),
        (∀ s' ok, (ok = true → SuperSlotInv ((blk + 2 ^ d) * 65536) s' ∧ StepRYValid cfg blk (blk + 2 ^ d)) → P (k s' ok)) →
        P (walkSuper64F cfg pc sgs sp16 d blk c1 c5 s k) := by
  have htbl : budTbl64Pos cfg.tbl64 = true := by
    unfold ryZoneCfgValid at hcfg; simp only [Bool.and_eq_true] at hcfg; exact hcfg.1.1.1
  have hectx : pc.ectx = mkExpand2754Ctx := by rw [hpc]; rfl
  have hrt : pc.rt = mkRemTree maxModLeaves := by rw [hpc]; rfl
  have hkctx : pc.kctx = mkKnotZoneCtx := by rw [hpc]; rfl
  have hm16 : pc.m16 = masks13to64_16 := by rw [hpc]; rfl
  have hm5_eq : pc.kctx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    rw [hkctx]; unfold mkKnotZoneCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hmb16 : pc.mBit16 = 2 ^ 65536 - 1 := by rw [hpc]; exact two_pow_sub_one_eq 65536
  have haddN (a b : ℕ) : Nat.add a b = a + b := rfl
  have hmulN (a b : ℕ) : Nat.mul a b = a * b := rfl
  intro d; induction d with
  | zero =>
    intro blk c1 c5 s hLo hHi hc1 hc5 hInv α P k hk
    change P (
      forceNat (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) fun s1 =>
      forceNat (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) fun s5 =>
      forceNat (sp16 s1) fun p1 =>
      forceNat (sp16 s5) fun p5 =>
      let subOk := Bool.rec true (checkSubKnots64F cfg.tbl64 cfg.bin16Only pc.m16 sgs blk s p1 p5) (Nat.ble firstBlock blk)
      Bool.rec (k s false)
        (v4_accumSuperPF pc.ectx pc.rt pc.kctx.maskTop5 (Nat.mul blk 65536) 65536 p1 p5 s fun s' okAcc =>
          Bool.rec (k s' false)
            (let nextBlk := Nat.add blk 1
             Bool.rec (k s' true)
               (Bool.rec (k s' false) (k s' true)
                 (checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (Nat.sub nextBlk firstBlock) s'))
               (Nat.ble firstBlock nextBlk))
            okAcc)
        subOk)
    simp only [forceNat_eq, v4_accumSuperPF_eq, hectx, hrt, hm5_eq]
    have h1 := rawBit_extract_window hmb16 (fun j hj => hc1 j (by simpa only [pow_zero, one_mul] using hj))
    have h5 := rawBit_extract_window hmb16 (fun j hj => hc5 j (by simpa only [pow_zero, one_mul] using hj))
    have hb1 : ∀ j < 65536, (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)).testBit j = true ↔ cutoff < (6 * (blk * 65536 + j) + 1).minFac :=
      fun j hj => (h1.2 j hj).trans (rough_branch_iff (Or.inl rfl) (by unfold cutoff; omega)).symm
    have hb5 : ∀ j < 65536, (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)).testBit j = true ↔ cutoff < (6 * (blk * 65536 + j) + 5).minFac :=
      fun j hj => (h5.2 j hj).trans (rough_branch_iff (Or.inr rfl) (by unfold cutoff; omega)).symm
    have hp1 : sp16 (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)) = slotSum 13 65536 (fun i => if (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)).testBit i then 1 else 0) := by
      rw [hsp16 _ h1.1]; exact poly13_spread_mul8 (d := 16) (by decide) (by rw [show (2 ^ 16 : ℕ) = 65536 by decide]; exact h1.1)
    have hp5 : sp16 (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)) = slotSum 13 65536 (fun i => if (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)).testBit i then 1 else 0) := by
      rw [hsp16 _ h5.1]; exact poly13_spread_mul8 (d := 16) (by decide) (by rw [show (2 ^ 16 : ℕ) = 65536 by decide]; exact h5.1)
    rw [hp1, hp5]
    have hsub_part : (Bool.rec (motive := fun _ => Bool) true (checkSubKnots64F cfg.tbl64 cfg.bin16Only pc.m16 sgs blk s
        (slotSum 13 65536 (fun i => if (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)).testBit i then 1 else 0))
        (slotSum 13 65536 (fun i => if (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)).testBit i then 1 else 0))) (Nat.ble firstBlock blk)) = true →
        firstBlock ≤ blk →
        ∀ g ∈ cfg.sgsDesc, ∀ q ∈ g.qs, ∀ a < q, a.Coprime q → ∀ t, t + 1 < g.sD →
          |(∑ n ∈ residueRange (knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1))) q a, roughWeight n) -
            ((knotSub g.sD (g.sD * (blk - firstBlock) + (t + 1)) : ℝ) +
              mValSub g.sD (g.sD * (blk - firstBlock) + (t + 1))) / (q.totient : ℝ)| ≤
            (budR64For cfg.tbl64 q.totient ((g.sD * (blk - firstBlock) + (t + 1)) / g.sD) : ℝ) := by
      intro hso hfb
      rw [Nat.ble_eq.mpr hfb, hm16, hsgs] at hso; dsimp only at hso
      exact checkSubKnots64F_sound ht hcfg hfb (by simp only [pow_zero] at hHi; exact hHi) hInv hb1 hb5 hso
    cases hso : (Bool.rec (motive := fun _ => Bool) true (checkSubKnots64F cfg.tbl64 cfg.bin16Only pc.m16 sgs blk s
        (slotSum 13 65536 (fun i => if (Nat.xor pc.mBit16 (Nat.land c1 pc.mBit16)).testBit i then 1 else 0))
        (slotSum 13 65536 (fun i => if (Nat.xor pc.mBit16 (Nat.land c5 pc.mBit16)).testBit i then 1 else 0))) (Nat.ble firstBlock blk)) with
    | false => exact hk s false (fun h => by cases h)
    | true =>
      dsimp only
      have hsub_done := hsub_part hso
      refine v4_accumSuperP_sound ht (by decide) (by decide)
        (by simp only [pow_zero] at hHi; change blk * 65536 + 65536 ≤ _; omega)
        hb1 hb5 hInv P _ fun s' okAcc hacc => ?_
      cases okAcc with
      | false => exact hk s' false (fun h => by cases h)
      | true =>
        dsimp only
        have hs'_inv : SuperSlotInv ((blk + 1) * 65536) s' := by
          simpa only [Nat.add_mul, one_mul] using hacc rfl
        by_cases hfb1 : firstBlock ≤ blk + 1
        · rw [show Nat.ble firstBlock (Nat.add blk 1) = true from Nat.ble_eq.mpr hfb1, nat_sub_eq, nat_add_eq]; dsimp only
          cases hkn : checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (blk + 1 - firstBlock) s' with
          | false => exact hk s' false (fun h => by cases h)
          | true =>
            dsimp only
            rw [hkctx] at hkn
            have hK_eq : 6 * ((blk + 1) * 65536) = knot (blk + 1 - firstBlock) := by
              unfold knot firstKnot knotStep
              have : firstBlock * 393216 + 393216 * (blk + 1 - firstBlock) = 393216 * (blk + 1) := by
                rw [Nat.mul_comm firstBlock, ← Nat.mul_add, Nat.add_sub_of_le hfb1]
              omega
            have hkn_ok := checkKnot64F_sound htbl hK_eq hs'_inv hkn
            exact hk s' true fun _ => ⟨by simpa only [pow_zero] using hs'_inv,
              ⟨fun j hj1 hj2 => by
                have hjeq : j = blk + 1 - firstBlock := by simp only [pow_zero] at hj2; omega
                rw [hjeq]; exact hkn_ok,
               fun b hb1 hb2 hfb' => by
                have hbeq : b = blk := by simp only [pow_zero] at hb2; omega
                subst hbeq; exact hsub_done hfb'⟩⟩
        · rw [show Nat.ble firstBlock (Nat.add blk 1) = false from Bool.eq_false_iff.mpr fun h => hfb1 (Nat.ble_eq.mp h)]; dsimp only
          exact hk s' true fun _ => ⟨by simpa only [pow_zero] using hs'_inv,
            ⟨fun j hj1 hj2 => by simp only [pow_zero] at hj2; omega,
             fun b hb1 hb2 hfb' => by simp only [pow_zero] at hb2; omega⟩⟩
  | succ d ih =>
    intro blk c1 c5 s hLo hHi hc1 hc5 hInv α P k hk
    change P (let half := Nat.shiftLeft 1 d
      let halfBits := Nat.mul half 65536
      forceNat (Nat.sub (Nat.shiftLeft 1 halfBits) 1) fun hMask =>
      forceNat (Nat.land c1 hMask) fun c1L =>
      forceNat (Nat.shiftRight c1 halfBits) fun c1R =>
      forceNat (Nat.land c5 hMask) fun c5L =>
      forceNat (Nat.shiftRight c5 halfBits) fun c5R =>
      brk (walkSuper64F cfg pc sgs sp16 d blk c1L c5L s fun s1 ok1 =>
        Bool.rec (k s1 false) (brk (walkSuper64F cfg pc sgs sp16 d (Nat.add blk half) c1R c5R s1 k)) ok1))
    dsimp only; simp only [forceNat_eq, brk_eq]
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := shiftLeft_one_eq d
    have hhb : Nat.mul (Nat.shiftLeft 1 d) 65536 = 2 ^ d * 65536 := by rw [hhalf]; rfl
    have h2 : 2 ^ (d + 1) * 65536 = 2 * (2 ^ d * 65536) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
    have h1 := splitWindow_bits (halfBits := 2 ^ d * 65536) (fun j hj => hc1 j (h2 ▸ hj))
    have h5 := splitWindow_bits (halfBits := 2 ^ d * 65536) (fun j hj => hc5 j (h2 ▸ hj))
    rw [hhb, two_pow_sub_one_eq]
    have hposd : 0 < 2 ^ d := Nat.two_pow_pos d
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hhiL : blk + 2 ^ d ≤ lastBlock := by rw [hpow2] at hHi; omega
    have hhiR : blk + 2 ^ d + 2 ^ d ≤ lastBlock := by rw [hpow2] at hHi; omega
    have hbase : blk * 65536 + 2 ^ d * 65536 = (blk + 2 ^ d) * 65536 := (Nat.add_mul blk (2 ^ d) 65536).symm
    refine ih blk _ _ s hLo hhiL h1.1 h5.1 hInv P _ fun s1 ok1 hrec1 => ?_
    cases ok1 with
    | false => exact hk s1 false (fun h => by cases h)
    | true =>
      dsimp only
      rw [hhalf, nat_add_eq]
      obtain ⟨hinv1, hst1⟩ := hrec1 rfl
      refine ih (blk + 2 ^ d) _ _ s1 (by omega) hhiR
        (fun j hj => by rw [← hbase]; exact h1.2 j hj)
        (fun j hj => by rw [← hbase]; exact h5.2 j hj)
        hinv1 P k fun s2 ok2 hrec2 => ?_
      exact hk s2 ok2 fun hok2 => by
        obtain ⟨hinv2, hst2⟩ := hrec2 hok2
        rw [Nat.add_assoc, ← hpow2] at hinv2 hst2
        exact ⟨hinv2, stepRYValid_trans hst1 hst2⟩

set_option maxRecDepth 65536 in
theorem checkSuperZone128_sound (ht : LogTableOK)
    {cfg : RYZoneCfg} (hcfg : ryZoneCfgValid cfg = true)
    {pc : RYPreCtx} (hpc : pc = mkRYPreCtx)
    {sgs : List SubGroupPre} (hsgs : sgs = cfg.sgsDesc.map mkSubGroupPre)
    {baseBlk : ℕ} {st dest : SuperState}
    (hLo : 1 ≤ baseBlk) (hHi : baseBlk + 128 ≤ lastBlock)
    (hInv : SuperSlotInv (baseBlk * 65536) st)
    (hok : checkSuperZone128 cfg pc sgs baseBlk st dest = true) :
    SuperSlotInv ((baseBlk + 128) * 65536) dest ∧ ClosedRYValid cfg baseBlk (baseBlk + 128) := by
  have htbl : budTbl64Pos cfg.tbl64 = true := by
    unfold ryZoneCfgValid at hcfg; simp only [Bool.and_eq_true] at hcfg; exact hcfg.1.1.1
  have hkctx : pc.kctx = mkKnotZoneCtx := by rw [hpc]; rfl
  have hm5_eq : pc.kctx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    rw [hkctx]; unfold mkKnotZoneCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hh64_eq : pc.kctx.h64_2754 = simdH64 2754 := by
    rw [hkctx]; unfold mkKnotZoneCtx; dsimp only
    rw [simdH64_eq_slotSum, repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 63]
  unfold checkSuperZone128 at hok
  rw [nat_sub_eq] at hok
  have hinit : ∀ j, baseBlk = firstBlock + j →
      (∀ q a : ℕ, IsIndepMod q → q.totient < 10 → a < q → a.Coprime q →
        |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
          ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For cfg.tbl64 q.totient j : ℝ)) ∧
      ((j - cfg.jBaseSup) % cfg.kSupBig = 0 →
        ∀ q a : ℕ, IsIndepMod q → a < q → a.Coprime q →
          |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
            ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For cfg.tbl64 q.totient j : ℝ)) := by
    intro j hbj
    have hfb : firstBlock ≤ baseBlk := by omega
    rw [Nat.ble_eq.mpr hfb] at hok; dsimp only at hok
    cases hkn : checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (baseBlk - firstBlock) st with
    | false => rw [hkn] at hok; cases hok
    | true =>
      have hj_eq : baseBlk - firstBlock = j := by omega
      rw [hj_eq, hkctx] at hkn
      have hK_eq : 6 * (baseBlk * 65536) = knot j := by
        rw [hbj]; unfold knot firstKnot knotStep; ring
      exact checkKnot64F_sound htbl hK_eq hInv hkn
  cases hinitB : Bool.rec (motive := fun _ => Bool) true (checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (baseBlk - firstBlock) st) (Nat.ble firstBlock baseBlk) with
  | false => rw [hinitB] at hok; cases hok
  | true =>
    rw [hinitB] at hok; dsimp only at hok
    rw [markFourPat2Branch_eq, markFour2Branch_eq] at hok
    set sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512
      pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
    have hsp16 : ∀ x < 2 ^ 65536, sp16 x = Nat.land (Nat.mul (spreadList (buildMasks 1 13 16 3 16) x) c8_13) (mask8_13 16) := by
      intro x hx; dsimp only [sp16]; rw [hpc]; exact spread16_noC4k_eq hx
    have h2p5 : 2 ^ 5 * 65536 = 2097152 := by decide
    have hm_bits (u bstart : ℕ) (he : bstart = u * 65536) (br : ℕ) (hbr : br = 1 ∨ br = 5) :
        ∀ j < 2 ^ 5 * 65536, (rawMark 2097152 bstart br seeds2160 0).testBit j = true ↔
          ∃ e ∈ seeds2160, e.1 ∣ 6 * (u * 65536 + j) + br := by
      intro j hj; rw [← he]; exact rawMark_chunk_bits_L hbr j (h2p5 ▸ hj)
    have hmulN (a b : ℕ) : Nat.mul a b = a * b := rfl
    have haddN (a b : ℕ) : Nat.add a b = a + b := rfl
    simp only [hmulN, haddN] at hok
    have hstep_all : SuperSlotInv ((baseBlk + 128) * 65536) dest ∧ StepRYValid cfg baseBlk (baseBlk + 128) := by
      revert hok
      refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 5 baseBlk _ _ st hLo (by omega)
        (hm_bits baseBlk _ rfl 1 (Or.inl rfl)) (hm_bits baseBlk _ rfl 5 (Or.inr rfl)) hInv
        (fun b => b = true → _) _ fun s1 ok1 hs1 => ?_
      cases ok1 with | false => exact fun h => by cases h | true =>
      dsimp only
      obtain ⟨hinv1, hst1⟩ := hs1 rfl
      rw [show 2 ^ 5 = 32 by decide] at hinv1 hst1
      refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 5 (baseBlk + 32) _ _ s1 (by omega) (by omega)
        (hm_bits (baseBlk + 32) _ (by ring) 1 (Or.inl rfl)) (hm_bits (baseBlk + 32) _ (by ring) 5 (Or.inr rfl)) hinv1
        (fun b => b = true → _) _ fun s2 ok2 hs2 => ?_
      cases ok2 with | false => exact fun h => by cases h | true =>
      dsimp only
      obtain ⟨hinv2, hst2⟩ := hs2 rfl
      rw [show baseBlk + 32 + 2 ^ 5 = baseBlk + 64 by omega] at hinv2 hst2
      refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 5 (baseBlk + 64) _ _ s2 (by omega) (by omega)
        (hm_bits (baseBlk + 64) _ (by ring) 1 (Or.inl rfl)) (hm_bits (baseBlk + 64) _ (by ring) 5 (Or.inr rfl)) hinv2
        (fun b => b = true → _) _ fun s3 ok3 hs3 => ?_
      cases ok3 with | false => exact fun h => by cases h | true =>
      dsimp only
      obtain ⟨hinv3, hst3⟩ := hs3 rfl
      rw [show baseBlk + 64 + 2 ^ 5 = baseBlk + 96 by omega] at hinv3 hst3
      refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 5 (baseBlk + 96) _ _ s3 (by omega) (by omega)
        (hm_bits (baseBlk + 96) _ (by ring) 1 (Or.inl rfl)) (hm_bits (baseBlk + 96) _ (by ring) 5 (Or.inr rfl)) hinv3
        (fun b => b = true → _) _ fun last ok4 hs4 hfin => ?_
      simp only [Bool.and_eq_true] at hfin
      obtain ⟨hinv4, hst4⟩ := hs4 hfin.1
      rw [show baseBlk + 96 + 2 ^ 5 = baseBlk + 128 by omega] at hinv4 hst4
      exact ⟨leSuper28_sound hh64_eq hm5_eq hinv4 hfin.2,
        stepRYValid_trans (stepRYValid_trans (stepRYValid_trans hst1 hst2) hst3) hst4⟩
    obtain ⟨hdest, hstep⟩ := hstep_all
    refine ⟨hdest, ⟨fun j hj1 hj2 => ?_, hstep.2⟩⟩
    by_cases heq : firstBlock + j = baseBlk
    · exact hinit j heq.symm
    · exact hstep.1 j (by omega) hj2

set_option maxRecDepth 65536 in
theorem checkSuperZoneTail80_sound (ht : LogTableOK)
    {cfg : RYZoneCfg} (hcfg : ryZoneCfgValid cfg = true)
    {pc : RYPreCtx} (hpc : pc = mkRYPreCtx)
    {sgs : List SubGroupPre} (hsgs : sgs = cfg.sgsDesc.map mkSubGroupPre)
    {st dest : SuperState}
    (hInv : SuperSlotInv (23168 * 65536) st)
    (hok : checkSuperZoneTail80 cfg pc sgs st dest = true) :
    SuperSlotInv (lastBlock * 65536) dest ∧ ClosedRYValid cfg 23168 lastBlock := by
  have htbl : budTbl64Pos cfg.tbl64 = true := by
    unfold ryZoneCfgValid at hcfg; simp only [Bool.and_eq_true] at hcfg; exact hcfg.1.1.1
  have hkctx : pc.kctx = mkKnotZoneCtx := by rw [hpc]; rfl
  have hm5_eq : pc.kctx.maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59) := by
    rw [hkctx]; unfold mkKnotZoneCtx; dsimp only
    rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 59]; rfl
  have hh64_eq : pc.kctx.h64_2754 = simdH64 2754 := by
    rw [hkctx]; unfold mkKnotZoneCtx; dsimp only
    rw [simdH64_eq_slotSum, repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 63]
  unfold checkSuperZoneTail80 at hok
  cases hkn0 : checkKnot64F cfg.tbl64 cfg.jBaseSup cfg.kSupBig pc.kctx (Nat.sub 23168 firstBlock) st with
  | false => rw [hkn0] at hok; cases hok
  | true =>
    rw [hkn0] at hok; dsimp only at hok
    rw [markOne2Branch_eq] at hok
    rw [hkctx] at hkn0
    have hinit0 := checkKnot64F_sound htbl (by unfold knot firstKnot firstBlock knotStep; decide) hInv hkn0
    set sp16 := spread16_noC4k pc.m16k pc.m4k1 pc.c512 pc.m512
      pc.c64 pc.m64m pc.c8 pc.m8m pc.mask16
    have hsp16 : ∀ x < 2 ^ 65536, sp16 x = Nat.land (Nat.mul (spreadList (buildMasks 1 13 16 3 16) x) c8_13) (mask8_13 16) := by
      intro x hx; dsimp only [sp16]; rw [hpc]; exact spread16_noC4k_eq hx
    have hP : (walkSuper64F cfg pc sgs sp16 6 23168
        (rawMark 4194304 (Nat.mul 23168 65536) 1 seeds2160 0) (rawMark 4194304 (Nat.mul 23168 65536) 5 seeds2160 0) st fun s2 ok2 =>
        Bool.rec false
          (markOne2Branch 1048576 (Nat.mul 23232 65536) seeds2160 fun c11 c51 =>
           walkSuper64F cfg pc sgs sp16 4 23232 c11 c51 s2 fun last ok3 =>
             ok3 && leSuper28 pc.kctx.h64_2754 pc.kctx.maskTop5 last dest)
          ok2) = true →
        SuperSlotInv (lastBlock * 65536) dest ∧ StepRYValid cfg 23168 lastBlock := by
      refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 6 23168 _ _ st (by decide) (by unfold lastBlock; decide)
        (rawMark_chunk_bits_L (L := 4194304) (b0 := 23168 * 65536) (Or.inl rfl))
        (rawMark_chunk_bits_L (L := 4194304) (b0 := 23168 * 65536) (Or.inr rfl)) hInv
        (fun b => b = true → _) _ fun s2 ok2 hs2 => ?_
      cases ok2 with | false => exact fun h => by cases h | true =>
      dsimp only; rw [markOne2Branch_eq]
      obtain ⟨hinv2, hst2⟩ := hs2 rfl
      rw [show 23168 + 2 ^ 6 = 23232 by decide] at hinv2 hst2
      refine walkSuper64F_sound ht hcfg hpc hsgs hsp16 4 23232 _ _ s2 (by decide) (by unfold lastBlock; decide)
        (rawMark_chunk_bits_L (L := 1048576) (b0 := 23232 * 65536) (Or.inl rfl))
        (rawMark_chunk_bits_L (L := 1048576) (b0 := 23232 * 65536) (Or.inr rfl)) hinv2
        (fun b => b = true → _) _ fun last ok3 hs3 hfin => ?_
      simp only [Bool.and_eq_true] at hfin
      obtain ⟨hinv3, hst3⟩ := hs3 hfin.1
      rw [show 23232 + 2 ^ 4 = lastBlock by decide] at hinv3 hst3
      exact ⟨leSuper28_sound hh64_eq hm5_eq hinv3 hfin.2, stepRYValid_trans hst2 hst3⟩
    obtain ⟨hdest, hstep⟩ := hP hok
    refine ⟨hdest, ⟨fun j hj1 hj2 => ?_, hstep.2⟩⟩
    by_cases heq : firstBlock + j = 23168
    · have hj_eq : j = Nat.sub 23168 firstBlock := by change j = 23168 - firstBlock; omega
      rwa [hj_eq]
    · exact hstep.1 j (by omega) hj2

def ModZoneRYValid (q sD kSup jBaseR bR0 rS1 bR1 rS2 jA jB : ℕ) : Prop :=
  ∀ a < q, a.Coprime q →
    ∀ jj, sD * jA ≤ jj → jj ≤ sD * jB → (jj - sD * jA) % kSup = 0 →
      |(∑ n ∈ residueRange (knotSub sD jj) q a, roughWeight n) -
        ((knotSub sD jj : ℝ) + mValSub sD jj) / (q.totient : ℝ)| ≤
        (bud2P bR0 rS1 bR1 rS2 (jj / sD - jBaseR) : ℝ)

theorem modZoneRYValid_trans {q sD kSup jBaseR bR0 rS1 bR1 rS2 jA jM jB : ℕ}
    (h1 : ModZoneRYValid q sD kSup jBaseR bR0 rS1 bR1 rS2 jA jM)
    (h2 : ModZoneRYValid q sD kSup jBaseR bR0 rS1 bR1 rS2 jM jB)
    (hAM : sD * jA ≤ sD * jM) (hdiv : (sD * jM - sD * jA) % kSup = 0) :
    ModZoneRYValid q sD kSup jBaseR bR0 rS1 bR1 rS2 jA jB := by
  intro a ha hcop jj hlo hhi hmod
  by_cases hm : jj ≤ sD * jM
  · exact h1 a ha hcop jj hlo hm hmod
  · have hmod2 : (jj - sD * jM) % kSup = 0 := by
      have hsplit : jj - sD * jA = (sD * jM - sD * jA) + (jj - sD * jM) := by omega
      rw [hsplit, Nat.add_mod, hdiv, Nat.zero_add, Nat.mod_mod] at hmod
      exact hmod
    exact h2 a ha hcop jj (by omega) hhi hmod2

def budR64ParamsEq (tbl64 phi bR0 rS1 bR1 rS2 jBaseR : ℕ) : Bool :=
  let p := budR64Params tbl64 phi
  Nat.beq p.1 bR0 && Nat.beq p.2.1 rS1 && Nat.beq p.2.2.1 bR1 && Nat.beq p.2.2.2.1 rS2 && Nat.beq p.2.2.2.2 jBaseR

theorem budR64For_of_paramsEq {tbl64 phi bR0 rS1 bR1 rS2 jBaseR : ℕ}
    (h : budR64ParamsEq tbl64 phi bR0 rS1 bR1 rS2 jBaseR = true) (j : ℕ) :
    budR64For tbl64 phi j = bud2P bR0 rS1 bR1 rS2 (j - jBaseR) := by
  unfold budR64ParamsEq at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  unfold budR64For
  rw [bud2PF_eq, h1, h2, h3, h4, h5]; rfl

private def all78IndepBox : PLift
    ((all78Mods.all fun q => Nat.ble 3 q && Nat.ble q 105 && (Nat.beq (Nat.mod q 2) 1 || Nat.beq (Nat.mod q 4) 0)) = true) :=
  ⟨by decide +kernel⟩

theorem indep_of_mem_all78 {q : ℕ} (hq : q ∈ all78Mods) : IsIndepMod q := by
  have h := List.all_eq_true.mp all78IndepBox.down q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def modShardSmallOk (cfg : RYZoneCfg) (q phi sD jBaseR bR0 rS1 bR1 rS2 : ℕ) : Bool :=
  all78Mods.contains q &&
  Nat.beq (totientFast q) phi &&
  Nat.blt phi 10 &&
  Nat.blt 0 sD &&
  Nat.beq (Nat.mod knotStep sD) 0 &&
  budR64ParamsEq cfg.tbl64 phi bR0 rS1 bR1 rS2 jBaseR &&
  (Nat.beq sD 1 || cfg.sgsDesc.any (fun g => Nat.beq g.sD sD && g.qs.contains q))

theorem modZoneRYValid_of_closed_small
    {cfg : RYZoneCfg} {bLo bHi q phi sD kSup jBaseR bR0 rS1 bR1 rS2 jA jB : ℕ}
    (hclosed : ClosedRYValid cfg bLo bHi)
    (hbLo : bLo ≤ firstBlock + jA) (hbHi : firstBlock + jB = bHi)
    (hok : modShardSmallOk cfg q phi sD jBaseR bR0 rS1 bR1 rS2 = true) :
    ModZoneRYValid q sD kSup jBaseR bR0 rS1 bR1 rS2 jA jB := by
  unfold modShardSmallOk at hok
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.beq_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hqm, hphiF⟩, hphi10⟩, hsD0⟩, hsDdvd0⟩, hbudP⟩, hsubG⟩ := hok
  have hq : IsIndepMod q := indep_of_mem_all78 hqm
  have hphi : q.totient = phi := by rw [← totientFast_eq]; exact hphiF
  have hsD_dvd : sD ∣ knotStep := Nat.dvd_of_mod_eq_zero hsDdvd0
  intro a ha hcop jj hjLo hjHi _
  by_cases hrem : jj % sD = 0
  · set j := jj / sD
    have hjj_eq : jj = sD * j := by
      have := Nat.div_add_mod jj sD
      dsimp only [j]; omega
    have hjA : jA ≤ j := Nat.le_of_mul_le_mul_left (hjj_eq ▸ hjLo) hsD0
    have hjB : j ≤ jB := Nat.le_of_mul_le_mul_left (hjj_eq ▸ hjHi) hsD0
    have hkn := (hclosed.1 j (by omega) (by omega)).1 q a hq (by omega) ha hcop
    change |(∑ n ∈ residueRange (knotSub sD jj) q a, roughWeight n) -
      ((knotSub sD jj : ℝ) + mValSub sD jj) / (q.totient : ℝ)| ≤
      (bud2P bR0 rS1 bR1 rS2 (j - jBaseR) : ℝ)
    rw [hjj_eq, knotSub_mul hsD_dvd hsD0, mValSub_mul hsD0,
        ← budR64For_of_paramsEq hbudP j, ← hphi]
    exact hkn
  · have hsD_ne1 : Nat.beq sD 1 = false := Bool.eq_false_iff.mpr fun h => by
      have hs1 := Nat.beq_eq.mp h; subst hs1; omega
    rw [hsD_ne1, Bool.false_or] at hsubG
    obtain ⟨g, hgm, hgsp⟩ := List.any_eq_true.mp hsubG
    simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hgsp
    obtain ⟨hgSD, hq_in_g⟩ := hgsp
    have hdm : sD * (jj / sD) + jj % sD = jj := Nat.div_add_mod jj sD
    have hr_lt : jj % sD < sD := Nat.mod_lt jj hsD0
    have hr_pos : 1 ≤ jj % sD := by omega
    have hjA : jA ≤ jj / sD := by
      have : sD * jA < sD * (jj / sD + 1) := by rw [Nat.mul_succ]; omega
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hjB : jj / sD < jB := by
      have : sD * (jj / sD) < sD * jB := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set blk := firstBlock + jj / sD
    set t := jj % sD - 1
    have hsub := hclosed.2 blk (by omega) (by omega) (by omega) g hgm q hq_in_g a ha hcop t (by dsimp only [t]; omega)
    have hjj_eq : g.sD * (blk - firstBlock) + (t + 1) = jj := by
      dsimp only [blk, t]; rw [hgSD, show firstBlock + jj / sD - firstBlock = jj / sD by omega]; omega
    rw [hjj_eq, hgSD, hphi, budR64For_of_paramsEq hbudP (jj / sD)] at hsub
    rwa [hphi]

def SupZoneRYValid (tblRef zA zB kSup : ℕ) : Prop :=
  ∀ q a : ℕ, IsIndepMod q → 10 ≤ q.totient → a < q → a.Coprime q →
    ∀ j, zA ≤ j → j ≤ zB → (j - zA) % kSup = 0 →
      |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
        ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤
        (budR64For tblRef q.totient j : ℝ)

theorem supZoneRYValid_trans {tblRef zA zM zB kSup : ℕ}
    (h1 : SupZoneRYValid tblRef zA zM kSup)
    (h2 : SupZoneRYValid tblRef zM zB kSup)
    (hAM : zA ≤ zM) (hdiv : (zM - zA) % kSup = 0) :
    SupZoneRYValid tblRef zA zB kSup := by
  intro q a hq h10 ha hcop j hlo hhi hmod
  by_cases hm : j ≤ zM
  · exact h1 q a hq h10 ha hcop j hlo hm hmod
  · have hmod2 : (j - zM) % kSup = 0 := by
      have hsplit : j - zA = (zM - zA) + (j - zM) := by omega
      rw [hsplit, Nat.add_mod, hdiv, Nat.zero_add, Nat.mod_mod] at hmod
      exact hmod
    exact h2 q a hq h10 ha hcop j (by omega) hhi hmod2

def supShardAgreeOk (cfg : RYZoneCfg) (tblRef jA kSup : ℕ) : Bool :=
  Nat.ble cfg.jBaseSup jA &&
  Nat.beq cfg.kSupBig kSup &&
  Nat.beq (Nat.mod (Nat.sub jA cfg.jBaseSup) kSup) 0 &&
  (all78Mods.all fun q =>
    Nat.blt (totientFast q) 10 ||
    Nat.beq (budR64Params cfg.tbl64 (totientFast q)).1 (budR64Params tblRef (totientFast q)).1 &&
    Nat.beq (budR64Params cfg.tbl64 (totientFast q)).2.1 (budR64Params tblRef (totientFast q)).2.1 &&
    Nat.beq (budR64Params cfg.tbl64 (totientFast q)).2.2.1 (budR64Params tblRef (totientFast q)).2.2.1 &&
    Nat.beq (budR64Params cfg.tbl64 (totientFast q)).2.2.2.1 (budR64Params tblRef (totientFast q)).2.2.2.1 &&
    Nat.beq (budR64Params cfg.tbl64 (totientFast q)).2.2.2.2 (budR64Params tblRef (totientFast q)).2.2.2.2)

theorem supZoneRYValid_of_closed
    {cfg : RYZoneCfg} {bLo bHi tblRef jA jB kSup : ℕ}
    (hclosed : ClosedRYValid cfg bLo bHi)
    (hbLo : bLo ≤ firstBlock + jA) (hbHi : firstBlock + jB = bHi)
    (hok : supShardAgreeOk cfg tblRef jA kSup = true) :
    SupZoneRYValid tblRef jA jB kSup := by
  unfold supShardAgreeOk at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hbase, hks⟩, hjAmod⟩, hall⟩ := hok
  change (jA - cfg.jBaseSup) % kSup = 0 at hjAmod
  intro q a hq h10 ha hcop j hjLo hjHi hjmod
  have hgrid : (j - cfg.jBaseSup) % cfg.kSupBig = 0 := by
    rw [hks]
    have hsplit : j - cfg.jBaseSup = (jA - cfg.jBaseSup) + (j - jA) := by omega
    rw [hsplit, Nat.add_mod, hjAmod, hjmod]; simp
  have hkn := (hclosed.1 j (by omega) (by omega)).2 hgrid q a hq ha hcop
  have hqm := mod_mem_all78 hq
  have hqa := hall q hqm
  rw [totientFast_eq] at hqa
  have hnb : Nat.blt q.totient 10 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega
  rw [hnb, Bool.false_or] at hqa
  simp only [Bool.and_eq_true, Nat.beq_eq] at hqa
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := hqa
  have hbud_eq : budR64For cfg.tbl64 q.totient j = budR64For tblRef q.totient j := by
    unfold budR64For; dsimp only; rw [e1, e2, e3, e4, e5]
  rwa [hbud_eq] at hkn

theorem modZoneRYValid_of_supZone
    {tblRef zA zB kSup q phi bR0 rS1 bR1 rS2 : ℕ}
    (hsup : SupZoneRYValid tblRef zA zB kSup)
    (hq : IsIndepMod q) (hphi : q.totient = phi) (h10 : 10 ≤ phi)
    (hbud : budR64ParamsEq tblRef phi bR0 rS1 bR1 rS2 zA = true) :
    ModZoneRYValid q 1 kSup zA bR0 rS1 bR1 rS2 zA zB := by
  intro a ha hcop jj hjLo hjHi hjmod
  simp only [Nat.one_mul, Nat.div_one] at hjLo hjHi hjmod ⊢
  have h1 := hsup q a hq (by omega) ha hcop jj hjLo hjHi hjmod
  have hkm : knotSub 1 jj = knot jj := by simpa only [Nat.one_mul] using knotSub_mul (sD := 1) (j := jj) (by decide) (by decide)
  have hmm : mValSub 1 jj = mVal jj := by simpa only [Nat.one_mul] using mValSub_mul (sD := 1) (j := jj) (by decide)
  rw [hkm, hmm, ← budR64For_of_paramsEq hbud jj, ← hphi]
  exact h1

end Conjectures.Goldbach.BmorPsiPerQSmall
