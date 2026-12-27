import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine2S1

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

universe u

set_option maxRecDepth 24000 in
private def spread10_consts_okBox : PLift (
    c32_10 = slotSum (9 * 32) 8 (fun _ => 1) ∧
    m32_10 = slotSum (10 * 32) 8 (fun _ => 2 ^ 32 - 1) ∧
    c4_10  = slotSum (9 * 4) 8 (fun _ => 1) ∧
    m4_10  = slotSum (10 * 4) 64 (fun _ => 2 ^ 4 - 1) ∧
    m1_10  = slotSum (10 * 4) 64 (fun _ => m1_10_4) ∧
    c8_10  = slotSum (9 * 8) 8 (fun _ => 1) ∧
    m8_10_64 = slotSum (10 * 8) 8 (fun _ => 2 ^ 8 - 1) ∧
    m1_10_64 = slotSum (10 * 8) 8 (fun _ => m1_10_8) ∧
    c1_10 < 2 ^ 36 ∧ m1_10_4 < 2 ^ 40 ∧
    c8b_10 < 2 ^ 72 ∧ m1_10_8 < 2 ^ 80 ∧
    ((List.range 16).all fun n =>
      Nat.beq (Nat.land (Nat.mul n c1_10) m1_10_4) (slotSum 10 4 (fun j => if n.testBit j then 1 else 0))) = true ∧
    ((List.range 256).all fun b =>
      Nat.beq (Nat.land (Nat.mul b c8b_10) m1_10_8) (slotSum 10 8 (fun j => if b.testBit j then 1 else 0))) = true) :=
  ⟨by decide +kernel⟩

theorem mulSpread10_single {k w x : ℕ} (hk : 0 < k) (hk9 : k ≤ 9) (hw : 0 < w) (hx : x < 2 ^ (k * w)) :
    let sub := fun j => (x / 2 ^ (w * j)) % 2 ^ w
    let c := slotSum (9 * w) k (fun _ => 1)
    let blkMask := slotSum (10 * w) k (fun _ => 2 ^ w - 1)
    Nat.land (Nat.mul x c) blkMask = slotSum (10 * w) k sub := by
  dsimp only
  set sub : ℕ → ℕ := fun j => (x / 2 ^ (w * j)) % 2 ^ w
  set c := slotSum (9 * w) k (fun _ => 1)
  set blkMask := slotSum (10 * w) k (fun _ => 2 ^ w - 1)
  have hsub_lt : ∀ j, sub j < 2 ^ w := fun j => Nat.mod_lt _ (Nat.two_pow_pos w)
  have hsub_bit : ∀ j r, r < w → (sub j).testBit r = x.testBit (w * j + r) := by
    intro j r hr; dsimp only [sub]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hx_eq : x = slotSum w k sub := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    rw [slotSum_testBit hw (fun j _ => hsub_lt j)]
    constructor
    · intro hb
      have hi : i < k * w := by
        by_contra! hge
        have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hge))
        rw [this] at hb; exact Bool.false_ne_true hb
      have hdiv : i / w < k := (Nat.div_lt_iff_lt_mul hw).mpr hi
      refine ⟨hdiv, ?_⟩
      rw [hsub_bit (i / w) (i % w) (Nat.mod_lt i hw), Nat.div_add_mod i w]; exact hb
    · rintro ⟨_, hb⟩
      rw [hsub_bit (i / w) (i % w) (Nat.mod_lt i hw), Nat.div_add_mod i w] at hb; exact hb
  have hc_eq : c = ∑ t ∈ Finset.range k, 2 ^ (9 * w * t) := by
    dsimp only [c]; unfold slotSum; apply Finset.sum_congr rfl; intro t _; rw [Nat.one_mul]
  let g : ℕ → ℕ := fun m => if m % 9 < k then sub (m % 9) else 0
  have hg_lt : ∀ m < 9 * k, g m < 2 ^ w := by
    intro m _; dsimp only [g]; split_ifs
    · exact hsub_lt _
    · exact Nat.two_pow_pos w
  have hxc_eq : Nat.mul x c = slotSum w (9 * k) g := by
    change x * c = _
    rw [hx_eq, hc_eq]; unfold slotSum
    rw [Finset.sum_mul]
    have hsplit : ∀ j ∈ Finset.range k,
        sub j * 2 ^ (w * j) * (∑ t ∈ Finset.range k, 2 ^ (9 * w * t)) =
        ∑ t ∈ Finset.range k, sub j * 2 ^ (w * (9 * t + j)) := by
      intro j _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      rw [Nat.mul_assoc, ← pow_add]; congr 2; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    have h9k : ∑ m ∈ Finset.range (9 * k), g m * 2 ^ (w * m) =
        ∑ t ∈ Finset.range k, ∑ r ∈ Finset.range 9, g (9 * t + r) * 2 ^ (w * (9 * t + r)) := by
      have hgen : ∀ n : ℕ, ∑ m ∈ Finset.range (9 * n), g m * 2 ^ (w * m) =
          ∑ t ∈ Finset.range n, ∑ r ∈ Finset.range 9, g (9 * t + r) * 2 ^ (w * (9 * t + r)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [show 9 * (n + 1) = 9 * n + 9 by ring,
              Finset.sum_range_add (fun m => g m * 2 ^ (w * m)) (9 * n) 9,
              ih, Finset.sum_range_succ (n := n)]
      exact hgen k
    rw [h9k]; apply Finset.sum_congr rfl; intro t _
    have hr9 : Finset.range 9 = Finset.range (k + (9 - k)) := by congr 1; omega
    rw [hr9, Finset.sum_range_add]
    have hzero : ∑ r ∈ Finset.range (9 - k), g (9 * t + (k + r)) * 2 ^ (w * (9 * t + (k + r))) = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      have hlt9 : k + r < 9 := by have := Finset.mem_range.mp hr; omega
      have hmod : (9 * t + (k + r)) % 9 = k + r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt9]
      dsimp only [g]; rw [hmod, if_neg (by omega), Nat.zero_mul]
    rw [hzero, Nat.add_zero]
    apply Finset.sum_congr rfl; intro j hj
    have hjk := Finset.mem_range.mp hj
    have hmod : (9 * t + j) % 9 = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [g]; rw [hmod, if_pos hjk]
  have h10w : 0 < 10 * w := by omega
  have hmask_lt : 2 ^ w - 1 < 2 ^ (10 * w) := by
    have h1 : 2 ^ w ≤ 2 ^ (10 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 0 < 2 ^ w := Nat.two_pow_pos w; omega
  have hsub_lt10 : ∀ j < k, sub j < 2 ^ (10 * w) := fun j _ =>
    (hsub_lt j).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  change ((Nat.mul x c) &&& blkMask).testBit i = true ↔ _
  rw [hxc_eq, Nat.testBit_and, Bool.and_eq_true,
    slotSum_testBit hw hg_lt,
    slotSum_testBit h10w (fun _ _ => hmask_lt),
    slotSum_testBit h10w hsub_lt10]
  set t := i / (10 * w); set r := i % (10 * w)
  have hitr : i = 10 * w * t + r := (Nat.div_add_mod i (10 * w)).symm
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨_, hb⟩, ⟨htk, hrw⟩⟩
    have hdivw : i / w = 10 * t := by
      have : i = w * (10 * t) + r := by rw [hitr]; ring
      conv_lhs => rw [this]
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrw, Nat.add_zero]
    have hmodw : i % w = r := by
      have : i = w * (10 * t) + r := by rw [hitr]; ring
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
    rw [hdivw, hmodw] at hb
    have hm9 : (10 * t) % 9 = t := by
      rw [show 10 * t = 9 * t + t by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [g] at hb; rw [hm9, if_pos htk] at hb
    exact ⟨htk, hb⟩
  · rintro ⟨htk, hb⟩
    have hrw : r < w := by
      by_contra! hge
      have := Nat.testBit_lt_two_pow ((hsub_lt t).trans_le (Nat.pow_le_pow_right (by decide) hge))
      rw [this] at hb; exact Bool.false_ne_true hb
    have hdivw : i / w = 10 * t := by
      have : i = w * (10 * t) + r := by rw [hitr]; ring
      conv_lhs => rw [this]
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrw, Nat.add_zero]
    have hmodw : i % w = r := by
      have : i = w * (10 * t) + r := by rw [hitr]; ring
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
    refine ⟨⟨by omega, ?_⟩, ⟨htk, hrw⟩⟩
    rw [hdivw, hmodw]
    have hm9 : (10 * t) % 9 = t := by
      rw [show 10 * t = 9 * t + t by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [g]; rw [hm9, if_pos htk]; exact hb

theorem slotSum_nest (W k M : ℕ) (f : ℕ → ℕ) :
    slotSum (W * k) M (fun q => slotSum W k (fun j => f (k * q + j))) = slotSum W (k * M) f := by
  unfold slotSum
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
    refine congrArg (_ + ·) ?_
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
    rw [Nat.mul_assoc, ← pow_add]; congr 2; ring

theorem mulSpread10_outer {M k w : ℕ} {chunk : ℕ → ℕ}
    (hk : 0 < k) (hk9 : k ≤ 9) (hw : 0 < w) (hch : ∀ q < M, chunk q < 2 ^ (k * w)) :
    Nat.land (Nat.mul (slotSum (10 * w * k) M chunk) (slotSum (9 * w) k (fun _ => 1)))
      (slotSum (10 * w) (k * M) (fun _ => 2 ^ w - 1)) =
      slotSum (10 * w) (k * M) (fun i => (chunk (i / k) / 2 ^ (w * (i % k))) % 2 ^ w) := by
  set c := slotSum (9 * w) k (fun _ => 1)
  set blkMask := slotSum (10 * w) k (fun _ => 2 ^ w - 1)
  have h10wk : 0 < 10 * w * k := Nat.mul_pos (by omega) hk
  have hc_lt : c < 2 ^ (9 * w * k) :=
    slotSum_lt (w := 9 * w) (f := fun _ => 1) (fun _ _ => Nat.one_lt_two_pow (by omega))
  have hmul_lt : ∀ q < M, chunk q * c < 2 ^ (10 * w * k) := fun q hq => by
    have h1 := Nat.mul_lt_mul_of_lt_of_lt (hch q hq) hc_lt
    rwa [← pow_add, show k * w + 9 * w * k = 10 * w * k by ring] at h1
  have hblk_lt : blkMask < 2 ^ (10 * w * k) :=
    slotSum_lt (w := 10 * w) (f := fun _ => 2 ^ w - 1) (fun _ _ => by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show w ≤ 10 * w by omega)
      have := Nat.two_pow_pos w; omega)
  have hmask_eq : slotSum (10 * w) (k * M) (fun _ => 2 ^ w - 1) = slotSum (10 * w * k) M (fun _ => blkMask) :=
    (slotSum_nest (10 * w) k M (fun _ => 2 ^ w - 1)).symm
  have hmul_eq : Nat.mul (slotSum (10 * w * k) M chunk) c = slotSum (10 * w * k) M (fun q => chunk q * c) :=
    slotSum_mul (10 * w * k) M c chunk
  have hland : Nat.land (Nat.mul (slotSum (10 * w * k) M chunk) c) (slotSum (10 * w) (k * M) (fun _ => 2 ^ w - 1)) =
      slotSum (10 * w * k) M (fun q => Nat.land (Nat.mul (chunk q) c) blkMask) := by
    rw [hmul_eq, hmask_eq]
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    change ((slotSum (10 * w * k) M (fun q => chunk q * c)) &&&
      (slotSum (10 * w * k) M (fun _ => blkMask))).testBit i = true ↔
      (slotSum (10 * w * k) M (fun q => (chunk q * c) &&& blkMask)).testBit i = true
    rw [Nat.testBit_and, Bool.and_eq_true,
      slotSum_testBit h10wk hmul_lt,
      slotSum_testBit h10wk (fun _ _ => hblk_lt),
      slotSum_testBit h10wk (fun q _ => Nat.and_lt_two_pow _ hblk_lt)]
    rw [Nat.testBit_and, Bool.and_eq_true]; tauto
  rw [hland]
  have hcongr := slotSum_congr (w := 10 * w * k) (n := M) (fun q hq => mulSpread10_single hk hk9 hw (hch q hq))
  rw [hcongr, ← slotSum_nest (10 * w) k M (fun i => (chunk (i / k) / 2 ^ (w * (i % k))) % 2 ^ w)]
  apply slotSum_congr; intro q _
  apply slotSum_congr; intro j hj
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem mulSpread10_leaf {M k cB mB : ℕ} {chunk : ℕ → ℕ}
    (hk : 0 < k) (hch : ∀ q < M, chunk q < 2 ^ k)
    (hcm : ∀ q < M, chunk q * cB < 2 ^ (10 * k)) (hmB : mB < 2 ^ (10 * k))
    (hlook : ∀ b < 2 ^ k, Nat.land (Nat.mul b cB) mB = slotSum 10 k (fun j => if b.testBit j then 1 else 0)) :
    Nat.land (Nat.mul (slotSum (10 * k) M chunk) cB) (slotSum (10 * k) M (fun _ => mB)) =
      slotSum 10 (k * M) (fun i => if (chunk (i / k)).testBit (i % k) then 1 else 0) := by
  have h10k : 0 < 10 * k := by omega
  have hmul_eq : Nat.mul (slotSum (10 * k) M chunk) cB = slotSum (10 * k) M (fun q => chunk q * cB) :=
    slotSum_mul (10 * k) M cB chunk
  have hland : Nat.land (Nat.mul (slotSum (10 * k) M chunk) cB) (slotSum (10 * k) M (fun _ => mB)) =
      slotSum (10 * k) M (fun q => Nat.land (Nat.mul (chunk q) cB) mB) := by
    rw [hmul_eq]
    apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
    change ((slotSum (10 * k) M (fun q => chunk q * cB)) &&&
      (slotSum (10 * k) M (fun _ => mB))).testBit i = true ↔
      (slotSum (10 * k) M (fun q => (chunk q * cB) &&& mB)).testBit i = true
    rw [Nat.testBit_and, Bool.and_eq_true,
      slotSum_testBit h10k hcm,
      slotSum_testBit h10k (fun _ _ => hmB),
      slotSum_testBit h10k (fun q _ => Nat.and_lt_two_pow _ hmB)]
    rw [Nat.testBit_and, Bool.and_eq_true]; tauto
  rw [hland]
  have hcongr := slotSum_congr (w := 10 * k) (n := M) (fun q hq => hlook (chunk q) (hch q hq))
  rw [hcongr, ← slotSum_nest 10 k M (fun i => if (chunk (i / k)).testBit (i % k) then 1 else 0)]
  apply slotSum_congr; intro q _
  apply slotSum_congr; intro j hj
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem spread10_64_eq {x : ℕ} (hx : x < 2 ^ 64) :
    spread10_64 x = slotSum 10 64 (fun i => if x.testBit i then 1 else 0) := by
  obtain ⟨-, -, -, -, -, hc8, hm8, hm64, -, -, hc8b, hm8b, -, hlook8⟩ := spread10_consts_okBox.down
  unfold spread10_64; simp only [forceNat_eq]
  rw [hc8, hm8, mulSpread10_single (k := 8) (w := 8) (by decide) (by decide) (by decide) hx]
  rw [hm64]
  have hcm : ∀ q < 8, ((x / 2 ^ (8 * q)) % 2 ^ 8) * c8b_10 < 2 ^ (10 * 8) := fun q _ => by
    have h1 := Nat.mod_lt (x / 2 ^ (8 * q)) (by decide : 0 < 2 ^ 8)
    have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 hc8b
    exact h2.trans_le (by decide)
  have hlk : ∀ b < 2 ^ 8, Nat.land (Nat.mul b c8b_10) m1_10_8 = slotSum 10 8 (fun j => if b.testBit j then 1 else 0) :=
    fun b hb => Nat.eq_of_beq_eq_true (List.all_eq_true.mp hlook8 b (List.mem_range.mpr hb))
  rw [mulSpread10_leaf (M := 8) (k := 8) (by decide) (fun q _ => Nat.mod_lt _ (by decide)) hcm hm8b hlk]
  apply slotSum_congr; intro i _
  have hbit : ((x / 2 ^ (8 * (i / 8))) % 2 ^ 8).testBit (i % 8) = x.testBit i := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.div_add_mod i 8]
  rw [hbit]

theorem spread10_256_eq {x : ℕ} (hx : x < 2 ^ 256) :
    spread10_256 x = slotSum 10 256 (fun i => if x.testBit i then 1 else 0) := by
  obtain ⟨hc32, hm32, hc4, hm4, hm256, -, -, -, hc1, hm4b, -, -, hlook4, -⟩ := spread10_consts_okBox.down
  unfold spread10_256; simp only [forceNat_eq]
  rw [hc32, hm32, mulSpread10_single (k := 8) (w := 32) (by decide) (by decide) (by decide) hx]
  rw [hc4, hm4]
  have hst2 := mulSpread10_outer (M := 8) (k := 8) (w := 4)
    (chunk := fun j => (x / 2 ^ (32 * j)) % 2 ^ 32) (by decide) (by decide) (by decide)
    (fun q _ => Nat.mod_lt _ (by decide))
  rw [show 10 * 4 * 8 = 10 * 32 from rfl, show 8 * 8 = 64 from rfl] at hst2
  rw [hst2, hm256]
  have hsub4 (q : ℕ) : (((x / 2 ^ (32 * (q / 8))) % 2 ^ 32) / 2 ^ (4 * (q % 8))) % 2 ^ 4 = (x / 2 ^ (4 * q)) % 2 ^ 4 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hb : b < 4
    · rw [decide_eq_true hb, Bool.true_and, Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        Nat.testBit_mod_two_pow, decide_eq_true (by have := Nat.mod_lt q (by decide : 0 < 8); omega), Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      congr 1; have := Nat.div_add_mod q 8; omega
    · rw [decide_eq_false hb, Bool.false_and, Bool.false_and]
  rw [slotSum_congr (fun q _ => hsub4 q)]
  have hcm : ∀ q < 64, ((x / 2 ^ (4 * q)) % 2 ^ 4) * c1_10 < 2 ^ (10 * 4) := fun q _ => by
    have h1 := Nat.mod_lt (x / 2 ^ (4 * q)) (by decide : 0 < 2 ^ 4)
    have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 hc1
    exact h2.trans_le (by decide)
  have hlk : ∀ b < 2 ^ 4, Nat.land (Nat.mul b c1_10) m1_10_4 = slotSum 10 4 (fun j => if b.testBit j then 1 else 0) :=
    fun b hb => Nat.eq_of_beq_eq_true (List.all_eq_true.mp hlook4 b (List.mem_range.mpr hb))
  rw [mulSpread10_leaf (M := 64) (k := 4) (by decide) (fun q _ => Nat.mod_lt _ (by decide)) hcm hm4b hlk]
  apply slotSum_congr; intro i _
  have hbit : ((x / 2 ^ (4 * (i / 4))) % 2 ^ 4).testBit (i % 4) = x.testBit i := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.div_add_mod i 4]
  rw [hbit]

set_option maxRecDepth 20000 in
private def v4_spread10_consts_okBox : PLift (
    v4_c8_10_64     = slotSum 576 8 (fun _ => 1) ∧
    v4_m8_10_64_512 = slotSum 640 8 (fun _ => 2 ^ 64 - 1) ∧
    v4_m8_10_64_1k  = slotSum 640 16 (fun _ => 2 ^ 64 - 1) ∧
    v4_m8_10_64_2k  = slotSum 640 32 (fun _ => 2 ^ 64 - 1) ∧
    v4_c8_10_8      = slotSum 72 8 (fun _ => 1) ∧
    v4_m8_10_8_512  = slotSum 80 64 (fun _ => 2 ^ 8 - 1) ∧
    v4_m8_10_8_1k   = slotSum 80 128 (fun _ => 2 ^ 8 - 1) ∧
    v4_m8_10_8_2k   = slotSum 80 256 (fun _ => 2 ^ 8 - 1) ∧
    v4_m8_10_1_512  = slotSum 80 64 (fun _ => m1_10_8) ∧
    v4_m8_10_1_1k   = slotSum 80 128 (fun _ => m1_10_8) ∧
    v4_m8_10_1_2k   = slotSum 80 256 (fun _ => m1_10_8)) :=
  ⟨by decide +kernel⟩

theorem v4_spread10_128_eq {x : ℕ} (hx : x < 2 ^ 128) :
    v4_spread10_128 x = slotSum 10 128 (fun i => if x.testBit i then 1 else 0) := by
  unfold v4_spread10_128; simp only [forceNat_eq]
  have hlo_lt : Nat.land x 0xffffffffffffffff < 2 ^ 64 := by
    change x &&& (2 ^ 64 - 1) < 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos 64)
  have hhi_lt : Nat.shiftRight x 64 < 2 ^ 64 := by
    change x >>> 64 < 2 ^ 64; rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr (by simpa only [← pow_add] using hx)
  rw [spread10_64_eq hlo_lt, spread10_64_eq hhi_lt]
  have hlo_bound : slotSum 10 64 (fun i => if (Nat.land x 0xffffffffffffffff).testBit i then 1 else 0) < 2 ^ 640 :=
    slotSum_lt fun i _ => by split_ifs <;> decide
  rw [lor_shift_eq_add hlo_bound, show (128 : ℕ) = 64 + 64 by decide, slotSum_add_split, show 10 * 64 = 640 by decide]
  have hL : slotSum 10 64 (fun i => if (Nat.land x 0xffffffffffffffff).testBit i then 1 else 0) =
      slotSum 10 64 (fun i => if x.testBit i then 1 else 0) := by
    apply slotSum_congr; intro i hi
    have hb : (Nat.land x 0xffffffffffffffff).testBit i = x.testBit i := by
      change (x &&& (2 ^ 64 - 1)).testBit i = _
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
    rw [hb]
  have hR : slotSum 10 64 (fun i => if (Nat.shiftRight x 64).testBit i then 1 else 0) =
      slotSum 10 64 (fun i => if x.testBit (64 + i) then 1 else 0) := by
    apply slotSum_congr; intro i _
    have hb : (Nat.shiftRight x 64).testBit i = x.testBit (64 + i) := by
      change (x >>> 64).testBit i = _; exact Nat.testBit_shiftRight x
    rw [hb]
  rw [hL, hR]

theorem v4_spread10_M_eq {M x : ℕ} (hM : 0 < M) (hx : x < 2 ^ (512 * M)) :
    let a0 := slotSum 5120 M (fun j => (x / 2 ^ (512 * j)) % 2 ^ 512)
    let a1 := Nat.land (Nat.mul a0 (slotSum 576 8 (fun _ => 1))) (slotSum 640 (8 * M) (fun _ => 2 ^ 64 - 1))
    let a2 := Nat.land (Nat.mul a1 (slotSum 72 8 (fun _ => 1))) (slotSum 80 (64 * M) (fun _ => 2 ^ 8 - 1))
    Nat.land (Nat.mul a2 c8b_10) (slotSum 80 (64 * M) (fun _ => m1_10_8)) =
      slotSum 10 (512 * M) (fun i => if x.testBit i then 1 else 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hc8b, hm8b, -, hlook8⟩ := spread10_consts_okBox.down
  dsimp only
  have hst1 := mulSpread10_outer (M := M) (k := 8) (w := 64)
    (chunk := fun j => (x / 2 ^ (512 * j)) % 2 ^ 512) (by decide) (by decide) (by decide)
    (fun q _ => by rw [show 64 * 8 = 512 by decide]; exact Nat.mod_lt _ (Nat.two_pow_pos 512))
  rw [show 10 * 64 * 8 = 5120 by decide, show 9 * 64 = 576 by decide,
      show 10 * 64 = 640 by decide] at hst1
  rw [hst1]
  have hsub64 (q : ℕ) : (((x / 2 ^ (512 * (q / 8))) % 2 ^ 512) / 2 ^ (64 * (q % 8))) % 2 ^ 64 = (x / 2 ^ (64 * q)) % 2 ^ 64 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hb : b < 64
    · rw [decide_eq_true hb, Bool.true_and, Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        Nat.testBit_mod_two_pow, decide_eq_true (by have := Nat.mod_lt q (by decide : 0 < 8); omega), Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      apply congrArg x.testBit; have := Nat.div_add_mod q 8; omega
    · rw [decide_eq_false hb, Bool.false_and, Bool.false_and]
  rw [slotSum_congr (fun q _ => hsub64 q)]
  have hst2 := mulSpread10_outer (M := 8 * M) (k := 8) (w := 8)
    (chunk := fun j => (x / 2 ^ (64 * j)) % 2 ^ 64) (by decide) (by decide) (by decide)
    (fun q _ => by rw [show 8 * 8 = 64 by decide]; exact Nat.mod_lt _ (Nat.two_pow_pos 64))
  rw [show 10 * 8 * 8 = 640 by decide, show 9 * 8 = 72 by decide,
      show 10 * 8 = 80 by decide, show 8 * (8 * M) = 64 * M by ring] at hst2
  rw [hst2]
  have hsub8 (q : ℕ) : (((x / 2 ^ (64 * (q / 8))) % 2 ^ 64) / 2 ^ (8 * (q % 8))) % 2 ^ 8 = (x / 2 ^ (8 * q)) % 2 ^ 8 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hb : b < 8
    · rw [decide_eq_true hb, Bool.true_and, Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        Nat.testBit_mod_two_pow, decide_eq_true (by have := Nat.mod_lt q (by decide : 0 < 8); omega), Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      apply congrArg x.testBit; have := Nat.div_add_mod q 8; omega
    · rw [decide_eq_false hb, Bool.false_and, Bool.false_and]
  rw [slotSum_congr (fun q _ => hsub8 q)]
  have hcm : ∀ q < 64 * M, ((x / 2 ^ (8 * q)) % 2 ^ 8) * c8b_10 < 2 ^ (10 * 8) := fun q _ => by
    have h1 := Nat.mod_lt (x / 2 ^ (8 * q)) (by decide : 0 < 2 ^ 8)
    have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 hc8b
    exact h2.trans_le (by decide)
  have hlk : ∀ b < 2 ^ 8, Nat.land (Nat.mul b c8b_10) m1_10_8 = slotSum 10 8 (fun j => if b.testBit j then 1 else 0) :=
    fun b hb => Nat.eq_of_beq_eq_true (List.all_eq_true.mp hlook8 b (List.mem_range.mpr hb))
  have hleaf := mulSpread10_leaf (M := 64 * M) (k := 8) (by decide)
    (fun q _ => Nat.mod_lt _ (by decide)) hcm hm8b hlk
  rw [show 10 * 8 = 80 by decide, show 8 * (64 * M) = 512 * M by ring] at hleaf
  rw [hleaf]
  apply slotSum_congr; intro i _
  have hbit : ((x / 2 ^ (8 * (i / 8))) % 2 ^ 8).testBit (i % 8) = x.testBit i := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.div_add_mod i 8]
  rw [hbit]

theorem v4_spread10_512_eq {x : ℕ} (hx : x < 2 ^ 512) :
    v4_spread10_512 x = slotSum 10 512 (fun i => if x.testBit i then 1 else 0) := by
  obtain ⟨hc64, hm64, -, -, hc8, hm8, -, -, hm1, -, -⟩ := v4_spread10_consts_okBox.down
  unfold v4_spread10_512; simp only [forceNat_eq, hc64, hm64, hc8, hm8, hm1]
  have ha0 : x = slotSum 5120 1 (fun j => (x / 2 ^ (512 * j)) % 2 ^ 512) := by
    unfold slotSum; simp [Nat.mod_eq_of_lt hx]
  have hM := v4_spread10_M_eq (M := 1) (by decide) (by simpa only [Nat.mul_one] using hx)
  dsimp only at hM; rw [← ha0] at hM; simpa only [Nat.mul_one] using hM

theorem v4_spread10_1024_eq {x : ℕ} (hx : x < 2 ^ 1024) :
    v4_spread10_1024 x = slotSum 10 1024 (fun i => if x.testBit i then 1 else 0) := by
  obtain ⟨hc64, -, hm64, -, hc8, -, hm8, -, -, hm1, -⟩ := v4_spread10_consts_okBox.down
  unfold v4_spread10_1024; simp only [forceNat_eq, hc64, hm64, hc8, hm8, hm1]
  have ha0 : Nat.lor (Nat.land x (Nat.sub (Nat.shiftLeft 1 512) 1)) (Nat.shiftLeft (Nat.shiftRight x 512) 5120) =
      slotSum 5120 2 (fun j => (x / 2 ^ (512 * j)) % 2 ^ 512) := by
    rw [two_pow_sub_one_eq 512]
    have hand_mod (y k : ℕ) : Nat.land y (2 ^ k - 1) = y % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod y k
    have h0 : Nat.land x (2 ^ 512 - 1) = x % 2 ^ 512 := hand_mod x 512
    have h1 : Nat.shiftRight x 512 = (x / 2 ^ 512) % 2 ^ 512 := by
      have hsr (y k : ℕ) : Nat.shiftRight y k = y / 2 ^ k := Nat.shiftRight_eq_div_pow y k
      rw [hsr, Nat.mod_eq_of_lt]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 512)).mpr (by simpa only [← pow_add, show 512 + 512 = 1024 by decide] using hx)
    rw [h0, h1, lor_shift_eq_add ((Nat.mod_lt x (Nat.two_pow_pos 512)).trans_le (Nat.pow_le_pow_right (by decide) (by decide)))]
    unfold slotSum; rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, mul_one, Nat.mul_one]
  rw [ha0]
  have hM := v4_spread10_M_eq (M := 2) (by decide) (by simpa only [show 512 * 2 = 1024 by decide] using hx)
  dsimp only at hM
  rw [show 8 * 2 = 16 by decide, show 64 * 2 = 128 by decide, show 512 * 2 = 1024 by decide] at hM
  exact hM

theorem v4_spread10_2048_eq {x : ℕ} (hx : x < 2 ^ 2048) :
    v4_spread10_2048 x = slotSum 10 2048 (fun i => if x.testBit i then 1 else 0) := by
  obtain ⟨hc64, -, -, hm64, hc8, -, -, hm8, -, -, hm1⟩ := v4_spread10_consts_okBox.down
  unfold v4_spread10_2048; simp only [forceNat_eq, hc64, hm64, hc8, hm8, hm1]
  have hshSL (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
  have hand_mod (y k : ℕ) : Nat.land y (2 ^ k - 1) = y % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod y k
  have hsr (y k : ℕ) : Nat.shiftRight y k = y / 2 ^ k := Nat.shiftRight_eq_div_pow y k
  have ha0 :
      let m512 := Nat.sub (Nat.shiftLeft 1 512) 1
      let b0 := Nat.land x m512
      let b1 := Nat.land (Nat.shiftRight x 512) m512
      let b2 := Nat.land (Nat.shiftRight x 1024) m512
      let b3 := Nat.shiftRight x 1536
      Nat.lor b0 (Nat.lor (Nat.shiftLeft b1 5120) (Nat.lor (Nat.shiftLeft b2 10240) (Nat.shiftLeft b3 15360))) =
      slotSum 5120 4 (fun j => (x / 2 ^ (512 * j)) % 2 ^ 512) := by
    dsimp only; rw [two_pow_sub_one_eq 512]
    have hmod (s : ℕ) : Nat.land (Nat.shiftRight x s) (2 ^ 512 - 1) = (x / 2 ^ s) % 2 ^ 512 := by
      rw [hand_mod, hsr]
    have h0 : Nat.land x (2 ^ 512 - 1) = x % 2 ^ 512 := hand_mod x 512
    have h3 : Nat.shiftRight x 1536 = (x / 2 ^ 1536) % 2 ^ 512 := by
      rw [hsr, Nat.mod_eq_of_lt]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 1536)).mpr (by simpa only [← pow_add, show 512 + 1536 = 2048 by decide] using hx)
    rw [h0, hmod 512, hmod 1024, h3]
    set c0 := x % 2 ^ 512
    set c1 := (x / 2 ^ 512) % 2 ^ 512
    set c2 := (x / 2 ^ 1024) % 2 ^ 512
    set c3 := (x / 2 ^ 1536) % 2 ^ 512
    have hc0 : c0 < 2 ^ 5120 := (Nat.mod_lt _ (Nat.two_pow_pos 512)).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    have hc1 : c1 < 2 ^ 5120 := (Nat.mod_lt _ (Nat.two_pow_pos 512)).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    have hc2 : c2 < 2 ^ 5120 := (Nat.mod_lt _ (Nat.two_pow_pos 512)).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    have hmul_pow {y k1 k2 k3 : ℕ} (hk : k1 + k2 = k3) (hy : y < 2 ^ k1) : Nat.shiftLeft y k2 < 2 ^ k3 := by
      rw [hshSL, ← hk, pow_add]; exact Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos k2)
    have l23 : Nat.lor (Nat.shiftLeft c2 10240) (Nat.shiftLeft c3 15360) = c2 * 2 ^ 10240 + c3 * 2 ^ 15360 := by
      rw [lor_shift_eq_add (hmul_pow (by decide) hc2), hshSL]
    have l123 : Nat.lor (Nat.shiftLeft c1 5120) (c2 * 2 ^ 10240 + c3 * 2 ^ 15360) =
        c1 * 2 ^ 5120 + c2 * 2 ^ 10240 + c3 * 2 ^ 15360 := by
      have hf : c2 * 2 ^ 10240 + c3 * 2 ^ 15360 = (c2 + c3 * 2 ^ 5120) * 2 ^ 10240 := by
        conv_rhs => rw [add_mul, mul_assoc, ← pow_add, show 5120 + 10240 = 15360 by decide]
      rw [hf, show (c2 + c3 * 2 ^ 5120) * 2 ^ 10240 = Nat.shiftLeft (c2 + c3 * 2 ^ 5120) 10240 from (hshSL _ _).symm,
          lor_shift_eq_add (hmul_pow (by decide) hc1), hshSL, ← hf]; ring
    have l0123 : Nat.lor c0 (c1 * 2 ^ 5120 + c2 * 2 ^ 10240 + c3 * 2 ^ 15360) =
        c0 + c1 * 2 ^ 5120 + c2 * 2 ^ 10240 + c3 * 2 ^ 15360 := by
      have hf : c1 * 2 ^ 5120 + c2 * 2 ^ 10240 + c3 * 2 ^ 15360 = (c1 + c2 * 2 ^ 5120 + c3 * 2 ^ 10240) * 2 ^ 5120 := by
        conv_rhs => simp only [add_mul, mul_assoc, ← pow_add, show 5120 + 5120 = 10240 by decide, show 10240 + 5120 = 15360 by decide]
      rw [hf, show (c1 + c2 * 2 ^ 5120 + c3 * 2 ^ 10240) * 2 ^ 5120 = Nat.shiftLeft (c1 + c2 * 2 ^ 5120 + c3 * 2 ^ 10240) 5120 from (hshSL _ _).symm,
          lor_shift_eq_add hc0, ← hf]; ring
    rw [l23, l123, l0123]
    unfold slotSum; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, mul_one,
               show 512 * 2 = 1024 by decide, show 512 * 3 = 1536 by decide,
               show 5120 * 2 = 10240 by decide, show 5120 * 3 = 15360 by decide]
    rfl
  dsimp only at ha0; rw [ha0]
  have hM := v4_spread10_M_eq (M := 4) (by decide) (by simpa only [show 512 * 4 = 2048 by decide] using hx)
  dsimp only at hM
  rw [show 8 * 4 = 32 by decide, show 64 * 4 = 256 by decide, show 512 * 4 = 2048 by decide] at hM
  exact hM

theorem slotSum_split_bit {bits iCur slLen remLen : ℕ} :
    let sp := slotSum 10 (slLen + remLen) (fun j => if bits.testBit (iCur + j) then 1 else 0)
    Nat.land sp (Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 slLen)) 1) =
      slotSum 10 slLen (fun j => if bits.testBit (iCur + j) then 1 else 0) ∧
    Nat.shiftRight sp (Nat.mul 10 slLen) =
      slotSum 10 remLen (fun j => if bits.testBit (iCur + slLen + j) then 1 else 0) := by
  dsimp only
  rw [slotSum_add_split, two_pow_sub_one_eq]
  have hlo : slotSum 10 slLen (fun j => if bits.testBit (iCur + j) then 1 else 0) < 2 ^ (10 * slLen) :=
    slotSum_lt fun j _ => by split_ifs <;> decide
  have hsh : (fun j => if bits.testBit (iCur + (slLen + j)) then 1 else 0) =
      (fun j => if bits.testBit (iCur + slLen + j) then 1 else 0) := by
    funext j; rw [Nat.add_assoc]
  rw [hsh]
  constructor
  · change (_ + _ * 2 ^ (10 * slLen)) &&& (2 ^ (10 * slLen) - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  · change (_ + _ * 2 ^ (10 * slLen)) >>> (10 * slLen) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlo, Nat.zero_add]

theorem slotSum_bit_eq_zero_iff {bits iCur n : ℕ} :
    slotSum 10 n (fun j => if bits.testBit (iCur + j) then 1 else 0) = 0 ↔
      ∀ j < n, bits.testBit (iCur + j) = false := by
  unfold slotSum
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h j hj
    have h0 := h j (Finset.mem_range.mpr hj)
    dsimp only at h0
    cases hb : bits.testBit (iCur + j) with
    | false => rfl
    | true => rw [hb, ite_eq_left rfl, Nat.one_mul] at h0; exact absurd h0 (Nat.two_pow_pos _).ne'
  · intro h j hj
    dsimp only; rw [h j (Finset.mem_range.mp hj)]; simp

theorem slice_rot_sum_v4 {qp lQ10 slLen iCur baseOff bits : ℕ}
    (hqp3 : 3 ≤ qp) (hlQ : lQ10 = 2 ^ (10 * qp) - 1) (hsl2048 : slLen ≤ 2048) :
    let slSp := slotSum 10 slLen (fun j => if bits.testBit (iCur + j) then 1 else 0)
    rotW 10 qp lQ10 (Nat.mod slSp lQ10) (Nat.mod (Nat.add baseOff iCur) qp) =
      ∑ j ∈ Finset.range slLen, if bits.testBit (iCur + j) then 2 ^ (10 * ((baseOff + (iCur + j)) % qp)) else 0 := by
  dsimp only
  have hqp : 0 < qp := by omega
  rw [hlQ]
  let cntLocal (u : ℕ) := ∑ j ∈ (Finset.range slLen).filter (fun j => j % qp = u), if bits.testBit (iCur + j) then 1 else 0
  have hcl_lt : ∀ u < qp, cntLocal u < 2 ^ 10 - 1 := fun u _ => by
    have h1 : cntLocal u ≤ ((Finset.range slLen).filter (fun j => j % qp = u)).card := by
      dsimp only [cntLocal]
      calc _ ≤ ∑ _j ∈ (Finset.range slLen).filter (fun j => j % qp = u), 1 :=
            Finset.sum_le_sum fun _ _ => by split <;> decide
        _ = _ := by simp
    have h2 := sy_filter_mod_card_le (K := slLen) (d := qp) (r := u) hqp
    have h3 : slLen / qp ≤ 2048 / 3 := (Nat.div_le_div_right hsl2048).trans (Nat.div_le_div_left hqp3 (by decide))
    have h4 : 2048 / 3 + 1 < 2 ^ 10 - 1 := by decide
    omega
  change rotW 10 qp (2 ^ (10 * qp) - 1) ((slotSum 10 slLen _) % (2 ^ (10 * qp) - 1)) ((baseOff + iCur) % qp) = _
  rw [slotSum_poly_mod hqp _ hcl_lt,
      rotW_slotSum (by decide : 0 < 10) (Nat.mod_lt _ hqp) (fun u hu => (hcl_lt u hu).trans (by decide))]
  have hcnt_rot : ∀ r < qp, cntLocal ((r + qp - (baseOff + iCur) % qp) % qp) =
      ∑ j ∈ (Finset.range slLen).filter (fun j => (baseOff + iCur + j) % qp = r), if bits.testBit (iCur + j) then 1 else 0 := by
    intro r hr; dsimp only [cntLocal]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j
    simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    set a := (baseOff + iCur) % qp; set b := j % qp
    have ha : a < qp := Nat.mod_lt _ hqp; have hb : b < qp := Nat.mod_lt _ hqp
    constructor
    · intro h1; rw [Nat.add_mod]; change (a + b) % qp = r
      rw [h1, Nat.add_mod_mod, show a + (r + qp - a) = r + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · intro h2; have hd : (a + b) % qp = r := by rw [← Nat.add_mod]; exact h2
      by_cases hle : a ≤ r
      · have hbe : b = r - a := by
          rcases lt_or_ge (a + b) qp with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at hd; omega
          · have : (a + b) % qp = a + b - qp := by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            rw [this] at hd; omega
        rw [hbe, show r + qp - a = (r - a) + qp by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hbe : b = r + qp - a := by
          rcases lt_or_ge (a + b) qp with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at hd; omega
          · have : (a + b) % qp = a + b - qp := by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
            rw [this] at hd; omega
        rw [hbe, Nat.mod_eq_of_lt (by omega)]
  rw [slotSum_congr hcnt_rot]
  unfold slotSum
  have hmaps : ∀ j ∈ Finset.range slLen, (baseOff + iCur + j) % qp ∈ Finset.range qp :=
    fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hqp)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl; intro r _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j hj
  have hm := (Finset.mem_filter.mp hj).2
  rw [← Nat.add_assoc, hm]; split_ifs <;> simp

theorem v4_sliceLoop10Pre_sound {qp lQ10 degBits stride baseOff rem0 slope6 len bits : ℕ}
    (hqp3 : 3 ≤ qp) (hlQ : lQ10 = 2 ^ (10 * qp) - 1) (hstr : 0 < stride) (hrem : rem0 < stride)
    (hsl : 0 < slope6) (hsl_le : slope6 ≤ stride) (hlen2048 : len ≤ 2048) :
    ∀ fuel iCur dCur spRem acc,
      iCur ≤ len →
      spRem = slotSum 10 (len - iCur) (fun j => if bits.testBit (iCur + j) then 1 else 0) →
      (iCur < len → dCur * stride ≤ rem0 + slope6 * iCur) →
      (iCur = 0 ∨ rem0 + slope6 * (iCur - 1) < dCur * stride) →
      (∀ i < len, (rem0 + slope6 * i) / stride < dCur + fuel) →
      v4_sliceLoop10Pre qp lQ10 degBits stride baseOff rem0 slope6 len fuel iCur dCur spRem acc =
        acc + ∑ i ∈ Finset.Ico iCur len,
          if bits.testBit i then 2 ^ (degBits * ((rem0 + slope6 * i) / stride) + 10 * ((baseOff + i) % qp)) else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro iCur dCur spRem acc hle _ hge _ hlt
    change acc = _
    have heq : iCur = len := by
      by_contra hne
      have hi : iCur < len := by omega
      have h1 := hlt iCur hi
      have h2 : dCur ≤ (rem0 + slope6 * iCur) / stride := (Nat.le_div_iff_mul_le hstr).mpr (hge hi)
      omega
    subst heq; simp
  | succ fuel ih =>
    intro iCur dCur spRem acc hle hspRem hge hprev hlt
    change Bool.rec (motive := fun _ => ℕ) _ acc (Nat.ble len iCur || Nat.beq spRem 0) = _
    by_cases hdone : len ≤ iCur ∨ spRem = 0
    · have hbool : (Nat.ble len iCur || Nat.beq spRem 0) = true := by
        rcases hdone with h1 | h2
        · rw [Nat.ble_eq.mpr h1]; rfl
        · rw [h2, show Nat.beq 0 0 = true from rfl, Bool.or_true]
      rw [hbool]
      rcases hdone with h1 | h2
      · have heq : iCur = len := by omega
        subst heq; simp
      · rw [h2] at hspRem
        have hall0 := slotSum_bit_eq_zero_iff.mp hspRem.symm
        have hsum0 : ∑ i ∈ Finset.Ico iCur len,
            (if bits.testBit i then 2 ^ (degBits * ((rem0 + slope6 * i) / stride) + 10 * ((baseOff + i) % qp)) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          obtain ⟨h1, h2'⟩ := Finset.mem_Ico.mp hi
          have := hall0 (i - iCur) (by omega)
          rw [show iCur + (i - iCur) = i by omega] at this
          rw [this]; simp
        rw [hsum0, Nat.add_zero]
    · push Not at hdone
      obtain ⟨hiCur_lt, hsp_ne⟩ := hdone
      have hbool : (Nat.ble len iCur || Nat.beq spRem 0) = false := by
        rw [show Nat.ble len iCur = false from Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega,
            show Nat.beq spRem 0 = false from Bool.eq_false_iff.mpr fun h => hsp_ne (Nat.eq_of_beq_eq_true h)]; rfl
      rw [hbool]; dsimp only
      rw [forceNat_eq, forceNat_eq]
      set target := (dCur + 1) * stride
      set rawCut := (target - rem0 + (slope6 - 1)) / slope6
      set nextCut := Bool.rec (motive := fun _ => ℕ) len rawCut (Nat.ble rawCut len)
      have hnext_eq : nextCut = min rawCut len := by
        dsimp only [nextCut]
        by_cases hrc : rawCut ≤ len
        · rw [show Nat.ble rawCut len = true from Nat.ble_eq.mpr hrc, Nat.min_eq_left hrc]
        · rw [show Nat.ble rawCut len = false from Bool.eq_false_iff.mpr fun h => hrc (Nat.ble_eq.mp h), Nat.min_eq_right (by omega)]
      have hnext_le : nextCut ≤ len := by rw [hnext_eq]; exact Nat.min_le_right _ _
      have htarget_gt : rem0 < target := by
        dsimp only [target]; have : stride ≤ (dCur + 1) * stride := Nat.le_mul_of_pos_left _ (by omega); omega
      have hcut_iff (i : ℕ) : i < rawCut ↔ rem0 + slope6 * i < target := by
        dsimp only [rawCut]
        have h1 : i < (target - rem0 + (slope6 - 1)) / slope6 ↔ (i + 1) * slope6 ≤ target - rem0 + (slope6 - 1) := by
          rw [show (i < (target - rem0 + (slope6 - 1)) / slope6) ↔ (i + 1 ≤ (target - rem0 + (slope6 - 1)) / slope6) by omega,
              Nat.le_div_iff_mul_le hsl]
        rw [h1]; constructor <;> intro h
        · have : (i + 1) * slope6 = slope6 * i + slope6 := by ring
          omega
        · have : (i + 1) * slope6 = slope6 * i + slope6 := by ring
          omega
      have hlt_cur : rem0 + slope6 * iCur < target := by
        by_cases hic0 : iCur = 0
        · subst hic0; simpa only [Nat.mul_zero, Nat.add_zero] using htarget_gt
        · rcases hprev with h0 | hpr
          · exact absurd h0 hic0
          · have h1 : slope6 * iCur = slope6 * (iCur - 1) + slope6 := by
              conv_lhs => rw [show iCur = (iCur - 1) + 1 by omega]
              rw [Nat.mul_succ]
            have h2 : target = dCur * stride + stride := by dsimp only [target]; ring
            omega
      have hiCur_lt_raw : iCur < rawCut := (hcut_iff iCur).mpr hlt_cur
      have hiCur_lt_next : iCur < nextCut := by rw [hnext_eq]; exact lt_min hiCur_lt_raw hiCur_lt
      have hge_next : nextCut < len → (dCur + 1) * stride ≤ rem0 + slope6 * nextCut := by
        intro hnl
        have hrc : nextCut = rawCut := by rw [hnext_eq] at hnl ⊢; exact Nat.min_eq_left (by omega)
        rw [hrc]; by_contra! hbad; exact (lt_irrefl rawCut) ((hcut_iff rawCut).mpr hbad)
      have hprev_next : rem0 + slope6 * (nextCut - 1) < (dCur + 1) * stride := by
        have h1 : nextCut - 1 < rawCut := by rw [hnext_eq] at hiCur_lt_next ⊢; omega
        exact (hcut_iff (nextCut - 1)).mp h1
      set slLen := nextCut - iCur
      have hsplit_len : len - iCur = slLen + (len - nextCut) := by omega
      have hsp_eq : spRem = slotSum 10 (slLen + (len - nextCut)) (fun j => if bits.testBit (iCur + j) then 1 else 0) := by
        rw [hspRem, hsplit_len]
      have hsp_parts := slotSum_split_bit (bits := bits) (iCur := iCur) (slLen := slLen) (remLen := len - nextCut)
      dsimp only at hsp_parts
      rw [← hsp_eq] at hsp_parts
      have hnext_sp : Nat.shiftRight spRem (Nat.mul 10 slLen) =
          slotSum 10 (len - nextCut) (fun j => if bits.testBit (nextCut + j) then 1 else 0) := by
        rw [hsp_parts.2, show iCur + slLen = nextCut by omega]
      have hsl_eq : Nat.land spRem (Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 slLen)) 1) =
          slotSum 10 slLen (fun j => if bits.testBit (iCur + j) then 1 else 0) := hsp_parts.1
      set slSp := Nat.land spRem (Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 slLen)) 1)
      set acc' := Bool.rec (motive := fun _ => ℕ)
        (Nat.add acc (Nat.shiftLeft (rotW 10 qp lQ10 (Nat.mod slSp lQ10) (Nat.mod (Nat.add baseOff iCur) qp)) (Nat.mul degBits dCur)))
        acc (Nat.beq slSp 0)
      have hrec := ih nextCut (dCur + 1) (Nat.shiftRight spRem (Nat.mul 10 slLen)) acc' hnext_le hnext_sp hge_next
        (Or.inr hprev_next) (fun i hi => by have := hlt i hi; omega)
      have hacc_f : Bool.rec (motive := fun _ => ℕ)
          (forceNat (Nat.mod slSp lQ10) fun folded =>
           forceNat (rotW 10 qp lQ10 folded (Nat.mod (Nat.add baseOff iCur) qp)) fun rot =>
           Nat.add acc (Nat.shiftLeft rot (Nat.mul degBits dCur)))
          acc (Nat.beq slSp 0) = acc' := by
        dsimp only [acc']; simp only [forceNat_eq]
      have hstep : v4_sliceLoop10Pre qp lQ10 degBits stride baseOff rem0 slope6 len fuel nextCut (dCur + 1)
          (Nat.shiftRight spRem (Nat.mul 10 slLen))
          (Bool.rec (motive := fun _ => ℕ)
            (forceNat (Nat.mod slSp lQ10) fun folded =>
             forceNat (rotW 10 qp lQ10 folded (Nat.mod (Nat.add baseOff iCur) qp)) fun rot =>
             Nat.add acc (Nat.shiftLeft rot (Nat.mul degBits dCur)))
            acc (Nat.beq slSp 0)) =
          acc' + ∑ i ∈ Finset.Ico nextCut len,
            if bits.testBit i = true then 2 ^ (degBits * ((rem0 + slope6 * i) / stride) + 10 * ((baseOff + i) % qp)) else 0 :=
        (congrArg (v4_sliceLoop10Pre qp lQ10 degBits stride baseOff rem0 slope6 len fuel nextCut (dCur + 1)
          (Nat.shiftRight spRem (Nat.mul 10 slLen))) hacc_f).trans hrec
      change v4_sliceLoop10Pre qp lQ10 degBits stride baseOff rem0 slope6 len fuel nextCut (dCur + 1)
        (Nat.shiftRight spRem (Nat.mul 10 slLen))
        (Bool.rec (motive := fun _ => ℕ)
          (forceNat (Nat.mod slSp lQ10) fun folded =>
           forceNat (rotW 10 qp lQ10 folded (Nat.mod (Nat.add baseOff iCur) qp)) fun rot =>
           Nat.add acc (Nat.shiftLeft rot (Nat.mul degBits dCur)))
          acc (Nat.beq slSp 0)) = _
      rw [hstep]
      have hdeg_slice : ∀ j < slLen, (rem0 + slope6 * (iCur + j)) / stride = dCur := by
        intro j hj
        have hlo_j : dCur * stride ≤ rem0 + slope6 * (iCur + j) :=
          (hge hiCur_lt).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)
        have hhi_j : rem0 + slope6 * (iCur + j) < (dCur + 1) * stride := by
          have : iCur + j < rawCut := by rw [hnext_eq] at *; omega
          exact (hcut_iff (iCur + j)).mp this
        have h1 : dCur ≤ (rem0 + slope6 * (iCur + j)) / stride := (Nat.le_div_iff_mul_le hstr).mpr hlo_j
        have h2 : (rem0 + slope6 * (iCur + j)) / stride < dCur + 1 := (Nat.div_lt_iff_lt_mul hstr).mpr hhi_j
        omega
      have hacc_eq : acc' = acc + ∑ i ∈ Finset.Ico iCur nextCut,
          if bits.testBit i then 2 ^ (degBits * ((rem0 + slope6 * i) / stride) + 10 * ((baseOff + i) % qp)) else 0 := by
        have hico_eq : (∑ i ∈ Finset.Ico iCur nextCut,
            if bits.testBit i then 2 ^ (degBits * ((rem0 + slope6 * i) / stride) + 10 * ((baseOff + i) % qp)) else 0) =
            (∑ j ∈ Finset.range slLen, if bits.testBit (iCur + j) then 2 ^ (10 * ((baseOff + (iCur + j)) % qp)) else 0) *
              2 ^ (degBits * dCur) := by
          rw [Finset.sum_mul]
          refine (Finset.sum_nbij (fun j => iCur + j) ?_ ?_ ?_ ?_).symm
          · intro j hj; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
          · intro j1 hj1 j2 hj2 heq; dsimp only at heq; omega
          · intro i hi; obtain ⟨h1, h2'⟩ := Finset.mem_Ico.mp hi
            exact ⟨i - iCur, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
          · intro j hj
            have hjlt := Finset.mem_range.mp hj
            rw [hdeg_slice j hjlt]
            split_ifs with hbit
            · rw [← pow_add, Nat.add_comm (10 * _)]
            · simp
        rw [hico_eq]
        dsimp only [acc']
        by_cases hsb0 : slSp = 0
        · rw [hsb0, show Nat.beq 0 0 = true from rfl]
          rw [hsb0] at hsl_eq
          have hall0 := slotSum_bit_eq_zero_iff.mp hsl_eq.symm
          have hz : (∑ j ∈ Finset.range slLen, if bits.testBit (iCur + j) then 2 ^ (10 * ((baseOff + (iCur + j)) % qp)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j hj; rw [hall0 j (Finset.mem_range.mp hj)]; simp
          rw [hz, Nat.zero_mul, Nat.add_zero]
        · rw [show Nat.beq slSp 0 = false from Bool.eq_false_iff.mpr fun h => hsb0 (Nat.eq_of_beq_eq_true h)]
          change acc + (rotW 10 qp lQ10 (Nat.mod slSp lQ10) (Nat.mod (Nat.add baseOff iCur) qp)) <<< (degBits * dCur) = _
          rw [Nat.shiftLeft_eq, hsl_eq, slice_rot_sum_v4 hqp3 hlQ (by omega)]
      rw [hacc_eq, Nat.add_assoc]
      congr 1
      have := Finset.sum_Ico_consecutive
        (f := fun i => if bits.testBit i then 2 ^ (degBits * ((rem0 + slope6 * i) / stride) + 10 * ((baseOff + i) % qp)) else 0)
        hiCur_lt_next.le hnext_le
      exact this

def polyTerm10 (qp degBits shiftK offset rotOff p : ℕ) : ℕ :=
  2 ^ (degBits * axisDeg shiftK offset p + 10 * ((p / 6 + rotOff) % qp))

theorem v4_packAxis10Pre_sound (ht : LogTableOK)
    {spFn : ℕ → ℕ} {tileLen qp lQ10 degBits shiftK stride strideMask offset branch rotOff base bits dLo : ℕ}
    (hqp3 : 3 ≤ qp) (hlQ : lQ10 = 2 ^ (10 * qp) - 1)
    (_hs32 : 32 ≤ shiftK) (hStr : stride = 2 ^ shiftK) (hMask : strideMask = 2 ^ shiftK - 1)
    (hbr : branch = 1 ∨ branch = 5) (hlen2048 : tileLen ≤ 2048) (hbits : bits < 2 ^ tileLen)
    (hp0_ge : 65536 ≤ 6 * base + branch) (hp0_le : 6 * base + branch ≤ upper)
    (hslope : 6 * (logScale / (6 * base + branch)) ≤ 2 ^ shiftK)
    (hdLo : dLo ≤ ((scaledLog (6 * base + branch)).1 - curvErr) / 2 ^ shiftK - offset)
    (hsp : ∀ y < 2 ^ tileLen, spFn y = slotSum 10 tileLen (fun j => if y.testBit j then 1 else 0))
    (hAx : ∀ i < tileLen, bits.testBit i = true →
      let p0 := 6 * base + branch
      let anchor' := (scaledLog p0).1 - curvErr
      axisDeg shiftK offset (6 * (base + i) + branch) =
        (anchor' / 2 ^ shiftK - offset) +
          ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * i) / 2 ^ shiftK))
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α)
    (hk : ∀ d p, (p = 0 ∨ dLo ≤ d) →
      p * 2 ^ (degBits * d) =
        (∑ i ∈ Finset.range tileLen, if bits.testBit i then polyTerm10 qp degBits shiftK offset rotOff (6 * (base + i) + branch) else 0) →
      P (k d p)) :
    P (v4_packAxis10Pre spFn tileLen qp lQ10 degBits shiftK stride strideMask offset branch rotOff base bits k) := by
  unfold v4_packAxis10Pre
  by_cases hb0 : bits = 0
  · subst hb0; rw [show Nat.beq 0 0 = true from rfl]; exact hk 0 0 (Or.inl rfl) (by simp)
  · rw [show Nat.beq bits 0 = false from Bool.eq_false_iff.mpr fun h => hb0 (Nat.eq_of_beq_eq_true h)]
    dsimp only; simp only [forceNat_eq]
    set p0 := 6 * base + branch
    set anchor' := (scaledLog p0).1 - curvErr
    set rem0 := anchor' % stride
    set slope6 := 6 * (logScale / p0)
    have hstr_pos : 0 < stride := hStr ▸ Nat.two_pow_pos shiftK
    have hrem_lt : rem0 < stride := Nat.mod_lt _ hstr_pos
    have hsl_pos : 0 < slope6 := by
      dsimp only [slope6]
      have hdiv : 1 ≤ logScale / p0 := (Nat.le_div_iff_mul_le (by omega)).mpr (by unfold logScale upper lastBlock knotStep at *; omega)
      omega
    have hsl_le : slope6 ≤ stride := hStr ▸ hslope
    have hfl : fastLogLo p0 = (scaledLog p0).1 := fastLogLo_eq ht p0
    have hshr : Nat.shiftRight anchor' shiftK = anchor' / 2 ^ shiftK := Nat.shiftRight_eq_div_pow anchor' shiftK
    have hland : Nat.land anchor' strideMask = rem0 := by
      rw [hMask]; change anchor' &&& (2 ^ shiftK - 1) = anchor' % stride
      rw [Nat.and_two_pow_sub_one_eq_mod, hStr]
    have hmaxD : Nat.add (Nat.shiftRight (Nat.add rem0 (Nat.mul slope6 tileLen)) shiftK) 1 =
        (rem0 + slope6 * tileLen) / stride + 1 := by
      change (rem0 + slope6 * tileLen) >>> shiftK + 1 = _
      rw [Nat.shiftRight_eq_div_pow, hStr]
    have hsp0 : spFn bits = slotSum 10 (tileLen - 0) (fun j => if bits.testBit (0 + j) then 1 else 0) := by
      simpa only [Nat.sub_zero, Nat.zero_add] using hsp bits hbits
    have hloop := v4_sliceLoop10Pre_sound (degBits := degBits) (baseOff := base + rotOff) (bits := bits) hqp3 hlQ hstr_pos hrem_lt hsl_pos hsl_le hlen2048
      ((rem0 + slope6 * tileLen) / stride + 1) 0 0 (spFn bits) 0 (Nat.zero_le _) hsp0
      (fun _ => by omega) (Or.inl rfl)
      (fun i hi => by
        have hle : rem0 + slope6 * i ≤ rem0 + slope6 * tileLen :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hi.le) _
        have := Nat.div_le_div_right (c := stride) hle
        omega)
    change P (k (Nat.sub (Nat.shiftRight (Nat.sub (fastLogLo p0) curvErr) shiftK) offset)
      (v4_sliceLoop10Pre qp lQ10 degBits stride (base + rotOff)
        (Nat.land (Nat.sub (fastLogLo p0) curvErr) strideMask) slope6 tileLen
        (Nat.add (Nat.shiftRight (Nat.add (Nat.land (Nat.sub (fastLogLo p0) curvErr) strideMask) (Nat.mul slope6 tileLen)) shiftK) 1)
        0 0 (spFn bits) 0))
    rw [show Nat.sub (fastLogLo p0) curvErr = anchor' from hfl ▸ rfl, hshr, hland, hmaxD, hloop, Nat.zero_add]
    refine hk (anchor' / 2 ^ shiftK - offset) _ (Or.inr hdLo) ?_
    rw [Finset.sum_mul]
    rw [show Finset.Ico 0 tileLen = Finset.range tileLen from Nat.Ico_zero_eq_range tileLen]
    apply Finset.sum_congr rfl; intro i hi
    have hilt := Finset.mem_range.mp hi
    by_cases hbit : bits.testBit i = true
    · rw [ite_eq_left hbit, ite_eq_left hbit]
      unfold polyTerm10
      rw [hAx i hilt hbit, ← pow_add]
      have hdiv6 : (6 * (base + i) + branch) / 6 = base + i := by rcases hbr with rfl | rfl <;> omega
      rw [hdiv6, show base + i + rotOff = base + rotOff + i by omega, hStr]
      apply congrArg (2 ^ ·)
      dsimp only [rem0, slope6]; rw [hStr]; ring
    · rw [ite_eq_right hbit, ite_eq_right hbit, Nat.zero_mul]

theorem mergePolyB_sound_lo {degBits dL pL dR pR dLo : ℕ}
    (hL : pL = 0 ∨ dLo ≤ dL) (hR : pR = 0 ∨ dLo ≤ dR)
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α)
    (hk : ∀ d p, (p = 0 ∨ dLo ≤ d) → p * 2 ^ (degBits * d) = pL * 2 ^ (degBits * dL) + pR * 2 ^ (degBits * dR) → P (k d p)) :
    P (mergePolyB degBits dL pL dR pR k) := by
  unfold mergePolyB
  by_cases hpL : pL = 0
  · subst hpL; rw [show Nat.beq 0 0 = true from rfl]; exact hk dR pR hR (by simp)
  · rw [show Nat.beq pL 0 = false from Bool.eq_false_iff.mpr fun h => hpL (Nat.eq_of_beq_eq_true h)]
    have hdL : dLo ≤ dL := hL.resolve_left hpL
    by_cases hpR : pR = 0
    · subst hpR; rw [show Nat.beq 0 0 = true from rfl]; exact hk dL pL (Or.inr hdL) (by simp)
    · rw [show Nat.beq pR 0 = false from Bool.eq_false_iff.mpr fun h => hpR (Nat.eq_of_beq_eq_true h)]
      have hdR : dLo ≤ dR := hR.resolve_left hpR
      by_cases hle : dL ≤ dR
      · rw [show Nat.ble dL dR = true from Nat.ble_eq.mpr hle]
        apply hk dL _ (Or.inr hdL)
        change (pL + pR <<< (degBits * (dR - dL))) * 2 ^ (degBits * dL) = _
        rw [Nat.shiftLeft_eq, Nat.add_mul, mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hle]
      · rw [show Nat.ble dL dR = false from Bool.eq_false_iff.mpr fun h => hle (Nat.ble_eq.mp h)]
        apply hk dR _ (Or.inr hdR)
        change (pR + pL <<< (degBits * (dL - dR))) * 2 ^ (degBits * dR) = _
        rw [Nat.shiftLeft_eq, Nat.add_mul, mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.add_comm]

theorem scaledLog_mono_sub_one {p0 p : ℕ} (hp0 : 0 < p0) (hle : p0 ≤ p) (hpu : p ≤ upper) :
    (scaledLog p0).1 ≤ (scaledLog p).1 + syRoundErr := by
  have h1 := scaledLogSound hp0
  have h2 := scaledLogSound (hp0.trans_le hle)
  have hgap := scaledLog_gap hpu
  have hlog : Real.log (p0 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hle)
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
  have hg : ((scaledLog p).2 : ℝ) ≤ ((scaledLog p).1 : ℝ) + (syRoundErr : ℝ) := by exact_mod_cast hgap
  have hR : ((scaledLog p0).1 : ℝ) ≤ ((scaledLog p).1 : ℝ) + (syRoundErr : ℝ) := by linarith [h1.1, h2.2, hmul, hg]
  exact_mod_cast hR

theorem origin_ge_dLo {shiftK offset pMin p0 : ℕ}
    (hs32 : 32 ≤ shiftK) (hpMin : 65536 ≤ pMin) (hle : pMin ≤ p0) (hpu : p0 ≤ upper) :
    ((scaledLog pMin).1 - curvErr) / 2 ^ shiftK - offset - 1 ≤
      ((scaledLog p0).1 - curvErr) / 2 ^ shiftK - offset := by
  have hm := scaledLog_mono_sub_one (by omega) hle hpu
  have hpow : syRoundErr < 2 ^ shiftK :=
    (by decide : syRoundErr < 2 ^ 32).trans_le (Nat.pow_le_pow_right (by decide) hs32)
  have hsub : (scaledLog pMin).1 - curvErr ≤ ((scaledLog p0).1 - curvErr) + 2 ^ shiftK := by omega
  have hdiv := Nat.div_le_div_right (c := 2 ^ shiftK) hsub
  rw [Nat.add_div_right _ (Nat.two_pow_pos shiftK)] at hdiv
  omega

theorem v4_buildHiPre_sound (ht : LogTableOK)
    {spFn : ℕ → ℕ} {tileLog tileLen qp lQ10 degBits shiftK stride strideMask offset branch rotOff pMin : ℕ}
    (htLen : tileLen = 2 ^ tileLog) (ht2048 : tileLen ≤ 2048)
    (hqp3 : 3 ≤ qp) (hlQ : lQ10 = 2 ^ (10 * qp) - 1)
    (hs32 : 32 ≤ shiftK) (hStr : stride = 2 ^ shiftK) (hMask : strideMask = 2 ^ shiftK - 1)
    (hbr : branch = 1 ∨ branch = 5) (hpMin : 65536 ≤ pMin)
    (hslope : 6 * (logScale / pMin) ≤ 2 ^ shiftK)
    (hsp : ∀ y < 2 ^ tileLen, spFn y = slotSum 10 tileLen (fun j => if y.testBit j then 1 else 0)) (d : ℕ) :
    ∀ (base w : ℕ), tileLen ∣ base → pMin ≤ 6 * base + branch → 6 * (base + 2 ^ (tileLog + d)) + branch ≤ upper →
      (∀ j, 2 ^ (tileLog + d) ≤ j → w.testBit j = false) →
      (∀ kOff < 2 ^ (tileLog + d), tileLen ∣ kOff → ∀ i < tileLen,
        let b := base + kOff; let p0 := 6 * b + branch; let anchor' := (scaledLog p0).1 - curvErr
        axisDeg shiftK offset (6 * (b + i) + branch) =
          (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * i) / 2 ^ shiftK)) →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α),
        (∀ d' p', (p' = 0 ∨ ((scaledLog pMin).1 - curvErr) / 2 ^ shiftK - offset - 1 ≤ d') →
          p' * 2 ^ (degBits * d') =
            (∑ i ∈ Finset.range (2 ^ (tileLog + d)), if w.testBit i then polyTerm10 qp degBits shiftK offset rotOff (6 * (base + i) + branch) else 0) →
          P (k d' p')) →
        P (v4_buildHiPre spFn tileLog tileLen qp lQ10 degBits shiftK stride strideMask offset branch rotOff d base w k) := by
  induction d with
  | zero =>
    intro base w hdiv hge hle hw hAx α P k hk
    change P (v4_packAxis10Pre spFn tileLen qp lQ10 degBits shiftK stride strideMask offset branch rotOff base w k)
    have hpow0 : 2 ^ (tileLog + 0) = tileLen := by rw [Nat.add_zero, htLen]
    have hw_lt : w < 2 ^ tileLen := by
      apply Nat.lt_pow_two_of_testBit; intro j hj; exact hw j (hpow0.symm ▸ hj)
    have hdLo := origin_ge_dLo (offset := offset) hs32 hpMin hge (by omega)
    have hAx0 := hAx 0 (by rw [hpow0, htLen]; exact Nat.two_pow_pos _) (dvd_zero _)
    simp only [Nat.add_zero] at hAx0
    have hslope0 : 6 * (logScale / (6 * base + branch)) ≤ 2 ^ shiftK :=
      (Nat.mul_le_mul_left 6 (Nat.div_le_div_left hge (by omega))).trans hslope
    refine v4_packAxis10Pre_sound ht hqp3 hlQ hs32 hStr hMask hbr ht2048 hw_lt
      (by omega) (by omega) hslope0 hdLo hsp (fun i hi _ => hAx0 i hi) P k ?_
    intro d' p' hlo hp'
    exact hk d' p' hlo (by rwa [hpow0])
  | succ d ih =>
    intro base w hdiv hge hle hw hAx α P k hk
    change P (Bool.rec
      (let half := Nat.shiftLeft 1 (Nat.add tileLog d)
       let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
       let hi := Nat.shiftRight w half
       brk (v4_buildHiPre spFn tileLog tileLen qp lQ10 degBits shiftK stride strideMask offset branch rotOff d base lo fun dL pL =>
         brk (v4_buildHiPre spFn tileLog tileLen qp lQ10 degBits shiftK stride strideMask offset branch rotOff d (Nat.add base half) hi fun dR pR =>
           mergePolyB degBits dL pL dR pR k)))
      (k 0 0) (Nat.beq w 0))
    by_cases hw0 : w = 0
    · subst hw0; rw [show Nat.beq 0 0 = true from rfl]; exact hk 0 0 (Or.inl rfl) (by simp)
    · rw [show Nat.beq w 0 = false from Bool.eq_false_iff.mpr fun h => hw0 (Nat.eq_of_beq_eq_true h)]
      dsimp only; simp only [brk_eq, shiftLeft_one_eq]
      set half := 2 ^ (tileLog + d)
      have hpow : 2 ^ (tileLog + (d + 1)) = half + half := by
        dsimp only [half]; rw [show tileLog + (d + 1) = (tileLog + d) + 1 by omega, pow_succ]; ring
      rw [hpow] at hle
      have hdiv_half : tileLen ∣ half := by
        dsimp only [half]; rw [htLen, pow_add]; exact dvd_mul_right (2 ^ tileLog) (2 ^ d)
      have hlo_hi : ∀ j, half ≤ j → (Nat.land w (Nat.sub (2 ^ half) 1)).testBit j = false := by
        intro j hj; change (w &&& (2 ^ half - 1)).testBit j = false
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega), Bool.and_false]
      have hlo_bit : ∀ j < half, (Nat.land w (Nat.sub (2 ^ half) 1)).testBit j = w.testBit j := by
        intro j hj; change (w &&& (2 ^ half - 1)).testBit j = _
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
      have hhi_hi : ∀ j, half ≤ j → (Nat.shiftRight w half).testBit j = false := by
        intro j hj; change (w >>> half).testBit j = false; rw [Nat.testBit_shiftRight]; exact hw (half + j) (by omega)
      have hhi_bit : ∀ j < half, (Nat.shiftRight w half).testBit j = w.testBit (half + j) :=
        fun j _ => by change (w >>> half).testBit j = _; exact Nat.testBit_shiftRight w
      have hle_L : 6 * (base + half) + branch ≤ upper :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_left (Nat.le_add_right half half) base)) branch).trans hle
      have hge_R : pMin ≤ 6 * (base + half) + branch :=
        hge.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_add_right base half)) branch)
      have hle_R : 6 * (base + half + half) + branch ≤ upper := by rwa [Nat.add_assoc]
      refine ih base _ hdiv hge hle_L hlo_hi (fun kOff hkOff hkd i hi => hAx kOff (by rw [hpow]; omega) hkd i hi) P _ fun dL pL hlL hpL => ?_
      refine ih (base + half) _ (dvd_add hdiv hdiv_half) hge_R hle_R hhi_hi
        (fun kOff hkOff hkd i hi => by have := hAx (half + kOff) (by rw [hpow]; omega) (dvd_add hdiv_half hkd) i hi; rwa [← Nat.add_assoc] at this)
        P _ fun dR pR hlR hpR => ?_
      refine mergePolyB_sound_lo hlL hlR P k fun dAll pAll hlAll hpAll => hk dAll pAll hlAll ?_
      rw [hpAll, hpL, hpR, hpow, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro i hi; rw [hlo_bit i (Finset.mem_range.mp hi)]
      · apply Finset.sum_congr rfl; intro i hi; rw [hhi_bit i (Finset.mem_range.mp hi), Nat.add_assoc]

theorem colExtract_eq {degBits qp N maskLog r : ℕ} {cnt : ℕ → ℕ → ℕ}
    (hqp10 : 10 * qp ≤ degBits) (hr : r < qp) (hN : N ≤ 2 ^ maskLog)
    (hcnt : ∀ d < N, ∀ u < qp, cnt d u < 2 ^ 10) :
    let aVec := slotSum degBits N (fun d => slotSum 10 qp (fun u => cnt d u))
    let mask10 := repK maskLog 1023 degBits
    Nat.land (Nat.shiftRight aVec (Nat.mul 10 r)) mask10 = slotSum degBits N (fun d => cnt d r) := by
  dsimp only
  have hdPos : 0 < degBits := by omega
  have hrow_lt : ∀ d < N, slotSum 10 qp (fun u => cnt d u) < 2 ^ degBits := fun d hd =>
    (slotSum_lt (hcnt d hd)).trans_le (Nat.pow_le_pow_right (by decide) hqp10)
  have hcnt_ltD : ∀ d < N, cnt d r < 2 ^ degBits := fun d hd =>
    (hcnt d hd r hr).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hm_eq : repK maskLog 1023 degBits = slotSum degBits (2 ^ maskLog) (fun _ => 2 ^ 10 - 1) := by
    simpa only [show Nat.sub (Nat.shiftLeft 1 10) 1 = 1023 from rfl] using
      (sy_repK_mask_eq_slotSum (w := 10) (W := degBits) (c := maskLog) hdPos (by omega))
  have hm10_lt : 2 ^ 10 - 1 < 2 ^ degBits := by
    have : 2 ^ 10 ≤ 2 ^ degBits := Nat.pow_le_pow_right (by decide) (by omega); omega
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  change ((slotSum degBits N (fun d => slotSum 10 qp (fun u => cnt d u)) >>> (10 * r)) &&&
    repK maskLog 1023 degBits).testBit i = true ↔ _
  rw [hm_eq, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    slotSum_testBit hdPos hrow_lt,
    slotSum_testBit hdPos (fun _ _ => hm10_lt),
    slotSum_testBit hdPos hcnt_ltD]
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  set d := i / degBits; set b := i % degBits
  have hidb : i = degBits * d + b := (Nat.div_add_mod i degBits).symm
  constructor
  · rintro ⟨⟨hd', hb⟩, ⟨_, hb10⟩⟩
    have hltD : 10 * r + b < degBits := by omega
    have hdiv : (10 * r + i) / degBits = d := by
      have : 10 * r + i = degBits * d + (10 * r + b) := by rw [hidb]; ring
      conv_lhs => rw [this]; rw [Nat.mul_add_div hdPos, Nat.div_eq_of_lt hltD, Nat.add_zero]
    have hmod : (10 * r + i) % degBits = 10 * r + b := by
      have : 10 * r + i = degBits * d + (10 * r + b) := by rw [hidb]; ring
      conv_lhs => rw [this]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltD]
    rw [hdiv] at hd'
    rw [hdiv, hmod] at hb
    rw [slotSum_testBit (by decide : 0 < 10) (hcnt d hd')] at hb
    rw [Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt hb10, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hb10] at hb
    exact ⟨hd', hb.2⟩
  · rintro ⟨hdN, hb⟩
    have hb10 : b < 10 := by
      by_contra! hge
      have := Nat.testBit_lt_two_pow ((hcnt d hdN r hr).trans_le (Nat.pow_le_pow_right (by decide) hge))
      rw [this] at hb; exact Bool.false_ne_true hb
    have hltD : 10 * r + b < degBits := by omega
    have hdiv : (10 * r + i) / degBits = d := by
      have : 10 * r + i = degBits * d + (10 * r + b) := by rw [hidb]; ring
      conv_lhs => rw [this]; rw [Nat.mul_add_div hdPos, Nat.div_eq_of_lt hltD, Nat.add_zero]
    have hmod : (10 * r + i) % degBits = 10 * r + b := by
      have : 10 * r + i = degBits * d + (10 * r + b) := by rw [hidb]; ring
      conv_lhs => rw [this]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltD]
    refine ⟨⟨by rw [hdiv]; exact hdN, ?_⟩, ⟨hdN.trans_le hN, hb10⟩⟩
    rw [hdiv, hmod, slotSum_testBit (by decide : 0 < 10) (hcnt d hdN)]
    rw [Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt hb10, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hb10]
    exact ⟨hr, hb⟩

theorem scatterBranchGo_eq {q qp degBits cBitTbl branch N maskLog : ℕ} {cnt : ℕ → ℕ → ℕ}
    (hqp10 : 10 * qp ≤ degBits) (hN : N ≤ 2 ^ maskLog)
    (hcnt : ∀ d < N, ∀ u < qp, cnt d u < 2 ^ 10) :
    let aVec := slotSum degBits N (fun d => slotSum 10 qp (fun u => cnt d u))
    let mask10 := repK maskLog 1023 degBits
    ∀ m ≤ qp, ∀ acc,
      scatterBranchGo q degBits cBitTbl branch mask10 aVec m acc =
        acc + ∑ d ∈ Finset.range N,
          (∑ r ∈ Finset.range m,
            if ((6 * r + branch) % q).Coprime q then
              cnt d r * 2 ^ (cBitOf cBitTbl ((6 * r + branch) % q))
            else 0) * 2 ^ (degBits * d) := by
  dsimp only
  set aVec := slotSum degBits N (fun d => slotSum 10 qp (fun u => cnt d u))
  set mask10 := repK maskLog 1023 degBits
  intro m
  induction m with
  | zero => intro _ acc; simp [scatterBranchGo]
  | succ m ih =>
    intro hm acc
    change Bool.rec (motive := fun _ => ℕ)
      (scatterBranchGo q degBits cBitTbl branch mask10 aVec m acc)
      (scatterBranchGo q degBits cBitTbl branch mask10 aVec m
        (Nat.add acc (Nat.shiftLeft (Nat.land (Nat.shiftRight aVec (Nat.mul 10 m)) mask10) (cBitOf cBitTbl ((6 * m + branch) % q)))))
      (Nat.beq (Nat.gcd ((6 * m + branch) % q) q) 1) = _
    by_cases hcop : ((6 * m + branch) % q).Coprime q
    · rw [show Nat.beq (Nat.gcd ((6 * m + branch) % q) q) 1 = true from Nat.beq_eq.mpr hcop.gcd_eq_one]
      dsimp only
      rw [ih (by omega)]
      have hcol : Nat.land (Nat.shiftRight aVec (Nat.mul 10 m)) mask10 = slotSum degBits N (fun d => cnt d m) :=
        colExtract_eq hqp10 (by omega) hN hcnt
      change (acc + ((Nat.land (Nat.shiftRight aVec (Nat.mul 10 m)) mask10) <<< cBitOf cBitTbl ((6 * m + branch) % q))) + _ = _
      rw [hcol, Nat.shiftLeft_eq]
      unfold slotSum; rw [Finset.sum_mul, Nat.add_assoc]; congr 1
      rw [Nat.add_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_range_succ, ite_eq_left hcop, Nat.add_mul]; ring
    · rw [show Nat.beq (Nat.gcd ((6 * m + branch) % q) q) 1 = false from
            Bool.eq_false_iff.mpr fun h => hcop (Nat.beq_eq.mp h)]
      dsimp only
      rw [ih (by omega)]
      congr 1; apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_range_succ, ite_eq_right hcop, Nat.add_zero]


theorem sySpecOk_props (ht : LogTableOK) {sp : SYSpec} (h : sySpecOk sp = true) :
    0 < sp.q ∧ sp.q ≤ 105 ∧ sp.phi = sp.q.totient ∧ 0 < sp.phi ∧
    0 < sp.m0 ∧ 0 < sp.m1 ∧ 0 < sp.m2 ∧
    sp.phi = sp.m0 * sp.m1 * sp.m2 ∧
    sp.K = (2 * sp.m0 - 1) * (2 * sp.m1 - 1) * (2 * sp.m2 - 1) ∧ 0 < sp.K ∧
    sp.q ∣ 6 * sp.qp ∧ 3 ≤ sp.qp ∧ 10 * sp.qp ≤ sySlotW * sp.K ∧
    (sp.sh5 = 0 ∨ (6 * sp.sh5 + 1) % sp.q = 5 % sp.q) ∧
    0 < sp.stepDiv ∧ sp.stepDiv ∣ knotStep ∧
    32 ≤ sp.shiftK ∧ sp.shiftK ≤ 39 ∧
    sp.offset = (scaledLog cutoff).1 / 2 ^ sp.shiftK ∧
    5 ≤ sp.hiSh ∧ sp.hiSh ≤ 7 ∧ 27 ≤ sp.shiftK - sp.hiSh ∧
    sp.offset ≤ 2 ^ (24 - sp.hiSh) ∧ sp.dMin + 2 ^ sp.tailDepth ≤ 2 ^ (24 - sp.hiSh) ∧
    sp.h64Phi = simdH64 sp.phi ∧ sp.u64Phi = slotSum 64 sp.phi (fun _ => 1) ∧
    (∀ r < sp.q, r.Coprime sp.q →
      codeOf sp.codeTbl r < sp.K ∧ cBitOf sp.cBitTbl r = sySlotW * codeOf sp.codeTbl r ∧
      codeOf sp.idxTbl r < sp.phi) ∧
    (∀ r1 < sp.q, ∀ r2 < sp.q, r1.Coprime sp.q → r2.Coprime sp.q →
      codeOf sp.codeTbl r1 + codeOf sp.codeTbl r2 < sp.K ∧
      foldIdx3D sp.m0 sp.m1 sp.m2 (codeOf sp.codeTbl r1 + codeOf sp.codeTbl r2) = codeOf sp.idxTbl ((r1 * r2) % sp.q) ∧
      (codeOf sp.idxTbl r1 = codeOf sp.idxTbl r2 → r1 = r2)) := by
  unfold sySpecOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq105⟩, hphi⟩, hphi0⟩, hm0⟩, hm1⟩, hm2⟩, hphiM⟩, hKM⟩,
    hqp⟩, hqp3⟩, hqp10⟩, hsh5⟩, hsd0⟩, hsdDvd⟩, hs32⟩, hs38⟩, hoff⟩, hreg⟩, hh64⟩, hu64⟩, hall⟩ := h
  have hq0' : 0 < sp.q := Nat.blt_eq.mp hq0
  have hq105' : sp.q ≤ 105 := Nat.ble_eq.mp hq105
  have hphi' : sp.phi = sp.q.totient := by
    have h0 := Nat.eq_of_beq_eq_true hphi; rwa [totientFast_eq] at h0
  have hphi0' : 0 < sp.phi := Nat.blt_eq.mp hphi0
  have hm0' : 0 < sp.m0 := Nat.blt_eq.mp hm0
  have hm1' : 0 < sp.m1 := Nat.blt_eq.mp hm1
  have hm2' : 0 < sp.m2 := Nat.blt_eq.mp hm2
  have hphiM' : sp.phi = sp.m0 * sp.m1 * sp.m2 := Nat.eq_of_beq_eq_true hphiM
  have hKM' : sp.K = (2 * sp.m0 - 1) * (2 * sp.m1 - 1) * (2 * sp.m2 - 1) := Nat.eq_of_beq_eq_true hKM
  have hK0' : 0 < sp.K := by
    rw [hKM']
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hqp' : sp.q ∣ 6 * sp.qp := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hqp)
  have hqp3' : 3 ≤ sp.qp := Nat.ble_eq.mp hqp3
  have hqp10' : 10 * sp.qp ≤ sySlotW * sp.K := Nat.ble_eq.mp hqp10
  have hsh5' : sp.sh5 = 0 ∨ (6 * sp.sh5 + 1) % sp.q = 5 % sp.q := by
    rcases Bool.or_eq_true_iff.mp hsh5 with h0 | h5
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
    · exact Or.inr (Nat.eq_of_beq_eq_true h5)
  have hsd0' : 0 < sp.stepDiv := Nat.blt_eq.mp hsd0
  have hsdDvd' : sp.stepDiv ∣ knotStep := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hsdDvd)
  have hs32' : 32 ≤ sp.shiftK := Nat.ble_eq.mp hs32
  have hs38' : sp.shiftK ≤ 39 := Nat.ble_eq.mp hs38
  have hoff' : sp.offset = (scaledLog cutoff).1 / 2 ^ sp.shiftK := by
    have := Nat.eq_of_beq_eq_true hoff
    change sp.offset = (fastLogLo cutoff) >>> sp.shiftK at this
    rw [fastLogLo_eq ht, Nat.shiftRight_eq_div_pow] at this; exact this
  have hreg' : 5 ≤ sp.hiSh ∧ sp.hiSh ≤ 7 ∧ 27 ≤ sp.shiftK - sp.hiSh ∧
      sp.offset ≤ 2 ^ (24 - sp.hiSh) ∧ sp.dMin + 2 ^ sp.tailDepth ≤ 2 ^ (24 - sp.hiSh) := by
    rcases Bool.or_eq_true_iff.mp hreg with h56 | h7
    · rcases Bool.or_eq_true_iff.mp h56 with h5 | h6
      · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, shiftLeft_one_eq] at h5
        obtain ⟨⟨⟨hh5, hsk⟩, ho⟩, hd⟩ := h5
        rw [hh5, hsk]
        exact ⟨by decide, by decide, by decide, ho, hd⟩
      · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, shiftLeft_one_eq] at h6
        obtain ⟨⟨⟨hh6, hsk⟩, ho⟩, hd⟩ := h6
        rw [hh6, hsk]
        exact ⟨by decide, by decide, by decide, ho, hd⟩
    · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, shiftLeft_one_eq] at h7
      obtain ⟨⟨⟨hh7, hsk⟩, ho⟩, hd⟩ := h7
      rw [hh7]
      exact ⟨by decide, by decide, by omega, ho, hd⟩
  have hh64' : sp.h64Phi = simdH64 sp.phi := Nat.eq_of_beq_eq_true hh64
  have hu64' : sp.u64Phi = slotSum 64 sp.phi (fun _ => 1) := by
    have h0 := Nat.eq_of_beq_eq_true hu64; rwa [slotSumPure_eq] at h0
  have hall' := List.all_eq_true.mp hall
  have h1 : ∀ r < sp.q, r.Coprime sp.q →
      codeOf sp.codeTbl r < sp.K ∧ cBitOf sp.cBitTbl r = sySlotW * codeOf sp.codeTbl r ∧
      codeOf sp.idxTbl r < sp.phi := by
    intro r hr hcop
    have hr1 := hall' r (List.mem_range.mpr hr)
    have hbg : Nat.beq (Nat.gcd r sp.q) 1 = true := Nat.beq_eq.mpr hcop.gcd_eq_one
    rw [hbg, ite_eq_left rfl] at hr1
    simp only [Bool.and_eq_true] at hr1
    exact ⟨Nat.blt_eq.mp hr1.1.1.1, Nat.eq_of_beq_eq_true hr1.1.1.2, Nat.blt_eq.mp hr1.1.2⟩
  have h2 : ∀ r1 < sp.q, ∀ r2 < sp.q, r1.Coprime sp.q → r2.Coprime sp.q →
      codeOf sp.codeTbl r1 + codeOf sp.codeTbl r2 < sp.K ∧
      foldIdx3D sp.m0 sp.m1 sp.m2 (codeOf sp.codeTbl r1 + codeOf sp.codeTbl r2) = codeOf sp.idxTbl ((r1 * r2) % sp.q) ∧
      (codeOf sp.idxTbl r1 = codeOf sp.idxTbl r2 → r1 = r2) := by
    intro r1 hr1 r2 hr2 hc1 hc2
    have h1' := hall' r1 (List.mem_range.mpr hr1)
    have hbg1 : Nat.beq (Nat.gcd r1 sp.q) 1 = true := Nat.beq_eq.mpr hc1.gcd_eq_one
    rw [hbg1, ite_eq_left rfl] at h1'
    simp only [Bool.and_eq_true] at h1'
    have h2' := List.all_eq_true.mp h1'.2 r2 (List.mem_range.mpr hr2)
    have hbg2 : Nat.beq (Nat.gcd r2 sp.q) 1 = true := Nat.beq_eq.mpr hc2.gcd_eq_one
    rw [hbg2, ite_eq_left rfl] at h2'
    simp only [Bool.and_eq_true] at h2'
    refine ⟨Nat.blt_eq.mp h2'.1.1, Nat.eq_of_beq_eq_true h2'.1.2, fun heq => ?_⟩
    rcases Bool.or_eq_true_iff.mp h2'.2 with hEq | hNe
    · exact Nat.eq_of_beq_eq_true hEq
    · exfalso
      have : Nat.beq (codeOf sp.idxTbl r1) (codeOf sp.idxTbl r2) = true := Nat.beq_eq.mpr heq
      rw [this] at hNe; cases hNe
  exact ⟨hq0', hq105', hphi', hphi0', hm0', hm1', hm2', hphiM', hKM', hK0',
    hqp', hqp3', hqp10', hsh5', hsd0', hsdDvd', hs32', hs38', hoff',
    hreg'.1, hreg'.2.1, hreg'.2.2.1, hreg'.2.2.2.1, hreg'.2.2.2.2, hh64', hu64', h1, h2⟩

def basePoly (B n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * B ^ i

theorem basePoly_lt {B n : ℕ} {f : ℕ → ℕ} (hB : 0 < B) (hf : ∀ i < n, f i < B) :
    basePoly B n f < B ^ n := by
  induction n with
  | zero => simp [basePoly]
  | succ n ih =>
    unfold basePoly at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f n ≤ B - 1 := Nat.le_sub_one_of_lt (hf n (Nat.lt_succ_self n))
    have h3 : f n * B ^ n ≤ (B - 1) * B ^ n := Nat.mul_le_mul_right _ h2
    have h4 : (B - 1) * B ^ n + B ^ n = B ^ (n + 1) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hB), pow_succ, Nat.mul_comm]
    omega

theorem basePoly_add_split (B n m : ℕ) (f : ℕ → ℕ) :
    basePoly B (n + m) f = basePoly B n f + basePoly B m (fun i => f (n + i)) * B ^ n := by
  unfold basePoly
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [Nat.mul_assoc, ← pow_add, Nat.add_comm i n]

theorem basePoly_mod_div {B n m : ℕ} {f : ℕ → ℕ} (hB : 0 < B) (hf : ∀ i < n, f i < B) :
    basePoly B (n + m) f % B ^ n = basePoly B n f ∧
    basePoly B (n + m) f / B ^ n = basePoly B m (fun i => f (n + i)) := by
  have hlt : basePoly B n f < B ^ n := basePoly_lt hB hf
  have hpos : 0 < B ^ n := Nat.pow_pos hB
  rw [basePoly_add_split]
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem slotSum_eq_basePoly (w n : ℕ) (f : ℕ → ℕ) :
    slotSum w n f = basePoly (2 ^ w) n f := by
  unfold slotSum basePoly
  apply Finset.sum_congr rfl; intro i _; rw [pow_mul]

theorem slotSum_split {w n m : ℕ} {f : ℕ → ℕ} :
    slotSum w (n + m) f = slotSum w n f + slotSum w m (fun i => f (n + i)) * 2 ^ (w * n) := by
  rw [slotSum_eq_basePoly, slotSum_eq_basePoly, slotSum_eq_basePoly, basePoly_add_split, pow_mul]

theorem pow_mod_sub_one_sq {B : ℕ} (hB : 2 ≤ B) (D : ℕ) :
    B ^ D ≡ 1 + D * (B - 1) [MOD (B - 1) ^ 2] := by
  induction D with
  | zero => simp [Nat.ModEq]
  | succ D ih =>
    have hB1 : B = 1 + (B - 1) := by omega
    have hmul : B ^ (D + 1) ≡ (1 + D * (B - 1)) * (1 + (B - 1)) [MOD (B - 1) ^ 2] := by
      rw [pow_succ B D]
      exact ih.mul (by rw [← hB1])
    have hexp : (1 + D * (B - 1)) * (1 + (B - 1)) = 1 + (D + 1) * (B - 1) + (B - 1) ^ 2 * D := by ring
    refine hmul.trans ?_
    rw [hexp]; change (1 + (D + 1) * (B - 1) + (B - 1) ^ 2 * D) % (B - 1) ^ 2 = _
    rw [Nat.add_mul_mod_self_left]

theorem basePoly_mod_sub_one_sq {B n : ℕ} (hB : 2 ≤ B) (f : ℕ → ℕ) :
    basePoly B n f ≡ (∑ i ∈ Finset.range n, f i) + (∑ i ∈ Finset.range n, i * f i) * (B - 1) [MOD (B - 1) ^ 2] := by
  unfold basePoly
  have hsum : (∑ i ∈ Finset.range n, f i) + (∑ i ∈ Finset.range n, i * f i) * (B - 1) =
      ∑ i ∈ Finset.range n, f i * (1 + i * (B - 1)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum]
  apply sum_modEq
  intro i _
  exact (Nat.ModEq.refl (f i)).mul (pow_mod_sub_one_sq hB i)

def syDLim : ℕ := 1048577

noncomputable def pairCount (sp : SYSpec) (D c : ℕ) : ℕ :=
  ((primeBox ×ˢ primeBox).filter (fun u =>
    axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
    codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) = c)).card

noncomputable def sliceVal (sp : SYSpec) (D : ℕ) : ℕ :=
  slotSum sySlotW sp.K (fun c => pairCount sp D c)

theorem pairCount_sum_le (sp : SYSpec) (N c : ℕ) :
    (∑ D ∈ Finset.range N, pairCount sp D c) ≤ primeBox.card ^ 2 := by
  unfold pairCount
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range N) (fun D =>
      (primeBox ×ˢ primeBox).filter (fun u =>
        axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
        codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) = c)) := by
    intro d1 _ d2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hne (h1.1.symm.trans h2.1)
  rw [← Finset.card_biUnion hdisj]
  have hsub : (Finset.range N).biUnion (fun D =>
      (primeBox ×ˢ primeBox).filter (fun u =>
        axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
        codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) = c)) ⊆ primeBox ×ˢ primeBox := by
    intro u hu; obtain ⟨_, _, hu'⟩ := Finset.mem_biUnion.mp hu; exact (Finset.mem_filter.mp hu').1
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, sq])

theorem pairCount_weighted_sum_le (sp : SYSpec) (N c : ℕ) :
    (∑ D ∈ Finset.range N, D * pairCount sp D c) ≤ N * primeBox.card ^ 2 := by
  calc
    (∑ D ∈ Finset.range N, D * pairCount sp D c)
      ≤ ∑ D ∈ Finset.range N, N * pairCount sp D c :=
        Finset.sum_le_sum fun D hD => Nat.mul_le_mul_right _ (Finset.mem_range.mp hD).le
    _ = N * ∑ D ∈ Finset.range N, pairCount sp D c := (Finset.mul_sum ..).symm
    _ ≤ N * primeBox.card ^ 2 := Nat.mul_le_mul_left N (pairCount_sum_le sp N c)

theorem pairCount_lt_slot (hcard : primeBox.card ≤ 330000) (sp : SYSpec) (D c : ℕ) :
    pairCount sp D c < 2 ^ sySlotW := by
  have h1 : pairCount sp D c ≤ primeBox.card ^ 2 := by
    unfold pairCount
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, sq])
  have h2 : primeBox.card ^ 2 ≤ 330000 ^ 2 := Nat.pow_le_pow_left hcard 2
  have h3 : 330000 ^ 2 < 2 ^ sySlotW := by decide
  omega

theorem sliceVal_lt_B (hcard : primeBox.card ≤ 330000) (sp : SYSpec) (D : ℕ) :
    sliceVal sp D < 2 ^ (sySlotW * sp.K) :=
  slotSum_lt (fun c _ => pairCount_lt_slot hcard sp D c)

theorem coprime_mod_left {a q : ℕ} (h : a.Coprime q) : (a % q).Coprime q := by
  rw [Nat.Coprime, ← Nat.gcd_rec]; exact h.symm

theorem poly_sq_eq (ht : LogTableOK) {sp : SYSpec} (hsp : sySpecOk sp = true) :
    let degBits := sySlotW * sp.K
    let poly := ∑ p ∈ primeBox, polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl p
    poly * poly = basePoly (2 ^ degBits) syDLim (sliceVal sp) := by
  obtain ⟨hq0, hq105, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs32, hs38, hoff, -, -, -, -, -, -, -, hc1, hc2⟩ := sySpecOk_props ht hsp
  dsimp only
  set degBits := sySlotW * sp.K
  set B := 2 ^ degBits
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ u ∈ primeBox ×ˢ primeBox,
      polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl u.1 *
      polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl u.2 =
      2 ^ (sySlotW * (codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q))) *
      B ^ (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) := by
    intro u hu
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hu
    have hcop1 : (u.1 % sp.q).Coprime sp.q := coprime_mod_left (primeBox_coprime105 hp1 hq0 hq105)
    have hcop2 : (u.2 % sp.q).Coprime sp.q := coprime_mod_left (primeBox_coprime105 hp2 hq0 hq105)
    have hb1 := (hc1 (u.1 % sp.q) (Nat.mod_lt _ hq0) hcop1).2.1
    have hb2 := (hc1 (u.2 % sp.q) (Nat.mod_lt _ hq0) hcop2).2.1
    unfold polyTerm
    rw [hb1, hb2, ← pow_add, show B ^ (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) =
      2 ^ (degBits * (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2)) by
        dsimp only [B]; rw [← pow_mul], ← pow_add]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm]
  have hmapsD : ∀ u ∈ primeBox ×ˢ primeBox,
      axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 ∈ Finset.range syDLim := by
    intro u hu
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hu
    have d1 := axisDeg_le_max hs32 hs38 hoff hp1
    have d2 := axisDeg_le_max hs32 hs38 hoff hp2
    exact Finset.mem_range.mpr (by unfold syDLim; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmapsD]
  unfold basePoly sliceVal slotSum
  apply Finset.sum_congr rfl; intro D _
  rw [Finset.sum_mul]
  have hmapsC : ∀ u ∈ (primeBox ×ˢ primeBox).filter (fun u => axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D),
      codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) ∈ Finset.range sp.K := by
    intro u hu
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
    have hcop1 : (u.1 % sp.q).Coprime sp.q := coprime_mod_left (primeBox_coprime105 hp1 hq0 hq105)
    have hcop2 : (u.2 % sp.q).Coprime sp.q := coprime_mod_left (primeBox_coprime105 hp2 hq0 hq105)
    exact Finset.mem_range.mpr (hc2 _ (Nat.mod_lt _ hq0) _ (Nat.mod_lt _ hq0) hcop1 hcop2).1
  rw [← Finset.sum_fiberwise_of_maps_to hmapsC]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.filter_filter]
  have hconst : ∀ u ∈ (primeBox ×ˢ primeBox).filter (fun u =>
        axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
        codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) = c),
      2 ^ (sySlotW * (codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q))) *
      B ^ (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) =
      2 ^ (sySlotW * c) * B ^ D := by
    intro u hu
    obtain ⟨hD, hC⟩ := (Finset.mem_filter.mp hu).2
    rw [hD, hC]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  unfold pairCount; ring

theorem slotSum_sum_range (w K N : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ D ∈ Finset.range N, slotSum w K (f D)) =
      slotSum w K (fun c => ∑ D ∈ Finset.range N, f D c) := by
  induction N with
  | zero => simp [slotSum_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, slotSum_add]
    exact slotSum_congr fun c _ => (Finset.sum_range_succ (fun D => f D c) N).symm

theorem front_mod_sound_at (ht : LogTableOK) (hcard : primeBox.card ≤ 330000)
    {sp : SYSpec} (hsp : sySpecOk sp = true) {dStart : ℕ} (hdStart : dStart ≤ 2 ^ (24 - sp.hiSh)) :
    let degBits := sySlotW * sp.K
    let B := 2 ^ degBits
    let front := basePoly B dStart (sliceVal sp)
    let rem := front % (B - 1) ^ 2
    rem % (B - 1) = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range dStart, pairCount sp D c) ∧
    rem / (B - 1) = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range dStart, D * pairCount sp D c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hK0, -, -, -, -, -, -, -, -, -, hhi5, -, -, -, -, -, -, -, -⟩ := sySpecOk_props ht hsp
  dsimp only
  set degBits := sySlotW * sp.K
  set B := 2 ^ degBits
  have hB2 : 2 ≤ B := by
    have h1 : 1 ≤ degBits := by dsimp only [degBits]; unfold sySlotW; omega
    have : 2 ^ 1 ≤ 2 ^ degBits := Nat.pow_le_pow_right (by decide) h1
    simpa only [pow_one] using this
  have hB1_pos : 0 < B - 1 := by omega
  set C := slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range dStart, pairCount sp D c)
  set E := slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range dStart, D * pairCount sp D c)
  have hC_eq : (∑ D ∈ Finset.range dStart, sliceVal sp D) = C := by
    unfold sliceVal; exact slotSum_sum_range sySlotW sp.K dStart (pairCount sp)
  have hE_eq : (∑ D ∈ Finset.range dStart, D * sliceVal sp D) = E := by
    unfold sliceVal
    have h1 : (∑ D ∈ Finset.range dStart, D * slotSum sySlotW sp.K (fun c => pairCount sp D c)) =
        ∑ D ∈ Finset.range dStart, slotSum sySlotW sp.K (fun c => D * pairCount sp D c) := by
      apply Finset.sum_congr rfl; intro D _
      rw [Nat.mul_comm, slotSum_mul]
      exact slotSum_congr fun _ _ => Nat.mul_comm _ _
    rw [h1]; exact slotSum_sum_range sySlotW sp.K dStart (fun D c => D * pairCount sp D c)
  have hC_lt : C < B - 1 := by
    apply slotSum_lt_sub_one hK0; intro c _
    have h1 := pairCount_sum_le sp dStart c
    have h2 : primeBox.card ^ 2 ≤ 330000 ^ 2 := Nat.pow_le_pow_left hcard 2
    have h3 : 330000 ^ 2 < 2 ^ sySlotW - 1 := by decide
    omega
  have hE_lt : E < B - 1 := by
    apply slotSum_lt_sub_one hK0; intro c _
    have h1 := pairCount_weighted_sum_le sp dStart c
    have hpow : 2 ^ (24 - sp.hiSh) ≤ 524288 := by
      have : 24 - sp.hiSh ≤ 19 := by omega
      exact (Nat.pow_le_pow_right (by decide) this).trans (by decide)
    have h2 : dStart ≤ 524288 := hdStart.trans hpow
    have h3 : primeBox.card ^ 2 ≤ 330000 ^ 2 := Nat.pow_le_pow_left hcard 2
    have h4 : dStart * primeBox.card ^ 2 ≤ 524288 * 330000 ^ 2 := Nat.mul_le_mul h2 h3
    have h5 : 524288 * 330000 ^ 2 < 2 ^ sySlotW - 1 := by decide
    omega
  have hCE_lt : C + E * (B - 1) < (B - 1) ^ 2 := by
    have h1 : E ≤ B - 2 := by omega
    have h2 : E * (B - 1) ≤ (B - 2) * (B - 1) := Nat.mul_le_mul_right _ h1
    have h3 : (B - 1) + (B - 2) * (B - 1) = (B - 1) ^ 2 := by
      have h12 : 1 + (B - 2) = B - 1 := by omega
      calc (B - 1) + (B - 2) * (B - 1)
          = 1 * (B - 1) + (B - 2) * (B - 1) := by rw [Nat.one_mul]
        _ = (1 + (B - 2)) * (B - 1) := (Nat.add_mul 1 (B - 2) (B - 1)).symm
        _ = (B - 1) ^ 2 := by rw [h12, sq]
    omega
  have hmod := basePoly_mod_sub_one_sq hB2 (n := dStart) (sliceVal sp)
  rw [hC_eq, hE_eq] at hmod
  have hrem : basePoly B dStart (sliceVal sp) % (B - 1) ^ 2 = C + E * (B - 1) := by
    change basePoly B dStart (sliceVal sp) % (B - 1) ^ 2 = (C + E * (B - 1)) % (B - 1) ^ 2 at hmod
    rw [hmod, Nat.mod_eq_of_lt hCE_lt]
  rw [hrem]
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hC_lt]
  · rw [Nat.add_mul_div_right _ _ hB1_pos, Nat.div_eq_of_lt hC_lt, Nat.zero_add]

theorem foldRow64_eq {m2 : ℕ} {f : ℕ → ℕ} (hm2 : 0 < m2)
    (hf : ∀ j < 2 * m2 - 1, f j < 2 ^ 64) :
    foldRow64 m2 (slotSum 64 (2 * m2 - 1) f) =
      slotSum 64 m2 (fun t => f t + if t + m2 < 2 * m2 - 1 then f (t + m2) else 0) := by
  unfold foldRow64; dsimp only
  rw [two_pow_sub_one_eq]
  have hw : 2 * m2 - 1 = m2 + (m2 - 1) := by omega
  have hsp : slotSum 64 (2 * m2 - 1) f =
      slotSum 64 m2 f + slotSum 64 (m2 - 1) (fun t => f (m2 + t)) * 2 ^ (64 * m2) := by
    rw [hw]; exact slotSum_split
  have hlt : slotSum 64 m2 f < 2 ^ (64 * m2) :=
    slotSum_lt (fun i hi => hf i (by omega))
  have hlo : Nat.land (slotSum 64 (2 * m2 - 1) f) (2 ^ (64 * m2) - 1) = slotSum 64 m2 f := by
    change slotSum 64 (2 * m2 - 1) f &&& (2 ^ (64 * m2) - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hsp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hhi : Nat.shiftRight (slotSum 64 (2 * m2 - 1) f) (64 * m2) =
      slotSum 64 (m2 - 1) (fun t => f (m2 + t)) := by
    change slotSum 64 (2 * m2 - 1) f >>> (64 * m2) = _
    rw [Nat.shiftRight_eq_div_pow, hsp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hhi2 : slotSum 64 (m2 - 1) (fun t => f (m2 + t)) =
      slotSum 64 m2 (fun t => if t + m2 < 2 * m2 - 1 then f (t + m2) else 0) := by
    have hsp_rhs := slotSum_split (w := 64) (n := m2 - 1) (m := 1)
      (f := fun t => if t + m2 < 2 * m2 - 1 then f (t + m2) else 0)
    rw [show m2 - 1 + 1 = m2 by omega] at hsp_rhs
    rw [hsp_rhs]
    have hlast : slotSum 64 1 (fun i => if (m2 - 1 + i) + m2 < 2 * m2 - 1 then f ((m2 - 1 + i) + m2) else 0) = 0 := by
      unfold slotSum; simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero]
      rw [ite_eq_right (by omega : ¬(m2 - 1 + m2 < 2 * m2 - 1)), Nat.zero_mul]
    rw [hlast, Nat.zero_mul, Nat.add_zero]
    exact slotSum_congr fun t ht => by
      rw [ite_eq_left (by omega : t + m2 < 2 * m2 - 1), Nat.add_comm]
  change Nat.land (slotSum 64 (2 * m2 - 1) f) (2 ^ (64 * m2) - 1) +
      Nat.shiftRight (slotSum 64 (2 * m2 - 1) f) (64 * m2) = _
  rw [hlo, hhi, hhi2, slotSum_add]

theorem sum_filter_mod_eq {m2 : ℕ} (hm2 : 0 < m2) (f : ℕ → ℕ) (t : ℕ) (ht : t < m2) :
    (∑ j ∈ (Finset.range (2 * m2 - 1)).filter (fun j => j % m2 = t), f j) =
      f t + if t + m2 < 2 * m2 - 1 then f (t + m2) else 0 := by
  rw [Finset.sum_filter]
  have hw : 2 * m2 - 1 = m2 + (m2 - 1) := by omega
  conv_lhs => rw [hw, Finset.sum_range_add]
  have s1 : (∑ j ∈ Finset.range m2, if j % m2 = t then f j else 0) = f t := by
    rw [Finset.sum_eq_single t]
    · rw [Nat.mod_eq_of_lt ht, ite_eq_left rfl]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      rw [Nat.mod_eq_of_lt hj', ite_eq_right hne]
    · intro hnt; exact absurd (Finset.mem_range.mpr ht) hnt
  have s2 : (∑ j ∈ Finset.range (m2 - 1), if (m2 + j) % m2 = t then f (m2 + j) else 0) =
      if t + m2 < 2 * m2 - 1 then f (t + m2) else 0 := by
    by_cases hlt : t + m2 < 2 * m2 - 1
    · rw [ite_eq_left hlt, Finset.sum_eq_single t]
      · rw [Nat.add_mod_left, Nat.mod_eq_of_lt ht, ite_eq_left rfl, Nat.add_comm]
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j < m2), ite_eq_right hne]
      · intro hnt; exact absurd (Finset.mem_range.mpr (by omega)) hnt
    · rw [ite_eq_right hlt]
      apply Finset.sum_eq_zero; intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j < m2), ite_eq_right (by omega)]
  rw [s1, s2]

theorem foldRow64_slab_eq {m w : ℕ} {f : ℕ → ℕ} (hm : 0 < m) (_hw : 0 < w)
    (hf : ∀ j < (2 * m - 1) * w, f j < 2 ^ 64) :
    foldRow64 (m * w) (slotSum 64 ((2 * m - 1) * w) f) =
      slotSum 64 (m * w) (fun t => f t + if t + m * w < (2 * m - 1) * w then f (t + m * w) else 0) := by
  unfold foldRow64; dsimp only
  rw [two_pow_sub_one_eq]
  have hmw : (2 * m - 1) * w = m * w + (m - 1) * w := by
    rw [← Nat.add_mul]; congr 1; omega
  have hsp : slotSum 64 ((2 * m - 1) * w) f =
      slotSum 64 (m * w) f + slotSum 64 ((m - 1) * w) (fun t => f (m * w + t)) * 2 ^ (64 * (m * w)) := by
    rw [hmw]; exact slotSum_split
  have hlt : slotSum 64 (m * w) f < 2 ^ (64 * (m * w)) :=
    slotSum_lt (fun i hi => hf i (by rw [hmw]; omega))
  have hlo : Nat.land (slotSum 64 ((2 * m - 1) * w) f) (2 ^ (64 * (m * w)) - 1) = slotSum 64 (m * w) f := by
    change slotSum 64 ((2 * m - 1) * w) f &&& (2 ^ (64 * (m * w)) - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hsp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hhi : Nat.shiftRight (slotSum 64 ((2 * m - 1) * w) f) (64 * (m * w)) =
      slotSum 64 ((m - 1) * w) (fun t => f (m * w + t)) := by
    change slotSum 64 ((2 * m - 1) * w) f >>> (64 * (m * w)) = _
    rw [Nat.shiftRight_eq_div_pow, hsp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hhi2 : slotSum 64 ((m - 1) * w) (fun t => f (m * w + t)) =
      slotSum 64 (m * w) (fun t => if t + m * w < (2 * m - 1) * w then f (t + m * w) else 0) := by
    have hsp_rhs := slotSum_split (w := 64) (n := (m - 1) * w) (m := w)
      (f := fun t => if t + m * w < (2 * m - 1) * w then f (t + m * w) else 0)
    have hsum_w : (m - 1) * w + w = m * w := by
      calc (m - 1) * w + w = (m - 1) * w + 1 * w := by rw [Nat.one_mul]
        _ = (m - 1 + 1) * w := (Nat.add_mul _ _ _).symm
        _ = m * w := by rw [Nat.sub_add_cancel hm]
    rw [hsum_w] at hsp_rhs
    rw [hsp_rhs]
    have hlast : slotSum 64 w (fun i => if ((m - 1) * w + i) + m * w < (2 * m - 1) * w then f (((m - 1) * w + i) + m * w) else 0) = 0 := by
      unfold slotSum; apply Finset.sum_eq_zero; intro i _
      dsimp only; rw [ite_eq_right (by rw [hmw]; omega), Nat.zero_mul]
    rw [hlast, Nat.zero_mul, Nat.add_zero]
    exact slotSum_congr fun t ht => by
      rw [ite_eq_left (by rw [hmw]; omega), Nat.add_comm]
  change Nat.land (slotSum 64 ((2 * m - 1) * w) f) (2 ^ (64 * (m * w)) - 1) +
      Nat.shiftRight (slotSum 64 ((2 * m - 1) * w) f) (64 * (m * w)) = _
  rw [hlo, hhi, hhi2, slotSum_add]

theorem sum_filter_mul_range {A B : ℕ} (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) :
    (∑ c ∈ (Finset.range (A * B)).filter P, f c) =
      ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, if P (a * B + b) then f (a * B + b) else 0 := by
  rw [Finset.sum_filter]
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem mapSlabs64_eq {wIn wOut cap : ℕ} {fn : ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hwOut : 0 < wOut) (hcap : cap ≤ 2 ^ 64)
    (hfn : ∀ g : ℕ → ℕ, (∀ r < wIn, g r < cap) →
      fn (slotSum 64 wIn g) = slotSum 64 wOut (F g)) :
    ∀ (k : ℕ) (h : ℕ → ℕ), (∀ i < k * wIn, h i < cap) →
      mapSlabs64 wIn wOut fn k (slotSum 64 (k * wIn) h) =
        slotSum 64 (k * wOut) (fun t => F (fun r => h (t / wOut * wIn + r)) (t % wOut)) := by
  intro k; induction k with
  | zero => intro h _; simp [mapSlabs64, slotSum]
  | succ k ih =>
    intro h hh
    unfold mapSlabs64; dsimp only
    rw [two_pow_sub_one_eq]
    have hspIn : (k + 1) * wIn = wIn + k * wIn := by ring
    have hspOut : (k + 1) * wOut = wOut + k * wOut := by ring
    rw [hspIn, slotSum_split]
    have hlo : slotSum 64 wIn h < 2 ^ (64 * wIn) :=
      slotSum_lt fun r hr => (hh r (by omega)).trans_le hcap
    have hland : Nat.land (slotSum 64 wIn h + slotSum 64 (k * wIn) (fun i => h (wIn + i)) * 2 ^ (64 * wIn))
        (2 ^ (64 * wIn) - 1) = slotSum 64 wIn h := by
      change (_ + _ * 2 ^ (64 * wIn)) &&& (2 ^ (64 * wIn) - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
    have hshr : Nat.shiftRight (slotSum 64 wIn h + slotSum 64 (k * wIn) (fun i => h (wIn + i)) * 2 ^ (64 * wIn))
        (64 * wIn) = slotSum 64 (k * wIn) (fun i => h (wIn + i)) := by
      change (_ + _ * 2 ^ (64 * wIn)) >>> (64 * wIn) = _
      rw [Nat.shiftRight_eq_div_pow, div_add_mul_two_pow hlo]
    change fn (Nat.land _ (2 ^ (64 * wIn) - 1)) +
        (mapSlabs64 wIn wOut fn k (Nat.shiftRight _ (64 * wIn))) <<< (64 * wOut) = _
    rw [hland, hshr, hfn h (fun r hr => hh r (by omega)),
        ih (fun i => h (wIn + i)) (fun i hi => hh (wIn + i) (by omega)),
        Nat.shiftLeft_eq, hspOut, slotSum_split]
    congr 1
    · apply slotSum_congr; intro t ht
      rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.zero_mul]
      have : (fun r => h (0 + r)) = h := funext fun r => by rw [Nat.zero_add]
      rw [this]
    · congr 1; apply slotSum_congr; intro t _
      have hdiv : (wOut + t) / wOut = 1 + t / wOut := by
        rw [Nat.add_comm, Nat.add_div_right t hwOut, Nat.add_comm]
      have hmod : (wOut + t) % wOut = t % wOut := Nat.add_mod_left wOut t
      rw [hdiv, hmod]
      have hfun : (fun r => h (wIn + (t / wOut * wIn + r))) = (fun r => h ((1 + t / wOut) * wIn + r)) := by
        funext r; congr 1; ring
      rw [hfun]

def foldIdx2 (m1 m2 c : ℕ) : ℕ :=
  let w2 := Nat.sub (Nat.mul 2 m2) 1
  Nat.add (Nat.mul (Nat.mod (Nat.div c w2) m1) m2) (Nat.mod (Nat.mod c w2) m2)

theorem foldIdx2_lt {m1 m2 c : ℕ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    foldIdx2 m1 m2 c < m1 * m2 := by
  unfold foldIdx2; dsimp only
  have h1 := Nat.mod_lt (c / (2 * m2 - 1)) hm1
  have h2 := Nat.mod_lt (c % (2 * m2 - 1)) hm2
  have : ((c / (2 * m2 - 1)) % m1 + 1) * m2 ≤ m1 * m2 := Nat.mul_le_mul_right m2 h1
  rw [Nat.add_mul, Nat.one_mul] at this
  change (c / (2 * m2 - 1) % m1) * m2 + (c % (2 * m2 - 1)) % m2 < m1 * m2
  omega

theorem foldIdx2_eq (m1 m2 c : ℕ) :
    foldIdx2 m1 m2 c = (c / (2 * m2 - 1) % m1) * m2 + (c % (2 * m2 - 1)) % m2 := rfl

theorem foldIdx3D_eq (m0 m1 m2 c : ℕ) :
    foldIdx3D m0 m1 m2 c =
      ((c / (2 * m2 - 1) / (2 * m1 - 1) % m0) * m1 + (c / (2 * m2 - 1) % (2 * m1 - 1) % m1)) * m2 +
      (c % (2 * m2 - 1)) % m2 := rfl

theorem fold2D64_sound {m1 m2 : ℕ} {f : ℕ → ℕ}
    (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hf : ∀ c < (2 * m1 - 1) * (2 * m2 - 1), f c < 2 ^ 62) :
    fold2D64 m1 m2 (slotSum 64 ((2 * m1 - 1) * (2 * m2 - 1)) f) =
      slotSum 64 (m1 * m2) (fun t =>
        ∑ c ∈ (Finset.range ((2 * m1 - 1) * (2 * m2 - 1))).filter (fun c => foldIdx2 m1 m2 c = t), f c) := by
  set w2 := 2 * m2 - 1
  have hw2 : 0 < w2 := by omega
  unfold fold2D64
  by_cases hm1_1 : m1 = 1
  · subst hm1_1
    rw [show Nat.beq 1 1 = true from rfl]; dsimp only
    simp only [show 2 * 1 - 1 = 1 by decide, Nat.one_mul] at hf ⊢
    rw [foldRow64_eq hm2 (fun j hj => (hf j hj).trans (by decide))]
    apply slotSum_congr; intro t ht
    rw [← sum_filter_mod_eq hm2 f t ht]
    apply Finset.sum_congr ?_ (fun _ _ => rfl); ext c
    dsimp only [w2]
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]; intro hc
    rw [foldIdx2_eq, Nat.mod_one, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hc]
  · rw [show Nat.beq m1 1 = false from Bool.eq_false_iff.mpr fun h => hm1_1 (Nat.eq_of_beq_eq_true h)]
    dsimp only
    change mapSlabs64 w2 m2 (foldRow64 m2) m1 (foldRow64 (m1 * w2) _) = _
    rw [foldRow64_slab_eq hm1 hw2 (fun j hj => (hf j hj).trans (by decide))]
    let g : ℕ → ℕ := fun t => f t + if t + m1 * w2 < (2 * m1 - 1) * w2 then f (t + m1 * w2) else 0
    have hg_lt : ∀ t < m1 * w2, g t < 2 ^ 63 := by
      intro t ht; dsimp only [g]
      have h1 := hf t (ht.trans_le (Nat.mul_le_mul_right w2 (by omega : m1 ≤ 2 * m1 - 1)))
      split_ifs with hlt
      · have h2 := hf (t + m1 * w2) hlt; omega
      · omega
    rw [mapSlabs64_eq (cap := 2 ^ 63) hm2 (by decide)
      (F := fun row r => row r + if r + m2 < w2 then row (r + m2) else 0)
      (fun row hrow => foldRow64_eq hm2 (fun j hj => (hrow j hj).trans (by decide)))
      m1 g hg_lt]
    apply slotSum_congr; intro t ht
    set s := t / m2; set r := t % m2
    have hs : s < m1 := (Nat.div_lt_iff_lt_mul hm2).mpr ht
    have hr : r < m2 := Nat.mod_lt t hm2
    have htsr : s * m2 + r = t := by dsimp only [s, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod t m2
    rw [← htsr, sum_filter_mul_range]
    have hinner (a : ℕ) (ha : a < 2 * m1 - 1) :
        (∑ b ∈ Finset.range w2, if foldIdx2 m1 m2 (a * w2 + b) = s * m2 + r then f (a * w2 + b) else 0) =
          if a % m1 = s then f (a * w2 + r) + if r + m2 < w2 then f (a * w2 + (r + m2)) else 0 else 0 := by
      have hfi : ∀ b < w2, foldIdx2 m1 m2 (a * w2 + b) = (a % m1) * m2 + b % m2 := by
        intro b hb; rw [foldIdx2_eq]
        rw [show 2 * m2 - 1 = w2 from rfl, Nat.mul_comm a w2, Nat.mul_add_div hw2,
            Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      by_cases has : a % m1 = s
      · rw [ite_eq_left has]
        have heq : (∑ b ∈ Finset.range w2, if foldIdx2 m1 m2 (a * w2 + b) = s * m2 + r then f (a * w2 + b) else 0) =
            ∑ b ∈ Finset.range w2, if b % m2 = r then f (a * w2 + b) else 0 := by
          apply Finset.sum_congr rfl; intro b hb
          have hb' := Finset.mem_range.mp hb
          rw [hfi b hb', has]
          by_cases hbr : b % m2 = r
          · rw [ite_eq_left (by omega), ite_eq_left hbr]
          · rw [ite_eq_right (by omega), ite_eq_right hbr]
        rw [heq, ← Finset.sum_filter, sum_filter_mod_eq hm2 (fun b => f (a * w2 + b)) r hr]
      · rw [ite_eq_right has]
        apply Finset.sum_eq_zero; intro b hb
        have hb' := Finset.mem_range.mp hb
        rw [hfi b hb']
        have hlt1 := Nat.mod_lt b hm2
        have hne : (a % m1) * m2 + b % m2 ≠ s * m2 + r := by
          intro heq
          have h1 : ((a % m1) * m2 + b % m2) / m2 = (s * m2 + r) / m2 := congrArg (· / m2) heq
          rw [Nat.mul_comm (a % m1) m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt hlt1, Nat.add_zero,
              Nat.mul_comm s m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt hr, Nat.add_zero] at h1
          exact has h1
        rw [ite_eq_right hne]
    rw [Finset.sum_congr rfl fun a ha => hinner a (Finset.mem_range.mp ha), ← Finset.sum_filter,
        sum_filter_mod_eq hm1 (fun a => f (a * w2 + r) + if r + m2 < w2 then f (a * w2 + (r + m2)) else 0) s hs]
    have hlt_iff (b : ℕ) (hb : b < w2) : s * w2 + b + m1 * w2 < (2 * m1 - 1) * w2 ↔ s + m1 < 2 * m1 - 1 := by
      have h1 : s * w2 + b + m1 * w2 = (s + m1) * w2 + b := by ring
      rw [h1]; constructor
      · intro h; by_contra hge
        have : (2 * m1 - 1) * w2 ≤ (s + m1) * w2 := Nat.mul_le_mul_right w2 (by omega)
        omega
      · intro h
        have : (s + m1 + 1) * w2 ≤ (2 * m1 - 1) * w2 := Nat.mul_le_mul_right w2 h
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    dsimp only [g]
    have hw2_eq : 2 * m2 - 1 = w2 := rfl
    simp only [hw2_eq]
    have hlt_r := hlt_iff r (by omega)
    have hadd_r : s * w2 + r + m1 * w2 = (s + m1) * w2 + r := by ring
    by_cases hsm : s + m1 < 2 * m1 - 1
    · rw [ite_eq_left hsm, ite_eq_left (hlt_r.mpr hsm), hadd_r]
      by_cases hr2 : r + m2 < w2
      · simp only [hr2, ite_true]
        rw [ite_eq_left ((hlt_iff (r + m2) hr2).mpr hsm),
            show s * w2 + (r + m2) + m1 * w2 = (s + m1) * w2 + (r + m2) by ring]
        omega
      · simp only [hr2, ite_false]; omega
    · rw [ite_eq_right hsm, ite_eq_right (fun h => hsm (hlt_r.mp h))]
      by_cases hr2 : r + m2 < w2
      · simp only [hr2, ite_true, ite_eq_right (fun h => hsm ((hlt_iff (r + m2) hr2).mp h))]; omega
      · simp only [hr2, ite_false]


end Conjectures.Goldbach.BmorPsiPerQSmall
