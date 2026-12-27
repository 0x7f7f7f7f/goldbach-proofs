import Conjectures.Goldbach.BmorPsiPerQSmall.LowKernelS
import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine1

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

universe u

theorem sy_repK_mask_eq_slotSum {w W c : ℕ} (hW : 0 < W) (hw : w ≤ W) :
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

theorem sy_filter_mod_card_le {K d r : ℕ} (_hd : 0 < d) :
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

theorem sy_filter_range_add_card (K len : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (K + len)).filter P).card =
      ((Finset.range K).filter P).card + ((Finset.range len).filter (fun j => P (K + j))).card := by
  simp only [Finset.card_filter, Finset.sum_range_add]

def pop8Table : ℕ := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def syDegree (shiftK offset p : ℕ) : ℕ :=
  (scaledLog p).1 / 2 ^ shiftK - offset

theorem syFastDeg_eq (ht : LogTableOK) (shiftK offset p : ℕ) :
    syFastDeg shiftK offset p = syDegree shiftK offset p := by
  unfold syFastDeg syDegree
  change ((fastLogLo p) >>> shiftK) - offset = _
  rw [fastLogLo_eq ht p, Nat.shiftRight_eq_div_pow]

def popByte (b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight pop8Table (Nat.mul 4 b)) 15

def pop64 (w : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (popByte (Nat.land w 255)) (popByte (Nat.land (Nat.shiftRight w 8) 255)))
                   (Nat.add (popByte (Nat.land (Nat.shiftRight w 16) 255)) (popByte (Nat.land (Nat.shiftRight w 24) 255))))
          (Nat.add (Nat.add (popByte (Nat.land (Nat.shiftRight w 32) 255)) (popByte (Nat.land (Nat.shiftRight w 40) 255)))
                   (Nat.add (popByte (Nat.land (Nat.shiftRight w 48) 255)) (popByte (Nat.land (Nat.shiftRight w 56) 255))))

noncomputable def popTree : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    pop64
    (fun d ih w =>
      if Nat.beq w 0 then 0
      else
        let half := Nat.shiftLeft 1 (Nat.add 6 d)
        let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
        let hi := Nat.shiftRight w half
        Nat.add (brk (ih lo)) (brk (ih hi)))

noncomputable def countPrimesBox : ℕ :=
  markFour2Branch 262144 0 seeds2160 fun c10 c11 c12 _ c50 c51 c52 _ =>
    let w10 := Nat.shiftLeft (Nat.shiftRight (extractSurv c10 0 262144) 360) 360
    let w11 := extractSurv c11 0 262144
    let w12 := extractSurv c12 0 181074
    let w50 := Nat.shiftLeft (Nat.shiftRight (extractSurv c50 0 262144) 360) 360
    let w51 := extractSurv c51 0 262144
    let w52 := extractSurv c52 0 181073
    Nat.add (Nat.add (popTree 12 w10) (Nat.add (popTree 12 w11) (popTree 12 w12)))
            (Nat.add (popTree 12 w50) (Nat.add (popTree 12 w51) (popTree 12 w52)))

theorem primeBox_exists :
    ∃ s : Finset ℕ, s = (Finset.range (pairMax + 1)).filter (fun p => cutoff < p ∧ p.Prime) :=
  ⟨_, rfl⟩

noncomputable def primeBox : Finset ℕ :=
  Classical.choose primeBox_exists

theorem primeBox_eq :
    primeBox = (Finset.range (pairMax + 1)).filter (fun p => cutoff < p ∧ p.Prime) :=
  Classical.choose_spec primeBox_exists

theorem mem_primeBox {p : ℕ} :
    p ∈ primeBox ↔ cutoff < p ∧ p ≤ pairMax ∧ p.Prime := by
  rw [primeBox_eq]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  tauto

theorem prime_iff_rough_pairMax {p : ℕ} (hlo : cutoff < p) (hhi : p ≤ pairMax) :
    p.Prime ↔ cutoff < p.minFac := by
  constructor
  · intro hp; rw [hp.minFac_eq]; exact hlo
  · intro hmin
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by unfold cutoff at hlo; omega) hnp
    rw [sq] at hsq
    have h2 : 2161 ≤ p.minFac := by unfold cutoff at hmin; omega
    have hmul : 2161 * 2161 ≤ p.minFac * p.minFac := Nat.mul_le_mul h2 h2
    have hcap : pairMax < 2161 * 2161 := by decide
    omega

def popByteCheck (b : ℕ) : Bool :=
  Nat.beq (popByte b) (((List.range 8).filter (fun i => b.testBit i)).length)

set_option maxRecDepth 24000 in
def popByteBox : PLift (natEvery popByteCheck 256 0 = true) :=
  ⟨by decide +kernel⟩

theorem popByte_eq : ∀ b < 256,
    popByte b = ((Finset.range 8).filter (fun i => b.testBit i = true)).card := by
  have h := natEvery_cover popByteCheck 256 0 popByteBox.down
  intro b hb
  have h1 := Nat.eq_of_beq_eq_true (h b (Nat.zero_le b) (by omega))
  rw [h1]
  have h2 : ((Finset.range 8).filter (fun i => b.testBit i = true)).card =
      ((List.range 8).filter (fun i => b.testBit i)).length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext i; simp
  exact h2.symm

theorem pop64_eq (w : ℕ) :
    pop64 w = ((Finset.range 64).filter (fun i => w.testBit i = true)).card := by
  have hbyte (k : ℕ) :
      popByte (Nat.land (Nat.shiftRight w (8 * k)) 255) =
        ((Finset.range 8).filter (fun i => w.testBit (8 * k + i) = true)).card := by
    have hlt : Nat.land (Nat.shiftRight w (8 * k)) 255 < 256 := by
      change (w >>> (8 * k)) &&& (2 ^ 8 - 1) < 2 ^ 8
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    rw [popByte_eq _ hlt]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hi
    change ((w >>> (8 * k)) &&& (2 ^ 8 - 1)).testBit i = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true, Nat.testBit_shiftRight]
  have h0 : Nat.land w 255 = Nat.land (Nat.shiftRight w (8 * 0)) 255 := by simp
  have hsplit (a b : ℕ) :
      ((Finset.range (a + b)).filter (fun i => w.testBit i = true)).card =
        ((Finset.range a).filter (fun i => w.testBit i = true)).card +
        ((Finset.range b).filter (fun i => w.testBit (a + i) = true)).card :=
    sy_filter_range_add_card a b (fun i => w.testBit i = true)
  unfold pop64
  change popByte (Nat.land w 255) + popByte (Nat.land (Nat.shiftRight w 8) 255) +
    (popByte (Nat.land (Nat.shiftRight w 16) 255) + popByte (Nat.land (Nat.shiftRight w 24) 255)) +
    (popByte (Nat.land (Nat.shiftRight w 32) 255) + popByte (Nat.land (Nat.shiftRight w 40) 255) +
    (popByte (Nat.land (Nat.shiftRight w 48) 255) + popByte (Nat.land (Nat.shiftRight w 56) 255))) = _
  rw [h0, hbyte 0, hbyte 1, hbyte 2, hbyte 3, hbyte 4, hbyte 5, hbyte 6, hbyte 7]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one,
    show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl, show 8 * 4 = 32 from rfl,
    show 8 * 5 = 40 from rfl, show 8 * 6 = 48 from rfl, show 8 * 7 = 56 from rfl]
  have s1 := hsplit 8 8; rw [show (8 + 8 : ℕ) = 16 from rfl] at s1
  have s2 := hsplit 16 8; rw [show (16 + 8 : ℕ) = 24 from rfl] at s2
  have s3 := hsplit 24 8; rw [show (24 + 8 : ℕ) = 32 from rfl] at s3
  have s4 := hsplit 32 8; rw [show (32 + 8 : ℕ) = 40 from rfl] at s4
  have s5 := hsplit 40 8; rw [show (40 + 8 : ℕ) = 48 from rfl] at s5
  have s6 := hsplit 48 8; rw [show (48 + 8 : ℕ) = 56 from rfl] at s6
  have s7 := hsplit 56 8; rw [show (56 + 8 : ℕ) = 64 from rfl] at s7
  omega

theorem popTree_eq (d : ℕ) :
    ∀ w : ℕ, popTree d w = ((Finset.range (2 ^ (6 + d))).filter (fun i => w.testBit i = true)).card := by
  induction d with
  | zero =>
    intro w
    change pop64 w = ((Finset.range 64).filter (fun i => w.testBit i = true)).card
    exact pop64_eq w
  | succ d ih =>
    intro w
    change (if Nat.beq w 0 then 0 else
      let half := Nat.shiftLeft 1 (Nat.add 6 d)
      let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
      let hi := Nat.shiftRight w half
      Nat.add (brk (popTree d lo)) (brk (popTree d hi))) = _
    by_cases hw : w = 0
    · subst hw
      have hb : Nat.beq 0 0 = true := rfl
      rw [hb]; simp
    · have hb : Nat.beq w 0 = false := Bool.eq_false_iff.mpr fun h => hw (Nat.eq_of_beq_eq_true h)
      rw [hb]; simp only [Bool.false_eq_true, ite_false, brk_eq, shiftLeft_one_eq]
      change popTree d (Nat.land w (Nat.sub (2 ^ (2 ^ (6 + d))) 1)) + popTree d (Nat.shiftRight w (2 ^ (6 + d))) = _
      rw [ih, ih]
      have hlo : (Finset.range (2 ^ (6 + d))).filter (fun i => (Nat.land w (Nat.sub (2 ^ (2 ^ (6 + d))) 1)).testBit i = true) =
          (Finset.range (2 ^ (6 + d))).filter (fun i => w.testBit i = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]; intro hi
        change (w &&& (2 ^ (2 ^ (6 + d)) - 1)).testBit i = true ↔ _
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
      have hhi : (Finset.range (2 ^ (6 + d))).filter (fun i => (Nat.shiftRight w (2 ^ (6 + d))).testBit i = true) =
          (Finset.range (2 ^ (6 + d))).filter (fun i => w.testBit (2 ^ (6 + d) + i) = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]; intro _
        change (w >>> (2 ^ (6 + d))).testBit i = true ↔ _
        rw [Nat.testBit_shiftRight]
      rw [hlo, hhi]
      have hadd : 2 ^ (6 + (d + 1)) = 2 ^ (6 + d) + 2 ^ (6 + d) := by
        rw [show 6 + (d + 1) = (6 + d) + 1 by omega, pow_succ]; ring
      rw [hadd, sy_filter_range_add_card]

def chunkSet (w b0 br len : ℕ) : Finset ℕ :=
  ((Finset.range len).filter (fun i => w.testBit i = true)).image (fun i => 6 * (b0 + i) + br)

theorem chunkSet_card (w b0 br len : ℕ) :
    (chunkSet w b0 br len).card = ((Finset.range len).filter (fun i => w.testBit i = true)).card := by
  unfold chunkSet
  apply Finset.card_image_of_injective
  intro i j hij; dsimp only at hij; omega

theorem chunkSet_sum (w b0 br len : ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ chunkSet w b0 br len, f p) =
      ∑ i ∈ (Finset.range len).filter (fun i => w.testBit i = true), f (6 * (b0 + i) + br) := by
  unfold chunkSet
  apply Finset.sum_image
  intro i _ j _ hij; dsimp only at hij; omega

theorem primeBox_six_chunks :
    let w10 := Nat.shiftLeft (Nat.shiftRight (extractSurv (rawMark 262144 0 1 seeds2160 0) 0 262144) 360) 360
    let w11 := extractSurv (rawMark 262144 262144 1 seeds2160 0) 0 262144
    let w12 := extractSurv (rawMark 262144 524288 1 seeds2160 0) 0 181074
    let w50 := Nat.shiftLeft (Nat.shiftRight (extractSurv (rawMark 262144 0 5 seeds2160 0) 0 262144) 360) 360
    let w51 := extractSurv (rawMark 262144 262144 5 seeds2160 0) 0 262144
    let w52 := extractSurv (rawMark 262144 524288 5 seeds2160 0) 0 181073
    let S10 := chunkSet w10 0 1 262144
    let S11 := chunkSet w11 262144 1 262144
    let S12 := chunkSet w12 524288 1 262144
    let S50 := chunkSet w50 0 5 262144
    let S51 := chunkSet w51 262144 5 262144
    let S52 := chunkSet w52 524288 5 262144
    (∀ i < 262144, w10.testBit i = true ↔ 6 * (0 + i) + 1 ∈ primeBox) ∧
    (∀ i < 262144, w11.testBit i = true ↔ 6 * (262144 + i) + 1 ∈ primeBox) ∧
    (∀ i < 262144, w12.testBit i = true ↔ 6 * (524288 + i) + 1 ∈ primeBox) ∧
    (∀ i < 262144, w50.testBit i = true ↔ 6 * (0 + i) + 5 ∈ primeBox) ∧
    (∀ i < 262144, w51.testBit i = true ↔ 6 * (262144 + i) + 5 ∈ primeBox) ∧
    (∀ i < 262144, w52.testBit i = true ↔ 6 * (524288 + i) + 5 ∈ primeBox) ∧
    primeBox = ((S10 ∪ S11) ∪ S12) ∪ ((S50 ∪ S51) ∪ S52) ∧
    Disjoint S10 S11 ∧ Disjoint (S10 ∪ S11) S12 ∧
    Disjoint S50 S51 ∧ Disjoint (S50 ∪ S51) S52 ∧
    Disjoint ((S10 ∪ S11) ∪ S12) ((S50 ∪ S51) ∪ S52) := by
  dsimp only
  have hb0 (br : ℕ) (hbr : br = 1 ∨ br = 5) (i : ℕ) (hi : i < 262144) :
      (Nat.shiftLeft (Nat.shiftRight (extractSurv (rawMark 262144 0 br seeds2160 0) 0 262144) 360) 360).testBit i = true ↔
        6 * (0 + i) + br ∈ primeBox := by
    change (((extractSurv (rawMark 262144 0 br seeds2160 0) 0 262144) >>> 360) <<< 360).testBit i = true ↔ _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_shiftRight, mem_primeBox]
    by_cases h360 : 360 ≤ i
    · have hsub : 360 + (i - 360) = i := by omega
      rw [hsub, extractSurv_testBit hbr hi (by decide)]
      have hlo : cutoff < 6 * (0 + i) + br := by rcases hbr with rfl | rfl <;> unfold cutoff <;> omega
      have hhi : 6 * (0 + i) + br ≤ pairMax := by rcases hbr with rfl | rfl <;> unfold pairMax upper lastBlock knotStep cutoff <;> omega
      rw [prime_iff_rough_pairMax hlo hhi, rough_branch_iff hbr hlo]
      rw [Nat.zero_add] at hlo hhi ⊢
      simp only [h360, true_and, hlo, hhi]
    · have hle : 6 * (0 + i) + br ≤ cutoff := by rcases hbr with rfl | rfl <;> unfold cutoff <;> omega
      exact ⟨fun h => False.elim (h360 h.1), fun h => by omega⟩
  have hb1 (br : ℕ) (hbr : br = 1 ∨ br = 5) (i : ℕ) (hi : i < 262144) :
      (extractSurv (rawMark 262144 262144 br seeds2160 0) 0 262144).testBit i = true ↔
        6 * (262144 + i) + br ∈ primeBox := by
    rw [extractSurv_testBit hbr hi (by decide), mem_primeBox]
    have hlo : cutoff < 6 * (262144 + i) + br := by rcases hbr with rfl | rfl <;> unfold cutoff <;> omega
    have hhi : 6 * (262144 + i) + br ≤ pairMax := by rcases hbr with rfl | rfl <;> unfold pairMax upper lastBlock knotStep cutoff <;> omega
    rw [prime_iff_rough_pairMax hlo hhi, rough_branch_iff hbr hlo]
    simp only [hlo, hhi, true_and, Nat.add_zero]
  have hb2 (br len : ℕ) (hbr : br = 1 ∨ br = 5) (hlen : len ≤ 262144)
      (hcut : ∀ i, i < len ↔ 6 * (524288 + i) + br ≤ pairMax) (i : ℕ) (_hi : i < 262144) :
      (extractSurv (rawMark 262144 524288 br seeds2160 0) 0 len).testBit i = true ↔
        6 * (524288 + i) + br ∈ primeBox := by
    rw [mem_primeBox]
    by_cases hlt : i < len
    · rw [extractSurv_testBit hbr hlt (by omega)]
      have hlo : cutoff < 6 * (524288 + i) + br := by rcases hbr with rfl | rfl <;> unfold cutoff <;> omega
      have hhi : 6 * (524288 + i) + br ≤ pairMax := (hcut i).mp hlt
      rw [prime_iff_rough_pairMax hlo hhi, rough_branch_iff hbr hlo]
      simp only [hlo, hhi, true_and, Nat.add_zero]
    · have hfalse : (extractSurv (rawMark 262144 524288 br seeds2160 0) 0 len).testBit i = false :=
        Nat.testBit_lt_two_pow ((extractSurv_lt _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hgt : ¬(6 * (524288 + i) + br ≤ pairMax) := fun h => hlt ((hcut i).mpr h)
      rw [hfalse]; exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (hgt h.2.1)⟩
  have h10 := hb0 1 (Or.inl rfl)
  have h50 := hb0 5 (Or.inr rfl)
  have h11 := hb1 1 (Or.inl rfl)
  have h51 := hb1 5 (Or.inr rfl)
  have h12 := hb2 1 181074 (Or.inl rfl) (by decide) (fun i => by unfold pairMax upper lastBlock knotStep cutoff; omega)
  have h52 := hb2 5 181073 (Or.inr rfl) (by decide) (fun i => by unfold pairMax upper lastBlock knotStep cutoff; omega)
  have hmem_chunk {w b0 br : ℕ} (hw : ∀ i < 262144, w.testBit i = true ↔ 6 * (b0 + i) + br ∈ primeBox)
      (hbr : br = 1 ∨ br = 5) (p : ℕ) :
      p ∈ chunkSet w b0 br 262144 ↔ p ∈ primeBox ∧ p % 6 = br ∧ b0 ≤ p / 6 ∧ p / 6 < b0 + 262144 := by
    simp only [chunkSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hbit⟩, rfl⟩
      refine ⟨(hw i hi).mp hbit, ?_, ?_, ?_⟩ <;> (rcases hbr with rfl | rfl <;> omega)
    · rintro ⟨hp, hmod, hlo, hhi⟩
      refine ⟨p / 6 - b0, ⟨by omega, (hw (p / 6 - b0) (by omega)).mpr ?_⟩, ?_⟩
      · have heq : 6 * (b0 + (p / 6 - b0)) + br = p := by have := Nat.div_add_mod p 6; omega
        rwa [heq]
      · have := Nat.div_add_mod p 6; omega
  refine ⟨h10, h11, h12, h50, h51, h52, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Finset.mem_union, hmem_chunk h10 (Or.inl rfl), hmem_chunk h11 (Or.inl rfl),
      hmem_chunk h12 (Or.inl rfl), hmem_chunk h50 (Or.inr rfl), hmem_chunk h51 (Or.inr rfl),
      hmem_chunk h52 (Or.inr rfl)]
    constructor
    · intro hp
      obtain ⟨hlo, hhi, hpr⟩ := mem_primeBox.mp hp
      have hmin : cutoff < p.minFac := (prime_iff_rough_pairMax hlo hhi).mp hpr
      have hdiv : p / 6 < 524288 + 262144 := by unfold pairMax upper lastBlock knotStep cutoff at hhi; omega
      rcases roughWeight_mod_six hmin with hm | hm
      · left; by_cases c1 : p / 6 < 262144
        · exact Or.inl (Or.inl ⟨hp, hm, Nat.zero_le _, c1⟩)
        · by_cases c2 : p / 6 < 524288
          · exact Or.inl (Or.inr ⟨hp, hm, by omega, c2⟩)
          · exact Or.inr ⟨hp, hm, by omega, hdiv⟩
      · right; by_cases c1 : p / 6 < 262144
        · exact Or.inl (Or.inl ⟨hp, hm, Nat.zero_le _, c1⟩)
        · by_cases c2 : p / 6 < 524288
          · exact Or.inl (Or.inr ⟨hp, hm, by omega, c2⟩)
          · exact Or.inr ⟨hp, hm, by omega, hdiv⟩
    · rintro (((h | h) | h) | ((h | h) | h)) <;> exact h.1
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    rw [hmem_chunk h10 (Or.inl rfl)] at hp1; rw [hmem_chunk h11 (Or.inl rfl)] at hp2; omega
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_union, hmem_chunk h10 (Or.inl rfl), hmem_chunk h11 (Or.inl rfl)] at hp1
    rw [hmem_chunk h12 (Or.inl rfl)] at hp2; rcases hp1 with h | h <;> omega
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    rw [hmem_chunk h50 (Or.inr rfl)] at hp1; rw [hmem_chunk h51 (Or.inr rfl)] at hp2; omega
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_union, hmem_chunk h50 (Or.inr rfl), hmem_chunk h51 (Or.inr rfl)] at hp1
    rw [hmem_chunk h52 (Or.inr rfl)] at hp2; rcases hp1 with h | h <;> omega
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_union, hmem_chunk h10 (Or.inl rfl), hmem_chunk h11 (Or.inl rfl),
      hmem_chunk h12 (Or.inl rfl), hmem_chunk h50 (Or.inr rfl), hmem_chunk h51 (Or.inr rfl),
      hmem_chunk h52 (Or.inr rfl)] at hp1 hp2
    rcases hp1 with (h1 | h1) | h1 <;> rcases hp2 with (h2 | h2) | h2 <;> omega

theorem countPrimesBox_eq : countPrimesBox = primeBox.card := by
  unfold countPrimesBox
  rw [markFour2Branch_eq]
  have h12 : 2 ^ (6 + 12) = 262144 := by decide
  obtain ⟨-, -, -, -, -, -, hunion, d1, d2, d3, d4, d5⟩ := primeBox_six_chunks
  have h01 : 0 + 262144 = 262144 := rfl
  have h02 : 0 + 262144 + 262144 = 524288 := rfl
  rw [h01, h02]
  change (popTree 12 _ + (popTree 12 _ + popTree 12 _)) + (popTree 12 _ + (popTree 12 _ + popTree 12 _)) = _
  rw [popTree_eq 12, popTree_eq 12, popTree_eq 12, popTree_eq 12, popTree_eq 12, popTree_eq 12, h12]
  rw [← chunkSet_card _ 0 1 262144, ← chunkSet_card _ 262144 1 262144, ← chunkSet_card _ 524288 1 262144,
      ← chunkSet_card _ 0 5 262144, ← chunkSet_card _ 262144 5 262144, ← chunkSet_card _ 524288 5 262144]
  rw [hunion, Finset.card_union_of_disjoint d5, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3]
  omega

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
theorem countPrimesBox_le : countPrimesBox ≤ 330000 :=
  Nat.ble_eq.mp (by decide +kernel)

theorem primeBox_card_le : primeBox.card ≤ 330000 := by
  rw [← countPrimesBox_eq]
  exact countPrimesBox_le

theorem fastLog_knot_aux33 {p : ℕ} (hlo : 8589934592 ≤ p) (hhi : p < 17179869184) :
    Nat.log2 p = 33 ∧
    Nat.shiftRight (Nat.shiftLeft p 9) 33 = Nat.shiftRight p 24 ∧
    Nat.div (Nat.shiftLeft (Nat.land (Nat.shiftLeft p 9) (Nat.sub (Nat.shiftLeft 1 33) 1)) 48)
      (Nat.mul (Nat.shiftLeft 1 33) (Nat.shiftRight p 24)) =
      Nat.div (Nat.shiftLeft (Nat.land p 16777215) 24) (Nat.shiftRight p 24) := by
  have he : Nat.log2 p = 33 := by
    have h1 : 33 ≤ Nat.log2 p := (Nat.le_log2 (by omega)).mpr (by omega)
    have h2 : Nat.log2 p < 34 := (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  have hk : Nat.shiftRight (Nat.shiftLeft p 9) 33 = Nat.shiftRight p 24 := by
    change (p <<< 9) >>> 33 = p >>> 24
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ 33 = 2 ^ 9 * 2 ^ 24 by decide, Nat.mul_comm p (2 ^ 9)]
    exact Nat.mul_div_mul_left p (2 ^ 24) (by decide)
  have hz : Nat.div (Nat.shiftLeft (Nat.land (Nat.shiftLeft p 9) (Nat.sub (Nat.shiftLeft 1 33) 1)) 48)
      (Nat.mul (Nat.shiftLeft 1 33) (Nat.shiftRight p 24)) =
      Nat.div (Nat.shiftLeft (Nat.land p 16777215) 24) (Nat.shiftRight p 24) := by
    rw [two_pow_sub_one_eq 33, shiftLeft_one_eq 33]
    change (((p <<< 9) &&& (2 ^ 33 - 1)) <<< 48) / (2 ^ 33 * (p >>> 24)) =
      ((p &&& (2 ^ 24 - 1)) <<< 24) / (p >>> 24)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hmod : (p * 2 ^ 9) % 2 ^ 33 = (p % 2 ^ 24) * 2 ^ 9 := by
      rw [show 2 ^ 33 = 2 ^ 24 * 2 ^ 9 by decide, Nat.mul_mod_mul_right]
    rw [hmod]
    have hnum : (p % 2 ^ 24) * 2 ^ 9 * 2 ^ 48 = 2 ^ 33 * ((p % 2 ^ 24) * 2 ^ 24) := by ring
    rw [hnum]
    exact Nat.mul_div_mul_left _ _ (by decide)
  exact ⟨he, hk, hz⟩

theorem fastLog_knot_aux32 {p : ℕ} (hlo : 4294967296 ≤ p) (hhi : p < 8589934592) :
    Nat.log2 p = 32 ∧
    Nat.shiftRight (Nat.shiftLeft p 9) 32 = Nat.shiftRight p 23 ∧
    Nat.div (Nat.shiftLeft (Nat.land (Nat.shiftLeft p 9) (Nat.sub (Nat.shiftLeft 1 32) 1)) 48)
      (Nat.mul (Nat.shiftLeft 1 32) (Nat.shiftRight p 23)) =
      Nat.div (Nat.shiftLeft (Nat.land p 8388607) 25) (Nat.shiftRight p 23) := by
  have he : Nat.log2 p = 32 := by
    have h1 : 32 ≤ Nat.log2 p := (Nat.le_log2 (by omega)).mpr (by omega)
    have h2 : Nat.log2 p < 33 := (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  have hk : Nat.shiftRight (Nat.shiftLeft p 9) 32 = Nat.shiftRight p 23 := by
    change (p <<< 9) >>> 32 = p >>> 23
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ 32 = 2 ^ 9 * 2 ^ 23 by decide, Nat.mul_comm p (2 ^ 9)]
    exact Nat.mul_div_mul_left p (2 ^ 23) (by decide)
  have hz : Nat.div (Nat.shiftLeft (Nat.land (Nat.shiftLeft p 9) (Nat.sub (Nat.shiftLeft 1 32) 1)) 48)
      (Nat.mul (Nat.shiftLeft 1 32) (Nat.shiftRight p 23)) =
      Nat.div (Nat.shiftLeft (Nat.land p 8388607) 25) (Nat.shiftRight p 23) := by
    rw [two_pow_sub_one_eq 32, shiftLeft_one_eq 32]
    change (((p <<< 9) &&& (2 ^ 32 - 1)) <<< 48) / (2 ^ 32 * (p >>> 23)) =
      ((p &&& (2 ^ 23 - 1)) <<< 25) / (p >>> 23)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hmod : (p * 2 ^ 9) % 2 ^ 32 = (p % 2 ^ 23) * 2 ^ 9 := by
      rw [show 2 ^ 32 = 2 ^ 23 * 2 ^ 9 by decide, Nat.mul_mod_mul_right]
    rw [hmod]
    have hnum : (p % 2 ^ 23) * 2 ^ 9 * 2 ^ 48 = 2 ^ 32 * ((p % 2 ^ 23) * 2 ^ 25) := by ring
    rw [hnum]
    exact Nat.mul_div_mul_left _ _ (by decide)
  exact ⟨he, hk, hz⟩

theorem fastLog_knot_aux31 {p : ℕ} (hlo : 2147483648 ≤ p) (hhi : p < 4294967296) :
    Nat.log2 p = 31 ∧
    Nat.shiftRight (Nat.shiftLeft p 9) 31 = Nat.shiftRight p 22 ∧
    Nat.div (Nat.shiftLeft (Nat.land (Nat.shiftLeft p 9) (Nat.sub (Nat.shiftLeft 1 31) 1)) 48)
      (Nat.mul (Nat.shiftLeft 1 31) (Nat.shiftRight p 22)) =
      Nat.div (Nat.shiftLeft (Nat.land p 4194303) 26) (Nat.shiftRight p 22) := by
  have he : Nat.log2 p = 31 := by
    have h1 : 31 ≤ Nat.log2 p := (Nat.le_log2 (by omega)).mpr (by omega)
    have h2 : Nat.log2 p < 32 := (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  have hk : Nat.shiftRight (Nat.shiftLeft p 9) 31 = Nat.shiftRight p 22 := by
    change (p <<< 9) >>> 31 = p >>> 22
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ 31 = 2 ^ 9 * 2 ^ 22 by decide, Nat.mul_comm p (2 ^ 9)]
    exact Nat.mul_div_mul_left p (2 ^ 22) (by decide)
  have hz : Nat.div (Nat.shiftLeft (Nat.land (Nat.shiftLeft p 9) (Nat.sub (Nat.shiftLeft 1 31) 1)) 48)
      (Nat.mul (Nat.shiftLeft 1 31) (Nat.shiftRight p 22)) =
      Nat.div (Nat.shiftLeft (Nat.land p 4194303) 26) (Nat.shiftRight p 22) := by
    rw [two_pow_sub_one_eq 31, shiftLeft_one_eq 31]
    change (((p <<< 9) &&& (2 ^ 31 - 1)) <<< 48) / (2 ^ 31 * (p >>> 22)) =
      ((p &&& (2 ^ 22 - 1)) <<< 26) / (p >>> 22)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hmod : (p * 2 ^ 9) % 2 ^ 31 = (p % 2 ^ 22) * 2 ^ 9 := by
      rw [show 2 ^ 31 = 2 ^ 22 * 2 ^ 9 by decide, Nat.mul_mod_mul_right]
    rw [hmod]
    have hnum : (p % 2 ^ 22) * 2 ^ 9 * 2 ^ 48 = 2 ^ 31 * ((p % 2 ^ 22) * 2 ^ 26) := by ring
    rw [hnum]
    exact Nat.mul_div_mul_left _ _ (by decide)
  exact ⟨he, hk, hz⟩

theorem fastLog_knot_aux30 {p : ℕ} (hlo : 1073741824 ≤ p) (hhi : p < 2147483648) :
    Nat.log2 p = 30 ∧
    Nat.shiftRight (Nat.shiftLeft p 9) 30 = Nat.shiftRight p 21 ∧
    Nat.div (Nat.shiftLeft (Nat.land (Nat.shiftLeft p 9) (Nat.sub (Nat.shiftLeft 1 30) 1)) 48)
      (Nat.mul (Nat.shiftLeft 1 30) (Nat.shiftRight p 21)) =
      Nat.div (Nat.shiftLeft (Nat.land p 2097151) 27) (Nat.shiftRight p 21) := by
  have he : Nat.log2 p = 30 := by
    have h1 : 30 ≤ Nat.log2 p := (Nat.le_log2 (by omega)).mpr (by omega)
    have h2 : Nat.log2 p < 31 := (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  have hk : Nat.shiftRight (Nat.shiftLeft p 9) 30 = Nat.shiftRight p 21 := by
    change (p <<< 9) >>> 30 = p >>> 21
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ 30 = 2 ^ 9 * 2 ^ 21 by decide, Nat.mul_comm p (2 ^ 9)]
    exact Nat.mul_div_mul_left p (2 ^ 21) (by decide)
  have hz : Nat.div (Nat.shiftLeft (Nat.land (Nat.shiftLeft p 9) (Nat.sub (Nat.shiftLeft 1 30) 1)) 48)
      (Nat.mul (Nat.shiftLeft 1 30) (Nat.shiftRight p 21)) =
      Nat.div (Nat.shiftLeft (Nat.land p 2097151) 27) (Nat.shiftRight p 21) := by
    rw [two_pow_sub_one_eq 30, shiftLeft_one_eq 30]
    change (((p <<< 9) &&& (2 ^ 30 - 1)) <<< 48) / (2 ^ 30 * (p >>> 21)) =
      ((p &&& (2 ^ 21 - 1)) <<< 27) / (p >>> 21)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hmod : (p * 2 ^ 9) % 2 ^ 30 = (p % 2 ^ 21) * 2 ^ 9 := by
      rw [show 2 ^ 30 = 2 ^ 21 * 2 ^ 9 by decide, Nat.mul_mod_mul_right]
    rw [hmod]
    have hnum : (p % 2 ^ 21) * 2 ^ 9 * 2 ^ 48 = 2 ^ 30 * ((p % 2 ^ 21) * 2 ^ 27) := by ring
    rw [hnum]
    exact Nat.mul_div_mul_left _ _ (by decide)
  exact ⟨he, hk, hz⟩

theorem fastLogLoKnot_eq (p : ℕ) : fastLogLoKnot p = fastLogLo p := by
  unfold fastLogLoKnot
  cases h33 : (Nat.ble 8589934592 p && Nat.blt p 17179869184) with
  | true =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h33
    obtain ⟨he, hk, hz⟩ := fastLog_knot_aux33 h33.1 h33.2
    dsimp only; unfold fastLogLo; dsimp only; rw [he, hk, hz]
  | false =>
    dsimp only
    cases h32 : (Nat.ble 4294967296 p && Nat.blt p 8589934592) with
    | true =>
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h32
      obtain ⟨he, hk, hz⟩ := fastLog_knot_aux32 h32.1 h32.2
      dsimp only; unfold fastLogLo; dsimp only; rw [he, hk, hz]
    | false =>
      dsimp only
      cases h31 : (Nat.ble 2147483648 p && Nat.blt p 4294967296) with
      | true =>
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h31
        obtain ⟨he, hk, hz⟩ := fastLog_knot_aux31 h31.1 h31.2
        dsimp only; unfold fastLogLo; dsimp only; rw [he, hk, hz]
      | false =>
        dsimp only
        cases h30 : (Nat.ble 1073741824 p && Nat.blt p 2147483648) with
        | true =>
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h30
          obtain ⟨he, hk, hz⟩ := fastLog_knot_aux30 h30.1 h30.2
          dsimp only; unfold fastLogLo; dsimp only; rw [he, hk, hz]
        | false => rfl

theorem fastLogHiKnot_eq (p : ℕ) : fastLogHiKnot p = fastLogHi p := by
  unfold fastLogHiKnot
  cases h33 : (Nat.ble 8589934592 p && Nat.blt p 17179869184) with
  | true =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h33
    obtain ⟨he, hk, hz⟩ := fastLog_knot_aux33 h33.1 h33.2
    dsimp only; unfold fastLogHi; dsimp only; rw [he, hk, hz]
  | false =>
    dsimp only
    cases h32 : (Nat.ble 4294967296 p && Nat.blt p 8589934592) with
    | true =>
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h32
      obtain ⟨he, hk, hz⟩ := fastLog_knot_aux32 h32.1 h32.2
      dsimp only; unfold fastLogHi; dsimp only; rw [he, hk, hz]
    | false =>
      dsimp only
      cases h31 : (Nat.ble 2147483648 p && Nat.blt p 4294967296) with
      | true =>
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h31
        obtain ⟨he, hk, hz⟩ := fastLog_knot_aux31 h31.1 h31.2
        dsimp only; unfold fastLogHi; dsimp only; rw [he, hk, hz]
      | false =>
        dsimp only
        cases h30 : (Nat.ble 1073741824 p && Nat.blt p 2147483648) with
        | true =>
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h30
          obtain ⟨he, hk, hz⟩ := fastLog_knot_aux30 h30.1 h30.2
          dsimp only; unfold fastLogHi; dsimp only; rw [he, hk, hz]
        | false => rfl

theorem primeBox_coprime105 {p q : ℕ} (hp : p ∈ primeBox) (hq0 : 0 < q) (hq105 : q ≤ 105) :
    p.Coprime q := by
  obtain ⟨hlo, -, hpr⟩ := mem_primeBox.mp hp
  apply hpr.coprime_iff_not_dvd.mpr
  intro hdvd
  have hle := Nat.le_of_dvd hq0 hdvd
  unfold cutoff at hlo; omega

def axisDeg (shiftK offset p : ℕ) : ℕ :=
  let br := p % 6
  let k := p / 6
  if 524288 ≤ k then
    let b := (k / 2048) * 2048; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
    (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * (k - b)) / 2 ^ shiftK)
  else if 262144 ≤ k then
    let b := (k / 1024) * 1024; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
    (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * (k - b)) / 2 ^ shiftK)
  else if 131072 ≤ k then
    let b := (k / 512) * 512; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
    (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * (k - b)) / 2 ^ shiftK)
  else if 65536 ≤ k then
    let b := (k / 256) * 256; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
    (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * (k - b)) / 2 ^ shiftK)
  else if 33 ≤ shiftK ∧ 32768 ≤ k then
    let b := (k / 128) * 128; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
    (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * (k - b)) / 2 ^ shiftK)
  else if 34 ≤ shiftK ∧ 16384 ≤ k then
    let b := (k / 64) * 64; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
    (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * (k - b)) / 2 ^ shiftK)
  else if 196608 ≤ 6 * ((k / 256) * 256) + br then
    let b := (k / 16) * 16; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
    (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * (k - b)) / 2 ^ shiftK)
  else
    syDegree shiftK offset p

theorem scaledLog_cutoff_le {p0 : ℕ} (hp0 : 32768 ≤ p0) (hpu : p0 ≤ upper) :
    curvErr + (scaledLog cutoff).1 ≤ (scaledLog p0).1 := by
  have hs0 := scaledLogSound (show 0 < p0 by omega)
  have hsc := scaledLogSound (by decide : 0 < cutoff)
  have hgap := scaledLog_gap hpu
  have hlog2 : (0.69314718 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrat : (2 : ℝ) ^ 3 * (cutoff : ℝ) ≤ (p0 : ℝ) := by
    have : 8 * cutoff ≤ p0 := by unfold cutoff; omega
    exact_mod_cast this
  have hlog_diff : (3 : ℝ) * Real.log 2 ≤ Real.log (p0 : ℝ) - Real.log (cutoff : ℝ) := by
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 3 * (cutoff : ℝ)) hrat
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hle
    exact le_sub_iff_add_le.mpr hle
  have hscale_pos : (0 : ℝ) < (logScale : ℝ) := by norm_num [logScale]
  have h3log : (3 : ℝ) * (0.69314718 : ℝ) ≤ Real.log (p0 : ℝ) - Real.log (cutoff : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog2 (by norm_num)).trans hlog_diff
  have h1 : (logScale : ℝ) * (3 * (0.69314718 : ℝ)) ≤ (logScale : ℝ) * Real.log (p0 : ℝ) - (logScale : ℝ) * Real.log (cutoff : ℝ) := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left h3log hscale_pos.le
  have h2 : ((scaledLog p0).2 : ℝ) ≤ ((scaledLog p0).1 : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) := by
    exact_mod_cast hgap
  have hnum : (curvErr : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) ≤ (logScale : ℝ) * (3 * (0.69314718 : ℝ)) := by
    norm_num [curvErr, logFudge, logScale]
  have hR : ((curvErr + (scaledLog cutoff).1 : ℕ) : ℝ) ≤ ((scaledLog p0).1 : ℝ) := by
    rw [Nat.cast_add]
    have h3 : (curvErr : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) ≤ ((scaledLog p0).2 : ℝ) - ((scaledLog cutoff).1 : ℝ) :=
      hnum.trans (h1.trans (sub_le_sub hs0.2 hsc.1))
    have h4 : (curvErr : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) + ((scaledLog cutoff).1 : ℝ) ≤
        ((scaledLog p0).1 : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) :=
      (add_le_of_le_sub_right h3).trans h2
    linarith only [h4]
  exact_mod_cast hR

theorem syDegree_sub_one_le {shiftK offset p0 p : ℕ}
    (hs32 : 32 ≤ shiftK) (hp0 : 0 < p0) (hle : p0 ≤ p) (hpu : p ≤ upper) :
    syDegree shiftK offset p0 - 1 ≤ syDegree shiftK offset p := by
  unfold syDegree
  have h1 := scaledLogSound hp0
  have h2 := scaledLogSound (hp0.trans_le hle)
  have hgap := scaledLog_gap hpu
  have hlog : Real.log (p0 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hle)
  have hR : ((scaledLog p0).1 : ℝ) ≤ ((scaledLog p).1 : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
    have hg : ((scaledLog p).2 : ℝ) ≤ ((scaledLog p).1 : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) := by
      exact_mod_cast hgap
    linarith [h1.1, h2.2, hmul, hg]
  have hNat : (scaledLog p0).1 ≤ (scaledLog p).1 + (logFudge + 17 * 34 + 18) := by exact_mod_cast hR
  have hpow : logFudge + 17 * 34 + 18 < 2 ^ shiftK :=
    (by decide : logFudge + 17 * 34 + 18 < 2 ^ 32).trans_le (Nat.pow_le_pow_right (by decide) hs32)
  have hdiv : (scaledLog p0).1 / 2 ^ shiftK ≤ (scaledLog p).1 / 2 ^ shiftK + 1 := by
    have hle2 : (scaledLog p0).1 ≤ (scaledLog p).1 + 2 ^ shiftK := by omega
    have := Nat.div_le_div_right (c := 2 ^ shiftK) hle2
    rwa [Nat.add_div_right _ (Nat.two_pow_pos shiftK)] at this
  omega

theorem axisDeg_linear_bounds {shiftK offset p0 i L : ℕ}
    (hOff : offset = (scaledLog cutoff).1 / 2 ^ shiftK)
    (hp0 : 32768 ≤ p0) (hp0u : p0 ≤ upper) (hiL : i < L) (hL2048 : L ≤ 2048)
    (h1536 : 1536 * L ≤ p0) :
    let anchor' := (scaledLog p0).1 - curvErr
    let dg := (anchor' / 2 ^ shiftK - offset) +
      ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * i) / 2 ^ shiftK)
    ((2 ^ shiftK * (offset + dg) : ℕ) : ℝ) ≤ (logScale : ℝ) * Real.log ((p0 + 6 * i : ℕ) : ℝ) ∧
    (logScale : ℝ) * Real.log ((p0 + 6 * i : ℕ) : ℝ) ≤
      ((2 ^ shiftK * (offset + dg + 1) + syAxisErr : ℕ) : ℝ) := by
  dsimp only
  set anchor' := (scaledLog p0).1 - curvErr
  set slope6 := 6 * (logScale / p0)
  have hcut := scaledLog_cutoff_le hp0 hp0u
  have hanc_ge : (scaledLog cutoff).1 ≤ anchor' := by dsimp only [anchor']; omega
  have hoff_le : offset ≤ anchor' / 2 ^ shiftK := by rw [hOff]; exact Nat.div_le_div_right hanc_ge
  have hposS : 0 < 2 ^ shiftK := Nat.two_pow_pos shiftK
  have hdg_eq : offset + ((anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + slope6 * i) / 2 ^ shiftK)) =
      (anchor' + slope6 * i) / 2 ^ shiftK := by
    have h1 : offset + (anchor' / 2 ^ shiftK - offset) = anchor' / 2 ^ shiftK := by omega
    rw [← Nat.add_assoc, h1]
    have hdiv := Nat.div_add_mod anchor' (2 ^ shiftK)
    conv_rhs => rw [← hdiv, Nat.add_assoc, Nat.mul_add_div hposS]
  rw [hdg_eq]
  have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (show 0 < p0 by omega)
  set v : ℝ := ((6 * i : ℕ) : ℝ) / (p0 : ℝ)
  have hv0 : 0 ≤ v := by dsimp only [v]; positivity
  have hv_le : v ≤ 1 / 256 := by
    dsimp only [v]
    rw [div_le_div_iff₀ hp0_pos (by norm_num : (0 : ℝ) < 256)]
    have : 256 * (6 * i) ≤ p0 := by omega
    have hR : ((256 * (6 * i) : ℕ) : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast this
    push_cast at hR ⊢; linarith
  have hlog_eq : Real.log ((p0 + 6 * i : ℕ) : ℝ) = Real.log (p0 : ℝ) + Real.log (1 + v) := by
    have heq : ((p0 + 6 * i : ℕ) : ℝ) = (p0 : ℝ) * (1 + v) := by
      dsimp only [v]; push_cast; field_simp [hp0_pos.ne']
    rw [heq, Real.log_mul hp0_pos.ne' (by linarith)]
  have hscale_nn : (0 : ℝ) ≤ (logScale : ℝ) := by positivity
  have hs0 := scaledLogSound (show 0 < p0 by omega)
  have hgap := scaledLog_gap hp0u
  have hdivB := castDivBounds logScale p0 (by omega)
  have hres := logResidualHalf hv0
  have hcurv_v : (logScale : ℝ) * (v ^ 2 / 2) ≤ (curvErr : ℝ) := by
    have hs : v ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := pow_le_pow_left₀ hv0 hv_le 2
    have h1 : (logScale : ℝ) * (v ^ 2 / 2) ≤ (logScale : ℝ) * ((1 / 256 : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hscale_nn
    exact h1.trans (by norm_num [logScale, curvErr])
  have hsl_lo : ((slope6 * i : ℕ) : ℝ) ≤ (logScale : ℝ) * v := by
    have : ((slope6 * i : ℕ) : ℝ) = ((6 * i : ℕ) : ℝ) * ((logScale / p0 : ℕ) : ℝ) := by
      dsimp only [slope6]; push_cast; ring
    rw [this]
    have hm := mul_le_mul_of_nonneg_left hdivB.1 (by positivity : (0 : ℝ) ≤ ((6 * i : ℕ) : ℝ))
    dsimp only [v]
    linarith [show ((6 * i : ℕ) : ℝ) * ((logScale : ℝ) / (p0 : ℝ)) = (logScale : ℝ) * (((6 * i : ℕ) : ℝ) / (p0 : ℝ)) by ring]
  have hsl_hi : (logScale : ℝ) * v ≤ ((slope6 * i : ℕ) : ℝ) + 12288 := by
    have : ((slope6 * i : ℕ) : ℝ) = ((6 * i : ℕ) : ℝ) * ((logScale / p0 : ℕ) : ℝ) := by
      dsimp only [slope6]; push_cast; ring
    have hm := mul_le_mul_of_nonneg_left hdivB.2 (by positivity : (0 : ℝ) ≤ ((6 * i : ℕ) : ℝ))
    have h6i_le : ((6 * i : ℕ) : ℝ) ≤ 12288 := by exact_mod_cast (show 6 * i ≤ 12288 by omega)
    dsimp only [v]
    have hring : (logScale : ℝ) * (((6 * i : ℕ) : ℝ) / (p0 : ℝ)) = ((6 * i : ℕ) : ℝ) * ((logScale : ℝ) / (p0 : ℝ)) := by ring
    linarith
  have hancR : (anchor' : ℝ) = ((scaledLog p0).1 : ℝ) - (curvErr : ℝ) := by
    dsimp only [anchor']; rw [Nat.cast_sub (by omega)]
  constructor
  · have hnat : 2 ^ shiftK * ((anchor' + slope6 * i) / 2 ^ shiftK) ≤ anchor' + slope6 * i :=
      Nat.mul_div_le _ _
    have h1 : ((2 ^ shiftK * ((anchor' + slope6 * i) / 2 ^ shiftK) : ℕ) : ℝ) ≤ (anchor' : ℝ) + ((slope6 * i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hlogv := mul_le_mul_of_nonneg_left hres.1 hscale_nn
    rw [mul_sub] at hlogv
    rw [hlog_eq, mul_add]
    calc ((2 ^ shiftK * ((anchor' + slope6 * i) / 2 ^ shiftK) : ℕ) : ℝ)
        ≤ (anchor' : ℝ) + ((slope6 * i : ℕ) : ℝ) := h1
      _ = (((scaledLog p0).1 : ℝ) - (curvErr : ℝ)) + ((slope6 * i : ℕ) : ℝ) := by rw [hancR]
      _ ≤ ((logScale : ℝ) * Real.log (p0 : ℝ) - (logScale : ℝ) * (v ^ 2 / 2)) + (logScale : ℝ) * v :=
          by exact add_le_add (sub_le_sub hs0.1 hcurv_v) hsl_lo
      _ = (logScale : ℝ) * Real.log (p0 : ℝ) + ((logScale : ℝ) * v - (logScale : ℝ) * (v ^ 2 / 2)) := by ring
      _ ≤ (logScale : ℝ) * Real.log (p0 : ℝ) + (logScale : ℝ) * Real.log (1 + v) :=
          by exact add_le_add_right hlogv _
  · have hnat : anchor' + slope6 * i ≤ 2 ^ shiftK * ((anchor' + slope6 * i) / 2 ^ shiftK + 1) := by
      have hd := Nat.div_add_mod (anchor' + slope6 * i) (2 ^ shiftK)
      have hm := Nat.mod_lt (anchor' + slope6 * i) hposS
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h1 : (anchor' : ℝ) + ((slope6 * i : ℕ) : ℝ) ≤ ((2 ^ shiftK * ((anchor' + slope6 * i) / 2 ^ shiftK + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hlogv := mul_le_mul_of_nonneg_left hres.2 hscale_nn
    have hgR : ((scaledLog p0).2 : ℝ) ≤ ((scaledLog p0).1 : ℝ) + (syRoundErr : ℝ) := by
      exact_mod_cast hgap
    have hax : ((2 ^ shiftK * ((anchor' + slope6 * i) / 2 ^ shiftK + 1) + syAxisErr : ℕ) : ℝ) =
        ((2 ^ shiftK * ((anchor' + slope6 * i) / 2 ^ shiftK + 1) : ℕ) : ℝ) + (syRoundErr : ℝ) + (curvErr : ℝ) + 12288 := by
      unfold syAxisErr; simp only [Nat.cast_add, Nat.cast_ofNat]; ring
    rw [hlog_eq, mul_add, hax]
    calc (logScale : ℝ) * Real.log (p0 : ℝ) + (logScale : ℝ) * Real.log (1 + v)
        ≤ ((scaledLog p0).2 : ℝ) + (logScale : ℝ) * v := add_le_add hs0.2 hlogv
      _ ≤ (((scaledLog p0).1 : ℝ) + (syRoundErr : ℝ)) + (((slope6 * i : ℕ) : ℝ) + 12288) :=
          by exact add_le_add hgR hsl_hi
      _ = ((((scaledLog p0).1 : ℝ) - (curvErr : ℝ)) + ((slope6 * i : ℕ) : ℝ)) + (syRoundErr : ℝ) + (curvErr : ℝ) + 12288 := by ring
      _ = ((anchor' : ℝ) + ((slope6 * i : ℕ) : ℝ)) + (syRoundErr : ℝ) + (curvErr : ℝ) + 12288 := by rw [← hancR]
      _ ≤ ((2 ^ shiftK * ((anchor' + slope6 * i) / 2 ^ shiftK + 1) : ℕ) : ℝ) + (syRoundErr : ℝ) + (curvErr : ℝ) + 12288 :=
          by exact add_le_add_left (add_le_add_left (add_le_add_left h1 _) _) _

theorem axisDeg_bounds {shiftK offset p : ℕ}
    (hOff : offset = (scaledLog cutoff).1 / 2 ^ shiftK) (hp : p ∈ primeBox) :
    ((2 ^ shiftK * (offset + axisDeg shiftK offset p) : ℕ) : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) ∧
    (logScale : ℝ) * Real.log (p : ℝ) ≤
      ((2 ^ shiftK * (offset + axisDeg shiftK offset p + 1) + syAxisErr : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi, hpr⟩ := mem_primeBox.mp hp
  have hpu : p ≤ upper := hhi.trans (by unfold pairMax upper lastBlock knotStep cutoff; decide)
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := roughWeight_mod_six ((prime_iff_rough_pairMax hlo hhi).mp hpr)
  set br := p % 6
  set k := p / 6
  have hp_eq : 6 * k + br = p := by have := Nat.div_add_mod p 6; dsimp only [k, br]; omega
  have htile (L : ℕ) (hLpos : 0 < L) (hL2048 : L ≤ 2048)
      (h32k : 32768 ≤ 6 * ((k / L) * L) + br) (h1536 : 1536 * L ≤ 6 * ((k / L) * L) + br) :
      let b := (k / L) * L; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
      let dg := (anchor' / 2 ^ shiftK - offset) + ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * (k - b)) / 2 ^ shiftK)
      ((2 ^ shiftK * (offset + dg) : ℕ) : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) ∧
      (logScale : ℝ) * Real.log (p : ℝ) ≤ ((2 ^ shiftK * (offset + dg + 1) + syAxisErr : ℕ) : ℝ) := by
    have hb_le : (k / L) * L ≤ k := Nat.div_mul_le_self k L
    have hp_decomp : (6 * ((k / L) * L) + br) + 6 * (k - (k / L) * L) = p := by omega
    have hiL : k - (k / L) * L < L := by
      have h1 := Nat.div_add_mod k L; rw [Nat.mul_comm] at h1; have h2 := Nat.mod_lt k hLpos; omega
    simpa only [hp_decomp] using axisDeg_linear_bounds hOff h32k (by omega) hiL hL2048 h1536
  unfold axisDeg; dsimp only
  by_cases h512k : 524288 ≤ k
  · rw [ite_eq_left h512k]; exact htile 2048 (by decide) (by decide) (by omega) (by omega)
  rw [ite_eq_right h512k]
  by_cases h256k : 262144 ≤ k
  · rw [ite_eq_left h256k]; exact htile 1024 (by decide) (by decide) (by omega) (by omega)
  rw [ite_eq_right h256k]
  by_cases h128k : 131072 ≤ k
  · rw [ite_eq_left h128k]; exact htile 512 (by decide) (by decide) (by omega) (by omega)
  rw [ite_eq_right h128k]
  by_cases h64k : 65536 ≤ k
  · rw [ite_eq_left h64k]; exact htile 256 (by decide) (by decide) (by omega) (by omega)
  rw [ite_eq_right h64k]
  by_cases h32k : 33 ≤ shiftK ∧ 32768 ≤ k
  · rw [ite_eq_left h32k]; exact htile 128 (by decide) (by decide) (by omega) (by omega)
  rw [ite_eq_right h32k]
  by_cases h16k : 34 ≤ shiftK ∧ 16384 ≤ k
  · rw [ite_eq_left h16k]; exact htile 64 (by decide) (by decide) (by omega) (by omega)
  rw [ite_eq_right h16k]
  by_cases hp32k : 196608 ≤ 6 * ((k / 256) * 256) + br
  · rw [ite_eq_left hp32k]
    have h16le : (k / 256) * 256 ≤ (k / 16) * 16 := by omega
    exact htile 16 (by decide) (by decide) (by omega) (by omega)
  · rw [ite_eq_right hp32k]
    have hs := scaledLogSound (show 0 < p by unfold cutoff at hlo; omega)
    have hsc := scaledLogSound (by decide : 0 < cutoff)
    have hgap := scaledLog_gap hpu
    have hlog : Real.log (cutoff : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hlo.le)
    have hsc_le : (scaledLog cutoff).1 ≤ (scaledLog p).1 + (logFudge + 17 * 34 + 18) := by
      have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
      have hg : ((scaledLog p).2 : ℝ) ≤ ((scaledLog p).1 : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) := by
        exact_mod_cast hgap
      have hR : ((scaledLog cutoff).1 : ℝ) ≤ ((scaledLog p).1 : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) := by
        linarith [hsc.1, hs.2, hm, hg]
      exact_mod_cast hR
    have hadd_div : offset ≤ (scaledLog p).1 / 2 ^ shiftK + 1 := by
      rw [hOff]
      by_cases hs0 : logFudge + 17 * 34 + 18 < 2 ^ shiftK
      · have hle2 : (scaledLog cutoff).1 ≤ (scaledLog p).1 + 2 ^ shiftK := by omega
        have := Nat.div_le_div_right (c := 2 ^ shiftK) hle2
        rwa [Nat.add_div_right _ (Nat.two_pow_pos shiftK)] at this
      · have hlt : (scaledLog cutoff).1 ≤ (scaledLog p).1 := by
          have hlog' : (logScale : ℝ) * Real.log (cutoff : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) ≤
              (logScale : ℝ) * Real.log (p : ℝ) := by
            have hlog_step : (1 : ℝ) / 2161 ≤ Real.log ((p : ℝ) / (cutoff : ℝ)) := by
              have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (cutoff : ℝ) / (p : ℝ) by unfold cutoff; positivity)
              rw [Real.log_div (by unfold cutoff; positivity) (by unfold cutoff at hlo; positivity)] at h1
              rw [Real.log_div (by unfold cutoff at hlo; positivity) (by unfold cutoff; positivity)]
              have hp2161 : (2161 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2161 ≤ p by unfold cutoff at hlo; omega)
              have hfrac : (cutoff : ℝ) / (p : ℝ) ≤ (2160 : ℝ) / 2161 := by
                unfold cutoff; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2161
              linarith
            rw [Real.log_div (by unfold cutoff at hlo; positivity) (by unfold cutoff; positivity)] at hlog_step
            have hmul := mul_le_mul_of_nonneg_left hlog_step (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
            rw [mul_sub] at hmul
            have hnum : ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) ≤ (logScale : ℝ) * (1 / 2161) := by
              norm_num [logScale, logFudge]
            exact le_sub_iff_add_le'.mp (hnum.trans hmul)
          have hg : ((scaledLog p).2 : ℝ) ≤ ((scaledLog p).1 : ℝ) + ((logFudge + 17 * 34 + 18 : ℕ) : ℝ) := by
            exact_mod_cast hgap
          have hR : ((scaledLog cutoff).1 : ℝ) ≤ ((scaledLog p).1 : ℝ) := by linarith [hsc.1, hs.2, hlog', hg]
          exact_mod_cast hR
        exact (Nat.div_le_div_right hlt).trans (Nat.le_succ _)
    have hq_le : (scaledLog p).1 / 2 ^ shiftK ≤ offset + syDegree shiftK offset p := by
      unfold syDegree; omega
    have hposS : 0 < 2 ^ shiftK := Nat.two_pow_pos shiftK
    constructor
    · by_cases hge : offset ≤ (scaledLog p).1 / 2 ^ shiftK
      · have heq : offset + syDegree shiftK offset p = (scaledLog p).1 / 2 ^ shiftK := by unfold syDegree; omega
        rw [heq]
        have hnat : 2 ^ shiftK * ((scaledLog p).1 / 2 ^ shiftK) ≤ (scaledLog p).1 := Nat.mul_div_le _ _
        have hnatR : ((2 ^ shiftK * ((scaledLog p).1 / 2 ^ shiftK) : ℕ) : ℝ) ≤ ((scaledLog p).1 : ℝ) := by exact_mod_cast hnat
        exact hnatR.trans hs.1
      · have hzero : syDegree shiftK offset p = 0 := by unfold syDegree; omega
        rw [hzero, Nat.add_zero, hOff]
        have hnat : 2 ^ shiftK * ((scaledLog cutoff).1 / 2 ^ shiftK) ≤ (scaledLog cutoff).1 := Nat.mul_div_le _ _
        have hnatR : ((2 ^ shiftK * ((scaledLog cutoff).1 / 2 ^ shiftK) : ℕ) : ℝ) ≤ ((scaledLog cutoff).1 : ℝ) := by exact_mod_cast hnat
        have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
        exact (hnatR.trans hsc.1).trans hm
    · have hnat : (scaledLog p).1 ≤ 2 ^ shiftK * (offset + syDegree shiftK offset p + 1) := by
        have hd := Nat.div_add_mod (scaledLog p).1 (2 ^ shiftK)
        have hm := Nat.mod_lt (scaledLog p).1 hposS
        have hle := Nat.mul_le_mul_left (2 ^ shiftK) hq_le
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h1 : ((scaledLog p).1 : ℝ) ≤ ((2 ^ shiftK * (offset + syDegree shiftK offset p + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hgR : ((scaledLog p).2 : ℝ) ≤ ((scaledLog p).1 : ℝ) + (syRoundErr : ℝ) := by exact_mod_cast hgap
      have hax : (syRoundErr : ℝ) ≤ (syAxisErr : ℝ) := by unfold syAxisErr; push_cast; linarith
      rw [Nat.cast_add]; linarith [hs.2, h1, hgR, hax]

theorem axisDeg_le_max {shiftK offset p : ℕ}
    (hs32 : 32 ≤ shiftK) (hs38 : shiftK ≤ 39)
    (hOff : offset = (scaledLog cutoff).1 / 2 ^ shiftK) (hp : p ∈ primeBox) :
    axisDeg shiftK offset p ≤ 524288 := by
  have hb := (axisDeg_bounds hOff hp).1
  obtain ⟨hlo, hhi, -⟩ := mem_primeBox.mp hp
  have hsc := (scaledLogSound (by decide : 0 < cutoff)).2
  have hgapC := scaledLog_gap (show cutoff ≤ upper by unfold cutoff upper lastBlock knotStep; decide)
  have hcut_div : (scaledLog cutoff).1 ≤ 2 ^ shiftK * (offset + 1) := by
    rw [hOff]
    have hdm := Nat.div_add_mod (scaledLog cutoff).1 (2 ^ shiftK)
    have hm := Nat.mod_lt (scaledLog cutoff).1 (Nat.two_pow_pos shiftK)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hlog_rat : Real.log (p : ℝ) - Real.log (cutoff : ℝ) ≤ 11 * (0.69314719 : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by unfold cutoff at hlo; omega)
    have hc_pos : (0 : ℝ) < (cutoff : ℝ) := by unfold cutoff; positivity
    rw [← Real.log_div hp_pos.ne' hc_pos.ne']
    have hrat : (p : ℝ) / (cutoff : ℝ) ≤ (2 : ℝ) ^ 11 := by
      rw [div_le_iff₀ hc_pos]
      have : p ≤ 2 ^ 11 * cutoff := hhi.trans (by unfold pairMax upper lastBlock knotStep cutoff; decide)
      exact_mod_cast this
    have h1 := Real.log_le_log (div_pos hp_pos hc_pos) hrat
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith [Real.log_two_lt_d9]
  have hsh38 : ((2 ^ shiftK : ℕ) : ℝ) ≤ (2 ^ 39 : ℝ) := by
    have hR : ((2 ^ shiftK : ℕ) : ℝ) ≤ ((2 ^ 39 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hs38
    rwa [show ((2 ^ 39 : ℕ) : ℝ) = (2 ^ 39 : ℝ) by norm_num] at hR
  have h1 : ((2 ^ shiftK * axisDeg shiftK offset p : ℕ) : ℝ) ≤ (logScale : ℝ) * 8 := by
    have hcutR : ((scaledLog cutoff).1 : ℝ) ≤ ((2 ^ shiftK * offset : ℕ) : ℝ) + ((2 ^ shiftK : ℕ) : ℝ) := by
      have : (scaledLog cutoff).1 ≤ 2 ^ shiftK * offset + 2 ^ shiftK := by
        simpa only [Nat.mul_add, Nat.mul_one] using hcut_div
      have hR : ((scaledLog cutoff).1 : ℝ) ≤ ((2 ^ shiftK * offset + 2 ^ shiftK : ℕ) : ℝ) := by exact_mod_cast this
      simpa only [Nat.cast_add] using hR
    have hgapR : ((scaledLog cutoff).2 : ℝ) ≤ ((scaledLog cutoff).1 : ℝ) + (syRoundErr : ℝ) := by
      exact_mod_cast hgapC
    have hsplit : ((2 ^ shiftK * (offset + axisDeg shiftK offset p) : ℕ) : ℝ) =
        ((2 ^ shiftK * offset : ℕ) : ℝ) + ((2 ^ shiftK * axisDeg shiftK offset p : ℕ) : ℝ) := by
      push_cast; ring
    rw [hsplit] at hb
    have hmul := mul_le_mul_of_nonneg_left hlog_rat (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
    rw [mul_sub] at hmul
    have hnum : (logScale : ℝ) * (11 * (0.69314719 : ℝ)) + (syRoundErr : ℝ) + (2 ^ 39 : ℝ) ≤ (logScale : ℝ) * 8 := by
      norm_num [logScale, syRoundErr, logFudge]
    have hstep : ((2 ^ shiftK * offset : ℕ) : ℝ) + ((2 ^ shiftK * axisDeg shiftK offset p : ℕ) : ℝ) ≤
        ((2 ^ shiftK * offset : ℕ) : ℝ) + (logScale : ℝ) * 8 :=
      calc ((2 ^ shiftK * offset : ℕ) : ℝ) + ((2 ^ shiftK * axisDeg shiftK offset p : ℕ) : ℝ)
          ≤ (logScale : ℝ) * Real.log (p : ℝ) := hb
        _ ≤ (logScale : ℝ) * Real.log (cutoff : ℝ) + (logScale : ℝ) * (11 * (0.69314719 : ℝ)) := sub_le_iff_le_add'.mp hmul
        _ ≤ ((scaledLog cutoff).2 : ℝ) + (logScale : ℝ) * (11 * (0.69314719 : ℝ)) := add_le_add hsc le_rfl
        _ ≤ (((scaledLog cutoff).1 : ℝ) + (syRoundErr : ℝ)) + (logScale : ℝ) * (11 * (0.69314719 : ℝ)) := add_le_add hgapR le_rfl
        _ ≤ ((((2 ^ shiftK * offset : ℕ) : ℝ) + ((2 ^ shiftK : ℕ) : ℝ)) + (syRoundErr : ℝ)) + (logScale : ℝ) * (11 * (0.69314719 : ℝ)) := add_le_add (add_le_add hcutR le_rfl) le_rfl
        _ ≤ ((((2 ^ shiftK * offset : ℕ) : ℝ) + (2 ^ 39 : ℝ)) + (syRoundErr : ℝ)) + (logScale : ℝ) * (11 * (0.69314719 : ℝ)) := add_le_add (add_le_add (add_le_add le_rfl hsh38) le_rfl) le_rfl
        _ = ((2 ^ shiftK * offset : ℕ) : ℝ) + ((logScale : ℝ) * (11 * (0.69314719 : ℝ)) + (syRoundErr : ℝ) + (2 ^ 39 : ℝ)) := by ring
        _ ≤ ((2 ^ shiftK * offset : ℕ) : ℝ) + (logScale : ℝ) * 8 := add_le_add le_rfl hnum
    exact le_of_add_le_add_left hstep
  have h2 : 2 ^ 32 * axisDeg shiftK offset p ≤ 2 ^ shiftK * axisDeg shiftK offset p :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs32)
  have h2R : ((2 ^ 32 * axisDeg shiftK offset p : ℕ) : ℝ) ≤ ((2 ^ shiftK * axisDeg shiftK offset p : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h3 : (2 ^ 32 * axisDeg shiftK offset p : ℕ) ≤ logScale * 8 := by
    have hR : ((2 ^ 32 * axisDeg shiftK offset p : ℕ) : ℝ) ≤ ((logScale * 8 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; norm_num at *; linarith
    exact_mod_cast hR
  unfold logScale at h3; omega

theorem testBit_iff_and_pow_ne_zero (w j : ℕ) :
    w.testBit j = true ↔ Nat.beq (Nat.land w (2 ^ j)) 0 = false := by
  have h1 : (Nat.land w (2 ^ j) = 0) ↔ w.testBit j = false := by
    constructor
    · intro h0
      have hb := congrArg (fun x => x.testBit j) h0
      rw [Nat.zero_testBit] at hb
      change (w &&& 2 ^ j).testBit j = false at hb
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at hb
      exact hb
    · intro hf
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.zero_testBit]
      change (w &&& 2 ^ j).testBit i = false
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hij : j = i
      · subst hij; rw [hf]; rfl
      · simp [hij]
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq, h1]
  cases w.testBit j <;> simp

theorem collect4_eq (f : ℕ → ℕ) (base w : ℕ) :
    collect4 f base w = ∑ i ∈ Finset.range 4, if w.testBit i then f (base + i) else 0 := by
  unfold collect4
  by_cases hw : w = 0
  · subst hw; rw [show Nat.beq 0 0 = true from rfl]; simp
  · rw [show Nat.beq w 0 = false from Bool.eq_false_iff.mpr fun h => hw (Nat.eq_of_beq_eq_true h)]
    dsimp only
    have hbit (j : ℕ) (x : ℕ) :
        Bool.rec (motive := fun _ => ℕ) x 0 (Nat.beq (Nat.land w (2 ^ j)) 0) = if w.testBit j = true then x else 0 := by
      cases hb : w.testBit j
      · have htrue : Nat.beq (Nat.land w (2 ^ j)) 0 = true := by
          have := (testBit_iff_and_pow_ne_zero w j).not.mp (by rw [hb]; decide)
          cases hc : Nat.beq (Nat.land w (2 ^ j)) 0 <;> simp_all
        rw [htrue]; rfl
      · have hfalse := (testBit_iff_and_pow_ne_zero w j).mp hb
        rw [hfalse]; rfl
    have h0 := hbit 0 (f base)
    have h1 := hbit 1 (f (base + 1))
    have h2 := hbit 2 (f (base + 2))
    have h3 := hbit 3 (f (base + 3))
    change (Bool.rec (motive := fun _ => ℕ) (f base) 0 (Nat.beq (Nat.land w (2 ^ 0)) 0) +
            Bool.rec (motive := fun _ => ℕ) (f (base + 1)) 0 (Nat.beq (Nat.land w (2 ^ 1)) 0)) +
           (Bool.rec (motive := fun _ => ℕ) (f (base + 2)) 0 (Nat.beq (Nat.land w (2 ^ 2)) 0) +
            Bool.rec (motive := fun _ => ℕ) (f (base + 3)) 0 (Nat.beq (Nat.land w (2 ^ 3)) 0)) = _
    rw [h0, h1, h2, h3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero]
    omega

theorem collectDouble_eq {n : ℕ} {col : (ℕ → ℕ) → ℕ → ℕ → ℕ}
    (hcol : ∀ f base w, col f base w = ∑ i ∈ Finset.range n, if w.testBit i then f (base + i) else 0)
    (f : ℕ → ℕ) (base w : ℕ) :
    Bool.rec (Nat.add (col f base (Nat.land w (2 ^ n - 1))) (col f (Nat.add base n) (Nat.shiftRight w n))) 0 (Nat.beq w 0) =
      ∑ i ∈ Finset.range (n + n), if w.testBit i then f (base + i) else 0 := by
  by_cases hw : w = 0
  · subst hw; rw [show Nat.beq 0 0 = true from rfl]; simp
  · rw [show Nat.beq w 0 = false from Bool.eq_false_iff.mpr fun h => hw (Nat.eq_of_beq_eq_true h)]
    change col f base (Nat.land w (2 ^ n - 1)) + col f (base + n) (Nat.shiftRight w n) = _
    rw [hcol, hcol, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      have hb : (Nat.land w (2 ^ n - 1)).testBit i = w.testBit i := by
        change (w &&& (2 ^ n - 1)).testBit i = _
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi', Bool.and_true]
      rw [hb]
    · apply Finset.sum_congr rfl; intro i _
      have hb : (Nat.shiftRight w n).testBit i = w.testBit (n + i) := by
        change (w >>> n).testBit i = _; exact Nat.testBit_shiftRight w
      rw [hb, Nat.add_assoc]

theorem collect8_eq (f : ℕ → ℕ) (base w : ℕ) :
    collect8 f base w = ∑ i ∈ Finset.range 8, if w.testBit i then f (base + i) else 0 :=
  collectDouble_eq (n := 4) collect4_eq f base w

theorem collect16_eq (f : ℕ → ℕ) (base w : ℕ) :
    collect16 f base w = ∑ i ∈ Finset.range 16, if w.testBit i then f (base + i) else 0 :=
  collectDouble_eq (n := 8) collect8_eq f base w

theorem collect32_eq (f : ℕ → ℕ) (base w : ℕ) :
    collect32 f base w = ∑ i ∈ Finset.range 32, if w.testBit i then f (base + i) else 0 :=
  collectDouble_eq (n := 16) collect16_eq f base w

theorem collect64_eq (f : ℕ → ℕ) (base w : ℕ) :
    collect64 f base w = ∑ i ∈ Finset.range 64, if w.testBit i then f (base + i) else 0 :=
  collectDouble_eq (n := 32) collect32_eq f base w

theorem collect128_eq (f : ℕ → ℕ) (base w : ℕ) :
    collect128 f base w = ∑ i ∈ Finset.range 128, if w.testBit i then f (base + i) else 0 :=
  collectDouble_eq (n := 64) collect64_eq f base w

theorem collect256_eq (f : ℕ → ℕ) (base w : ℕ) :
    collect256 f base w = ∑ i ∈ Finset.range 256, if w.testBit i then f (base + i) else 0 :=
  collectDouble_eq (n := 128) collect128_eq f base w

theorem mergePolyB_sound {degBits dL pL dR pR : ℕ}
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α)
    (hk : ∀ d p, p * 2 ^ (degBits * d) = pL * 2 ^ (degBits * dL) + pR * 2 ^ (degBits * dR) → P (k d p)) :
    P (mergePolyB degBits dL pL dR pR k) := by
  unfold mergePolyB
  by_cases hL : pL = 0
  · subst hL; rw [show Nat.beq 0 0 = true from rfl]; exact hk dR pR (by simp)
  · rw [show Nat.beq pL 0 = false from Bool.eq_false_iff.mpr fun h => hL (Nat.eq_of_beq_eq_true h)]
    by_cases hR : pR = 0
    · subst hR; rw [show Nat.beq 0 0 = true from rfl]; exact hk dL pL (by simp)
    · rw [show Nat.beq pR 0 = false from Bool.eq_false_iff.mpr fun h => hR (Nat.eq_of_beq_eq_true h)]
      by_cases hle : dL ≤ dR
      · rw [show Nat.ble dL dR = true from Nat.ble_eq.mpr hle]
        apply hk
        change (pL + (pR <<< (degBits * (dR - dL)))) * 2 ^ (degBits * dL) = _
        rw [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hle]
      · rw [show Nat.ble dL dR = false from Bool.eq_false_iff.mpr fun h => hle (Nat.ble_eq.mp h)]
        apply hk
        change (pR + (pL <<< (degBits * (dL - dR)))) * 2 ^ (degBits * dR) = _
        rw [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.add_comm]

def polyTerm (q degBits shiftK offset cBitTbl p : ℕ) : ℕ :=
  2 ^ (degBits * axisDeg shiftK offset p + cBitOf cBitTbl (p % q))

theorem packExact16_sound (ht : LogTableOK)
    {q degBits shiftK offset cBitTbl branch base bits : ℕ}
    (hs32 : 32 ≤ shiftK) (hbr : branch = 1 ∨ branch = 5) (h16 : 16 ∣ base)
    (hltLim : base + 16 ≤ if shiftK = 32 then 65536 else if shiftK = 33 then 32768 else 16384)
    (hSmall : 6 * ((base / 256) * 256) + branch < 196608)
    (hEnd : ∀ i < 16, bits.testBit i = true → 6 * (base + i) + branch ≤ upper)
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α)
    (hk : ∀ d p, p * 2 ^ (degBits * d) =
      (∑ i ∈ Finset.range 16, if bits.testBit i then polyTerm q degBits shiftK offset cBitTbl (6 * (base + i) + branch) else 0) →
      P (k d p)) :
    P (packExact16 q degBits shiftK offset cBitTbl branch base bits k) := by
  unfold packExact16
  by_cases hb0 : bits = 0
  · subst hb0; rw [show Nat.beq 0 0 = true from rfl]; exact hk 0 0 (by simp)
  · rw [show Nat.beq bits 0 = false from Bool.eq_false_iff.mpr fun h => hb0 (Nat.eq_of_beq_eq_true h)]
    dsimp only
    apply hk
    rw [collect16_eq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i hi
    have hi16 := Finset.mem_range.mp hi
    by_cases hbit : bits.testBit i = true
    · rw [ite_eq_left hbit, ite_eq_left hbit]
      simp only [Nat.zero_add]
      set p0 := 6 * base + branch
      set p := 6 * (base + i) + branch
      have hp_eq : p0 + 6 * i = p := by dsimp only [p0, p]; omega
      have hrmod : (p0 % q + 6 * i) % q = p % q := by rw [Nat.mod_add_mod, hp_eq]
      have hdiv6 : p / 6 = base + i := by dsimp only [p]; rcases hbr with rfl | rfl <;> omega
      have hmod6 : p % 6 = branch := by dsimp only [p]; rcases hbr with rfl | rfl <;> omega
      have hb256_eq : (base + i) / 256 = base / 256 := by
        obtain ⟨m, rfl⟩ := h16; omega
      have hax : axisDeg shiftK offset p = syDegree shiftK offset p := by
        have hlt64 : base + i < 65536 := by split_ifs at hltLim <;> omega
        have hnot128 : ¬(33 ≤ shiftK ∧ 32768 ≤ base + i) := by split_ifs at hltLim <;> omega
        have hnot64 : ¬(34 ≤ shiftK ∧ 16384 ≤ base + i) := by split_ifs at hltLim <;> omega
        unfold axisDeg
        dsimp only
        rw [hdiv6, hmod6, hb256_eq]
        rw [ite_eq_right (by omega : ¬(524288 ≤ base + i)),
            ite_eq_right (by omega : ¬(262144 ≤ base + i)),
            ite_eq_right (by omega : ¬(131072 ≤ base + i)),
            ite_eq_right (by omega : ¬(65536 ≤ base + i)),
            ite_eq_right hnot128,
            ite_eq_right hnot64,
            ite_eq_right (by omega : ¬(196608 ≤ 6 * (base / 256 * 256) + branch))]
      have hdg_ge : syDegree shiftK offset p0 - 1 ≤ syDegree shiftK offset p :=
        syDegree_sub_one_le hs32 (by dsimp only [p0]; rcases hbr with rfl | rfl <;> omega)
          (by omega) (hEnd i hi16 hbit)
      unfold polyTerm
      change (1 <<< (degBits * (syFastDeg shiftK offset (p0 + 6 * i) - (syFastDeg shiftK offset p0 - 1)) +
        cBitOf cBitTbl ((p0 % q + 6 * i) % q))) * 2 ^ (degBits * (syFastDeg shiftK offset p0 - 1)) = _
      rw [Nat.one_shiftLeft, ← pow_add, hp_eq, hrmod, syFastDeg_eq ht, syFastDeg_eq ht, hax]
      congr 1
      have hsub : degBits * (syDegree shiftK offset p - (syDegree shiftK offset p0 - 1)) +
          degBits * (syDegree shiftK offset p0 - 1) = degBits * syDegree shiftK offset p := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdg_ge]
      omega
    · rw [ite_eq_right hbit, ite_eq_right hbit, Nat.zero_mul]

theorem packAxis_sound (ht : LogTableOK)
    {L : ℕ} {col : (ℕ → ℕ) → ℕ → ℕ → ℕ}
    (hcol : ∀ f base w, col f base w = ∑ i ∈ Finset.range L, if w.testBit i then f (base + i) else 0)
    {q degBits shiftK strideMask offset cBitTbl branch base bits : ℕ}
    (hMask : strideMask = 2 ^ shiftK - 1) (_hbr : branch = 1 ∨ branch = 5)
    (hAx : ∀ i < L, bits.testBit i = true →
      let p0 := 6 * base + branch
      let anchor' := (scaledLog p0).1 - curvErr
      axisDeg shiftK offset (6 * (base + i) + branch) =
        (anchor' / 2 ^ shiftK - offset) +
          ((anchor' % 2 ^ shiftK + (6 * (logScale / p0)) * i) / 2 ^ shiftK))
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α)
    (hk : ∀ d p, p * 2 ^ (degBits * d) =
      (∑ i ∈ Finset.range L, if bits.testBit i then polyTerm q degBits shiftK offset cBitTbl (6 * (base + i) + branch) else 0) →
      P (k d p)) :
    P (packAxis col q degBits shiftK strideMask offset cBitTbl branch base bits k) := by
  unfold packAxis
  by_cases hb0 : bits = 0
  · subst hb0; rw [show Nat.beq 0 0 = true from rfl]; exact hk 0 0 (by simp)
  · rw [show Nat.beq bits 0 = false from Bool.eq_false_iff.mpr fun h => hb0 (Nat.eq_of_beq_eq_true h)]
    dsimp only
    apply hk
    rw [hcol, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i hi
    have hiL := Finset.mem_range.mp hi
    by_cases hbit : bits.testBit i = true
    · rw [ite_eq_left hbit, ite_eq_left hbit]
      simp only [Nat.zero_add]
      set p0 := 6 * base + branch
      set p := 6 * (base + i) + branch
      have hp_eq : p0 + 6 * i = p := by dsimp only [p0, p]; omega
      have hrmod : (p0 % q + 6 * i) % q = p % q := by rw [Nat.mod_add_mod, hp_eq]
      have hax := hAx i hiL hbit
      dsimp only at hax
      unfold polyTerm
      change (1 <<< (degBits * (((((fastLogLo p0 - curvErr) &&& strideMask) + (6 * (logScale / p0)) * i) >>> shiftK)) +
        cBitOf cBitTbl ((p0 % q + 6 * i) % q))) *
        2 ^ (degBits * (((fastLogLo p0 - curvErr) >>> shiftK) - offset)) = _
      rw [Nat.one_shiftLeft, ← pow_add, hrmod, fastLogLo_eq ht, hMask, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hax]
      congr 1; ring
    · rw [ite_eq_right hbit, ite_eq_right hbit, Nat.zero_mul]

theorem pack16x4_sound {α : Sort u} {degBits base w : ℕ}
    {leaf : ℕ → ℕ → (ℕ → ℕ → α) → α} {g : ℕ → ℕ}
    (hleaf : ∀ (b sub : ℕ), (∀ j, 16 ≤ j → sub.testBit j = false) → (b = base ∨ b = base + 16 ∨ b = base + 32 ∨ b = base + 48) →
      (∀ j < 16, sub.testBit j = w.testBit (b - base + j)) →
      ∀ (k : ℕ → ℕ → α) (P : α → Prop),
      (∀ d p, p * 2 ^ (degBits * d) = (∑ i ∈ Finset.range 16, if sub.testBit i then g (b + i) else 0) → P (k d p)) →
      P (leaf b sub k))
    (hw64 : ∀ j, 64 ≤ j → w.testBit j = false)
    {P : α → Prop} (k : ℕ → ℕ → α)
    (hk : ∀ d p, p * 2 ^ (degBits * d) = (∑ i ∈ Finset.range 64, if w.testBit i then g (base + i) else 0) → P (k d p)) :
    P (pack16x4 leaf degBits base w k) := by
  unfold pack16x4
  by_cases hw0 : w = 0
  · subst hw0; rw [show Nat.beq 0 0 = true from rfl]; exact hk 0 0 (by simp)
  · rw [show Nat.beq w 0 = false from Bool.eq_false_iff.mpr fun h => hw0 (Nat.eq_of_beq_eq_true h)]
    have hslice (s : ℕ) :
        (∀ j, 16 ≤ j → (Nat.land (Nat.shiftRight w s) 65535).testBit j = false) ∧
        (∀ j < 16, (Nat.land (Nat.shiftRight w s) 65535).testBit j = w.testBit (s + j)) := by
      constructor
      · intro j hj
        change ((w >>> s) &&& (2 ^ 16 - 1)).testBit j = false
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega), Bool.and_false]
      · intro j hj
        change ((w >>> s) &&& (2 ^ 16 - 1)).testBit j = _
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true, Nat.testBit_shiftRight]
    have h0 := hslice 0; have h1 := hslice 16; have h2 := hslice 32
    have h3a : ∀ j, 16 ≤ j → (Nat.shiftRight w 48).testBit j = false := by
      intro j hj; change (w >>> 48).testBit j = false; rw [Nat.testBit_shiftRight]; exact hw64 (48 + j) (by omega)
    have h3b : ∀ j < 16, (Nat.shiftRight w 48).testBit j = w.testBit (48 + j) :=
      fun j _ => by change (w >>> 48).testBit j = _; exact Nat.testBit_shiftRight w
    have h0a : ∀ j, 16 ≤ j → (Nat.land w 65535).testBit j = false := h0.1
    have h0b : ∀ j < 16, (Nat.land w 65535).testBit j = w.testBit j := fun j hj =>
      (h0.2 j hj).trans (by rw [Nat.zero_add])
    refine hleaf base (Nat.land w 65535) h0a (Or.inl rfl) (fun j hj => by rw [Nat.sub_self, Nat.zero_add]; exact h0b j hj) _ P fun d0 p0 hp0 => ?_
    refine hleaf (base + 16) _ h1.1 (Or.inr (Or.inl rfl)) (fun j hj => by rw [Nat.add_sub_cancel_left]; exact h1.2 j hj) _ P fun d1 p1 hp1 => ?_
    refine hleaf (base + 32) _ h2.1 (Or.inr (Or.inr (Or.inl rfl))) (fun j hj => by rw [Nat.add_sub_cancel_left]; exact h2.2 j hj) _ P fun d2 p2 hp2 => ?_
    refine hleaf (base + 48) _ h3a (Or.inr (Or.inr (Or.inr rfl))) (fun j hj => by rw [Nat.add_sub_cancel_left]; exact h3b j hj) _ P fun d3 p3 hp3 => ?_
    refine mergePolyB_sound P _ fun da pa hpa => ?_
    refine mergePolyB_sound P _ fun db pb hpb => ?_
    refine mergePolyB_sound P k fun dAll pAll hpAll => hk dAll pAll ?_
    rw [hpAll, hpa, hpb, hp0, hp1, hp2, hp3]
    have e0 : (∑ i ∈ Finset.range 16, if (Nat.land w 65535).testBit i then g (base + i) else 0) =
        ∑ i ∈ Finset.range 16, if w.testBit i then g (base + i) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h0b i (Finset.mem_range.mp hi)]
    have e1 : (∑ i ∈ Finset.range 16, if (Nat.land (Nat.shiftRight w 16) 65535).testBit i then g (base + 16 + i) else 0) =
        ∑ i ∈ Finset.range 16, if w.testBit (16 + i) then g (base + (16 + i)) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h1.2 i (Finset.mem_range.mp hi), Nat.add_assoc]
    have e2 : (∑ i ∈ Finset.range 16, if (Nat.land (Nat.shiftRight w 32) 65535).testBit i then g (base + 32 + i) else 0) =
        ∑ i ∈ Finset.range 16, if w.testBit (32 + i) then g (base + (32 + i)) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h2.2 i (Finset.mem_range.mp hi), Nat.add_assoc]
    have e3 : (∑ i ∈ Finset.range 16, if (Nat.shiftRight w 48).testBit i then g (base + 48 + i) else 0) =
        ∑ i ∈ Finset.range 16, if w.testBit (48 + i) then g (base + (48 + i)) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h3b i (Finset.mem_range.mp hi), Nat.add_assoc]
    rw [e0, e1, e2, e3]
    have s1 := Finset.sum_range_add (fun i => if w.testBit i then g (base + i) else 0) 16 16
    have s2 := Finset.sum_range_add (fun i => if w.testBit i then g (base + i) else 0) 32 16
    have s3 := Finset.sum_range_add (fun i => if w.testBit i then g (base + i) else 0) 48 16
    rw [show (16 + 16 : ℕ) = 32 from rfl] at s1
    rw [show (32 + 16 : ℕ) = 48 from rfl] at s2
    rw [show (48 + 16 : ℕ) = 64 from rfl] at s3
    omega

theorem pack64x4_sound {α : Sort u} {degBits base w : ℕ}
    {leaf : ℕ → ℕ → (ℕ → ℕ → α) → α} {g : ℕ → ℕ}
    (hleaf : ∀ (b sub : ℕ), (∀ j, 64 ≤ j → sub.testBit j = false) → (b = base ∨ b = base + 64 ∨ b = base + 128 ∨ b = base + 192) →
      (∀ j < 64, sub.testBit j = w.testBit (b - base + j)) →
      ∀ (k : ℕ → ℕ → α) (P : α → Prop),
      (∀ d p, p * 2 ^ (degBits * d) = (∑ i ∈ Finset.range 64, if sub.testBit i then g (b + i) else 0) → P (k d p)) →
      P (leaf b sub k))
    (hw256 : ∀ j, 256 ≤ j → w.testBit j = false)
    {P : α → Prop} (k : ℕ → ℕ → α)
    (hk : ∀ d p, p * 2 ^ (degBits * d) = (∑ i ∈ Finset.range 256, if w.testBit i then g (base + i) else 0) → P (k d p)) :
    P (pack64x4 leaf degBits base w k) := by
  unfold pack64x4
  by_cases hw0 : w = 0
  · subst hw0; rw [show Nat.beq 0 0 = true from rfl]; exact hk 0 0 (by simp)
  · rw [show Nat.beq w 0 = false from Bool.eq_false_iff.mpr fun h => hw0 (Nat.eq_of_beq_eq_true h)]
    have hslice (s : ℕ) :
        (∀ j, 64 ≤ j → (Nat.land (Nat.shiftRight w s) 0xffffffffffffffff).testBit j = false) ∧
        (∀ j < 64, (Nat.land (Nat.shiftRight w s) 0xffffffffffffffff).testBit j = w.testBit (s + j)) := by
      constructor
      · intro j hj
        change ((w >>> s) &&& (2 ^ 64 - 1)).testBit j = false
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega), Bool.and_false]
      · intro j hj
        change ((w >>> s) &&& (2 ^ 64 - 1)).testBit j = _
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true, Nat.testBit_shiftRight]
    have h0 := hslice 0; have h1 := hslice 64; have h2 := hslice 128
    have h3a : ∀ j, 64 ≤ j → (Nat.shiftRight w 192).testBit j = false := by
      intro j hj; change (w >>> 192).testBit j = false; rw [Nat.testBit_shiftRight]; exact hw256 (192 + j) (by omega)
    have h3b : ∀ j < 64, (Nat.shiftRight w 192).testBit j = w.testBit (192 + j) :=
      fun j _ => by change (w >>> 192).testBit j = _; exact Nat.testBit_shiftRight w
    have h0a : ∀ j, 64 ≤ j → (Nat.land w 0xffffffffffffffff).testBit j = false := h0.1
    have h0b : ∀ j < 64, (Nat.land w 0xffffffffffffffff).testBit j = w.testBit j := fun j hj =>
      (h0.2 j hj).trans (by rw [Nat.zero_add])
    refine hleaf base (Nat.land w 0xffffffffffffffff) h0a (Or.inl rfl) (fun j hj => by rw [Nat.sub_self, Nat.zero_add]; exact h0b j hj) _ P fun d0 p0 hp0 => ?_
    refine hleaf (base + 64) _ h1.1 (Or.inr (Or.inl rfl)) (fun j hj => by rw [Nat.add_sub_cancel_left]; exact h1.2 j hj) _ P fun d1 p1 hp1 => ?_
    refine hleaf (base + 128) _ h2.1 (Or.inr (Or.inr (Or.inl rfl))) (fun j hj => by rw [Nat.add_sub_cancel_left]; exact h2.2 j hj) _ P fun d2 p2 hp2 => ?_
    refine hleaf (base + 192) _ h3a (Or.inr (Or.inr (Or.inr rfl))) (fun j hj => by rw [Nat.add_sub_cancel_left]; exact h3b j hj) _ P fun d3 p3 hp3 => ?_
    refine mergePolyB_sound P _ fun da pa hpa => ?_
    refine mergePolyB_sound P _ fun db pb hpb => ?_
    refine mergePolyB_sound P k fun dAll pAll hpAll => hk dAll pAll ?_
    rw [hpAll, hpa, hpb, hp0, hp1, hp2, hp3]
    have e0 : (∑ i ∈ Finset.range 64, if (Nat.land w 0xffffffffffffffff).testBit i then g (base + i) else 0) =
        ∑ i ∈ Finset.range 64, if w.testBit i then g (base + i) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h0b i (Finset.mem_range.mp hi)]
    have e1 : (∑ i ∈ Finset.range 64, if (Nat.land (Nat.shiftRight w 64) 0xffffffffffffffff).testBit i then g (base + 64 + i) else 0) =
        ∑ i ∈ Finset.range 64, if w.testBit (64 + i) then g (base + (64 + i)) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h1.2 i (Finset.mem_range.mp hi), Nat.add_assoc]
    have e2 : (∑ i ∈ Finset.range 64, if (Nat.land (Nat.shiftRight w 128) 0xffffffffffffffff).testBit i then g (base + 128 + i) else 0) =
        ∑ i ∈ Finset.range 64, if w.testBit (128 + i) then g (base + (128 + i)) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h2.2 i (Finset.mem_range.mp hi), Nat.add_assoc]
    have e3 : (∑ i ∈ Finset.range 64, if (Nat.shiftRight w 192).testBit i then g (base + 192 + i) else 0) =
        ∑ i ∈ Finset.range 64, if w.testBit (192 + i) then g (base + (192 + i)) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [h3b i (Finset.mem_range.mp hi), Nat.add_assoc]
    rw [e0, e1, e2, e3]
    have s1 := Finset.sum_range_add (fun i => if w.testBit i then g (base + i) else 0) 64 64
    have s2 := Finset.sum_range_add (fun i => if w.testBit i then g (base + i) else 0) 128 64
    have s3 := Finset.sum_range_add (fun i => if w.testBit i then g (base + i) else 0) 192 64
    rw [show (64 + 64 : ℕ) = 128 from rfl] at s1
    rw [show (128 + 64 : ℕ) = 192 from rfl] at s2
    rw [show (192 + 64 : ℕ) = 256 from rfl] at s3
    omega

theorem v4_packTileSmall_sound (ht : LogTableOK)
    {q degBits shiftK strideMask offset cBitTbl branch base bits : ℕ}
    (hs32 : 32 ≤ shiftK) (hMask : strideMask = 2 ^ shiftK - 1) (hbr : branch = 1 ∨ branch = 5)
    (h256 : 256 ∣ base) (hltLim : base + 256 ≤ if shiftK = 32 then 65536 else if shiftK = 33 then 32768 else 16384)
    (hbits256 : ∀ j, 256 ≤ j → bits.testBit j = false)
    (hEnd : ∀ i < 256, bits.testBit i = true → 6 * (base + i) + branch ≤ upper)
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α)
    (hk : ∀ d p, p * 2 ^ (degBits * d) =
      (∑ i ∈ Finset.range 256, if bits.testBit i then polyTerm q degBits shiftK offset cBitTbl (6 * (base + i) + branch) else 0) →
      P (k d p)) :
    P (v4_packTileSmall q degBits shiftK strideMask offset cBitTbl branch base bits k) := by
  unfold v4_packTileSmall
  by_cases hb0 : bits = 0
  · subst hb0; rw [show Nat.beq 0 0 = true from rfl]; exact hk 0 0 (by simp)
  · rw [show Nat.beq bits 0 = false from Bool.eq_false_iff.mpr fun h => hb0 (Nat.eq_of_beq_eq_true h)]
    dsimp only
    obtain ⟨m, rfl⟩ := h256
    set p256 := 6 * (256 * m) + branch
    change P (Bool.rec _ _ (Nat.ble 196608 p256))
    by_cases h32k : 196608 ≤ p256
    · rw [show Nat.ble 196608 p256 = true from Nat.ble_eq.mpr h32k]
      refine pack64x4_sound (g := fun t => polyTerm q degBits shiftK offset cBitTbl (6 * t + branch)) ?_ hbits256 k hk
      intro b64 sub64 hsub64 hb64 _ k64 P64 hk64
      refine pack16x4_sound (g := fun t => polyTerm q degBits shiftK offset cBitTbl (6 * t + branch)) ?_ hsub64 k64 hk64
      intro b16 sub16 _ hb16 _ k16 P16 hk16
      refine packAxis_sound ht collect16_eq hMask hbr ?_ P16 k16 hk16
      intro i hi _
      unfold axisDeg; dsimp only
      have hdiv6 : (6 * (b16 + i) + branch) / 6 = b16 + i := by rcases hbr with rfl | rfl <;> omega
      have hmod6 : (6 * (b16 + i) + branch) % 6 = branch := by rcases hbr with rfl | rfl <;> omega
      have h256b : (b16 + i) / 256 * 256 = 256 * m := by
        rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> omega
      have h16b : (b16 + i) / 16 * 16 = b16 := by
        rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> omega
      have hlt64 : b16 + i < 65536 := by
        rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> split_ifs at hltLim <;> omega
      have hnot128 : ¬(33 ≤ shiftK ∧ 32768 ≤ b16 + i) := by
        rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> split_ifs at hltLim <;> omega
      have hnot64 : ¬(34 ≤ shiftK ∧ 16384 ≤ b16 + i) := by
        rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> split_ifs at hltLim <;> omega
      rw [hdiv6, hmod6,
          ite_eq_right (by omega : ¬(524288 ≤ b16 + i)),
          ite_eq_right (by omega : ¬(262144 ≤ b16 + i)),
          ite_eq_right (by omega : ¬(131072 ≤ b16 + i)),
          ite_eq_right (by omega : ¬(65536 ≤ b16 + i)),
          ite_eq_right hnot128,
          ite_eq_right hnot64,
          h256b, ite_eq_left h32k, h16b, Nat.add_sub_cancel_left]
    · rw [show Nat.ble 196608 p256 = false from Bool.eq_false_iff.mpr fun h => h32k (Nat.ble_eq.mp h)]
      refine pack64x4_sound (g := fun t => polyTerm q degBits shiftK offset cBitTbl (6 * t + branch)) ?_ hbits256 k hk
      intro b64 sub64 hsub64 hb64 hsub64_bit k64 P64 hk64
      refine pack16x4_sound (g := fun t => polyTerm q degBits shiftK offset cBitTbl (6 * t + branch)) ?_ hsub64 k64 hk64
      intro b16 sub16 _ hb16 hsub16_bit k16 P16 hk16
      have hEnd16 : ∀ i < 16, sub16.testBit i = true → 6 * (b16 + i) + branch ≤ upper := by
        intro i hi hbit
        have h64 : sub64.testBit (b16 - b64 + i) = true := by rw [← hsub16_bit i hi]; exact hbit
        have h256bit : bits.testBit (b64 - 256 * m + (b16 - b64 + i)) = true := by
          rw [← hsub64_bit (b16 - b64 + i) (by rcases hb16 with rfl | rfl | rfl | rfl <;> omega)]; exact h64
        have hidx : 256 * m + (b64 - 256 * m + (b16 - b64 + i)) = b16 + i := by
          rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> omega
        rw [← hidx]; exact hEnd _ (by rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> omega) h256bit
      have h16_b : 16 ∣ b16 := by
        rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> omega
      have hlt16 : b16 + 16 ≤ if shiftK = 32 then 65536 else if shiftK = 33 then 32768 else 16384 := by
        rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> split_ifs at hltLim ⊢ <;> omega
      have hSm16 : 6 * ((b16 / 256) * 256) + branch < 196608 := by
        have h256eq : (b16 / 256) * 256 = 256 * m := by
          rcases hb64 with rfl | rfl | rfl | rfl <;> rcases hb16 with rfl | rfl | rfl | rfl <;> omega
        rw [h256eq]; omega
      exact packExact16_sound ht hs32 hbr h16_b hlt16 hSm16 hEnd16 P16 k16 hk16

theorem v4_buildPolySmall_sound (ht : LogTableOK)
    {q degBits shiftK strideMask offset cBitTbl branch : ℕ}
    (hs32 : 32 ≤ shiftK) (hMask : strideMask = 2 ^ shiftK - 1) (hbr : branch = 1 ∨ branch = 5) (d : ℕ) :
    ∀ (base w : ℕ), 256 ∣ base → base + 2 ^ (8 + d) ≤ (if shiftK = 32 then 65536 else if shiftK = 33 then 32768 else 16384) →
      (∀ j, 2 ^ (8 + d) ≤ j → w.testBit j = false) →
      (∀ i < 2 ^ (8 + d), w.testBit i = true → 6 * (base + i) + branch ≤ upper) →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α),
        (∀ d' p', p' * 2 ^ (degBits * d') =
          (∑ i ∈ Finset.range (2 ^ (8 + d)), if w.testBit i then polyTerm q degBits shiftK offset cBitTbl (6 * (base + i) + branch) else 0) →
          P (k d' p')) →
        P (v4_buildPolySmall q degBits shiftK strideMask offset cBitTbl branch d base w k) := by
  induction d with
  | zero =>
    intro base w h256 hltLim hw hEnd α P k hk
    change P (v4_packTileSmall q degBits shiftK strideMask offset cBitTbl branch base w k)
    exact v4_packTileSmall_sound ht hs32 hMask hbr h256 hltLim hw hEnd P k hk
  | succ d ih =>
    intro base w h256 hltLim hw hEnd α P k hk
    change P (Bool.rec
      (let half := Nat.shiftLeft 1 (Nat.add 8 d)
       let lo := Nat.land w (Nat.sub (Nat.shiftLeft 1 half) 1)
       let hi := Nat.shiftRight w half
       brk (v4_buildPolySmall q degBits shiftK strideMask offset cBitTbl branch d base lo fun dL pL =>
         brk (v4_buildPolySmall q degBits shiftK strideMask offset cBitTbl branch d (Nat.add base half) hi fun dR pR =>
           mergePolyB degBits dL pL dR pR k)))
      (k 0 0) (Nat.beq w 0))
    by_cases hw0 : w = 0
    · subst hw0; rw [show Nat.beq 0 0 = true from rfl]; exact hk 0 0 (by simp)
    · rw [show Nat.beq w 0 = false from Bool.eq_false_iff.mpr fun h => hw0 (Nat.eq_of_beq_eq_true h)]
      dsimp only; simp only [brk_eq, shiftLeft_one_eq]
      set half := 2 ^ (8 + d)
      have hpow : 2 ^ (8 + (d + 1)) = half + half := by
        dsimp only [half]; rw [show 8 + (d + 1) = (8 + d) + 1 by omega, pow_succ]; ring
      rw [hpow] at hltLim
      have h256_half : 256 ∣ half := by dsimp only [half]; rw [pow_add]; exact dvd_mul_right (2 ^ 8) (2 ^ d)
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
      have hltL : base + half ≤ (if shiftK = 32 then 65536 else if shiftK = 33 then 32768 else 16384) :=
        (Nat.add_le_add_left (Nat.le_add_right half half) base).trans hltLim
      have hltR : base + half + half ≤ (if shiftK = 32 then 65536 else if shiftK = 33 then 32768 else 16384) := by rwa [Nat.add_assoc]
      refine ih base _ h256 hltL hlo_hi
        (fun i hi hb => hEnd i (by omega) (by rwa [← hlo_bit i hi])) P _ fun dL pL hpL => ?_
      refine ih (base + half) _ (dvd_add h256 h256_half) hltR hhi_hi
        (fun i hi hb => by rw [Nat.add_assoc]; exact hEnd (half + i) (by omega) (by rwa [← hhi_bit i hi])) P _ fun dR pR hpR => ?_
      refine mergePolyB_sound P k fun dAll pAll hpAll => hk dAll pAll ?_
      rw [hpAll, hpL, hpR, hpow, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro i hi; rw [hlo_bit i (Finset.mem_range.mp hi)]
      · apply Finset.sum_congr rfl; intro i hi; rw [hhi_bit i (Finset.mem_range.mp hi), Nat.add_assoc]

theorem checkKBZoneGroupGo_cover {jB kbSt : ℕ} {specs : List KBZoneSpec} (hkbSt : 0 < kbSt) :
    ∀ (fuel j0 : ℕ),
      checkKBZoneGroupGo jB kbSt specs fuel j0 = true →
      ∀ sp ∈ specs, ∀ g, j0 ≤ g → g < jB →
        ∃ c0 c1 : ℕ,
          j0 ≤ c0 ∧ (c0 - j0) % kbSt = 0 ∧
          c1 = Nat.min jB (c0 + kbSt) ∧
          c0 ≤ g ∧ g < c1 ∧ c1 ≤ jB ∧
          checkKBZoneAtLog (knot c0) (fastLogHiKnot (knot c1)) c1 sp = true
  | 0, j0, h, _, _, g, hg0, hgB => by
    unfold checkKBZoneGroupGo at h
    have := Nat.ble_eq.mp h; omega
  | fuel + 1, j0, h, sp, hsp, g, hg0, hgB => by
    unfold checkKBZoneGroupGo at h
    have hnot : Nat.ble jB j0 = false := Bool.eq_false_iff.mpr fun hb => by have := Nat.ble_eq.mp hb; omega
    rw [hnot] at h; dsimp only at h
    have haddN (a b : ℕ) : Nat.add a b = a + b := rfl
    simp only [forceNat_eq, minFast_eq, haddN] at h
    set j1 := Nat.min jB (j0 + kbSt)
    have hj0_lt : j0 < j1 := by unfold j1 Nat.min; omega
    have hj1_le : j1 ≤ jB := by unfold j1 Nat.min; omega
    cases hall : specs.all (checkKBZoneAtLog (knot j0) (fastLogHiKnot (knot j1)) j1) with
    | false => rw [hall] at h; cases h
    | true =>
      rw [hall] at h; dsimp only at h
      by_cases hg1 : g < j1
      · refine ⟨j0, j1, le_rfl, by simp, rfl, hg0, hg1, hj1_le, List.all_eq_true.mp hall sp hsp⟩
      · have hj1_eq : j1 = j0 + kbSt := by dsimp only [j1] at *; unfold Nat.min at *; omega
        obtain ⟨c0, c1, hc0, hmod, hc1, hcg, hgc1, hc1B, hchk⟩ :=
          checkKBZoneGroupGo_cover hkbSt fuel j1 h sp hsp g (by omega) hgB
        refine ⟨c0, c1, by omega, ?_, hc1, hcg, hgc1, hc1B, hchk⟩
        have hsplit : c0 - j0 = kbSt + (c0 - j1) := by omega
        rw [hsplit, Nat.add_mod_left]; exact hmod

theorem kbZoneSpecAt_mem : ∀ (specs : List KBZoneSpec) (si : ℕ) (sp : KBZoneSpec),
    kbZoneSpecAt specs si = some sp → sp ∈ specs
  | [], _, _, h => by cases h
  | x :: _, 0, _, h => by cases h; exact List.Mem.head _
  | _ :: xs, n + 1, sp, h => List.Mem.tail _ (kbZoneSpecAt_mem xs n sp h)

theorem checkKBZoneGroups_of_idx {gs : List (ℕ × ℕ × ℕ × List KBZoneSpec)}
    (h : checkKBZoneGroups gs = true) (gi si : ℕ)
    {jA jB kbSt : ℕ} {specs : List KBZoneSpec} {sp : KBZoneSpec}
    (hg : kbGroupAt gs gi = some (jA, jB, kbSt, specs))
    (hs : kbZoneSpecAt specs si = some sp) :
    checkKBZoneGroupGo jB kbSt specs (Nat.add (Nat.div (Nat.sub jB jA) kbSt) 2) jA = true ∧ sp ∈ specs := by
  induction gs generalizing gi with
  | nil => cases gi <;> simp [kbGroupAt] at hg
  | cons hd rest ih =>
    rcases hd with ⟨a, b, st, sps⟩
    unfold checkKBZoneGroups at h; dsimp only at h
    cases hgo : checkKBZoneGroupGo b st sps (Nat.add (Nat.div (Nat.sub b a) st) 2) a with
    | false => rw [hgo] at h; cases h
    | true =>
      rw [hgo] at h; dsimp only at h
      cases gi with
      | zero =>
        unfold kbGroupAt at hg; cases hg
        exact ⟨hgo, kbZoneSpecAt_mem specs si _ hs⟩
      | succ n =>
        unfold kbGroupAt at hg
        exact ih h n hg

theorem interp_from_bracket_1042 {q a c0 c1 x0 x1 n : ℕ} {sp : KBZoneSpec}
    (ht : LogTableOK) (hq : 0 < q) (hphi : sp.phi = q.totient)
    (hn2B : 2000000000 ≤ n)
    (hc0x : knot c0 ≤ x0) (hx0n : x0 ≤ n) (hnx1 : n ≤ x1) (hx1c1 : x1 ≤ knot c1)
    (hstep : x1 - x0 ≤ sp.step)
    (hbd0 : |psiMod x0 q a - (x0 : ℝ) / (q.totient : ℝ)| ≤
      (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) + 7800 +
      (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ))
    (hbd1 : |psiMod x1 q a - (x1 : ℝ) / (q.totient : ℝ)| ≤
      (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) + 7800 +
      (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ))
    (hchk : checkKBZoneAtLog (knot c0) (fastLogHiKnot (knot c1)) c1 sp = true) :
    |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  set bR := bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR)
  set bS := bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS)
  have hy := abs_le.mp hbd0
  have hz := abs_le.mp hbd1
  have hloM := psiMod_mono q a hx0n
  have hhiM := psiMod_mono q a hnx1
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hnr : (x0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hx0n
  have hnx : (n : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hnx1
  have hx10_le : (x1 : ℝ) - (x0 : ℝ) ≤ (sp.step : ℝ) := by
    have : x1 ≤ x0 + sp.step := by omega
    have hR : (x1 : ℝ) ≤ (x0 : ℝ) + (sp.step : ℝ) := by exact_mod_cast this
    linarith
  have hdiff1 : ((n : ℝ) - (x0 : ℝ)) / (q.totient : ℝ) ≤ (sp.step : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hphi_pos.le
  have hdiff2 : ((x1 : ℝ) - (n : ℝ)) / (q.totient : ℝ) ≤ (sp.step : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hphi_pos.le
  have hbound : |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤
      (bR : ℝ) + 7800 + (bS : ℝ) + 25 + (sp.step : ℝ) / (q.totient : ℝ) := by
    have eq1 : (x1 : ℝ) / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ) =
        ((x1 : ℝ) - (n : ℝ)) / (q.totient : ℝ) := (sub_div ..).symm
    have eq2 : (n : ℝ) / (q.totient : ℝ) - (x0 : ℝ) / (q.totient : ℝ) =
        ((n : ℝ) - (x0 : ℝ)) / (q.totient : ℝ) := (sub_div ..).symm
    have habs : |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| ≤
        (bR : ℝ) + 7800 + (bS : ℝ) + (sp.step : ℝ) / (q.totient : ℝ) := by
      apply abs_le.mpr; constructor <;> linarith
    linarith
  unfold checkKBZoneAtLog at hchk
  rw [fastLogHiKnot_eq] at hchk
  have hsubN (u v : ℕ) : Nat.sub u v = u - v := rfl
  simp only [bud2PF_eq, hsubN, hphi] at hchk
  have hble : ((bR + 7825 + bS) * q.totient + sp.step) * 1042 * fastLogHi (knot c1) ≤
      knot c0 * q.totient * logScale := by
    have h' := Nat.ble_eq.mp hchk
    change ((bR + 7825 + bS) * q.totient + sp.step) * 1042 * fastLogHi (knot c1) ≤
      (knot c0 * q.totient) <<< 48 at h'
    rwa [Nat.shiftLeft_eq] at h'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : (logScale : ℝ) * Real.log (n : ℝ) ≤ (fastLogHi (knot c1) : ℝ) := by
    have h1' : Real.log (n : ℝ) ≤ Real.log (knot c1 : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast (hnx1.trans hx1c1))
    have h2' := (scaledLogSound (by unfold knot firstKnot firstBlock knotStep; omega : 0 < knot c1)).2
    rw [fastLogHi_eq ht]
    exact (mul_le_mul_of_nonneg_left h1' (by positivity)).trans h2'
  have hbleR : ((((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (sp.step : ℝ)) * 1042) *
      (fastLogHi (knot c1) : ℝ) ≤ (knot c0 : ℝ) * (q.totient : ℝ) * (logScale : ℝ) := by
    have h7825 : bR + 7825 + bS = bR + 7800 + bS + 25 := by omega
    rw [h7825] at hble
    exact_mod_cast hble
  have hknR : (knot c0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hc0x.trans hx0n)
  have htarget : (bR : ℝ) + 7800 + (bS : ℝ) + 25 + (sp.step : ℝ) / (q.totient : ℝ) ≤
      (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
    have hscale_pos : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; positivity
    rw [le_div_iff₀ (by positivity : 0 < 1042 * Real.log (n : ℝ))]
    have hmul1 : (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (sp.step : ℝ)) *
        (1042 * Real.log (n : ℝ)) * (logScale : ℝ) ≤
        (n : ℝ) * (q.totient : ℝ) * (logScale : ℝ) := by
      have ha : (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (sp.step : ℝ)) * 1042 ≥ 0 := by positivity
      calc (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (sp.step : ℝ)) *
            (1042 * Real.log (n : ℝ)) * (logScale : ℝ)
          = ((((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (sp.step : ℝ)) * 1042) *
            ((logScale : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ ((((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (sp.step : ℝ)) * 1042) *
            (fastLogHi (knot c1) : ℝ) := mul_le_mul_of_nonneg_left hlog_le ha
        _ ≤ (knot c0 : ℝ) * (q.totient : ℝ) * (logScale : ℝ) := hbleR
        _ ≤ (n : ℝ) * (q.totient : ℝ) * (logScale : ℝ) := by gcongr
    have hmul2 : (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (sp.step : ℝ)) *
        (1042 * Real.log (n : ℝ)) ≤ (n : ℝ) * (q.totient : ℝ) :=
      le_of_mul_le_mul_right hmul1 hscale_pos
    have hmul3 : ((bR : ℝ) + 7800 + (bS : ℝ) + 25 + (sp.step : ℝ) / (q.totient : ℝ)) *
        (1042 * Real.log (n : ℝ)) * (q.totient : ℝ) ≤ (n : ℝ) * (q.totient : ℝ) := by
      have heq : ((bR : ℝ) + 7800 + (bS : ℝ) + 25 + (sp.step : ℝ) / (q.totient : ℝ)) *
          (1042 * Real.log (n : ℝ)) * (q.totient : ℝ) =
          (((bR : ℝ) + 7800 + (bS : ℝ) + 25) * (q.totient : ℝ) + (sp.step : ℝ)) *
          (1042 * Real.log (n : ℝ)) := by field_simp [hphi_pos.ne']
      rw [heq]; exact hmul2
    exact le_of_mul_le_mul_right hmul3 hphi_pos
  exact hbound.trans htarget

theorem knot_interp_1042_sub {q a sD jA jB kbSt : ℕ} {specs : List KBZoneSpec} {sp : KBZoneSpec}
    (ht : LogTableOK) (hq : 0 < q) (hsD : 0 < sD) (hdiv : sD ∣ knotStep) (hkbSt : 0 < kbSt)
    (hphi : sp.phi = q.totient) (hstep : sp.step = knotStep / sD)
    (_hjB : jB ≤ knotCount)
    (hgo : checkKBZoneGroupGo jB kbSt specs (Nat.add (Nat.div (Nat.sub jB jA) kbSt) 2) jA = true)
    (hsp : sp ∈ specs)
    (hknots : ∀ jj, sD * jA ≤ jj → jj ≤ sD * jB →
      |psiMod (knotSub sD jj) q a - (knotSub sD jj : ℝ) / (q.totient : ℝ)| ≤
        (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (jj / sD - sp.jBaseR) : ℝ) + 7800 +
        (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (jj / sD - sp.jBaseS) : ℝ)) :
    ∀ n : ℕ, 2000000000 ≤ n → knot jA ≤ n → n < knot jB →
      |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  intro n hn2B hnA hnB
  have hstep_pos : 0 < sp.step := by
    rw [hstep]; exact Nat.div_pos (Nat.le_of_dvd (by decide) hdiv) hsD
  have hstep_mul : sp.step * sD = knotStep := by rw [hstep]; exact Nat.div_mul_cancel hdiv
  set jj := (n - firstKnot) / sp.step
  have hbase : firstKnot ≤ n := (show firstKnot ≤ knot jA by unfold knot; omega).trans hnA
  have hx0n : knotSub sD jj ≤ n := by
    have hh := Nat.div_mul_le_self (n - firstKnot) sp.step
    rw [Nat.mul_comm] at hh
    dsimp only [jj]; unfold knotSub; rw [← hstep]; omega
  have hnx1 : n < knotSub sD (jj + 1) := by
    have hh := Nat.div_add_mod (n - firstKnot) sp.step
    have hr := Nat.mod_lt (n - firstKnot) hstep_pos
    dsimp only [jj]; unfold knotSub; rw [← hstep, Nat.mul_add, Nat.mul_one]; omega
  have hjj_lo : sD * jA ≤ jj := by
    have : sp.step * (sD * jA) ≤ n - firstKnot := by
      rw [← Nat.mul_assoc, hstep_mul]; unfold knot at hnA; omega
    exact (Nat.le_div_iff_mul_le hstep_pos).mpr (by rwa [Nat.mul_comm])
  have hjj_hi : jj < sD * jB := by
    have : n - firstKnot < sp.step * (sD * jB) := by
      rw [← Nat.mul_assoc, hstep_mul]; unfold knot at hnB; omega
    exact (Nat.div_lt_iff_lt_mul hstep_pos).mpr (by rwa [Nat.mul_comm])
  set j := jj / sD
  have hjA : jA ≤ j := (Nat.le_div_iff_mul_le hsD).mpr (by rwa [Nat.mul_comm])
  have hjB_lt : j < jB := (Nat.div_lt_iff_lt_mul hsD).mpr (by rwa [Nat.mul_comm])
  obtain ⟨c0, c1, _, _, _, hc0j, hjc1, hc1B, hchk⟩ :=
    checkKBZoneGroupGo_cover hkbSt _ jA hgo sp hsp j hjA hjB_lt
  have hc0x : knot c0 ≤ knotSub sD jj := by
    have hk0 : knot c0 ≤ knot j := by unfold knot; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hc0j) _
    have hk1 : knotSub sD (sD * j) ≤ knotSub sD jj := by
      unfold knotSub; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le jj sD)) _
    rw [knotSub_mul hdiv hsD] at hk1
    exact hk0.trans hk1
  have hx1c1 : knotSub sD (jj + 1) ≤ knot c1 := by
    have hlt1 : jj + 1 ≤ sD * (j + 1) := by
      have := Nat.div_add_mod jj sD; have := Nat.mod_lt jj hsD
      dsimp only [j]; rw [Nat.mul_succ]; omega
    have hk2 : knotSub sD (jj + 1) ≤ knotSub sD (sD * (j + 1)) := by
      unfold knotSub; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hlt1) _
    rw [knotSub_mul hdiv hsD] at hk2
    have hk3 : knot (j + 1) ≤ knot c1 := by unfold knot; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hjc1) _
    exact hk2.trans hk3
  have hj1_le_c1 : (jj + 1) / sD ≤ c1 := by
    have hlt1 : jj + 1 < sD * (j + 2) := by
      have := Nat.div_add_mod jj sD; have := Nat.mod_lt jj hsD
      dsimp only [j]; rw [Nat.mul_add]; omega
    have : (jj + 1) / sD < j + 2 := (Nat.div_lt_iff_lt_mul hsD).mpr (by rwa [Nat.mul_comm])
    omega
  have hbd0 : |psiMod (knotSub sD jj) q a - (knotSub sD jj : ℝ) / (q.totient : ℝ)| ≤
      (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) + 7800 +
      (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ) := by
    refine (hknots jj hjj_lo (by omega)).trans ?_
    have hr : (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (j - sp.jBaseR) : ℝ) ≤ (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) := by
      exact_mod_cast bud2P_mono (by omega)
    have hs : (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (j - sp.jBaseS) : ℝ) ≤ (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ) := by
      exact_mod_cast bud2P_mono (by omega)
    linarith
  have hbd1 : |psiMod (knotSub sD (jj + 1)) q a - (knotSub sD (jj + 1) : ℝ) / (q.totient : ℝ)| ≤
      (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) + 7800 +
      (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ) := by
    refine (hknots (jj + 1) (by omega) (by omega)).trans ?_
    have hr : (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 ((jj + 1) / sD - sp.jBaseR) : ℝ) ≤ (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) := by
      exact_mod_cast bud2P_mono (by omega)
    have hs : (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 ((jj + 1) / sD - sp.jBaseS) : ℝ) ≤ (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ) := by
      exact_mod_cast bud2P_mono (by omega)
    linarith
  exact interp_from_bracket_1042 ht hq hphi hn2B hc0x hx0n hnx1.le hx1c1
    (by unfold knotSub; rw [← hstep, Nat.mul_add, Nat.mul_one]; omega) hbd0 hbd1 hchk

theorem knot_interp_1042_sup {q a kSup jA jB kbSt : ℕ} {specs : List KBZoneSpec} {sp : KBZoneSpec}
    (ht : LogTableOK) (hq : 0 < q) (hkSup : 0 < kSup) (hkbSt : 0 < kbSt)
    (hzDiv : (jB - jA) % kSup = 0) (hstDiv : kbSt % kSup = 0)
    (hphi : sp.phi = q.totient) (hstep : sp.step = knotStep * kSup)
    (_hjB : jB ≤ knotCount)
    (hgo : checkKBZoneGroupGo jB kbSt specs (Nat.add (Nat.div (Nat.sub jB jA) kbSt) 2) jA = true)
    (hsp : sp ∈ specs)
    (hknots : ∀ j, jA ≤ j → j ≤ jB → (j - jA) % kSup = 0 →
      |psiMod (knot j) q a - (knot j : ℝ) / (q.totient : ℝ)| ≤
        (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (j - sp.jBaseR) : ℝ) + 7800 +
        (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (j - sp.jBaseS) : ℝ)) :
    ∀ n : ℕ, 2000000000 ≤ n → knot jA ≤ n → n < knot jB →
      |psiMod n q a - (n : ℝ) / (q.totient : ℝ)| + 25 ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  intro n hn2B hnA hnB
  have hstep_pos : 0 < sp.step := by rw [hstep]; exact Nat.mul_pos (by unfold knotStep; decide) hkSup
  have hjAB : jA < jB := by unfold knot at hnA hnB; by_contra hge; have : knotStep * jB ≤ knotStep * jA := Nat.mul_le_mul_left _ (by omega); omega
  set m := (n - knot jA) / sp.step
  set g0 := jA + m * kSup
  set g1 := g0 + kSup
  have hm_lt : m < (jB - jA) / kSup := by
    have hmul_z : kSup * ((jB - jA) / kSup) = jB - jA := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hzDiv)
    have : n - knot jA < sp.step * ((jB - jA) / kSup) := by
      rw [hstep, Nat.mul_assoc, hmul_z]; unfold knot at hnA hnB ⊢; rw [Nat.mul_sub_left_distrib]; omega
    exact (Nat.div_lt_iff_lt_mul hstep_pos).mpr (by rwa [Nat.mul_comm])
  have hg1_le_B : g1 ≤ jB := by
    have h1 : (m + 1) * kSup ≤ ((jB - jA) / kSup) * kSup := Nat.mul_le_mul_right kSup hm_lt
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hzDiv)] at h1
    dsimp only [g1, g0]; rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hg0_lt_B : g0 < jB := by omega
  have hx0n : knot g0 ≤ n := by
    have hh := Nat.div_mul_le_self (n - knot jA) sp.step
    have h1 : sp.step * m ≤ n - knot jA := by dsimp only [m]; rw [Nat.mul_comm]; exact hh
    have h2 : knot g0 = knot jA + sp.step * m := by
      unfold knot; dsimp only [g0]; rw [hstep]; ring
    omega
  have hnx1 : n < knot g1 := by
    have hh := Nat.div_add_mod (n - knot jA) sp.step
    have hr := Nat.mod_lt (n - knot jA) hstep_pos
    have h1 : n - knot jA < sp.step * m + sp.step := by dsimp only [m]; omega
    have h2 : knot g1 = knot jA + sp.step * m + sp.step := by
      unfold knot; dsimp only [g1, g0]; rw [hstep]; ring
    omega
  obtain ⟨c0, c1, hjAc0, hc0mod, hc1_def, hc0g0, hg0c1, hc1B, hchk⟩ :=
    checkKBZoneGroupGo_cover hkbSt _ jA hgo sp hsp g0 (by omega) hg0_lt_B
  have hg0_mod : (g0 - jA) % kSup = 0 := by
    dsimp only [g0]; rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left m kSup
  have hg1_mod : (g1 - jA) % kSup = 0 := by
    have : g1 - jA = (m + 1) * kSup := by dsimp only [g1, g0]; rw [Nat.add_mul, Nat.one_mul]; omega
    rw [this]; exact Nat.mul_mod_left (m + 1) kSup
  have hc1_mod : (c1 - jA) % kSup = 0 := by
    have hc0_k : (c0 - jA) % kSup = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hstDiv) (Nat.dvd_of_mod_eq_zero hc0mod))
    rw [hc1_def]; unfold Nat.min
    by_cases hle : jB ≤ c0 + kbSt
    · rw [Nat.min_eq_left hle]; exact hzDiv
    · rw [Nat.min_eq_right (by omega)]
      have : c0 + kbSt - jA = (c0 - jA) + kbSt := by omega
      rw [this, Nat.add_mod, hc0_k, hstDiv]; simp
  have hg1_le_c1 : g1 ≤ c1 := by
    obtain ⟨u0, hu0⟩ := Nat.dvd_of_mod_eq_zero hg0_mod
    obtain ⟨u1, hu1⟩ := Nat.dvd_of_mod_eq_zero hc1_mod
    have hlt_u : kSup * u0 < kSup * u1 := by omega
    have : u0 + 1 ≤ u1 := Nat.lt_of_mul_lt_mul_left hlt_u
    have : kSup * (u0 + 1) ≤ kSup * u1 := Nat.mul_le_mul_left kSup this
    rw [Nat.mul_add, Nat.mul_one] at this
    dsimp only [g1]; omega
  have hc0x : knot c0 ≤ knot g0 := by unfold knot; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hc0g0) _
  have hx1c1 : knot g1 ≤ knot c1 := by unfold knot; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hg1_le_c1) _
  have hbd0 : |psiMod (knot g0) q a - (knot g0 : ℝ) / (q.totient : ℝ)| ≤
      (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) + 7800 +
      (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ) := by
    refine (hknots g0 (by omega) (by omega) hg0_mod).trans ?_
    have hr : (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (g0 - sp.jBaseR) : ℝ) ≤ (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) := by
      exact_mod_cast bud2P_mono (by omega)
    have hs : (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (g0 - sp.jBaseS) : ℝ) ≤ (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ) := by
      exact_mod_cast bud2P_mono (by omega)
    linarith
  have hbd1 : |psiMod (knot g1) q a - (knot g1 : ℝ) / (q.totient : ℝ)| ≤
      (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) + 7800 +
      (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ) := by
    refine (hknots g1 (by omega) hg1_le_B hg1_mod).trans ?_
    have hr : (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (g1 - sp.jBaseR) : ℝ) ≤ (bud2P sp.bR0 sp.rS1 sp.bR1 sp.rS2 (c1 - sp.jBaseR) : ℝ) := by
      exact_mod_cast bud2P_mono (by omega)
    have hs : (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (g1 - sp.jBaseS) : ℝ) ≤ (bud2P sp.bS0 sp.sS1 sp.bS1 sp.sS2 (c1 - sp.jBaseS) : ℝ) := by
      exact_mod_cast bud2P_mono (by omega)
    linarith
  exact interp_from_bracket_1042 ht hq hphi hn2B hc0x hx0n hnx1.le hx1c1
    (by unfold knot; dsimp only [g1]; rw [hstep, Nat.mul_add]; omega) hbd0 hbd1 hchk

end Conjectures.Goldbach.BmorPsiPerQSmall
