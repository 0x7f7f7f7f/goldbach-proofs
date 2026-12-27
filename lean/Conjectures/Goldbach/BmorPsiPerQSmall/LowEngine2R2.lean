import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine2R1

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

universe u

noncomputable def sliceRealSum (K : ℕ) (sl : SliceSpec) (r : ℕ) : ℝ :=
  if sl.kind = 0 then
    branchRoughSum K sl.H 1 r + branchRoughSum K sl.H 5 ((r + sl.H - sl.sh5) % sl.H)
  else if sl.kind = 1 then
    branchRoughSum K sl.H 1 r
  else
    branchRoughSum K sl.H 5 r

def SuperSlotInv (K : ℕ) (s : SuperState) : Prop :=
  ∃ fLo fHi : ℕ → ℕ,
    (∀ i < 2754, fLo i < 2 ^ 59 ∧ fHi i < 2 ^ 59) ∧
    s.lo = slotSum 64 2754 fLo ∧
    s.hi = slotSum 64 2754 fHi ∧
    ∀ sl ∈ sliceList, ∀ r < sl.H,
      (fLo (sl.slotBase + r) : ℝ) ≤ (srScale : ℝ) * sliceRealSum K sl r ∧
      (srScale : ℝ) * sliceRealSum K sl r ≤ (fHi (sl.slotBase + r) : ℝ)

theorem superSlotInv_zero : SuperSlotInv 0 ⟨0, 0⟩ := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ _ => ⟨by dsimp; decide, by dsimp; decide⟩,
    (slotSum_zero 64 2754).symm, (slotSum_zero 64 2754).symm, fun sl _ r _ => ?_⟩
  unfold sliceRealSum
  simp only [branchRoughSum_zero, add_zero, mul_zero, Nat.cast_zero, le_refl, and_self, ite_self]

theorem superSlotInv_skip_256 : SuperSlotInv 256 ⟨0, 0⟩ := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ _ => ⟨by dsimp; decide, by dsimp; decide⟩,
    (slotSum_zero 64 2754).symm, (slotSum_zero 64 2754).symm, fun sl _ r _ => ?_⟩
  have hbr (br : ℕ) (hbr : br = 1 ∨ br = 5) (u : ℕ) : branchRoughSum 256 sl.H br u = 0 := by
    unfold branchRoughSum
    apply Finset.sum_eq_zero; intro k hk
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact roughWeight_zero_of_le_cutoff (by unfold cutoff; rcases hbr with rfl | rfl <;> omega)
  unfold sliceRealSum
  simp only [hbr 1 (Or.inl rfl), hbr 5 (Or.inr rfl), add_zero, mul_zero, Nat.cast_zero, le_refl, and_self, ite_self]

def lane64 (x i : ℕ) : ℕ := (x >>> (64 * i)) % 2 ^ 64

theorem eq_slotSum_lane64 {n x : ℕ} (hx : x < 2 ^ (64 * n)) :
    x = slotSum 64 n (lane64 x) := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  unfold lane64
  rw [slotSum_testBit (by decide : 0 < 64) (fun r _ => Nat.mod_lt _ (by decide))]
  rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and,
      Nat.testBit_shiftRight, Nat.div_add_mod i 64]
  constructor
  · intro hb
    refine ⟨?_, hb⟩
    by_contra! hge
    have h1 : 64 * n ≤ 64 * (i / 64) := Nat.mul_le_mul_left 64 hge
    have h2 : 64 * (i / 64) ≤ i := Nat.mul_div_le i 64
    have hfalse := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (show 64 * n ≤ i by omega)))
    rw [hfalse] at hb; cases hb
  · exact And.right

theorem land_maskTop5_zero {n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2 ^ 64)
    (h0 : Nat.land (slotSum 64 n f) (slotSum 64 n (fun _ => 31 * 2 ^ 59)) = 0) :
    ∀ i < n, f i < 2 ^ 59 := by
  intro i hi
  by_contra! hge
  have hlt : f i < 2 ^ 64 := hf i hi
  have hex : ∃ b, 59 ≤ b ∧ b < 64 ∧ (f i).testBit b = true := by
    by_contra hnone
    push Not at hnone
    have hdiv0 : f i / 2 ^ 59 = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.zero_testBit, Nat.testBit_div_two_pow]
      by_cases hk : k < 5
      · exact Bool.eq_false_iff.mpr (hnone (k + 59) (by omega) (by omega))
      · exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have := Nat.div_add_mod (f i) (2 ^ 59)
    have := Nat.mod_lt (f i) (by decide : 0 < 2 ^ 59)
    omega
  obtain ⟨b, hb1, hb2, hbit⟩ := hex
  have hzero := congrArg (fun x => x.testBit (64 * i + b)) h0
  rw [Nat.zero_testBit] at hzero
  change ((slotSum 64 n f) &&& (slotSum 64 n (fun _ => 31 * 2 ^ 59))).testBit (64 * i + b) = false at hzero
  have hdiv : (64 * i + b) / 64 = i := by
    rw [Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (64 * i + b) % 64 = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hm1 : (slotSum 64 n f).testBit (64 * i + b) = true := by
    rw [slotSum_testBit (by decide : 0 < 64) hf, hdiv, hmod]; exact ⟨hi, hbit⟩
  have hm2 : (slotSum 64 n (fun _ => 31 * 2 ^ 59)).testBit (64 * i + b) = true := by
    rw [slotSum_testBit (by decide : 0 < 64) (fun _ _ => by decide), hdiv, hmod]
    refine ⟨hi, ?_⟩
    have hb_cases : b = 59 ∨ b = 60 ∨ b = 61 ∨ b = 62 ∨ b = 63 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [Nat.testBit_and, hm1, hm2] at hzero; cases hzero

theorem leSuper28_sound {K h64 maskTop5 : ℕ} {sAct cp : SuperState}
    (hh64 : h64 = simdH64 2754)
    (hm5 : maskTop5 = slotSum 64 2754 (fun _ => 31 * 2 ^ 59))
    (hAct : SuperSlotInv K sAct)
    (hok : leSuper28 h64 maskTop5 sAct cp = true) :
    SuperSlotInv K cp := by
  unfold leSuper28 at hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨⟨hlo_sz, hhi_sz⟩, hlo_m⟩, hhi_m⟩, hle_lo⟩, hle_hi⟩ := hok
  have hlt_of_shr (x : ℕ) (h : Nat.shiftRight x 176256 = 0) : x < 2 ^ (64 * 2754) := by
    change x >>> 176256 = 0 at h
    rw [Nat.shiftRight_eq_div_pow] at h
    have := Nat.div_add_mod x (2 ^ 176256)
    have := Nat.mod_lt x (Nat.two_pow_pos 176256)
    rw [show 64 * 2754 = 176256 by decide]; omega
  have hlo_lt := hlt_of_shr cp.lo hlo_sz
  have hhi_lt := hlt_of_shr cp.hi hhi_sz
  have hlo_eq := eq_slotSum_lane64 hlo_lt
  have hhi_eq := eq_slotSum_lane64 hhi_lt
  rw [hm5] at hlo_m hhi_m
  rw [hlo_eq] at hlo_m
  rw [hhi_eq] at hhi_m
  have hcpLo59 : ∀ i < 2754, lane64 cp.lo i < 2 ^ 59 :=
    land_maskTop5_zero (fun _ _ => Nat.mod_lt _ (by decide)) hlo_m
  have hcpHi59 : ∀ i < 2754, lane64 cp.hi i < 2 ^ 59 :=
    land_maskTop5_zero (fun _ _ => Nat.mod_lt _ (by decide)) hhi_m
  obtain ⟨fLo, fHi, hf59, hsLo, hsHi, hreal⟩ := hAct
  rw [hh64, hlo_eq, hsLo] at hle_lo
  rw [hh64, hsHi, hhi_eq] at hle_hi
  have hle1 := simdLe64_sound
    (fun i hi => (hcpLo59 i hi).trans (by decide))
    (fun i hi => (hf59 i hi).1.trans (by decide)) hle_lo
  have hle2 := simdLe64_sound
    (fun i hi => (hf59 i hi).2.trans (by decide))
    (fun i hi => (hcpHi59 i hi).trans (by decide)) hle_hi
  refine ⟨lane64 cp.lo, lane64 cp.hi, fun i hi => ⟨hcpLo59 i hi, hcpHi59 i hi⟩,
    hlo_eq, hhi_eq, fun sl hsl r hr => ?_⟩
  obtain ⟨hb, hoff, -, -⟩ := slice_bounds_of_mem hsl
  have hslot_lt : sl.slotBase + r < 2754 := by unfold SliceSpec.slotBase; omega
  have hr1 := hreal sl hsl r hr
  have hl1 : (lane64 cp.lo (sl.slotBase + r) : ℝ) ≤ (fLo (sl.slotBase + r) : ℝ) :=
    by exact_mod_cast hle1 _ hslot_lt
  have hh1 : (fHi (sl.slotBase + r) : ℝ) ≤ (lane64 cp.hi (sl.slotBase + r) : ℝ) :=
    by exact_mod_cast hle2 _ hslot_lt
  exact ⟨hl1.trans hr1.1, hr1.2.trans hh1⟩

theorem v4_accumSuperP_sound (ht : LogTableOK)
    {kStart len s1 s5 : ℕ} {st : SuperState}
    (hlenPos : 0 < len) (hlen : len ≤ 65536)
    (hEnd : kStart + len ≤ lastBlock * 65536)
    (hb1 : ∀ j < len, s1.testBit j = true ↔ cutoff < (6 * (kStart + j) + 1).minFac)
    (hb5 : ∀ j < len, s5.testBit j = true ↔ cutoff < (6 * (kStart + j) + 5).minFac)
    (hInv : SuperSlotInv kStart st)
    {α : Sort u} (P : α → Prop) (k : SuperState → Bool → α)
    (hk : ∀ st' ok, (ok = true → SuperSlotInv (kStart + len) st') → P (k st' ok)) :
    P (v4_accumSuperP mkExpand2754Ctx (mkRemTree maxModLeaves)
        (slotSum 64 2754 (fun _ => 31 * 2 ^ 59)) kStart len
        (slotSum 13 len (fun i => if s1.testBit i then 1 else 0))
        (slotSum 13 len (fun i => if s5.testBit i then 1 else 0)) st k) := by
  unfold v4_accumSuperP; dsimp only; simp only [forceNat_eq]
  rw [expand_evalAccum_eq hlen]
  set a := Nat.max (Nat.mul 6 kStart) 2161
  set b := Nat.add (Nat.mul 6 (Nat.sub (Nat.add kStart len) 1)) 5
  have ha_eq : a = max (6 * kStart) 2161 := rfl
  have hb_eq : b = 6 * (kStart + len - 1) + 5 := rfl
  have ha0 : 0 < a := by rw [ha_eq]; omega
  have hb_le : b ≤ upper := by unfold upper lastBlock knotStep at *; rw [hb_eq]; omega
  have hlhi_cap : ryLogHi b ≤ 6500000000 := ryLogHi_le ht (by rw [hb_eq]; omega) hb_le
  have hllo_cap : ryLogLo a ≤ 6500000000 := by
    by_cases hab : a ≤ b
    · have h := ryLogBounds ht ha0 (le_refl a) hab
      exact (show ryLogLo a ≤ ryLogHi b by exact_mod_cast (h.1.trans h.2)).trans hlhi_cap
    · have ha_le : a ≤ upper := by unfold upper lastBlock knotStep at *; rw [ha_eq]; omega
      have h := ryLogBounds ht ha0 (le_refl a) (le_refl a)
      exact (show ryLogLo a ≤ ryLogHi a by exact_mod_cast (h.1.trans h.2)).trans (ryLogHi_le ht ha0 ha_le)
  obtain ⟨fLo, fHi, hf59, hsLo, hsHi, hreal⟩ := hInv
  set g := stepSlotFn kStart len s1 s5
  have hg13 : ∀ i < 2754, g i < 2 ^ 13 := stepSlotFn_lt hlen
  have hlo_eq : Nat.add st.lo (Nat.mul (slotSum 64 2754 g) (ryLogLo a)) =
      slotSum 64 2754 (fun i => fLo i + g i * ryLogLo a) := by
    change st.lo + slotSum 64 2754 g * ryLogLo a = _
    rw [hsLo, slotSum_mul, slotSum_add]
  have hhi_eq : Nat.add st.hi (Nat.mul (slotSum 64 2754 g) (ryLogHi b)) =
      slotSum 64 2754 (fun i => fHi i + g i * ryLogHi b) := by
    change st.hi + slotSum 64 2754 g * ryLogHi b = _
    rw [hsHi, slotSum_mul, slotSum_add]
  have hlo64 : ∀ i < 2754, fLo i + g i * ryLogLo a < 2 ^ 64 := fun i hi => by
    have h1 := (hf59 i hi).1; have h2 := hg13 i hi
    have h3 : g i * ryLogLo a < 2 ^ 13 * 6500000001 := Nat.mul_lt_mul_of_lt_of_lt h2 (by omega)
    have h4 : 2 ^ 59 + 2 ^ 13 * 6500000001 < 2 ^ 64 := by decide
    omega
  have hhi64 : ∀ i < 2754, fHi i + g i * ryLogHi b < 2 ^ 64 := fun i hi => by
    have h1 := (hf59 i hi).2; have h2 := hg13 i hi
    have h3 : g i * ryLogHi b < 2 ^ 13 * 6500000001 := Nat.mul_lt_mul_of_lt_of_lt h2 (by omega)
    have h4 : 2 ^ 59 + 2 ^ 13 * 6500000001 < 2 ^ 64 := by decide
    omega
  apply hk; intro hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  have hmLo := hok.1; have hmHi := hok.2
  rw [hlo_eq] at hmLo
  rw [hhi_eq] at hmHi
  have hfLo'59 : ∀ i < 2754, fLo i + g i * ryLogLo a < 2 ^ 59 := land_maskTop5_zero hlo64 hmLo
  have hfHi'59 : ∀ i < 2754, fHi i + g i * ryLogHi b < 2 ^ 59 := land_maskTop5_zero hhi64 hmHi
  have hwin (s br qp u : ℕ) (hbr : br = 1 ∨ br = 5)
      (hsp : ∀ j < len, s.testBit j = true ↔ cutoff < (6 * (kStart + j) + br).minFac) :
      ((∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = u), if s.testBit j then 1 else 0 : ℕ) : ℝ) * (ryLogLo a : ℝ) ≤
        (srScale : ℝ) * (∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = u), roughWeight (6 * (kStart + j) + br)) ∧
      (srScale : ℝ) * (∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = u), roughWeight (6 * (kStart + j) + br)) ≤
        ((∑ j ∈ (Finset.range len).filter (fun j => (kStart + j) % qp = u), if s.testBit j then 1 else 0 : ℕ) : ℝ) * (ryLogHi b : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    constructor <;> apply Finset.sum_le_sum <;> intro j hj
    · have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      by_cases hbit : s.testBit j = true
      · have hrough := (hsp j hjlt).mp hbit
        have h2161 : 2161 ≤ 6 * (kStart + j) + br := by
          have := Nat.minFac_le (show 0 < 6 * (kStart + j) + br by rcases hbr with rfl | rfl <;> omega)
          unfold cutoff at hrough; omega
        simp only [hbit, ite_true, Nat.cast_one, one_mul, roughWeight, hrough]
        exact (ryLogBounds ht (b := b) ha0 (by rw [ha_eq]; rcases hbr with rfl | rfl <;> omega)
          (by rw [hb_eq]; rcases hbr with rfl | rfl <;> omega)).1
      · have hnr : ¬(cutoff < (6 * (kStart + j) + br).minFac) := fun h => hbit ((hsp j hjlt).mpr h)
        unfold roughWeight; rw [ite_eq_right hbit, ite_eq_right hnr]; simp
    · have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      by_cases hbit : s.testBit j = true
      · have hrough := (hsp j hjlt).mp hbit
        have h2161 : 2161 ≤ 6 * (kStart + j) + br := by
          have := Nat.minFac_le (show 0 < 6 * (kStart + j) + br by rcases hbr with rfl | rfl <;> omega)
          unfold cutoff at hrough; omega
        simp only [hbit, ite_true, Nat.cast_one, one_mul, roughWeight, hrough]
        exact (ryLogBounds ht (a := a) ha0 (by rw [ha_eq]; rcases hbr with rfl | rfl <;> omega)
          (by rw [hb_eq]; rcases hbr with rfl | rfl <;> omega)).2
      · have hnr : ¬(cutoff < (6 * (kStart + j) + br).minFac) := fun h => hbit ((hsp j hjlt).mpr h)
        unfold roughWeight; rw [ite_eq_right hbit, ite_eq_right hnr]; simp
  unfold SuperSlotInv; dsimp only
  refine ⟨fun i => fLo i + g i * ryLogLo a, fun i => fHi i + g i * ryLogHi b,
    fun i hi => ⟨hfLo'59 i hi, hfHi'59 i hi⟩, ?_, ?_, fun sl hsl r hr => ?_⟩
  · exact hlo_eq
  · exact hhi_eq
  dsimp only
  have hgat : g (sl.slotBase + r) = sliceCnt kStart len s1 s5 sl r := stepSlotFn_at hsl hr
  have hrprev := hreal sl hsl r hr
  rw [hgat]; unfold sliceRealSum at hrprev ⊢; unfold sliceCnt
  by_cases h0 : sl.kind = 0
  · simp only [h0, ite_true] at hrprev ⊢
    rw [branchRoughSum_add, branchRoughSum_add]
    have hw1 := hwin s1 1 sl.H r (Or.inl rfl) hb1
    have hw5 := hwin s5 5 sl.H ((r + sl.H - sl.sh5) % sl.H) (Or.inr rfl) hb5
    constructor <;> (rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, add_mul, mul_add, mul_add]; linarith only [hrprev.1, hrprev.2, hw1.1, hw1.2, hw5.1, hw5.2])
  · simp only [h0, ite_false] at hrprev ⊢
    by_cases h1 : sl.kind = 1
    · simp only [h1, ite_true] at hrprev ⊢
      rw [branchRoughSum_add]
      have hw1 := hwin s1 1 sl.H r (Or.inl rfl) hb1
      constructor <;> (rw [Nat.cast_add, Nat.cast_mul, mul_add]; linarith only [hrprev.1, hrprev.2, hw1.1, hw1.2])
    · simp only [h1, ite_false] at hrprev ⊢
      rw [branchRoughSum_add]
      have hw5 := hwin s5 5 sl.H r (Or.inr rfl) hb5
      constructor <;> (rw [Nat.cast_add, Nat.cast_mul, mul_add]; linarith only [hrprev.1, hrprev.2, hw5.1, hw5.2])

theorem budRFor_pos {phi k : ℕ} (h1 : 0 < (budRParams phi).1) (h2 : 0 < (budRParams phi).2.2.1) :
    0 < budRFor phi k := by
  unfold budRFor bud2P; dsimp only
  change 0 < min ((budRParams phi).1 + (budRParams phi).2.1 * k) ((budRParams phi).2.2.1 + (budRParams phi).2.2.2 * k)
  omega

theorem ryBoundsSub_fst_le_snd {sD jj phi : ℕ} (hbud : 0 < budRFor phi (jj / sD)) :
    (ryBoundsSub sD jj phi).1 ≤ (ryBoundsSub sD jj phi).2 := by
  unfold ryBoundsSub; dsimp only
  have hsh : 0 < Nat.shiftLeft (budRFor phi (Nat.div jj sD)) 28 := by
    change 0 < budRFor phi (jj / sD) <<< 28
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos hbud (by decide)
  change (Nat.div (Nat.shiftLeft _ 28) _ + 1) - Nat.shiftLeft (budRFor phi (Nat.div jj sD)) 28 ≤
    Nat.div (Nat.shiftLeft _ 28) _ + Nat.shiftLeft (budRFor phi (Nat.div jj sD)) 28
  omega

theorem ryBoundsSub_sound {sD jj phi lo hi : ℕ} {val : ℝ}
    (hsD : 0 < sD) (hphi : 0 < phi) (hval0 : 0 ≤ val)
    (hloV : (lo : ℝ) ≤ (srScale : ℝ) * val)
    (hhiV : (srScale : ℝ) * val ≤ (hi : ℝ))
    (hlo : (ryBoundsSub sD jj phi).1 ≤ lo)
    (hhi : hi ≤ (ryBoundsSub sD jj phi).2) :
    |val - ((knotSub sD jj : ℝ) + mValSub sD jj) / (phi : ℝ)| ≤
      (budRFor phi (jj / sD) : ℝ) := by
  set bud := budRFor phi (jj / sD)
  set mDS := sD * sD * mDen
  set den := phi * mDS
  set num := knotSub sD jj * mDS + mNumSub sD jj
  have hmDS : 0 < mDS := Nat.mul_pos (Nat.mul_pos hsD hsD) (by decide)
  have hden : 0 < den := Nat.mul_pos hphi hmDS
  set cLo := (num * srScale) / den
  have hdiv : (cLo : ℝ) ≤ ((num * srScale : ℕ) : ℝ) / (den : ℝ) ∧
      ((num * srScale : ℕ) : ℝ) / (den : ℝ) ≤ (cLo : ℝ) + 1 :=
    castDivBounds (num * srScale) den hden
  have hcenter : ((knotSub sD jj : ℝ) + mValSub sD jj) / (phi : ℝ) = (num : ℝ) / (den : ℝ) := by
    unfold mValSub; dsimp only [num, den, mDS]
    have hphiR : (phi : ℝ) ≠ 0 := by exact_mod_cast hphi.ne'
    have hmR : ((sD * sD * mDen : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hmDS.ne'
    push_cast; field_simp [hphiR, hmR]
  have hsh_num : Nat.shiftLeft num 28 = num * srScale := Nat.shiftLeft_eq num 28
  have hsh_bud : Nat.shiftLeft bud 28 = bud * srScale := Nat.shiftLeft_eq bud 28
  have hlo' : cLo + 1 - bud * srScale ≤ lo := by
    unfold ryBoundsSub at hlo; dsimp only at hlo
    change Nat.sub (Nat.add (Nat.div (Nat.shiftLeft num 28) den) 1) (Nat.shiftLeft bud 28) ≤ lo at hlo
    rwa [hsh_num, hsh_bud] at hlo
  have hhi' : hi ≤ cLo + bud * srScale := by
    unfold ryBoundsSub at hhi; dsimp only at hhi
    change hi ≤ Nat.add (Nat.div (Nat.shiftLeft num 28) den) (Nat.shiftLeft bud 28) at hhi
    rwa [hsh_num, hsh_bud] at hhi
  have hsr_pos : (0 : ℝ) < (srScale : ℝ) := by unfold srScale; positivity
  have hratio : ((num * srScale : ℕ) : ℝ) / (den : ℝ) = (srScale : ℝ) * ((num : ℝ) / (den : ℝ)) := by
    push_cast; ring
  rw [hratio] at hdiv
  rw [hcenter]
  apply abs_le.mpr
  constructor
  · have hlower : (srScale : ℝ) * ((num : ℝ) / (den : ℝ)) - (srScale : ℝ) * (bud : ℝ) ≤ (srScale : ℝ) * val := by
      by_cases hge : bud * srScale ≤ cLo + 1
      · have hR : ((cLo + 1 - bud * srScale : ℕ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo'
        rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one, Nat.cast_mul, mul_comm (bud : ℝ)] at hR
        exact (sub_le_sub_right hdiv.2 _).trans (hR.trans hloV)
      · have hR : ((cLo + 1 : ℕ) : ℝ) ≤ ((bud * srScale : ℕ) : ℝ) := by exact_mod_cast (show cLo + 1 ≤ bud * srScale by omega)
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, mul_comm (bud : ℝ)] at hR
        have hnn : 0 ≤ (srScale : ℝ) * val := mul_nonneg hsr_pos.le hval0
        exact (sub_nonpos.mpr (hdiv.2.trans hR)).trans hnn
    nlinarith only [hlower, hsr_pos]
  · have hR : (hi : ℝ) ≤ ((cLo + bud * srScale : ℕ) : ℝ) := by exact_mod_cast hhi'
    rw [Nat.cast_add, Nat.cast_mul, mul_comm (bud : ℝ)] at hR
    have hupper : (srScale : ℝ) * val ≤ (srScale : ℝ) * ((num : ℝ) / (den : ℝ)) + (srScale : ℝ) * (bud : ℝ) :=
      hhiV.trans (hR.trans (add_le_add hdiv.1 le_rfl))
    nlinarith only [hupper, hsr_pos]

theorem copUnitSlot_eq (q qp branch : ℕ) :
    copUnitSlot q qp branch = slotSum 64 qp (fun r => if Nat.Coprime (Nat.mod (6 * r + branch) q) q then 1 else 0) := by
  unfold copUnitSlot
  rw [slotSumPure_eq]
  apply slotSum_congr; intro r _
  by_cases h : Nat.Coprime (Nat.mod (6 * r + branch) q) q
  · have hb : Nat.beq (Nat.gcd (Nat.mod (Nat.add (Nat.mul 6 r) branch) q) q) 1 = true := Nat.beq_eq.mpr h
    rw [hb, ite_eq_left rfl, ite_eq_left h]
  · have hb : Nat.beq (Nat.gcd (Nat.mod (Nat.add (Nat.mul 6 r) branch) q) q) 1 = false :=
      Bool.eq_false_iff.mpr fun h' => h (Nat.beq_eq.mp h')
    rw [hb, ite_eq_right (by decide), ite_eq_right h]

theorem copFullSlot_eq (q qp branch : ℕ) :
    copFullSlot q qp branch = slotSum 64 qp (fun r => if Nat.Coprime (Nat.mod (6 * r + branch) q) q then 2 ^ 64 - 1 else 0) := by
  unfold copFullSlot
  rw [slotSumPure_eq]
  apply slotSum_congr; intro r _
  by_cases h : Nat.Coprime (Nat.mod (6 * r + branch) q) q
  · have hb : Nat.beq (Nat.gcd (Nat.mod (Nat.add (Nat.mul 6 r) branch) q) q) 1 = true := Nat.beq_eq.mpr h
    rw [hb, ite_eq_left rfl, ite_eq_left h]; rfl
  · have hb : Nat.beq (Nat.gcd (Nat.mod (Nat.add (Nat.mul 6 r) branch) q) q) 1 = false :=
      Bool.eq_false_iff.mpr fun h' => h (Nat.beq_eq.mp h')
    rw [hb, ite_eq_right (by decide), ite_eq_right h]

theorem slotSum_land_copFull {q qp branch : ℕ} {f : ℕ → ℕ}
    (hf : ∀ r < qp, f r < 2 ^ 64) :
    Nat.land (slotSum 64 qp f) (copFullSlot q qp branch) =
      slotSum 64 qp (fun r => if Nat.Coprime (Nat.mod (6 * r + branch) q) q then f r else 0) := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Bool.eq_iff_iff]
  rw [copFullSlot_eq]
  change ((slotSum 64 qp f) &&& (slotSum 64 qp (fun r => if Nat.Coprime (Nat.mod (6 * r + branch) q) q then 2 ^ 64 - 1 else 0))).testBit i = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true,
    slotSum_testBit (by decide : 0 < 64) hf,
    slotSum_testBit (by decide : 0 < 64) (fun _ _ => by split <;> decide),
    slotSum_testBit (by decide : 0 < 64) (fun r hr => by split; exact hf r hr; decide)]
  by_cases hlt : i / 64 < qp
  · simp only [hlt, true_and]
    split
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.mod_lt i (by decide : 0 < 64))]; simp
    · simp
  · simp [hlt]

theorem simdBand_sound {q qp branch loB hiB : ℕ} {fLo fHi : ℕ → ℕ}
    (hloB : loB < 2 ^ 63) (hhiB : hiB < 2 ^ 63)
    (hfLo : ∀ r < qp, fLo r < 2 ^ 63) (hfHi : ∀ r < qp, fHi r < 2 ^ 63)
    (h1 : simdLe64 (simdH64 qp) (Nat.mul loB (copUnitSlot q qp branch))
            (Nat.land (slotSum 64 qp fLo) (copFullSlot q qp branch)) = true)
    (h2 : simdLe64 (simdH64 qp) (Nat.land (slotSum 64 qp fHi) (copFullSlot q qp branch))
            (Nat.mul hiB (copUnitSlot q qp branch)) = true) :
    ∀ r < qp, Nat.Coprime (Nat.mod (6 * r + branch) q) q → loB ≤ fLo r ∧ fHi r ≤ hiB := by
  have hmulL : Nat.mul loB (copUnitSlot q qp branch) =
      slotSum 64 qp (fun r => if Nat.Coprime (Nat.mod (6 * r + branch) q) q then loB else 0) := by
    change loB * copUnitSlot q qp branch = _
    rw [copUnitSlot_eq, Nat.mul_comm, slotSum_mul]
    exact slotSum_congr fun _ _ => by split <;> simp
  have hmulH : Nat.mul hiB (copUnitSlot q qp branch) =
      slotSum 64 qp (fun r => if Nat.Coprime (Nat.mod (6 * r + branch) q) q then hiB else 0) := by
    change hiB * copUnitSlot q qp branch = _
    rw [copUnitSlot_eq, Nat.mul_comm, slotSum_mul]
    exact slotSum_congr fun _ _ => by split <;> simp
  rw [hmulL, slotSum_land_copFull (fun r hr => (hfLo r hr).trans (by decide))] at h1
  rw [hmulH, slotSum_land_copFull (fun r hr => (hfHi r hr).trans (by decide))] at h2
  have s1 := simdLe64_sound
    (fun r _ => by split; exact hloB; decide)
    (fun r hr => by split; exact hfLo r hr; decide) h1
  have s2 := simdLe64_sound
    (fun r hr => by split; exact hfHi r hr; decide)
    (fun r _ => by split; exact hhiB; decide) h2
  intro r hr hcop
  have a1 := s1 r hr; have a2 := s2 r hr
  change (if Nat.Coprime (Nat.mod (6 * r + branch) q) q then loB else 0) ≤
    (if Nat.Coprime (Nat.mod (6 * r + branch) q) q then fLo r else 0) at a1
  change (if Nat.Coprime (Nat.mod (6 * r + branch) q) q then fHi r else 0) ≤
    (if Nat.Coprime (Nat.mod (6 * r + branch) q) q then hiB else 0) at a2
  rw [ite_eq_left hcop, ite_eq_left hcop] at a1 a2
  exact ⟨a1, a2⟩

theorem fold64Go_sound {d : ℕ} (_hd : 0 < d) :
    ∀ (m : ℕ) (f : ℕ → ℕ) (acc : ℕ),
      (∀ r < d * m, f r < 2 ^ 64) →
      fold64Go (64 * d) (2 ^ (64 * d) - 1) m (slotSum 64 (d * m) f) acc =
        acc + slotSum 64 d (fun r0 => ∑ t ∈ Finset.range m, f (r0 + d * t)) := by
  intro m; induction m with
  | zero =>
    intro f acc _; simp [fold64Go, slotSum]
  | succ m ih =>
    intro f acc hf
    unfold fold64Go; simp only [forceNat_eq]
    have hsplit : slotSum 64 (d * (m + 1)) f =
        slotSum 64 d f + slotSum 64 (d * m) (fun i => f (d + i)) * 2 ^ (64 * d) := by
      rw [show d * (m + 1) = d + d * m by ring, slotSum_add_split]
    have hlt0 : slotSum 64 d f < 2 ^ (64 * d) := slotSum_lt (fun r hr => hf r (by nlinarith))
    have hland : Nat.land (slotSum 64 (d * (m + 1)) f) (2 ^ (64 * d) - 1) = slotSum 64 d f := by
      change (slotSum 64 (d * (m + 1)) f) &&& (2 ^ (64 * d) - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt0]
    have hshr : Nat.shiftRight (slotSum 64 (d * (m + 1)) f) (64 * d) =
        slotSum 64 (d * m) (fun i => f (d + i)) := by
      change (slotSum 64 (d * (m + 1)) f) >>> (64 * d) = _
      rw [Nat.shiftRight_eq_div_pow, hsplit, div_add_mul_two_pow hlt0]
    rw [hland, hshr, ih (fun i => f (d + i)) _ (fun r hr => hf (d + r) (by nlinarith))]
    change acc + slotSum 64 d f + slotSum 64 d (fun r0 => ∑ t ∈ Finset.range m, f (d + (r0 + d * t))) = _
    rw [Nat.add_assoc, slotSum_add]
    congr 1; apply slotSum_congr; intro r0 _
    rw [Finset.sum_range_succ' (fun t => f (r0 + d * t)) m, Nat.mul_zero, Nat.add_zero, Nat.add_comm]
    congr 1; apply Finset.sum_congr rfl; intro t _
    congr 1; ring

theorem fold64_sound {d m : ℕ} {f : ℕ → ℕ} (hd : 0 < d)
    (hf : ∀ r < d * m, f r < 2 ^ 64) :
    fold64 d m (slotSum 64 (d * m) f) =
      slotSum 64 d (fun r0 => ∑ t ∈ Finset.range m, f (r0 + d * t)) := by
  unfold fold64
  change fold64Go (64 * d) (Nat.sub (Nat.shiftLeft 1 (64 * d)) 1) m (slotSum 64 (d * m) f) 0 = _
  rw [two_pow_sub_one_eq, fold64Go_sound hd m f 0 hf, Nat.zero_add]

theorem extract_slice_slotSum {w n off len : ℕ} {f : ℕ → ℕ}
    (hoff : off + len ≤ n) (hf : ∀ i < n, f i < 2 ^ w) :
    Nat.land (Nat.shiftRight (slotSum w n f) (w * off)) (2 ^ (w * len) - 1) =
      slotSum w len (fun r => f (off + r)) := by
  have h1 : n = off + (len + (n - off - len)) := by omega
  rw [h1, slotSum_add_split, slotSum_add_split]
  set lo := slotSum w off f
  set mid := slotSum w len (fun r => f (off + r))
  set hi := slotSum w (n - off - len) (fun i => f (off + (len + i)))
  have hlo : lo < 2 ^ (w * off) := slotSum_lt (fun i hi' => hf i (by omega))
  have hmid : mid < 2 ^ (w * len) := slotSum_lt (fun r hr => hf (off + r) (by omega))
  have hcomb : lo + (mid + hi * 2 ^ (w * len)) * 2 ^ (w * off) =
      lo + mid * 2 ^ (w * off) + hi * 2 ^ (w * off + w * len) := by
    rw [Nat.add_mul, Nat.mul_assoc, ← pow_add, Nat.add_comm (w * len), Nat.add_assoc]
  rw [hcomb]
  exact extract_slice hlo hmid

def IsIndepMod (q : ℕ) : Prop := 3 ≤ q ∧ q ≤ 105 ∧ (q % 2 = 1 ∨ q % 4 = 0)

def checkModBijection (q : ℕ) : Bool :=
  let H := modPeriod q
  let sh5 := modSh5 q
  Nat.blt 0 H && Nat.beq (Nat.mod q H) 0 &&
  (List.range q).all fun a =>
    if Nat.beq (Nat.gcd a q) 1 then
      if modIsComb q then
        (List.range H).any fun r =>
          Nat.beq (Nat.mod (6 * r + 1) q) a &&
          (List.range q).all fun k =>
            (Nat.beq (Nat.mod (6 * k + 1) q) a == Nat.beq (Nat.mod k H) r) &&
            (Nat.beq (Nat.mod (6 * k + 5) q) a == Nat.beq (Nat.mod k H) (Nat.mod (r + H - sh5) H))
      else
        ((List.range H).any fun r =>
          Nat.beq (Nat.mod (6 * r + 1) q) a &&
          (List.range q).all fun k =>
            (Nat.beq (Nat.mod (6 * k + 1) q) a == Nat.beq (Nat.mod k H) r) &&
            !(Nat.beq (Nat.mod (6 * k + 5) q) a)) ||
        ((List.range H).any fun r =>
          Nat.beq (Nat.mod (6 * r + 5) q) a &&
          (List.range q).all fun k =>
            !(Nat.beq (Nat.mod (6 * k + 1) q) a) &&
            (Nat.beq (Nat.mod (6 * k + 5) q) a == Nat.beq (Nat.mod k H) r))
    else true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def modBijectionBox : PLift (all78Mods.all checkModBijection = true) :=
  ⟨by decide +kernel⟩

theorem mod_mem_all78 {q : ℕ} (hq : IsIndepMod q) : q ∈ all78Mods := by
  unfold all78Mods; apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by have := hq.2.1; omega), ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq]
  exact ⟨hq.1, hq.2.2⟩

theorem residueRange_comb_eq {K q a : ℕ} (hq : IsIndepMod q) (hc : modIsComb q = true)
    (ha : a < q) (hcop : a.Coprime q) :
    ∃ r < modPeriod q, (6 * r + 1) % q = a ∧
      (∑ n ∈ residueRange (6 * K) q a, roughWeight n) =
        branchRoughSum K (modPeriod q) 1 r +
        branchRoughSum K (modPeriod q) 5 ((r + modPeriod q - modSh5 q) % modPeriod q) := by
  have hchk := List.all_eq_true.mp modBijectionBox.down q (mod_mem_all78 hq)
  unfold checkModBijection at hchk
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨hHpos, hqH⟩, hall⟩ := hchk
  have hdv : modPeriod q ∣ q := Nat.dvd_of_mod_eq_zero hqH
  have ha' := hall a ha
  rw [ite_eq_left hcop.gcd_eq_one] at ha'
  simp only [hc, ite_true] at ha'
  obtain ⟨r, hrM, hrOk⟩ := List.any_eq_true.mp ha'
  have hr := List.mem_range.mp hrM
  have hmodN (x y : ℕ) : Nat.mod x y = x % y := rfl
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, beq_iff_eq, hmodN] at hrOk
  obtain ⟨hrEq, hkAll⟩ := hrOk
  refine ⟨r, hr, hrEq, ?_⟩
  rw [residueRange_eq_twoBranches K q a (by omega) ha]
  unfold branchRoughSum
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    have hk := (hkAll (k % q) (Nat.mod_lt k (by omega))).1
    have h6 : (6 * (k % q) + 1) % q = (6 * k + 1) % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hH : (k % q) % modPeriod q = k % modPeriod q := Nat.mod_mod_of_dvd k hdv
    rw [h6, hH] at hk
    constructor <;> intro h
    · exact Nat.beq_eq.mp (hk.symm.trans (Nat.beq_eq.mpr h))
    · exact Nat.beq_eq.mp (hk.trans (Nat.beq_eq.mpr h))
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    have hk := (hkAll (k % q) (Nat.mod_lt k (by omega))).2
    have h6 : (6 * (k % q) + 5) % q = (6 * k + 5) % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hH : (k % q) % modPeriod q = k % modPeriod q := Nat.mod_mod_of_dvd k hdv
    rw [h6, hH] at hk
    constructor <;> intro h
    · exact Nat.beq_eq.mp (hk.symm.trans (Nat.beq_eq.mpr h))
    · exact Nat.beq_eq.mp (hk.trans (Nat.beq_eq.mpr h))

theorem residueRange_twoBr_eq {K q a : ℕ} (hq : IsIndepMod q) (hc : modIsComb q = false)
    (ha : a < q) (hcop : a.Coprime q) :
    (∃ r < modPeriod q, (6 * r + 1) % q = a ∧
      (∑ n ∈ residueRange (6 * K) q a, roughWeight n) = branchRoughSum K (modPeriod q) 1 r) ∨
    (∃ r < modPeriod q, (6 * r + 5) % q = a ∧
      (∑ n ∈ residueRange (6 * K) q a, roughWeight n) = branchRoughSum K (modPeriod q) 5 r) := by
  have hchk := List.all_eq_true.mp modBijectionBox.down q (mod_mem_all78 hq)
  unfold checkModBijection at hchk
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨hHpos, hqH⟩, hall⟩ := hchk
  have hdv : modPeriod q ∣ q := Nat.dvd_of_mod_eq_zero hqH
  have ha' := hall a ha
  rw [ite_eq_left hcop.gcd_eq_one] at ha'
  simp only [hc, Bool.false_eq_true, ite_false, Bool.or_eq_true] at ha'
  have hmodN (x y : ℕ) : Nat.mod x y = x % y := rfl
  rcases ha' with h1 | h5
  · left
    obtain ⟨r, hrM, hrOk⟩ := List.any_eq_true.mp h1
    have hr := List.mem_range.mp hrM
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.not_eq_true', hmodN] at hrOk
    obtain ⟨hrEq, hkAll⟩ := hrOk
    refine ⟨r, hr, hrEq, ?_⟩
    rw [residueRange_eq_twoBranches K q a (by omega) ha]
    have hz5 : (∑ k ∈ (Finset.range K).filter (fun k => (6 * k + 5) % q = a), roughWeight (6 * k + 5)) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hm := (Finset.mem_filter.mp hk).2
      have hbad := (hkAll (k % q) (Nat.mod_lt k (by omega))).2
      have h6 : (6 * (k % q) + 5) % q = (6 * k + 5) % q := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [h6, Nat.beq_eq.mpr hm] at hbad; cases hbad
    rw [hz5, add_zero]; unfold branchRoughSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    have hk := (hkAll (k % q) (Nat.mod_lt k (by omega))).1
    have h6 : (6 * (k % q) + 1) % q = (6 * k + 1) % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hH : (k % q) % modPeriod q = k % modPeriod q := Nat.mod_mod_of_dvd k hdv
    rw [h6, hH] at hk
    constructor <;> intro h
    · exact Nat.beq_eq.mp (hk.symm.trans (Nat.beq_eq.mpr h))
    · exact Nat.beq_eq.mp (hk.trans (Nat.beq_eq.mpr h))
  · right
    obtain ⟨r, hrM, hrOk⟩ := List.any_eq_true.mp h5
    have hr := List.mem_range.mp hrM
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.not_eq_true', hmodN] at hrOk
    obtain ⟨hrEq, hkAll⟩ := hrOk
    refine ⟨r, hr, hrEq, ?_⟩
    rw [residueRange_eq_twoBranches K q a (by omega) ha]
    have hz1 : (∑ k ∈ (Finset.range K).filter (fun k => (6 * k + 1) % q = a), roughWeight (6 * k + 1)) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hm := (Finset.mem_filter.mp hk).2
      have hbad := (hkAll (k % q) (Nat.mod_lt k (by omega))).1
      have h6 : (6 * (k % q) + 1) % q = (6 * k + 1) % q := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [h6, Nat.beq_eq.mpr hm] at hbad; cases hbad
    rw [hz1, zero_add]; unfold branchRoughSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    have hk := (hkAll (k % q) (Nat.mod_lt k (by omega))).2
    have h6 : (6 * (k % q) + 5) % q = (6 * k + 5) % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hH : (k % q) % modPeriod q = k % modPeriod q := Nat.mod_mod_of_dvd k hdv
    rw [h6, hH] at hk
    constructor <;> intro h
    · exact Nat.beq_eq.mp (hk.symm.trans (Nat.beq_eq.mpr h))
    · exact Nat.beq_eq.mp (hk.trans (Nat.beq_eq.mpr h))

def nonMaxOk (nm : NonMaxDesc) : Bool :=
  Nat.ble 3 nm.q && Nat.ble nm.q 105 &&
  Nat.beq nm.phi nm.q.totient && Nat.blt 0 nm.phi &&
  Nat.beq nm.Hq (modPeriod nm.q) && Nat.blt 0 nm.Hq &&
  (nm.isComb == modIsComb nm.q) &&
  Nat.beq nm.sh5 (modSh5 nm.q) &&
  Nat.blt 0 nm.m && Nat.ble nm.m 10 &&
  Nat.beq nm.Hp (Nat.mul nm.Hq nm.m) &&
  Nat.ble 8 nm.bin1 && Nat.blt nm.bin1 17 &&
  if nm.pComb then
    nm.isComb && Nat.blt nm.sh5 nm.Hq &&
    sliceList.any fun sl =>
      Nat.beq sl.Q nm.P && Nat.beq sl.H nm.Hp && Nat.beq sl.kind 0 &&
      Nat.beq sl.bin nm.bin1 && Nat.beq sl.off nm.off1 &&
      Nat.beq (Nat.mod sl.sh5 nm.Hq) nm.sh5
  else
    Nat.ble 8 nm.bin5 && Nat.blt nm.bin5 17 &&
    (!nm.isComb || Nat.blt nm.sh5 nm.Hq) &&
    (nm.m ≤ 5 || !nm.isComb) &&
    (sliceList.any fun sl =>
      Nat.beq sl.Q nm.P && Nat.beq sl.H nm.Hp && Nat.beq sl.kind 1 &&
      Nat.beq sl.bin nm.bin1 && Nat.beq sl.off nm.off1) &&
    (sliceList.any fun sl =>
      Nat.beq sl.Q nm.P && Nat.beq sl.H nm.Hp && Nat.beq sl.kind 2 &&
      Nat.beq sl.bin nm.bin5 && Nat.beq sl.off nm.off5)

def cover78Check : Bool :=
  all78Mods.all fun q =>
    (maxModLeaves.any fun lf =>
      Nat.beq lf.Q q && Nat.beq lf.H (modPeriod q) && (lf.isComb == modIsComb q) &&
      Nat.beq lf.sh5 (modSh5 q) && maxPhis.contains lf.phi) ||
    (nonMaxList.any fun nm => Nat.beq nm.q q)

set_option maxRecDepth 65536 in
private def cover78OkBox : PLift ((nonMaxList.all nonMaxOk && cover78Check) = true) :=
  ⟨by decide +kernel⟩

private def auxBoundsBox : PLift
    ((decide maxPhis.Nodup &&
      maxPhis.all (fun p => Nat.blt 0 (budRParams p).1 && Nat.blt 0 (budRParams p).2.2.1) &&
      nonMaxList.all (fun x => decide (x.q ∈ all78Mods)) &&
      nonMaxList.all (fun x => Nat.blt 0 (budRParams x.phi).1 && Nat.blt 0 (budRParams x.phi).2.2.1)) = true) :=
  ⟨by decide +kernel⟩

theorem maxPhis_nodup : maxPhis.Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp auxBoundsBox.down).1).1).1

theorem maxPhis_bud_pos :
    maxPhis.all (fun p => Nat.blt 0 (budRParams p).1 && Nat.blt 0 (budRParams p).2.2.1) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp auxBoundsBox.down).1).2

theorem nonMaxList_mem_all78 :
    nonMaxList.all (fun x => decide (x.q ∈ all78Mods)) = true :=
  (Bool.and_eq_true_iff.mp auxBoundsBox.down).1 |> fun h => (Bool.and_eq_true_iff.mp h).2

theorem nonMaxList_bud_pos :
    nonMaxList.all (fun x => Nat.blt 0 (budRParams x.phi).1 && Nat.blt 0 (budRParams x.phi).2.2.1) = true :=
  (Bool.and_eq_true_iff.mp auxBoundsBox.down).2

theorem nonMaxList_ok : ∀ nm ∈ nonMaxList, nonMaxOk nm = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp cover78OkBox.down).1

theorem cover78_ok : ∀ q ∈ all78Mods,
    (∃ lf ∈ maxModLeaves, lf.Q = q ∧ lf.H = modPeriod q ∧ lf.isComb = modIsComb q ∧
      lf.sh5 = modSh5 q ∧ lf.phi ∈ maxPhis) ∨
    (∃ nm ∈ nonMaxList, nm.q = q) := by
  have h := (Bool.and_eq_true_iff.mp cover78OkBox.down).2
  unfold cover78Check at h
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  rcases Bool.or_eq_true_iff.mp h1 with hM | hN
  · left
    obtain ⟨lf, hlf, hok⟩ := List.any_eq_true.mp hM
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, List.contains_eq_mem] at hok
    exact ⟨lf, hlf, hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, hok.1.2, of_decide_eq_true hok.2⟩
  · right
    obtain ⟨nm, hnm, hok⟩ := List.any_eq_true.mp hN
    exact ⟨nm, hnm, Nat.beq_eq.mp hok⟩

theorem splitBins8to16_eq {f : ℕ → ℕ} (hf : ∀ i < 2754, f i < 2 ^ 64)
    {b : ℕ} (hb8 : 8 ≤ b) (hb17 : b < 17) :
    splitBins8to16 (slotSum 64 2754 f) b = slotSum 64 162 (fun t => f (162 * b + t)) := by
  have hsub (n1 n2 : ℕ) (g : ℕ → ℕ) (hg : ∀ i < n1 + n2, g i < 2 ^ 64) :
      Nat.land (slotSum 64 (n1 + n2) g) (2 ^ (64 * n1) - 1) = slotSum 64 n1 g ∧
      Nat.shiftRight (slotSum 64 (n1 + n2) g) (64 * n1) = slotSum 64 n2 (fun i => g (n1 + i)) := by
    have hsp := slotSum_add_split 64 n1 n2 g
    have hlo : slotSum 64 n1 g < 2 ^ (64 * n1) := slotSum_lt (fun i hi => hg i (by omega))
    constructor
    · change (slotSum 64 (n1 + n2) g) &&& (2 ^ (64 * n1) - 1) = _
      rw [hsp, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
    · change (slotSum 64 (n1 + n2) g) >>> (64 * n1) = _
      rw [hsp, Nat.shiftRight_eq_div_pow, div_add_mul_two_pow hlo]
  have htop : Nat.shiftRight (slotSum 64 2754 f) 82944 =
      slotSum 64 1458 (fun r => f (1296 + r)) := by
    rw [show (2754 : ℕ) = 1296 + 1458 by decide, show (82944 : ℕ) = 64 * 1296 by decide]
    exact (hsub 1296 1458 f (fun i hi => hf i (by omega))).2
  unfold splitBins8to16
  simp only [two_pow_sub_one_eq]
  rw [htop]
  have s0 := hsub 648 810 (fun r => f (1296 + r)) (fun i hi => hf _ (by omega))
  have s1 := hsub 324 324 (fun r => f (1296 + r)) (fun i hi => hf _ (by omega))
  have s2 := hsub 324 486 (fun r => f (1296 + (648 + r))) (fun i hi => hf _ (by omega))
  have s3 := hsub 162 162 (fun r => f (1296 + r)) (fun i hi => hf _ (by omega))
  have s4 := hsub 162 162 (fun r => f (1296 + (324 + r))) (fun i hi => hf _ (by omega))
  have s5 := hsub 162 162 (fun r => f (1296 + (648 + r))) (fun i hi => hf _ (by omega))
  have s6 := hsub 162 324 (fun r => f (1296 + (648 + (324 + r)))) (fun i hi => hf _ (by omega))
  have s7 := hsub 162 162 (fun r => f (1296 + (648 + (324 + (162 + r))))) (fun i hi => hf _ (by omega))
  simp only [show (41472 : ℕ) = 64 * 648 by decide, show (20736 : ℕ) = 64 * 324 by decide,
    show (10368 : ℕ) = 64 * 162 by decide, show (1458 : ℕ) = 648 + 810 by decide]
  rw [s0.1, s0.2]
  simp only [show (648 : ℕ) = 324 + 324 by decide, show (810 : ℕ) = 324 + 486 by decide]
  rw [s1.1, s1.2, s2.1, s2.2]
  simp only [show (324 : ℕ) = 162 + 162 by decide, show (486 : ℕ) = 162 + 324 by decide]
  rw [s3.1, s3.2, s4.1, s4.2, s5.1, s5.2, s6.1, s6.2]
  simp only [show (324 : ℕ) = 162 + 162 by decide]
  rw [s7.1, s7.2]
  have hcases : b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact slotSum_congr (fun t _ => congrArg f (by omega))

private theorem pow59_lt_pow64 : 2 ^ 59 < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by decide)

private theorem pow59_lt_pow63 : 2 ^ 59 < 2 ^ 63 :=
  Nat.pow_lt_pow_right (by decide) (by decide)

private theorem pow62_lt_pow64 : 2 ^ 62 < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by decide)

private theorem ten_pow59_lt_pow63 : 10 * (2 ^ 59 - 1) < 2 ^ 63 := by
  have h1 : 10 < 2 ^ 4 := by decide
  have h2 : 10 * (2 ^ 59 - 1) < 2 ^ 4 * 2 ^ 59 :=
    Nat.mul_lt_mul_of_lt_of_lt h1 (Nat.sub_lt (Nat.two_pow_pos 59) Nat.one_pos)
  simpa only [← pow_add] using h2

private theorem five_pow59_lt_pow62 : 5 * (2 ^ 59 - 1) < 2 ^ 62 := by
  have h1 : 5 < 2 ^ 3 := by decide
  have h2 : 5 * (2 ^ 59 - 1) < 2 ^ 3 * 2 ^ 59 :=
    Nat.mul_lt_mul_of_lt_of_lt h1 (Nat.sub_lt (Nat.two_pow_pos 59) Nat.one_pos)
  simpa only [← pow_add] using h2

private theorem foldl_slice_slotSum {L : List SliceSpec}
    (hL : ∀ sl ∈ L, sl.bin < 17 ∧ sl.off + sl.H ≤ 162)
    (g : SliceSpec → ℕ → ℕ) :
    L.foldl (fun acc sl => Nat.add acc (Nat.shiftLeft (slotSum 64 sl.H (g sl)) (Nat.mul 64 sl.slotBase))) 0 =
      slotSum 64 2754 (fun i =>
        (L.map fun sl => if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then g sl (i - sl.slotBase) else 0).sum) := by
  have hgen : ∀ (L : List SliceSpec) (acc : ℕ), (∀ sl ∈ L, sl.bin < 17 ∧ sl.off + sl.H ≤ 162) →
      L.foldl (fun a sl => Nat.add a (Nat.shiftLeft (slotSum 64 sl.H (g sl)) (Nat.mul 64 sl.slotBase))) acc =
        acc + slotSum 64 2754 (fun i =>
          (L.map fun sl => if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then g sl (i - sl.slotBase) else 0).sum) := by
    intro L; induction L with
    | nil => intro acc _; simp [slotSum]
    | cons sl rest ih =>
      intro acc hokL
      have h1 := hokL sl (List.mem_cons_self ..)
      have hterm : Nat.shiftLeft (slotSum 64 sl.H (g sl)) (Nat.mul 64 sl.slotBase) =
          slotSum 64 2754 (fun i => if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then g sl (i - sl.slotBase) else 0) := by
        change slotSum 64 sl.H (g sl) <<< (64 * sl.slotBase) = _
        rw [Nat.shiftLeft_eq]; unfold slotSum
        have hsub : (Finset.range 2754).filter (fun i => sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H) =
            (Finset.range sl.H).image (fun r => sl.slotBase + r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨_, ha, hb⟩; exact ⟨i - sl.slotBase, by omega, by omega⟩
          · rintro ⟨r, hr, rfl⟩; unfold SliceSpec.slotBase at *; exact ⟨by omega, by omega, by omega⟩
        have hfilt : (∑ i ∈ Finset.range 2754,
            (if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then g sl (i - sl.slotBase) else 0) * 2 ^ (64 * i)) =
            ∑ i ∈ (Finset.range 2754).filter (fun i => sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H),
              g sl (i - sl.slotBase) * 2 ^ (64 * i) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _; split <;> simp
        rw [hfilt, hsub, Finset.sum_image (fun x _ y _ h => by omega), Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        rw [Nat.add_sub_cancel_left, Nat.mul_assoc, ← pow_add, show 64 * (sl.slotBase + r) = 64 * r + 64 * sl.slotBase by ring]
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx => hokL x (List.mem_cons_of_mem _ hx))]
      change acc + Nat.shiftLeft (slotSum 64 sl.H (g sl)) (Nat.mul 64 sl.slotBase) + _ = _
      rw [hterm, Nat.add_assoc, slotSum_add]
      rfl
  simpa only [Nat.zero_add] using hgen L 0 hL

private theorem map_slice_mul_sum (c : ℕ) (L : List SliceSpec) (i : ℕ) :
    (L.map fun sl => if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
      if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then 1 else 0 else 0).sum * c =
    (L.map fun sl => if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
      if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then c else 0 else 0).sum := by
  induction L with
  | nil => simp
  | cons x xs ihx =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, ihx]
    congr 1
    by_cases h1 : x.slotBase ≤ i ∧ i < x.slotBase + x.H
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : Nat.Coprime (Nat.mod (6 * (i - x.slotBase) + sliceBranch x) x.Q) x.Q
      · rw [ite_eq_left h2, ite_eq_left h2, Nat.one_mul]
      · rw [ite_eq_right h2, ite_eq_right h2, Nat.zero_mul]
    · rw [ite_eq_right h1, ite_eq_right h1, Nat.zero_mul]

private theorem foldl_phi_masks (j : ℕ) :
    ∀ (ps : List ℕ) (lv0 hv0 : ℕ) (ok0 : Bool),
      let res := (ps.map fun phi =>
        (phi, (sliceList.filter (fun sl => Nat.beq sl.phi phi)).foldl
          (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) 0)).foldl
        (slicePhiStep j) (lv0, hv0, ok0)
      res.1 = lv0 + slotSum 64 2754 (fun i =>
        (ps.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
          if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
            if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then (ryBoundsSub 1 j phi).1 else 0
          else 0).sum).sum) ∧
      res.2.1 = hv0 + slotSum 64 2754 (fun i =>
        (ps.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
          if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
            if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then (ryBoundsSub 1 j phi).2 else 0
          else 0).sum).sum) ∧
      (res.2.2 = true ↔ ok0 = true ∧ ∀ phi ∈ ps, (ryBoundsSub 1 j phi).2 < 2 ^ 63) := by
  intro ps; induction ps with
  | nil =>
    intro lv0 hv0 ok0; simp [slotSum]
  | cons phi rest ih =>
    intro lv0 hv0 ok0
    dsimp only
    simp only [List.map_cons, List.foldl_cons, slicePhiStep, forceNat_eq]
    have hsubL : ∀ sl ∈ sliceList.filter (fun sl => Nat.beq sl.phi phi), sl.bin < 17 ∧ sl.off + sl.H ≤ 162 := by
      intro sl hsl; have := slice_bounds_of_mem (List.mem_filter.mp hsl).1; exact ⟨this.1, this.2.1⟩
    have hu : (sliceList.filter (fun sl => Nat.beq sl.phi phi)).foldl (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) 0 =
        slotSum 64 2754 (fun i => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
          if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
            if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then 1 else 0 else 0).sum) := by
      have hfn : (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) =
          (fun acc sl => Nat.add acc (Nat.shiftLeft (slotSum 64 sl.H
            (fun r => if Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q then 1 else 0)) (Nat.mul 64 sl.slotBase))) := by
        funext acc sl; unfold sliceCopUnitAt; rw [copUnitSlot_eq]
      rw [hfn]
      exact foldl_slice_slotSum (L := sliceList.filter (fun sl => Nat.beq sl.phi phi)) hsubL
        (fun sl r => if Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q then 1 else 0)
    let uMask := (sliceList.filter (fun sl => Nat.beq sl.phi phi)).foldl (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) 0
    have hrec := ih (Nat.add lv0 (Nat.mul (ryBoundsSub 1 j phi).1 uMask))
      (Nat.add hv0 (Nat.mul (ryBoundsSub 1 j phi).2 uMask))
      (ok0 && Nat.blt (ryBoundsSub 1 j phi).2 (Nat.shiftLeft 1 63))
    dsimp only [uMask] at hrec
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec.1]; change lv0 + (ryBoundsSub 1 j phi).1 * _ + _ = _
      rw [hu, Nat.mul_comm (ryBoundsSub 1 j phi).1, slotSum_mul, Nat.add_assoc, slotSum_add]
      apply congrArg (lv0 + ·); apply slotSum_congr; intro i _
      rw [map_slice_mul_sum, List.sum_cons]
    · rw [hrec.2.1]; change hv0 + (ryBoundsSub 1 j phi).2 * _ + _ = _
      rw [hu, Nat.mul_comm (ryBoundsSub 1 j phi).2, slotSum_mul, Nat.add_assoc, slotSum_add]
      apply congrArg (hv0 + ·); apply slotSum_congr; intro i _
      rw [map_slice_mul_sum, List.sum_cons]
    · rw [hrec.2.2, Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq 63]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'; exact h2; exact h3 x hx'
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 phi (List.mem_cons_self ..)⟩, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩


theorem findLow64_spec : ∀ (f sh v : ℕ), Nat.shiftLeft (findLow64 f sh v).2 (findLow64 f sh v).1 = Nat.shiftLeft v sh
  | 0, sh, v => rfl
  | f + 1, sh, v => by
    unfold findLow64
    by_cases h0 : Nat.land v 0xffffffffffffffff = 0
    · rw [show Nat.beq (Nat.land v 0xffffffffffffffff) 0 = true from Nat.beq_eq.mpr h0]
      dsimp only
      rw [findLow64_spec f (Nat.add sh 64) (Nat.shiftRight v 64)]
      change (v >>> 64) <<< (sh + 64) = v <<< sh
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases hge : sh + 64 ≤ i
      · rw [decide_eq_true hge, decide_eq_true (by omega), Bool.true_and, Bool.true_and, Nat.testBit_shiftRight,
            show 64 + (i - (sh + 64)) = i - sh by omega]
      · rw [decide_eq_false hge, Bool.false_and]
        by_cases hge2 : sh ≤ i
        · rw [decide_eq_true hge2, Bool.true_and]
          have hlt64 : i - sh < 64 := by omega
          have hz := congrArg (fun x => x.testBit (i - sh)) h0
          have hm64 : (0xffffffffffffffff : ℕ) = Nat.sub (Nat.shiftLeft 1 64) 1 := by decide
          rw [Nat.zero_testBit, hm64, testBit_land_mask_eq, decide_eq_true hlt64, Bool.and_true] at hz
          exact hz.symm
        · rw [decide_eq_false hge2, Bool.false_and]
    · rw [show Nat.beq (Nat.land v 0xffffffffffffffff) 0 = false from Bool.eq_false_iff.mpr fun h => h0 (Nat.beq_eq.mp h)]

theorem compactMaskOf_spec (u : ℕ) : Nat.shiftLeft (compactMaskOf u).2 (compactMaskOf u).1 = u := by
  unfold compactMaskOf
  by_cases h : u = 0
  · subst h; rfl
  · rw [show Nat.beq u 0 = false from Bool.eq_false_iff.mpr fun hb => h (Nat.beq_eq.mp hb)]
    dsimp only
    have h0 : Nat.shiftLeft u 0 = u := Nat.shiftLeft_zero
    simpa only [h0] using findLow64_spec 2800 0 u

def budTbl64Pos (tbl64 : ℕ) : Bool :=
  all78Mods.all fun q =>
    let p := budR64Params tbl64 (totientFast q)
    Nat.blt 0 p.1 && Nat.blt 0 p.2.2.1

private def maxPhiModBox : PLift ((maxPhis.all fun phi => all78Mods.any fun q => Nat.beq (totientFast q) phi) = true) :=
  ⟨by decide +kernel⟩

theorem maxPhi_has_mod (phi : ℕ) (hphi : phi ∈ maxPhis) : ∃ q ∈ all78Mods, q.totient = phi := by
  have h := List.all_eq_true.mp maxPhiModBox.down phi hphi
  obtain ⟨q, hqm, heq⟩ := List.any_eq_true.mp h
  rw [totientFast_eq] at heq
  exact ⟨q, hqm, Nat.beq_eq.mp heq⟩

theorem budR64For_pos {tbl64 phi j : ℕ} (htbl : budTbl64Pos tbl64 = true)
    (hq : ∃ q ∈ all78Mods, q.totient = phi) :
    0 < budR64For tbl64 phi j := by
  obtain ⟨q, hqm, rfl⟩ := hq
  have hp := List.all_eq_true.mp htbl q hqm
  rw [totientFast_eq] at hp
  simp only [Bool.and_eq_true, Nat.blt_eq] at hp
  unfold budR64For
  rw [bud2PF_eq]
  unfold bud2P
  change 0 < min ((budR64Params tbl64 q.totient).1 + _ * _) ((budR64Params tbl64 q.totient).2.2.1 + _ * _)
  omega

theorem ryBounds64_1_eq (tbl64 j phi : ℕ) :
    let num1 := Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28
    let bud := budR64For tbl64 phi j
    let cLo := Nat.div num1 (Nat.mul phi mDen)
    let bSc := Nat.shiftLeft bud 28
    (Nat.sub (Nat.add cLo 1) bSc, Nat.add cLo bSc) = ryBounds64 tbl64 1 j phi := by
  unfold ryBounds64 knotSub mNumSubF
  have hdiv1 : Nat.div j 1 = j := Nat.div_one j
  have hks1 : knotStep / 1 = knotStep := Nat.div_one knotStep
  have hm1 : Nat.mul (Nat.mul 1 1) mDen = mDen := Nat.one_mul mDen
  have hm1c : ∀ x, Nat.mul (Nat.mul 1 1) x = x := Nat.one_mul
  have hm1s : ∀ x, Nat.mul 1 x = x := Nat.one_mul
  dsimp only
  rw [hdiv1, hks1, hm1, hm1c, hm1s, hm1s]
  rfl

theorem checkOneNonMax64F_eq_ite (tbl64 j : ℕ) (binsLo binsHi : ℕ → ℕ) (p : NonMaxPre) :
    checkOneNonMax64F tbl64 j (Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28) binsLo binsHi p =
      (let nm := p.nm
       let (loB, hiB) := ryBounds64 tbl64 1 j nm.phi
       if Nat.blt hiB (Nat.shiftLeft 1 63) then
         let sh1 := Nat.mul 64 nm.off1
         let lo1p := Nat.land (Nat.shiftRight (binsLo nm.bin1) sh1) p.maskHp
         let hi1p := Nat.land (Nat.shiftRight (binsHi nm.bin1) sh1) p.maskHp
         let lo1 := fold64 nm.Hq nm.m lo1p
         let hi1 := fold64 nm.Hq nm.m hi1p
         if nm.pComb then
           simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land lo1 p.copF1) &&
           simdLe64 p.h64 (Nat.land hi1 p.copF1) (Nat.mul hiB p.copU1)
         else
           let sh5 := Nat.mul 64 nm.off5
           let lo5p := Nat.land (Nat.shiftRight (binsLo nm.bin5) sh5) p.maskHp
           let hi5p := Nat.land (Nat.shiftRight (binsHi nm.bin5) sh5) p.maskHp
           let lo5 := fold64 nm.Hq nm.m lo5p
           let hi5 := fold64 nm.Hq nm.m hi5p
           if nm.isComb then
             let loC := Nat.add lo1 (rotW 64 nm.Hq p.mod64 lo5 nm.sh5)
             let hiC := Nat.add hi1 (rotW 64 nm.Hq p.mod64 hi5 nm.sh5)
             simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land loC p.copF1) &&
             simdLe64 p.h64 (Nat.land hiC p.copF1) (Nat.mul hiB p.copU1)
           else
             simdLe64 p.h64 (Nat.mul loB p.copU1) (Nat.land lo1 p.copF1) &&
             simdLe64 p.h64 (Nat.land hi1 p.copF1) (Nat.mul hiB p.copU1) &&
             simdLe64 p.h64 (Nat.mul loB p.copU5) (Nat.land lo5 p.copF5) &&
             simdLe64 p.h64 (Nat.land hi5 p.copF5) (Nat.mul hiB p.copU5)
       else false) := by
  unfold checkOneNonMax64F
  simp only [forceNat_eq]
  have hb := ryBounds64_1_eq tbl64 j p.nm.phi
  dsimp only at hb
  have hb1 := congrArg Prod.fst hb
  have hb2 := congrArg Prod.snd hb
  dsimp only at hb1 hb2
  rw [hb1, hb2]
  cases Nat.blt (ryBounds64 tbl64 1 j p.nm.phi).2 (Nat.shiftLeft 1 63) <;>
    cases p.nm.pComb <;> cases p.nm.isComb <;> rfl

private theorem foldl_phi_compact64 (tbl64 j : ℕ) :
    ∀ (ps : List ℕ) (lv0 hv0 : ℕ) (ok0 : Bool),
      let num1 := Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28
      let res := (ps.map fun phi =>
        let uMask := (sliceList.filter (fun sl => Nat.beq sl.phi phi)).foldl
          (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) 0
        let sc := compactMaskOf uMask
        PhiCompactMask.mk phi sc.1 sc.2).foldl
        (evalPhiCompactStep64 tbl64 j num1) (lv0, hv0, ok0)
      res.1 = lv0 + slotSum 64 2754 (fun i =>
        (ps.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
          if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
            if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then (ryBounds64 tbl64 1 j phi).1 else 0
          else 0).sum).sum) ∧
      res.2.1 = hv0 + slotSum 64 2754 (fun i =>
        (ps.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
          if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
            if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then (ryBounds64 tbl64 1 j phi).2 else 0
          else 0).sum).sum) ∧
      (res.2.2 = true ↔ ok0 = true ∧ ∀ phi ∈ ps, (ryBounds64 tbl64 1 j phi).2 < 2 ^ 63) := by
  intro ps; induction ps with
  | nil => intro lv0 hv0 ok0; simp [slotSum]
  | cons phi rest ih =>
    intro lv0 hv0 ok0
    dsimp only
    simp only [List.map_cons, List.foldl_cons, evalPhiCompactStep64, forceNat_eq]
    have hsubL : ∀ sl ∈ sliceList.filter (fun sl => Nat.beq sl.phi phi), sl.bin < 17 ∧ sl.off + sl.H ≤ 162 := by
      intro sl hsl; have := slice_bounds_of_mem (List.mem_filter.mp hsl).1; exact ⟨this.1, this.2.1⟩
    set uMask := (sliceList.filter (fun sl => Nat.beq sl.phi phi)).foldl (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) 0
    have hu : uMask =
        slotSum 64 2754 (fun i => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
          if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
            if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then 1 else 0 else 0).sum) := by
      dsimp only [uMask]
      have hfn : (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) =
          (fun acc sl => Nat.add acc (Nat.shiftLeft (slotSum 64 sl.H
            (fun r => if Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q then 1 else 0)) (Nat.mul 64 sl.slotBase))) := by
        funext acc sl; unfold sliceCopUnitAt; rw [copUnitSlot_eq]
      rw [hfn]
      exact foldl_slice_slotSum (L := sliceList.filter (fun sl => Nat.beq sl.phi phi)) hsubL
        (fun sl r => if Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q then 1 else 0)
    have hcm := compactMaskOf_spec uMask
    have hsh_mul (x : ℕ) : Nat.shiftLeft (Nat.mul x (compactMaskOf uMask).2) (compactMaskOf uMask).1 = Nat.mul x uMask := by
      have h1 : ∀ a b s : ℕ, Nat.shiftLeft (Nat.mul a b) s = Nat.mul a (Nat.shiftLeft b s) := by
        intro a b s; change (a * b) <<< s = a * (b <<< s); simp only [Nat.shiftLeft_eq]; ring
      rw [h1, hcm]
    have hb64 := ryBounds64_1_eq tbl64 j phi
    dsimp only at hb64
    have hb1 := congrArg Prod.fst hb64
    have hb2 := congrArg Prod.snd hb64
    dsimp only at hb1 hb2
    rw [hsh_mul, hsh_mul, hb1, hb2]
    have hrec := ih (Nat.add lv0 (Nat.mul (ryBounds64 tbl64 1 j phi).1 uMask))
      (Nat.add hv0 (Nat.mul (ryBounds64 tbl64 1 j phi).2 uMask))
      (ok0 && Nat.blt (ryBounds64 tbl64 1 j phi).2 (Nat.shiftLeft 1 63))
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec.1]; change lv0 + (ryBounds64 tbl64 1 j phi).1 * uMask + _ = _
      rw [hu, Nat.mul_comm (ryBounds64 tbl64 1 j phi).1, slotSum_mul, Nat.add_assoc, slotSum_add]
      apply congrArg (lv0 + ·); apply slotSum_congr; intro i _
      rw [map_slice_mul_sum, List.sum_cons]
    · rw [hrec.2.1]; change hv0 + (ryBounds64 tbl64 1 j phi).2 * uMask + _ = _
      rw [hu, Nat.mul_comm (ryBounds64 tbl64 1 j phi).2, slotSum_mul, Nat.add_assoc, slotSum_add]
      apply congrArg (hv0 + ·); apply slotSum_congr; intro i _
      rw [map_slice_mul_sum, List.sum_cons]
    · rw [hrec.2.2, Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq 63]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'; exact h2; exact h3 x hx'
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 phi (List.mem_cons_self ..)⟩, fun x hx => h2 x (List.mem_cons_of_mem _ hx)⟩

set_option maxHeartbeats 800000 in
theorem sliceSlotBound64F_sound {tbl64 K j : ℕ} {s : SuperState} (htbl : budTbl64Pos tbl64 = true)
    (hK : 6 * K = knot j) (hInv : SuperSlotInv K s)
    (hok : sliceSlotBound64F tbl64 j (Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28) s mkKnotZoneCtx = true) :
    ∀ lf ∈ maxModLeaves, lf.H = modPeriod lf.Q → lf.isComb = modIsComb lf.Q →
      lf.sh5 = modSh5 lf.Q → lf.phi ∈ maxPhis →
      ∀ a < lf.Q, a.Coprime lf.Q →
        |(∑ n ∈ residueRange (knot j) lf.Q a, roughWeight n) -
          ((knot j : ℝ) + mVal j) / (lf.Q.totient : ℝ)| ≤ (budR64For tbl64 lf.Q.totient j : ℝ) := by
  obtain ⟨fLo, fHi, hf59, hsLo, hsHi, hreal⟩ := hInv
  unfold sliceSlotBound64F mkKnotZoneCtx at hok
  dsimp only at hok
  rw [repNBits_eq 12 2754 _ 64 (by decide), shiftLeft_one_eq 63] at hok
  have haddN (a b : ℕ) : Nat.add a b = a + b := rfl
  have hslot_uniq : ∀ i < 2754,
      (sliceList.filter fun sl => Nat.ble sl.slotBase i && Nat.blt i (Nat.add sl.slotBase sl.H)).length ≤ 1 := by
    intro i hi
    have hd := slicesDisjoint_ok (i / 162) (by omega) (i % 162) (Nat.mod_lt i (by decide))
    have hcongr : ∀ sl ∈ sliceList,
        (Nat.ble sl.slotBase i && Nat.blt i (Nat.add sl.slotBase sl.H)) =
        (Nat.beq sl.bin (i / 162) && Nat.ble sl.off (i % 162) && Nat.blt (i % 162) (Nat.add sl.off sl.H)) := by
      intro sl hsl
      obtain ⟨hb, hoff, -, -⟩ := slice_bounds_of_mem hsl
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, SliceSpec.slotBase, haddN]
      have hdm := Nat.div_add_mod i 162
      have hml := Nat.mod_lt i (by decide : 0 < 162)
      constructor
      · rintro ⟨h1, h2⟩
        have heq : sl.bin = i / 162 := by omega
        rw [heq] at h1 h2 ⊢; exact ⟨⟨rfl, by omega⟩, by omega⟩
      · rintro ⟨⟨heq, h1⟩, h2⟩; rw [heq]; omega
    have hfilt : sliceList.filter (fun sl => Nat.ble sl.slotBase i && Nat.blt i (Nat.add sl.slotBase sl.H)) =
        sliceList.filter (fun sl => Nat.beq sl.bin (i / 162) && Nat.ble sl.off (i % 162) && Nat.blt (i % 162) (Nat.add sl.off sl.H)) := by
      suffices ∀ L : List SliceSpec, (∀ sl ∈ L,
          (Nat.ble sl.slotBase i && Nat.blt i (Nat.add sl.slotBase sl.H)) =
          (Nat.beq sl.bin (i / 162) && Nat.ble sl.off (i % 162) && Nat.blt (i % 162) (Nat.add sl.off sl.H))) →
          L.filter (fun sl => Nat.ble sl.slotBase i && Nat.blt i (Nat.add sl.slotBase sl.H)) =
          L.filter (fun sl => Nat.beq sl.bin (i / 162) && Nat.ble sl.off (i % 162) && Nat.blt (i % 162) (Nat.add sl.off sl.H)) from
        this sliceList hcongr
      intro L; induction L with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hc
        simp only [List.filter_cons, hc x (List.mem_cons_self ..), ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))]
    rw [hfilt]; exact hd
  let slotPred (i : ℕ) (sl : SliceSpec) : Bool :=
    Nat.ble sl.slotBase i && Nat.blt i (Nat.add sl.slotBase sl.H)
  let fullFn (i : ℕ) : ℕ :=
    (sliceList.map fun sl => if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
      if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then 2 ^ 64 - 1 else 0 else 0).sum
  have hfull_eq : sliceList.foldl (fun acc sl => Nat.add acc (sliceCopFullAt sl)) 0 =
      slotSum 64 2754 fullFn := by
    have hfn : (fun acc sl => Nat.add acc (sliceCopFullAt sl)) =
        (fun acc sl => Nat.add acc (Nat.shiftLeft (slotSum 64 sl.H
          (fun r => if Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q then 2 ^ 64 - 1 else 0)) (Nat.mul 64 sl.slotBase))) := by
      funext acc sl; unfold sliceCopFullAt; rw [copFullSlot_eq]
    rw [hfn]
    exact foldl_slice_slotSum (L := sliceList) (fun sl hsl => let p := slice_bounds_of_mem hsl; ⟨p.1, p.2.1⟩)
      (fun sl r => if Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q then 2 ^ 64 - 1 else 0)
  have hfull_at (sl : SliceSpec) (hsl : sl ∈ sliceList) (r : ℕ) (hr : r < sl.H) :
      fullFn (sl.slotBase + r) = if Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q then 2 ^ 64 - 1 else 0 := by
    obtain ⟨hb, hoff, -, -⟩ := slice_bounds_of_mem hsl
    have hlt : sl.slotBase + r < 2754 := by unfold SliceSpec.slotBase; omega
    dsimp only [fullFn]
    have hm : (sliceList.map fun x => if x.slotBase ≤ sl.slotBase + r ∧ sl.slotBase + r < x.slotBase + x.H then
        if Nat.Coprime (Nat.mod (6 * (sl.slotBase + r - x.slotBase) + sliceBranch x) x.Q) x.Q then 2 ^ 64 - 1 else 0 else 0) =
        (sliceList.map fun x => if slotPred (sl.slotBase + r) x = true then
        if Nat.Coprime (Nat.mod (6 * (sl.slotBase + r - x.slotBase) + sliceBranch x) x.Q) x.Q then 2 ^ 64 - 1 else 0 else 0) := by
      apply List.map_congr_left; intro x _
      dsimp only [slotPred]; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, haddN]
    rw [hm]
    have h1 := (list_sum_filter_le_one sliceList (slotPred (sl.slotBase + r))
      (fun x => if Nat.Coprime (Nat.mod (6 * (sl.slotBase + r - x.slotBase) + sliceBranch x) x.Q) x.Q then 2 ^ 64 - 1 else 0)
      (hslot_uniq _ hlt)).1 sl hsl (by dsimp only [slotPred]; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, haddN]; omega)
    simpa only [Nat.add_sub_cancel_left] using h1
  have hfull_lt (i : ℕ) (hi : i < 2754) : fullFn i < 2 ^ 64 := by
    dsimp only [fullFn]
    have hm : (sliceList.map fun x => if x.slotBase ≤ i ∧ i < x.slotBase + x.H then
        if Nat.Coprime (Nat.mod (6 * (i - x.slotBase) + sliceBranch x) x.Q) x.Q then 2 ^ 64 - 1 else 0 else 0) =
        (sliceList.map fun x => if slotPred i x = true then
        if Nat.Coprime (Nat.mod (6 * (i - x.slotBase) + sliceBranch x) x.Q) x.Q then 2 ^ 64 - 1 else 0 else 0) := by
      apply List.map_congr_left; intro x _
      dsimp only [slotPred]; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, haddN]
    rw [hm]
    exact (list_sum_filter_le_one sliceList (slotPred i) _ (hslot_uniq i hi)).2 (2 ^ 64)
      (fun _ _ _ => by split; exact Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos; exact Nat.two_pow_pos 64)
      (Nat.two_pow_pos 64)
  have hpf := foldl_phi_compact64 tbl64 j maxPhis 0 0 true
  dsimp only at hpf
  set res := (maxPhis.map fun phi =>
    let uMask := (sliceList.filter (fun sl => Nat.beq sl.phi phi)).foldl
      (fun acc sl => Nat.add acc (sliceCopUnitAt sl)) 0
    let sc := compactMaskOf uMask
    PhiCompactMask.mk phi sc.1 sc.2).foldl
    (evalPhiCompactStep64 tbl64 j (Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28)) (0, 0, true)
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hokB, hleLo⟩, hleHi⟩ := hok
  have hhi_lt_all : ∀ phi ∈ maxPhis, (ryBounds64 tbl64 1 j phi).2 < 2 ^ 63 := (hpf.2.2.mp hokB).2
  have hlo_lt_all : ∀ phi ∈ maxPhis, (ryBounds64 tbl64 1 j phi).1 < 2 ^ 63 := fun phi hphi => by
    have h2 := hhi_lt_all phi hphi
    have h1 := ryBounds64_fst_le_snd (tbl64 := tbl64) (sD := 1) (jj := j) (phi := phi) (budR64For_pos htbl (maxPhi_has_mod phi hphi))
    omega
  have hnodup : maxPhis.Nodup := maxPhis_nodup
  let loFn (i : ℕ) : ℕ := (maxPhis.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
    if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
      if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then (ryBounds64 tbl64 1 j phi).1 else 0
    else 0).sum).sum
  let hiFn (i : ℕ) : ℕ := (maxPhis.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
    if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
      if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then (ryBounds64 tbl64 1 j phi).2 else 0
    else 0).sum).sum
  have hlo_eq : res.1 = slotSum 64 2754 loFn := by simpa only [Nat.zero_add] using hpf.1
  have hhi_eq : res.2.1 = slotSum 64 2754 hiFn := by simpa only [Nat.zero_add] using hpf.2.1
  have hphi_at (bd : ℕ → ℕ) (i : ℕ) (hi : i < 2754) :
      (∀ phi ∈ maxPhis, bd phi < 2 ^ 63) →
      (maxPhis.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
        if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
          if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd phi else 0
        else 0).sum).sum < 2 ^ 63 ∧
      (∀ sl ∈ sliceList, sl.phi ∈ maxPhis → sl.slotBase ≤ i → i < sl.slotBase + sl.H →
        (maxPhis.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
          if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
            if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd phi else 0
          else 0).sum).sum =
        if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd sl.phi else 0) := by
    intro hbd
    have hflat (ps : List ℕ) (hnd : ps.Nodup) :
        (ps.map fun phi => ((sliceList.filter (fun sl => Nat.beq sl.phi phi)).map fun sl =>
          if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
            if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd phi else 0
          else 0).sum).sum =
        (sliceList.map fun sl => if slotPred i sl = true then
          if sl.phi ∈ ps ∧ Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd sl.phi else 0
        else 0).sum := by
      induction ps with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.not_mem_nil, false_and, ite_false, ite_self]
        symm
        exact (show ∀ L : List SliceSpec, (L.map fun _ => (0 : ℕ)).sum = 0 from fun L => by
          induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add, ih]) sliceList
      | cons p ps' ih =>
        obtain ⟨hnp, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons, ih hnd']
        have hstep (L : List SliceSpec) :
            ((L.filter (fun sl => Nat.beq sl.phi p)).map fun sl =>
              if sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H then
                if Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd p else 0
              else 0).sum +
            (L.map fun sl => if slotPred i sl = true then
              if sl.phi ∈ ps' ∧ Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd sl.phi else 0
            else 0).sum =
            (L.map fun sl => if slotPred i sl = true then
              if sl.phi ∈ p :: ps' ∧ Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd sl.phi else 0
            else 0).sum := by
          induction L with
          | nil => rfl
          | cons sl rest ihr =>
            by_cases hp : sl.phi = p
            · have hb : Nat.beq sl.phi p = true := Nat.beq_eq.mpr hp
              simp only [List.filter_cons, hb, ite_true, List.map_cons, List.sum_cons]
              have hsp : (sl.slotBase ≤ i ∧ i < sl.slotBase + sl.H) ↔ slotPred i sl = true := by
                dsimp only [slotPred]; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, haddN]
              by_cases hc : slotPred i sl = true
              · rw [ite_eq_left (hsp.mpr hc), ite_eq_left hc, ite_eq_left hc, hp]
                simp only [hnp, false_and, ite_false, List.mem_cons_self, true_and, Nat.zero_add]
                rw [Nat.add_assoc, ihr]
              · rw [ite_eq_right (fun h => hc (hsp.mp h)), ite_eq_right hc, ite_eq_right hc]
                simp only [Nat.zero_add]; exact ihr
            · have hb : Nat.beq sl.phi p = false := Bool.eq_false_iff.mpr fun h => hp (Nat.beq_eq.mp h)
              simp only [List.filter_cons, hb, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
              have hmem : sl.phi ∈ p :: ps' ↔ sl.phi ∈ ps' := by simp [hp]
              simp only [hmem]; rw [← Nat.add_assoc, Nat.add_comm _ (if slotPred i sl = true then _ else 0), Nat.add_assoc, ihr]
        exact hstep sliceList
    rw [hflat maxPhis hnodup]
    have hlu := list_sum_filter_le_one sliceList (slotPred i)
      (fun sl => if sl.phi ∈ maxPhis ∧ Nat.Coprime (Nat.mod (6 * (i - sl.slotBase) + sliceBranch sl) sl.Q) sl.Q then bd sl.phi else 0)
      (hslot_uniq i hi)
    refine ⟨hlu.2 (2 ^ 63) (fun sl _ _ => ?_) (Nat.two_pow_pos 63), fun sl hsl hpm h1 h2 => ?_⟩
    · split_ifs with h
      · exact hbd sl.phi h.1
      · exact Nat.two_pow_pos 63
    · have := hlu.1 sl hsl (by dsimp only [slotPred]; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, haddN]; exact ⟨h1, h2⟩)
      rw [this]; simp only [hpm, true_and]
  have hlo_land : Nat.land s.lo (sliceList.foldl (fun acc sl => Nat.add acc (sliceCopFullAt sl)) 0) =
      slotSum 64 2754 (fun i => fLo i &&& fullFn i) := by
    rw [hsLo, hfull_eq]
    apply Nat.eq_of_testBit_eq; intro idx; rw [Bool.eq_iff_iff]
    change ((slotSum 64 2754 fLo) &&& (slotSum 64 2754 fullFn)).testBit idx = true ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true,
      slotSum_testBit (f := fLo) (by decide : 0 < 64) (fun i hi => (hf59 i hi).1.trans pow59_lt_pow64),
      slotSum_testBit (f := fullFn) (by decide : 0 < 64) hfull_lt,
      slotSum_testBit (f := fun i => fLo i &&& fullFn i) (by decide : 0 < 64) (fun i hi => (Nat.and_le_left (n := fLo i) (m := fullFn i)).trans_lt ((hf59 i hi).1.trans pow59_lt_pow64)),
      Nat.testBit_and, Bool.and_eq_true]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
  have hhi_land : Nat.land s.hi (sliceList.foldl (fun acc sl => Nat.add acc (sliceCopFullAt sl)) 0) =
      slotSum 64 2754 (fun i => fHi i &&& fullFn i) := by
    rw [hsHi, hfull_eq]
    apply Nat.eq_of_testBit_eq; intro idx; rw [Bool.eq_iff_iff]
    change ((slotSum 64 2754 fHi) &&& (slotSum 64 2754 fullFn)).testBit idx = true ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true,
      slotSum_testBit (f := fHi) (by decide : 0 < 64) (fun i hi => (hf59 i hi).2.trans pow59_lt_pow64),
      slotSum_testBit (f := fullFn) (by decide : 0 < 64) hfull_lt,
      slotSum_testBit (f := fun i => fHi i &&& fullFn i) (by decide : 0 < 64) (fun i hi => (Nat.and_le_left (n := fHi i) (m := fullFn i)).trans_lt ((hf59 i hi).2.trans pow59_lt_pow64)),
      Nat.testBit_and, Bool.and_eq_true]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
  rw [← simdH64_eq_slotSum 2754] at hleLo hleHi
  rw [hlo_eq, hlo_land] at hleLo
  rw [hhi_eq, hhi_land] at hleHi
  have hsLoAll := simdLe64_sound
    (fun i hi => (hphi_at (fun p => (ryBounds64 tbl64 1 j p).1) i hi hlo_lt_all).1)
    (fun i hi => (Nat.and_le_left (n := fLo i) (m := fullFn i)).trans_lt ((hf59 i hi).1.trans pow59_lt_pow63)) hleLo
  have hsHiAll := simdLe64_sound
    (fun i hi => (Nat.and_le_left (n := fHi i) (m := fullFn i)).trans_lt ((hf59 i hi).2.trans pow59_lt_pow63))
    (fun i hi => (hphi_at (fun p => (ryBounds64 tbl64 1 j p).2) i hi hhi_lt_all).1) hleHi
  intro lf hlf hH hC hS hpm a ha hcop
  have hlf_ok := maxModLeaves_ok lf hlf
  unfold leafOk at hlf_ok
  have hQ3 : 3 ≤ lf.Q := by simp only [Bool.and_eq_true, Nat.ble_eq] at hlf_ok; omega
  have hQ105 : lf.Q ≤ 105 := by simp only [Bool.and_eq_true, Nat.ble_eq] at hlf_ok; omega
  have hphiEq : lf.phi = lf.Q.totient := by simp only [Bool.and_eq_true, Nat.beq_eq] at hlf_ok; omega
  have hInd : IsIndepMod lf.Q := by
    refine ⟨hQ3, hQ105, ?_⟩
    cases hc : lf.isComb with
    | true =>
      rw [hc] at hlf_ok; simp only [ite_true, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hlf_ok
      rcases hlf_ok.2.2 with h1 | h2; exact Or.inl h1.1.1; exact Or.inr h2.1.1
    | false =>
      rw [hc] at hlf_ok; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hlf_ok
      rcases hlf_ok.2.2 with h1 | h2; exact Or.inl h1.1.1; exact Or.inr h2.1.1
  have hslot_bd (sl : SliceSpec) (hsl : sl ∈ sliceList) (hsQ : sl.Q = lf.Q) (hsPhi : sl.phi = lf.phi)
      (r : ℕ) (hr : r < sl.H) (hrc : Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q) :
      (ryBounds64 tbl64 1 j lf.phi).1 ≤ fLo (sl.slotBase + r) ∧ fHi (sl.slotBase + r) ≤ (ryBounds64 tbl64 1 j lf.phi).2 := by
    obtain ⟨hb, hoff, -, -⟩ := slice_bounds_of_mem hsl
    have hi : sl.slotBase + r < 2754 := by unfold SliceSpec.slotBase; omega
    have hL1 := hsLoAll (sl.slotBase + r) hi
    have hH1 := hsHiAll (sl.slotBase + r) hi
    have hfa := hfull_at sl hsl r hr
    rw [ite_eq_left hrc] at hfa
    have haLo : fLo (sl.slotBase + r) &&& fullFn (sl.slotBase + r) = fLo (sl.slotBase + r) := by
      rw [hfa, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ((hf59 _ hi).1.trans pow59_lt_pow64)]
    have haHi : fHi (sl.slotBase + r) &&& fullFn (sl.slotBase + r) = fHi (sl.slotBase + r) := by
      rw [hfa, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ((hf59 _ hi).2.trans pow59_lt_pow64)]
    have hlv := (hphi_at (fun p => (ryBounds64 tbl64 1 j p).1) (sl.slotBase + r) hi hlo_lt_all).2 sl hsl (hsPhi ▸ hpm) (by omega) (by omega)
    have hhv := (hphi_at (fun p => (ryBounds64 tbl64 1 j p).2) (sl.slotBase + r) hi hhi_lt_all).2 sl hsl (hsPhi ▸ hpm) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, ite_eq_left hrc, hsPhi] at hlv hhv
    rw [hlv, haLo] at hL1; rw [hhv, haHi] at hH1
    exact ⟨hL1, hH1⟩
  have hval_nn : 0 ≤ ∑ n ∈ residueRange (knot j) lf.Q a, roughWeight n :=
    Finset.sum_nonneg fun n _ => by unfold roughWeight; split; exact Real.log_nonneg (by have := Nat.minFac_le (show 0 < n by by_contra h0; simp [show n = 0 by omega, cutoff] at *); exact_mod_cast (by unfold cutoff at *; omega)); exact le_refl 0
  have hkm : knotSub 1 j = knot j := by unfold knotSub knot; simp
  have hmm : mValSub 1 j = mVal j := by simpa only [Nat.one_mul] using mValSub_mul (sD := 1) (j := j) (by decide)
  cases hc : lf.isComb with
  | true =>
    have hmc : modIsComb lf.Q = true := hc ▸ hC.symm
    obtain ⟨r, hr, hrEq, hsum⟩ := residueRange_comb_eq (K := K) hInd hmc ha hcop
    let sl : SliceSpec := ⟨lf.Q, lf.phi, lf.H, 0, lf.sh5, lf.bin1, lf.off1⟩
    have hsl : sl ∈ sliceList := List.mem_flatMap.mpr ⟨lf, hlf, by unfold leafSlices; simp [hc, sl]⟩
    have hr' : r < sl.H := by simpa only [sl, hH] using hr
    have hrc : Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q := by
      change Nat.Coprime ((6 * r + 1) % lf.Q) lf.Q; rwa [hrEq]
    have hbd := hslot_bd sl hsl rfl rfl r hr' hrc
    have hsr := hreal sl hsl r hr'
    have hreq : sliceRealSum K sl r = ∑ n ∈ residueRange (knot j) lf.Q a, roughWeight n := by
      rw [← hK, hsum]; unfold sliceRealSum; simp [sl, hH, hS]
    rw [hreq] at hsr
    have hfin := ryBounds64_sound (tbl64 := tbl64) (sD := 1) (jj := j) (phi := lf.Q.totient) (by decide)
      (Nat.totient_pos.mpr (by omega)) hval_nn hsr.1 hsr.2 (hphiEq ▸ hbd.1) (hphiEq ▸ hbd.2)
    simpa only [hkm, hmm, Nat.div_one] using hfin
  | false =>
    have hmc : modIsComb lf.Q = false := hc ▸ hC.symm
    rcases residueRange_twoBr_eq (K := K) hInd hmc ha hcop with ⟨r, hr, hrEq, hsum⟩ | ⟨r, hr, hrEq, hsum⟩
    · let sl : SliceSpec := ⟨lf.Q, lf.phi, lf.H, 1, 0, lf.bin1, lf.off1⟩
      have hsl : sl ∈ sliceList := List.mem_flatMap.mpr ⟨lf, hlf, by unfold leafSlices; simp [hc, sl]⟩
      have hr' : r < sl.H := by simpa only [sl, hH] using hr
      have hrc : Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q := by
        change Nat.Coprime ((6 * r + 1) % lf.Q) lf.Q; rwa [hrEq]
      have hbd := hslot_bd sl hsl rfl rfl r hr' hrc
      have hsr := hreal sl hsl r hr'
      have hreq : sliceRealSum K sl r = ∑ n ∈ residueRange (knot j) lf.Q a, roughWeight n := by
        rw [← hK, hsum]; unfold sliceRealSum; simp [sl, hH]
      rw [hreq] at hsr
      have hfin := ryBounds64_sound (tbl64 := tbl64) (sD := 1) (jj := j) (phi := lf.Q.totient) (by decide)
        (Nat.totient_pos.mpr (by omega)) hval_nn hsr.1 hsr.2 (hphiEq ▸ hbd.1) (hphiEq ▸ hbd.2)
      simpa only [hkm, hmm, Nat.div_one] using hfin
    · let sl : SliceSpec := ⟨lf.Q, lf.phi, lf.H, 2, 0, lf.bin5, lf.off5⟩
      have hsl : sl ∈ sliceList := List.mem_flatMap.mpr ⟨lf, hlf, by unfold leafSlices; simp [hc, sl]⟩
      have hr' : r < sl.H := by simpa only [sl, hH] using hr
      have hrc : Nat.Coprime (Nat.mod (6 * r + sliceBranch sl) sl.Q) sl.Q := by
        change Nat.Coprime ((6 * r + 5) % lf.Q) lf.Q; rwa [hrEq]
      have hbd := hslot_bd sl hsl rfl rfl r hr' hrc
      have hsr := hreal sl hsl r hr'
      have hreq : sliceRealSum K sl r = ∑ n ∈ residueRange (knot j) lf.Q a, roughWeight n := by
        rw [← hK, hsum]; unfold sliceRealSum; simp [sl, hH]
      rw [hreq] at hsr
      have hfin := ryBounds64_sound (tbl64 := tbl64) (sD := 1) (jj := j) (phi := lf.Q.totient) (by decide)
        (Nat.totient_pos.mpr (by omega)) hval_nn hsr.1 hsr.2 (hphiEq ▸ hbd.1) (hphiEq ▸ hbd.2)
      simpa only [hkm, hmm, Nat.div_one] using hfin


set_option maxHeartbeats 800000 in
theorem checkOneNonMax64F_sound {tbl64 K j : ℕ} {s : SuperState} {nm : NonMaxDesc} (htbl : budTbl64Pos tbl64 = true)
    (hK : 6 * K = knot j) (hInv : SuperSlotInv K s) (hnm : nm ∈ nonMaxList)
    (hok : checkOneNonMax64F tbl64 j (Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28) (splitBins8to16 s.lo) (splitBins8to16 s.hi) (mkNonMaxPre nm) = true) :
    ∀ a < nm.q, a.Coprime nm.q →
      |(∑ n ∈ residueRange (knot j) nm.q a, roughWeight n) -
        ((knot j : ℝ) + mVal j) / (nm.q.totient : ℝ)| ≤ (budR64For tbl64 nm.q.totient j : ℝ) := by
  obtain ⟨fLo, fHi, hf59, hsLo, hsHi, hreal⟩ := hInv
  have hmulN (a b : ℕ) : Nat.mul a b = a * b := rfl
  have hmodN (a b : ℕ) : Nat.mod a b = a % b := rfl
  have hok_nm := nonMaxList_ok nm hnm
  unfold nonMaxOk at hok_nm
  have hok_parts := hok_nm
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, beq_iff_eq, hmulN, hmodN] at hok_parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq3, hq105⟩, hphiEq⟩, hphiPos⟩, hHqEq⟩, hHqPos⟩, hCombEq⟩, hSh5Eq⟩, hmPos⟩, hm10⟩, hHpEq⟩, hbin1_8⟩, hbin1_17⟩, _⟩ := hok_parts
  have hInd : IsIndepMod nm.q := by
    have hmem : nm.q ∈ all78Mods :=
      of_decide_eq_true (List.all_eq_true.mp nonMaxList_mem_all78 nm hnm)
    unfold all78Mods at hmem
    have hf := (List.mem_filter.mp hmem).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hf
    exact ⟨hq3, hq105, hf.2⟩
  rw [checkOneNonMax64F_eq_ite] at hok; dsimp only [mkNonMaxPre] at hok
  cases hhiB : Nat.blt (ryBounds64 tbl64 1 j nm.phi).2 (Nat.shiftLeft 1 63) with
  | false => rw [hhiB] at hok; cases hok
  | true =>
    simp only [hhiB, ite_true] at hok
    have hhiB_lt : (ryBounds64 tbl64 1 j nm.phi).2 < 2 ^ 63 := by
      have := Nat.blt_eq.mp hhiB; rwa [shiftLeft_one_eq] at this
    have hloB_lt : (ryBounds64 tbl64 1 j nm.phi).1 < 2 ^ 63 := by
      have h1 := ryBounds64_fst_le_snd (tbl64 := tbl64) (sD := 1) (jj := j) (phi := nm.phi)
        (budR64For_pos htbl ⟨nm.q, mod_mem_all78 hInd, hphiEq.symm⟩)
      omega
    have hkm : knotSub 1 j = knot j := by unfold knotSub knot; simp
    have hmm : mValSub 1 j = mVal j := by simpa only [Nat.one_mul] using mValSub_mul (sD := 1) (j := j) (by decide)
    have hfold_extract (sl : SliceSpec) (hsl : sl ∈ sliceList) (hsH : sl.H = nm.Hp)
        (hsB : sl.bin = nm.bin1 ∨ sl.bin = nm.bin5) (hbin8 : 8 ≤ sl.bin) :
        let off := sl.off
        let bLo := splitBins8to16 s.lo sl.bin
        let bHi := splitBins8to16 s.hi sl.bin
        fold64 nm.Hq nm.m (Nat.land (Nat.shiftRight bLo (Nat.mul 64 off)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 nm.Hp)) 1)) =
          slotSum 64 nm.Hq (fun r0 => ∑ t ∈ Finset.range nm.m, fLo (sl.slotBase + (r0 + nm.Hq * t))) ∧
        fold64 nm.Hq nm.m (Nat.land (Nat.shiftRight bHi (Nat.mul 64 off)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 nm.Hp)) 1)) =
          slotSum 64 nm.Hq (fun r0 => ∑ t ∈ Finset.range nm.m, fHi (sl.slotBase + (r0 + nm.Hq * t))) := by
      obtain ⟨hb17, hoff, -, -⟩ := slice_bounds_of_mem hsl
      dsimp only
      rw [hsLo, hsHi, splitBins8to16_eq (fun i hi => (hf59 i hi).1.trans pow59_lt_pow64) hbin8 hb17,
          splitBins8to16_eq (fun i hi => (hf59 i hi).2.trans pow59_lt_pow64) hbin8 hb17,
          two_pow_sub_one_eq, hmulN, hmulN,
          extract_slice_slotSum (by omega) (fun t ht => (hf59 _ (by omega)).1.trans pow59_lt_pow64),
          extract_slice_slotSum (by omega) (fun t ht => (hf59 _ (by omega)).2.trans pow59_lt_pow64)]
      rw [hHpEq, fold64_sound hHqPos (fun r hr => (hf59 _ (by omega)).1.trans pow59_lt_pow64),
          fold64_sound hHqPos (fun r hr => (hf59 _ (by omega)).2.trans pow59_lt_pow64)]
      constructor
      · apply slotSum_congr; intro r0 _; apply Finset.sum_congr rfl; intro t _
        apply congrArg fLo; unfold SliceSpec.slotBase; omega
      · apply slotSum_congr; intro r0 _; apply Finset.sum_congr rfl; intro t _
        apply congrArg fHi; unfold SliceSpec.slotBase; omega
    cases hpC : nm.pComb with
    | true =>
      rw [hpC] at hok hok_nm
      simp only [ite_true, Bool.and_eq_true, Nat.blt_eq] at hok hok_nm
      obtain ⟨⟨hCombT, hsh5_lt⟩, hEX⟩ := hok_nm.2
      obtain ⟨sl, hsl, hsp⟩ := List.any_eq_true.mp hEX
      simp only [Bool.and_eq_true, Nat.beq_eq, hmodN] at hsp
      obtain ⟨⟨⟨⟨⟨_, hsH⟩, hsK⟩, hsB⟩, hsO⟩, hsSh⟩ := hsp
      have hfe := hfold_extract sl hsl hsH (Or.inl hsB) (hsB.symm ▸ hbin1_8)
      dsimp only at hfe
      rw [hsB, hsO] at hfe
      rw [hfe.1, hfe.2] at hok
      have hlt_lo : ∀ r0 < nm.Hq, (∑ t ∈ Finset.range nm.m, fLo (sl.slotBase + (r0 + nm.Hq * t))) < 2 ^ 63 := by
        intro r0 hr0
        obtain ⟨hb17, hoff, -, -⟩ := slice_bounds_of_mem hsl
        have h1 : (∑ t ∈ Finset.range nm.m, fLo (sl.slotBase + (r0 + nm.Hq * t))) ≤ ∑ _t ∈ Finset.range nm.m, (2 ^ 59 - 1) :=
          Finset.sum_le_sum fun t ht => by
            have ht' := Finset.mem_range.mp ht
            have hlt1 : r0 + nm.Hq * t < nm.Hp := by
              rw [hHpEq]; have : nm.Hq * (t + 1) ≤ nm.Hq * nm.m := Nat.mul_le_mul_left _ ht'; rw [Nat.mul_succ] at this; omega
            have := (hf59 (sl.slotBase + (r0 + nm.Hq * t)) (by unfold SliceSpec.slotBase; omega)).1
            omega
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
        have : nm.m * (2 ^ 59 - 1) ≤ 10 * (2 ^ 59 - 1) := Nat.mul_le_mul_right _ hm10
        have : 10 * (2 ^ 59 - 1) < 2 ^ 63 := ten_pow59_lt_pow63
        omega
      have hlt_hi : ∀ r0 < nm.Hq, (∑ t ∈ Finset.range nm.m, fHi (sl.slotBase + (r0 + nm.Hq * t))) < 2 ^ 63 := by
        intro r0 hr0
        obtain ⟨hb17, hoff, -, -⟩ := slice_bounds_of_mem hsl
        have h1 : (∑ t ∈ Finset.range nm.m, fHi (sl.slotBase + (r0 + nm.Hq * t))) ≤ ∑ _t ∈ Finset.range nm.m, (2 ^ 59 - 1) :=
          Finset.sum_le_sum fun t ht => by
            have ht' := Finset.mem_range.mp ht
            have hlt1 : r0 + nm.Hq * t < nm.Hp := by
              rw [hHpEq]; have : nm.Hq * (t + 1) ≤ nm.Hq * nm.m := Nat.mul_le_mul_left _ ht'; rw [Nat.mul_succ] at this; omega
            have := (hf59 (sl.slotBase + (r0 + nm.Hq * t)) (by unfold SliceSpec.slotBase; omega)).2
            omega
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
        have : nm.m * (2 ^ 59 - 1) ≤ 10 * (2 ^ 59 - 1) := Nat.mul_le_mul_right _ hm10
        have : 10 * (2 ^ 59 - 1) < 2 ^ 63 := ten_pow59_lt_pow63
        omega
      have hband := simdBand_sound hloB_lt hhiB_lt hlt_lo hlt_hi hok.1 hok.2
      intro a ha hcop
      have hmc : modIsComb nm.q = true := hCombT ▸ hCombEq.symm
      obtain ⟨r, hr, hrEq, hsum⟩ := residueRange_comb_eq (K := K) hInd hmc ha hcop
      rw [← hHqEq] at hr
      have hrc : Nat.Coprime (Nat.mod (6 * r + 1) nm.q) nm.q := by rw [hmodN, hrEq]; exact hcop
      have hbd := hband r hr hrc
      have hsum_real : (∑ t ∈ Finset.range nm.m, sliceRealSum K sl (r + nm.Hq * t)) =
          ∑ n ∈ residueRange (knot j) nm.q a, roughWeight n := by
        rw [← hK, hsum, ← hHqEq, ← hSh5Eq]
        unfold sliceRealSum; simp only [hsK, ite_true, Finset.sum_add_distrib]
        have h1 : (∑ t ∈ Finset.range nm.m, branchRoughSum K sl.H 1 (r + nm.Hq * t)) = branchRoughSum K nm.Hq 1 r := by
          rw [hsH, hHpEq]; exact branchRoughSum_fold hHqPos hmPos hr
        have h5 : (∑ t ∈ Finset.range nm.m, branchRoughSum K sl.H 5 ((r + nm.Hq * t + sl.H - sl.sh5) % sl.H)) =
            branchRoughSum K nm.Hq 5 ((r + nm.Hq - nm.sh5) % nm.Hq) := by
          have hsl_sh := (slice_bounds_of_mem hsl).2.2.2 hsK
          set r5 := (r + nm.Hq - nm.sh5) % nm.Hq
          have hr5 : r5 < nm.Hq := Nat.mod_lt _ hHqPos
          have hbij : (∑ t ∈ Finset.range nm.m, branchRoughSum K sl.H 5 ((r + nm.Hq * t + sl.H - sl.sh5) % sl.H)) =
              ∑ u ∈ Finset.range nm.m, branchRoughSum K sl.H 5 (r5 + nm.Hq * u) := by
            have hsh_lt : sl.sh5 < nm.Hq * nm.m := by rw [← hHpEq, ← hsH]; exact hsl_sh.2
            have hsh_dm := Nat.div_add_mod sl.sh5 nm.Hq
            have hsh_mod : sl.sh5 % nm.Hq = nm.sh5 := hsSh
            refine Finset.sum_bij (fun t _ => ((r + nm.Hq * t + sl.H - sl.sh5) % sl.H) / nm.Hq) ?_ ?_ ?_ ?_
            · intro t _; exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hHqPos).mpr
                (by rw [Nat.mul_comm nm.m nm.Hq, ← hHpEq, ← hsH]; exact Nat.mod_lt _ (by omega)))
            · intro t1 ht1 t2 ht2 heq
              have ht1' := Finset.mem_range.mp ht1; have ht2' := Finset.mem_range.mp ht2
              have hm1 (t : ℕ) : ((r + nm.Hq * t + sl.H - sl.sh5) % sl.H) % nm.Hq = r5 := by
                rw [Nat.mod_mod_of_dvd _ (by rw [hsH, hHpEq]; exact dvd_mul_right _ _)]
                have hadd : (r + nm.Hq * t + sl.H - sl.sh5 + sl.sh5) % nm.Hq = (r5 + sl.sh5) % nm.Hq := by
                  rw [Nat.sub_add_cancel (by omega), hsH, hHpEq,
                      show r + nm.Hq * t + nm.Hq * nm.m = r + nm.Hq * (t + nm.m) by ring,
                      Nat.add_mul_mod_self_left]
                  dsimp only [r5]; rw [Nat.add_mod, Nat.mod_mod, hsh_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show r + nm.Hq - nm.sh5 + nm.sh5 = r + nm.Hq by omega, Nat.add_mod_right]
                have hcan := Nat.ModEq.add_right_cancel' sl.sh5 hadd
                change _ % nm.Hq = _ % nm.Hq at hcan
                rwa [Nat.mod_eq_of_lt hr5] at hcan
              have hval_eq : (r + nm.Hq * t1 + sl.H - sl.sh5) % sl.H = (r + nm.Hq * t2 + sl.H - sl.sh5) % sl.H := by
                rw [← Nat.div_add_mod ((r + nm.Hq * t1 + sl.H - sl.sh5) % sl.H) nm.Hq,
                    ← Nat.div_add_mod ((r + nm.Hq * t2 + sl.H - sl.sh5) % sl.H) nm.Hq, heq, hm1 t1, hm1 t2]
              have hcan1 : (r + nm.Hq * t1 + sl.H - sl.sh5 + sl.sh5) % sl.H = (r + nm.Hq * t2 + sl.H - sl.sh5 + sl.sh5) % sl.H := by
                rw [Nat.add_mod _ sl.sh5, hval_eq, ← Nat.add_mod]
              rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
                  Nat.add_mod_right, Nat.add_mod_right] at hcan1
              have h1lt : r + nm.Hq * t1 < sl.H := by
                rw [hsH, hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht1'; rw [Nat.mul_succ] at this; omega
              have h2lt : r + nm.Hq * t2 < sl.H := by
                rw [hsH, hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht2'; rw [Nat.mul_succ] at this; omega
              rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hcan1
              exact Nat.eq_of_mul_eq_mul_left hHqPos (by omega)
            · intro u hu
              have hu' := Finset.mem_range.mp hu
              set x := (r5 + nm.Hq * u + sl.sh5) % sl.H
              have hx_lt : x < sl.H := Nat.mod_lt _ (by omega)
              have hx_mod : x % nm.Hq = r := by
                dsimp only [x]
                rw [Nat.mod_mod_of_dvd _ (by rw [hsH, hHpEq]; exact dvd_mul_right _ _)]
                rw [show r5 + nm.Hq * u + sl.sh5 = (r5 + sl.sh5) + nm.Hq * u by ring,
                    Nat.add_mul_mod_self_left, Nat.add_mod, hsh_mod]
                dsimp only [r5]; rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show r + nm.Hq - nm.sh5 + nm.sh5 = r + nm.Hq by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
              refine ⟨x / nm.Hq, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hHqPos).mpr (by rw [Nat.mul_comm nm.m nm.Hq, ← hHpEq, ← hsH]; exact hx_lt)), ?_⟩
              have hx_eq : r + nm.Hq * (x / nm.Hq) = x := by have := Nat.div_add_mod x nm.Hq; omega
              rw [hx_eq]
              have hback : (x + sl.H - sl.sh5) % sl.H = r5 + nm.Hq * u := by
                have hadd : (x + sl.H - sl.sh5 + sl.sh5) % sl.H = (r5 + nm.Hq * u + sl.sh5) % sl.H := by
                  rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right]; dsimp only [x]; rw [Nat.mod_mod]
                have hcan := Nat.ModEq.add_right_cancel' sl.sh5 hadd
                change _ % sl.H = _ % sl.H at hcan
                have hult : r5 + nm.Hq * u < sl.H := by
                  rw [hsH, hHpEq]; have := Nat.mul_le_mul_left nm.Hq hu'; rw [Nat.mul_succ] at this; omega
                rw [Nat.mod_eq_of_lt hult] at hcan; exact hcan
              rw [hback, Nat.add_mul_div_left _ _ hHqPos, Nat.div_eq_of_lt hr5, Nat.zero_add]
            · intro t _
              have hm1 : ((r + nm.Hq * t + sl.H - sl.sh5) % sl.H) % nm.Hq = r5 := by
                rw [Nat.mod_mod_of_dvd _ (by rw [hsH, hHpEq]; exact dvd_mul_right _ _)]
                have hadd : (r + nm.Hq * t + sl.H - sl.sh5 + sl.sh5) % nm.Hq = (r5 + sl.sh5) % nm.Hq := by
                  rw [Nat.sub_add_cancel (by omega), hsH, hHpEq,
                      show r + nm.Hq * t + nm.Hq * nm.m = r + nm.Hq * (t + nm.m) by ring,
                      Nat.add_mul_mod_self_left]
                  dsimp only [r5]; rw [Nat.add_mod, Nat.mod_mod, hsh_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show r + nm.Hq - nm.sh5 + nm.sh5 = r + nm.Hq by omega, Nat.add_mod_right]
                have hcan := Nat.ModEq.add_right_cancel' sl.sh5 hadd
                change _ % nm.Hq = _ % nm.Hq at hcan
                rwa [Nat.mod_eq_of_lt hr5] at hcan
              apply congrArg (branchRoughSum K sl.H 5); have := Nat.div_add_mod ((r + nm.Hq * t + sl.H - sl.sh5) % sl.H) nm.Hq; omega
          rw [hbij, hsH, hHpEq]; exact branchRoughSum_fold hHqPos hmPos hr5
        rw [h1, h5]
      have hloR : ((∑ t ∈ Finset.range nm.m, fLo (sl.slotBase + (r + nm.Hq * t)) : ℕ) : ℝ) ≤
          (srScale : ℝ) * ∑ n ∈ residueRange (knot j) nm.q a, roughWeight n := by
        rw [← hsum_real, Nat.cast_sum, Finset.mul_sum]
        apply Finset.sum_le_sum; intro t ht
        have ht' := Finset.mem_range.mp ht
        have hlt1 : r + nm.Hq * t < sl.H := by
          rw [hsH, hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht'; rw [Nat.mul_succ] at this; omega
        exact (hreal sl hsl _ hlt1).1
      have hhiR : (srScale : ℝ) * ∑ n ∈ residueRange (knot j) nm.q a, roughWeight n ≤
          ((∑ t ∈ Finset.range nm.m, fHi (sl.slotBase + (r + nm.Hq * t)) : ℕ) : ℝ) := by
        rw [← hsum_real, Nat.cast_sum, Finset.mul_sum]
        apply Finset.sum_le_sum; intro t ht
        have ht' := Finset.mem_range.mp ht
        have hlt1 : r + nm.Hq * t < sl.H := by
          rw [hsH, hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht'; rw [Nat.mul_succ] at this; omega
        exact (hreal sl hsl _ hlt1).2
      have hval_nn : 0 ≤ ∑ n ∈ residueRange (knot j) nm.q a, roughWeight n :=
        Finset.sum_nonneg fun n _ => by unfold roughWeight; split; exact Real.log_nonneg (by have := Nat.minFac_le (show 0 < n by by_contra h0; simp [show n = 0 by omega, cutoff] at *); exact_mod_cast (by unfold cutoff at *; omega)); exact le_refl 0
      have hfin := ryBounds64_sound (tbl64 := tbl64) (sD := 1) (jj := j) (phi := nm.q.totient) (by decide)
        (Nat.totient_pos.mpr (by omega)) hval_nn hloR hhiR (hphiEq ▸ hbd.1) (hphiEq ▸ hbd.2)
      simpa only [hkm, hmm, Nat.div_one] using hfin
    | false =>
      rw [hpC] at hok hok_nm
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok hok_nm
      obtain ⟨⟨⟨⟨⟨hbin5_8, hbin5_17⟩, hsh5_chk⟩, hm5_chk⟩, hEX1⟩, hEX5⟩ := hok_nm.2
      obtain ⟨sl1, hsl1, hsp1⟩ := List.any_eq_true.mp hEX1
      obtain ⟨sl5, hsl5, hsp5⟩ := List.any_eq_true.mp hEX5
      simp only [Bool.and_eq_true, Nat.beq_eq] at hsp1 hsp5
      obtain ⟨⟨⟨⟨_, hsH1⟩, hsK1⟩, hsB1⟩, hsO1⟩ := hsp1
      obtain ⟨⟨⟨⟨_, hsH5⟩, hsK5⟩, hsB5⟩, hsO5⟩ := hsp5
      have hfe1 := hfold_extract sl1 hsl1 hsH1 (Or.inl hsB1) (hsB1.symm ▸ hbin1_8)
      have hfe5 := hfold_extract sl5 hsl5 hsH5 (Or.inr hsB5) (hsB5.symm ▸ hbin5_8)
      dsimp only at hfe1 hfe5
      rw [hsB1, hsO1] at hfe1; rw [hsB5, hsO5] at hfe5
      rw [hfe1.1, hfe1.2, hfe5.1, hfe5.2] at hok
      let gLo1 (r0 : ℕ) := ∑ t ∈ Finset.range nm.m, fLo (sl1.slotBase + (r0 + nm.Hq * t))
      let gHi1 (r0 : ℕ) := ∑ t ∈ Finset.range nm.m, fHi (sl1.slotBase + (r0 + nm.Hq * t))
      let gLo5 (r0 : ℕ) := ∑ t ∈ Finset.range nm.m, fLo (sl5.slotBase + (r0 + nm.Hq * t))
      let gHi5 (r0 : ℕ) := ∑ t ∈ Finset.range nm.m, fHi (sl5.slotBase + (r0 + nm.Hq * t))
      have hg_le (sl : SliceSpec) (hsl : sl ∈ sliceList) (hsH : sl.H = nm.Hp) (F : ℕ → ℕ)
          (hF : ∀ i < 2754, F i < 2 ^ 59) (r0 : ℕ) (hr0 : r0 < nm.Hq) :
          (∑ t ∈ Finset.range nm.m, F (sl.slotBase + (r0 + nm.Hq * t))) ≤ nm.m * (2 ^ 59 - 1) := by
        obtain ⟨hb17, hoff, -, -⟩ := slice_bounds_of_mem hsl
        have h1 : (∑ t ∈ Finset.range nm.m, F (sl.slotBase + (r0 + nm.Hq * t))) ≤ ∑ _t ∈ Finset.range nm.m, (2 ^ 59 - 1) :=
          Finset.sum_le_sum fun t ht => by
            have ht' := Finset.mem_range.mp ht
            have hlt1 : r0 + nm.Hq * t < nm.Hp := by
              rw [hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht'; rw [Nat.mul_succ] at this; omega
            have := hF (sl.slotBase + (r0 + nm.Hq * t)) (by unfold SliceSpec.slotBase; omega)
            omega
        simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using h1
      have hg1_real (r0 : ℕ) (hr0 : r0 < nm.Hq) :
          (gLo1 r0 : ℝ) ≤ (srScale : ℝ) * branchRoughSum K nm.Hq 1 r0 ∧
          (srScale : ℝ) * branchRoughSum K nm.Hq 1 r0 ≤ (gHi1 r0 : ℝ) := by
        have hb : branchRoughSum K nm.Hq 1 r0 = ∑ t ∈ Finset.range nm.m, sliceRealSum K sl1 (r0 + nm.Hq * t) := by
          unfold sliceRealSum; simp only [hsK1, show ¬(1 = 0) by decide, ite_false, ite_true]
          rw [hsH1, hHpEq]; exact (branchRoughSum_fold hHqPos hmPos hr0).symm
        rw [hb, Finset.mul_sum]; dsimp only [gLo1, gHi1]; rw [Nat.cast_sum, Nat.cast_sum]
        constructor <;> apply Finset.sum_le_sum <;> intro t ht
        · have ht' := Finset.mem_range.mp ht
          have hlt1 : r0 + nm.Hq * t < sl1.H := by
            rw [hsH1, hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht'; rw [Nat.mul_succ] at this; omega
          exact (hreal sl1 hsl1 _ hlt1).1
        · have ht' := Finset.mem_range.mp ht
          have hlt1 : r0 + nm.Hq * t < sl1.H := by
            rw [hsH1, hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht'; rw [Nat.mul_succ] at this; omega
          exact (hreal sl1 hsl1 _ hlt1).2
      have hg5_real (r0 : ℕ) (hr0 : r0 < nm.Hq) :
          (gLo5 r0 : ℝ) ≤ (srScale : ℝ) * branchRoughSum K nm.Hq 5 r0 ∧
          (srScale : ℝ) * branchRoughSum K nm.Hq 5 r0 ≤ (gHi5 r0 : ℝ) := by
        have hb : branchRoughSum K nm.Hq 5 r0 = ∑ t ∈ Finset.range nm.m, sliceRealSum K sl5 (r0 + nm.Hq * t) := by
          unfold sliceRealSum; simp only [hsK5, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ite_false]
          rw [hsH5, hHpEq]; exact (branchRoughSum_fold hHqPos hmPos hr0).symm
        rw [hb, Finset.mul_sum]; dsimp only [gLo5, gHi5]; rw [Nat.cast_sum, Nat.cast_sum]
        constructor <;> apply Finset.sum_le_sum <;> intro t ht
        · have ht' := Finset.mem_range.mp ht
          have hlt1 : r0 + nm.Hq * t < sl5.H := by
            rw [hsH5, hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht'; rw [Nat.mul_succ] at this; omega
          exact (hreal sl5 hsl5 _ hlt1).1
        · have ht' := Finset.mem_range.mp ht
          have hlt1 : r0 + nm.Hq * t < sl5.H := by
            rw [hsH5, hHpEq]; have := Nat.mul_le_mul_left nm.Hq ht'; rw [Nat.mul_succ] at this; omega
          exact (hreal sl5 hsl5 _ hlt1).2
      cases hC : nm.isComb with
      | true =>
        rw [hC] at hok hsh5_chk hm5_chk
        simp only [ite_true, Bool.not_true, Bool.false_or, Bool.or_false, Nat.blt_eq, decide_eq_true_eq, Bool.and_eq_true] at hok hsh5_chk hm5_chk
        have hlt5 (sl : SliceSpec) (hsl : sl ∈ sliceList) (hsH : sl.H = nm.Hp) (F : ℕ → ℕ)
            (hF : ∀ i < 2754, F i < 2 ^ 59) (r0 : ℕ) (hr0 : r0 < nm.Hq) :
            (∑ t ∈ Finset.range nm.m, F (sl.slotBase + (r0 + nm.Hq * t))) < 2 ^ 62 := by
          have h1 := hg_le sl hsl hsH F hF r0 hr0
          have h2 : nm.m * (2 ^ 59 - 1) ≤ 5 * (2 ^ 59 - 1) := Nat.mul_le_mul_right _ hm5_chk
          have h3 : 5 * (2 ^ 59 - 1) < 2 ^ 62 := five_pow59_lt_pow62
          omega
        have hrotLo : rotW 64 nm.Hq (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 nm.Hq)) 1) (slotSum 64 nm.Hq gLo5) nm.sh5 =
            slotSum 64 nm.Hq (fun r => gLo5 ((r + nm.Hq - nm.sh5) % nm.Hq)) := by
          rw [two_pow_sub_one_eq]; exact rotW_slotSum (by decide) hsh5_chk
            (fun r hr => (hlt5 sl5 hsl5 hsH5 fLo (fun i hi => (hf59 i hi).1) r hr).trans pow62_lt_pow64)
        have hrotHi : rotW 64 nm.Hq (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 nm.Hq)) 1) (slotSum 64 nm.Hq gHi5) nm.sh5 =
            slotSum 64 nm.Hq (fun r => gHi5 ((r + nm.Hq - nm.sh5) % nm.Hq)) := by
          rw [two_pow_sub_one_eq]; exact rotW_slotSum (by decide) hsh5_chk
            (fun r hr => (hlt5 sl5 hsl5 hsH5 fHi (fun i hi => (hf59 i hi).2) r hr).trans pow62_lt_pow64)
        change simdLe64 _ _ (Nat.land (slotSum 64 nm.Hq gLo1 + rotW _ _ _ (slotSum 64 nm.Hq gLo5) nm.sh5) _) = true ∧
               simdLe64 _ (Nat.land (slotSum 64 nm.Hq gHi1 + rotW _ _ _ (slotSum 64 nm.Hq gHi5) nm.sh5) _) _ = true at hok
        rw [hrotLo, slotSum_add, hrotHi, slotSum_add] at hok
        have hband := simdBand_sound hloB_lt hhiB_lt
          (fun r hr => by
            have h1 := hlt5 sl1 hsl1 hsH1 fLo (fun i hi => (hf59 i hi).1) r hr
            have h2 := hlt5 sl5 hsl5 hsH5 fLo (fun i hi => (hf59 i hi).1) ((r + nm.Hq - nm.sh5) % nm.Hq) (Nat.mod_lt _ hHqPos)
            dsimp only [gLo1, gLo5]; omega)
          (fun r hr => by
            have h1 := hlt5 sl1 hsl1 hsH1 fHi (fun i hi => (hf59 i hi).2) r hr
            have h2 := hlt5 sl5 hsl5 hsH5 fHi (fun i hi => (hf59 i hi).2) ((r + nm.Hq - nm.sh5) % nm.Hq) (Nat.mod_lt _ hHqPos)
            dsimp only [gHi1, gHi5]; omega) hok.1 hok.2
        intro a ha hcop
        have hmc : modIsComb nm.q = true := hC ▸ hCombEq.symm
        obtain ⟨r, hr, hrEq, hsum⟩ := residueRange_comb_eq (K := K) hInd hmc ha hcop
        rw [← hHqEq] at hr
        have hrc : Nat.Coprime (Nat.mod (6 * r + 1) nm.q) nm.q := by rw [hmodN, hrEq]; exact hcop
        have hbd := hband r hr hrc
        have hr1 := hg1_real r hr
        have hr5 := hg5_real ((r + nm.Hq - nm.sh5) % nm.Hq) (Nat.mod_lt _ hHqPos)
        have hval_nn : 0 ≤ ∑ n ∈ residueRange (knot j) nm.q a, roughWeight n :=
          Finset.sum_nonneg fun n _ => by unfold roughWeight; split; exact Real.log_nonneg (by have := Nat.minFac_le (show 0 < n by by_contra h0; simp [show n = 0 by omega, cutoff] at *); exact_mod_cast (by unfold cutoff at *; omega)); exact le_refl 0
        have hloR : ((gLo1 r + gLo5 ((r + nm.Hq - nm.sh5) % nm.Hq) : ℕ) : ℝ) ≤
            (srScale : ℝ) * ∑ n ∈ residueRange (knot j) nm.q a, roughWeight n := by
          rw [← hK, hsum, ← hHqEq, ← hSh5Eq, Nat.cast_add, mul_add]; linarith only [hr1.1, hr5.1]
        have hhiR : (srScale : ℝ) * ∑ n ∈ residueRange (knot j) nm.q a, roughWeight n ≤
            ((gHi1 r + gHi5 ((r + nm.Hq - nm.sh5) % nm.Hq) : ℕ) : ℝ) := by
          rw [← hK, hsum, ← hHqEq, ← hSh5Eq, Nat.cast_add, mul_add]; linarith only [hr1.2, hr5.2]
        have hfin := ryBounds64_sound (tbl64 := tbl64) (sD := 1) (jj := j) (phi := nm.q.totient) (by decide)
          (Nat.totient_pos.mpr (by omega)) hval_nn hloR hhiR (hphiEq ▸ hbd.1) (hphiEq ▸ hbd.2)
        simpa only [hkm, hmm, Nat.div_one] using hfin
      | false =>
        rw [hC] at hok
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hok
        have hlt10 (sl : SliceSpec) (hsl : sl ∈ sliceList) (hsH : sl.H = nm.Hp) (F : ℕ → ℕ)
            (hF : ∀ i < 2754, F i < 2 ^ 59) (r0 : ℕ) (hr0 : r0 < nm.Hq) :
            (∑ t ∈ Finset.range nm.m, F (sl.slotBase + (r0 + nm.Hq * t))) < 2 ^ 63 := by
          have h1 := hg_le sl hsl hsH F hF r0 hr0
          have h2 : nm.m * (2 ^ 59 - 1) ≤ 10 * (2 ^ 59 - 1) := Nat.mul_le_mul_right _ hm10
          have h3 : 10 * (2 ^ 59 - 1) < 2 ^ 63 := ten_pow59_lt_pow63
          omega
        have hband1 := simdBand_sound hloB_lt hhiB_lt
          (hlt10 sl1 hsl1 hsH1 fLo (fun i hi => (hf59 i hi).1))
          (hlt10 sl1 hsl1 hsH1 fHi (fun i hi => (hf59 i hi).2)) hok.1.1.1 hok.1.1.2
        have hband5 := simdBand_sound hloB_lt hhiB_lt
          (hlt10 sl5 hsl5 hsH5 fLo (fun i hi => (hf59 i hi).1))
          (hlt10 sl5 hsl5 hsH5 fHi (fun i hi => (hf59 i hi).2)) hok.1.2 hok.2
        intro a ha hcop
        have hmc : modIsComb nm.q = false := hC ▸ hCombEq.symm
        have hval_nn : 0 ≤ ∑ n ∈ residueRange (knot j) nm.q a, roughWeight n :=
          Finset.sum_nonneg fun n _ => by unfold roughWeight; split; exact Real.log_nonneg (by have := Nat.minFac_le (show 0 < n by by_contra h0; simp [show n = 0 by omega, cutoff] at *); exact_mod_cast (by unfold cutoff at *; omega)); exact le_refl 0
        rcases residueRange_twoBr_eq (K := K) hInd hmc ha hcop with ⟨r, hr, hrEq, hsum⟩ | ⟨r, hr, hrEq, hsum⟩
        · rw [← hHqEq] at hr
          have hbd := hband1 r hr (by rw [hmodN, hrEq]; exact hcop)
          have hr1 := hg1_real r hr
          rw [← hHqEq] at hsum
          have hreq : (∑ n ∈ residueRange (knot j) nm.q a, roughWeight n) = branchRoughSum K nm.Hq 1 r := by
            rw [← hK, hsum]
          rw [hreq] at hval_nn ⊢
          have hfin := ryBounds64_sound (tbl64 := tbl64) (sD := 1) (jj := j) (phi := nm.q.totient) (by decide)
            (Nat.totient_pos.mpr (by omega)) hval_nn hr1.1 hr1.2 (hphiEq ▸ hbd.1) (hphiEq ▸ hbd.2)
          simpa only [hkm, hmm, Nat.div_one] using hfin
        · rw [← hHqEq] at hr
          have hbd := hband5 r hr (by rw [hmodN, hrEq]; exact hcop)
          have hr5 := hg5_real r hr
          rw [← hHqEq] at hsum
          have hreq : (∑ n ∈ residueRange (knot j) nm.q a, roughWeight n) = branchRoughSum K nm.Hq 5 r := by
            rw [← hK, hsum]
          rw [hreq] at hval_nn ⊢
          have hfin := ryBounds64_sound (tbl64 := tbl64) (sD := 1) (jj := j) (phi := nm.q.totient) (by decide)
            (Nat.totient_pos.mpr (by omega)) hval_nn hr5.1 hr5.2 (hphiEq ▸ hbd.1) (hphiEq ▸ hbd.2)
          simpa only [hkm, hmm, Nat.div_one] using hfin


private def nmSmallBinsBox : PLift
    (((nonMaxList.filter (fun nm => Nat.blt nm.phi 10)).all fun nm =>
      (Nat.beq nm.bin1 9 || Nat.beq nm.bin1 15 || Nat.beq nm.bin1 16) &&
      (nm.pComb || Nat.beq nm.bin5 9 || Nat.beq nm.bin5 15 || Nat.beq nm.bin5 16)) = true) :=
  ⟨by decide +kernel⟩

private def coverSmall10Box : PLift
    ((all78Mods.all fun q =>
      Nat.ble 10 (totientFast q) || ((nonMaxList.filter (fun nm => Nat.blt nm.phi 10)).any fun nm => Nat.beq nm.q q)) = true) :=
  ⟨by decide +kernel⟩

theorem checkKnot64F_sound {tbl64 jBaseSup kSupBig K j : ℕ} {s : SuperState}
    (htbl : budTbl64Pos tbl64 = true)
    (hK : 6 * K = knot j) (hInv : SuperSlotInv K s)
    (hok : checkKnot64F tbl64 jBaseSup kSupBig mkKnotZoneCtx j s = true) :
    (∀ q a : ℕ, IsIndepMod q → q.totient < 10 → a < q → a.Coprime q →
      |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
        ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For tbl64 q.totient j : ℝ)) ∧
    ((j - jBaseSup) % kSupBig = 0 →
      ∀ q a : ℕ, IsIndepMod q → a < q → a.Coprime q →
        |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
          ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For tbl64 q.totient j : ℝ)) := by
  unfold checkKnot64F at hok
  simp only [forceNat_eq] at hok
  by_cases hgrid : (j - jBaseSup) % kSupBig = 0
  · have hbg : Nat.beq (Nat.mod (Nat.sub j jBaseSup) kSupBig) 0 = true := Nat.beq_eq.mpr hgrid
    rw [hbg] at hok; dsimp only at hok
    cases hsb : sliceSlotBound64F tbl64 j (Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28) s mkKnotZoneCtx with
    | false => rw [hsb] at hok; cases hok
    | true =>
      rw [hsb] at hok; dsimp only at hok
      rw [withBins8to16_eq, withBins8to16_eq] at hok
      have hall_all : ∀ q a : ℕ, IsIndepMod q → a < q → a.Coprime q →
          |(∑ n ∈ residueRange (knot j) q a, roughWeight n) -
            ((knot j : ℝ) + mVal j) / (q.totient : ℝ)| ≤ (budR64For tbl64 q.totient j : ℝ) := by
        intro q a hq ha hcop
        have hall := List.all_eq_true.mp hok
        rcases cover78_ok q (mod_mem_all78 hq) with ⟨lf, hlf, hQ, hH, hC, hS, hpm⟩ | ⟨nm, hnm, hQ⟩
        · subst hQ
          exact sliceSlotBound64F_sound htbl hK hInv hsb lf hlf hH hC hS hpm a ha hcop
        · subst hQ
          have h1 := hall (mkNonMaxPre nm) (List.mem_map.mpr ⟨nm, hnm, rfl⟩)
          exact checkOneNonMax64F_sound htbl hK hInv hnm h1 a ha hcop
      exact ⟨fun q a hq _ ha hcop => hall_all q a hq ha hcop, fun _ => hall_all⟩
  · have hbg : Nat.beq (Nat.mod (Nat.sub j jBaseSup) kSupBig) 0 = false :=
      Bool.eq_false_iff.mpr fun h => hgrid (Nat.beq_eq.mp h)
    rw [hbg] at hok; dsimp only at hok
    rw [withBinsSmall9_15_16_eq, withBinsSmall9_15_16_eq] at hok
    refine ⟨?_, fun h => False.elim (hgrid h)⟩
    intro q a hq hlt10 ha hcop
    have hcov := List.all_eq_true.mp coverSmall10Box.down q (mod_mem_all78 hq)
    rw [totientFast_eq] at hcov
    have hnb : Nat.ble 10 q.totient = false := Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
    rw [hnb, Bool.false_or] at hcov
    obtain ⟨nm, hnm_f, hqEq⟩ := List.any_eq_true.mp hcov
    have hqEq' := Nat.beq_eq.mp hqEq
    subst hqEq'
    have hnm : nm ∈ nonMaxList := (List.mem_filter.mp hnm_f).1
    have hbins := List.all_eq_true.mp nmSmallBinsBox.down nm hnm_f
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hbins
    have hchk := List.all_eq_true.mp hok (mkNonMaxPre nm) (List.mem_map.mpr ⟨nm, hnm_f, rfl⟩)
    have hb_match (vec b : ℕ) (hb : b = 9 ∨ b = 15 ∨ b = 16) :
        (if b = 9 then splitBins8to16 vec 9 else if b = 15 then splitBins8to16 vec 15 else splitBins8to16 vec 16) =
          splitBins8to16 vec b := by
      rcases hb with rfl | rfl | rfl <;> simp
    have h1_match (vec : ℕ) :
        (if nm.bin1 = 9 then splitBins8to16 vec 9 else if nm.bin1 = 15 then splitBins8to16 vec 15 else splitBins8to16 vec 16) =
          splitBins8to16 vec nm.bin1 := by
      rcases hbins.1 with (h9 | h15) | h16
      · exact hb_match vec nm.bin1 (Or.inl h9)
      · exact hb_match vec nm.bin1 (Or.inr (Or.inl h15))
      · exact hb_match vec nm.bin1 (Or.inr (Or.inr h16))
    have hchk_full : checkOneNonMax64F tbl64 j (Nat.shiftLeft (Nat.add (Nat.mul (knot j) mDen) (mNumF j)) 28)
        (splitBins8to16 s.lo) (splitBins8to16 s.hi) (mkNonMaxPre nm) = true := by
      rw [checkOneNonMax64F_eq_ite] at hchk ⊢
      dsimp only [mkNonMaxPre] at hchk ⊢
      rw [h1_match s.lo, h1_match s.hi] at hchk
      cases hpC : nm.pComb with
      | true =>
        simp only [hpC, ite_true] at hchk ⊢; exact hchk
      | false =>
        simp only [hpC, Bool.false_eq_true, ite_false, false_or] at hchk hbins ⊢
        have h5_match (vec : ℕ) :
            (if nm.bin5 = 9 then splitBins8to16 vec 9 else if nm.bin5 = 15 then splitBins8to16 vec 15 else splitBins8to16 vec 16) =
              splitBins8to16 vec nm.bin5 := by
          rcases hbins.2 with (h9 | h15) | h16
          · exact hb_match vec nm.bin5 (Or.inl h9)
          · exact hb_match vec nm.bin5 (Or.inr (Or.inl h15))
          · exact hb_match vec nm.bin5 (Or.inr (Or.inr h16))
        rw [h5_match s.lo, h5_match s.hi] at hchk
        exact hchk
    exact checkOneNonMax64F_sound htbl hK hInv hnm hchk_full a ha hcop

end Conjectures.Goldbach.BmorPsiPerQSmall
