import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.LiLiuRampFloor.Reflection
import Conjectures.Goldbach.LiLiuRampFloor.Checks.Digits
import Conjectures.Goldbach.LiLiuRampFloor.Finite.Tables

section

/-!
Segmented sieve in the odd index j, representing 2*j+1. A single comparison
against the trusted small sieve certifies the 4096-bit seed. All later masks
are quotients of Mersenne numbers and shifts, one stripe per sieving prime.
-/

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Kernel2
noncomputable section

def lowBits (n : ℕ) : ℕ := (1 <<< n) - 1

theorem lowBits_eq (n : ℕ) : lowBits n = 2^n - 1 := by
  rw [lowBits, Nat.shiftLeft_eq, one_mul]

theorem lowBits_bit (n j : ℕ) : (lowBits n).testBit j = decide (j < n) := by
  rw [lowBits_eq, Nat.testBit_two_pow_sub_one]

/-- Bit t records the primality of 2*t+1. Certified below, including t=0. -/
def seed : ℕ :=
  0x822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem seed_eq : seed = (sieveOddBlock 0 172032 smallOddPrimes587 &&& lowBits 4096) := by
  decide +kernel

theorem seed_bit {t : ℕ} (ht : t < 4096) :
    seed.testBit t = true ↔ (2*t+1).Prime := by
  rw [seed_eq, Nat.testBit_and, lowBits_bit, Bool.and_eq_true, decide_eq_true_eq,
    sieveOddBlock_testBit t (by omega)]
  simp only [ht, and_true]

def rootIndices (r : ℕ) : List ℕ :=
  (List.range r).filter (fun t => seed.testBit t)

theorem mem_rootIndices {r t : ℕ} (hr : r ≤ 4096) :
    t ∈ rootIndices r ↔ t < r ∧ (2*t+1).Prime := by
  rw [rootIndices, List.mem_filter, List.mem_range]
  by_cases ht : t < r
  · rw [seed_bit (ht.trans_le hr)]
  · simp only [ht, false_and]

/-- Bits 0, d, ..., (n-1)*d. -/
def marks (d n : ℕ) : ℕ := lowBits (d*n) / lowBits d

theorem marks_eq {d : ℕ} (hd : 0 < d) (n : ℕ) :
    marks d n = ∑ i ∈ range n, ((2 : ℕ)^d)^i := by
  have hpow : 2 ≤ (2 : ℕ)^d := Nat.le_pow hd
  rw [marks, lowBits_eq, lowBits_eq, pow_mul, Nat.geomSum_eq hpow n]

theorem marks_bit {d : ℕ} (hd : 0 < d) (n : ℕ) {j : ℕ} (hj : j < d*n) :
    (marks d n).testBit j = true ↔ j % d = 0 := by
  rw [marks_eq hd]
  have hpow : 1 < (2 : ℕ)^d := Nat.le_pow hd
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _ hpow]
    by_cases h : j < d
    · rw [ite_eq_left h, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hj
      have hmod : (j-d) % d = j % d := by
        rw [← Nat.add_mod_right (j-d) d, Nat.sub_add_cancel (by omega : d ≤ j)]
      rw [ite_eq_right h, ← hmod]
      exact (ih (j := j-d) (by omega))

/-- On the low w bits, bit j is set exactly when a+j is a multiple of d.
The final spare period absorbs the phase, so every block reuses marks. -/
def stripe (w d a : ℕ) : ℕ :=
  marks d (w / d + 2) >>> (a % d)

theorem stripe_bit {w j d : ℕ} (hd : 0 < d) (hj : j < w) (a : ℕ) :
    (stripe w d a).testBit j = true ↔ (a+j) % d = 0 := by
  have hpos : a % d + j < d * (w / d + 2) := by
    rw [mul_add, mul_two]
    have hdiv := Nat.div_add_mod w d
    have hw := Nat.mod_lt w hd
    have ha := Nat.mod_lt a hd
    omega
  rw [stripe, Nat.testBit_shiftRight, marks_bit hd _ hpos, Nat.mod_add_mod]

theorem strike_bit {w j : ℕ} (hj : j < w) (u t : ℕ) :
    (stripe w (2*t+1) (u+t+1)).testBit j = true ↔ 2*t+1 ∣ 2*(u+j)+1 := by
  rw [stripe_bit (d := 2*t+1) (by omega) hj, ← Nat.dvd_iff_mod_eq_zero]
  have hc : Nat.Coprime (2*t+1) 2 := Nat.coprime_two_right.mpr ⟨t, rfl⟩
  have htwice : 2 * (u+t+1+j) = 2*(u+j)+1 + (2*t+1) := by omega
  have h : 2*t+1 ∣ u+t+1+j ↔ 2*t+1 ∣ 2 * (u+t+1+j) :=
    ⟨fun hv => dvd_mul_of_dvd_right hv 2, hc.dvd_of_dvd_mul_left⟩
  rw [h, htwice]
  exact (Nat.dvd_add_iff_left dvd_rfl).symm

def removeMultiples (u w : ℕ) : List ℕ → ℕ
  | [] => lowBits w
  | t :: ts => removeMultiples u w ts &&& (lowBits w ^^^ stripe w (2*t+1) (u+t+1))

theorem removeMultiples_bit {w j : ℕ} (hj : j < w) (u : ℕ) (ts : List ℕ) :
    (removeMultiples u w ts).testBit j = true ↔
      ∀ t ∈ ts, ¬ (2*t+1 ∣ 2*(u+j)+1) := by
  induction ts with
  | nil => simp [removeMultiples, lowBits_bit, hj]
  | cons t ts ih =>
    have hx : ∀ b : Bool, (true ^^ b) = true ↔ ¬ (b = true) := by decide
    rw [removeMultiples, Nat.testBit_and, Bool.and_eq_true, ih, Nat.testBit_xor,
      lowBits_bit, decide_eq_true hj, hx, strike_bit hj]
    simp only [List.mem_cons, forall_eq_or_imp, and_comm]

def sieve (r u w : ℕ) : ℕ :=
  removeMultiples u w (rootIndices r)

/-- The block starts above all the sieving primes. For r = 4096 the
upper bound on represented primes is 8193^2 - 1, enough for X ≤ 10^8. -/
structure Fits (r u w : ℕ) : Prop where
  seedSize : r ≤ 4096
  positive : 1 ≤ u
  above : r ≤ u
  cap : 2 * (u+w) ≤ (2*r+1)^2

theorem sieve_bit {r u w j : ℕ} (h : Fits r u w) (hj : j < w) :
    (sieve r u w).testBit j = true ↔ (2*(u+j)+1).Prime := by
  rw [sieve, removeMultiples_bit hj]
  constructor
  · intro hnone
    by_contra hcomp
    let n := 2*(u+j)+1
    let q := n.minFac
    have hn : 3 ≤ n := by
      have := h.positive
      unfold n
      omega
    have hp : q.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hv : q ∣ n := Nat.minFac_dvd n
    have hsq : q^2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
    have hq : q < 2*r+1 := by
      by_contra! hbad
      have hle := h.cap.trans ((Nat.pow_le_pow_left hbad 2).trans hsq)
      unfold n at hle
      omega
    have hodd : q % 2 = 1 := by
      by_contra he
      have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.dvd_iff_mod_eq_zero.mp (h2.trans hv)
      unfold n at this
      omega
    have heq : 2*(q/2)+1 = q := by omega
    have hm : q/2 ∈ rootIndices r :=
      (mem_rootIndices h.seedSize).mpr ⟨by omega, by rwa [heq]⟩
    apply hnone (q/2) hm
    rw [heq]
    exact hv
  · intro hp t ht hv
    obtain ⟨ht', hprime⟩ := (mem_rootIndices h.seedSize).mp ht
    rcases (Nat.dvd_prime hp).mp hv with h1 | heq
    · exact hprime.ne_one h1
    · have := h.above
      omega

end
end CentralRamp.Kernel2

end

section

/-! Count an entire bin or any odd-modulus class. A bitmap may have
arbitrary bits above w. Shifting into a shared sieve therefore needs no copy
of the sieve proof, and clipping happens at the pop4096 boundary. -/

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Kernel2
noncomputable section

def Represents (s u w : ℕ) : Prop :=
  ∀ j < w, s.testBit j = true ↔ (2*(u+j)+1).Prime

theorem Fits.represents {r u w : ℕ} (h : Fits r u w) :
    Represents (sieve r u w) u w := fun _ hj => sieve_bit h hj

theorem prefix_represents :
    Represents (sieveOddBlock 0 172032 smallOddPrimes587) 0 172032 := by
  intro j hj
  simpa only [zero_add] using sieveOddBlock_testBit j hj

theorem Represents.shorten {s u W w : ℕ} (hs : Represents s u W) (hw : w ≤ W) :
    Represents s u w := fun j hj => hs j (hj.trans_le hw)

theorem Represents.slice {s u W : ℕ} (hs : Represents s u W) (o w : ℕ) (h : o+w ≤ W) :
    Represents (s >>> o) (u+o) w := by
  intro j hj
  rw [Nat.testBit_shiftRight, hs (o+j) (by omega), Nat.add_assoc u o j]

/-- The odd prime in column j is 2*j+1. Choose an index for the requested
prime residue, including even residues and d=1. -/
def classIndex (d a : ℕ) : ℕ :=
  if a % 2 = 1 then a / 2 else (a+d) / 2

theorem classIndex_spec {d : ℕ} (hd : Odd d) (a : ℕ) :
    Nat.ModEq d (2 * classIndex d a + 1) a := by
  have ho := Nat.odd_iff.mp hd
  unfold classIndex
  split
  · rw [show 2*(a/2)+1 = a by omega]
  · rw [show 2*((a+d)/2)+1 = a+d by omega]
    exact Nat.add_modEq_right

theorem classIndex_iff {d : ℕ} (hd : Odd d) (x a : ℕ) :
    Nat.ModEq d x (classIndex d a) ↔ Nat.ModEq d (2*x+1) a := by
  have h := classIndex_spec hd a
  constructor
  · intro hx
    exact ((hx.mul_left 2).add_right 1).trans h
  · intro hx
    exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hd).gcd_eq_one
      (Nat.ModEq.add_right_cancel' 1 (hx.trans h.symm))

theorem phase_iff {d : ℕ} (hd : 0 < d) (u j r : ℕ) :
    (u+d-r % d+j) % d = 0 ↔ Nat.ModEq d (u+j) r := by
  have hr := Nat.mod_lt r hd
  have he : u+d-r % d+j = u+j+d-r % d := by omega
  rw [he, ← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_iff_dvd' (by omega : r % d ≤ u+j+d)]
  simp only [Nat.ModEq, Nat.mod_mod, Nat.add_mod_right, eq_comm]

def classBits (s u w d a : ℕ) : ℕ :=
  (s &&& lowBits w) &&& stripe 4096 d (u+d-classIndex d a % d)

theorem classBits_spec {s u w d : ℕ} (hs : Represents s u w) (hw : w ≤ 4096)
    (hd : Odd d) (a j : ℕ) :
    (classBits s u w d a).testBit j = true ↔
      j < w ∧ (2*(u+j)+1).Prime ∧ Nat.ModEq d (2*(u+j)+1) a := by
  rw [classBits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
    lowBits_bit, decide_eq_true_eq]
  by_cases hj : j < w
  · have hd' : 0 < d := by have := Nat.odd_iff.mp hd; omega
    rw [hs j hj, stripe_bit hd' (hj.trans_le hw), phase_iff hd', classIndex_iff hd]
    tauto
  · tauto

def apSet (u w d a : ℕ) : Finset ℕ :=
  (Ico (2*u) (2*(u+w))).filter (fun p => p % 2 = 1 ∧ p.Prime ∧ Nat.ModEq d p a)

def pageCount (s u w d a : ℕ) : ℕ :=
  pop4096 (classBits s u w d a)

theorem pageCount_eq {s u w d : ℕ} (hs : Represents s u w) (hw : w ≤ 4096)
    (hd : Odd d) (a : ℕ) : pageCount s u w d a = (apSet u w d a).card := by
  have ht : s &&& lowBits w < 2^w := by
    rw [lowBits_eq, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  have hb : classBits s u w d a < 2^4096 := by
    rw [classBits, Nat.and_comm (s &&& lowBits w)]
    exact Nat.and_lt_two_pow _ (ht.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw))
  rw [pageCount, pop4096_eq_card hb]
  refine Finset.card_bij (fun j _ => 2*(u+j)+1) ?_ ?_ ?_
  · intro j hj
    rw [mem_filter, mem_range, classBits_spec hs hw hd] at hj
    obtain ⟨_, hjw, hp, hm⟩ := hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega, hp, hm⟩
  · intro i _ j _ h
    omega
  · intro p hp
    obtain ⟨ht', ho, hprime, hm⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ico.mp ht'
    let j := (p - 2*u - 1) / 2
    have he : 2*(u+j)+1 = p := by unfold j; omega
    have hj : j < w := by omega
    refine ⟨j, ?_, he⟩
    rw [mem_filter, mem_range, classBits_spec hs hw hd, he]
    exact ⟨hj.trans_le hw, hj, hprime, hm⟩

theorem apSet_union (u w v d a : ℕ) :
    apSet u w d a ∪ apSet (u+w) v d a = apSet u (w+v) d a := by
  unfold apSet
  rw [← filter_union, Ico_union_Ico_eq_Ico (by omega : 2*u ≤ 2*(u+w))
    (by omega : 2*(u+w) ≤ 2*(u+w+v)), Nat.add_assoc u w v]

theorem apSet_disjoint (u w v d a : ℕ) :
    Disjoint (apSet u w d a) (apSet (u+w) v d a) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h := (mem_Ico.mp (mem_filter.mp hp).1).2
  exact h.not_ge (mem_Ico.mp (mem_filter.mp hq).1).1

theorem apSet_card_add (u w v d a : ℕ) :
    (apSet u (w+v) d a).card = (apSet u w d a).card + (apSet (u+w) v d a).card := by
  rw [← apSet_union, card_union_of_disjoint (apSet_disjoint u w v d a)]

def fullCount (s u d a n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc =>
    let o := 4096*k
    acc + pageCount (s >>> o) (u+o) 4096 d a) n

def binCount (s u w d a : ℕ) : ℕ :=
  let n := w / 4096
  let o := 4096*n
  fullCount s u d a n + pageCount (s >>> o) (u+o) (w % 4096) d a

theorem fullCount_eq {s u n d : ℕ} (hs : Represents s u (4096*n))
    (hd : Odd d) (a : ℕ) : fullCount s u d a n = (apSet u (4096*n) d a).card := by
  induction n with
  | zero => simp [fullCount, apSet]
  | succ n ih =>
    rw [Nat.mul_succ] at hs
    change fullCount s u d a n + pageCount (s >>> (4096*n)) (u+4096*n) 4096 d a = _
    rw [Nat.mul_succ, apSet_card_add, ih (hs.shorten (by omega)),
      pageCount_eq (hs.slice (4096*n) 4096 le_rfl) le_rfl hd]

theorem binCount_eq {s u w d : ℕ} (hs : Represents s u w)
    (hd : Odd d) (a : ℕ) : binCount s u w d a = (apSet u w d a).card := by
  have he := Nat.div_add_mod w 4096
  have hq := hs.shorten (show 4096*(w/4096) ≤ w by omega)
  have ht := hs.slice (4096*(w/4096)) (w % 4096) he.le
  change fullCount s u d a (w/4096) +
    pageCount (s >>> (4096*(w/4096))) (u+4096*(w/4096)) (w % 4096) d a = _
  rw [fullCount_eq hq hd, pageCount_eq ht (Nat.mod_lt _ (by decide : 0 < 4096)).le hd,
    ← apSet_card_add, he]

end
end CentralRamp.Kernel2

end

section

/-!
Interval weights for a list of bins cut out of one sieve. Only endpoints
need logarithms. Retaining b fraction bits gives at most 2^(b+1) different
positive mantissas on the input side of logLo/logHi.
-/

open Finset Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Kernel2
noncomputable section

def roundedUp (n k : ℕ) : ℕ :=
  if n % 2^k = 0 then n / 2^k else n / 2^k + 1

def liteLo (b n : ℕ) : ℕ :=
  let k := n.log2 - b
  logLo (n / 2^k) + k * logLo 2

def liteHi (b n : ℕ) : ℕ :=
  let k := n.log2 - b
  logHi (roundedUp n k) + k * logHi 2

theorem log_scaled {x : ℕ} (hx : 1 ≤ x) :
    (logLo x : ℝ) ≤ 1000000 * Real.log x ∧ 1000000 * Real.log x ≤ (logHi x : ℝ) := by
  obtain ⟨hl, hh⟩ := logLo_le_log_le_logHi hx
  constructor <;> linarith

theorem dyadic_bounds {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((logLo m + k * logLo 2 : ℕ) : ℝ) ≤ 1000000 * Real.log ((2^k * m : ℕ) : ℝ) ∧
    1000000 * Real.log ((2^k * m : ℕ) : ℝ) ≤ ((logHi m + k * logHi 2 : ℕ) : ℝ) := by
  obtain ⟨hl, hh⟩ := log_scaled hm
  obtain ⟨h2l, h2h⟩ := log_scaled (by decide : 1 ≤ (2 : ℕ))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2l h2h ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left h2l (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · linarith only [hh, mul_le_mul_of_nonneg_left h2h (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem lite_bounds (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (liteLo b n : ℝ) ≤ 1000000 * Real.log n ∧ 1000000 * Real.log n ≤ (liteHi b n : ℝ) := by
  let k := n.log2 - b
  have hp : 0 < (2:ℕ)^k := by positivity
  have hscale : 2^k ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n.log2 b)).trans
      (Nat.log2_self_le (by omega))
  have hq : 1 ≤ n / 2^k := (Nat.one_le_div_iff hp).mpr hscale
  have hu : 1 ≤ roundedUp n k := by
    unfold roundedUp
    split <;> omega
  have hdiv := Nat.div_add_mod n (2^k)
  have hr := Nat.mod_lt n hp
  have hlow : 2^k * (n / 2^k) ≤ n := by omega
  have htop : n ≤ 2^k * roundedUp n k := by
    unfold roundedUp
    split
    · omega
    · rw [Nat.mul_succ]
      omega
  constructor
  · exact (dyadic_bounds hq k).1.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr hlow)) (by norm_num))
  · exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr htop))
        (by norm_num : (0:ℝ) ≤ 1000000)).trans (dyadic_bounds hu k).2

def binTheta (u w d a : ℕ) : ℝ :=
  ∑ p ∈ apSet u w d a, Real.log p

def binWeight (b u w c : ℕ) : ℕ × ℕ :=
  (c * liteLo b (2*u+1), c * liteHi b (2*(u+w)-1))

theorem binWeight_bounds (b : ℕ) {u w d a c : ℕ} (hc : c = (apSet u w d a).card) :
    ((binWeight b u w c).1 : ℝ) ≤ 1000000 * binTheta u w d a ∧
    1000000 * binTheta u w d a ≤ ((binWeight b u w c).2 : ℝ) := by
  subst c
  have hp : ∀ p ∈ apSet u w d a,
      (liteLo b (2*u+1) : ℝ) ≤ 1000000 * Real.log p ∧
      1000000 * Real.log p ≤ (liteHi b (2*(u+w)-1) : ℝ) := by
    intro p h
    obtain ⟨hi, ho, hpr, _⟩ := mem_filter.mp h
    obtain ⟨hl, hh⟩ := mem_Ico.mp hi
    have h1 : 2*u+1 ≤ p := by omega
    have h2 : p ≤ 2*(u+w)-1 := by omega
    constructor
    · exact (lite_bounds b (by omega : 1 ≤ 2*u+1)).1.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
          (Nat.cast_le.mpr h1)) (by norm_num))
    · exact (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
          (Nat.cast_le.mpr h2)) (by norm_num : (0:ℝ) ≤ 1000000)).trans
        (lite_bounds b (by omega : 1 ≤ 2*(u+w)-1)).2
  constructor
  · simpa only [binWeight, binTheta, Nat.cast_mul, mul_sum, sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := apSet u w d a) fun p h => (hp p h).1)
  · simpa only [binWeight, binTheta, Nat.cast_mul, mul_sum, sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := apSet u w d a) fun p h => (hp p h).2)

theorem binTheta_add (u w v d a : ℕ) :
    binTheta u (w+v) d a = binTheta u w d a + binTheta (u+w) v d a := by
  unfold binTheta
  rw [← apSet_union, sum_union (apSet_disjoint u w v d a)]

def weights (b s u d a : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | w :: ws =>
    let z := binWeight b u w (binCount s u w d a)
    let rest := weights b (s >>> w) (u+w) d a ws
    (z.1 + rest.1, z.2 + rest.2)

theorem weights_bounds (b : ℕ) {s u d : ℕ} {ws : List ℕ}
    (hs : Represents s u ws.sum) (hd : Odd d) (a : ℕ) :
    ((weights b s u d a ws).1 : ℝ) ≤ 1000000 * binTheta u ws.sum d a ∧
    1000000 * binTheta u ws.sum d a ≤ ((weights b s u d a ws).2 : ℝ) := by
  induction ws generalizing s u with
  | nil => simp [weights, binTheta, apSet]
  | cons w ws ih =>
    rw [List.sum_cons] at hs ⊢
    have hbin := binWeight_bounds b (binCount_eq (hs.shorten (by omega : w ≤ w+ws.sum)) hd a)
    have hrest := ih (s := s >>> w) (u := u+w) (hs.slice w ws.sum le_rfl)
    rw [binTheta_add, mul_add]
    simp only [weights, Nat.cast_add]
    exact ⟨add_le_add hbin.1 hrest.1, add_le_add hbin.2 hrest.2⟩

def leftIndex (X : ℕ) := (X+2)/6
def rightIndex (X : ℕ) := (2*X+3)/6

theorem theta_window {X : ℕ} (hx : 128 ≤ X) (d : ℕ) :
    theta X d = binTheta (leftIndex X) (rightIndex X - leftIndex X) d X := by
  unfold theta binTheta
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [window, apSet, mem_filter, mem_Icc, mem_Ico, leftIndex, rightIndex]
  constructor
  · rintro ⟨⟨⟨hl, hu⟩, hp⟩, hm⟩
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact ⟨⟨by omega, by omega⟩, ho, hp, hm⟩
  · rintro ⟨⟨hl, hu⟩, ho, hp, hm⟩
    exact ⟨⟨⟨by omega, by omega⟩, hp⟩, hm⟩

theorem binTheta_mono {u w v k : ℕ} (hl : u ≤ v) (hr : v+k ≤ u+w) (d a : ℕ) :
    binTheta v k d a ≤ binTheta u w d a := by
  unfold binTheta
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi, h⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.2.1.one_le)

/-- For a positive row, insert the intersection of the prime windows. -/
theorem inner_bound (b : ℕ) {s u d X : ℕ} {ws : List ℕ}
    (hs : Represents s u ws.sum) (hd : Odd d) (hx : 128 ≤ X)
    (hl : leftIndex X ≤ u) (hr : u + ws.sum ≤ rightIndex X) :
    ((weights b s u d X ws).1 : ℝ) ≤ 1000000 * theta X d := by
  rw [theta_window hx]
  exact (weights_bounds b hs hd X).1.trans
    (mul_le_mul_of_nonneg_left (binTheta_mono hl (by omega) d X) (by norm_num))

/-- For a negative row, insert the union of the prime windows. -/
theorem outer_bound (b : ℕ) {s u d X : ℕ} {ws : List ℕ}
    (hs : Represents s u ws.sum) (hd : Odd d) (hx : 128 ≤ X)
    (hl : u ≤ leftIndex X) (hr : rightIndex X ≤ u + ws.sum) :
    1000000 * theta X d ≤ ((weights b s u d X ws).2 : ℝ) := by
  have horder : leftIndex X ≤ rightIndex X := by unfold leftIndex rightIndex; omega
  rw [theta_window hx]
  exact (mul_le_mul_of_nonneg_left
    (binTheta_mono hl (by omega :
      leftIndex X + (rightIndex X - leftIndex X) ≤ u + ws.sum) d X)
      (by norm_num : (0:ℝ) ≤ 1000000)).trans (weights_bounds b hs hd X).2

end
end CentralRamp.Kernel2

end

section

/-!
One parallel histogram round. Combining equal classes can double a field
value, so we double the field width. Moving every odd field by d places
preserves the physical bit index modulo d. No expansion to b*W bits occurs.
-/

open Finset

namespace CentralRamp.Kernel2
noncomputable section

def pack (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * (2^b)^i

theorem pack_succ (b n : ℕ) (f : ℕ → ℕ) :
    pack b (n+1) f = 2^b * pack b n (fun i => f (i+1)) + f 0 := by
  unfold pack
  rw [sum_range_succ', pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ', mul_left_comm]

theorem pack_and {b : ℕ} {f g : ℕ → ℕ} (hf : ∀ i, f i < 2^b)
    (hg : ∀ i, g i < 2^b) (n : ℕ) :
    pack b n f &&& pack b n g = pack b n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i => hf (i+1)) (fun i => hg (i+1))
    simp only [pack_succ]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (hf 0),
      Nat.testBit_two_pow_mul_add _ (hg 0),
      Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow (f 0) (hg 0))]
    by_cases h : j < b
    · simp only [h, ↓reduceIte, Nat.testBit_and]
    · simp only [h, ↓reduceIte, ← ht, Nat.testBit_and]

theorem pair_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (2*n), f i) =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    omega

theorem pack_pair (b n : ℕ) (f : ℕ → ℕ) :
    pack b (2*n) f =
      pack (2*b) n (fun i => f (2*i) + 2^b * f (2*i+1)) := by
  unfold pack
  rw [pair_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : ((2:ℕ)^b)^(2*i) = ((2:ℕ)^(2*b))^i := by
    rw [← pow_mul, ← pow_mul, show b*(2*i) = 2*b*i by ring]
  rw [pow_succ, h]
  ring

theorem pack_parts (b n : ℕ) (f : ℕ → ℕ) :
    pack b (2*n) f = pack (2*b) n (fun i => f (2*i)) +
      2^b * pack (2*b) n (fun i => f (2*i+1)) := by
  rw [pack_pair]
  unfold pack
  simp only [add_mul, sum_add_distrib, mul_assoc, mul_sum]

def evenMask (b n : ℕ) : ℕ := lowBits b * marks (2*b) n

theorem even_part {b : ℕ} (hb : 0 < b) {f : ℕ → ℕ} (hf : ∀ i, f i ≤ b) (n : ℕ) :
    pack b (2*n) f &&& evenMask b n = pack (2*b) n (fun i => f (2*i)) := by
  have hsmall (i : ℕ) : f i < 2^b := (hf i).trans_lt Nat.lt_two_pow_self
  have hpair : ∀ i, f (2*i) + 2^b * f (2*i+1) < 2^(2*b) := by
    intro i
    calc
      _ < 2^b + 2^b * f (2*i+1) := Nat.add_lt_add_right (hsmall _) _
      _ = 2^b * (f (2*i+1) + 1) := by ring
      _ ≤ 2^b * 2^b := Nat.mul_le_mul_left _ (hsmall _)
      _ = _ := by rw [two_mul b, pow_add]
  have hmask : evenMask b n = pack (2*b) n (fun _ => lowBits b) := by
    rw [evenMask, marks_eq (by omega : 0 < 2*b), mul_sum]
    rfl
  have hlow : lowBits b < 2^(2*b) := by
    rw [lowBits_eq]
    have hstep := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 2*b)
    have hp := Nat.two_pow_pos b
    omega
  rw [pack_pair, hmask, pack_and (f := fun i => f (2*i) + 2^b * f (2*i+1))
    (g := fun _ => lowBits b) hpair (fun _ => hlow)]
  congr 1
  funext i
  rw [lowBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hsmall _)]

def place (n h : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h ≤ i ∧ i < h+n then f (i-h) else 0

theorem place_sum {n h m : ℕ} (hm : n+h ≤ m) (f g : ℕ → ℕ) :
    (∑ i ∈ range m, place n h f i * g i) = ∑ i ∈ range n, f i * g (h+i) := by
  simp only [place, ite_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => h+i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro i hi
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hi
    exact ⟨i-h, mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [Nat.add_sub_cancel_left]

def mergeCells (n h : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  place n 0 (fun k => f (2*k)) i + place n h (fun k => f (2*k+1)) i

theorem merge_sum {n h m : ℕ} (hm : n+h ≤ m) (f g : ℕ → ℕ) :
    (∑ i ∈ range m, mergeCells n h f i * g i) =
      (∑ i ∈ range n, f (2*i) * g i) + ∑ i ∈ range n, f (2*i+1) * g (h+i) := by
  simp only [mergeCells, add_mul, sum_add_distrib]
  rw [place_sum (by omega : n+0 ≤ m), place_sum hm]
  simp only [zero_add]

theorem merge_le {b : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i ≤ b) (n h i : ℕ) :
    mergeCells n h f i ≤ 2*b := by
  rw [mergeCells, two_mul]
  apply Nat.add_le_add <;> unfold place <;> split <;> first | exact hf _ | omega

def moveOdd (b n d z : ℕ) : ℕ :=
  let lo := z &&& evenMask b n
  lo + ((z - lo) <<< (b*d))

theorem moveOdd_eq {b n m d : ℕ} (hb : 0 < b) (hd : Odd d)
    (hm : n+(d+1)/2 ≤ m) {f : ℕ → ℕ} (hf : ∀ i, f i ≤ b) :
    moveOdd b n d (pack b (2*n) f) =
      pack (2*b) m (mergeCells n ((d+1)/2) f) := by
  let h := (d+1)/2
  have hh : 2*h = d+1 := by
    have := Nat.odd_iff.mp hd
    unfold h
    omega
  have he : b + b*d = 2*b*h := by
    calc
      _ = b*(d+1) := by ring
      _ = b*(2*h) := by rw [hh]
      _ = _ := by ring
  have hpack : pack (2*b) m (mergeCells n h f) =
      pack (2*b) n (fun i => f (2*i)) +
        (2^(2*b))^h * pack (2*b) n (fun i => f (2*i+1)) := by
    unfold pack
    rw [merge_sum (h := h) hm, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, mul_left_comm]
  simp only [moveOdd, even_part hb hf]
  rw [pack_parts, Nat.add_sub_cancel_left, Nat.shiftLeft_eq, hpack]
  rw [mul_right_comm (2^b) _ (2^(b*d)), ← pow_add, he, pow_mul]

end
end CentralRamp.Kernel2

end

section

/-! Compress all residue classes together. The loop invariant is equality
against every periodic test function on the physical bit positions. -/

open Finset

namespace CentralRamp.Kernel2
noncomputable section

def bitVal (s i : ℕ) : ℕ := if s.testBit i then 1 else 0

theorem bitVal_le (s i : ℕ) : bitVal s i ≤ 1 := by
  unfold bitVal
  split <;> decide

theorem bit_pack (s n : ℕ) : pack 1 n (bitVal s) = s &&& lowBits n := by
  induction n generalizing s with
  | zero => simp [pack, lowBits_eq]
  | succ n ih =>
    have he : (fun i => bitVal s (i+1)) = bitVal (s/2) := by
      funext i
      rw [bitVal, bitVal, Nat.testBit_add_one]
    rw [pack_succ, he, ih]
    have hv : bitVal s 0 < 2^1 := (bitVal_le s 0).trans_lt (by decide)
    have hz : (bitVal s 0).testBit 0 = s.testBit 0 := by
      unfold bitVal
      cases e : s.testBit 0 <;> rfl
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_mul_add _ hv, Nat.testBit_and s, lowBits_bit]
    cases i with
    | zero => rw [ite_eq_left (by decide : 0 < 1), hz]; simp
    | succ i =>
      rw [ite_eq_right (by omega : ¬ i+1 < 1), Nat.testBit_and, lowBits_bit,
        Nat.testBit_add_one s]
      simp

theorem initial_pack {w h n : ℕ} (hn : w+h ≤ n) (s : ℕ) :
    (s &&& lowBits w) <<< h = pack 1 n (place w h (bitVal s)) := by
  rw [← bit_pack, Nat.shiftLeft_eq]
  unfold pack
  rw [place_sum hn, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [pow_one, pow_add]
  ring

def PeriodicTest (d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ i j, Nat.ModEq d i j → g i = g j

theorem move_mass {n m d : ℕ} (hd : Odd d) (hm : n+(d+1)/2 ≤ m)
    (f g : ℕ → ℕ) (hg : PeriodicTest d g) (b : ℕ) :
    (∑ i ∈ range m, mergeCells n ((d+1)/2) f i * g (2*b*i)) =
      ∑ i ∈ range (2*n), f i * g (b*i) := by
  rw [merge_sum hm, pair_sum]
  have hhalf : 2*((d+1)/2) = d+1 := by have := Nat.odd_iff.mp hd; omega
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i _ => ?_
    rw [show 2*b*i = b*(2*i) by ring]
  · refine sum_congr rfl fun i _ => ?_
    have he : 2*b*((d+1)/2+i) = b*(2*i+1) + b*d := by
      calc
        _ = b*(2*((d+1)/2)) + 2*b*i := by ring
        _ = _ := by rw [hhalf]; ring
    rw [he]
    exact congrArg (f (2*i+1) * ·) (hg _ _ (Nat.add_mul_mod_self_right _ _ _))

/-- n denotes half the field count. Padding by at most one new field
at each stage keeps the next field count even. -/
def compress (d b n z : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 =>
    compress d (2*b) ((n+(d+1)/2+1)/2) (moveOdd b n d z) k

theorem compress_spec {d b : ℕ} (hd : Odd d) (hb : 0 < b) (n k : ℕ)
    {f : ℕ → ℕ} (hf : ∀ i, f i ≤ b) :
    ∃ m : ℕ, ∃ F : ℕ → ℕ,
      compress d b n (pack b (2*n) f) k = pack (b*2^k) m F ∧
      ∀ g, PeriodicTest d g →
        (∑ i ∈ range m, F i * g (b*2^k*i)) =
          ∑ i ∈ range (2*n), f i * g (b*i) := by
  induction k generalizing b n f with
  | zero =>
    refine ⟨2*n, f, ?_, ?_⟩
    · simp only [compress, pow_zero, mul_one]
    · intro g _
      simp only [pow_zero, mul_one]
  | succ k ih =>
    let q := (n+(d+1)/2+1)/2
    have hq : n+(d+1)/2 ≤ 2*q := by unfold q; omega
    have hb' : 0 < 2*b := by omega
    obtain ⟨m, F, hz, he⟩ := ih (b := 2*b) hb' q
      (f := mergeCells n ((d+1)/2) f) (merge_le hf n ((d+1)/2))
    have hsize : b*2^(k+1) = 2*b*2^k := by rw [pow_succ]; ring
    refine ⟨m, F, ?_, ?_⟩
    · rw [compress, moveOdd_eq hb hd hq hf, hsize]
      exact hz
    · intro g hg
      rw [hsize]
      exact (he g hg).trans (move_mass hd hq f g hg b)

def rawHistogram (k s u w d : ℕ) : ℕ :=
  let h := u % d
  compress d 1 ((w+h+1)/2) ((s &&& lowBits w) <<< h) k

theorem rawHistogram_spec {d : ℕ} (hd : Odd d) (k s u w : ℕ) :
    ∃ m : ℕ, ∃ F : ℕ → ℕ,
      rawHistogram k s u w d = pack (2^k) m F ∧
      ∀ g, PeriodicTest d g →
        (∑ i ∈ range m, F i * g (2^k*i)) =
          ∑ j ∈ range w, bitVal s j * g (u+j) := by
  let h := u % d
  let n := (w+h+1)/2
  have hn : w+h ≤ 2*n := by unfold n; omega
  have hf : ∀ i, place w h (bitVal s) i ≤ 1 := by
    intro i
    unfold place
    split
    · exact bitVal_le _ _
    · omega
  obtain ⟨m, F, hz, he⟩ := compress_spec hd (by decide : 0 < 1) n k hf
  simp only [one_mul] at hz he
  refine ⟨m, F, ?_, ?_⟩
  · change compress d 1 n ((s &&& lowBits w) <<< h) k = _
    rw [initial_pack hn]
    exact hz
  · intro g hg
    rw [he g hg, place_sum hn]
    refine sum_congr rfl fun j _ => ?_
    exact congrArg (bitVal s j * ·) (hg _ _ ((Nat.mod_modEq u d).add_right j))

end
end CentralRamp.Kernel2

end

section

/-!
Compute all d progression counts in parallel. After k rounds, bit positions
are multiples of 2^k. Lane i stands for prime residue 2*(2^k*i)+1 mod d.
The permutation is global, independent of the starting index of the bin.
-/

open Finset

namespace CentralRamp.Kernel2
noncomputable section

def hit (d a x : ℕ) : ℕ := if Nat.ModEq d x a then 1 else 0

theorem hit_periodic (d a : ℕ) : PeriodicTest d (hit d a) := by
  intro i j h
  have he : Nat.ModEq d i a ↔ Nat.ModEq d j a :=
    ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  simp only [hit, he]

theorem odd_modEq {d : ℕ} (hd : Odd d) (i j : ℕ) :
    Nat.ModEq d i j ↔ Nat.ModEq d (2*i+1) (2*j+1) := by
  constructor
  · intro h
    exact (h.mul_left 2).add_right 1
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hd).gcd_eq_one
      (Nat.ModEq.add_right_cancel' 1 h)

theorem class_card {s u w d : ℕ} (hs : Represents s u w) (hd : Odd d) (r : ℕ) :
    (∑ j ∈ range w, bitVal s j * hit d r (u+j)) = (apSet u w d (2*r+1)).card := by
  let t := (range w).filter (fun j => s.testBit j = true ∧ Nat.ModEq d (u+j) r)
  have ht : (∑ j ∈ range w, bitVal s j * hit d r (u+j)) = t.card := by
    rw [card_eq_sum_ones, show t = (range w).filter
      (fun j => s.testBit j = true ∧ Nat.ModEq d (u+j) r) from rfl, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    cases hb : s.testBit j <;> simp [bitVal, hit, hb]
  rw [ht]
  refine card_bij (fun j _ => 2*(u+j)+1) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hw, hb, hm⟩ := mem_filter.mp hj
    have hjw := mem_range.mp hw
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega,
      (hs j hjw).mp hb, (odd_modEq hd _ _).mp hm⟩
  · intro i _ j _ h
    omega
  · intro p hp
    obtain ⟨hi, ho, hpr, hm⟩ := mem_filter.mp hp
    obtain ⟨hl, hh⟩ := mem_Ico.mp hi
    let j := (p-2*u-1)/2
    have he : 2*(u+j)+1 = p := by unfold j; omega
    have hj : j < w := by omega
    rw [← he] at hpr hm
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, (hs j hj).mpr hpr,
      (odd_modEq hd _ _).mpr hm⟩, he⟩

theorem class_card_le {s u w d : ℕ} (hs : Represents s u w) (hd : Odd d) (r : ℕ) :
    (apSet u w d (2*r+1)).card ≤ w := by
  rw [← class_card hs hd]
  calc
    _ ≤ ∑ _j ∈ range w, (1:ℕ) := by
      refine sum_le_sum fun j _ => ?_
      unfold hit
      split
      · simpa only [mul_one] using bitVal_le s j
      · simp
    _ = w := by simp

def histogram (k s u w d : ℕ) : ℕ :=
  rawHistogram k s u w d % lowBits (2^k*d)

def residue (k i : ℕ) : ℕ := 2*(2^k*i)+1

theorem histogram_eq {k s u w d : ℕ} (hs : Represents s u w)
    (hd : Odd d) (hw : w+1 < 2^(2^k)) :
    histogram k s u w d = pack (2^k) d (fun i => (apSet u w d (residue k i)).card) := by
  have hd0 : 0 < d := by have := Nat.odd_iff.mp hd; omega
  obtain ⟨m, F, hz, he⟩ := rawHistogram_spec hd k s u w
  have hm : (∑ i ∈ range m, F i) + 1 < 2^(2^k) := by
    have hm' := he (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at hm'
    have hs' : (∑ j ∈ range w, bitVal s j) ≤ w := by
      simpa using (sum_le_sum (s := range w) fun j _ => bitVal_le s j)
    omega
  have hc : Nat.Coprime d (2^k) := (Nat.coprime_two_right.mpr hd).pow_right k
  have hf (i : ℕ) (hi : i < d) :
      (∑ j ∈ (range m).filter (fun j => j % d = i), F j) =
        (apSet u w d (residue k i)).card := by
    rw [residue, ← class_card hs hd, ← he (hit d (2^k*i)) (hit_periodic _ _), sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have hiff : Nat.ModEq d (2^k*j) (2^k*i) ↔ j % d = i := by
      have h' : Nat.ModEq d (2^k*j) (2^k*i) ↔ Nat.ModEq d j i :=
        ⟨Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one, fun h => h.mul_left _⟩
      rw [h', Nat.ModEq, Nat.mod_eq_of_lt hi]
    by_cases h : j % d = i
    · rw [ite_eq_left h, hit, ite_eq_left (hiff.mpr h), mul_one]
    · rw [ite_eq_right h, hit, ite_eq_right (mt hiff.mp h), mul_zero]
  have hmap : ∀ j ∈ range m, j % d ∈ range d :=
    fun j _ => mem_range.mpr (Nat.mod_lt j hd0)
  rw [histogram, hz, lowBits_eq, pow_mul]
  unfold pack
  rw [CentralRamp.Kernel.fold_eq hm hd0,
    ← sum_fiberwise_of_maps_to (g := fun j => j % d) hmap]
  refine sum_congr rfl fun i hi => ?_
  change _ = (apSet u w d (residue k i)).card * (2^(2^k))^i
  rw [← hf i (mem_range.mp hi), sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hj).2]

def fieldAt (b z i : ℕ) : ℕ := (z >>> (b*i)) &&& lowBits b

theorem fieldAt_pack {b n i : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < n, f j < 2^b) (hi : i < n) :
    fieldAt b (pack b n f) i = f i := by
  rw [fieldAt, lowBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := hf 0 (by omega)
    rw [pack_succ]
    cases i with
    | zero =>
      rw [mul_zero, pow_zero, Nat.div_one, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [Nat.mul_succ, pow_add, mul_comm (2^(b*i)) (2^b), ← Nat.div_div_eq_div_mul, add_comm (_ * _) (f 0), Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)

theorem histogram_field {k s u w d i : ℕ} (hs : Represents s u w)
    (hd : Odd d) (hw : w+1 < 2^(2^k)) (hi : i < d) :
    fieldAt (2^k) (histogram k s u w d) i = (apSet u w d (residue k i)).card := by
  rw [histogram_eq hs hd hw]
  exact fieldAt_pack (fun j _ => (class_card_le hs hd (2^k*j)).trans_lt (by omega)) hi

end
end CentralRamp.Kernel2

end

section

/-! One pair of packed words for every bin list and odd modulus. The
budget, independent of d, places all weighted sums below their guard bit. -/

open Finset

namespace CentralRamp.Kernel2
noncomputable section

def guardBit (k : ℕ) : ℕ := 2^(2^k-1)

theorem guard_pos (k : ℕ) : 0 < guardBit k := Nat.two_pow_pos _

theorem two_guard (k : ℕ) : 2^(2^k) = 2 * guardBit k := by
  unfold guardBit
  rw [← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos k)]

theorem pack_add (b n : ℕ) (f g : ℕ → ℕ) :
    pack b n f + pack b n g = pack b n (fun i => f i + g i) := by
  unfold pack
  simp only [add_mul, sum_add_distrib]

theorem pack_mul (b n : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    pack b n f * c = pack b n (fun i => f i * c) := by
  unfold pack
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

def words (b k s u d : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | w :: ws =>
    let z := binWeight b u w (histogram k s u w d)
    let rest := words b k (s >>> w) (u+w) d ws
    (z.1 + rest.1, z.2 + rest.2)

def budget (b u : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws =>
    w * max (liteLo b (2*u+1)) (liteHi b (2*(u+w)-1)) + budget b (u+w) ws

def safeWidth (b k u : ℕ) (ws : List ℕ) : Prop :=
  ws.sum + 1 < 2^(2^k) ∧ budget b u ws < guardBit k

instance (b k u : ℕ) (ws : List ℕ) : Decidable (safeWidth b k u ws) := by
  unfold safeWidth
  infer_instance

theorem words_eq (b : ℕ) {k s u d : ℕ} {ws : List ℕ}
    (hs : Represents s u ws.sum) (hd : Odd d) (hw : ws.sum + 1 < 2^(2^k)) :
    (words b k s u d ws).1 =
        pack (2^k) d (fun i => (weights b s u d (residue k i) ws).1) ∧
    (words b k s u d ws).2 =
        pack (2^k) d (fun i => (weights b s u d (residue k i) ws).2) := by
  induction ws generalizing s u with
  | nil => simp [words, weights, pack]
  | cons w ws ih =>
    rw [List.sum_cons] at hs hw
    have hf := hs.shorten (show w ≤ w+ws.sum by omega)
    obtain ⟨hlo, hhi⟩ := ih (s := s >>> w) (u := u+w) (hs.slice w ws.sum le_rfl) (by omega)
    have hz := histogram_eq (k := k) hf hd (by omega)
    simp only [words, weights, binWeight, hz, hlo, hhi, binCount_eq hf hd, pack_mul, pack_add,
      and_self]

theorem lane_budget (b k i : ℕ) {s u d : ℕ} {ws : List ℕ}
    (hs : Represents s u ws.sum) (hd : Odd d) :
    (weights b s u d (residue k i) ws).1 ≤ budget b u ws ∧
    (weights b s u d (residue k i) ws).2 ≤ budget b u ws := by
  induction ws generalizing s u with
  | nil => simp [weights, budget]
  | cons w ws ih =>
    rw [List.sum_cons] at hs
    have hf := hs.shorten (show w ≤ w+ws.sum by omega)
    have hc : binCount s u w d (residue k i) ≤ w := by
      rw [binCount_eq hf hd]
      exact class_card_le hf hd (2^k*i)
    obtain ⟨hl, hh⟩ := ih (s := s >>> w) (u := u+w) (hs.slice w ws.sum le_rfl)
    simp only [weights, binWeight, budget]
    exact ⟨Nat.add_le_add (Nat.mul_le_mul hc (le_max_left _ _)) hl,
      Nat.add_le_add (Nat.mul_le_mul hc (le_max_right _ _)) hh⟩

theorem words_field {b k s u d i : ℕ} {ws : List ℕ}
    (hs : Represents s u ws.sum) (hd : Odd d) (hw : safeWidth b k u ws) (hi : i < d) :
    fieldAt (2^k) (words b k s u d ws).1 i = (weights b s u d (residue k i) ws).1 ∧
    fieldAt (2^k) (words b k s u d ws).2 i = (weights b s u d (residue k i) ws).2 := by
  obtain ⟨hl, hh⟩ := words_eq b hs hd hw.1
  have hb : budget b u ws < 2^(2^k) := hw.2.trans_le (by rw [two_guard]; omega)
  rw [hl, hh]
  exact ⟨fieldAt_pack (fun j _ => (lane_budget b k j hs hd).1.trans_lt hb) hi,
    fieldAt_pack (fun j _ => (lane_budget b k j hs hd).2.trans_lt hb) hi⟩

end
end CentralRamp.Kernel2

end

section

/-!
One selected field and one word-wide comparison prove an exact unit-class
minimum or maximum. There is no loop extracting d fields. The unit guard
mask depends only on (k,d), so both windows and all targets reuse it.
-/

open Finset

namespace CentralRamp.Kernel2
noncomputable section

def unitGuard (k d i : ℕ) : ℕ :=
  if Nat.gcd (residue k i) d = 1 then guardBit k else 0

def unitGuards (k d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i z => z + (unitGuard k d i <<< (2^k*i))) d

theorem unitGuards_eq (k d : ℕ) : unitGuards k d = pack (2^k) d (unitGuard k d) := by
  have h (n : ℕ) :
      Nat.rec (motive := fun _ => ℕ) 0
        (fun i z => z + (unitGuard k d i <<< (2^k*i))) n =
          pack (2^k) n (unitGuard k d) := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      change Nat.rec (motive := fun _ => ℕ) 0
        (fun i z => z + (unitGuard k d i <<< (2^k*i))) n +
          (unitGuard k d n <<< (2^k*n)) = _
      rw [ih, Nat.shiftLeft_eq, pow_mul]
      simp only [pack, sum_range_succ]
  exact h d

theorem unitGuard_lt (k d i : ℕ) : unitGuard k d i < 2^(2^k) := by
  have := guard_pos k
  rw [two_guard]
  unfold unitGuard
  split <;> omega

theorem marks_const (k d t : ℕ) : t * marks (2^k) d = pack (2^k) d (fun _ => t) := by
  rw [marks_eq (Nat.two_pow_pos k), mul_sum]
  rfl

def flags (k d z t : ℕ) : ℕ :=
  (z + t * marks (2^k) d) &&& unitGuards k d

theorem flags_field {k d t i : ℕ} {f : ℕ → ℕ} (hf : ∀ j, f j < guardBit k)
    (ht : t ≤ guardBit k) (hi : i < d) (hu : (residue k i).Coprime d) :
    fieldAt (2^k) (flags k d (pack (2^k) d f) t) i = (f i + t) &&& guardBit k := by
  have hsum (j : ℕ) : f j + t < 2^(2^k) := by
    rw [two_guard]
    have := hf j
    omega
  rw [flags, marks_const, pack_add, unitGuards_eq, pack_and
    (f := fun j => f j + t) hsum (unitGuard_lt k d)]
  rw [fieldAt_pack (f := fun j => (f j + t) &&& unitGuard k d j)
    (fun j _ => Nat.and_lt_two_pow _ (unitGuard_lt k d j)) hi]
  rw [unitGuard, ite_eq_left hu.gcd_eq_one]

theorem guard_set {k x : ℕ} (hx : x &&& guardBit k = guardBit k) : guardBit k ≤ x := by
  have ht := congrArg (fun z : ℕ => z.testBit (2^k-1)) hx
  simp only [guardBit, Nat.testBit_and, Nat.testBit_two_pow, decide_true,
    Bool.and_true] at ht
  exact Nat.ge_two_pow_of_testBit ht

theorem guard_clear {k x : ℕ} (hb : x < 2^(2^k)) (hx : x &&& guardBit k = 0) :
    x < guardBit k := by
  by_contra! h
  have hp : (2^k-1)+1 = 2^k := Nat.sub_add_cancel (Nat.two_pow_pos k)
  have hbit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (i := 2^k-1) (n := x) h (by rwa [hp])
  have ht := congrArg (fun z : ℕ => z.testBit (2^k-1)) hx
  simp only [guardBit, Nat.testBit_and, hbit, Nat.testBit_two_pow, decide_true,
    Bool.and_true, Nat.zero_testBit] at ht
  contradiction

def certMin (k d z i : ℕ) : Prop :=
  i < d ∧ (residue k i).Coprime d ∧
    flags k d z (guardBit k - fieldAt (2^k) z i) = unitGuards k d

def certMax (k d z i : ℕ) : Prop :=
  i < d ∧ (residue k i).Coprime d ∧
    flags k d z (guardBit k - 1 - fieldAt (2^k) z i) = 0

instance (k d z i : ℕ) : Decidable (certMin k d z i) := by unfold certMin; infer_instance
instance (k d z i : ℕ) : Decidable (certMax k d z i) := by unfold certMax; infer_instance

def unitValues (k d : ℕ) (f : ℕ → ℕ) : Set ℕ :=
  {t | ∃ i, i < d ∧ (residue k i).Coprime d ∧ t = f i}

theorem min_sound {k d z i : ℕ} {f : ℕ → ℕ} (hz : z = pack (2^k) d f)
    (hf : ∀ j, f j < guardBit k) (hc : certMin k d z i) :
    IsLeast (unitValues k d f) (fieldAt (2^k) z i) := by
  subst z
  obtain ⟨hi, hu, hcmp⟩ := hc
  have hf' (j : ℕ) : f j < 2^(2^k) := by rw [two_guard]; have := hf j; omega
  have hzi := fieldAt_pack (fun j _ => hf' j) hi
  refine ⟨⟨i, hi, hu, hzi⟩, ?_⟩
  rintro _ ⟨j, hj, hjc, rfl⟩
  rw [hzi] at hcmp ⊢
  have h := flags_field hf (Nat.sub_le (guardBit k) (f i)) hj hjc
  rw [hcmp, unitGuards_eq, fieldAt_pack (fun j _ => unitGuard_lt k d j) hj,
    unitGuard, ite_eq_left hjc.gcd_eq_one] at h
  have hguard := guard_set h.symm
  have := hf i
  omega

theorem max_sound {k d z i : ℕ} {f : ℕ → ℕ} (hz : z = pack (2^k) d f)
    (hf : ∀ j, f j < guardBit k) (hc : certMax k d z i) :
    IsGreatest (unitValues k d f) (fieldAt (2^k) z i) := by
  subst z
  obtain ⟨hi, hu, hcmp⟩ := hc
  have hf' (j : ℕ) : f j < 2^(2^k) := by rw [two_guard]; have := hf j; omega
  have hzi := fieldAt_pack (fun j _ => hf' j) hi
  refine ⟨⟨i, hi, hu, hzi⟩, ?_⟩
  rintro _ ⟨j, hj, hjc, rfl⟩
  rw [hzi] at hcmp ⊢
  have h := flags_field hf (by omega : guardBit k - 1 - f i ≤ guardBit k) hj hjc
  rw [hcmp, fieldAt, Nat.zero_shiftRight, Nat.zero_and] at h
  have hfi := hf i
  have hfj := hf j
  have hguard := guard_clear (k := k) (x := f j + (guardBit k - 1 - f i))
    (by rw [two_guard]; omega) h.symm
  omega

theorem unit_coverage {d : ℕ} (hd : Odd d) (k : ℕ) {a : ℕ} (ha : a.Coprime d) :
    ∃ i, i < d ∧ (residue k i).Coprime d ∧ Nat.ModEq d (residue k i) a := by
  have hd0 : 0 < d := by have := Nat.odd_iff.mp hd; omega
  let f : Fin d → Fin d := fun i => ⟨residue k i % d, Nat.mod_lt _ hd0⟩
  have hf : Function.Injective f := by
    intro i j h
    have he : Nat.ModEq d (residue k i) (residue k j) :=
      congrArg (fun t : Fin d => t.val) h
    have hmul := (odd_modEq hd (2^k*i.val) (2^k*j.val)).mpr he
    have hc := (Nat.coprime_two_right.mpr hd).pow_right k
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hmul).eq_of_lt_of_lt
      i.isLt j.isLt)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf ⟨a % d, Nat.mod_lt a hd0⟩
  have he : Nat.ModEq d (residue k i) a := congrArg (fun t : Fin d => t.val) hi
  exact ⟨i, i.isLt, Nat.coprime_iff_gcd_eq_one.mpr (he.gcd_eq.trans ha.gcd_eq_one), he⟩

end
end CentralRamp.Kernel2

end

section

/-! Two windows and their signed rows. The underlying sieve may cover
several adjacent boxes. The core widths cut the inner window. Two extra
edge bins then give the whole outer window, even across d^3. -/

namespace CentralRamp.Kernel2
noncomputable section

theorem theta_congr {d a c : ℕ} (he : Nat.ModEq d a c) (u w : ℕ) :
    binTheta u w d a = binTheta u w d c := by
  have hs : apSet u w d a = apSet u w d c := by
    ext p
    have hm : Nat.ModEq d p a ↔ Nat.ModEq d p c :=
      ⟨fun h => h.trans he, fun h => h.trans he.symm⟩
    simp only [apSet, Finset.mem_filter, hm]
  rw [binTheta, binTheta, hs]

structure BinWindow where
  bits : ℕ
  start : ℕ
  widths : List ℕ

namespace BinWindow

def Ready (T : BinWindow) (b k : ℕ) : Prop :=
  Represents T.bits T.start T.widths.sum ∧ safeWidth b k T.start T.widths

def lowWord (T : BinWindow) (b k d : ℕ) : ℕ :=
  (words b k T.bits T.start d T.widths).1

def highWord (T : BinWindow) (b k d : ℕ) : ℕ :=
  (words b k T.bits T.start d T.widths).2

def minWeight (T : BinWindow) (b k d i : ℕ) : ℕ :=
  fieldAt (2^k) (T.lowWord b k d) i

def maxWeight (T : BinWindow) (b k d i : ℕ) : ℕ :=
  fieldAt (2^k) (T.highWord b k d) i

theorem exactMin {T : BinWindow} {b k d i : ℕ}
    (ht : T.Ready b k) (hd : Odd d) (hc : certMin k d (T.lowWord b k d) i) :
    IsLeast (unitValues k d (fun j =>
      (weights b T.bits T.start d (residue k j) T.widths).1)) (T.minWeight b k d i) :=
  min_sound (words_eq b ht.1 hd ht.2.1).1
    (fun j => (lane_budget b k j ht.1 hd).1.trans_lt ht.2.2) hc

theorem exactMax {T : BinWindow} {b k d i : ℕ}
    (ht : T.Ready b k) (hd : Odd d) (hc : certMax k d (T.highWord b k d) i) :
    IsGreatest (unitValues k d (fun j =>
      (weights b T.bits T.start d (residue k j) T.widths).2)) (T.maxWeight b k d i) :=
  max_sound (words_eq b ht.1 hd ht.2.1).2
    (fun j => (lane_budget b k j ht.1 hd).2.trans_lt ht.2.2) hc

theorem lower {T : BinWindow} {b k d i : ℕ}
    (ht : T.Ready b k) (hd : Odd d) (hc : certMin k d (T.lowWord b k d) i)
    {a : ℕ} (ha : a.Coprime d) :
    (T.minWeight b k d i : ℝ) ≤ 1000000 * binTheta T.start T.widths.sum d a := by
  obtain ⟨j, hj, hu, he⟩ := unit_coverage hd k ha
  rw [← theta_congr he]
  exact (Nat.cast_le.mpr ((exactMin ht hd hc).2 ⟨j, hj, hu, rfl⟩)).trans
    (weights_bounds b ht.1 hd (residue k j)).1

theorem upper {T : BinWindow} {b k d i : ℕ}
    (ht : T.Ready b k) (hd : Odd d) (hc : certMax k d (T.highWord b k d) i)
    {a : ℕ} (ha : a.Coprime d) :
    1000000 * binTheta T.start T.widths.sum d a ≤ (T.maxWeight b k d i : ℝ) := by
  obtain ⟨j, hj, hu, he⟩ := unit_coverage hd k ha
  rw [← theta_congr he]
  exact (weights_bounds b ht.1 hd (residue k j)).2.trans
    (Nat.cast_le.mpr ((exactMax ht hd hc).2 ⟨j, hj, hu, rfl⟩))

end BinWindow

structure Shared where
  start : ℕ
  width : ℕ
  bits : ℕ

def Shared.sieved (r u w : ℕ) : Shared := ⟨u, w, sieve r u w⟩

def Shared.Valid (G : Shared) : Prop := Represents G.bits G.start G.width

theorem Shared.sieved_valid {r u w : ℕ} (hf : Fits r u w) :
    (Shared.sieved r u w).Valid := hf.represents

theorem Shared.valid_of_eq {r : ℕ} {G : Shared} (hf : Fits r G.start G.width)
    (he : sieve r G.start G.width = G.bits) : G.Valid := by
  rw [Shared.Valid, ← he]
  exact hf.represents

structure Box where
  group : Shared
  A : ℕ
  B : ℕ
  core : List ℕ
  b : ℕ := 8
  k : ℕ := 6

namespace Box

def inside (C : Box) : BinWindow :=
  ⟨C.group.bits >>> (leftIndex C.B - C.group.start), leftIndex C.B, C.core⟩

def outside (C : Box) : BinWindow :=
  ⟨C.group.bits >>> (leftIndex C.A - C.group.start), leftIndex C.A,
    (leftIndex C.B - leftIndex C.A) :: (C.core ++ [rightIndex C.B - rightIndex C.A])⟩

def good (C : Box) : Prop :=
  128 ≤ C.A ∧ C.A ≤ C.B ∧ C.group.start ≤ leftIndex C.A ∧
  rightIndex C.B ≤ C.group.start + C.group.width ∧
  leftIndex C.B + C.core.sum = rightIndex C.A ∧
  safeWidth C.b C.k C.inside.start C.inside.widths ∧
  safeWidth C.b C.k C.outside.start C.outside.widths

instance (C : Box) : Decidable C.good := by unfold good; infer_instance

structure Ready (C : Box) : Prop where
  table : C.group.Valid
  valid : C.good

theorem endpoints {C : Box} (hc : C.Ready) :
    C.inside.start + C.inside.widths.sum = rightIndex C.A ∧
    C.outside.start + C.outside.widths.sum = rightIndex C.B := by
  obtain ⟨_, h, _, _, hs, _⟩ := hc.valid
  refine ⟨hs, ?_⟩
  simp only [outside, List.sum_cons, List.sum_append, List.sum_nil, add_zero]
  unfold leftIndex rightIndex at hs ⊢
  omega

theorem subwindow {C : Box} (hc : C.Ready) {u w : ℕ}
    (hl : leftIndex C.A ≤ u) (hu : u+w ≤ rightIndex C.B) :
    Represents (C.group.bits >>> (u - C.group.start)) u w := by
  obtain ⟨_, _, h1, h2, _⟩ := hc.valid
  have hs := Represents.slice hc.table (u-C.group.start) w (by omega)
  rw [Nat.add_sub_of_le (h1.trans hl)] at hs
  exact hs

theorem inside_ready {C : Box} (hc : C.Ready) : C.inside.Ready C.b C.k := by
  obtain ⟨_, h, _, _, he, hw, _⟩ := hc.valid
  refine ⟨?_, hw⟩
  apply subwindow hc (u := leftIndex C.B) (w := C.core.sum)
  · unfold leftIndex
    omega
  · rw [he]
    unfold rightIndex
    omega

theorem outside_ready {C : Box} (hc : C.Ready) : C.outside.Ready C.b C.k := by
  exact ⟨subwindow hc (u := leftIndex C.A) (w := C.outside.widths.sum) le_rfl
    (endpoints hc).2.le, hc.valid.2.2.2.2.2.2⟩

def minOK (C : Box) (d i : ℕ) := certMin C.k d (C.inside.lowWord C.b C.k d) i
def maxOK (C : Box) (d i : ℕ) := certMax C.k d (C.outside.highWord C.b C.k d) i

instance (C : Box) (d i : ℕ) : Decidable (C.minOK d i) := by unfold minOK; infer_instance
instance (C : Box) (d i : ℕ) : Decidable (C.maxOK d i) := by unfold maxOK; infer_instance

def lo (C : Box) (d i : ℕ) := C.inside.minWeight C.b C.k d i
def hi (C : Box) (d i : ℕ) := C.outside.maxWeight C.b C.k d i

theorem min_le_theta {C : Box} (hc : C.Ready) {d i X : ℕ} (hd : Odd d)
    (hmin : C.minOK d i) (hl : C.A ≤ X) (hu : X ≤ C.B) (hx : X.Coprime d) :
    (C.lo d i : ℝ) ≤ 1000000 * theta X d := by
  rw [theta_window (hc.valid.1.trans hl)]
  refine (BinWindow.lower (inside_ready hc) hd hmin hx).trans
    (mul_le_mul_of_nonneg_left (binTheta_mono ?_ ?_ d X) (by norm_num))
  · change leftIndex X ≤ leftIndex C.B
    unfold leftIndex
    omega
  · rw [(endpoints hc).1]
    unfold leftIndex rightIndex
    omega

theorem theta_le_max {C : Box} (hc : C.Ready) {d i X : ℕ} (hd : Odd d)
    (hmax : C.maxOK d i) (hl : C.A ≤ X) (hu : X ≤ C.B) (hx : X.Coprime d) :
    1000000 * theta X d ≤ (C.hi d i : ℝ) := by
  have h0 := hc.valid.1
  rw [theta_window (h0.trans hl)]
  refine le_trans ?_ (BinWindow.upper (outside_ready hc) hd hmax hx)
  refine mul_le_mul_of_nonneg_left (binTheta_mono ?_ ?_ d X) (by norm_num)
  · change leftIndex C.A ≤ leftIndex X
    unfold leftIndex
    omega
  · rw [(endpoints hc).2]
    unfold leftIndex rightIndex
    omega

end Box
end
end CentralRamp.Kernel2

end

section

/-!
The small verified sieve can certify odd sieving primes well beyond 8191.
A root initial segment of length 12910 suffices at X = 10^9 and 40825 at X = 10^10.
The start must still lie above the largest sieving prime.
-/

open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Kernel2
noncomputable section

def indicesFor (mask r : ℕ) : List ℕ :=
  (List.range r).filter (fun t => mask.testBit t)

theorem indicesFor_iff {mask r t : ℕ} (hs : Represents mask 0 r) :
    t ∈ indicesFor mask r ↔ t < r ∧ (2*t+1).Prime := by
  rw [indicesFor, List.mem_filter, List.mem_range]
  by_cases ht : t < r
  · have hbit := hs t ht
    rw [zero_add] at hbit
    rw [hbit]
  · simp only [ht, false_and]

def wider (mask r u w : ℕ) : Shared :=
  ⟨u, w, removeMultiples u w (indicesFor mask r)⟩

theorem wider_valid {mask r u w : ℕ} (hs : Represents mask 0 r)
    (hu : 1 ≤ u) (hr : r ≤ u) (hw : 2*(u+w) ≤ (2*r+1)^2) :
    (wider mask r u w).Valid := by
  change Represents (removeMultiples u w (indicesFor mask r)) u w
  intro j hj
  rw [removeMultiples_bit hj]
  constructor
  · intro hnone
    by_contra hcomp
    let n := 2*(u+j)+1
    let q := n.minFac
    have hn : 3 ≤ n := by unfold n; omega
    have hp : q.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hv : q ∣ n := Nat.minFac_dvd n
    have hsq : q^2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
    have hq : q < 2*r+1 := by
      by_contra! hbad
      have hle := hw.trans ((Nat.pow_le_pow_left hbad 2).trans hsq)
      unfold n at hle
      omega
    have hodd : q % 2 = 1 := by
      by_contra he
      have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.dvd_iff_mod_eq_zero.mp (h2.trans hv)
      unfold n at this
      omega
    have heq : 2*(q/2)+1 = q := by omega
    have hm : q/2 ∈ indicesFor mask r :=
      (indicesFor_iff hs).mpr ⟨by omega, by rwa [heq]⟩
    apply hnone (q/2) hm
    rw [heq]
    exact hv
  · intro hp t ht hv
    obtain ⟨ht', hprime⟩ := (indicesFor_iff hs).mp ht
    rcases (Nat.dvd_prime hp).mp hv with h1 | heq
    · exact hprime.ne_one h1
    · omega

theorem seed_prefix {mask r : ℕ} (hr : r ≤ 172032)
    (he : mask = (sieveOddBlock 0 172032 smallOddPrimes587 &&& lowBits r)) :
    Represents mask 0 r := by
  intro j hj
  rw [he, Nat.testBit_and, Bool.and_eq_true, lowBits_bit, decide_eq_true_eq,
    sieveOddBlock_testBit j (hj.trans_le hr), zero_add]
  simp only [hj, and_true]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem rootMask_represents : Represents Calc.rootMask 0 22361 :=
  seed_prefix (by decide) (by decide +kernel)

def join (l r : Shared) : Shared :=
  ⟨l.start, l.width+r.width, (l.bits &&& lowBits l.width) ||| (r.bits <<< l.width)⟩

theorem join_valid {l r : Shared} (hl : l.Valid) (hr : r.Valid)
    (he : r.start = l.start+l.width) : (join l r).Valid := by
  change Represents ((l.bits &&& lowBits l.width) ||| (r.bits <<< l.width)) l.start
    (l.width + r.width)
  intro j hj
  rw [Nat.testBit_or, Nat.testBit_and, lowBits_bit, Nat.testBit_shiftLeft]
  by_cases h : j < l.width
  · have hge : ¬ j ≥ l.width := by omega
    simp only [h, hge, decide_true, decide_false, Bool.and_true, Bool.false_and, Bool.or_false]
    exact hl j h
  · have hge : j ≥ l.width := by omega
    simp only [h, hge, decide_true, decide_false, Bool.and_false, Bool.true_and, Bool.false_or]
    have hbit := hr (j-l.width) (by omega)
    rw [show r.start + (j-l.width) = l.start+j by omega] at hbit
    exact hbit

end
end CentralRamp.Kernel2

end
