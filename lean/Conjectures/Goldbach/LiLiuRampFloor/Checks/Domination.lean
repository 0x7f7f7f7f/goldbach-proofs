import Conjectures.Goldbach.LiLiuRampFloor.Reflection
import Conjectures.Goldbach.LiLiuRampFloor.Checks.PrimeTables

section

/-! A finite block criterion for the Li–Liu ramp floor. The nonnegative
tables P and M may be scaled, and are constant throughout one block. -/

open Finset

namespace CentralRamp.Dominance
noncomputable section

/-- Every removed positive row has at least one prime divisor shared with X.
Charging it to every such divisor bounds the loss by the removed negative rows. -/
theorem removed_le (X : ℕ) {s t : Finset ℕ} {P M : ℕ → ℝ}
    (hP : ∀ d ∈ s, 0 ≤ P d) (hM : ∀ d ∈ t, 0 ≤ M d)
    (hclosed : ∀ d ∈ s, ∀ q : ℕ, q.Prime → q ∣ d → q ∈ t)
    (hcharge : ∀ q ∈ t, q.Prime → (∑ d ∈ s.filter (fun d => q ∣ d), P d) ≤ M q) :
    (∑ d ∈ s.filter (fun d => ¬ d.Coprime X), P d) ≤
      ∑ d ∈ t.filter (fun d => ¬ d.Coprime X), M d := by
  let Q := t.filter (fun q => q.Prime ∧ q ∣ X)
  calc
    _ ≤ ∑ d ∈ s, ∑ q ∈ Q, if q ∣ d then P d else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun d hd => ?_
      have hn : ∀ q ∈ Q, (0 : ℝ) ≤ if q ∣ d then P d else 0 := by
        intro q _
        split
        · exact hP d hd
        · exact le_rfl
      by_cases hc : ¬ d.Coprime X
      · rw [ite_eq_left hc]
        obtain ⟨q,hq,hqd,hqX⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        have hqQ : q ∈ Q := mem_filter.mpr ⟨hclosed d hd q hq hqd, hq, hqX⟩
        simpa only [ite_eq_left hqd] using single_le_sum hn hqQ
      · rw [ite_eq_right hc]
        exact sum_nonneg hn
    _ = ∑ q ∈ Q, ∑ d ∈ s.filter (fun d => q ∣ d), P d := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_filter]
    _ ≤ ∑ q ∈ Q, M q := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hqt,hpr,_⟩ := mem_filter.mp hq
      exact hcharge q hqt hpr
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun d hd _ => hM d (mem_filter.mp hd).1)
      intro q hq
      obtain ⟨hqt,hpr,hqX⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqt, hpr.dvd_iff_not_coprime.mp hqX⟩

/-- The full signed sum is a lower bound after coprimality filtering. -/
theorem coprime_dominance (X : ℕ) {s t : Finset ℕ} {P M : ℕ → ℝ}
    (hP : ∀ d ∈ s, 0 ≤ P d) (hM : ∀ d ∈ t, 0 ≤ M d)
    (hclosed : ∀ d ∈ s, ∀ q : ℕ, q.Prime → q ∣ d → q ∈ t)
    (hcharge : ∀ q ∈ t, q.Prime → (∑ d ∈ s.filter (fun d => q ∣ d), P d) ≤ M q) :
    (∑ d ∈ s, P d) - (∑ d ∈ t, M d) ≤
      (∑ d ∈ s.filter (fun d => d.Coprime X), P d) -
      (∑ d ∈ t.filter (fun d => d.Coprime X), M d) := by
  have hp := sum_filter_add_sum_filter_not s (fun d => d.Coprime X) P
  have hm := sum_filter_add_sum_filter_not t (fun d => d.Coprime X) M
  linarith only [hp, hm, removed_le X hP hM hclosed hcharge]

def oddRows (B K : ℕ) : Finset ℕ :=
  (Icc 1 K).filter (fun d => ¬ 2 ∣ d ∧ d ^ 3 ≤ B)

def posRows (B K : ℕ) := (oddRows B K).filter (fun d => ArithmeticFunction.moebius d = 1)
def negRows (B K : ℕ) := (oddRows B K).filter (fun d => ArithmeticFunction.moebius d = -1)

/-- A modulus may enter partway through a block. Before entry its row is zero. -/
def row (X d : ℕ) : ℝ := if d ^ 3 ≤ X then weight X d * theta X d else 0

theorem prime_mem_neg {B K d q : ℕ} (hd : d ∈ posRows B K) (hq : q.Prime) (hqd : q ∣ d) :
    q ∈ negRows B K := by
  simp only [posRows, oddRows, mem_filter, mem_Icc] at hd
  obtain ⟨⟨⟨hd1,hdK⟩,ho,hd3⟩,_⟩ := hd
  have hle : q ≤ d := Nat.le_of_dvd hd1 hqd
  simp only [negRows, oddRows, mem_filter, mem_Icc]
  exact ⟨⟨⟨hq.one_le, hle.trans hdK⟩, fun h => ho (dvd_trans h hqd),
    (Nat.pow_le_pow_left hle 3).trans hd3⟩, ArithmeticFunction.moebius_apply_prime hq⟩

theorem total_eq_rows {X B K : ℕ} (hX : 128 ≤ X) (he : Even X)
    (hXB : X ≤ B) (hK : B < (K + 1) ^ 3) :
    total X (short X) =
      ∑ d ∈ (oddRows B K).filter (fun d => d.Coprime X), row X d := by
  have hmods : moduli X = ((oddRows B K).filter (fun d => d.Coprime X)).filter
      (fun d => d ^ 3 ≤ X) := by
    ext d
    simp only [moduli, oddRows, mem_filter, mem_Icc, root_cut]
    constructor
    · rintro ⟨⟨hd1,hd3⟩,hc⟩
      have ho : ¬ 2 ∣ d := fun h =>
        Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes hc h (even_iff_two_dvd.mp he))
      have hdK : d ≤ K := by
        by_contra! h
        exact hK.not_ge ((Nat.pow_le_pow_left (show K + 1 ≤ d by omega) 3).trans
          (hd3.trans hXB))
      exact ⟨⟨⟨⟨hd1,hdK⟩,ho,hd3.trans hXB⟩,hc⟩,hd3⟩
    · rintro ⟨⟨⟨⟨hd1,_⟩,_,_⟩,hc⟩,hd3⟩
      exact ⟨⟨hd1,hd3⟩,hc⟩
  rw [exchange hX, hmods]
  exact sum_filter (fun d : ℕ => d ^ 3 ≤ X) (fun d => weight X d * theta X d)

/-- Only unit classes require estimates. The signs refer to the Möbius function. -/
theorem signed_rows {X B K : ℕ} {P M : ℕ → ℝ} {c : ℝ}
    (hX : 128 ≤ X) (he : Even X) (hXB : X ≤ B) (hK : B < (K + 1) ^ 3)
    (hp : ∀ d ∈ posRows B K, d.Coprime X → P d ≤ c * row X d)
    (hm : ∀ d ∈ negRows B K, d.Coprime X → -M d ≤ c * row X d) :
    (∑ d ∈ (posRows B K).filter (fun d => d.Coprime X), P d) -
    (∑ d ∈ (negRows B K).filter (fun d => d.Coprime X), M d) ≤ c * total X (short X) := by
  let D := (oddRows B K).filter (fun d => d.Coprime X)
  have hp' : (posRows B K).filter (fun d => d.Coprime X) =
      D.filter (fun d => ArithmeticFunction.moebius d = 1) := filter_comm _ _ _
  have hm' : (negRows B K).filter (fun d => d.Coprime X) =
      D.filter (fun d => ArithmeticFunction.moebius d = -1) := filter_comm _ _ _
  rw [hp', hm', sum_filter _ P, sum_filter _ M, ← sum_sub_distrib,
      total_eq_rows hX he hXB hK, mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd',hc⟩ := mem_filter.mp hd
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h
  · simp [h, row, weight]
  · have hn : ArithmeticFunction.moebius d ≠ -1 := by rw [h]; norm_num
    rw [ite_eq_left h, ite_eq_right hn, sub_zero]
    exact hp d (mem_filter.mpr ⟨hd',h⟩) hc
  · have hn : ArithmeticFunction.moebius d ≠ 1 := by rw [h]; norm_num
    rw [ite_eq_right hn, ite_eq_left h, zero_sub]
    exact hm d (mem_filter.mpr ⟨hd',h⟩) hc

/-- A block needs one total budget, one charge bound per odd prime, and the
two directional unit-row estimates. For integer logarithms take c = 3 S². -/
theorem floor_of_block {A B K : ℕ} {P M : ℕ → ℝ} {c : ℝ}
    (hA : 128 ≤ A) (hK : B < (K + 1) ^ 3) (hc : 0 < c)
    (hP : ∀ d ∈ posRows B K, 0 ≤ P d) (hM : ∀ d ∈ negRows B K, 0 ≤ M d)
    (hcharge : ∀ q ∈ negRows B K, q.Prime →
      (∑ d ∈ (posRows B K).filter (fun d => q ∣ d), P d) ≤ M q)
    (hbudget : c * ((1 / 3 : ℝ) * B) ≤
      (∑ d ∈ posRows B K, P d) - (∑ d ∈ negRows B K, M d))
    (hp : ∀ X ∈ Icc A B, Even X → ∀ d ∈ posRows B K, d.Coprime X → P d ≤ c * row X d)
    (hm : ∀ X ∈ Icc A B, Even X → ∀ d ∈ negRows B K, d.Coprime X → -M d ≤ c * row X d) :
    ∀ X ∈ Icc A B, Even X → (1 / 3 : ℝ) * X ≤ total X (short X) := by
  intro X hX he
  obtain ⟨hAX,hXB⟩ := mem_Icc.mp hX
  have hdom := coprime_dominance X hP hM (fun _ hd _ hq hqd => prime_mem_neg hd hq hqd)
    hcharge
  have hrows := signed_rows (hA.trans hAX) he hXB hK (hp X hX he) (hm X hX he)
  have hle : (X : ℝ) ≤ B := by exact_mod_cast hXB
  apply le_of_mul_le_mul_left _ hc
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
    (by norm_num : (0 : ℝ) ≤ 1 / 3)) hc.le).trans (hbudget.trans (hdom.trans hrows))

end
end CentralRamp.Dominance

end

section

/-!
Finite Li–Liu ramp blocks. The numerical checker uses three certified bit
tables and natural number arithmetic. It accepts any certified logarithms
and any source of one-sided unit-class extrema in the same scale.
-/

open Finset ArithmeticFunction

namespace CentralRamp.Block
open CentralRamp.Dominance

/-! ### Static row tables

Bit d of the three masks denotes an odd modulus with positive Möbius
value, negative Möbius value, or a prime value, respectively. For a
cutoff of 1442 the counts are 289, 297 and 227. Each composite is checked
against a smaller row, so the kernel never has to evaluate Möbius here.
-/

def positiveMask : ℕ :=
  0x2200002882a22aa88082828aa8a22002a000820200288a2a08a00080808a888a00202a0a82a2aa0028880280002a2080a808a20080008880a2208202088a088200a220228a20080a2000a08088002a08882a22808880a2202080a22088a82a280a80082000a2080080020a0a82020828282a080a88222222202a00028a0200802a8880a80220820080028828a8022a88880000a08228028002aa22a000a8200028802a02208888000a8a020220288008a00208002

def negativeMask : ℕ :=
  0x8a288802808000202082020000808280a8a28a0aa002080220a8a0a22202020a2028080280000a08222282a8a00022a00a208280a8a2222088820a80220822820088888200aa2000aa20008028a00a202808022202a080a8208088222008082202a828aa00880aa2828a08020a0a280820000a0020880888800aa282088aa0280202a022882080a22a020800228800202a22a082880282a8800800aa802820a820a00a0880022aa20208828828208a20a08a28a8

def primeMask : ℕ :=
  0x8228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28a8

private def factor (d : ℕ) : ℕ :=
  if d % 3 = 0 then 3 else if d % 5 = 0 then 5 else if d % 7 = 0 then 7
  else if d % 11 = 0 then 11 else if d % 13 = 0 then 13 else if d % 17 = 0 then 17
  else if d % 19 = 0 then 19 else if d % 23 = 0 then 23 else if d % 29 = 0 then 29
  else if d % 31 = 0 then 31 else if d % 37 = 0 then 37 else d

private def primeTest (p : ℕ) : Prop :=
  2 ≤ p ∧ p < 38 * 38 ∧ (∀ m < 38, 2 ≤ m → m*m ≤ p → ¬ m ∣ p)

private instance (p : ℕ) : Decidable (primeTest p) := by
  unfold primeTest
  infer_instance

private def oddStep (d p k : ℕ) : Prop :=
    primeTest p ∧
    p * k = d ∧ k < d ∧ ¬ 2 ∣ k ∧
    (primeMask.testBit d = true ↔ p = d) ∧
    (positiveMask.testBit d = true ↔ ¬ p ∣ k ∧ negativeMask.testBit k = true) ∧
    (negativeMask.testBit d = true ↔ ¬ p ∣ k ∧ positiveMask.testBit k = true)

private instance (d p k : ℕ) : Decidable (oddStep d p k) := by
  unfold oddStep
  infer_instance

private def step (d : ℕ) : Prop :=
  (2 ∣ d →
    positiveMask.testBit d = false ∧ negativeMask.testBit d = false ∧ primeMask.testBit d = false) ∧
  (d = 1 →
    positiveMask.testBit d = true ∧ negativeMask.testBit d = false ∧ primeMask.testBit d = false) ∧
  (¬ 2 ∣ d → d ≠ 1 → oddStep d (factor d) (d / factor d))

private instance (d : ℕ) : Decidable (step d) := by
  unfold step
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem steps : ∀ d < 1443, step d := by decide +kernel

private theorem sign_step {p k d : ℕ} (hp : p.Prime) (h : p * k = d) :
    (moebius d = 1 ↔ ¬ p ∣ k ∧ moebius k = -1) ∧
    (moebius d = -1 ↔ ¬ p ∣ k ∧ moebius k = 1) := by
  by_cases hpk : p ∣ k
  · have hn : ¬ Squarefree d := by
      intro hs
      apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
      rw [← h]
      exact mul_dvd_mul_left p hpk
    simp [moebius_eq_zero_of_not_squarefree hn, hpk]
  · have hc := hp.coprime_iff_not_dvd.mpr hpk
    rw [← h, isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp,
      neg_one_mul]
    simp only [hpk, not_false_eq_true, true_and]
    constructor <;> omega

theorem mask_spec {d : ℕ} (hd : d < 1443) :
    (positiveMask.testBit d = true ↔ ¬ 2 ∣ d ∧ moebius d = 1) ∧
    (negativeMask.testBit d = true ↔ ¬ 2 ∣ d ∧ moebius d = -1) ∧
    (primeMask.testBit d = true ↔ ¬ 2 ∣ d ∧ d.Prime) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hc := steps d hd
    by_cases he : 2 ∣ d
    · have hs := hc.1 he
      simp [he, hs.1, hs.2.1, hs.2.2]
    by_cases h1 : d = 1
    · have hs := hc.2.1 h1
      subst d
      simp [hs.1, hs.2.1, hs.2.2, Nat.not_prime_one]
    let p := factor d
    let k := d / p
    have hs : oddStep d p k := hc.2.2 he h1
    obtain ⟨⟨hp2,hp38,ht⟩,hm,hk,ho,hpr,hpos,hneg⟩ := hs
    have hp : p.Prime := by
      refine Nat.prime_def_le_sqrt.mpr ⟨hp2, ?_⟩
      intro m hm2 hms
      exact ht m (hms.trans_lt (Nat.sqrt_lt.mpr hp38)) hm2 (Nat.le_sqrt.mp hms)
    have hpd : p ∣ d := ⟨k, hm.symm⟩
    have hiff : p = d ↔ d.Prime := by
      constructor
      · intro h
        rwa [← h]
      · intro h
        exact (h.eq_one_or_self_of_dvd p hpd).resolve_left hp.ne_one
    obtain ⟨ip,im,_⟩ := ih k hk (hk.trans hd)
    obtain ⟨sp,sm⟩ := sign_step (k := k) hp hm
    refine ⟨?_, ?_, ?_⟩
    · rw [hpos, im, sp]
      simp only [ho, he, not_false_eq_true, true_and]
    · rw [hneg, ip, sm]
      simp only [ho, he, not_false_eq_true, true_and]
    · rw [hpr, hiff]
      simp only [he, not_false_eq_true, true_and]

/-! ### Executable sums and compensation -/

def tally (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + f i) n

theorem tally_eq (n : ℕ) (f : ℕ → ℕ) :
    tally n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change tally n f + f n = _
    rw [ih, sum_range_succ]

def masked (mask K : ℕ) (f : ℕ → ℕ) : ℕ :=
  tally (K+1) (fun i => if mask.testBit i then f i else 0)

private theorem masked_eq {mask K : ℕ} {s : Finset ℕ}
    (h : ∀ d, d ∈ s ↔ d ≤ K ∧ mask.testBit d = true) (f : ℕ → ℕ) :
    masked mask K f = ∑ d ∈ s, f d := by
  have he : s = (range (K+1)).filter (fun d => mask.testBit d = true) := by
    ext d
    rw [h, mem_filter, mem_range, Nat.lt_succ_iff]
  rw [he, sum_filter, masked, tally_eq]

theorem pos_mem {K B : ℕ} (hk : K ≤ 1442) (hb : K^3 ≤ B) (d : ℕ) :
    d ∈ posRows B K ↔ d ≤ K ∧ positiveMask.testBit d = true := by
  simp only [posRows, oddRows, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨_,hd⟩,ho,_⟩,hm⟩
    exact ⟨hd, (mask_spec (d := d) (by omega)).1.mpr ⟨ho,hm⟩⟩
  · rintro ⟨hd,ht⟩
    obtain ⟨ho,hm⟩ := (mask_spec (d := d) (by omega)).1.mp ht
    exact ⟨⟨⟨by omega,hd⟩,ho,(Nat.pow_le_pow_left hd 3).trans hb⟩,hm⟩

theorem neg_mem {K B : ℕ} (hk : K ≤ 1442) (hb : K^3 ≤ B) (d : ℕ) :
    d ∈ negRows B K ↔ d ≤ K ∧ negativeMask.testBit d = true := by
  simp only [negRows, oddRows, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨_,hd⟩,ho,_⟩,hm⟩
    exact ⟨hd, (mask_spec (d := d) (by omega)).2.1.mpr ⟨ho,hm⟩⟩
  · rintro ⟨hd,ht⟩
    obtain ⟨ho,hm⟩ := (mask_spec (d := d) (by omega)).2.1.mp ht
    exact ⟨⟨⟨by omega,hd⟩,ho,(Nat.pow_le_pow_left hd 3).trans hb⟩,hm⟩

/-- Scan multiples, with a lookup only for positive squarefree rows. -/
def charge (K : ℕ) (P : ℕ → ℕ) (q : ℕ) : ℕ :=
  tally (K/q+1) fun i =>
    let d := q*i
    if positiveMask.testBit d then P d else 0

/-- Increase just the prime debits which fail the local compensation test.
The global budget then pays for every deficit, even when it would be rare. -/
def paid (K : ℕ) (P M : ℕ → ℕ) (d : ℕ) : ℕ :=
  if primeMask.testBit d then max (M d) (charge K P d) else M d

theorem le_paid (K : ℕ) (P M : ℕ → ℕ) (d : ℕ) : M d ≤ paid K P M d := by
  unfold paid
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem charge_bound {B K q : ℕ} (hk : K ≤ 1442) (hb : K^3 ≤ B)
    (P M : ℕ → ℕ) (ht : q ∈ negRows B K) (hq : q.Prime) :
    (∑ d ∈ (posRows B K).filter (fun d => q ∣ d), P d) ≤ paid K P M q := by
  obtain ⟨hqK,hn⟩ := (neg_mem hk hb q).mp ht
  have hs := mask_spec (d := q) (by omega)
  have hbit := hs.2.2.mpr ⟨(hs.2.1.mp hn).1,hq⟩
  rw [paid, ite_eq_left hbit]
  apply le_trans _ (le_max_right _ _)
  rw [charge, tally_eq]
  have hdiv : ∀ d ∈ (posRows B K).filter (fun d => q ∣ d), q * (d/q) = d :=
    fun _ hd => Nat.mul_div_cancel' (mem_filter.mp hd).2
  refine sum_le_sum_of_injOn (fun d => d / q) ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · intro d hd e he h
    change d/q = e/q at h
    exact (hdiv d hd).symm.trans ((congrArg (q * ·) h).trans (hdiv e he))
  · intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    have hdK := ((pos_mem hk hb d).mp (mem_filter.mp hd).1).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdK))
  · intro d hd
    have hdpos := ((pos_mem hk hb d).mp (mem_filter.mp hd).1).2
    simp only [hdiv d hd, ite_eq_left hdpos, le_refl]

/-! ### Logarithmic weights and the counter interface

The fields of Extrema already include the log(p) weights, scaled by S.
They may be obtained after summing bins lane by lane, or from the
intermediate count interface below. No primality assumption on d enters
the counter interface. A positive row crossing its cube can be omitted.
-/

def S : ℕ := 1000000

structure Logs where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  bounds : ∀ {n : ℕ}, 1 ≤ n →
    (lo n : ℝ) ≤ 1000000 * Real.log n ∧ 1000000 * Real.log n ≤ (hi n : ℝ)

structure Extrema where
  lower : ℕ → ℕ
  upper : ℕ → ℕ

structure Extrema.Valid (T : Extrema) (A B K : ℕ) : Prop where
  lower : ∀ X ∈ Icc A B, Even X → ∀ d ∈ posRows B K, d.Coprime X → d^3 ≤ A →
    (T.lower d : ℝ) ≤ 1000000 * theta X d
  upper : ∀ X ∈ Icc A B, Even X → ∀ d ∈ negRows B K, d.Coprime X → d^3 ≤ X →
    1000000 * theta X d ≤ (T.upper d : ℝ)

def credit (L : Logs) (T : Extrema) (A d : ℕ) : ℕ :=
  if d^3 ≤ A then (L.lo A - 3 * L.hi d) * T.lower d else 0

def debit (L : Logs) (T : Extrema) (B d : ℕ) : ℕ :=
  (L.hi B - 3 * L.lo d) * T.upper d

def check (L : Logs) (A B K : ℕ) (T : Extrema) : Bool :=
  decide (128 ≤ A ∧ A ≤ B ∧ K ≤ 1442 ∧ K^3 ≤ B ∧ B < (K+1)^3) &&
  decide (B * S^2 + masked negativeMask K (paid K (credit L T A) (debit L T B)) ≤
    masked positiveMask K (credit L T A))

private theorem theta_pos (X d : ℕ) : 0 ≤ theta X d := by
  unfold theta
  refine sum_nonneg fun _ hp => Real.log_nonneg ?_
  exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_le

private theorem ramp_pos {X d : ℕ} (hd : 1 ≤ d) (he : d^3 ≤ X) :
    (0 : ℝ) ≤ Real.log X - 3 * Real.log d := by
  have hs : (d : ℝ)^3 ≤ X := by exact_mod_cast he
  have hl := Real.log_le_log (by positivity : 0 < (d : ℝ)^3) hs
  rw [Real.log_pow] at hl
  push_cast at hl
  exact sub_nonneg.mpr hl

private theorem weight_lo (L : Logs) {A X d : ℕ}
    (ha : 128 ≤ A) (hax : A ≤ X) (hd : 1 ≤ d) (hc : d^3 ≤ X) :
    ((L.lo A - 3 * L.hi d : ℕ) : ℝ) ≤
      1000000 * (Real.log X - 3 * Real.log d) := by
  by_cases h : 3 * L.hi d ≤ L.lo A
  · rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < A)) (Nat.cast_le.mpr hax)
    linarith only [hlog, (L.bounds (by omega : 1 ≤ A)).1, (L.bounds hd).2]
  · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge h).le, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (ramp_pos hd hc)

private theorem weight_hi (L : Logs) {B X d : ℕ}
    (hx : 128 ≤ X) (hxb : X ≤ B) (hd : 1 ≤ d) :
    1000000 * (Real.log X - 3 * Real.log d) ≤
      ((L.hi B - 3 * L.lo d : ℕ) : ℝ) := by
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < X)) (Nat.cast_le.mpr hxb)
  have hsub : (L.hi B : ℝ) ≤ ((L.hi B - 3 * L.lo d : ℕ) : ℝ) + 3 * (L.lo d : ℝ) := by
    exact_mod_cast (show L.hi B ≤ L.hi B - 3 * L.lo d + 3 * L.lo d by omega)
  linarith only [hlog, hsub, (L.bounds (by omega : 1 ≤ B)).2, (L.bounds hd).1]

theorem credit_bound (L : Logs) {A B K X d : ℕ} {T : Extrema}
    (ht : T.Valid A B K) (ha : 128 ≤ A) (hx : X ∈ Icc A B) (he : Even X)
    (hd : d ∈ posRows B K) (hu : d.Coprime X) :
    (credit L T A d : ℝ) ≤ 3 * (1000000 : ℝ)^2 * row X d := by
  have hax := (mem_Icc.mp hx).1
  have hd1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hmu := (mem_filter.mp hd).2
  by_cases h : d^3 ≤ X
  · rw [row, ite_eq_left h, weight, hmu, Int.cast_one, one_mul]
    have hw := ramp_pos hd1 h
    have hp := theta_pos X d
    by_cases hc : d^3 ≤ A
    · rw [credit, ite_eq_left hc, Nat.cast_mul]
      calc
        _ ≤ (1000000 * (Real.log X - 3 * Real.log d)) * (1000000 * theta X d) :=
          mul_le_mul (weight_lo L ha hax hd1 h) (ht.lower X hx he d hd hu hc)
            (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hw)
        _ = _ := by ring
    · rw [credit, ite_eq_right hc, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hw]) hp)
  · have hc : ¬ d^3 ≤ A := fun h' => h (h'.trans hax)
    rw [row, ite_eq_right h, credit, ite_eq_right hc, Nat.cast_zero, mul_zero]

theorem debit_bound (L : Logs) {A B K X d : ℕ} {T : Extrema}
    (ht : T.Valid A B K) (ha : 128 ≤ A) (hx : X ∈ Icc A B) (he : Even X)
    (hd : d ∈ negRows B K) (hu : d.Coprime X) :
    -(debit L T B d : ℝ) ≤ 3 * (1000000 : ℝ)^2 * row X d := by
  obtain ⟨hax,hxb⟩ := mem_Icc.mp hx
  have hd1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hmu := (mem_filter.mp hd).2
  by_cases h : d^3 ≤ X
  · rw [row, ite_eq_left h, weight, hmu, Int.cast_neg, Int.cast_one, neg_one_mul,
      neg_mul, mul_neg, neg_le_neg_iff, debit, Nat.cast_mul]
    calc
      _ = (1000000 * (Real.log X - 3 * Real.log d)) * (1000000 * theta X d) := by ring
      _ ≤ _ := mul_le_mul (weight_hi L (ha.trans hax) hxb hd1)
        (ht.upper X hx he d hd hu h) (mul_nonneg (by norm_num) (theta_pos X d))
        (Nat.cast_nonneg _)
  · rw [row, ite_eq_right h, mul_zero]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- One closed natural-number comparison suffices, once the counter's
estimates have been proved for the requested unit classes. -/
theorem check_sound {L : Logs} {A B K : ℕ} {T : Extrema}
    (ht : T.Valid A B K) (ok : check L A B K T = true) :
    ∀ X ∈ Icc A B, Even X → (1/3 : ℝ) * X ≤ total X (short X) := by
  rw [check, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨ha,_,hk,hb,hk'⟩,budget⟩ := ok
  let P := credit L T A
  let M := debit L T B
  refine floor_of_block (K := K) (c := 3 * (1000000 : ℝ)^2)
    (P := fun d => (P d : ℝ)) (M := fun d => (paid K P M d : ℝ))
    ha hk' (by norm_num) (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    ?_ ?_ (fun _ hx he _ hd hu => credit_bound L ht ha hx he hd hu) ?_
  · intro q htq hq
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (charge_bound hk hb P M htq hq)
  · rw [masked_eq (neg_mem hk hb), masked_eq (pos_mem hk hb)] at budget
    have hh : (B : ℝ) * (1000000 : ℝ)^2 +
        (∑ d ∈ negRows B K, (paid K P M d : ℝ)) ≤ ∑ d ∈ posRows B K, (P d : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      unfold S at budget
      exact_mod_cast budget
    linarith only [hh]
  · intro X hx he d hd hu
    exact (neg_le_neg (Nat.cast_le.mpr (le_paid K P M d))).trans (debit_bound L ht ha hx he hd hu)

/-! ### Unit-class counter adapters

Odd index j represents 2*j+1. The AP set has the same definition as
Kernel2.apSet, with no dependency on a particular sieve or packing scheme.
-/

def left (X : ℕ) := (X+2)/6
def right (X : ℕ) := (2*X+3)/6

def ap (u w d a : ℕ) : Finset ℕ :=
  (Ico (2*u) (2*(u+w))).filter (fun p => p % 2 = 1 ∧ p.Prime ∧ Nat.ModEq d p a)

noncomputable def mass (u w d a : ℕ) : ℝ := ∑ p ∈ ap u w d a, Real.log p

private theorem mass_mono {u w v k : ℕ} (hl : u ≤ v) (hr : v+k ≤ u+w) (d a : ℕ) :
    mass v k d a ≤ mass u w d a := by
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi,h⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,h⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.2.1.one_le)

theorem theta_mass {X : ℕ} (hx : 128 ≤ X) (d : ℕ) :
    theta X d = mass (left X) (right X - left X) d (X % d) := by
  unfold theta mass
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  rw [mem_filter, window, mem_filter, mem_Icc, ap, mem_filter, mem_Ico]
  unfold left right
  have hm' : Nat.ModEq d p (X % d) ↔ Nat.ModEq d p X := by
    simp only [Nat.ModEq, Nat.mod_mod]
  rw [hm']
  constructor
  · rintro ⟨⟨⟨hl,hu⟩,hp⟩,hm⟩
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact ⟨⟨by omega,by omega⟩,ho,hp,hm⟩
  · rintro ⟨⟨hl,hu⟩,ho,hp,hm⟩
    exact ⟨⟨⟨by omega,by omega⟩,hp⟩,hm⟩

private theorem mod_unit {d X : ℕ} (h : d.Coprime X) : (X % d).Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact h.gcd_eq_one

/-- Direct adapter for weighted extrema. The two whole-window lengths are
in odd indices, and only the appropriate sign and reduced residues are used. -/
theorem valid_of_mass {A B K i o : ℕ} {T : Extrema}
    (ha : 128 ≤ A) (hi : left B + i ≤ right A) (ho : right B ≤ left A + o)
    (hl : ∀ d ∈ posRows B K, d^3 ≤ A → ∀ a < d, a.Coprime d →
      (T.lower d : ℝ) ≤ 1000000 * mass (left B) i d a)
    (hu : ∀ d ∈ negRows B K, ∀ a < d, a.Coprime d →
      1000000 * mass (left A) o d a ≤ (T.upper d : ℝ)) :
    T.Valid A B K := by
  constructor
  · intro X hx _ d hd hc he
    obtain ⟨hax,hxb⟩ := mem_Icc.mp hx
    have hd1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    rw [theta_mass (ha.trans hax)]
    apply (hl d hd he (X % d) (Nat.mod_lt X hd1) (mod_unit hc)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mass_mono
    · unfold left; omega
    · unfold left right at hi ⊢; omega
  · intro X hx _ d hd hc _
    obtain ⟨hax,hxb⟩ := mem_Icc.mp hx
    have hd1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    rw [theta_mass (ha.trans hax)]
    apply le_trans _ (hu d hd (X % d) (Nat.mod_lt X hd1) (mod_unit hc))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mass_mono
    · unfold left; omega
    · unfold left right at ho ⊢; omega

/-! ### Unweighted counts at intermediate cut points

The first count covers the whole AP window. Each subsequent count covers
the suffix starting at that cut. Only log differences multiply the
intermediate counts, so taking an extremum separately costs much less than
taking unrelated extrema on every small disjoint bin.
-/

abbrev Counter := ℕ → ℕ → ℕ → ℕ

def suffixOK (cmp : ℕ → ℕ → Prop) (count : Counter) (d a : ℕ) :
    ℕ → List ℕ → Prop
  | _, [] => True
  | u, w :: ws =>
    cmp (count u (w + ws.sum) d) (ap u (w + ws.sum) d a).card ∧
    suffixOK cmp count d a (u+w) ws

def staircase (edge : ℕ → ℕ → ℕ) (count : Counter) (d : ℕ) :
    ℕ → ℕ → List ℕ → ℕ
  | _, _, [] => 0
  | base, u, w :: ws =>
    let level := max base (edge u w)
    (level - base) * count u (w + ws.sum) d + staircase edge count d level (u+w) ws

def lowEdge (L : Logs) (u _w : ℕ) := L.lo (2*u+1)
def highEdge (L : Logs) (u w : ℕ) := L.hi (2*(u+w)-1)

private theorem ap_split (u w v d a : ℕ) :
    (ap u (w+v) d a).card = (ap u w d a).card + (ap (u+w) v d a).card ∧
    mass u (w+v) d a = mass u w d a + mass (u+w) v d a := by
  have hj : ap u w d a ∪ ap (u+w) v d a = ap u (w+v) d a := by
    unfold ap
    rw [← filter_union, Ico_union_Ico_eq_Ico (by omega : 2*u ≤ 2*(u+w))
      (by omega : 2*(u+w) ≤ 2*(u+w+v)), Nat.add_assoc u w v]
  have hd : Disjoint (ap u w d a) (ap (u+w) v d a) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (mem_Ico.mp (mem_filter.mp hp).1).2.not_ge (mem_Ico.mp (mem_filter.mp hq).1).1
  unfold mass
  rw [← hj, card_union_of_disjoint hd, sum_union hd]
  exact ⟨rfl,rfl⟩

private theorem lower_step (L : Logs) {count : Counter} {d a u base : ℕ} {ws : List ℕ}
    (ok : suffixOK (· ≤ ·) count d a u ws)
    (hb : ∀ p : ℕ, 2*u+1 ≤ p → (base : ℝ) ≤ 1000000 * Real.log p) :
    (base : ℝ) * (ap u ws.sum d a).card +
      (staircase (lowEdge L) count d base u ws : ℝ) ≤ 1000000 * mass u ws.sum d a := by
  induction ws generalizing u base with
  | nil => simp [staircase, mass, ap]
  | cons w ws ih =>
    rw [suffixOK] at ok
    let z := max base (lowEdge L u w)
    have hz : ∀ p : ℕ, 2*u+1 ≤ p → (z : ℝ) ≤ 1000000 * Real.log p := by
      intro p hp
      rw [show z = max base (lowEdge L u w) by rfl, Nat.cast_max]
      exact max_le (hb p hp) ((L.bounds (by omega : 1 ≤ 2*u+1)).1.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.cast_le.mpr hp))
          (by norm_num)))
    have hbin : (z : ℝ) * (ap u w d a).card ≤ 1000000 * mass u w d a := by
      rw [mul_comm, mass, mul_sum]
      have h := sum_le_sum (s := ap u w d a) (f := fun _ : ℕ => (z : ℝ))
        (g := fun p : ℕ => 1000000 * Real.log p) (fun p hp => hz p (by
          obtain ⟨hi,ho,_⟩ := mem_filter.mp hp
          have := (mem_Ico.mp hi).1
          omega))
      simpa only [sum_const, nsmul_eq_mul] using h
    have htail := ih ok.2 (base := z) (fun p hp => hz p (by omega))
    have hzb : base ≤ z := le_max_left _ _
    have hcount := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ok.1)
      (sub_nonneg.mpr (Nat.cast_le.mpr hzb) : (0:ℝ) ≤ (z:ℝ) - base)
    obtain ⟨hc,hm⟩ := ap_split u w ws.sum d a
    rw [List.sum_cons, staircase, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hzb, hm]
    rw [hc, Nat.cast_add] at hcount ⊢
    linarith only [hbin, htail, hcount]

private theorem upper_step (L : Logs) {count : Counter} {d a u : ℕ} {ws : List ℕ}
    (ok : suffixOK (fun x y => y ≤ x) count d a u ws) (base : ℕ) :
    1000000 * mass u ws.sum d a ≤ (base : ℝ) * (ap u ws.sum d a).card +
      (staircase (highEdge L) count d base u ws : ℝ) := by
  induction ws generalizing u base with
  | nil => simp [staircase, mass, ap]
  | cons w ws ih =>
    rw [suffixOK] at ok
    let z := max base (highEdge L u w)
    have hbin : 1000000 * mass u w d a ≤ (z : ℝ) * (ap u w d a).card := by
      have hh : ∀ p ∈ ap u w d a, 1000000 * Real.log p ≤ (z : ℝ) := by
        intro p hp
        obtain ⟨hi,_,hpr,_⟩ := mem_filter.mp hp
        have := (mem_Ico.mp hi).2
        have hp1 := hpr.one_le
        have hle : p ≤ 2*(u+w)-1 := by omega
        exact (mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (Nat.cast_le.mpr hle))
          (by norm_num : (0:ℝ) ≤ 1000000)).trans
          ((L.bounds (hp1.trans hle)).2.trans (Nat.cast_le.mpr (le_max_right _ _)))
      rw [mass, mul_sum, mul_comm (z : ℝ)]
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hh
    have htail := ih ok.2 z
    have hzb : base ≤ z := le_max_left _ _
    have hcount := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ok.1)
      (sub_nonneg.mpr (Nat.cast_le.mpr hzb) : (0:ℝ) ≤ (z:ℝ) - base)
    obtain ⟨hc,hm⟩ := ap_split u w ws.sum d a
    rw [List.sum_cons, staircase, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hzb, hm]
    rw [hc, Nat.cast_add] at hcount ⊢
    linarith only [hbin, htail, hcount]

def fromCounts (L : Logs) (A B : ℕ) (inner outer : List ℕ) (mn mx : Counter) : Extrema where
  lower d := staircase (lowEdge L) mn d 0 (left B) inner
  upper d := staircase (highEdge L) mx d 0 (left A) outer

theorem fromCounts_valid (L : Logs) {A B K : ℕ} {inner outer : List ℕ} {mn mx : Counter}
    (ha : 128 ≤ A) (hi : left B + inner.sum ≤ right A) (ho : right B ≤ left A + outer.sum)
    (hl : ∀ d ∈ posRows B K, d^3 ≤ A → ∀ a < d, a.Coprime d →
      suffixOK (· ≤ ·) mn d a (left B) inner)
    (hu : ∀ d ∈ negRows B K, ∀ a < d, a.Coprime d →
      suffixOK (fun x y => y ≤ x) mx d a (left A) outer) :
    (fromCounts L A B inner outer mn mx).Valid A B K := by
  refine valid_of_mass ha hi ho ?_ ?_
  · intro d hd hc a ha' hu'
    have hb : ∀ p : ℕ, 2*left B+1 ≤ p → ((0:ℕ) : ℝ) ≤ 1000000 * Real.log p := by
      intro p hp
      rw [Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
    simpa only [fromCounts, Nat.cast_zero, zero_mul, zero_add] using
      lower_step L (hl d hd hc a ha' hu') hb
  · intro d hd a ha' hu'
    simpa only [fromCounts, Nat.cast_zero, zero_mul, zero_add] using
      upper_step L (hu d hd a ha' hu') 0

/-! ### Coverage of the finite bridge -/

structure Piece where
  first : ℕ
  last : ℕ
  cutoff : ℕ
  values : Extrema

def Piece.Valid (b : Piece) := b.values.Valid b.first b.last b.cutoff

/-- Shared endpoints and even-adjacent endpoints are both permitted. -/
def batch (L : Logs) (last : ℕ) : ℕ → List Piece → Bool
  | first, [] => decide (last < first)
  | first, b :: bs =>
    decide (b.first ≤ first) && check L b.first b.last b.cutoff b.values &&
      batch L last (2*(b.last/2+1)) bs

theorem batch_sound {L : Logs} {first last X : ℕ} {bs : List Piece}
    (hs : ∀ b ∈ bs, b.Valid) (ok : batch L last first bs = true)
    (hl : first ≤ X) (hu : X ≤ last) (he : Even X) :
    (1/3 : ℝ) * X ≤ total X (short X) := by
  induction bs generalizing first with
  | nil =>
    rw [batch, decide_eq_true_eq] at ok
    omega
  | cons b bs ih =>
    simp only [batch, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hstart,hcheck⟩,hrest⟩ := ok
    by_cases hx : X ≤ b.last
    · exact check_sound (hs b List.mem_cons_self) hcheck X
        (mem_Icc.mpr ⟨hstart.trans hl,hx⟩) he
    · have hx2 := Nat.even_iff.mp he
      exact ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) hrest (by omega)

theorem finite_bridge {L : Logs} {bs : List Piece}
    (hs : ∀ b ∈ bs, b.Valid) (ok : batch L 3000000000 100000 bs = true) :
    ∀ X : ℕ, 100000 ≤ X → X ≤ 3000000000 → Even X →
      (1/3 : ℝ) * X ≤ total X (short X) :=
  fun _ hl hu he => batch_sound hs ok hl hu he

end CentralRamp.Block

end

section

/-!
Connect the signed block check to the Kernel2 packed histograms. Both
windows may use the same global cuts, including multiple bins on either
outer margin. Eleven bits per odd d suffice through K = 1442.
-/

open Finset

namespace CentralRamp.Block
open CentralRamp.Dominance CentralRamp.Kernel2
noncomputable section

def dyadic (bits : ℕ) : Logs := ⟨liteLo bits, liteHi bits, fun h => lite_bounds bits h⟩

def indexAt (code d : ℕ) : ℕ := (code >>> (11 * (d/2))) &&& 2047

structure Packed where
  A : ℕ
  B : ℕ
  K : ℕ
  inner : List ℕ
  outer : List ℕ
  code : ℕ
  bits : ℕ := 12

namespace Packed

def ofBox (C : Box) (K code : ℕ) : Packed :=
  ⟨C.A, C.B, K, C.inside.widths, C.outside.widths, code, C.b⟩

def windowAt (G : Shared) (u : ℕ) (widths : List ℕ) : BinWindow :=
  ⟨G.bits >>> (u-G.start), u, widths⟩

def inside (b : Packed) (G : Shared) := windowAt G (left b.B) b.inner
def outside (b : Packed) (G : Shared) := windowAt G (left b.A) b.outer

def extrema (b : Packed) (G : Shared) : Extrema where
  lower d := (b.inside G).minWeight b.bits 6 d (indexAt b.code d)
  upper d := (b.outside G).maxWeight b.bits 6 d (indexAt b.code d)

def layout (b : Packed) (G : Shared) : Prop :=
  G.start ≤ left b.A ∧ right b.B ≤ G.start + G.width ∧
  left b.B + b.inner.sum = right b.A ∧ left b.A + b.outer.sum = right b.B ∧
  safeWidth b.bits 6 (left b.B) b.inner ∧ safeWidth b.bits 6 (left b.A) b.outer

instance (b : Packed) (G : Shared) : Decidable (b.layout G) := by
  unfold layout
  infer_instance

def lane (b : Packed) (G : Shared) (d : ℕ) : Prop :=
  (positiveMask.testBit d = true → d^3 ≤ b.A →
    certMin 6 d ((b.inside G).lowWord b.bits 6 d) (indexAt b.code d)) ∧
  (negativeMask.testBit d = true →
    certMax 6 d ((b.outside G).highWord b.bits 6 d) (indexAt b.code d))

instance (b : Packed) (G : Shared) (d : ℕ) : Decidable (b.lane G d) := by
  unfold lane
  infer_instance

def accepts (b : Packed) (G : Shared) : Prop :=
  b.layout G ∧ (∀ d < b.K+1, b.lane G d) ∧
  check (dyadic b.bits) b.A b.B b.K (b.extrema G) = true

instance (b : Packed) (G : Shared) : Decidable (b.accepts G) := by
  unfold accepts
  infer_instance

private theorem ready {G : Shared} (hg : G.Valid) {u bits : ℕ} {ws : List ℕ}
    (hl : G.start ≤ u) (hr : u + ws.sum ≤ G.start + G.width)
    (hs : safeWidth bits 6 u ws) : (windowAt G u ws).Ready bits 6 := by
  refine ⟨?_,hs⟩
  have h := Represents.slice hg (u-G.start) ws.sum (by omega)
  rw [Nat.add_sub_of_le hl] at h
  exact h

theorem valid {b : Packed} {G : Shared} (hg : G.Valid) (ok : b.accepts G) :
    (b.extrema G).Valid b.A b.B b.K := by
  obtain ⟨⟨hs,ht,hi,ho,hsi,hso⟩,lanes,test⟩ := ok
  rw [check, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨ha,hab,hk,hb,_⟩ := test.1
  have hl : left b.A ≤ left b.B := by unfold left; omega
  have hr : right b.A ≤ right b.B := by unfold right; omega
  have ir : (b.inside G).Ready b.bits 6 :=
    ready hg (hs.trans hl) (hi.le.trans (hr.trans ht)) hsi
  have or' : (b.outside G).Ready b.bits 6 := ready hg hs (ho.le.trans ht) hso
  refine valid_of_mass ha hi.le ho.ge ?_ ?_
  · intro d hd hc a _ hu
    obtain ⟨hdK,hbit⟩ := (pos_mem hk hb d).mp hd
    have hod : Odd d := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact ((mask_spec (d := d) (by omega)).1.mp hbit).1
    exact BinWindow.lower ir hod ((lanes d (by omega)).1 hbit hc) hu
  · intro d hd a _ hu
    obtain ⟨hdK,hbit⟩ := (neg_mem hk hb d).mp hd
    have hod : Odd d := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact ((mask_spec (d := d) (by omega)).2.1.mp hbit).1
    exact BinWindow.upper or' hod ((lanes d (by omega)).2 hbit) hu

theorem sound {b : Packed} {G : Shared} (hg : G.Valid) (ok : b.accepts G) :
    ∀ X ∈ Icc b.A b.B, Even X → (1/3 : ℝ) * X ≤ total X (short X) :=
  check_sound (valid hg ok) ok.2.2

end Packed
end
end CentralRamp.Block

end
