import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section
open Finset ArithmeticFunction
noncomputable section
namespace RoughParity.BeforeSieve

def mu (q : ℕ) : ℝ := (moebius q : ℝ)

def half (q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, mu d * max (Real.log q - 2 * Real.log d) 0

private theorem swap_sign {q d : ℕ} (hm : moebius q = -1) (hd : d ∈ q.divisors) :
    mu (q / d) = -mu d := by
  have h : Squarefree q := moebius_ne_zero_iff_squarefree.mp (by rw [hm]; decide)
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hc := Nat.coprime_of_squarefree_mul (show Squarefree (d * (q / d)) by rwa [he])
  have hx := isMultiplicative_moebius.map_mul_of_coprime hc
  rw [he, hm] at hx
  unfold mu
  rcases moebius_eq_or d with h₁|h₁|h₁ <;>
    rcases moebius_eq_or (q/d) with h₂|h₂|h₂ <;>
    norm_num [h₁,h₂] at hx <;> norm_num [h₁,h₂]

theorem extract {q : ℕ} (hq : 1 < q) (hm : moebius q = -1) :
    half q = if q.Prime then Real.log q else 0 := by
  have hz : (∑ d ∈ q.divisors, mu d) = 0 := by
    unfold mu
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [hq.ne']
  have hv : (∑ d ∈ q.divisors, mu d * Real.log d) = -vonMangoldt q :=
    sum_moebius_mul_log_eq
  have hneg : half q =
      ∑ d ∈ q.divisors, -mu d * max (-(Real.log q - 2 * Real.log d)) 0 := by
    unfold half
    rw [← Nat.sum_div_divisors q (fun d => mu d * max (Real.log q - 2 * Real.log d) 0)]
    refine sum_congr rfl fun d hd => ?_
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [swap_sign hm hd, Nat.cast_div (Nat.mem_divisors.mp hd).1 hd',
        Real.log_div hq' hd', show Real.log q - 2 * (Real.log q - Real.log d) =
          -(Real.log q - 2 * Real.log d) by ring]
  have hid : half q + half q = (∑ d ∈ q.divisors, mu d) * Real.log q -
      2 * ∑ d ∈ q.divisors, mu d * Real.log d := by
    conv => lhs; rhs; rw [hneg]
    rw [half, ← sum_add_distrib, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rcases le_total 0 (Real.log q - 2 * Real.log d) with ht|ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
      ring
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
      ring
  rw [hz, hv] at hid
  have hhalf : half q = vonMangoldt q := by linarith only [hid]
  rw [hhalf]
  split
  · exact vonMangoldt_apply_prime ‹_›
  · apply vonMangoldt_eq_zero_iff.mpr
    intro hp
    have he := moebius_apply_isPrimePow_not_prime hp ‹¬q.Prime›
    rw [hm] at he
    contradiction

theorem triangle (x h : ℝ) (hh : 0 ≤ h) :
    max (-x) 0 - (2 * max (-x-h) 0 - max (-x-2*h) 0) =
      max (h - |x+h|) 0 := by
  rcases le_total 0 (x+h) with ha|ha
  · rw [abs_of_nonneg ha, max_eq_right (show -x-h ≤ 0 by linarith),
        max_eq_right (show -x-2*h ≤ 0 by linarith),
        show h - (x+h) = -x by ring]
    ring
  · rw [abs_of_nonpos ha, max_eq_left (show 0 ≤ -x by linarith),
        max_eq_left (show 0 ≤ -x-h by linarith)]
    rcases le_total 0 (x+2*h) with hb|hb
    · rw [max_eq_right (show -x-2*h ≤ 0 by linarith),
          max_eq_left (show 0 ≤ h - -(x+h) by linarith)]
      ring
    · rw [max_eq_left (show 0 ≤ -x-2*h by linarith),
          max_eq_right (show h - -(x+h) ≤ 0 by linarith)]
      ring

def raw (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p

def kept (N : ℕ) : Finset ℕ :=
  (raw N).filter fun p => N < (N-p).minFac^5

def pairs (N : ℕ) := (raw N).filter fun p => (N-p).Prime

def score (N : ℕ) : ℝ := ∑ p ∈ kept N, (liouville (N-p) : ℝ)

def total (N : ℕ) (g : ℕ → ℝ) : ℝ := ∑ p ∈ raw N, g (N-p)

def repeated (N q : ℕ) : ℝ :=
  if N < q.minFac^5 ∧ moebius q = 0 then 1 else 0

def cost (N : ℕ) (V : ℕ → ℝ) (q : ℕ) : ℝ :=
  if moebius q = -1 then |V q - half q / Real.log N| else 0

def majorizes (N : ℕ) (W : ℕ → ℝ) : Prop :=
  ∀ p ∈ raw N, (if N < (N-p).minFac^5 then (1 : ℝ) else 0) ≤ W (N-p)

def test (N : ℕ) (W V : ℕ → ℝ) : ℝ :=
  total N (fun q => mu q * (3 * W q + 7 * V q)) / 10

private theorem inside {N p : ℕ} (hN : 10 ≤ N) (hp : p ∈ raw N)
    (h : (N-p).Prime) : N < (N-p).minFac^5 := by
  obtain ⟨_,_,_,ht,hq⟩ := mem_filter.mp hp
  rw [h.minFac_eq]
  have h₄ : 4 ≤ N-p := by omega
  have h₃ : N < 3*(N-p) := by omega
  have h₂ : N < (N-p)^2 := by nlinarith only [h₃, h₄]
  exact h₂.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

private theorem sign_bounds {q : ℕ} (hq : 1 < q) :
    -1 ≤ (liouville q : ℝ) ∧ (liouville q : ℝ) ≤ 1 := by
  rw [liouville_apply (show q ≠ 0 by omega)]
  rcases Nat.even_or_odd (cardFactors q) with h|h
  · rw [h.neg_one_pow]; norm_num
  · rw [h.neg_one_pow]; norm_num

private theorem even_row {N q : ℕ} {w : ℝ} (hq : 1 < q)
    (hw : (if N < q.minFac^5 then (1 : ℝ) else 0) ≤ w) :
    (if N < q.minFac^5 then 1 + (liouville q : ℝ) else 0) ≤
      (1 + mu q)*w + repeated N q := by
  by_cases hz : moebius q = 0
  · have h := (sign_bounds hq).2
    by_cases ht : N < q.minFac^5 <;> simp [mu, repeated, hz, ht] at hw ⊢ <;> linarith
  · have hf := moebius_ne_zero_iff_squarefree.mp hz
    have he : mu q = (liouville q : ℝ) := by
      rw [mu, moebius_apply_of_squarefree hf, liouville_apply (show q ≠ 0 by omega)]
    have ha : 0 ≤ 1 + mu q := by rw [he]; linarith [(sign_bounds hq).1]
    have hb := mul_le_mul_of_nonneg_left hw ha
    by_cases ht : N < q.minFac^5 <;> simpa [repeated, hz, ht, he] using hb

private theorem odd_row {N q : ℕ} (V : ℕ → ℝ) (hq : 1 < q) (h : q < N) :
    (mu q ^ 2 - mu q)*V q ≤
      2*(if q.Prime then (1:ℝ) else 0) + 2*cost N V q := by
  rcases moebius_eq_or q with hm|hm|hm
  · norm_num [mu,hm,cost]
    split <;> norm_num
  · norm_num [mu,hm,cost]
    split <;> norm_num
  · have he : half q / Real.log N ≤ (if q.Prime then (1 : ℝ) else 0) := by
      rw [extract hq hm]
      split
      · have hn : (1:ℝ) < N := by exact_mod_cast hq.trans h
        exact (div_le_one (Real.log_pos hn)).mpr
          (Real.log_le_log (by positivity) (by exact_mod_cast h.le))
      · simp
    have hx := le_abs_self (V q - half q / Real.log N)
    simp only [mu, cost, hm, ite_true, Int.cast_neg, Int.cast_one]
    linarith only [he,hx]

theorem comparison {N : ℕ} {W : ℕ → ℝ} (V : ℕ → ℝ) (hw : majorizes N W) :
    7 * total N (fun q => mu q ^ 2 * V q) - 3 * total N W -
        14 * total N (cost N V) - 3 * total N (repeated N) - 10 * test N W V ≤
      14 * ((pairs N).card : ℝ) - 3 * (((kept N).card : ℝ) + score N) := by
  have he : ((kept N).card : ℝ) + score N =
      ∑ p ∈ raw N, if N < (N-p).minFac^5 then 1 + (liouville (N-p):ℝ) else 0 := by
    rw [← sum_filter]
    change _ = ∑ p ∈ kept N, (1 + (liouville (N-p):ℝ))
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have ht : 10 * test N W V = total N (fun q => mu q * (3 * W q + 7 * V q)) := by
    unfold test
    ring
  rw [ht, he, pairs, ← sum_boole]
  unfold total
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hpr,_,_,hq⟩ := mem_filter.mp hp
  have h := even_row hq (hw p hp)
  have hl := odd_row (N := N) V hq (by have := hpr.pos; omega)
  linarith only [h,hl]

theorem size_le {N : ℕ} {W : ℕ → ℝ} (hw : majorizes N W) :
    ((kept N).card:ℝ) ≤ total N W := by
  rw [kept, ← sum_boole]
  exact sum_le_sum hw

theorem pairs_le {N : ℕ} (hN : 10 ≤ N) :
    2 * ((pairs N).card : ℝ) ≤ ((kept N).card : ℝ) - score N := by
  have he : ((kept N).card : ℝ) - score N =
      ∑ p ∈ raw N, if N < (N-p).minFac^5 then 1 - (liouville (N-p):ℝ) else 0 := by
    rw [← sum_filter]
    change _ = ∑ p ∈ kept N, (1 - (liouville (N-p):ℝ))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [he, pairs, ← sum_boole, mul_sum]
  apply sum_le_sum
  intro p hp
  have hq := (mem_filter.mp hp).2.2.2.2
  by_cases h : (N-p).Prime
  · have hl : liouville (N-p) = -1 := by
      rw [← moebius_apply_prime h, moebius_apply_of_squarefree h.squarefree,
        liouville_apply h.ne_zero]
    rw [ite_eq_left (inside hN hp h), ite_eq_left h, hl]
    norm_num
  · have hx := (sign_bounds hq).2
    rw [ite_eq_right h, mul_zero]
    split <;> linarith

def column (N d : ℕ) : ℝ :=
  ∑ p ∈ raw N, if d ∣ N-p then mu (N-p) else 0

def readout (D : Finset ℕ) (a : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ D, if d ∣ q then a d else 0

theorem expand_test (N : ℕ) (D : Finset ℕ) (a b : ℕ → ℝ) :
    test N (readout D a) (readout D b) =
    ∑ d ∈ D, ((3 * a d + 7 * b d)/10) * column N d := by
  unfold test total readout column
  simp only [div_eq_mul_inv, mul_sum, ← sum_add_distrib, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun p _ => ?_
  by_cases h : d ∣ N-p <;> simp [h]
  ring

theorem test_bound (N : ℕ) (D : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ d ∈ D, |a d| ≤ 1) (hb : ∀ d ∈ D, |b d| ≤ 1) :
    test N (readout D a) (readout D b) ≤ ∑ d ∈ D, |column N d| := by
  rw [expand_test]
  refine sum_le_sum fun d hd => ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  have hc : |(3 * a d + 7 * b d)/10| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ha d hd)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hb d hd)
    rw [abs_le]
    constructor <;> linarith
  exact mul_le_of_le_one_left (abs_nonneg _) hc

def allowance (N : ℕ) (W V : ℕ → ℝ) : ℝ :=
  7 * total N (fun q => mu q ^ 2 * V q) - 3 * total N W -
    14 * total N (cost N V) - 3 * total N (repeated N)

theorem excess {N : ℕ} {W : ℕ → ℝ} (V : ℕ → ℝ) (hN : 10 ≤ N)
    (hw : majorizes N W) :
    allowance N W V / 10 + (score N - 2/5*((kept N).card:ℝ)) ≤ test N W V := by
  unfold allowance
  linarith only [comparison V hw,pairs_le hN]

theorem failure {N : ℕ} {W : ℕ → ℝ} (V : ℕ → ℝ) (hN : 10 ≤ N)
    (hw : majorizes N W) (h : 2/5*((kept N).card:ℝ) ≤ score N) :
    allowance N W V ≤ 10 * test N W V := by
  linarith only [excess V hN hw,h]

theorem gain {N : ℕ} {W V : ℕ → ℝ} {U δ : ℝ} (hN : 10 ≤ N)
    (hw : majorizes N W) (hd : 0 < δ)
    (hs : total N W ≤ 5 * U) (ha : (2-δ)*U ≤ allowance N W V)
    (ht : test N W V ≤ (1/5-δ/5)*U) :
    δ/14*U ≤ ((pairs N).card : ℝ) ∧
    score N ≤ (2/5-δ/50)*((kept N).card:ℝ) := by
  unfold allowance at ha
  have hg : δ*U ≤ 14 * ((pairs N).card:ℝ) - 3 * (((kept N).card:ℝ) + score N) := by
    linarith only [comparison V hw,ha,ht]
  constructor
  · have hh : ∑ _p ∈ kept N, (-1:ℝ) ≤ score N := by
      apply sum_le_sum
      intro p hp
      exact (sign_bounds (mem_filter.mp (mem_filter.mp hp).1).2.2.2.2).1
    rw [sum_const,nsmul_eq_mul] at hh
    linarith only [hg,hh]
  · have hb := mul_le_mul_of_nonneg_left ((size_le hw).trans hs) hd.le
    linarith only [hg,hb,pairs_le hN]

theorem original_from_test (W V : ℕ → ℕ → ℝ) (U : ℕ → ℝ) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (ha : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n →
      majorizes n (W n) ∧ total n (W n) ≤ 5 * U n ∧
      (2-δ)*U n ≤ allowance n (W n) (V n))
    (ht : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n → test n (W n) (V n) ≤ (1/5-δ/5)*U n) :
    let C := fun N : ℕ => (Finset.range N).filter (fun p =>
      Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    ∃ η : ℝ, 0 < η ∧ η < 2/5 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (C N).sum (fun p => (ArithmeticFunction.liouville (N-p):ℝ)) ≤
        (2/5-η)*((C N).card:ℝ) := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨m,hm⟩ := ht
  intro C
  refine ⟨δ/50,by linarith,by linarith,max 10 (max l m),?_⟩
  intro n hn he
  obtain ⟨hw,hb,hc⟩ := hl n (by omega) he
  have heq : C n = kept n := by
    ext p
    simp only [C,kept,raw,mem_filter,and_assoc]
  rw [heq]
  exact (gain (by omega) hw hd hb hc (hm n (by omega) he)).2

theorem balanced_change {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {a : ℝ}
    (hw : ∑ i ∈ s, w i = (s.card : ℝ))
    (hu : ∀ i ∈ s, w i ≤ 1 + a) (hf : ∀ i ∈ s, -1 ≤ f i) :
    ∑ i ∈ s, w i * f i ≤ (∑ i ∈ s, f i) + a * ((s.card : ℝ) + ∑ i ∈ s, f i) := by
  have hh : ∑ i ∈ s, (w i + w i * f i) ≤ ∑ i ∈ s, (1+a) * (1+f i) := by
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_right (hu i hi) (show 0 ≤ 1 + f i by linarith [hf i hi])
    linarith only [h]
  rw [sum_add_distrib, hw, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  linarith only [hh]

theorem perturbation_window {s j k : ℝ} (hs : 0 < s)
    (hl : -(175/100000)*s ≤ j) (hu : j ≤ -(17493/10000000)*s)
    (hk : 99198/100000*s ≤ k) :
    j + 40245/100000 * (s+j) < 399997/1000000*s ∧
    400005/1000000*s < (1-40429/100000)*j + 40429/100000*k := by
  constructor <;> linarith only [hs,hl,hu,hk]

theorem joint_lower {S J G F T K E : ℝ}
    (hc : F - 10*T ≤ 14*G - 3*(S+J)) (hk : -E ≤ K+J) :
    F + 3*(S-E) - (10*T+3*K) ≤ 14*G := by
  linarith only [hc,hk]

theorem joint_gain {N : ℕ} {W V : ℕ → ℝ} {U K E M : ℝ}
    (hw : majorizes N W)
    (hs : 16218/10000*U ≤ ((kept N).card:ℝ)) (he : E ≤ 6016/10000*U)
    (hf : 199/100*U ≤ allowance N W V)
    (hk : -E ≤ K + score N ∧ K + score N ≤ E)
    (hm : 2*M = ((kept N).card:ℝ) + E + K)
    (h49 : 49/100*(((kept N).card:ℝ) + E) ≤ M)
    (ht : 10*test N W V + 3*K ≤ 5*U) :
    score N ≤ 399/1000*((kept N).card:ℝ) ∧
    U/280 ≤ ((pairs N).card:ℝ) := by
  have hu := show 0 ≤ U by linarith only [hk.1,hk.2,he]
  have hb := joint_lower (comparison V hw) hk.1
  unfold allowance at hf
  constructor
  · linarith only [hm,h49,hk.2,he,hs,hu]
  · linarith only [hb,hf,hs,he,ht,hu]

end RoughParity.BeforeSieve
end
end

theorem Conjectures.Goldbach.BeforeSieveMobiusTest :
  (by
  classical
  exact ∀ (N : ℕ) (W V : ℕ → ℝ), 10 ≤ N →
    let A := (Finset.range N).filter fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p
    let S := A.filter fun p => N < (N-p).minFac^5
    let P := A.filter fun p => (N-p).Prime
    let J := ∑ p ∈ S, (ArithmeticFunction.liouville (N-p) : ℝ)
    let μ := fun q : ℕ => (ArithmeticFunction.moebius q : ℝ)
    let H := fun q : ℕ => ∑ d ∈ q.divisors, μ d * max (Real.log q - 2 * Real.log d) 0
    let M := fun f : ℕ → ℝ => ∑ p ∈ A, f (N-p)
    let T := M (fun q => μ q * (3 * W q + 7 * V q)) / 10
    let C := 7 * M (fun q => μ q ^ 2 * V q) - 3 * M W -
      14 * M (fun q => if ArithmeticFunction.moebius q = -1 then |V q - H q / Real.log N| else 0) -
      3 * M (fun q => if N < q.minFac^5 ∧ ArithmeticFunction.moebius q = 0 then 1 else 0)
    (∀ p ∈ A, (if N < (N-p).minFac^5 then (1 : ℝ) else 0) ≤ W (N-p)) →
    C/10 + (J - 2/5*(S.card : ℝ)) ≤ T ∧
    ∀ U δ : ℝ, 0 < δ → M W ≤ 5*U → (2-δ)*U ≤ C → T ≤ (1/5-δ/5)*U →
       δ/14*U ≤ (P.card : ℝ) ∧ J ≤ (2/5-δ/50)*(S.card : ℝ)) := by
  classical
  intro N W V hn A S P J μ H M T C hw
  refine ⟨RoughParity.BeforeSieve.excess (W:=W) V hn hw, ?_⟩
  intro U δ hd hs hc ht
  exact RoughParity.BeforeSieve.gain (W:=W) (V:=V) (U:=U) (δ:=δ) hn hw hd hs hc ht
