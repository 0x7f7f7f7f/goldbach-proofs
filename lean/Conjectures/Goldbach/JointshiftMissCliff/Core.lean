import Mathlib
import Conjectures.Goldbach.JointshiftMissCliff.Limit

import Conjectures.Goldbach.RoughShiftCertificate.Energy

namespace JCliff304
open scoped Classical
noncomputable section

def Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n

def miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q

def Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2

def B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime

def b (n : ℕ) := ((B n).card:ℝ) / Y n

def F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)

def ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n

def cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2

def H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊

def W (n : ℕ) := Finset.Icc 1 (H n)

def central (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3*x ∧ 3*x < 2*n ∧ (n-x).Prime

def good (n : ℕ) := cheap n (6352452/1000000) ∧ 999/3000 * Y n ≤ ((central n).card:ℝ)


theorem lower (sieve : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let L := Real.log (N:ℝ)
    let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ) * z ≤ (N:ℝ))
    let G := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ)
    0 < Y ∧ ∀ c : ℝ, 0 ≤ c →
      ((3266958/1000000 - ε)*Y - G)*L ≤
        (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) *
            ((if (N-n).Prime then (1:ℝ) else 0)-c)) +
        (1+ε)*c*(N:ℝ)*(∑ d ∈ D, 1/(d:ℝ)))) (ε : ℝ) (he : 0 < ε) : Ev fun n => miss n → 0 < Y n ∧ 3266958/1000000 - ε ≤ b n := by
  obtain ⟨M,hM,h⟩ := sieve ε he
  refine ⟨M,hM,?_⟩
  intro N hN hev hm
  have h4 := hM.trans hN
  let L := Real.log (N:ℝ)
  let R := (Finset.Ico 2 N).filter (fun u : ℕ => ∀ p : ℕ, p ∈ u.primeFactors → (N:ℝ)^(50/309:ℝ) ≤ (p:ℝ))
  have hz : (Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hpr,hp',hq⟩ := Finset.mem_filter.mp hp
    exact hm ⟨p,N-p,hp',hq,(Nat.add_sub_of_le (Finset.mem_range.mp hpr).le).symm⟩
  have hy : 0 < Y N := (h N hN hev).1
  have hl := (h N hN hev).2 0 le_rfl
  simp only [hz, Finset.card_empty, Nat.cast_zero, sub_zero, mul_zero, zero_mul, add_zero] at hl
  refine ⟨hy, (le_div_iff₀ hy).mpr ?_⟩
  have hr (u : ℕ) (hu : u ∈ R) : 2 ≤ u ∧ u < N :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
  have lp : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  apply le_of_mul_le_mul_right _ lp
  apply hl.trans
  have hB : B N = R.filter (fun n => ¬ n.Prime ∧ (N-n).Prime) := by
    ext u
    simp only [B, R, Finset.mem_filter, and_assoc]
  rw [hB]
  -- Termwise estimate from RoughShiftCertificate
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter (fun u : ℕ => ¬ u.Prime ∧ (N-u).Prime)]
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases hp : u.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  by_cases hq : (N-u).Prime
  · simp only [hp, hq, not_false_eq_true, and_self, if_true, mul_one]
    have hh := hr u hu
    exact (sub_le_self (Real.log u) (ArithmeticFunction.vonMangoldt_nonneg (n := u))).trans
      (Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast hh.2.le))
  · simp [hq]


lemma excess (n x t f : ℝ) (hn : 0 < n) (hx : 10*n ≤ x)
    (ht : 259/100*x ≤ t) (hf : n*f ≤ 6352452/1000000*x^2)
    (he : t^2 ≤ 101/100*n*(f+t)) : False := by
  have xp : 0 < x := by linarith
  have tp : 0 < t := by linarith
  have u := mul_le_mul_of_nonneg_right hx tp.le
  have v := mul_le_mul_of_nonneg_right ht xp.le
  have w := mul_le_mul_of_nonneg_right ht tp.le
  nlinarith only [he,hf,u,v,w,sq_pos_of_pos xp]

lemma upper (n : ℕ) (hn : 4 ≤ n) (hg : cheap n (6352452/1000000)) : b n < 259/100 := by
  obtain ⟨A, ⟨ha, hw⟩, hf⟩ := hg
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy : 0 < Y n := by
    by_contra! hy
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg A.card) hy
    linarith only [this, hw, hn']
  have hb (u : ℕ) (hu : u ∈ B n) : u < n :=
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
  by_contra! hbad
  have ht := (le_div_iff₀ hy).mp hbad
  apply excess n ((A.card : ℝ)*Y n) ((A.card:ℝ)*(B n).card) (F n A)
    hn' hw _ hf (RoughCertificate.energy n (B n) A hb ha)
  rw [← mul_assoc, mul_comm (259/100:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

lemma exceptional (exc : (by
  classical
  exact
    let Good : ℕ → Prop := fun N =>
      let L := Real.log (N:ℝ)
      let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
        1-1/((p.1:ℝ)-1)^2 else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
        (N:ℝ)/L^2
      let z := (N:ℝ) ^ (50/309:ℝ)
      let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
      let B := R.filter (fun n => ¬ n.Prime ∧ (N-n).Prime)
      let F := fun (A : Finset ℕ) =>
        ∑ a ∈ A, ∑ b ∈ A.erase a,
          (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
      ∃ A : Finset ℕ, (∀ a ∈ A, 100 * a ≤ N) ∧
        10 * (N:ℝ) ≤ (A.card:ℝ) * Y ∧
        (N:ℝ) * F A ≤ (6352452/1000000:ℝ) * ((A.card:ℝ) * Y)^2
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 4 X).filter (fun N => Even N ∧ ¬ Good N)).card:ℝ) ≤
        C * (X:ℝ)^(1/3 + ε))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 4 X).filter (fun n => Even n ∧ ¬ cheap n (6352452/1000000))).card:ℝ) ≤
        C * (X:ℝ)^(7/20:ℝ) := by
  obtain ⟨C,hc,h⟩ := exc (1/60) (by norm_num)
  refine ⟨C,hc,fun X hx => ?_⟩
  rw [show (7/20 : ℝ) = 1/3 + 1/60 by norm_num]
  apply le_trans _ (h X hx)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn,he,hbad⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hn,he,?_⟩
  rintro ⟨A,ha,hw,hf⟩
  apply hbad
  refine ⟨A,⟨ha,hw⟩,?_⟩
  unfold F B
  simp only [Finset.filter_filter] at hf
  exact hf

lemma Hle (n : ℕ) (hn : 1 ≤ n) : H n ≤ n := by
  apply Nat.floor_le_of_le
  exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)

end
end JCliff304
open JCliff304 Filter
open scoped Classical

theorem complete304 (sieve : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let L := Real.log (N:ℝ)
    let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ) * z ≤ (N:ℝ))
    let G := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card:ℝ)
    0 < Y ∧ ∀ c : ℝ, 0 ≤ c →
      ((3266958/1000000 - ε)*Y - G)*L ≤
        (∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) *
            ((if (N-n).Prime then (1:ℝ) else 0)-c)) +
        (1+ε)*c*(N:ℝ)*(∑ d ∈ D, 1/(d:ℝ)))) (exc : (by
  classical
  exact
    let Good : ℕ → Prop := fun N =>
      let L := Real.log (N:ℝ)
      let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
        1-1/((p.1:ℝ)-1)^2 else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
        (N:ℝ)/L^2
      let z := (N:ℝ) ^ (50/309:ℝ)
      let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
      let B := R.filter (fun n => ¬ n.Prime ∧ (N-n).Prime)
      let F := fun (A : Finset ℕ) =>
        ∑ a ∈ A, ∑ b ∈ A.erase a,
          (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
      ∃ A : Finset ℕ, (∀ a ∈ A, 100 * a ≤ N) ∧
        10 * (N:ℝ) ≤ (A.card:ℝ) * Y ∧
        (N:ℝ) * F A ≤ (6352452/1000000:ℝ) * ((A.card:ℝ) * Y)^2
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 4 X).filter (fun N => Even N ∧ ¬ Good N)).card:ℝ) ≤
        C * (X:ℝ)^(1/3 + ε))) : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let H (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
  let W (n : ℕ) := Finset.Icc 1 (H n)
  let stable (n : ℕ) := (W n).filter fun h => b n ≤ b (n+2*h) + 67/100
  let spread (n : ℕ) := (H n:ℝ) ≤ ((stable n).card:ℝ)*Real.log n
  exact Ev fun n => miss n → ((stable n).card:ℝ) * (Real.log n)^2 ≤ (H n:ℝ)) := by
  intro Ev miss Y B b H W stable spread
  obtain ⟨M,hM,hb⟩ := lower sieve (1/1000) (by norm_num)
  obtain ⟨C,hc,hE⟩ := exceptional exc
  obtain ⟨K,hK⟩ := eventually_atTop.mp (shiftLog304 C hc)
  refine ⟨max M K, hM.trans (le_max_left _ _), ?_⟩
  intro n hn hev hm
  have h4 : 4 ≤ n := by omega
  have hl : 3266958/1000000 - 1/1000 ≤ b n := (hb n (by omega) hev hm).2
  let U := (Finset.Icc 4 (3*n)).filter fun u => Even u ∧ ¬ cheap u (6352452/1000000)
  have hcard : (stable n).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun h => n+2*h)
    · intro h hh
      obtain ⟨hw,hs⟩ := Finset.mem_filter.mp hh
      have hhn : h ≤ n := (Finset.mem_Icc.mp hw).2.trans (Hle n (by omega))
      change n + 2*h ∈ U
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        hev.add (even_two_mul h), ?_⟩
      intro hu
      have hu' : b (n+2*h) < 259/100 := upper _ (by omega) hu
      linarith only [hl, hs, hu']
    · intro i _ j _ hij
      dsimp at hij
      omega
  have he : ((stable n).card:ℝ) ≤ C * ((3*(n:ℝ))^(7/20:ℝ)) := by
    apply (Nat.cast_le.mpr hcard : ((stable n).card:ℝ) ≤ (U.card:ℝ)).trans
    simpa only [U,Nat.cast_mul,Nat.cast_ofNat] using hE (3*n) (by omega)
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (hK n (by omega))