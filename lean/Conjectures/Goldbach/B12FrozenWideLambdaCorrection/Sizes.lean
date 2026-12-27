import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Defs

open Finset Filter Topology
noncomputable section
namespace FWL

namespace Elementary
/- Divisor and gcd estimates adapted from B12SecondaryVaughanMixed
(CornerFour), including divisor estimates based on BlueType2B2B3RootStep.
Apache-2.0. -/
def harmonicBox (M : ℕ) : ℝ := ∑ d ∈ Icc 1 M,(d:ℝ)⁻¹
def invHit (q u : ℕ) : ℝ := if q∣u then (u:ℝ)⁻¹ else 0

theorem invHit_nonneg (q u : ℕ) : 0≤ invHit q u := by unfold invHit; split_ifs <;> positivity
theorem harmonicBox_nonneg (M : ℕ) : 0≤harmonicBox M := sum_nonneg fun _ _ => by positivity

theorem hitHarmonic (M q : ℕ) (hq : 0<q) :
    (∑ u ∈ Icc 1 M,invHit q u) ≤ (q:ℝ)⁻¹*harmonicBox M := by
  let S := Icc 1 (M/q)
  have hs : (Icc 1 M).filter (q∣·) = S.image (fun k => q*k) := by
    ext u
    constructor
    · intro h
      obtain ⟨huk,huq⟩ := mem_filter.mp h
      obtain ⟨k,rfl⟩ := huq
      obtain ⟨h1,h2⟩ := mem_Icc.mp huk
      exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨by cases k <;> simp_all,
        (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using h2)⟩,rfl⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq hk1,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hq).mp hk2⟩,dvd_mul_right _ _⟩
  unfold invHit
  rw [←sum_filter,hs,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h)]
  simp only [Nat.cast_mul,mul_inv,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _)) (fun _ _ _ => by positivity)

theorem gcdHarmonic (M n : ℕ) (hn : 0<n) :
    (∑ q ∈ Icc 1 M, (q.gcd n:ℝ)*(q:ℝ)⁻¹) ≤ n.divisors.card*harmonicBox M := by
  have hb (q : ℕ) (hq : 0<q) :
      (q.gcd n:ℝ)*(q:ℝ)⁻¹ ≤ ∑ d ∈ n.divisors,(d:ℝ)*invHit d q := by
    have hg : q.gcd n ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩
    have hsingle := single_le_sum (f:=fun d : ℕ => (d:ℝ)*invHit d q)
      (fun d hd => mul_nonneg (Nat.cast_nonneg _) (invHit_nonneg _ _)) hg
    simpa [invHit,Nat.gcd_dvd_left] using hsingle
  calc
    _ ≤ ∑ q ∈ Icc 1 M, ∑ d ∈ n.divisors,(d:ℝ)*invHit d q := sum_le_sum fun _ h => hb _ (mem_Icc.mp h).1
    _ = ∑ d ∈ n.divisors,(d:ℝ)*∑ q ∈ Icc 1 M,invHit d q := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ _ ∈ n.divisors,harmonicBox M := by
      apply sum_le_sum; intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdR : (d:ℝ)≠0 := by exact_mod_cast hd0.ne'
      calc
        _ ≤ (d:ℝ)*((d:ℝ)⁻¹*harmonicBox M) := mul_le_mul_of_nonneg_left (hitHarmonic M d hd0) (by positivity)
        _ = _ := by field_simp
    _ = _ := by simp
theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem totient_bound (q : ℕ) : q ≤ q.divisors.card * q.totient := by
  calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _ ∈ q.divisors, q.totient := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdv, hq⟩ := Nat.mem_divisors.mp hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)) (Nat.totient_dvd_of_dvd hdv)
    _ = _ := by simp

end Elementary

theorem tendsto_L : Tendsto L atTop atTop :=
  (tendsto_rpow_atTop (show (0:ℝ) < 1 / 100000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem div_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, (m.divisors.card : ℝ) ≤ L n := by
  obtain ⟨C,hC,h⟩ := Elementary.divisorPower 200000 (by decide)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (eventually_ge_atTop C)] with n hn
  intro m hm
  by_cases hm0 : 0 < m
  · have h0 : 0 ≤ L n := by unfold L; positivity
    apply le_of_pow_le_pow_left₀ (by decide : 200000 ≠ 0) h0
    have h1 := (h m hm0).trans (mul_le_mul hn (Nat.cast_le.mpr hm) (by positivity) (by positivity))
    apply h1.trans
    unfold L
    rw [← Real.rpow_mul_natCast (by positivity), show (1 / 100000 : ℝ) * ↑(200000 : ℕ) = 2 by norm_num,
      Real.rpow_two, sq]
  · have hmz : m = 0 := by omega
    simp only [hmz, Nat.divisors_zero, card_empty, Nat.cast_zero]
    unfold L; positivity

theorem log_eventually :
    ∀ᶠ n : ℕ in atTop, 1 + Real.log n ≤ L n := by
  have ht : Tendsto (fun n : ℕ => Real.log n / L n) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      (show (0 : ℝ) < 1 / 100000 by norm_num)).tendsto_div_nhds_zero
    simpa only [L, Real.rpow_one, Nat.cast_one, Function.comp_def] using
      hh.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 2),
    ht.eventually_lt_const (show (0:ℝ) < 1 / 2 by norm_num)] with n hn h
  have h0 : 0 < L n := by linarith
  have h1 := (div_lt_iff₀ h0).mp h
  linarith

def J (n : ℕ) := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊

structure Good (n : ℕ) : Prop where
  pos : 0 < n
  big : 100 ≤ L n
  log : 1 + Real.log n ≤ L n
  divs : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ L n

theorem good_eventually : ∀ᶠ n : ℕ in atTop, Good n := by
  filter_upwards [eventually_gt_atTop 0, tendsto_L.eventually (eventually_ge_atTop 100),
    log_eventually, div_eventually] with n hn hT hl hd
  exact ⟨hn,hT,hl,hd⟩

namespace Good
variable {n : ℕ} (h : Good n)
include h

theorem one : 1 ≤ L n := by linarith only [h.big]
theorem nonneg : 0 ≤ L n := zero_le_one.trans h.one
theorem real_one : 1 ≤ (n : ℝ) := by exact_mod_cast h.pos
theorem real_pos : 0 < (n : ℝ) := by exact_mod_cast h.pos
theorem m_one : 1 ≤ M n := Real.one_le_rpow h.real_one (by norm_num)
theorem m_pos : 0 < M n := zero_lt_one.trans_le h.m_one

theorem harmonic {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    Elementary.harmonicBox k ≤ L n := by
  have hh : Elementary.harmonicBox k ≤ 1 + Real.log (k : ℝ) := by
    simpa only [Elementary.harmonicBox, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using harmonic_le_one_add_log k
  exact hh.trans ((add_le_add_right (Real.log_le_log (by positivity) (Nat.cast_le.mpr hkn)) _).trans h.log)

theorem gcd_sum {k q : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hq : 0 < q) (hqn : q ≤ n) :
    ∑ a ∈ Icc 1 k, (a.gcd q : ℝ) / a ≤ L n ^ 2 := by
  simp only [div_eq_mul_inv, sq]
  exact (Elementary.gcdHarmonic k q hq).trans
    (mul_le_mul (h.divs q hqn) (h.harmonic hk hkn) (Elementary.harmonicBox_nonneg _) h.nonneg)

theorem phi {q : ℕ} (hq : 0 < q) (hqn : q ≤ n) :
    (q : ℝ) / q.totient ≤ L n := by
  refine (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq : 0 < (q.totient : ℝ))).mpr ?_
  exact (show (q : ℝ) ≤ q.divisors.card * (q.totient : ℝ) by
    exact_mod_cast Elementary.totient_bound q).trans
      (mul_le_mul_of_nonneg_right (h.divs q hqn) (by positivity))

theorem mang {k : ℕ} (hk : k ≤ n) : |Mang k| ≤ L n := by
  rw [Mang, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rcases eq_zero_or_pos k with rfl|hk0
  · simpa using h.nonneg
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr hk)).trans (by linarith only [h.log])

theorem wt_le {a : ℕ} (ha : a ≤ n) : |wt n a| ≤ L n := by
  unfold wt
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ a.divisors.filter (fun d => U n < d), (1 : ℝ) :=
      sum_le_sum fun d _ => by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (h.divs a ha)

theorem f_le (lo hi : ℕ) {m : ℕ} (hm : m ≤ n) : |f n lo hi m| ≤ L n ^ 3 := by
  have ht := h.nonneg
  let s := m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)
  unfold f
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, (L n)^2 := by
      refine sum_le_sum fun a ha => ?_
      have hd := (mem_filter.mp ha).1
      rw [abs_mul, sq]
      exact mul_le_mul (h.wt_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans hm))
        (h.mang ((Nat.div_le_self _ _).trans hm)) (abs_nonneg _) ht
    _ ≤ L n * (L n)^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans (h.divs m hm))
        (by positivity)
    _ = _ := by ring

end Good
end FWL
