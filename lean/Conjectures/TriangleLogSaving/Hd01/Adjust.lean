import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Hd01.PrimeBands
import Conjectures.TriangleLogSaving.Hd01.Admissible
import Conjectures.TriangleLogSaving.Hd01.Detectors

-- CubeDiv
section
open Finset

noncomputable section
namespace HD01

def wt (n A : ℕ) : ℝ := -(∑ d ∈ (Finset.Icc 1 A).filter (fun d => d ∣ A ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))

namespace Cube

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Remove a prime above the cutoff before inspecting the remaining divisors. -/
theorem weight_filter {n A C P : ℕ} (hA : A = C*P) (hC : 0 < C)
    (hP : P.Prime) (hp : n < P^16) :
    wt n A = -(∑ d ∈ C.divisors.filter (fun d => d^16 ≤ n), (μ d : ℝ)) := by
  have hA' : 0 < A := hA.symm ▸ Nat.mul_pos hC hP.pos
  have he : (Icc 1 A).filter (fun d => d ∣ A ∧ d^16 ≤ n) =
      C.divisors.filter (fun d => d^16 ≤ n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hI,hdiv,hx16⟩ := mem_filter.mp hx
      have hn : ¬ P ∣ x := by
        intro hd
        exact hp.not_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd (mem_Icc.mp hI).1 hd) 16).trans hx16)
      rw [hA] at hdiv
      have hc := (hP.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hdiv
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hc,hC.ne'⟩, hx16⟩
    · intro hx
      obtain ⟨hI,hx16⟩ := mem_filter.mp hx
      have hdiv : x ∣ A := by rw [hA]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hI) P
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hI,
        Nat.le_of_dvd hA' hdiv⟩, hdiv, hx16⟩
  rw [wt, he]

theorem mu_zero {C : ℕ} (hC : C ≠ 1) :
    (∑ d ∈ C.divisors, (μ d : ℝ)) = 0 := by
  have he : (∑ d ∈ C.divisors, μ d) = 0 := by
    rw [← coe_mul_zeta_apply (f := moebius), moebius_mul_coe_zeta, one_apply_ne hC]
  exact_mod_cast he

theorem divisible_part {C t : ℕ} (hC : 0 < C) (ht : 0 < t) :
    (t*C).divisors.filter (fun d => t ∣ d) = C.divisors.image (fun x => t*x) := by
  have hn := (Nat.mul_pos ht hC).ne'
  ext x
  constructor
  · intro hx
    obtain ⟨hmem, y, rfl⟩ := mem_filter.mp hx
    have hey : y ∣ C := (Nat.mul_dvd_mul_iff_left ht).mp (Nat.dvd_of_mem_divisors hmem)
    exact mem_image.mpr ⟨y, Nat.mem_divisors.mpr ⟨hey,hC.ne'⟩, rfl⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left t (Nat.dvd_of_mem_divisors hy),hn⟩,dvd_mul_right t y⟩

/-- Both the whole divisor sum and the sum over complete multiples vanish. -/
theorem mu_omitting {C t : ℕ} (hC : 1 < C) (ht : 0 < t) (hcop : t.Coprime C) :
    (∑ d ∈ (t*C).divisors.filter (fun d => ¬ t ∣ d), (μ d : ℝ)) = 0 := by
  have h0 : 0 < C := by omega
  have h1 : 1 < t*C := lt_of_lt_of_le hC (Nat.le_mul_of_pos_left C ht)
  have he : (∑ d ∈ (t*C).divisors.filter (fun d => t ∣ d), (μ d : ℝ)) = 0 := by
    rw [divisible_part h0 ht, sum_image]
    · calc
        _ = (μ t : ℝ) * ∑ x ∈ C.divisors, (μ x : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl ?_
          intro x hx
          have hc := hcop.of_dvd_right (Nat.dvd_of_mem_divisors hx)
          rw [isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
        _ = 0 := by rw [mu_zero hC.ne', mul_zero]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht h
  have hs := sum_filter_add_sum_filter_not (t*C).divisors (fun d => t ∣ d)
    (fun d => (μ d : ℝ))
  rw [he, zero_add, mu_zero h1.ne'] at hs
  exact hs

end Cube
end HD01
end
end

-- SWStretch
section
namespace HD01.SW

def Aligned (b d N : ℕ) : Prop :=
  (b*d)^16 ≤ 20^16*N ∧ 20^16*N ≤ ((b+1)*d)^16

def Adjust (R b d n L : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ (4*R)^2 →
    ∃ m : ℕ, m.Prime ∧ 4*R < m ∧ m*r ≤ L ∧ Aligned b d (m*r*n)

private theorem step_bound {b K d : ℕ} (hb : b ≤ K) (hk : 0 < K) :
    (1+1/(K:ℝ))*((b*d:ℕ):ℝ)^16 ≤ (((b+1)*d:ℕ):ℝ)^16 := by
  have hk' : 0 < (K:ℝ) := by positivity
  have hh : 1/(K:ℝ)*b ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hk', mul_one]
    exact_mod_cast hb
  have hl : (1+1/(K:ℝ))*b ≤ (b:ℝ)+1 := by linarith
  push_cast
  calc
    _ = ((1+1/(K:ℝ))*b*d) * ((b:ℝ)*d)^15 := by ring
    _ ≤ (((b:ℝ)+1)*d) * (((b:ℝ)+1)*d)^15 := mul_le_mul
      (mul_le_mul_of_nonneg_right hl (by positivity))
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : (b:ℝ) ≤ b+1) (by positivity)) _)
      (by positivity) (by positivity)
    _ = _ := by ring

private theorem obtain_prime {K N b d W : ℕ} (hk : 0 < K) (hb : b ≤ K)
    (hW : 0 < W) (hz : N*W ≤ (b*d)^16)
    (hN : ∀ x : ℝ, N ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p:ℝ) ≤ (1+1/(K:ℝ))*x) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (b*d)^16 ≤ p*W ∧ p*W ≤ ((b+1)*d)^16 := by
  let x := ((b*d:ℕ):ℝ)^16/W
  have hw : 0 < (W:ℝ) := by positivity
  have hx : (N:ℝ) ≤ x := by
    unfold x
    rw [le_div_iff₀ hw]
    exact_mod_cast hz
  obtain ⟨p,hp,pl,pu⟩ := hN x hx
  refine ⟨p,hp,by exact_mod_cast hx.trans_lt pl,?_,?_⟩
  · have h := (div_lt_iff₀ hw).mp pl
    exact_mod_cast h.le
  · have h := mul_le_mul_of_nonneg_right pu hw.le
    unfold x at h
    rw [mul_assoc,div_mul_cancel₀ _ hw.ne'] at h
    exact_mod_cast h.trans (step_bound hb hk)

theorem adjust_exists {R : ℕ} (hr : 5 ≤ R) :
    ∃ A : ℕ, ∀ B : ℕ, ∃ L : ℕ, ∀ b d n : ℕ, 24*R ≤ b → b+1 ≤ 25*R →
      1 ≤ n → A*n ≤ d^16 → d^16 ≤ B*n → Adjust R b d n L := by
  have hR : 0 < R := by omega
  let K := 25*R
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨M,hM⟩ := prime_window (1/(K:ℝ)) (by positivity)
  let N := M+4*R
  let A := N*(20^16*(4*R)^2)
  refine ⟨A,fun B => ⟨K^16*B,fun b d n hb hu hn hl hh r hr' hr'' => ?_⟩⟩
  have hN (x : ℝ) (hx : N ≤ x) := hM x (le_trans
    (show (M:ℝ) ≤ N by exact_mod_cast (show M ≤ N by unfold N; omega)) hx)
  have hb' : 1 ≤ b := by omega
  let W := 20^16*r*n
  have hw : 0 < W := by unfold W; positivity
  have hz : N*W ≤ (b*d)^16 := by
    calc
      N*W = N*(20^16*r)*n := by unfold W; ac_rfl
      _ ≤ A*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr''))
      _ ≤ d^16 := hl
      _ ≤ (b*d)^16 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hb') _
  have hbk : b+1 ≤ K := hu
  obtain ⟨m,hm,hmN,ml,mu⟩ := obtain_prime hk (Nat.le_of_succ_le hbk) hw hz hN
  have hmR : 4*R < m := by unfold N at hmN; omega
  have eq : m*W = 20^16*(m*r*n) := by
    unfold W
    ac_rfl
  rw [eq] at ml mu
  refine ⟨m,hm,hmR,?_,ml,mu⟩
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 20^16*(m*r*n) := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ ((b+1)*d)^16 := mu
    _ = (b+1)^16*d^16 := mul_pow _ _ _
    _ ≤ K^16*(B*n) := Nat.mul_le_mul (Nat.pow_le_pow_left hbk 16) hh
    _ = K^16*B*n := (mul_assoc _ _ _).symm

end HD01.SW
end

-- SWAlign
section
open Finset

namespace HD01.SW

theorem aligned_iff {b d t N : ℕ} (ha : Aligned b d N) (hs : Stable b d t) (j : ℕ) :
    (j*t)^16 ≤ N ↔ 20*(j*t) ≤ b*d := by
  constructor
  · intro h
    apply hs
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow 20]
    exact (Nat.mul_le_mul_left _ h).trans ha.2
  · intro h
    have h1 := (Nat.pow_le_pow_left h 16).trans ha.1
    rw [mul_pow 20] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by decide)

theorem f_aligned {b d C t N : ℕ} (ha : Aligned b d N) (hs : Stable b d t) :
    f N C t = (cut b d C t : ℝ) := by
  unfold f cut
  have h : C.divisors.filter (fun j => (j*t)^16 ≤ N) =
      C.divisors.filter (fun j => 20*(j*t) ≤ b*d) := by
    ext j
    simp only [mem_filter, aligned_iff ha hs]
  rw [h, Int.cast_sum]

theorem f_corrected {R b d r m n C t : ℕ}
    (hu : b+1 ≤ 25*R) (hr : 1 ≤ r) (hC : 0 < C) (ht : d < 2*t)
    (hm : m.Prime) (hm' : 4*R < m) (ha : Aligned b d (m*r*n)) (hs : Stable b d t) :
    f (m*r*n) (m*r*C) t = (cut b d (r*C) t : ℝ) := by
  rw [f_aligned ha hs, Nat.mul_assoc m r C, cut_large (Nat.mul_pos hr hC) ht hu hm hm']

end HD01.SW
end

-- SWJump
section
namespace HD01.SW

def gap (b d C t t' : ℕ) : ℤ := cut b d C t - cut b d C t'

def jump (b d p t t' : ℕ) : ℤ := bit b d p t - bit b d p t'

theorem jump_nonneg (b d p : ℕ) {t t' : ℕ} (htt : t < t') :
    0 ≤ jump b d p t t' := by
  have h := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left p htt.le)
  unfold jump bit
  split_ifs <;> omega

theorem Window.jump_eq {R b d t t' p : ℕ} (h : Window R b d t t' p) :
    jump b d p t t' = 1 := by
  simp [jump,bit,h.first,h.last.not_ge]

theorem gap_mul {b d C t t' p : ℕ} (hC : 0 < C) (ht : d < 2*t) (htt : t < t')
    (hp : p.Prime) (hb : b < 20*p) (hne : ¬ p ∣ C) :
    gap b d (p*C) t t' = gap b d C t t' - jump b d p t t' := by
  rw [gap,cut_mul hC ht hp hb (fun _ => hne),
    cut_mul hC (show d < 2*t' by omega) hp hb (fun _ => hne),gap,jump]
  omega

theorem gap_mul_pair {b d C t t' p q : ℕ}
    (hC : 0 < C) (ht : d < 2*t) (htt : t < t')
    (hp : p.Prime) (hb : b < 20*p) (hne : ¬ p ∣ C)
    (hq : q.Prime) (hb' : b < 20*q) (hne' : ¬ q ∣ C) (hpq : p ≠ q) :
    gap b d (p*q*C) t t' = gap b d C t t' - jump b d q t t' - jump b d p t t' := by
  have hnp : ¬ p ∣ q*C := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    · exact hne h
  rw [Nat.mul_assoc p q C, gap_mul (Nat.mul_pos hq.pos hC) ht htt hp hb hnp,
    gap_mul hC ht htt hq hb' hne']

theorem mixed {a b c d : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b ≠ 0 ∨ (a-1)*(b-d) ≠ 0 ∨ (a-c)*(b-1) ≠ 0 ∨ (a-c-1)*(b-1-d) ≠ 0 := by
  by_contra! h
  obtain ⟨h1,h2,h3,h4⟩ := h
  linarith only [h1,h2,h3,h4,mul_nonneg hc hd]

end HD01.SW
end

-- SWPick
section
namespace HD01.SW

theorem pick {R b C D d t t' s s' p q : ℕ}
    (hC : 0 < C) (hD : 0 < D)
    (ht : d < 2*t) (htt : t < t') (hs : d < 2*s) (hss : s < s')
    (hp : Window R b d t t' p) (hq : Window R b d s s' q) (hpq : p ≠ q)
    (hf : ∀ r : ℕ, r.Prime → R ≤ r → r ≤ 4*R → ¬r ∣ C ∧ ¬r ∣ D) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ (4*R)^2 ∧
      gap b d (r*C) t t' * gap b d (r*D) s s' ≠ 0 := by
  obtain ⟨hpc,hpd⟩ := hf p hp.prime hp.low hp.high
  obtain ⟨hqc,hqd⟩ := hf q hq.prime hq.low hq.high
  have pp := hp.prime.pos
  have pq := hq.prime.pos
  have le : p*q ≤ (4*R)^2 := by rw [sq]; exact Nat.mul_le_mul hp.high hq.high
  have lup : p ≤ (4*R)^2 := (Nat.le_mul_of_pos_right _ pq).trans le
  have luq : q ≤ (4*R)^2 := (Nat.le_mul_of_pos_left _ pp).trans le
  rcases mixed (a := gap b d C t t') (b := gap b d D s s')
      (jump_nonneg b d q htt) (jump_nonneg b d p hss) with h|h|h|h
  · exact ⟨1,le_rfl,le_trans pp lup,by simpa only [one_mul] using h⟩
  · refine ⟨p,pp,lup,?_⟩
    rw [gap_mul hC ht htt hp.prime hp.big hpc, hp.jump_eq,
      gap_mul hD hs hss hp.prime hp.big hpd]
    exact h
  · refine ⟨q,pq,luq,?_⟩
    rw [gap_mul hC ht htt hq.prime hq.big hqc,
      gap_mul hD hs hss hq.prime hq.big hqd, hq.jump_eq]
    exact h
  · refine ⟨p*q,Nat.mul_pos pp pq,le,?_⟩
    rw [gap_mul_pair hC ht htt hp.prime hp.big hpc hq.prime hq.big hqc hpq,
      gap_mul_pair hD hs hss hp.prime hp.big hpd hq.prime hq.big hqd hpq,
      hp.jump_eq, hq.jump_eq]
    exact h

end HD01.SW
end

-- SW
section
open Filter

namespace HD01.SW

private theorem real_lower {a b : ℤ} (h : a*b ≠ 0) :
    1 ≤ |(a:ℝ)*(b:ℝ)| := by
  have h1 : (1 : ℤ) ≤ |a*b| := by
    have h2 := abs_pos.mpr h
    omega
  rw [← Int.cast_mul, ← Int.cast_abs]
  exact_mod_cast h1

theorem scale (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ A : ℕ, ∀ B : ℕ, ∃ L : ℕ, ∀ n d C D t t' s s' : ℕ,
      1 ≤ n → A*n ≤ d^16 → d^16 ≤ B*n → 0 < C → 0 < D →
      d < 2*t → t < t' → t' ≤ d → d < 2*s → s < s' → s' ≤ d →
      ε*(d:ℝ) ≤ (t':ℝ)-t → ε*(d:ℝ) ≤ (s':ℝ)-s →
      (∀ p : ℕ, p.Prime → R ≤ p → p ≤ 4*R → ¬p ∣ C ∧ ¬p ∣ D) →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ L ∧
        1 ≤ |(f (ℓ*n) (ℓ*C) t - f (ℓ*n) (ℓ*C) t') *
            (f (ℓ*n) (ℓ*D) s - f (ℓ*n) (ℓ*D) s')| := by
  filter_upwards [windows_eventually ε he, eventually_ge_atTop (5 : ℕ)] with R hw hR
  obtain ⟨A,hA⟩ := adjust_exists hR
  refine ⟨A,fun B => ?_⟩
  obtain ⟨L,hL⟩ := hA B
  refine ⟨L,?_⟩
  intro n d C D t t' s s' hn hdn hnd hC hD ht htt ht' hs hss hs' et es hf
  obtain ⟨b,hb,hu,ut,ut',us,us'⟩ := grid hR ht htt hs hss
  obtain ⟨p,_,hp,_,_⟩ := hw b d t t' hb hu ht htt ht' et
  obtain ⟨q₁,q₂,hq₁,hq₂,hne⟩ := hw b d s s' hb hu hs hss hs' es
  obtain ⟨q,hq,hpq⟩ : ∃ q, Window R b d s s' q ∧ p ≠ q := by
    by_cases e : p = q₁
    · exact ⟨q₂,hq₂,fun h => hne (e.symm.trans h)⟩
    · exact ⟨q₁,hq₁,e⟩
  obtain ⟨r,hr,hur,hgap⟩ := pick hC hD ht htt hs hss hp hq hpq hf
  obtain ⟨m,hm,hm',hml,ha⟩ := hL b d n hb hu hn hdn hnd r hr hur
  refine ⟨m*r,Nat.mul_pos hm.pos hr,hml,?_⟩
  rw [f_corrected hu hr hC ht hm hm' ha ut,
    f_corrected hu hr hC (show d < 2*t' by omega) hm hm' ha ut',
    f_corrected hu hr hD hs hm hm' ha us,
    f_corrected hu hr hD (show d < 2*s' by omega) hm hm' ha us',
    ← Int.cast_sub, ← Int.cast_sub]
  exact real_lower hgap

end HD01.SW
end
