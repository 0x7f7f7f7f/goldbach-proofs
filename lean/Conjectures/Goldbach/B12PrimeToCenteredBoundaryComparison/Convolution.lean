import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Basic

noncomputable section
namespace B12P.Core
open Finset

def Good (n m : ℕ) : Prop := B₂ n * U n < m ∧ ∀ t : ℕ, P₀ n < t ^ 3 → ¬ t ^ 2 ∣ m

def centered (n B m : ℕ) :=
  ∑ p ∈ picked n B m, Real.log (p : ℝ) *
    (ind p m * D n B (m / p) - D n B m / (p : ℝ))

def err (n B m : ℕ) := V n (U n) B m + Q n B m - R n B m

theorem D_diff {n B : ℕ} (hB : U n ≤ B) (m : ℕ) : D n B m = W B m - W (U n) m := by
  have h : m.divisors.filter (fun d => U n < d ∧ d ≤ B) =
      m.divisors.filter (fun d => d ≤ B) \ m.divisors.filter (fun d => d ≤ U n) := by
    ext d
    simp only [mem_filter,mem_sdiff]
    grind
  rw [D,h,sum_sdiff_eq_sub]
  · rfl
  · intro d hd
    obtain ⟨hd,hdu⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd,hdu.trans hB⟩

theorem D_A {a B : ℕ} (n : ℕ) (ha : a ≤ B) : D n B a = A n a := by
  unfold D A
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(Nat.divisor_le h.1).trans ha⟩⟩

theorem D_zero {n a : ℕ} (B : ℕ) (ha : a ≤ U n) : D n B a = 0 := by
  unfold D
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,hdu,_⟩ := mem_filter.mp hd
  exact False.elim (hdu.not_ge ((Nat.divisor_le hd).trans ha))

theorem V_diff {n B B' : ℕ} (h : U n ≤ B) (h' : B ≤ B') :
    V n B B' = fun m => V n (U n) B' m - V n (U n) B m := by
  funext m
  unfold V
  have he : (m.divisors.filter fun a => B < a ∧ a ≤ B' ∧ U n < m / a) =
      (m.divisors.filter fun a => U n < a ∧ a ≤ B' ∧ U n < m / a) \
      (m.divisors.filter fun a => U n < a ∧ a ≤ B ∧ U n < m / a) := by
    ext d
    simp only [mem_filter,mem_sdiff]
    grind
  rw [he,sum_sdiff_eq_sub]
  intro d hd
  obtain ⟨hd,h1,h2,h3⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd,h1,h2.trans h',h3⟩

/-- Exchange the von Mangoldt variable and the truncated Möbius variable. -/
theorem conv (n B m : ℕ) :
    (∑ d ∈ m.divisors.filter (fun d => U n < d ∧ d ≤ B),
      mu d * Real.log ((m / d : ℕ) : ℝ)) =
    ∑ r ∈ m.divisors, ArithmeticFunction.vonMangoldt r * D n B (m / r) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if U n < d ∧ d ≤ B then mu d else 0, by simp⟩
  have hf (k : ℕ) : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k = D n B k := by
    rw [ArithmeticFunction.coe_mul_zeta_apply,D,sum_filter]
    rfl
  have he : f * ArithmeticFunction.log =
      ArithmeticFunction.vonMangoldt * (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
    rw [mul_left_comm, ArithmeticFunction.vonMangoldt_mul_zeta]
  calc
    _ = (f * ArithmeticFunction.log) m := by
      rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
        (fun d j => f d * ArithmeticFunction.log j),sum_filter]
      apply sum_congr rfl
      intro d _
      simp only [f, ArithmeticFunction.coe_mk,ArithmeticFunction.log_apply,ite_mul,zero_mul]
    _ = _ := by
      rw [he, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (fun r j => ArithmeticFunction.vonMangoldt r *
          (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) j)]
      simp only [hf]

theorem V_small {n B m : ℕ} (hn : 1 ≤ n) (h : B * U n < m) :
    V n (U n) B m =
    ∑ r ∈ m.divisors.filter (fun r => P₀ n < r ∧ m / r ≤ B),
      ArithmeticFunction.vonMangoldt r * D n B (m / r) := by
  let f (a r : ℕ) := if U n < a ∧ a ≤ B ∧ U n < r then
    A n a * ArithmeticFunction.vonMangoldt r else 0
  have hfirst : V n (U n) B m = ∑ r ∈ m.divisors, f (m / r) r := by
    rw [← Nat.sum_divisorsAntidiagonal' f,Nat.sum_divisorsAntidiagonal f,V,sum_filter]
  rw [hfirst,sum_filter]
  apply sum_congr rfl
  intro r hr
  have hrm := Nat.dvd_of_mem_divisors hr
  by_cases hB : m / r ≤ B
  · have hru : U n < r := by
      by_contra! hru
      apply h.not_ge
      calc
        m = m / r * r := (Nat.div_mul_cancel hrm).symm
        _ ≤ B * U n := Nat.mul_le_mul hB hru
    have hrp := (P_U hn).trans_lt hru
    by_cases hu : U n < m / r
    · simp [f,hB,hu,hru,hrp,D_A n hB,mul_comm]
    · simp [f,hB,hu,hru,hrp,D_zero B (le_of_not_gt hu)]
  · simp [f,hB]

lemma Good.prime {n m r : ℕ} (hg : Good n m) (hr : r ∣ m) (hp : P₀ n < r)
    (hv : ArithmeticFunction.vonMangoldt r ≠ 0) : r.Prime := by
  obtain ⟨p,k,hprime,hk,rfl⟩ :=
    (isPrimePow_nat_iff r).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv)
  by_cases hk1 : k = 1
  · simpa [hk1] using hprime
  have h2 : 2 ≤ k := by omega
  exfalso
  apply hg.2 (p ^ (k / 2))
  · rw [← pow_mul]
    exact hp.trans_le (Nat.pow_le_pow_right hprime.pos (by omega))
  · rw [← pow_mul]
    exact dvd_trans (pow_dvd_pow p (by omega)) hr

lemma Good.p_sq {n m : ℕ} (hg : Good n m) {p : ℕ} (hp : P₀ n < p) : ¬ p ^ 2 ∣ m :=
  hg.2 p (hp.trans_le (Nat.le_self_pow (by decide) p))

lemma half_cut {m p B : ℕ} (hp : 0 < p) (h : p ∣ m) :
    (p : ℝ) * ((B : ℝ) + 1 / 2) < m ↔ B < m / p := by
  have he : (m : ℝ) = (p : ℝ) * ((m / p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' h).symm
  rw [he,mul_lt_mul_iff_right₀ (by exact_mod_cast hp : (0 : ℝ) < p)]
  constructor
  · intro h
    exact Nat.cast_lt.mp (lt_trans (by linarith : (B : ℝ) < B + 1 / 2) h)
  · intro h
    have h' : (B : ℝ) + 1 ≤ ((m / p : ℕ) : ℝ) := by exact_mod_cast h
    linarith

lemma prime_part {n m : ℕ} (hm : m ≤ n) (hg : Good n m) (B : ℕ) :
    (∑ r ∈ m.divisors.filter (fun r => P₀ n < r ∧ B < m / r),
      ArithmeticFunction.vonMangoldt r * D n B (m / r)) =
    ∑ p ∈ picked n B m, Real.log (p : ℝ) * (ind p m * D n B (m / p)) := by
  let s := (picked n B m).filter (fun p => p ∣ m)
  let t := m.divisors.filter (fun r => P₀ n < r ∧ B < m / r)
  have hm0 : m ≠ 0 := (Nat.zero_lt_of_lt hg.1).ne'
  have hst : s ⊆ t := by
    intro p hp
    obtain ⟨hp,hpm⟩ := mem_filter.mp hp
    obtain ⟨hi,hprime,hp,hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpm,hm0⟩,hp,(half_cut hprime.pos hpm).mp hc⟩
  have he : ∀ r ∈ t, r ∉ s → ArithmeticFunction.vonMangoldt r * D n B (m / r) = 0 := by
    intro r hr hout
    obtain ⟨hr,hrp,hrb⟩ := mem_filter.mp hr
    have hrm := Nat.dvd_of_mem_divisors hr
    by_cases hv : ArithmeticFunction.vonMangoldt r = 0
    · rw [hv,zero_mul]
    have hprime := hg.prime hrm hrp hv
    exfalso
    exact hout (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.divisor_le hr).trans hm)),hprime,hrp,(half_cut hprime.pos hrm).mpr hrb⟩,hrm⟩)
  rw [← sum_subset hst he]
  unfold s
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  have hprime := (mem_filter.mp hp).2.1
  by_cases hpm : p ∣ m <;> simp [ind,hpm,ArithmeticFunction.vonMangoldt_apply_prime hprime]

lemma centered_eq (n B m : ℕ) :
    centered n B m =
    (∑ p ∈ picked n B m, Real.log (p : ℝ) * (ind p m * D n B (m / p))) -
    H n B m * D n B m := by
  rw [centered,H,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  ring

theorem good_identity {n B m : ℕ} (hn : 1 ≤ n) (hB : B ≤ B₂ n) (hm : m ≤ n)
    (hg : Good n m) : V n (U n) B m + centered n B m = R n B m := by
  let f (r : ℕ) := ArithmeticFunction.vonMangoldt r * D n B (m / r)
  have hsplit : (∑ r ∈ m.divisors, f r) =
      (∑ r ∈ m.divisors.filter (fun r => r ≤ P₀ n), f r) +
      ((∑ r ∈ m.divisors.filter (fun r => P₀ n < r ∧ m / r ≤ B), f r) +
       (∑ r ∈ m.divisors.filter (fun r => P₀ n < r ∧ B < m / r), f r)) := by
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    split_ifs <;> first | (exfalso; omega) | simp
  have hmB := (Nat.mul_le_mul_right (U n) hB).trans_lt hg.1
  rw [R,conv,hsplit,V_small hn hmB,centered_eq,← prime_part hm hg]
  unfold f
  ring

end B12P.Core
