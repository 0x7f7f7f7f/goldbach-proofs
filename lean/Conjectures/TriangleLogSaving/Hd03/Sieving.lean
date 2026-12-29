import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree

-- BoxDef
section
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Box

def interval (A H : ℝ) : Finset ℕ := Ico ⌈A⌉₊ ⌈A+H⌉₊

theorem mem_interval {A H : ℝ} {n : ℕ} :
    n ∈ interval A H ↔ A ≤ (n:ℝ) ∧ (n:ℝ) < A + H := by
  simp [interval, Nat.ceil_le, Nat.lt_ceil]

def bin (A : ℝ) (M i : ℕ) := interval (A + i * (A / M)) (A / M)

theorem mem_bin {A : ℝ} {M i n : ℕ} :
    n ∈ bin A M i ↔ A + i * (A / M) ≤ (n:ℝ) ∧ (n:ℝ) < A + (i+1:ℝ) * (A / M) := by
  rw [bin, mem_interval, add_mul, one_mul, ← add_assoc]

def primes (S : Finset ℕ) := S.filter Nat.Prime

def Rough (Z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → Z < p

def rough (Z : ℕ) (S : Finset ℕ) := S.filter (Rough Z)

theorem mem_primes {S : Finset ℕ} {n : ℕ} :
    n ∈ primes S ↔ n ∈ S ∧ n.Prime := mem_filter

theorem mem_rough {S : Finset ℕ} {Z n : ℕ} :
    n ∈ rough Z S ↔ n ∈ S ∧ Rough Z n := mem_filter

def primeBins (J : ℝ) (M : ℕ) := (range M).filter fun i =>
  0.99 * (J / M) / log J ≤ ((primes (bin J M i)).card : ℝ)

def roughBins (Z : ℕ) (A : ℝ) (M : ℕ) := (range M).filter fun i =>
  0.81 * (A / M) / (1.65 * log Z) ≤ ((rough Z (bin A M i)).card : ℝ)

structure CharacterFamily {ι : Type} [Fintype ι] (B : ℕ) (χ : ι → ℕ → ℂ) : Prop where
  card_le : Fintype.card ι ≤ B^4
  norm_le : ∀ i n, ‖χ i n‖ ≤ 1
  cross : ∀ i j, i ≠ j → ∀ d : ℕ, 0 < d → ∀ A H : ℝ, 0 ≤ A → 0 ≤ H →
    ‖∑ n ∈ (interval A H).filter (d ∣ ·), χ i n * conj (χ j n)‖ ≤ (B:ℝ)^4

end HD03.Box
end
end

-- BoxBounds
section
open Finset Filter Real
open scoped Classical ComplexConjugate
noncomputable section
namespace HD03.Box

structure Bounds (Y Z B M : ℕ) : Prop where
  prime_many : ∀ J : ℝ, (Y:ℝ)^186750000 ≤ J → J ≤ (Y:ℝ)^188250000 →
    (M:ℝ)/200 ≤ ((primeBins J M).card:ℝ)
  rough_many : ∀ A : ℝ, 0 < A → (Z:ℝ)^432 ≤ A^100 → A^100 ≤ (Z:ℝ)^434 →
    0.51 * (M:ℝ) ≤ ((roughBins Z A M).card:ℝ)
  prime_bound : ∀ {ι : Type} [Fintype ι] {χ : ι → ℕ → ℂ}, CharacterFamily B χ →
    ∀ J : ℝ, (Y:ℝ)^186750000 ≤ J → J ≤ (Y:ℝ)^188250000 → ∀ i : ℕ, i < M →
      (∑ j, ‖∑ n ∈ primes (bin J M i), χ j n‖^2) ≤
      ((primes (bin J M i)).card:ℝ) * (2.02 * (J/M) / log J)
  rough_bound : ∀ {ι : Type} [Fintype ι] {χ : ι → ℕ → ℂ}, CharacterFamily B χ →
    ∀ A : ℝ, 0 < A → (Z:ℝ)^432 ≤ A^100 → A^100 ≤ (Z:ℝ)^434 → ∀ i : ℕ, i < M →
      (∑ j, ‖∑ n ∈ rough Z (bin A M i), χ j n‖^2) ≤
      ((rough Z (bin A M i)).card:ℝ) * ((A/M) / (1.65 * log Z))

end HD03.Box
end
end

-- BoxBins
section
open Finset Real Filter
open scoped Classical
noncomputable section
namespace HD03.Box

theorem interval_extend (A : ℝ) {H K : ℝ} (hh : 0 ≤ H) (hk : 0 ≤ K) :
    interval A (H+K) = interval A H ∪ interval (A+H) K ∧
      Disjoint (interval A H) (interval (A+H) K) := by
  constructor
  · ext n
    rw [mem_interval,mem_union,mem_interval,mem_interval,← add_assoc]
    constructor
    · rintro ⟨hl,hu⟩
      rcases lt_or_ge (n:ℝ) (A+H) with h|h
      · exact Or.inl ⟨hl,h⟩
      · exact Or.inr ⟨h,hu⟩
    · rintro (⟨hl,hu⟩|⟨hl,hu⟩)
      · exact ⟨hl,hu.trans_le (le_add_of_nonneg_right hk)⟩
      · exact ⟨(le_add_of_nonneg_right hh).trans hl,hu⟩
  · exact disjoint_left.mpr fun _ h h' =>
      (mem_interval.mp h).2.not_ge (mem_interval.mp h').1

theorem bin_sum {A : ℝ} {M : ℕ} (ha : 0 ≤ A) (hm : 0 < M)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ range M, ((bin A M i).filter P).card) = ((interval A A).filter P).card := by
  have h : ∀ k : ℕ, (∑ i ∈ range k, ((bin A M i).filter P).card) =
      ((interval A (k * (A/M))).filter P).card := by
    intro k
    induction k with
    | zero => simp [interval]
    | succ k ih =>
      have hu := interval_extend A
        (show (0:ℝ) ≤ k*(A/M) by positivity) (show (0:ℝ) ≤ A/M by positivity)
      rw [sum_range_succ,ih,Nat.cast_succ,add_mul,one_mul,hu.1,filter_union]
      exact (card_union_of_disjoint
        (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hu.2)).symm
  rw [h,mul_div_cancel₀ _ (Nat.cast_pos.mpr hm : (0:ℝ)<M).ne']

theorem bin_mass {A : ℝ} {M : ℕ} (ha : 0 ≤ A) (hm : 0 < M)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ range M, (((bin A M i).filter P).card:ℝ)) =
      (((interval A A).filter P).card:ℝ) := by
  exact_mod_cast bin_sum ha hm P

theorem many_good (M : ℕ) (v : ℕ → ℝ) {r s t H : ℝ}
    (hrs : r < s) (hh : 0 < H)
    (h : (r + t*(s-r))*M*H ≤ ∑ i ∈ range M, v i)
    (hu : ∀ i ∈ range M, v i ≤ s*H) :
    t*M ≤ (((range M).filter fun i => r*H ≤ v i).card:ℝ) := by
  let good := (range M).filter fun i => r*H ≤ v i
  have hb : (∑ i ∈ range M, v i) ≤ M*(r*H) + good.card*((s-r)*H) := by
    calc
      _ ≤ ∑ i ∈ range M, (r*H + if r*H ≤ v i then (s-r)*H else 0) := by
        refine sum_le_sum fun i hi => ?_
        split
        · linarith only [hu i hi]
        · rename_i he
          linarith
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  apply (mul_le_mul_iff_left₀ (mul_pos (sub_pos.mpr hrs) hh)).mp
  change t*M*((s-r)*H) ≤ good.card*((s-r)*H)
  linarith only [h,hb]

end HD03.Box
end
end

-- BoxRadical
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD03.Box

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem rad_sq (n : ℕ) : Squarefree (rad n) := Nat.squarefree_prod_primeFactors n

theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem rad_mono {m n : ℕ} (hd : m ∣ n) (hn : n ≠ 0) : rad m ∣ rad n :=
  prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn)

theorem rad_eq_one {n : ℕ} (hn : 0 < n) : rad n = 1 ↔ n = 1 := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hc
    have h' : p ∣ rad n :=
      dvd_prod_of_mem (fun a : ℕ => a) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)
    exact hp.not_dvd_one (h ▸ h')
  · rintro rfl
    simp [rad]

theorem quotient_inv {d n : ℕ} (hd : 0 < d) (h : d ∣ n) :
    (d:ℝ) * (n:ℝ)⁻¹ = ((n / d : ℕ) : ℝ)⁻¹ := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn : (d:ℝ) * ((n / d : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' h
  calc
    _ = (d:ℝ) * ((d:ℝ) * ((n / d : ℕ) : ℝ))⁻¹ := by rw [hn]
    _ = _ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]

theorem div_image_bound {d V : ℕ} {S : Finset ℕ} (hd : 0 < d)
    (hs : S ⊆ Icc 1 V) (hm : ∀ n ∈ S, d ∣ n) {T : Finset ℕ}
    (h : ∀ n ∈ S, n / d ∈ T) :
    (d:ℝ) * (∑ n ∈ S, (n:ℝ)⁻¹) ≤ ∑ n ∈ (Icc 1 (V/d)).filter (· ∈ T), (n:ℝ)⁻¹ := by
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun n => n/d) ?_ ?_ ?_ ?_
  · intro i hi j hj he
    exact (Nat.mul_div_cancel' (hm i hi)).symm.trans
      ((congrArg (fun x => d*x) he).trans (Nat.mul_div_cancel' (hm j hj)))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hj',hv⟩ := mem_Icc.mp (hs hj)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj' (hm j hj)) hd,
      Nat.div_le_div_right hv⟩,h j hj⟩
  · intro i hi
    exact (quotient_inv hd (hm _ hi)).le
  · intros
    positivity

def fiber (S : Finset ℕ) (k : ℕ) := S.filter (fun n => rad n = k)

def mass (S : Finset ℕ) (k : ℕ) := ∑ n ∈ fiber S k, (n:ℝ)⁻¹

theorem mass_nonneg (S : Finset ℕ) (k : ℕ) : 0 ≤ mass S k :=
  sum_nonneg fun _ _ => by positivity

theorem totient_inv_sum {k : ℕ} (hk : Squarefree k) :
    (∑ d ∈ k.divisors, (d.totient:ℝ)⁻¹) = (k:ℝ) * (k.totient:ℝ)⁻¹ := by
  have hs : (∑ d ∈ k.divisors, ((k/d).totient:ℝ)) = k := by
    rw [Nat.sum_div_divisors k (fun j => (j.totient:ℝ))]
    exact_mod_cast Nat.sum_totient k
  calc
    _ = ∑ d ∈ k.divisors, ((k/d).totient:ℝ) * (k.totient:ℝ)⁻¹ := by
      refine sum_congr rfl fun d hd => ?_
      have hm := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      have hsf : Squarefree (k/d*d) := hm.symm ▸ hk
      have hc := Nat.totient_mul (Nat.coprime_of_squarefree_mul hsf)
      rw [hm] at hc
      have hp : ((k/d).totient:ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero
          (fun h => hsf.ne_zero (by rw [h,zero_mul])))).ne'
      rw [hc,Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ hp,one_mul]
    _ = _ := by rw [← sum_mul, hs]

theorem mass_full_bound (V k : ℕ) (hk : Squarefree k) :
    mass (Icc 1 V) k ≤ (k.totient:ℝ)⁻¹ := by
  induction V using Nat.strong_induction_on generalizing k with
  | ind V ih =>
    by_cases hv : V = 0
    · simp [hv,mass,fiber]
    by_cases he : k = 1
    · subst k
      have ha : fiber (Icc 1 V) 1 ⊆ {1} := by
        intro n hn
        obtain ⟨hn,h⟩ := mem_filter.mp hn
        exact mem_singleton.mpr ((rad_eq_one (mem_Icc.mp hn).1).mp h)
      exact (sum_le_sum_of_subset_of_nonneg ha
        (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _ : (0:ℝ) ≤ _))).trans (by simp)
    have hp : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
    have hlt : V/k < V := Nat.div_lt_self (Nat.pos_of_ne_zero hv) (by omega)
    have hd : ∀ n ∈ fiber (Icc 1 V) k, k ∣ n := fun n hn =>
      (mem_filter.mp hn).2 ▸ rad_dvd n
    let T := (Icc 1 (V/k)).filter (fun m => rad m ∈ k.divisors)
    have hq : ∀ n ∈ fiber (Icc 1 V) k, n/k ∈ T := by
      intro n hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have hdk := rad_mono (Nat.div_dvd_of_dvd (hd n hn)) (Nat.ne_of_gt hl)
      rw [(mem_filter.mp hn).2] at hdk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl (hd n hn)) hp,
        Nat.div_le_div_right hu⟩,Nat.mem_divisors.mpr ⟨hdk,hp.ne'⟩⟩
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hp : (0:ℝ) < k)).mp
    calc
      _ ≤ ∑ m ∈ (Icc 1 (V/k)).filter (· ∈ T), (m:ℝ)⁻¹ :=
        div_image_bound hp (filter_subset _ _) hd hq
      _ ≤ ∑ m ∈ T, (m:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (by intros; positivity)
      _ = ∑ d ∈ k.divisors, mass (Icc 1 (V/k)) d := by
        exact (sum_fiberwise_eq_sum_filter _ _ rad (fun m : ℕ => (m:ℝ)⁻¹)).symm
      _ ≤ ∑ d ∈ k.divisors, (d.totient:ℝ)⁻¹ :=
        sum_le_sum fun d hd' => ih _ hlt _ (hk.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd'))
      _ = _ := totient_inv_sum hk

theorem mass_bound {S : Finset ℕ} {V : ℕ} (hs : S ⊆ Icc 1 V) (k : ℕ) :
    (k.totient:ℝ) * (mass S k)^2 ≤ mass S k := by
  by_cases he : (fiber S k).Nonempty
  · obtain ⟨n,hn⟩ := he
    have hk : Squarefree k := (mem_filter.mp hn).2 ▸ rad_sq n
    have hp : (0:ℝ) < k.totient :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk.ne_zero))
    have hu : mass S k ≤ (k.totient:ℝ)⁻¹ :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
        (fun _ _ _ => by positivity)).trans (mass_full_bound _ _ hk)
    calc
      _ = (k.totient:ℝ) * mass S k * mass S k := by ring
      _ ≤ (k.totient:ℝ) * (k.totient:ℝ)⁻¹ * mass S k := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp.le) (mass_nonneg _ _)
      _ = _ := by rw [mul_inv_cancel₀ hp.ne',one_mul]
  · simp [mass,not_nonempty_iff_eq_empty.mp he]

end HD03.Box
end
end
