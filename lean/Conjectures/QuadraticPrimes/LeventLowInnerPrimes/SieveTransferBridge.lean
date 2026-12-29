import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIInterface
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.ModelIntegralAssembly
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.RoughSieveIdentities
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.RoughSieveTransfer
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIWindowBridge
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.ExtendedSquarefreeTypeII
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.InnerWindowReduction
import Conjectures.QuadraticPrimes.LpfBaseline.LpfSieveCore

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

open Finset Filter MeasureTheory
open scoped Classical Topology SchwartzMap ContDiff
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselinePerron

private def divs (S : Finset ℕ) (k : ℕ) :=
  S.filter fun p => p ∣ k

private def least (N : ℕ) (S : Finset ℕ) :=
  if h : S.Nonempty then min N (S.min' h) else N

private lemma least_le (N : ℕ) (S : Finset ℕ) : least N S ≤ N := by
  unfold least
  split
  · exact min_le_left _ _
  · exact le_rfl

private lemma le_least {p N : ℕ} (hp : p ≤ N) (S : Finset ℕ) :
    p ≤ least N S ↔ ∀ r ∈ S, p ≤ r := by
  unfold least
  split
  · rename_i h
    rw [le_min_iff, and_iff_right hp]
    exact ⟨fun e r hr => e.trans (min'_le _ _ hr),
      fun e => e _ (min'_mem _ h)⟩
  · rename_i h
    exact ⟨fun _ r hr => (h ⟨r,hr⟩).elim, fun _ => hp⟩

private def good (N : ℕ) (Y Z : ℝ) (q : ℕ) : Prop :=
  q ∈ Ioc 0 N ∧ Squarefree q ∧ Y ≤ q ∧ (q : ℝ) ≤ Z

private def tests (N : ℕ) (Y Z : ℝ) (F : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ T : Finset ℕ, (∀ q ∈ T, good N Y Z q) →
  ∀ a b : ℕ → ℂ, (∀ u ∈ Ioc 0 N, ‖a u‖ ≤ 34000) →
    (∀ q ∈ T, ‖b q‖ ≤ 1) →
    ‖∑ q ∈ T, ∑ u ∈ Ioc 0 N, a u * b q * (F (u*q) : ℂ)‖ ≤ E

private def loss (N : ℕ) :=
  3 + Real.log ((2 * (N + 1) + 1 : ℕ) : ℝ)

private lemma loss_nn (N : ℕ) : 0 ≤ loss N := by
  exact add_nonneg (by norm_num) (Real.log_natCast_nonneg _)

private lemma compare_sum {ι κ : Type} {N : ℕ} {E : ℝ}
    (A : Finset ι) (B : Finset κ) (l : ι → ℕ) (r : κ → ℕ)
    (hl : ∀ i ∈ A, l i ≤ N) (hr : ∀ j ∈ B, r j ≤ N)
    (f : ι → κ → ℂ) (hE : 0 ≤ E)
    (h : ∀ (a : ι → ℂ) (b : κ → ℂ),
      (∀ i, ‖a i‖ = 1) → (∀ j, ‖b j‖ = 1) →
      ‖∑ i ∈ A, ∑ j ∈ B, a i * b j * f i j‖ ≤ E) :
    ‖∑ i ∈ A, ∑ j ∈ B, if l i ≤ r j then f i j else 0‖ ≤
      loss N * E := by
  let M := 2 * (N+1) + 1
  haveI : NeZero M := ⟨Nat.succ_ne_zero _⟩
  refine le_trans (le_of_eq ?_)
    (bilinear_rank_le_separation (M := M) (K := N+1)
      (Nat.lt_succ_self _) A B (fun i => min (l i) N)
      (fun j => min (r j) N)
      (fun _ => Nat.lt_succ_of_le (min_le_right _ _))
      (fun _ => Nat.lt_succ_of_le (min_le_right _ _)) f hE h)
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [min_eq_left (hl i hi), min_eq_left (hr j hj),
    ite_mul, one_mul, zero_mul]

private def layer {ι : Type} (T : Finset ι) (q l b : ι → ℕ)
    (c : ι → ℝ) (g : ℕ → ℕ) (R : ℕ → Finset ℕ)
    (v : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ T.filter (fun i => q i ∣ k),
    if l i ≤ g (k / q i) then
      c i * ∑ r ∈ (R (k / q i)).filter (fun r => r ≤ b i),
        v (k / q i) r
    else 0

private lemma layer_sum {ι : Type} {N : ℕ} (T : Finset ι)
    (q l b : ι → ℕ) (c : ι → ℝ) (g : ℕ → ℕ)
    (R : ℕ → Finset ℕ) (v : ℕ → ℕ → ℝ)
    (F : ℕ → ℝ) (hq : ∀ i ∈ T, 0 < q i)
    (hF : ∀ k, F k ≠ 0 → k ∈ Ioc 0 N) :
    (∑ k ∈ Ioc 0 N, layer T q l b c g R v k * F k) =
    ∑ i ∈ T, ∑ u ∈ Ioc 0 N, ∑ r ∈ R u,
      if l i ≤ g u then
        (if r ≤ b i then v u r * c i * F (u*q i) else 0)
      else 0 := by
  unfold layer
  simp_rw [sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, sum_modulus_cofactors (hq i hi)
    (Ioc 0 N) (Finset.Subset.refl _)]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.mul_div_cancel_left _ (hq i hi), mul_comm (q i) u]
  by_cases hu : u * q i ∈ Ioc 0 N
  · rw [if_pos hu]
    by_cases hc : l i ≤ g u
    · simp only [if_pos hc, mul_sum, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    · simp [hc]
  · have hz : F (u*q i) = 0 :=
      Classical.byContradiction fun hn => hu (hF _ hn)
    simp [hu,hz]

private lemma layer_estimate {ι : Type} [Nonempty ι]
    {N : ℕ} {Y Z E : ℝ} {F : ℕ → ℝ}
    (hF : ∀ k, F k ≠ 0 → k ∈ Ioc 0 N)
    (hE : 0 ≤ E) (ht : tests N Y Z F E)
    (T : Finset ι) (q l b : ι → ℕ) (c : ι → ℝ)
    (g : ℕ → ℕ) (R : ℕ → Finset ℕ) (v : ℕ → ℕ → ℝ)
    (hin : Set.InjOn q ↑T) (hq : ∀ i ∈ T, good N Y Z (q i))
    (hl : ∀ i ∈ T, l i ≤ N) (hb : ∀ i ∈ T, b i ≤ N)
    (hc : ∀ i ∈ T, |c i| ≤ 1) (hg : ∀ u, g u ≤ N)
    (hR : ∀ u ∈ Ioc 0 N, (R u).card ≤ 34)
    (hr : ∀ u ∈ Ioc 0 N, ∀ r ∈ R u, r ≤ N)
    (hv : ∀ u ∈ Ioc 0 N, ∀ r ∈ R u, |v u r| ≤ 1000) :
    |∑ k ∈ Ioc 0 N, layer T q l b c g R v k * F k| ≤
      loss N * (loss N * E) := by
  let D : Finset (Σ _ : ℕ, ℕ) := (Ioc 0 N).sigma R
  let f (i : ι) (z : Σ _ : ℕ, ℕ) : ℂ :=
    (v z.1 z.2 : ℂ) * c i * (F (z.1 * q i) : ℂ)
  have hsum :
      ((∑ k ∈ Ioc 0 N, layer T q l b c g R v k * F k : ℝ) : ℂ) =
        ∑ i ∈ T, ∑ z ∈ D, if l i ≤ g z.1 then
          (if z.2 ≤ b i then f i z else 0) else 0 := by
    rw [layer_sum T q l b c g R v F
      (fun i hi => (mem_Ioc.mp (hq i hi).1).1) hF]
    simp only [D, sum_sigma, f, Complex.ofReal_sum, Complex.ofReal_mul,
      apply_ite Complex.ofReal, Complex.ofReal_zero]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsum]
  apply compare_sum T D l (fun z => g z.1) hl (fun z _ => hg z.1)
    (fun i z => if z.2 ≤ b i then f i z else 0)
    (mul_nonneg (loss_nn _) hE)
  intro s t hs ht'
  rw [sum_comm]
  simp only [mul_ite, mul_zero]
  apply compare_sum D T (fun z => z.2) b
    (fun z hz => hr _ (mem_sigma.mp hz).1 _ (mem_sigma.mp hz).2) hb
    (fun z i => s i * t z * f i z) hE
  intro m n hm hn
  let a (u : ℕ) :=
    ∑ r ∈ R u, m ⟨u,r⟩ * t ⟨u,r⟩ * (v u r : ℂ)
  let d (i : ι) := n i * s i * (c i : ℂ)
  let e := Function.invFunOn q (↑T : Set ι)
  have ha (u : ℕ) (hu : u ∈ Ioc 0 N) : ‖a u‖ ≤ 34000 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ R u, (1000 : ℝ) := by
        apply sum_le_sum
        intro r h
        rw [norm_mul, norm_mul, hm, ht', one_mul, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        exact hv u hu r h
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have h : ((R u).card : ℝ) ≤ 34 := by exact_mod_cast hR u hu
        linarith
  have hd (p : ℕ) (hp : p ∈ T.image q) : ‖d (e p)‖ ≤ 1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have he : e (q i) = i := hin.leftInvOn_invFunOn hi
    rw [he]
    simpa only [d,norm_mul,hn,hs,one_mul,Complex.norm_real,Real.norm_eq_abs]
      using hc i hi
  have h := ht (T.image q) (by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hq i hi) a (fun p => d (e p)) ha hd
  rw [sum_image hin] at h
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have he : e (q i) = i := hin.leftInvOn_invFunOn hi
  rw [he, show D = (Ioc 0 N).sigma R from rfl, sum_sigma]
  refine sum_congr rfl fun u _ => ?_
  simp only [a,d,f,sum_mul]
  exact sum_congr rfl fun r _ => by ring

private abbrev gap : ℝ := fixedEtaValue / 2

private abbrev width (N : ℕ) := Nat.log 2 N + 1

private def cells (x P : ℝ) (F : ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ U Q : ℝ, 1 ≤ U → 1 ≤ Q → P / 4 ≤ U*Q → U*Q ≤ 4*P →
    x ^ gap * (P/x) ≤ Q → Q^2 * (P/x)^2 ≤ x ^ (1-gap) →
    U ≤ x ^ (1-gap) →
    ∀ a b : ℕ → ℂ, (∀ u, ‖a u‖ ≤ 1) → (∀ q, ‖b q‖ ≤ 1) →
    ‖∑ u ∈ Ico ⌈U⌉₊ ⌈2*U⌉₊,
      ∑ q ∈ (Ico ⌈Q⌉₊ ⌈2*Q⌉₊).filter Squarefree,
        a u * b q * (F (u*q) : ℂ)‖ ≤ e

private lemma cell_sizes {x P A U Q u q : ℝ}
    (hx : 1 < x) (hbig : 4 ≤ x ^ gap) (hp : 0 < P)
    (ha : A = Real.log P / Real.log x - 1 + fixedEtaValue)
    (hu : 1 ≤ U) (hq : 1 ≤ Q) (hu' : U ≤ u ∧ u ≤ 2*U)
    (hq' : Q ≤ q ∧ q ≤ 2*Q) (h0 : P < u*q ∧ u*q ≤ 2*P)
    (h1 : x ^ A ≤ q ∧ q ≤ x ^ (1/2-A)) :
    P/4 ≤ U*Q ∧ U*Q ≤ 4*P ∧ x ^ gap * (P/x) ≤ Q ∧
    Q^2 * (P/x)^2 ≤ x ^ (1-gap) ∧ U ≤ x ^ (1-gap) := by
  have hx0 := zero_lt_one.trans hx
  have hratio : P/x = x ^ (A-fixedEtaValue) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos hp hx0))
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hx0 _)) ?_
    rw [Real.log_div hp.ne' hx0.ne', Real.log_rpow hx0, ha]
    field_simp [(Real.log_pos hx).ne']
    ring
  have hlow := mul_le_mul hu'.1 hq'.1
    (zero_le_one.trans hq) (zero_le_one.trans (hu.trans hu'.1))
  have hhi := mul_le_mul hu'.2 hq'.2
    (zero_le_one.trans (hq.trans hq'.1)) (by linarith only [hu])
  have hd : 0 < x ^ gap * (P/x) := by positivity
  have hmid : 2 * (x ^ gap * (P/x)) ≤ Q := by
    have h := mul_le_mul_of_nonneg_right hbig hd.le
    have hz : x ^ gap * (x ^ gap * (P/x)) = x ^ A := by
      rw [← mul_assoc, ← Real.rpow_add hx0, hratio, ← Real.rpow_add hx0]
      congr 1
      unfold gap
      ring
    rw [hz] at h
    linarith only [h,h1.1,hq'.2]
  refine ⟨by linarith only [hhi,h0.1],
    by linarith only [hlow,h0.2,hp],by linarith only [hmid,hd],?_,?_⟩
  · rw [← mul_pow]
    calc
      _ ≤ (x ^ (1/2-A) * (P/x)) ^ 2 := by
        exact pow_le_pow_left₀
          (mul_nonneg (zero_le_one.trans hq) (div_pos hp hx0).le)
          (mul_le_mul_of_nonneg_right (hq'.1.trans h1.2) (div_pos hp hx0).le) _
      _ = x ^ (1-2*fixedEtaValue) := by
        rw [hratio, ← Real.rpow_add hx0, ← Real.rpow_mul_natCast hx0.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le
        (by norm_num [gap,fixedEtaValue])
  · apply le_of_mul_le_mul_right _ hd
    rw [← mul_assoc (x ^ (1-gap)), ← Real.rpow_add hx0, sub_add_cancel,
      Real.rpow_one, mul_div_cancel₀ _ hx0.ne']
    linarith only [mul_le_mul_of_nonneg_left hmid (zero_le_one.trans hu),
      hlow,h0.2]

private lemma subcell (U Q S T : Finset ℕ) (hS : S ⊆ U) (hT : T ⊆ Q)
    (F : ℕ → ℝ) (e : ℝ)
    (h : ∀ a b : ℕ → ℂ, (∀ u, ‖a u‖ ≤ 1) → (∀ q, ‖b q‖ ≤ 1) →
      ‖∑ u ∈ U, ∑ q ∈ Q, a u * b q * (F (u*q) : ℂ)‖ ≤ e)
    (a b : ℕ → ℂ) (ha : ∀ u ∈ S, ‖a u‖ ≤ 34000)
    (hb : ∀ q ∈ T, ‖b q‖ ≤ 1) :
    ‖∑ q ∈ T, ∑ u ∈ S, a u * b q * (F (u*q) : ℂ)‖ ≤
      34000 * e := by
  let a' (u : ℕ) := if u ∈ S then a u / 34000 else 0
  let b' (q : ℕ) := if q ∈ T then b q else 0
  have ha' (u : ℕ) : ‖a' u‖ ≤ 1 := by
    by_cases hu : u ∈ S
    · simp only [a', if_pos hu, norm_div, Complex.norm_ofNat]
      exact (div_le_one (by norm_num : (0:ℝ) < 34000)).mpr (ha u hu)
    · simp [a',hu]
  have hb' (q : ℕ) : ‖b' q‖ ≤ 1 := by
    by_cases hq : q ∈ T
    · simpa [b',hq] using hb q hq
    · simp [b',hq]
  have heq : (∑ q ∈ T, ∑ u ∈ S, a u * b q * (F (u*q) : ℂ)) =
      (34000 : ℂ) * ∑ u ∈ U, ∑ q ∈ Q, a' u * b' q * (F (u*q) : ℂ) := by
    rw [sum_comm, mul_sum]
    refine Eq.trans ?_ (sum_subset hS (f := fun u =>
      (34000 : ℂ) * ∑ q ∈ Q, a' u * b' q * (F (u*q) : ℂ))
      (fun u _ hu => by simp [a',hu]))
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_subset hT (f := fun q => a' u * b' q * (F (u*q) : ℂ))
      (fun q _ hq => by simp [b',hq]), mul_sum]
    refine sum_congr rfl fun q hq => ?_
    simp only [a',b',if_pos hu,if_pos hq]
    ring
  rw [heq, norm_mul]
  have hn : ‖(34000:ℂ)‖ = (34000:ℝ) := Complex.norm_ofNat _
  rw [hn]
  exact mul_le_mul_of_nonneg_left (h a' b' ha' hb') (by norm_num)

private lemma group_cells {N : ℕ} (T : Finset ℕ) (hT : T ⊆ Ioc 0 N)
    (f : ℕ → ℂ) (e : ℝ)
    (h : ∀ i, ‖∑ q ∈ dyadicPrimeCell T i, f q‖ ≤ e) :
    ‖∑ q ∈ T, f q‖ ≤ (width N : ℝ) * e := by
  have hm : ∀ q ∈ T, Nat.log 2 q ∈ range (width N) :=
    fun q hq => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp (hT hq)).2))
  rw [← sum_fiberwise_of_maps_to hm f]
  refine (norm_sum_le _ _).trans ?_
  simpa only [dyadicPrimeCell,sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s := range (width N)) (fun i _ => h i))

private lemma in_cell {S : Finset ℕ} {i n : ℕ}
    (h : n ∈ dyadicPrimeCell S i) (hp : 0 < n) :
    n ∈ Ico ⌈(2:ℝ)^i⌉₊ ⌈2*(2:ℝ)^i⌉₊ := by
  have he := (mem_filter.mp h).2
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
  rw [he,pow_succ,mul_comm] at hu
  exact mem_Ico.mpr ⟨Nat.ceil_le.mpr (dyadic_prime_cell_range h hp).1,
    Nat.lt_ceil.mpr (by exact_mod_cast hu)⟩

private lemma test_cells {N : ℕ} {x P A e : ℝ} {F : ℕ → ℝ}
    (hx : 1 < x) (hbig : 4 ≤ x ^ gap) (hp : 0 < P)
    (ha : A = Real.log P / Real.log x - 1 + fixedEtaValue)
    (he : 0 ≤ e) (hF : ∀ k, F k ≠ 0 → P < (k:ℝ) ∧ (k:ℝ) ≤ 2*P)
    (h : cells x P F e) :
    tests N (x^A) (x^(1/2-A)) F
      ((width N:ℝ) * (width N * (34000 * e))) := by
  intro T hT a b h₁ h₂
  apply group_cells T (fun q hq => (hT q hq).1)
  intro j
  rw [sum_comm]
  apply group_cells (Ioc 0 N) (Finset.Subset.refl _)
  intro i
  rw [sum_comm]
  let S := dyadicPrimeCell (Ioc 0 N) i
  let W := dyadicPrimeCell T j
  have hs (u : ℕ) (hu : u ∈ S) := (mem_Ioc.mp (mem_filter.mp hu).1).1
  have hw (q : ℕ) (hq : q ∈ W) := hT q (mem_filter.mp hq).1
  by_cases hz : (∑ q ∈ W, ∑ u ∈ S, a u * b q * (F (u*q) : ℂ)) = 0
  · rw [hz,norm_zero]
    positivity
  obtain ⟨q,hq,hne⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨u,hu,hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hn : F (u*q) ≠ 0 := fun hh =>
    hne' (by rw [hh,Complex.ofReal_zero,mul_zero])
  have hv := hF _ hn
  rw [Nat.cast_mul] at hv
  have hi : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hj : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  obtain ⟨h3,h4,h5,h6,h7⟩ := cell_sizes hx hbig hp ha hi hj
    (dyadic_prime_cell_range hu (hs u hu))
    (dyadic_prime_cell_range hq (mem_Ioc.mp (hw q hq).1).1)
    hv (hw q hq).2.2
  exact subcell _ _ S W (fun u hu => in_cell hu (hs u hu))
    (fun q hq => mem_filter.mpr
      ⟨in_cell hq (mem_Ioc.mp (hw q hq).1).1,(hw q hq).2.1⟩)
    F e (h _ _ hi hj h3 h4 h5 h6 h7) a b
    (fun u hu => h₁ u (mem_filter.mp hu).1)
    (fun q hq => h₂ q (mem_filter.mp hq).1)

private structure Frame (N : ℕ) (D Y Z : ℝ) where
  S : Finset ℕ
  B : Finset ℕ
  I : Finset ℕ
  hn : 1 ≤ N
  hy : 1 < Y
  hd : Y ≤ D
  levelBound : ⌊D⌋₊ ≤ N
  hz : Z ≤ N
  small : ∀ p ∈ S, p.Prime ∧ p ≤ N ∧ Y*p ≤ Z
  med : ∀ p ∈ B, p.Prime ∧ p ≤ N ∧ (p:ℝ) < Y ∧ Y*p ≤ D
  del : ∀ p ∈ I, p.Prime ∧ p ≤ N ∧ Y ≤ p ∧ (p:ℝ) ≤ Z
  sep : ∀ p ∈ B, p ∉ S
  away : ∀ p ∈ I, p ∉ S ∧ p ∉ B
  cnt : ∀ u ∈ Ioc 0 N, (divs B u).card ≤ 33

private abbrev Head := ℕ × Finset ℕ

private def key (a : Head) := a.1 * setProd a.2

private def choices (B : Finset ℕ) := insert 1 B

private def heads (S B : Finset ℕ) := choices B ×ˢ S.powerset

private def sgn (p : ℕ) : ℝ := if p = 1 then 1 else -1

private def coef (a : Head) := sgn a.1 * (mobiusSign a.2 : ℝ)

private def cap (p : ℕ) := max 1 (p-1)

private def limit (Y : ℝ) (p : ℕ) := ⌈Y / (p:ℝ)⌉₊

private def jump (Y : ℝ) (a : Head) : Prop :=
  ∃ h : a.2.Nonempty, limit Y a.1 ≤ setProd a.2 ∧
    setProd (a.2.erase (a.2.min' h)) < limit Y a.1

private def part (B : Finset ℕ) (H : Finset Head)
    (l : Head → ℕ) (g : ℕ → ℕ) :=
  layer H key l (fun a => cap a.1) coef g
    (fun u => choices (divs B u)) (fun _ => sgn)

private def low (S B : Finset ℕ) (Y : ℝ) :=
  part B ((heads S B).filter (fun a => setProd a.2 < limit Y a.1))
    (fun _ => 0) (fun _ => 0)

private def high (S B : Finset ℕ) (Y : ℝ) (N : ℕ) :=
  part B ((heads S B).filter (jump Y)) (fun a => least N a.2)
    (fun u => least N (divs S u))

private lemma abs_sgn (p : ℕ) : |sgn p| = 1 := by
  unfold sgn
  split <;> norm_num

private lemma abs_coef (a : Head) : |coef a| = 1 := by
  simp [coef,mobiusSign,abs_mul,abs_sgn,abs_pow]

private lemma marked_poly (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) :
    (∑ p ∈ choices B, sgn p *
      ∑ r ∈ (choices B).filter (fun r => r ≤ cap p), sgn r) =
    1 - (B.card : ℝ) + (B.card.choose 2 : ℝ) := by
  have no : 1 ∉ B := fun h => (hp _ h).ne_one rfl
  have h (p : ℕ) :
      (∑ r ∈ (choices B).filter (fun r => r ≤ cap p), sgn r) =
        1 - ∑ _r ∈ B.filter (fun r => r < p), (1:ℝ) := by
    have he : (choices B).filter (fun r => r ≤ cap p) =
        insert 1 (B.filter (fun r => r < p)) := by
      ext r
      simp only [choices,mem_filter,mem_insert]
      have h1 : 1 ≤ cap p := le_max_left _ _
      by_cases hr : r = 1
      · simp [hr,h1]
      by_cases hb : r ∈ B
      · have hh := (hp r hb).two_le
        unfold cap
        simp only [hr,hb,false_or,true_and]
        omega
      · simp [hr,hb]
    rw [he, sum_insert (fun hf => no (mem_filter.mp hf).1),
      sub_eq_add_neg, ← sum_neg_distrib]
    rw [show sgn 1 = 1 by simp [sgn]]
    refine congrArg (fun t : ℝ => 1+t) ?_
    exact sum_congr rfl fun r hr =>
      if_neg (hp r (mem_filter.mp hr).1).ne_one
  simp_rw [h]
  rw [choices,sum_insert no,sieve_weight_ordered_expansion]
  have he : B.filter (fun r => r < 1) = ∅ :=
    filter_eq_empty_iff.mpr fun r hr => not_lt.mpr (hp r hr).pos
  rw [he,sum_empty,sub_zero,show sgn 1 = 1 by simp [sgn],mul_one]
  have hh : (∑ p ∈ B, sgn p * (1 - ∑ _r ∈ B.filter (fun r => r < p), (1:ℝ))) =
      ∑ p ∈ B, ((∑ _r ∈ B.filter (fun r => r < p), (1:ℝ)) - 1) := by
    refine sum_congr rfl fun p hp' => ?_
    rw [sgn,if_neg (hp p hp').ne_one]
    ring
  rw [hh,sum_sub_distrib]
  ring

section

variable {N : ℕ} {D Y Z : ℝ} (w : Frame N D Y Z)

private lemma info_mark {p : ℕ} (hp : p ∈ choices w.B) :
    0 < p ∧ p ≤ N ∧ (p : ℝ) < Y ∧ Y*p ≤ D := by
  rcases mem_insert.mp hp with rfl | h
  · simpa using And.intro w.hn (And.intro w.hy w.hd)
  exact ⟨(w.med _ h).1.pos, (w.med _ h).2⟩

private lemma mark_count {u : ℕ} (hu : u ∈ Ioc 0 N) :
    (choices (divs w.B u)).card ≤ 34 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (w.cnt u hu))

private lemma sub_choices (B : Finset ℕ) (k : ℕ) :
    choices (divs B k) ⊆ choices B :=
  insert_subset_insert 1 (filter_subset _ _)

private lemma factors {a : Head} (ha : a ∈ heads w.S w.B) :
    0 < key a ∧ Squarefree (key a) ∧
    ∀ r : ℕ, r.Prime → (r ∣ key a ↔ r = a.1 ∨ r ∈ a.2) := by
  obtain ⟨hp,hT⟩ := mem_product.mp ha
  have hs := mem_powerset.mp hT
  let V := if a.1 = 1 then a.2 else insert a.1 a.2
  have hv : ∀ p ∈ V, p.Prime := by
    intro p h
    dsimp only [V] at h
    split at h
    · exact (w.small _ (hs h)).1
    · rename_i hn
      rcases mem_insert.mp h with h | h
      · rw [h]
        exact (w.med _ ((mem_insert.mp hp).resolve_left hn)).1
      exact (w.small _ (hs h)).1
  have he : key a = ∏ p ∈ V, p := by
    dsimp only [V,key,setProd]
    split
    · rename_i h
      rw [h,one_mul]
    · rename_i h
      have hn : a.1 ∉ a.2 :=
        fun ht => w.sep _ ((mem_insert.mp hp).resolve_left h) (hs ht)
      exact (prod_insert (f := fun n : ℕ => n) hn).symm
  have hk : 0 < key a := by
    rw [he]
    exact prod_pos fun p h => (hv p h).pos
  have hf : (key a).primeFactors = V := by
    rw [he]
    exact Nat.primeFactors_prod hv
  have hsq := Nat.squarefree_prod_primeFactors (key a)
  rw [hf,← he] at hsq
  refine ⟨hk,hsq,fun r hr => ?_⟩
  have hh : r ∈ (key a).primeFactors ↔ r ∣ key a := by
    simp [Nat.mem_primeFactors,hr,hk.ne']
  rw [← hh,hf]
  by_cases h : a.1 = 1
  · simp [V,h,hr.ne_one]
  · simp [V,h]

private lemma key_inj : Set.InjOn key ↑(heads w.S w.B) := by
  have recover (a : Head) (ha : a ∈ heads w.S w.B) :
      divs w.S (key a) = a.2 := by
    obtain ⟨hp,ht⟩ := mem_product.mp ha
    ext r
    rw [divs,mem_filter]
    refine ⟨fun h => ?_,fun h => ⟨mem_powerset.mp ht h,
      ((factors w ha).2.2 _ (w.small _ (mem_powerset.mp ht h)).1).mpr
        (.inr h)⟩⟩
    have pr := (w.small _ h.1).1
    rcases ((factors w ha).2.2 r pr).mp h.2 with e | e
    · rcases mem_insert.mp hp with h1 | h1
      · exact (pr.ne_one (e.trans h1)).elim
      · exact (w.sep _ h1 (e ▸ h.1)).elim
    exact e
  intro a ha b hb he
  have ht := (recover a ha).symm.trans
    ((congrArg (divs w.S) he).trans (recover b hb))
  have hp : 0 < setProd b.2 := Nat.pos_of_ne_zero fun h =>
    (factors w hb).1.ne' (by rw [key,h,mul_zero])
  unfold key at he
  rw [ht] at he
  exact Prod.ext (mul_right_cancel₀ hp.ne' he) ht

private lemma heads_dvd (k : ℕ) :
    (heads w.S w.B).filter (fun a => key a ∣ k) =
      heads (divs w.S k) (divs w.B k) := by
  ext a
  simp only [heads,choices,mem_filter,mem_product,mem_insert,mem_powerset]
  constructor
  · rintro ⟨⟨hp,ht⟩,hd⟩
    refine ⟨hp.imp_right
      (fun h => mem_filter.mpr ⟨h,(dvd_mul_right _ _).trans hd⟩),?_⟩
    intro p h
    exact mem_filter.mpr ⟨ht h,(dvd_trans
      (dvd_prod_of_mem (fun n : ℕ => n) h) (dvd_mul_left _ _)).trans hd⟩
  · rintro ⟨hp,ht⟩
    have ha : a ∈ heads w.S w.B := mem_product.mpr
      ⟨sub_choices _ _ (mem_insert.mpr hp),
        mem_powerset.mpr (ht.trans (filter_subset _ _))⟩
    refine ⟨⟨mem_insert.mp (mem_product.mp ha).1,
      mem_powerset.mp (mem_product.mp ha).2⟩,?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree (factors w ha).2.1]
    apply prod_primes_dvd k (fun p h => (Nat.prime_of_mem_primeFactors h).prime)
    intro p h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
    rcases ((factors w ha).2.2 p hpr).mp hd with e | e
    · rw [e]
      rcases hp with h1 | h1
      · rw [h1]
        exact one_dvd _
      · exact (mem_filter.mp h1).2
    exact (mem_filter.mp (ht e)).2

private lemma tail_eq {a : Head} {k : ℕ}
    (ha : a ∈ heads w.S w.B) (hd : key a ∣ k) :
    (choices (divs w.B (k/key a))).filter (fun r => r ≤ cap a.1) =
      (choices (divs w.B k)).filter (fun r => r ≤ cap a.1) := by
  ext r
  simp only [choices,divs,mem_filter,mem_insert]
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨h.imp_right
      (fun h => ⟨h.1,h.2.trans (Nat.div_dvd_of_dvd hd)⟩),hc⟩
  · rintro ⟨h,hc⟩
    refine ⟨h.imp_right (fun h => ⟨h.1,?_⟩),hc⟩
    have pr := (w.med r h.1).1
    have hn : ¬ r ∣ key a := by
      intro hh
      rcases ((factors w ha).2.2 _ pr).mp hh with e | e
      · have h2 := pr.two_le
        unfold cap at hc
        omega
      exact w.sep _ h.1 (mem_powerset.mp (mem_product.mp ha).2 e)
    exact (pr.dvd_mul.mp (show r ∣ key a * (k/key a) by
      rw [Nat.mul_div_cancel' hd]
      exact h.2)).resolve_left hn

private lemma fold_part (J : Head → Prop) [DecidablePred J]
    (l : Head → ℕ) (g : ℕ → ℕ) (k : ℕ) :
    part w.B ((heads w.S w.B).filter J) l g k =
      ∑ p ∈ choices (divs w.B k),
        (sgn p * ∑ r ∈ (choices (divs w.B k)).filter
          (fun r => r ≤ cap p), sgn r) *
        ∑ T ∈ (divs w.S k).powerset.filter
          (fun T => J (p,T) ∧ l (p,T) ≤ g (k / key (p,T))),
            (mobiusSign T : ℝ) := by
  have he : ((heads w.S w.B).filter J).filter (fun a => key a ∣ k) =
      (heads (divs w.S k) (divs w.B k)).filter J := by
    rw [← heads_dvd w k]
    ext a
    simp only [mem_filter]
    tauto
  unfold part layer
  rw [he,sum_filter,heads,sum_product]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_filter (s := (divs w.S k).powerset),mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have hh : (p,T) ∈ heads (divs w.S k) (divs w.B k) :=
    mem_product.mpr ⟨hp,ht⟩
  rw [← heads_dvd w k] at hh
  obtain ⟨hm,hd⟩ := mem_filter.mp hh
  rw [tail_eq w hm hd]
  dsimp only [coef]
  by_cases hj : J (p,T) <;> by_cases hl : l (p,T) ≤ g (k/key (p,T)) <;>
    simp [hj,hl] <;> ring

private lemma jump_iff {p k : ℕ} {T : Finset ℕ}
    (hp : p ∈ choices (divs w.B k)) (ht : T ∈ (divs w.S k).powerset) :
    jump Y (p,T) ∧ least N T ≤ least N (divs w.S (k/key (p,T))) ↔
    IsFirstCrossMin (divs w.S k) (limit Y p) T := by
  have hh : (p,T) ∈ heads (divs w.S k) (divs w.B k) :=
    mem_product.mpr ⟨hp,ht⟩
  rw [← heads_dvd w k] at hh
  obtain ⟨hm,hd⟩ := mem_filter.mp hh
  have hmin (h : T.Nonempty) : T.min' h ≤ N :=
    (w.small _ (mem_filter.mp (mem_powerset.mp ht (min'_mem _ h))).1).2.1
  have hle (h : T.Nonempty) : least N T = T.min' h := by
    rw [least,dif_pos h,min_eq_right (hmin h)]
  constructor
  · rintro ⟨⟨h,h1,h2⟩,hc⟩
    rw [hle h,le_least (hmin h)] at hc
    refine ⟨h,h1,h2,?_⟩
    intro r hr
    obtain ⟨hs,hrk⟩ := mem_filter.mp hr
    have pr := (w.small r hs).1
    rcases pr.dvd_mul.mp (show r ∣ key (p,T) * (k/key (p,T)) by
      rw [Nat.mul_div_cancel' hd]
      exact hrk) with he | he
    · rcases ((factors w hm).2.2 r pr).mp he with e | e
      · change r = p at e
        rcases mem_insert.mp (sub_choices _ _ hp) with h1 | h1
        · exact (pr.ne_one (e.trans h1)).elim
        exact (w.sep _ h1 (e ▸ hs)).elim
      exact min'_le _ _ e
    exact hc _ (mem_filter.mpr ⟨hs,he⟩)
  · rintro ⟨h,h1,h2,h3⟩
    refine ⟨⟨h,h1,h2⟩,?_⟩
    rw [hle h,le_least (hmin h)]
    intro r hr
    obtain ⟨hs,hr'⟩ := mem_filter.mp hr
    exact h3 r (mem_filter.mpr ⟨hs,hr'.trans (Nat.div_dvd_of_dvd hd)⟩)

private lemma rough_split (k : ℕ) :
    roughWeight (divs w.S) (divs w.B) k =
      low w.S w.B Y k + high w.S w.B Y N k := by
  have hm := marked_poly (divs w.B k)
    (fun p hp => (w.med _ (mem_filter.mp hp).1).1)
  have hh : roughWeight (divs w.S) (divs w.B) k =
      (1 - ((divs w.B k).card : ℝ) + ((divs w.B k).card.choose 2 : ℝ)) *
        (if divs w.S k = ∅ then (1:ℝ) else 0) := by
    unfold roughWeight
    split <;> simp
  unfold low high
  rw [hh,← hm,sum_mul,fold_part w,fold_part w,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_add]
  congr 1
  have hi := info_mark w (sub_choices _ _ hp)
  have hR : 2 ≤ limit Y p := by
    change 1 < ⌈Y / (p:ℝ)⌉₊
    rw [Nat.lt_ceil,Nat.cast_one]
    exact (one_lt_div (by exact_mod_cast hi.1 : (0:ℝ) < p)).mpr hi.2.2.1
  conv_lhs => unfold divs
  rw [indicator_empty_eq_below_add_cross _ _ hR
    (fun t ht => (w.small _ (mem_filter.mp ht).1).1.pos)]
  congr 1
  · simp only [belowThresholdMobius,le_refl,and_true,divs]
  · unfold firstCrossMobius
    apply sum_congr _ (fun _ _ => rfl)
    ext T
    simp only [mem_filter]
    exact and_congr_right fun ht => (jump_iff w hp ht).symm

private lemma delete_split {k : ℕ} (hk : 0 < k) :
    filteredRoughWeight (divs w.S) (divs w.B) (divs w.I) k =
      low w.S w.B Y k + high w.S w.B Y N k -
      layer w.I id id (fun _ => 1) (fun _ => 1)
        (fun u => least N (divs w.I u)) (fun _ => {1})
        (fun u _ => roughWeight (divs w.S) (divs w.B) u) k := by
  have inv (p : ℕ) (hp : p ∈ w.I) (hd : p ∣ k) (S : Finset ℕ)
      (h : ∀ r ∈ S, r.Prime) (hn : p ∉ S) : divs S k = divs S (k/p) := by
    ext r
    simp only [divs,mem_filter]
    refine and_congr_right fun hr => ⟨fun h1 => ?_,
      fun h1 => h1.trans (Nat.div_dvd_of_dvd hd)⟩
    have he := (Nat.coprime_primes (h _ hr) (w.del _ hp).1).mpr
      (show r ≠ p from fun e => hn (e ▸ hr))
    exact he.dvd_of_dvd_mul_left (show r ∣ p * (k/p) by
      rw [Nat.mul_div_cancel' hd]
      exact h1)
  have hw (p : ℕ) (hp : p ∈ w.I) (hd : p ∣ k) :
      roughWeight (divs w.S) (divs w.B) k =
        roughWeight (divs w.S) (divs w.B) (k/p) := by
    unfold roughWeight
    rw [inv p hp hd w.S (fun r hr => (w.small _ hr).1) (w.away _ hp).1,
      inv p hp hd w.B (fun r hr => (w.med _ hr).1) (w.away _ hp).2]
  rw [filteredRoughWeight_eq_sub]
  have ht := rough_weight_delete_interval_identity hk w.I
    (fun r hr => (w.del _ hr).1) _ hw
  change (if (divs w.I k).Nonempty then
    roughWeight (divs w.S) (divs w.B) k else 0) = _ at ht
  rw [ht,rough_split w k]
  congr 1
  unfold layer
  refine sum_congr rfl fun p hp => ?_
  have hm := (w.del _ (mem_filter.mp hp).1).2.1
  simp [id_eq,le_least hm,divs,Finset.filter_singleton]

private lemma short_key {p d : ℕ} (hp : p ∈ choices w.B)
    (hd : d < limit Y p) :
    ((p*d:ℕ):ℝ) < Y := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (info_mark w hp).1
  rw [Nat.cast_mul,mul_comm]
  exact (lt_div_iff₀ hp0).mp (Nat.lt_ceil.mp hd)

private lemma jumped {a : Head}
    (ha : a ∈ (heads w.S w.B).filter (jump Y)) :
    good N Y Z (key a) := by
  obtain ⟨hh,h,h1,h2⟩ := mem_filter.mp ha
  obtain ⟨hp,ht⟩ := mem_product.mp hh
  have hm := w.small _ (mem_powerset.mp ht (min'_mem _ h))
  have hpos : (0:ℝ) < a.1 := by exact_mod_cast (info_mark w hp).1
  have hkey : (key a : ℝ) ≤ Z := by
    have he : key a =
        (a.1 * setProd (a.2.erase (a.2.min' h))) * a.2.min' h := by
      rw [key,mul_assoc]
      exact congrArg (a.1 * ·)
        (prod_erase_mul a.2 (fun n : ℕ => n) (min'_mem _ h)).symm
    rw [he,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right
      (short_key w hp h2).le (Nat.cast_nonneg _)).trans hm.2.2
  refine ⟨mem_Ioc.mpr ⟨(factors w hh).1,
    by exact_mod_cast hkey.trans w.hz⟩,(factors w hh).2.1,?_,hkey⟩
  rw [key,Nat.cast_mul,mul_comm]
  exact (div_le_iff₀ hpos).mp (Nat.ceil_le.mp h1)

private lemma prefix_form :
    ∃ c : ℕ → ℝ, (∀ d ∈ Ioc 0 ⌊D⌋₊, |c d| ≤ 34) ∧
      ∀ k, low w.S w.B Y k =
        ∑ d ∈ (Ioc 0 ⌊D⌋₊).filter (fun d => d ∣ k), c d := by
  let L := (heads w.S w.B).filter (fun a => setProd a.2 < limit Y a.1)
  let H := (L ×ˢ choices w.B).filter (fun z => z.2 ≤ cap z.1.1)
  let f (z : Head × ℕ) := key z.1 * z.2
  let b (z : Head × ℕ) := coef z.1 * sgn z.2
  let c (d : ℕ) := ∑ z ∈ H.filter (fun z => f z = d), b z
  have hm (z : Head × ℕ) (hz : z ∈ H) : f z ∈ Ioc 0 ⌊D⌋₊ := by
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨ha,hd⟩ := mem_filter.mp hl
    have hs := short_key w (mem_product.mp ha).1 hd
    have hi := info_mark w hr
    refine mem_Ioc.mpr
      ⟨Nat.mul_pos (factors w ha).1 hi.1,Nat.le_floor ?_⟩
    change ((key z.1 * z.2 : ℕ) : ℝ) ≤ D
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg _)).trans hi.2.2.2
  refine ⟨c,?_,?_⟩
  · intro d hd
    have hn := (mem_Ioc.mp hd).2.trans w.levelBound
    have hcard : (H.filter (fun z => f z = d)).card ≤ 34 := by
      refine le_trans ?_ (mark_count w (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,hn⟩))
      apply card_le_card_of_injOn Prod.snd
      · intro z hz
        obtain ⟨h,e⟩ := mem_filter.mp hz
        have hr := (mem_product.mp (mem_filter.mp h).1).2
        rcases mem_insert.mp hr with hr | hr
        · exact mem_insert.mpr (.inl hr)
        · refine mem_insert.mpr (.inr (mem_filter.mpr ⟨hr,?_⟩))
          rw [← e]
          exact dvd_mul_left _ _
      · intro z hz t ht he
        obtain ⟨hz',ez⟩ := mem_filter.mp hz
        obtain ⟨ht',et⟩ := mem_filter.mp ht
        obtain ⟨ha,hr⟩ := mem_product.mp (mem_filter.mp hz').1
        have ha' := (mem_product.mp (mem_filter.mp ht').1).1
        have eq := ez.trans et.symm
        change key z.1 * z.2 = key t.1 * t.2 at eq
        rw [← he] at eq
        exact Prod.ext (key_inj w (mem_filter.mp ha).1 (mem_filter.mp ha').1
          (mul_right_cancel₀ (info_mark w hr).1.ne' eq)) he
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [b,abs_mul,abs_coef,abs_sgn,mul_one,sum_const,nsmul_eq_mul]
      using (show ((H.filter (fun z => f z = d)).card:ℝ) ≤ 34 by
        exact_mod_cast hcard)
  · intro k
    have hf : (∑ d ∈ (Ioc 0 ⌊D⌋₊).filter (fun d => d ∣ k), c d) =
        ∑ z ∈ H, if f z ∣ k then b z else 0 := by
      rw [sum_filter,← sum_fiberwise_of_maps_to hm
        (fun z => if f z ∣ k then b z else 0)]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : d ∣ k
      · rw [if_pos hd]
        refine sum_congr rfl fun z hz => ?_
        rw [(mem_filter.mp hz).2,if_pos hd]
      · rw [if_neg hd]
        symm
        refine sum_eq_zero fun z hz => ?_
        rw [(mem_filter.mp hz).2,if_neg hd]
    rw [hf]
    change layer L key (fun _ => 0) (fun a => cap a.1) coef (fun _ => 0)
      (fun u => choices (divs w.B u)) (fun _ => sgn) k = _
    unfold layer H
    rw [sum_filter (s := L),sum_filter (s := L ×ˢ choices w.B),sum_product]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : key a ∣ k
    · rw [if_pos ha,if_pos (le_refl 0)]
      have he : choices (divs w.B (k/key a)) =
          (choices w.B).filter (fun r => r ∣ k/key a) := by
        ext r
        simp only [divs,choices,mem_insert,mem_filter]
        by_cases e : r = 1
        · simp [e]
        · simp [e]
      dsimp only
      rw [he,filter_filter,sum_filter,mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases hb : r ≤ cap a.1 <;> by_cases hd : key a * r ∣ k <;>
        simp [b,f,Nat.dvd_div_iff_mul_dvd ha,hb,hd]
    · rw [if_neg ha]
      symm
      refine sum_eq_zero fun r _ => ?_
      have hne : ¬ key a * r ∣ k :=
        fun h => ha ((dvd_mul_right _ _).trans h)
      simp [f,hne]

private lemma polynomial_eq (n : ℕ) :
    modelPolynomial n = 1 - (n:ℝ) + (n.choose 2 : ℝ) := by
  by_cases h : n = 0
  · subst n
    norm_num [modelPolynomial]
  rw [modelPolynomial,if_neg h,
    sieve_weight_poly_eq_choose_pred (Nat.one_le_iff_ne_zero.mpr h)]

private lemma polynomial_bound {n : ℕ} (hn : n ≤ 33) :
    modelPolynomial n ≤ 1000 := by
  unfold modelPolynomial
  split
  · norm_num
  · exact_mod_cast (Nat.choose_le_choose 2
      (show n-1 ≤ 32 by omega)).trans
      (by decide : Nat.choose 32 2 ≤ 1000)

private def prefix_test (N : ℕ) (D : ℝ) (F : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ c : ℕ → ℝ, (∀ d ∈ Ioc 0 ⌊D⌋₊, |c d| ≤ 34) →
    |∑ k ∈ Ioc 0 N,
      (∑ d ∈ (Ioc 0 ⌊D⌋₊).filter (fun d => d ∣ k), c d) * F k| ≤ E

private lemma frame_estimate {F : ℕ → ℝ} {E A : ℝ}
    (hF : ∀ k, F k ≠ 0 → k ∈ Ioc 0 N)
    (hE : 0 ≤ E) (ht : tests N Y Z F E) (hp : prefix_test N D F A) :
    |∑ k ∈ Ioc 0 N,
      filteredRoughWeight (divs w.S) (divs w.B) (divs w.I) k * F k| ≤
      A + 2 * (loss N * (loss N * E)) := by
  obtain ⟨c,hc,hc'⟩ := prefix_form w
  have h1 : |∑ k ∈ Ioc 0 N, low w.S w.B Y k * F k| ≤ A := by
    simp_rw [hc']
    exact hp c hc
  have h2 : |∑ k ∈ Ioc 0 N, high w.S w.B Y N k * F k| ≤
      loss N * (loss N * E) := by
    unfold high part
    apply layer_estimate hF hE ht
    · exact fun _ ha _ hb => key_inj w (mem_filter.mp ha).1 (mem_filter.mp hb).1
    · exact fun _ h => jumped w h
    · exact fun _ _ => least_le _ _
    · intro a ha
      have h := (info_mark w (mem_product.mp (mem_filter.mp ha).1).1).2.1
      exact max_le w.hn ((Nat.sub_le _ _).trans h)
    · exact fun a _ => (abs_coef a).le
    · exact fun u => least_le _ _
    · exact fun _ h => mark_count w h
    · exact fun u _ r hr => (info_mark w (sub_choices _ _ hr)).2.1
    · exact fun _ _ r _ => (abs_sgn r).le.trans (by norm_num)
  let G := layer w.I id id (fun _ => 1) (fun _ => 1)
    (fun u => least N (divs w.I u)) (fun _ => {1})
    (fun u _ => roughWeight (divs w.S) (divs w.B) u)
  have h3 : |∑ k ∈ Ioc 0 N, G k * F k| ≤ loss N * (loss N * E) := by
    unfold G
    apply layer_estimate hF hE ht
    · exact Set.injOn_id _
    · intro p h
      obtain ⟨pr,hb,hs⟩ := w.del p h
      exact ⟨mem_Ioc.mpr ⟨pr.pos,hb⟩,pr.squarefree,hs⟩
    · exact fun p h => (w.del p h).2.1
    · exact fun _ _ => w.hn
    · simp
    · exact fun u => least_le _ _
    · simp
    · intro _ _ r h
      rw [mem_singleton.mp h]
      exact w.hn
    · intro u hu _ _
      rw [abs_of_nonneg (roughWeight_nonneg _ _ _),roughWeight]
      split
      · rw [← polynomial_eq]
        exact polynomial_bound (w.cnt u hu)
      · norm_num
  have he :
      (∑ k ∈ Ioc 0 N,
        filteredRoughWeight (divs w.S) (divs w.B) (divs w.I) k * F k) =
      (∑ k ∈ Ioc 0 N, low w.S w.B Y k * F k) +
      (∑ k ∈ Ioc 0 N, high w.S w.B Y N k * F k) -
      ∑ k ∈ Ioc 0 N, G k * F k := by
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [delete_split w (mem_Ioc.mp hk).1,sub_mul,add_mul]
  rw [he]
  exact (abs_sub _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq
      (by ring))

end

private lemma many_factors {x m : ℕ} (hx : 1 < (x:ℝ))
    (hm : 0 < m) (hu : m ≤ x^3) (T : Multiset ℕ) (hd : T.prod ∣ m)
    (hl : ∀ p ∈ T, (x:ℝ) ^ (1/11:ℝ) < p) : T.card ≤ 33 := by
  have aux (V : Multiset ℕ) (hv : ∀ p ∈ V, (x:ℝ) ^ (1/11:ℝ) < p) :
      ((x:ℝ) ^ (1/11:ℝ)) ^ V.card ≤ V.prod := by
    induction V using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.card_cons,Multiset.prod_cons,Nat.cast_mul,pow_succ']
      exact mul_le_mul (hv _ (Multiset.mem_cons_self _ _)).le
        (ih (fun p h => hv p (Multiset.mem_cons_of_mem h)))
        (by positivity) (by positivity)
  have h := (aux T hl).trans (show (T.prod : ℝ) ≤ (x:ℝ)^3 by
    exact_mod_cast (Nat.le_of_dvd hm hd).trans hu)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x),
    ← Real.rpow_natCast (x:ℝ) 3,Real.rpow_le_rpow_left_iff hx] at h
  have hh : (T.card : ℝ) ≤ 33 := by
    push_cast at h
    linarith
  exact_mod_cast hh

private lemma prime_count {x m : ℕ} (hx : 1 < (x:ℝ))
    (hm : m ∈ Ioc 0 (x^2)) (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ p ∣ m ∧ (x:ℝ) ^ (1/11:ℝ) < p) :
    T.card ≤ 33 := by
  obtain ⟨h,h'⟩ := mem_Ioc.mp hm
  have hx' : 1 < x := by exact_mod_cast hx
  apply many_factors hx h
    (h'.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))) T.val
  · rw [Finset.prod_val]
    exact prod_primes_dvd m (fun p he => (hp p he).1.prime)
      (fun p he => (hp p he).2.1)
  · exact fun p he => (hp p he).2.2

private lemma divisor_count {x m : ℕ} (hx : 1 < (x:ℝ))
    (hm : 0 < m) (hu : m ≤ x^3) (T : Finset ℕ)
    (ht : ∀ k ∈ T, k ∣ m ∧ ∀ p ∈ k.primeFactors,
      (x:ℝ) ^ (1/11:ℝ) < p) : T.card ≤ 2^33 := by
  let V := (m.primeFactorsList : Multiset ℕ).filter
    (fun (p : ℕ) => (x:ℝ) ^ (1/11:ℝ) < (p : ℝ))
  have hd : V.prod ∣ m := by
    have h := Multiset.prod_dvd_prod_of_le
      (show V ≤ (m.primeFactorsList : Multiset ℕ) from Multiset.filter_le _ _)
    simpa only [Multiset.prod_coe,Nat.prod_primeFactorsList hm.ne'] using h
  have hc := many_factors hx hm hu V hd
    (fun _ h => (Multiset.mem_filter.mp h).2)
  calc
    _ ≤ V.powerset.toFinset.card := by
      apply card_le_card_of_injOn (fun k : ℕ => (k.primeFactorsList : Multiset ℕ))
      · intro k hk
        rw [Finset.mem_coe,Multiset.mem_toFinset,Multiset.mem_powerset]
        refine Multiset.le_filter.mpr ⟨Multiset.coe_le.mpr
          (Nat.primeFactorsList_sublist_of_dvd (ht k hk).1 hm.ne').subperm,?_⟩
        intro p h
        exact (ht k hk).2 _ (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
          (Multiset.mem_coe.mp h))
      · intro a ha b hb he
        have h := congrArg Multiset.prod he
        simpa only [Multiset.prod_coe,
          Nat.prod_primeFactorsList (ne_zero_of_dvd_ne_zero hm.ne' (ht a ha).1),
          Nat.prod_primeFactorsList (ne_zero_of_dvd_ne_zero hm.ne' (ht b hb).1)]
          using h
    _ ≤ V.powerset.card := Multiset.toFinset_card_le _
    _ ≤ _ := by
      rw [Multiset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) hc

private abbrev expo (x : ℕ) := fourthPrimeExponent (x:ℝ)

private abbrev cut (A : ℝ) := 1/2 - 2*A

private abbrev level (x : ℕ) := (x:ℝ) ^ (49/100:ℝ)

private def kept (x j k : ℕ) :=
  if modelPass x j k then modelPolynomial (modelMarks x j k).card else 0

private lemma ratio_one : 1 < modelRatio := by
  norm_num [modelRatio]

private lemma sizes {x j : ℕ} (hx : 1 < (x:ℝ))
    (hj : j < modelBlockCount x) :
    (x:ℝ) ≤ modelBlockScale x j ∧
    modelBlockScale x j ≤ (x:ℝ) ^ (6/5:ℝ) ∧
    0 < modelA x j ∧ modelA x j < 21/100 ∧
    1/11 < cut (modelA x j) := by
  have h := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have h1 : (x:ℝ) ≤ modelBlockScale x j :=
    le_mul_of_one_le_right h.le (one_le_pow₀ ratio_one.le)
  have h2 : modelBlockScale x j ≤ (x:ℝ) ^ (6/5:ℝ) := by
    rw [show (6/5:ℝ) = 1 + 1/5 by norm_num,Real.rpow_add h,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ((modelBlockCount_spec x).2 j hj).le h.le
  have h3 := Real.log_le_log (h.trans_le h1) h2
  rw [Real.log_rpow h] at h3
  have hu := (div_le_iff₀ hl).mpr h3
  have hd := (one_le_div hl).mpr (Real.log_le_log h h1)
  refine ⟨h1,h2,?_⟩
  unfold cut modelA fixedEtaValue
  constructor
  · linarith
  constructor <;> linarith

private lemma expo_le {x p : ℕ} (hx : 1 < (x:ℝ))
    (hp : p.Prime) (a : ℝ) :
    expo x p ≤ a ↔ (p:ℝ) ≤ (x:ℝ)^a :=
  (div_le_iff₀ (Real.log_pos hx)).trans
    (Real.le_rpow_iff_log_le (by exact_mod_cast hp.pos)
      (zero_lt_one.trans hx)).symm

private lemma expo_lt {x p : ℕ} (hx : 1 < (x:ℝ))
    (hp : p.Prime) (a : ℝ) :
    expo x p < a ↔ (p:ℝ) < (x:ℝ)^a :=
  (div_lt_iff₀ (Real.log_pos hx)).trans
    (Real.lt_rpow_iff_log_lt (by exact_mod_cast hp.pos)
      (zero_lt_one.trans hx)).symm

private lemma large_prime {x j p : ℕ} (hx : 1 < (x:ℝ))
    (hj : j < modelBlockCount x) (hp : p.Prime)
    (h : cut (modelA x j) < expo x p) :
    (x:ℝ) ^ (1/11:ℝ) < p :=
  lt_of_not_ge fun e => (not_le_of_gt ((sizes hx hj).2.2.2.2.trans h))
    ((expo_le hx hp _).mpr e)

private def bin (x : ℕ) (P : ℕ → Prop) :=
  (Ioc 0 (x^2)).filter fun p => p.Prime ∧ P p

private lemma mem_bin' {x : ℕ} {P : ℕ → Prop} {p : ℕ} (hp : p ∈ bin x P) :
    p ∈ Ioc 0 (x^2) ∧ p.Prime ∧ P p := by
  unfold bin at hp
  exact ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2⟩

private lemma in_bin {x k p : ℕ} (hk : k ∈ Ioc 0 (x^2)) (P : ℕ → Prop) :
    p ∈ divs (bin x P) k ↔ p ∈ k.primeFactors ∧ P p := by
  obtain ⟨h0,h1⟩ := mem_Ioc.mp hk
  simp only [divs,bin,mem_filter,mem_Ioc,Nat.mem_primeFactors]
  exact ⟨fun h => ⟨⟨h.1.2.1,h.2,h0.ne'⟩,h.1.2.2⟩,
    fun h => ⟨⟨⟨h.1.1.pos,(Nat.le_of_dvd h0 h.1.2.1).trans h1⟩,
      h.1.1,h.2⟩,h.1.2.1⟩⟩

private lemma kept_eq {x j k : ℕ} (hk : k ∈ Ioc 0 (x^2)) :
    kept x j k =
    filteredRoughWeight
      (divs (bin x (fun p => expo x p ≤ cut (modelA x j))))
      (divs (bin x (fun p =>
        cut (modelA x j) < expo x p ∧ expo x p < modelA x j)))
      (divs (bin x (fun p => cut (modelA x j) < expo x p ∧
        modelA x j ≤ expo x p ∧ expo x p ≤ 1/2-modelA x j))) k := by
  let A := modelA x j
  let S := bin x (fun p => expo x p ≤ cut A)
  let B := bin x (fun p => cut A < expo x p ∧ expo x p < A)
  let I := bin x (fun p =>
    cut A < expo x p ∧ A ≤ expo x p ∧ expo x p ≤ 1/2-A)
  have he : modelPass x j k ↔ divs S k = ∅ ∧ ¬(divs I k).Nonempty := by
    constructor
    · intro h
      constructor
      · apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨h1,h2⟩ := (in_bin hk _).mp hp
        exact (not_le_of_gt (h p h1).1) h2
      · rintro ⟨p,hp⟩
        obtain ⟨h1,_,h2,h3⟩ := (in_bin hk _).mp hp
        exact (h p h1).2.elim (not_lt.mpr h2) (not_lt.mpr h3)
    · rintro ⟨hS,hI⟩ p hp
      have hl : cut A < expo x p := by
        apply lt_of_not_ge
        intro e
        have hh : p ∈ divs S k := (in_bin hk _).mpr ⟨hp,e⟩
        rw [hS] at hh
        exact notMem_empty _ hh
      refine ⟨hl,or_iff_not_imp_left.mpr fun e => lt_of_not_ge fun e' => ?_⟩
      exact hI ⟨p,(in_bin hk _).mpr ⟨hp,hl,le_of_not_gt e,e'⟩⟩
  change kept x j k = filteredRoughWeight (divs S) (divs B) (divs I) k
  unfold kept filteredRoughWeight roughWeight
  by_cases h : modelPass x j k
  · obtain ⟨hs,hi⟩ := he.mp h
    have hm : divs B k = modelMarks x j k := by
      ext p
      rw [show B = bin x (fun p =>
        cut A < expo x p ∧ expo x p < A) from rfl,
        in_bin hk,modelMarks,mem_filter]
      exact ⟨fun e => ⟨e.1,e.2.2⟩,
        fun e => ⟨e.1,(h p e.1).1,e.2⟩⟩
    rw [if_pos h,if_neg hi,if_pos hs,hm,polynomial_eq]
  · rw [if_neg h]
    split
    · rfl
    · rename_i hi
      rw [if_neg (fun hs => h (he.mpr ⟨hs,hi⟩))]

private lemma frame_exists {x j : ℕ} (hx : 1 < (x:ℝ))
    (hj : j < modelBlockCount x) :
    ∃ w : Frame (x^2) (level x) ((x:ℝ)^modelA x j)
        ((x:ℝ)^(1/2-modelA x j)),
      ∀ k ∈ Ioc 0 (x^2), kept x j k =
        filteredRoughWeight (divs w.S) (divs w.B) (divs w.I) k := by
  let A := modelA x j
  obtain ⟨_,_,h0,h1,_⟩ := sizes hx hj
  have h := zero_lt_one.trans hx
  have h2 (a : ℝ) (ha : a ≤ 2) : (x:ℝ)^a ≤ ((x^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by push_cast; exact ha)
  have hd : (x:ℝ)^A ≤ level x :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by dsimp [A]; linarith)
  have hn : 1 ≤ x := by exact_mod_cast hx.le
  refine ⟨⟨bin x (fun p => expo x p ≤ cut A),
    bin x (fun p => cut A < expo x p ∧ expo x p < A),
    bin x (fun p => cut A < expo x p ∧ A ≤ expo x p ∧ expo x p ≤ 1/2-A),
    one_le_pow₀ hn,Real.one_lt_rpow hx h0,hd,
    Nat.floor_le_of_le (h2 (49/100) (by norm_num)),
    h2 _ (by linarith),?_,?_,?_,?_,?_,?_⟩,
    fun _ hk => kept_eq hk⟩
  · intro p hp
    obtain ⟨hi,pr,he⟩ := mem_bin' hp
    refine ⟨pr,(mem_Ioc.mp hi).2,?_⟩
    refine (mul_le_mul_of_nonneg_left ((expo_le hx pr _).mp he)
      (by positivity)).trans ?_
    rw [← Real.rpow_add h,show A + cut A = 1/2-A by unfold cut; ring]
  · intro p hp
    obtain ⟨hi,pr,_,he⟩ := mem_bin' hp
    have hu := (expo_lt hx pr _).mp he
    refine ⟨pr,(mem_Ioc.mp hi).2,hu,?_⟩
    refine (mul_le_mul_of_nonneg_left hu.le (by positivity)).trans ?_
    rw [← Real.rpow_add h]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by dsimp [A]; linarith)
  · intro p hp
    obtain ⟨hi,pr,_,hl,hu⟩ := mem_bin' hp
    exact ⟨pr,(mem_Ioc.mp hi).2,le_of_not_gt fun e => (not_lt.mpr hl)
      ((expo_lt hx pr _).mpr e),(expo_le hx pr _).mp hu⟩
  · intro p hp hs
    exact (not_le_of_gt (mem_bin' hp).2.2.1) (mem_bin' hs).2.2
  · intro p hp
    obtain ⟨_,_,hl,ht,_⟩ := mem_bin' hp
    exact ⟨fun hs => (not_le_of_gt hl) (mem_bin' hs).2.2,
      fun hb => (not_lt.mpr ht) (mem_bin' hb).2.2.2⟩
  · intro u hu
    apply prime_count hx hu
    intro p hp
    obtain ⟨hp',hdv⟩ := mem_filter.mp hp
    obtain ⟨_,pr,hl,_⟩ := mem_bin' hp'
    exact ⟨pr,hdv,large_prime hx hj pr hl⟩

private lemma post_eq (x k : ℕ) :
    postWeight x k =
      ∑ j ∈ range (modelBlockCount x), modelWindow x j k * kept x j k := by
  unfold postWeight kept
  refine sum_congr rfl fun j _ => ?_
  by_cases h : modelPass x j k <;> simp [h]

private lemma post_pos (x k : ℕ) : 0 ≤ postWeight x k := by
  rw [post_eq]
  refine sum_nonneg fun j _ => mul_nonneg
    (((smoothModulusWeight_properties ratio_one).2.1 _).1) ?_
  unfold kept modelPolynomial
  split_ifs <;> positivity

private lemma post_data {x k : ℕ} (hx : 1 < (x:ℝ))
    (hk : k ∈ modelModuli x) :
    (∀ p ∈ k.primeFactors, (x:ℝ)^(1/11:ℝ) < p) ∧
    postWeight x k ≤ 1000 := by
  obtain ⟨hi,hne⟩ := mem_filter.mp hk
  have h0 := (mem_Ioc.mp hi).1
  have hk' : k ∈ Ioc 0 (x^2) :=
    mem_Ioc.mpr ⟨(Nat.zero_le x).trans_lt h0,(mem_Ioc.mp hi).2⟩
  have hl (p : ℕ) (hp : p ∈ k.primeFactors) : (x:ℝ)^(1/11:ℝ) < p := by
    unfold postWeight at hne
    obtain ⟨j,hj,h⟩ := exists_ne_zero_of_sum_ne_zero hne
    split at h
    · rename_i hm
      exact large_prime hx (mem_range.mp hj)
        (Nat.prime_of_mem_primeFactors hp) (hm p hp).1
    · exact (h rfl).elim
  have hc := prime_count hx hk' k.primeFactors (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,(Nat.mem_primeFactors.mp hp).2.1,hl _ hp⟩)
  have ht : (∑ j ∈ range (modelBlockCount x), modelWindow x j k) ≤ 1 := by
    unfold modelWindow modelBlockScale
    simp_rw [← div_div]
    rw [sum_smoothModulusWeight_eq (zero_lt_one.trans ratio_one)]
    unfold modulusStep
    exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans
      (Real.smoothTransition.le_one _)
  refine ⟨hl,?_⟩
  rw [post_eq]
  refine le_trans ?_ (show
    (∑ j ∈ range (modelBlockCount x), modelWindow x j k) * 1000 ≤ 1000
    by linarith only [ht])
  rw [sum_mul]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
    (((smoothModulusWeight_properties ratio_one).2.1 _).1)
  unfold kept
  split
  · exact polynomial_bound ((card_filter_le _ _).trans hc)
  · norm_num

private abbrev blur : ℝ := 1 / 100000000000000000000

private lemma hit_weight {x n : ℕ} (hx : 5 ≤ x) (hn : n ∈ innerBlock x) :
    (∑ k ∈ (modelModuli x).filter (fun k => k ∣ n^2+1),
      Real.log k * postWeight x k) ≤
      (2^33:ℝ) * (2000 * Real.log x) := by
  have h : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hu : n^2 + 1 ≤ x^3 := by
    have ha := Nat.pow_le_pow_left (mem_Ioc.mp hn).2 2
    have hb := Nat.mul_le_mul_right (x^2) hx
    nlinarith [show 1 ≤ x^2 by nlinarith]
  let T := (modelModuli x).filter (fun k => k ∣ n^2+1)
  have hc := divisor_count h (Nat.succ_pos _) hu T (fun k hk =>
    ⟨(mem_filter.mp hk).2,(post_data h (mem_filter.mp hk).1).1⟩)
  calc
    _ ≤ ∑ _k ∈ T, 2000 * Real.log (x:ℝ) := by
      apply sum_le_sum
      intro k hk
      have hm := (mem_filter.mp hk).1
      obtain ⟨h0,h1⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      have hl : Real.log k ≤ 2 * Real.log (x:ℝ) := by
        have he := Real.log_le_log (show (0:ℝ) < k by
          exact_mod_cast (Nat.zero_le _).trans_lt h0)
          (show (k:ℝ) ≤ (x:ℝ)^2 by exact_mod_cast h1)
        simpa only [Real.log_pow,Nat.cast_ofNat] using he
      have ht := mul_le_mul hl (post_data h hm).2 (post_pos x k)
        (mul_nonneg (by norm_num) (Real.log_natCast_nonneg x))
      linarith only [ht]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (mul_nonneg (by norm_num) (Real.log_natCast_nonneg x))

private def discrepancy (w : 𝓢(ℝ,ℂ)) (x k : ℕ) :=
  (smoothedCount w x k).re - ((∫ t, (w t).re) * x) * (rho k:ℝ) / k

private def totalErr (w : 𝓢(ℝ,ℂ)) (x : ℕ) :=
  ∑ k ∈ modelModuli x,
    discrepancy w x k * (Real.log k * postWeight x k)

private lemma envelope (w : 𝓢(ℝ,ℂ))
    (hw : ∀ t, (w t).re = smoothWindow blur t)
    (hs : Function.support (w : ℝ → ℂ) ⊆ Set.Ioc 1 2)
    (hi : (∫ t, (w t).re) ≤ 1)
    {x : ℕ} (hx : 100000000000000000000 ≤ x) :
    sievedRawMass x - M_model x ≤
      totalErr w x + 1/4000 * innerBudget x := by
  let f (n : ℕ) := 1 - smoothWindow blur ((n:ℝ)/x)
  let W (k : ℕ) := Real.log k * postWeight x k
  have hx' : 0 < x := by omega
  have hf (n : ℕ) : 0 ≤ f n :=
    sub_nonneg.mpr (smooth_window_mem_unit _ _).2
  have hterm (k : ℕ) :
      (quadHitCount x k:ℝ) - (smoothedCount w x k).re =
        ∑ n ∈ (innerBlock x).filter (fun n => k ∣ n^2+1), f n := by
    rw [smoothedCount_eq_nat_block w hx' k hs,← sum_filter,Complex.re_sum]
    unfold quadHitCount innerBlock f
    simp only [hw,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  have he : sievedRawMass x - M_model x - totalErr w x ≤
      ∑ k ∈ modelModuli x, ∑ n ∈ innerBlock x,
        if k ∣ n^2+1 then f n * W k else 0 := by
    unfold sievedRawMass M_model totalErr
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [← sum_filter,← sum_mul,← hterm]
    have hW : 0 ≤ W k :=
      mul_nonneg (Real.log_natCast_nonneg k) (post_pos _ _)
    have ht := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) x))
        (Nat.cast_nonneg (α := ℝ) (rho k))) (Nat.cast_nonneg (α := ℝ) k)) hW
    dsimp only [discrepancy,W] at ht ⊢
    have hlin :
        ((quadHitCount x k : ℝ) - (smoothedCount w (x : ℝ) k).re) * (Real.log (k : ℝ) * postWeight x k) -
          ((quadHitCount x k : ℝ) * Real.log (k : ℝ) * postWeight x k -
            (x : ℝ) * (rho k : ℝ) / (k : ℝ) * Real.log (k : ℝ) * postWeight x k -
            ((smoothedCount w (x : ℝ) k).re - (∫ t, (w t).re) * (x : ℝ) * (rho k : ℝ) / (k : ℝ)) *
              (Real.log (k : ℝ) * postWeight x k)) =
        1 * (x : ℝ) * (rho k : ℝ) / (k : ℝ) * (Real.log (k : ℝ) * postWeight x k) -
          (∫ t, (w t).re) * (x : ℝ) * (rho k : ℝ) / (k : ℝ) * (Real.log (k : ℝ) * postWeight x k) := by ring
    linarith only [ht, hlin]
  rw [sum_comm] at he
  apply sub_le_iff_le_add'.mp
  let C := (2^33:ℝ) * (2000 * Real.log x)
  have hc : 0 ≤ C := mul_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg x))
  refine he.trans ?_
  calc
    _ ≤ ∑ n ∈ innerBlock x, f n * C := by
      refine sum_le_sum fun n hn => ?_
      rw [← sum_filter,← mul_sum]
      exact mul_le_mul_of_nonneg_left (hit_weight (by omega) hn) (hf n)
    _ = (∑ n ∈ innerBlock x, f n) * C := (sum_mul _ _ _).symm
    _ ≤ (2*blur*(x:ℝ)+2) * C := mul_le_mul_of_nonneg_right
      (smooth_window_sample_loss (by norm_num [blur] : 0 < blur)
        (by norm_num [blur]) hx') hc
    _ ≤ _ := by
      have hxr : (100000000000000000000:ℝ) ≤ x := by exact_mod_cast hx
      have ht : (2*blur*(x:ℝ)+2) * (2^33 * 2000) ≤ 1/4000 * (x:ℝ) := by
        norm_num [blur]
        linarith
      unfold C innerBudget
      linarith only [mul_le_mul_of_nonneg_right ht (Real.log_natCast_nonneg x)]

private def bridgeKernel (w : 𝓢(ℝ,ℂ)) (x : ℕ) (P : ℝ) (k : ℕ) :=
  fsixWindowWeight (5/4) P k * discrepancy w x k

private lemma total_eq (w : 𝓢(ℝ,ℂ)) {x : ℕ} (hx : 1 < (x:ℝ)) :
    totalErr w x =
      ∑ j ∈ range (modelBlockCount x), ∑ k ∈ Ioc 0 (x^2),
        kept x j k * bridgeKernel w x (modelBlockScale x j) k := by
  let f (k : ℕ) := discrepancy w x k * (Real.log k * postWeight x k)
  have hs : modelModuli x ⊆ Ioc 0 (x^2) := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hl,hu⟩
  have hz (k : ℕ) (hk : k ∈ Ioc 0 (x^2)) (hn : k ∉ modelModuli x) :
      f k = 0 := by
    have he : postWeight x k = 0 := by
      by_contra h
      apply hn
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,(mem_Ioc.mp hk).2⟩,h⟩
      rw [post_eq] at h
      obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero h
      have h1 := mem_range.mp hj
      have h2 := modelWindow_support
        (show 0 < x by exact_mod_cast zero_lt_one.trans hx)
        h1 (left_ne_zero_of_mul hj')
      exact_mod_cast (sizes hx h1).1.trans_lt h2.1
    simp [f,he]
  refine (sum_subset hs hz).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  dsimp only [f]
  rw [post_eq,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold bridgeKernel fsixWindowWeight modelWindow modelRatio
  ring

private def cost (x : ℕ) (e : ℝ) :=
  34 * (x:ℝ) ^ (399/400:ℝ) +
    2 * (loss (x^2) * (loss (x^2) *
      ((width (x^2):ℝ) * (width (x^2) * (34000 * e)))))

private lemma block_bound (w : 𝓢(ℝ,ℂ)) {x j : ℕ} {e : ℝ}
    (hx : 1 < (x:ℝ)) (hb : 4 ≤ (x:ℝ) ^ gap)
    (hj : j < modelBlockCount x) (he : 0 ≤ e)
    (hc : cells x (modelBlockScale x j)
      (bridgeKernel w x (modelBlockScale x j)) e)
    (hi : ∀ c : ℕ → ℝ, (∀ d ∈ Ioc 0 ⌊level x⌋₊, |c d| ≤ 34) →
      |∑ k ∈ Ioc ⌊modelBlockScale x j⌋₊ ⌊2*modelBlockScale x j⌋₊,
        fsixWindowWeight (5/4) (modelBlockScale x j) k *
        (∑ d ∈ (Ioc 0 ⌊level x⌋₊).filter (fun d => d ∣ k), c d) *
        discrepancy w x k| ≤ 34 * (x:ℝ) ^ (399/400:ℝ)) :
    |∑ k ∈ Ioc 0 (x^2),
      kept x j k * bridgeKernel w x (modelBlockScale x j) k| ≤ cost x e := by
  let P := modelBlockScale x j
  let F := bridgeKernel w x P
  let K := Ioc ⌊P⌋₊ ⌊2*P⌋₊
  have hx0 := zero_lt_one.trans hx
  have hp : 0 < P := hx0.trans_le (sizes hx hj).1
  have htop : 2*P ≤ ((x^2:ℕ):ℝ) := by
    have h2 : 2 ≤ (x:ℝ)^(4/5:ℝ) :=
      (show (2:ℝ) ≤ 4 by norm_num).trans (hb.trans
        (Real.rpow_le_rpow_of_exponent_le hx.le
          (by norm_num [gap,fixedEtaValue])))
    refine (mul_le_mul h2 (sizes hx hj).2.1 hp.le (by positivity)).trans ?_
    rw [← Real.rpow_add hx0,
      show (4/5:ℝ)+6/5 = ((2:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,Nat.cast_pow]
  have hk : K ⊆ Ioc 0 (x^2) := by
    intro k h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr
      ⟨(Nat.zero_le _).trans_lt hl,hu.trans (Nat.floor_le_of_le htop)⟩
  have hs (k : ℕ) (h : F k ≠ 0) : P < (k:ℝ) ∧ (k:ℝ) ≤ 2*P := by
    obtain ⟨hl,hu⟩ := fsix_window_discrepancy_support w x ((∫ t, (w t).re)*x)
      ratio_one hp (n := k) h
    exact ⟨hl,hu.le.trans
      (mul_le_mul_of_nonneg_right (by norm_num [modelRatio]) hp.le)⟩
  have hf (k : ℕ) (h : F k ≠ 0) : k ∈ K :=
    mem_Ioc.mpr ⟨(Nat.floor_lt hp.le).mpr (hs k h).1,
      Nat.le_floor (hs k h).2⟩
  have hpre : prefix_test (x^2) (level x) F
      (34 * (x:ℝ) ^ (399/400:ℝ)) := by
    intro c h
    let a (k : ℕ) :=
      (∑ d ∈ (Ioc 0 ⌊level x⌋₊).filter (fun d => d ∣ k), c d) * F k
    have h0 (k : ℕ) (_ : k ∈ Ioc 0 (x^2)) (hn : k ∉ K) : a k = 0 := by
      have hz : F k = 0 := Classical.byContradiction fun hh => hn (hf k hh)
      simp [a,hz]
    rw [← sum_subset hk h0]
    refine le_trans (le_of_eq (congrArg abs ?_)) (hi c h)
    refine sum_congr rfl fun k _ => ?_
    dsimp only [a,F,bridgeKernel,P]
    ring
  obtain ⟨z,hz⟩ := frame_exists hx hj
  have ht := test_cells (N := x^2) (A := modelA x j) hx hb hp rfl he hs hc
  refine le_trans (le_of_eq (congrArg abs ?_))
    (frame_estimate z (fun k h => hk (hf k h)) (by positivity) ht hpre)
  exact sum_congr rfl fun k h => congrArg (· * F k) (hz k h)

private lemma log_bounds {x : ℕ} (hx : 5 ≤ x)
    (hl : 1 ≤ Real.log (x:ℝ)) :
    (modelBlockCount x:ℝ) ≤ 10 * Real.log x ∧
    (width (x^2):ℝ) ≤ 10 * Real.log x ∧
    loss (x^2) ≤ 10 * Real.log x := by
  have h : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  have h0 := zero_lt_one.trans h
  refine ⟨?_,?_,?_⟩
  · cases he : modelBlockCount x with
    | zero =>
      push_cast
      linarith
    | succ m =>
      have hm := (modelBlockCount_spec x).2 m (by omega)
      have hh := Real.log_lt_log (pow_pos (zero_lt_one.trans ratio_one) m) hm
      rw [Real.log_pow,Real.log_rpow h0] at hh
      have hr : 1/5 ≤ Real.log modelRatio := by
        refine le_trans ?_
          (Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans ratio_one))
        norm_num [modelRatio]
      push_cast
      linarith only [hh,hl,
        mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)]
  · have hq := dyadic_nat_log_le_logarithm h (by norm_num : (0:ℝ) ≤ 2)
      (X := x^2) (by rw [Nat.cast_pow,Real.rpow_two])
    have h2 : 1/2 ≤ Real.log 2 :=
      le_trans (by norm_num)
        (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2))
    have he : 2 / Real.log 2 ≤ 4 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    unfold width
    linarith only [hq,hl,mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg x)]
  · have hh : 2 * (x^2+1)+1 ≤ x^3 := by
      have hu := Nat.mul_le_mul_right (x^2) hx
      nlinarith
    have he := Real.log_le_log
      (show 0 < ((2 * (x^2+1)+1:ℕ):ℝ) by positivity)
      (show ((2 * (x^2+1)+1:ℕ):ℝ) ≤ (x:ℝ)^3 by exact_mod_cast hh)
    rw [Real.log_pow] at he
    push_cast at he
    unfold loss
    push_cast
    linarith

private lemma sum_cost {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) :
    ∀ᶠ x : ℕ in atTop,
      (modelBlockCount x:ℝ) * cost x (C * (x:ℝ)^(1-σ)) ≤
        1/4000 * innerBudget x := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 5,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 8000,
    ht.eventually (eventually_preserve_power_saving 1 340
      (by norm_num : (0:ℝ) < 1/400)),
    ht.eventually (eventually_preserve_power_saving 5 (2*10^5*34000*C) hσ)]
    with x hx hl h1 h2
  change 8000 ≤ Real.log (x:ℝ) at hl
  have h : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  obtain ⟨hn,hw,he⟩ := log_bounds hx (by linarith)
  have hlog := Real.log_pos h
  have hloss := loss_nn (x^2)
  let L := 10 * Real.log x
  have hp (d : ℝ) (hd : 0 ≤ d) : (x:ℝ)^(1-d) ≤ x :=
    Real.rpow_le_self_of_one_le h.le (by linarith)
  unfold cost
  calc
    _ ≤ L * (34 * (x:ℝ)^(399/400:ℝ) +
        2 * (L * (L * (L * (L * (34000 * (C * (x:ℝ)^(1-σ)))))))) := by
      dsimp only [L]
      gcongr
    _ = 340 * (Real.log x)^1 * (x:ℝ)^(1-(1/400:ℝ)) +
        (2*10^5*34000*C) * (Real.log x)^5 * (x:ℝ)^(1-σ) := by
      dsimp only [L]
      rw [show (399/400:ℝ) = 1-1/400 by norm_num]
      ring
    _ ≤ (x:ℝ) + x :=
      by exact add_le_add (h1.trans (hp _ (by norm_num))) (h2.trans (hp _ (by positivity)))
    _ ≤ _ := by
      unfold innerBudget
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) x)]

private lemma transfer (hII : ExtendedSquarefreeTypeIIHypothesis)
    (w : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2) :
    ∀ᶠ x : ℕ in atTop, totalErr w x ≤ 1/4000 * innerBudget x := by
  have hd : 0 < gap := by norm_num [gap,fixedEtaValue]
  obtain ⟨σ,C,hσ,hC,h⟩ := hII gap hd w hw
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h,ht.eventually (qp38_divisor_trunc_error_bound w hw),
    ht.eventually (eventually_gt_atTop 1),
    ((tendsto_rpow_atTop hd).comp ht).eventually_ge_atTop 4,
    sum_cost hC hσ] with x h hi hx hb he
  change 4 ≤ (x:ℝ)^gap at hb
  let e := C * (x:ℝ)^(1-σ)
  rw [total_eq w hx]
  refine le_trans ?_ he
  refine le_trans (b := ∑ _j ∈ range (modelBlockCount x), cost x e) ?_
    (by rw [sum_const,card_range,nsmul_eq_mul])
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  obtain ⟨hl,hu,_⟩ := sizes hx hj'
  refine (le_abs_self _).trans
    (block_bound w hx hb hj' (show 0 ≤ e by dsimp [e]; positivity) ?_ ?_)
  · intro U Q hU hQ h1 h2 h3 h4 h5 a b ha hbb
    have hz := h (modelBlockScale x j) U Q hl hu hU hQ
      h1 h2 h3 h4 h5 a b ha hbb
    refine le_trans (le_of_eq ?_) hz
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only [bridgeKernel, discrepancy]
    push_cast
    ring
  · exact fun c hc => hi _ hl hu c 34 (by norm_num) hc

theorem sievedRawMass_le_model_add_eps_of_typeII
    (hII : ExtendedSquarefreeTypeIIHypothesis) :
    ∀ᶠ x : ℕ in Filter.atTop,
      sievedRawMass x ≤ M_model x + (1 / 2000 : ℝ) * innerBudget x := by
  have hd : 0 < blur := by norm_num [blur]
  have hc : ContDiff ℝ ∞ (smoothWindow blur) := by
    unfold smoothWindow
    fun_prop
  let w := (smooth_window_hasCompactSupport hd).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hc)
  have hw (t : ℝ) : (w t).re = smoothWindow blur t := by
    change (Complex.ofReal (smoothWindow blur t)).re = _
    simp
  have hs : Function.support (w : ℝ → ℂ) ⊆ Set.Ioo 1 2 := by
    intro t ht
    by_contra hn
    apply ht
    change (smoothWindow blur t : ℂ) = 0
    rw [smooth_window_eq_zero hd hn,Complex.ofReal_zero]
  have hi : (∫ t, (w t).re) ≤ 1 := by
    simp_rw [hw]
    exact (smooth_window_integral_bounds hd (by norm_num [blur])).2
  filter_upwards [transfer hII w (fun t ht => ⟨(hs ht).1.le,(hs ht).2.le⟩),
    eventually_ge_atTop 100000000000000000000] with x he hx
  have hh := envelope w hw (fun t ht => ⟨(hs ht).1,(hs ht).2.le⟩) hi hx
  linarith only [hh,he]

theorem innerLowSum_le_three_twentyfifths_of_typeII
    (hII : ExtendedSquarefreeTypeIIHypothesis) :
    ∃ X : ℕ, ∀ x ≥ X,
      innerLowSum x ≤ (3 / 25 : ℝ) * innerBudget x :=
  innerLowSum_of_sieve_transfer
    (sievedRawMass_le_model_add_eps_of_typeII hII)

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes

end
