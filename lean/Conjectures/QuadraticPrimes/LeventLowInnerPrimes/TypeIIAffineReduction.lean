import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline.LpfSieveCore
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIInterface
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.PhysicalWindowSeparation
import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.TypeIIRowLift

noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology SchwartzMap Classical MatrixGroups ContDiff
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

theorem nat_divisors_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := divisor_count_le_rpow hε
  exact ⟨C, hC, fun n hn => h n (by omega)⟩

def typeIILiftNat (u : ℕ) (r : Fin u) : SL2Z :=
  if hu : 1 < u then typeIILift hu r else 1

theorem typeIILiftNat_eq {u : ℕ} (hu : 1 < u) (r : Fin u) :
    typeIILiftNat u r = typeIILift hu r := by
  rw [typeIILiftNat, dif_pos hu]

def typeIIAlignedProgression (H : ℝ → ℝ) (x : ℝ)
    (u q j : ℕ) : ℝ :=
  ∑' m : ℤ, H (((u : ℝ) * ((m : ℝ) * (q : ℝ) + (j : ℝ))) / x)

def typeIIProgressionAt (H : ℝ → ℝ) (x A : ℝ) (q j : ℕ) : ℝ :=
  ∑' m : ℤ, H ((A * ((m : ℝ) * (q : ℝ) + (j : ℝ))) / x)

def typeIIKernel (H : ℝ → ℝ) (x A : ℝ) (u q : ℕ) : ℝ :=
  ∑ r ∈ quadraticRoots u,
    ∑ j ∈ typeIIClasses q (typeIILiftNat u r),
      (typeIIProgressionAt H x A q j.val -
        ((∫ t, H t) * x) / (A * (q : ℝ)))

def typeIIBox (R : ℝ) : Finset ℕ :=
  Finset.Ico ⌈R⌉₊ ⌈2 * R⌉₊

def typeIISqBox (R : ℝ) : Finset ℕ :=
  (typeIIBox R).filter Squarefree

def typeIIOriginalSum (w : 𝓢(ℝ, ℂ)) (x P U Q : ℝ)
    (α β : ℕ → ℂ) : ℂ :=
  ∑ u ∈ typeIIBox U,
    ∑ q ∈ typeIISqBox Q,
      α u * β q *
        (fsixWindowWeight (5 / 4) P (u * q) : ℂ) *
        (((smoothedCount w x (u * q)).re -
          ((∫ t, (w t).re) * x) * (rho (u * q) : ℝ) /
            ((u * q : ℕ) : ℝ) : ℝ) : ℂ)

def typeIIAlignedSum (H : ℝ → ℝ) (x P U Q : ℝ)
    (α β : ℕ → ℂ) : ℂ :=
  ∑ u ∈ typeIIBox U,
    ∑ q ∈ typeIISqBox Q,
      α u * β q *
        (fsixWindowWeight (5 / 4) P (u * q) : ℂ) *
        (typeIIKernel H x (u : ℝ) u q : ℂ)

def typeIISeparatedSum (H : ℝ → ℝ) (Φ : ℕ → ℝ)
    (x U Q : ℝ) (α β : ℕ → ℂ) : ℂ :=
  ∑ u ∈ typeIIBox U,
    ∑ q ∈ typeIISqBox Q,
      α u * β q * (Φ q : ℂ) *
        (typeIIKernel H x U u q : ℂ)

private theorem box_bounds {R : ℝ} {n : ℕ} (hn : n ∈ typeIIBox R) :
    R ≤ (n : ℝ) ∧ (n : ℝ) < 2 * R := by
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hn
  exact ⟨Nat.ceil_le.mp hl, Nat.lt_ceil.mp hr⟩

private theorem box_scale {R : ℝ} (hR : 1 ≤ R)
    {n : ℕ} (hn : n ∈ typeIIBox R) :
    1 ≤ (n : ℝ) / R ∧ (n : ℝ) / R ≤ 2 := by
  obtain ⟨hl, hr⟩ := box_bounds hn
  have hp : 0 < R := by linarith
  exact ⟨(one_le_div hp).2 hl, (div_le_iff₀ hp).2 hr.le⟩

private theorem derivative_support {H : ℝ → ℝ}
    (hH : Function.support H ⊆ Set.Icc 1 2) :
    Function.support (deriv H) ⊆ Set.Icc 1 2 := by
  exact support_deriv_subset.trans (closure_minimal hH isClosed_Icc)

private theorem derivative_bound {H : ℝ → ℝ}
    (hc : ContDiff ℝ 1 H)
    (hs : Function.support H ⊆ Set.Icc 1 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, ‖deriv H t‖ ≤ M := by
  have hd : Continuous (deriv H) := hc.continuous_deriv (by norm_num)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 2)).exists_bound_of_continuousOn
      hd.continuousOn
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro t
  by_cases ht : deriv H t = 0
  · rw [ht, norm_zero]
    positivity
  · have hm := derivative_support hs ht
    exact (hB t hm).trans (by linarith [le_abs_self B])

private def residueReal (u : ℕ) (n : ℤ) : ℝ :=
  ((n % (u : ℤ) : ℤ) : ℝ)

private theorem residue_bounds {u : ℕ} (hu : 0 < u) (n : ℤ) :
    0 ≤ residueReal u n ∧ residueReal u n < (u : ℝ) := by
  have hp : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  unfold residueReal
  constructor
  · exact_mod_cast Int.emod_nonneg n hp.ne'
  · exact_mod_cast Int.emod_lt_of_pos n hp

private def alignedValue (H : ℝ → ℝ) (x : ℝ) (u : ℕ) (n : ℤ) : ℝ :=
  H (((n : ℝ) - residueReal u n) / x)

private theorem alignedValue_class (H : ℝ → ℝ) (x : ℝ)
    {u q : ℕ} (r : Fin u) (j : Fin q) (m : ℤ) :
    alignedValue H x u
      (m * ((u * q : ℕ) : ℤ) + ((r.val + u * j.val : ℕ) : ℤ)) =
      H (((u : ℝ) * ((m : ℝ) * (q : ℝ) + (j.val : ℝ))) / x) := by
  have hr : (r.val : ℤ) < (u : ℤ) := by exact_mod_cast r.isLt
  have he :
      m * ((u * q : ℕ) : ℤ) + ((r.val + u * j.val : ℕ) : ℤ) =
        (r.val : ℤ) + (u : ℤ) * (m * (q : ℤ) + (j.val : ℤ)) := by
    push_cast
    ring
  unfold alignedValue residueReal
  rw [he, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hr]
  push_cast
  congr 1
  ring

private theorem block_location {x : ℕ} (hx : 1 ≤ x)
    {n : ℤ} {r : ℝ} (hr : 0 ≤ r) (hrx : r ≤ 2 * (x : ℝ))
    (ht : ((n : ℝ) - r) / (x : ℝ) ∈ Set.Icc 1 2) :
    ∃ a ∈ Finset.Icc 1 (4 * x), (a : ℤ) = n := by
  have hp : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have h1 := (le_div_iff₀ hp).mp ht.1
  have h2 := (div_le_iff₀ hp).mp ht.2
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hlo : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hhi : (n : ℝ) ≤ 4 * (x : ℝ) := by linarith
  have hloZ : (1 : ℤ) ≤ n := by exact_mod_cast hlo
  have hhiZ : n ≤ 4 * (x : ℤ) := by exact_mod_cast hhi
  have he : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
  refine ⟨n.toNat, Finset.mem_Icc.mpr ⟨?_, ?_⟩, he⟩
  · omega
  · omega

private def natIntEmbedding : ℕ ↪ ℤ :=
  ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

private theorem finite_int_block {A : Type*}
    [NormedAddCommGroup A] [CompleteSpace A]
    (f : ℤ → A) (x : ℕ)
    (hf : ∀ n, f n ≠ 0 →
      ∃ a ∈ Finset.Icc 1 (4 * x), (a : ℤ) = n) :
    Summable f ∧
      (∑' n : ℤ, f n) =
        ∑ a ∈ Finset.Icc 1 (4 * x), f (a : ℤ) := by
  let S := (Finset.Icc 1 (4 * x)).map natIntEmbedding
  have hz : ∀ n ∉ S, f n = 0 := by
    intro n hn
    by_contra h
    obtain ⟨a, ha, he⟩ := hf n h
    exact hn (Finset.mem_map.mpr ⟨a, ha, he⟩)
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  unfold S
  rw [Finset.sum_map]
  rfl

private theorem root_sum_of_summable {N : ℕ} (hN : 0 < N)
    (F : ℤ → ℝ)
    (hf : Summable (fun n : ℤ =>
      if (N : ℤ) ∣ n ^ 2 + 1 then F n else 0)) :
    (∑' n : ℤ, if (N : ℤ) ∣ n ^ 2 + 1 then F n else 0) =
      ∑ r ∈ quadraticRoots N,
        ∑' m : ℤ, F (m * (N : ℤ) + (r.val : ℤ)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  let e : Fin N × ℤ ≃ ℤ :=
    (Equiv.prodComm (Fin N) ℤ).trans (Int.divModEquiv N).symm
  let f (n : ℤ) := if (N : ℤ) ∣ n ^ 2 + 1 then F n else 0
  have hf' : Summable f := hf
  calc
    _ = ∑' p : Fin N × ℤ, f (e p) := (e.tsum_eq f).symm
    _ = ∑' r : Fin N, ∑' m : ℤ, f (e (r, m)) := by
      have hh : Summable (fun p : Fin N × ℤ => f (e p)) :=
        hf'.comp_injective e.injective
      refine hh.tsum_prod' (fun r => ?_)
      exact hh.comp_injective (fun _ _ h => congrArg Prod.snd h)
    _ = _ := by
      rw [tsum_fintype, quadraticRoots, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      have he (m : ℤ) :
          e (r, m) = m * (N : ℤ) + (r.val : ℤ) := rfl
      have hm :
          ((N : ℤ) ∣ (r.val : ℤ) ^ 2 + 1) ↔ r ∈ quadraticRoots N := by
        simp [quadraticRoots]
      by_cases hr : (N : ℤ) ∣ (r.val : ℤ) ^ 2 + 1
      · rw [if_pos hr]
        apply tsum_congr
        intro m
        unfold f
        rw [he, if_pos ((quadratic_congruence_of_class N r m).2 (hm.mp hr))]
      · rw [if_neg hr]
        have hz (m : ℤ) : f (e (r, m)) = 0 := by
          unfold f
          rw [he, if_neg (hr ∘ hm.mpr ∘
            (quadratic_congruence_of_class N r m).1)]
        simp only [hz, tsum_zero]

private theorem aligned_block (H : ℝ → ℝ)
    (hH : Function.support H ⊆ Set.Icc 1 2)
    {x u q : ℕ} (hx : 1 ≤ x) (hu : 1 < u)
    (hux : (u : ℝ) ≤ 2 * (x : ℝ)) (hq : Squarefree q) :
    typeIIKernel H (x : ℝ) (u : ℝ) u q =
      (∑ n ∈ Finset.Icc 1 (4 * x),
        if u * q ∣ n ^ 2 + 1 then
          alignedValue H (x : ℝ) u (n : ℤ) else 0) -
        ((∫ t, H t) * (x : ℝ)) * (rho (u * q) : ℝ) /
          ((u * q : ℕ) : ℝ) := by
  have hu0 : 0 < u := by omega
  have hN : 0 < u * q :=
    Nat.mul_pos hu0 (Nat.pos_of_ne_zero hq.ne_zero)
  let f (n : ℤ) :=
    if ((u * q : ℕ) : ℤ) ∣ n ^ 2 + 1 then
      alignedValue H (x : ℝ) u n else 0
  have hf : ∀ n, f n ≠ 0 →
      ∃ a ∈ Finset.Icc 1 (4 * x), (a : ℤ) = n := by
    intro n hn
    have hv : alignedValue H (x : ℝ) u n ≠ 0 := by
      intro hz
      simp [f, hz] at hn
    obtain ⟨hr0, hr1⟩ := residue_bounds hu0 n
    exact block_location hx hr0 (hr1.le.trans hux) (hH hv)
  obtain ⟨hs, he⟩ := finite_int_block f x hf
  have hnat :
      (∑' n : ℤ, f n) =
        ∑ n ∈ Finset.Icc 1 (4 * x),
          if u * q ∣ n ^ 2 + 1 then
            alignedValue H (x : ℝ) u (n : ℤ) else 0 := by
    rw [he]
    apply Finset.sum_congr rfl
    intro n _
    have hd :
        (((u * q : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 + 1) ↔
          u * q ∣ n ^ 2 + 1 := by
      exact_mod_cast (Iff.rfl : u * q ∣ n ^ 2 + 1 ↔ u * q ∣ n ^ 2 + 1)
    simp only [f, hd]
  let b : ℝ := ((∫ t, H t) * (x : ℝ)) / ((u * q : ℕ) : ℝ)
  let G (a : ℕ) : ℝ :=
    (∑' m : ℤ, alignedValue H (x : ℝ) u
      (m * ((u * q : ℕ) : ℤ) + (a : ℤ))) - b
  have hr :
      (∑ t ∈ quadraticRoots (u * q), G t.val) =
        (∑' n : ℤ, f n) -
          ((∫ t, H t) * (x : ℝ)) * (rho (u * q) : ℝ) /
            ((u * q : ℕ) : ℝ) := by
    have hroot := root_sum_of_summable hN
      (alignedValue H (x : ℝ) u) hs
    change (∑' n : ℤ, f n) = _ at hroot
    rw [hroot]
    unfold G
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold b rho
    ring
  rw [← hnat, ← hr, typeII_class_sum hu hq G]
  unfold typeIIKernel
  apply Finset.sum_congr rfl
  intro r _
  rw [typeIILiftNat_eq hu]
  apply Finset.sum_congr rfl
  intro j _
  unfold G b typeIIProgressionAt
  congr 1
  · apply tsum_congr
    intro m
    exact (alignedValue_class H (x : ℝ) r j m).symm
  · rw [Nat.cast_mul]

private theorem original_block (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2)
    {x : ℕ} (hx : 1 ≤ x) (N : ℕ) :
    (smoothedCount w (x : ℝ) N).re =
      ∑ n ∈ Finset.Icc 1 (4 * x),
        if N ∣ n ^ 2 + 1 then (w ((n : ℝ) / x)).re else 0 := by
  let f (n : ℤ) :=
    if (N : ℤ) ∣ n ^ 2 + 1 then w ((n : ℝ) / x) else 0
  have hf : ∀ n, f n ≠ 0 →
      ∃ a ∈ Finset.Icc 1 (4 * x), (a : ℤ) = n := by
    intro n hn
    have ht : w ((n : ℝ) / x) ≠ 0 := by
      intro h
      simp [f, h] at hn
    apply block_location hx (r := 0) le_rfl (by positivity)
    simpa using hw ht
  obtain ⟨_, he⟩ := finite_int_block f x hf
  change (∑' n : ℤ, f n).re = _
  rw [he, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hd : ((N : ℤ) ∣ (n : ℤ) ^ 2 + 1) ↔ N ∣ n ^ 2 + 1 := by
    exact_mod_cast (Iff.rfl : N ∣ n ^ 2 + 1 ↔ N ∣ n ^ 2 + 1)
  by_cases h : N ∣ n ^ 2 + 1 <;> simp [f, hd, h]

private theorem shift_pointwise {H : ℝ → ℝ} (hc : ContDiff ℝ 1 H)
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ t, ‖deriv H t‖ ≤ M)
    {x U : ℝ} (hx : 0 < x)
    {u : ℕ} (hu : 0 < u) (huU : (u : ℝ) ≤ 2 * U)
    (n : ℕ) :
    |H ((n : ℝ) / x) - alignedValue H x u (n : ℤ)| ≤
      M * (2 * U / x) := by
  obtain ⟨hr0, hr1⟩ := residue_bounds hu (n : ℤ)
  have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  let r := residueReal u (n : ℤ)
  have h := row_weight_affine_shift_error hc hM hd hx (u : ℝ)
    (((n : ℝ) - r) / (u : ℝ)) r hr0 hr1.le
  have he : (u : ℝ) * (((n : ℝ) - r) / (u : ℝ)) = (n : ℝ) - r := by
    field_simp
  rw [he, sub_add_cancel] at h
  unfold alignedValue
  rw [Int.cast_natCast]
  exact h.trans
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right huU hx.le) hM)

private theorem hit_weight {x n u q : ℕ} (P : ℝ)
    (hx : (64 : ℝ) ≤ x)
    (hn : n ∈ Finset.Icc 1 (4 * x))
    (hd : u * q ∣ n ^ 2 + 1) :
    ‖(fsixWindowWeight (5 / 4) P (u * q) : ℂ)‖ ≤
      3 * Real.log (x : ℝ) := by
  have hpos : 0 < n ^ 2 + 1 := by positivity
  have hnq : 0 < u * q := Nat.pos_of_dvd_of_pos hd hpos
  have h1 : (1 : ℝ) ≤ ((u * q : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ u * q by omega)
  have h2 : ((u * q : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
    exact_mod_cast Nat.le_of_dvd hpos hd
  have hn4 : (n : ℝ) ≤ 4 * (x : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hsq : (n : ℝ) ^ 2 ≤ (4 * (x : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hn4 2
  have hx2 : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
  have hx3 : (n : ℝ) ^ 2 + 1 ≤ (x : ℝ) ^ 3 := by
    nlinarith only [hsq, hx2,
      mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x : ℝ))]
  have hlog := Real.log_le_log (by linarith : 0 < ((u * q : ℕ) : ℝ))
    (h2.trans hx3)
  rw [Real.log_pow] at hlog
  have hW := (smoothModulusWeight_properties
    (show (1 : ℝ) < 5 / 4 by norm_num)).2.1
    (((u * q : ℕ) : ℝ) / P)
  have hL := Real.log_nonneg h1
  rw [Complex.norm_real, fsixWindowWeight,
    Real.norm_of_nonneg (mul_nonneg hW.1 hL)]
  calc
    _ ≤ 1 * Real.log ((u * q : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hW.2 hL
    _ ≤ _ := by simpa using hlog

private theorem hit_pair_count (I J : Finset ℕ) (n : ℕ) :
    ((I ×ˢ J).filter (fun p => p.1 * p.2 ∣ n ^ 2 + 1)).card ≤
      (n ^ 2 + 1).divisors.card ^ 2 := by
  let D := (n ^ 2 + 1).divisors
  have hsub :
      (I ×ˢ J).filter (fun p => p.1 * p.2 ∣ n ^ 2 + 1) ⊆
        D ×ˢ D := by
    intro p hp
    have hd := (Finset.mem_filter.mp hp).2
    have hn : n ^ 2 + 1 ≠ 0 := by positivity
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right p.1 p.2).trans hd, hn⟩,
       Nat.mem_divisors.mpr ⟨(dvd_mul_left p.2 p.1).trans hd, hn⟩⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_product] at h
  simpa only [D, pow_two] using h

private theorem hit_sum_bound (I J : Finset ℕ) (n : ℕ)
    (f : ℕ → ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ u ∈ I, ∀ q ∈ J, u * q ∣ n ^ 2 + 1 → ‖f u q‖ ≤ B) :
    ‖∑ u ∈ I, ∑ q ∈ J,
        if u * q ∣ n ^ 2 + 1 then f u q else 0‖ ≤
      ((n ^ 2 + 1).divisors.card : ℝ) ^ 2 * B := by
  let S := (I ×ˢ J).filter (fun p => p.1 * p.2 ∣ n ^ 2 + 1)
  have he :
      (∑ u ∈ I, ∑ q ∈ J,
        if u * q ∣ n ^ 2 + 1 then f u q else 0) =
        ∑ p ∈ S, f p.1 p.2 := by
    unfold S
    rw [Finset.sum_filter, Finset.sum_product]
  rw [he]
  calc
    _ ≤ ∑ p ∈ S, ‖f p.1 p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, B := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hq⟩ := Finset.mem_product.mp hp₁
      exact hf _ hu _ hq hp₂
    _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast hit_pair_count I J n

private theorem typeII_large_box {δ P U Q : ℝ} {x : ℕ}
    (hδ : 0 < δ) (hx : (64 : ℝ) ≤ x)
    (hxP : (x : ℝ) ≤ P) (hQ : 1 ≤ Q)
    (hprod : P / 4 ≤ U * Q)
    (hshort : Q ^ 2 * (P / (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ (1 - δ))
    (hU : U ≤ (x : ℝ) ^ (1 - δ)) :
    2 ≤ U ∧ U ≤ (x : ℝ) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hpow : (x : ℝ) ^ (1 - δ) ≤ (x : ℝ) := by
    calc
      _ ≤ (x : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = _ := Real.rpow_one _
  have hpx : 1 ≤ P / (x : ℝ) := (one_le_div hx0).2 hxP
  have hq2 : Q ^ 2 ≤ (x : ℝ) := by
    calc
      _ ≤ Q ^ 2 * (P / (x : ℝ)) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg Q)
          (show 0 ≤ (P / (x : ℝ)) ^ 2 - 1 by nlinarith)]
      _ ≤ _ := hshort.trans hpow
  refine ⟨?_, hU.trans hpow⟩
  by_contra h
  have hu : U < 2 := lt_of_not_ge h
  have hq0 : 0 < Q := by linarith
  have hlt : (x : ℝ) < 8 * Q := by
    nlinarith [mul_lt_mul_of_pos_right hu hq0]
  have hsq : (x : ℝ) ^ 2 < (8 * Q) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt)
      (show 0 < 8 * Q + (x : ℝ) by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0.le]

private theorem divisor_block_bound {δ C : ℝ} (hδ : 0 < δ)
    (hC : 0 < C)
    (hdiv : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (δ / 12))
    {x n : ℕ} (hx : (64 : ℝ) ≤ x)
    (hn : n ∈ Finset.Icc 1 (4 * x)) :
    ((n ^ 2 + 1).divisors.card : ℝ) ^ 2 ≤
      C ^ 2 * (x : ℝ) ^ (δ / 2) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hn4 : (n : ℝ) ≤ 4 * (x : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg n) hn4 2
  have hx2 : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
  have htop : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ (x : ℝ) ^ 3 := by
    push_cast
    nlinarith only [hsq, hx2,
      mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x : ℝ))]
  have hd : ((n ^ 2 + 1).divisors.card : ℝ) ≤
      C * ((x : ℝ) ^ 3) ^ (δ / 12) :=
    (hdiv (n ^ 2 + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) htop (by positivity)) hC.le)
  calc
    _ ≤ (C * ((x : ℝ) ^ 3) ^ (δ / 12)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast_mul hx0.le,
        ← Real.rpow_mul_natCast hx0.le]
      congr 2
      push_cast
      ring

private theorem affine_identity (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2)
    {x : ℕ} (hx : 1 ≤ x) (P U Q : ℝ)
    (hU : 2 ≤ U) (hUx : U ≤ (x : ℝ)) (α β : ℕ → ℂ) :
    typeIIOriginalSum w (x : ℝ) P U Q α β -
      typeIIAlignedSum (fun t => (w t).re) (x : ℝ) P U Q α β =
      ∑ n ∈ Finset.Icc 1 (4 * x),
        ∑ u ∈ typeIIBox U,
          ∑ q ∈ typeIISqBox Q,
            if u * q ∣ n ^ 2 + 1 then
              α u * β q * (fsixWindowWeight (5 / 4) P (u * q) : ℂ) *
                (((w ((n : ℝ) / x)).re -
                  alignedValue (fun t => (w t).re) (x : ℝ) u (n : ℤ) : ℝ) : ℂ)
            else 0 := by
  have hs := (typeII_real_window w hw).2
  unfold typeIIOriginalSum typeIIAlignedSum
  rw [← Finset.sum_sub_distrib, Finset.sum_comm
    (s := Finset.Icc 1 (4 * x)) (t := typeIIBox U)]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨hu1, hu2⟩ := box_bounds hu
  have hup : 1 < u := by
    exact_mod_cast (show (1 : ℝ) < u by linarith)
  have hux : (u : ℝ) ≤ 2 * (x : ℝ) := by linarith
  rw [← Finset.sum_sub_distrib, Finset.sum_comm
    (s := Finset.Icc 1 (4 * x)) (t := typeIISqBox Q)]
  apply Finset.sum_congr rfl
  intro q hq
  have hqf := (Finset.mem_filter.mp hq).2
  rw [original_block w hw hx,
    aligned_block (fun t => (w t).re) hs hx hup hux hqf,
    ← mul_sub, ← Complex.ofReal_sub, sub_sub_sub_cancel_right,
    ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hd : u * q ∣ n ^ 2 + 1 <;> simp [hd]

theorem typeII_affine_shift_reduction
    {δ : ℝ} (hδ : 0 < δ)
    (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ x : ℕ in Filter.atTop,
        ∀ (P U Q : ℝ),
          (x : ℝ) ≤ P → P ≤ (x : ℝ) ^ (6 / 5 : ℝ) →
          1 ≤ U → 1 ≤ Q →
          P / 4 ≤ U * Q → U * Q ≤ 4 * P →
          (x : ℝ) ^ δ * (P / (x : ℝ)) ≤ Q →
          Q ^ 2 * (P / (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ (1 - δ) →
          U ≤ (x : ℝ) ^ (1 - δ) →
          ∀ (α β : ℕ → ℂ), (∀ u, ‖α u‖ ≤ 1) → (∀ q, ‖β q‖ ≤ 1) →
            ‖typeIIOriginalSum w (x : ℝ) P U Q α β -
              typeIIAlignedSum (fun t => (w t).re) (x : ℝ) P U Q α β‖
              ≤ C * (x : ℝ) ^ (1 - δ / 4) := by
  let H : ℝ → ℝ := fun t => (w t).re
  obtain ⟨hc, hs⟩ := typeII_real_window w hw
  have hc1 : ContDiff ℝ 1 H := hc.of_le (by simp)
  obtain ⟨M, hM, hd⟩ := derivative_bound hc1 hs
  obtain ⟨D, hD, hdiv⟩ :=
    nat_divisors_card_le_rpow (show 0 < δ / 12 by positivity)
  refine ⟨24 * M * D ^ 2 / (δ / 4), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (64 : ℕ)] with x hx
  have hxR : (64 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : 1 ≤ x := by omega
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
  intro P U Q hxP _ hU hQ hprod _ _ hshort hUtop α β hα hβ
  obtain ⟨hU2, hUx⟩ :=
    typeII_large_box hδ hxR hxP hQ hprod hshort hUtop
  have hU0 : 0 < U := by linarith
  let B := 3 * Real.log (x : ℝ) * (M * (2 * U / (x : ℝ)))
  have hB : 0 ≤ B := by unfold B; positivity
  let f (n u q : ℕ) : ℂ :=
    α u * β q * (fsixWindowWeight (5 / 4) P (u * q) : ℂ) *
      ((H ((n : ℝ) / x) - alignedValue H (x : ℝ) u (n : ℤ) : ℝ) : ℂ)
  have hf (n : ℕ) (hn : n ∈ Finset.Icc 1 (4 * x))
      (u : ℕ) (hu : u ∈ typeIIBox U)
      (q : ℕ) (_hq : q ∈ typeIISqBox Q)
      (hdvd : u * q ∣ n ^ 2 + 1) : ‖f n u q‖ ≤ B := by
    obtain ⟨hu1, hu2⟩ := box_bounds hu
    have hu0 : 0 < u := by
      exact_mod_cast (show (0 : ℝ) < u by linarith)
    have herr := shift_pointwise hc1 hM.le hd hx0 hu0 hu2.le n
    have hweight := hit_weight P hxR hn hdvd
    have hab : ‖α u‖ * ‖β q‖ ≤ 1 := by
      simpa using mul_le_mul (hα u) (hβ q) (norm_nonneg _) zero_le_one
    unfold f B
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul
      ((mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans
        (by simpa using hweight))
      herr (abs_nonneg _) (by positivity)
  have hrow (n : ℕ) (hn : n ∈ Finset.Icc 1 (4 * x)) :
      ‖∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q,
        if u * q ∣ n ^ 2 + 1 then f n u q else 0‖ ≤
        D ^ 2 * (x : ℝ) ^ (δ / 2) * B := by
    exact (hit_sum_bound (typeIIBox U) (typeIISqBox Q) n (f n) hB
      (hf n hn)).trans
        (mul_le_mul_of_nonneg_right
          (divisor_block_bound hδ hD hdiv hxR hn) hB)
  rw [affine_identity w hw hx1 P U Q hU2 hUx α β]
  change ‖∑ n ∈ Finset.Icc 1 (4 * x),
    ∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q,
      if u * q ∣ n ^ 2 + 1 then f n u q else 0‖ ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (4 * x),
        ‖∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q,
          if u * q ∣ n ^ 2 + 1 then f n u q else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 (4 * x),
        D ^ 2 * (x : ℝ) ^ (δ / 2) * B :=
      Finset.sum_le_sum hrow
    _ = 24 * M * D ^ 2 * Real.log (x : ℝ) * U *
        (x : ℝ) ^ (δ / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      have hn : 4 * x + 1 - 1 = 4 * x := by omega
      rw [hn]
      unfold B
      push_cast
      field_simp
      <;> ring
    _ ≤ 24 * M * D ^ 2 * ((x : ℝ) ^ (δ / 4) / (δ / 4)) *
        (x : ℝ) ^ (1 - δ) * (x : ℝ) ^ (δ / 2) := by
      have hl := Real.log_le_rpow_div hx0.le (show 0 < δ / 4 by positivity)
      gcongr
    _ = _ := by
      have he :
          (x : ℝ) ^ (δ / 4) * (x : ℝ) ^ (1 - δ) *
            (x : ℝ) ^ (δ / 2) = (x : ℝ) ^ (1 - δ / 4) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        ring
      rw [← he]
      ring

def typeIISlice (H : ℝ → ℝ) (v : ℝ) (t : ℝ) : ℝ :=
  t * deriv H (v * t)

def typeIIWeightFamily (H G : ℝ → ℝ) : Prop :=
  G = H ∨ ∃ v ∈ Set.Ioc (1 : ℝ) 2, G = typeIISlice H v

def typeIIModulusFamily (U P : ℝ) (Φ : ℕ → ℝ) : Prop :=
  Φ = (fun (q : ℕ) => smoothModulusWeight (5 / 4) (U * (q : ℝ) / P)) ∨
    ∃ v ∈ Set.Ioc (1 : ℝ) 2,
      Φ = (fun (q : ℕ) => (U * (q : ℝ) / P) *
        deriv (smoothModulusWeight (5 / 4)) (v * (U * (q : ℝ) / P)))

private def scaleExpansion (H : ℝ → ℝ) (s : ℝ)
    (L : (ℝ → ℝ) → ℝ) : Prop :=
  IntegrableOn (fun v => L (typeIISlice H v))
    (Set.Ioc (1 : ℝ) s) volume ∧
  L (fun t => H (s * t)) =
    L H + ∫ v in Set.Ioc (1 : ℝ) s, L (typeIISlice H v)

private theorem expansion_sum {ι : Type*}
    {H : ℝ → ℝ} {s : ℝ} (I : Finset ι)
    (L : ι → (ℝ → ℝ) → ℝ)
    (h : ∀ i ∈ I, scaleExpansion H s (L i)) :
    scaleExpansion H s (fun G => ∑ i ∈ I, L i G) := by
  have hi : ∀ i ∈ I, Integrable
      (fun v => L i (typeIISlice H v))
      (volume.restrict (Set.Ioc (1 : ℝ) s)) :=
    fun i hi => (h i hi).1
  constructor
  · exact integrable_finsetSum I hi
  · rw [integral_finsetSum I hi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => (h i hi).2)

private theorem expansion_sub {H : ℝ → ℝ} {s : ℝ}
    {L K : (ℝ → ℝ) → ℝ}
    (hL : scaleExpansion H s L) (hK : scaleExpansion H s K) :
    scaleExpansion H s (fun G => L G - K G) := by
  obtain ⟨hLi, hLe⟩ := hL
  obtain ⟨hKi, hKe⟩ := hK
  constructor
  · exact hLi.sub hKi
  · dsimp only
    rw [hLe, hKe, integral_sub hLi hKi]
    ring

private theorem expansion_mul_div {H : ℝ → ℝ} {s : ℝ}
    {L : (ℝ → ℝ) → ℝ} (hL : scaleExpansion H s L)
    (a b : ℝ) :
    scaleExpansion H s (fun G => L G * a / b) := by
  obtain ⟨hi, he⟩ := hL
  constructor
  · exact (hi.mul_const a).div_const b
  · dsimp only
    rw [he, integral_div, integral_mul_const]
    ring

private theorem expansion_congr {H : ℝ → ℝ} {s : ℝ}
    {L K : (ℝ → ℝ) → ℝ}
    (hL : scaleExpansion H s L)
    (hb : L H = K H)
    (hc : L (fun t => H (s * t)) = K (fun t => H (s * t)))
    (hd : ∀ v ∈ Set.Ioc (1 : ℝ) s,
      L (typeIISlice H v) = K (typeIISlice H v)) :
    scaleExpansion H s K := by
  have he : Set.EqOn
      (fun v => L (typeIISlice H v))
      (fun v => K (typeIISlice H v)) (Set.Ioc (1 : ℝ) s) :=
    fun v hv => hd v hv
  refine ⟨hL.1.congr_fun he measurableSet_Ioc, ?_⟩
  rw [← hc, ← hb, ← setIntegral_congr_fun measurableSet_Ioc he]
  exact hL.2

private theorem expansion_eval {H : ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) {s : ℝ} (hs : 1 ≤ s) (z : ℝ) :
    scaleExpansion H s (fun G => G z) := by
  have hc : Continuous (fun v => typeIISlice H v z) :=
    continuous_const.mul ((hH.continuous_deriv (by norm_num)).comp
      (continuous_id.mul continuous_const))
  refine ⟨hc.continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self, ?_⟩
  have he := smooth_scale_sub_eq_intervalIntegral hH z hs
  rw [intervalIntegral.integral_of_le hs] at he
  exact sub_eq_iff_eq_add'.mp he

private theorem value_support_scaled {H : ℝ → ℝ}
    (hH : Function.support H ⊆ Set.Icc 1 2)
    {v : ℝ} (hv : 1 ≤ v) :
    Function.support (fun t => H (v * t)) ⊆ Set.Icc 0 2 := by
  intro t ht
  have hh := hH (show H (v * t) ≠ 0 from ht)
  have hv0 : 0 < v := by linarith
  have ht0 : 0 ≤ t := by
    by_contra h
    have hn : v * t < 0 := mul_neg_of_pos_of_neg hv0 (lt_of_not_ge h)
    linarith [hh.1]
  exact ⟨ht0, by nlinarith [hh.2, mul_nonneg (sub_nonneg.mpr hv) ht0]⟩

private theorem slice_support {H : ℝ → ℝ}
    (hH : Function.support H ⊆ Set.Icc 1 2)
    {v : ℝ} (hv : 1 ≤ v) :
    Function.support (typeIISlice H v) ⊆ Set.Icc 0 2 := by
  intro t ht
  apply value_support_scaled (derivative_support hH) hv
  change deriv H (v * t) ≠ 0
  intro he
  exact ht (by simp [typeIISlice, he])

private theorem expansion_integral {H : ℝ → ℝ}
    (hc : ContDiff ℝ 1 H)
    (hH : Function.support H ⊆ Set.Icc 1 2)
    {s : ℝ} (hs : 1 ≤ s) :
    scaleExpansion H s (fun G => ∫ t, G t) := by
  let T := Set.Icc (0 : ℝ) 2
  let V := Set.Ioc (1 : ℝ) s
  let F (t v : ℝ) := typeIISlice H v t
  have hcont : Continuous (Function.uncurry F) := by
    have hd := hc.continuous_deriv (by norm_num)
    change Continuous (fun p : ℝ × ℝ => p.1 * deriv H (p.2 * p.1))
    exact continuous_fst.mul (hd.comp (continuous_snd.mul continuous_fst))
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict T).prod (volume.restrict V)) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set
      (hcont.continuousOn.integrableOn_compact
        ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 2)).prod
          (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) s))))
    exact Set.prod_mono (Set.Subset.refl _) Set.Ioc_subset_Icc_self
  have hb : Integrable H (volume.restrict T) :=
    hc.continuous.continuousOn.integrableOn_Icc
  have htr : scaleExpansion H s (fun G => ∫ t in T, G t) := by
    constructor
    · exact hi.integral_prod_right
    · calc
        (∫ t in T, H (s * t)) =
            ∫ t in T, H t + ∫ v in V, F t v := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro t _
          exact (expansion_eval hc hs t).2
        _ = (∫ t in T, H t) +
            ∫ t in T, ∫ v in V, F t v := by
          exact integral_add hb hi.integral_prod_left
        _ = _ := by
          rw [integral_integral_swap (f := F) hi]
  have hzero (G : ℝ → ℝ) (hg : Function.support G ⊆ T) :
      (∫ t in T, G t) = ∫ t, G t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_contra hn
    exact ht (hg hn)
  refine expansion_congr htr (hzero H ?_)
    (hzero _ (value_support_scaled hH hs)) ?_
  · intro t ht
    obtain ⟨hl, hr⟩ := hH ht
    exact ⟨by linarith, hr⟩
  · intro v hv
    exact hzero _ (slice_support hH hv.1.le)

private theorem progression_truncation (G : ℝ → ℝ)
    (hg : Function.support G ⊆ Set.Icc 0 2)
    {x A : ℝ} (hx : 0 < x) (hA : 1 ≤ A)
    {q : ℕ} (hq : 1 ≤ q) (j : Fin q) :
    typeIIProgressionAt G x A q j.val =
      ∑ m ∈ Finset.Icc (0 : ℤ) ⌈2 * x⌉,
        G ((A * ((m : ℝ) * (q : ℝ) + (j.val : ℝ))) / x) := by
  unfold typeIIProgressionAt
  apply tsum_eq_sum
  intro m hm
  by_contra hn
  obtain ⟨hl, hr⟩ := hg hn
  have hA0 : 0 < A := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hj : (j.val : ℝ) < (q : ℝ) := by exact_mod_cast j.isLt
  have hlow : 0 ≤ A * ((m : ℝ) * q + j.val) := by
    simpa using (le_div_iff₀ hx).mp hl
  have hhigh := (div_le_iff₀ hx).mp hr
  have hk : 0 ≤ (m : ℝ) * q + j.val :=
    nonneg_of_mul_nonneg_right hlow hA0
  have hm0 : 0 ≤ m := by
    by_contra h
    have hn1 : (m : ℝ) ≤ -1 := by
      exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hn1 hq0.le]
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmk : (m : ℝ) ≤ (m : ℝ) * q + j.val := by
    nlinarith [mul_nonneg hmR (sub_nonneg.mpr hq1),
      Nat.cast_nonneg (α := ℝ) j.val]
  have htop : (m : ℝ) ≤ 2 * x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hk]
  have hh : (m : ℝ) ≤ (⌈2 * x⌉ : ℤ) := htop.trans (Int.le_ceil _)
  exact hm (Finset.mem_Icc.mpr ⟨hm0, by exact_mod_cast hh⟩)

private theorem expansion_progression {H : ℝ → ℝ}
    (hc : ContDiff ℝ 1 H)
    (hH : Function.support H ⊆ Set.Icc 1 2)
    {s x A : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hA : 1 ≤ A)
    {q : ℕ} (hq : 1 ≤ q) (j : Fin q) :
    scaleExpansion H s (fun G => typeIIProgressionAt G x A q j.val) := by
  let I := Finset.Icc (0 : ℤ) ⌈2 * x⌉
  let z (m : ℤ) := (A * ((m : ℝ) * (q : ℝ) + (j.val : ℝ))) / x
  have ht : scaleExpansion H s (fun G => ∑ m ∈ I, G (z m)) :=
    expansion_sum I (fun m G => G (z m))
      (fun m _ => expansion_eval hc hs (z m))
  have hb : Function.support H ⊆ Set.Icc 0 2 := by
    intro t ht
    obtain ⟨hl, hr⟩ := hH ht
    exact ⟨by linarith, hr⟩
  refine expansion_congr ht
    (progression_truncation H hb hx hA hq j).symm
    (progression_truncation _ (value_support_scaled hH hs) hx hA hq j).symm ?_
  intro v hv
  exact (progression_truncation _ (slice_support hH hv.1.le) hx hA hq j).symm

private theorem expansion_kernel {H : ℝ → ℝ}
    (hc : ContDiff ℝ 1 H)
    (hH : Function.support H ⊆ Set.Icc 1 2)
    {s x U : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hU : 1 ≤ U)
    (u : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    scaleExpansion H s (fun G => typeIIKernel G x U u q) := by
  unfold typeIIKernel
  refine expansion_sum (quadraticRoots u)
    (fun r G => ∑ j ∈ typeIIClasses q (typeIILiftNat u r),
      (typeIIProgressionAt G x U q j.val -
        ((∫ t, G t) * x) / (U * (q : ℝ)))) ?_
  intro r _
  refine expansion_sum (typeIIClasses q (typeIILiftNat u r))
    (fun j G => typeIIProgressionAt G x U q j.val -
      ((∫ t, G t) * x) / (U * (q : ℝ))) ?_
  intro j _
  exact expansion_sub
    (expansion_progression hc hH hs hx hU hq j)
    (expansion_mul_div (expansion_integral hc hH hs) x (U * (q : ℝ)))

private theorem kernel_scale (H : ℝ → ℝ) (x : ℝ)
    {U : ℝ} (hU : 0 < U) {u : ℕ} (hu : 0 < u)
    (q : ℕ) :
    typeIIKernel H x (u : ℝ) u q =
      typeIIKernel (fun t => H (((u : ℝ) / U) * t)) x U u q := by
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have hs : 0 < (u : ℝ) / U := div_pos hu0 hU
  have hi :
      (∫ t, H (((u : ℝ) / U) * t)) =
        ((u : ℝ) / U)⁻¹ * (∫ t, H t) := by
    simpa only [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] using
      Measure.integral_comp_mul_left H ((u : ℝ) / U)
  unfold typeIIKernel
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  rw [hi]
  congr 1
  · unfold typeIIProgressionAt
    apply tsum_congr
    intro m
    congr 1
    field_simp
    <;> ring
  · by_cases hq : q = 0
    · simp [hq]
    · have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      field_simp
      <;> ring

private theorem expansion_fixed_interval {H : ℝ → ℝ} {s : ℝ}
    {L : (ℝ → ℝ) → ℝ} (h : scaleExpansion H s L)
    (hs : s ≤ 2) :
    IntegrableOn
      (fun v => if v ≤ s then L (typeIISlice H v) else 0)
      (Set.Ioc (1 : ℝ) 2) volume ∧
    L (fun t => H (s * t)) =
      L H + ∫ v in Set.Ioc (1 : ℝ) 2,
        if v ≤ s then L (typeIISlice H v) else 0 := by
  have he :
      (fun v => if v ≤ s then L (typeIISlice H v) else 0) =
        (Set.Iic s).indicator (fun v => L (typeIISlice H v)) := by
    funext v
    simp [Set.indicator, Set.mem_Iic]
  have hint :
      Set.Ioc (1 : ℝ) 2 ∩ Set.Iic s = Set.Ioc (1 : ℝ) s := by
    rw [Set.Ioc_inter_Iic, inf_eq_right.mpr hs]
  constructor
  · rw [he, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
      Set.inter_comm, hint]
    exact h.1
  · rw [he, setIntegral_indicator measurableSet_Iic, hint]
    exact h.2

private theorem unit_interval_integral_bound (f : ℝ → ℂ) {E : ℝ}
    (h : ∀ v ∈ Set.Ioc (1 : ℝ) 2, ‖f v‖ ≤ E) :
    ‖∫ v in Set.Ioc (1 : ℝ) 2, f v‖ ≤ E := by
  have hb : ∀ᵐ v ∂volume.restrict (Set.Ioc (1 : ℝ) 2), ‖f v‖ ≤ E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact h v hv
  have hn := MeasureTheory.norm_integral_le_of_norm_le_const
    (C := E) (μ := volume.restrict (Set.Ioc (1 : ℝ) 2)) (f := f) hb
  have hv : (volume.restrict (Set.Ioc (1 : ℝ) 2)).real Set.univ = 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  rwa [hv, mul_one] at hn

private def cutoffCoeff (a : ℕ → ℂ) (U v : ℝ) (u : ℕ) : ℂ :=
  (if v ≤ (u : ℝ) / U then (1 : ℂ) else 0) * a u

private theorem cutoffCoeff_bound {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ 1) (U v : ℝ) :
    ∀ n, ‖cutoffCoeff a U v n‖ ≤ 1 := by
  intro n
  unfold cutoffCoeff
  split_ifs <;> simp [ha n]

private def rowCoupledSum (H : ℝ → ℝ) (Φ : ℕ → ℝ)
    (x U Q : ℝ) (a b : ℕ → ℂ) : ℂ :=
  ∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q,
    a u * b q * (Φ q : ℂ) *
      (typeIIKernel H x (u : ℝ) u q : ℂ)

private theorem physical_separation_bound
    {H : ℝ → ℝ} (hc : ContDiff ℝ 1 H)
    (hH : Function.support H ⊆ Set.Icc 1 2)
    {x U Q E : ℝ} (hx : 0 < x) (hU : 1 ≤ U) (hQ : 1 ≤ Q)
    (Φ : ℕ → ℝ) (a b : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1)
    (hbound : ∀ G, typeIIWeightFamily H G →
      ∀ a' b' : ℕ → ℂ, (∀ n, ‖a' n‖ ≤ 1) → (∀ n, ‖b' n‖ ≤ 1) →
        ‖typeIISeparatedSum G Φ x U Q a' b'‖ ≤ E) :
    ‖rowCoupledSum H Φ x U Q a b‖ ≤ 2 * E := by
  let I := typeIIBox U
  let J := typeIISqBox Q
  let s (u : ℕ) := (u : ℝ) / U
  let c (u q : ℕ) := a u * b q * (Φ q : ℂ)
  let d (u q : ℕ) (v : ℝ) : ℝ :=
    if v ≤ s u then typeIIKernel (typeIISlice H v) x U u q else 0
  let f (u q : ℕ) (v : ℝ) : ℂ := c u q * (d u q v : ℂ)
  have hu0 : 0 < U := by linarith
  have hex (u : ℕ) (hu : u ∈ I) (q : ℕ) (hq : q ∈ J) :
      IntegrableOn (d u q) (Set.Ioc (1 : ℝ) 2) volume ∧
      typeIIKernel H x (u : ℝ) u q =
        typeIIKernel H x U u q +
          ∫ v in Set.Ioc (1 : ℝ) 2, d u q v := by
    have hscale := box_scale hU hu
    have hu1 : 0 < u := by
      exact_mod_cast (show (0 : ℝ) < u by linarith [(box_bounds hu).1])
    have hq1 : 1 ≤ q := by
      have hq2 := (box_bounds (Finset.mem_filter.mp hq).1).1
      exact_mod_cast (show (1 : ℝ) ≤ q by linarith)
    have he := expansion_fixed_interval
      (expansion_kernel hc hH hscale.1 hx hU u hq1) hscale.2
    refine ⟨he.1, ?_⟩
    rw [kernel_scale H x hu0 hu1 q]
    exact he.2
  have hf (u : ℕ) (hu : u ∈ I) (q : ℕ) (hq : q ∈ J) :
      IntegrableOn (f u q) (Set.Ioc (1 : ℝ) 2) volume := by
    have hd : Integrable (d u q)
        (volume.restrict (Set.Ioc (1 : ℝ) 2)) := (hex u hu q hq).1
    have hdC : Integrable (fun v => (d u q v : ℂ))
        (volume.restrict (Set.Ioc (1 : ℝ) 2)) := hd.ofReal
    exact hdC.const_mul (c u q)
  have hterm (u : ℕ) (hu : u ∈ I) (q : ℕ) (hq : q ∈ J) :
      c u q * (typeIIKernel H x (u : ℝ) u q : ℂ) =
        c u q * (typeIIKernel H x U u q : ℂ) +
          ∫ v in Set.Ioc (1 : ℝ) 2, f u q v := by
    rw [(hex u hu q hq).2, Complex.ofReal_add, mul_add]
    unfold f
    rw [integral_const_mul, integral_complex_ofReal]
  have he :
      rowCoupledSum H Φ x U Q a b =
        typeIISeparatedSum H Φ x U Q a b +
          ∫ v in Set.Ioc (1 : ℝ) 2,
            ∑ u ∈ I, ∑ q ∈ J, f u q v := by
    unfold rowCoupledSum typeIISeparatedSum
    rw [integral_finsetSum I
      (fun u hu => integrable_finsetSum J (fun q hq => hf u hu q hq))]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [integral_finsetSum J (fun q hq => hf u hu q hq),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    exact hterm u hu q hq
  have hbase := hbound H (Or.inl rfl) a b ha hb
  have hdint :
      ‖∫ v in Set.Ioc (1 : ℝ) 2,
        ∑ u ∈ I, ∑ q ∈ J, f u q v‖ ≤ E := by
    apply unit_interval_integral_bound
    intro v hv
    have hs := hbound (typeIISlice H v) (Or.inr ⟨v, hv, rfl⟩)
      (cutoffCoeff a U v) b (cutoffCoeff_bound ha U v) hb
    have hrew :
        (∑ u ∈ I, ∑ q ∈ J, f u q v) =
          typeIISeparatedSum (typeIISlice H v) Φ x U Q
            (cutoffCoeff a U v) b := by
      unfold typeIISeparatedSum
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro q _
      unfold f c d s cutoffCoeff
      by_cases ht : v ≤ (u : ℝ) / U <;> simp [ht]
    rw [hrew]
    exact hs
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add hbase hdint).trans (by ring_nf; exact le_rfl))

private def doublyCoupledSum (H : ℝ → ℝ) (x P U Q : ℝ)
    (a b : ℕ → ℂ) : ℂ :=
  ∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q,
    (smoothModulusWeight (5 / 4) (((u : ℝ) * (q : ℝ)) / P) : ℂ) *
      (a u * b q * (typeIIKernel H x (u : ℝ) u q : ℂ))

private theorem double_separation_bound
    {H : ℝ → ℝ} (hc : ContDiff ℝ 1 H)
    (hH : Function.support H ⊆ Set.Icc 1 2)
    {x P U Q E : ℝ} (hx : 0 < x) (hU : 1 ≤ U) (hQ : 1 ≤ Q)
    (hE : 0 ≤ E)
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hbound : ∀ G, typeIIWeightFamily H G →
      ∀ Φ, typeIIModulusFamily U P Φ →
      ∀ a' b' : ℕ → ℂ, (∀ n, ‖a' n‖ ≤ 1) → (∀ n, ‖b' n‖ ≤ 1) →
        ‖typeIISeparatedSum G Φ x U Q a' b'‖ ≤ E) :
    ‖doublyCoupledSum H x P U Q a b‖ ≤ 4 * E := by
  let F := smoothModulusWeight (5 / 4)
  let s (u : ℕ) := (u : ℝ) / U
  let z (q : ℕ) := U * (q : ℝ) / P
  let g (u q : ℕ) :=
    a u * b q * (typeIIKernel H x (u : ℝ) u q : ℂ)
  have hF : ContDiff ℝ 1 F :=
    (smoothModulusWeight_properties
      (show (1 : ℝ) < 5 / 4 by norm_num)).1.of_le (by simp)
  have hbase :
      ‖∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q,
        (F (z q) : ℂ) * g u q‖ ≤ 2 * E := by
    have h := physical_separation_bound hc hH hx hU hQ
      (fun q => F (z q)) a b ha hb
      (fun G hG => hbound G hG _ (Or.inl rfl))
    simpa only [rowCoupledSum, g, mul_assoc, mul_comm, mul_left_comm] using h
  have hslice (v : ℝ) (hv : v ∈ Set.Ioc (1 : ℝ) 2) :
      ‖∑ u ∈ typeIIBox U, ∑ q ∈ typeIISqBox Q,
        (if v ≤ s u then (1 : ℂ) else 0) *
          ((z q * deriv F (v * z q) : ℝ) : ℂ) * g u q‖ ≤ 2 * E := by
    let Φ (q : ℕ) := z q * deriv F (v * z q)
    have hΦ : typeIIModulusFamily U P Φ := Or.inr ⟨v, hv, rfl⟩
    have h := physical_separation_bound hc hH hx hU hQ
      Φ (cutoffCoeff a U v) b (cutoffCoeff_bound ha U v) hb
      (fun G hG => hbound G hG Φ hΦ)
    simpa only [rowCoupledSum, cutoffCoeff, Φ, g, s,
      mul_assoc, mul_comm, mul_left_comm] using h
  have h := bilinear_smooth_scale_separation
    (typeIIBox U) (typeIISqBox Q) F hF s
    (fun _ hu => box_scale hU hu) z g
    (show 0 ≤ 2 * E by positivity) hbase hslice
  have hU0 : 0 < U := by linarith
  have he (u q : ℕ) :
      s u * z q = (u : ℝ) * (q : ℝ) / P := by
    unfold s z
    by_cases hp : P = 0
    · simp [hp]
    · field_simp
      <;> ring
  simp_rw [he] at h
  change ‖doublyCoupledSum H x P U Q a b‖ ≤ 2 * (2 * E) at h
  exact h.trans (by linarith)

private def normalizedLogCoeff (R : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ typeIIBox R then
    ((Real.log (n : ℝ) / Real.log (2 * R) : ℝ) : ℂ) * a n
  else 0

private theorem normalizedLogCoeff_bound {R : ℝ} (hR : 1 ≤ R)
    {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) :
    ∀ n, ‖normalizedLogCoeff R a n‖ ≤ 1 := by
  intro n
  unfold normalizedLogCoeff
  by_cases hn : n ∈ typeIIBox R
  · rw [if_pos hn]
    obtain ⟨hl, hr⟩ := box_bounds hn
    have hp : (0 : ℝ) < n := by linarith
    have hL : 0 < Real.log (2 * R) := Real.log_pos (by linarith)
    have h0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have h1 : Real.log (n : ℝ) / Real.log (2 * R) ≤ 1 :=
      (div_le_one hL).2 (Real.log_le_log hp hr.le)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg h0 hL.le)]
    simpa using mul_le_mul h1 (ha n) (norm_nonneg _) zero_le_one
  · simp [hn]

private theorem normalizedLogCoeff_eq {R : ℝ} (hR : 1 ≤ R)
    (a : ℕ → ℂ) {n : ℕ} (hn : n ∈ typeIIBox R) :
    (Real.log (2 * R) : ℂ) * normalizedLogCoeff R a n =
      (Real.log (n : ℝ) : ℂ) * a n := by
  have hp : 0 < Real.log (2 * R) := Real.log_pos (by linarith)
  rw [normalizedLogCoeff, if_pos hn, ← mul_assoc, ← Complex.ofReal_mul]
  have he : Real.log (2 * R) *
      (Real.log (n : ℝ) / Real.log (2 * R)) = Real.log (n : ℝ) := by
    field_simp
  rw [he]

private theorem logarithmic_split (H : ℝ → ℝ) (x P : ℝ)
    {U Q : ℝ} (hU : 1 ≤ U) (hQ : 1 ≤ Q) (a b : ℕ → ℂ) :
    typeIIAlignedSum H x P U Q a b =
      (Real.log (2 * U) : ℂ) *
        doublyCoupledSum H x P U Q (normalizedLogCoeff U a) b +
      (Real.log (2 * Q) : ℂ) *
        doublyCoupledSum H x P U Q a (normalizedLogCoeff Q b) := by
  unfold typeIIAlignedSum doublyCoupledSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hq' := (Finset.mem_filter.mp hq).1
  have hu0 : (0 : ℝ) < u := by linarith [(box_bounds hu).1]
  have hq0 : (0 : ℝ) < q := by linarith [(box_bounds hq').1]
  have hau := normalizedLogCoeff_eq hU a hu
  have hbq := normalizedLogCoeff_eq hQ b hq'
  rw [fsixWindowWeight, Nat.cast_mul, Real.log_mul hu0.ne' hq0.ne',
    Complex.ofReal_mul, Complex.ofReal_add]
  let W : ℂ :=
    (smoothModulusWeight (5 / 4) (((u : ℝ) * (q : ℝ)) / P) : ℂ)
  let K : ℂ := (typeIIKernel H x (u : ℝ) u q : ℂ)
  change a u * b q *
      (W * ((Real.log (u : ℝ) : ℂ) + (Real.log (q : ℝ) : ℂ))) * K =
    (Real.log (2 * U) : ℂ) *
      (W * (normalizedLogCoeff U a u * b q * K)) +
    (Real.log (2 * Q) : ℂ) *
      (W * (a u * normalizedLogCoeff Q b q * K))
  calc
    _ = W * (((Real.log (u : ℝ) : ℂ) * a u) * b q * K) +
        W * (a u * ((Real.log (q : ℝ) : ℂ) * b q) * K) := by ring
    _ = _ := by
      rw [← hau, ← hbq]
      ring

theorem typeII_separated_reduction
    (w : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc 1 2)
    {x P U Q E₀ : ℝ}
    (hx : 0 < x) (hU : 1 ≤ U) (hQ : 1 ≤ Q)
    (hE₀ : 0 ≤ E₀)
    (hbound :
      ∀ H, typeIIWeightFamily (fun t => (w t).re) H →
      ∀ Φ, typeIIModulusFamily U P Φ →
      ∀ α' β' : ℕ → ℂ,
        (∀ u, ‖α' u‖ ≤ 1) → (∀ q, ‖β' q‖ ≤ 1) →
        ‖typeIISeparatedSum H Φ x U Q α' β'‖ ≤ E₀)
    (α β : ℕ → ℂ)
    (hα : ∀ u, ‖α u‖ ≤ 1) (hβ : ∀ q, ‖β q‖ ≤ 1) :
    ‖typeIIAlignedSum (fun t => (w t).re) x P U Q α β‖ ≤
      4 * (Real.log (2 * U) + Real.log (2 * Q)) * E₀ := by
  let H : ℝ → ℝ := fun t => (w t).re
  obtain ⟨hc, hs⟩ := typeII_real_window w hw
  have hc1 : ContDiff ℝ 1 H := hc.of_le (by simp)
  have h₁ := double_separation_bound hc1 hs hx hU hQ hE₀
    (normalizedLogCoeff U α) β
    (normalizedLogCoeff_bound hU hα) hβ hbound
  have h₂ := double_separation_bound hc1 hs hx hU hQ hE₀
    α (normalizedLogCoeff Q β)
    hα (normalizedLogCoeff_bound hQ hβ) hbound
  have hLU : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hLQ : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
  rw [logarithmic_split _ _ _ hU hQ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hLU, Real.norm_of_nonneg hLQ]
  calc
    _ ≤ Real.log (2 * U) * (4 * E₀) +
        Real.log (2 * Q) * (4 * E₀) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hLU)
        (mul_le_mul_of_nonneg_left h₂ hLQ)
    _ = _ := by ring

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes

end
