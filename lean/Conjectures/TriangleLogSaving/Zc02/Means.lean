import Conjectures.TriangleLogSaving.Zc02.Base

/- Adapts lingfengalg's Pc04.MontgomeryUpper, verified commit 5b1d2341db.
   The new estimates retain both leading constants in the pair sum. -/
open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Topology ArithmeticFunction.vonMangoldt

noncomputable section
namespace ZDen

private lemma continuous_finset_sum' {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma sum_vonMangoldt_Icc_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, Λ n) ≤ 6 * (N : ℝ) := by
  have hpsi : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, Λ n := by
    rw [Chebyshev.psi_eq_sum_Icc]
    simp only [Nat.floor_natCast]
    have hsp : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsp, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [← hpsi]
  have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast
    linarith
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma sum_exp_neg_nat {r : ℝ} (hr : 0 < r) (M : ℕ) :
    ∑ k ∈ Finset.range M, Real.exp (-r * (k : ℝ)) ≤ 1 / (1 - Real.exp (-r)) := by
  have hq_pos : 0 < Real.exp (-r) := Real.exp_pos _
  have hq_lt1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew : ∑ k ∈ Finset.range M, Real.exp (-r * (k : ℝ)) =
      ∑ k ∈ Finset.range M, (Real.exp (-r)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hrew, geom_sum_eq hq_lt1.ne]
  have h1 : 1 - Real.exp (-r) ^ M ≤ 1 := by linarith [pow_nonneg hq_pos.le M]
  have hden : 0 < 1 - Real.exp (-r) := by linarith
  have heq : (Real.exp (-r) ^ M - 1) / (Real.exp (-r) - 1) =
      (1 - Real.exp (-r) ^ M) / (1 - Real.exp (-r)) := by
    field_simp [hden.ne', (show Real.exp (-r) - 1 ≠ 0 by linarith)]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right h1 hden.le

private lemma linear_exp_decay {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    (1 + u) * Real.exp (-r * u) ≤ (1 + 2 / r) * Real.exp (-(r / 2) * u) := by
  have h1 : 1 + (r / 2) * u ≤ Real.exp ((r / 2) * u) := by
    linarith [Real.add_one_le_exp ((r / 2) * u)]
  have h2 : u * Real.exp (-(r / 2) * u) ≤ 2 / r := by
    rw [show -(r / 2) * u = -((r / 2) * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hr]
    nlinarith
  have h3 : (1 + u) * Real.exp (-(r / 2) * u) ≤ 1 + 2 / r := by
    have he1 : Real.exp (-(r / 2) * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [show (1 + u) * Real.exp (-(r / 2) * u) =
      Real.exp (-(r / 2) * u) + u * Real.exp (-(r / 2) * u) by ring]
  calc
    (1 + u) * Real.exp (-r * u)
      = ((1 + u) * Real.exp (-(r / 2) * u)) * Real.exp (-(r / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (1 + 2 / r) * Real.exp (-(r / 2) * u) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

private lemma sum_shift_linear_exp {r : ℝ} (hr : 0 < r) {L : ℝ} (hL : 0 ≤ L) (M : ℕ) :
    ∑ k ∈ Finset.range M,
      (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-r * |(k : ℝ) * Real.log 2 - L|) ≤
      2 * (1 + 2 / r) / (1 - Real.exp (-(r * Real.log 2 / 2))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep : 0 < r * Real.log 2 / 2 := by positivity
  let k0 : ℕ := ⌊L / Real.log 2⌋₊
  have hk0_le : (k0 : ℝ) * Real.log 2 ≤ L := by
    have h := Nat.floor_le (show 0 ≤ L / Real.log 2 by positivity)
    exact (le_div_iff₀ hl2).mp h
  have hk0_gt : L < ((k0 : ℝ) + 1) * Real.log 2 := by
    have h := Nat.lt_floor_add_one (L / Real.log 2)
    exact (div_lt_iff₀ hl2).mp h
  have hpt : ∀ k : ℕ,
      (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-r * |(k : ℝ) * Real.log 2 - L|) ≤
      (1 + 2 / r) * Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) :=
    fun k => linear_exp_decay hr (abs_nonneg _)
  have hle_split :
      ∑ k ∈ Finset.range M, Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
      2 / (1 - Real.exp (-(r * Real.log 2 / 2))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => k ≤ k0)]
    have hlo : ∑ k ∈ (Finset.range M).filter (fun k => k ≤ k0),
        Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
        1 / (1 - Real.exp (-(r * Real.log 2 / 2))) := by
      have hterm : ∀ k ∈ (Finset.range M).filter (fun k => k ≤ k0),
          Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
          Real.exp (-(r * Real.log 2 / 2) * ((k0 - k : ℕ) : ℝ)) := by
        intro k hk
        have hle : k ≤ k0 := (Finset.mem_filter.mp hk).2
        have hsub : ((k0 - k : ℕ) : ℝ) = (k0 : ℝ) - (k : ℝ) := Nat.cast_sub hle
        have habs : ((k0 - k : ℕ) : ℝ) * Real.log 2 ≤ |(k : ℝ) * Real.log 2 - L| := by
          rw [hsub]
          have h1 : ((k0 : ℝ) - (k : ℝ)) * Real.log 2 ≤ L - (k : ℝ) * Real.log 2 := by
            nlinarith
          have h2 : L - (k : ℝ) * Real.log 2 ≤ |(k : ℝ) * Real.log 2 - L| := by
            have := neg_le_abs ((k : ℝ) * Real.log 2 - L)
            linarith
          linarith
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hinj : ∀ a ∈ (Finset.range M).filter (fun k => k ≤ k0),
          ∀ b ∈ (Finset.range M).filter (fun k => k ≤ k0),
            k0 - a = k0 - b → a = b := by
        intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have hmaps : ((Finset.range M).filter (fun k => k ≤ k0)).image (fun k => k0 - k) ⊆
          Finset.range (k0 + 1) := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        have hk' := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      calc
        ∑ k ∈ (Finset.range M).filter (fun k => k ≤ k0),
            Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|)
          ≤ ∑ k ∈ (Finset.range M).filter (fun k => k ≤ k0),
              Real.exp (-(r * Real.log 2 / 2) * ((k0 - k : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ∑ d ∈ ((Finset.range M).filter (fun k => k ≤ k0)).image (fun k => k0 - k),
              Real.exp (-(r * Real.log 2 / 2) * (d : ℝ)) :=
            (Finset.sum_image (f := fun d : ℕ => Real.exp (-(r * Real.log 2 / 2) * (d : ℝ))) hinj).symm
        _ ≤ ∑ d ∈ Finset.range (k0 + 1), Real.exp (-(r * Real.log 2 / 2) * (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => (Real.exp_pos _).le)
        _ ≤ 1 / (1 - Real.exp (-(r * Real.log 2 / 2))) := sum_exp_neg_nat hstep (k0 + 1)
    have hhi : ∑ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
        Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
        1 / (1 - Real.exp (-(r * Real.log 2 / 2))) := by
      have hterm : ∀ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
          Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
          Real.exp (-(r * Real.log 2 / 2) * ((k - (k0 + 1) : ℕ) : ℝ)) := by
        intro k hk
        have hgt : k0 + 1 ≤ k := by have := (Finset.mem_filter.mp hk).2; omega
        have hsub : ((k - (k0 + 1) : ℕ) : ℝ) = (k : ℝ) - ((k0 : ℝ) + 1) := by
          rw [Nat.cast_sub hgt]; push_cast; ring
        have habs : ((k - (k0 + 1) : ℕ) : ℝ) * Real.log 2 ≤ |(k : ℝ) * Real.log 2 - L| := by
          rw [hsub]
          have h1 : ((k : ℝ) - ((k0 : ℝ) + 1)) * Real.log 2 ≤ (k : ℝ) * Real.log 2 - L := by
            nlinarith
          exact h1.trans (le_abs_self _)
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hinj : ∀ a ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
          ∀ b ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
            a - (k0 + 1) = b - (k0 + 1) → a = b := by
        intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have hmaps : ((Finset.range M).filter (fun k => ¬ k ≤ k0)).image (fun k => k - (k0 + 1)) ⊆
          Finset.range M := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        have hkM := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_range.mpr (by omega)
      calc
        ∑ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
            Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|)
          ≤ ∑ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
              Real.exp (-(r * Real.log 2 / 2) * ((k - (k0 + 1) : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ∑ d ∈ ((Finset.range M).filter (fun k => ¬ k ≤ k0)).image (fun k => k - (k0 + 1)),
              Real.exp (-(r * Real.log 2 / 2) * (d : ℝ)) :=
            (Finset.sum_image (f := fun d : ℕ => Real.exp (-(r * Real.log 2 / 2) * (d : ℝ))) hinj).symm
        _ ≤ ∑ d ∈ Finset.range M, Real.exp (-(r * Real.log 2 / 2) * (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => (Real.exp_pos _).le)
        _ ≤ 1 / (1 - Real.exp (-(r * Real.log 2 / 2))) := sum_exp_neg_nat hstep M
    linarith [show (2 : ℝ) / (1 - Real.exp (-(r * Real.log 2 / 2))) =
      1 / (1 - Real.exp (-(r * Real.log 2 / 2))) +
        1 / (1 - Real.exp (-(r * Real.log 2 / 2))) by ring]
  calc
    ∑ k ∈ Finset.range M,
        (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-r * |(k : ℝ) * Real.log 2 - L|)
      ≤ ∑ k ∈ Finset.range M, (1 + 2 / r) * Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = (1 + 2 / r) * ∑ k ∈ Finset.range M, Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) := by
        rw [Finset.mul_sum]
    _ ≤ (1 + 2 / r) * (2 / (1 - Real.exp (-(r * Real.log 2 / 2)))) :=
        mul_le_mul_of_nonneg_left hle_split (by positivity)
    _ = 2 * (1 + 2 / r) / (1 - Real.exp (-(r * Real.log 2 / 2))) := by ring

private lemma dirTerm_eq_coeff (L s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    dirTerm L s n = coeff L n * ((n : ℂ) ^ (-(s : ℂ) * Complex.I)) := by
  simp [dirTerm, coeff, hn]

private lemma norm_nat_cpow_imag {n : ℕ} (hn : n ≠ 0) (s : ℝ) :
    ‖(n : ℂ) ^ (-(s : ℂ) * Complex.I)‖ = 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hnpos.le]
  have hre : (((Real.log n : ℝ) : ℂ) * (-(s : ℂ) * Complex.I)).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, Real.exp_zero]

private lemma coeff_weighted_sq_sum_le :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ L : ℝ, 0 ≤ L → ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖coeff L n‖ ^ 2) ≤ C2 * Real.exp L * (L + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Cblk : ℝ := 2 * (1 + 2 / (3 : ℝ)) / (1 - Real.exp (-(3 * Real.log 2 / 2)))
  have hden_pos : 0 < 1 - Real.exp (-(3 * Real.log 2 / 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -(3 * Real.log 2 / 2) < 0)]
  have hCblk_pos : 0 < Cblk := by unfold Cblk; positivity
  refine ⟨19200 * Cblk, by positivity, fun L hL N _ => ?_⟩
  let K : ℕ := Nat.log 2 N + 1
  have hmaps : ∀ n ∈ Finset.Icc 1 N, Nat.log 2 n ∈ Finset.range K := by
    intro n hn
    have hle : n ≤ N := (Finset.mem_Icc.mp hn).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hle))
  calc
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖coeff L n‖ ^ 2
      = ∑ k ∈ Finset.range K,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.log 2 n = k), (n : ℝ) * ‖coeff L n‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.range K,
          19200 * Real.exp L * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
            Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|) := by
        refine Finset.sum_le_sum fun k _ => ?_
        let B := (Finset.Icc 1 N).filter (fun n => Nat.log 2 n = k)
        have hB_sub : B ⊆ Finset.Icc 1 (2 ^ (k + 1)) := by
          intro n hn
          obtain ⟨hnI, hkn⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
          have hlt : n < 2 ^ (k + 1) := by
            rw [← hkn]
            exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
          exact Finset.mem_Icc.mpr ⟨hn1, hlt.le⟩
        have hterm : ∀ n ∈ B,
            (n : ℝ) * ‖coeff L n‖ ^ 2 ≤
            Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
              (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) := by
          intro n hn
          obtain ⟨hnI, hkn⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
          have hn0 : n ≠ 0 := by omega
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hlo : (2 : ℝ) ^ k ≤ (n : ℝ) := by
            rw [← hkn]
            exact_mod_cast Nat.pow_log_le_self 2 hn0
          have hhi : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            have hlt : n < 2 ^ (k + 1) := by
              rw [← hkn]
              exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
            exact_mod_cast hlt.le
          have hlog_lo : (k : ℝ) * Real.log 2 ≤ Real.log n := by
            have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hlo
            rwa [Real.log_pow] at h
          have hlog_hi : Real.log n ≤ ((k : ℝ) + 1) * Real.log 2 := by
            have h := Real.log_le_log hnpos hhi
            rw [Real.log_pow] at h
            simpa [Nat.cast_add, Nat.cast_one] using h
          have hlog_gap : |(k : ℝ) * Real.log 2 - L| - Real.log 2 ≤ |Real.log n - L| := by
            have h1 : |Real.log n - (k : ℝ) * Real.log 2| ≤ Real.log 2 := by
              rw [abs_of_nonneg (by linarith)]
              linarith
            have h2 := abs_sub_le ((k : ℝ) * Real.log 2) (Real.log n) L
            rw [abs_sub_comm ((k : ℝ) * Real.log 2) (Real.log n)] at h2
            linarith
          have hlog_le_prod : Real.log n ≤ (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) := by
            have hlog2_le1 : Real.log 2 ≤ 1 := by
              linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : (k : ℝ) * Real.log 2 - L ≤ |(k : ℝ) * Real.log 2 - L| := le_abs_self _
            nlinarith [abs_nonneg ((k : ℝ) * Real.log 2 - L)]
          have hh_sq : |hKern L (Real.log n)| ^ 2 ≤
              1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
            have h1 := hKern_abs_le (u := Real.log n) hL
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            have h3 : (10 * Real.exp (-2 * |Real.log n - L|)) ^ 2 =
                100 * Real.exp (-4 * |Real.log n - L|) := by
              rw [mul_pow, ← Real.exp_nat_mul, show (10 : ℝ) ^ 2 = 100 by norm_num]
              congr 2
              push_cast
              ring
            have h4 : Real.exp (-4 * |Real.log n - L|) ≤
                16 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
              have h16 : (16 : ℝ) = Real.exp (4 * Real.log 2) := by
                rw [show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
                    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
                norm_num
              rw [h16, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith)
            nlinarith
          have hnorm_sq : (n : ℝ) * ‖coeff L n‖ ^ 2 = (Λ n) ^ 2 * |hKern L (Real.log n)| ^ 2 := by
            simp only [coeff, ite_eq_right hn0, Complex.norm_real, Real.norm_eq_abs,
              abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt hnpos.le]
            field_simp [hnpos.ne']
          rw [hnorm_sq]
          have hlam : (Λ n) ^ 2 ≤ Λ n * Real.log n := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log
              ArithmeticFunction.vonMangoldt_nonneg
          calc
            (Λ n) ^ 2 * |hKern L (Real.log n)| ^ 2
              ≤ (Λ n * Real.log n) * (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) :=
                mul_le_mul hlam hh_sq (sq_nonneg _)
                  (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
                    (Real.log_nonneg (by exact_mod_cast hn1)))
            _ ≤ (Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|))) *
                  (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_le_prod ArithmeticFunction.vonMangoldt_nonneg)
                  (by positivity)
            _ = Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                  (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) := by ring
        have hsum_lam : ∑ n ∈ B, Λ n ≤ 12 * (2 : ℝ) ^ k := by
          have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => Λ n) hB_sub
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          have hch := sum_vonMangoldt_Icc_le (2 ^ (k + 1))
          have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by
            push_cast; rw [pow_succ]; ring
          linarith
        have h2k_exp : (2 : ℝ) ^ k * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) ≤
            Real.exp L * Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|) := by
          have h2e : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [h2e, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : (k : ℝ) * Real.log 2 - L ≤ |(k : ℝ) * Real.log 2 - L| := le_abs_self _
          linarith
        calc
          ∑ n ∈ B, (n : ℝ) * ‖coeff L n‖ ^ 2
            ≤ ∑ n ∈ B, Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) :=
              Finset.sum_le_sum hterm
          _ = (∑ n ∈ B, Λ n) * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) := by
              rw [← Finset.sum_mul]
          _ ≤ (12 * (2 : ℝ) ^ k) * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) :=
              mul_le_mul_of_nonneg_right hsum_lam (by positivity)
          _ = 19200 * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                ((2 : ℝ) ^ k * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) := by ring
          _ ≤ 19200 * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (Real.exp L * Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|)) :=
              mul_le_mul_of_nonneg_left h2k_exp (by positivity)
          _ = 19200 * Real.exp L * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|) := by ring
    _ = (19200 * Real.exp L * (L + 1)) * ∑ k ∈ Finset.range K,
          (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (19200 * Real.exp L * (L + 1)) * Cblk :=
        mul_le_mul_of_nonneg_left (sum_shift_linear_exp (r := 3) (by norm_num) hL K)
          (by positivity)
    _ = (19200 * Cblk) * Real.exp L * (L + 1) := by ring

private lemma coeff_norm_summable {L : ℝ} (hL : 0 ≤ L) :
    Summable (fun n : ℕ => ‖coeff L n‖) := by
  have hdom : Summable (fun n : ℕ => (20 * Real.exp (2 * L)) * ((1 : ℝ) / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
  by_cases hn0 : n = 0
  · simp [coeff, hn0]
  · by_cases hn1 : n = 1
    · subst hn1
      simp [coeff, hKern_zero]
      positivity
    · have hn2 : 2 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hh := hKern_exp_decay hL hlog_pos
      have hexp_log : Real.exp (-2 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
        rw [show -2 * Real.log (n : ℝ) = -((2 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnpos, one_div]
      rw [hexp_log] at hh
      have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnpos)
        rw [Real.log_sqrt hnpos.le] at h1
        linarith
      simp only [coeff, ite_eq_right hn0, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsqpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
      calc
        Λ n * |hKern L (Real.log n)| / Real.sqrt n
          ≤ (2 * Real.sqrt n) * (10 * Real.exp (2 * L) * (1 / (n : ℝ) ^ 2)) / Real.sqrt n := by
            refine div_le_div_of_nonneg_right ?_ hsqpos.le
            exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans hlog_sq) hh
              (abs_nonneg _) (by positivity)
        _ = (20 * Real.exp (2 * L)) * (1 / (n : ℝ) ^ 2) := by
            field_simp [hsqpos.ne']
            ring

theorem primeBound (hdiag : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 ≤ L → ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Finset.Icc 1 N, ‖coeff L n‖ ^ 2) ≤ (54/100)*L + C) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ L T : ℝ, 0 ≤ L → 0 < T →
      IntegrableOn (fun s : ℝ => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) (Icc 0 T) ∧
      (∫ s in Icc (0 : ℝ) T, ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) ≤ T * ((54/100)*L + Cp) + Cp * Real.exp L * (L + 1) := by
  obtain ⟨Cmv, hCmv, hMV⟩ := Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
  obtain ⟨C1, hC1, hS1⟩ := hdiag
  obtain ⟨C2, hC2, hS2⟩ := coeff_weighted_sq_sum_le
  refine ⟨max C1 (Cmv * C2), by positivity, fun L T hL hT => ?_⟩
  let P : ℕ → ℝ → ℂ := fun N s =>
    ∑ n ∈ Finset.Icc 1 (N + 1), coeff L n * ((n : ℂ) ^ (-(s : ℂ) * Complex.I))
  let Plim : ℝ → ℂ := fun s => ∑' n : ℕ, dirTerm L s n
  let M : ℝ := ∑' n : ℕ, ‖coeff L n‖
  have hcsum := coeff_norm_summable hL
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hP_eq_range : ∀ N s, P N s = ∑ n ∈ Finset.range (N + 2), dirTerm L s n := by
    intro N s
    have hsp : Finset.range (N + 2) = insert 0 (Finset.Icc 1 (N + 1)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0 : dirTerm L s 0 = 0 := by simp [dirTerm]
    rw [hsp, Finset.sum_insert (by simp), h0, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    exact (dirTerm_eq_coeff L s hn0).symm
  have htend : ∀ s : ℝ, Tendsto (fun N : ℕ => ‖P N s‖ ^ 2) atTop (𝓝 (‖Plim s‖ ^ 2)) := by
    intro s
    have hnorm_eq : ∀ n : ℕ, ‖dirTerm L s n‖ = ‖coeff L n‖ := by
      intro n
      by_cases hn : n = 0
      · simp [dirTerm, coeff, hn]
      · rw [dirTerm_eq_coeff L s hn, norm_mul, norm_nat_cpow_imag hn, mul_one]
    have hs_sum : Summable (dirTerm L s) :=
      Summable.of_norm (by simpa only [hnorm_eq] using hcsum)
    have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, dirTerm L s n) atTop (𝓝 (Plim s)) :=
      hs_sum.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N : ℕ => P N s) atTop (𝓝 (Plim s)) :=
      (hlim1.comp (tendsto_add_atTop_nat 2)).congr fun N => (hP_eq_range N s).symm
    exact (hlim2.norm).pow 2
  have hcont_P : ∀ N : ℕ, Continuous (fun s : ℝ => ‖P N s‖ ^ 2) := by
    intro N
    have hc : Continuous (P N) := by
      refine continuous_finset_sum' _ _ fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      refine continuous_const.mul ?_
      have heq : (fun s : ℝ => (n : ℂ) ^ (-(s : ℂ) * Complex.I)) =
          fun s : ℝ => Complex.exp (Complex.log (n : ℂ) * (-(s : ℂ) * Complex.I)) := by
        ext s; exact Complex.cpow_def_of_ne_zero hne _
      rw [heq]
      fun_prop
    exact hc.norm.pow 2
  have hmeas_lim : AEStronglyMeasurable (fun s : ℝ => ‖Plim s‖ ^ 2) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (hcont_P N).aestronglyMeasurable) (ae_of_all _ htend)
  have hbd_P : ∀ N : ℕ, ∀ s : ℝ, ‖‖P N s‖ ^ 2‖ ≤ M ^ 2 := by
    intro N s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hleM : ‖P N s‖ ≤ M := by
      calc
        ‖P N s‖
          ≤ ∑ n ∈ Finset.Icc 1 (N + 1), ‖coeff L n * ((n : ℂ) ^ (-(s : ℂ) * Complex.I))‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 (N + 1), ‖coeff L n‖ := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
            rw [norm_mul, norm_nat_cpow_imag hn0, mul_one]
        _ ≤ M := hcsum.sum_le_tsum (Finset.Icc 1 (N + 1)) (fun _ _ => norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hleM 2
  have hbound_int : IntegrableOn (fun _ : ℝ => M ^ 2) (Icc (0 : ℝ) T) :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hint_lim : IntegrableOn (fun s : ℝ => ‖Plim s‖ ^ 2) (Icc 0 T) := by
    refine hbound_int.mono' hmeas_lim (ae_of_all _ fun s => ?_)
    exact le_of_tendsto (htend s).norm (Filter.Eventually.of_forall fun N => hbd_P N s)
  have htend_int : Tendsto (fun N : ℕ => ∫ s in Icc (0 : ℝ) T, ‖P N s‖ ^ 2) atTop
      (𝓝 (∫ s in Icc (0 : ℝ) T, ‖Plim s‖ ^ 2)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M ^ 2)
      (fun N => (hcont_P N).aestronglyMeasurable) hbound_int
      (fun N => ae_of_all _ fun s => hbd_P N s) (ae_of_all _ htend)
  refine ⟨hint_lim, le_of_tendsto htend_int (Filter.Eventually.of_forall fun N => ?_)⟩
  have hmv := (abs_le.mp (hMV T hT (N + 1) (Nat.succ_pos N) (coeff L))).2
  have hs1 := hS1 L hL (N + 1) (Nat.succ_pos N)
  have hs2 := hS2 L hL (N + 1) (Nat.succ_pos N)
  have hmax1 : C1 ≤ max C1 (Cmv * C2) := le_max_left _ _
  have hmax2 : Cmv * C2 ≤ max C1 (Cmv * C2) := le_max_right _ _

  have h₁ := mul_le_mul_of_nonneg_left hs1 hT.le
  have h₂ := mul_le_mul_of_nonneg_left hs2 hCmv.le
  dsimp only [P]
  linarith only [hmv,h₁,h₂, mul_le_mul_of_nonneg_left hmax1 hT.le,
    mul_le_mul_of_nonneg_right hmax2 (show 0 ≤ Real.exp L * (L+1) by positivity)]

theorem primeZero : ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, ‖∑' n, dirTerm 0 s n‖ ≤ D := by
  have hc := coeff_norm_summable (L:=0) le_rfl
  refine ⟨(∑' n, ‖coeff 0 n‖) + 1, by positivity, ?_⟩
  intro s
  have he : (fun n => ‖dirTerm 0 s n‖) = (fun n => ‖coeff 0 n‖) := by
    funext n
    by_cases hn : n = 0
    · simp [hn, dirTerm, coeff]
    rw [dirTerm_eq_coeff 0 s hn, norm_mul, norm_nat_cpow_imag hn, mul_one]
  have h := norm_tsum_le_tsum_norm (f := fun n => dirTerm 0 s n) (by rw [he]; exact hc)
  rw [he] at h
  linarith
end ZDen
