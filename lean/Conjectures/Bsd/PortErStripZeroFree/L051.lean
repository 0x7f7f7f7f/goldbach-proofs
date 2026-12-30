import Conjectures.Bsd.PortErStripZeroFree.L014
import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L026
import Conjectures.Bsd.PortErStripZeroFree.L034
import Conjectures.Bsd.PortErStripZeroFree.L038

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Hecke/Poles.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter

structure Poles (a : ℕ → ℂ) (r : ℂ → ℂ) : Prop where
  summable (s : ℂ) : 1 < s.re → LSeriesSummable (primed a) s
  residues : Residues (LSeries (primed a)) r

variable {a b : ℕ → ℂ} {r r' : ℂ → ℂ}

theorem residues_of_summable (h : ∀ s : ℂ, 1 / 2 < s.re → LSeriesSummable a s) : Residues (LSeries a) fun _ => 0 :=
  .of_analytic fun s l => LSeries_analyticOnNhd a s
    ((LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1 / 2) fun y => h y).trans_lt (EReal.coe_lt_coe l))

theorem Residues.sum {ι : Type*} {F r : ι → ℂ → ℂ} (h : ∀ i, Residues (F i) (r i)) (T : Finset ι) :
    Residues (fun s => ∑ i ∈ T, F i s) fun s => ∑ i ∈ T, r i s := by
  induction T using Finset.cons_induction with
  | empty => exact .of_analytic fun _ _ => analyticAt_const (v := 0)
  | cons i T _ ih => simpa only [Finset.sum_cons] using (h i).add ih

namespace Poles

theorem sum {ι : Type*} {a : ι → ℕ → ℂ} {r : ι → ℂ → ℂ} (h : ∀ i, Poles (a i) (r i)) (T : Finset ι) :
    Poles (fun p => ∑ i ∈ T, a i p) fun s => ∑ i ∈ T, r i s := by
  have : primed (fun p => ∑ i ∈ T, a i p) = ∑ i ∈ T, primed (a i) := by ext; simp [primed, Finset.mul_sum]
  constructor <;> rw [this]
  · exact fun s l => .sum fun i _ => (h i).1 s l
  exact (Residues.sum (fun i => (h i).2) T).congr (fun s l => (LSeries_sum fun i _ => (h i).1 s l).symm) fun _ _ => rfl

theorem const_mul (h : Poles a r) (c : ℂ) : Poles (fun p => c * a p) fun s => c * r s := by
  have : primed (fun p => c * a p) = c • primed a := by ext; simp [primed, mul_left_comm]
  constructor <;> rw [this]
  exacts [fun s l => (h.1 s l).smul c, (h.2.const_mul c).congr (by simp) fun _ _ => rfl]

theorem congr (h : Poles a r) (e : ∀ᶠ p : ℕ in atTop, p.Prime → a p = b p) : Poles b r := by
  have k (s) : LSeriesSummable (primed b - primed a) s := LSeriesSummable_zero.congr' s (e.mono fun p k => by
    by_cases q : p.Prime <;> simp [primed, q, k])
  exact ⟨fun s l => by simpa using (h.1 s l).add (k s), (h.2.add (residues_of_summable fun s _ => k s)).congr
    (fun s l => by simp [← LSeries_add (h.1 s l) (k s)]) (by simp)⟩

theorem unique (h : Poles a r) (k : Poles b r') (e : ∀ᶠ p : ℕ in atTop, p.Prime → a p = b p) {s : ℂ} (l : 1 / 2 < s.re) : r s = r' s :=
  (h.congr e).2.unique k.2 l

end Poles
end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField Complex HeckeCharacters₂
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {m : ℕ} {τ : ℝ} {E : ℂ → ℂ} {s : ℂ}

theorem IsPoleClearedLFunction.order_ne_top (h : ψ.IsPoleClearedLFunction m τ E) (s) : analyticOrderAt E s ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (fun s _ => h.mild.1.analyticAt s) isPreconnected_univ trivial trivial
    (by simp [(h.mild.1.analyticAt 1).analyticOrderAt_eq_zero.2 h.at_one])

theorem IsPoleClearedLFunction.order_eq_zero (h : ψ.IsPoleClearedLFunction m τ E) : analyticOrderNatAt E s = 0 ↔ E s ≠ 0 := by
  simp [analyticOrderNatAt, h.order_ne_top, (h.mild.1.analyticAt s).analyticOrderAt_eq_zero]

theorem IsPoleClearedLFunction.poles (h : ψ.IsPoleClearedLFunction m τ E) : Poles ψ.coeff fun s => (if ψ.IsPower (s - 1) then 1 else 0) - analyticOrderNatAt E s := by
  refine ⟨ψ.summable_primed, ((((Residues.pole (τ * I + 1)).const_mul m).sub (.logDeriv h.mild.1 h.order_ne_top)).sub
    (residues_of_summable ψ.summable_rest)).congr (fun s l => ?_) fun s _ => ?_⟩
  · rw [h.logDeriv_eq l, LSeries_sub (ψ.summable_mangoldt l) (ψ.summable_primed s l)]; ring
  obtain e | e := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le <;> simp [h.isPower_iff, e, sub_eq_iff_eq_add]

variable (ψ)

def residue : ℂ → ℂ := Classical.epsilon (Poles ψ.coeff)

theorem poles : Poles ψ.coeff ψ.residue :=
  have ⟨_, _, _, h⟩ := ψ.exists_E
  Classical.epsilon_spec ⟨_, h.poles⟩

theorem res_eq (l : 1 ≤ s.re) : ψ.residue s = if ψ.IsPower (s - 1) then 1 else 0 := by
  obtain ⟨_, _, _, h⟩ := ψ.exists_E
  rw [ψ.poles.2.unique h.poles.2 (by linarith), h.order_eq_zero.2 (h.ne_zero l)]; simp

variable {ψ} in
theorem IsPoleClearedLFunction.res_eq_zero (h : ψ.IsPoleClearedLFunction m τ E) (l : 1 / 2 < s.re) (u : s.re < 1) : ψ.residue s = 0 ↔ E s ≠ 0 := by
  rw [ψ.poles.2.unique h.poles.2 l, ite_eq_right fun p => u.ne (sub_eq_zero.1 p.re), ← h.order_eq_zero]; simp

theorem residue_im (l : 1 / 2 < s.re) : (ψ.residue s).im = 0 := by
  obtain ⟨_, _, _, h⟩ := ψ.exists_E
  rw [ψ.poles.2.unique h.poles.2 l]; split_ifs <;> simp

theorem riemannHypothesis_of_residue_eq_zero (z : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → ψ.residue s = 0) : ψ.RiemannHypothesisForCharacter :=
  have ⟨_, _, _, h⟩ := ψ.exists_E
  h.riemannHypothesis_iff_ne_zero.2 fun s l => (le_or_gt 1 s.re).elim h.ne_zero fun u => (h.res_eq_zero l u).1 (z s l u)

end GaussianFoundations.Statement.Hecke
end
end

-- Hecke/Measures.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Ideles Filter Topology MeasureTheory Set

variable {K : Type} [Field K] [NumberField K]

instance : Countable (DegOne K) := countable_univ_iff.1 <|
  (countable_iUnion fun n : ℕ => (finite_pnorm_le K n).countable).mono fun v _ => mem_iUnion.2 ⟨pnorm v.1, le_refl (_ : ℝ)⟩

variable (K) in
def primes : Measure (Ideles.Class K) := .sum fun v : DegOne K => ENNReal.ofReal (Real.log (pnorm v.1) / pnorm v.1) • .dirac (primeClass v.1)

variable (K) in
def half : Measure (Ideles.Class K) := volume.restrict (pos ⁻¹' Ioi 0)

theorem primeMass_nonneg (S : Set (DegOne K)) : 0 ≤ primeMass S := finsum_nonneg fun _ => finsum_nonneg fun _ => by positivity

theorem sum_log_pnorm_le {x : ℝ} (p : 0 ≤ x) {T : Finset (DegOne K)} (h : ∀ v ∈ T, pnorm v.1 ≤ x) :
    ∑ v ∈ T, Real.log (pnorm v.1) ≤ Module.finrank ℚ K * (Real.log 4 * x) := by
  grw [← Chebyshev.theta_le_log4_mul_x p, Chebyshev.theta, Finset.mul_sum]
  refine (Finset.sum_fiberwise_of_maps_to' (g := fun v : DegOne K => pnorm v.1) (f := fun p : ℕ => Real.log p) fun v m =>
    Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨v.2.pos, Nat.le_floor (h v m)⟩, v.2⟩).ge.trans (Finset.sum_le_sum fun p m => ?_)
  have p := (Finset.mem_filter.1 m).2
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.card_map (.subtype _)]
  gcongr
  exact card_over_le p.one_lt (Finset.forall_mem_map.2 fun v m => v.2.minFac_eq.trans (Finset.mem_filter.1 m).2)

variable [Facts K]

theorem integral_primes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : Ideles.Class K → E) :
    ∫ u, f u ∂primes K = ∑' v : DegOne K, (Real.log (pnorm v.1) / pnorm v.1) • f (primeClass v.1) :=
  (integral_sum_dirac (by simp)).trans (tsum_congr fun v => by rw [ENNReal.toReal_ofReal (by positivity)])

theorem hasSum_primes {f : Ideles.Class K → ℂ} (i : Integrable f (primes K)) :
    HasSum (fun v : DegOne K => (Real.log (pnorm v.1) / pnorm v.1) • f (primeClass v.1)) (∫ u, f u ∂primes K) :=
  (hasSum_integral_measure i).congr_fun fun v => by rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity)]

theorem primes_apply {S : Set (Ideles.Class K)} {y : ℝ} (h : ∀ u ∈ S, pos u ≤ y) :
    primes K S = .ofReal (primeMass {v : DegOne K | primeClass v.1 ∈ S}) := by
  have f : {v : DegOne K | primeClass v.1 ∈ S}.Finite := (finite_log_le K y).subset fun v m => by simpa using h _ m
  rw [primeMass, finsum_mem_eq_finite_toFinset_sum _ f, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, primes,
    Measure.sum_apply_of_countable, tsum_eq_sum (s := f.toFinset) (by simp +contextual)]
  exact Finset.sum_congr rfl (by simp +contextual)

variable (K)

theorem tame_primes : Tame (primes K) pos := by
  refine ⟨by unfold primes; infer_instance, continuous_pos.measurable,
    Measure.ae_sum_iff.2 fun v => Measure.ae_smul_measure (by simp [Real.log_natCast_nonneg]) _,
    .ofReal (Module.finrank ℚ K * Real.log 4 * Real.exp 1), by simp, fun a => ?_⟩
  have f : {v : DegOne K | primeClass v.1 ∈ pos ⁻¹' Icc a (a + 1)}.Finite := (finite_log_le K (a + 1)).subset fun v m => by simpa using m.2
  have b (v) (m : v ∈ f.toFinset) : Real.log (pnorm v.1) ∈ Icc a (a + 1) := pos_primeClass v.1 ▸ f.mem_toFinset.1 m
  rw [primes_apply (S := pos ⁻¹' Icc a (a+1)) (y := a+1) (fun _ m => m.2), primeMass, finsum_mem_eq_finite_toFinset_sum _ f]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (∑ v ∈ f.toFinset, Real.log (pnorm v.1)) / Real.exp a := by
        rw [Finset.sum_div]; gcongr with v m; exact (Real.le_log_iff_exp_le (mod_cast v.2.pos)).1 (b v m).1
    _ ≤ _ := by
        grw [sum_log_pnorm_le (Real.exp_nonneg _) fun v m => Real.le_exp_of_log_le (b v m).2, Real.exp_add]
        exact le_of_eq (by field_simp)

theorem tame_half : Tame (half K) pos :=
  ⟨by unfold half; infer_instance, continuous_pos.measurable,
    ae_restrict_of_forall_mem (continuous_pos.measurable measurableSet_Ioi) fun _ h => (mem_Ioi.1 h).le, 1, by simp, fun a =>
    (Measure.restrict_apply_le ..).trans (by simp [Facts.measurePreserving_pos.measure_preimage nullMeasurableSet_Icc])⟩

end GaussianFoundations.HeckeCharacters₂
end
end

-- Hecke/LFunctions/PrimeSums.lean
section
noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex Filter HeckeCharacters₂ Finset
open scoped Classical

theorem norm_sum_primes_le_of_riemannHypothesis (ε : ℝ) (pos : 0 < ε) : ∃ C : ℝ, ∀ {K : Type} [Field K] [NumberField K] {ψ : Hecke K}, ψ.RiemannHypothesisForCharacter →
    (∀ s, ψ.IsPower s → s = 0) → ∀ x : ℕ, ‖∑ p ∈ Nat.primesLE x, Real.log p * ψ.coeff p - if ψ.IsPower 0 then (x : ℂ) else 0‖ ≤
      C * ψ.logCond 0 * (x : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨δ, p, l, u⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 3 * δ ≤ ε :=
    ⟨min (1 / 2) (ε / 3), by positivity, min_le_left .., by linarith [min_le_right (1 / 2) (ε / 3)]⟩
  obtain ⟨A, A₀, P⟩ := perron p l
  obtain ⟨B, B₀, D⟩ := logDeriv_le p l
  refine ⟨A * B * 2 ^ (1 / 2 + ε) + 1 + 4 / ε, fun {K _ _ ψ} rh pw x => ?_⟩
  have o := ψ.half_le_logCond 0
  have : 0 < ψ.logCond 0 := by linarith
  obtain rfl | hx := x.eq_zero_or_pos
  · exact le_trans (b := 0) (by simp) (by positivity)
  have x1 : (1 : ℝ) ≤ x := mod_cast hx
  obtain ⟨m, τ, E, h, D⟩ := D rh
  have z : m = 0 ∨ m = 1 ∧ τ = 0 :=
    (Nat.le_one_iff_eq_zero_or_eq_one.1 h.le).imp_right fun e => ⟨e, by simpa using pw _ (h.power (by omega))⟩
  have a : _ ≤ A * (B * ψ.logCond 0 * (2 * x : ℝ) ^ (1 / 2 + ε)) := (P (c := ψ.mangoldt) (m := m) (by simp [mangoldt])
    (ψ.summable_mangoldt (by simp)) ⟨by linarith, by linarith⟩
    ((h.mild.deriv.1.differentiableOn.div h.mild.1.differentiableOn fun s k => h.riemannHypothesis_iff_ne_zero.1 rh s (by linarith [k.1])).neg.sub_const _) D
    (fun s e => by
      have : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp [e])
      change _ = _ + (-logDeriv E s - m)
      rw [h.logDeriv_eq (by linarith)]
      obtain rfl | ⟨rfl, rfl⟩ := z <;> simp
      field_simp; ring) x hx).trans <| by
        gcongr A * (_ * ?_)
        exact (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)).trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have b : ‖(m / 2 : ℂ)‖ ≤ ψ.logCond 0 * (x : ℝ) ^ (1 / 2 + ε) :=
    le_trans (by simp; linarith [Nat.cast_le_one (α := ℝ).2 h.le]) (le_mul_of_one_le_right this.le (Real.one_le_rpow x1 (by positivity)))
  have c : _ ≤ 2 / ε * (2 * ψ.logCond 0) * (x : ℝ) ^ (1 / 2 + ε) := (ψ.rest_le pos x).trans <| by
    gcongr; linarith [ψ.finrank_le 0, Real.log_natCast_nonneg ψ.level]
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_sub_le_of_le (norm_add_le_of_le a b) ((norm_sum_le ..).trans c)).trans_eq ?_)
  · rw [show (if ψ.IsPower 0 then (x : ℂ) else 0) = m * x by obtain e | e := z <;> simp [h.isPower_iff, e]]
    simp only [Pi.sub_apply, sum_sub_distrib, mangoldt, primed, Nat.primesLE_eq_filter_Icc_one, sum_filter]; ring
  · rw [Real.mul_rpow (by simp) (by simp)]; ring

theorem abel {a : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} (anti : Antitone w) (pos : 0 ≤ w) {x : ℕ} (h : ∀ y ≤ x, ‖∑ n ∈ Icc 1 y, a n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 x, w n * a n‖ ≤ w 0 * B := by
  suffices ‖∑ n ∈ Icc 1 x, w n * a n - w x * ∑ n ∈ Icc 1 x, a n‖ ≤ (w 0 - w x) * B by
    simpa [sub_mul] using norm_add_le_of_le this (norm_mul_le_of_le (Complex.norm_of_nonneg (pos x)).le (h x le_rfl))
  induction x with
  | zero => simp
  | succ x ih =>
    refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (ih fun y l => h y (by omega))
      (norm_mul_le_of_le (Complex.norm_of_nonneg (sub_nonneg.2 (anti x.le_succ))).le (h x x.le_succ))).trans_eq (by ring))
    simp only [sum_Icc_succ_top (Nat.le_add_left 1 x)]; push_cast; ring

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

theorem sum_maximal {x : ℝ} (h : 0 ≤ x) : ‖∑ᶠ (𝔭 : Ideal (𝓞 K)) (_ : 𝔭.IsMaximal ∧ 𝔭.absNorm ≤ x), ψ.χ 𝔭 -
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, ψ.coeff p‖ ≤ √x * Module.finrank ℚ K := by
  let T := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).toFinset.filter (·.IsMaximal)
  have mem {𝔭} : 𝔭 ∈ T ↔ 𝔭.IsMaximal ∧ 𝔭.absNorm ≤ x := by simp [T, Nat.le_floor_iff h, and_comm]
  have e : ∑ p ∈ Nat.primesLE ⌊x⌋₊, ψ.coeff p = ∑ 𝔭 ∈ T with 𝔭.absNorm.Prime, ψ.χ 𝔭 := by
    refine .trans (sum_congr rfl fun p k => sum_congr (Finset.ext fun 𝔭 => ?_) fun _ _ => rfl)
      (sum_fiberwise_of_maps_to (g := Ideal.absNorm) (by simp +contextual [T, Nat.mem_primesLE]) _)
    simp only [mem_ofNorm, mem_filter, iff_and_self, mem, Nat.mem_primesLE, Nat.le_floor_iff h] at k ⊢
    rintro rfl
    exact ⟨⟨(Ideal.isPrime_of_irreducible_absNorm k.2).isMaximal (mt Ideal.absNorm_eq_zero_iff.2 k.2.ne_zero), k.1⟩, k.2⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ fun _ => mem.symm, e, ← sum_filter_add_sum_filter_not T (·.absNorm.Prime), add_sub_cancel_left]
  refine (norm_sum_le_of_le _ fun 𝔭 _ => ψ.norm_le 𝔭).trans ?_
  grw [← Nat.floor_le x.sqrt_nonneg, sum_const, nsmul_one, ← Nat.cast_mul, Nat.cast_le]
  rw [mul_comm]
  refine (card_le_mul_card_image_of_maps_to (f := fun 𝔭 : Ideal (𝓞 K) => 𝔭.absNorm.minFac) (t := Icc 1 ⌊√x⌋₊) (fun 𝔭 k => ?_)
    (Module.finrank ℚ K) fun p _ => ?_).trans (by simp)
  · rw [mem_filter, mem] at k
    have := k.1.1
    have := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (NeZero.ne 𝔭))) k.2
    exact mem_Icc.2 ⟨Nat.minFac_pos _, Nat.le_floor (Real.le_sqrt_of_sq_le (le_trans (mod_cast this) k.1.2))⟩
  obtain ⟨S, sub, e⟩ := subset_set_image_iff.1 (show (↑{𝔭 ∈ {𝔭 ∈ T | ¬𝔭.absNorm.Prime} | 𝔭.absNorm.minFac = p} : Set (Ideal (𝓞 K))) ⊆
      IsDedekindDomain.HeightOneSpectrum.asIdeal '' {v | v.asIdeal.absNorm.minFac = p} from fun 𝔭 k => by
    simp only [mem_coe, mem_filter, mem] at k
    have := k.1.1.1
    exact ⟨⟨𝔭, this.isPrime, NeZero.ne 𝔭⟩, k.2, rfl⟩)
  refine (congrArg card e).ge.trans (card_image_le.trans ?_)
  obtain rfl | ⟨v, k⟩ := S.eq_empty_or_nonempty
  · simp
  exact card_over_le ((Nat.minFac_prime (isPrimePow_absNorm v).ne_one).one_lt.trans_eq (sub k)) sub

theorem primeSums (rh : Statement.RiemannHypothesis) : PrimeSums := fun K _ _ ψ np ε pos => by
  obtain ⟨C, h⟩ := norm_sum_primes_le_of_riemannHypothesis ε pos
  replace h := h (rh K ψ) fun s k => (np s k).elim
  refine .of_bound ((Real.log 2)⁻¹ * |C * ψ.logCond 0| + Module.finrank ℚ K) ((eventually_ge_atTop 1).mono fun x one => ?_)
  have p : 0 ≤ x := by linarith
  have l (n : ℕ) : 0 < Real.log (max n 2) := Real.log_pos (by simp)
  have a := abel (a := primed ψ.coeff) (w := fun n => (Real.log (max n 2))⁻¹) (B := |C * ψ.logCond 0| * x ^ (1 / 2 + ε)) (x := ⌊x⌋₊)
    (fun a b le => inv_anti₀ (l a) (by gcongr)) (fun n => (inv_pos.2 (l n)).le) fun y le => by
      refine le_of_eq_of_le (by simp [np, primed, Nat.primesLE_eq_filter_Icc_one, sum_filter]) ((h y).trans ?_)
      gcongr; exacts [le_abs_self _, (Nat.le_floor_iff p).1 le]
  rw [sum_congr rfl (g := fun n => if n.Prime then ψ.coeff n else 0) fun n _ => by
    rw [primed, mul_ite, mul_zero]
    refine ite_congr rfl (fun k => ?_) fun _ => rfl
    have := l n
    rw [max_eq_left (mod_cast k.two_le)] at this ⊢
    rw [ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 this.ne')], ← sum_filter, ← Nat.primesLE_eq_filter_Icc_one] at a
  have := norm_add_le_of_le (ψ.sum_maximal p) a
  rw [sub_add_cancel, Real.sqrt_eq_rpow] at this
  grw [this, Real.rpow_le_rpow_of_exponent_le one (by linarith : 1 / 2 ≤ 1 / 2 + ε), Real.norm_of_nonneg (by positivity)]
  simp; exact le_of_eq (by ring)

end GaussianFoundations.Statement.Hecke
end
end

-- Motives/ClassicalTheorems/PrimeWeights.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Classic
open Finset Real Statement NumberField Integers Filter Topology

theorem coeff_rat {n : ℕ} (h : n ≠ 0) : (1 : Hecke ℚ).coeff n = 1 := by
  have norm (n : ℕ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
  rw [Hecke.coeff, sum_eq_single_of_mem _ (Hecke.mem_ofNorm.2 (norm n)) fun 𝔞 m ne => (ne ?_).elim, Hecke.one_χ (by simpa)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, Ideal.span {(k : 𝓞 ℚ)} = 𝔞 := by
    let e := Rat.ringOfIntegersEquiv.symm
    refine ⟨(𝔞.comap e).absNorm, .trans ?_ (Ideal.map_comap_of_surjective e e.surjective 𝔞)⟩
    conv_rhs => rw [← Int.ideal_span_absNorm_eq_self (𝔞.comap e), Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← Hecke.mem_ofNorm.1 m, norm]

theorem sum_primesLE (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : ∃ C > 0, ∀ m n : ℕ, m ≤ n →
    |∑ p ∈ n.primesLE, log p / p - ∑ p ∈ m.primesLE, log p / p - (log (n + 1) - log (m + 1))| ≤ C * exp (-log (m + 1) / 4) := by
  let θ (n : ℕ) := ∑ p ∈ n.primesLE, log p
  let u (n : ℕ) := exp (-log (n + 1) / 4)
  let e (n : ℕ) := ∑ p ∈ n.primesLE, log p / p - log (n + 1) - θ n / (n + 1)
  obtain ⟨C, C₀, near⟩ : ∃ C > 0, ∀ n, |θ n - n| + 1 ≤ C * u n * (n + 1) := by
    obtain ⟨C, h⟩ := Hecke.norm_sum_primes_le_of_riemannHypothesis (1 / 4) (by simp)
    replace h := h rh fun s k => k.unique Hecke.isPower_one
    generalize C * _ = C at h
    refine ⟨|C| + 1, by positivity, fun n => ?_⟩
    specialize h n
    rw [ite_eq_left Hecke.isPower_one, sum_congr rfl fun p m => by rw [coeff_rat (Nat.mem_primesLE.1 m).2.ne_zero, mul_one], ← Complex.ofReal_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real] at h
    rw [mul_assoc, show u n * (n + 1) = (n + 1 : ℝ) ^ (1 / 2 + 1 / 4 : ℝ) by
      rw [show (1 / 2 + 1 / 4 : ℝ) = -1 / 4 + 1 by norm_num, rpow_add_one (by positivity), rpow_def_of_pos (by positivity)]; simp only [u]; ring_nf, add_one_mul]
    exact add_le_add (h.trans (by gcongr <;> simp [le_abs_self])) (one_le_rpow (by simp) (by positivity))
  have step (n) : |e (n + 1) - e n| ≤ 8 * C * (u n - u (n + 1)) := by
    obtain ⟨δ, eδ⟩ : ∃ δ, δ = log (n + 1 + 1) - log (n + 1) := ⟨_, rfl⟩
    have lo : 1 / (n + 1 + 1) ≤ δ := by
      rw [eδ, ← log_div (by positivity) (by positivity)]
      exact le_of_eq_of_le (by field_simp; ring) (one_sub_inv_le_log_of_pos (by positivity))
    have hi : δ ≤ 1 / (n + 1 + 1) + 1 / ((n + 1) * (n + 1 + 1)) := by
      rw [eδ, ← log_div (by positivity) (by positivity)]
      exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
    calc _ = |(θ (n + 1) - ↑(n + 1)) / ((n + 1) * (n + 1 + 1)) - (δ - 1 / (n + 1 + 1))| := by
          simp only [e, θ, eδ, Nat.primesLE_eq_filter_Icc_one, sum_filter, sum_Icc_succ_top (Nat.le_add_left 1 n)]
          congr 1; split <;> push_cast <;> field_simp <;> ring
      _ ≤ (|θ (n + 1) - ↑(n + 1)| + 1) / ((n + 1) * (n + 1 + 1)) := by
          grw [abs_sub, abs_div, abs_of_nonneg (sub_nonneg.2 lo), abs_of_pos (a := (_ * _ : ℝ)) (by positivity), add_div]; linarith
      _ ≤ 8 * C * (u (n + 1) * (1 / (n + 1 + 1) / 4)) := by
          have : 0 < u (n + 1) := exp_pos _
          grw [near]; push_cast; field_simp; linarith [n.cast_nonneg (α := ℝ)]
      _ ≤ _ := by
          rw [show u n = u (n + 1) * exp (δ / 4) by simp only [u, eδ, ← exp_add]; push_cast; ring_nf, ← mul_sub_one]
          gcongr _ * (_ * ?_); linarith [add_one_le_exp (δ / 4)]
  have ratio (n) : |θ n / (n + 1) - 1| ≤ C * u n := by
    grw [div_sub_one (by positivity), abs_div, abs_of_pos (a := (n + 1 : ℝ)) (by positivity), div_le_iff₀ (by positivity), ← near, ← sub_sub, abs_sub _ 1, abs_one]
  refine ⟨10 * C, by positivity, fun m n le => ?_⟩
  have : |e n - e m| ≤ 8 * C * (u m - u n) := by
    induction n, le using Nat.le_induction with
    | base => simp
    | succ n _ ih => linarith [step n, abs_sub_le (e (n + 1)) (e n) (e m)]
  have a := ratio m
  have b := ratio n
  have : 0 < C * u n := by positivity
  have : 0 < C * u m := by positivity
  simp only [abs_le, e, u] at *
  constructor <;> linarith

def below (a : ℝ) : Finset Nat.Primes := primesIn a 0

@[simp] theorem mem_below {a : ℝ} {p : Nat.Primes} : p ∈ below a ↔ log p < a := by simp [below, (log_prime_pos p).le]

theorem sum_Ico (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : ∃ C > 0, ∀ a b, a ≤ b → |∑ p ∈ primesIn (b - a) a, log p / p - (b - a)| ≤ C * exp (-a / 4) := by
  obtain ⟨C, C₀, h⟩ := sum_primesLE rh
  let n (a) := ⌈exp a⌉₊ - 1
  have en (a) : n a + 1 = ⌈exp a⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.2 (exp_pos a))
  have lo (a) : a ≤ log (n a + 1) := by rw [le_log_iff_exp_le (by positivity), ← Nat.cast_add_one, en]; exact Nat.le_ceil _
  have hi (a) : log (n a + 1) ≤ a + 4 * exp (-a / 4) := by
    have := pow_add_pow_le (exp_pos (-a / 4)).le zero_le_one four_ne_zero
    grw [add_one_le_exp (exp (-a / 4)), ← exp_nat_mul, ← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ four_ne_zero] at this
    grw [log_le_iff_le_exp (by positivity), ← Nat.cast_add_one, en, Nat.ceil_lt_add_one (exp_pos a).le, exp_add, ← this]
    simp [mul_add, ← exp_add, add_comm]
  have sum (a) : ∑ p ∈ (n a).primesLE, log p / p = ∑ p ∈ below a, log p / p := by
    have (p : Nat.Primes) : p ∈ below a ↔ p.1 ≤ n a := by rw [← Nat.lt_add_one_iff, en, Nat.lt_ceil, mem_below, log_lt_iff_lt_exp (prime_pos p)]
    exact (sum_nbij (fun p : Nat.Primes => p.1) (fun p m => Nat.mem_primesLE.2 ⟨(this p).1 m, p.2⟩) Nat.Primes.coe_nat_injective.injOn
      (fun p m => ⟨⟨p, (Nat.mem_primesLE.1 m).2⟩, (this _).2 (Nat.mem_primesLE.1 m).1, rfl⟩) fun _ _ => rfl).symm
  refine ⟨C + 4, by positivity, fun a b le => ?_⟩
  have := (h (n a) (n b) (by unfold n; gcongr)).trans (show _ ≤ C * exp (-a / 4) by grw [← lo])
  rw [sum, sum, ← sum_sdiff_eq_sub fun p m => mem_below.2 ((mem_below.1 m).trans_le le),
    show below b \ below a = primesIn (b - a) a by ext; simp [and_comm]] at this
  have k : exp (-b / 4) ≤ exp (-a / 4) := by gcongr
  rw [abs_le] at this ⊢
  constructor <;> linarith [lo a, lo b, hi a, hi b]

theorem primeWeights (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : PrimeWeights := by
  obtain ⟨C, C₀, h⟩ := sum_Ico rh
  refine ⟨C + 2, by positivity, fun a b s le inner outer => ?_⟩
  obtain ⟨δ, δ₀, e⟩ : ∃ δ > 0, exp (-a / 4) = δ := ⟨_, exp_pos _, rfl⟩
  have mono {s t : Finset Nat.Primes} (h : s ⊆ t) := sum_le_sum_of_subset_of_nonneg h fun p _ _ => (weight_pos p).le
  rw [e, abs_le]
  constructor
  · obtain l | l := le_total b (a + δ)
    · linarith [sum_nonneg (s := s) fun p _ => (weight_pos p).le, mul_pos C₀ δ₀]
    linarith [abs_le.1 ((h _ _ l).trans (show _ ≤ C * δ by nth_rw 2 [← e]; gcongr; linarith)), @mono (primesIn (b - (a + δ)) (a + δ)) s
      fun p m => have ⟨_, _⟩ := mem_primesIn.1 m; inner p ⟨by linarith, by linarith⟩]
  · linarith [abs_le.1 (e ▸ h a (b + δ) (by linarith)), @mono s (primesIn (b + δ - a) a)
      fun p m => mem_primesIn.2 ⟨(outer p m).1, by linarith [(outer p m).2]⟩]

end GaussianFoundations.Motives.Classic
end
end

-- Motives/Arithmetic/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open Function Finset
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

theorem GaussianFoundations.Motives.Arithmetic.cast_ne_zero (K : Type*) [AddMonoidWithOne K] [CharZero K] : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero

theorem GaussianFoundations.Motives.frac_div (a : ℤ) (n : ℕ) : frac (a / ℓ ^ n : ℚ_[ℓ]) = (a / ℓ ^ n : ℝ) := by
  simp only [div_eq_mul_inv, ← zsmul_eq_mul, map_zsmul, frac_inv_pow, AddCircle.coe_zsmul]

def GaussianFoundations.Motives.Arithmetic.numeral (d : ℕ → Fin ℓ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => ℓ * numeral d j + d j

theorem GaussianFoundations.Motives.Arithmetic.numeral_modEq (d e : ℕ → Fin ℓ) (j m : ℕ) :
    numeral d (j + m) ≡ numeral e (j + m) [MOD ℓ ^ m] ↔ ∀ k < m, d (j + k) = e (j + k) := by
  induction m with
  | zero => simp [Nat.modEq_one]
  | succ m ih =>
    rw [Nat.forall_lt_succ_right, ← ih, ← add_assoc, numeral, numeral, pow_succ', ← Nat.ModEq.mul_left_cancel_iff' hℓ.out.ne_zero (m := ℓ ^ m)]
    refine ⟨fun h => ?_, fun h => h.1.add (by rw [h.2])⟩
    have : d (j + m) = e (j + m) := Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt] using h.of_mul_right _)
    exact ⟨.add_right_cancel (by rw [this]) h, this⟩

namespace GaussianFoundations.Motives.GaloisData
end GaussianFoundations.Motives.GaloisData
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisData
open Arithmetic
variable (S : GaloisData ℓ r) (N : ℕ) {i j n p : ℕ} {σ : GalQ}

def GaussianFoundations.Motives.GaloisData.cls : (GalQ → ℚ_[ℓ]) →ₗ[ℤ_[ℓ]] S.Coef N := (S.M N).mkQ

def GaussianFoundations.Motives.GaloisData.term (i : ℕ) : ℚ →+ S.Coef N := .mk' (fun c => S.cls N ((c : ℚ_[ℓ]) • S.f i)) (by simp [add_smul])

def GaussianFoundations.Motives.GaloisData.vec (a : Fin (S.rank N)) : ℚ →+ S.Coef N := (DistribSMul.toAddMonoidHom _ (S.translateBasisElement N a)).comp (S.term N (S.basisDeg N a))

def GaussianFoundations.Motives.GaloisData.ofIntCoords (j : ℕ) : (Fin (S.rank N) → ℤ) →+ S.Coef N := .mk' (fun x => ∑ a, S.vec N a (x a / ℓ ^ j)) (by simp [add_div, sum_add_distrib])

def GaussianFoundations.Motives.GaloisData.ofDigits (j : ℕ) (d : Fin (S.rank N) → ℕ → Fin ℓ) : S.Coef N := ∑ a, ∑ k ∈ range j, S.vec N a (d a k / ℓ ^ (k + 1))

variable {S N} {v : S.Coef N}

theorem GaussianFoundations.Motives.GaloisData.cls_surjective : Surjective (S.cls N) := (S.M N).mkQ_surjective
theorem GaussianFoundations.Motives.GaloisData.cls_eq_zero {x} : S.cls N x = 0 ↔ x ∈ S.M N := Submodule.Quotient.mk_eq_zero _
theorem GaussianFoundations.Motives.GaloisData.smul_cls (g : GalQ) (x) : g • S.cls N x = S.cls N (translate g x) := rfl
theorem GaussianFoundations.Motives.GaloisData.value_cls (σ x) : value σ (S.cls N x) = frac (x σ) := rfl

theorem GaussianFoundations.Motives.value_smul (σ g : GalQ) (v : S.Coef N) : value σ (g • v) = value (σ * g) v := by
  obtain ⟨x, rfl⟩ := cls_surjective v; rfl

theorem GaussianFoundations.Motives.GaloisData.mem_V : v ∈ S.V N j ↔ ℓ ^ j • v = 0 := .rfl

@[simp] theorem GaussianFoundations.Motives.GaloisData.V_zero : S.V N 0 = ⊥ := by ext; simp [mem_V]

theorem GaussianFoundations.Motives.GaloisData.pow_smul_mem_V : ℓ ^ n • v ∈ S.V N j ↔ v ∈ S.V N (j + n) := by simp only [mem_V, pow_add, mul_smul]

theorem GaussianFoundations.Motives.GaloisData.V_mono : Monotone (S.V N) := monotone_nat_of_le_succ fun _ _ h => pow_smul_mem_V.1 (nsmul_mem h _)

@[simp] theorem GaussianFoundations.Motives.GaloisData.smul_mem_V (g : GalQ) : g • v ∈ S.V N j ↔ v ∈ S.V N j := by rw [mem_V, smul_comm, smul_eq_zero_iff_eq, mem_V]

instance : SMul GalQ (S.V N j) := ⟨fun g v => ⟨g • v.1, (smul_mem_V g).2 v.2⟩⟩
instance : DistribMulAction GalQ (S.V N j) := Injective.distribMulAction (S.V N j).subtype Subtype.val_injective fun _ _ => rfl

@[simp] theorem GaussianFoundations.Motives.GaloisData.coe_smul_V (g : GalQ) (v : S.V N j) : (g • v).1 = g • v.1 := rfl

theorem GaussianFoundations.Motives.GaloisData.term_apply (c : ℚ) : S.term N i c = S.cls N ((c : ℚ_[ℓ]) • S.f i) := rfl

theorem GaussianFoundations.Motives.GaloisData.term_intCast (l : i ≤ N) (a : ℤ) : S.term N i a = 0 :=
  cls_eq_zero.2 (by rw [Rat.cast_intCast, Int.cast_smul_eq_zsmul]; exact zsmul_mem (f_mem l) a)

theorem GaussianFoundations.Motives.GaloisData.term_mem (l : i ≤ N) (a : ℤ) (j : ℕ) : S.term N i (a / ℓ ^ j) ∈ S.V N j := by
  rw [mem_V, ← map_nsmul, ← term_intCast l a]; simp [mul_div_cancel₀, hℓ.out.ne_zero]

theorem GaussianFoundations.Motives.GaloisData.value_term (σ) (c : ℚ) : value σ (S.term N i c) = frac ((c : ℚ_[ℓ]) * S.f i σ) := rfl

theorem GaussianFoundations.Motives.GaloisData.value_term_zero (σ) (a : ℤ) (n : ℕ) : value σ (S.term N 0 (a / ℓ ^ n)) = (a / ℓ ^ n : ℝ) := by simp [value_term, f, frac_div]

theorem GaussianFoundations.Motives.GaloisData.Good.f_pow (h : S.Good p) (m : IsFrobMod p σ) (i k : ℕ) : S.f i (σ ^ k) = S.intTrace p k ^ i := by rw [f, h.trace_pow m]

theorem GaussianFoundations.Motives.GaloisData.Good.value_term (h : S.Good p) (m : IsFrobMod p σ) (k : ℕ) (a : ℤ) (n : ℕ) :
    value (σ ^ k) (S.term N i (a / ℓ ^ n)) = (a / ℓ ^ n * S.intTrace p k ^ i : ℝ) := by
  simpa [GaloisData.value_term, h.f_pow m, div_mul_eq_mul_div] using frac_div (ℓ := ℓ) (a * S.intTrace p k ^ i) n

theorem GaussianFoundations.Motives.GaloisData.vec_apply (a c) : S.vec N a c = S.translateBasisElement N a • S.term N (S.basisDeg N a) c := rfl
theorem GaussianFoundations.Motives.GaloisData.vec_eq_cls (a) (c : ℚ) : S.vec N a c = S.cls N ((c : ℚ_[ℓ]) • S.basis N a) := rfl
theorem GaussianFoundations.Motives.GaloisData.ofInts_apply (x) : S.ofIntCoords N j x = ∑ a, S.vec N a (x a / ℓ ^ j) := rfl

theorem GaussianFoundations.Motives.GaloisData.vec_intCast (a) (x : ℤ) : S.vec N a x = 0 := by rw [vec_apply, term_intCast (S.basisDeg_le N a), smul_zero]

theorem GaussianFoundations.Motives.GaloisData.vec_mem (a) (x : ℤ) (j : ℕ) : S.vec N a (x / ℓ ^ j) ∈ S.V N j := (smul_mem_V _).2 (term_mem (S.basisDeg_le N a) x j)

theorem GaussianFoundations.Motives.GaloisData.ofIntCoords_mem (j x) : S.ofIntCoords N j x ∈ S.V N j := (S.V N j).sum_mem (t := univ) fun a _ => vec_mem a (x a) j

theorem GaussianFoundations.Motives.GaloisData.ofIntCoords_single (a x) : S.ofIntCoords N j (Pi.single a x) = S.vec N a (x / ℓ ^ j) := by
  rw [ofInts_apply, Fintype.sum_eq_single a] <;> simp +contextual

theorem GaussianFoundations.Motives.GaloisData.ofIntCoords_eq_zero {x} : S.ofIntCoords N j x = 0 ↔ ∀ a, (ℓ : ℤ) ^ j ∣ x a := by
  simp only [ofInts_apply, vec_eq_cls, ← map_sum, cls_eq_zero, sum_basis_mem, ← Padic.norm_int_le_pow_iff_dvd]
  refine forall_congr' fun a => ?_
  push_cast
  rw [norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ (cast_ne_zero _))), Padic.norm_p_pow]

theorem GaussianFoundations.Motives.GaloisData.ofIntCoords_inj {x y} : S.ofIntCoords N j x = S.ofIntCoords N j y ↔ ∀ a, (x a : ZMod (ℓ ^ j)) = y a := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ofIntCoords_eq_zero]; simp [ZMod.intCast_eq_intCast_iff_dvd_sub]

theorem GaussianFoundations.Motives.GaloisData.pow_smul_ofIntCoords (j n : ℕ) (x) : ℓ ^ j • S.ofIntCoords N (j + n) x = S.ofIntCoords N n x := by
  simp only [ofInts_apply, smul_sum, ← map_nsmul]
  congr! 2
  simp [pow_add, ← mul_div_assoc, mul_div_mul_left, hℓ.out.ne_zero]

theorem GaussianFoundations.Motives.GaloisData.ofIntCoords_mem_iff {x} : S.ofIntCoords N (j + n) x ∈ S.V N j ↔ ∀ a, (ℓ : ℤ) ^ n ∣ x a := by rw [mem_V, pow_smul_ofIntCoords, ofIntCoords_eq_zero]

theorem GaussianFoundations.Motives.GaloisData.exists_ofIntCoords (h : v ∈ S.V N j) : ∃ x, S.ofIntCoords N j x = v := by
  obtain ⟨y, rfl⟩ := cls_surjective v
  rw [mem_V, ← map_nsmul, cls_eq_zero, ← span_basis, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, e⟩ := h
  have l := pow_ne_zero j (cast_ne_zero (ℓ := ℓ) ℚ_[ℓ])
  obtain rfl : ∑ a, ((c a).1 / ℓ ^ j) • S.basis N a = y := by
    simp only [div_eq_inv_mul, mul_smul, ← smul_sum, inv_smul_eq_iff₀ l]
    exact e.trans (by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul])
  refine ⟨fun a => (c a).appr j, (sub_eq_zero.1 ?_).symm⟩
  simp only [ofInts_apply, vec_eq_cls, ← map_sum, ← map_sub, ← sum_sub_distrib, ← sub_smul, cls_eq_zero, sum_basis_mem]
  intro a
  obtain ⟨z, k⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec j (c a))
  have := congrArg ((↑) : _ → ℚ_[ℓ]) k
  push_cast at this ⊢
  rw [← sub_div, this, mul_div_cancel_left₀ _ l]; exact z.2

variable (S N) in
def GaussianFoundations.Motives.GaloisData.coord (j : ℕ) : S.V N j ≃+ (Fin (S.rank N) → ZMod (ℓ ^ j)) := .symm <|
  .ofBijective (AddMonoidHom.mk' (fun x : Fin (S.rank N) → ZMod (ℓ ^ j) => (⟨S.ofIntCoords N j fun a => (x a).val, ofIntCoords_mem ..⟩ : S.V N j))
    fun x y => Subtype.ext <| (ofIntCoords_inj.2 (by simp)).trans (map_add ..))
    ⟨fun x y h => funext (by simpa using ofIntCoords_inj.1 (congrArg Subtype.val h)), fun v =>
      let ⟨x, e⟩ := exists_ofIntCoords v.2
      ⟨(x ·), Subtype.ext <| (ofIntCoords_inj.2 (by simp)).trans e⟩⟩

theorem GaussianFoundations.Motives.GaloisData.coe_coord_symm (x) : ((S.coord N j).symm x).1 = S.ofIntCoords N j fun a => (x a).val := rfl

theorem GaussianFoundations.Motives.GaloisData.coord_eq_iff {v : S.V N j} {x : Fin (S.rank N) → ℤ} : S.coord N j v = (fun a => (x a : ZMod (ℓ ^ j))) ↔ v.1 = S.ofIntCoords N j x := by
  rw [← AddEquiv.eq_symm_apply, Subtype.ext_iff, coe_coord_symm, (ofIntCoords_inj (y := x)).2 (by simp)]

@[simp] theorem GaussianFoundations.Motives.GaloisData.coord_ofIntCoords (x h a) : S.coord N j ⟨S.ofIntCoords N j x, h⟩ a = x a := congrFun (coord_eq_iff.2 rfl) a

instance : Fintype (S.V N j) := .ofEquiv _ (S.coord N j).toEquiv.symm

theorem GaussianFoundations.Motives.GaloisData.card_V : Fintype.card (S.V N j) = ℓ ^ (j * S.rank N) := by simp [Fintype.card_congr (S.coord N j).toEquiv, pow_mul]

theorem GaussianFoundations.Motives.GaloisData.ofDigits_eq (j d) : S.ofDigits N j d = S.ofIntCoords N j fun a => numeral (d a) j := by
  simp only [ofDigits, ofInts_apply, ← map_sum]
  congr! 2 with a
  have := cast_ne_zero (ℓ := ℓ) ℚ
  induction j with
  | zero => simp [numeral]
  | succ j ih => rw [sum_range_succ, ih, numeral]; push_cast; field_simp; ring

theorem GaussianFoundations.Motives.GaloisData.ofDigits_mem (j d) : S.ofDigits N j d ∈ S.V N j := ofDigits_eq j d ▸ ofIntCoords_mem ..

theorem GaussianFoundations.Motives.GaloisData.ofDigits_congr {d e} (h : ∀ a, ∀ k < j, d a k = e a k) : S.ofDigits N j d = S.ofDigits N j e :=
  sum_congr rfl fun a _ => sum_congr rfl fun k m => by rw [h a k (mem_range.1 m)]

theorem GaussianFoundations.Motives.GaloisData.ofDigits_split (l : j ≤ n) (d) : S.ofDigits N n d = S.ofDigits N j d + ∑ a, ∑ k ∈ Ico j n, S.vec N a (d a k / ℓ ^ (k + 1)) := by
  simp only [ofDigits, ← sum_add_distrib, sum_range_add_sum_Ico _ l]

theorem GaussianFoundations.Motives.GaloisData.ofDigits_sub_mem {d e} : S.ofDigits N n d - S.ofDigits N n e ∈ S.V N j ↔ ∀ a k, j ≤ k → k < n → d a k = e a k := by
  obtain l | l := le_total n j
  · exact iff_of_true (V_mono l (sub_mem (ofDigits_mem ..) (ofDigits_mem ..))) fun _ _ _ _ => by omega
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  rw [sub_mem_comm_iff, ofDigits_eq, ofDigits_eq, ← map_sub, ofIntCoords_mem_iff]
  refine forall_congr' fun a => ?_
  rw [← Nat.cast_pow, Pi.sub_apply, ← Nat.modEq_iff_dvd, numeral_modEq]
  exact ⟨fun h k l _ => Nat.add_sub_cancel' l ▸ h (k - j) (by omega), fun h k _ => h _ (by omega) (by omega)⟩

theorem GaussianFoundations.Motives.GaloisData.ofDigits_inj {d e} : S.ofDigits N n d = S.ofDigits N n e ↔ ∀ a, ∀ k < n, d a k = e a k := by
  simpa [sub_eq_zero] using ofDigits_sub_mem (j := 0) (n := n) (d := d) (e := e)

variable (S N) in
def GaussianFoundations.Motives.GaloisData.digits (j : ℕ) : S.V N j ≃ (Fin (S.rank N) → Fin j → Fin ℓ) := .symm <|
  .ofBijective (fun d => ⟨S.ofDigits N j fun a k => if h : k < j then d a ⟨k, h⟩ else 0, ofDigits_mem ..⟩) <|
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun d e h => funext₂ fun a k => by simpa using ofDigits_inj.1 (congrArg Subtype.val h) a k k.2, by simp [card_V, pow_mul]⟩

theorem GaussianFoundations.Motives.GaloisData.digits_eq_iff {v : S.V N j} {d : Fin (S.rank N) → ℕ → Fin ℓ} : S.digits N j v = (fun a k => d a k.1) ↔ v.1 = S.ofDigits N j d := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
  exact Eq.congr_right (ofDigits_congr fun a k l => by simp [l])

@[simp] theorem GaussianFoundations.Motives.GaloisData.digits_ofDigits (d h a k) : S.digits N j ⟨S.ofDigits N j d, h⟩ a k = d a k := congrFun₂ (digits_eq_iff.2 rfl) a k

theorem GaussianFoundations.Motives.GaloisData.coe_digits_symm (d) : ((S.digits N j).symm d).1 = ∑ a, ∑ k : Fin j, S.vec N a (d a k / ℓ ^ (k.1 + 1)) :=
  show S.ofDigits N j _ = _ by simp [ofDigits, sum_range]

theorem GaussianFoundations.Motives.GaloisData.exists_ofDigits (h : v ∈ S.V N j) : ∃ d, S.ofDigits N j d = v := ⟨_, congrArg Subtype.val ((S.digits N j).symm_apply_apply ⟨v, h⟩)⟩

end
end
end
end

-- Motives/Arithmetic/KernelFields.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisData
end GaussianFoundations.Motives.GaloisData
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisData
open Arithmetic Filter Topology Module
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (S : GaloisData ℓ r) (N j : ℕ) {p : ℕ} {g : GalQ}

abbrev GaussianFoundations.Motives.GaloisData.kernel : Subgroup GalQ := (MulAction.toPermHom GalQ (S.V N j)).ker

def GaussianFoundations.Motives.GaloisData.field : IntermediateField ℚ Qbar := .fixedField (S.kernel N j)

theorem GaussianFoundations.Motives.GaloisData.mem_kernel : g ∈ S.kernel N j ↔ ∀ v ∈ S.V N j, g • v = v := by simp [Equiv.ext_iff, Subtype.ext_iff]

theorem GaussianFoundations.Motives.GaloisData.mem_kernel_iff_vec : g ∈ S.kernel N j ↔ ∀ a, g • S.vec N a (ℓ ^ j)⁻¹ = S.vec N a (ℓ ^ j)⁻¹ := by
  refine (S.mem_kernel N j).trans ⟨fun h a => h _ (by simpa using vec_mem a 1 j), fun h v m => ?_⟩
  obtain ⟨x, rfl⟩ := exists_ofIntCoords m
  simp only [ofInts_apply, div_eq_mul_inv, ← zsmul_eq_mul, map_zsmul, Finset.smul_sum, smul_comm g (x _), h]

theorem GaussianFoundations.Motives.GaloisData.mem_kernel_of_eq_one (h : S.ρ g = 1) : g ∈ S.kernel N j := (S.mem_kernel_iff_vec N j).2 fun a => by
  rw [vec_eq_cls, smul_cls]; congr 1; ext σ; simp [basis, f, h]

theorem GaussianFoundations.Motives.GaloisData.isOpen_kernel : IsOpen (S.kernel N j : Set GalQ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ((eventually_all.2 fun a => ?_).mono fun g => (S.mem_kernel_iff_vec N j).2)
  have m (g) : translate g (S.basis N a) ∈ Submodule.span ℤ_[ℓ] (Set.range (S.basis N)) :=
    (S.span_basis N).ge (translate_mem g ((S.span_basis N).le (Submodule.subset_span ⟨a, rfl⟩)))
  let φ := Fintype.linearCombination ℚ_[ℓ] (S.basis N)
  have m (g) : translate g (S.basis N a) ∈ φ.range := by
    rw [Fintype.range_linearCombination]; exact Submodule.span_subset_span ℤ_[ℓ] _ _ (m g)
  choose c e using fun g => φ.range.smul_mem (((ℓ ^ j)⁻¹ : ℚ) : ℚ_[ℓ]) (sub_mem (m g) (m 1))
  have i : Function.Injective φ := (S.independent_basis N).fintypeLinearCombination_injective
  have b : Continuous fun g => translate g (S.basis N a) := continuous_pi fun σ =>
    (continuous_of_mem ((S.span_basis N).le (Submodule.subset_span ⟨a, rfl⟩))).comp (continuous_const_mul σ)
  have k : Continuous c := (φ.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 i)).continuous_iff.2 <| by
    simp only [Function.comp_def, e]; exact (b.sub continuous_const).const_smul (M := ℚ_[ℓ]) _
  have o : c 1 = 0 := i (by simp [e])
  filter_upwards [(k.tendsto 1).norm.eventually_le_const (u := 1) (by simp [o])] with g l
  rw [vec_eq_cls, smul_cls, ← sub_eq_zero, ← map_sub, cls_eq_zero]
  convert sum_basis_mem.2 fun a => (norm_le_pi_norm (c g) a).trans l
  exact ((e g).trans (smul_sub ..)).symm

instance : NumberField (S.field N j) := (GalQ.fixedField_spec _ (S.isOpen_kernel N j)).1
instance : IsGalois ℚ (S.field N j) := (GalQ.fixedField_spec _ (S.isOpen_kernel N j)).2.1

theorem GaussianFoundations.Motives.GaloisData.fixingSubgroup_field : (S.field N j).fixingSubgroup = S.kernel N j := (GalQ.fixedField_spec _ (S.isOpen_kernel N j)).2.2

theorem GaussianFoundations.Motives.GaloisData.mem_fixingSubgroup_field : g ∈ (S.field N j).fixingSubgroup ↔ ∀ v ∈ S.V N j, g • v = v := by rw [fixingSubgroup_field, mem_kernel]

theorem GaussianFoundations.Motives.GaloisData.field_mono : Monotone (S.field N) := fun _ _ l =>
  IntermediateField.fixedField_le fun _ h => (S.mem_kernel ..).2 fun v m => (S.mem_kernel ..).1 h v (V_mono l m)

variable {S} in
theorem GaussianFoundations.Motives.GaloisData.Good.inertia_le (h : S.Good p) (N j : ℕ) : inertia p ≤ (S.field N j).fixingSubgroup :=
  S.fixingSubgroup_field N j ▸ fun _ m => S.mem_kernel_of_eq_one N j (h.map_inertia m)

variable {S N j} in
theorem GaussianFoundations.Motives.GaloisData.smul_eq_of_mem {v : S.Coef N} (m : v ∈ S.V N j) {σ τ : GalQ} (h : σ⁻¹ * τ ∈ (S.field N j).fixingSubgroup) : τ • v = σ • v := by
  rw [← inv_smul_eq_iff, ← mul_smul, (S.mem_fixingSubgroup_field N j).1 h v m]

variable {S N j} in
theorem GaussianFoundations.Motives.GaloisData.isLocallyConstant_smul {v : S.Coef N} (m : v ∈ S.V N j) : IsLocallyConstant fun σ : GalQ => σ • v :=
  (IsLocallyConstant.iff_exists_open _).2 fun σ =>
    ⟨_, (S.field N j).fixingSubgroup_isOpen.preimage (continuous_const_mul σ⁻¹), by simp, fun _ => smul_eq_of_mem m⟩

variable {S N j} in
theorem GaussianFoundations.Motives.GaloisData.isLocallyConstant_value {v : S.Coef N} (m : v ∈ S.V N j) : IsLocallyConstant fun σ => value σ v := by
  simpa [Function.comp_def, value_smul] using (isLocallyConstant_smul m).comp (value 1)

theorem GaussianFoundations.Motives.GaloisData.finrank_field : finrank ℚ (S.field N j) = (S.kernel N j).index := by
  rw [← fixingSubgroup_field]; exact IntermediateField.finrank_eq_fixingSubgroup_index ..

theorem GaussianFoundations.Motives.GaloisData.finrank_field_le : finrank ℚ (S.field N j) ≤ ℓ ^ (j * S.rank N ^ 2) := by
  let v (a) : S.V N j := ⟨S.vec N a (ℓ ^ j)⁻¹, by simpa using vec_mem a 1 j⟩
  have : S.kernel N j = MulAction.stabilizer GalQ v := by ext g; rw [mem_kernel_iff_vec]; simp [funext_iff, Subtype.ext_iff, v]
  rw [finrank_field, this, MulAction.index_stabilizer]
  exact (Set.ncard_le_card _).trans (by rw [Nat.card_fun, Nat.card_eq_fintype_card, card_V]; simp [sq, pow_mul])

theorem GaussianFoundations.Motives.GaloisData.exists_integral : ∃ G : Subgroup GalQ, IsOpen (G : Set GalQ) ∧ ∃ ρ : G →ₜ* Matrix (Fin r) (Fin r) ℤ_[ℓ], ∀ g, (ρ g).map (↑) = S.ρ g := by
  let ι : Matrix (Fin r) (Fin r) ℤ_[ℓ] →+* Matrix _ _ ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix
  have o : IsOpenEmbedding ι := PadicInt.isOpenEmbedding_coe.matrix_map
  let G : Subgroup GalQ :=
    { carrier := {g | S.ρ g ∈ ι.range ∧ S.ρ g⁻¹ ∈ ι.range}
      one_mem' := by simp [-RingHom.mem_range]
      mul_mem' := fun h k => ⟨map_mul S.ρ .. ▸ mul_mem h.1 k.1, by rw [mul_inv_rev, map_mul]; exact mul_mem k.2 h.2⟩
      inv_mem' := And.symm }
  choose ρ e using fun g : G => g.2.1
  have u := o.isOpen_range.preimage S.ρ.continuous
  exact ⟨G, u.inter (u.preimage continuous_inv), ⟨⟨⟨ρ, o.injective (by simp [e])⟩, fun _ _ => o.injective (by simp [e])⟩,
    o.continuous_iff.2 ((S.ρ.continuous.comp continuous_subtype_val).congr fun g => (e g).symm)⟩, e⟩

theorem GaussianFoundations.Motives.Arithmetic.pow_mem_ker {G V : Type} [Group G] [AddCommGroup V] (_ : Module (ZMod ℓ) V) [Fintype V] [DistribMulAction G V]
    {g : G} {n a : ℕ} (l : Fintype.card V ≤ ℓ ^ ℓ ^ a) (h : g ^ ℓ ^ n ∈ (MulAction.toPermHom G V).ker) : g ^ ℓ ^ a ∈ (MulAction.toPermHom G V).ker := by
  have : SMulCommClass G (ZMod ℓ) V := ⟨fun g => ZMod.map_smul (DistribSMul.toAddMonoidHom V g)⟩
  have e (g : G) : g ∈ (MulAction.toPermHom G V).ker ↔ DistribMulAction.toModuleEnd (ZMod ℓ) V g = 1 := by rw [LinearMap.ext_iff]; exact Equiv.ext_iff
  rw [e, map_pow] at h ⊢
  rw [card_eq_pow_finrank (K := ZMod ℓ), ZMod.card] at l
  exact Arithmetic.pow_eq_one h ((Nat.pow_le_pow_iff_right hℓ.out.one_lt).1 l)

theorem GaussianFoundations.Motives.GaloisData.pow_mem_kernel {n a : ℕ} (l : S.rank N ≤ ℓ ^ a) : g ^ ℓ ^ n ∈ S.kernel N 1 → g ^ ℓ ^ a ∈ S.kernel N 1 :=
  pow_mem_ker (AddCommGroup.zmodModule fun v => Subtype.ext (by simpa using mem_V.1 v.2))
    (card_V.trans_le (Nat.pow_le_pow_right hℓ.out.pos (by simpa)))

theorem GaussianFoundations.Motives.GaloisData.finrank_field_one : ∃ C : ℕ, ∀ N, finrank ℚ (S.field N 1) ≤ C * S.rank N ^ r ^ 2 := by
  obtain ⟨G, o, ρ, e⟩ := S.exists_integral
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen o).isCompact
  have := G.quotient_finite_of_isOpen o
  obtain ⟨k, h⟩ := exists_level ρ
  refine ⟨ℓ ^ ((k + 1) * r ^ 2) * G.index, fun N => ?_⟩
  have l := h ((S.kernel N 1).comap G.subtype) (Nat.log ℓ (S.rank N) + 1) ((S.isOpen_kernel N 1).preimage continuous_subtype_val)
    (fun g t => S.mem_kernel_of_eq_one N 1 ((e g).symm.trans (t ▸ Matrix.map_one _ rfl rfl)))
    fun g n => S.pow_mem_kernel N (Nat.lt_pow_succ_log_self hℓ.out.one_lt _).le
  have d := Subgroup.index_dvd_of_le (Subgroup.map_le_iff_le_comap.2 l)
  rw [Subgroup.index_map_subtype] at d
  grw [finrank_field, Nat.le_of_dvd (mul_pos (index_level ..).1 G.index_ne_zero_of_finite.bot_lt) d, (index_level ..).2]
  refine le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self ℓ (S.rank_pos N).ne') _))

end
end
end

-- Motives/Arithmetic/LinearRecurrences.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Arithmetic
open Polynomial
open scoped Pointwise Classical
variable {K : Type*} [Field K] {u v : ℕ → K} {P Q : K[X]} {m n : ℕ}

def next : Module.End K (ℕ → K) := .funLeft K K (· + 1)

def sols (P : K[X]) : Submodule K (ℕ → K) := (aeval (next (K := K)) P).ker

theorem next_pow (k n : ℕ) : (next ^ k : Module.End K _) u n = u (n + k) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => exact ih

theorem mem_sols_map {χ : ℤ[X]} : u ∈ sols (χ.map (algebraMap ℤ K)) ↔ ∀ n, ∑ k ∈ .range (χ.natDegree + 1), χ.coeff k * u (n + k) = 0 := by
  rw [sols, aeval_map_algebraMap, aeval_eq_sum_range]; simp [funext_iff, next_pow]

theorem mem_sols_mul : u ∈ sols (P * Q) ↔ aeval (next (K := K)) Q u ∈ sols P := by simp [sols]

theorem sols_mono (h : P ∣ Q) : sols P ≤ sols Q := fun u (m : _ = _) => by
  obtain ⟨R, rfl⟩ := h
  rw [mul_comm, mem_sols_mul, m]; exact zero_mem _

theorem mul_mem_sols {a b : K} (h : u ∈ sols ((X - C a) ^ m)) (k : v ∈ sols ((X - C b) ^ n)) : u * v ∈ sols ((X - C (a * b)) ^ (m + n)) := by
  induction m generalizing n u v with
  | zero => simp [show u = 0 by simpa [sols] using h]
  | succ m hm =>
    induction n generalizing v with
    | zero => simp [show v = 0 by simpa [sols] using k]
    | succ n hn =>
      have k' := mem_sols_mul.1 (pow_succ (X - C b) n ▸ k)
      have A := hm (mem_sols_mul.1 (pow_succ (X - C a) m ▸ h)) (add_mem (sols_mono (pow_dvd_pow _ n.le_succ) k') (Submodule.smul_mem _ b k))
      rw [← add_assoc, pow_succ, mem_sols_mul]
      rw [Nat.succ_eq_add_one, ← add_assoc, add_right_comm] at A
      convert add_mem A (Submodule.smul_mem _ a (hn k')) using 1
      ext t; simp [next]; ring

def nodal (Z : Finset K) : K[X] := ∏ a ∈ Z, (X - C a)

theorem sols_nodal (Z : Finset K) : sols (nodal Z ^ n) = ⨆ a ∈ Z, sols ((X - C a) ^ n) := by
  induction Z using Finset.induction with
  | empty => simp [nodal, sols, Module.End.one_eq_id]
  | insert a Z h ih =>
    rw [Finset.iSup_insert, ← ih, nodal, Finset.prod_insert h, mul_pow]
    exact (sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ (IsCoprime.prod_right fun b m =>
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (ne_of_mem_of_not_mem m h).symm).isUnit).pow).symm

theorem sols_mul_le (Z Z' : Finset K) : sols (nodal Z ^ m) * sols (nodal Z' ^ n) ≤ sols (nodal (Z * Z') ^ (m + n)) := by
  simp only [sols_nodal, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  exact fun b k a h => le_iSup₂_of_le _ (Finset.mul_mem_mul h k) (Submodule.mul_le.2 fun _ h _ k => mul_mem_sols h k)

variable (K) in
def products (χ : ℤ[X]) (i : ℕ) : Finset K := (χ.aroots K).toFinset ^ i

variable [IsAlgClosed K] {χ : ℤ[X]}

theorem pow_mem_sols (o : χ.Monic) (h : u ∈ sols (χ.map (algebraMap ℤ K))) (i : ℕ) : u ^ i ∈ sols (nodal (products K χ i) ^ (χ.natDegree * i + 1)) := by
  have d : χ.map (algebraMap ℤ K) ∣ nodal (χ.aroots K).toFinset ^ χ.natDegree := by
    rw [← o.natDegree_map (algebraMap ℤ K), (IsAlgClosed.splits _).natDegree_eq_card_roots, ← Multiset.prod_replicate, ← Multiset.map_const']
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (o.map _)).dvd.trans
      (Multiset.prod_dvd_prod_of_dvd _ _ fun a m => Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.2 m))
  induction i with
  | zero => simp [products, nodal, ← Finset.singleton_one, sols, next, funext_iff]
  | succ i ih =>
    rw [mul_add_one, add_right_comm, products, pow_succ _ i, pow_succ u]
    exact sols_mul_le _ _ (Submodule.mul_mem_mul ih (sols_mono d h))

theorem map_nodal {K' : Type*} [Field K'] (φ : K →+* K') (χ : ℤ[X]) (i : ℕ) : (nodal (products K χ i)).map φ = nodal (products K' χ i) := by
  have : χ.aroots K' = (χ.aroots K).map φ := by rw [← (IsAlgClosed.splits _).roots_map, map_map, RingHom.ext_int (φ.comp _) (algebraMap ℤ K')]
  rw [products, products, this, Multiset.toFinset_map, ← Finset.image_pow, nodal, nodal, Finset.prod_image φ.injective.injOn]
  simp [Polynomial.map_prod]

theorem exists_nodal (o : χ.Monic) (i : ℕ) : ∃ ψ : ℤ[X], ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
    ψ.map (algebraMap ℤ K) = nodal (products K χ i) := by
  have : nodal (products Qbar χ i) ∈ liftsRing (integralClosure ℤ Qbar).val.toRingHom := prod_mem fun a m => by
    obtain ⟨w, rfl⟩ := Finset.mem_pow.1 m
    rw [List.prod_ofFn]
    exact ⟨X - C ⟨∏ a, w a, prod_mem fun a _ => ⟨χ, o, (mem_aroots.1 (Multiset.mem_toFinset.1 (w a).2)).2⟩⟩, by simp⟩
  obtain ⟨ψ, e⟩ := (mem_lifts (f := algebraMap ℤ Qbar) (nodal (products Qbar χ i))).1 <| (lifts_iff_coeff_lifts _).2 fun n =>
    exists_int_of_fixed (by obtain ⟨P, e⟩ := this; simpa [← e] using (mem_integralClosure_iff ..).1 (P.coeff n).2)
      fun g => (coeff_map (g : Qbar →+* Qbar) n).symm.trans (by rw [map_nodal])
  refine ⟨ψ, fun K _ _ _ => ?_⟩
  rw [← map_nodal (IsAlgClosed.lift : Qbar →ₐ[ℚ] K).toRingHom, ← e, map_map]
  congr 1; exact RingHom.ext_int ..

end GaussianFoundations.Motives.Arithmetic
end
end

-- Motives/Arithmetic/ChiPolynomials.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisData
open Polynomial Arithmetic
open scoped Pointwise
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (S : GaloisData ℓ r) {p i : ℕ} {σ : GalQ}

def chi (p i : ℕ) : ℤ[X] := if i = 1 then S.χ p else if m : (S.χ p).Monic then (exists_nodal m i).choose ^ (r * i + 1) else 1

@[simp] theorem chi_one : S.chi p 1 = S.χ p := if_pos rfl

namespace Good
variable {S} (h : S.Good p) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
include h

variable (K) in
theorem map_chi (n : i ≠ 1) : (S.chi p i).map (algebraMap ℤ K) = nodal (products K (S.χ p) i) ^ (r * i + 1) := by
  rw [chi, if_neg n, dif_pos h.monic, Polynomial.map_pow, (exists_nodal h.monic i).choose_spec]

theorem monic_chi (i) : (S.chi p i).Monic := by
  obtain rfl | n := eq_or_ne i 1
  · simpa using h.monic
  exact monic_of_injective (algebraMap ℤ ℂ).injective_int (h.map_chi ℂ n ▸ (monic_prod_X_sub_C ..).pow _)

theorem natDegree_chi (i) : (S.chi p i).natDegree ≤ (i + 1) ^ (2 * r) := by
  obtain rfl | n := eq_or_ne i 1
  · rw [chi_one, h.natDegree_eq]; exact le_trans (by omega) (2 * r).lt_two_pow_self.le
  let _ := Classical.decEq ℂ
  rw [← (h.monic_chi i).natDegree_map (algebraMap ℤ ℂ), h.map_chi ℂ n, natDegree_pow, nodal, natDegree_finsetProd_X_sub_C_eq_card, two_mul, pow_add]
  refine Nat.mul_le_mul ?_ ((card_pow_le ..).trans (Nat.pow_le_pow_right i.succ_pos ((Multiset.toFinset_card_le _).trans (h.card_aroots ℂ).le)))
  zify; rw [add_comm, add_comm (i : ℤ)]; exact one_add_mul_le_pow (by omega) r

theorem root_chi {z : K} (m : z ∈ (S.chi p i).aroots K) : ∃ w : Fin i → K, (∀ a, w a ∈ (S.χ p).aroots K) ∧ ∏ a, w a = z := by
  classical
  obtain rfl | n := eq_or_ne i 1
  · exact ⟨fun _ => z, fun _ => S.chi_one ▸ m, by simp⟩
  rw [aroots, h.map_chi K n, roots_pow, nodal, roots_prod_X_sub_C] at m
  obtain ⟨w, e⟩ := Finset.mem_pow.1 (Multiset.mem_of_mem_nsmul m)
  exact ⟨(w ·), fun a => Multiset.mem_toFinset.1 (w a).2, List.prod_ofFn.symm.trans e⟩

theorem root_chi_angles {z : ℂ} (m : z ∈ (S.chi p i).aroots ℂ) :
    ∃ w : Fin i → ℂ, (∀ a, w a ∈ S.angles p) ∧ z = (((p : ℝ) ^ S.β : ℝ) : ℂ) ^ i * ∏ a, w a := by
  obtain ⟨w, k, rfl⟩ := h.root_chi m
  exact ⟨_, fun a => Multiset.mem_map_of_mem _ (k a), by simp [mul_div_cancel₀, (h.rpow_pos _).ne']⟩

theorem norm_root_chi {z : ℂ} (m : z ∈ (S.chi p i).aroots ℂ) : ‖z‖ = ((p : ℝ) ^ S.β) ^ i := by
  obtain ⟨w, k, rfl⟩ := h.root_chi m
  simp [fun a => h.norm_root _ (k a)]

theorem abs_coeff_chi (i k) :
    |((S.chi p i).coeff k : ℝ)| ≤ (((p : ℝ) ^ S.β) ^ i) ^ ((S.chi p i).natDegree - k) * (S.chi p i).natDegree.choose k := by
  simpa using coeff_le_of_roots_le (f := algebraMap ℤ ℂ) k (h.monic_chi i) (IsAlgClosed.splits _) fun _ m => (h.norm_root_chi m).le

theorem not_dvd_chi (i) : ¬(ℓ : ℤ) ∣ (S.chi p i).coeff 0 := by
  have := congrArg normHom ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic ((h.monic_chi i).map (algebraMap ℤ (PadicAlgCl ℓ))))
  rw [map_mul, map_multiset_prod, Multiset.map_congr (f := normHom) (g := fun _ => 1) rfl fun z m => ?_] at this
  · rw [← Padic.norm_intCast_lt_one_iff, ← norm_algebraMap' (PadicAlgCl ℓ), map_intCast]
    exact Eq.not_lt (by simpa using this)
  obtain ⟨w, k, rfl⟩ := h.root_chi m
  simp [fun a => S.norm_padic_root (σ := (exists_isFrobenius h.prime).choose) (z := w a) (by
    rw [h.charpoly (exists_isFrobenius h.prime).choose_spec, ← algebraMap_int_eq, aroots_map]; exact k a)]

theorem sum_chi_f (m : IsFrobMod p σ) (i) (τ : GalQ) : ∑ k ∈ .range ((S.chi p i).natDegree + 1), (S.chi p i).coeff k * S.f i (τ * σ ^ k) = 0 := by
  have o (τ) : ∑ k ∈ .range ((S.χ p).natDegree + 1), (S.χ p).coeff k * S.f 1 (τ * σ ^ k) = 0 := by
    have := congrArg (fun A => (S.ρ τ * A).trace) (S.ρ σ).aeval_self_charpoly
    rw [h.charpoly_eq m, ← algebraMap_int_eq, aeval_map_algebraMap, aeval_eq_sum_range] at this
    simp only [Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul] at this
    simpa [f] using this
  obtain rfl | n := eq_or_ne i 1
  · simpa using o τ
  have := pow_mem_sols (u := fun k => algebraMap _ (PadicAlgCl ℓ) (S.f 1 (τ * σ ^ k))) h.monic (mem_sols_map.2 fun n => by
    simpa only [map_sum, map_mul, map_intCast, map_zero, pow_add, mul_assoc] using congrArg (algebraMap _ (PadicAlgCl ℓ)) (o (τ * σ ^ n))) i
  rw [h.natDegree_eq, ← h.map_chi _ n, mem_sols_map] at this
  exact (algebraMap _ (PadicAlgCl ℓ)).injective (by simpa [f] using this 0)

theorem sum_chi_term (m : IsFrobMod p σ) (N i) (c : ℚ) : ∑ k ∈ .range ((S.chi p i).natDegree + 1), (S.chi p i).coeff k • σ ^ k • S.term N i c = 0 := by
  simp only [term_apply, smul_cls, ← map_zsmul (S.cls N), ← map_sum]
  convert map_zero (S.cls N)
  ext τ; simp [mul_left_comm _ (c : ℚ_[ℓ]), ← Finset.mul_sum, h.sum_chi_f m]

theorem aeval_chi_term (m : IsFrobMod p σ) (N i) (c : ℚ) : aeval (DistribMulAction.toModuleEnd ℤ (S.Coef N) σ) (S.chi p i) (S.term N i c) = 0 := by
  simp only [aeval_eq_sum_range, ← map_pow, LinearMap.sum_apply]; exact h.sum_chi_term m N i c

end Good

theorem exists_coeff_chi_le : ∃ C : ℕ, ∀ p, S.Good p → ∀ i k, |(S.chi p i).coeff k| ≤ p ^ (C * (i + 1) ^ (2 * r + 1)) := by
  obtain ⟨b, l⟩ := exists_nat_ge S.β
  refine ⟨b + 1, fun p h i k => ?_⟩
  have t : (2 : ℝ) ≤ p := mod_cast h.prime.two_le
  have o := one_le_two.trans t
  have d := h.natDegree_chi i
  rify
  calc _ ≤ (((p : ℝ) ^ b) ^ i) ^ ((S.chi p i).natDegree - k) * p ^ (S.chi p i).natDegree := (h.abs_coeff_chi i k).trans <| by
        gcongr
        · simpa using Real.rpow_le_rpow_of_exponent_le o l
        · exact le_trans (mod_cast Nat.choose_le_two_pow ..) (pow_le_pow_left₀ zero_le_two t _)
    _ ≤ _ := by
        simp only [← pow_mul, ← pow_add]
        refine pow_le_pow_right₀ o ?_
        grw [Nat.sub_le, d, pow_succ]; generalize (i + 1) ^ (2 * r) = x; nlinarith

end GaussianFoundations.Motives.GaloisData
end
end

-- Motives/Arithmetic/Main.lean
section
namespace GaussianFoundations.Motives
open NumberField Module Real

theorem Arithmetic.one_le_rootDiscr (E : Type*) [Field E] [NumberField E] : 1 ≤ rootDiscr E :=
  rootDiscr_def E ▸ one_le_rpow (mod_cast Int.one_le_abs (discr_ne_zero E)) (by positivity)

theorem Arithmetic.one_le_genus (E : Type*) [Field E] [NumberField E] : 1 ≤ genus E := le_add_of_nonneg_right (log_nonneg (one_le_rootDiscr E))

theorem genus_le (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (T : Finset ℕ) (h : ∀ p ∉ T, p.Prime → inertia p ≤ E.fixingSubgroup) :
    genus E ≤ 1 + ∑ p ∈ T, log p + log (finrank ℚ E) := by
  have := log_le_log (one_pos.trans_le (Arithmetic.one_le_rootDiscr E)) <| Arithmetic.rootDiscr_le E (T.erase 0) (by simp) fun p hp d =>
    Finset.mem_erase.2 ⟨hp.ne_zero, by_contra fun n => (inertia_le_iff_not_dvd E hp).1 (h p n hp) d⟩
  rw [log_mul (mod_cast finrank_pos.ne') (by simp [Finset.prod_eq_zero_iff]), Nat.cast_prod, log_prod (by simp +contextual), Finset.sum_erase _ (by simp)] at this
  rw [genus]; linarith

namespace GaloisData
variable {ℓ r : ℕ} [Fact ℓ.Prime] (S : GaloisData ℓ r)

theorem genus_field : ∃ C : ℝ, ∀ N j, genus (S.field N j) ≤ C + j * S.rank N ^ 2 * log ℓ := by
  obtain ⟨n, h⟩ := Filter.eventually_atTop.1 S.pure
  refine ⟨_, fun N j => (genus_le _ (.range n) fun p m hp => Good.inertia_le (h p (by simpa using m) hp) N j).trans (add_le_add le_rfl ?_)⟩
  simpa using log_le_log (Nat.cast_pos.2 finrank_pos) (Nat.cast_le.2 (S.finrank_field_le N j))

theorem exists_exponent : ∃ C : ℕ, ∀ N, S.rank N ≤ (N + 2) ^ C ∧ finrank ℚ (S.field N 1) ≤ (N + 2) ^ C ∧
    ∀ j, genus (S.field N j) ≤ (j + 1) * (N + 2) ^ C := by
  have P (c k : ℕ) : ∀ᶠ C in Filter.atTop, ∀ N, c * S.rank N ^ k ≤ (N + 2) ^ C := (Filter.eventually_ge_atTop (c + (r ^ 2 + 1) * k)).mono fun C l N => by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) l)
    rw [pow_add, pow_mul]; gcongr
    exacts [(Nat.lt_pow_self (by omega)).le, (S.rank_le N).trans (Nat.pow_le_pow_left (by omega) _)]
  obtain ⟨a, h⟩ := S.finrank_field_one
  obtain ⟨b, k⟩ := S.genus_field
  obtain ⟨c, l⟩ := exists_nat_ge (max b (log ℓ))
  obtain ⟨C, x, y, z⟩ := ((P 1 1).and ((P a (r ^ 2)).and (P c 2))).exists
  refine ⟨C, fun N => ⟨by simpa using x N, (h N).trans (y N), fun j => ?_⟩⟩
  have z : (c * S.rank N ^ 2 : ℝ) ≤ (N + 2) ^ C := mod_cast z N
  have o : (c : ℝ) ≤ c * S.rank N ^ 2 := mod_cast Nat.le_mul_of_pos_right c (pow_pos (S.rank_pos N) 2)
  grw [k, ← z, (max_le_iff.1 l).1, (max_le_iff.1 l).2]; linarith

end GaloisData
end GaussianFoundations.Motives
end

-- Motives/EllipticExample/LocalFactors.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Series
open WeierstrassCurve Polynomial IsLocalRing

def count {k : Type*} [CommRing k] (W : WeierstrassCurve k) : ℕ := Nat.card {q : k × k // W.toAffine.Equation q.1 q.2}

section
variable {k k' : Type*} [Field k] [Field k'] (W : WeierstrassCurve k)

theorem card_point [Finite k] (h : W.Δ ≠ 0) : Nat.card W.toAffine.Point = count W + 1 := by
  have : W.IsElliptic := ⟨h.isUnit⟩
  rw [Nat.card_congr W.toAffine.pointEquiv]; exact Finite.card_option

theorem count_map (e : k ≃+* k') : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

theorem count_smul (c : VariableChange k) : count (c • W) = count W := by
  have u := c.u.ne_zero
  let e : k × k ≃ k × k := ⟨fun q => (c.u ^ 2 * q.1 + c.r, c.u ^ 3 * q.2 + c.s * c.u ^ 2 * q.1 + c.t),
    fun q => ((q.1 - c.r) / c.u ^ 2, (q.2 - c.s * (q.1 - c.r) - c.t) / c.u ^ 3),
    fun q => by ext <;> dsimp only <;> field_simp <;> ring, fun q => by ext <;> dsimp only <;> field_simp <;> ring⟩
  refine Nat.card_congr (e.subtypeEquiv fun q => ?_)
  rw [Affine.equation_iff', Affine.equation_iff', ← mul_eq_zero_iff_left (pow_ne_zero 6 u)]
  refine Eq.congr_left ?_
  simp only [e, Equiv.coe_fn_mk, toAffine, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp; ring
end

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {p : ℕ} [Fact p.Prime] (e : ResidueField R ≃+* ZMod p) (E : WeierstrassCurve K)
include e

theorem local_good (g : (E.minimal R).HasGoodReduction R) :
    E.localPolynomial R = 1 - C ((p : ℤ) - count ((E.minimal R).reduction R)) * X + C (p : ℤ) * X ^ 2 := by
  have : Finite (ResidueField R) := .of_equiv _ e.symm.toEquiv
  have h := (hasGoodReduction_iff_isElliptic_reduction R).1 g
  rw [localPolynomial, ite_eq_left g, card_point _ h.isUnit.ne_zero, Nat.card_congr e.toEquiv, Nat.card_zmod]
  congr 4; push_cast; ring

theorem local_cases : (∃ W : WeierstrassCurve ℤ, ¬(p : ℤ) ∣ W.Δ ∧
      E.localPolynomial R = 1 - C ((p : ℤ) - count (W.map (Int.castRingHom (ZMod p)))) * X + C (p : ℤ) * X ^ 2) ∨
    E.localPolynomial R = 1 - X ∨ E.localPolynomial R = 1 + X ∨ E.localPolynomial R = 1 := by
  by_cases g : (E.minimal R).HasGoodReduction R
  · have h := (hasGoodReduction_iff_isElliptic_reduction R).1 g
    obtain ⟨W, w⟩ : ∃ W : WeierstrassCurve ℤ, W.map (Int.castRingHom _) = ((E.minimal R).reduction R).map e.toRingHom := by
      generalize ((E.minimal R).reduction R).map e.toRingHom = V
      exact ⟨⟨V.a₁.val, V.a₂.val, V.a₃.val, V.a₄.val, V.a₆.val⟩, by ext <;> simp⟩
    refine .inl ⟨W, fun d => h.isUnit.ne_zero ?_, by rw [w, count_map, local_good R e E g]⟩
    have := congrArg Δ w
    rw [map_Δ, map_Δ, eq_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d] at this
    simpa using this.symm
  · right; rw [localPolynomial, ite_eq_right g]; split_ifs <;> simp

open IsDedekindDomain.HeightOneSpectrum in
theorem local_model (W : WeierstrassCurve ℤ) (c : VariableChange K) (m : W.map (Int.castRingHom K) = c • E) (d : ¬(p : ℤ) ∣ W.Δ) :
    E.localPolynomial R = 1 - C ((p : ℤ) - count (W.map (Int.castRingHom (ZMod p)))) * X + C (p : ℤ) * X ^ 2 := by
  let V := W.map (Int.castRingHom R)
  have v : V.map (algebraMap R K) = c • E := by rw [← m]; ext <;> simp [V]
  have i : WeierstrassCurve.IsIntegral R (c • E) := ⟨V, v.symm⟩
  obtain ⟨k, hk⟩ : ∃ k : VariableChange K, k • c • E = E.minimal R := ⟨(E.exists_isMinimal R).choose * c⁻¹, by rw [mul_smul, inv_smul_smul]; rfl⟩
  have unit : IsUnit V.Δ := by
    rw [← residue_ne_zero_iff_isUnit]; intro z
    exact d ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [V] using congrArg e z))
  have ker := IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid (A := R) (K := K)
  have one : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c • E).Δ = 1 := ker.ge ⟨V.Δ, unit, by rw [← v, map_Δ V]⟩
  have one' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (E.minimal R).Δ = 1 := by
    have b : k⁻¹ • E.minimal R = c • E := by rw [← hk, inv_smul_smul]
    have mx := (IsMinimal.val_Δ_maximal (R := R) (W := E.minimal R)).2 (j := k⁻¹) (by simpa only [b] using i)
    have l := (valuation_Δ_aux R (E.minimal R)).2
    simp only [b, one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, one] at mx l
    exact l.antisymm (mx l)
  have vu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (k.u : K) = 1 := by
    rw [← hk, variableChange_Δ, map_mul, one, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at one'
    simpa using (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 one'
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ker.le vu
  obtain ⟨r, hr⟩ := variableChange_integral_of_u_integral (R := R) hk (u := u) hu
  have model : integralModel R (E.minimal R) = r • V := map_injective (IsFractionRing.injective R K) <| by
    dsimp only
    rw [← map_variableChange, v]
    exact (baseChange_integralModel_eq R _).trans (hk.symm.trans (by rw [← hr]; rfl))
  rw [local_good R e E ⟨one'⟩, reduction, model, ← map_variableChange, count_smul, ← count_map _ e]
  have : (V.map (residue R)).map e.toRingHom = W.map (Int.castRingHom (ZMod p)) := by ext <;> simp [V]
  rw [this]

end GaussianFoundations.Motives.Series
end
end

-- Motives/EllipticExample/GoodReduction.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Example
end GaussianFoundations.Motives.Example
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Example
open WeierstrassCurve Affine

variable {R K k : Type*} [CommRing R] [Field K] [Field k]

def GaussianFoundations.Motives.Example.IsSlope (W : Affine R) (x₁ y₁ x₂ y₂ L : R) : Prop := L * (x₁ - x₂) = y₁ - y₂ ∧
  L * (y₁ - W.negY x₂ y₂) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁

theorem GaussianFoundations.Motives.Example.isSlope_iff [DecidableEq K] {W : Affine K} {x₁ y₁ x₂ y₂ L : K} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) :
    IsSlope W x₁ y₁ x₂ y₂ L ↔ ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) ∧ W.slope x₁ x₂ y₁ y₂ = L := by
  obtain rfl | hx := eq_or_ne x₁ x₂
  · by_cases hy : y₁ = W.negY x₁ y₂
    · have := ((nonsingular_iff ..).1 h₁).2
      unfold IsSlope negY at *
      grind
    obtain rfl := Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
    rw [slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.2 hy), IsSlope]
    grind
  rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx)]
  refine ⟨fun h => ⟨by tauto, h.1.symm⟩, fun h => ⟨h.2.symm, mul_left_cancel₀ (sub_ne_zero.2 hx) ?_⟩⟩
  rw [negY]
  linear_combination (equation_iff ..).1 h₁.1 - (equation_iff ..).1 h₂.1 - (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * h.2

structure GaussianFoundations.Motives.Example.IsPlace (i : R →+* K) (f : R →+* k) : Prop where
  injective : Function.Injective i
  total (x) : x ∉ Set.range i → ∃ a, x * i a = 1 ∧ f a = 0

variable {i : R →+* K} {f : R →+* k} {W : Affine R}

variable (i f) in
inductive GaussianFoundations.Motives.Example.Reduces {E : Affine K} {E' : Affine k} : E.Point → E'.Point → Prop
  | zero : Reduces 0 0
  | far {x y} (h) : x ∉ Set.range i → Reduces (.some x y h) 0
  | near (x y h h') : Reduces (.some (i x) (i y) h) (.some (f x) (f y) h')

namespace GaussianFoundations.Motives.Example.IsPlace
end GaussianFoundations.Motives.Example.IsPlace
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Example GaussianFoundations.Motives.Example.IsPlace
variable (H : IsPlace i f)
include H

theorem GaussianFoundations.Motives.Example.IsPlace.of_linear {x : K} {a b : R} (h : x * i a = i b) (ha : f a ≠ 0) : x ∈ Set.range i := by
  by_contra hx
  obtain ⟨c, hc, hf⟩ := H.total x hx
  have : a = b * c := H.injective (by rw [map_mul]; grind)
  simp [this, hf] at ha

theorem GaussianFoundations.Motives.Example.IsPlace.of_quadratic {x : K} (a b : R) (h : x ^ 2 + i a * x = i b) : x ∈ Set.range i := by
  by_contra hx
  obtain ⟨c, hc, hf⟩ := H.total x hx
  exact hx (H.of_linear (a := 1) (b := b * c - a) (by simp; grind) (by simp))

theorem GaussianFoundations.Motives.Example.IsPlace.unique {E : Affine K} {E' : Affine k} {P Q : E.Point} {A B : E'.Point} (h : Reduces i f P A) (h' : Reduces i f Q B) (e : P = Q) :
    A = B := by
  cases h <;> cases h' <;> simp_all [Point.zero_def, H.injective.eq_iff]

variable [(W.map f).IsElliptic]

omit H in
theorem GaussianFoundations.Motives.Example.Reduces.of_eq {E : Affine K} {E' : Affine k} {X Y X' Y' h h'} (x y : R) (e₁ : X = i x) (e₂ : Y = i y)
    (e₃ : X' = f x) (e₄ : Y' = f y) : Reduces i f (.some X Y h : E.Point) (.some X' Y' h' : E'.Point) := by
  subst e₁ e₂ e₃ e₄; exact .near ..

theorem GaussianFoundations.Motives.Example.IsPlace.exists_reduces (P : (W.map i).Point) : ∃ A : (W.map f).Point, Reduces i f P A := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, .zero⟩
  by_cases hx : x ∈ Set.range i
  swap; exact ⟨0, .far h hx⟩
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := H.of_quadratic (x := y) (W.a₁ * x + W.a₃) (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) (by
    have := (equation_iff ..).1 h.1
    simp at this ⊢
    linear_combination this)
  exact ⟨_, .near x y h (equation_iff_nonsingular.1 (((W.map_equation H.injective x y).1 h.1).map f))⟩

variable [DecidableEq K] [DecidableEq k]
omit [(W.map f).IsElliptic]

theorem GaussianFoundations.Motives.Example.IsPlace.add_near {P Q : (W.map i).Point} {A B : (W.map f).Point} (hP : Reduces i f P A) (hQ : Reduces i f Q B) (hA : A ≠ 0) (hB : B ≠ 0) :
    Reduces i f (P + Q) (A + B) := by
  rcases hP with _ | _ | ⟨x₁, y₁, h₁, g₁⟩ <;> try exact (hA rfl).elim
  rcases hQ with _ | _ | ⟨x₂, y₂, h₂, g₂⟩ <;> try exact (hB rfl).elim
  by_cases hxy : i x₁ = i x₂ ∧ i y₁ = (W.map i).negY (i x₂) (i y₂)
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    simp only [map_negY, H.injective.eq_iff] at hxy
    rw [Point.add_of_Y_eq (congrArg f hxy.1) (by rw [map_negY, hxy.2])]
    exact .zero
  have hs := (isSlope_iff h₁ h₂).2 ⟨hxy, rfl⟩
  rw [Point.add_some hxy]
  by_cases hL : (W.map i).slope (i x₁) (i x₂) (i y₁) (i y₂) ∈ Set.range i
  · obtain ⟨L, hL⟩ := hL
    rw [← hL] at hs
    have : IsSlope W x₁ y₁ x₂ y₂ L := ⟨H.injective (by simpa using hs.1), H.injective (by simpa using hs.2)⟩
    obtain ⟨gxy, gL⟩ := (isSlope_iff (L := f L) g₁ g₂).1 ⟨by simpa using congrArg f this.1, by simpa using congrArg f this.2⟩
    rw [Point.add_some gxy]
    exact .of_eq (W.addX x₁ x₂ L) (W.addY x₁ x₂ y₁ L) (by rw [← hL, map_addX]) (by rw [← hL, map_addY]) (by rw [gL, map_addX])
      (by rw [gL, map_addY])
  rw [Point.add_of_Y_eq (h₁ := g₁)]
  · exact .far _ fun ⟨x, hx⟩ => hL (H.of_quadratic W.a₁ (x + W.a₂ + x₁ + x₂) (by simp [hx]; ring))
  · by_contra h
    exact hL (H.of_linear (a := x₁ - x₂) (b := y₁ - y₂) (by simpa using hs.1) (by simpa [sub_eq_zero]))
  · by_contra h
    exact hL (H.of_linear (a := y₁ - W.negY x₂ y₂) (b := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁)
      (by simpa using hs.2) (by rwa [map_sub, ← map_negY, sub_ne_zero]))

omit [DecidableEq k] in
theorem GaussianFoundations.Motives.Example.IsPlace.add_far {x₁ y₁ x₂ y₂ y : K} {x : R} (h₁ h₂ h) (e : (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.map i).Point) = .some (i x) y h)
    (n₁ : x₁ ∉ Set.range i) (n₂ : x₂ ∉ Set.range i) : False := by
  obtain ⟨t, -, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (.some x₁ y₁ h₁) (.some x₂ y₂ h₂)
  rw [Point.addSubMap_sym2x_some_some, e, Point.sym2x_eq] at ht
  generalize (Point.some x₁ y₁ h₁ - .some x₂ y₂ h₂).xRep = r at ht
  simp at ht
  obtain ⟨a, ha, fa⟩ := H.total _ n₁
  obtain ⟨b, hb, fb⟩ := H.total _ n₂
  have e : (x₁ * x₂) ^ 2 - i W.b₄ * (x₁ * x₂) - i W.b₆ * (x₁ + x₂) - i W.b₈ + (x₁ - x₂) ^ 2 * i x ^ 2 =
      (2 * (x₁ + x₂) * (x₁ * x₂) + i W.b₂ * (x₁ * x₂) + i W.b₄ * (x₁ + x₂) + i W.b₆) * i x := by
    linear_combination i x * ht.2.1 - ht.1 - i x ^ 2 * ht.2.2
  have : 1 - (W.b₄ + W.b₆ * (a + b) + W.b₈ * (a * b)) * (a * b) + (a - b) ^ 2 * x ^ 2 =
      (2 * (a + b) + (W.b₂ + W.b₄ * (a + b) + W.b₆ * (a * b)) * (a * b)) * x := H.injective <| by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    have := right_ne_zero_of_mul_eq_one ha
    have := right_ne_zero_of_mul_eq_one hb
    rw [eq_inv_of_mul_eq_one_left ha, eq_inv_of_mul_eq_one_left hb] at e
    linear_combination (norm := (field_simp; ring)) (i a * i b) ^ 2 * e
  simpa [fa, fb] using congrArg f this

theorem GaussianFoundations.Motives.Example.IsPlace.exists_hom (W : Affine R) {E : Affine K} {E' : Affine k} [E'.IsElliptic] (e : W.map i = E) (e' : W.map f = E') :
    ∃ r : E.Point →+ E'.Point, ∀ P, Reduces i f P (r P) := by
  subst e e'
  choose r hr using H.exists_reduces (W := W)
  have eq {P A} (h : Reduces i f P A) : r P = A := H.unique (hr P) h rfl
  have neg (P) : r (-P) = -r P := eq <| by
    have := hr P
    generalize r P = A at this
    cases this with
    | zero => exact .zero
    | far h n => exact .far _ n
    | near x y => exact .of_eq x (W.negY x y) rfl (map_negY ..) rfl (map_negY ..)
  have near {P Q} (hP : r P ≠ 0) (hQ : r Q ≠ 0) : r (P + Q) = r P + r Q := eq (H.add_near (hr P) (hr Q) hP hQ)
  have zero {x y h} : r (.some x y h) = 0 ↔ x ∉ Set.range i := by
    refine ⟨fun e => ?_, fun n => eq (.far h n)⟩
    have := hr (.some x y h)
    rw [e] at this
    cases this
    assumption
  have far {P Q} (hP : r P = 0) (hQ : r Q = 0) : r (P + Q) = 0 := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rwa [← Point.zero_def, zero_add]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · exact hP
    generalize e : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = S
    rcases S with _ | ⟨x, y, h⟩
    · exact eq .zero
    exact zero.2 (by rintro ⟨x, rfl⟩; exact H.add_far _ _ _ e (zero.1 hP) (zero.1 hQ))
  have mixed {P Q} (hP : r P = 0) (hQ : r Q ≠ 0) : r (P + Q) = r Q := by
    have h : r (P + Q) ≠ 0 := fun e => hQ (by simpa using far (P := -P) (by simp [neg, hP]) e)
    have := near (Q := -Q) h (by simpa [neg])
    rwa [add_neg_cancel_right, hP, neg, eq_comm, add_neg_eq_zero] at this
  refine ⟨.mk' r fun P Q => ?_, hr⟩
  by_cases hP : r P = 0 <;> by_cases hQ : r Q = 0
  · rw [far hP hQ, hP, hQ, add_zero]
  · rw [mixed hP hQ, hP, zero_add]
  · rw [add_comm P, mixed hQ hP, hQ, add_zero]
  · exact near hP hQ

end
end
end
end

-- Motives/EllipticExample/Primes.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Example
open NumberField Filter Topology
open WeierstrassCurve hiding IsIntegral
open WeierstrassCurve.Affine

variable {p : ℕ} (𝔭 : Ideal (𝓞 Qbar)) [h𝔭 : 𝔭.IsPrime]

theorem exists_fraction (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) (x : Qbar) : ∃ n d : 𝓞 Qbar, d ∉ 𝔭 ∧ (x * d = n ∨ x * n = d) := by
  let E := IntermediateField.adjoin ℚ {x}
  have : NumberField E := { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x) }
  let j := algebraMap (𝓞 E) (𝓞 Qbar)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) :=
    ⟨𝔭.comap j, inferInstance, (Submodule.ne_bot_iff _).2 ⟨p, by simpa, mod_cast hp.ne_zero⟩⟩
  obtain ⟨n, d, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (IntermediateField.AdjoinSimple.gen ℚ x)
  exact ⟨j n, j d, d.2, h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

theorem exists_place (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) : ∃ (R k : Type) (_ : CommRing R) (_ : Field k) (_ : IsAlgClosed k)
    (_ : CharP k p) (i : R →+* Qbar) (f : R →+* k), IsPlace i f ∧ (∀ x, IsIntegral ℤ x → x ∈ Set.range i) ∧
    ∀ (σ : GalQ) (n : ℕ), (∀ x, σ • x - x ^ n ∈ 𝔭) → ∀ a, ∃ b, σ (i a) = i b ∧ f a ^ n = f b := by
  let R := Localization.AtPrime 𝔭
  let j := algebraMap (𝓞 Qbar) R
  have ne (d : 𝔭.primeCompl) : (d.1 : Qbar) ≠ 0 := fun e => d.2 (by simp_all)
  obtain ⟨i, hi⟩ : ∃ i : R →+* Qbar, ∀ x, i (j x) = x :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap _ Qbar) fun d => (ne d).isUnit, IsLocalization.lift_eq _⟩
  obtain ⟨k, _, _, f, hf⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (f : R →+* k), ∀ x, f (j x) = 0 ↔ x ∈ 𝔭 :=
    ⟨AlgebraicClosure 𝔭.ResidueField, inferInstance, inferInstance, (algebraMap 𝔭.ResidueField _).comp (IsLocalRing.residue R),
      fun x => (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero⟩
  have frac {x : Qbar} {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) (e : x * d = n) : ∃ a, i a = x ∧ a * j d = j n := by
    have := IsLocalization.mk'_spec R n (⟨d, hd⟩ : 𝔭.primeCompl)
    exact ⟨_, mul_right_cancel₀ (ne ⟨d, hd⟩) (by rw [e, ← hi, ← hi, ← map_mul]; exact congrArg i this), this⟩
  have H : IsPlace i f := by
    refine ⟨(injective_iff_map_eq_zero i).2 fun a e => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
      obtain rfl : n = 0 := by simpa [hi, e] using (congrArg i h).symm
      exact (IsLocalization.map_units R d).mul_left_eq_zero.1 (h.trans (map_zero j))
    have no {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) : x * d ≠ n := fun e => hx ((frac hd e).imp fun _ => And.left)
    obtain ⟨n, d, hd, h⟩ := exists_fraction 𝔭 hp m x
    replace h := h.resolve_left (no hd)
    have x0 : x ≠ 0 := left_ne_zero_of_mul (h ▸ ne ⟨d, hd⟩)
    obtain ⟨a, ha, e⟩ := frac (x := x⁻¹) (n := n) hd (by rw [← h, inv_mul_cancel_left₀ x0])
    refine ⟨a, by rw [ha, mul_inv_cancel₀ x0], ?_⟩
    have := (hf n).2 (by_contra (no · h))
    rwa [← e, map_mul, mul_eq_zero_iff_right ((hf d).not.2 hd)] at this
  refine ⟨R, k, _, _, ‹_›, (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using (hf _).2 m), i, f, H,
    fun x hx => ⟨_, hi ⟨x, hx⟩⟩, fun σ e hσ a => ?_⟩
  have fσ (x : 𝓞 Qbar) : f (j (σ • x)) = f (j x) ^ e := by simpa only [map_sub, map_pow, sub_eq_zero] using (hf _).2 (hσ x)
  obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
  have hd : f (j (σ • d.1)) ≠ 0 := fσ _ ▸ pow_ne_zero _ ((hf _).not.2 d.2)
  obtain ⟨b, hb, h'⟩ := frac (x := σ (i a)) (n := σ • n) ((hf _).not.1 hd) (by
    change σ (i a) * σ d.1 = σ n
    rw [← hi, ← hi, ← h, map_mul, map_mul])
  exact ⟨b, hb.symm, mul_right_cancel₀ hd (by rw [← map_mul f b, h', fσ, fσ, ← h, map_mul, mul_pow])⟩

theorem eventually_not_dvd {d : ℤ} (h : d ≠ 0) : ∀ᶠ p : ℕ in atTop, ¬(p : ℤ) ∣ d :=
  (eventually_gt_atTop d.natAbs).mono fun _ l e => l.not_ge (Int.natAbs_le_of_dvd_ne_zero e h)

theorem isElliptic {W : Affine ℤ} {k : Type*} [Field k] [Algebra ℤ k] (h : (W.Δ : k) ≠ 0) : (W⁄k).IsElliptic :=
  ⟨by simpa [WeierstrassCurve.baseChange] using h⟩

theorem eventually_reduction [DecidableEq Qbar] {W : Affine ℤ} (hΔ : W.Δ ≠ 0) {s : Set (W⁄Qbar).Point} (hs : s.Finite) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime → (p : 𝓞 Qbar) ∈ 𝔭 →
    ∃ (k : Type) (_ : Field k) (_ : DecidableEq k) (_ : IsAlgClosed k) (_ : CharP k p) (r : (W⁄Qbar).Point →+ (W⁄k).Point),
    (∀ P ∈ s, r P = 0 → P = 0) ∧ ∀ (σ : GalQ) (n : ℕ) (τ : Module.End ℤ (W⁄k).Point), (∀ x, σ • x - x ^ n ∈ 𝔭) →
    (∀ x y h, ∃ h', τ (.some x y h) = .some (x ^ n) (y ^ n) h') → ∀ P, (r P = 0 → P = 0) → r (Point.map σ.toAlgHom P) = τ (r P) := by
  choose d d0 hd using fun x : Qbar =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  filter_upwards [eventually_not_dvd hΔ, hs.eventually_all.2 fun P _ => eventually_not_dvd (d0 (P.xRep 0))] with p hΔ hs hp 𝔭 _ m
  obtain ⟨R, k, _, _, _, _, i, f, H, int, equi⟩ := exists_place 𝔭 hp m
  classical
  have : (W⁄k).IsElliptic := isElliptic ((CharP.intCast_eq_zero_iff k p _).not.2 hΔ)
  obtain ⟨r, hr⟩ := H.exists_hom (W⁄R) (E := W⁄Qbar) (E' := W⁄k) (by ext <;> simp [WeierstrassCurve.baseChange])
    (by ext <;> simp [WeierstrassCurve.baseChange])
  refine ⟨k, _, _, ‹_›, ‹_›, r, fun P hP e => ?_, fun σ n τ hσ hτ P e => ?_⟩ <;> have h := hr P
  · rw [e] at h
    rcases h with _ | @⟨x, y, h, hx⟩
    · rfl
    obtain ⟨b, hb⟩ := int _ (hd x)
    exact (hx (H.of_linear (a := d x) (b := b) (by simp [hb, mul_comm]) (by simpa [CharP.intCast_eq_zero_iff k p] using hs _ hP))).elim
  generalize r P = A at h e
  rcases h with _ | _ | ⟨x, y, h, h'⟩
  · simp
  · cases e rfl
  obtain ⟨a, ia, fa⟩ := equi σ n hσ x
  obtain ⟨b, ib, fb⟩ := equi σ n hσ y
  obtain ⟨_, e⟩ := hτ _ _ h'
  rw [e, Point.map_some]
  exact H.unique (hr _) (.of_eq a b ia ib fa fb) rfl

theorem exists_not_isUnit {E : Type*} [Field E] [NumberField E] {a : 𝓞 E} (h : a ≠ 0) : ∃ m : ℕ, ¬IsUnit (m * a - 1) := by
  obtain ⟨m, hm⟩ := (eventually_all.2 fun φ : E →+* ℂ =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const (r := ‖φ a‖) (by simpa)).eventually_gt_atTop 2).exists
  refine ⟨m, fun u => ?_⟩
  obtain ⟨b, e⟩ := u.exists_right_inv
  obtain ⟨φ, l⟩ := exists_conjugate_one_le_norm (right_ne_zero_of_mul_eq_one e)
  have e : ‖m * φ a - 1‖ * ‖φ b‖ = 1 := by simpa using congrArg (fun x : 𝓞 E => ‖φ x‖) e
  have : m * ‖φ a‖ - 1 ≤ ‖m * φ a - 1‖ := by simpa using norm_sub_norm_le (m * φ a) 1
  nlinarith [hm φ]

theorem frequently_frobenius {U : Set GalQ} (hU : U ∈ 𝓝 1) : ∃ᶠ p : ℕ in atTop, p.Prime ∧ ∃ σ ∈ U, IsFrobenius p σ := by
  classical
  obtain ⟨E, _, -, hE⟩ := GalQ.exists_field hU
  obtain ⟨a, a0, ha⟩ : ∃ a : 𝓞 E, a ≠ 0 ∧ ∀ σ : GalQ, σ (a : E) = (a : E) → σ ∈ U := by
    let B := Field.powerBasisOfFiniteOfSeparable ℚ E
    have hB (σ : GalQ) (e : σ B.gen = B.gen) : σ ∈ U := hE (DFunLike.congr_fun (B.algHom_ext (f := σ.toAlgHom.comp E.val) (g := E.val) e))
    by_cases h : B.gen = 0
    · exact ⟨1, one_ne_zero, fun σ _ => hB σ (by simp [h])⟩
    obtain ⟨c, c0, hc⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic B.gen)).exists_integral_multiple
    exact ⟨⟨_, hc⟩, fun e => smul_ne_zero c0 h (congrArg Subtype.val e), fun σ e => hB σ (by simpa [c0] using e)⟩
  let j := algebraMap (𝓞 E) (𝓞 Qbar)
  have fin : (Set.range fun σ : GalQ => σ • j a).Finite := ((minpoly ℤ (j a)).rootSet_finite (𝓞 Qbar)).subset <| by
    rintro _ ⟨σ, rfl⟩
    exact (minpoly.monic (j a).isIntegral).mem_rootSet.2 (minpoly.aeval_algHom ℤ (MulSemiringAction.toAlgHom ℤ _ σ) _)
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨d, d0, hd⟩ := (RingOfIntegers.isIntegral ((N.factorial : 𝓞 Qbar) * ∏ y ∈ fin.toFinset.erase (j a), (y - j a))).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 N.factorial_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun y h => sub_ne_zero.2 (Finset.ne_of_mem_erase h))))
  obtain ⟨m, hm⟩ := exists_not_isUnit (E := E) (a := (d : 𝓞 E) * a) (by simp [d0, a0])
  obtain ⟨𝔭, _, h⟩ := exists_max_ideal_of_mem_nonunits (a := j (m * (d * a) - 1)) (mt (isUnit_of_map_unit j _) hm)
  obtain ⟨p, hp, mp⟩ : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 Qbar) ∈ 𝔭 := by
    obtain ⟨x, hx, px⟩ := (Ideal.IsPrime.under ℤ 𝔭).exists_mem_prime_of_ne_bot
      (Ring.ne_bot_of_isMaximal_of_not_isField (Ideal.IsMaximal.under ℤ 𝔭) Int.not_isField)
    exact ⟨x.natAbs, Int.prime_iff_natAbs_prime.1 px, by
      simpa only [Ideal.mem_comap, map_natCast] using Ideal.mem_of_dvd _ (Int.dvd_natAbs_self (a := x)) hx⟩
  let f := Ideal.Quotient.mk 𝔭
  have h₁ : m * (d * f (j a)) = 1 := by simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.2 h
  have no {x} (hx : x ∣ algebraMap ℤ _ d) : x ∉ 𝔭 := fun e => by
    have : (d : 𝓞 Qbar ⧸ 𝔭) = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (𝔭.mem_of_dvd hx e)
    simp [this] at h₁
  obtain ⟨σ, hσ⟩ := Arithmetic.exists_frobenius_at hp mp
  refine ⟨p, not_lt.1 fun l => no (((Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos l.le)).mul_right _).trans hd) mp, hp, σ, ha σ ?_,
    𝔭, inferInstance, mp, hσ⟩
  suffices σ • j a = j a from congrArg Subtype.val this
  by_contra ne
  refine no (((Finset.dvd_prod_of_mem (· - j a) (Finset.mem_erase.2 ⟨ne, by simp⟩)).mul_left _).trans hd) (Ideal.Quotient.eq.1 ?_)
  have h₂ := congrArg (· ^ p) h₁
  have fix (n : ℤ) : (n : 𝓞 Qbar ⧸ 𝔭) ^ p = n := by
    simpa [show σ • (n : 𝓞 Qbar) = n from map_intCast (MulSemiringAction.toRingHom _ _ σ) n] using (Ideal.Quotient.eq.2 (hσ n)).symm
  simp only [mul_pow, fix, one_pow, show (m : 𝓞 Qbar ⧸ 𝔭) ^ p = m from mod_cast fix m] at h₂
  rw [Ideal.Quotient.eq.2 (hσ _), map_pow]
  linear_combination f (j a) * h₂ - f (j a) ^ p * h₁

end GaussianFoundations.Motives.Example
end
end

-- SlidingFunctions/EllipticCurves/Points.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField WeierstrassCurve Affine Motives Motives.Example

variable {R K k : Type*} [CommRing R] [Field K] [Field k] [DecidableEq K]

theorem exists_change {W W' : Affine K} [W.IsElliptic] (c : VariableChange K) (e : W' = c • W) : ∃ φ : W'.Point →+ W.Point,
    ∀ x y h, ∃ h', φ (.some x y h) = .some (c.u ^ 2 * x + c.r) (c.u ^ 3 * y + c.s * c.u ^ 2 * x + c.t) h' := by
  obtain ⟨u, r, s, t⟩ := c
  have a₁ : W.a₁ = u * W'.a₁ - 2 * s := by simp [e, variableChange_def]
  have a₂ : W.a₂ = u ^ 2 * W'.a₂ + s * W.a₁ - 3 * r + s ^ 2 := by simp [e, variableChange_def]; ring
  have a₃ : W.a₃ = u ^ 3 * W'.a₃ - r * W.a₁ - 2 * t := by simp [e, variableChange_def]; ring
  have a₄ : W.a₄ = u ^ 4 * W'.a₄ + s * W.a₃ - 2 * r * W.a₂ + (t + r * s) * W.a₁ - 3 * r ^ 2 + 2 * s * t := by simp [e, variableChange_def]; ring
  have a₆ : W.a₆ = u ^ 6 * W'.a₆ - r * W.a₄ - r ^ 2 * W.a₂ - r ^ 3 + t * W.a₃ + t ^ 2 + r * t * W.a₁ := by simp [e, variableChange_def]; ring
  clear e
  dsimp only
  generalize (u : K) = u at *
  have on {x y} (h : W'.Nonsingular x y) : W.Nonsingular (u ^ 2 * x + r) (u ^ 3 * y + s * u ^ 2 * x + t) := by
    rw [← equation_iff_nonsingular, equation_iff, a₆, a₄, a₃, a₂, a₁]
    linear_combination u ^ 6 * (equation_iff ..).1 h.1
  let φ : W'.Point → W.Point := fun | .zero => 0 | .some _ _ h => .some _ _ (on h)
  refine ⟨.mk' φ ?_, fun _ _ h => ⟨on h, rfl⟩⟩
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) <;> try rfl
  change _ = Point.some _ _ (on h₁) + .some _ _ (on h₂)
  by_cases h : x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂
  · rw [Point.add_of_Y_eq h.1 h.2, Point.add_of_Y_eq (by rw [h.1]) (by rw [h.1, h.2, negY, negY, a₃, a₁]; ring)]
  have hs := (isSlope_iff h₁ h₂).2 ⟨h, rfl⟩
  obtain ⟨g, gL⟩ := (isSlope_iff (L := u * W'.slope x₁ x₂ y₁ y₂ + s) (on h₁) (on h₂)).1 ⟨by linear_combination u ^ 3 * hs.1, by
    have := hs.2
    rw [negY] at this
    rw [negY, a₄, a₃, a₂, a₁]
    linear_combination u ^ 4 * this + u ^ 3 * s * hs.1⟩
  rw [Point.add_some h, Point.add_some g]
  simp only [φ, Point.some.injEq, gL, addY, negAddY, addX, negY, a₃, a₂, a₁]
  constructor <;> ring

theorem torsion_integral {i : R →+* K} {f : R →+* k} (H : IsPlace i f) (W : Affine R) {E : Affine K} (e : W.map i = E) {x y h} {n : ℕ}
    (hn : (n : k) ≠ 0) (z : n • (.some x y h : E.Point) = 0) : x ∈ Set.range i := by
  subst e
  by_contra hx
  obtain ⟨t, ht, ft⟩ := H.total x hx
  have t0 := right_ne_zero_of_mul_eq_one ht
  have one : (Point.some x y h).xRep 1 = i t * (Point.some x y h).xRep 0 := by simp [← ht, mul_comm]
  generalize Point.some x y h = P at z one
  have (n : ℕ) : ∃ c, f c = n ^ 2 ∧ (n • P).xRep 1 = i t * i c * (n • P).xRep 0 := by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simpa using one⟩
    | more n hb hc =>
      obtain ⟨b, fb, hb⟩ := hb
      obtain ⟨c, fc, hc⟩ := hc
      have ne {Q : (W.map i).Point} {a} (h : Q.xRep 1 = a * Q.xRep 0) : Q.xRep 0 ≠ 0 := by have := xRep_ne Q; grind
      have n₁ := ne hc
      have n₂ := ne one
      obtain ⟨g, g0, hA, hB, -⟩ := sum_and_difference ((n + 1) • P) P (s := 1) (m := i t + i t * i c) (w := i t * i t * i c)
        (inv_ne_zero n₁) (inv_ne_zero n₂) (by field_simp) (by rw [one, hc]; field_simp) (by rw [one, hc]; field_simp)
      rw [← succ_nsmul, show (n + 1) • P - P = n • P by module] at hA hB
      let A := 1 - t * (t * c * (W.b₄ + W.b₆ * (t + t * c) + W.b₈ * (t * t * c)))
      let B := 2 * (1 + c) + t * (c * (W.b₂ + W.b₄ * (t + t * c) + W.b₆ * (t * t * c)))
      have fA : f A = 1 := by simp [A, ft]
      have A0 : i A ≠ 0 := fun e => by simp [(map_eq_zero_iff i H.injective).1 e] at fA
      replace hA : i A = _ := .trans (by simp [A]; ring) hA
      replace hB : i t * i B = _ := .trans (by simp [B, map_ofNat]; ring) hB
      obtain ⟨d, hd⟩ := H.of_linear (div_mul_cancel₀ (i B) A0) (by simp [fA])
      rw [eq_div_iff A0] at hd
      have fd : f d = 2 * (1 + f c) := by simpa [fA, B, ft, map_ofNat] using congrArg f (H.injective ((map_mul ..).trans hd))
      refine ⟨d - b, by rw [map_sub, fd, fc, fb]; push_cast; ring, mul_left_cancel₀ (mul_ne_zero g0 (ne hb)) ?_⟩
      rw [← hd, hA, hb] at hB
      rw [map_sub]
      linear_combination -hB
  obtain ⟨c, fc, hc⟩ := this n
  obtain rfl : c = 0 := by simpa [z, t0, map_eq_zero_iff i H.injective] using hc
  exact pow_ne_zero 2 hn (by rw [← fc, map_zero])

theorem exists_place {p : ℕ} (𝔭 : Ideal (𝓞 Qbar)) [𝔭.IsPrime] (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔭) :
    ∃ (R k : Type) (_ : CommRing R) (_ : Field k) (_ : IsAlgClosed k) (i : R →+* Qbar) (f : R →+* k) (j : 𝓞 Qbar →+* R),
    IsPlace i f ∧ (∀ x, i (j x) = x) ∧ (∀ x, f (j x) = 0 ↔ x ∈ 𝔭) ∧
    ∀ (σ : GalQ) (n : ℕ), (∀ x, σ • x - x ^ n ∈ 𝔭) → ∀ a, ∃ b, σ (i a) = i b ∧ f a ^ n = f b := by
  let R := Localization.AtPrime 𝔭
  let j := algebraMap (𝓞 Qbar) R
  have ne (d : 𝔭.primeCompl) : (d.1 : Qbar) ≠ 0 := fun e => d.2 (by simp_all)
  obtain ⟨i, hi⟩ : ∃ i : R →+* Qbar, ∀ x, i (j x) = x :=
    ⟨IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap _ Qbar) fun d => (ne d).isUnit, IsLocalization.lift_eq _⟩
  obtain ⟨k, _, _, f, hf⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (f : R →+* k), ∀ x, f (j x) = 0 ↔ x ∈ 𝔭 :=
    ⟨AlgebraicClosure 𝔭.ResidueField, inferInstance, inferInstance, (algebraMap 𝔭.ResidueField _).comp (IsLocalRing.residue R),
      fun x => (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero⟩
  have frac {x : Qbar} {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) (e : x * d = n) : ∃ a, i a = x ∧ a * j d = j n := by
    have := IsLocalization.mk'_spec R n (⟨d, hd⟩ : 𝔭.primeCompl)
    exact ⟨_, mul_right_cancel₀ (ne ⟨d, hd⟩) (by rw [e, ← hi, ← hi, ← map_mul]; exact congrArg i this), this⟩
  have H : IsPlace i f := by
    refine ⟨(injective_iff_map_eq_zero i).2 fun a e => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
      obtain rfl : n = 0 := by simpa [hi, e] using (congrArg i h).symm
      exact (IsLocalization.map_units R d).mul_left_eq_zero.1 (h.trans (map_zero j))
    have no {n d : 𝓞 Qbar} (hd : d ∉ 𝔭) : x * d ≠ n := fun e => hx ((frac hd e).imp fun _ => And.left)
    obtain ⟨n, d, hd, h⟩ := exists_fraction 𝔭 hp m x
    replace h := h.resolve_left (no hd)
    have x0 : x ≠ 0 := left_ne_zero_of_mul (h ▸ ne ⟨d, hd⟩)
    obtain ⟨a, ha, e⟩ := frac (x := x⁻¹) (n := n) hd (by rw [← h, inv_mul_cancel_left₀ x0])
    refine ⟨a, by rw [ha, mul_inv_cancel₀ x0], ?_⟩
    have := (hf n).2 (by_contra (no · h))
    rwa [← e, map_mul, mul_eq_zero_iff_right ((hf d).not.2 hd)] at this
  refine ⟨R, k, _, _, ‹_›, i, f, j, H, hi, hf, fun σ e hσ a => ?_⟩
  have fσ (x : 𝓞 Qbar) : f (j (σ • x)) = f (j x) ^ e := by simpa only [map_sub, map_pow, sub_eq_zero] using (hf _).2 (hσ x)
  obtain ⟨⟨n, d⟩, h : a * j d = j n⟩ := IsLocalization.surj 𝔭.primeCompl a
  have hd : f (j (σ • d.1)) ≠ 0 := fσ _ ▸ pow_ne_zero _ ((hf _).not.2 d.2)
  obtain ⟨b, hb, h'⟩ := frac (x := σ (i a)) (n := σ • n) ((hf _).not.1 hd) (by
    change σ (i a) * σ d.1 = σ n
    rw [← hi, ← hi, ← h, map_mul, map_mul])
  exact ⟨b, hb.symm, mul_right_cancel₀ hd (by rw [← map_mul f b, h', fσ, fσ, ← h, map_mul, mul_pow])⟩

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/Digits/Scrambling/ErdosTuranFejer.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BesselInequality
open MeasureTheory Metric Real
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] {H : ℕ} {η r w : ℝ}

def wave (t : UnitAddCircle) : ℂ := t.toCircle

theorem continuous_wave : Continuous wave := continuous_subtype_val.comp AddCircle.continuous_toCircle
@[simp] theorem norm_wave (t) : ‖wave t‖ = 1 := Circle.norm_coe _
@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]
theorem wave_add (s t) : wave (s + t) = wave s * wave t := by simp [wave, AddCircle.toCircle_add]

theorem wave_sub (s t) : wave (s - t) = wave s * starRingEnd ℂ (wave t) := by
  simp [sub_eq_add_neg, wave, AddCircle.toCircle_add, AddCircle.toCircle_neg, ← Circle.coe_inv_eq_conj]

theorem wave_sum (t : ι → UnitAddCircle) : wave (∑ i, t i) = ∏ i, wave (t i) := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction <;> simp [wave_add, *]

theorem norm_le_wave (t : UnitAddCircle) : 2 * ‖t‖ ≤ ‖wave t - 1‖ := by
  obtain ⟨t, rfl, b⟩ : ∃ d : ℝ, t = d ∧ |d| ≤ 1 / 2 := by
    obtain ⟨d, e⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨d - round d, by simp [e, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := round d)).2 (by simp)], abs_sub_round d⟩
  have e : wave t = Complex.exp (.I * (2 * (π * t) : ℝ)) := by simp [wave, AddCircle.toCircle_apply_mk]; ring_nf
  have s := mul_abs_le_abs_sin (x := π * t) (by grw [abs_mul, abs_of_pos pi_pos, b]; linarith)
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero]
  grw [QuotientAddGroup.norm_mk_le_norm]
  simp [abs_of_pos pi_pos, ← mul_assoc] at s ⊢; linarith [abs_nonneg t]

def dirichlet (H : ℕ) (t : UnitAddCircle) : ℂ := ∑ h : Fin H, wave (h.1 • t)

theorem continuous_dirichlet : Continuous (dirichlet H) := by unfold dirichlet; (have fRule := @continuous_wave; fun_prop)

theorem norm_dirichlet (H t) : ‖dirichlet H t‖ ≤ H := (norm_sum_le ..).trans (by simp)

theorem norm_dirichlet_mul (H t) : ‖dirichlet H t‖ * ‖t‖ ≤ 1 := by
  have e : dirichlet H t * (wave t - 1) = wave t ^ H - 1 := by
    rw [← geom_sum_mul, Finset.sum_range]; simp [dirichlet, wave, AddCircle.toCircle_nsmul]
  have : ‖dirichlet H t‖ * (2 * ‖t‖) ≤ 1 + 1 := by grw [norm_le_wave, ← norm_mul, e, norm_sub_le]; simp
  linarith

theorem sq_sum {φ : ι → Ω → UnitAddCircle} (m : ∀ a, Measurable (φ a)) (p : 0 ≤ η) (h : Pairwise fun a b => ‖∫ x, wave (φ a x - φ b x) ∂μ‖ ≤ η) :
    |∫ x, ‖∑ a, wave (φ a x)‖ ^ 2 ∂μ - Fintype.card ι| ≤ Fintype.card ι ^ 2 * η := by
  classical
  have i a b : Integrable (fun x => wave (φ a x - φ b x)) μ := .of_bound (by (have fRule := @continuous_wave; fun_prop)) 1 (by simp)
  have e : ((∫ x, ‖∑ a, wave (φ a x)‖ ^ 2 ∂μ - Fintype.card ι : ℝ) : ℂ) = ∑ a, ∑ b, (∫ x, wave (φ a x - φ b x) ∂μ - if a = b then 1 else 0) := by
    simp only [Finset.sum_sub_distrib, ← integral_finsetSum _ fun b _ => i _ b]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i a b, Complex.ofReal_sub, ← integral_complex_ofReal]
    simp [← Complex.mul_conj', Finset.sum_mul_sum, wave_sub]
  rw [← norm_eq_abs, ← Complex.norm_real, e]
  refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le (n := fun _ => η) _ fun b _ => ?_).trans_eq (by simp; ring)
  by_cases q : a = b; exacts [by simpa [q], by simpa [q] using h q]

theorem integral_fejer (H) : ∫ t, ‖dirichlet H t‖ ^ 2 = H := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have := sq_sum (μ := volume) (φ := fun (h : Fin H) (t : UnitAddCircle) => h.1 • t) (by fun_prop) le_rfl fun a b n => by
    have n : (a - b : ℤ) ≠ 0 := by omega
    have := integral_eq_zero_of_add_right_eq_neg (μ := volume) (fourier_add_half_inv_index n one_pos)
    simpa [wave, -fourier_coe_apply', sub_smul] using this
  simpa [dirichlet, sub_eq_zero] using this

theorem le_integral_fejer (p : 0 < w) {t c : UnitAddCircle} (d : dist t c ≤ r) :
    H - w⁻¹ ^ 2 ≤ ∫ s in closedBall c (r + w), ‖dirichlet H (t - s)‖ ^ 2 := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have e := integral_add_compl (μ := volume) (f := fun s => ‖dirichlet H (t - s)‖ ^ 2) (measurableSet_closedBall (x := c) (ε := r + w))
    (Continuous.integrable_of_hasCompactSupport (by (have fRule := @continuous_dirichlet; fun_prop)) (.of_compactSpace _))
  rw [integral_sub_left_eq_self (fun s => ‖dirichlet H s‖ ^ 2) volume, integral_fejer] at e
  have b := norm_setIntegral_le_of_norm_le_const (f := fun s => ‖dirichlet H (t - s)‖ ^ 2) (C := w⁻¹ ^ 2)
    (measure_lt_top volume (closedBall c (r + w))ᶜ) fun s m => by
      have : w ≤ ‖t - s‖ := by simp at m; linarith [dist_triangle_left s c t, dist_eq_norm t s]
      rw [norm_pow, norm_norm]; gcongr
      rw [← one_div, le_div_iff₀ p]; grw [this, norm_dirichlet_mul]
  grw [measureReal_le_one, ← le_norm_self] at b; linarith

theorem cube_le {φ : ι → Ω → UnitAddCircle} (m : ∀ i, Measurable (φ i)) (p : 0 ≤ η) (r0 : 0 ≤ r) (w0 : 0 < w) (l : w⁻¹ ^ 2 ≤ H)
    (small : ∀ h : ι → ℤ, h ≠ 0 → (∀ i, |h i| ≤ H) → ‖∫ x, wave (∑ i, h i • φ i x) ∂μ‖ ≤ η) (c : ι → UnitAddCircle) :
    (H - w⁻¹ ^ 2) ^ Fintype.card ι * μ.real {x | ∀ i, dist (φ i x) (c i) ≤ r} ≤
      (2 * (r + w)) ^ Fintype.card ι * (H ^ Fintype.card ι * (1 + H ^ Fintype.card ι * η)) := by
  classical
  let ν := Measure.pi fun i => volume.restrict (closedBall (c i) (r + w))
  let G x (s : ι → UnitAddCircle) := ∏ i, ‖dirichlet H (φ i x - s i)‖ ^ 2
  have int : Integrable (Function.uncurry G) (μ.prod ν) := .of_bound (Measurable.aestronglyMeasurable (by unfold Function.uncurry G; (have fRule := @continuous_dirichlet; fun_prop)))
    (∏ _ : ι, (H : ℝ) ^ 2) (.of_forall fun x => by simp only [Function.uncurry, G, norm_prod, norm_pow, norm_norm]; gcongr; apply norm_dirichlet)
  have up s : ∫ x, G x s ∂μ ≤ H ^ Fintype.card ι * (1 + H ^ Fintype.card ι * η) := by
    have := le_of_abs_le <| sq_sum (μ := μ) (φ := fun (h : ι → Fin H) x => ∑ i, (h i).1 • (φ i x - s i)) (by fun_prop) p fun a b n => by
      have e x : ∑ i, (a i).1 • (φ i x - s i) - ∑ i, (b i).1 • (φ i x - s i) = ∑ i, (a i - b i : ℤ) • φ i x - ∑ i, (a i - b i : ℤ) • s i := by
        simp [sub_smul, smul_sub]; abel
      simp only [e]
      simpa [wave_sub, integral_mul_const] using small (fun i => a i - b i) (by simpa [funext_iff, sub_eq_zero, Fin.val_inj] using n)
        fun i => abs_le.2 (by omega)
    simp only [G, Finset.prod_pow, ← norm_prod, dirichlet, Fintype.prod_sum, ← wave_sum]
    simp at this; linarith
  calc _ ≤ (H - w⁻¹ ^ 2) ^ Fintype.card ι * μ.real {x | (H - w⁻¹ ^ 2) ^ Fintype.card ι ≤ ∫ s, G x s ∂ν} :=
        mul_le_mul_of_nonneg_left (measureReal_mono fun x h => by
          rw [Set.mem_ofPred_eq, integral_fintype_prod_eq_prod fun i s => ‖dirichlet H (φ i x - s)‖ ^ 2, ← Finset.card_univ, ← Finset.prod_const]
          gcongr with i; exact le_integral_fejer w0 (h i)) (pow_nonneg (sub_nonneg.2 l) _)
    _ ≤ ∫ x, ∫ s, G x s ∂ν ∂μ := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => by dsimp [G]; positivity) int.integral_prod_left _
    _ ≤ ∫ _, (H : ℝ) ^ Fintype.card ι * (1 + H ^ Fintype.card ι * η) ∂ν :=
      (integral_integral_swap int).trans_le (integral_mono int.integral_prod_right (integrable_const _) up)
    _ ≤ _ := by
      rw [integral_const, smul_eq_mul]; gcongr
      simp only [ν, Measure.real, Measure.pi_univ, Measure.restrict_apply_univ, AddCircle.volume_closedBall, Finset.prod_const, ENNReal.toReal_pow]
      rw [ENNReal.toReal_ofReal (by positivity), Finset.card_univ]; gcongr; simp

theorem one_add_pow_le {θ : ℝ} (p : 0 ≤ θ) (l : θ ≤ 1) (k : ℕ) : (1 + θ) ^ k ≤ 1 + (2 ^ k - 1) * θ := by
  induction k with
  | zero => simp
  | succ k ih => grw [pow_succ, ih, pow_succ]; nlinarith [mul_nonneg (sub_nonneg.2 (one_le_pow₀ (n := k) (one_le_two (α := ℝ)))) p]

variable (ι) in
theorem erdos_turan : ∃ A : ℕ, ∀ Q : ℕ, 2 ≤ Q → ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : ι → Ω → UnitAddCircle),
    (∀ i, Measurable (φ i)) → (∀ h : ι → ℤ, h ≠ 0 → (∀ i, |h i| ≤ Q ^ A) → ‖∫ x, wave (∑ i, h i • φ i x) ∂μ‖ ≤ ((Q : ℝ) ^ A)⁻¹) →
      ∀ c : ι → UnitAddCircle, μ.real {x | ∀ i, dist (φ i x) (c i) ≤ (2 * Q : ℝ)⁻¹} ≤ (1 + (Q : ℝ)⁻¹) / Q ^ Fintype.card ι := by
  set d := Fintype.card ι with hd
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * d + 2 := ⟨_, rfl⟩
  refine ⟨5 + a * 3 + (a + (5 + a * 3) * d), fun Q two Ω _ μ _ φ m small c => ?_⟩
  have two' : (2 : ℝ) ≤ Q := mod_cast two
  let θ := ((Q : ℝ) ^ a)⁻¹
  have p : 0 < θ := by positivity
  have o : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  let H := Q ^ (5 + a * 3)
  have H0 : (0 : ℝ) < H := by positivity
  have w : (θ / (2 * Q))⁻¹ ^ 2 ≤ H * θ / 2 := calc
    _ = 2 ^ 3 * Q ^ 2 / θ ^ 2 / 2 := by field_simp
    _ ≤ Q ^ 3 * Q ^ 2 / θ ^ 2 / 2 := by gcongr
    _ = _ := by simp [H, θ, pow_add, pow_mul, field]
  have l : H / (1 + θ) ≤ H - (θ / (2 * Q))⁻¹ ^ 2 := by grw [w, div_le_iff₀ (by positivity)]; nlinarith [mul_pos H0 p]
  have b := cube_le (μ := μ) (H := H) (η := θ / H ^ d) (r := (2 * Q : ℝ)⁻¹) (w := θ / (2 * Q)) m (by positivity) (by positivity) (by positivity)
    (by nlinarith) (fun h n b => (small h n fun i => (b i).trans (by simp only [H]; push_cast; exact pow_le_pow_right₀ (by omega) (by omega))).trans (by
      simp only [H, θ, div_eq_mul_inv, ← mul_inv, Nat.cast_pow, ← pow_mul, ← pow_add]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))) c
  rw [← hd, mul_div_cancel₀ _ (by positivity)] at b
  grw [← l, ← le_div_iff₀' (by positivity)] at b
  refine b.trans (le_trans (b := (1 + θ) ^ (2 * d + 1) / Q ^ d) (le_of_eq ?_) ?_)
  · rw [show 2 * ((2 * Q : ℝ)⁻¹ + θ / (2 * Q)) = (1 + θ) / Q by field_simp, div_pow, div_pow, pow_succ, pow_mul']; field_simp
  · grw [one_add_pow_le p.le o, sub_le_self _ zero_le_one, pow_le_pow_left₀ two_pos.le two']
    apply le_of_eq; simp only [θ, ha]; field_simp; ring

end GaussianFoundations.SlidingFunctions.BesselInequality
end
end

-- SlidingFunctions/EllipticCurves/MatrixSymmetricPowers.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial Finset
open Matrix hiding mul_inv_rev

variable {K L : Type*} [Field K] [Field L] {n : ℕ} {A B : Matrix (Fin 2) (Fin 2) K}

def sym (n : ℕ) (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  .of fun i j => ((C (A 0 0) + C (A 0 1) * X) ^ (n - i) * (C (A 1 0) + C (A 1 1) * X) ^ i.1).coeff j

theorem sym_map (f : K →+* L) : (sym n A).map f = sym n (A.map f) := by
  ext i j; simp [sym, ← coeff_map]

theorem continuous_sym [TopologicalSpace K] [IsTopologicalRing K] : Continuous (sym (K := K) n) := by
  let S : Submonoid (Matrix (Fin 2) (Fin 2) K → K[X]) := ⟨⟨{P | ∀ j, Continuous fun A => (P A).coeff j}, fun h h' j => by
    simp only [Pi.mul_apply, coeff_mul]; exact continuous_finsetSum _ fun _ _ => (h _).mul (h' _)⟩, fun j => continuous_const (y := (1 : K[X]).coeff j)⟩
  have l (i : Fin 2) : (fun A : Matrix _ _ K => C (A i 0) + C (A i 1) * X) ∈ S := fun j => by
    simp only [coeff_add, coeff_C_mul, coeff_C]; split_ifs <;> fun_prop
  exact continuous_matrix fun i j => mul_mem (pow_mem (l 0) (n - i)) (pow_mem (l 1) i) j

def monomials (n : ℕ) (v : Fin 2 → K) (i : Fin (n + 1)) : K := v 0 ^ (n - i) * v 1 ^ i.1

theorem sym_last (i) : sym n A i (.last n) = A 0 1 ^ (n - i) * A 1 1 ^ i.1 := by
  have d (a b : K) : (C a + C b * X).natDegree ≤ 1 := by compute_degree
  have := coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le (n - i) (d (A 0 0) (A 0 1))) (natDegree_pow_le_of_le i (d (A 1 0) (A 1 1)))
  rw [coeff_pow_of_natDegree_le (d ..), coeff_pow_of_natDegree_le (d ..)] at this
  simpa [sym, Nat.sub_add_cancel i.is_le] using this

theorem sym_first (i) : sym n A i 0 = A 0 0 ^ (n - i) * A 1 0 ^ i.1 := by simp [sym, coeff_zero_eq_eval_zero]

theorem sym_top (j) : sym n A 0 j = n.choose j * A 0 0 ^ (n - j) * A 0 1 ^ j.1 := by
  have := comp_C_mul_X_coeff (p := (X + C (A 0 0)) ^ n) (r := A 0 1) (n := j)
  rw [coeff_X_add_C_pow, mul_comm (A 0 0 ^ _)] at this
  simpa [sym, add_comm] using this

theorem sym_monomials (v) : sym n A *ᵥ monomials n v = monomials n (A *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, monomials, Fin.sum_univ_two]
  have p (x : K) : x ^ n = x ^ (n - i) * x ^ i.1 := (pow_sub_mul_pow _ i.is_le).symm
  by_cases h : v 0 = 0
  · rw [Fin.sum_univ_castSucc, sum_eq_zero fun j _ => by simp [h, Nat.sub_eq_zero_iff_le], sym_last]
    simp [h, p (v 1)]; ring
  obtain ⟨t, e⟩ := (Ne.isUnit h).dvd (a := v 1)
  have := eval_eq_sum_range' (p := (C (A 0 0) + C (A 0 1) * X) ^ (n - i) * (C (A 1 0) + C (A 1 1) * X) ^ i.1) (n := n + 1)
    (Nat.lt_succ_of_le (by compute_degree; omega)) t
  trans v 0 ^ n * ((A 0 0 + A 0 1 * t) ^ (n - i) * (A 1 0 + A 1 1 * t) ^ i.1)
  · simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X] at this
    rw [this, sum_range, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [e, ← pow_sub_mul_pow (v 0) j.is_le, sym, of_apply]; ring
  · rw [p, mul_mul_mul_comm, ← mul_pow, ← mul_pow, e]; ring

theorem ext_monomials [CharZero K] {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h : ∀ v, M *ᵥ monomials n v = N *ᵥ monomials n v) : M = N := by
  refine funext fun i => sub_eq_zero.1 <| eq_zero_of_forall_index_sum_mul_pow_eq_zero (Nat.cast_injective.comp Fin.val_injective) fun j => ?_
  simpa [mulVec, dotProduct, monomials, sub_mul, sub_eq_zero] using congrFun (h ![1, j.1]) i

def symHom [CharZero K] (n : ℕ) : Matrix (Fin 2) (Fin 2) K →* Matrix (Fin (n + 1)) (Fin (n + 1)) K where
  toFun := sym n
  map_one' := ext_monomials (by simp [sym_monomials])
  map_mul' _ _ := ext_monomials (by simp only [← mulVec_mulVec, sym_monomials, implies_true])

theorem sym_of_upper (h : A 1 0 = 0) : (sym n A).BlockTriangular id ∧ ∀ i, sym n A i i = A 0 0 ^ (n - i) * A 1 1 ^ i.1 := by
  simp only [BlockTriangular, sym, of_apply, h, C_0, zero_add, mul_pow, ← mul_assoc, coeff_mul_X_pow']
  exact ⟨fun i j l => ite_eq_right (not_le.2 l), by simp [coeff_zero_eq_eval_zero]⟩

theorem coeff_top (a b : K) (n : ℕ) : ((C a + C b * X) ^ n : K[X]).coeff n = b ^ n := by
  have d : (C a + C b * X).natDegree ≤ 1 := by compute_degree
  simpa using coeff_pow_of_natDegree_le (m := n) d

theorem sym_of_lower (h : A 0 1 = 0) (i) : sym n A i i = A 0 0 ^ (n - i) * A 1 1 ^ i.1 := by
  simp only [sym, of_apply, h, C_0, zero_mul, add_zero, ← C_pow, coeff_C_mul, coeff_top]

theorem sym_diagonal (v : Fin 2 → K) : sym n (diagonal v) = diagonal (monomials n v) := by
  ext i j
  simp [sym, mul_pow, ← C_pow, -map_pow, diagonal_apply, monomials, Fin.val_inj, eq_comm]

theorem exists_upper {α β : K} (t : A.trace = α + β) (d : A.det = α * β) :
    ∃ (P : (Matrix (Fin 2) (Fin 2) K)ˣ) (b : K), (P⁻¹).1 * A * P = !![α, b; 0, β] := by
  suffices ∃ (P : Matrix (Fin 2) (Fin 2) K) (b : K), P.det ≠ 0 ∧ A * P = P * !![α, b; 0, β] by
    obtain ⟨P, b, h, e⟩ := this
    obtain ⟨P, rfl⟩ := P.isUnit_iff_isUnit_det.2 h.isUnit
    exact ⟨P, b, by rw [mul_assoc, e, Units.inv_mul_cancel_left]⟩
  rw [trace_fin_two] at t
  rw [det_fin_two] at d
  rw [A.eta_fin_two]
  by_cases c : A 1 0 = 0
  · by_cases a : A 0 0 = α
    · exact ⟨1, A 0 1, by simp, by simp; grind⟩
    · exact ⟨!![A 0 1, 1; α - A 0 0, 0], 0, by simp; grind, by simp; grind⟩
  · exact ⟨!![α - A 1 1, 1; A 1 0, 0], 1, by simpa, by simp; grind⟩

theorem exists_diagonal {α β : K} (t : A.trace = α + β) (d : A.det = α * β) (ne : α ≠ β) :
    ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ, (P⁻¹).1 * A * P = diagonal ![α, β] := by
  obtain ⟨P, b, e⟩ := exists_upper t d
  obtain ⟨c, rfl⟩ := (sub_ne_zero.2 ne).isUnit.dvd (a := b)
  let Q : (Matrix (Fin 2) (Fin 2) K)ˣ := ⟨!![1, -c; 0, 1], !![1, c; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
  refine ⟨P * Q, Eq.trans (b := (Q⁻¹).1 * ((P⁻¹).1 * A * P) * Q) (by simp only [mul_inv_rev, Units.val_mul, mul_assoc]) ?_⟩
  rw [e, diagonal_vec2]
  simp [Q]; ring

theorem charpoly_sym [CharZero K] {α β : K} (t : A.trace = α + β) (d : A.det = α * β) :
    (sym n A).charpoly = ∏ i : Fin (n + 1), (X - C (α ^ (n - i) * β ^ i.1)) := by
  obtain ⟨P, b, e⟩ := exists_upper t d
  obtain ⟨u, v⟩ := sym_of_upper (n := n) (A := !![α, b; 0, β]) rfl
  have := charpoly_of_isUpperTriangular _ u
  simp only [v] at this
  refine .trans ?_ this
  change (symHom n A).charpoly = (symHom n _).charpoly
  rw [← e, map_mul, charpoly_mul_comm, ← map_mul, Units.mul_inv_cancel_left]

theorem trace_sym [CharZero K] {α β : K} (t : A.trace = α + β) (d : A.det = α * β) : (sym n A).trace = ∑ i : Fin (n + 1), α ^ (n - i) * β ^ i.1 := by
  rw [trace_eq_neg_charpoly_nextCoeff, charpoly_sym t d, prod_X_sub_C_nextCoeff, neg_neg]

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/EllipticCurves/Invariants.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial Matrix Finset

variable {G : Type*} [Group G]

def HasMult (T ψ : G → ℂ) (m : ℂ) : Prop := ∃ I : (G → ℂ) →ₗ[ℂ] ℂ, I ψ = 1 ∧ ∀ σ, I (fun g => T (g * σ)) = m * ψ σ

theorem HasMult.entry {ι : Type} [Fintype ι] [DecidableEq ι] {π : G →* Matrix ι ι ℂ} {ψ : G →* ℂ} {m} (h : HasMult (fun σ => (π σ).trace) ψ m)
    {g v i} (e : π g = diagonal v) (inj : v.Injective) (hi : ψ g = v i) :
    ((∀ σ, π σ i i = ψ σ) → m = 1) ∧ (m ≠ 0 → (∀ σ, π σ i i = ψ σ) ∧ ∀ j ≠ i, ∀ σ τ, π σ i j * π τ j i = 0) := by
  obtain ⟨I, one, h⟩ := h
  let P : Matrix ι ι ℂ := .of fun a b => I fun σ => π σ a b
  let 𝓐 := Algebra.adjoin ℂ (MonoidHom.mrange (π.prod ψ) : Set (Matrix ι ι ℂ × ℂ))
  have mem (σ) : (π σ, ψ σ) ∈ 𝓐 := Algebra.subset_adjoin ⟨σ, rfl⟩
  have key {x} (hx : x ∈ 𝓐) : (P * x.1).trace = m * x.2 := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => simp [mul_add, a, b]
    | smul c x _ a => simp [a, mul_left_comm]
    | mem x hx =>
      obtain ⟨σ, rfl⟩ := hx
      refine .trans ?_ (h σ)
      rw [show (fun g => (π (g * σ)).trace) = ∑ a, ∑ b, π σ b a • fun g => π g a b by ext; simp [trace, Matrix.mul_apply, mul_comm]]
      simp [trace, Matrix.mul_apply, P, mul_comm]
  have proj (j) : (single j j 1, if j = i then 1 else 0) ∈ 𝓐 := by
    have l (a) : (Lagrange.basis univ v j).eval (v a) = if j = a then 1 else 0 := by
      split_ifs with h
      exacts [h ▸ Lagrange.eval_basis_self inj.injOn (mem_univ _), Lagrange.eval_basis_of_ne h (mem_univ _)]
    suffices (single j j 1, if j = i then 1 else 0) = aeval (π g, ψ g) (Lagrange.basis univ v j) from
      this ▸ Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem g)) (aeval_mem_adjoin_singleton ℂ _)
    rw [aeval_prod_apply, e, hi, coe_aeval_eq_eval, l, Prod.mk_left_inj]
    refine .trans ?_ (aeval_algHom_apply (diagonalAlgHom ℂ) v _).symm
    rw [← diagonal_single]
    exact congrArg diagonal (funext fun a => by simp [l, Pi.single_apply, eq_comm])
  have mid : P i i = m := by simpa [trace_mul_single] using key (proj i)
  refine ⟨fun e => by simpa [P, e, one] using mid.symm, fun m0 => ⟨fun σ => ?_, fun j ne σ τ => ?_⟩⟩
  · simpa [trace_mul_single, mid, m0] using key (mul_mem (mul_mem (proj i) (mem σ)) (proj i))
  · simpa [trace_mul_single, mid, m0, ne] using key (mul_mem (mul_mem (mul_mem (mul_mem (proj i) (mem σ)) (proj j)) (mem τ)) (proj i))

def Linked {K : Type*} [CommRing K] (A B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  (A.trace ^ 2 - 4 * A.det) * (B.trace ^ 2 - 4 * B.det) = (2 * (A * B).trace - A.trace * B.trace) ^ 2

variable (ρ : G →* Matrix (Fin 2) (Fin 2) ℂ)

theorem shapes : ((∃ σ, ρ σ 0 0 * ρ σ 1 0 ≠ 0) ∧ ∃ σ, ρ σ 0 0 * ρ σ 0 1 ≠ 0) ∨ ((∀ σ, ρ σ 1 0 = 0) ∨ ∀ σ, ρ σ 0 1 = 0) ∨
    (∃ σ, ρ σ 0 0 = 0 ∧ ρ σ 1 1 = 0) ∧ ∀ σ, ρ σ 1 0 = 0 ∧ ρ σ 0 1 = 0 ∨ ρ σ 0 0 = 0 ∧ ρ σ 1 1 = 0 := by
  have det (σ) := ((Group.isUnit σ).map (detMonoidHom.comp ρ)).ne_zero
  simp only [MonoidHom.comp_apply, coe_detMonoidHom, det_fin_two] at det
  refine or_iff_not_imp_left.2 fun h => or_iff_not_imp_left.2 fun t => ?_
  obtain ⟨⟨s, hs⟩, t, ht⟩ : (∃ s, ρ s 1 0 ≠ 0) ∧ ∃ s, ρ s 0 1 ≠ 0 := by simpa using t
  suffices ∀ σ, ρ σ 1 0 = 0 ∧ ρ σ 0 1 = 0 ∨ ρ σ 0 0 = 0 ∧ ρ σ 1 1 = 0 from ⟨⟨s, (this s).resolve_left fun h => hs h.1⟩, this⟩
  intro σ
  have := det σ
  simp only [not_and_or, not_exists, not_not] at h
  rcases h with h | h
  · have := And.intro (h (σ * s)) (And.intro (h σ) (h s))
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two] at this
    clear h det; grind
  · have := And.intro (h (t * σ)) (And.intro (h σ) (h t))
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two] at this
    clear h det; grind

structure HasPeriod (d : ℕ) : Prop where
  mult {n m} : HasMult (fun σ => (sym (2 * n) (ρ σ)).trace) (fun σ => (ρ σ).det ^ n) m → m = if d ∣ n then 1 else 0
  linked {σ τ} : d ≠ 0 → (ρ σ).trace ≠ 0 → (ρ τ).trace ≠ 0 → Linked (ρ σ) (ρ τ)

variable {ρ} {g : G} {α β : ℂ}

theorem period_of_diagonal (e : ρ g = diagonal ![α, β]) (ne : ∀ j > 0, α ^ j ≠ β ^ j) : ∃ d ≤ 2, HasPeriod ρ d := by
  have det (σ) : (ρ σ).det ≠ 0 := ((Group.isUnit σ).map (detMonoidHom.comp ρ)).ne_zero
  obtain ⟨a0, b0⟩ : α ≠ 0 ∧ β ≠ 0 := by simpa [e] using det g
  let i (n : ℕ) : Fin (2 * n + 1) := ⟨n, by omega⟩
  have sub (n) : 2 * n - n = n := by omega
  have inj (n) : (monomials n ![α, β]).Injective := .of_lt_imp_ne fun a b l h => by
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (show a.1 ≤ b from l.le)
    change α ^ (n - a) * β ^ a.1 = α ^ (n - b) * β ^ b.1 at h
    rw [show n - a = n - b + j by omega] at h
    exact ne j (by omega) (mul_left_cancel₀ (a := α ^ (n - b) * β ^ a.1) (by simp [a0, b0]) (by rw [e] at h ⊢; linear_combination h))
  have key {n m} (h : HasMult (fun σ => (sym (2 * n) (ρ σ)).trace) (fun σ => (ρ σ).det ^ n) m) :
      ((∀ σ, sym (2 * n) (ρ σ) (i n) (i n) = (ρ σ).det ^ n) → m = 1) ∧ (m ≠ 0 → (∀ σ, sym (2 * n) (ρ σ) (i n) (i n) = (ρ σ).det ^ n) ∧
        ∀ j ≠ i n, ∀ σ τ, sym (2 * n) (ρ σ) (i n) j * sym (2 * n) (ρ τ) j (i n) = 0) :=
    HasMult.entry (π := (symHom _).comp ρ) (ψ := detMonoidHom.comp ρ ^ n) h (g := g) ((congrArg _ e).trans (sym_diagonal _)) (inj _)
      (by simp [e, monomials, i, sub, mul_pow])
  have tri {σ} (n) (h : ρ σ 1 0 = 0 ∨ ρ σ 0 1 = 0) : sym (2 * n) (ρ σ) (i n) (i n) = (ρ σ).det ^ n := by
    rw [h.elim (fun h => (sym_of_upper h).2 (i n)) fun h => sym_of_lower h _]
    rcases h with h | h <;> simp [det_fin_two, h, i, sub, mul_pow]
  have anti {σ} (n) (h : ρ σ 0 0 = 0 ∧ ρ σ 1 1 = 0) : sym (2 * n) (ρ σ) (i n) (i n) = (-(ρ σ).det) ^ n := by
    simp only [sym, of_apply, i, sub, h.2, C_0, zero_mul, add_zero, ← C_pow, coeff_mul_C, coeff_top]
    simp [det_fin_two, h, mul_pow]
  have link {σ τ} (h : ρ σ 1 0 = 0 ∧ ρ τ 1 0 = 0 ∨ ρ σ 0 1 = 0 ∧ ρ τ 0 1 = 0) : Linked (ρ σ) (ρ τ) := by
    rcases h with h | h <;> simp [Linked, trace_fin_two, det_fin_two, Matrix.mul_apply, h] <;> ring
  rcases shapes ρ with ⟨⟨σ, hσ⟩, τ, hτ⟩ | t | ⟨⟨s, hs⟩, t⟩
  · refine ⟨0, by simp, fun {n m} h => ?_, by simp⟩
    split_ifs with z <;> rw [zero_dvd_iff] at z
    · subst z; exact (key h).1 (by simp [sym, i])
    by_contra m0
    have := ((key h).2 m0).2 0 (Fin.ne_of_val_ne (Ne.symm z)) σ τ
    rw [mul_ne_zero_iff] at hσ hτ
    simp [sym_first, sym_top, hσ, hτ, Nat.choose_eq_zero_iff, i] at this
    omega
  · exact ⟨1, by simp, fun h => by simpa using (key h).1 fun σ => tri _ (t.imp (· σ) (· σ)),
      fun _ _ _ => link (t.imp (fun h => ⟨h _, h _⟩) fun h => ⟨h _, h _⟩)⟩
  have diag {σ} (h : (ρ σ).trace ≠ 0) := ((t σ).resolve_right fun e => h (by simp [trace_fin_two, e])).1
  refine ⟨2, le_rfl, fun {n m} h => ?_, fun _ a b => link (.inl ⟨diag a, diag b⟩)⟩
  split_ifs with z <;> rw [← even_iff_two_dvd] at z
  · exact (key h).1 fun σ => (t σ).elim (fun h => tri n (.inl h.1)) fun h => (anti n h).trans (z.neg_pow _)
  by_contra m0
  have := ((key h).2 m0).1 s
  rw [anti n hs, (Nat.not_even_iff_odd.1 z).neg_pow, CharZero.neg_eq_self_iff] at this
  exact pow_ne_zero n (det s) this

theorem exists_period (t : (ρ g).trace = α + β) (d : (ρ g).det = α * β) (ne : ∀ j > 0, α ^ j ≠ β ^ j) : ∃ d ≤ 2, HasPeriod ρ d := by
  obtain ⟨P, e⟩ := exists_diagonal t d (by simpa using ne 1)
  let π : G →* Matrix (Fin 2) (Fin 2) ℂ := ⟨⟨fun σ => (P⁻¹).1 * ρ σ * P, by simp⟩, fun _ _ => by simp only [map_mul, mul_assoc, Units.mul_inv_cancel_left]⟩
  have tr (σ) : (π σ).trace = (ρ σ).trace := trace_units_conj' ..
  have det (σ) : (π σ).det = (ρ σ).det := det_units_conj' ..
  have s (n σ) : (sym n (π σ)).trace = (sym n (ρ σ)).trace := by
    change (symHom n ((P⁻¹).1 * ρ σ * P.1)).trace = (symHom n (ρ σ)).trace
    rw [map_mul, trace_mul_comm, ← map_mul, Units.mul_inv_cancel_left]
  obtain ⟨d, l, m, k⟩ := period_of_diagonal (ρ := π) e ne
  simp only [Linked, ← map_mul, tr, det, s] at m k
  exact ⟨d, l, m, by simpa only [Linked, ← map_mul] using @k⟩

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/Curves/RidgeFunctions.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open MeasureTheory Set Complex
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {X E : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {R c : ℝ} {k : X → ℝ}

theorem exp_eq_ridges (a : ℂ) {x : ℝ} (h : |x| ≤ R) :
    exp (a * x) = exp (a * ↑(-R)) + a * exp (a * ↑(-R)) * ↑(max (x - -R) 0) + ∫ s in Icc (-R) R, a ^ 2 * exp (a * s) * ↑(max (x - s) 0) := by
  obtain ⟨lo, hi⟩ := abs_le.1 h
  have d (s : ℝ) : HasDerivAt (fun s : ℝ => exp (a * s) * (a * (x - s) + 1)) (a ^ 2 * exp (a * s) * (x - s)) s := by
    have i := (hasDerivAt_id' s).ofReal_comp
    exact ((i.const_mul a).cexp.mul (((i.const_sub (x : ℂ)).const_mul a).add_const 1)).congr_deriv (by push_cast; ring)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc_right hi) fun s m => by simp [show x ≤ s by grind],
    setIntegral_congr_fun (g := fun s : ℝ => a ^ 2 * exp (a * s) * (x - s)) measurableSet_Icc fun s m => by simp [m.2], integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le lo, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (Continuous.intervalIntegrable (by fun_prop) ..),
    max_eq_left (sub_nonneg.2 lo)]
  push_cast; ring

theorem norm_integral_exp_mul_le {v : X → ℝ} (i : Integrable k μ) (m : Measurable v) (n : 0 ≤ R) (b : ∀ x, |v x| ≤ R) (one : |∫ x, k x ∂μ| ≤ c)
    (h : ∀ s ∈ Icc (-R) R, |∫ x, max (v x - s) 0 * k x ∂μ| ≤ c) (t : ℝ) : ‖∫ x, exp (t * I * v x) * k x ∂μ‖ ≤ (1 + |t| + 2 * R * t ^ 2) * c := by
  let F (x) (s : ℝ) : ℂ := (t * I) ^ 2 * exp (t * I * s) * ↑(max (v x - s) 0 * k x)
  have le (x) {s} (l : -R ≤ s) : ‖max (v x - s) 0‖ ≤ 2 * R := by have := b x; rw [Real.norm_eq_abs]; grind
  have j : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Icc (-R) R))) :=
    ((i.comp_fst _).bdd_mul (by fun_prop) ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)).mono fun x m => le x.1 m.1)).ofReal.bdd_mul
      (c := t ^ 2) (by fun_prop) (by simp [norm_exp])
  have i₁ := (i.ofReal (𝕜 := ℂ)).const_mul (exp (t * I * ↑(-R)))
  have i₂ := ((i.bdd_mul (by fun_prop) (.of_forall (le · le_rfl))).ofReal (𝕜 := ℂ)).const_mul (t * I * exp (t * I * ↑(-R)))
  have e x : exp (t * I * v x) * k x = exp (t * I * ↑(-R)) * k x + t * I * exp (t * I * ↑(-R)) * ↑(max (v x - -R) 0 * k x) + ∫ s in Icc (-R) R, F x s := by
    rw [exp_eq_ridges _ (b x)]; simp only [F, ofReal_mul, ← mul_assoc, integral_mul_const, add_mul]
  simp only [e]
  rw [integral_add (by exact i₁.add i₂) (by exact j.integral_prod_left), integral_add (by exact i₁) (by exact i₂), integral_integral_swap j]
  simp only [F, integral_const_mul, integral_complex_ofReal]
  grw [norm_add₃_le, norm_setIntegral_le_of_norm_le_const (s := Icc (-R) R) (C := t ^ 2 * c) (by simp) fun s m => by
    simpa [norm_exp] using mul_le_mul_of_nonneg_left (h s m) (sq_nonneg t)]
  have := mul_le_mul_of_nonneg_left (h (-R) (by simpa)) (abs_nonneg t)
  simp [norm_exp, n] at this ⊢; linarith

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ) in
theorem exists_le_of_ridges {f : E → ℝ} {u : X → E} (d : ContDiff ℝ ∞ f) (m : Measurable u) (p : 0 < R) (b : ∀ x, ‖u x‖ ≤ R) (c : ℝ) :
    ∃ C, ∀ k, Integrable k μ → |∫ x, k x ∂μ| ≤ c → (∀ y, ‖y‖ ≤ 1 → ∀ s ∈ Icc (-R) R, |∫ x, max (⟪y, u x⟫ - s) 0 * k x ∂μ| ≤ c) → |∫ x, f (u x) * k x ∂μ| ≤ C := by
  obtain ⟨g, e⟩ : ∃ g : SchwartzMap E ℂ, ∀ x, f (u x) = ∫ y, exp (↑(2 * Real.pi * ⟪y, u x⟫) * I) * g y := by
    let β : ContDiffBump (0 : E) := ⟨R, R + 1, p, lt_add_one R⟩
    let g := ((β.hasCompactSupport.mul_right (f' := f)).comp_left ofReal_zero).toSchwartzMap (ofRealCLM.contDiff.comp (β.contDiff.mul d))
    refine ⟨𝓕 g, fun x => .trans ?_ (Real.fourierInv_eq' _ _)⟩
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]; simp [g, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (b x))]
  have a : Integrable fun y : E => (1 + 2 * Real.pi * ‖y‖ + 2 * R * (2 * Real.pi * ‖y‖) ^ 2) * c * ‖g y‖ :=
    ((((g.integrable_pow_mul volume 0).add ((g.integrable_pow_mul volume 1).const_mul (2 * Real.pi))).add
      ((g.integrable_pow_mul volume 2).const_mul (2 * R * (2 * Real.pi) ^ 2))).const_mul c).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)
  refine ⟨∫ y : E, (1 + 2 * Real.pi * ‖y‖ + 2 * R * (2 * Real.pi * ‖y‖) ^ 2) * c * ‖g y‖, fun k i one h => ?_⟩
  have j : Integrable (Function.uncurry fun x y => exp (↑(2 * Real.pi * ⟪y, u x⟫) * I) * (k x * g y)) (μ.prod volume) :=
    (i.ofReal.mul_prod g.integrable).bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [norm_exp])
  rw [← Real.norm_eq_abs, ← norm_real, ← integral_complex_ofReal]
  simp only [ofReal_mul (f _), e, ← integral_mul_const (k _ : ℂ), mul_assoc (exp _), mul_comm (g _), integral_integral_swap j]
  refine norm_integral_le_of_norm_le a (.of_forall fun y => ?_)
  obtain ⟨w, l, e⟩ : ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ z, ⟪y, z⟫ = ‖y‖ * ⟪w, z⟫ := ⟨‖y‖⁻¹ • y, by by_cases z : y = 0 <;> simp [norm_smul, z, real_inner_smul_left]⟩
  have := norm_integral_exp_mul_le i (by fun_prop) p.le (fun x => (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) l).trans (b x))) one (h w l) (2 * Real.pi * ‖y‖)
  rw [abs_of_nonneg (by positivity)] at this
  simp only [← mul_assoc (exp _), integral_mul_const, norm_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ this) (norm_nonneg _)
  congr 2; ext x; rw [e]; push_cast; ring_nf

end GaussianFoundations.SlidingFunctions.Curves
end
end

