import Conjectures.Bsd.PortErStripZeroFree.L110
import Conjectures.Bsd.PortErStripZeroFree.L111
import Conjectures.Bsd.PortErStripZeroFree.L113
import Conjectures.Bsd.PortErStripZeroFree.L114

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/IntegerTraces/Shift.lean
section
namespace GaussianFoundations.SlidingFunctions.Traces
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (PrimePlace placesOver window placesOver_lt_le log_prime_pos prime_pos)
variable {L : Lin} [World L] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes}
  {Z : Flow} (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {β ε : ℝ}
  {p : Nat.Primes} {K : ℕ} {σ : GalQ}

theorem push_small [Traces.Inputs] (o : M.IsModuleOfSystem S) (h : SmallTraces S.ρ β) (e : 0 < ε) : ∃ η > 0, ∃ ξ, ∀ z, ξ ≤ Z.pos z → ∀ N > 0, ∀ n,
    N + M.slack ≤ n → ∀ u : Controls ℓ → ℕ, Finitary u → (∀ x, ℓ ^ N * (u x / ℓ ^ n) * exp (β * Z.pos z) ≤ η) →
      d2 (R.gate (push 0 n fun x => u x • (M.act (T.galois z) *ᵥ M.f)) • T.box c B N n 0 0 z) (T.box c B N n 0 0 z) ≤ ε := by
  obtain ⟨C, C0, most⟩ := most_small T h
  have t := B.top_pos
  have := c.C_pos
  obtain ⟨ε, rfl⟩ : ∃ ε', ε = 10 * B.top * ε' := ⟨ε / (10 * B.top), by field_simp⟩
  have e : 0 < ε := pos_of_mul_pos_right e (by positivity)
  obtain ⟨ξ, most⟩ := eventually_atTop.1 ((most 1).eventually_le_const (ENNReal.ofReal_pos.2 e))
  refine ⟨(ε / c.C) ^ (3 : ℝ) / (C * exp |β|), by positivity, ξ, fun z l N N0 n s u f small => ?_⟩
  have bad := most _ l
  rw [window_eq_restrict, Measure.restrict_apply' (measurableSet_prime fun p => log p ∈ Ico (Z.pos z) (Z.pos z + 1))] at bad
  replace bad := (measure_toMeasurable _).trans_le bad
  generalize hE : toMeasurable (weights D) _ = E at bad
  have mE : MeasurableSet E := hE ▸ measurableSet_toMeasurable ..
  have sub := (subset_toMeasurable ..).trans hE.subset
  have i := (T.integrable_total (B.confined T.galois) z).mul_const ε
  have i' := (integrableOn_const (C := 2 * B.top) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bad)).integrable_indicator mE
  refine (T.d2_aut_box_le c B N0 s .zero .zero _ 0 z).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => mul_nonneg (B.strength_nonneg ..) (d2_nonneg ..)) (i.fun_add i') (.of_forall fun ω => ?_)).trans ?_)
  swap
  · rw [integral_add i i', integral_mul_const, integral_indicator_const _ mE, smul_eq_mul, ← Frobenius.total, Measure.real]
    grw [T.total_strength_le B z, ENNReal.toReal_le_of_le_ofReal e.le bad]; linarith
  have k0 := B.strength_nonneg T.galois (T.θ ω * z⁻¹)
  dsimp only
  by_cases m : ω ∈ E
  · rw [indicator_of_mem m, mul_comm 2]
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul (B.strength_le ..) ?_ (d2_nonneg ..) t.le)
    refine (d2_triangle _ 0 _).trans ?_
    simpa [d2_comm 0, ← two_mul] using T.norm_natural_le c (M := M) N n 0 0 (T.θ ω * z⁻¹)
  rw [indicator_of_notMem m, add_zero]
  rcases k0.eq_or_lt with k0 | k0; · simp [← k0]
  have w := T.pos_θ_mul_inv z ω ▸ Frame.pos_mem k0.ne'
  obtain ⟨a, ea, la⟩ := not_not.1 fun n => m (sub ⟨n, by linarith [w.1], by linarith [w.2]⟩)
  have ea : M.form 0 (T.galois (T.θ ω * z⁻¹)) ⬝ᵥ M.act (T.galois z) *ᵥ M.f = a := PadicInt.ext <| by
    rw [PadicInt.coe_intCast, ← ea, ← o, dotProduct_mulVec, Coefs.form, vecMul_vecMul, ← map_mul, ← map_mul, inv_mul_cancel_right]; rfl
  have la : |(a : ℝ)| ≤ C * (exp |β| * exp (β * Z.pos z)) := by
    grw [la, rpow_def_of_pos (prime_pos _), ← exp_add]; gcongr
    nlinarith [le_abs_self β, abs_nonneg β, w.1, w.2]
  have F := f.map fun u => u • (M.act (T.galois z) *ᵥ M.f)
  have := hℓ.1.pos
  gcongr
  rw [T.push_natural c F]
  refine (c.d2_mark_le (ε := (ε / c.C) ^ (3 : ℝ) / ℓ ^ N) (M.ample N0 s ..) (f.of_factors fun _ _ e => by simp only [e, Pi.zero_apply])
    (f.of_factors fun _ _ _ => rfl) fun x => ?_).trans_eq ?_
  · rw [dist_self_add_left, dotProduct_smul, ea, map_nsmul, fracPow_intCast]
    have := (le_div_iff₀ (by positivity)).1 (small x)
    grw [norm_nsmul_le, QuotientAddGroup.norm_mk_le_norm, norm_div, norm_eq_abs, la, ← this, norm_of_nonneg (by positivity)]
    exact le_of_eq (by field_simp)
  · rw [mul_div_cancel₀ _ (by positivity), rpow_rpow_inv (by positivity) (by simp)]; field_simp

variable [Values T] [WeakBox T c B]

theorem exists_place (g : M.Good p) {E} (e : 0 < placesOver D p E) (l : 10 ≤ K) : ∀ᶠ N in atTop, ∀ j : ℕ, ∃ z ∈ unitBand Z (log ↑(K * N) ^ 4), ∃ v ∈ E, ∃ a,
    1 / 2 ≤ response v a (T.box c B N (K * N) 0 0 (z * T.θ (p, v) ^ j)) (T.natural c M N (K * N) 0 0 z⁻¹) := by
  obtain ⟨ε, e0, e1, e⟩ : ∃ ε > 0, ε ≤ 1 ∧ .ofReal ε < placesOver D p E := let ⟨ε, _, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
    ⟨ε, by simpa using a, by simpa using b.le.trans prob_le_one, b⟩
  obtain ⟨C, thin⟩ := Values.thin (T := T) 1
  have t : Tendsto (K * ·) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have t' := (tendsto_pow_atTop three_ne_zero).comp t
  filter_upwards [WeakBox.out (T := T) (c := c) (B := B) K (ε / 8) (by positivity), t'.eventually (thin.and (eventually_cast_ge (ε / 8)⁻¹)),
    t.eventually ((T.fine_main c B).and (M.eventually_slack.and (eventually_log_ge 3))), eventually_gt_atTop 0]
    with N box ⟨thin, big⟩ ⟨fine, s, far⟩ N0 j
  have l : 10 * N ≤ K * N := by gcongr
  replace box := box _ l (by simp)
  simp only [Function.comp, pow_one] at thin big
  generalize K * N = n at *
  replace thin := (thin _ _ (fine N N0 l 0 .zero (isPlain_zero n) _ le_rfl) 0 (log n ^ 4)
    (by rw [Nat.cast_pow, log_pow, show log n ^ 4 = (log n * log n) ^ 2 by ring]; gcongr; exact far) p (g.inertia_le_level n) j).trans
    (inv_le_of_inv_le₀ (by positivity) big)
  generalize ((((n ^ 3 : ℕ) : ℝ)) ^ C)⁻¹ = h at thin
  have m := T.marked_main c B N0 (s N l) .zero
  have m' := T.bddFlags_natural c N0 (s N l) .zero 0
  let F (z) := max (1 - pair (T.avg (T.main c B N n 0) 0 z) (T.natural c M N n 0 0 z⁻¹)) 0
  let G (z v) := rampDist v (D.thick h (Z.pos z - 0) (p, v)) (T.avg (T.main c B N n 0) 0 z) (T.avg (T.main c B N n 0) 0 (z * T.θ (p, v) ^ j))
  have f : BddReal F := ((BddReal.const 1).sub ((T.bddFlags_avg m (measurable_const (a := (0:ℝ))) measurable_id').pair (m'.comp measurable_inv))).max (.const 0)
  have bg : BddReal fun x : Z × L.Place => G x.1 x.2 :=
    (T.bddFlags_avg m (measurable_const (a := (0:ℝ))) measurable_fst).rampDist
      (T.bddFlags_avg m (measurable_const (a := (0:ℝ))) (measurable_fst.mul ((T.measurable_θ.comp ((measurable_prodMk_left (x := p)).comp measurable_snd)).pow_const j)))
      measurable_snd (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const (0:ℝ)) ((measurable_prodMk_left (x := p)).comp measurable_snd))
  have g : BddReal fun z => ∫ v, G z v ∂placesOver D p := BddReal.integral (f := G) bg
  obtain ⟨z, b, le⟩ := exists_le_setAverage (μ := volume) (s := unitBand Z (log n ^ 4)) (by simp) (by simp) (f.add g).integrable
  rw [average_eq_integral, integral_add f.integrable g.integrable] at le
  replace le := le.trans (add_le_add box thin)
  have g0 : 0 ≤ ∫ v, G z v ∂placesOver D p := integral_nonneg fun _ => rampDist_nonneg ..
  have f0 : _ ∧ 0 ≤ F z := max_le_iff.1 (le_refl (F z))
  obtain ⟨v, m, near⟩ : ∃ v ∈ E, G z v < 1 / 4 := by
    by_contra! n
    exact e.not_ge ((measure_mono (s := E) (t := {v | 1 / 4 ≤ G z v}) (fun ⦃v⦄ h => n v h)).trans ((placesOver_lt_le (ε := 1 / 4) (f := G z) ((bg.comp (g := fun v => (z,v)) measurable_prodMk_left).integrable) (fun _ => rampDist_nonneg ..)
      (by norm_num)).trans (ENNReal.ofReal_le_ofReal (by linarith))))
  refine ⟨z, b, v, m, D.thick h (Z.pos z - 0) (p, v), ?_⟩
  have := (le_of_abs_le (abs_rampPairing_sub_left ..)).trans (mul_le_mul near.le (T.norm_natural_le c (M := M) N n 0 0 z⁻¹) (by simp) (by simp))
  linarith [pair_le_rampPairing v (D.thick h (Z.pos z - 0) (p, v)) (T.box c B N n 0 0 z) (T.natural c M N n 0 0 z⁻¹)]

include T in
theorem exists_pairing [Traces.Inputs] (o : M.IsModuleOfSystem S) (h : SmallTraces S.ρ β) (g : S.Good p) (f : IsFrobMod p σ) (l : 10 ≤ K) :
    ∀ᶠ N in atTop, ∀ j : ℕ, ∃ Λ τ, IsPairing (8 * B.top) Λ ∧
      ∀ u : Controls ℓ → ℕ, Finitary u → (∀ x, u x ≤ ℓ ^ (K * N) / ((ℓ ^ N) ^ 2 * ((p : ℝ) ^ β) ^ j)) →
        1 / 4 ≤ Λ (c.mark N (K * N) (M.form 0 τ) fun x => u x • fracPow (K * N) (M.form 0 (σ ^ j) ⬝ᵥ M.f)) := by
  obtain ⟨η, η0, ξ, push⟩ := push_small T c B o h (ε := 1 / 4) (by simp)
  have t : Tendsto (K * ·) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have ℓ1 : (1 : ℝ) < ℓ := mod_cast hℓ.1.one_lt
  have := log_pos ℓ1
  have slow := (((isLittleO_pow_log_id_atTop (n := 4)).const_mul_left |β|).add (Asymptotics.isLittleO_const_id_atTop (|β| - log η))).def
    (c := log ℓ / K) (by positivity)
  filter_upwards [exists_place T c B ((Systems.Links.coefs_good o).2 g) (measure_conjMod_pos T k.fixingSubgroup_isOpen f) l, eventually_gt_atTop 0,
    t.eventually (M.eventually_slack.and (slow.and
      (((tendsto_pow_atTop four_ne_zero).comp tendsto_log_atTop).eventually_ge_atTop ξ)).natCast_atTop)] with N place N0 ⟨s, slow, far⟩ j
  replace s := s N (by gcongr)
  replace slow := (le_abs_self _).trans (slow.trans_eq (show _ = N * log ℓ by simp; field_simp))
  dsimp only [Function.comp] at far
  generalize K * N = n at *
  obtain ⟨z, b, v, m, a, r⟩ := place j
  have pos : Z.pos (z * T.θ (p, v) ^ j) = Z.pos z + j * log p := by simp [Z.pos_mul, T.pos_θ]
  refine ⟨_, T.galois z⁻¹, BesselInequality.isPairing_response v a (T.norm_box_le c B N0 s .zero 0 (z * T.θ (p, v) ^ j)), fun u F small => ?_⟩
  have := log_prime_pos p
  have p0 := prime_pos p
  replace push := push (z * T.θ (p, v) ^ j) (pos ▸ le_add_of_le_of_nonneg (far.trans b.1) (by positivity)) N N0 n s u F fun x => by
    have : exp (β * Z.pos z) ≤ η * ℓ ^ N := by
      rw [← le_log_iff_exp_le (by positivity), log_mul η0.ne' (by positivity), log_pow]
      linarith [mul_le_mul (le_abs_self β) b.2.le (le_trans (by positivity) b.1) (abs_nonneg β)]
    rw [pos, mul_add, exp_add, mul_left_comm β, exp_nat_mul, mul_comm β (log _), ← rpow_def_of_pos p0]
    grw [small x, this]; exact le_of_eq (by field_simp)
  have e : M.form 0 (T.galois z⁻¹) ⬝ᵥ M.act (T.galois (z * T.θ (p, v) ^ j)) *ᵥ M.f = M.form 0 (σ ^ j) ⬝ᵥ M.f := PadicInt.ext <| by
    rw [o, ← ConjMod.f_eq g m, ← o, dotProduct_mulVec, Coefs.form, vecMul_vecMul, ← map_mul, ← map_mul, inv_mul_cancel_left, map_pow T.galois]; rfl
  have := r.trans ((BesselInequality.response_le_moved v a _ _ _).trans (add_le_add le_rfl
    (mul_le_mul ((rampDist_le_l2Dist ..).trans push) (T.norm_natural_le c ..) (by simp) (by simp))))
  rw [T.push_natural c (F.map fun u => u • _)] at this
  simp only [dotProduct_smul, e, map_nsmul, Pi.zero_apply, AddCircle.coe_zero, zero_add] at this
  linarith

end GaussianFoundations.SlidingFunctions.Traces
end

-- SlidingFunctions/IntegerTraces/Main.lean
section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Matrix
open Integers (most_iff prime_pos)
open scoped Traces
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  {M : Coefs ℓ} {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ}

theorem Traces.exists_residue (n : ℕ) (a : ℤ_[ℓ]) : ∃ m : ℤ, |(m : ℝ)| = ℓ ^ n * ‖fracPow n a‖ ∧ ‖(a - m : ℚ_[ℓ])‖ ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
  have := hℓ.1.pos
  refine ⟨(a.toZModPow n).val - ℓ ^ n * round ((a.toZModPow n).val / ℓ ^ n : ℝ), ?_, ?_⟩
  · rw [fracPow_apply, ZMod.toAddCircle_apply, UnitAddCircle.norm_eq]
    generalize ZMod.val _ = m
    conv_rhs => rw [← abs_of_pos (by positivity : (0 : ℝ) < ℓ ^ n), ← abs_mul]
    push_cast; rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  · rw [← PadicInt.coe_intCast, ← PadicInt.coe_sub, ← PadicInt.norm_def]
    refine ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 ?_).trans_eq (by simp)
    simp [← PadicInt.ker_toZModPow, show (ℓ : ZMod (ℓ ^ n)) ^ n = 0 from mod_cast ZMod.natCast_self (ℓ ^ n)]

variable [Traces.Inputs]

theorem Tower.mostlyIntegral (o : M.IsModuleOfSystem S) (t : M.t = 0) : T.MostlyIntegral M := by
  obtain ⟨β, s⟩ := S.small
  obtain ⟨C, -, h⟩ := Traces.most_small T s
  refine (Traces.exists_le_pow C β).imp fun n c => most_iff.2 <| (most_iff.1 h).mono fun ω ⟨a, e, l⟩ i => ?_
  obtain rfl : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
  have e : M.form 0 (T.galois (T.θ ω)) ⬝ᵥ M.f = a := PadicInt.ext (by rw [o, e, PadicInt.coe_intCast])
  simpa [Coefs.int, e] using l.trans (c _ ω.1.2)

variable [Averaging L] [Values T]

theorem Traces.approximable {R : Digits L ℓ} (c : Lead R) (B : Frame M) [WeakBox T c B] {p : Nat.Primes} {σ β} (o : M.IsModuleOfSystem S) (h : SmallTraces S.ρ β)
    (g : S.Good p) (f : IsFrobMod p σ) : Approximable (fun j => S.f (σ ^ j)) ((p : ℝ) ^ β) := by
  obtain ⟨A, scramble⟩ := Scrambling.rational (c := c)
  have ℓ1 : (1 : ℝ) < ℓ := mod_cast hℓ.1.one_lt
  refine ⟨ℓ ^ (A + 3), one_le_pow₀ ℓ1.le, fun W w => ?_⟩
  obtain ⟨K, l, big⟩ := ((eventually_ge_atTop 10).and ((tendsto_pow_atTop_atTop_of_one_lt ℓ1).eventually_ge_atTop W)).exists
  filter_upwards [scramble (8 * B.top) (1 / 4) (by simp), exists_pairing T c B o h g f l, eventually_gt_atTop M.slack] with N scramble pairing s j
  obtain ⟨Λ, τ, i, holds⟩ := pairing j
  have V0 : 0 < ((p : ℝ) ^ β) ^ j := pow_pos (Real.rpow_pos_of_pos (prime_pos p) β) j
  rw [← o]
  generalize ((p : ℝ) ^ β) ^ j = V, M.form 0 (σ ^ j) ⬝ᵥ M.f = a at V0 holds
  have x0 : 0 < ℓ ^ (K * N) / ((ℓ ^ N) ^ 2 * V) := by positivity
  obtain ⟨q, q0, le, near⟩ : ∃ q : ℕ, 0 < q ∧ q ≤ ℓ ^ (A * N) ∧ ‖q • fracPow (K * N) a‖ ≤ ℓ ^ (A * N + 1) / (ℓ ^ (K * N) / ((ℓ ^ N) ^ 2 * V)) := by
    generalize ℓ ^ (K * N) / ((ℓ ^ N) ^ 2 * V) = x at x0 holds
    rcases le_total x 1 with x1 | x1
    · refine ⟨1, one_pos, Nat.one_le_pow _ _ hℓ.1.pos, le_trans ?_ ((one_le_div x0).2 (x1.trans (one_le_pow₀ ℓ1.le)))⟩
      exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by norm_num)
    obtain ⟨J, lo, hi⟩ := exists_nat_pow_near x1 ℓ1
    have v := (M.ample (N := N) (n := K * N) (by omega) (by nlinarith) 0 τ).isVariable (r := 0) (δ := 0) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨q, q0, le, near⟩ := scramble _ J i (by simpa using v)
      fun U e => holds U.u ⟨U.digits, fun _ _ h => (U.u_eq ..).2 h⟩ fun y => le_trans (mod_cast e ▸ (U.u_lt y).le) lo
    exact ⟨q, q0, le, by rw [le_div_iff₀ x0]; grw [near, hi]; exact le_of_eq (by field_simp; ring)⟩
  obtain ⟨m, e, r⟩ := exists_residue (K * N) (q • a)
  refine ⟨q, m, q0, ?_, ?_, le_trans (by simpa using r) (by rw [pow_mul]; gcongr : ((ℓ : ℝ) ^ (K * N))⁻¹ ≤ _)⟩
  · rw [← pow_mul]; exact_mod_cast le.trans (Nat.pow_le_pow_right hℓ.1.pos (by nlinarith))
  · grw [e, map_nsmul, near, pow_le_pow_right₀ ℓ1.le (by omega : A * N + 1 ≤ A * N + N)]
    exact le_of_eq (by field_simp; ring)

variable (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (M : Coefs ℓ), M.t = 0 → T.MostlyIntegral M → ∃ (R : Digits L ℓ) (c : Lead R) (B : Frame M), WeakBox T c B)
include h

theorem Tower.integerTraces : IntegerTraces := Traces.Congruences.integerTraces @fun _ _ ℓ _ _ p _ _ r g f s =>
  let ⟨M, o, t⟩ := Systems.Links.exists_coefs r
  let ⟨_, c, B, _⟩ := h ℓ M t (T.mostlyIntegral o t)
  Traces.approximable T c B (p := ⟨p, g.prime⟩) o s g f

theorem Tower.integerFacts : IntegerFacts := (T.integerTraces h).facts

end GaussianFoundations.SlidingFunctions
end

-- SlidingFunctions/Box/SharpBounds.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {δ : Z → Controls ℓ → ℝ} {K e ε h : ℝ}

structure Tight (N n : ℕ) (δ : Z → Controls ℓ → ℝ) (K e : ℝ) : Prop where
  pos : 0 < N
  slack : N + M.slack ≤ n
  shift : T.IsShift c M δ
  upper : energy T (T.main c B N n δ) ≤ M.s + e
  lower (A : Style M Z) : A.Fits K N → (∀ ζ x, A.shift ζ x = ↑(δ ζ x)) → 2 * (∫ ζ, A.strength ζ) - M.s - e ≤ energy T (A.marks c N n T.galois)

variable {T c B} in
theorem Tight.mono (h : Tight T c B N n δ K e) (l : e ≤ ε) : Tight T c B N n δ K ε :=
  { h with upper := by grw [h.upper, l], lower := fun A f s => by grw [← h.lower A f s, l] }

variable {T c B} in
theorem Tight.abs_le (h : Tight T c B N n δ B.top e) : |energy T (T.main c B N n δ) - M.s| ≤ e := by
  have := h.lower _ (B.fits_shifted T.galois h.shift.real h.pos) fun _ _ => zero_add _
  rw [T.marks_shifted, show ∫ ζ, (B.shifted T.galois h.shift.real).strength ζ = _ from B.integral_strength T.surjective] at this
  exact abs_le'.2 ⟨by linarith [h.upper], by linarith⟩

theorem levels {Q : ℕ → Prop} (h : ∀ᶠ n in atTop, Q n) : ∀ᶠ N in atTop, ∀ n ≥ 10 * N, Q n :=
  (eventually_forall_ge_atTop.2 h).mono fun _ h n _ => h n (by omega)

theorem eventually_small (C : ℝ) (p : 0 < e) : ∀ᶠ N : ℕ in atTop, C / √N ≤ e :=
  ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C).eventually_le_const p

variable [Averaging L] [Values T]

theorem energy_le : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, RealShift δ → energy T (T.main c B N n δ) ≤ M.s + C / √N := by
  obtain ⟨a, stair⟩ := c.exists_stair B.independent
  refine ⟨2 * √M.s * (c.C * M.s) + (c.C * M.s) ^ 2, (eventually_gt_atTop (a + M.slack)).mono fun N big n ten δ h => ?_⟩
  have p : 0 < N := by omega
  have l : N + M.slack ≤ n := by omega
  obtain ⟨K, k⟩ := h.finitary
  obtain ⟨ϱ, y, s, near⟩ := stair N p n (by omega) K
  have lim := T.sq_narrow_remote c (B.shifted T.galois h) p l 0
  simp only [Tower.atLevel, Tower.narrow, T.marks_shifted] at lim
  refine (le_of_tendsto_of_tendsto' lim (((tendsto_finsetSum .univ fun i _ => (T.total_remote ((B.confined _).indicator (B.measurableSet_cell T.galois i))).pow 2).sqrt.add
    ((T.total_remote (B.confined T.galois)).const_mul (c.C / √N))).pow 2) fun z => pow_le_pow_left₀ (Flag.norm_nonneg _)
    (T.avg_bessel (T.bddFlags_natural c p l h 0) (B.confined T.galois) 0 z (B.strength_nonneg _) (T.neutral_natural c N n δ 0) s (B.measurableSet_cell T.galois)
      (fun _ => B.mem_cell) fun i ζ m => ?_) 2).trans ?_
  · obtain ⟨e, q⟩ := B.near i _ m.2
    rw [mul_inv_cancel_left] at q; rw [Tower.natural, q]; exact near i e _ fun _ _ e => congrArg _ (k ζ e)
  · have : 1 ≤ √N := one_le_sqrt.2 (mod_cast p)
    simp only [B.integral_cell T.surjective, B.integral_strength T.surjective]
    simp [add_sq, add_assoc, div_mul_eq_mul_div, div_pow, add_div, mul_div_assoc']
    gcongr; nlinarith [mul_self_sqrt N.cast_nonneg]

theorem le_energy {A : Style M Z} (p : 0 < N) (l : N + M.slack ≤ n) (h : ∀ z, High n (Z.pos z) → T.load A z / √M.s - e ≤ ‖T.narrow c N n A 0 z‖) :
    2 * (∫ ζ, A.strength ζ) - M.s - 2 * √M.s * e ≤ T.atLevel c A N n := by
  refine le_of_tendsto_of_tendsto ((((T.total_remote A.narrow.confined).const_mul 2).sub_const _).sub_const _) (T.sq_narrow_remote c A p l 0)
    ((tendsto_pos_remote.eventually_ge_atTop _).mono fun z (k : High n _) => ?_)
  have := s_pos M
  have : T.total A.strength z ≤ _ := (div_le_iff₀ (by positivity)).1 (sub_le_iff_le_add.1 (h z k))
  linarith [sq_nonneg (‖T.narrow c N n A 0 z‖ - √M.s), sq_sqrt M.s.cast_nonneg]

theorem weak_tight [WeakBound T c M] (K K' : ℝ) (p : 0 < e) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K' * N → Tight T c B N n 0 K e := by
  obtain ⟨C, upper⟩ := energy_le T c B
  obtain ⟨d, d0, small⟩ := exists_pos_mul_lt p (2 * √M.s)
  filter_upwards [upper, eventually_small C p, eventually_gt_atTop M.slack, WeakBound.out (T := T) (c := c) (M := M) K K' d d0] with N upper l big lower n ten k
  exact ⟨by omega, by omega, T.isShift_zero c M, by grw [upper n ten 0 .zero, l], fun A f s =>
    le_trans (by linarith) (le_energy T c (by omega) (by omega) (lower n ten k A f (funext₂ s) 0))⟩

theorem tight [Ladder T c M] (K : ℝ) : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → Tight T c B N n δ K (C / √N) := by
  obtain ⟨C, upper⟩ := energy_le T c B
  obtain ⟨C', lower⟩ := Ladder.le_norm (T := T) (c := c) (M := M) K
  obtain ⟨ε, tiny, near⟩ := T.abs_atLevel_sub_coh c M K
  use max C (2 * √M.s * C' + 2)
  filter_upwards [upper, lower, eventually_gt_atTop M.slack, levels near, levels (tiny 1)] with N upper lower big near tiny n ten δ h
  have p : 0 < N := by omega
  refine ⟨p, by omega, h, by grw [upper n ten δ h.real, ← le_max_left], fun A f s => ?_⟩
  have f' := f.mono le_rfl (show N ≤ n by omega)
  have a := le_energy T c p (by omega) (lower n ten A.unshift (f.congr rfl) rfl 0)
  have b := le_of_abs_le (near n ten N p ten A.unshift (f'.congr rfl))
  have d := neg_le_of_abs_le (near n ten N p ten A f')
  have e : ε n ≤ (√N)⁻¹ := (le_of_abs_le (tiny n ten)).trans (by gcongr; exact sqrt_le_iff.2 ⟨by simp, by norm_cast; nlinarith⟩)
  rw [Tower.coh_shifted p (δ := fun _ => δ) (h.finitary.imp fun _ h _ => h) h.slides (Style.shifted_unshift s)] at d
  grw [← le_max_right]; change _ ≤ T.atLevel c A N n
  simp only [div_eq_mul_inv, show A.unshift.strength = A.strength from rfl] at a ⊢; linarith

theorem contains_of_tight (p : 0 < h) (q : 0 < ε) : ∃ K, ∃ e > 0, ∀ {N n δ}, Tight T c B N n δ K e → ∀ i t, ∀ ξ ∉ Ioo (-3 / 2) 0,
    |ξ| + 1 ≤ (N : ℝ) ^ (1 / 20 : ℝ) → Contains T (T.main c B N n δ) (T.natural c M N n δ i) h t ξ ε := by
  obtain ⟨k, k0, hk⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (h / 2)).eventually_lt_const q)).exists
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt (sub_pos.2 hk) (k / h)
  refine ⟨B.top + (h + 2), e, e0, fun {N n δ} ⟨N0, l, s, upper, lower⟩ i t ξ free near => ?_⟩
  have off (z) (m : z ∈ unitBand Z ξ) : Z.pos z⁻¹ ∉ Ioo 0 (1 / 2) := by simp only [unitBand, mem_preimage, Z.pos_inv] at m ⊢; clear * - m free; grind
  refine contains_of_rise (e := e) (T.isMarking_main c B N0 l s.real) (T.ae_continuousAt_main c B N0 l s) (T.bddFlags_natural c N0 l s.real i)
    (T.norm_natural_le c N n δ i) (T.neutral_natural c N n δ i) p (fun z m => Tower.main_eq_zero (off z m)) k0 (by rw [mul_div_left_comm]; linarith) (fun E sub m => ?_) t
  have le (ζ) : extra E h ζ ≤ h := indicator_le_self' (fun _ _ => p.le) _
  have mem {ζ} (n : extra E h ζ ≠ 0) : ξ ≤ -Z.pos ζ ∧ -Z.pos ζ < ξ + 1 := Z.pos_inv ζ ▸ sub (mem_of_indicator_ne_zero n)
  have abs {ζ} (n : extra E h ζ ≠ 0) : |Z.pos ζ| ≤ |ξ| + 1 := by have := mem n; clear * - this; grind
  let A : Style M Z := (Style.ofStrength (extra E h) i (confined_extra sub m h).1.1 (extra_nonneg p)
    ⟨max h (|ξ| + 1), fun ζ => ⟨le_max_of_le_left (le ζ), fun n => le_max_of_le_right (abs n)⟩⟩).addShift (fun _ => δ) fun _ => s.real
  have f : A.Fits (h + 2) N := ⟨fun ζ => (le ζ).trans (by simp), fun n => (abs n).trans near, {-ξ - 1, -ξ},
    le_add_of_nonneg_of_le p.le (mod_cast Finset.card_le_two), fun ζ n => by have := mem n; simp [unitBand]; clear * - this; grind⟩
  have d (ζ) : (B.shifted T.galois s.real).strength ζ = 0 ∨ A.strength ζ = 0 := by
    by_contra! n; exact off _ (sub (mem_of_indicator_ne_zero (s := E) (f := fun _ => h) (a := ζ⁻¹) n.2)) ((inv_inv ζ).symm ▸ B.pos_mem n.1)
  have eq : ((B.shifted T.galois s.real).join A).marks c N n T.galois = fun ζ => T.main c B N n δ ζ + extra E h ζ • T.natural c M N n δ i ζ := by
    ext1 ζ; rw [Style.marks_join _ _ _ _ d, T.marks_shifted]; simp [A, Style.marks, Tower.natural, Style.addShift, Style.ofStrength]
  have := lower _ ((B.fits_shifted T.galois s.real N0).join f) fun ζ x => by rw [(Style.join_apply ..).2.2]; split_ifs <;> exact zero_add _
  rw [eq, Style.join_strength d, show ∫ ζ, ((B.shifted T.galois s.real).strength + A.strength) ζ = (∫ ζ, B.strength T.galois ζ) + ∫ ζ, extra E h ζ from
    integral_add (B.confined _).integrable_volume (confined_extra sub m h).integrable_volume, B.integral_strength T.surjective, integral_extra m] at this
  exact ⟨eq ▸ Style.exists_isMarking _ c N0 l (map_continuous _), by linarith⟩

end GaussianFoundations.SlidingFunctions.Box
end
end

-- SlidingFunctions/Values/BackgroundMarking/Covers.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z₁ : Flow} (T : Tower D Z) [HasCurves T] (q : Z.Hom Z₁)
  {W : Set Z₁} {ν X j : ℝ} {χ : Z₁ → ℝ}

theorem genus_nonneg (E : Type*) [Field E] [NumberField E] : 0 ≤ genus E := add_nonneg zero_le_one <| log_nonneg <| by
  rw [NumberField.rootDiscr_def]; exact one_le_rpow (mod_cast Int.one_le_abs (NumberField.discr_ne_zero _)) (by positivity)

structure Smooth (X : ℝ) (χ : Z₁ → ℝ) : Prop extends IsColour χ where
  le (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (a : ℝ) {ι : ℝ} : ι ∈ Ioc 0 (1 / 2) →
    ∑' g : GalQ ⧸ E.fixingSubgroup, T.old.energy (cell (fun z => ↑(T.galois z)) (χ ∘ q) a ι g) ≤ .ofReal (X * (genus E + log ι⁻¹) * ι * exp a)

theorem exists_smooth (lie : Z₁.Lie) {A U : Set Z₁} (a : IsClosed A) (u : IsOpen U) (s : A ⊆ U) :
    ∃ χ, IsColour χ ∧ (∀ᶠ X in atTop, Smooth T q X χ) ∧ (∀ z, Z₁.phase z ∈ A → χ z = 1) ∧ ∀ z, 0 < χ z → Z₁.phase z ∈ U := by
  obtain ⟨χ, t, l, h⟩ := T.curves.exists_auxiliaryFunction (.ofHom q) lie a u s
  have c : IsColour χ := ⟨t.1, fun z => ⟨t.2 z, l z⟩, t.3⟩
  obtain ⟨C, e⟩ := T.curves.energy_le (.ofHom q) lie t
  refine ⟨χ, c, (eventually_ge_atTop (3 * |C|)).mono fun X big => ⟨c, fun E _ _ a ι ⟨p, k⟩ => ?_⟩, fun z => (h z).1, fun z p => by_contra fun n => p.ne' ((h z).2 n)⟩
  have hump : IsShortUnimodal ((Ioo a (a + ι)).indicator fun _ => 1) := ⟨fun x => by rw [indicator_apply]; split_ifs <;> simp,
    isOpen_Ioo.lowerSemicontinuous_indicator zero_le_one, fun r => OrdConnected.convex ⟨fun x hx y hy z hz => by simp only [indicator_apply] at *; grind⟩,
    a, support_indicator_subset.trans (Ioo_subset_Ioo_right (by linarith))⟩
  refine le_of_eq_of_le (tsum_congr fun g => ?_) ((e E _ hump).trans (ENNReal.ofReal_le_ofReal ?_))
  · unfold cell; congr 2; ext z; classical simp [indicator_apply]
  have n := add_nonneg (genus_nonneg E) (log_nonneg ((one_le_inv₀ p).2 (by linarith)))
  have i : ∫ ξ in Ioo a (a + ι), exp ξ ≤ exp a * 3 * ι := (le_abs_self _).trans <| (norm_setIntegral_le_of_norm_le_const (C := exp a * 3) (f := exp) (by simp)
    fun x m => by grw [norm_eq_abs, abs_exp, show x ≤ a + 1 by linarith [m.2], exp_add, exp_one_lt_three.le]).trans (by simp [p.le])
  have : 0 ≤ ∫ ξ in Ioo a (a + ι), exp ξ := by positivity
  simp only [← indicator_mul_right, integral_indicator measurableSet_Ioo, mul_one]
  rw [show ∫ _ in Ioo a (a + ι), (1 : ℝ) = ι by simp [p.le]]
  generalize genus E + _ = g at *
  grw [← big]; conv_lhs => rw [mul_assoc]
  exact (mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left i n) (by positivity) (abs_nonneg _)).trans_eq (by ring)

structure Cover (W : Set Z₁) (ν X : ℝ) : Prop where
  lie : Z₁.Lie
  nonempty_cellColouring : Nonempty (CellColouring (Smooth T q X) W ν X)
  good (p : Nat.Primes) : X ≤ p → ∀ u ∈ T.inertia p, q u = 1
  weighs : Weighs D (X ^ 10)
  windows : Marks.Weighs (X ^ 10)

theorem eventually_good (lie : Z₁.Lie) : ∀ᶠ p in cofinite, ∀ u ∈ T.inertia p, q u = 1 :=
  (T.old.curve (.ofHom q) lie).eventually_good.mono fun p => (T.old.good_iff _ lie p).1

theorem eventually_cover (lie : Z₁.Lie) : ∀ᶠ X in atTop, ∀ W ν, Nonempty (CellColouring (Smooth T q X) W ν X) → Cover T q W ν X := by
  obtain ⟨M, -, w⟩ := Marks.exists_weighs
  filter_upwards [(tendsto_pow_atTop (n := 10) (by norm_num)).eventually ((eventually_weighs D).and (eventually_ge_atTop M)),
    (eventually_cofinite.1 (eventually_good T q lie)).eventually_all.2 fun p _ => eventually_gt_atTop (p : ℝ)] with X a b W ν P
  exact ⟨lie, P, fun p l => by_contra fun n => l.not_gt (b p n), a.1, w.mono a.2⟩

theorem exists_trivial : ∃ (Z₁ : Flow) (q : Z.Hom Z₁), (∀ u, Z.pos u = 0 → q u = 1) ∧ ∀ᶠ X in atTop, ∀ ν ≥ 0, Cover T q univ ν X := by
  let q := Z.toQuotient Z.ker Z.isCompact_ker.isClosed le_rfl
  have k u (h : Z.pos u = 0) : q u = 1 := Flow.toQuotient_eq_one.2 h
  have lie : (Z.quotient Z.ker Z.isCompact_ker.isClosed le_rfl).Lie := Integers.lie_iff.2 ⟨univ, univ_mem, fun S _ => S.eq_bot_iff_forall.2 fun ⟨z, m⟩ _ => by
    obtain ⟨u, rfl⟩ := q.surjective z; exact Subtype.ext (k u m)⟩
  obtain ⟨χ, -, s, e, -⟩ := exists_smooth T q lie isClosed_univ isOpen_univ subset_rfl
  obtain rfl : χ = 1 := funext fun z => e z trivial
  exact ⟨_, q, k, by filter_upwards [s, eventually_cover T q lie, eventually_ge_atTop 1] with X s c l ν p using c _ _ ⟨.one s p l⟩⟩

theorem exists_cover (I : Subgroup Z) [I.Normal] (c : IsClosed (I : Set Z)) (l : I ≤ Z.ker) {U : Set Z} (n : U ∈ 𝓝 1) (p : 0 < ν) :
    ∃ (Z₁ : Flow) (q : Z.Hom Z₁) (W : Set Z₁), Z₁.Lie ∧ (∀ u ∈ I, q u = 1) ∧
      ∀ᶠ j in atTop, Cover T q W ν j ∧ ∀ u, q u ∈ W → |Z.pos u| ≤ exp (-j) → ∃ a ∈ U, a⁻¹ * u ∈ I := by
  let f := Z.toQuotient I c l
  obtain ⟨V, v, sub⟩ := exists_nhds_one_split (map_one f ▸ f.isOpenMap.image_mem_nhds n)
  obtain ⟨Z₁, g, lie, ker⟩ := Integers.exists_lie_hom v
  obtain ⟨r, r0, ball⟩ := Metric.mem_nhds_iff.1 (map_one g ▸ g.isOpenMap.image_mem_nhds v)
  refine ⟨Z₁, g.comp f, {z | dist (Z₁.phase z) 1 < r / 2}, lie, fun u m => by simp [f, Flow.toQuotient_eq_one.2 m], ?_⟩
  filter_upwards [eventually_cover T (g.comp f) lie, eventually_nonempty_cellColouring (exists_smooth T (g.comp f) lie) (half_pos r0) p,
    tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos r0)] with j a b small
  refine ⟨a _ _ b, fun u (h : _ < _) k => ?_⟩
  have := Z₁.dist_mul_mul_le (Z₁.real (Z₁.pos (g.comp f u))) (Z₁.phase (g.comp f u)) (Z₁.real 0) 1
  rw [Z₁.real_mul_phase, Z₁.dist_real, Flow.Hom.pos_map, sub_zero, Z₁.real_zero, one_mul] at this
  obtain ⟨x, m, e⟩ := ball (a := g.comp f u) (Metric.mem_ball.2 (by linarith))
  obtain ⟨a, m, e⟩ := sub x m _ (ker (x⁻¹ * f u) (by simp [e]))
  exact ⟨a, m, Flow.toQuotient_eq.1 (e.trans (mul_inv_cancel_left ..))⟩

variable {T q} in
theorem Cover.compositum (h : Cover T q W ν X) {H : Subgroup GalQ} (t : Tame j H) (l : 1 ≤ j) (k : j ≤ X) (big : 3 ≤ X) :
    ∃ (Y : Flow) (r : Z.Hom Y) (lie : Y.Lie) (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (σ : Y →* Γ) (d : Y.Hom Z₁), IsLocallyConstant σ ∧
      (∀ z, d (r z) = q z) ∧ (∀ z, σ (r z) = 1 ↔ T.galois z ∈ H) ∧ (∀ z, q z = 1 → T.galois z ∈ H → r z = 1) ∧
      ∀ χ, Smooth T q X χ → HasSmallCellEnergy (T.old.curve (.ofHom r) lie).toCurve σ (exp (-j)) (X ^ 3) (χ ∘ d) := by
  obtain ⟨E, _, gal, rfl, g, -⟩ := t
  have : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 gal
  have : DiscreteTopology (GalQ ⧸ E.fixingSubgroup) := QuotientGroup.discreteTopology E.fixingSubgroup_isOpen
  have fin : Fintype (GalQ ⧸ E.fixingSubgroup) := @Fintype.ofFinite _ finite_of_compact_of_discrete
  obtain ⟨Y, r, f, lie, e, ker, re⟩ := Onto.exists_lie (q.1.prod (.comp ⟨QuotientGroup.mk' E.fixingSubgroup, QuotientGroup.continuous_mk⟩ T.galois))
    (Local.noSmall_prod h.lie Local.noSmall_discrete)
  replace e z : f (r z) = (q z, ↑(T.galois z)) := e z
  let d : Y.Hom Z₁ := ⟨.comp (.fst _ _) f, q.surjective.forall.2 fun z => ⟨r z, congrArg Prod.fst (e z)⟩,
    r.surjective.forall.2 fun z => by change Z₁.pos (f _).1 = _; simp [e, r.pos_hom], fun t => by change (f _).1 = _; simp [← re, e]⟩
  let σ := (MonoidHom.snd _ _).comp f.toMonoidHom
  have ed z : d (r z) = q z := congrArg Prod.fst (e z)
  have es z : σ (r z) = ↑(T.galois z) := congrArg Prod.snd (e z)
  have lc : IsLocallyConstant σ := (IsLocallyConstant.iff_continuous _).2 (map_continuous f).snd
  refine ⟨Y, ⟨r.hom, r.surjective, r.pos_hom, re⟩, lie, _, _, fin, σ, d, lc, ed, fun z => (es z).congr_left.trans (QuotientGroup.eq_one_iff _),
    fun z a b => (ker z).2 ⟨by rw [← q.pos_map, a, Z₁.pos_one], Prod.ext a ((QuotientGroup.eq_one_iff _).2 b)⟩, fun χ s => ?_⟩
  have c : IsColour (χ ∘ d) := ⟨s.continuous.comp (map_continuous d), fun _ => s.mem _, by simp [s.mul_real]⟩
  refine ⟨c, fun a ι m => ?_⟩
  have p : 0 < ι := lt_of_lt_of_le (by positivity) m.1
  refine le_of_eq_of_le ?_ ((s.le E a ⟨p, m.2.trans (by grw [← l]; exact exp_neg_one_lt_half.le)⟩).trans ?_)
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun γ _ => (T.old.energy_curve r lie (c.isOpen lc ..)).trans (congrArg _ (funext fun z => ?_))
    simp only [Function.comp, cell_apply, ed]; rw [es, r.pos_hom]
  · gcongr ENNReal.ofReal (?_ * _ * _)
    have := log_le_log (by positivity) m.1
    rw [log_pow, log_exp] at this
    grw [show genus E + log ι⁻¹ ≤ X * X by rw [log_inv]; push_cast at this; nlinarith]; linarith

end GaussianFoundations.SlidingFunctions.Cells.Build
end
end

-- SlidingFunctions/Values/BackgroundMarking/Marks.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z₁ Y : Flow} {T : Tower D Z} {m : Z → L.SubspaceFlag} {U : Set Z}
  {H : Subgroup GalQ} {δ N ρ b ε j x y η : ℝ} {w X : ℕ}

def Even (U : Set Z) (δ : ℝ) (m : Z → L.SubspaceFlag) : Prop := ∃ e : Z → ℝ, 0 ≤ e ∧ Integrable e ∧ ∫ ζ, e ζ ≤ δ ∧
  ∀ A : Set Z, (∀ ζ ∈ A, ∀ ζ' ∈ A, ζ⁻¹ * ζ' ∈ U) → ∃ ζ', ∀ ζ ∈ A, d2 (m ζ') (m ζ) ≤ e ζ

structure Sizes (N ρ b : ℝ) (w : ℕ) (ε j : ℝ) (X : ℕ) : Prop where
  le_N : 4 ≤ N
  ρ_nonneg : 0 ≤ ρ
  le_b : N ^ 3 * (8 * ρ + 4) ≤ b
  le_w : 4 * b ≤ w
  small : ε ∈ Ioc 0 (1 / 10000)
  le_X : (w / ε) ^ 80 ≤ X
  exp_le : exp ρ ≤ X
  one_le : 1 ≤ j
  j_le : j ≤ X
  le_exp : (X : ℝ) ^ 300 ≤ exp j

theorem exists_simple {I β : Type*} [Fintype I] [Zero β] {K : I → Set Y} (h : ∀ i, MeasurableSet (K i)) (v : I → β) :
    ∃ f : SimpleFunc Y β, ∀ z, (∃ i, z ∈ K i ∧ f z = v i) ∨ (∀ i, z ∉ K i) ∧ f z = 0 := by
  suffices ∀ s : Finset I, ∃ f : SimpleFunc Y β, ∀ z, (∃ i, z ∈ K i ∧ f z = v i) ∨ (∀ i ∈ s, z ∉ K i) ∧ f z = 0 by simpa using this .univ
  intro s; induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ ih =>
    obtain ⟨f, k⟩ := ih
    refine ⟨.piecewise _ (h i) (.const _ (v i)) f, fun z => ?_⟩
    by_cases m : z ∈ K i; exacts [.inl ⟨i, by simp [m]⟩, by simpa [m] using k z]

theorem integrable_and_integral_slab (p : 0 ≤ ρ) (c : ℝ) :
    Integrable (constIndicatorProfile c (Z.pos ⁻¹' Icc (-ρ) ρ)) ∧ ∫ ζ, constIndicatorProfile c (Z.pos ⁻¹' Icc (-ρ) ρ) ζ = 2 * ρ * c :=
  ⟨(integrableOn_const (Z.isCompact_setOf_pos_mem_Icc (-ρ) ρ).measure_ne_top).integrable_indicator (Z.measurable_pos measurableSet_Icc),
    (Motives.Values.mass_constIndicatorProfile_preimage c measurableSet_Icc).trans (by simp [p, two_mul])⟩

theorem tiles {Γ : Type} [Group Γ] [Finite Γ] (A : Stage D Y) {σ : Y →* Γ} (c : IsLocallyConstant σ) (k : ∀ z, Y.pos z = 0 → σ z = 1 → z = 1)
    (s : ∀ z, 0 < A.outer z → σ z = 1) (e : ∀ z, σ z = 1 → Y.pos z + A.t ∈ Ioo 0 A.ι → A.outer z = 1) : A.Tiles := by
  have r t : σ (Y.real t) = 1 := by simpa using (c.comp_continuous Y.continuous_real).apply_eq_of_preconnectedSpace t 0
  have fin : Finite Y.ker := .of_injective (σ.comp Y.ker.subtype) ((injective_iff_map_eq_one _).2 fun z h => Subtype.ext (k z z.2 h))
  have := Fintype.ofFinite Y.ker
  refine ⟨fin, fun {z} p => by simpa [k (Y.phase z) (by simp) (by simp [Y.phase_apply, r, s z p])] using (Y.real_mul_phase z).symm, ?_⟩
  have o (g : Y.ker) := A.open_outer.shift g
  have h := (integrable_finsetSum .univ fun g _ => (o g).profile.integrable).measure_le_integral (s := Y.pos ⁻¹' Ioo (-A.t) (A.ι - A.t))
    (.of_forall fun z => Finset.sum_nonneg fun g _ => (o g).1 z) fun z m =>
      le_trans (e (z * (Y.phase z)⁻¹) (by simp [Y.phase_apply, r]) (by simp; constructor <;> linarith [m.1, m.2])).ge
        (Finset.single_le_sum (fun g _ => (o g).1 z) (Finset.mem_univ (⟨Y.phase z, Y.pos_phase z⟩ : Y.ker)) :)
  rw [integral_finsetSum _ fun g _ => (o g).profile.integrable] at h
  change _ ≤ ENNReal.ofReal (∑ g : Y.ker, mass (Y.shift g A.outer)) at h
  rw [Nat.card_eq_fintype_card]
  exact le_trans (b := A.ι) (by nlinarith [A.ι_pos, A.ε_pos])
    (by simpa [Y.volume_preimage_pos, -ENNReal.ofReal_mul, ENNReal.ofReal_le_ofReal_iff', A.ι_pos.not_ge] using h)

variable [Averaging L]

theorem BackgroundData.near {C : FullCurve D Y} (P : BackgroundData C.toCurve w) (q : Onto Z Y) (h : IsMarking N P.ρ m) (l : 1 ≤ N) (small : N ^ 2 * P.δ ≤ 1)
    (hole : ∀ ζ, -Z.pos ζ ∈ Icc P.x P.y → m ζ = 0) {e : Z → ℝ} (n : 0 ≤ e) (i : Integrable e)
    (k : ∀ i ζ, 0 < P.tiling.ψ i (q ζ)⁻¹ → d2 (P.mark i) (m ζ) ≤ N⁻¹ + e ζ) (t ξ) :
    ∫ z in unitBand Z ξ, d2 (T.avg (P.marking q) t z) (T.avg m t z) ≤ 4 * ((∫ ζ, e ζ) + (2 * P.ρ + 1) / N) := by
  obtain ⟨-, i1, l1⟩ := P.integral_lost q
  obtain ⟨i2, l2⟩ := integrable_and_integral_slab (Z := Z) P.ρ_nonneg N⁻¹
  grw [T.mean_d2_avg_le (P.marked q) h.marked]; gcongr 4 * ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) ((i2.add i).add (i1.const_mul N)) (.of_forall fun ζ => ?_)).trans ?_
  · have a : 0 ≤ constIndicatorProfile N⁻¹ (Z.pos ⁻¹' Icc (-P.ρ) P.ρ) ζ := indicator_nonneg (fun _ _ => by positivity) _
    have b := mul_nonneg (zero_le_one.trans l) (P.lost_nonneg q ζ); have c : 0 ≤ e ζ := n ζ
    simp only [Pi.add_apply, marking]
    obtain ⟨i, c, eq⟩ | ⟨out, eq⟩ := P.m_eq (q ζ)⁻¹ <;> rw [eq]
    · have p : 0 < P.tiling.ψ i (q ζ)⁻¹ := P.tiling.eq_one c ▸ one_pos
      have := abs_le.2 (region_subset (by linarith [P.scales.1]) (P.pos_mem p))
      rw [constIndicatorProfile, indicator_of_mem (s := Z.pos ⁻¹' _) (abs_le.1 (by simpa [q.pos_hom] using this))]; linarith [k i ζ p]
    by_cases z : m ζ = 0
    · rw [z, d2_self]; linarith
    have : P.lost q ζ = 1 := indicator_of_mem (s := P.bad) ⟨by
      have a := h.support z; have b := mt (hole ζ) z; have c := P.scales.1
      simp only [mem_preimage, Y.pos_inv, q.pos_hom, region]; clear * - a b c; grind, by simpa⟩ _
    rw [this, d2_comm, d2_zero]; linarith [(h.moment ζ).norm_le l]
  · rw [integral_add' (i2.add i) (i1.const_mul N), integral_add' i2 i, integral_const_mul, l2]
    grw [l1, show P.δ ^ 3 / 4 ≤ P.δ by linarith [P.scales]]; field_simp; linarith

variable [HasCurves T]

theorem Cover.exists_background_marking {q : Z.Hom Z₁} {W} (cov : Cover T q W (((ε / w) ^ 20) ^ 4) X) (s : Sizes N ρ b w ε j X) (tame : Tame j H) (h : IsMarking N ρ m)
    (ev : Even {u | q u ∈ W ∧ |Z.pos u| ≤ exp (-j) ∧ T.galois u ∈ H} δ m) (hole : ∀ ζ, -Z.pos ζ ∈ Icc x y → m ζ = 0)
    (hη : 4 * (δ + (2 * ρ + 1) / N) ≤ η) {S : Set Site} (cS : S.Countable) :
    ∃ κ, ∀ t, ∃ (Y : Flow) (r : Onto Z Y) (A : Stage D Y), Probes T m t η S κ r A ∧ (A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = X ^ 100 ∧ Icc x y ⊆ A.free) ∧
      (∀ p : Nat.Primes, inertia p ≤ H → (∀ u ∈ T.inertia p, q u = 1) → p ∈ A.C.good) ∧ ((∀ u, Z.pos u = 0 → q u = 1) → A.Tiles) := by
  obtain ⟨N4, ρ0, hb, hw, ⟨ε0, ε1⟩, hX, hρ, j1, jX, hj⟩ := s
  have N1 : 1 ≤ N := by linarith
  have β1 := one_le_pow₀ (n := 3) N1
  have ρw : 8 * ρ + 4 ≤ w := by nlinarith
  have w0 : (0 : ℝ) < w := by linarith
  have d0 : 0 < (ε / w) ^ 20 := by positivity
  have wd : w * (ε / w) ^ 20 ≤ ε := (le_div_iff₀' w0).1 (pow_le_of_le_one (by positivity) ((div_le_one w0).2 (by linarith)) (by norm_num))
  obtain ⟨d, hd⟩ : ∃ d, d = (ε / w) ^ 20 := ⟨_, rfl⟩
  replace hX : (d ^ 4)⁻¹ ≤ X := le_of_eq_of_le (by rw [hd]; field_simp) hX
  rw [← hd] at d0 wd cov
  have d1 : 4 * d ≤ ε := by nlinarith
  have d4 : d ^ 4 ≤ d := pow_le_of_le_one d0.le (by linarith) four_ne_zero
  have wX : 10000 * (w : ℝ) ≤ X := by grw [← hX, d4]; field_simp; linarith
  have X1 : (1 : ℝ) ≤ X := by linarith
  have pw (a b : ℕ) (l : a < b) : 2 * (X : ℝ) ^ a ≤ X ^ b := by grw [← pow_le_pow_right₀ X1 l.nat_succ_le, pow_succ']; gcongr; linarith
  have X10 : (X : ℝ) < X ^ 10 := by linarith [pw 1 10 (by norm_num)]
  have inv : ((X : ℝ) ^ 10)⁻¹ ≤ d ^ 4 := inv_le_of_inv_le₀ (by positivity) (hX.trans X10.le)
  have hℓ : exp (-j) ≤ ((X : ℝ) ^ 10)⁻¹ := by rw [exp_neg]; exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ X1 (by norm_num)).trans hj)
  have ℓ1 : exp (-j) ∈ Ioc 0 1 := ⟨exp_pos _, by linarith⟩
  obtain ⟨Y, r, lie, Γ, _, _, σ, down, lc, ed, es, ker, cheap⟩ := cov.compositum tame j1 jX (by linarith)
  obtain ⟨P₁⟩ := cov.nonempty_cellColouring
  let Q := P₁.comap down (fun _ s => s.continuous) cheap
  obtain ⟨F, reach, u, one⟩ := Q.exists_shape lc ℓ1 (by positivity) (by positivity) (by positivity)
  obtain ⟨G⟩ := Q.exists_tiling lc ℓ1 (by positivity) (by positivity) (by positivity) ρ0
    (region_subset (x := x) (y := y) (r := -2 * ((X : ℝ) ^ 10)⁻¹) (by simp))
  obtain ⟨e, e0, ie, le, ev⟩ := ev
  choose ζ near using fun i => ev {ζ | 0 < G.ψ i (r ζ)⁻¹} fun ζ a ζ' b => by
    have := G.near a b
    rw [inv_inv, ← map_inv, ← map_mul] at this
    exact ⟨ed _ ▸ this.1, r.pos_map _ ▸ this.2.2, (es _).1 this.2.1⟩
  choose φ hφ _ bound mean close using fun i => Marks.exists_truncation (by simp) N4 (h.mean_eq (ζ i)) (h.moment (ζ i))
  choose S' cS' on using fun i => exists_sites ((m (ζ i)).comp (φ i) (hφ i))
  have cnt := cS.union (countable_iUnion cS')
  replace on (i τ) := On.mono (on i τ) ((subset_iUnion S' i).trans (subset_union_right (s := S)))
  obtain ⟨g, dis⟩ := (T.old.curve (.ofHom r) lie).exists_copy cnt
  let C := (T.old.curve (.ofHom r) lie).moved g
  have good (p : Nat.Primes) (a : inertia p ≤ H) (b : ∀ u ∈ T.inertia p, q u = 1) : p ∈ C.good :=
    (T.old.good_iff _ lie p).2 fun u m => ker u (b u m) (a (T.galois_inertia p u m))
  have ρX : 2 * ρ + 2 ≤ X := by linarith
  let P : BackgroundData C.toCurve w := {
    ρ, x, y, δ := d, M := X ^ 10, β := N ^ 3, ℓ := exp (-j), ν := _, E := _, U := _, V := _
    tiling := ⟨G.I, G.ψ, G.core, ⟨G.profiles.1, G.profiles.2, G.profiles.3⟩, G.le_one, G.pos_near, G.near, G.energy_le, G.measurable, G.eq_one, G.plateau,
      G.loss.trans (ENNReal.ofReal_le_ofReal (by grw [hℓ, inv, show 2 * ρ + 2 ≤ w by linarith]; field_simp; linarith))⟩
    shape :=
      have l : ENNReal.ofReal ((4 * X ^ 3 + 6) * X * mass F.inner) ≤ .ofReal (X ^ 10 * mass F.inner) := by
        have := F.mass_pos; gcongr ENNReal.ofReal (?_ * _)
        linarith [pw 1 4 (by norm_num), pw 4 5 (by norm_num), pw 5 6 (by norm_num), pw 6 10 (by norm_num)]
      ⟨F.outer, F.inner, F.open_outer, F.open_inner, F.outer_le, F.inner_le, F.outer_eq, F.pos_mem, F.mass_pos, F.mass_le, F.energy_outer.trans l,
        F.energy_inner.trans l, F.doubling.trans l⟩
    reach, mark i := (m (ζ i)).comp (φ i) (hφ i)
    isMark i := ⟨lawSupportedIn_comp _ _ measurableSet_Icc (bound i), mean i, fun τ => On.mono (on i τ) dis.subset_compl_right⟩
    neutral i := (h.neutral _).comp (isLat_class _) _
    m := (exists_simple G.measurable fun i => (m (ζ i)).comp (φ i) (hφ i)).choose, m_eq := (exists_simple G.measurable _).choose_spec
    δ_pos := d0, small := by linarith, M_pos := by positivity, inv_le := inv, ℓ_pos := exp_pos _, ℓ_le := hℓ, ρ_nonneg := ρ0, exp_le := by linarith
    one_le := β1, wide := by linarith, weighs := cov.weighs
    cost := by
      grw [ρX, hρ, show 2 * ρ ≤ X by linarith, show (w : ℝ) ≤ X by linarith]
      linarith [pw 1 3 (by norm_num), pw 3 7 (by norm_num), pw 7 10 (by norm_num)]
    good p l := let ⟨_, _, _, _, _, k⟩ := tame; good p (k p (by linarith)) (cov.good p (by linarith)) }
  have fr (ω) : C.frob ω = Onto.ofHom r (T.θ ω) := T.old.frob_curve _ lie ω
  refine (P.exists_stage fr (translates T _ lie g) (R := X ^ 100) cnt dis on (by push_cast; exact (pow_mul (X : ℝ) 10 10).ge)
    (show exp (-j) ≤ _ by rw [exp_neg, Nat.cast_pow, ← pow_mul]; exact inv_anti₀ (by positivity) hj) ⟨ε0, ε1⟩ (show 2 * d ^ 4 ≤ ε by linarith) hd.le hb hw
    (show (w : ℝ) ≤ X ^ 10 by linarith) cov.windows).imp fun κ k t => ?_
  obtain ⟨A, probed, eC, rfl, eS, eqs, eι, eo, eY⟩ := k t
  refine ⟨Y, .ofHom r, A, ⟨probed, eC ▸ fr, rfl, eS ▸ subset_union_left, fun ξ => ?_⟩, by rwa [Nat.cast_pow] at eqs, eC ▸ good, fun triv => ?_⟩
  · simp only [eY]
    refine (P.near (.ofHom r) h N1 ?_ hole e0 ie (fun i z p => (d2_triangle ..).trans (add_le_add (close i) (near i z p))) _ ξ).trans (by linarith)
    change _ * d ≤ _; grw [pow_le_pow_right₀ N1 (show 2 ≤ 3 by norm_num), show N ^ 3 ≤ w by nlinarith only [hb, hw, β1, ρ0]]; linarith
  have real t : σ (Y.real t) = 1 := by simpa using (lc.comp_continuous Y.continuous_real).apply_eq_of_preconnectedSpace t 0
  refine tiles A lc (r.surjective.forall.2 fun z a b => ker z (triv z (by simpa using a)) ((es z).1 b)) (fun z p => ?_) fun z a b => ?_
  · rw [eo] at p; simpa [real] using (reach _ p).1
  · rw [eo]; rw [eι] at b
    refine (one _ (by simp [a, real]) (by simpa using b)).trans ?_
    obtain ⟨x, k⟩ : ∃ x, 0 < P₁.inner x := by by_contra! k; exact (P₁.le_inner.trans (integral_nonpos k)).not_gt (by positivity)
    have : ∀ z, Z₁.phase z = 1 := q.surjective.forall.2 fun z => by simpa [Flow.phase_apply] using triv (Z.phase z) (by simp)
    change P₁.outer _ = 1
    rw [← P₁.smooth_outer.phase, this, ← this x, P₁.smooth_outer.phase, P₁.outer_eq k]

end GaussianFoundations.SlidingFunctions.Cells.Build
end
end

-- SlidingFunctions/Values/BackgroundMarking/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {Z : Flow} {m : Z → L.SubspaceFlag} {U V : Set Z} {H : Subgroup GalQ} {δ B N ξ ρ : ℝ}

theorem Even.mono (h : Even U δ m) (s : V ⊆ U) : Even V δ m :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun A k => h.2.2.2 A fun _ a _ b => s (k _ a _ b)⟩

theorem marking_mono (h : IsMarking B ξ m) (l : B ≤ N) (k : ξ ≤ ρ) : IsMarking N ρ m :=
  ⟨h.1, h.2, h.3, fun ζ => (h.4 ζ).mono l, fun n => (h.5 n).trans k⟩

theorem exists_lusin {α : Type*} [MetricSpace α] {f : Z → α} (h : StronglyMeasurable f) (μ : Measure Z) [IsFiniteMeasure μ] (p : 0 < δ) :
    ∃ K : Z → Prop, Nearly μ δ K ∧ ∀ᶠ r in 𝓝[>] 0, ∀ z z', K z → K z' → dist z z' < r → dist (f z) (f z') ≤ δ := by
  obtain ⟨n, a⟩ := ((tendstoInMeasure_iff_measureReal_dist.1 (tendstoInMeasure_of_tendsto_ae (μ := μ) (fun n => (h.approx n).aestronglyMeasurable)
    (.of_forall h.tendsto_approx)) _ (half_pos p)).eventually_le_const (half_pos p)).exists
  generalize h.approx n = g at a
  replace a : Nearly μ (δ / 2) fun z => dist (g z) (f z) < δ / 2 := by simpa [Nearly] using a
  choose K s k l using fun v => (g.measurableSet_fiber v).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ε := .ofReal (δ / 2 / (g.range.card + 1))) (by positivity)
  refine ⟨_, (a.and (Nearly.all (P := fun v z => z ∉ g ⁻¹' {v} \ K v) (ε := δ / 2 / (g.range.card + 1)) g.range fun v _ => (Nearly.iff_le (by positivity)).2
    (by simpa only [not_not, ofPred_mem_eq] using (l v).le))).le (by field_simp; linarith), ?_⟩
  have : ∀ᶠ r in 𝓝[>] 0, ∀ v ∈ g.range, ∀ u ∈ g.range, v ≠ u → ∀ z ∈ K v, ∀ z' ∈ K u, ¬dist z z' < r := by
    simp only [eventually_all_finset, eventually_imp_distrib_left]; intro v _ u _ e
    obtain ⟨r, p, d⟩ := (((disjoint_singleton.2 e).preimage g).mono (s v) (s u)).exists_thickenings (k v) (k u).isClosed
    filter_upwards [Ioc_mem_nhdsGT p] with _ l z a z' b c
    exact disjoint_left.1 d (Metric.self_subset_thickening p _ a) (Metric.mem_thickening_iff.2 ⟨_, b, c.trans_le l.2⟩)
  refine this.mono fun r far z z' a b c => ?_
  have e : g z = g z' := by_contra fun n => far _ (g.mem_range_self z) _ (g.mem_range_self z') n z (by simpa using a.2 _ (g.mem_range_self z)) z'
    (by simpa using b.2 _ (g.mem_range_self z')) c
  linarith [e ▸ a.1, b.1, dist_triangle_left (f z) (f z') (g z')]

theorem exists_even (h : IsMarking N ρ m) (l : 1 ≤ N) (r : 0 ≤ ρ) (p : 0 < δ) : ∃ U ∈ 𝓝 1, Even U δ m := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p (2 * (ρ + 1) + 2 * N)
  set S := Z.pos ⁻¹' Icc (-(ρ + 1)) (ρ + 1)
  have mS : MeasurableSet S := Z.measurable_pos measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 (Z.isCompact_setOf_pos_mem_Icc _ _).measure_ne_top
  obtain ⟨K, a, b⟩ := exists_lusin h.measurable (volume.restrict S) η0
  obtain ⟨E, mE, lE, out⟩ := a.exists_set
  obtain ⟨d, near, d0, d1⟩ := (b.and (Ioc_mem_nhdsGT one_pos)).exists
  have i := (integrable_const (μ := volume.restrict S) (2 * N)).indicator mE
  have n : 0 ≤ S.indicator fun ζ => η + E.indicator (fun _ => 2 * N) ζ :=
    indicator_nonneg fun _ _ => add_nonneg η0.le (indicator_nonneg (fun _ _ => by positivity) _)
  refine ⟨_, Metric.ball_mem_nhds 1 d0, _, n, (integrable_indicator_iff mS).2 ((integrable_const η).add i), ?_, fun A k => ?_⟩
  · have := (integrable_and_integral_slab (Z := Z) (by positivity : 0 ≤ ρ + 1) η).2
    rw [constIndicatorProfile, integral_indicator mS] at this
    grw [integral_indicator mS, integral_add (integrable_const η) i, this, integral_indicator_const _ mE, smul_eq_mul, lE]; linarith
  replace k {ζ ζ'} (a : ζ ∈ A) (b : ζ' ∈ A) : dist ζ' ζ < d := by simpa [← dist_mul_left ζ (ζ⁻¹ * ζ')] using k ζ a ζ' b
  obtain rfl | ne := A.eq_empty_or_nonempty
  · simp
  obtain ⟨z, a, best⟩ : ∃ z ∈ A, ∀ ζ ∈ A, K ζ → K z := by
    by_cases e : ∃ z ∈ A, K z; exacts [e.imp fun _ k => ⟨k.1, fun _ _ _ => k.2⟩, ne.imp fun _ k => ⟨k, fun ζ a b => (e ⟨ζ, a, b⟩).elim⟩]
  refine ⟨z, fun ζ b => ?_⟩
  by_cases s : ζ ∈ S
  · by_cases e : ζ ∈ E <;> simp only [indicator_of_mem, indicator_of_notMem, s, e, not_false_iff, add_zero]
    · have := d2_triangle (m z) 0 (m ζ); rw [d2_comm 0, d2_zero, d2_zero] at this; linarith [(h.moment z).norm_le l, (h.moment ζ).norm_le l]
    · exact near z ζ (best ζ b (out ζ e)) (out ζ e) (k b a)
  have := (Z.abs_pos_sub_le z ζ).trans ((k b a).le.trans d1)
  rw [mem_preimage] at s
  rw [not_not.1 (mt (h.support (ζ := z)) (by clear * - this s; grind)), not_not.1 (mt (h.support (ζ := ζ)) (by clear * - s; grind)), d2_self]; exact n ζ

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : Tower D Z}

theorem even_of_steady (h : T.Steady U H δ m) (o : 1 ∈ U) (s : ∀ u ∈ V, ∃ a ∈ U, T.galois a ∈ H ∧ ∀ ζ, m (ζ * u) = m (ζ * a)) : Even V δ m :=
  h.imp fun _ ⟨i, l, k⟩ => ⟨fun ζ => (d2_nonneg ..).trans (k ζ 1 o (by simp)), i, l, fun A d => A.eq_empty_or_nonempty.elim (by simp +contextual)
    (Exists.imp fun z a ζ b => let ⟨_, x, y, e⟩ := s _ (d ζ b z a); by simpa [← e] using k ζ _ x y)⟩

theorem eventually_pow_le (k : ℕ) : ∀ᶠ j : ℝ in atTop, j ^ k ≤ exp j :=
  (isLittleO_pow_exp_atTop (n := k)).eventuallyLE.mono fun _ h => (le_abs_self _).trans (h.trans (abs_exp _).le)

theorem eventually_sizes {b ε : ℝ} {w : ℕ} (l : 4 ≤ N) (r : 0 ≤ ρ) (k : N ^ 3 * (8 * ρ + 4) ≤ b) (h : 4 * b ≤ w) (e : ε ∈ Ioc 0 (1 / 10000)) :
    ∀ᶠ j : ℕ in atTop, Sizes N ρ b w ε j j := by
  filter_upwards [eventually_cast_ge ((w / ε) ^ 80), eventually_cast_ge (exp ρ), eventually_cast_ge 1, (eventually_pow_le 300).natCast_atTop] with j a b c d
  exact ⟨l, r, k, h, e, a, b, c, le_rfl, d⟩

instance hasProbes_of_averaging [Averaging L] [HasCurves T] : HasPreliminaryModels T where
  fine a := by
    obtain ⟨Z₁, q, triv, cov⟩ := exists_trivial T
    refine ⟨(a + 2) * 3 + 2, fun c big e pos => ⟨(c + e) * 80 * 100, ?_⟩⟩
    filter_upwards [((tendsto_pow_atTop (n := (c + e) * 80) (by positivity)).eventually cov).natCast_atTop, eventually_cast_ge 10000,
      (eventually_pow_le ((c + e) * 80 * 300)).natCast_atTop, (tendsto_sqrt_atTop.eventually (eventually_pow_le (2 * (a + 2)))).natCast_atTop]
      with j cov l x y H m f S cS
    have one : (1 : ℝ) ≤ j := by linarith
    have lg := log_le_self j.cast_nonneg
    have le := le_self_pow₀ (n := (c + e) * 80) one (by positivity)
    rw [← Nat.cast_pow] at cov; rw [pow_mul, sq_sqrt j.cast_nonneg] at y
    refine (Cover.exists_background_marking (N := j ^ (a + 2)) (ρ := log j) (b := j ^ ((a + 2) * 3 + 2)) (w := j ^ c) (ε := ((j : ℝ) ^ e)⁻¹) (j := j) (x := 1) (y := 0)
      (η := ((j : ℝ) ^ a)⁻¹) (cov _ (by positivity)) ⟨?_, by positivity, ?_, ?_, ⟨by positivity, ?_⟩, by simp [pow_mul, pow_add],
        by simpa [exp_log (one_pos.trans_le one)], one, by simpa, by simpa [← pow_mul]⟩ f.tame (marking_mono f.1 (le_self_pow₀ one (by positivity)) le_rfl)
      (even_of_steady f.steady (by simp [exp_nonneg]) fun u k => ⟨u, k.2.1, k.2.2, fun _ => rfl⟩) (by simp) ?_ cS).imp fun κ k t => ?_
    · linarith [le_self_pow₀ (n := a + 2) one (by positivity)]
    · rw [pow_add _ (_ * 3), pow_mul]; gcongr; nlinarith only [l, lg]
    · grw [Nat.cast_pow, ← pow_le_pow_right₀ one big.nat_succ_le, pow_succ' _ (_ + 2)]; gcongr; linarith
    · grw [← le_self_pow₀ one pos.ne', ← l]; norm_num
    · grw [exp_neg, ← y, lg, pow_add]; field_simp; nlinarith only [l]
    obtain ⟨Y, r, A, p, ⟨e1, e2, e3, e4, -⟩, good, tiles⟩ := k t
    exact ⟨Y, r, A, p, e1, e2, e3, by simp [e4, pow_mul], tiles triv, fun p l => good p l fun u m => triv u (T.pos_inertia p u m)⟩
  steady B η p := by
    obtain ⟨N, N4, NB, Nη⟩ := ((eventually_cast_ge 4).and ((eventually_cast_ge B).and (eventually_cast_ge (16 / η)))).exists
    refine ⟨N ^ 3 * 8, η / 8, by positivity, fun w hw ε hε U n => ⟨100, by norm_num, ?_⟩⟩
    replace hw : 4 * ((N ^ 3 * 8 : ℕ) : ℝ) ≤ w := mod_cast hw
    have ν : 0 < ((ε / w) ^ 20) ^ 4 := by have := hε.1; have : (0 : ℝ) < w := lt_of_lt_of_le (by push_cast; positivity) hw; positivity
    obtain ⟨Z₁, q, W, lie, -, cov⟩ := exists_cover T ⊥ (by simp) bot_le n ν
    choose Y r V _ kill covs using fun p => have := T.normal p; exists_cover T (T.inertia p) (T.isClosed_inertia p) (T.pos_inertia p) n ν
    filter_upwards [eventually_sizes (ρ := 1 / 2) N4 (by norm_num) (by norm_num) hw hε, cov.natCast_atTop,
      (eventually_cofinite.1 (eventually_good T q lie)).eventually_all.2 fun p _ => (covs p).natCast_atTop] with j s cov covs H m tame h st t S p cS
    have hη : 4 * (η / 8 + (2 * (1 / 2) + 1) / N) ≤ η := by grw [← Nη]; field_simp; norm_num
    have hole (ζ) (k : -Z.pos ζ ∈ Icc (-2) (-1)) : m ζ = 0 := by_contra fun n => by linarith [le_of_abs_le (h.support n), k.2]
    replace h := marking_mono h NB le_rfl
    by_cases c : (¬∀ u ∈ T.inertia p, q u = 1) ∧ inertia p ≤ H ∧ ∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ
    · obtain ⟨κ, k⟩ := (covs p c.1).1.exists_background_marking s tame h (even_of_steady st (mem_of_mem_nhds n) fun u k => ((covs p c.1).2 u k.1 k.2.1).imp fun a ⟨x, y⟩ =>
        ⟨x, by simpa [H.mul_mem_cancel_right k.2.2] using c.2.1 (T.galois_inertia p _ y), fun ζ => by simpa [mul_assoc] using c.2.2 _ y (ζ * a)⟩) hole hη cS
      obtain ⟨_, _, A, P, ⟨e1, e2, e3, e4, e5⟩, good, -⟩ := k t
      exact ⟨κ, _, _, A, P, e1, e2, e3, e4, e5, fun l _ => good p l (kill p)⟩
    · obtain ⟨κ, k⟩ := cov.1.exists_background_marking s tame h (even_of_steady st (mem_of_mem_nhds n) fun u k => (cov.2 u k.1 k.2.1).imp fun a ⟨x, y⟩ => by
        obtain rfl := inv_mul_eq_one.1 y; exact ⟨x, k.2.2, fun _ => rfl⟩) hole hη cS
      obtain ⟨_, _, A, P, ⟨e1, e2, e3, e4, e5⟩, good, -⟩ := k t
      exact ⟨κ, _, _, A, P, e1, e2, e3, e4, e5, fun l i => good p l (by_contra fun n => c ⟨n, l, i⟩)⟩
  fixed {B ξ m x y} h hole η p := by
    obtain ⟨N, N4, NB, Nη⟩ := ((eventually_ge_atTop 4).and ((eventually_ge_atTop B).and (eventually_ge_atTop (8 * (2 * |ξ| + 1) / η)))).exists
    replace h := marking_mono h NB (le_abs_self ξ)
    refine ⟨N ^ 3 * (8 * |ξ| + 4), fun ε hε S cS => ?_⟩
    obtain ⟨w, hw⟩ := exists_nat_ge (4 * (N ^ 3 * (8 * |ξ| + 4)))
    have ν : 0 < ((ε / w) ^ 20) ^ 4 := by have := hε.1; have : (0 : ℝ) < w := lt_of_lt_of_le (by positivity) hw; positivity
    obtain ⟨U, n, ev⟩ := exists_even h (by linarith) (abs_nonneg ξ) (by positivity : 0 < η / 8)
    obtain ⟨Z₁, q, W, -, -, cov⟩ := exists_cover T ⊥ (by simp) bot_le n ν
    have nf : NumberField (⊥ : IntermediateField ℚ Qbar) := ⟨⟩
    obtain ⟨j, s, cov, g⟩ := ((eventually_sizes N4 (abs_nonneg ξ) le_rfl hw hε).and
      (cov.natCast_atTop.and (eventually_cast_ge (genus (⊥ : IntermediateField ℚ Qbar))))).exists
    obtain ⟨κ, k⟩ := cov.1.exists_background_marking (η := η) s ⟨⊥, nf, isGalois_bot, IntermediateField.fixingSubgroup_bot, g, by simp⟩ h
      (ev.mono fun u k => let ⟨_, x, y⟩ := cov.2 u k.1 k.2.1; inv_mul_eq_one.1 y ▸ x) hole (by grw [← Nη]; field_simp; norm_num) cS
    exact ⟨κ, _, fun t => let ⟨_, _, A, P, ⟨e1, _, e3, e4, e5⟩, _⟩ := k t; ⟨_, _, A, P, e4, e1, e3, e5⟩⟩

end GaussianFoundations.SlidingFunctions.Cells.Build
end
end

-- SlidingFunctions/RationalRelations/DimensionBound.lean
section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
open Integers (placesOver)
variable {L : Lin} [World L] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ}

theorem eventually_near {s} {b : Fin s → Fin s → ℤ_[ℓ]} (h : LinearIndependent ℤ_[ℓ] b) (v) :
    ∀ᶠ w in 𝓝 v, ∃ e : Fin s → ℤ_[ℓ], w = v + ∑ j, (ℓ * e j) • b j := by
  have d : (of b).det ≠ 0 := fun e =>
    have ⟨w, n, z⟩ := exists_vecMul_eq_zero_iff.2 e
    n (vecMul_injective_iff.2 h (z.trans (zero_vecMul _).symm))
  have d : ℓ * (of b).det ≠ 0 := mul_ne_zero (NeZero.ne _) d
  filter_upwards [Metric.ball_mem_nhds v (norm_pos_iff.2 d)] with w m
  have (j : Fin s) : ℓ * (of b).det ∣ (w - v) j := (ValuationRing.dvd_total _ _).resolve_right fun ⟨e, k⟩ =>
    (mem_ball_iff_norm.1 m).not_ge (by grw [k, norm_mul, e.norm_le_one, norm_le_pi_norm, mul_one])
  choose e k using this
  refine ⟨e ᵥ* (of b).adjugate, eq_add_of_sub_eq' (.trans ?_ (vecMul_eq_sum ((ℓ : ℤ_[ℓ]) • e ᵥ* (of b).adjugate) (of b)))⟩
  rw [smul_vecMul, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, smul_smul]
  exact funext k

theorem Orbit.exists_places (o : Orbit M) {P : GalQ → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∃ U h, MeasurableSet U ∧ h * (placesOver D o.p).real U = 1 ∧
    ∀ v ∈ U, ∃ g, P g ∧ M.form o.i (T.galois (T.θ (o.p, v) ^ o.k)) = M.form o.i (g * o.σ * g⁻¹) := by
  obtain ⟨E, _, l⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar _).1 h
  refine ⟨_, _, (Traces.measurableSet_conjMod T E.fixingSubgroup_isOpen o.F).preimage (f := fun v => T.θ (o.p, v)) (T.measurable_θ.comp (measurable_prodMk_left (x := o.p))),
    inv_mul_cancel₀ (ENNReal.toReal_pos (Traces.measure_conjMod_pos T E.fixingSubgroup_isOpen o.frob).ne' (by simp)).ne',
    fun v ⟨g, m, e⟩ => ⟨g, l m, ?_⟩⟩
  simp only [Coefs.form, Orbit.σ, ← conj_pow, map_pow, act_eq o.good e]

variable [Averaging L] (B : Frame M) [Box T c B]

include B in
theorem exists_point {s : ℕ} (o : Fin (s + 1) → Orbit M) {h : _ → ℝ} (h0 : ∀ j, 0 < h j) {ε : ℝ} (ε0 : 0 < ε) {K : ℕ} (ten : 10 ≤ K) :
    ∀ᶠ N in atTop, ∀ δ, T.IsShift c M δ → IsPlain (K * N) δ → ∃ z ∈ unitBand Z (log (K * N : ℕ) ^ 4), ∃ Y : L.SubspaceFlag, ∀ j,
      Y.height ≤ .ofReal (ε * Z.exp z) ∧ ‖Y‖ ≤ √(M.s + ε) ∧ ∫⁻ v, .ofReal (1 - response v (h j * Z.exp z * D.ord (o j).p v)
        (T.natural c M N (K * N) δ (o j).i (T.θ ((o j).p, v) ^ (o j).k * z⁻¹)) Y) ∂placesOver D (o j).p ≤ .ofReal ε := by
  filter_upwards [eventually_all.2 fun j => Box.prime (T := T) (c := c) (B := B) K _ (o j).k (o j).i (o j).good _ (h0 j) (ε / (s + 1)) (by positivity),
    eventually_gt_atTop M.slack] with N b big δ shift plain
  have l : N + M.slack ≤ K * N := by nlinarith
  have := T.marked_main c B (by omega) l shift.real
  let Y := T.box c B N (K * N) δ 0
  let F (j z) := (Y z).height / .ofReal (Z.exp z) + .ofReal |‖Y z‖ ^ 2 - M.s| + ∫⁻ v, .ofReal (1 - response v (h j * Z.exp z * D.ord (o j).p v)
    (T.natural c M N (K * N) δ (o j).i (T.θ ((o j).p, v) ^ (o j).k * z⁻¹)) (Y z)) ∂placesOver D (o j).p
  have m (j) : Measurable (F j) := by
    have := (T.bddFlags_natural c (by omega) l shift.real (o j).i).1
    have by₁ : SqMeasurable Y := T.sqMeasurable_avg_comp (T.marked_main c B (by omega) l shift.real) (measurable_const (a := (0 : ℝ))) measurable_id'
    have bz : Measurable fun x : Z × L.Place => T.θ ((o j).p, x.2) ^ (o j).k * x.1⁻¹ :=
      ((T.measurable_θ.comp ((measurable_prodMk_left (x := (o j).p)).comp measurable_snd)).pow_const (o j).k).mul measurable_fst.inv
    have bw : Measurable fun x : Z × L.Place => h j * Z.exp x.1 * D.ord (o j).p x.2 :=
      ((Z.continuous_exp.measurable.comp measurable_fst).const_mul (h j)).mul (measurable_ord_comp (D := D) (measurable_const (a := (o j).p)) measurable_snd)
    exact .add ((by₁.height.div Z.continuous_exp.measurable.ennreal_ofReal).add
      (((by₁.norm.pow_const 2).sub_const (M.s : ℝ)).abs.ennreal_ofReal))
      (.lintegral_prod_right ((measurable_const.sub ((this.comp bz).response (by₁.comp measurable_fst) measurable_snd bw)).ennreal_ofReal))
  obtain ⟨z, i, e⟩ := exists_le_setLAverage (μ := volume) (s := unitBand Z (log (K * N : ℕ) ^ 4)) (by simp) (by simp)
    (Finset.measurable_sum .univ fun j _ => m j).aemeasurable
  rw [setLAverage_eq, volume_band_eq_one, div_one, lintegral_finsetSum _ fun j _ => m j] at e
  replace e := e.trans (Finset.sum_le_sum fun j _ => b j (K * N) (by gcongr) (by simp) δ shift plain)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, show ∑ _ : Fin (s + 1), ε / (s + 1) = ε by simp; field_simp] at e
  refine ⟨z, i, Y z, fun j => ?_⟩
  replace e := (Finset.single_le_sum (f := (F · z)) (by simp) (Finset.mem_univ j)).trans e
  refine ⟨?_, le_sqrt_of_sq_le (sub_le_iff_le_add'.1 (le_of_abs_le ((ENNReal.ofReal_le_ofReal_iff ε0.le).1
    (le_of_add_le_right (le_of_add_le_left e))))), le_of_add_le_right e⟩
  rw [ENNReal.ofReal_mul ε0.le, ← ENNReal.div_le_iff_le_mul (by simp) (by simp)]
  exact le_of_add_le_left (le_of_add_le_left e)

include B in
theorem not_coordinate {x : Fin M.s → ℤ_[ℓ]} {α β : ℂ} (cl : ∀ i σ, ∀ᶠ g in 𝓝 1, M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x) (β1 : ‖β‖ ≤ 1)
    (slides : ∀ u : ℂ, T.Slide c M fun _ ζ => (u * (β * (α * Z.pos ζ).exp)).re) {o : Fin (M.s + 1) → Orbit M} {a : _ → ℤ}
    (inj : Function.Injective fun j => (o j).p) (ind : LinearIndependent ℤ_[ℓ] fun j => (Fin.snoc (M.form (o j).i (o j).σ) (a j) : _ → ℤ_[ℓ]))
    {K : ℕ} (ten : 10 ≤ K) {C : ℝ} (large : ℓ ≤ C) : ∀ᶠ N in atTop, ∃ y : ZMod (ℓ ^ (K * N)), ∀ (q : ℤ) (u : ℂ), ‖u‖ ≤ C ^ (K * N) → ∃ j,
      ((ℓ ^ N) ^ 2 : ℝ)⁻¹ < dist (↑(u * (β * (o j).pow α)).re + q • fracPow (K * N) (M.form (o j).i (o j).σ ⬝ᵥ x)) (a j • y.toAddCircle) := by
  have one : (1 : ℝ) < ℓ := mod_cast hℓ.1.one_lt
  have cont (j) : Tendsto (fun g => (Fin.snoc (M.form (o j).i (g * (o j).σ * g⁻¹)) (a j) : _ → ℤ_[ℓ])) (𝓝 1)
      (𝓝 (Fin.snoc (M.form (o j).i (o j).σ) (a j))) :=
    .finSnoc (((continuous_form _).tendsto _).comp (Continuous.tendsto' (by fun_prop) _ _ (by simp))) tendsto_const_nhds
  choose V h meas load conj using fun j => (o j).exists_places T ((cl (o j).i (o j).σ).and ((cont j).eventually (eventually_near ind _)))
  obtain ⟨ε, ε0, gap⟩ : ∃ ε > 0, (√(M.s + 1) + ε * (M.s + 1)) * √(M.s + ε) + ε < M.s + 1 - ε * ∑ j, h j :=
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
      simpa using lt_of_lt_of_eq (a := √(M.s + 1) * √M.s) (by gcongr; simp) (mul_self_sqrt (x := M.s + 1) (by positivity)))).exists_gt
  obtain ⟨n₀, stair⟩ := c.exists_stair ind
  let w (j) := β * (o j).pow α
  have t : Tendsto (fun N : ℕ => c.C * ((1 + ‖w‖) / ℓ ^ N) ^ (3⁻¹ : ℝ) + c.C / √N) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one)).rpow_const (p := 3⁻¹) (by simp)).const_mul c.C).add
      (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [exists_point T c B o (fun j => pos_of_mul_pos_left ((load j).symm ▸ one_pos : 0 < h j * (placesOver D (o j).p).real (V j))
    measureReal_nonneg) ε0 ten, eventually_gt_atTop (M.slack + n₀), t.eventually_le_const ε0,
    (tendsto_id.const_mul_atTop' (r := K) (by omega)).eventually (exists_shift (ℓ := ℓ) Z α (one.le.trans large))] with N point big small shift
  dsimp only [id] at shift
  by_contra! close
  choose q u le close using close
  obtain ⟨U, fin, plain, part⟩ := shift u le
  have shift : T.IsShift c M fun ζ x => (U x * (β * (α * Z.pos ζ).exp)).re :=
    ⟨fin.imp fun _ d _ _ _ e => by simp only [d e], fun _ => by have := Z.continuous_pos; fun_prop, fun _ => slides _⟩
  obtain ⟨z, m, Y, good⟩ := point _ shift (plain β β1)
  obtain ⟨Q, U', off, near⟩ := part _ m
  obtain ⟨γ, new⟩ := exists_coordinate c N M.s Q
  obtain ⟨S, dep⟩ := off.finitary
  obtain ⟨ϱ, y, st, stair⟩ := stair N (by omega) (K * N) (by nlinarith) (Q.digits ∪ S)
  let τ := R.gate γ * R.gate (push 0 (K * N) fun t => q (Q.read t) • x) * R.gate (M.gate 0 (K * N) (T.galois z⁻¹))
  have := crowd (Y := τ • Y) (δ := ε) (S := Z.exp z) inj meas load (fun j => ((T.bddFlags_natural c (N := N) (n := K * N) (by omega) (by nlinarith)
    shift.real (o j).i).comp (g := fun v => T.θ ((o j).p, v) ^ (o j).k * z⁻¹) (((T.measurable_θ.comp (measurable_prodMk_left (x := (o j).p))).pow_const (o j).k).mul_const z⁻¹)).aut τ) st (fun j v => (in_neutral_aut τ).2 (T.neutral_natural c _ _ _ _ _)) ?_
    (exp_pos _) ε0.le (by simpa using (good 0).1) fun j => by simpa only [rampPairing_aut] using (good j).2.2
  · rw [norm_aut] at this
    grw [(good 0).2.1] at this
    exact gap.not_ge (by simpa using this)
  intro j v m
  obtain ⟨g, ⟨same, e, form⟩, conj⟩ := conj j v m
  have pos (t) : U t * (β * (α * Z.pos (T.θ ((o j).p, v) ^ (o j).k * z⁻¹)).exp) = U t / (α * Z.pos z).exp * w j := by
    simp [w, Orbit.pow, T.pos_θ, mul_add, Complex.exp_add, Complex.exp_neg, ← Complex.exp_nat_mul]; ring_nf
  let δ (t) : UnitAddCircle := a j • (Q.read t).toAddCircle + ↑(U' t * w j).re
  have d : DependsOn δ ↑(Q.digits ∪ S) := fun s t e => by
    simp only [δ, Q.dependsOn fun i m => e i (Finset.mem_union_left _ m), dep fun i m => e i (Finset.mem_union_right _ m)]
  refine (d2_triangle ..).trans ((add_le_add ((d2_add_add_le ..).trans ?_) (stair j e δ d)).trans small)
  rw [← form, d2_self, zero_add]
  rw [← new _ (a j) _ (off.comp fun u => ↑(u * w j).re)]
  simp only [τ, mul_smul, d2_aut, Tower.natural, pos]
  rw [c.galois_mark, map_mul T.galois, mul_inv_cancel_right, conj, c.push_mark (Q.finitary.map fun t => q t • x)]
  have ample := M.ample (N := N) (n := K * N) (by omega) (by nlinarith)
  refine le_of_le_of_eq (c.d2_mark_le (ε := (1 + ‖w‖) / (ℓ ^ N) ^ 2) (ample _ _) ?_ ⟨_, d⟩ fun t => ?_) (by congr 2; field_simp)
  · exact (fin.pair Q.finitary).imp fun _ d _ _ e => by simp only [Prod.mk.inj (d e)]
  rw [dotProduct_smul, same, map_zsmul, add_div, one_div, dist_eq_norm]
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le ((dist_eq_norm ..).symm.trans_le (close (Q.read t) j))
    ((QuotientAddGroup.norm_mk_le_norm (m := ((U t / (α * Z.pos z).exp - (u (Q.read t) + U' t)) * w j).re)).trans ?_))
  · simp only [δ, sub_mul, add_mul, Complex.sub_re, Complex.add_re, AddCircle.coe_sub, AddCircle.coe_add, w]; abel
  have : ((ℓ : ℝ) ^ N) ^ 2 ≤ C ^ (K * N) := by grw [← large, ← pow_mul]; exact pow_le_pow_right₀ one.le (by nlinarith)
  rw [le_div_iff₀' (by positivity)]
  grw [Real.norm_eq_abs, Complex.abs_re_le_norm, norm_mul, norm_le_pi_norm w, this, ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (near t)

end GaussianFoundations.SlidingFunctions.Relations
end

-- SlidingFunctions/RationalRelations/CoefficientModule.lean
section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Filter Topology Set Matrix
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {M : Coefs ℓ}

theorem norm_le_of_fracPow {n} {a : ℤ_[ℓ]} (h : ℓ ^ n * ‖fracPow n a‖ < 1) : ℓ ^ n * ‖a‖ ≤ 1 := by
  have p := hℓ.1.pos
  rw [fracPow_apply, ZMod.toAddCircle_apply, ← mul_one (_ / _), AddCircle.norm_div_natCast, one_mul, Nat.cast_pow, mul_div_cancel₀ _ (by positivity),
    Nat.cast_lt_one, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h
  have := (a.toZModPow n).val_lt
  grw [(a.norm_le_pow_iff_mem_span_pow n).2 (PadicInt.ker_toZModPow (p := ℓ) n ▸ (ZMod.val_eq_zero (a.toZModPow n)).1 (by omega))]
  simp [p.ne']

theorem Free.independent {o : Fin M.s → Orbit M} (f : Free o) {b} {a : _ → ℤ} (h : ∀ x, ∃ j, (vecCons b o j).form ⬝ᵥ x ≠ a j) :
    LinearIndependent ℤ_[ℓ] fun j => (Fin.snoc (M.form (vecCons b o j).i (vecCons b o j).σ) (a j) : _ → ℤ_[ℓ]) := by
  let A : Matrix _ _ ℤ_[ℓ] := of fun j => Fin.snoc (M.form (vecCons b o j).i (vecCons b o j).σ) (a j)
  refine linearIndependent_rows_of_det_ne_zero (A := A) fun e => ?_
  obtain ⟨v, n, z⟩ := exists_mulVec_eq_zero_iff.2 ((PadicInt.Coe.ringHom.map_det A).symm.trans (by rw [e, map_zero]))
  replace z (j) : (vecCons b o j).form ⬝ᵥ Fin.init v = -(a j * v (.last _)) := by
    simpa [mulVec, dotProduct, Fin.sum_univ_castSucc, A, eq_neg_iff_add_eq_zero, Orbit.form, Fin.init] using! congrFun z j
  by_cases l : v (.last _) = 0
  · exact n (funext (Fin.lastCases l (congrFun (f.bijective.1 (a₁ := Fin.init v) (a₂ := 0) (funext fun j => by simpa [l] using z j.succ)))))
  · simpa [z, field] using h (-(v (.last _))⁻¹ • Fin.init v)

variable {L : Lin} [World L] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) (c : Lead R)
  [Averaging L] (B : Frame M) [Box T c B] {x : Fin M.s → ℤ_[ℓ]} {α β : ℂ}
include B

theorem exists_relation (cl : ∀ i σ, ∀ᶠ g in 𝓝 1, M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x) (β1 : ‖β‖ ≤ 1)
    (slides : ∀ u : ℂ, T.Slide c M fun _ ζ => (u * (β * (α * Z.pos ζ).exp)).re) {o : Fin (M.s + 1) → Orbit M} {a : _ → ℤ}
    (inj : Function.Injective fun j => (o j).p) (ind : LinearIndependent ℤ_[ℓ] fun j => (Fin.snoc (M.form (o j).i (o j).σ) (a j) : _ → ℤ_[ℓ]))
    {K : ℝ} (K0 : 0 ≤ K) : ∀ᶠ N : ℕ in atTop, ∃ m : _ → ℤ, (∀ j, |(m j : ℝ)| ≤ (ℓ ^ 6) ^ N) ∧ m ⬝ᵥ a ≠ 0 ∧
      K ^ N * ‖∑ j, m j * (M.form (o j).i (o j).σ ⬝ᵥ x)‖ < 1 ∧ K ^ N * ‖∑ j, m j * (β * (o j).pow α)‖ < 1 := by
  have one : (1 : ℝ) < ℓ := mod_cast hℓ.1.one_lt
  have pos := hℓ.1.pos
  have t := tendsto_pow_atTop_atTop_of_one_lt one
  obtain ⟨E, ten, large⟩ := ((eventually_ge_atTop 10).and (t.eventually_gt_atTop (2 * K))).exists
  let w (j) := β * (o j).pow α
  filter_upwards [not_coordinate T c B cl β1 slides inj ind ten (le_self_pow₀ one.le (n := 4 * M.s + 7) (by simp)), eventually_ne_atTop 0,
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_pow_atTop_atTop_of_one_lt hℓ.1.one_lt)).eventually (kronecker (Option (Fin 2)) (Fin (M.s + 1))),
    t.eventually_ge_atTop (2 * ∑ j, ‖w j‖), t.eventually_ge_atTop 2] with N ⟨y, far⟩ N0 kron big two
  set X : ℝ := ℓ ^ (E * N) with hX
  have X0 : 0 < X := by positivity
  have below {i} (l : i ≤ 10) : ((ℓ : ℝ) ^ N) ^ i ≤ X := by rw [← pow_mul']; exact pow_le_pow_right₀ one.le (by gcongr; omega)
  have X2 : 2 ≤ X := two.trans (by simpa using @below 1)
  have small {r : ℝ} (l : X * r ≤ 2) : K ^ N * r < 1 := by
    have : 2 * K ^ N < X := by grw [le_self_pow₀ (one_le_two (α := ℝ)) N0, ← mul_pow, hX, pow_mul]; gcongr
    nlinarith only [this, l, X0, pow_nonneg K0 N]
  by_contra no
  let e : Fin 2 → ℂ := ![1, .I]
  have e1 (i) : ‖e i‖ = 1 := by fin_cases i <;> simp [e]
  have ⟨q, le, near⟩ := kron (fun i j => i.elim (fracPow (E * N) (M.form (o j).i (o j).σ ⬝ᵥ x)) fun i => ↑((e i * w j).re / X))
    (a · • y.toAddCircle) ((ℓ ^ (E * N)) ^ 2) (by positivity) fun m le near => by
      replace le (j) : |(m j : ℝ)| ≤ (ℓ ^ 6) ^ N := mod_cast (le j).trans_eq (show _ = ((ℓ : ℤ) ^ 6) ^ N by simp; ring)
      simp only [Nat.cast_pow, ← hX] at near
      suffices m ⬝ᵥ a = 0 by simp only [smul_smul, ← Finset.sum_smul]; exact smul_eq_zero_of_left this _
      refine by_contra fun n => no ⟨m, le, n, small ((norm_le_of_fracPow ?_).trans one_le_two), small ?_⟩
      · simp only [map_sum, ← zsmul_eq_mul, map_zsmul]
        exact (mul_le_mul_of_nonneg_right (le_self_pow₀ (a := X) (by linarith) two_ne_zero) (norm_nonneg _)).trans_lt (near none)
      have b : 2 * ‖∑ j, m j * w j‖ ≤ X := by
        grw [norm_sum_le_of_le (n := fun j => (ℓ ^ 6) ^ N * ‖w j‖) _ fun j _ => by grw [norm_mul, Complex.norm_intCast, le], ← Finset.mul_sum,
          mul_left_comm, big, ← @below 7 (by simp)]
        exact le_of_eq (by ring)
      have (i : Fin 2) : X * |(e i * ∑ j, m j * w j).re| < 1 := by
        have := near i
        simp only [Option.elim, ← AddCircle.coe_zsmul, ← QuotientAddGroup.mk_sum] at this
        rw [show ∑ j, m j • ((e i * w j).re / X) = (e i * ∑ j, m j * w j).re / X by
          rw [Finset.mul_sum, Complex.re_sum, Finset.sum_div]; congr with j; simp; ring, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2] at this
        · rw [abs_div, abs_of_pos X0] at this; exact lt_of_eq_of_lt (by field_simp) this
        · grw [abs_div, abs_of_pos X0, div_le_iff₀ X0, Complex.abs_re_le_norm, norm_mul, e1, abs_one]; linarith
      grw [Complex.norm_le_abs_re_add_abs_im, mul_add, ← one_add_one_eq_two]
      exact add_le_add (by simpa only [e, cons_val_zero, one_mul] using (this 0).le)
        (by simpa only [e, cons_val_one, cons_val_zero, Complex.I_mul_re, abs_neg] using (this 1).le)
  replace le (i) : |(q i : ℝ)| ≤ X ^ 2 * (X * X ^ (4 * (M.s + 1))) := by
    refine le_trans (b := X ^ 2 * (2 * ((ℓ ^ N) ^ 2) ^ (4 * (M.s + 1)))) ?_ (by gcongr; exact below (by simp))
    simpa using (Int.cast_le (R := ℝ)).2 (le i)
  obtain ⟨j, far⟩ := far (q none) ((∑ i : Fin 2, q i * e i) / X) <| by
    grw [norm_div, Complex.norm_of_nonneg X0.le, norm_sum_le]
    simp only [norm_mul, e1, mul_one, Complex.norm_intCast, Fin.sum_univ_two]
    grw [le, le, ← two_mul, X2, pow_right_comm (ℓ : ℝ) (_ + 7), ← hX]
    exact le_of_eq (by field_simp; ring)
  refine ((inv_lt_iff_one_lt_mul₀' (by positivity)).1 far).not_ge (le_of_eq_of_le ?_ (near j))
  simp only [Function.comp, Nat.cast_pow, Fintype.sum_option, Option.elim, ← AddCircle.coe_zsmul, ← QuotientAddGroup.mk_sum]
  rw [add_comm, div_mul_eq_mul_div, Complex.div_ofReal_re, Finset.sum_mul, Complex.re_sum, Finset.sum_div]
  congr 5 with i; simp [w]; ring

variable [Systems.Densities]

include T c in
theorem rational_class (cl : ∀ i σ, ∀ᶠ g in 𝓝 1, M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x)
    (alg : ∀ o : Orbit M, IsAlgebraic ℚ (fn M o.i (x ·) o.σ)) (φ : ℚ_[ℓ] →+ ℚ) : ∃ y, ∀ o : Orbit M, fn M o.i y o.σ = φ (fn M o.i (x ·) o.σ) :=
  Nearly.linear (fun _ _ _ f off h _ K => (exists_relation T c B (α := 0) (β := 0) cl (by simp) (fun _ => by simp only [zero_mul, mul_zero]; exact (T.sliding c M).zero_mem)
    (f.cons_primes off) (f.independent h) K).mono fun _ ⟨m, l, n, s, _⟩ => ⟨m, l, n, by simpa [fn_coe, PadicInt.norm_def, PadicInt.coe_sum] using s⟩)
      normalised_padic alg φ

theorem rational_pow (re : T.Slide c M fun _ ζ => (α * Z.pos ζ).exp.re) (im : T.Slide c M fun _ ζ => (α * Z.pos ζ).exp.im) :
    (∀ o : Orbit M, IsAlgebraic ℚ (o.pow α)) ∧ ∀ φ : ℂ →+ ℚ, ∃ y, ∀ o : Orbit M, fn M o.i y o.σ = φ (o.pow α) :=
  have h : Nearly fun o : Orbit M => o.pow α := fun _ _ _ f off h _ K => (exists_relation T c B (x := 0) (α := α) (β := 1) (by simp) (by simp)
    (fun u => by simp only [one_mul]; exact sub_mem ((T.sliding c M).smul_mem u.re re) ((T.sliding c M).smul_mem u.im im))
    (f.cons_primes off) (f.independent h) K).mono fun _ ⟨m, l, n, _, s⟩ => ⟨m, l, n, by simpa using s⟩
  ⟨h.isAlgebraic, h.linear normalised_complex h.isAlgebraic⟩

end GaussianFoundations.SlidingFunctions.Relations
end

-- SlidingFunctions/RationalRelations/Main.lean
section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Systems Filter Matrix Function Set Module

theorem exists_int_eq {α : ℂ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (h : ∃ᶠ p : ℕ in atTop, p.Prime ∧ (α * Real.log p).exp ∈ E) :
    ∃ j : ℤ, α = j := by
  obtain ⟨p, mono, h⟩ := extraction_of_frequently_atTop h
  choose prime mem using h
  have int {z} (m : z ∈ E) : IsIntegral ℚ z := (IsIntegral.of_finite ℚ (⟨z, m⟩ : E)).map E.val
  have exp (i) : (Real.log (p i) : ℂ).exp = p i := mod_cast Real.exp_log (Nat.cast_pos.2 (prime i).pos)
  obtain ⟨q, rfl⟩ : ∃ q : ℚ, q = α := by
    by_contra! n
    exact Classic.six_exponentials (((LinearIndependent.pair_iff' (K := ℚ) (y := α) one_ne_zero).2 (by simpa)).restrict_scalars' ℕ)
      (Classic.independent_log (mono.injective.comp Fin.val_injective) fun _ => prime _)
      (Fin.forall_fin_two.2 ⟨fun j => by simpa only [cons_val_zero, one_mul, Function.comp, exp] using isAlgebraic_natCast _, fun j => (int (mem j)).isAlgebraic⟩)
  let w (i) : E := ⟨_, mem i⟩
  have w0 (i) : (w i).1 ≠ 0 := Complex.exp_ne_zero _
  have pow (i) : (w i).1 ^ q.den = p i ^ q.num := by
    rw [← exp, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← mul_assoc]; congr; exact mod_cast q.den_mul_eq_num
  have : NumberField E := {}
  obtain ⟨i, j, n, e⟩ := (Finite.pi' fun _ : E →+* ℂ => (Polynomial.nthRoots q.den (1 : ℂ)).finite_toSet).exists_lt_map_eq_of_forall_mem
    (f := fun i (φ : E →+* ℂ) => φ (w i) / w i) fun i => by
      refine fun φ => (Polynomial.mem_nthRoots q.pos).2 ?_
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (w0 i)), ← map_pow, pow, show w i ^ q.den = p i ^ q.num from (algebraMap E ℂ).injective (by
        rw [map_zpow₀]; exact pow i), map_zpow₀, map_natCast]
  obtain ⟨r, hr : (r : ℂ) = (w i).1 / (w j).1⟩ := mem_bot_of_fixed (int (div_mem (w i).2 (w j).2)) fun τ => by
    have e : τ (w i) / w i = τ (w j) / w j := congrFun e (τ.toRingHom.comp (algebraMap E ℂ))
    rw [map_div₀, div_eq_div_iff (by simpa using w0 j) (w0 j), (div_eq_div_iff (w0 i) (w0 j)).1 e, mul_comm]
  have e : r ^ q.den = (p i / p j) ^ q.num := Rat.cast_injective (α := ℂ) (by push_cast; rw [hr, div_pow, pow, pow, div_zpow])
  have _ (i : ℕ) := Fact.mk (prime i)
  replace e := congrArg (padicValRat (p i)) e
  rw [padicValRat.pow, padicValRat.zpow, padicValRat.div (NeZero.ne _) (NeZero.ne _), padicValRat.self (prime i).one_lt, padicValRat.of_nat,
    padicValNat_primes (mono n).ne] at e
  refine ⟨padicValRat (p i) r, ?_⟩
  rw [Rat.cast_def, div_eq_iff (by simp)]; norm_cast; push_cast at e; linarith

variable [Calculus] [IntegerFacts] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ}
  {M : Coefs ℓ}

omit [IntegerFacts] in
theorem exists_orbit_repr (o : M.IsModuleOfSystem S) (j) : ∃ b : Orbit M, b.i = 0 ∧ ∀ a, (basis S ι).repr a j = a ⬝ᵥ tr S ι b.σ :=
  have ⟨p, σ, g, f, r⟩ := basis_spec j; ⟨⟨⟨p, g.prime⟩, σ, (Links.coefs_good o).2 g, f, 0, 1⟩, rfl, by simpa [Orbit.σ]⟩

theorem finrank_forms [Rationality ℓ] {𝔠} (t : Typed M 𝔠) (one : 𝔠 0 = 1) :
    Module.rank ℚ (Submodule.span ℚ (range fun b : Orbit M => 𝔠 b.i * tr S ι b.σ)) = Fintype.card (MotiveIndex S ι) := by
  classical
  choose o z r using exists_orbit_repr (ι := ι) t.of
  have i : LinearIndependent ℚ fun j => tr S ι (o j).σ := Fintype.linearIndependent_iff.2 fun q e j => by
    have := congr(basis S ι j ⬝ᵥ $e)
    simp only [dotProduct_sum, dotProduct_smul, ← r] at this
    simpa [Finsupp.single_apply] using this
  refine .trans (congrArg (fun V : Submodule ℚ _ => Module.rank ℚ V) (Submodule.span_eq_span (range_subset_iff.2 fun b => ?_)
    (range_subset_iff.2 fun j => Submodule.subset_span ⟨o j, by simp [z, one]⟩))) (rank_eq_card_basis (.span i))
  choose q e using fun j => t.mul_mem (repr_mem (basis_mem j)) b.i _ (b.frobPow t.of)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨q, (dotProductEquiv ℂ _).injective ((basis S ι).ext fun j => ?_)⟩
  simp only [dotProductEquiv_apply_apply, dotProduct_comm _ (basis S ι j), dotProduct_sum, dotProduct_smul, ← r]
  simpa [Finsupp.single_apply, dotProduct, mul_left_comm, mul_assoc] using e j

variable {L : Lin} [World L] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) (c : Lead R)
  [Averaging L]

section
variable (box : ∀ M : Coefs ℓ, M.Integral → ∀ B : Frame M, Box T c B)
include box

omit [IntegerFacts] in
theorem rationality : Rationality ℓ := ⟨fun {M} _ i => have ⟨B⟩ := Frame.nonempty M; have := box M i B; rational_class T c B⟩

variable {S : GaloisData ⊥ ℓ} {α : ℂ} (ι) (o : M.IsModuleOfSystem S) (t : M.t = 0) (re : T.Slide c M fun _ ζ => (α * Z.pos ζ).exp.re)
  (im : T.Slide c M fun _ ζ => (α * Z.pos ζ).exp.im)

include o t re im in
theorem exists_class : ∃ (a : MotiveIndex S ι → ℂ) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E ∧ ∀ b : Orbit M, a ⬝ᵥ tr S ι b.σ = b.pow α ∧ b.pow α ∈ E := by
  have := rationality T c box
  obtain ⟨B⟩ := Frame.nonempty M
  have := box M (IntegerFacts.integral o t) B
  obtain ⟨alg, lin⟩ := rational_pow T c B re im
  choose b _ r using exists_orbit_repr (ι := ι) o
  have key (b' : Orbit M) : ∑ j, (b j).pow α * basis S ι j ⬝ᵥ tr S ι b'.σ = b'.pow α := eval_apply_injective ℚ <| LinearMap.ext fun φ => by
    obtain ⟨y, h⟩ := lin φ
    replace h (b : Orbit M) : fn M 0 y b.σ = φ (b.pow α) := h {b with i := 0}
    obtain ⟨a, is⟩ := exists_central_of_orbits (ι := ι) (x := y) o fun b _ =>
      ⟨by simp, fun g _ => by rw [h, Orbit.σ, ← conj_pow]; exact h {b with F := _, frob := b.frob.conj g}⟩
    have e (b : Orbit M) : φ (b.pow α) = a ⬝ᵥ tr S ι b.σ := by rw [← is, h, map_ratCast]
    refine Rat.cast_injective (.trans ?_ (e b').symm)
    rw [Dual.eval_apply, map_sum, Rat.cast_sum, ← (basis S ι).sum_repr a, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨q, hq : (q : ℂ) = _⟩ := basis_mem j _ (b'.frobPow o)
    rw [smul_dotProduct, ← hq, r, ← e, mul_comm, ← Rat.smul_def, map_smul]; simp [mul_comm]
  refine ⟨∑ j, (b j).pow α • basis S ι j, .adjoin ℚ (range fun j => (b j).pow α),
    IntermediateField.finiteDimensional_adjoin (forall_mem_range.2 fun _ => (alg _).isIntegral), fun b' => ?_⟩
  rw [← key]
  exact ⟨by simp [sum_dotProduct], sum_mem fun j _ => mul_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
    (bot_le (α := IntermediateField ℚ ℂ) (basis_mem j _ (b'.frobPow o)))⟩

include o t re im in
theorem finrank_vectors : Module.rank ℚ (Submodule.span ℚ (range fun b : Orbit M => (tr S ι b.σ, b.pow α))) = Fintype.card (MotiveIndex S ι) := by
  have := rationality T c box
  obtain ⟨a, _, _, h⟩ := exists_class ι T c box o t re im
  refine .trans ?_ ((rank_map_eq (f := LinearMap.id.prod (dotProductBilin ℚ ℚ a)) (fun _ _ => congrArg Prod.fst) _).trans
    (finrank_forms (typed_one o t) rfl))
  rw [Submodule.map_span, ← range_comp]
  exact congrArg (fun f => Module.rank ℚ (Submodule.span ℚ (range f))) (funext fun b => by simp [(h b).1])

theorem tate : Tate T c := ⟨fun {S M α} ι o t re im => by
  obtain ⟨a, E, _, h⟩ := exists_class ι T c box o t re im
  replace h {p σ} (g : S.Good p) (f : IsFrobenius p σ) := h ⟨⟨p, g.prime⟩, σ, (Links.coefs_good o).2 g, f.mod, 0, 1⟩
  simp only [Orbit.pow, Orbit.σ, pow_one] at h
  have good := Links.eventually_good (S := S)
  obtain ⟨j, rfl⟩ := exists_int_eq (((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually good).mono fun p ⟨prime, g⟩ =>
    ⟨prime, (h (g prime) (exists_isFrobenius prime).choose_spec).2⟩)
  have χ := (Operations.cyclo (ι := ι)).mem_adic
  have split {z : ℂ} (n : z ≠ 0) : z ^ j.toNat = z ^ j * z ^ (-j).toNat := by simp only [← zpow_natCast, ← zpow_add₀ n]; congr 1; omega
  have e := eq_of_adic (pow_mem χ j.toNat) (mul_mem (tr_adic a) (pow_mem χ (-j).toNat)) <| (usual_of_eventually good).mono fun p g σ f => by
    simp only [Pi.mul_apply, Pi.pow_apply, split cyclo_ne_zero, (h g f).1, Complex.exp_int_mul]
    simp [Operations.cyclo_frob g.prime g.ne f.mod, Complex.exp_log, g.prime.ne_zero]
  refine ⟨j, rfl, IntermediateField.fixingSubgroup_bot (F := ℚ) (E := Qbar) ▸ (Characters.mem_pieces_iff (S.isChar ι) le_top).2 ⟨?_, ?_⟩⟩
  · convert isIrr_hom (cycloPow ι j); ext; simp
  · suffices cyclo ι ^ j = (a ⬝ᵥ tr S ι ·) from this ▸ (mem_inf a).1
    ext σ
    exact mul_right_cancel₀ (pow_ne_zero _ cyclo_ne_zero) ((split cyclo_ne_zero).symm.trans (congrFun e σ))⟩

end

theorem main (box : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (R : Digits L ℓ) (c : Lead R), ∀ M : Coefs ℓ, M.Integral → ∀ B : Frame M, Box T c B) : Relations :=
  ⟨fun {_ _ ℓ _} S ι => have ⟨_, c, b⟩ := box ℓ; have := rationality T c b; hasRelations S ι⟩

end GaussianFoundations.SlidingFunctions.Relations
end

-- SlidingFunctions/Purity/SatoTateLaw.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Real
open scoped Classical ComplexConjugate
variable {ℓ p : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {f u v : GalQ → ℂ} {H : Subgroup GalQ} {w w' : ℤ}
  [Calculus] [IntegerFacts] [Relations] [Cancellation ℓ]

omit [Calculus] [IntegerFacts] [Relations] in
theorem radius_eq_exp (p : Nat.Primes) : radius p w = exp (w / 2 * log p) := by rw [radius, rpow_def_of_pos (Integers.prime_pos p), mul_comm]

theorem mean_zero (m : IsMotive ι ⊤ u) (h : OfWeight u w) (no : ∀ j, u ≠ cycloPow ι j) : PrimeMean (fun p => u (frobOf p) / radius p w) 0 := by
  obtain ⟨f, s, m⟩ := m
  obtain ⟨S, -, mem⟩ := exists_without s
  have m : u ∈ pieces (⊥ : IntermediateField ℚ Qbar).fixingSubgroup (S.char ι) := by simpa using (mem u).2 ⟨m, no⟩
  obtain ⟨M, of, t⟩ := Links.exists_coefs (r_pos m)
  obtain ⟨n, x, a, e, k⟩ := (S.relations ι).spans of t u m
  have int (j) {p σ} (g : S.Good p) (f : IsFrobMod p σ) : ι (M.form 0 σ ⬝ᵥ x j : ℤ_[ℓ]) = M.int (x j) 0 σ := by
    simp [(k j).1.int 0 (g.frobPow f)]
  have key (j) : PrimeMean (fun p => M.int (x j) 0 (frobOf p) * exp (-(w / 2) * log p)) 0 := by
    obtain ⟨b, c, e⟩ := (k j).2
    simp only [Pi.one_apply, mul_one] at e
    refine (Cancellation.cancels (ι := ι) of t (fun j m => ((mem _).1 m).2 j rfl) (k j).1.integral ((eventually_good S).mono fun p g σ f => ?_)).mean ?_
    · have f' := (isFrobenius_frobOf p.2).mod
      refine congrArg _ (Int.cast_injective (α := ℂ) ?_)
      rw [← int j g f, ← int j g f', e, e]
      refine Finset.sum_congr rfl fun v m => congrArg _ ?_
      simpa using (good_of_mem g (mem_parts.1 m)).frob_pow (by simpa using (isIrr_of_mem (mem_parts.1 m)).isChar.mem_classes) f f' 1
    obtain ⟨C, l⟩ := OfWeight.sum (w := w) (s := parts (⊥ : IntermediateField ℚ Qbar).fixingSubgroup (S.char ι)) (f := fun v => b v • v) fun v _ =>
      if z : b v = 0 then by simpa [z] using .zero else (ofWeight_conjugates m h (c v z).choose_spec).smul _
    refine grows_of_eventually (C := C) ?_
    filter_upwards [l, eventually_good S] with p l g
    have f := (isFrobenius_frobOf p.2).mod
    rw [← Complex.norm_intCast, ← int j g f, e]
    simpa [radius_eq_exp] using l _ f 1
  have := PrimeMean.sum .univ fun j _ => ((key j).map Complex.ofRealCLM).const_mul (a j)
  simp only [map_zero, mul_zero, Finset.sum_const_zero] at this
  refine this.congr ((eventually_good S).mono fun p g => ?_)
  have := e 0 (frobOf p)
  simp only [Pi.one_apply, one_mul, int _ g (isFrobenius_frobOf p.2).mod] at this
  simp only [this, neg_mul, exp_neg, ← radius_eq_exp, Complex.ofRealCLM_apply, Finset.sum_div]
  push_cast
  simp only [div_eq_mul_inv, mul_assoc]

theorem mean_rational (m : IsMotive ι ⊤ u) (h : OfWeight u w) :
    PrimeMean (fun p => u (frobOf p) / radius p w) (mult ⊤ u (cycloPow ι (w / 2))) := by
  rw [m.isIrr.mult_eq]
  by_cases! no : ∀ j, u ≠ cycloPow ι j
  · simpa [(no _).symm] using mean_zero m h no
  obtain ⟨j, rfl⟩ := no
  obtain rfl := h.unique (.cycloPow ι j) m.isIrr
  simp only [Int.mul_ediv_cancel_left _ two_ne_zero, ite_true, Nat.cast_one]
  refine (PrimeMean.const 1).congr ((eventually_primes_iff.2 m.eventually_good).mono fun p g => ?_)
  rw [cycloPow_frob p.2 g.ne (isFrobenius_frobOf p.2).mod, radius_two_mul]
  push_cast
  rw [div_self (zpow_ne_zero _ (mod_cast p.2.ne_zero))]

theorem mean_char [H.FiniteIndex] (c : IsChar H f) (m : ∀ u ∈ pieces H f, IsMotive ι H u) (h : OfWeight f w) :
    PrimeMean (fun p => induce H ⊤ f (frobOf p) / radius p w) (mult H (⇑(cycloPow ι (-(w / 2))) * f) (unit H)) := by
  have d := c.induce le_top
  have : ⇑(cycloPow ι (-(w / 2))) * f = f * dual (cycloPow ι (w / 2)) := by
    funext σ; simp only [Pi.mul_apply, dual, map_inv]; simp [mul_comm]
  rw [this, ← Products.mult_induce c le_top (by simpa using isIrr_hom (H := ⊤) (cycloPow ι (w / 2)))]
  have := PrimeMean.sum (parts ⊤ (induce H ⊤ f)) fun v i => (mean_rational (ι := ι) (by
    obtain ⟨u, a, b⟩ := Multiset.mem_bind.1 (c.pieces_induce le_top ▸ mem_parts.1 i)
    exact (m u a).of_induce le_top b) (h.induce.of_mem d (mem_parts.1 i))).const_mul (mult ⊤ (induce H ⊤ f) v : ℂ)
  convert this using 1
  · nth_rw 1 [← d.sum_parts]; simp [Finset.sum_div, mul_div_assoc]
  · rw [d.map_eq (fun f => (mult ⊤ f (cycloPow ι (w / 2)) : ℂ)) fun x y a b => by simp [a.mult_add b], Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]; rfl

omit [IntegerFacts] [Relations] [Cancellation ℓ] in
theorem twists_iff_eq (m' : IsMotive ι H v) (h : OfWeight u w) (h' : OfWeight v w') : Twists ι u v ↔ v = ⇑(cycloPow ι (-((w + w') / 2) + w')) * u := by
  have := m'.finiteIndex
  refine twists_iff.trans ⟨fun ⟨j, e⟩ => ?_, fun e => ⟨_, e⟩⟩
  have := h'.unique (e ▸ h.twist ι j) m'.isIrr
  rwa [show -((w + w') / 2) + w' = j by omega]

theorem mean_mul (m : IsMotive ι H u) (m' : IsMotive ι H v) (h : OfWeight u w) (h' : OfWeight v w') :
    PrimeMean (fun p => induce H ⊤ (u * conj v) (frobOf p) / radius p (w + w')) (if Twists ι u v then 1 else 0) := by
  obtain ⟨_, ⟨k, _, S, rfl, rfl⟩, i⟩ := id m'
  have d : IsMotive ι _ _ := ⟨_, S.isSystem ι, dual_mem i h'⟩
  have := mean_char (m.isChar.mul d.isChar) (fun _ => m.of_mul d) (h.mul (w' := w') (by convert h'.dual.twist ι w'; ring))
  rw [show ⇑(cycloPow ι (-((w + w') / 2))) * (u * (⇑(cycloPow ι w') * dual v)) = ⇑(cycloPow ι (-((w + w') / 2) + w')) * u * dual v by
    funext σ; simp only [Pi.mul_apply, cycloPow_apply, zpow_add₀ cyclo_ne_zero]; ring, (m.isIrr.twist _).mult_mul_dual m'.isIrr] at this
  simp only [← twists_iff_eq m' h h', Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at this
  refine this.congr ((eventually_good S).mono fun p g => ?_)
  simp only [induce_apply]
  congr 2 with γ
  exact congrArg (u _ * ·) (conj_eq i h' (g.frobPow (by simpa using (isFrobenius_frobOf p.2).mod.conj γ⁻¹))).symm

theorem mean (m : IsMotive ι H u) (h : OfWeight u w) :
    PrimeMean (fun p => induce H ⊤ u (frobOf p) / radius p w) (if Twists ι (unit H) u then 1 else 0) := by
  have e : u * conj (unit H) = u := funext fun σ => by by_cases i : σ ∈ H <;> simp [i, m.isChar.eq_zero]
  have s {u v} : Twists ι u v → Twists ι v u := fun ⟨j, e⟩ => ⟨-j, funext fun σ => by simp [e, zpow_ne_zero j (cyclo_ne_zero (ι := ι) (σ := σ))]⟩
  simpa only [e, add_zero, Iff.intro (s (u := u)) s] using mean_mul m (.unit m.isOpen) h .unit

theorem mean_places {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {len : ℝ}
    (m : IsMotive ι H u) (m' : IsMotive ι H v) (h : OfWeight u w) (h' : OfWeight v w') (l : 0 ≤ len) :
    Tendsto (fun P => ∫ ω, u (T.galois (T.θ ω)) / radius ω.1 w * conj (v (T.galois (T.θ ω)) / radius ω.1 w') ∂Integers.window D len P) atTop
      (𝓝 (if Twists ι u v then len / H.index else 0)) := by
  have := (mean_mul m m' h h').const_mul (H.index : ℂ)⁻¹ len l
  simp only [mul_ite, smul_ite, mul_one, mul_zero, Complex.real_smul, ← div_eq_mul_inv] at this
  refine this.congr' ((Integers.eventually_primesIn ((eventually_primes_iff.2 m.eventually_good).and
    (eventually_primes_iff.2 m'.eventually_good)) len).mono fun P g => ?_)
  have k (p : Nat.Primes) (i) := Densities.integral_places T (p := p) (x := fun σ => u σ * conj (v σ)) m.isOpen
    (m.isChar.mul (m'.isChar.map conj)).mem_classes ((g p i).1.mul ((g p i).2.comp conj)).le (isFrobenius_frobOf p.2).mod
  simp only [map_div₀, Complex.conj_ofReal, div_mul_div_comm]
  rw [integral_places]
  swap; · intro p i; dsimp only; exact (k p i).1.div_const _
  refine Finset.sum_congr rfl fun p i => ?_
  simp only [integral_div, (k p i).2, Complex.real_smul, radius_add p.2, Complex.ofReal_mul, show u * conj v = fun σ => u σ * conj (v σ) from rfl]
  ring

theorem isSystem_part (s : IsSystem ι H f) (w) : IsSystem ι H (weightPart H f w) := by
  obtain ⟨k, _, S, rfl, rfl⟩ := s
  exact isSystem_filter S _ fun _ _ _ m c h => ofWeight_conjugates m h c

theorem pureMotives (ι : ℚ_[ℓ] →+* ℂ) : PureMotives ι where
  exists_weight := by rintro _ u ⟨_, ⟨k, _, S, rfl, rfl⟩, m⟩; exact (ofWeight_of_mem m).imp fun _ h => ⟨weight_nonneg m h, h⟩
  isSystem_part := isSystem_part
  mult_dual := by rintro _ _ u w ⟨k, _, S, rfl, rfl⟩ m h; rw [mul_cyclo_zpow, mult_dual m h]
  mean := mean
  mean_mul := mean_mul
  mean_places T := mean_places T

end GaussianFoundations.SlidingFunctions.Rankin
end
end

-- SlidingFunctions/Purity/Recurrence.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Topology Module Real Finset
open Integers (primesIn mem_primesIn eventually_primesIn)
open scoped Classical
variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {f : GalQ → ℂ} {w : ℤ}

theorem finrank_pow_le [FiniteDimensional ℂ (translates ⊤ f)] (m : ℕ) : finrank ℂ (translates ⊤ (f ^ m)) ≤ (m + 1) ^ finrank ℂ (translates ⊤ f) := by
  let b := finBasis ℂ (translates ⊤ f)
  let x (e : Fin (finrank ℂ (translates ⊤ f)) → Fin (m + 1)) : GalQ → ℂ := ∏ i, (b i).1 ^ (e i).1
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  refine (Submodule.finrank_mono (t := .span ℂ (Set.range x)) (translates_le.2 fun g i => ?_)).trans ((finrank_range_le_card x).trans (by simp))
  have e := congrArg Subtype.val (b.sum_repr ⟨_, translate_mem f i⟩)
  push_cast at e
  change (fun σ => f (σ * g)) ^ m ∈ _
  rw [← e, sum_pow_eq_sum_piAntidiag]
  refine sum_mem fun k h => ?_
  have le (i) : k i < m + 1 := Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (mem_piAntidiag.1 h).1.le)
  have : x (fun i => ⟨k i, le i⟩) ∈ Submodule.span ℂ (Set.range x) := Submodule.subset_span (Set.mem_range_self _)
  simp only [smul_pow, prod_smul, ← nsmul_eq_mul]
  exact nsmul_mem (Submodule.smul_mem _ _ this) _

variable [Calculus] [IntegerFacts] [Relations] [Cancellation ℓ] (s : IsSystem ι ⊤ f) (h : OfWeight f w)

section
include s h

theorem mean_pow (n : ℕ) : PrimeMean (fun p => (tr f p / radius p w) ^ n) (mult ⊤ (f ^ n) (cycloPow ι (n * w / 2))) := by
  have t : IsSystem ι ⊤ (f ^ n) := by simpa using s.pow_mul Operations.one le_rfl n
  have := (mean_char (ι := ι) t.isChar (fun _ m => ⟨_, t, m⟩) (h.pow n)).map Complex.reCLM
  rw [← t.isChar.mult_twist (cycloPow ι (-(n * w / 2))), show ⇑(cycloPow ι (-(n * w / 2))) * ⇑(cycloPow ι (n * w / 2)) = unit ⊤ from
    funext fun σ => by simp [zpow_ne_zero _ (cyclo_ne_zero (ι := ι) (σ := σ))]]
  obtain ⟨S, rfl⟩ := s.exists_rational
  refine this.congr ((eventually_good S).mono fun p g => ?_)
  rw [← one_mul (_ ^ n), induce_mul t.isChar.mem_classes, ← unit_top, induce_unit]
  simp [char_frob g (isFrobenius_frobOf p.2).mod, radius_nat_mul, div_pow, ← Complex.ofReal_pow]

theorem moment_ge (m : ℕ) : dim f ^ (2 * m) ≤ mult ⊤ (f ^ (2 * m)) (cycloPow ι ((2 * m : ℕ) * w / 2)) * (m + 1) ^ finrank ℂ (translates ⊤ f) := by
  have t : IsSystem ι ⊤ (f ^ m) := by simpa using s.pow_mul Operations.one le_rfl m
  have := (Characters.finrank_translates s.isChar le_rfl (by simp)).1
  grw [← finrank_pow_le, (Characters.finrank_translates t.isChar le_rfl (by simp)).2]
  rw [show (2 * m : ℕ) * w / 2 = m * w by simp [mul_assoc], pow_mul', pow_mul', sq (f ^ m), mult_cycloPow t.isChar t.isChar,
    Multiset.map_congr (g := mult ⊤ (f ^ m)) rfl fun u i => ?_, sum_multiset_map_count]
  swap; · rw [← mul_cyclo_zpow, (pureMotives ι).mult_dual t i ((h.pow m).of_mem t.isChar i)]
  have e : dim f ^ m = ∑ u ∈ parts ⊤ (f ^ m), mult ⊤ (f ^ m) u * dim u := Nat.cast_injective (R := ℂ) <| by
    push_cast
    rw [s.isChar.cast_dim, ← Pi.pow_apply, ← congrFun t.isChar.sum_parts 1, Finset.sum_apply]
    exact sum_congr rfl fun u i => by simp [(isIrr_of_mem (mem_parts.1 i)).isChar.cast_dim]
  rw [e]
  simpa [sq, parts, mult] using sum_mul_sq_le_sq_mul_sq (parts ⊤ (f ^ m)) (mult ⊤ (f ^ m)) dim

theorem often_large {a len : ℝ} (pos : 0 ≤ a) (lt : a < dim f) (l : 0 < len) :
    ∃ c > 0, ∀ᶠ P in atTop, c ≤ ∑ p ∈ primesIn len P with a < tr f p.1 / radius p.1 w, log p / p := by
  have r := pos.trans_lt lt
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one (finrank ℂ (translates ⊤ f)) (r := a / dim f) (by positivity) ((div_lt_one r).2 lt))
  obtain ⟨m, k⟩ := eventually_atTop.1 ((lim.eventually_lt_const one_half_pos).and (eventually_ge_atTop 1))
  have one := (k m le_rfl).2
  have k := (k (2 * m + 1) (by omega)).1
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at k
  have big := Nat.cast_le (α := ℝ) |>.2 <| (moment_ge s h (m + 1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _ ≤ 2 * m + 1 by omega) _))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at big
  have bound : ∀ᶠ p : Nat.Primes in cofinite, |tr f p / radius p w| ≤ dim f := by
    obtain ⟨S, rfl⟩ := s.exists_rational
    refine (eventually_good S).mono fun p g => ?_
    rw [abs_div, abs_of_pos (radius_pos p.2 w), div_le_iff₀ (radius_pos p.2 w)]
    exact (Complex.abs_re_le_norm _).trans (s.isChar.norm_le trivial fun z e => (norm_eigen h g (isFrobenius_frobOf p.2).mod z e).le)
  obtain ⟨c, cp, share⟩ := ((mean_pow s h (2 * (m + 1))).add ((mean_pow s h (2 * m + 1)).const_mul (dim f))).share
    (B := dim f ^ (2 * (m + 1)) + dim f * dim f ^ (2 * m + 1)) (t := a ^ (2 * m + 1) * (2 * dim f))
    (bound.mono fun p b => by grw [le_abs_self (_ ^ (2 * (m + 1))), le_abs_self ((_ / _) ^ (2 * m + 1)), abs_pow, abs_pow, b])
    (lt_add_of_lt_of_nonneg (lt_of_mul_lt_mul_right (lt_of_lt_of_le (by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ _ (2 * m + 1)]; nlinarith) big) (by positivity)) (by positivity)) l
  refine ⟨c, cp, ?_⟩
  filter_upwards [share, eventually_primesIn bound len] with P k b
  refine k.trans (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun p i => ?_) fun p _ _ => (Integers.weight_pos p).le)
  have b := abs_le.1 (b p i)
  generalize tr f p / radius p w = t at b
  contrapose!
  intro le
  calc _ = t ^ (2 * m + 1) * (t + dim f) := by ring
    _ ≤ _ := mul_le_mul ((odd_two_mul_add_one m).pow_le_pow.2 le) (by linarith) (by linarith) (by positivity)

theorem often_near (r : 0 < dim f) (N : Subgroup GalQ) [N.Normal] (o : IsOpen (N : Set GalQ)) {ε len : ℝ} (e : 0 < ε) (l : 0 < len) :
    ∃ c > 0, ∀ᶠ P in atTop, c ≤ ∑ p ∈ primesIn len P with
      frobOf p.1 ∈ N ∧ {z | z ∈ eigen f (frobOf p.1)} ⊆ {z : ℂ | dist (z / radius p.1 w) 1 < ε}, log p / p := by
  have := finiteIndex_of_isOpen o
  have n : (0 : ℝ) < N.index := mod_cast Nat.pos_of_ne_zero this.index_ne_zero
  have t := (s.restrict le_top o).induce le_top
  have eq : induce N ⊤ (unit N * f) = N.index • unit N * f := by rw [induce_mul s.isChar.mem_classes, induce_unit, N.relIndex_top_right]
  have d : dim (induce N ⊤ (unit N * f)) = N.index * dim f := Nat.cast_injective (R := ℂ) (by rw [t.isChar.cast_dim, eq]; simp [s.isChar.cast_dim])
  obtain ⟨c, cp, k⟩ := often_large t h.restrict.induce (a := N.index * max 0 (dim f - ε ^ 2 / 2)) (by positivity)
    (by rw [d]; push_cast; gcongr; exact max_lt (mod_cast r) (sub_lt_self _ (by positivity))) l
  refine ⟨c, cp, ?_⟩
  filter_upwards [k, eventually_primesIn (s.isChar.ofWeight_iff.1 h) len] with P k g
  refine k.trans (sum_le_sum_of_subset_of_nonneg (fun p i => ?_) fun p _ _ => (Integers.weight_pos p).le)
  rw [mem_filter] at i ⊢
  obtain ⟨i, lt⟩ := i
  rw [eq] at lt
  have m : frobOf p ∈ N := by_contra fun m => lt.not_ge (by simp [tr, m]; positivity)
  refine ⟨i, m, fun z (hz : z ∈ eigen f _) => show _ < ε from ?_⟩
  have norm (z) (hz : z ∈ eigen f (frobOf p)) : ‖z / radius p w‖ = 1 := by
    have := radius_pos p.2 w
    simp [g p i _ 1 (isFrobenius_frobOf p.2).mod trivial z (by simpa), abs_of_pos this, this.ne']
  have le := Multiset.single_le_sum (s := (eigen f (frobOf p)).map fun z : ℂ => 1 - (z / radius p w).re)
    (Multiset.forall_mem_map_iff.2 fun z hz => sub_nonneg.2 (norm z hz ▸ Complex.re_le_norm _)) _ (Multiset.mem_map_of_mem _ hz)
  have re : ((eigen f (frobOf p)).map Complex.re).sum = tr f p := (map_multiset_sum Complex.reCLM _).symm.trans (congrArg _ (s.isChar.sum_eigen trivial))
  simp only [Multiset.sum_map_sub, Complex.div_ofReal_re, Multiset.sum_map_div, re, Multiset.map_const', Multiset.sum_replicate,
    s.isChar.card_eigen trivial, nsmul_one] at le
  rw [show tr (N.index • unit N * f) p = N.index * tr f p by simp [tr, m], mul_div_assoc, mul_lt_mul_iff_right₀ n, max_lt_iff] at lt
  refine lt_of_pow_lt_pow_left₀ 2 e.le ?_
  change dist (z / radius p w) 1 ^ 2 < ε ^ 2
  rw [dist_eq_norm, Complex.norm_sub_one_sq_eq_of_norm_eq_one (norm z hz), Complex.div_ofReal_re]
  linarith [lt.2]

end

set_option maxHeartbeats 1600000 in
theorem recurs {S : GaloisData ⊥ ℓ} {M : Coefs ℓ} (of : M.IsModuleOfSystem S) (t : M.t = 0) (h : OfWeight (S.char ι) w) : ∃ Q, M.RecurrenceHypothesis S.r (w / 2) Q := by
  obtain ⟨Q, pure, roots⟩ := exists_pure of h
  have s := isSystem_top S ι
  rw [IntermediateField.fixingSubgroup_bot] at pure roots
  rw [← one_mul (S.char ι), induce_mul s.isChar.mem_classes, ← unit_top, induce_unit, Subgroup.relIndex_self, one_smul, unit_top, one_mul] at roots
  refine ⟨Q, by simpa using pure, Links.r_pos of, IntegerFacts.integral of t, fun {p σ} j g f => ?_, fun E _ ε e len l => ?_⟩
  · have g := (Links.coefs_good of).1 g
    obtain ⟨a, e, -⟩ := IntegerFacts.f_pow g f.mod j
    exact ⟨a, Subtype.ext ((of _).trans e), by rw [← roots p σ g f.mod, ← s.isChar.apply_pow trivial]; simp [GaloisData.char, e]⟩
  let N := E.fixingSubgroup.normalCore
  have := finiteIndex_of_isOpen E.fixingSubgroup_isOpen
  have o : IsOpen (N : Set GalQ) := N.isOpen_of_isClosed_of_finiteIndex (Subgroup.normalCore_isClosed _ E.fixingSubgroup_isClosed)
  obtain ⟨c, cp, k⟩ := often_near s h (by simpa using Links.r_pos of) N o e (half_pos l)
  refine ⟨c, cp, ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right _ (len / 2) tendsto_id).eventually
    (k.and (eventually_primesIn ((eventually_good S).and (eventually_primes_iff.2 (inertia_le_of_isOpen o))) (len / 2)))] with ξ ⟨k, g⟩
  refine le_of_le_of_eq ?_ (finsum_mem_eq_finite_toFinset_sum _ (s := {p | _})
    ((Set.finite_Iic ⌊exp (ξ + len)⌋₊).subset fun p m => by exact Nat.le_floor (le_exp_of_log_le m.2.1.2.le))).symm
  refine k.trans (sum_le_sum_of_injOn (↑) Nat.Primes.coe_nat_injective.injOn (image_subset_iff.2 fun p m => ?_) (fun _ _ => le_rfl) fun _ _ _ => by positivity)
  obtain ⟨i, n, near⟩ := mem_filter.1 m
  have f := (isFrobenius_frobOf p.2).mod
  refine (Set.Finite.mem_toFinset _).2 ⟨(Links.coefs_good of).2 (g p i).1, by have := mem_primesIn.1 i; grind, fun σ f' => ?_,
    roots p _ (g p i).1 f ▸ fun _ m => near m⟩
  obtain ⟨γ, x⟩ := f.exists_conj p.2 f'.mod
  exact Subgroup.normalCore_le _ (by simpa only [mul_inv_cancel_left] using N.mul_mem (Subgroup.Normal.conj_mem _ n γ) ((g p i).2 x))

end GaussianFoundations.SlidingFunctions.Rankin
end
end

-- SlidingFunctions/Purity/Main.lean
section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Rankin
variable [Calculus] [IntegerFacts] [Relations]

theorem Rankin.pureSystem {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] [Cancellation ℓ] (S : GaloisData k ℓ) (ι) :
    PureSystem S ι where
  norm_eigen m h g f i _ e := norm_map_eigen m h g f i e 1
  hasWeight_iff := hasWeight_iff
  conj_eq m h f := by rw [mul_cyclo_zpow, conj_eq m h f]
  conjugates m c := ⟨mult_conjugates m c, fun _ => ⟨fun h => ofWeight_conjugates m h c, fun h =>
    have ⟨_, k⟩ := ofWeight_of_mem m; (ofWeight_conjugates m k c).unique h (isIrr_of_mem c.mem) ▸ k⟩⟩
  pure of h := (exists_pure of h).imp fun _ => And.left
  recurs r h := by
    obtain ⟨S', e, dim, good⟩ := exists_induced S ι
    obtain ⟨M, of, t⟩ := Links.exists_coefs (S := S') (dim ▸ Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) r)
    obtain ⟨Q, k⟩ := recurs (ι := ι) of t (e ▸ h.induce)
    exact ⟨S', M, Q, e, of, t, dim ▸ k, fun p σ g f => ⟨(Links.coefs_good of).2 (good g), e ▸ cast_int ι of (good g) f⟩⟩

theorem Weights.of {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (R : Digits L ℓ) (c : Lead R), Tate T c ∧
      ∀ (S : GaloisData ⊥ ℓ) (M : Coefs ℓ), M.IsModuleOfSystem S → M.t = 0 → Space T c M ∧ MeansSlide T c M ∧ TraceLocalUpperBound T M) : Weights := by
  have (ℓ : ℕ) [Fact ℓ.Prime] : Cancellation ℓ := by obtain ⟨R, c, _, k⟩ := h ℓ; exact cancellation T c k
  exact { motives := pureMotives, system := pureSystem, purity := Rankin.purity, traceFields := Rankin.traceFields }

end GaussianFoundations.SlidingFunctions
end

-- SlidingFunctions/FunctionSpace/Dimension.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {N d : ℕ}

omit [Sheaves L] [Places L] in
theorem Space.exists_stair (d : ℕ) {K B : ℕ} (hK : 0 < K) (hB : 0 < B) : ∃ u : Fin d → Controls ℓ → ℝ, (∀ j, Finitary (u j)) ∧
    ∀ s n, ∃ (ϱ : L.SubspaceFlag) (y : Fin d → L.SubspaceFlag), IsOrthogonalStaircase ϱ y ∧ ∀ (i) (b : Fin s → ℤ_[ℓ]) (f : Fin d → ℝ), Ample (K * B) n b →
      ∑ j, |f j - if i = j then 1 else 0| ≤ 1 / (ℓ ^ B : ℕ) →
        d2 (ϱ + c.mark (K * B) n b fun x => ↑(∑ j, u j x * f j)) (ϱ + y i) ≤ (c.C + 4) / √B := by
  have card : Nat.card (Fin K → Fin d → ZMod (ℓ ^ B)) = ℓ ^ (K * d * B) := by simp; ring
  obtain ⟨U, -⟩ := exists_register (I := ℕ) _ card ∅
  let ext (v : Fin K → Fin d → ZMod (ℓ ^ B)) (a : ℕ) := if h : a < K then v ⟨a, h⟩ else 0
  refine ⟨fun j x => number K (ext (U.read x) · j), fun j => U.finitary.map fun v => number K (ext v · j), fun s n => ?_⟩
  have r := (register ℓ 0 s n).reads
  have r' := r.pair U.reads.controls (register ℓ 0 s n).dependsOn ((dependsOn_inr _).mono (by simp [range_subset_iff]))
  rw [Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le (U.card_eq.symm.trans card)] at r'
  obtain ⟨ϱ, stair, h⟩ := R.exists_stair (k := fun a i x => U.read (x ∘ .inr) a i) (B := B) (by simp) r (by rwa [Fintype.card_fin])
  refine ⟨ϱ, _, stair, fun i b f ample near => ?_⟩
  let X (a x) := head f a (coefficient 0 n b x) (ext (U.read (x ∘ .inr)))
  have v : IsVariable (K * B) (X K) := ample.isVariable (U.finitary.map fun v => (↑(∑ j, number K (ext v · j) * f j) : UnitAddCircle))
  obtain ⟨reads, e⟩ := h i (fun a x => lead (ℓ ^ B) ((ℓ ^ B) ^ a.1 • X a x) + ext (U.read (x ∘ .inr)) a i) fun a x y w k => by
    have : X a x = X a y := by
      simp only [X, head, coefficient_eq_read, w, number]
      congr! 8 with j - a' m
      have l := Finset.mem_range.1 m
      simpa [ext, l.trans a.2] using k ⟨a', l.trans a.2⟩ l j
    simp [this, ext]
  choose carry small eq using fun x (a : Fin K) => exists_block_carry near a.2 (coefficient 0 n b x) (ext (U.read (x ∘ .inr)))
  have o : (1 : ℝ) ≤ K := mod_cast hK
  rw [← e, add_comm ϱ, add_comm ϱ]
  refine (d2_add_le ..).trans ((c.d2_le_of_lead (ε := 4 * √K) v ((R.d2_flag_le_of_carry (e := carry) v.reads_lead reads
    (E := Fintype.piFinset fun _ => .Icc (-2) 2) (by simpa [abs_le] using small) fun x y k e => ?_).trans ?_)).trans ?_)
  · rw [pow_mul']
    exact lead_eq_of_blocks fun a l => (eq x ⟨a, l⟩).trans (.trans congr($k ⟨a, l⟩ + $e ⟨a, l⟩) (eq y ⟨a, l⟩).symm)
  · have two : (2 : ℝ) ≤ ℓ := mod_cast (Fact.out : ℓ.Prime).two_le
    have : logb ℓ 5 ≤ 3 := by grw [logb_le_iff_le_rpow (by linarith) (by simp), ← two]; norm_num
    have : √(K * logb ℓ 5 + 1) ≤ 2 * √K := sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_sqrt K.cast_nonneg]⟩
    simp [logb_pow]; linarith
  · rw [Nat.cast_mul, sqrt_mul K.cast_nonneg]; field_simp; nlinarith [c.C_pos, one_le_sqrt.2 o]

namespace Tower
variable [Averaging L] [Values T] [Ladder T c M] (A : Style M Z)

theorem le_sqrt_coh (h : A.shift = 0) : ∃ C, ∀ᶠ N : ℕ in atTop, (∫ ζ, A.strength ζ) / √M.s - C / √N ≤ √(T.coh c N A) := by
  obtain ⟨B, f⟩ := A.exists_fits
  refine (Ladder.le_norm (T := T) (c := c) (M := M) B).imp fun C l => ?_
  filter_upwards [f, l, eventually_gt_atTop 0] with N f l p
  refine ge_of_tendsto (T.tendsto_atLevel c A p).sqrt (((eventually_ge_atTop (10 * N)).and (eventually_ge_atTop (N + M.slack))).mono fun n k => ?_)
  exact le_of_tendsto_of_tendsto (((T.total_remote A.narrow.confined).div_const _).sub_const _) (T.narrow_remote c A p k.2 0)
    ((tendsto_pos_remote.eventually_ge_atTop _).mono (l n k.1 A f h 0))

theorem sqrt_coh_le {ι : Type} [Fintype ι] (p : 0 < N) {S : ι → Set Z} {δ : ℝ} (m : ∀ i, MeasurableSet (S i)) (cover : ∀ ζ, A.strength ζ ≠ 0 → ∃ i, ζ ∈ S i)
    (h : ∀ᶠ n in atTop, ∃ (ϱ : L.SubspaceFlag) (y : ι → L.SubspaceFlag), IsOrthogonalStaircase ϱ y ∧ ∀ i, ∀ ζ ∈ S i,
      d2 (ϱ + c.mark N n (M.form (A.type ζ) (T.galois ζ)) (A.shift ζ)) (ϱ + y i) ≤ δ) :
    √(T.coh c N A) ≤ √(∑ i, (∫ ζ in S i, A.strength ζ) ^ 2) + δ * ∫ ζ, A.strength ζ := by
  refine le_of_tendsto (T.tendsto_atLevel c A p).sqrt ((h.and (eventually_ge_atTop (N + M.slack))).mono fun n ⟨⟨ϱ, y, s, h⟩, l⟩ => ?_)
  have k := A.narrow.confined
  obtain ⟨K, d⟩ := A.narrow.finitary
  simp only [← integral_indicator (m _)]
  refine le_of_tendsto_of_tendsto' (T.narrow_remote c A p l 0) ((tendsto_finsetSum _ fun i _ => (T.total_remote (k.indicator (m i))).pow 2).sqrt.add
    ((T.total_remote k).const_mul δ)) fun z => T.avg_bessel ⟨?_, 1, fun _ => c.norm_mark_le ..⟩ k 0 z A.nonneg
      (fun _ => c.neutral_mark _ _ _ _) s m cover h
  exact c.measurable_mark (fun _ => M.ample p l ..)
    (A.measurable_ofType fun i => ((M.continuous_residue_form n i).comp (map_continuous T.galois)).measurable) d A.narrow.measurable_shift

theorem card_le_of_slide {φ : Fin d → M.TypeIndex → Z → ℝ} (h : ∀ k, T.Slide c M (φ k))
    (indep : ∀ a : Fin d → ℝ, (∀ τ, ∀ᵐ ζ, ∑ k, a k * φ k τ ζ = 0) → a = 0) : d ≤ M.s := by
  have lim (C : ℝ) : Tendsto (fun n : ℕ => C / √n) atTop (𝓝 0) := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  suffices ∀ B : ℕ, 0 < B → d / √M.s ≤ √d + (c.C + 4) / √B * d by
    have := ge_of_tendsto (((lim _).mul_const _).const_add _) ((eventually_gt_atTop 0).mono this)
    have s : 0 < M.s := Nat.zero_lt_of_lt (show M.t < M.s by simpa using M.independent.fintype_card_le_finrank)
    rw [zero_mul, add_zero, le_sqrt (by positivity) (by simp), div_pow, sq_sqrt (by simp), div_le_iff₀ (by simpa)] at this
    norm_cast at this; nlinarith
  intro B hB
  obtain ⟨ψ, τ, S, span, dis, k⟩ := Space.exists_sets (fun k => (h k).1) indep (ε := 1 / (ℓ ^ B : ℕ)) (by simp [NeZero.pos])
  choose m bd pos near using k
  have slide (j) : T.Slide c M (ψ j) := (Submodule.span_le (p := T.sliding c M)).2 (range_subset_iff.2 h) (span j)
  have on {V : Type} [AddCommMonoid V] (v : Fin d → V) {i ζ} (e : ζ ∈ S i) : ∑ j, (S j).indicator (fun _ => v j) ζ = v i :=
    (Fintype.sum_eq_single i fun j n => indicator_of_notMem (disjoint_right.1 (dis n) e) _).trans (indicator_of_mem e _)
  let κ (ζ) := ∑ j, (S j).indicator (fun _ => (volume.real (S j))⁻¹) ζ
  have cover (ζ) (n : κ ζ ≠ 0) : ∃ i, ζ ∈ S i := (Finset.exists_ne_zero_of_sum_ne_zero n).imp fun _ h => mem_of_indicator_ne_zero h.2
  obtain ⟨W, w⟩ := (Z.lipschitz_pos.isBounded_image (Bornology.isBounded_iUnion.2 bd)).exists_norm_le
  let A : Style M Z := {
    __ := Style.ofStrength κ (0 : M.TypeIndex) (Finset.measurable_sum _ fun j _ => measurable_const.indicator (m j))
      (fun ζ => Finset.sum_nonneg fun j _ => indicator_nonneg (by simp) ζ) ⟨max (∑ j, (volume.real (S j))⁻¹) W, fun ζ =>
        ⟨le_max_of_le_left (Finset.sum_le_sum fun j _ => indicator_le_self' (by simp) ζ),
          fun n => le_max_of_le_right (w _ ⟨ζ, mem_iUnion.2 (cover ζ n), rfl⟩)⟩⟩
    type ζ := ∑ j, (S j).indicator (fun _ => τ j) ζ
    measurable_type := Finset.measurable_sum _ fun j _ => measurable_const.indicator (m j) }
  have vol (i) : volume.real (S i) ≠ 0 := (ENNReal.toReal_pos (pos i).ne' (bd i).measure_lt_top.ne).ne'
  have each (i) : ∫ ζ in S i, A.strength ζ = 1 := (setIntegral_congr_fun (m i) fun ζ e => on _ e).trans (by simp [vol])
  have all : ∫ ζ, A.strength ζ = d := by
    refine (integral_finsetSum .univ fun i _ =>
      (integrableOn_const (C := (volume.real (S i))⁻¹) (bd i).measure_lt_top.ne).integrable_indicator (m i)).trans ?_
    simp [m, vol]
  obtain ⟨C, low⟩ := T.le_sqrt_coh c A rfl
  have up : Tendsto (· * B) atTop atTop := tendsto_id.atTop_mul_const' hB
  rw [← sub_zero (d / √M.s)]
  refine le_of_tendsto (((lim C).comp up).const_sub _) (((up.eventually low).and (eventually_gt_atTop 0)).mono fun K ⟨low, hK⟩ => ?_)
  have p := Nat.mul_pos hK hB
  obtain ⟨u, f, stair⟩ := Space.exists_stair c d hK hB
  have keeps := Finset.univ.sum_induction _ (T.Keeps c M (K * B)) (fun _ _ => .add) .zero fun j _ => (slide j).keeps p (f j)
  have := T.sqrt_coh_le c (A.addShift _ keeps.1) p m cover (δ := (c.C + 4) / √B) <| (eventually_ge_atTop (K * B + M.slack)).mono fun n l =>
    let ⟨ϱ, y, s, h⟩ := stair M.s n
    ⟨ϱ, y, s, fun i ζ e => by simpa [A, Style.ofStrength, Style.addShift, on _ e] using h i _ _ (M.ample p l (τ i) (T.galois ζ)) (near i ζ e)⟩
  rw [keeps.2 (A.shifted_addShift _)] at this
  simp only [Style.addShift] at this
  simpa [all, each] using low.trans this

end GaussianFoundations.SlidingFunctions.Tower
end
end

-- SlidingFunctions/FunctionSpace/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) (M : Coefs ℓ) [Averaging L] [Values T] [Ladder T c M]

instance Tower.space : Space T c M where
  near B := (T.abs_atLevel_sub_coh c M B).imp fun _ h => ⟨h.1, (h.2.and M.eventually_slack).mono fun _ h N p l A f =>
    ⟨_, h.1 N p l A f, (T.atLevel_spec c A p (h.2 N l)).2⟩⟩
  push B h := T.push_integral c B h
  zero := (T.sliding c M).zero_mem
  add := (T.sliding c M).add_mem
  smul a _ := (T.sliding c M).smul_mem a
  translate z _ h := h.translate z
  congr h := h.congr
  exists_continuous {φ} h := by
    suffices ∀ i, ∃ ψ : C(Z, ℝ), φ i =ᵐ[volume] ψ by choose ψ e using this; exact ⟨ψ, e⟩
    refine fun i => exists_continuous_of_translates ((T.sliding c M).map (.proj i)) M.s ?_ ?_ (fun ψ m => ?_) ⟨φ, h, rfl⟩
    · rintro _ ⟨φ, h, rfl⟩; exact ⟨h.1 i, h.2 i⟩
    · rintro _ ⟨φ, h, rfl⟩ z; exact ⟨_, Slide.translate h z, rfl⟩
    · choose φ h e using m
      by_contra n
      exact M.s.not_succ_le_self (T.card_le_of_slide c h fun a z => by_contra fun k => n ⟨a, k, by simpa [← e] using z i⟩)
  finrank_le := by
    let 𝒮 := (T.sliding c M).comap ((ContinuousMap.coeFnLinearMap ℝ).compLeft M.TypeIndex)
    have : Module.rank ℝ 𝒮 ≤ M.s := by
      refine le_of_not_gt fun l => ?_
      obtain ⟨ψ, i⟩ := exists_linearIndependent_of_le_rank (n := M.s + 1) (R := ℝ) (M := 𝒮) (by simpa using l)
      refine M.s.not_succ_le_self (T.card_le_of_slide c (fun k => (ψ k).2) fun a z => funext (Fintype.linearIndependent_iff.1 i a ?_))
      exact Subtype.ext (funext fun τ => DFunLike.coe_injective (volume.eq_of_ae_eq ((z τ).mono fun ζ e => by simpa using e) (map_continuous _) (map_continuous _)))
    have _ := Module.Free.of_divisionRing ℝ 𝒮
    exact ⟨𝒮, Module.rank_lt_aleph0_iff.1 (this.trans_lt Cardinal.natCast_lt_aleph0), Module.finrank_le_of_rank_le this, fun _ => Iff.rfl⟩

theorem Tower.hasCoherence {N : ℕ} (p : 0 < N) : T.HasCoherence c (fun ζ => M.form 0 (T.galois ζ)) N := by
  let A {κ δ} (h : IsNarrow κ δ) : Style M Z := ⟨κ, fun _ => 0, δ, h, measurable_const⟩
  have coh {κ δ} (h : IsNarrow κ δ) : T.coherence c (fun ζ => M.form 0 (T.galois ζ)) N κ δ = T.coh c N (A h) := by simp only [coh, A]
  refine { limits := fun h => ⟨_, coh h ▸ T.tendsto_atLevel c (A h) p, (eventually_ge_atTop _).mono fun n l => (T.atLevel_spec c (A h) p l).1⟩
           pointwise := fun h k => ⟨_, coh h ▸ T.tendsto_atLevel c (A h) p, (eventually_ge_atTop _).mono fun n l =>
             T.tendsto_sq_narrow c (A h) p l (k.mono fun _ k => ⟨k.1, continuousAt_const, k.2⟩) 0⟩
           continuous := fun B h h' b t => ?_
           dense := IsNarrow.dense }
  simp only [coh h, coh (h' _)]
  exact T.tendsto_coh c p ⟨⟨B, b⟩, t.mono fun _ t => ⟨t.1, t.2, .of_forall fun _ => rfl⟩⟩

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Values/Models/Main.lean
section
namespace GaussianFoundations.SlidingFunctions.Cells
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) [HasCurves T] [Averaging L]

theorem hasModels : HasModels T := inferInstance

end GaussianFoundations.SlidingFunctions.Cells
end

