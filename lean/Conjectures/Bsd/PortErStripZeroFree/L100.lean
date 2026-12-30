import Conjectures.Bsd.PortErStripZeroFree.L092
import Conjectures.Bsd.PortErStripZeroFree.L094
import Conjectures.Bsd.PortErStripZeroFree.L097
import Conjectures.Bsd.PortErStripZeroFree.L098

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/NumberFields/Faithful/Conjugation.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields.Faithful
open NumberField IsDedekindDomain HeightOneSpectrum Filter GaussianFoundations.Theta
open Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] (g : K ≃ₐ[ℚ] K)

abbrev onIntegers : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv g.toRingEquiv

def conjPrime : Place K ≃ Place K := equivOfRingEquiv (onIntegers g)

theorem conjPrime_asIdeal (v : Place K) : (conjPrime g v).asIdeal = v.asIdeal.map (onIntegers g) := Ideal.comap_symm ..

@[simp] theorem pnorm_conjPrime (v : Place K) : pnorm (conjPrime g v) = pnorm v := by
  simp only [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ (onIntegers g) (conjPrime_asIdeal g v)).toEquiv).symm

theorem valuation_conjPrime (v : Place K) (x : K) : (conjPrime g v).valuation K (g x) = v.valuation K x := by
  have le (e : 𝓞 K ≃+* 𝓞 K) (v w : Place K) (h : w.asIdeal = v.asIdeal.map e) r : w.intValuation (e r) ≤ v.intValuation r := by
    obtain rfl | n := eq_or_ne r 0; simp
    have k := v.intValuation_if_neg n
    rw [k, intValuation_le_pow_iff_mem, h, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ((v.intValuation_le_pow_iff_mem ..).1 k.le)
  have eq (r : 𝓞 K) : (conjPrime g v).valuation K (g r) = v.valuation K r := by
    refine (valuation_of_algebraMap _ (onIntegers g r)).trans (.trans ((le _ _ _ (conjPrime_asIdeal g v) r).antisymm ?_) (valuation_of_algebraMap ..).symm)
    simpa only [RingEquiv.symm_apply_apply] using le (onIntegers g).symm (conjPrime g v) v
      (by rw [conjPrime_asIdeal]; exact (Ideal.map_of_equiv _).symm) (onIntegers g r)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  simp only [map_div₀, eq]

theorem abs_conjPrime (v : Spot K) (x : K) : Spot.abs ((conjPrime g).optionCongr v) (g x) = v.abs x := by
  cases v with
  | none =>
    have le (g : K ≃ₐ[ℚ] K) x : house (g x) ≤ house x :=
      (pi_norm_le_iff_of_nonneg (house_nonneg x)).2 fun σ => norm_embedding_le_house x (σ.comp g.toRingHom)
    simp [Spot.abs, (le g x).antisymm (by simpa using le g.symm (g x))]
  | some v =>
    simp only [Equiv.optionCongr_apply, Option.map_some, Spot.abs, NumberField.HeightOneSpectrum.adicAbv_def, valuation_conjPrime]
    congr 3; exact congrArg _ (pnorm_conjPrime g v)

variable {g} in
theorem frequently_conjPrime_ne [PrimeFacts K] (ne : g ≠ 1) : ∃ᶠ v in cofinite, conjPrime g v ≠ v := by
  obtain ⟨a, n⟩ : ∃ a, onIntegers g a - a ≠ 0 := by
    contrapose! ne; ext x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    have e (a : 𝓞 K) : g a = a := congrArg Subtype.val (sub_eq_zero.1 (ne a))
    simp [e]
  have few : ∀ᶠ v : Place K in cofinite, onIntegers g a - a ∉ v.asIdeal := by
    simpa [eventually_cofinite] using Ideal.finite_factors (I := .span {onIntegers g a - a}) (by simpa using n)
  intro h
  obtain ⟨B, b⟩ := ((eventually_cofinite.1 (few.and h)).image fun v => (pnorm v : ℝ)).bddAbove
  obtain ⟨x, ⟨⟨v, p⟩, l, -⟩, big⟩ := ((PrimeFacts.exists_prime (K := K) 2 one_lt_two).and (eventually_ge_atTop B)).exists
  refine (big.trans_lt l).not_ge (b ⟨v, fun ⟨out, e⟩ => out ?_, rfl⟩)
  rw [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply] at p
  have := Fact.mk p
  obtain ⟨k, h⟩ := mem_zmultiples_of_prime_card (g := (1 : 𝓞 K ⧸ v.asIdeal)) (g' := Ideal.Quotient.mk _ a) rfl one_ne_zero
  have m : a - k ∈ v.asIdeal := Ideal.Quotient.eq.1 (by simpa using h.symm)
  have := Ideal.mem_map_of_mem (onIntegers g) m
  rw [← conjPrime_asIdeal, not_not.1 e] at this
  simpa using sub_mem this m

theorem admissible_map {ι κ : ℕ → Type} {a : ∀ n, Matrix (ι n) (κ n) K} (h : Admissible a) : Admissible fun n => (a n).map g :=
  let ⟨D, h⟩ := h
  ⟨D.equivMapDomain (conjPrime g).optionCongr, (conjPrime g).optionCongr.surjective.forall.2 fun v n i j => by
    simpa only [Matrix.map_apply, abs_conjPrime, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using h v n i j⟩

def conjLarge : GaussianFoundations.Large K →+* GaussianFoundations.Large K where
  toFun a := ⟨_, admissible_map g a.2⟩
  map_one' := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_one)
  map_zero' := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_zero)
  map_mul' _ _ := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_mul ..)
  map_add' _ _ := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_add ..)

variable {L : Lin} [World L] {𝓜 : LargeMatrices K L}

variable (𝓜) in
def twist : LargeMatrices K L where
  div v := 𝓜.div ((conjPrime g).optionCongr v)
  div_nonneg _ := 𝓜.div_nonneg _
  divisorDegree_div _ := 𝓜.divisorDegree_div _
  div_inf n := 𝓜.div_inf ((Equiv.injective _).ne n)
  site := 𝓜.site
  act := 𝓜.act.comp (conjLarge g)
  graph a := 𝓜.graph (conjLarge g a)
  mem_graph _ := 𝓜.mem_graph _
  on_graph _ := 𝓜.on_graph _
  bdl_graph _ := 𝓜.bdl_graph _
  act_congr h := 𝓜.act_congr (h.mono fun _ => congrArg (Matrix.map · g))
  deg_graph {a D} h := by
    have := 𝓜.deg_graph (a := conjLarge g a) (D := D.equivMapDomain (conjPrime g).optionCongr) <|
      (conjPrime g).optionCongr.surjective.forall.2 fun v c l =>
        (h v c (by simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using l)).mono fun n h i j => (abs_conjPrime ..).trans_le (h i j)
    rwa [Finsupp.linearCombination_equivMapDomain] at this

theorem op_twist {ι κ : Type} [Fintype ι] (a : Big K κ ι) : op (twist g 𝓜) a = op 𝓜 fun n => (a n).map g := by
  have e k i : conjLarge g (block a k i) = block (fun n => (a n).map g) k i := by
    unfold block; split_ifs with h n n
    · rfl
    · exact (n (admissible_map g h)).elim
    · refine (h ?_).elim; convert! admissible_map g.symm n using 0; exact iff_of_eq (congrArg Admissible (by ext; simp))
    · exact map_zero _
  exact AddMonoidHom.ext fun x => funext fun k => Finset.sum_congr rfl fun i _ => (let hCongr1 := e k i; congr(𝓜.act ($hCongr1) (x i)))

def twistLine (X : Line 𝓜) : Line (twist g 𝓜) := ⟨X.pts, X.mark, X.off, X.neutral, X.mark_eq_top⟩
def twistTest (T : Test 𝓜) : Test (twist g 𝓜) := ⟨T.N, T.y, T.isTest, T.off, T.neutral, T.eq_top⟩

theorem twistTest_line (T : Test 𝓜) (x z) : (twistTest g T).line x z = twistLine g (T.line x z) := rfl

@[simp] theorem conjLine_pts (g : K ≃ₐ[ℚ] K) (X : Line 𝓜) : (conjLine g X).pts = X.pts.map g.toEquiv.toEmbedding := rfl
@[simp] theorem conjLine_mark (g : K ≃ₐ[ℚ] K) (X : Line 𝓜) (x) : (conjLine g X).mark x = X.mark (g.symm x) := rfl
theorem value_twistLine (X : Line 𝓜) (m) : (twistLine g X).value m 0 = (conjLine g X).value m 0 := by
  have e b m D : op (twist g 𝓜) (Theta.taylor b m D) = op 𝓜 (Theta.taylor (g b) m D) := by rw [op_twist]; congr; ext; simp [Theta.taylor]
  have s D : (twistLine g X).sections m D = (conjLine g X).sections m D := by
    simp only [Line.sections, conjLine_pts, Finset.inf_map]
    exact Finset.inf_congr rfl fun b _ => by apply GaussianFoundations.Lin.Sub.ext; intro; simp [e, twistLine]
  have t D : (twistLine g X).step m 0 D = (conjLine g X).step m 0 D := by unfold Line.step; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [e, s]
  funext i; simp only [Line.value, t]; simp [twistLine]

end GaussianFoundations.Motives.Fields.Faithful
end
end

-- Motives/NumberFields/Cover/FrobeniusClasses.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open NumberField Filter Topology MeasureTheory Places Integers
variable {L : Lin} [World L] [Sheaves L] [Places L]

section
variable {D : PrimeDivisors L Nat.Primes} {Z : Flow} (θ : Classes D Z) (B : Z → L.Sub Unit)

def Sharp : Prop := ∀ ε > 0, ∃ h > 0, ∀ z, ∀ᶠ p in cofinite,
  placesOver D p {v | ε ≤ thickDist D (p, v) (h * Z.exp z) (B z) (B (z * (θ.cls (p, v))⁻¹))} ≤ .ofReal ε

variable {θ B}

theorem Sharp.crosses (s : Sharp θ B) : θ.Crosses B := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp θ.length)
  obtain ⟨h, h0, k⟩ := s _ (lt_min d e)
  refine ⟨h, h0, fun z => (eventually_primesIn (k z) θ.length).mono fun P k =>
    (window_le (c := .ofReal (min δ ε)) fun p m => le_trans (measure_mono fun v m => ?_) (k p m)).trans ?_⟩
  · simp only [Set.mem_ofPred] at m ⊢; exact (min_le_right δ ε).trans m.2.le
  grw [min_le_left, ← ENNReal.ofReal_mul (by positivity), l]

theorem Sharp.tendsto (s : Sharp θ B) :
    Tendsto (fun x : PrimePlace L => dist (val x.2 (B 1)) (val x.2 (B (θ.cls x)⁻¹))) (likely D) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε e => likely_iff.2 (ENNReal.tendsto_nhds_zero.2 fun η p => ?_)
  obtain ⟨δ, -, d, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
  obtain ⟨h, -, k⟩ := s _ (lt_min (ENNReal.ofReal_pos.1 d) e)
  refine (k 1).mono fun p k => ((measure_mono fun v m => ?_).trans k).trans (by grw [min_le_left, l])
  rw [Set.mem_ofPred, not_lt, Real.dist_0_eq_abs, abs_dist] at m
  exact (min_le_right δ ε).trans (m.trans (le_locDist v _ (B 1) _ |>.trans_eq (by rw [one_mul, thickDist])))

end

namespace Splitting
variable (S : Splitting L)

theorem ae_exists {n} {p : Nat.Primes} {s : Finset (Ideles.Place (layer n))} (h : ∀ 𝔭, 𝔭 ∈ s ↔ (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal) :
    ∀ᵐ v ∂placesOver S.toPrimeDivisors p, ∃ 𝔭 : s, order (S.div p) v = order (S.part n 𝔭) v := by
  have a := (placesOver_ac S.toPrimeDivisors p).ae_le
  filter_upwards [ae_order_pos _ p, a (Probe.ae_order_sum s (S.part_nonneg n)), a (order_smul (L := L) (V := 0) le_rfl le_rfl),
    a (ae_all_iff.2 fun x : s × s => order_inf (S.part_nonneg n x.1) (S.part_nonneg n x.2))] with v pos sum zero inf
  rw [S.sum_part s h] at sum
  obtain ⟨𝔭, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum ▸ pos.ne')
  refine ⟨⟨𝔭, m⟩, sum.trans (Finset.sum_eq_single_of_mem _ m fun 𝔮 k d => ?_)⟩
  have := inf (⟨𝔮, k⟩, ⟨𝔭, m⟩)
  rw [smul_zero, zero_mul] at zero
  rw [S.part_inf d, zero] at this; grind

structure Selects (θ : Classes S.toPrimeDivisors (.prod GalQ)) : Prop where
  full : θ.Full
  isFrobenius (x) : IsFrobenius x.1 (Flow.snd GalQ (θ.cls x))
  above (n) : ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver S.toPrimeDivisors p,
    ∃ 𝔭, IsFrob p 𝔭 (GalQ.res (layer n) (Flow.snd GalQ (θ.cls (p, v)))) ∧ order (S.div p) v ≤ order (S.part n 𝔭) v

theorem exists_selects [PrimeNumbers] : ∃ θ, S.Selects θ := by
  have ex (p : Nat.Primes) : ∃ c : L.Place → Flow.prod GalQ, Measurable c ∧
      (∀ v, (Flow.prod GalQ).pos (c v) = Real.log p ∧ IsFrobenius p (Flow.snd GalQ (c v))) ∧ ∀ n ≤ p.1, ∀ᵐ v ∂placesOver S.toPrimeDivisors p,
        ∃ 𝔭, IsFrob p 𝔭 (GalQ.res (layer n) (Flow.snd GalQ (c v))) ∧ order (S.div p) v ≤ order (S.part n 𝔭) v := by
    obtain ⟨s, hs⟩ := (Ideal.finite_factors (I := .span {(p.1 : 𝓞 (layer p))}) (by simpa using p.2.ne_zero)).exists_finset
    simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at hs
    have (P : s → Prop) : ∃ σ, IsFrobenius p σ ∧ ((∃ 𝔓, P 𝔓) → ∃ 𝔓, P 𝔓 ∧ ∀ n ≤ p.1, ∃ 𝔭, IsFrob p 𝔭 (GalQ.res (layer n) σ) ∧ S.part p 𝔓 ≤ S.part n 𝔭) := by
      obtain ⟨𝔓, h⟩ | h := em (∃ 𝔓, P 𝔓); swap; exact (exists_isFrobenius p.2).imp fun _ f => ⟨f, (h · |>.elim)⟩
      obtain ⟨𝔔, i, ⟨e⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) 𝔓.1.asIdeal
      have m : (p.1 : 𝓞 Qbar) ∈ 𝔔 := by simpa [e] using (hs _).1 𝔓.2
      obtain ⟨σ, f⟩ := Arithmetic.exists_frobenius_at p.2 m
      refine ⟨σ, ⟨𝔔, i, m, f⟩, fun _ => ⟨𝔓, h, fun n l => ?_⟩⟩
      have k : (p.1 : 𝓞 (layer n)) ∈ 𝔔.under _ := by simpa
      exact ⟨⟨𝔔.under _, inferInstance, fun z => p.2.ne_zero (by simpa using z.le k)⟩, ⟨k, fun x => by simpa [GalQ.res_smul] using f _⟩,
        S.part_le l (by rw [e]; rfl)⟩
    choose σ f above using this
    refine ⟨(fun P => (Flow.prod GalQ).real (Real.log p) * Flow.inr GalQ (σ P)) ∘ fun v 𝔓 => order (S.div p) v = order (S.part p 𝔓) v,
      (measurable_of_countable _).comp (Measurable.of_eval fun _ => (measurable_order _).eq (measurable_order _)), by simp [f], fun n l => ?_⟩
    have mono : ∀ᵐ v : L.Place, ∀ P, (∃ 𝔓, P 𝔓) → ∃ (𝔓 : s) (𝔭 : _), P 𝔓 ∧ IsFrob p 𝔭 (GalQ.res (layer n) (σ P)) ∧ order (S.part p 𝔓) v ≤ order (S.part n 𝔭) v :=
      ae_all_iff.2 fun P => eventually_imp_distrib_left.2 fun h => by
        obtain ⟨𝔓, h, k⟩ := above P h
        obtain ⟨𝔭, f, le⟩ := k n l
        exact (order_inf (S.part_nonneg p 𝔓) (S.part_nonneg n 𝔭)).mono fun v e => ⟨𝔓, 𝔭, h, f, by simpa [le] using e⟩
    filter_upwards [S.ae_exists hs, (placesOver_ac _ p).ae_le mono] with v h k
    obtain ⟨𝔓, 𝔭, e, f, le⟩ := k _ h
    exact ⟨𝔭, by simpa using f, e.trans_le le⟩
  choose c m h above using ex
  exact ⟨⟨.univ, fun x => c x.1 x.2, .univ, measurable_from_prod_countable_right m, fun _ => (h ..).1, 1, exists_pos_eventually_le_window_univ _ one_pos⟩,
    most_iff.2 (by simp), fun _ => (h ..).2, fun n => (eventually_primes_iff.2 ((eventually_ge_atTop n).mono fun _ l _ => l)).mono (above · n)⟩

variable {S} {θ : Classes S.toPrimeDivisors (.prod GalQ)} {n : ℕ} {A : ℝ → Gal(layer n/ℚ) → L.Sub Unit}

variable (A) in
def inflate (z : Flow.prod GalQ) : L.Sub Unit := A ((Flow.prod GalQ).pos z) (GalQ.res (layer n) (Flow.snd GalQ z))

omit [Sheaves L] [Places L] in
theorem uniformContinuous_inflate (a : IsFieldCode (S.part n) A) : UniformContinuous (inflate A) := by
  have : ∀ᶠ x : Flow.prod GalQ × _ in uniformity _, GalQ.res (layer n) (Flow.snd GalQ (x.1⁻¹ * x.2)) = 1 := by
    rw [uniformity_eq_comap_inv_mul_nhds_one]
    exact ⟨_, ((layer n).fixingSubgroup_isOpen.preimage (map_continuous (Flow.snd GalQ))).mem_nhds (by simp), fun _ => (GalQ.res_eq_one _).2⟩
  refine fun U u => mem_map.2 ?_
  filter_upwards [this, eventually_all.2 fun g => ((a.uniformContinuous g).comp (Flow.prod GalQ).lipschitz_pos.uniformContinuous).eventually_mem u] with x e h
  simp only [map_mul, map_inv, inv_mul_eq_one] at e
  simpa [inflate, e] using h _

theorem Selects.sharp (s : S.Selects θ) (a : IsFieldCode (S.part n) A) : Sharp θ (inflate A) := fun ε e => by
  classical
  obtain ⟨h, h0, k⟩ := a.congruent (ε * ε / Fintype.card Gal(layer n/ℚ)) (by positivity)
  refine ⟨h, h0, fun z => ?_⟩
  filter_upwards [k, s.above n] with p k above
  obtain ⟨T, hT⟩ := (Ideal.finite_factors (I := .span {(p.1 : 𝓞 (layer n))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at hT
  have t0 := mul_pos (mul_pos h0 (Flow.exp_pos _ z)) (weight_pos p)
  simp only [thickDist, ← mul_assoc]
  generalize et : h * Flow.exp _ z * (Real.log p / p) = t at *
  have c := (uniformContinuous_inflate a).continuous
  refine (placesOver_lt_le (.of_bound (measurable_locDist' (X := fun _ => inflate A z) (Y := fun u => inflate A (z * u⁻¹)) continuous_const (by fun_prop)
    measurable_id ((measurable_order _).const_mul _) (θ.measurable.comp measurable_prodMk_left)).aestronglyMeasurable _
      (.of_forall fun v => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le_card ..))) (fun _ => locDist_nonneg ..) e).trans ?_
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 ?_)
  let Y F := A (Flow.pos _ z - Real.log p) (GalQ.res (layer n) (Flow.snd GalQ z) * F⁻¹)
  let f (x : _ × _) v := order (S.part n x.1) v * locDist v (t * order (S.part n x.1) v) (inflate A z) (Y x.2)
  have i x : Integrable (f x) := integrable_locDist _ _ (integrable_order _) ((measurable_order _).const_mul _)
  have f0 x v : 0 ≤ f x v := mul_nonneg (order_nonneg ..) (locDist_nonneg ..)
  rw [integral_placesOver]
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (order_nonneg ..) (locDist_nonneg ..))
    (integrable_finsetSum {x ∈ T ×ˢ .univ | IsFrob p x.1 x.2} fun x _ => i x) ?_).trans ?_
  · filter_upwards [(ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 above] with v above
    obtain z | pos := (order_nonneg (S.div p) v).eq_or_lt
    · simpa [← z] using Finset.sum_nonneg fun x _ => f0 x v
    obtain ⟨𝔭, F, le⟩ := above (by simpa)
    refine le_trans ?_ (Finset.single_le_sum (a := (𝔭, _)) (fun x _ => f0 x v) (Finset.mem_filter.2 ⟨by simpa [hT] using F.mem, F⟩))
    refine mul_le_mul le ((monotone_locDist _ _ _ (mul_le_mul_of_nonneg_left le t0.le)).trans_eq ?_) (locDist_nonneg ..) (order_nonneg ..)
    simp [inflate, Y, θ.pos_cls, sub_eq_add_neg]
  rw [integral_finsetSum _ fun x _ => i x, Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun x => ddeg (S.part n x.1) * (ε * ε / Fintype.card Gal(layer n/ℚ))) fun x _ => ?_).trans_eq ?_
  · have := S.divisorDegree_part_pos n x.1
    split_ifs with F; swap; positivity
    rw [integral_locDist_mul _ _ (S.part_nonneg _ _) t0]; gcongr
    convert k _ _ F (Flow.pos _ z - Real.log p) (GalQ.res (layer n) (Flow.snd GalQ z) * x.2⁻¹) using 2
    · rw [← et, Real.exp_sub, Real.exp_log (prime_pos p), Flow.exp]; ring_nf
    · simp [inflate]
  · rw [Finset.sum_product_right]; simp [← Finset.sum_mul, ← map_sum, S.sum_part T hT, S.divisorDegree_div, field]

theorem Selects.isCode (s : S.Selects θ) (a : IsFieldCode (S.part n) A) : θ.IsCode (inflate A) :=
  ⟨uniformContinuous_inflate a, FiniteHeight.auxCondition_of_finiteHeight (a.ht_le.imp fun _ h _ => h _ _), (s.sharp a).crosses⟩

end Splitting
end GaussianFoundations.Motives.Fields
end
end

-- Motives/Limits/RampConvergenceInLaw.lean
section
noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
end GaussianFoundations.Motives.SubspaceLimitRule
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set Sheaf Places GaussianFoundations.Flag RampLaws

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y u : GaussianFoundations.Flag α} {S : Finset ℝ} {a b c d : ℝ}

theorem GaussianFoundations.Motives.SubspaceLimitRule.add_eq_sup [CompleteSpace α] (s : y.LawSupportedIn S) (h : y.LawSupportedIn (Icc a b)) (k : u.LawSupportedIn (Icc c d)) (t) :
    (y + u) t = S.sup fun s => y s ⊓ u (t - s) := by
  let T t := S.sup fun s => y s ⊓ u (t - s)
  have up t : T t ≤ (y + u) t := Finset.sup_le fun _ _ => inf_le_add _ _ (by simp)
  have low x x' : y x ⊓ u x' ≤ T (x + x') := by
    obtain e | n := (S.filter (x ≤ ·)).eq_empty_or_nonempty
    · simp [lawSupportedIn_Iio_iff.1 (s.mono fun _ m => not_le.1 (Finset.filter_eq_empty_iff.1 e m))]
    obtain ⟨m, a, l⟩ := Finset.exists_min_image _ id n
    simp only [Finset.mem_filter] at a l
    rw [s.step_eq (s := x) (t := m) fun z i => ⟨fun j => l z ⟨i, j⟩, a.2.trans⟩]
    exact Finset.le_sup_of_le a.1 (inf_le_inf le_rfl (u.antitone (by linarith [a.2])))
  rw [lawSupportedIn_Icc_iff] at h k
  have tame : Flag.Tame T := .of_bounded (a := a + c) (b := b + 1 + (d + 1)) (fun _ _ l => Finset.sup_mono_fun fun _ _ => inf_le_inf le_rfl (u.antitone (by linarith)))
    (by simpa [h.1, k.1] using low a c) (le_bot_iff.1 ((up _).trans ((add_le_sup y u le_rfl).trans (by simp [h.2, k.2]))))
  refine le_antisymm ((add_le_iff (w := ofSteps T tame fun t => Flag.tendsto_rk (.finset_sup_nhds_apply fun s _ => ?_))).2 low t) (up t)
  exact tendsto_const_nhds.inf_nhds ((u.tendsto_lt _).comp ((continuous_sub_right s).continuousWithinAt.tendsto_nhdsWithin fun _ => by simp))

theorem GaussianFoundations.Motives.SubspaceLimitRule.exists_radius (S : Finset ℝ) : ∃ B > 0, ↑S ⊆ Icc (-B) (B : ℝ) := by
  simpa [Real.closedBall_eq_Icc] using S.finite_toSet.isBounded.subset_closedBall_lt 0 0

theorem GaussianFoundations.Motives.SubspaceLimitRule.exists_nodes (S : Finset ℝ) : ∃ c t : (S → Prop) → ℝ, ∀ {G : ℝ → ℝ} {I}, Integrates G I →
    (∀ s t, (∀ x ∈ S, s ≤ x ↔ t ≤ x) → G s = G t) → ∑ j, c j * G (t j) = I := by
  let key (t : ℝ) (s : S) := t ≤ s
  have m j : MeasurableSet (key ⁻¹' {j}) := (show Measurable key by fun_prop) (.singleton j)
  refine ⟨fun j => volume.real (key ⁻¹' {j}), key.invFun, fun {G I} i e => ?_⟩
  rw [← i.2, ← setIntegral_univ, ← show ⋃ j, key ⁻¹' {j} = univ by ext; simp, integral_iUnion_fintype m (pairwise_disjoint_fiber key) fun _ => i.1.integrableOn]
  congr 1 with j
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_congr_fun (m j) fun t k => e _ _ fun x s => iff_of_eq (congrFun ((Function.invFun_eq ⟨t, k⟩).trans k.symm) ⟨x, s⟩)

end

variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] [Places L] [Places L'] {Λ : SubspaceLimitRule 𝒰 L L'}

theorem GaussianFoundations.Motives.SubspaceLimitRule.abs_sum_sub_rampDist (v : L.Place) (a) {y z : L.SubspaceFlag} {B δ : ℝ} {K : ℕ} (p : 0 ≤ δ) (e : K * δ = 2 * B) (h : y.LawSupportedIn (Icc (-B) B))
    (k : z.LawSupportedIn (Icc (-B) B)) :
    |∑ j ∈ .range K, δ * (rampExcess v a y z (j * δ) + rampExcess v a z y (j * δ)) - rampDist v a y z ^ 2 / 2| ≤ δ * (4 * B) := by
  refine le_of_tendsto' ((tendsto_finsetSum _ fun j _ => ((tendsto_rampExcess ..).add (tendsto_rampExcess ..)).const_mul δ).sub
    (((tendsto_rampDist v a y z).pow 2).div_const 2)).abs fun N => ?_
  have small {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc (-B) B)) (k : z.LawSupportedIn (Icc (-B) B)) c :
      excess (rampFlag v N (unit a) y) (rampFlag v N (unit a) z) c ≤ max (2 * B - c) 0 := by
    refine (excess_ramp_ramp_le ..).trans ((integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (integrable_const (max (2 * B - c) 0)) ?_).trans (by simp))
    filter_upwards [ae_fst y z h, ae_snd y z k] with x a b using max_le_max_right _ (by linarith [a.2, b.1])
  have b c := add_le_add (small h k c) (small k h c)
  generalize rampFlag v N (unit a) y = u, rampFlag v N (unit a) z = w at b
  have anti (u w : (Loc v N).SubspaceFlag) : Antitone (excess u w) := fun s t l => integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..)
    (((memLp_sub u w).integrable one_le_two).sub (integrable_const s)).pos_part (.of_forall fun _ => by dsimp; gcongr)
  have pos c : 0 ≤ excess u w c + excess w u c := add_nonneg (by simp) (by simp)
  have q : 0 ≤ 2 * B := e ▸ by positivity
  have r := Joint.abs_riemann_le ((anti u w).add (anti w u)) le_rfl p K
  simp only [zero_add, e, intervalIntegral.integral_of_le q] at r
  rw [(d2_sq_eq_excess u w).2, mul_div_cancel_left₀ _ two_ne_zero, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self (a := 2 * B)) fun c m => le_antisymm ((b c).trans (by clear * - m; grind)) (pos c)]
  refine r.trans ?_
  gcongr; linarith [b 0, pos (2 * B), max_eq_left (sub_nonneg.2 q)]

namespace GaussianFoundations.Motives.SubspaceLimitRule.Over
end GaussianFoundations.Motives.SubspaceLimitRule.Over
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.SubspaceLimitRule GaussianFoundations.Motives.SubspaceLimitRule.Over
variable {V V' μ μ'} (h : Λ.Over V V' μ μ') {Δ : ℝ} {y z : ℕ → L.SubspaceFlag} {y' z' : L'.SubspaceFlag} {S : Finset ℝ}

theorem GaussianFoundations.Motives.SubspaceLimitRule.Over.law_rk_sup {I : Type} (s : Finset I) {X : I → ℕ → L.Sub Unit} {Y : I → L'.Sub Unit} (l : ∀ i, Λ.To (X i) (Y i)) (t : I → ℝ) (p : 0 < Δ) :
    h.joint.Law (fun n v => rk (s.sup fun i => redAt v (Δ * order V v) (X i n) ⊓ twistAt v _ (t i * order V v)))
      fun v => rk (s.sup fun i => redAt v (Δ * order V' v) (Y i) ⊓ twistAt v _ (t i * order V' v)) := h.law_of_near (ι := Unit) p fun ε e => by
  choose B B' m d using fun i => (l i).exists_bundle_approx
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt e (s.card : ℝ)
  have K {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} (o : 0 ≤ V) {B X : I → L.Sub Unit} (b : ∀ i ∈ s, Bdl (B i) ∧ dist (B i) (X i) ≤ δ) :
      ∀ᵐ v, 0 < order V v → |lenTo (s.sup fun i => sheaf (B i) ⊓ ideal (max (t i) 0 • V)) v (Δ * order V v) / (Δ * order V v) -
        rk (s.sup fun i => redAt v (Δ * order V v) (X i) ⊓ twistAt v _ (t i * order V v))| ≤ ε := (ae_hasOrder o).mono fun v o q => by
    have a := mul_pos p q
    rw [← (o.regular q).rk_imAt a, mul_div_cancel_left₀ _ a.ne', imAt_finsetSup]
    refine (abs_rk_sub_le ..).trans (le_trans ?_ lt.le)
    clear lt
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at b
    have e := (o.regular q).imAt_inf_ideal a (o.smul (le_max_right (t i) 0)) (sheaf (B i))
    simp only [Lin.Sub.pow_unit, imAt_sheaf _ _ b.1.1, max_mul_of_nonneg _ _ q.le, zero_mul, ← twistAt_inf, twistAt_eq_top a le_rfl, inf_top_eq] at e
    grw [Finset.sup_cons, Finset.sup_cons, dist_sup_sup, ih b.2, e, dist_inf_inf, Spec.dist_le, b.1.2]; simp; linarith
  refine ⟨_, _, ?_, (s.eventually_all.2 fun i _ => d i δ q).mono fun n k =>
    ⟨h.ae_left.2 (K h.nonneg fun i m => ⟨(k i m).1, (k i m).2.2.1⟩), h.ae_right.2 (K h.nonneg' fun i m => ⟨(k i m).2.1, (k i m).2.2.2⟩)⟩⟩
  clear K lt
  induction s using Finset.cons_induction with
  | empty => exact matched_bot
  | cons i s _ ih =>
    have q := le_max_right (t i) 0
    simpa only [Finset.sup_cons] using ((m i).inf (matched_ideal (smul_div_nonneg q h.nonneg) (smul_div_nonneg q h.nonneg') (smul_mem_divisors h.mem _))).sup ih

private theorem GaussianFoundations.Motives.SubspaceLimitRule.Over.ramp_eq_sup_redAt_inf_twistAt {y : L.SubspaceFlag} (s : y.LawSupportedIn S) (v : L.Place) {B c : ℝ} (b : 0 < B) (p : 0 < Δ) (q : 0 < c) :
    rampFlag v (2 * Δ * B * c) (Δ * c) y 0 = S.sup fun s => redAt v _ (y s) ⊓ twistAt v _ (Δ * (B - s) * c) := by
  obtain ⟨R, -, r⟩ := exists_radius S
  have n : 0 < 2 * Δ * B * c := by positivity
  rw [rampFlag, add_comm, add_eq_sup (s.map _) ((s.mono r).map _) (lawSupportedIn_base n (mul_pos p q))]
  refine Finset.sup_congr rfl fun s _ => ?_
  rw [base_apply n (mul_pos p q)]; congr 2; ring

private theorem GaussianFoundations.Motives.SubspaceLimitRule.Over.law_steps (a : Λ.Stepwise S y y') (b : Λ.Stepwise S z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => rampDist₁ v (Δ * order V v) (y n) (z n)) fun v => rampDist₁ v (Δ * order V' v) y' z' := by
  obtain ⟨B, q, r⟩ := exists_radius S
  have n : 0 < 2 * Δ * B := by positivity
  let t s := Δ * (B - s)
  have l := h.law_rk_sup (S.disjSum S) (X := Sum.elim (fun s n => y n s) fun s n => z n s) (Y := Sum.elim y' z') (Sum.rec a.step b.step) (Sum.elim t t) n
  have e c : 2 * (Δ * c) * B = 2 * Δ * B * c := by ring
  refine ((((l.const_mul 2).sub (h.law_rk_sup S a.step t n)).sub (h.law_rk_sup S b.step t n)).const_mul (2 * B)).congr
    (.of_forall fun k => h.ae_left.2 (.of_forall fun v o => ?_)) (h.ae_right.2 (.of_forall fun v o => ?_))
  · rw [rampDist₁_eq v (mul_pos p o) q ((a.1 k).mono r) ((b.1 k).mono r), e, ramp_eq_sup_redAt_inf_twistAt (a.1 k) v q p o, ramp_eq_sup_redAt_inf_twistAt (b.1 k) v q p o]
    simp only [dist_eq_two_mul_excess, exc, Finset.sup_disjSum, Sum.elim_inl, Sum.elim_inr, t]; ring
  · rw [rampDist₁_eq v (mul_pos p o) q (a.2.mono r) (b.2.mono r), e, ramp_eq_sup_redAt_inf_twistAt a.2 v q p o, ramp_eq_sup_redAt_inf_twistAt b.2 v q p o]
    simp only [dist_eq_two_mul_excess, exc, Finset.sup_disjSum, Sum.elim_inl, Sum.elim_inr, t]; ring

theorem GaussianFoundations.Motives.SubspaceLimitRule.Over.law_rampDist₁ (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => rampDist₁ v (Δ * order V v) (y n) (z n)) fun v => rampDist₁ v (Δ * order V' v) y' z' := by
  have lip {L : Lin} [World L] [Sheaves L] [Places L] (v a) (y z y' z' : L.SubspaceFlag) : |rampDist₁ v a y z - rampDist₁ v a y' z'| ≤ d2 y y' + d2 z z' := by
    refine le_of_tendsto' ((tendsto_rampDist₁ ..).sub (tendsto_rampDist₁ ..)).abs fun N => (dist_dist_dist_le ..).trans (add_le_add ?_ ?_) <;>
      exact (dist_ramp_ramp_le ..).trans (le_of_sq_le_sq ((dist_sq_le ..).trans (by simp)) (d2_nonneg ..))
  exact h.law_of_stepwise a b (fun v => rampDist₁ v (Δ * order V v)) (fun v => rampDist₁ v (Δ * order V' v)) (.of_forall fun v => lip v _)
    (.of_forall fun v => lip v _) fun _ _ _ _ _ a b => h.law_steps a b p

theorem GaussianFoundations.Motives.SubspaceLimitRule.Over.law_rampExcess (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) (c) :
    h.joint.Law (fun n v => rampExcess v (Δ * order V v) (y n) (z n) c) fun v => rampExcess v (Δ * order V' v) y' z' c :=
  (((h.law_rampDist₁ (a.shift (-c)) b p).add (.of_tendsto a.mean)).sub (.of_tendsto b.mean)).comp (Φ := fun x => (x - c) / 2) (by fun_prop)

omit [Sheaves L] [Sheaves L'] [Places L] [Places L'] in
theorem GaussianFoundations.Motives.SubspaceLimitRule.Stepwise.tends (a : Λ.Stepwise S y y') : Λ.Tends y y' :=
  let ⟨B, _, r⟩ := exists_radius S
  ⟨fun _ e => ⟨B ^ 2, .of_forall fun n => (integral_nonpos_of_ae (Eventually.mono (a.1 n) fun _ m =>
    max_le (sub_nonpos.2 (sq_le_sq' (r m).1 (r m).2)) le_rfl)).trans e.le⟩, .of_forall a.step⟩

theorem GaussianFoundations.Motives.SubspaceLimitRule.Over.law_rampDist (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => rampDist v (Δ * order V v) (y n) (z n)) fun v => rampDist v (Δ * order V' v) y' z' := by
  have lip {L : Lin} [World L] [Sheaves L] [Places L] (v a) (y z y' z' : L.SubspaceFlag) : |rampDist v a y z - rampDist v a y' z'| ≤ d2 y y' + d2 z z' :=
    le_of_tendsto' ((tendsto_rampDist ..).sub (tendsto_rampDist ..)).abs fun N =>
      (dist_dist_dist_le (Sq.mk _) ⟨_⟩ ⟨_⟩ ⟨_⟩).trans (add_le_add (d2_ramp_ramp_le ..) (d2_ramp_ramp_le ..))
  refine h.law_of_stepwise a b (fun v => rampDist v (Δ * order V v)) (fun v => rampDist v (Δ * order V' v)) (.of_forall fun v => lip v _)
    (.of_forall fun v => lip v _) fun S y z y' z' a b => ?_
  suffices h.joint.Law (fun n v => rampDist v (Δ * order V v) (y n) (z n) ^ 2 / 2) fun v => rampDist v (Δ * order V' v) y' z' ^ 2 / 2 by
    simpa using this.comp (Φ := fun x => √(x * 2)) (by fun_prop)
  obtain ⟨B, q, r⟩ := exists_radius S
  refine .of_near fun ε e => ?_
  obtain ⟨K, pos, small⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat (2 * B)).mul_const (4 * B)).eventually_le_const (u := ε) (by simpa))).exists
  have d : 0 ≤ 2 * B / K := by positivity
  have k : K * (2 * B / K) = 2 * B := by field_simp
  refine ⟨_, _, ?_, .of_forall fun n => .of_forall fun v => (abs_sum_sub_rampDist v _ d k ((a.1 n).mono r) ((b.1 n).mono r)).trans small,
    .of_forall fun v => (abs_sum_sub_rampDist v _ d k (a.2.mono r) (b.2.mono r)).trans small⟩
  exact .sum fun j _ => ((h.law_rampExcess a.tends b.tends p _).add (h.law_rampExcess b.tends a.tends p _)).const_mul _

private theorem GaussianFoundations.Motives.SubspaceLimitRule.Over.law_response_of_stepwise (a : Λ.Stepwise S y y') (b : Λ.Stepwise S z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => response v (Δ * order V v) (y n) (z n)) fun v => response v (Δ * order V' v) y' z' := by
  suffices l : ∀ t, h.joint.Law (fun n v => response v (Δ * order V v) (y n) (ind (z n t))) fun v => response v (Δ * order V' v) y' (ind (z' t)) by
    obtain ⟨c, t, e⟩ := exists_nodes (insert 0 S)
    have K {L : Lin} [World L] [Sheaves L] [Places L] (v a y) {z : L.SubspaceFlag} (k : z.LawSupportedIn S) := e (integrates_rampPairing v a y z) fun s t e => by
      rw [Finset.forall_mem_insert] at e; simp only [k.step_eq e.2, e.1]
    refine .congr ?_ (.of_forall fun n => .of_forall fun v => K v _ _ (b.1 n)) (.of_forall fun v => K v _ _ b.2)
    refine .sum fun j _ => ((l _).sub (.of_tendsto ?_)).const_mul _
    split; exacts [a.tends.mean, tendsto_const_nhds]
  intro τ
  obtain ⟨B, q, r⟩ := exists_radius S
  have n : 0 < 2 * Δ * B := by positivity
  let t s := Δ * (B - s)
  have l := h.law_rk_sup (S.disjSum {τ}) (X := Sum.elim (fun s n => y n s) fun s n => z n s) (Y := Sum.elim y' z') (Sum.rec a.step b.step) (Sum.elim t 0) n
  have e c : 2 * (Δ * c) * B = 2 * Δ * B * c := by ring
  have inf {L : Lin} [Ranked L] (X Y : L.Sub Unit) := eq_sub_of_add_eq' (rk_sup_add_inf X Y)
  refine (((((h.law_rk_sup S a.step t n).sub l).const_mul 2).add (.of_tendsto (b.step τ).tendsto_rk)).const_mul B).congr
    (.of_forall fun k => h.ae_left.2 (.of_forall fun v o => ?_)) (h.ae_right.2 (.of_forall fun v o => ?_))
  · rw [response_ind_eq_lenIn_ramp v (mul_pos p o) q ((a.1 k).mono r), e, ramp_eq_sup_redAt_inf_twistAt (a.1 k) v q p o, lenIn, inf]
    simp only [Finset.sup_disjSum, Finset.sup_singleton, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, twistAt_eq_top (mul_pos n o) le_rfl, inf_top_eq, Spec.rk_eq, t]; ring
  · rw [response_ind_eq_lenIn_ramp v (mul_pos p o) q (a.2.mono r), e, ramp_eq_sup_redAt_inf_twistAt a.2 v q p o, lenIn, inf]
    simp only [Finset.sup_disjSum, Finset.sup_singleton, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, twistAt_eq_top (mul_pos n o) le_rfl, inf_top_eq, Spec.rk_eq, t]; ring

theorem GaussianFoundations.Motives.SubspaceLimitRule.Over.law_response_of_tends (a : Λ.Tends y y') (b : Λ.Tends z z') (p : 0 < Δ) :
    h.joint.Law (fun n v => response v (Δ * order V v) (y n) (z n)) fun v => response v (Δ * order V' v) y' z' := .of_near fun ε e => by
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt e (‖y'‖ + ‖z'‖ + 2)
  have K {L : Lin} [World L] [Sheaves L] [Places L] (v a) {u w y z : L.SubspaceFlag} (d : d2 u y ≤ min δ 1) (k : d2 w z ≤ min δ 1)
      (n : ‖y‖ + ‖z‖ ≤ ‖y'‖ + ‖z'‖ + 1) : |response v a u w - response v a y z| ≤ ε := by
    rw [le_min_iff] at d k
    have : ‖w‖ ≤ ‖z‖ + 1 := by linarith [abs_le.1 (Flag.abs_norm_sub_le w z)]
    have := y.norm_nonneg; have := w.norm_nonneg
    grw [abs_sub_le _ (response v a y w), abs_rampPairing_sub_left, abs_rampPairing_sub_right, rampDist_le_l2Dist, d.1, k.1]; nlinarith
  obtain ⟨u, u', s, d, d'⟩ := a.exists_round (lt_min q one_pos)
  obtain ⟨w, w', t, k, k'⟩ := b.exists_round (lt_min q one_pos)
  obtain ⟨S, s, t⟩ := (s.and t).exists
  exact ⟨_, _, h.law_response_of_stepwise s t p, (d.and (k.and ((a.norm.add b.norm).eventually_le_const (lt_add_one _)))).mono fun n l =>
    .of_forall fun v => K v _ l.1 l.2.1 l.2.2, .of_forall fun v => K v _ d' k' (by simp)⟩

end
end
end
end

-- Motives/Readings/Splitting/Opposite.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology Lin.Sub Lin.Map Function
variable {L L' : Lin} [World L] [World L'] (swaps : (Neutral : Class L).HasSwaps) {X : L.Sub Unit} {ε r : ℝ}
include swaps

theorem exists_across (X Z : L.Sub Unit) (l : rk X * rk Z < r) : ∃ f : End L, Neutral.HasMap f ∧ Injective f ∧ rk (f.preimage X ⊓ Z) ≤ r := by
  obtain ⟨g, i⟩ := exists_indep Z X
  obtain ⟨θ, G, Y, n, -, e, y, d⟩ := swaps g ∅ (by simp) (by simp) X _ (sub_pos.2 l)
  let f : End L := ⟨fun x i => θ.symm (x i), G.relSymm, fun x y => by simp [Lin.Sub.Rel, relSymm, e, funext_iff, Unique.forall_iff, θ.symm_apply_eq]⟩
  have ap x : f x = fun i => θ.symm (x i) := rfl
  have gr : f.graph = G.relSymm := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Lin.Map.mem_graph, ap, relSymm, e, funext_iff, Unique.forall_iff, θ.symm_apply_eq]
  refine ⟨f, by rw [Class.HasMap, gr]; exact Neutral.comap n, θ.symm.injective.comp_left, ?_⟩
  rw [show f.preimage X = Y by apply GaussianFoundations.Lin.Sub.ext; intro; simp [ap, y]]
  have := (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((excess_inf_right_le Y (perm g X) Z).trans (excess_le_dist₂ ..)))
  rw [i.symm.rk_inf, Emb.rk_eq] at this; linarith

theorem exists_diagonal (l : rk X < r) (n : ℕ) : ∃ Y : L.Sub Unit, Neutral Y ∧ rk Y = 1 / (n + 1) ∧ rk (X ⊓ Y) ≤ r ^ (n + 1) * rk Y := by
  have p := (rk_nonneg X).trans_lt l
  have ex (n : ℕ) : ∃ f : Fin n → End L, (∀ j, Neutral.HasMap (f j) ∧ Injective (f j)) ∧ rk (inter fun j => (f j).preimage X) ≤ r ^ n := by
    induction n with
    | zero => exact ⟨0, by simp, by simpa using rk_le_one _⟩
    | succ n h =>
      obtain ⟨f, h, k⟩ := h
      obtain ⟨g, a, b, c⟩ := exists_across swaps (r := r ^ (n + 1)) X (inter fun j => (f j).preimage X) (by grw [k, pow_succ']; gcongr; simp)
      exact ⟨Fin.cons g f, by simp [Fin.forall_fin_succ, *], le_trans (rk_mono fun x => by simp [Fin.forall_fin_succ]) c⟩
  obtain ⟨f, h, k⟩ := ex (n + 1)
  obtain ⟨S, s, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on (tuple f).range))
  obtain ⟨Φ, P, b, z, φ⟩ := exists_fresh_packing L (Fin (n + 1) × Unit) s
  have e : rk (pack Φ (tuple f).range) = 1 / (n + 1) := by
    rw [P.rk_pack ⟨S, o', φ⟩, rk_image_eq _ _ fun x y e => (h 0).2 (funext fun i => congrFun e (0, i))]; simp
  refine ⟨_, Neutral.pack ⟨b, z⟩ ((Class.HasMap.tuple fun j => (h j).1).image Neutral.top), e, ?_⟩
  have i := P.packs.pack_inf_pow (On.indep_compl o φ).symm (tuple f).range
  rw [pow_unit] at i
  rw [e, inf_comm, ← i, P.rk_pack ⟨S, (On S).inf o' ((On S).pow o), φ⟩, ← image_preimage, mul_one_div]
  refine div_le_div₀ (by positivity) ((rk_image_le ..).trans (le_trans (rk_mono fun x m => ?_) k)) (by positivity) (by simp)
  exact mem_inter.2 fun j => mem_preimage.2 (mem_pow.1 (mem_preimage.1 m) (j, ()))

theorem exists_near_compl (x : Neutral X) (p : 0 < ε) : ∃ Y, Neutral Y ∧ rk (X ⊓ Y) ≤ ε ∧ 1 - ε ≤ rk (X ⊔ Y) := by
  obtain l | l := le_or_gt 1 ε; exact ⟨⊥, by simp, by simp [p.le], le_trans (by simpa) (rk_nonneg _)⟩
  have q := sub_pos.2 l
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one p (sub_lt_self 1 p)
  replace h : (1 - ε) ^ (n + 1) ≤ ε := (pow_le_pow_of_le_one q.le (by linarith) n.le_succ).trans h.le
  have ex (k : ℕ) : ∃ Y, Neutral Y ∧ rk (X ⊓ Y) ≤ ε * rk Y ∧ (1 - ε ≤ rk (X ⊔ Y) ∨ k * ((1 - ε) * (1 / (n + 1))) ≤ rk (X ⊔ Y)) := by
    induction k with
    | zero => exact ⟨⊥, by simp⟩
    | succ k ih =>
      obtain ⟨Y, y, a, b⟩ := ih
      by_cases c : 1 - ε ≤ rk (X ⊔ Y); exact ⟨Y, y, a, .inl c⟩
      obtain ⟨Z, z, e, d⟩ := exists_diagonal swaps (not_le.1 c) n
      replace d := d.trans (mul_le_mul_of_nonneg_right h (rk_nonneg Z))
      have m := rk_sup_add_inf (X ⊔ Y) Z
      rw [sup_assoc] at m
      refine ⟨Y ⊔ Z, Neutral.sup y z, ?_, .inr ?_⟩
      · linarith [rk_sup_add_inf X Y, rk_sup_add_inf X (Y ⊔ Z), mul_le_mul_of_nonneg_left (rk_sup_le Y Z) q.le]
      · rw [← e] at b ⊢; push_cast; linarith [b.resolve_left c]
  obtain ⟨k, g⟩ := exists_lt_nsmul (show 0 < (1 - ε) * (1 / (n + 1)) by positivity) 1
  obtain ⟨Y, y, a, b⟩ := ex k
  exact ⟨Y, y, a.trans (mul_le_of_le_one_right p.le (rk_le_one _)), b.resolve_right fun b => g.not_ge (by simpa using b.trans (rk_le_one _))⟩

theorem exists_near_opposite {y : L.SubspaceFlag} (h : y.In (Neutral ·)) (s : Finset ℚ) (p : 0 < ε) :
    ∃ Z : ℝ → L.Sub Unit, Monotone Z ∧ (∀ t, Neutral (Z t)) ∧ (∀ t, rk (y t ⊓ Z t) ≤ ε) ∧ ∀ t ∈ s, 1 - ε ≤ rk (y t ⊔ Z t) := by
  induction s using Finset.induction_on_max generalizing ε with
  | empty => exact ⟨⊥, monotone_const, by simp [p.le]⟩
  | insert a s lt ih =>
    obtain ⟨Z, m, n, i, u⟩ := ih (half_pos p)
    obtain ⟨C, c, i', u'⟩ := exists_near_compl swaps (Neutral.sup (h a) (n a)) (half_pos p)
    have e := rk_sup_add_inf (y a ⊔ Z a) C
    rw [sup_assoc] at e u'
    refine ⟨fun t => if t < a then Z t else Z a ⊔ C, fun s t l => ?_, fun t => ?_, fun t => ?_, Finset.forall_mem_insert .. |>.2 ⟨?_, fun t k => ?_⟩⟩ <;> dsimp only
    · split_ifs with b c; exacts [m l, le_sup_of_le_left (m b.le), by linarith, le_rfl]
    · split; exacts [n t, Neutral.sup (n a) c]
    · split_ifs with l; linarith [i t]
      grw [rk_mono (inf_le_inf (y.step_le (not_lt.1 l)) le_rfl)]
      linarith [rk_sup_add_inf (y a) (Z a ⊔ C), rk_sup_add_inf (y a) (Z a), rk_sup_le (Z a) C, i a]
    · simp; linarith
    · simp [lt t k]; linarith [u t k]

theorem exists_opposite (Λ : Limit.Power L L') {y : ℕ → L.SubspaceFlag} {w} (t : (toLim Λ.toEquivariantLimit).Tends y w) (U : Flag.UnifSq (hyperfilter ℕ) y)
    (h : ∀ n, (y n).In (Neutral ·)) : ∃ z : L'.SubspaceFlag, w + z = 0 ∧ z.In (Neutral ·) ∧ ∃ S : Set Site, S.Countable ∧ z.In (On S ·) := by
  obtain ⟨Y, lim, near⟩ := t
  obtain ⟨s, ts⟩ := exists_seq_tendsto (atTop : Filter (Finset ℚ))
  choose Z m k i u using fun n => exists_near_opposite swaps (h n) (s n) (Nat.one_div_pos_of_nat (n := n))
  have ex t : ∃ V, Λ.To (Z · t) V := let ⟨_, s, o⟩ := exists_on_family (Z · t); exists_to Λ.toEquivariantLimit s o (k · t)
  choose V v using ex
  have mono : Monotone V := fun a b l => (v a).le (v b) (m · l)
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have inf t : Y t ⊓ V t = ⊥ := rk_eq_zero.1 (tendsto_nhds_unique (Λ.tendsto_rk (Λ.to_inf (lim t) (v t))) (squeeze_zero (by simp) (i · t) zero))
  have sup (t : ℚ) : Y t ⊔ V t = ⊤ := eq_of_le_of_rk_le le_top <| by
    simpa using le_of_tendsto_of_tendsto (zero.const_sub 1) (Limit.To.sup (lim t) (v t)).tendsto_rk
      (((ts.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop {t}).mono fun n l => u n t (by simpa using l))
  have r (t : ℚ) : rk (V t) = 1 - rk (Y t) := by have := rk_sup_add_inf (Y t) (V t); simp [inf, sup] at this; linarith
  have T := Flag.Lim.tame lim U
  have n := Flag.near_reg (Y := fun t => V (-t)) ⟨fun _ _ l => mono (neg_le_neg l), T.summable.congr fun k => by
    have a := r k; have b := r (-k); push_cast at a b; simp [Flag.tails, a, b, add_comm]⟩
  refine ⟨_, Flag.add_eq_zero_iff_steps.2 ⟨fun a b l => ?_, fun a b l => ?_⟩, n.isIn (closed_neutral _) fun t => neutral_of_to (v _) (k · _), ?_⟩
  · exact le_bot_iff.1 ((inf_le_inf (near (s := -((b - a) / 2)) (by linarith)).1 (n (s := (b - a) / 2) (by linarith)).1).trans (inf _).le)
  · obtain ⟨t, c, d⟩ := exists_rat_btwn (lt_neg_iff_add_neg.2 l)
    exact top_le_iff.1 ((sup t).ge.trans (sup_le_sup (near c).2 (by simpa using (n (lt_neg.1 d)).2)))
  · exact Flag.exists_sites _

end GaussianFoundations.Motives.Split
end
end

-- Motives/NumberFields/MarkedLine/Congruence.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open Finset NumberField Filter GaussianFoundations.Theta GaussianFoundations.Theta.Jet GaussianFoundations.Theta.Bubble Reduction
open Ideles (Place pnorm)
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {p m k j D : ℕ} {𝔭 : Place K} {b c : K} {Δ : ℝ}

section
open Polynomial

def down (r : Fin p) : Ops K := ⟨fun _ => cartier r, fun h => .of_coeff h.short
  (fun _ => natDegree_le_iff_coeff_eq_zero.2 fun i l => by rw [coeff_cartier, coeff_eq_zero_of_natDegree_lt (by nlinarith [r.pos])])
  fun e _ _ => by simp only [coeff_cartier]; exact (h.comp e).coeff⟩

def up (r : Fin p) : Ops K := ⟨fun _ => .mulLeft K (X ^ r.1) ∘ₗ (expand K p).toLinearMap, fun h => (TamePoly.const _).mul (h.subst (X ^ p))⟩

def low (m : ℕ) : Ops K := ⟨fun n => part (range (m * n !)), fun h => h.part⟩

theorem sum_up_down (h : 0 < p) (f : Pol 𝓜) : ∑ r : Fin p, (up r : Ops K) • (down r : Ops K) • f = f := by
  simp only [← mul_smul, ← sum_smul]
  rw [show ∑ r : Fin p, (up r * down r : Ops K) = 1 from ops_ext fun n g =>
    (map_sum (AddMonoidHom.mk' (fun A : Ops K => A.val n g) fun _ _ => rfl) _ _).trans (sum_cartier h g), one_smul]

theorem low_val (f : Pol 𝓜) : ((low m : Ops K) • f).val k = if k < m then f.val k else 0 := by
  split_ifs with h
  · exact smul_val_eq (fun n g q => (coeff_part ..).trans (ite_eq_left (mem_range.2 (index_lt h q)))) f
  · exact smul_val_zero (fun n g q => (coeff_part ..).trans (ite_eq_right (by simp; nlinarith))) f

def high (b : K) (m : ℕ) : Ops K := 1 - aff (-b) 1 * low m * aff b 1

theorem exists_high {g : K[X]} (hb : 𝔭.valuation K b ≤ 1) (hg : Divisible 𝔭 0 g) (m n) :
    ∃ q, Divisible 𝔭 0 q ∧ (high b m).val n g = (X - C b) ^ (m * n !) * q := by
  have d := hg.comp (Divisible.X.add (.C hb))
  obtain ⟨q, e⟩ := dvd_sub_comm.1 (dvd_part (m * n !) (g.comp (X + C b)))
  refine ⟨q.comp (X - C b), .comp (fun i => ?_) (Divisible.X.sub (.C hb)), ?_⟩
  · simpa only [e, coeff_X_pow_mul] using d.sub (d.part (range (m * n !))) (i + m * n !)
  · change g - (part _ (g.comp (C b + C 1 * X))).comp (C (-b) + C 1 * X) = _
    have e := congrArg (fun f : K[X] => f.comp (X - C b)) e
    simp only [sub_comp, comp_assoc, add_comp, X_comp, C_comp] at e
    rw [show (X - C b + C b : K[X]) = X by ring] at e
    simpa [neg_add_eq_sub, add_comm (C b)] using e

theorem admissible_mat {κ : Type} [Finite κ] (A : κ → Ops K) (k D) : Admissible (Jet.mat A k D) := by
  choose E h using fun x : κ × Fin D => (blk (A x.1) (k x.1) x.2).2
  obtain ⟨M, l⟩ := Finite.exists_le E
  exact ⟨M, fun v n i j => (h (i.1, j.1) v n i.2 j.2).trans (by gcongr; exact l _ v)⟩

theorem Fermat.reduces [Reductions L] (h : Fermat p 𝔭 b c) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (m D) (r s : Fin p) :
    Reduces (red (Δ • 𝓜.div 𝔭)) (op 𝓜 (Jet.mat (fun _ : Fin m => aff c 1 * down r * high b (p * (m + k)) * up s) (·.1) D)) fun _ => 0 := by
  refine reduces_zero 𝓜 (admissible_mat ..) (fun n i l => ?_) pos le
  obtain ⟨q, d, e⟩ := exists_high h.left (g := (up s).val n (X ^ (l.1 * n ! + l.2)))
    ((Divisible.X.pow₀ _).mul ((Divisible.X.pow₀ _).comp (Divisible.X.pow₀ p))) (p * (m + k)) n
  simp only [Jet.mat, Matrix.of_apply, blk_val, Ops.mul_val, e, aff_val, map_one, one_mul, add_comm (C c)]
  rw [mul_assoc, add_mul]; exact h.valuation_le r d (index_lt i.1.2 i.2)

end

open Lin.Sub

def jetMat (S : Finset K) (m D : ℕ) : Big K (S × Fin m) (Fin D) := fun n => .of fun k l => taylor k.1.1.1 m D n (k.1.2, k.2) l

theorem op_jetMat {S : Finset K} (x i) : op 𝓜 (jetMat S m D) x i = (aff i.1.1 1 • poly 𝓜 x).val i.2 := op_taylor i.1.1 x i.2

theorem exists_size (S : Finset K) : ∃ E : Spot K →₀ ℝ, 0 ≤ E ∧
    ∀ m (D : ℕ) (v : Spot K) n k i, v.abs (jetMat S m D n k i) ≤ Real.exp (((2 * D : ℝ) • E) v * n !) := by
  obtain ⟨E, p, h2, hc⟩ := ((eventually_ge_atTop 0).and ((eventually_abs_le (2 : K)).and (eventually_all.2 fun s : S => eventually_abs_le s.1))).exists
  refine ⟨E, p, fun m D v n k i => ?_⟩
  have o : 1 ≤ Real.exp (E v) := Real.one_le_exp (p v)
  have l : index i ≤ D * n ! := (index_lt i.1.2 i.2).le
  calc _ ≤ Real.exp (E v) ^ index i * v.abs k.1.1.1 ^ (index i - index (k.1.2, k.2)) := by
        simp only [jetMat, taylor, Matrix.of_apply]; cases v
        · refine (pow_le_pow_left₀ (house_nonneg _) (by simpa only [pow_zero, one_mul] using house_term 0 _ _ _ k.1.1.1) _).trans ?_
          rw [mul_pow, pow_right_comm, pow_right_comm _ (_ - _)]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (pow_nonneg (Spot.abs_nonneg none _) _)
          simpa [Spot.abs, show house (2 : K) = 2 by simpa using house_intCast (K := K) 2] using h2 none
        · simp only [Spot.abs, map_mul, map_pow]
          gcongr; exact (HeightOneSpectrum.adicAbv_natCast_le_one ..).trans (one_le_pow₀ o)
    _ ≤ Real.exp (E v) ^ (D * n !) * Real.exp (E v) ^ (D * n !) :=
      mul_le_mul (pow_le_pow_right₀ o l) ((pow_le_pow_left₀ (v.abs_nonneg _) (hc _ v) _).trans (pow_le_pow_right₀ o (by omega)))
        (pow_nonneg (v.abs_nonneg _) _) (by positivity)
    _ = _ := by rw [← pow_add, ← Real.exp_nat_mul]; simp; ring

variable (𝓜) in
theorem exists_ht_jetMat (S : Finset K) : ∃ C ≥ 0, ∀ m D : ℕ, ht (plot 𝓜 (jetMat S m D)) ≤ C * (D : ℝ) ^ 2 := by
  obtain ⟨E, p, h⟩ := exists_size S
  have n : 0 ≤ Finsupp.linearCombination ℝ 𝓜.div E := sum_nonneg fun v _ => prime_nonneg _ _ (p v)
  refine ⟨2 * ddeg (Finsupp.linearCombination ℝ 𝓜.div E), mul_nonneg (by simp) (Divisors.degree_nonneg _ _ n), fun m D => ?_⟩
  have d := deg_plot 𝓜 (h m D)
  rw [deg, sub_eq_zero, map_smul] at d
  refine d.ge.trans ((vol_mono (D' := fun _ => (2 * D : ℝ) • Finsupp.linearCombination ℝ 𝓜.div E) ?_ _).trans (le_of_eq ?_))
  · rintro (_ | _); exacts [fun v => mul_nonneg (by positivity) (n v), le_rfl]
  · simp [rk_graph (rel_plot 𝓜)]; ring

def marks (X : Line 𝓜) (m : ℕ) : L.Sub (X.pts × Fin m) := pi fun b : X.pts => (X.mark b).pow (Fin m)

theorem neutral_marks (X : Line 𝓜) (m) : Neutral (marks X m) := Neutral.pi fun _ => Neutral.pow (X.neutral _)

theorem sections_eq (X : Line 𝓜) (m D) : X.sections m D = preimage 𝓜 (jetMat X.pts m D) (marks X m) := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp [Line.sections, marks, op_jetMat]

theorem ht_sections (X : Line 𝓜) (m D) : Bdl (X.sections m D) ∧ ht (X.sections m D) ≤ ht (plot 𝓜 (jetMat X.pts m D)) := by
  have n := Neutral.comap (f := (.snd : Mat (Fin D ⊕ _) _)) (neutral_marks X m)
  have b := Bdl.inf (bundle_plot 𝓜 (a := jetMat X.pts m D)) n.1
  rw [sections_eq]; exact ⟨Bdl.map b, (ht_map_le _ b).trans (ht_inf_neutral (bundle_plot 𝓜) n)⟩

variable {X X' : Line 𝓜}

def parts (X : Line 𝓜) (p m D : ℕ) : L.Sub (Fin p × Fin D) := image 𝓜 (Jet.mat (fun i : Fin p × Fin D => down i.1) (·.2) (p * D)) (X.sections m (p * D))

theorem poly_down (x) (r : Fin p) :
    (poly 𝓜 fun i => op 𝓜 (Jet.mat (fun i : Fin p × Fin D => down i.1) (·.2) (p * D)) x (r, i)) = (down r : Ops K) • poly 𝓜 x := by
  obtain ⟨y, e⟩ := exists_poly (smul_below (A := down r) (E := D) (fun n i l => by
    change (cartier r _).natDegree < _
    rw [Polynomial.X_pow_eq_monomial, cartier_monomial]
    exact lt_of_le_of_lt (b := i / p) (by split; exacts [Polynomial.natDegree_monomial_le _, by simp]) (Nat.div_lt_of_lt_mul (mul_assoc p .. ▸ l))) (poly_below (𝓜 := 𝓜) x))
  simp [← e]

theorem rk_parts (h : 0 < p) : rk (parts X p m D) = rk (X.sections m (p * D)) := rk_image_eq fun x _ e => poly_eq_zero (𝓜 := 𝓜) <| by
  rw [← sum_up_down h (poly 𝓜 x)]
  exact sum_eq_zero fun r _ => by rw [← poly_down, e]; exact (congrArg _ (map_zero _)).trans (smul_zero _)

theorem parts_le (h : 0 ∈ X.unmarkedPoints) (l : j ≤ D) :
    (parts X p m D).map (.pull (Prod.map id (Fin.castLE l))) ≤ (X.step m 0 (p * (D + 2 * j * #X.pts))).pow (Fin p × Fin j) := map_le_iff.2 fun y hy => by
  obtain ⟨x, s, rfl⟩ := Theta.mem_image.1 hy
  refine Lin.Sub.mem_pow.2 fun ⟨r, i⟩ => ?_
  have t : Triangular (0 : K) 0 (times (T 0 ^ (p * j)) * low j * down r) := fun n a f d => by
    simp only [Ops.mul_val, times_val, T_pow_val, map_zero, sub_zero] at d ⊢
    obtain l | l := le_total a (p * j * n !)
    · exact (pow_dvd_pow _ l).mul_right _
    refine Dvd.dvd.mul_left (Polynomial.X_pow_dvd_iff.2 fun b _ => (coeff_part ..).trans (ite_eq_right_iff.2 fun m => ?_)) _
    exact (coeff_cartier r f b).trans (Polynomial.X_pow_dvd_iff.1 d _ (by nlinarith [r.2, mem_range.1 m]))
  have := Reach.mem_step (j := p * j + i) (k := 2 * p * j) (E := p * (D + 2 * j * #X.pts)) ⟨_, t, rfl⟩ h (mem_sections.1 s) (poly_below x)
    (by nlinarith [i.2, r.pos]) (by linarith)
  rw [mul_smul, mul_smul, times_smul] at this
  simpa [shift_val, low_val] using this

theorem le_jets {E} (h : 0 ∈ X.unmarkedPoints) (l : j ≤ D) (d : E + j * #X.pts < D) :
    (X.step m 0 E).pow (Fin j) ≤ (X.sections m D).map (.pull (Fin.castLE l)) := fun v hv => by
  rw [← univ_sum_single v]; refine sum_mem fun i _ => ?_
  obtain ⟨f, hf, b, z⟩ := mem_step.1 (Lin.Sub.mem_pow.1 hv i)
  obtain ⟨s, hs, b, e, -⟩ := exists_section h hf b (((Reach.refl 0 f).smul (T 0 ^ i.1)).op (triangular_proj i)) j
  obtain ⟨x, rfl⟩ := exists_poly (below_mono b (E := D) (by omega))
  refine Lin.Sub.mem_map.2 ⟨x, mem_sections.2 hs, funext fun a => ?_⟩
  simp only [Mat.pull_app, ← poly_val (𝓜 := 𝓜) x, Fin.val_castLE]
  replace e := (sub_mult_iff one_ne_zero).1 e a a.2
  simp only [aff_id] at e z
  simp +contextual [e, Pi.single_apply, Fin.ext_iff, shift_val, z]

variable [Reductions L]

theorem exists_reduced (H : ∀ c ∈ X'.pts, ∃ b, X.mark b = X'.mark c ∧ Fermat p 𝔭 b c) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (m D) :
    ∃ S, red (Δ • 𝓜.div 𝔭) (X'.sections m D) ≤ S ∧ red (Δ • 𝓜.div 𝔭) (parts X p (p * (m + k)) D) ≤ pi (fun _ : Fin p => S) ∧
      rk S ≤ rk (X'.sections m D) + ht (plot 𝓜 (jetMat X'.pts m D)) / Δ := by
  choose b mark fermat using fun c : X'.pts => H c c.2
  obtain ⟨u, R⟩ := reduces 𝓜 (p := 𝔭) ⟨_, (exists_size X'.pts).choose_spec.2 m D⟩
    (fun n k i => (map_mul ..).trans_le (mul_le_one' (valuation_natCast ..) ((map_pow ..).trans_le (pow_le_one' (fermat k.1.1).right _)))) pos
  have P := posDiv_prime 𝓜.toPrimeDivisors (some 𝔭) pos
  let Y : L.Sub (Fin D ⊕ _) := (marks X' m).comap .snd
  have n : Neutral Y := Neutral.comap (neutral_marks ..)
  have mem {x} (h : u x ∈ red _ (marks X' m)) : x ∈ (red _ (plot 𝓜 (jetMat X'.pts m D)) ⊓ red _ Y).map .fst :=
    ⟨Sum.elim x (u x), ⟨(R.rel_iff (rel_plot 𝓜) _ _).2 rfl, (red_comap _ (neutral_marks ..)).ge (by simpa using h)⟩, by simp⟩
  refine ⟨_, fun x h => mem (R.mapsTo (by simp [sections_eq]) x h), fun x h => Lin.Sub.mem_pi.2 fun r => mem ?_, (rk_map_le ..).trans ?_⟩
  · rw [marks, Lax.map_pi]; refine Lin.Sub.mem_pi.2 fun c => ?_
    have := (((Reduces.mat (.pull (c, ·))).comp (R.comp (.mat (.pull (r, ·))))).sub
      (.sum (s := univ) fun s _ => ((fermat c).reduces pos le m D r s).comp (.mat (.pull (s, ·))))).mapsTo (Y := (X'.mark c).pow _) (fun y hy => ?_) x h
    · simpa using! this
    obtain ⟨y, s, rfl⟩ := Theta.mem_image.1 hy
    have o := (obeys_iff_jet (X.off _) one_ne_zero).1 (mem_sols.1 (mem_sections.1 s) (b c))
    have v : poly 𝓜 y - high (b c) (p * (m + k)) • poly 𝓜 y ∈ valued (X'.mark c) := by
      rw [high, sub_smul, one_smul, sub_sub_cancel, mul_smul, mul_smul, ← mark]
      exact smul_valued ((mem_valued (X.off _)).2 fun i => by rw [low_val]; split; exacts [o i ‹_›, zero_mem _]) _
    have e s : poly 𝓜 ((Mat.pull (s, ·)).app (op 𝓜 (Jet.mat (fun i : Fin p × Fin D => down i.1) (·.2) (p * D)) y)) =
      (down s : Ops K) • poly 𝓜 y := by rw [Mat.pull_app, poly_down]
    refine Lin.Sub.mem_pow.2 fun i => ?_
    convert v (aff c.1 1 * down r) i using 2
    rw [Pi.sub_apply, Mat.pull_app, Finset.sum_apply]
    simp only [op_jetMat, op_mat _ _ _ i, e, mul_smul, ← Pol.sum_val, ← smul_sum, sum_up_down r.pos, smul_sub, Pol.sub_val]
  · have l := distAt_liouville P.nonneg (bundle_plot 𝓜 (a := jetMat X'.pts m D)) n.1
    have e : rk (X'.sections m D) = rk (plot 𝓜 (jetMat X'.pts m D) ⊓ Y) := sections_eq X' m D ▸ rk_map_eq fun x h z => by
      have k := mem_plot.1 h.1
      rw [show (fun i => x (.inl i)) = 0 by simpa using z, map_zero] at k
      ext (i | i); exacts [by simpa using congrFun z i, congrFun k.symm i]
    rw [map_smul, 𝓜.divisorDegree_div, n.2, smul_eq_mul] at l
    rw [rk_inf_red P, e, add_le_add_iff_left, le_div_iff₀ pos]; linarith

theorem frobenius {E} (H : ∀ c ∈ X'.pts, ∃ b, X.mark b = X'.mark c ∧ Fermat p 𝔭 b c) (h : 0 ∈ X.unmarkedPoints) (h' : 0 ∈ X'.unmarkedPoints) (hp : 0 < p)
    (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (d : E + j * #X'.pts < D) (m) :
    p * j * exc (red (Δ • 𝓜.div 𝔭) (X'.step m 0 E)) (red _ (X.step (p * (m + k)) 0 (p * (D + 2 * j * #X.pts)))) + rk (X.sections (p * (m + k)) (p * D)) ≤
      p * (rk (X'.sections m D) + 2 * (ht (plot 𝓜 (jetMat X'.pts m D)) / Δ)) := by
  obtain ⟨S, small, big, r⟩ := exists_reduced H pos le m D
  have l : j ≤ D := by nlinarith [card_pos.2 ⟨0, X'.unmarkedPoints_subset h'⟩]
  have P := posDiv_prime 𝓜.toPrimeDivisors (some 𝔭) pos
  have dd : ddeg (Δ • 𝓜.div 𝔭) = Δ := by simp [𝓜.divisorDegree_div]
  generalize Δ • 𝓜.div 𝔭 = V at *
  let f : Mat (Fin D) (Fin j) := .pull (Fin.castLE l)
  let g : Mat (Fin p × Fin D) (Fin p × Fin j) := .pull (Prod.map id (Fin.castLE l))
  obtain ⟨b, low⟩ := ht_sections X' m D
  have e₁ : exc ((red V (X'.step m 0 E)).pow (Fin j)) (S.map f) ≤ ht (plot 𝓜 (jetMat X'.pts m D)) / Δ := by
    grw [← Lax.map_pow, excess_mono₃ ((red V).mono (le_jets h' l d)) (Lin.Sub.map_mono f small), excess_of_ge₂ ((red V).map_le _ f), le_div_iff₀' pos, ← dd, mul_sub,
      mul_rk_map_red P.nonneg, (red V).rk_eq, lenAt_liouville f V b, ← ht_nonneg (Bdl.map b), ← ht_nonneg (Bdl.inf b (Bdl.comap Bdl.bot))]
    simpa
  have e₂ : exc (pi fun _ : Fin p => S.map f) ((red V (X.step (p * (m + k)) 0 (p * (D + 2 * j * #X.pts)))).pow _) ≤
      p * rk S - rk (X.sections (p * (m + k)) (p * D)) := by
    refine (excess_mono₃ (fun x m => ?_) ?_).trans ((excess_map_le₃ g _ _).trans ((excess_of_ge₂ big).trans_le (by simp [rk_parts hp])))
    · choose y s e using fun r => Lin.Sub.mem_map.1 (Lin.Sub.mem_pi.1 m r)
      exact Lin.Sub.mem_map.2 ⟨fun i => y i.1 i.2, Lin.Sub.mem_pi.2 s, funext fun i => by simpa [f, g] using congrFun (e i.1) i.2⟩
    · rw [← Lax.map_pow]; exact ((red V).map_le _ g).trans ((red V).mono (parts_le h l))
  have t := (excess_triangle₄ (pi fun _ : Fin p => (red V (X'.step m 0 E)).pow (Fin j)) _ _).trans (add_le_add le_rfl e₂)
  rw [excess_pi₂, show (pi fun _ : Fin p => (red V (X'.step m 0 E)).pow (Fin j)) = (red V (X'.step m 0 E)).pow _ by apply GaussianFoundations.Lin.Sub.ext; intro; simp, GaussianFoundations.excess_pow] at t
  grw [e₁, r] at t; simp at t; linarith

end GaussianFoundations.Motives.Fields
end
end

-- Motives/NumberFields/MarkedLine/SectionCount.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open Finset NumberField Filter Topology GaussianFoundations.Theta
open Ideles (Place pnorm)
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {X : Line 𝓜} {p m M D : ℕ} {𝔭 : Place K} {α ε h : ℝ}

theorem conjLine_conjLine (F g) (X : Line 𝓜) : conjLine F (conjLine g X) = conjLine (F * g) X := Line.ext (Finset.map_map ..) rfl
theorem card_conjLine (g) (X : Line 𝓜) : #(conjLine g X).pts = #X.pts := card_map _
theorem zero_mem_conjLine (h : 0 ∈ X.unmarkedPoints) (g) : 0 ∈ (conjLine g X).unmarkedPoints := by simpa [conjLine] using h

theorem IsFrob.le_pnorm {F} (h : IsFrob p 𝔭 F) (prime : p.Prime) : p ≤ pnorm 𝔭 := not_lt.1 fun l => by
  obtain ⟨u, v, e⟩ := (Nat.coprime_of_lt_prime (mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot) l prime).cast (R := 𝓞 K)
  exact 𝔭.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h.mem) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)))

theorem isFrob_pnorm (𝔭 : Place K) : IsFrob (pnorm 𝔭) 𝔭 1 := ⟨Ideal.absNorm_mem _, fun x => by
  let := Ideal.Quotient.field 𝔭.asIdeal
  have := Fintype.ofFinite (𝓞 K ⧸ 𝔭.asIdeal)
  rw [← Ideal.Quotient.eq, one_smul, map_pow, pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, FiniteField.pow_card]⟩

section
open Jet

theorem sols_anti (l : m ≤ M) {f} (h : f ∈ sols X M) : f ∈ sols X m := by
  simp only [mem_sols, obeys_iff_jet (X.off _) one_ne_zero] at h ⊢; exact fun b k e => h b k (e.trans_le l)

theorem step_anti (l : m ≤ M) (a D) : X.step M a D ≤ X.step m a D := fun _ h => mem_step.2 ((mem_step.1 h).imp fun _ => .imp_left (sols_anti l))

theorem step_le_thick (r : 0 ∈ X.unmarkedPoints) (m k D) : X.step m 0 D ≤ X.step (m + k) 0 ((k + 1) * #X.pts + D) := fun v h => by
  obtain ⟨f, s, d, e⟩ := mem_step.1 h
  obtain ⟨U, -, u⟩ := exists_inv (isCoprime_van (notMem_erase 0 X.pts) k) 1
  have := ((Reach.refl 0 (van (X.pts.erase 0) k • f)).smul U).mem_step (m := m + k) (D := D + 1 + k * #(X.pts.erase 0)) (E := (k + 1) * #X.pts + D) r
    (mem_sols.2 fun b => ?_) (van_below.2 (by simpa)) one_pos (by grw [card_erase_le]; linarith)
  · have z := ((sub_mult_iff one_ne_zero).1 (inv_smul_sub u f) 0 one_pos).trans e
    rw [aff_id] at z; rwa [z] at this
  by_cases z : X.mark b = ⊤; simp [z]
  obtain ⟨x, hx, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (mem_sols.1 s b)
  rw [smul_add, LinearMap.lsmul_apply, smul_smul]
  refine Submodule.add_mem_sup (Submodule.smul_mem _ _ hx) (mult_of_dvd ?_ _)
  rw [add_comm, pow_add]
  exact mul_dvd_mul_right (dvd_prod_of_mem (a := b) (fun b : K => T b ^ k) (mem_erase.2 ⟨fun e => z (e ▸ (X.mem_unmarkedPoints.1 r).2), not_imp_comm.1 X.mark_eq_top z⟩)) _

end

theorem rk_sections_le (X : Line 𝓜) (m) {D D' t : ℕ} (l : D ≤ D' + t) : rk (X.sections m D) ≤ rk (X.sections m D') + t := by
  simpa using Differ.rk_sections_le (X := X) (X' := X) (E := ∅) (by simp [Differ]) m l

theorem rk_le_thick (r : 0 ∈ X.unmarkedPoints) (m k D) : rk (X.sections m D) ≤ rk (X.sections (m + k) D) + (k + 1) * #X.pts := by
  refine le_trans ?_ ((rk_sections_le X (m + k) (add_comm ((k + 1) * #X.pts) D).le).trans (by simp))
  simp only [← Lines.sum_rk_step X _ _ (X.mem_unmarkedPoints.1 r).2, sum_range_add]
  exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => rk_nonneg _) (sum_le_sum fun _ _ => rk_mono (step_le_thick r ..))

def val (X : Line 𝓜) (m : ℕ) (α : ℝ) : L.Sub Unit := X.step m 0 ⌊α * m⌋₊

theorem val_mono (X : Line 𝓜) (m) : Monotone (val X m) := fun _ _ _ => Lines.step_mono X m 0 (by gcongr)
theorem le_val (l : D ≤ α * m) : X.step m 0 D ≤ val X m α := Lines.step_mono X m 0 (Nat.le_floor l)

def count (X : Line 𝓜) (α : ℝ) (m : ℕ) : ℝ := (𝔼 g, rk ((conjLine g X).sections m ⌈α * m⌉₊)) / m

theorem count_nonneg : 0 ≤ count X α m := div_nonneg (expect_nonneg fun _ _ => rk_nonneg _) m.cast_nonneg

theorem count_le (a : 0 ≤ α) (m0 : 0 < m) (l : m ≤ M) : count X α M ≤ count X α m + α * (M / m - 1) + 1 / m := by
  have : (0 : ℝ) ≤ M - m := by simpa
  have H g : rk ((conjLine g X).sections M ⌈α * M⌉₊) ≤ rk ((conjLine g X).sections m ⌈α * m⌉₊) + (α * (M - m) + 1) := by
    grw [← Nat.ceil_lt_add_one (by positivity), ← rk_sections_le _ m (D := ⌈α * M⌉₊) (le_of_eq_of_le (by ring_nf) (Nat.ceil_add_le ..))]
    exact rk_mono fun x h => Jet.mem_sections.2 (sols_anti l (Jet.mem_sections.1 h))
  refine (div_le_div_of_nonneg_left (expect_nonneg fun _ _ => rk_nonneg _) (Nat.cast_pos.2 m0) (Nat.cast_le.2 l)).trans ?_
  grw [expect_le_expect fun g _ => H g, expect_add_distrib, Fintype.expect_const, count]; apply le_of_eq; field

variable [Reductions L]

theorem eventually_frobenius (r : 0 ∈ X.unmarkedPoints) (h0 : 0 < h) (l : h * #X.pts < ε) (a : 0 ≤ α) : ∀ᶠ x in atTop ×ˢ atTop, let (p, m) := x
    p.Prime → ∀ 𝔭 F, IsFrob p 𝔭 F → ∀ E j : ℕ, E + j * #X.pts < α * (m : ℕ) →
      j * exc (red ((h * m * Real.log p) • 𝓜.div (some 𝔭)) ((conjLine F X).step m 0 E)) (red _ (X.step (p * m) 0 (p * (⌈α * m⌉₊ + 2 * j * #X.pts)))) +
        rk (X.sections (p * m) ⌈α * (p * m : ℕ)⌉₊) / p ≤ rk ((conjLine F X).sections m ⌈α * m⌉₊) + ε * m := by
  choose C C0 low using fun F => exists_ht_jetMat 𝓜 (conjLine F X).pts
  obtain ⟨δ, d0, rfl⟩ : ∃ δ > 0, h * #X.pts + 3 * δ = ε := ⟨(ε - h * #X.pts) / 3, by linarith, by ring⟩
  have log := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (((X.pts.eventually_all.2 fun b _ => eventually_fermat b).and (eventually_all.2 fun F =>
    (log.const_div_atTop (C F * (α + 1) ^ 2 / h)).eventually_le_const d0)).prod_mk ((eventually_gt_atTop 0).and
      ((tendsto_natCast_atTop_atTop.const_mul_atTop d0).eventually_ge_atTop (2 * #X.pts : ℝ)))).mono ?_
  rintro ⟨p, m⟩ ⟨⟨fermat, small⟩, m0, thick⟩ prime 𝔭 F frob E j d
  dsimp only [Function.comp] at *
  have p0 := prime.pos
  have lp : 0 < Real.log p := Real.log_pos (mod_cast prime.one_lt)
  have H := frobenius (X := X) (X' := conjLine F X) (Δ := h * m * Real.log p) (k := ⌈h * m⌉₊) (E := E) (j := j) (D := ⌈α * m⌉₊)
    (forall_mem_map.2 fun b k => ⟨b, by simp [conjLine], fermat b k prime 𝔭 F frob⟩) r (zero_mem_conjLine r F) p0 (by positivity)
    (by gcongr; exacts [Nat.le_ceil _, frob.le_pnorm prime]) (by rw [card_conjLine, Nat.lt_ceil]; exact_mod_cast d) m
  have e : ht (plot 𝓜 (jetMat (conjLine F X).pts m ⌈α * m⌉₊)) / (h * m * Real.log p) ≤ δ * m := by
    have := C0 F
    grw [low, show ⌈α * m⌉₊ ≤ (α + 1) * m by grw [Nat.ceil_lt_add_one (by positivity), add_one_mul, ← Nat.one_le_cast.2 m0 |> add_le_add_right <| α * m], ← small F]
    apply le_of_eq; field
  have t := rk_le_thick r (p * m) (p * ⌈h * m⌉₊) (p * ⌈α * m⌉₊)
  have u := rk_sections_le X (p * m) (D := ⌈α * (p * m : ℕ)⌉₊) (D' := p * ⌈α * m⌉₊) (t := 0)
    (Nat.ceil_le.2 (by push_cast; grw [← Nat.le_ceil]; linarith))
  have k : ((p * ⌈h * m⌉₊ : ℕ) + 1 : ℝ) * #X.pts ≤ p * (h * m * #X.pts + δ * m) := by
    grw [← thick, Nat.cast_mul, Nat.one_le_cast.2 p0, Nat.ceil_lt_add_one (by positivity)]; linarith
  grw [e, excess_mono₃ le_rfl ((red _).mono (step_anti (X := X) (Nat.mul_le_mul_left p (m.le_add_right ⌈h * m⌉₊)) 0 _)) |>.ge] at H
  rw [← mul_add] at t; rw [Nat.cast_zero] at u
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith

theorem mean_frobenius (r : 0 ∈ X.unmarkedPoints) (h0 : 0 < h) (l : h * #X.pts < ε) (a : 0 ≤ α) : ∀ᶠ x in atTop ×ˢ atTop, let (p, m) := x
    p.Prime → ∀ 𝔭 F, IsFrob p 𝔭 F → ∀ E j : ℕ, E + j * #X.pts < α * (m : ℕ) →
      j * 𝔼 g, exc (red ((h * m * Real.log p) • 𝓜.div (some 𝔭)) ((conjLine (F * g) X).step m 0 E))
        (red _ ((conjLine g X).step (p * m) 0 (p * (⌈α * m⌉₊ + 2 * j * #X.pts)))) ≤ m * (count X α m - count X α (p * m) + ε) := by
  filter_upwards [eventually_all.2 fun g => eventually_frobenius (zero_mem_conjLine r g) h0 (card_conjLine g X ▸ l) a, (eventually_gt_atTop 0).prod_inr _]
  rintro ⟨p, m⟩ H (m0 : 0 < m) prime 𝔭 F frob E j d
  simp only [card_conjLine, conjLine_conjLine] at H
  replace H := expect_le_expect (s := univ) fun g _ => H g prime 𝔭 F frob E j d
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, ← expect_div, ← le_sub_iff_add_le,
    Fintype.expect_equiv (.mulLeft F) (fun g => rk ((conjLine (F * g) X).sections m _)) (fun g => rk ((conjLine g X).sections m _)) fun _ => rfl] at H
  have := prime.pos
  refine H.trans_eq ?_
  simp only [count, Nat.cast_mul]; field

theorem count_le_count (r : 0 ∈ X.unmarkedPoints) (a : 0 < α) (e : 0 < ε) : ∀ᶠ m in atTop, ∀ᶠ M in atTop, count X α M ≤ count X α m + 3 * ε := by
  obtain ⟨h, h0, l⟩ := exists_pos_mul_lt e #X.pts
  obtain ⟨δ, d0, ed⟩ : ∃ δ > 0, α * (Real.exp δ - 1) = ε :=
    ⟨Real.log (ε / α + 1), Real.log_pos (by simp [*]), by rw [Real.exp_log (by positivity)]; field⟩
  obtain ⟨η, e0, le⟩ := exists_pos_mul_lt d0 (δ + 1)
  filter_upwards [(eventually_swap_iff.1 (mean_frobenius r h0 (mul_comm _ h ▸ l) a.le)).curry, eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_le_const e] with m H m0 small
  obtain ⟨p₀, H⟩ := eventually_atTop.1 H
  have lim := tendsto_atTop_add_const_right _ (-(Real.log m + δ)) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually
    ((PrimeFacts.mertens (K := K) η e0).and (Real.tendsto_exp_atTop.eventually_ge_atTop (p₀ : ℝ))), eventually_gt_atTop 0]
  rintro M ⟨mass, big⟩ M0
  dsimp only [Function.comp] at mass big
  generalize et : Real.log M + -(Real.log m + δ) = t at *
  obtain ⟨⟨v, prime⟩, lo, hi⟩ : {v : Ideles.DegOne K | Real.log (pnorm v.1) ∈ Set.Ioc t (t + δ)}.Nonempty := Set.nonempty_iff_ne_empty.2 fun z => by
    have := (abs_le.1 (mass (t + δ) (by linarith))).1
    rw [z, primeMass, finsum_mem_empty] at this; linarith
  have p0 := prime.pos
  dsimp only at lo hi
  have := H (pnorm v) (mod_cast big.trans ((Real.le_log_iff_exp_le (by positivity)).1 lo.le)) prime v 1 (isFrob_pnorm v) 0 0 (by simp [*])
  rw [Nat.cast_zero, zero_mul, mul_nonneg_iff_of_pos_left (by simpa)] at this
  have log : Real.log (pnorm v * m : ℕ) = Real.log (pnorm v) + Real.log m := by rw [Nat.cast_mul, Real.log_mul] <;> positivity
  have near : M / (pnorm v * m : ℕ) ≤ Real.exp δ := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity)]; linarith
  grw [count_le a.le (Nat.mul_pos p0 m0) (Nat.cast_le.1 ((Real.log_le_log_iff (by positivity) (by positivity)).1 (by linarith))), near,
    show 1 / (pnorm v * m : ℕ) ≤ (1 / m : ℝ) by gcongr; exact Nat.le_mul_of_pos_left _ p0]
  dsimp at this; linarith

theorem cauchySeq_count (r : 0 ∈ X.unmarkedPoints) (a : 0 < α) : CauchySeq (count X α) := by
  have b : IsBoundedUnder (· ≤ ·) atTop (count X α) := ⟨_, (count_le_count r a one_pos).exists.choose_spec⟩
  refine Tendsto.cauchySeq (x := limsup (count X α) atTop) (tendsto_order.2 ⟨fun c l => ?_, fun c l => eventually_lt_of_limsup_lt l b⟩)
  filter_upwards [count_le_count r a (div_pos (sub_pos.2 l) four_pos)] with m H
  linarith [limsup_le_of_le (isCoboundedUnder_le_of_le _ fun _ => count_nonneg) H]

theorem exists_congruent (r : 0 ∈ X.unmarkedPoints) (e : 0 < ε) : ∃ h > 0, ∀ᶠ p : ℕ in atTop, ∀ᶠ m : ℕ in atTop, p.Prime → ∀ 𝔭 F, IsFrob p 𝔭 F → ∀ g,
    ∀ a ∈ Set.Icc (0 : ℝ) #X.pts, exc (red ((h * m * Real.log p) • 𝓜.div (some 𝔭)) (val (conjLine (F * g) X) m a))
      (red _ (val (conjLine g X) (p * m) (a + ε))) ≤ ε := by
  obtain ⟨η, e0, ee⟩ : ∃ η > 0, (3 * #X.pts + 3) * η = ε := ⟨ε / (3 * #X.pts + 3), by positivity, by field⟩
  obtain ⟨δ, d0, ed⟩ : ∃ δ > 0, 4 * δ = η * (ε / Fintype.card (K ≃ₐ[ℚ] K)) := ⟨η * (ε / Fintype.card (K ≃ₐ[ℚ] K)) / 4, by positivity, by ring⟩
  obtain ⟨h, h0, l⟩ := exists_pos_mul_lt d0 #X.pts
  have pos (i : ℕ) : 0 < (i + #X.pts + 1) * η := by positivity
  refine ⟨h, h0, ((Iic ⌈#X.pts / η⌉₊).eventually_all.2 fun i _ => mean_frobenius r h0 (mul_comm _ h ▸ l) (pos i).le).curry.mono fun p H => ?_⟩
  choose N near using fun i => Metric.cauchySeq_iff.1 (cauchySeq_count r (pos i)) δ d0
  filter_upwards [H, (Iic ⌈#X.pts / η⌉₊).eventually_all.2 fun i _ => eventually_ge_atTop (N i),
    (tendsto_natCast_atTop_atTop.const_mul_atTop e0).eventually_ge_atTop 2] with m H big thick prime 𝔭 F frob g a ⟨a0, a1⟩
  have i : ⌈a / η⌉₊ ∈ Iic ⌈#X.pts / η⌉₊ := mem_Iic.2 (by gcongr)
  have lo := (div_le_iff₀ e0).1 (Nat.le_ceil (a / η))
  have hi : ⌈a / η⌉₊ * η ≤ a + η := by grw [Nat.ceil_lt_add_one (by positivity)]; apply le_of_eq; field
  replace H := H _ i prime 𝔭 F frob ⌊a * m⌋₊ ⌊η * m⌋₊ (by
    grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity), add_mul, add_mul _ _ η, ← lo]; linarith)
  replace near := (abs_lt.1 (near _ m (big _ i) (p * m) ((big _ i).trans (Nat.le_mul_of_pos_left _ prime.pos)))).2
  rw [Fintype.expect_eq_sum_div_card] at H
  grw [near.le, ← single_le_sum (fun _ _ => exc_nonneg ..) (mem_univ g)] at H
  refine (excess_mono₃ le_rfl ((red _).mono (le_val (D := p * (⌈(⌈a / η⌉₊ + #X.pts + 1) * η * m⌉₊ + 2 * ⌊η * m⌋₊ * #X.pts)) ?_))).trans ?_
  · push_cast
    grw [Nat.ceil_lt_add_one (a := _ * (m : ℝ)) (by positivity), Nat.floor_le (by positivity), add_mul _ _ η, add_mul _ _ η, hi, ← ee, mul_left_comm _ (p : ℝ)]
    gcongr _ * ?_; linarith
  have j : η * m / 2 ≤ ⌊η * m⌋₊ := by linarith [Nat.lt_floor_add_one (η * m)]
  refine (div_le_div_iff_of_pos_right (c := (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)) (by positivity)).1 (le_of_mul_le_mul_left (H.trans ?_) (by linarith))
  grw [← j]; linear_combination (m / 2 : ℝ) * ed

end GaussianFoundations.Motives.Fields
end
end

-- Motives/NumberFields/MarkedLine/Stack.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open Finset Filter GaussianFoundations.Theta
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {X X' : Line 𝓜} {q w w' m M : ℕ} {ε : ℝ}
  {V V' : ℕ → L.Sub Unit}

theorem sum_dist_offset (h : Monotone V) (r : Fin w) (q) : ∑ i ∈ range q, dist (V (i * w + r)) (V (i * w)) ≤ 1 := by
  refine (sum_le_sum fun i _ => ?_).trans ((sum_range_sub (fun i => rk (V (i * w))) q).trans_le ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)))
  rw [dist_comm, dist_of_le (h (by simp))]; gcongr; apply rk_mono; exact h (by linarith [r.2])

theorem abs_coarse (h : Monotone V) (h' : Monotone V') (w0 : 0 < w) (q) :
    |𝔼 j ∈ range (q * w), dist (V j) (V' j) - 𝔼 i ∈ range q, dist (V (i * w)) (V' (i * w))| ≤ 2 / q := by
  have : NeZero w := ⟨w0.ne'⟩
  have e : 𝔼 j ∈ range (q * w), dist (V j) (V' j) = 𝔼 r : Fin w, 𝔼 i ∈ range q, dist (V (i * w + r)) (V' (i * w + r)) := by
    simp [expect_eq_sum_div_card, Jet.sum_blocks, ← sum_div, div_div, sum_comm (s := range q)]
  rw [e, ← Fintype.expect_const (ι := Fin w) (𝔼 i ∈ range q, dist (V (i * w)) _), ← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun r _ => ?_)
  grw [← expect_sub_distrib, abs_expect_le, expect_eq_sum_div_card, card_range]; gcongr
  refine (sum_le_sum fun i _ => dist_dist_dist_le ..).trans ?_
  grw [sum_add_distrib, sum_dist_offset h, sum_dist_offset h']; norm_num

def meanMark (X : Line 𝓜) : ℝ := 1 - 𝔼 b ∈ X.pts, (1 - rk (X.mark b))

theorem meanMark_conjLine (g) (X : Line 𝓜) : meanMark (conjLine g X) = meanMark X := by simp [meanMark, expect_eq_sum_div_card, conjLine]

theorem value_mono (X : Line 𝓜) (m a) : Monotone (X.value m a) := fun _ _ _ => Lines.step_mono X m a (by gcongr)

theorem abs_rk_value (r : 0 ∈ X.unmarkedPoints) (q0 : 0 < q) (w0 : 0 < w) : |meanMark X - 𝔼 i ∈ range q, rk (X.value (q * w) 0 (i * w))| ≤ 2 / q := by
  have n := card_pos.2 ⟨0, X.unmarkedPoints_subset r⟩
  have := abs_coarse (Lines.step_mono X (q * w) 0) (monotone_const (c := ⊥)) (Nat.mul_pos w0 n) q
  simp only [dist_comm _ (⊥ : L.Sub Unit), dist_of_le bot_le, rk_bot, sub_zero, ← mul_assoc] at this
  unfold Line.value; convert this using 3
  rw [expect_eq_sum_div_card, Lines.sum_rk_step X _ _ (X.mem_unmarkedPoints.1 r).2, Lines.rk_sections X (by gcongr; omega), meanMark, expect_eq_sum_div_card, card_range]
  push_cast; field

theorem val_le_val (r : 0 ∈ X.unmarkedPoints) (l : (|(M : ℝ) - m| + 1) * #X.pts ≤ ε * M) {a} (h : a ∈ Set.Icc (0 : ℝ) #X.pts) : val X m a ≤ val X M (a + ε) := by
  have f := Nat.floor_le (mul_nonneg h.1 m.cast_nonneg)
  obtain e | e := le_total m M <;> obtain ⟨k, rfl⟩ := exists_add_of_le e <;> simp at l
  · exact (step_le_thick r m k _).trans (le_val (by push_cast; nlinarith [mul_nonneg h.1 k.cast_nonneg]))
  · exact (step_anti e ..).trans (le_val (f.trans (by push_cast; nlinarith [mul_le_mul_of_nonneg_right h.2 k.cast_nonneg, h.1, h.2])))

theorem exists_isRadius (S : Finset K) : ∃ ρ r, 0 < r ∧ Ideles.IsRadius S ρ r := by
  obtain ⟨d, d0, i⟩ := exists_integral_multiples ℤ ℚ (image₂ (fun a b => (a - b)⁻¹) S S)
  refine ⟨.mk0 d (by simpa), ((eventually_gt_atTop 0).and (S.eventually_all.2 fun a m => S.eventually_all.2 fun b k => ?_)).exists⟩
  filter_upwards [eventually_all.2 fun w : NumberField.InfinitePlace K => (Real.tendsto_exp_atTop.atTop_div_const two_pos).eventually_ge_atTop (w (d / (a - b)))]
  exact fun r h _ => ⟨by simpa [div_eq_mul_inv] using i _ (mem_image₂_of_mem m k), h⟩

variable [Reductions L]

def valueStack (X : Line 𝓜) (q w : ℕ) : L.Sub Unit := stack q fun i => X.value (q * w) 0 (i * w)

theorem dist_valueStack_ge (w0 : 0 < w) : 𝔼 j ∈ range (q * w), dist (X.value (q * w) 0 j) (X'.value (q * w) 0 j) - 2 / q ≤ dist (valueStack X q w) (valueStack X' q w) := by
  rw [← dist_red_zero, valueStack, valueStack, dist_red_stack, sub_le_comm]; simp only [dist_red_zero]
  exact (abs_le.1 (abs_coarse (value_mono X ..) (value_mono X' ..) w0 q)).2

theorem dist_reduction_valueStack_le {U : L.Div} (r : 0 ∈ X.unmarkedPoints) (r' : 0 ∈ X'.unmarkedPoints) (card : #X'.pts = #X.pts) (mean : meanMark X' = meanMark X)
    (q0 : 0 < q) (w0 : 0 < w) (w1 : 0 < w')
    (H : ∀ a ∈ Set.Icc (0 : ℝ) #X.pts, exc (red U (val X (q * w) a)) (red U (val X' (q * w') (a + ε))) ≤ ε) :
    dist (red U (valueStack X q w)) (red U (valueStack X' q w')) ≤ 4 * ε + 6 / q := by
  have e : 0 ≤ ε := (exc_nonneg ..).trans (H 0 (by simp))
  have n : (1 : ℝ) ≤ #X.pts := mod_cast card_pos.2 ⟨0, X.unmarkedPoints_subset r⟩
  have step i (l : i ∈ range q) : exc (red U (X.value (q * w) 0 (i * w))) (red U (X'.value (q * w') 0 (i * w'))) ≤
      ε + exc (X'.value (q * w') 0 ((i + ⌈ε * q⌉₊) * w')) (X'.value (q * w') 0 (i * w')) := by
    refine (excess_triangle₄ ..).trans (add_le_add (le_trans (excess_mono₃ ((red U).mono (le_val (le_of_eq (by push_cast; field))))
      ((red U).mono (Lines.step_mono _ _ _ (Nat.floor_le_of_le ?_)))) (H (i / q * #X.pts) ⟨by positivity, ?_⟩)) ((red U).excess_spec_le ..))
    · rw [card]; push_cast; grw [← Nat.le_ceil]; field_simp; nlinarith [mul_nonneg q.cast_nonneg e]
    · grw [(mem_range.1 l).le, div_self_le_one, one_mul]
  have := expect_le_expect step
  rw [expect_add_distrib, expect_const (by simpa using q0.ne'), expect_eq_sum_div_card _ fun i => exc (X'.value ..) _, card_range] at this
  grw [sum_exc_le_of_le_shift (Y := fun i => X'.value (q * w') 0 (i * w')) (c := ⌈ε * q⌉₊) (fun _ _ _ => value_mono _ _ _ (by gcongr)) fun _ _ => le_rfl,
    Nat.ceil_lt_add_one (by positivity), add_div, mul_div_cancel_right₀ _ (by positivity)] at this
  rw [valueStack, valueStack, dist_red_stack]; simp only [dist_eq_two_mul_excess, (red U).rk_eq, expect_sub_distrib, expect_add_distrib, ← mul_expect]
  linear_combination 2 * this + (abs_le.1 (abs_rk_value r q0 w0)).2 + (abs_le.1 (abs_rk_value r' q0 w1)).1 + mean

theorem dist_valueStack_le (r : 0 ∈ X.unmarkedPoints) (q0 : 0 < q) (w0 : 0 < w) (w1 : 0 < w') :
    dist (valueStack X q w) (valueStack X q w') ≤ 4 * #X.pts * |1 - (w / w' : ℝ)| + (4 * #X.pts + 6) / q := by
  rw [← dist_red_zero]
  refine (dist_reduction_valueStack_le (ε := (|1 - (w / w' : ℝ)| + 1 / q) * #X.pts) r r rfl rfl q0 w0 w1 fun a h =>
    (excess_eq_zero₂.2 ((red 0).mono (val_le_val r ?_ h))).trans_le (by positivity)).trans_eq (by ring)
  rw [mul_right_comm, add_mul _ (1 / _), Nat.cast_mul, Nat.cast_mul, show (q * w' - q * w : ℝ) = (1 - w / w') * (q * w') by field]
  gcongr (?_ + ?_) * _ <;> simp [q0.ne', Nat.succ_le_iff, w1]

theorem exists_bdl_dist_pile_le_ht_le (r : 0 ∈ X.unmarkedPoints) : ∃ C C' : ℝ, ∀ q > 0, ∀ w > 0, ∃ Y, Bdl Y ∧ dist Y (valueStack X q w) ≤ C / q ∧ ht Y ≤ C' * (q * w) := by
  obtain ⟨C, B⟩ := exists_bubbles 𝓜
  obtain ⟨ρ, s, s0, radius⟩ := exists_isRadius X.pts
  have n := card_pos.2 ⟨0, X.unmarkedPoints_subset r⟩
  have C1 := B.one_le
  refine ⟨2 * C + 1, 2 * (C * s * #X.pts), fun q q0 w w0 => ?_⟩
  obtain ⟨Y, b, d, low⟩ := B.exists_low X (q * w) radius s0.le
  replace d := (div_le_one (by positivity)).2 (d 0 r)
  replace low := (div_le_one (by positivity)).2 ((single_le_sum (fun a _ => sum_nonneg fun i _ => ht_nonneg (b a i)) r).trans low)
  rw [Jet.sum_blocks, sum_comm, sum_div] at d low
  obtain ⟨k, -, l⟩ := exists_le_of_sum_le ⟨⟨0, w0⟩, mem_univ _⟩ (g := fun _ => (2 / w : ℝ))
    (sum_add_distrib.trans_le ((add_le_add d low).trans_eq (by simp; field)))
  have l₁ := le_of_add_le_of_nonneg_left l (div_nonneg (sum_nonneg fun _ _ => ht_nonneg (b ..)) (by positivity))
  have l₂ := le_of_add_le_of_nonneg_right l (by positivity)
  rw [div_le_iff₀ (by positivity)] at l₁ l₂
  refine ⟨stack q fun i => Y 0 (i * w + k), isBundle_stack fun _ => b .., ?_, ?_⟩
  · rw [valueStack, dist_stack]; gcongr
    grw [sum_le_sum fun i _ => dist_triangle _ (X.value (q * w) 0 (i * w + k)) _, sum_add_distrib, l₁, sum_dist_offset (value_mono X ..),
      div_le_self zero_le_two (Nat.one_le_cast.2 w0)]
  · grw [ht_stack fun _ => b .., l₂]; apply le_of_eq; push_cast; field

end GaussianFoundations.Motives.Fields
end
end

-- Motives/ArtinInduction/Artin.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory ComplexConjugate
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g : G}

section
variable [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [IsFiniteMeasure ν] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {I : Type}
  {χ : I → C(G, ℂ)}

variable (ν) in
def mean : C(G, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous ⟨⟨fun f => ∫ x, f x ∂ν, fun f g => integral_add (integrable f.2) (integrable g.2)⟩,
  fun c f => integral_smul c f⟩ (ν.real univ) fun f => (norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm ..)

namespace Characters
variable (h : Characters μ χ)
include h

theorem comm (i x y) : χ i (x * y) = χ i (y * x) := by
  obtain ⟨_, _, _, π, -, -, -, e⟩ := h.rep i
  simp [e, Matrix.trace_mul_comm (π x)]

theorem cyclic (i) : Cyclic (χ i) := fun g => by
  obtain ⟨_, _, _, π, -, -, -, e⟩ := h.rep i
  simpa [e] using trace_mem (π g)

theorem cyclic_conj (i) : Cyclic (conj <| χ i ·) := fun g => by
  obtain ⟨_, _, _, π, -, -, -, e⟩ := h.rep i
  simpa only [e, map_pow, ← Matrix.conjTranspose_pow, Matrix.trace_conjTranspose] using! trace_mem (π g).conjTranspose

theorem weyl (w : IsWeyl g ν) (c) {f : G → ℂ} (cont : Continuous f) (comm : ∀ x y, f (x * y) = f (y * x)) :
    ∫ x in coset c, f x ∂ν = (ν.real (coset c) / μ.real (coset c)) • ∫ x in coset c, f x ∂μ := by
  refine (mean (ν.restrict (coset c))).eqOn_closure_span (g := (ν.real (coset c) / μ.real (coset c)) • mean (μ.restrict (coset c))) ?_ (h.dense ⟨f, cont⟩ comm)
  rintro _ ⟨i, rfl⟩
  obtain ⟨_, _, _, π, k, u, irr, e⟩ := h.rep i
  change ∫ x in coset c, χ i x ∂ν = (ν.real (coset c) / μ.real (coset c)) • ∫ x in coset c, χ i x ∂μ
  obtain one | ⟨a, b⟩ := or_and_left.2 ⟨w.kills c π k u irr, kills_of_invariant (fun _ => invariant_coset (measurePreserving_mul_left μ _) c) π k u irr⟩
  swap; · simp [e, a, b]
  have : EqOn (χ i) (fun _ => (QuotientGroup.lift _ π (Subgroup.normalClosure_le_normal (range_subset_iff.2 one)) c).trace) (coset c) := by
    rintro x rfl; exact e x
  simp only [setIntegral_congr_fun (measurableSet_coset c) this, setIntegral_const, smul_smul]
  rw [div_mul_cancel₀ _ ((measureReal_ne_zero_iff).2 ((isClopen_coset c).2.measure_ne_zero μ (QuotientGroup.mk_surjective c)))]

theorem dominated (w : IsWeyl g ν) : ∃ C, ∀ f : G → ℝ, Continuous f → (∀ x y, f (x * y) = f (y * x)) → 0 ≤ f → ∫ x, f x ∂ν ≤ C * ∫ x, f x ∂μ := by
  refine ⟨∑ c, ν.real (coset c) / μ.real (coset c), fun f cont comm pos => ?_⟩
  rw [← setIntegral_univ, show univ = ⋃ c : Component G, coset c by ext; simp, integral_iUnion_fintype measurableSet_coset
    (pairwise_disjoint_fiber _) fun _ => integrable cont, Finset.sum_mul]
  gcongr with c
  have := h.weyl w c (f := (f ·)) (by fun_prop) fun x y => by rw [comm]
  simp only [integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_inj] at this
  exact this.trans_le (mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable cont) (.of_forall pos)) (by positivity))

theorem integral_sum (t : Finset I) (a : I → ℂ) {j} (m : j ∉ t → a j = 0) : ∫ x, (∑ i ∈ t, a i * χ i x) * conj (χ j x) ∂μ = a j := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun _ _ => by exact integrable]
  classical simp +contextual [integral_const_mul, h.orthonormal, m]

theorem bessel (w : IsWeyl g ν) {F : G → ℂ} (c : Continuous F) (s : (fun k => F (g ^ (k + 1))) ∈ sums) :
    ∀ᶠ i in cofinite, ∫ x, F x * conj (χ i x) ∂ν = 0 := by
  choose m e using fun i => w.int (F := fun x => F x * conj (χ i x)) (by fun_prop) (sums.mul_mem s (h.cyclic_conj i g))
  obtain ⟨C, dom⟩ := h.dominated w
  obtain ⟨K, le⟩ := c.bounded_above_of_compact_support (.of_compactSpace _)
  suffices Summable fun i => (m i : ℝ) ^ 2 from (this.tendsto_cofinite_zero.eventually_lt_const one_pos).mono fun i l => by
    rw [sq_lt_one_iff_abs_lt_one] at l
    simp [e, Int.abs_lt_one_iff.1 (mod_cast l)]
  refine summable_of_sum_le (c := (K * C) ^ 2) (fun _ => sq_nonneg _) fun t => ?_
  let p (x) := ∑ i ∈ t, m i * χ i x
  have : Continuous p := by fun_prop
  have pair (ν : Measure G) [IsFiniteMeasure ν] {F : G → ℂ} (c : Continuous F) (e : ∀ i ∈ t, ∫ x, F x * conj (χ i x) ∂ν = m i) :
      ∫ x, F x * conj (p x) ∂ν = (∑ i ∈ t, (m i : ℝ) ^ 2 : ℝ) := by
    simp only [p, map_sum, map_mul, Finset.mul_sum, mul_left_comm (F _)]
    rw [integral_finsetSum _ fun _ _ => by exact integrable]
    simp +contextual [integral_const_mul, e, sq]
  have two := pair μ this fun i n => h.integral_sum t (m ·) (absurd n)
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_inj] at two
  have := calc ∑ i ∈ t, (m i : ℝ) ^ 2
    _ ≤ ‖∫ x, F x * conj (p x) ∂ν‖ := by rw [pair ν c fun i _ => e i, Complex.norm_real]; exact le_abs_self _
    _ ≤ ∫ x, K * ‖p x‖ ∂ν := norm_integral_le_of_norm_le integrable (.of_forall fun x => norm_mul_le_of_le (le x) (by simp))
    _ ≤ ∫ x, K * (C * ‖p x‖) ∂μ := by
      simp only [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (dom _ this.norm (fun x y => by simp [p, h.comm _ x]) fun _ => norm_nonneg _) ((norm_nonneg _).trans (le 1))
    _ ≤ ∫ x, ((K * C) ^ 2 + ‖p x‖ ^ 2) / 2 ∂μ := integral_mono integrable integrable fun x => by linarith [sq_nonneg (K * C - ‖p x‖)]
  rw [integral_div, integral_add integrable integrable, two, integral_const, probReal_univ, one_smul] at this
  linarith

theorem eventually_zero {φ : G → ℂ} (cont : Continuous φ) (comm : ∀ x y, φ (x * y) = φ (y * x)) (cyc : Cyclic φ) (c : Component G) :
    ∀ᶠ i in cofinite, ∫ x in coset c, φ x * conj (χ i x) ∂μ = 0 := by
  classical
  obtain ⟨g, e : _ = c, ν, _, w⟩ := exists_weyl c
  have : NeZero (orderOf c) := ⟨(orderOf_pos c).ne'⟩
  have key (z : ℂ) (one : z ^ orderOf c = 1) :
      ∀ᶠ i in cofinite, ∑ j : Fin (orderOf c), z ^ j.1 * ∫ x in coset (c ^ j.1), φ x * conj (χ i x) ∂ν = 0 := by
    have k (c) : Continuous ((coset c).indicator φ) := (isClopen_coset c).continuous_indicator cont
    refine (h.bessel w (F := fun x => ∑ j : Fin (orderOf c), z ^ j.1 * (coset (c ^ j.1)).indicator φ x) (by fun_prop) ?_).mono fun i zero => ?_
    · convert sums.mul_mem (geom_mem z) (cyc g) with k
      rw [Fintype.sum_eq_single (Fin.ofNat _ (k + 1)) fun j n => ?_]
      · simp [e, ← pow_eq_pow_mod _ one]
      · have : c ^ (k + 1) ≠ c ^ j.1 := fun e => n (Fin.ext ((pow_inj_mod.1 e).trans (Nat.mod_eq_of_lt j.2)).symm)
        simp [e, this]
    simp only [Finset.sum_mul, mul_assoc] at zero
    rw [integral_finsetSum _ fun _ _ => by exact integrable] at zero
    simpa only [integral_const_mul, ← integral_indicator (measurableSet_coset _), indicator_mul_left] using zero
  obtain ⟨z, root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (orderOf c)
  filter_upwards [eventually_all.2 fun j : Fin (orderOf c) => key (z ^ j.1) (by rw [pow_right_comm, root.1, one_pow])] with i zero
  have := congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (fun a b e => Fin.ext (root.pow_inj a.2 b.2 e)) zero) 1
  rw [Fin.val_one', pow_mod_orderOf, pow_one, h.weyl w c (by fun_prop) fun x y => by rw [comm, h.comm]] at this
  exact (smul_eq_zero.1 this).resolve_left <| div_ne_zero (e ▸ w.pos.ne') <|
    (measureReal_ne_zero_iff).2 ((isClopen_coset c).2.measure_ne_zero μ (QuotientGroup.mk_surjective c))

theorem mem_span (φ : C(G, ℂ)) (comm : ∀ x y, φ (x * y) = φ (y * x)) (cyc : Cyclic φ) : φ ∈ Submodule.span ℂ (range χ) := by
  let a (i) := ∫ x, φ x * conj (χ i x) ∂μ
  have fin : {i | a i ≠ 0}.Finite := eventually_cofinite.1 <| (eventually_all.2 (h.eventually_zero φ.continuous comm cyc)).mono fun i z => by
    unfold a
    rw [← setIntegral_univ, show univ = ⋃ c : Component G, coset c by ext; simp, integral_iUnion_fintype measurableSet_coset
      (pairwise_disjoint_fiber _) fun _ => by exact integrable]
    simp [z]
  suffices φ - ∑ i ∈ fin.toFinset, a i • χ i = 0 from sub_eq_zero.1 this ▸ Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  generalize e : φ - _ = f
  have e (x) : f x = φ x - ∑ i ∈ fin.toFinset, a i * χ i x := by simp [← e]
  have zero (j) : ∫ x, f x * conj (χ j x) ∂μ = 0 := by
    simp only [e, sub_mul]
    rw [integral_sub integrable integrable, h.integral_sum _ a (by simp), sub_self]
  have : ∫ x, conj (f x) * f x ∂μ = 0 := (mean μ ∘L ContinuousLinearMap.mul ℂ _ (star f)).eqOn_closure_span (g := 0)
    (forall_mem_range.2 fun j => by simpa [← integral_conj] using! congrArg conj (zero j)) (h.dense f fun x y => by simp only [e, comm x, h.comm _ x])
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at this
  ext x
  by_contra n
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) (f := fun x => ‖f x‖ ^ 2) (f.continuous.norm.pow 2) (.of_compactSpace _)
    (fun _ => sq_nonneg _) (by simpa)).ne' this

end Characters
end

theorem Cyclic.isRationalCharacter {φ : G → ℂ} (cyc : Cyclic φ) (cont : Continuous φ) (comm : ∀ x y, φ (x * y) = φ (y * x)) : IsRationalCharacter φ := by
  borelize G
  have := metrizable (G := G)
  obtain ⟨μ, _, _⟩ := Galois.exists_haar G
  obtain ⟨I, χ, h⟩ := exists_characters μ
  refine Submodule.span_mono ?_ (cyc.mem_span (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h.cyclic i)
    (Submodule.apply_mem_span_image_of_mem_span (ContinuousMap.coeFnLinearMap ℂ) (h.mem_span ⟨φ, cont⟩ comm cyc)))
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  obtain ⟨ι, _, _, π, c, -, -, e⟩ := h.rep i
  have f := Fintype.equivFin ι
  exact ⟨Fintype.card ι, ⟨(Matrix.reindexAlgEquiv ℂ ℂ f).toMulEquiv.toMonoidHom.comp π, c.matrix_reindex f f⟩,
    funext fun g => (e g).trans (f.symm.sum_comp fun i => π g i i).symm⟩

end GaussianFoundations.Motives.Induction
end
end

-- Motives/GaloisMarks/UniformErrorLevels.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks.Setup
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] (A : Setup D G)
  {w : ℕ} {e d h h' ℓ ξ ξ' ξ₀ P τ s x : ℝ} {X : L.Sub Unit}

structure Scale (w : ℕ) (e : ℝ) : Prop where
  data : A.BoundsData e⁻¹
  width : w = e⁻¹ ^ 7

def Steady (w : ℕ) (e τ s : ℝ) : Prop := ∀ ⦃ξ⦄, Beyond (w ^ 5) ξ → ∀ g x, |x| ≤ e ^ 3 → s - e ≤ rk (A.Y ξ g (τ + x)) ∧ rk (A.Y ξ g (τ + x)) ≤ s + e

structure Level [Fintype G] (w : ℕ) (e τ s : ℝ) (X : L.Sub Unit) : Prop extends A.Below w 0 (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X where
  steady : A.Steady w e τ s
  on : On (A.C.sites ∪ A.S) X
  probe {ξ : ℝ} : Beyond (w ^ 5) ξ → (s - 2 * e) * cop G w ≤ 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g)
  strips {ξ h : ℝ} : Beyond (w ^ 5) ξ → h ∈ Icc e e⁻¹ → (s - 2 * e) * co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) ≤ 𝔼 g, exc X (A.Kb w (e ^ 5) h ξ g)

variable {A}

theorem BoundsData.scale {n : ℕ} (h : A.BoundsData n) : A.Scale (n ^ 7) (n : ℝ)⁻¹ := ⟨by simpa, by simp⟩

theorem BoundsData.ht_K [Fintype G] (k : A.BoundsData w) (f : Fits w ℓ h) (l : h ≤ w ^ 2 * ℓ) (p : 0 < h') (m : h' ≤ h) (ξ g) :
    Bdl (A.K w ξ ℓ h' g) ∧ ht (A.K w ξ ℓ h' g) ≤ w ^ 4 * exp (ξ - A.t) * (1 - rk (A.K w ξ ℓ h g)) := by
  have f' : Fits w ℓ h' := ⟨f.pos, f.le, p, m.trans f.thin⟩
  have := k.pos; have := f.pos; have := A.Γ_nonneg; have := f.thick
  refine ⟨A.bundle_strip_kernel _ _ f', ?_⟩
  grw [A.ht_K _ _ f', A.rk_K _ _ f, sub_sub_cancel, co, co, m]; gcongr
  grw [l, show A.Γ ≤ w by linarith [k.Γ_le]]; field_simp; linarith [k.gap 2 3, k.gap 0 3]

theorem BoundsData.light [Fintype G] [Locals L] (k : A.BoundsData w) (x : Trimmed (w ^ 9 * exp (-A.t)) X) (f : Fits w ℓ h) (l : h ≤ w ^ 2 * ℓ) (p : 0 ≤ ξ) (g) :
    Light (w ^ 11 * exp (ξ - A.t)) (A.K w ξ ℓ h g) X := by
  have := k.pos
  refine (Light.of_trimmed x (by positivity) (A.bundle_strip_kernel _ _ f) (k.ht_K f l f.thick le_rfl ξ g).2).mono ?_
  grw [show -A.t ≤ ξ - A.t by linarith, ← add_mul]; gcongr; linarith [k.gap 9 11, k.gap 4 11, (k.pow 11).pos]

theorem excess_K_sup_le [Fintype G] [Averages L] (f : Fits w ℓ h) (g') {Y} (o : On A.S Y) (g) (X) :
    exc X (A.K w ξ ℓ h g' ⊔ Y) ≤ exc X (A.K w ξ ℓ h g' ⊔ A.Y ξ' g τ) + exc (A.Y ξ' g τ) Y * co G w ℓ h := by
  have i {Y : L.Sub Unit} (o : On A.S Y) := (On.indep (A.on_K w ξ ℓ h g') o A.disjoint).rk_sup
  refine (excess_triangle₄ _ (A.K w ξ ℓ h g' ⊔ A.Y ξ' g τ) _).trans (add_le_add le_rfl ?_)
  rw [exc, exc, ← sup_sup_distrib_left, i o, i ((On _).sup (A.on_Y ..) o), A.rk_K _ _ f]; linarith

namespace Scale
variable (c : A.Scale w e)
include c

theorem pos : 0 < e := inv_pos.1 c.data.pos
theorem small : e ≤ 10000⁻¹ := le_inv_of_le_inv₀ (by norm_num) c.data.big
theorem le : A.BoundsData w := c.width ▸ c.data.pow 7
theorem inv : (w : ℝ)⁻¹ = e ^ 7 := by simp [c.width]

theorem gap (m n : ℕ) (k : m < n := by norm_num) : 0 < e ^ n ∧ 10000 * e ^ n ≤ e ^ m := ⟨pow_pos c.pos _, by simpa using c.data.inv_gap m n k⟩

theorem short (m : h ∈ Icc e e⁻¹) : Short w (e ^ 5) h :=
  ⟨pow_pos c.pos _, by linarith [c.gap 0 5], by linarith [c.inv, c.gap 5 7], c.pos.trans_le m.1,
    by linarith [c.width, c.data.gap 1 7, m.2, c.data.pos], by linarith [c.inv, c.gap 1 7, m.1]⟩

theorem flat (m : h ∈ Icc e e⁻¹) : h * (1 + e ^ 5) ≤ w ^ 2 * (e ^ 5 * (1 + e ^ 5)) := by
  have := c.pos; grw [m.2, c.width]; field_simp; linarith [c.gap 0 8]

theorem inv_pow_five_pow_five_le : (((w : ℝ) ^ 5) ^ 5)⁻¹ ≤ w ^ 2 * (((w : ℝ) ^ 5) ^ 2)⁻¹ := by have := c.le.pos; field_simp; exact (c.le.pow 17).one_le

theorem mass_mem (m : h ∈ Icc e e⁻¹) : h * (1 + e ^ 5) * (e ^ 5 * (1 + e ^ 5)) ∈ Icc (w : ℝ)⁻¹ (e ^ 3) := by
  have := c.pos; have := this.trans_le m.1
  constructor
  · grw [c.inv, ← m.1]; linarith [c.gap 6 7, c.gap 0 11, c.gap 0 16]
  · grw [m.2]; field_simp; linarith [c.small, c.gap 0 6, c.gap 0 11]

theorem rk_mem (t : A.Steady w e τ s) (f : Beyond (w ^ 5) ξ) (g) : s - e ≤ rk (A.Y ξ g τ) ∧ rk (A.Y ξ g τ) ≤ s + e := by
  simpa only [add_zero] using t f g 0 (by simp [c.pos.le])

variable [Averages L] [Fintype G]

theorem expect_excess_le₂ (t : A.Steady w e τ s) (b : A.Below w ξ₀ (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X) (l : ξ₀ < ξ) (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) ξ')
    (n : |ξ - ξ'| ≤ e ^ 5) : 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g ⊔ A.Y ξ' g τ) ≤ 3 * e * cop G w := by
  have k := c.le; have i := k.fits (k.pow 5); have p : 0 < cop G w := i.co_pos; have := c.pos
  have key (g) : exc (A.Y ξ g (τ - (w : ℝ)⁻¹)) (A.Y ξ' g τ) ≤ 2 * e := by
    have : A.Y ξ g (τ - (w : ℝ)⁻¹) ≤ A.Y ξ' g (τ + -e ^ 3) := by
      refine (k.step_le (f.of_le k.pos.le (k.le_pow 5)) (f'.of_le k.pos.le (k.le_pow 5)) n (by linarith [c.inv, c.gap 5 7])
        (by linarith [c.gap 0 5]) g _).trans (Flag.step_le _ ?_)
      grw [show 12 * A.b / A.ι ≤ e⁻¹ from (div_le_iff₀ A.ι_pos).2 (by linarith [c.data.b, A.b_pos]), c.inv, show e⁻¹ * e ^ 5 = e ^ 4 by field_simp]
      linarith [c.gap 3 4, c.gap 3 7]
    grw [excess_mono₃ this le_rfl, excess_of_ge₂ (Flag.step_le _ (by linarith [c.gap 0 3]))]
    linarith [t f' g (-e ^ 3) (by rw [abs_neg, abs_of_pos (by positivity)]), c.rk_mem t f' g]
  grw [Finset.expect_le_expect fun g _ => (excess_K_sup_le i g (A.on_Y ξ' g τ) g X).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (key g) p.le)),
    Finset.expect_add_distrib, b.le le_rfl f l, Fintype.expect_const, ← add_mul]
  gcongr; linarith [c.inv, c.gap 1 7]

variable [Stepanov L]

theorem exists_steady (x) : ∃ τ ∈ Icc x (x + e), ∃ s, A.Steady w e τ s := by
  have p := c.pos
  obtain ⟨ξ₁, f₁⟩ := (eventually_beyond (w ^ 5)).exists
  obtain ⟨τ, m, k⟩ := exists_flat (n := ⌈2 / e⌉₊) (θ := 2 * e ^ 3) (by simp) (A.Y ξ₁ 1) x (by positivity) (by positivity)
  refine ⟨τ, ⟨m.1, m.2.trans ?_⟩, rk (A.Y ξ₁ 1 τ), fun ξ f g x n => ?_⟩
  · grw [Nat.ceil_lt_add_one (by positivity)]; gcongr; field_simp; nlinarith [c.small]
  grw [← Nat.le_ceil (2 / e), inv_div] at k
  have a := c.le.one_law f f₁ (τ + x - (w : ℝ)⁻¹); have b := c.le.one_law f₁ f (τ + x)
  obtain ⟨⟩ := abs_le.1 n
  rw [sub_add_cancel] at a; rw [c.inv] at a b; rw [A.rk_Y ξ g]
  have := c.gap 3 7; have := c.gap 1 7
  have mono (x y) (l : x ≤ y) := rk_mono ((A.Y ξ₁ 1).step_le l)
  constructor
  · linarith [mono (τ + x + e ^ 7) (τ + 2 * e ^ 3) (by linarith), mono (τ - 2 * e ^ 3) τ (by linarith)]
  · linarith [mono (τ - 2 * e ^ 3) (τ + x - e ^ 7) (by linarith), mono τ (τ + 2 * e ^ 3) (by linarith)]

theorem exists_grid (l : e ≤ d) (x) : ∃ τ s : ℕ → ℝ, (∀ k : ℕ, τ k ∈ Icc (x - d + k * d) (x + k * d)) ∧ ∀ k, A.Steady w e (τ k) (s k) := by
  choose τ m s t using fun k : ℕ => c.exists_steady (x - d + k * d)
  exact ⟨τ, s, fun k => ⟨(m k).1, by linarith [(m k).2]⟩, t⟩

theorem exists_level (t : A.Steady w e τ s) : ∃ X, A.Level w e τ s X := by
  obtain ⟨X, o, b, p, q⟩ := c.le.exists_sections τ
  have := c.gap 3 7; have := c.gap 1 7; have := c.inv
  refine ⟨X, b, t, o, fun f => le_trans (mul_le_mul_of_nonneg_right ?_ (c.le.fits (c.le.pow 5)).co_pos.le) (p f), fun f m => ?_⟩
  · linarith [t f 1 (w : ℝ)⁻¹ (by rw [abs_of_pos] <;> linarith)]
  obtain ⟨a, b⟩ := c.mass_mem m
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (c.short m).fits.co_pos.le) (q f (c.short m).fits ⟨a, by linarith [c.gap 0 3]⟩)
  linarith [t f 1 _ ((abs_of_pos (by linarith)).trans_le b)]

end Scale

variable (L) in
structure Leaves where
  τ : ℕ → ℝ
  X : ℕ → L.Sub Unit
  z : ℕ → L.Sub Unit
  r : ℕ → ℝ
  neutral (k) : Neutral (z k)
  mem (k) : r k ∈ Icc 0 1

variable (A) (B : Leaves L)

@[simp] def onStrips (w : ℕ) (δ h ξ : ℝ) (g : G) : Kind × ℕ → L.Sub Unit
  | (.lower, k) => A.Y ξ g (B.τ k)
  | (.upper, k) => B.X k
  | (.test, k) => B.z k
  | (.twist, k) => A.K w ξ (δ * (1 + δ)) (B.r k * h + h * δ) g

variable [Locals L]

@[simp] def atPlace (h ξ : ℝ) (g : G) (ω : PrimePlace L) : Kind × ℕ → (Loc ω.2 (D.thick h (ξ - A.t) ω)).Sub Unit
  | (.lower, k) => redAt _ _ (A.Y ξ g (B.τ k))
  | (.upper, k) => redAt _ _ (A.Y (ξ + log ω.1) (g * A.F ω) (B.τ k))
  | (.test, k) => redAt _ _ (B.z k)
  | (.twist, k) => twistAt _ _ (D.thick (B.r k * h) (ξ - A.t) ω)

variable [Fintype G]

theorem meas_atPlace (h ξ g i) : Meas Prod.snd (D.thick h (ξ - A.t)) (A.atPlace B h ξ g · i) := by
  obtain ⟨_ | _ | _ | _, k⟩ := i <;> simp only [atPlace]
  · exact Meas.redAt _
  · have m (i) : MeasurableSet ((fun ω : PrimePlace L => (ω.1, A.F ω)) ⁻¹' {i}) :=
      measurableSet_setOfPred.2 (((IsMarks.of_prime id).prod A.marks).measurable (fun j _ => j = i) fun _ => measurable_const)
    have := Meas.splice (fun i : Nat.Primes × G => Meas.redAt (v := Prod.snd) (a := D.thick h (ξ - A.t)) (A.Y (ξ + log i.1) (g * i.2) (B.τ k))) m
    dsimp only at this; exact this
  · exact Meas.redAt _
  · exact Meas.twistAt (measurable_thick ..)

variable {A} [Averages L] [Stepanov L]

theorem Scale.far_leaves (c : A.Scale w e) (m : h ∈ Icc e e⁻¹) (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) P) (l : ξ₀ ≤ P) {s : ℕ → ℝ}
    (t : ∀ k, A.Steady w e (B.τ k) (s k)) (b : ∀ k, A.Below w ξ₀ (B.τ k - (w : ℝ)⁻¹) (w : ℝ)⁻¹ (B.X k)) (o : ∀ k, On A.S (B.z k))
    (E : Term (Kind × ℕ)) (n : E.size ≤ w) :
    𝔼 g, max (∫ ω, shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω)) ∂window D (e ^ 5) P) 0 ≤
      E.size * (7 * e ^ 6) := by
  have k := c.le; have S := c.short m; have := c.pos; have ph := S.thick; have pos := (k.pow 5).far_pos f
  have : 0 < cop G w := (k.fits (k.pow 5)).co_pos
  refine (k.far_terms (ε := 3 * e) S f' (A.meas_atPlace B h ξ) (fun g ω i => On.compl ?_ A.disjoint) (fun g i => ?_) (by positivity)
    (fun ω mem fine i => ?_) E n).trans (by nlinarith [c.gap 6 10, E.one_le_size])
  · obtain ⟨_ | _ | _ | _, j⟩ := i
    exacts [on_redAt (A.on_Y ..), on_redAt (A.on_Y ..), on_redAt (o j), on_twistAt]
  · have K := k.ht_K S.fits (c.flat m) S.fits.thick le_rfl ξ g
    have ind {Y : L.Sub Unit} (o : On A.S Y) (b) (l : ht Y ≤ w * exp (ξ - A.t)) : Light (w ^ 11 * exp (ξ - A.t)) (A.Kb w (e ^ 5) h ξ g) Y :=
      (Light.of_indep (On.indep o (A.on_K ..) A.disjoint.symm) b K.1 l K.2).mono (by rw [← add_mul]; gcongr; linarith [k.gap 1 11, k.gap 4 11, k.pos])
    obtain ⟨_ | _ | _ | _, j⟩ := i
    · exact ind (A.on_Y ..) (A.bundle_markingAverage ..) (k.ht_Y (f.of_le k.pos.le (k.le_pow 5)) ..)
    · exact k.light (b j).1 S.fits (c.flat m) pos.le g
    · exact ind (o j) (B.neutral j).1 ((B.neutral j).2.trans_le (by positivity))
    obtain ⟨r, r'⟩ := B.mem j
    have le : B.r j * h + h * e ^ 5 ≤ h * (1 + e ^ 5) := by nlinarith
    have K := k.ht_K S.fits (c.flat m) (by positivity) le ξ g
    exact (Light.of_le (A.K_le _ _ S.fits (by positivity) le le_rfl le_rfl) K.1 K.2).mono (by grw [k.pow_le 4 11])
  have zero {α} [Lattice α] [OrderBot α] [RankLattice α] {x y : G → α} (l : ∀ g, x g ≤ y g) : 𝔼 g, exc (x g) (y g) ≤ 3 * e * cop G w := by
    simp only [excess_eq_zero₂.2 (l _), Finset.expect_const_zero]; positivity
  have a := thick_pos fine.1 ph (ξ - A.t)
  obtain ⟨_ | _ | _ | _, j⟩ := i
  · exact zero fun _ => le_sup_left
  · have := (k.pow 5).far_pos f'; have := S.pos; obtain ⟨⟩ := mem
    refine le_trans ?_ (c.expect_excess_le₂ (ξ := ξ + P + e ^ 5) (ξ' := ξ + log ω.1) (t j) (b j) (by linarith) (f.mono (by linarith)) (f.mono (by linarith))
      (by rw [abs_of_pos] <;> linarith))
    conv_rhs => rw [← expect_mul_right _ (A.F ω)]
    refine Finset.expect_le_expect fun g _ => le_trans ?_ ((redAt ω.2 (D.thick h (ξ - A.t) ω)).excess_spec_le ..)
    rw [redAt_sup_indep (On.indep (A.on_K ..) (A.on_Y ..) A.disjoint), sup_comm]; rfl
  · exact zero fun _ => le_sup_left
  refine zero fun g => ?_
  obtain r | r := (B.mem j).1.eq_or_lt
  · rw [atPlace, twistAt_eq_top a (by simp [← r, PrimeDivisors.thick])]; simp
  · exact ((k.redLE_thick_K_Kp S fine mem ξ g (mul_pos r ph) (mul_le_of_le_one_left ph.le (B.mem j).2)).le_sup_twistAt fine.regular a).trans (sup_comm ..).le

end GaussianFoundations.Motives.Marks.Setup
end
end

-- Motives/GaloisMarks/ValueBounds.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]
  {w n : ℕ} {a b e d h H ℓ ξ ξ' ξ₀ P M x ε : ℝ} {X : L.Sub Unit} {v : L.Place} {ω : PrimePlace L} {p : Nat.Primes}

theorem exc_redAt_mono₃ (r : RegularPlace v) (p : 0 < a) (l : a ≤ b) (X Y : L.Sub Unit) : exc (redAt v a X) (redAt v a Y) ≤ exc (redAt v b X) (redAt v b Y) := by
  simpa [r.locDist_eq p, r.locDist_eq (p.trans_le l), dist_eq_two_mul_excess] using Integers.monotone_locDist v X Y l

theorem excess_redAt_aut_smul (r : RegularPlace v) (p : 0 < a) (τ : Aut L) (X Y : L.Sub Unit) :
    exc (redAt v a (τ • X)) (redAt v a (τ • Y)) = exc (redAt v a X) (redAt v a Y) := by
  have := Aut.locDist_smul τ v a X Y
  rw [r.locDist_eq p, r.locDist_eq p] at this; simpa [dist_eq_two_mul_excess] using this

theorem Light.hasTotalLengthLeCost_excess_sub {N : L.Sub Unit} (k : Light H N X) : HasTotalLengthLeCost (H * (1 - rk N)) fun v a => exc X N - exc (redAt v a X) (redAt v a N) :=
  (Tracks.hasTotalLengthLeCost_dist_of_tracks k).mono le_rfl fun v _ a _ => by simp [exc, dist_of_le ((redAt v a).sup_le X N)]

theorem cost_lengthBound_expect {f : G → L.Place → ℝ → ℝ} (k : ∀ g, HasTotalLengthLeCost H (f g)) : HasTotalLengthLeCost H fun v a => 𝔼 g, f g v a := by
  simpa [Fintype.expect_eq_sum_div_card, inv_mul_eq_div] using (HasTotalLengthLeCost.sum (s := .univ) fun g _ => k g).const_mul (c := (Fintype.card G : ℝ)⁻¹) (by positivity)

namespace Setup
variable (A : Setup D G)

def value (w : ℕ) (ξ ℓ H : ℝ) (X : L.Sub Unit) : ℝ := (𝔼 g, exc X (A.K w ξ ℓ H g)) / co G w ℓ H

def spill (w : ℕ) (ξ ℓ H τ : ℝ) (X : L.Sub Unit) : ℝ := (𝔼 g, exc X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ)) / co G w ℓ H

def fill (w : ℕ) (ξ ℓ H : ℝ) (X : L.Sub Unit) (v : L.Place) (a : ℝ) : ℝ := (𝔼 g, exc (redAt v a X) (redAt v a (A.K w ξ ℓ H g))) / co G w ℓ H

def gap (h ξ : ℝ) (k : ℕ) (ω : PrimePlace L) : ℝ := flagDist ω.2 (D.thick h (ξ - A.t) ω) (A.Y ξ 1) (A.Y (ξ + k * log ω.1) (A.F ω ^ k))

structure IsGrid (d : ℝ) (n : ℕ) (τ : ℕ → ℝ) : Prop where
  pos : 0 < d
  mem (k : ℕ) : τ k ∈ Icc (-(2 * A.b) - d + k * d) (-(2 * A.b) + k * d)
  long : 4 * A.b ≤ n * d

variable {A}

theorem BoundsData.cost_lengthBound_value_sub_fill (k : A.BoundsData w) (x : Trimmed (w ^ 9 * exp (-A.t)) X) (f : Fits w ℓ H) (l : H ≤ w ^ 2 * ℓ) (p : 0 ≤ ξ) :
    HasTotalLengthLeCost (w ^ 11 * exp (ξ - A.t)) fun v a => A.value w ξ ℓ H X - A.fill w ξ ℓ H X v a := by
  have c := f.co_pos (G := G)
  refine ((cost_lengthBound_expect fun g => A.rk_K ξ g f ▸ (k.light x f l p g).hasTotalLengthLeCost_excess_sub).const_mul (inv_pos.2 c).le).mono (by rw [sub_sub_cancel]; field_simp; rfl) fun v _ a _ => ?_
  rw [Finset.expect_sub_distrib, inv_mul_eq_div, sub_div]; rfl

variable [Averages L]

omit [Fintype G] in
theorem IsGrid.flagDist {τ} (i : A.IsGrid d n τ) (k : A.BoundsData M) (f : Beyond M ξ) (f' : Beyond M ξ') (r : RegularPlace v) (p : 0 < a) (g u) :
    |flagDist v a (A.Y ξ 1) (A.Y ξ' u) - 2 * (d * ∑ j ∈ .range n, exc (redAt v a (A.Y ξ g (τ j))) (redAt v a (A.Y ξ' (g * u) (τ j))))| ≤ 4 * d := by
  have s {ξ} (f : Beyond M ξ) (g) := ((k.markingAverage_lawSupportedIn f g).map (redMap v a)).mono (Icc_subset_Icc_right (by linarith [i.long] : 2 * A.b ≤ -(2 * A.b) + n * d))
  rw [← Aut.flagDist_smul (A.γ g), A.smul_Y, A.smul_Y, mul_one, r.flagDist_eq p]
  exact (rounds_of_mem i.mem _).dist (by simp) (rounds_of_mem i.mem _) i.pos.le (s f _) (s f' _) (by simp [(isSpec_redMap v a).mean])

theorem crossing_step (o : A.Fine ω) (f : Fits w ℓ H) (p : 0 < h) (l : 4 * h ≤ H) (ξ τ X) (k : ℕ) :
    exc (redAt ω.2 (D.thick h (ξ - A.t) ω) (A.Y ξ 1 τ)) (redAt _ _ (A.Y (ξ + k * log ω.1) (A.F ω ^ k) τ)) ≤
      2 * (A.spill w ξ ℓ H τ X + A.spill w (ξ + k * log ω.1) ℓ H τ X + (rk (A.Y ξ 1 τ) - A.fill w ξ ℓ H X ω.2 (D.thick h (ξ - A.t) ω))) := by
  have a := thick_pos o.1 p (ξ - A.t)
  have f' : Fits w ℓ (H / 2) := ⟨f.pos, f.le, by linarith, by linarith [f.thin]⟩
  have cross (g) := ((o.iterate f p (by linarith) ξ g k).le o.regular a).trans <| (redAt _ _).mono <|
    have a : 0 < h / 2 ^ k := by positivity
    have b : h / 2 ^ k ≤ h := div_le_self p.le (one_le_pow₀ one_le_two)
    A.K_le (h' := H / 2) _ _ ⟨f.pos, f.le, by linarith, by linarith [f.thin]⟩ f'.thick.le (by linarith) le_rfl le_rfl
  generalize D.thick h (ξ - A.t) ω = α at *; generalize ξ + k * log ω.1 = ξ' at *; generalize A.F ω ^ k = u at *
  have R {ξ g H} (f : Fits w ℓ H) {Z : (Loc ω.2 α).Sub Unit} (z : On A.S Z) : rk (Z ⊔ redAt _ _ (A.K w ξ ℓ H g)) = 1 - (1 - rk Z) * co G w ℓ H := by
    have := rk_sup_add_inf Z (redAt _ _ (A.K w ξ ℓ H g))
    rw [rk_inf_redAt z (On.compl (A.on_K ..) A.disjoint.symm), Spec.rk_eq, A.rk_K _ _ f] at this; linarith
  have on {ξ g} : On A.S (redAt ω.2 α (A.Y ξ g τ)) := on_redAt (A.on_Y ..)
  have E (ξ g) := (redAt ω.2 α).excess_spec_le X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ)
  simp only [redAt_sup_indep (On.indep (A.on_K ..) (A.on_Y ..) A.disjoint)] at E
  have key (g) : exc (redAt ω.2 α (A.Y ξ 1 τ)) (redAt _ _ (A.Y ξ' u τ)) * co G w ℓ H / 2 ≤ exc X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ) +
      exc X (A.K w ξ' ℓ H (g * u) ⊔ A.Y ξ' (g * u) τ) + (rk (A.Y ξ 1 τ) * co G w ℓ H - exc (redAt ω.2 α X) (redAt _ _ (A.K w ξ ℓ H g))) := by
    have lat (x y y' K K' N : (Loc ω.2 α).Sub Unit) (l : K ≤ N) (l' : K' ≤ N) :
        rk (y ⊔ y' ⊔ N) - rk (y' ⊔ N) ≤ exc x (K ⊔ y) + exc x (K' ⊔ y') + (rk (y ⊔ K) - rk K - exc x K) := by
      have u := excess_triangle₄ y (x ⊔ K) (y' ⊔ N)
      grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_right l), excess_mono₃ (le_refl x) (sup_le (le_sup_of_le_right l') le_sup_left : K' ⊔ y' ≤ y' ⊔ N)] at u
      simp only [exc, sup_assoc, show y ⊔ (x ⊔ K) = x ⊔ (K ⊔ y) by ac_rfl, sup_comm y K] at u ⊢; linarith
    have := lat (redAt _ _ X) (redAt _ _ (A.Y ξ g τ)) (redAt _ _ (A.Y ξ' (g * u) τ)) _ _ _ (cross g)
      ((redAt _ _).mono (A.K_le _ _ f f'.thick.le (by linarith) le_rfl le_rfl))
    grw [R f' ((On _).sup on on), R f' on, R f on, E, E] at this
    simp only [Spec.rk_eq, A.rk_K _ _ f, A.rk_Y ξ g, show co G w ℓ (H / 2) = co G w ℓ H / 2 by unfold co; ring] at this
    rw [← excess_redAt_aut_smul o.regular a (A.γ g), A.smul_step, A.smul_step, mul_one, exc, Spec.rk_eq]; linarith
  have := Finset.le_expect Finset.univ_nonempty fun g _ => key g
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    expect_mul_right fun g => exc X (A.K w ξ' ℓ H g ⊔ A.Y ξ' g τ)] at this
  have c := f.co_pos (G := G)
  unfold spill fill; field_simp; linarith

theorem IsGrid.gap_le {τ} (i : A.IsGrid d n τ) (m : A.BoundsData M) (far : Beyond M ξ) (o : A.Fine ω) (f : Fits w ℓ H) (p : 0 < h) (l : 4 * h ≤ H)
    (X : ℕ → L.Sub Unit) (k : ℕ) : A.gap h ξ k ω ≤ 4 * d + 4 * (d * ∑ j ∈ .range n, (A.spill w ξ ℓ H (τ j) (X j) +
      A.spill w (ξ + k * log ω.1) ℓ H (τ j) (X j) + (rk (A.Y ξ 1 (τ j)) - A.fill w ξ ℓ H (X j) ω.2 (D.thick h (ξ - A.t) ω)))) := by
  have := i.pos; have := log_prime_pos ω.1
  have u := (abs_le.1 (i.flagDist m far (far.mono (ξ' := ξ + k * log ω.1) (le_add_of_nonneg_right (by positivity))) o.regular
    (thick_pos o.1 p (ξ - A.t)) 1 (A.F ω ^ k))).2
  grw [one_mul, Finset.sum_le_sum fun j _ => crossing_step o f p l ξ (τ j) (X j) k, ← Finset.mul_sum] at u
  unfold gap; linarith

namespace Scale
variable [Stepanov L] (c : A.Scale w e) (m : h ∈ Icc e e⁻¹) (f : Beyond (w ^ 5) ξ)
include c m

omit [Averages L] [Stepanov L] [Locals L] [Fintype G] in
theorem const_le (f : Beyond (w ^ 5) P) (k : MeanLE (window D (e ^ 5) P) (x * e ^ 5) fun _ => a) (p : 0 ≤ x) : a ≤ 2 * x := by
  have u := k.integral_le (integrable_const _)
  have := c.gap 5 10
  have v : e ^ 5 / 2 ≤ (window D (e ^ 5) P).real univ := by linarith [c.le.window_mem (c.short m) f]
  obtain n | n := le_total a 0
  · linarith
  · grw [integral_const, smul_eq_mul, ← v] at u; exact le_of_mul_le_mul_left (by linarith) (pow_pos c.pos 5)

include f

theorem mean_leaves (f' : Beyond (w ^ 5) P) (l : ξ₀ ≤ P) (B : Leaves L) {s : ℕ → ℝ} (t : ∀ k, A.Steady w e (B.τ k) (s k))
    (b : ∀ k, A.Below w ξ₀ (B.τ k - (w : ℝ)⁻¹) (w : ℝ)⁻¹ (B.X k)) (o : ∀ k, On A.S (B.z k)) (E : Term (Kind × ℕ)) (n : E.size ≤ 2) :
    MeanLE (window D (e ^ 5) P) (14 * e * e ^ 5) fun ω =>
      𝔼 g, (shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω))) := by
  have i (g) : Integrable (fun ω => shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω))) (window D (e ^ 5) P) :=
    (integrable_const _).sub (integrable_rk (meas_eval (A.meas_atPlace B h ξ g) E) (c.short m).thick)
  refine (MeanLE.of (integrable_expect i)).le ?_
  grw [integral_expect i, Finset.expect_le_expect fun _ _ => le_max_left _ 0, c.far_leaves B m f f' l t b o E (by linarith [c.le.big])]
  nlinarith [c.gap 0 6]

theorem value_le {τ s} (t : A.Steady w e τ s) (b : A.Below w ξ₀ (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X) :
    A.value w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) X ≤ s + 30 * e := by
  obtain ⟨P, f', l⟩ := ((eventually_beyond (w ^ 5)).and (eventually_ge_atTop ξ₀)).exists
  have := c.pos
  suffices A.value w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) X - (s + e) ≤ 2 * (14 * e) by linarith
  refine c.const_le m f' ((c.mean_leaves m f f' l ⟨fun _ => τ, fun _ => X, ⊤, 0, fun _ => Neutral.top, by simp⟩ (fun _ => t) (fun _ => b) (fun _ => (On _).top)
    (.leaf (.upper, 0)) (by simp)).mono le_rfl (.of_forall fun ω => ?_)) (by positivity)
  simp only [Finset.expect_sub_distrib, shares, Term.eval, onStrips, atPlace, value, exc, Spec.rk_eq, A.rk_K _ _ (c.short m).fits, sub_sub_cancel, ← Finset.expect_div]
  gcongr
  exact Finset.expect_le Finset.univ_nonempty fun g _ => (c.rk_mem t (f.mono (by linarith [log_prime_pos ω.1])) _).2

theorem spill_le {τ s : ℕ → ℝ} {X : ℕ → L.Sub Unit} (i : A.IsGrid d n τ) (t : ∀ j, A.Steady w e (τ j) (s j))
    (b : ∀ j, A.Below w ξ₀ (τ j - (w : ℝ)⁻¹) (w : ℝ)⁻¹ (X j)) (hyp : ∃ᶠ P in atTop, MeanLE (window D (e ^ 5) P) 0 fun ω => A.gap h ξ 1 ω - ε) :
    2 * (d * ∑ j ∈ .range n, A.spill w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) (τ j) (X j)) - (ε + 4 * d) ≤ 2 * (28 * (n * d) * e) := by
  obtain ⟨P, hyp, f', l⟩ := (hyp.and_eventually ((eventually_beyond (w ^ 5)).and (eventually_ge_atTop ξ₀))).exists
  have := c.pos; have := i.pos; have fit := (c.short m).fits; have := fit.co_pos (G := G)
  refine c.const_le m f' ((((MeanLE.sum (.range n) fun j => c.mean_leaves m f f' l ⟨τ, X, ⊤, 0, fun _ => Neutral.top, by simp⟩ t b (fun _ => (On _).top)
    (.sup (.leaf (.upper, j)) (.leaf (.lower, j))) (by norm_num)).mul (c := 2 * d) (by positivity)).add hyp).mono (by simp; linarith)
    (ae_lies.mono fun ω o => ?_)) (by positivity)
  have far := f.mono (ξ' := ξ + log ω.1) (by linarith [log_prime_pos ω.1])
  have u := Finset.expect_le Finset.univ_nonempty fun g _ =>
    (abs_sub_le_iff.1 (i.flagDist (c.le.pow 5) far f o.regular (thick_pos o (c.short m).thick (ξ - A.t)) (g * A.F ω) (A.F ω)⁻¹)).2
  rw [← Aut.flagDist_smul (A.γ (A.F ω)), flagDist] at u
  simp only [A.smul_Y, mul_one, mul_inv_cancel, mul_inv_cancel_right, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Finset.expect_sum_comm, Integers.locDist_comm _ _ (A.Y (ξ + log ω.1) _ _)] at u
  rw [Finset.sum_congr rfl (f := fun j => Finset.expect ..) (g := fun j => A.spill w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) (τ j) (X j) -
    𝔼 g, exc (redAt ω.2 (D.thick h (ξ - A.t) ω) (A.Y (ξ + log ω.1) (g * A.F ω) (τ j))) (redAt _ _ (A.Y ξ g (τ j))))]
  · simp only [Finset.sum_sub_distrib, Setup.gap, flagDist, Nat.cast_one, one_mul, pow_one]; linarith
  intro j _
  rw [spill, Finset.expect_div, ← Finset.expect_sub_distrib]; refine Finset.expect_congr rfl fun g _ => ?_
  simp only [shares, Term.eval, onStrips, atPlace, exc, Spec.rk_eq, ← sup_sup_distrib_right]
  rw [sup_assoc, sup_comm (A.Y ξ g _), (On.indep (A.on_K ..) (A.on_Y ..) A.disjoint).rk_sup, A.rk_K _ _ fit, sub_sub_cancel, Strips.Kb]
  generalize co G w _ _ = μ at *; field_simp; ring

end Scale
end Setup
end GaussianFoundations.Motives.Marks
end
end

-- Motives/Limits/Main.lean
section
namespace GaussianFoundations.Motives
open Filter SubspaceLimitRule
open Integers (placesOver)

example {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) (y z : ℕ → L.SubspaceFlag)
    (a : IsTameFlag (hyperfilter ℕ) y) (b : IsTameFlag (hyperfilter ℕ) z) (τ : GalQ → Aut L) (c : IsLocallyConstant τ) :
    ∃ (Λ : SubspaceLimitRule (hyperfilter ℕ) L L) (Y Z : L.SubspaceFlag), Λ.Tends y Y ∧ Λ.Tends z Z ∧ ∀ p, ∀ Δ > 0, ∀ ε η,
      η < (placesOver D p).real {v | rampDist v (Δ * D.ord p v) (τ (F (p, v)) • Y) Z < ε} →
        ∀ᶠ n in hyperfilter ℕ, η < (placesOver D p).real {v | rampDist v (Δ * D.ord p v) (τ (F (p, v)) • y n) (z n) < ε} := by
  obtain ⟨Λ, a, b, k, g⟩ := ((eventually_tends a).and ((eventually_tends b).and ((eventually_keeps _ F).and
    (c.range_finite.eventually_all.2 fun t _ => SubspaceLimitRule.eventually_const _ (Aut.graph t))))).exists
  refine ⟨Λ, _, _, a, b, fun p Δ d ε η => ?_⟩
  have l := (k.frob p).select c (fun t n v => rampDist v (Δ * D.ord p v) (t • y n) (z n))
    (fun t v => rampDist v (Δ * D.ord p v) (t • Λ.flag y) (Λ.flag z)) fun σ => (k.prime p).law_rampDist (a.aut (g _ ⟨σ, rfl⟩)) b d
  exact l.eventually_lt (S := Set.Iio ε) isOpen_Iio

end GaussianFoundations.Motives
end

-- Motives/NumberFields/Faithful/Main.lean
section
namespace GaussianFoundations.Motives.Fields
open Finset Filter Topology GaussianFoundations.Theta Faithful
open Ideles hiding Class
open scoped BigOperators Pointwise
variable {K : Type} [Field K] [NumberField K]

theorem Faithful.exists_cluster {τ : Place K → Place K} (norm : ∀ p, pnorm (τ p) = pnorm p) (ne : ∃ᶠ p in cofinite, τ p ≠ p) :
    ∃ u : Idele K, inorm u = 1 ∧ (u : Ideles.Class K) ≠ 1 ∧
      ∀ O ∈ 𝓝 (1 : Ideles.Class K), ∃ᶠ p in cofinite, ∃ j : ℕ, ↑((primeIdele (τ p) / primeIdele p) ^ j / u) ∈ O := by
  let q := toQuotient (U K 1) isCompact_U.isClosed fun _ => pos_of_U
  obtain ⟨V, v, lie⟩ := q.lie one_ne_zero (by simp [q])
  have v := mem_interior_iff_mem_nhds.2 ((map_continuous q.map).tendsto' 1 1 (map_one _) (inter_mem v (inv_mem_nhds_one _ v)))
  have far (p) (n : τ p ≠ p) : ∃ j : ℕ, q.map ((primeClass (τ p) / primeClass p) ^ j) ∉ V ∩ V⁻¹ := by
    by_contra! h
    have := Subgroup.zpowers_eq_bot.1 <| lie (.zpowers (q.map (primeClass (τ p) / primeClass p))) <| by
      rintro _ ⟨j, rfl⟩
      obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
      exacts [by simpa using (h j).1, by simpa using (h j).2]
    exact one_ne_zero (Ideles.independent n (N := 1) (m := 1) (n := 1) (by simpa using toQuotient_eq_one.1 this)).1
  choose! j far using far
  obtain ⟨u, ⟨zero, out⟩, c⟩ := (Ideles.isCompact_ker.diff (isOpen_interior (s := q.map ⁻¹' (V ∩ V⁻¹)))).exists_mapClusterPt_of_frequently
    (f := fun p => (primeClass (τ p) / primeClass p) ^ j p) (ne.mono fun p n => ⟨by simp [norm], fun m => far p n (interior_subset m :)⟩)
  induction u using QuotientGroup.induction_on with | H u
  exact ⟨u, by simp [inorm_eq_exp, zero.out], fun e => out (e ▸ v), fun O o =>
    (c.frequently (((continuous_div_right' _).tendsto' _ _ (div_self' _)).eventually_mem o)).mono fun p h => ⟨j p, h⟩⟩

variable {L : Lin} [World L] {C : ℝ}

theorem exists_line (𝓜 : LargeMatrices K L) (charges : Marks.HasCharges L C) {g : K ≃ₐ[ℚ] K} (ne : g ≠ 1) {𝒰 : Ultrafilter ℕ}
    (H : ∀ k > 0, ∀ᶠ m in 𝒰, 0 < m ∧ k ∣ m) :
    ∃ X : Line 𝓜, 0 ∈ X.unmarkedPoints ∧ ∃ c > 0, ∀ᶠ m in 𝒰, c ≤ 𝔼 i ∈ range m, dist ((conjLine g X).value m 0 i) (X.value m 0 i) := by
  by_contra! fixed
  obtain ⟨⟨_, B⟩, _, B'⟩ := And.intro (exists_bubbles 𝓜) (exists_bubbles (Faithful.twist g 𝓜))
  have := Marks.marksSeparate 𝓜 B charges
  obtain ⟨u, u1, n, cluster⟩ := exists_cluster (pnorm_conjPrime g) (frequently_conjPrime_ne ne)
  obtain ⟨T, c, c0, k, k0, apart⟩ := Faithful.exists_apart B u1 n
  have same (x ε) (e : 0 < ε) : ∀ᶠ m in 𝒰, ∀ z ∈ cube K 1, dist ((twistTest g T).val m x z) (T.val m x z) ≤ ε := by
    filter_upwards [(T.isStep_line x).finite.eventually_all.2 fun X _ =>
      eventually_imp_distrib_left.2 fun r => fixed X r ε e] with m h z z1
    unfold Test.val; split_ifs with r
    · rw [twistTest_line, value_twistLine, dist_stack]
      simpa only [expect_eq_sum_div_card, card_range] using (h _ ⟨z, z1, rfl⟩ (T.zero_mem z1 r x)).le
    · simpa using e.le
  have e : 0 < c / 9 := by positivity
  obtain ⟨O, o, -, near⟩ := T.exists_near e
  obtain ⟨p, ⟨j, o⟩, h⟩ := ((cluster O o).and_eventually
    (Faithful.invariant T B H (twistTest g T) B' (conjPrime g) (fun _ => rfl) (pnorm_conjPrime g) same e)).exists
  have t : Tendsto (u * ·) (fine K) (fine K) := tendsto_comap_iff.2 (by simpa [Function.comp_def, u1] using tendsto_inorm)
  obtain ⟨b, b0, all⟩ := eventually_fine.1 ((h j).and (apart.and (t.eventually near)))
  obtain ⟨h, apart, near⟩ := all (realIdele K (-Real.log b)) (by simp [Real.exp_log b0])
  generalize realIdele K (-Real.log b) = x at *
  generalize (primeIdele (conjPrime g p) / primeIdele p) ^ j = v at *
  obtain ⟨m, h, ⟨-, d⟩, apart, thick⟩ := (h.and ((H k k0).and (Faithful.le_atTop H
    (apart.and ((tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const e))))).exists
  have := meanDist_le (V := 0) fun z k => (near (v * x) (by rwa [mul_div_mul_right_eq_div]) z k).1 m
  rw [meanDist_comm] at this
  linarith [apart d, meanDist_triangle (V := 0) (T.isStep_val m (u * x)) (T.isStep_val m (v * x)) (T.isStep_val m x)]

end GaussianFoundations.Motives.Fields
end

-- SlidingFunctions/RationalRelations/IndependentMarks.lean
section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {J : Type} [Fintype J]

theorem crowd {p : J → Nat.Primes} {U : J → Set L.Place} {h : J → ℝ} {m : J → L.Place → L.SubspaceFlag} {ϱ Y : L.SubspaceFlag} {y : J → L.SubspaceFlag} {S δ ε : ℝ} (inj : p.Injective)
    (meas : ∀ j, MeasurableSet (U j)) (load : ∀ j, h j * (placesOver D (p j)).real (U j) = 1) (bdd : ∀ j, BddFlags (m j)) (stair : IsOrthogonalStaircase ϱ y)
    (const : ∀ j v, (m j v).In (Neutral ·))
    (near : ∀ j, ∀ v ∈ U j, d2 (ϱ + m j v) (ϱ + y j) ≤ δ) (S0 : 0 < S) (ε0 : 0 ≤ ε) (low : Y.height ≤ .ofReal (ε * S))
    (resp : ∀ j, ∫⁻ v, .ofReal (1 - response v (h j * S * D.ord (p j) v) (m j v) Y) ∂placesOver D (p j) ≤ .ofReal ε) :
    Fintype.card J - ε * ∑ j, h j ≤ (√(Fintype.card J) + δ * Fintype.card J) * ‖Y‖ + ε := by
  classical
  have h0 (j) : 0 < h j := pos_of_mul_pos_left (load j ▸ one_pos) measureReal_nonneg
  let w := (Finsupp.equivFunOnFinite.symm h).embDomain ⟨p, inj⟩
  have hw (j) : w (p j) = h j := Finsupp.embDomain_apply_self ⟨p, inj⟩ _ j
  have w0 (q) : 0 ≤ w q := by
    by_cases e : q ∈ range p
    · obtain ⟨j, rfl⟩ := e; exact hw j ▸ (h0 j).le
    · exact (Finsupp.embDomain_of_notMem_range _ _ _ e).ge
  have sum {f : PrimePlace L → ℝ} (b : BddReal f) : ∫ ω, f ω ∂loads D w = ∑ j, h j * ∫ v, f (p j, v) ∂placesOver D (p j) := by
    rw [integral_loads w0 subset_rfl b.integrable, Finsupp.support_embDomain, Finset.sum_map]
    exact Finset.sum_congr (by ext; simp [(h0 _).ne']) fun j _ => by rw [← hw]; rfl
  let V (j) : Set (PrimePlace L) := {p j} ×ˢ U j
  have mV (j) : MeasurableSet (V j) := (measurableSet_singleton _).prod (meas j)
  let κ : PrimePlace L → ℝ := (⋃ j, V j).indicator 1
  have bκ : BddReal κ := (BddReal.const 1).indicator (.iUnion mV)
  have hκ (j v) : κ (p j, v) = (U j).indicator 1 v := by simp [κ, V, indicator, inj.eq_iff]
  let μ (ω : PrimePlace L) : L.SubspaceFlag := p.extend m 0 ω.1 ω.2
  have hμ (j v) : μ (p j, v) = m j v := congrFun (inj.extend_apply ..) v
  have cμ (ω) : (μ ω).In (Neutral ·) := by
    simp only [μ, Function.extend_def]; split_ifs; exacts [const _ _, stair.flat.choose_spec.1.neutral stair.flat.choose_spec.1.zero]
  have bμ : BddFlags μ := by
    choose B l using fun j => (bdd j).bounded
    obtain ⟨C, c⟩ := (finite_range B).bddAbove
    have (q : Nat.Primes) : SqMeasurable (μ ⟨q, ·⟩) ∧ ∀ v, ‖μ (q, v)‖ ≤ max C 0 := by
      by_cases e : ∃ j, p j = q
      · obtain ⟨j, rfl⟩ := e; simp only [hμ]; exact ⟨(bdd j).1, fun v => le_max_of_le_left ((l j v).trans (c ⟨j, rfl⟩))⟩
      · simpa [μ, Function.extend_apply' _ _ _ e] using .const _
    exact ⟨.choice (y := fun q (ω : PrimePlace L) => μ (q, ω.2)) (fun q => (this q).1.comp measurable_snd) measurable_fst, _, fun ω => (this ω.1).2 ω.2⟩
  have b := Loaded.bessel (D := D) (s := S) (δ := δ) ⟨w0, S0, bμ⟩ bκ (indicator_nonneg (by simp)) cμ stair mV
    (fun ω n => mem_iUnion.1 (mem_of_indicator_ne_zero n)) (by rintro j ⟨_, v⟩ ⟨rfl, u⟩; exact hμ j v ▸ near j v u) (ne_top_of_le_ne_top (by simp) low)
  have one (j) : ∫ ω in V j, κ ω ∂loads D w = 1 := by
    rw [← integral_indicator (mV j), sum (bκ.indicator (mV j)), Finset.sum_eq_single j (by simp +contextual [V, inj.eq_iff]) (by simp), ← load j,
      ← integral_indicator_one (meas j)]
    congr 2 with v; simp +contextual [V, indicator, hκ]
  rw [sum ((bμ.smul bκ).response (.const Y) measurable_snd (measurable_markOrder (D := D) (w := w) S)), sum bκ] at b
  simp only [one, hκ, hμ, integral_indicator_one (meas _), load, one_pow, Finset.sum_const, nsmul_one, Finset.card_univ] at b
  refine le_trans ?_ (b.trans (add_le_add_right ((div_le_iff₀ S0).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) low)) _))
  refine le_trans (b := ∑ j, (1 - ε * h j)) (by simp [Finset.mul_sum]) (Finset.sum_le_sum fun j _ => ?_)
  have := bdd j
  have i : BddReal ((U j).indicator (1 : L.Place → ℝ)) := (BddReal.const 1).indicator (meas j)
  rw [← load j, mul_comm ε, ← mul_sub, ← integral_indicator_one (meas j)]
  refine mul_le_mul_of_nonneg_left (sub_le_comm.1 ?_) (h0 j).le
  simp only [markOrder, hw, mul_comm S]
  have v := ((bdd j).smul i).response (.const Y) measurable_id'
    ((measurable_ord_comp (D := D) (measurable_const (a := p j)) measurable_id').const_mul (h j * S))
  rw [← integral_sub i.integrable v.integrable, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (i.sub v).integrable]
  refine (sub_le_self _ (by simp)).trans (ENNReal.toReal_le_of_le_ofReal ε0 ((lintegral_mono fun v => ?_).trans (resp j)))
  by_cases u : v ∈ U j <;> simp [u]

end GaussianFoundations.SlidingFunctions.Relations
end

