import Conjectures.Bsd.PortErStripZeroFree.L010
import Conjectures.Bsd.PortErStripZeroFree.L012

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Integers/LocalDistance.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology MeasureTheory Places Sheaf
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

theorem isBundle_induction {p : L.Sub ι → Prop} (X) (c : IsClosed {X | p X}) (h : ∀ X, Bdl X → p X) : p X := Degrees.dense.induction h c X

variable [Sheaves L] [Places L] (v : L.Place) (a : ℝ) (X Y B : L.Sub ι)

def sumRk : ℝ := Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v a

theorem sumRk_eq {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : sumRk v a X Y = Nat.card ι - tail (sheaf X ⊔ sheaf Y) v a := by
  rw [sumRk, tailOf_eq _ (Bdl.prod h h'), sheaf_prod h h', ← Lin.Sub.sup_eq_map]

theorem monotone_sumRk : Monotone (sumRk v · X Y) := fun _ _ l => sub_le_sub_left (antitone_tailOf _ _ _ l) _
theorem sumRk_le : sumRk v a X Y ≤ rk (X ⊔ Y) := by rw [sumRk, Lin.Sub.sup_eq_map]; exact sub_le_comm.1 (le_tailOf ..)

theorem le_sumRk : rk (val v X ⊔ val v Y) ≤ sumRk v a X Y := by
  rw [sumRk, Lin.Sub.sup_eq_map, ← Lax.map_prod]; exact le_sub_comm.1 (tailOf_le_val ..)

theorem sumRk_le_add (X' Y' : L.Sub ι) : sumRk v a X Y ≤ sumRk v a X' Y' + (exc X X' + exc Y Y') := by
  have := tailOf_le (.fst + .snd) (X'.prod Y') (X.prod Y) v a
  rw [excess_prod₂] at this; unfold sumRk; linarith

theorem continuous_sumRk {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) :
    Continuous fun t => sumRk v a (X t) (Y t) := continuous_const.sub ((continuous_tailOf _ v a).comp (Lin.Sub.continuous_prod h h'))

theorem sumRk_comm : sumRk v a X Y = sumRk v a Y X := by
  induction X using isBundle_induction with | c => apply isClosed_eq <;> (have hs := @continuous_sumRk.{0}; have hp := @Lin.Sub.continuous_prod.{0}; have he := @Emb.continuous; fun_prop) | h X x
  induction Y using isBundle_induction with | c => apply isClosed_eq <;> (have hs := @continuous_sumRk.{0}; have hp := @Lin.Sub.continuous_prod.{0}; have he := @Emb.continuous; fun_prop) | h Y y
  rw [sumRk_eq v a x y, sumRk_eq v a y x, sup_comm]

@[simp] theorem sumRk_perm (g) : sumRk v a (perm g X) (perm g Y) = sumRk v a X Y := by
  induction X using isBundle_induction with | c => apply isClosed_eq <;> (have hs := @continuous_sumRk.{0}; have hp := @Lin.Sub.continuous_prod.{0}; have he := @Emb.continuous; fun_prop) | h X x
  induction Y using isBundle_induction with | c => apply isClosed_eq <;> (have hs := @continuous_sumRk.{0}; have hp := @Lin.Sub.continuous_prod.{0}; have he := @Emb.continuous; fun_prop) | h Y y
  rw [sumRk_eq v a x y, sumRk_eq v a (Invariant.bdl_perm g x) (Invariant.bdl_perm g y), ← move_sheaf, ← move_sheaf, ← Hom.map_sup, tail, law_move, tail]

theorem sumRk_prod (X' Y' : L.Sub κ) : sumRk v a (X.prod X') (Y.prod Y') = sumRk v a X Y + sumRk v a X' Y' := by
  induction X using isBundle_induction with | c => apply isClosed_eq <;> (have hs := @continuous_sumRk.{0}; have hp := @Lin.Sub.continuous_prod.{0}; have he := @Emb.continuous; fun_prop) | h X x
  induction Y using isBundle_induction with | c => apply isClosed_eq <;> (have hs := @continuous_sumRk.{0}; have hp := @Lin.Sub.continuous_prod.{0}; have he := @Emb.continuous; fun_prop) | h Y y
  induction X' using isBundle_induction with | c => apply isClosed_eq <;> (have hs := @continuous_sumRk.{0}; have hp := @Lin.Sub.continuous_prod.{0}; have he := @Emb.continuous; fun_prop) | h X' x'
  induction Y' using isBundle_induction with | c => apply isClosed_eq <;> (have hs := @continuous_sumRk.{0}; have hp := @Lin.Sub.continuous_prod.{0}; have he := @Emb.continuous; fun_prop) | h Y' y'
  rw [sumRk_eq v a x y, sumRk_eq v a x' y', sumRk_eq v a (Bdl.prod x x') (Bdl.prod y y'), sheaf_prod x x', sheaf_prod y y', ← Lin.Sub.prod_sup, tail_prod,
    Nat.card_sum]
  push_cast; ring

theorem integrable_sumRk (s t) : IntervalIntegrable (fun t => sumRk v (t * a) X Y) volume s t := by
  obtain h | h := le_total 0 a
  exacts [((monotone_sumRk v X Y).comp (monotone_id.mul_const h)).intervalIntegrable,
    ((monotone_sumRk v X Y).comp_antitone (antitone_mul_right h)).intervalIntegrable]

def locRk : ℝ := ∫ t in (0 : ℝ)..1, sumRk v (t * a) X Y

theorem locDist_eq : locDist v a X Y = 2 * locRk v a X Y - rk X - rk Y := by
  have := (integrable_sumRk v a X Y 0 1).const_mul 2
  change ∫ t in (0 : ℝ)..1, (2 * sumRk v (t * a) X Y - _ - _) = _
  simp [sub_sub, intervalIntegral.integral_sub this, locRk]

theorem locRk_le_of {v a} {X Y : L.Sub ι} {X' Y' : L.Sub κ} {b c : ℝ} (h : ∀ t ≥ 0, sumRk v (t * a) X Y ≤ sumRk v (t * b) X' Y' + c) :
    locRk v a X Y ≤ locRk v b X' Y' + c :=
  (intervalIntegral.integral_mono_on zero_le_one (integrable_sumRk ..) ((integrable_sumRk ..).add intervalIntegrable_const)
    fun t m => h t m.1).trans_eq (by simp [intervalIntegral.integral_add (integrable_sumRk ..), locRk])

theorem locRk_le_add (X' Y' : L.Sub ι) : locRk v a X Y ≤ locRk v a X' Y' + (exc X X' + exc Y Y') := locRk_le_of fun _ _ => sumRk_le_add ..
theorem locRk_comm : locRk v a X Y = locRk v a Y X := by simp only [locRk, sumRk_comm _ _ X]

theorem locRk_le : locRk v a X Y ≤ rk (X ⊔ Y) :=
  (intervalIntegral.integral_mono_on zero_le_one (integrable_sumRk ..) intervalIntegrable_const fun _ _ => sumRk_le ..).trans_eq (by simp)

theorem le_locRk : rk (val v X ⊔ val v Y) ≤ locRk v a X Y :=
  (intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (integrable_sumRk ..) fun _ _ => le_sumRk ..).trans_eq' (by simp)

theorem mul_locRk {a} (p : 0 ≤ a) {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : a * locRk v a X Y = lenTo (sheaf X ⊔ sheaf Y) v a := by
  rw [locRk, intervalIntegral.mul_integral_comp_mul_right (f := (sumRk v · X Y)), zero_mul, one_mul, intervalIntegral.integral_of_le p]
  simp only [sumRk_eq _ _ h h', lenTo]

theorem continuous_locRk {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) :
    Continuous fun t => locRk v a (X t) (Y t) := by
  suffices c : Continuous fun p : L.Sub ι × L.Sub ι => locRk v a p.1 p.2 from (c.comp₂ h h' :)
  refine (LipschitzWith.of_le_add_mul 2 fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [locRk_le_add v a p.1 p.2 q.1 q.2, excess_le_dist₂ p.1 q.1, excess_le_dist₂ p.2 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem continuous_locDist {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) :
    Continuous fun t => locDist v a (X t) (Y t) := by simp only [locDist_eq]; exact ((continuous_const.mul (continuous_locRk v a h h')).sub (continuous_rk.comp h)).sub (continuous_rk.comp h')

theorem locDist_comm : locDist v a X Y = locDist v a Y X := by simp only [locDist_eq, locRk_comm _ _ X]; ring
theorem locDist_le : locDist v a X Y ≤ dist X Y := by rw [locDist_eq, dist_eq_two_mul_excess, exc]; linarith [locRk_le v a X Y]

theorem le_locDist : dist (val v X) (val v Y) ≤ locDist v a X Y := by
  rw [locDist_eq, dist_eq_two_mul_excess, exc, Spec.rk_eq, Spec.rk_eq]; linarith [le_locRk v a X Y]

theorem locDist_nonneg : 0 ≤ locDist v a X Y := dist_nonneg.trans (le_locDist ..)

theorem monotone_locDist : Monotone (locDist v · X Y) := fun a b l => by
  have : locRk v a X Y ≤ locRk v b X Y + 0 := locRk_le_of fun t p => by simpa using monotone_sumRk v X Y (mul_le_mul_of_nonneg_left l p)
  simp only [locDist_eq]; linarith

@[simp] theorem locDist_perm (g) : locDist v a (perm g X) (perm g Y) = locDist v a X Y := by simp [locDist_eq, locRk]

theorem locDist_prod (X' Y' : L.Sub κ) : locDist v a (X.prod X') (Y.prod Y') = locDist v a X Y + locDist v a X' Y' := by
  simp only [locDist_eq, locRk, sumRk_prod, rk_prod]
  rw [intervalIntegral.integral_add (integrable_sumRk ..) (integrable_sumRk ..)]; ring

theorem locDist_le_add (X' Y' : L.Sub ι) : locDist v a X Y ≤ locDist v a X' Y' + (dist X X' + dist Y Y') := by
  simp only [locDist_eq, dist_eq_two_mul_excess]; linarith [locRk_le_add v a X Y X' Y']

theorem locDist_triangle {a} (p : 0 < a) : locDist v a X B ≤ locDist v a X Y + locDist v a Y B := by
  induction X using isBundle_induction with | c => apply isClosed_le <;> (have hd := @continuous_locDist.{0}; fun_prop) | h X x
  induction Y using isBundle_induction with | c => apply isClosed_le <;> (have hd := @continuous_locDist.{0}; fun_prop) | h Y y
  induction B using isBundle_induction with | c => apply isClosed_le <;> (have hd := @continuous_locDist.{0}; fun_prop) | h B b
  have := lenTo_sup_sub_le (le_sup_right : sheaf Y ≤ sheaf X ⊔ sheaf Y) (sheaf B) v a
  have := lenTo_mono (show sheaf X ⊔ sheaf B ≤ sheaf X ⊔ sheaf Y ⊔ sheaf B by order) v (le_refl a)
  refine le_of_mul_le_mul_left ?_ p
  simp only [locDist_eq]
  linarith [mul_locRk v p.le x y, mul_locRk v p.le x b, mul_locRk v p.le y b, lenTo_sheaf y v p.le]

variable {α : Type*} [MeasurableSpace α]

theorem measurable_locDist {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => locDist (v x) (a x) X Y := by
  simp only [locDist, intervalIntegral.integral_of_le zero_le_one]
  exact (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable (by have hm := @Measurable.tailOf; fun_prop))).measurable

theorem measurable_locDist' {Z : Flow} {X Y : Z → L.Sub ι} (c : Continuous X) (c' : Continuous Y) {v : α → L.Place} {a : α → ℝ} {z : α → Z}
    (hv : Measurable v) (ha : Measurable a) (hz : Measurable z) : Measurable fun x => locDist (v x) (a x) (X (z x)) (Y (z x)) := by
  have := measurable_uncurry_of_continuous_of_measurable (u := fun z x => locDist (v x) (a x) (X z) (Y z))
    (fun x => continuous_locDist (v x) (a x) c c') fun z => measurable_locDist (X z) (Y z) hv ha
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using this.comp (hz.prodMk measurable_id)

theorem integrable_locDist {J a : L.Place → ℝ} (h : Integrable J) (m : Measurable a) : Integrable fun v => J v * locDist v (a v) X Y :=
  h.mul_bdd (measurable_locDist X Y measurable_id m).aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le ..))

theorem locDist_le_card : locDist v a X Y ≤ Nat.card ι :=
  (locDist_le ..).trans ((dist_eq_rk X Y).trans_le ((sub_le_self _ (rk_nonneg _)).trans (rk_le_card _)))

theorem continuous_integral_locDist (V : L.Div) : Continuous fun p : L.Sub ι × L.Sub ι => ∫ v, order V v * locDist v (order V v) p.1 p.2 := by
  refine continuous_of_dominated (bound := fun v => order V v * Nat.card ι) (fun p => ?_) (fun p => .of_forall fun v => ?_)
    ((integrable_order V).mul_const _) (.of_forall fun v => continuous_const.mul (continuous_locDist v _ continuous_fst continuous_snd))
  · exact (integrable_locDist p.1 p.2 (integrable_order V) (measurable_order V)).1
  · rw [Real.norm_of_nonneg (mul_nonneg (order_nonneg ..) (locDist_nonneg ..))]
    exact mul_le_mul_of_nonneg_left (locDist_le_card ..) (order_nonneg ..)

theorem integral_locDist {V : L.Div} (h : 0 ≤ V) : ∫ v, order V v * locDist v (order V v) X Y = ddeg V * distAt V X Y := by
  have c := continuous_integral_locDist (ι := ι) V
  have l : Continuous (lenAt (ι := ι ⊕ ι) V (.fst + .snd)) :=
    (LipschitzWith.of_dist_le' (K := ddeg V) fun X X' => by rw [Real.dist_eq]; exact abs_lenAt_sub_le _ X X' h).continuous
  have d : Continuous fun p : L.Sub ι × L.Sub ι => ddeg V * distAt V p.1 p.2 := continuous_const.mul (continuous_distAt V continuous_fst continuous_snd)
  refine (congrFun (c.ext_on (Degrees.dense.prod Degrees.dense) d ?_) (X, Y) :)
  rintro ⟨X, Y⟩ ⟨x : Bdl X, y : Bdl Y⟩
  have e v : order V v * locDist v (order V v) X Y = 2 * lenTo (sheaf X ⊔ sheaf Y) v (order V v) - order V v * (rk X + rk Y) := by
    rw [← mul_locRk v (order_nonneg ..) x y, locDist_eq]; ring
  simp only [e]
  rw [integral_sub ((integrable_lenTo _ (integrable_order V)).const_mul 2) ((integrable_order V).mul_const _), integral_const_mul, integral_mul_const,
    integral_order h, mul_distAt_eq h x y, lenMod]

theorem integral_locDist_mul {V : L.Div} (h : 0 ≤ V) {t : ℝ} (p : 0 < t) :
    ∫ v, order V v * locDist v (t * order V v) X Y = ddeg V * distAt (t • V) X Y := by
  have := integral_locDist X Y (smul_div_nonneg p.le h)
  refine mul_left_cancel₀ p.ne' ?_
  rw [map_smul, smul_eq_mul, mul_assoc] at this
  rw [← this, ← integral_const_mul]
  exact integral_congr_ae ((order_smul h p.le).mono fun v e => by simp only [e, mul_assoc])

end GaussianFoundations.Integers
end
end

-- Integers/PrimeIntervals.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology MeasureTheory Places Set
open scoped ENNReal

theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (mod_cast p.2.one_lt)
theorem prime_pos (p : Nat.Primes) : (0 : ℝ) < p := mod_cast p.2.pos
theorem weight_pos (p : Nat.Primes) : 0 < Real.log p / p := div_pos (log_prime_pos p) (prime_pos p)

theorem tendsto_log_prime : Tendsto (fun p : Nat.Primes => Real.log p) cofinite atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite))

def primesIn (ℓ P : ℝ) : Finset Nat.Primes :=
  Set.Finite.toFinset (s := {p | Real.log p ∈ Ico P (P + ℓ)}) ((eventually_cofinite.1 (tendsto_log_prime.eventually_ge_atTop (P + ℓ))).subset
    fun _ h => h.2.not_ge)

@[simp] theorem mem_primesIn {ℓ P p} : p ∈ primesIn ℓ P ↔ Real.log p ∈ Ico P (P + ℓ) := Set.Finite.mem_toFinset _

theorem eventually_primesIn {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) (ℓ) : ∀ᶠ P in atTop, ∀ p ∈ primesIn ℓ P, Q p := by
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_gt_atTop (Real.log p)] with P k p m
  exact by_contra fun n => (k p n).not_ge (mem_primesIn.1 m).1

theorem sum_primesIn_le (ℓ P : ℝ) : ∑ p ∈ primesIn ℓ P, Real.log p / p ≤ Real.log 4 * Real.exp ℓ := calc
  _ ≤ ∑ p ∈ primesIn ℓ P, Real.log p / Real.exp P := Finset.sum_le_sum fun p m =>
    div_le_div_of_nonneg_left (log_prime_pos p).le (Real.exp_pos _) ((Real.le_log_iff_exp_le (prime_pos p)).1 (mem_primesIn.1 m).1)
  _ ≤ Chebyshev.theta (Real.exp (P + ℓ)) / Real.exp P := by
    rw [← Finset.sum_div]; gcongr
    refine (Finset.sum_map _ ⟨_, Nat.Primes.coe_nat_injective⟩ fun n : ℕ => Real.log n).ge.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.forall_mem_map.2 fun p m => ?_) fun _ _ _ => Real.log_natCast_nonneg _)
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨p.2.pos, Nat.le_floor ((Real.log_le_iff_le_exp (prime_pos p)).1 (mem_primesIn.1 m).2.le)⟩, p.2⟩
  _ ≤ _ := by grw [Chebyshev.theta_le_log4_mul_x (Real.exp_pos _).le, Real.exp_add]; field_simp; rfl

variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (ℓ P : ℝ)

instance : IsProbabilityMeasure (placesOver D p) := ⟨by
  rw [placesOver, withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_order _) (.of_forall (order_nonneg _)),
    integral_order (D.div_nonneg p), D.divisorDegree_div, ENNReal.ofReal_one]⟩

theorem integral_placesOver (f : L.Place → ℝ) : ∫ v, f v ∂placesOver D p = ∫ v, order (D.div p) v * f v := by
  rw [placesOver, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp)]; simp [order_nonneg]

theorem placesOver_ac : placesOver D p ≪ volume := withDensity_absolutelyContinuous ..

theorem ae_order_pos : ∀ᵐ v ∂placesOver D p, 0 < order (D.div p) v := (ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 (by simp)

instance instDiscreteMeasurableSpacePrimes : DiscreteMeasurableSpace Nat.Primes := ⟨fun _ => trivial⟩
instance instCountablePrimes : Countable Nat.Primes := Nat.Primes.coe_nat_injective.countable

theorem window_apply (S) : window D ℓ P S = ∑ p ∈ primesIn ℓ P, .ofReal (Real.log p / p) * placesOver D p {v | (p, v) ∈ S} := by
  rw [window, Measure.sum_apply_of_countable, ← Finset.tsum_subtype, ← (Equiv.subtypeEquivRight fun _ => mem_primesIn).tsum_eq]
  exact tsum_congr fun p => by rw [Measure.smul_apply, (measurableEmbedding_prodMk_left _).map_apply]; rfl

variable {D ℓ P}

theorem window_le {S} {c : ℝ≥0∞} (h : ∀ p ∈ primesIn ℓ P, placesOver D p {v | (p, v) ∈ S} ≤ c) :
    window D ℓ P S ≤ .ofReal (Real.log 4 * Real.exp ℓ) * c := by
  grw [← sum_primesIn_le ℓ P, window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le, Finset.sum_mul]
  exact Finset.sum_le_sum fun p m => by grw [h p m]

instance : IsFiniteMeasure (window D ℓ P) := ⟨(window_le fun _ _ => prob_le_one).trans_lt (by simp)⟩

def inMeasure {I α : Type*} [MeasurableSpace α] (l : Filter I) (μ : I → Measure α) : Filter α :=
  .comk (fun S => Tendsto (μ · S) l (𝓝 0)) (by simpa using tendsto_const_nhds)
    (fun _ h _ s => tendsto_nhds_bot_mono' h fun _ => measure_mono s)
    fun _ h _ k => tendsto_nhds_bot_mono' (by simpa using h.add k) fun _ => measure_union_le ..

variable (D)

def most : Filter (PrimePlace L) := ⨆ ℓ, inMeasure atTop (window D ℓ)

def likely : Filter (PrimePlace L) := inMeasure cofinite fun p => (placesOver D p).map (Prod.mk p)

variable {D} {Q : PrimePlace L → Prop}

theorem most_iff : HoldsForMostPlaces D Q ↔ ∀ᶠ x in most D, Q x := by rw [most, eventually_iSup]; rfl

theorem likely_iff : (∀ᶠ x in likely D, Q x) ↔ Tendsto (fun p => placesOver D p {v | ¬Q (p, v)}) cofinite (𝓝 0) :=
  tendsto_congr fun p => (measurableEmbedding_prodMk_left p).map_apply ..

theorem most_le_likely : most D ≤ likely D := iSup_le fun ℓ S h => ENNReal.tendsto_nhds_zero.2 fun ε e => by
  obtain ⟨c, p, l⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := .ofReal (Real.log 4 * Real.exp ℓ)) ENNReal.ofReal_ne_top e.ne'
  filter_upwards [eventually_primesIn (ENNReal.tendsto_nhds_zero.1 (likely_iff.1 h) c (mod_cast p)) ℓ] with P k
  exact (window_le k).trans (mul_comm (c : ℝ≥0∞) _ ▸ l.le)

theorem likely_of_ae (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, Q (p, v)) : ∀ᶠ x in likely D, Q x :=
  likely_iff.2 (tendsto_nhds_of_eventually_eq h)

theorem likely_order_pos : ∀ᶠ x in likely D, 0 < order (D.div x.1) x.2 := likely_of_ae (.of_forall (ae_order_pos D))

theorem exists_of_likely (h : ∀ᶠ x in likely D, Q x) : ∀ᶠ p in cofinite, ∃ v, Q (p, v) :=
  ((likely_iff.1 h).eventually_lt_const one_pos).mono fun p l => by by_contra! n; simp [n] at l

theorem placesOver_lt_le {f : L.Place → ℝ} {p} (i : Integrable f (placesOver D p)) (h : 0 ≤ f) {ε : ℝ} (e : 0 < ε) :
    placesOver D p {v | ε ≤ f v} ≤ .ofReal ((∫ v, f v ∂placesOver D p) / ε) := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' e).2 (mul_meas_ge_le_integral_of_nonneg (.of_forall h) i ε))

theorem tendsto_likely {f : PrimePlace L → ℝ} (i : ∀ p, Integrable (fun v => f (p, v)) (placesOver D p)) (h : ∀ x, 0 ≤ f x)
    (l : Tendsto (fun p => ∫ v, f (p, v) ∂placesOver D p) cofinite (𝓝 0)) : Tendsto f (likely D) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ n => .of_forall fun x => n.trans_le (h x), fun ε e => likely_iff.2 <|
    tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (l.div_const ε)) fun p => by simpa using placesOver_lt_le (i p) (fun _ => h _) e⟩

theorem integrable_dist_val {ι : Type} [Finite ι] (X Y : L.Sub ι) (μ : Measure L.Place) [IsFiniteMeasure μ] :
    Integrable (fun v => dist (val v X) (val v Y)) μ :=
  .of_bound (continuous_dist_val X Y).aestronglyMeasurable (dist X Y) (.of_forall fun v => by simpa using (val v).dist_le X Y)

theorem measurable_depth : Measurable fun x : PrimePlace L => Real.log x.1 / x.1 * order (D.div x.1) x.2 :=
  measurable_from_prod_countable_right fun p => (measurable_order (D.div p)).const_mul (Real.log p / p)

end GaussianFoundations.Integers
end
end

-- Curve/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places MeasureTheory Equiv
variable {L : Lin} [World L] {Z : Flow}

structure IsGeneric (C : Constants L) (A : Z → L.Sub Unit) (D : Class L) (G : Set (Perm Site)) (Y : Z → L.Sub Unit) : Prop where
  const (z) : C (Y z)
  rk_eq (n : ℕ) (g : Fin n → Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × Unit)) : (∀ k, g k ∈ G) → D K →
    rk ((pi fun k => perm (g k) (Y (z k))) ⊓ K) = rk ((pi fun k => perm (g k) (A (z k))) ⊓ K)

structure Curve (L : Lin) [World L] [Sheaves L] [Places L] (Z : Flow) where
  C : Constants L
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  continuous : Continuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  injective : Function.Injective A
  rk_translate (u : Z) (n : ℕ) (g : Fin n → Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × Unit)) : C K →
    rk ((pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((pi fun k => perm (g k) (A (z k))) ⊓ K)
  σ : Sections C A
  off (z) : On σ.sitesᶜ (A z)
  exists_generic (D : Class L) (G : Set (Perm Site)) : D ≤ C.toClass → D.IsCountable → G.Countable →
    ∃ Y, IsGeneric C A D G Y ∧ volume {v : L.Place | ∃ s, ∀ z, val v (A z) = val v (Y (z * s))} ≠ 0

namespace Curve
variable [Sheaves L] [Places L] (c : Curve L Z) {ι : Type} [Finite ι] {X : L.Sub ι}
@[simp] alias fgx237_1 := bdl

abbrev Expr : Class L := c.C.expr c.A

abbrev Alg : Class L := c.C.algebraic c.A

abbrev Reg : Class L := c.C.regular c.A

abbrev CurveSheaves : Class (Core.lin L) := c.C.sheaves c.A

theorem closed_const : c.C.toClass.Closed := c.C.ample.closed
theorem closed_alg : c.Alg.Closed := Class.closed_closure _
theorem alg_of_const (h : c.C X) : c.Alg X := Class.le_span _ _ h
theorem alg_of_expr (h : c.Expr X) : c.Alg X := Class.le_closure _ h
theorem reg_of_alg (h : c.Alg X) : c.Reg X := fun _ m => m.1 h
theorem expr_copy (g z) : c.Expr (perm g (c.A z)) := Class.adjoin_self _ (fun p : Perm Site × Z => perm p.1 (c.A p.2)) (g, z)
@[simp] theorem expr_code (z) : c.Expr (c.A z) := by simpa using c.expr_copy 1 z
@[simp] theorem alg_code (z) : c.Alg (c.A z) := c.alg_of_expr (c.expr_code z)

theorem expr_le {P : Class L} (const : c.C.toClass ≤ P) (code : ∀ g z, P (perm g (c.A z))) : c.Expr ≤ P :=
  Class.adjoin_le.2 ⟨const, fun _ => code _ _⟩

theorem alg_le {P : Class L} (closed : P.Closed) (const : c.C.toClass ≤ P) (code : ∀ g z, P (perm g (c.A z))) : c.Alg ≤ P :=
  closed.closure_le.2 (c.expr_le const code)

theorem finiteHeight_of_const (h : c.C X) : Bdl X := (c.C.neutral h).1
theorem isBundle_of_expr (h : c.Expr X) : Bdl X := c.expr_le (fun _ _ _ => c.finiteHeight_of_const) (fun g z => Invariant.bdl_perm g (c.bdl z)) h

@[simp] theorem const_perm {g} : c.C (perm g X) ↔ c.C X := ⟨fun h => by simpa using c.C.ample.perm g⁻¹ h, c.C.ample.perm g⟩

@[simp] theorem alg_perm {g} : c.Alg (perm g X) ↔ c.Alg X := by
  have h g : c.Alg ≤ c.Alg.preimage (perm g).toHom := c.alg_le (c.closed_alg.preimage _)
    (fun _ _ _ h => c.alg_of_const (c.const_perm.2 h)) fun k z => by simpa [perm_mul] using c.alg_of_expr (c.expr_copy (g * k) z)
  exact ⟨fun m => by simpa using h g⁻¹ m, fun m => h g m⟩

end Curve
end GaussianFoundations
end
end

-- Curve/Translation.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Equiv Filter Topology
variable {L L' : Lin} {Z : Flow} {ι : Type} [Finite ι]

open Classical in
def PartialRankEmbedding.orElse [Ranked L] [Ranked L'] {P : Class L} (φ : PartialRankEmbedding P L') (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) : PartialRankEmbedding P L' where
  toFun X := if P X then φ X else F X
  map_inf h h' := by simp [h, h', P.inf h h']
  map_map f _ h := by simp [h, P.map h]
  map_comap f _ h := by simp [h, P.comap h]
  rk_eq h := by simp [h]

namespace Curve
variable [World L] [Sheaves L] [Places L] (c : Curve L Z) {X Y : L.Sub ι} {u u' z : Z}

theorem sameRanks (u : Z) :
    SameRanks (.id c.C.toClass) (fun p : Perm Site × Z => perm p.1 (c.A p.2)) fun p => perm p.1 (c.A (p.2 * u)) :=
  .of_pi fun n _ K h => c.rk_translate u n _ _ K h

def tr (u : Z) : PartialRankEmbedding c.Alg L := PartialRankEmbedding.orElse (P := c.Alg) (c.sameRanks u).extend fun X => X

private theorem tr_eq (h : c.Alg X) : c.tr u X = (c.sameRanks u).extend X := by unfold tr; exact ite_eq_left h
theorem tr_of_not_alg (h : ¬c.Alg X) : c.tr u X = X := by unfold tr; exact ite_eq_right h

@[simp] theorem tr_const (h : c.C X) : c.tr u X = X := by rw [c.tr_eq (c.alg_of_const h), SameRanks.extend_const _ h]; rfl

private theorem tr_copy (g z) : c.tr u (perm g (c.A z)) = perm g (c.A (z * u)) :=
  (c.tr_eq (by simp)).trans ((c.sameRanks u).extend_gen (g, z))

@[simp] theorem tr_code (u z) : c.tr u (c.A z) = c.A (z * u) := by simpa using c.tr_copy (u := u) 1 z

theorem alg_tr (u) (h : c.Alg X) : c.Alg (c.tr u X) :=
  (c.alg_le ((c.tr u).closed_preimage c.closed_alg c.closed_alg) (fun _ _ _ h => by simp [h, c.alg_of_const h]) (by simp [tr_copy]) h).2

@[simp] theorem alg_tr_iff : c.Alg (c.tr u X) ↔ c.Alg X := ⟨fun h => by_contra fun n => n (c.tr_of_not_alg n ▸ h), c.alg_tr u⟩

theorem expr_tr (u) (h : c.Expr X) : c.Expr (c.tr u X) :=
  (c.expr_le (P := (c.tr u).preimage c.Expr) (fun _ _ _ h => ⟨c.alg_of_const h, by simp only [c.tr_const h]; exact Class.le_adjoin _ _ h⟩)
    (by simp [tr_copy, expr_copy]) h).2

theorem alg_ext [Ranked L'] (φ ψ : PartialRankEmbedding c.Alg L') (const : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), c.C X → φ X = ψ X)
    (code : ∀ g z, φ (perm g (c.A z)) = ψ (perm g (c.A z))) (h : c.Alg X) : φ X = ψ X :=
  PartialRankEmbedding.ext_span (A := fun p : Perm Site × Z => perm p.1 (c.A p.2)) φ ψ const (fun _ => code _ _) h

@[simp] theorem tr_one (X : L.Sub ι) : c.tr 1 X = X := by
  by_cases h : c.Alg X
  · exact c.alg_ext (c.tr 1) (.id _) (by simp +contextual) (by simp [tr_copy]) h
  · exact c.tr_of_not_alg h

@[simp] theorem tr_tr (u u' : Z) (X : L.Sub ι) : c.tr u' (c.tr u X) = c.tr (u * u') X := by
  by_cases h : c.Alg X
  · exact c.alg_ext ((c.tr u').comp (c.tr u) fun _ _ _ => c.alg_tr u) (c.tr _) (by simp +contextual) (by simp [tr_copy, mul_assoc]) h
  · simp only [c.tr_of_not_alg h]

@[simp] theorem tr_perm (u g) (X : L.Sub ι) : c.tr u (perm g X) = perm g (c.tr u X) := by
  by_cases h : c.Alg X
  · exact c.alg_ext ((c.tr u).comp ((perm g).toPartialRankEmbedding _) (by simp)) ((perm g).compPEmb (c.tr u))
      (fun X m => show c.tr u (perm g X) = _ by simp [m]) (fun k z => show c.tr u (perm g _) = _ by simp [← perm_mul, tr_copy]) h
  · rw [c.tr_of_not_alg h, c.tr_of_not_alg (by simpa)]

@[simp] theorem rk_tr (u) (X : L.Sub ι) : rk (c.tr u X) = rk X := by by_cases h : c.Alg X <;> simp [h, tr_of_not_alg]
@[simp] theorem tr_inj : c.tr u X = c.tr u Y ↔ X = Y := ⟨fun h => by simpa using congr(c.tr u⁻¹ $h), congrArg _⟩

theorem on_tr {S} (u) : On S X → On S (c.tr u X) := fun ⟨T, s, n, e⟩ => ⟨T, s, n, fun g h => by rw [← tr_perm, e g h]⟩
@[simp] theorem on_tr_iff {S} : On S (c.tr u X) ↔ On S X := ⟨fun h => by simpa using c.on_tr u⁻¹ h, c.on_tr u⟩

theorem continuous_tr (X : L.Sub ι) : Continuous fun u => c.tr u X := by
  by_cases h : c.Alg X
  · simp only [c.tr_eq h]
    exact SameRanks.continuous_extend c.sameRanks (fun p => (perm p.1).continuous.comp (by (have mathRule0 := c.continuous; fun_prop))) h
  · simp only [c.tr_of_not_alg h, continuous_const]

theorem dist_tr (u u' : Z) (X : L.Sub ι) : dist (c.tr u X) (c.tr u' X) = dist (c.tr (u * u'⁻¹) X) X := by
  by_cases h : c.Alg X
  · simpa using ((c.tr u'⁻¹).dist_eq (c.alg_tr u h) (c.alg_tr u' h)).symm
  · simp only [c.tr_of_not_alg h]

@[simp] theorem dist_code_mul (z z' u : Z) : dist (c.A (z * u)) (c.A (z' * u)) = dist (c.A z) (c.A z') := by
  rw [← tr_code, ← tr_code, (c.tr u).dist_eq] <;> simp

theorem rk_code (z) : rk (c.A z) = rk (c.A 1) := by rw [← c.rk_tr z (c.A 1), tr_code, one_mul]

theorem uniformContinuous_tr (X : L.Sub ι) : UniformContinuous fun u => c.tr u X :=
  Metric.uniformContinuous_iff.2 fun ε e => (Metric.continuous_iff.1 (c.continuous_tr X) 1 ε e).imp fun _ h =>
    ⟨h.1, fun u u' d => by rw [dist_tr]; simpa using h.2 (u * u'⁻¹) (by rwa [← dist_mul_right _ _ u', inv_mul_cancel_right, one_mul])⟩

theorem uniformContinuous : UniformContinuous c.A := by simpa using c.uniformContinuous_tr (c.A 1)

theorem dist_tr_const (u) (X : L.Sub ι) (h : c.C Y) : dist (c.tr u X) Y = dist X Y := by
  by_cases a : c.Alg X
  · rw [← (c.tr u).dist_eq a (c.alg_of_const h), c.tr_const h]
  · rw [c.tr_of_not_alg a]

def gap : ℝ := dist (c.A (Z.real 1)) (c.A 1) / 2

theorem gap_pos : 0 < c.gap := half_pos (dist_pos.2 (c.injective.ne fun h => by simpa using congrArg Z.pos h))

theorem gap_le (z) {Q : L.Sub Unit} (h : c.C Q) : c.gap ≤ dist (c.A z) Q := by
  have e u : dist (c.A u) Q = dist (c.A 1) Q := by simpa using c.dist_tr_const u (c.A 1) h
  unfold gap; linarith [dist_triangle_right (c.A (Z.real 1)) (c.A 1) Q, e z, e (Z.real 1)]

theorem gap_le_rk (z) : c.gap ≤ rk (c.A z) := by simpa using c.gap_le z c.C.bot
theorem gap_le_one_sub_rk (z) : c.gap ≤ 1 - rk (c.A z) := by simpa [dist_of_le le_top] using c.gap_le z c.C.top

end Curve
end GaussianFoundations
end
end

-- Curve/GenericPoint.lean
section
noncomputable section
namespace GaussianFoundations.Curve
end GaussianFoundations.Curve
section
open GaussianFoundations GaussianFoundations.Curve
open Lin.Sub Sheaf Places Equiv Filter Topology TopologicalSpace MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

structure GaussianFoundations.Curve.Point (c : Curve L Z) where
  Dom : Class L
  emb : PartialRankEmbedding Dom L
  closed : Dom.Closed
  dom_code (z) : Dom (c.A z)
  dom_tr {ι : Type} [Finite ι] (u) {X : L.Sub ι} : Dom X → Dom (c.tr u X)
  dom_le {P : Class L} : P.Closed → Dom ⊓ c.C.toClass ≤ P → (∀ g z, Dom (perm g (c.A z)) → P (perm g (c.A z))) → Dom ≤ P
  const {ι : Type} [Finite ι] (X : L.Sub ι) : c.C (emb X)
  map_const {ι : Type} [Finite ι] {X : L.Sub ι} : c.C X → emb X = X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : emb (perm g X) = perm g (emb X)

namespace GaussianFoundations.Curve.Point
end GaussianFoundations.Curve.Point
section
open GaussianFoundations GaussianFoundations.Curve GaussianFoundations.Curve.Point
variable {c : Curve L Z} (y : c.Point) {X : L.Sub ι} {u : Z}

instance : CoeFun c.Point fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι := ⟨fun y => @PHom.toFun _ _ _ y.emb.toPHom⟩
@[simp] alias fgx239_1 := dom_code
@[simp] alias fgx239_2 := const
@[simp] alias fgx239_3 := GaussianFoundations.Curve.Point.map_const
@[simp] alias fgx239_4 := map_perm

theorem GaussianFoundations.Curve.Point.alg (h : y.Dom X) : c.Alg X := y.dom_le c.closed_alg (fun _ _ _ h => c.alg_of_const h.2) (by simp) h
@[simp] theorem GaussianFoundations.Curve.Point.dom_tr_iff : y.Dom (c.tr u X) ↔ y.Dom X := ⟨fun h => by simpa using y.dom_tr u⁻¹ h, y.dom_tr u⟩
@[simp] theorem GaussianFoundations.Curve.Point.neutral (X : L.Sub ι) : Neutral (y X) := c.C.neutral (y.const X)
@[simp] theorem GaussianFoundations.Curve.Point.isBundle_point_apply (X : L.Sub ι) : Bdl (y X) := c.finiteHeight_of_const (y.const X)
theorem GaussianFoundations.Curve.Point.on {S} : On S X → On S (y X) := fun ⟨T, s, n, e⟩ => ⟨T, s, n, fun g h => by rw [← map_perm, e g h]⟩

theorem GaussianFoundations.Curve.Point.uniformContinuous_tr (h : y.Dom X) : UniformContinuous fun u => y (c.tr u X) :=
  y.emb.uniformContinuous (y.dom_tr · h) (c.uniformContinuous_tr X)
theorem GaussianFoundations.Curve.Point.continuous_tr (h : y.Dom X) : Continuous fun u => y (c.tr u X) := (y.uniformContinuous_tr h).continuous
theorem GaussianFoundations.Curve.Point.continuous_code : Continuous fun z => y (c.A z) := y.emb.continuous y.dom_code c.continuous

instance instSMulCarrier : SMul Z c.Point where
  smul u y := { y with
    emb := y.emb.comp ((c.tr u).restrict fun _ _ _ => y.alg) fun _ _ _ => y.dom_tr u
    const _ := y.const _
    map_const h := show y (c.tr u _) = _ by simp [h]
    map_perm g X := show y (c.tr u _) = perm g (y (c.tr u X)) by simp }

@[simp] theorem GaussianFoundations.Curve.Point.smul_apply (u : Z) (X : L.Sub ι) : (u • y) X = y (c.tr u X) := rfl
@[simp] theorem GaussianFoundations.Curve.Point.smul_dom : (u • y).Dom X ↔ y.Dom X := .rfl

theorem GaussianFoundations.Curve.Point.ext {y y' : c.Point} (d : y.Dom = y'.Dom) (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), y X = y' X) : y = y' := by
  obtain ⟨_, ⟨⟨f⟩⟩⟩ := y; obtain ⟨_, ⟨⟨f'⟩⟩⟩ := y'; subst d
  obtain rfl : @f = @f' := by ext ι _ X : 3; exact h ι X
  rfl

instance instMulActionCarrier : MulAction Z c.Point where
  one_smul _ := ext rfl (by simp)
  mul_smul _ _ _ := ext rfl (by simp)

def GaussianFoundations.Curve.Point.Pure (v : L.Place) (s : Z) : Prop := ∀ z, val v (c.A z) = val v (y (c.A (z * s)))

def GaussianFoundations.Curve.Point.Ω (S : Set Z) : Set L.Place := {v | ∃ s ∈ S, y.Pure v s}

open Classical in
def GaussianFoundations.Curve.Point.offset (v : L.Place) : Z := if h : ∃ s, y.Pure v s then h.choose else 1

def GaussianFoundations.Curve.Point.Near (v : L.Place) : Prop := ∃ z z', dist (val v (c.A z)) (val v (y (c.A z'))) < c.gap / 2

end

variable (c : Curve L Z) {X : L.Sub ι} {p : c.Point → Prop} {P : Class L}

def GaussianFoundations.Curve.generic : Filter c.Point := .ofCountableInter {s | ∃ P ≤ c.Alg, P.IsCountable ∧ ∀ y : c.Point, P ≤ y.Dom → y ∈ s}
  (fun S n h => by
    have := n.to_subtype
    choose P a n h using fun s : S => h s.2
    exact ⟨⨆ s, P s, iSup_le a, Class.isCountable_iSup n, fun y l s m => h ⟨s, m⟩ y (iSup_le_iff.1 l _)⟩)
  fun _ _ ⟨P, a, n, h⟩ l => ⟨P, a, n, fun y m => l (h y m)⟩

instance : CountableInterFilter c.generic := countableInter_ofCountableInter ..

theorem GaussianFoundations.Curve.eventually_iff : (∀ᶠ y in c.generic, p y) ↔ ∃ P ≤ c.Alg, P.IsCountable ∧ ∀ y : c.Point, P ≤ y.Dom → p y := .rfl

theorem GaussianFoundations.Curve.eventually_dom (h : c.Alg X) : ∀ᶠ y in c.generic, y.Dom X :=
  ⟨.gen fun _ : Unit => X, Class.gen_le.2 fun _ => h, Class.isCountable_gen _, fun _ l => Class.gen_le.1 l ()⟩

theorem GaussianFoundations.Curve.eventually_smul : (∀ᶠ y in c.generic, p y) → ∀ᶠ y in c.generic, ∀ u : Z, p (u • y) :=
  fun ⟨P, a, n, h⟩ => ⟨P, a, n, fun y l u => h (u • y) l⟩

theorem GaussianFoundations.Curve.tendsto_smul (u : Z) : Tendsto (u • ·) c.generic c.generic := fun _ h => (c.eventually_smul h).mono fun _ h => h u

theorem GaussianFoundations.eventually_separable {α β : Type*} [PseudoMetricSpace β] {l : Filter α} [CountableInterFilter l] {p : α → β → Prop}
    {S : Set β} (s : IsSeparable S) (closed : ∀ᶠ y in l, IsClosed {b | p y b}) (h : ∀ b ∈ S, ∀ᶠ y in l, p y b) :
    ∀ᶠ y in l, ∀ b ∈ S, p y b := by
  obtain ⟨T, m, n, d⟩ := s.exists_countable_dense_subset
  filter_upwards [closed, (eventually_countable_ball n).2 fun b hb => h b (m hb)] with y closed h b hb
  refine closure_minimal ?_ closed (d hb)
  exact fun _ m => h _ m

theorem GaussianFoundations.eventually_closed {α β : Type*} [PseudoMetricSpace β] [SeparableSpace β] {l : Filter α} [CountableInterFilter l]
    {p : α → β → Prop} (closed : ∀ᶠ y in l, IsClosed {b | p y b}) (h : ∀ b, ∀ᶠ y in l, p y b) : ∀ᶠ y in l, ∀ b, p y b := by
  simpa using eventually_separable (.of_separableSpace .univ) closed fun b _ => h b

theorem GaussianFoundations.Curve.eventually_dom_separable {S : Set (L.Sub ι)} (s : IsSeparable S) (h : ∀ X ∈ S, c.Alg X) : ∀ᶠ y in c.generic, ∀ X ∈ S, y.Dom X :=
  eventually_separable s (.of_forall fun y => y.closed ι) fun X m => c.eventually_dom (h X m)

def GaussianFoundations.Curve.LipschitzAt (Y : Z → L.Sub Unit) : Prop :=
  ∃ J : L.Place → ℝ, 0 ≤ J ∧ Measurable J ∧ Integrable J ∧ 0 < ∫ v, J v ∧
    (∀ᵐ v, J v ≠ 0 → ∃ s, ∀ z, val v (c.A z) = val v (Y (z * s))) ∧ ∃ C, ∀ h > 0, ∃ s : SimpleFunc L.Place Z,
      ∫ v, (lenTo (sheaf (c.A 1) ⊔ sheaf (Y (s v))) v (h * J v) - rk (c.A 1) * (h * J v)) ≤ C * h ^ 2

def GaussianFoundations.Curve.Lipschitz : Prop := ∃ᶠ y : c.Point in c.generic, c.LipschitzAt fun z => y (c.A z)

end
end
end

-- Curve/GenericPointExistence.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Equiv Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {P : Class L}

def PartialRankEmbedding.agree (φ ψ : PartialRankEmbedding P L) (v : L.Place) (n : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → Neutral (ψ X)) : Class L :=
  P.sep (fun X => val v (φ X) = val v (ψ X)) (by simp)
    (fun X Y h h' e e' => eq_of_le_of_rk_le
      (by rw [φ.map_inf h h', ψ.map_inf h h', val_inf v (n h) (n h'), ← e, ← e']; exact Lax.inf_le ..)
      (by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (P.inf h h'), le_rfl]))
    (fun f X h e => .symm <| eq_of_le_of_rk_le (by rw [φ.map_map f h, ψ.map_map f h, val_map v f (n h), ← e]; exact Lax.map_le ..)
      (by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (P.map h), le_rfl]))
    fun f X h e => eq_of_le_of_rk_le (by rw [φ.map_comap f h, ψ.map_comap f h, val_comap v f (n h), ← e]; exact Lax.comap_le ..)
      (by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (P.comap h), le_rfl])

theorem PartialRankEmbedding.closed_agree (φ ψ : PartialRankEmbedding P L) (v : L.Place) (n) (h : P.Closed) : (φ.agree ψ v @n).Closed := fun ι _ =>
  (h ι).isClosed_eq ((val v).continuous.comp_continuousOn φ.continuousOn) ((val v).continuous.comp_continuousOn ψ.continuousOn)

namespace Curve
variable (c : Curve L Z) {X K : L.Sub ι} {v : L.Place}

theorem dist_val_const (v : L.Place) (h : c.C X) (h' : c.C K) : dist (val v X) (val v K) = dist X K := by
  rw [dist_eq_rk, dist_eq_rk, ← val_sup v (c.C.neutral h) (c.C.neutral h'), ← val_inf v (c.C.neutral h) (c.C.neutral h')]
  simp only [Spec.rk_eq]

open Classical in
def constAt (v : L.Place) (X : L.Sub ι) : L.Sub ι := if h : ∃ K, c.C K ∧ val v X = val v K then h.choose else ⊥

theorem constAt_eq (k : c.C K) (e : val v X = val v K) : c.constAt v X = K := by
  have h : ∃ K, c.C K ∧ val v X = val v K := ⟨K, k, e⟩
  rw [constAt, dite_eq_left h, ← dist_eq_zero, ← c.dist_val_const v h.choose_spec.1 k, ← h.choose_spec.2, e, dist_self]

theorem const_constAt : c.C (c.constAt v X) := by unfold constAt; split_ifs with h; exacts [h.choose_spec.1, c.C.bot]

theorem constAt_perm (g) : c.constAt v (perm g X) = perm g (c.constAt v X) := by
  by_cases h : ∃ K, c.C K ∧ val v X = val v K
  · obtain ⟨K, k, e⟩ := h
    rw [c.constAt_eq k e, c.constAt_eq (c.const_perm.2 k)]; simp only [val_perm, e]
  · rw [constAt, constAt, dite_eq_right h, dite_eq_right, Lax.map_bot]
    exact fun ⟨K, k, e⟩ => h ⟨perm g⁻¹ K, by simpa, by rw [val_perm, ← e, val_perm, perm_inv_perm]⟩

abbrev Over (D : Class L) (G : Set (Perm Site)) : Class L := D.span fun p : G × Z => perm p.1.1 (c.A p.2)

theorem exists_point {D G Y} (l : D ≤ c.C.toClass) (one : 1 ∈ G) (h : IsGeneric c.C c.A D G Y) {s}
    (pure : ∀ z, val v (c.A z) = val v (Y (z * s))) : ∃ y : c.Point, y.Dom = c.Over D G ∧ ∀ z, y (c.A z) = Y z := by
  have r : SameRanks (.id D) (fun p : G × Z => perm p.1.1 (c.A p.2)) fun p => perm p.1.1 (Y p.2) :=
    .of_pi fun n g K k => h.rk_eq n _ _ K (fun k => (g k).1.2) k
  have closed : (c.Over D G).Closed := Class.closed_span _ _
  have code (g : G) z : c.Over D G (perm g.1 (c.A z)) := D.span_self (fun p : G × Z => perm p.1.1 (c.A p.2)) (g, z)
  have alg : c.Over D G ≤ c.Alg := c.closed_alg.span_le.2 ⟨fun _ _ _ h => c.alg_of_const (l h), by simp⟩
  have const {ι : Type} [Finite ι] {X : L.Sub ι} : c.Over D G X → c.C (r.extend X) :=
    r.extend.mem_of_span c.closed_const (fun X m => by simpa [m] using l m) fun g => by rw [r.extend_gen]; simpa using h.const _
  have agree := (((c.tr s⁻¹).restrict alg).closed_agree r.extend v (fun m => c.C.neutral (const m)) closed).span_le.2
    (show D ≤ _ ∧ ∀ p : G × Z, _ from ⟨fun _ _ X m => ⟨D.le_span _ m, by simp [m, l m]⟩,
      fun p => ⟨code p.1 p.2, by beta_reduce; rw [r.extend_gen p]; simp [val_perm, pure]⟩⟩)
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : r.extend.orElse (fun X => c.constAt v (c.tr s⁻¹ X)) X = c.constAt v (c.tr s⁻¹ X) := by
    classical exact ite_eq_right_iff.2 fun m => (c.constAt_eq (const m) (agree m).2).symm
  refine ⟨{ Dom := c.Over D G, emb := r.extend.orElse fun X => c.constAt v (c.tr s⁻¹ X), closed
            dom_code z := by simpa using code ⟨1, one⟩ z
            dom_tr u X m := ?_
            dom_le p d a := p.span_le.2 ⟨(le_inf (D.le_span _) l).trans d, fun _ => a _ _ (code _ _)⟩
            const X := e X ▸ c.const_constAt
            map_const m := (e _).trans (c.constAt_eq m (by simp [m]))
            map_perm g X := by rw [e, e, tr_perm, constAt_perm] }, rfl, fun z => (e _).trans (c.constAt_eq (h.const z) (by simp [pure]))⟩
  exact (((c.tr u).closed_preimage c.closed_alg closed).span_le.2
    ⟨fun _ _ X m => ⟨c.alg_of_const (l m), by simpa [l m] using D.le_span _ m⟩, fun p => ⟨by simp, by simpa using code p.1 _⟩⟩ m).2

theorem exists_over (a : P ≤ c.Alg) (n : P.IsCountable) :
    ∃ D G, D ≤ c.C.toClass ∧ D.IsCountable ∧ G.Countable ∧ 1 ∈ G ∧ P ≤ c.Over D G := by
  obtain ⟨D, l, d, h⟩ := n.le_span a
  have := n.members
  choose S s m using fun X : P.Members => Class.span_countable (h X.2.2)
  refine ⟨D, insert 1 (⋃ X, Prod.fst '' S X), l, d, .insert _ (Set.countable_iUnion fun X => (s X).image _), .inl rfl, ?_⟩
  refine P.gen_members.ge.trans (Class.gen_le.2 fun X => Class.span_le_span (fun g => ?_) (m X))
  exact D.span_self (fun p : ↑(insert 1 (⋃ X, Prod.fst '' S X)) × Z => perm p.1.1 (c.A p.2))
    (⟨g.1.1, .inr (Set.mem_iUnion.2 ⟨X, _, g.2, rfl⟩)⟩, g.1.2)

theorem frequently {p : (Z → L.Sub Unit) → Prop}
    (h : ∀ (D : Class L) (G : Set (Perm Site)), D ≤ c.C.toClass → D.IsCountable → G.Countable →
      ∃ Y, IsGeneric c.C c.A D G Y ∧ (∃ (v : L.Place) (s : Z), ∀ z, val v (c.A z) = val v (Y (z * s))) ∧ p Y) :
    ∃ᶠ y : c.Point in c.generic, p fun z => y (c.A z) := by
  rintro ⟨P, a, n, e⟩
  obtain ⟨D, G, l, d, g, one, m⟩ := c.exists_over a n
  obtain ⟨Y, gen, ⟨v, s, pure⟩, h⟩ := h D G l d g
  obtain ⟨y, dom, val⟩ := c.exists_point l one gen pure
  exact e y (dom ▸ m) (by simpa only [val] using h)

theorem frequently_pure : ∃ᶠ y in c.generic, volume (y.Ω .univ) ≠ 0 := by
  simpa [Point.Ω, Point.Pure] using c.frequently (p := fun Y => volume {v : L.Place | ∃ s, ∀ z, val v (c.A z) = val v (Y (z * s))} ≠ 0)
    fun D G l d g => (c.exists_generic D G l d g).imp fun Y h => ⟨h.1, (by obtain ⟨v, s, hs⟩ := nonempty_of_measure_ne_zero h.2; exact ⟨v, s, hs⟩), h.2⟩

instance : c.generic.NeBot := ⟨fun h => by simpa [h] using c.frequently_pure⟩
instance : Nonempty c.Point := c.generic.nonempty_of_neBot

end Curve
end GaussianFoundations
end
end

-- Curve/PurePlaces.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

theorem Places.continuous_dist_val₂ {T : Type*} [TopologicalSpace T] {v : T → L.Place} {X Y : T → L.Sub ι} (hv : Continuous v)
    (hX : Continuous X) (hY : Continuous Y) : Continuous fun t => dist (val (v t) (X t)) (val (v t) (Y t)) := by
  have := continuous_prod_of_continuous_lipschitzWith (fun p : (L.Sub ι × L.Sub ι) × L.Place => dist (val p.2 p.1.1) (val p.2 p.1.2)) 2
    (fun p => continuous_dist_val p.1 p.2) fun v => .of_dist_le_mul fun p q => (dist_dist_dist_le ..).trans <| by
      rw [Prod.dist_eq]; push_cast
      linarith [(val v).dist_le p.1 q.1, (val v).dist_le p.2 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
        le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  exact (this.comp ((hX.prodMk hY).prodMk hv) :)

namespace Curve.Point
variable {c : Curve L Z} {y : c.Point} {X Y : L.Sub ι} {v : L.Place} {s s' u : Z} {S S' : Set Z}

theorem dist_val (v : L.Place) (h : y.Dom X) (h' : y.Dom Y) : dist (val v (y X)) (val v (y Y)) = dist X Y := by
  rw [c.dist_val_const v (y.const X) (y.const Y), y.emb.dist_eq h h']

namespace Pure
variable (p : y.Pure v s)
include p

theorem val_eq (h : y.Dom X) : val v X = val v (y (c.tr s X)) :=
  (y.dom_le ((PartialRankEmbedding.id y.Dom).closed_agree (s • y).emb v (fun _ => (s • y).neutral _) y.closed)
    (fun _ _ X m => ⟨m.1, congrArg (val v ·) ((s • y).map_const m.2).symm⟩)
    (fun g z m => ⟨m, show val v (perm g _) = val v (y (c.tr s _)) by simp [val_perm, p z]⟩) h).2

theorem val_tr (u) (h : y.Dom X) : val v (c.tr u X) = val v (y (c.tr (u * s) X)) := by rw [p.val_eq (y.dom_tr u h), tr_tr]

theorem dist_eq (h : y.Dom X) (h' : y.Dom Y) : dist (val v X) (val v (y Y)) = dist (c.tr s X) Y := by
  rw [p.val_eq h, dist_val v (y.dom_tr s h) h']

theorem dist_code (z z') : dist (val v (c.A z)) (val v (y (c.A z'))) = dist (c.A (z * s)) (c.A z') := by simp [p.dist_eq]

theorem unique (p' : y.Pure v s') : s = s' := c.injective (by simpa [p' 1, eq_comm] using p.dist_code 1 s')

theorem offset_eq : y.offset v = s := by
  have h : ∃ s, y.Pure v s := ⟨s, p⟩
  rw [offset, dite_eq_left h]; exact h.choose_spec.unique p

theorem near : y.Near v := ⟨1, s, by simp [p.dist_code, c.gap_pos]⟩
theorem mem_Ω : v ∈ y.Ω S ↔ s ∈ S := ⟨fun ⟨_, m, p'⟩ => p'.unique p ▸ m, fun m => ⟨s, m, p⟩⟩

end Pure

@[simp] theorem pure_smul : (u • y).Pure v s ↔ y.Pure v (s * u) := by simp [Pure, mul_assoc]
@[simp] theorem Ω_smul : (u • y).Ω S = y.Ω ((· * u) '' S) := by simp only [Ω, pure_smul, exists_mem_image]

@[simp] theorem near_smul : (u • y).Near v ↔ y.Near v :=
  exists_congr fun _ => ⟨fun ⟨z, h⟩ => ⟨z * u, by simpa using h⟩, fun ⟨z, h⟩ => ⟨z * u⁻¹, by simpa using h⟩⟩

theorem pure_offset : v ∈ y.Ω S → y.Pure v (y.offset v) := fun ⟨_, _, p⟩ => p.offset_eq ▸ p
theorem offset_mem : v ∈ y.Ω S → y.offset v ∈ S := fun ⟨_, m, p⟩ => p.offset_eq ▸ m
theorem offset_smul (h : v ∈ y.Ω S) : (u • y).offset v = y.offset v * u⁻¹ := Pure.offset_eq (by simpa using pure_offset h)

variable (y)

theorem Ω_mono (h : S ⊆ S') : y.Ω S ⊆ y.Ω S' := fun _ ⟨s, m, p⟩ => ⟨s, h m, p⟩

theorem Ω_eq (S) : y.Ω S = y.Ω univ ∩ y.offset ⁻¹' S :=
  Set.ext fun _ => ⟨fun h => ⟨y.Ω_mono (subset_univ _) h, offset_mem h⟩, fun h => ⟨_, h.2, pure_offset h.1⟩⟩

@[simp] theorem Ω_empty : y.Ω ∅ = ∅ := by simp [Ω]
theorem Ω_union (S S') : y.Ω (S ∪ S') = y.Ω S ∪ y.Ω S' := by rw [y.Ω_eq, y.Ω_eq S, y.Ω_eq S']; grind
theorem Ω_inter (S S') : y.Ω (S ∩ S') = y.Ω S ∩ y.Ω S' := by rw [y.Ω_eq, y.Ω_eq S, y.Ω_eq S']; grind
theorem Ω_diff (S S') : y.Ω (S \ S') = y.Ω S \ y.Ω S' := by rw [y.Ω_eq, y.Ω_eq S, y.Ω_eq S']; grind
theorem Ω_iUnion {α : Sort*} (S : α → Set Z) : y.Ω (⋃ a, S a) = ⋃ a, y.Ω (S a) := by ext; simp [Ω]; tauto
theorem disjoint_Ω (h : Disjoint S S') : Disjoint (y.Ω S) (y.Ω S') := by rw [disjoint_iff_inter_eq_empty, ← Ω_inter, h.inter_eq, Ω_empty]

theorem isClosed_pure : IsClosed {p : Z × L.Place | y.Pure p.2 p.1} := by
  simp only [Pure, ← dist_eq_zero (x := val _ (c.A _)), ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq
    (continuous_dist_val₂ continuous_snd continuous_const (y.continuous_code.comp (by fun_prop))) continuous_const

theorem isClosed_Ω (h : IsCompact S) : IsClosed (y.Ω S) := by
  have := isCompact_iff_compactSpace.1 h
  convert isClosedMap_snd_of_compactSpace (X := S) _ (y.isClosed_pure.preimage (continuous_subtype_val.prodMap continuous_id))
  ext; simp [Ω]

theorem isOpen_near : IsOpen {v | y.Near v} := by
  simp only [Near, ofPred_exists]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt (continuous_dist_val _ _) continuous_const

private theorem measurableSet_of_closed (h : IsClosed S) : MeasurableSet (y.Ω S) := by
  rw [← Metric.iUnion_inter_closedBall_nat S 1, Ω_iUnion]
  exact .iUnion fun n => (y.isClosed_Ω ((isCompact_closedBall _ _).inter_left h)).measurableSet

theorem measurable_offset : Measurable y.offset := measurable_of_isClosed fun S h => by
  convert (y.measurableSet_of_closed h).union ((MeasurableSet.const (1 ∈ S)).diff (y.measurableSet_of_closed isClosed_univ))
  ext v
  by_cases p : ∃ s, y.Pure v s
  · obtain ⟨s, p⟩ := p; simp [p.mem_Ω, p.offset_eq]
  · simp [offset, Ω, not_exists.1 p]

theorem measurableSet_Ω (h : MeasurableSet S) : MeasurableSet (y.Ω S) :=
  y.Ω_eq S ▸ (y.measurableSet_of_closed isClosed_univ).inter (y.measurable_offset h)

end Curve.Point
end GaussianFoundations
end
end

-- MovingDivisors/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι α : Type} [Finite ι]

structure Sheaf.TendsTo (I : ℕ → L.Sheaf Unit) (J : L.Place → ℝ) : Prop where
  integrable : Integrable J
  nonneg : 0 ≤ᵐ[volume] J
  cork : Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0)
  lenMod : Tendsto (fun n => lenMod J (I n)) atTop (𝓝 0)
  height : Tendsto (fun n => height (I n)) atTop (𝓝 (∫ v, J v))

def Constants.Regular (C : Constants L) (A : α → L.Sub Unit) (J : L.Place → ℝ) : Prop := ∃ I, (∀ n, C.sheaves A (I n)) ∧ TendsTo I J

open Classical in
def Sections.van {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) (k : ℕ) (J : L.Place → ℝ) : L.Sub (Fin k) :=
  if h : ∃ I, (∀ n, σ.Dom (I n)) ∧ TendsTo I J then limUnder atTop fun n => (σ.Γ k (h.choose n)).reindex (.prodPUnit _) else ⊤

structure Constants.RegularLaws (C : Constants L) (A : α → L.Sub Unit) : Prop where
  zero : C.Regular A 0
  add {J J'} : C.Regular A J → C.Regular A J' → C.Regular A (J + J')
  sup {J J'} : C.Regular A J → C.Regular A J' → C.Regular A (J ⊔ J')
  inf {J J'} : C.Regular A J → C.Regular A J' → C.Regular A (J ⊓ J')
  congr {J J'} : C.Regular A J → J =ᵐ[volume] J' → C.Regular A J'
  closed {J} : Integrable J → (∀ ε > 0, ∃ J', C.Regular A J' ∧ ∫ v, |J v - J' v| < ε) → C.Regular A J
  quantile {ι : Type} [Finite ι] {F : L.Sheaf ι} {t} : C.sheaves A F → sheafCorank F < t → C.Regular A (quantile F t)

structure Sections.VanLaws {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) : Prop where
  tendsto {I J} : (∀ n, σ.Dom (I n)) → TendsTo I J → ∀ k, Tendsto (fun n => σ.Γ k (I n)) atTop (𝓝 ((σ.van k J).left Unit))
  const (k J) : C (σ.van k J)
  on (k J) : On σ.sites (σ.van k J)
  congr {J J'} : J =ᵐ[volume] J' → ∀ k, σ.van k J = σ.van k J'
  comap_widen {j k : ℕ} (h : j ≤ k) (J) : (σ.van k J).comap (.widen h) = σ.van j J
  rk_eq {J} : C.Regular A J → ∀ k : ℕ, rk (σ.van k J) = max (k - ∫ v, J v) 0
  rk_inf_T {J} {k : ℕ} {w : ℝ} : C.Regular A J → w ≤ k → rk (σ.van k J ⊓ σ.T k w) = max (w - ∫ v, J v) 0
  sup {J J'} : C.Regular A J → C.Regular A J' → ∀ k, σ.van k (J ⊔ J') = σ.van k J ⊓ σ.van k J'
  exc_le {J J'} : C.Regular A J → C.Regular A J' → ∀ k, exc (σ.van k J) (σ.van k J') ≤ ∫ v, max (J' v - J v) 0
  excess_le_lenMod {ι : Type} [Finite ι] {F : L.Sheaf ι} {J} : σ.Dom F → C.Regular A J → ∀ k, exc (σ.Γ k F) ((σ.van k J).left ι) ≤ lenMod J F
  lenMod_le {ι : Type} [Finite ι] {F : L.Sheaf ι} {J} : σ.Dom F → C.Regular A J →
    ∀ k : ℕ, lenMod J F ≤ exc (σ.Γ k F) ((σ.van k J).left ι) + H1 ⊥ F (k - ∫ v, J v)
  lenMod_le_T {ι : Type} [Finite ι] {F : L.Sheaf ι} {J} {k : ℕ} {w : ℝ} : σ.Dom F → C.Regular A J → 0 ≤ w → w ≤ k →
    lenMod J F ≤ exc (σ.Γ k F ⊓ (σ.T k w).left ι) ((σ.van k J).left ι) + H1 ⊥ F (w - ∫ v, J v)
  layer {ι : Type} [Finite ι] {B X : L.Sub ι} {J' J} : σ.Dom (sheaf B) → C X → On σ.sitesᶜ X → C.Regular A J' → C.Regular A J →
    J' ≤ᵐ[volume] J → ∀ k, exc (σ.Γ k (sheaf B) ⊓ (σ.van k J').left ι) ((σ.van k J).left ι ⊔ X.right (Fin k)) ≤
      lenMod (J - J') (sheaf B ⊔ sheaf X) - rk X * ∫ v, (J - J') v

class RegularDivisors (L : Lin) [World L] [Sheaves L] [Places L] : Prop where
  mul {I I' : ℕ → L.Sheaf Unit} {J J'} : TendsTo I J → TendsTo I' J' → (∀ n, Sheaf.Apart (I n) (I' n)) → TendsTo (fun n => I n * I' n) (J + J')
  sup {I I' : ℕ → L.Sheaf Unit} {J J'} : TendsTo I J → TendsTo I' J' → TendsTo (fun n => I n ⊔ I' n) (J ⊓ J')
  inf {I I' : ℕ → L.Sheaf Unit} {J J'} : TendsTo I J → TendsTo I' J' → TendsTo (fun n => I n ⊓ I' n) (J ⊔ J')
  sorted (t : ℝ) : ∃ k : ℕ → ℕ, ∀ (I : L.Sheaf Unit) (g : ℕ → Equiv.Perm Site), sheafCorank I < t → (∀ m, Separate (fun i => move (g i) I) m) →
    TendsTo (fun m => sorted (fun i => move (g i) I) m (k m)) (quantile I t)
  regularLaws {α : Type} (C : Constants L) {A : α → L.Sub Unit} : C.RegularLaws A
  vanLaws {α : Type} {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) : σ.VanLaws

alias Sheaf.TendsTo.mul := RegularDivisors.mul
alias Sheaf.TendsTo.sup := RegularDivisors.sup
alias Sheaf.TendsTo.inf := RegularDivisors.inf
alias Constants.regularLaws := RegularDivisors.regularLaws
alias Sections.vanLaws := RegularDivisors.vanLaws

namespace Curve
variable (c : Curve L Z)

abbrev Regular (J : L.Place → ℝ) : Prop := c.C.Regular c.A J

class IsSubfield (P : Class L) : Prop where
  copious : P.IsCopyClosedClass
  const : c.C.toClass ≤ P
  alg : P ≤ c.Alg

instance : c.IsSubfield c.Alg := ⟨⟨c.closed_alg, fun _ _ => c.alg_perm.2⟩, fun _ _ _ => c.alg_of_const, le_rfl⟩

def MovingIn (P : Class L) (F : c.Point → L.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (Y B : L.Sub κ), c.Reg Y ∧ Bdl Y ∧ P B ∧ ∀ᶠ y in c.generic, F y = (sheaf (Y ⊓ y B)).map f

def MovingDivIn (P : Class L) (J : c.Point → L.Place → ℝ) : Prop :=
  ∃ I : ℕ → c.Point → L.Sheaf Unit, (∀ n, c.MovingIn P (I n)) ∧ ∀ᶠ y in c.generic, TendsTo (I · y) (J y)

abbrev Moving (F : c.Point → L.Sheaf ι) : Prop := c.MovingIn c.Alg F
abbrev MovingDiv (J : c.Point → L.Place → ℝ) : Prop := c.MovingDivIn c.Alg J

class Divisors where
  Div : Type
  [lattice : Lattice Div]
  [monoid : AddCommMonoid Div]
  [metric : MetricSpace Div]
  [complete : CompleteSpace Div]
  order : Div → c.Point → L.Place → ℝ
  K : Div → ∀ k, L.Sub (Fin k)
  tr : Div → Z → Div

def Div [c.Divisors] : Type := Divisors.Div c

namespace Div
variable {c} [c.Divisors]

instance : Lattice c.Div := Divisors.lattice
instance instAddCommMonoid : AddCommMonoid c.Div := Divisors.monoid
instance instMetricSpace : MetricSpace c.Div := Divisors.metric
instance instCompleteSpace : CompleteSpace c.Div := Divisors.complete

def order (D : c.Div) : c.Point → L.Place → ℝ := Divisors.order D
instance : CoeFun c.Div fun _ => c.Point → L.Place → ℝ := ⟨order⟩

def K (D : c.Div) (k : ℕ) : L.Sub (Fin k) := Divisors.K D k

def tr (D : c.Div) (u : Z) : c.Div := Divisors.tr D u

def mass (D : c.Div) : ℝ := dist D 0

structure Good (D : c.Div) (y : c.Point) : Prop where
  dom (k) : y.Dom (D.K k)
  apply_K (k) : y (D.K k) = c.σ.van k (D y)

open Classical in
def of (J : c.Point → L.Place → ℝ) : c.Div := if h : ∃ D : c.Div, ∀ᶠ y in c.generic, D y =ᵐ[volume] J y then h.choose else 0

def part (D : c.Div) (S : Set Z) : c.Div := of fun y => (y.Ω S).indicator (D y)

def EqOff (D D' : c.Div) (S : Set Z) : Prop := ∀ᶠ y in c.generic, ∀ᵐ v, v ∉ y.Ω S → D y v = D' y v

abbrev PureOn (D : c.Div) (S : Set Z) : Prop := D.EqOff 0 S

def layer (D' D : c.Div) (B X : L.Sub ι) (k : ℕ) : ℝ := exc (c.σ.Γ k (sheaf B) ⊓ (D'.K k).left ι) ((D.K k).left ι ⊔ X.right (Fin k))

end Div

def N [c.Divisors] (r : ℝ) (z z' : Z) : c.Div := .of fun y => quantile (sheaf (c.A z) ⊔ sheaf (y (c.A z'))) (1 - rk (c.A 1) - r / 2)

end Curve

class MovingDivisors (c : Curve L Z) extends c.Divisors where
  exists_kernel {ι : Type} [Finite ι] {P : Class L} [c.IsSubfield P] {F : c.Point → L.Sheaf ι} : c.MovingIn P F → ∀ σ : Sections c.C c.A,
    (∀ᶠ y in c.generic, Lies σ.sitesᶜ (F y)) → ∀ k, ∃ K, P K ∧ ∀ᶠ y : c.Point in c.generic, y K = σ.Γ k (F y)
  exists_rk {ι : Type} [Finite ι] {F : c.Point → L.Sheaf ι} : c.MovingIn c.Alg F → ∃ r, ∀ᶠ y in c.generic, rk (sat (F y)) = r
  exists_height {ι : Type} [Finite ι] {F : c.Point → L.Sheaf ι} : c.MovingIn c.Alg F → ∃ r, ∀ᶠ y in c.generic, height (F y) = r
  exists_lenMod {ι : Type} [Finite ι] {F : c.Point → L.Sheaf ι} : c.MovingIn c.Alg F → ∀ D : c.Div, ∃ r, ∀ᶠ y in c.generic, lenMod (D y) (F y) = r
  quantile {ι : Type} [Finite ι] {P : Class L} [c.IsSubfield P] {F : c.Point → L.Sheaf ι} {t} : c.MovingIn P F →
    (∀ᶠ y in c.generic, sheafCorank (F y) < t) → c.MovingDivIn P fun y => quantile (F y) t
  coe_of {P : Class L} [c.IsSubfield P] {J} : c.MovingDivIn P J → ∀ᶠ y in c.generic, Curve.Div.of J y =ᵐ[volume] J y
  moving (D : c.Div) : c.MovingDiv D
  nonneg (D : c.Div) (y v) : 0 ≤ D y v
  measurable (D : c.Div) (y) : Measurable (D y)
  regular (D : c.Div) (y) : c.Regular (D y)
  alg_K (D : c.Div) (k) : c.Alg (D.K k)
  good (D : c.Div) : ∀ᶠ y in c.generic, D.Good y
  coe_eq (D : c.Div) {y : c.Point} {J} : c.Regular J → (∀ k, y (D.K k) = c.σ.van k J) → D y =ᵐ[volume] J
  coe_add (D D' : c.Div) : ∀ᶠ y in c.generic, (D + D') y =ᵐ[volume] D y + D' y
  coe_sup (D D' : c.Div) : ∀ᶠ y in c.generic, (D ⊔ D') y =ᵐ[volume] D y ⊔ D' y
  coe_inf (D D' : c.Div) : ∀ᶠ y in c.generic, (D ⊓ D') y =ᵐ[volume] D y ⊓ D' y
  dist_eq (D D' : c.Div) : ∀ᶠ y in c.generic, dist D D' = ∫ v, |D y v - D' y v|
  coe_tr (D : c.Div) (u : Z) (y) : D.tr u y = D (u • y)
  K_tr (D : c.Div) (u k) : (D.tr u).K k = c.tr u (D.K k)

namespace Curve
alias MovingIn.exists_kernel := MovingDivisors.exists_kernel
alias MovingIn.exists_rk := MovingDivisors.exists_rk
alias MovingIn.exists_height := MovingDivisors.exists_height
alias MovingIn.exists_lenMod := MovingDivisors.exists_lenMod
alias MovingIn.quantile := MovingDivisors.quantile
alias MovingDivIn.coe_of := MovingDivisors.coe_of
namespace Div
export MovingDivisors (moving nonneg measurable regular alg_K good coe_eq coe_add coe_sup coe_inf dist_eq coe_tr K_tr)
@[simp] alias fgx241_1 := nonneg
@[simp] alias fgx241_2 := alg_K
@[simp] alias fgx241_3 := coe_tr
@[simp] alias fgx241_4 := K_tr

end Div
end Curve

class PurePlaces (c : Curve L Z) [MovingDivisors c] : Prop where
  share_near {ι : Type} [Finite ι] {F : L.Sheaf ι} : c.CurveSheaves F → ∀ᶠ y in c.generic, ∀ v, y.Near v → share F v = sheafCorank F
  regular_near {J} : c.Regular J → ∀ᶠ y in c.generic, ∀ᵐ v, y.Near v → J v = 0
  exact_near {P : Class L} : P ≤ c.Reg → P.IsCountable → ∀ᶠ y in c.generic, ∀ v, y.Near v →
    ∃ φ : PartialRankEmbedding P.closure (Fib v), ∀ {ι : Type} [Finite ι] (X : L.Sub ι), φ X = val v X
  close_near {ι : Type} [Finite ι] {X : L.Sub ι} {ε} : c.Alg X → 0 < ε → ∃ (s : Finset Z) (δ : ℝ), 0 < δ ∧ ∀ᶠ y : c.Point in c.generic, ∀ v z z',
    (∀ u ∈ s, dist (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ δ) → dist (val v (c.tr z X)) (val v (y (c.tr z' X))) ≤ ε
  coe_part (D : c.Div) {S : Set Z} : MeasurableSet S → ∀ᶠ y in c.generic, D.part S y =ᵐ[volume] (y.Ω S).indicator (D y)
  mass_part (D : c.Div) : ∀ᶠ y in c.generic, ∀ S, MeasurableSet S → (D.part S).mass = ∫ v in y.Ω S, D y v
  exists_pure {U : Set Z} {z} : U ∈ 𝓝 z → ∃ (D : c.Div) (S : Set Z), 0 < D.mass ∧ IsCompact S ∧ S ⊆ U ∧ D.PureOn S
  exists_chain {D' D : c.Div} {S : Set Z} : D' ≤ D → IsCompact S → D.EqOff D' S → ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧
    ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {ε}, c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
      ∃ (n : ℕ) (E : ℕ → c.Div) (s : ℕ → Z), Monotone E ∧ E 0 = D' ∧ E n = D ∧ (∀ a, E a ∈ 𝒟) ∧ (∀ a < n, s a ∈ S) ∧
        ∀ k, ∑ a ∈ Finset.range n, (E a).layer (E (a + 1)) B (c.tr (s a) B) k ≤ ε
  exists_layer : ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧ ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {ε}, c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
    ∃ D' ∈ 𝒟, ∃ D ∈ 𝒟, D' ≤ D ∧ D'.mass < D.mass ∧ ∀ k, D'.layer D B B k ≤ ε * (D.mass - D'.mass)

namespace Curve
export PurePlaces (share_near regular_near exact_near close_near exists_pure exists_chain exists_layer)
namespace Div
export PurePlaces (coe_part mass_part)
end Div
end Curve
end GaussianFoundations
end
end

-- MovingDivisors/Vanishing.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {α : Type} {C : Constants L} {A : α → L.Sub Unit} {J J' : L.Place → ℝ}

theorem Constants.Regular.integrable : C.Regular A J → Integrable J := fun ⟨_, _, h⟩ => h.integrable
theorem Constants.Regular.nonneg : C.Regular A J → 0 ≤ᵐ[volume] J := fun ⟨_, _, h⟩ => h.nonneg

variable [RegularDivisors L]

theorem Constants.Regular.exists_limit {β : Type*} [PseudoMetricSpace β] {x : ℕ → β} {J : ℕ → L.Place → ℝ} (r : ∀ n, C.Regular A (J n))
    (cauchy : CauchySeq x) (h : ∀ m n, dist (x m) (x n) = ∫ v, |J m v - J n v|) :
    ∃ J', C.Regular A J' ∧ Tendsto (fun n => ∫ v, |J n v - J' v|) atTop (𝓝 0) := by
  have e n (f : L.Place →₁[volume] ℝ) : dist ((r n).integrable.toL1 _) f = ∫ v, |J n v - f v| :=
    (L1.dist_eq_integral_dist ..).trans (integral_congr_ae ((r n).integrable.coeFn_toL1.mono fun v h => by simp only [h, Real.dist_eq]))
  have d m n : dist ((r m).integrable.toL1 _) ((r n).integrable.toL1 _) = dist (x m) (x n) := by
    rw [e, h]; exact integral_congr_ae ((r n).integrable.coeFn_toL1.mono fun v h => by simp only [h])
  obtain ⟨f, t⟩ := cauchySeq_tendsto_of_complete (u := fun n => (r n).integrable.toL1 _) (by simpa only [Metric.cauchySeq_iff, d] using cauchy)
  rw [tendsto_iff_dist_tendsto_zero] at t; simp only [e] at t
  refine ⟨f, C.regularLaws.closed (L1.integrable_coeFn f) fun ε p => ?_, t⟩
  obtain ⟨n, l⟩ := (t.eventually_lt_const p).exists
  exact ⟨J n, r n, by simpa only [abs_sub_comm] using l⟩

namespace Sections
variable (σ : Sections C A) (h : C.Regular A J) (h' : C.Regular A J')

@[simp] theorem van_zero (k) : σ.van k 0 = ⊤ := rk_eq_card.1 (by simp [σ.vanLaws.rk_eq C.regularLaws.zero])

include h h'

theorem van_anti (l : J ≤ᵐ[volume] J') (k) : σ.van k J' ≤ σ.van k J := by
  rw [← inf_eq_right, ← σ.vanLaws.sup h h']; exact σ.vanLaws.congr (l.mono fun _ => max_eq_right) k

theorem dist_van_le (k) : dist (σ.van k J) (σ.van k J') ≤ ∫ v, |J v - J' v| := by
  refine (add_le_add (σ.vanLaws.exc_le h h' k) (σ.vanLaws.exc_le h' h k)).trans_eq ?_
  rw [← integral_add (by exact (h'.integrable.sub h.integrable).pos_part) (by exact (h.integrable.sub h'.integrable).pos_part)]
  congr 1; ext; grind

theorem eventually_dist_van : ∀ᶠ k in atTop, dist (σ.van k J) (σ.van k J') = ∫ v, |J v - J' v| := by
  have e {J} (h : C.Regular A J) : ∀ᶠ k in atTop, rk (σ.van k J) = k - ∫ v, J v :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J v)).mono fun k l => by simpa [σ.vanLaws.rk_eq h]
  have i := h.integrable.sup h'.integrable
  have : ∫ v, |J v - J' v| = ∫ v, (J ⊔ J' - J + (J ⊔ J' - J')) v := by congr 1; ext; simp; grind
  filter_upwards [e h, e h', e (C.regularLaws.sup h h')] with k a b s
  rw [this, integral_add' (i.sub h.integrable) (i.sub h'.integrable), integral_sub' i h.integrable, integral_sub' i h'.integrable]
  rw [σ.vanLaws.sup h h', rk_inf_eq_dist] at s; linarith

theorem ae_eq_of_van (e : ∀ k, σ.van k J = σ.van k J') : J =ᵐ[volume] J' := by
  have z : ∫ v, |J v - J' v| = 0 := by simpa [e, eq_comm] using (σ.eventually_dist_van h h').exists
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (h.integrable.sub h'.integrable).abs).1 z).mono (by simp [sub_eq_zero])

omit h in
theorem tendsto_van {J : ℕ → L.Place → ℝ} (r : ∀ n, C.Regular A (J n)) (t : Tendsto (fun n => ∫ v, |J n v - J' v|) atTop (𝓝 0)) (k) :
    Tendsto (fun n => σ.van k (J n)) atTop (𝓝 (σ.van k J')) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => σ.dist_van_le (r n) h' k) t)

end Sections
end GaussianFoundations
end
end

-- MovingDivisors/Sheaf.lean
section
noncomputable section
namespace GaussianFoundations.Curve
end GaussianFoundations.Curve
section
open GaussianFoundations GaussianFoundations.Curve
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ] [Finite α]
  {c : Curve L Z} {P Q : Class L} {F F' : c.Point → L.Sheaf ι} {G : c.Point → L.Sheaf κ} {S T : Set Site}

namespace GaussianFoundations.Curve.MovingIn
end GaussianFoundations.Curve.MovingIn
section
open GaussianFoundations GaussianFoundations.Curve GaussianFoundations.Curve.MovingIn

theorem GaussianFoundations.Curve.MovingIn.congr : c.MovingIn P F → (∀ᶠ y in c.generic, F' y = F y) → c.MovingIn P F' :=
  fun ⟨κ, _, f, Y, B, r, b, p, e⟩ h => ⟨κ, _, f, Y, B, r, b, p, EventuallyEq.trans h e⟩

theorem GaussianFoundations.Curve.MovingIn.of_eq (h : c.MovingIn P F) (e : ∀ y, F' y = F y) : c.MovingIn P F' := h.congr (.of_forall e)

theorem GaussianFoundations.Curve.MovingIn.mono : c.MovingIn P F → P ≤ Q → c.MovingIn Q F := fun ⟨κ, _, f, Y, B, r, b, p, e⟩ l => ⟨κ, _, f, Y, B, r, b, l p, e⟩

theorem GaussianFoundations.Curve.MovingIn.const {F : L.Sheaf ι} : c.CurveSheaves F → c.MovingIn P fun _ => F :=
  fun ⟨κ, _, Y, f, r, b, e⟩ => ⟨κ, _, f, Y, ⊤, r, b, P.top, by simp [e]⟩

theorem GaussianFoundations.Curve.MovingIn.value {B : L.Sub ι} (h : P B) : c.MovingIn P fun y => sheaf (y B) := ⟨ι, ‹_›, 1, ⊤, B, by simp [h]⟩

theorem GaussianFoundations.Curve.MovingIn.map : c.MovingIn P F → ∀ g : Mat ι κ, c.MovingIn P fun y => (F y).map g :=
  fun ⟨μ, _, f, Y, B, r, b, p, e⟩ g => ⟨μ, _, g.comp f, Y, B, r, b, p, e.mono fun y e => by simp only [e, Lin.Sub.map_map]⟩

theorem GaussianFoundations.Curve.MovingIn.auxiliaryTransform : c.MovingIn P F → ∀ᶠ y in c.generic, c.CurveSheaves (F y) := fun ⟨_, _, _, _, B, r, _, _, e⟩ =>
  e.mono fun y e => e ▸ c.CurveSheaves.map (c.C.sheaves_sheaf (c.Reg.inf r (c.C.regular_const (y.const B))))

theorem GaussianFoundations.Curve.MovingIn.exists_lies : c.MovingIn P F → ∃ S : Set Site, S.Countable ∧ ∀ᶠ y in c.generic, Lies S (F y) := fun ⟨_, _, _, Y, B, _, _, _, e⟩ =>
  (Site.exists_large ((eventually_on Y).and (eventually_on B))).imp fun S ⟨n, o, o'⟩ =>
    ⟨n, e.mono fun y e => e ▸ (Lies S).map (lies_sheaf ((On S).inf o (y.on o')))⟩

theorem GaussianFoundations.Curve.MovingIn.exists_lies_family [Countable β] {F : β → c.Point → L.Sheaf ι} (h : ∀ b, c.MovingIn P (F b)) :
    ∃ S : Set Site, S.Countable ∧ ∀ᶠ y in c.generic, ∀ b, Lies S (F b y) := by
  choose S n l using fun b => (h b).exists_lies
  exact ⟨⋃ b, S b, Set.countable_iUnion n, eventually_countable_forall.2 fun b => (l b).mono fun _ l => Lies.mono l (Set.subset_iUnion S b)⟩

theorem GaussianFoundations.Curve.MovingIn.inf_ker : c.MovingIn P F → ∀ g : Mat ι κ, c.MovingIn P fun y => F y ⊓ Lin.Sub.ker g :=
  fun ⟨μ, _, f, Y, B, r, b, p, e⟩ g => ⟨μ, ‹_›, f, Y ⊓ Lin.Sub.ker (g.comp f), B, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), p, e.mono fun y e => by
    beta_reduce
    rw [e, inf_right_comm, sheaf_inf (Bdl.inf b (y.isBundle_point_apply B)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_ker, ← map_inf_comap, Lin.Sub.comap_comap]⟩

variable [i : c.IsSubfield P]

theorem GaussianFoundations.Curve.MovingIn.alg (h : c.MovingIn P F) : c.MovingIn c.Alg F := h.mono i.alg

theorem GaussianFoundations.Curve.MovingIn.prod : c.MovingIn P F → c.MovingIn P G → c.MovingIn P fun y => (F y).prod (G y) := by
  rintro ⟨μ, _, f, Y, B, r, b, p, e⟩ ⟨μ', _, f', Y', B', r', b', p', e'⟩
  refine ⟨_, inferInstance, f.prod f', Y.prod Y', B.prod B', by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), ?_⟩
  filter_upwards [e, e', c.eventually_dom (i.alg p), c.eventually_dom (i.alg p')] with y e e' d d'
  rw [e, e', Lin.Sub.prod_map, y.emb.map_prod d d', ← Lin.Sub.prod_inf, sheaf_prod (Bdl.inf b (y.isBundle_point_apply B)) (Bdl.inf b' (y.isBundle_point_apply B'))]

theorem GaussianFoundations.Curve.MovingIn.fibre (h : c.MovingIn P F) (h' : c.MovingIn P G) (g : Mat ι κ) : c.MovingIn P fun y => F y ⊓ (G y).comap g :=
  (((h.prod h').inf_ker (.snd - g.comp .fst)).map .fst).of_eq fun y => by
    apply GaussianFoundations.Lin.Sub.ext; intro x
    refine ⟨fun h => ⟨Sum.elim x (g.app x), by simpa using h, by simp⟩, ?_⟩
    rintro ⟨x, h, rfl⟩; simp [sub_eq_zero] at h ⊢; exact h.2 ▸ h.1

theorem GaussianFoundations.Curve.MovingIn.inf (h : c.MovingIn P F) (h' : c.MovingIn P F') : c.MovingIn P fun y => F y ⊓ F' y := by simpa using h.fibre h' 1
theorem GaussianFoundations.Curve.MovingIn.sup (h : c.MovingIn P F) (h' : c.MovingIn P F') : c.MovingIn P fun y => F y ⊔ F' y :=
  ((h.prod h').map _).of_eq fun _ => Lin.Sub.sup_eq_map ..
theorem GaussianFoundations.Curve.MovingIn.comap (h : c.MovingIn P F) (g : Mat κ ι) : c.MovingIn P fun y => (F y).comap g := by simpa using (const c.CurveSheaves.top).fibre h g

theorem GaussianFoundations.Curve.MovingIn.finsetInf {s : Finset β} {F : β → c.Point → L.Sheaf ι} (h : ∀ b ∈ s, c.MovingIn P (F b)) : c.MovingIn P fun y => s.inf (F · y) :=
  (Finset.inf_induction (p := c.MovingIn P) (const c.CurveSheaves.top) (fun _ h _ h' => h.inf h') h).of_eq fun _ => (Finset.inf_apply ..).symm

theorem GaussianFoundations.Curve.MovingIn.finsetSup {s : Finset β} {F : β → c.Point → L.Sheaf ι} (h : ∀ b ∈ s, c.MovingIn P (F b)) : c.MovingIn P fun y => s.sup (F · y) :=
  (Finset.sup_induction (p := c.MovingIn P) (const c.CurveSheaves.bot) (fun _ h _ h' => h.sup h') h).of_eq fun _ => (Finset.sup_apply ..).symm

theorem GaussianFoundations.Curve.MovingIn.inter {F : α → c.Point → L.Sheaf ι} (h : ∀ a, c.MovingIn P (F a)) : c.MovingIn P fun y => Lin.Sub.inter (F · y) :=
  finsetInf fun a _ => h a
theorem GaussianFoundations.Curve.MovingIn.pi {F : α → c.Point → L.Sheaf ι} (h : ∀ a, c.MovingIn P (F a)) : c.MovingIn P fun y => Lin.Sub.pi (F · y) := inter fun a => (h a).comap _
theorem GaussianFoundations.Curve.MovingIn.reindex (h : c.MovingIn P F) (e : ι ≃ κ) : c.MovingIn P fun y => (F y).reindex e := h.comap _
theorem GaussianFoundations.Curve.MovingIn.left (h : c.MovingIn P F) : c.MovingIn P fun y => (F y).left κ := inter fun _ => h.comap _
theorem GaussianFoundations.Curve.MovingIn.right (h : c.MovingIn P F) : c.MovingIn P fun y => (F y).right κ := inter fun _ => h.comap _
theorem GaussianFoundations.Curve.MovingIn.pow {I : c.Point → L.Sheaf Unit} (h : c.MovingIn P I) : c.MovingIn P fun y => (I y).pow κ := inter fun _ => h.comap _
theorem GaussianFoundations.Curve.MovingIn.tens (h : c.MovingIn P F) (h' : c.MovingIn P G) : c.MovingIn P fun y => (F y).tens (G y) := h.left.inf h'.right

protected theorem GaussianFoundations.Curve.MovingIn.sorted {F : ℕ → c.Point → L.Sheaf ι} (h : ∀ n, c.MovingIn P (F n)) (m k) : c.MovingIn P fun y => sorted (F · y) m k :=
  (sorted_induction (c.MovingIn P) (const c.CurveSheaves.top) (const c.CurveSheaves.bot) sup inf (fun n _ => h n) k).of_eq fun y =>
    (map_sorted (fun F : c.Point → L.Sheaf ι => F y) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) F m k).symm

protected theorem GaussianFoundations.Curve.MovingIn.move : c.MovingIn P F → ∀ g, c.MovingIn P fun y => move g (F y) := fun ⟨μ, _, f, Y, B, r, b, p, e⟩ g =>
  ⟨μ, _, f, perm g Y, perm g B, c.C.regular_perm g r, Invariant.bdl_perm g b, i.copious.perm g p, e.mono fun y e => by simp [e]⟩

theorem GaussianFoundations.Curve.MovingIn.exists_off (h : c.MovingIn P F) (n : S.Countable) (l : ∀ᶠ y in c.generic, Lies Sᶜ (F y)) :
    ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (Y B : L.Sub κ), c.Reg Y ∧ Bdl Y ∧ P B ∧ On Sᶜ Y ∧ On Sᶜ B ∧
      ∀ᶠ y in c.generic, F y = (sheaf (Y ⊓ y B)).map f := by
  obtain ⟨μ, _, f, Y, B, r, b, p, e⟩ := h
  obtain ⟨T, t, o, o'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on B))
  obtain ⟨g, fix, d⟩ := GaussianFoundations.exists_copy (S := T \ S) (t.mono Set.sdiff_subset) n n Set.disjoint_sdiff_left
  have off : g '' T ⊆ Sᶜ := by
    rintro _ ⟨s, m, rfl⟩
    by_cases h : s ∈ S
    · exact d.notMem_of_mem_right ⟨s, h, rfl⟩
    · rwa [fix s ⟨m, h⟩]
  refine ⟨μ, _, f, perm g Y, perm g B, c.C.regular_perm g r, Invariant.bdl_perm g b, i.copious.perm g p, On.mono (On.image o g) off,
    On.mono (On.image o' g) off, ?_⟩
  filter_upwards [e, l] with y e l
  have : Lies T (F y) := e ▸ (Lies T).map (lies_sheaf ((On T).inf o (y.on o')))
  rw [← Lies.fixed (Lies.inter this l) fix, e]; simp

protected theorem GaussianFoundations.Curve.MovingIn.product (h : c.MovingIn P F) (h' : c.MovingIn P G) (l : ∀ᶠ y in c.generic, Lies S (F y))
    (l' : ∀ᶠ y in c.generic, Lies Sᶜ (G y)) : c.MovingIn P fun y => Sheaves.product (F y) (G y) := by
  obtain ⟨T, t, k⟩ := h'.exists_lies
  obtain ⟨μ, _, f, Y, B, r, b, p, o, u, e⟩ := h.exists_off (S := T \ S) (t.mono Set.sdiff_subset)
    (l.mono fun _ l => Lies.compl l Set.disjoint_sdiff_left)
  obtain ⟨R, n, o₁, u₁⟩ := Site.exists_large ((eventually_on Y).and (eventually_on B))
  obtain ⟨μ', _, f', Y', B', r', b', p', o', u', e'⟩ := h'.exists_off (S := R \ (T \ S)) (n.mono Set.sdiff_subset)
    ((k.and l').mono fun _ l => Lies.compl (Lies.inter l.1 l.2) Set.disjoint_sdiff_left)
  refine ⟨_, inferInstance, f.tens f', Y.tens Y', B.tens B', by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), ?_⟩
  filter_upwards [e, e', c.eventually_dom (i.alg p), c.eventually_dom (i.alg p')] with y e e' d d'
  have a : Sheaf.Apart (sheaf (Y ⊓ y B)) (sheaf (Y' ⊓ y B')) :=
    ⟨_, lies_sheaf ((On _).inf (On.inter o₁ o) (y.on (On.inter u₁ u))), lies_sheaf ((On _).inf o' (y.on u'))⟩
  rw [e, e', y.emb.map_tens d d', ← tens_inf, sheaf_tens (Bdl.inf b (y.isBundle_point_apply B)) (Bdl.inf b' (y.isBundle_point_apply B')), ← sheaf_product a, map_product_map f f' a]

theorem GaussianFoundations.Curve.MovingIn.smul {I : c.Point → L.Sheaf Unit} (h : c.MovingIn P I) (h' : c.MovingIn P G) (l : ∀ᶠ y in c.generic, Lies S (I y))
    (l' : ∀ᶠ y in c.generic, Lies Sᶜ (G y)) : c.MovingIn P fun y => I y • G y := (h.product h' l l').reindex _

theorem GaussianFoundations.Curve.MovingIn.mul {I I' : c.Point → L.Sheaf Unit} (h : c.MovingIn P I) (h' : c.MovingIn P I') (l : ∀ᶠ y in c.generic, Lies S (I y))
    (l' : ∀ᶠ y in c.generic, Lies Sᶜ (I' y)) : c.MovingIn P fun y => I y * I' y := h.smul h' l l'

protected theorem GaussianFoundations.Curve.MovingIn.words {I : ℕ → c.Point → L.Sheaf Unit} {S : ℕ → Set Site} {m} (h : ∀ n < m, c.MovingIn P (I n))
    (l : ∀ n < m, ∀ᶠ y in c.generic, Lies (S n) (I n y)) (d : ∀ j < m, ∀ i < j, Disjoint (S i) (S j)) (k) :
    c.MovingIn P fun y => words (I · y) m k := by
  suffices ∀ n ≤ m, ∀ k, c.MovingIn P (fun y => words (I · y) n k) ∧ ∀ j < m, n ≤ j → ∀ᶠ y in c.generic, Lies (S j)ᶜ (words (I · y) n k) from
    (this m le_rfl k).1
  intro n
  induction n with
  | zero => rintro _ (_ | k); exacts [⟨const c.CurveSheaves.top, by simp [words]⟩, ⟨const c.CurveSheaves.bot, by simp [words]⟩]
  | succ n ih =>
    rintro s (_ | k)
    · exact ⟨const c.CurveSheaves.top, by simp [words]⟩
    specialize ih (by omega)
    refine ⟨(ih _).1.sup ((ih k).1.mul (h n s) ((ih k).2 n s le_rfl) (by simpa using l n s)), fun j a b => ?_⟩
    filter_upwards [(ih k).2 j a (by omega), (ih (k + 1)).2 j a (by omega), l n s] with y h h' l
    exact (Lies _).sup h' (Lies.mul h (Lies.compl l (d j a n b).symm))

end

theorem GaussianFoundations.Sheaf.TendsTo.copy {I : ℕ → L.Sheaf Unit} {J} (h : TendsTo I J) (g) : TendsTo (fun n => move g (I n)) J :=
  ⟨h.1, h.2, by simpa [Places.sheafCorank] using h.3, by simpa using h.4, by simpa using h.5⟩

namespace GaussianFoundations.Curve.MovingDivIn
end GaussianFoundations.Curve.MovingDivIn
section
open GaussianFoundations GaussianFoundations.Curve GaussianFoundations.Curve.MovingDivIn
variable {J J' : c.Point → L.Place → ℝ}

theorem GaussianFoundations.Curve.MovingDivIn.congr : c.MovingDivIn P J → (∀ᶠ y in c.generic, J' y =ᵐ[volume] J y) → c.MovingDivIn P J' := fun ⟨I, m, t⟩ e =>
  ⟨I, m, (t.and e).mono fun _ ⟨t, e⟩ =>
    ⟨t.1.congr e.symm, t.2.trans_eq e.symm, t.3, by simpa only [lenMod_congr e] using t.4, integral_congr_ae e ▸ t.5⟩⟩

theorem GaussianFoundations.Curve.MovingDivIn.mono : c.MovingDivIn P J → P ≤ Q → c.MovingDivIn Q J := fun ⟨I, m, t⟩ l => ⟨I, fun n => (m n).mono l, t⟩

theorem GaussianFoundations.Curve.MovingDivIn.const {J} : c.Regular J → c.MovingDivIn P fun _ => J := fun ⟨_, s, t⟩ => ⟨_, fun n => .const (s n), .of_forall fun _ => t⟩

theorem GaussianFoundations.Curve.MovingDivIn.regular : c.MovingDivIn P J → ∀ᶠ y in c.generic, c.Regular (J y) := fun ⟨_, m, t⟩ =>
  ((eventually_countable_forall.2 fun n => (m n).auxiliaryTransform).and t).mono fun _ h => ⟨_, h⟩

variable [c.IsSubfield P] [RegularDivisors L]

theorem GaussianFoundations.Curve.MovingDivIn.sup : c.MovingDivIn P J → c.MovingDivIn P J' → c.MovingDivIn P fun y => J y ⊔ J' y := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, fun n => (m n).inf (m' n), (t.and t').mono fun _ h => h.1.inf h.2⟩

theorem GaussianFoundations.Curve.MovingDivIn.inf : c.MovingDivIn P J → c.MovingDivIn P J' → c.MovingDivIn P fun y => J y ⊓ J' y := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, fun n => (m n).sup (m' n), (t.and t').mono fun _ h => h.1.sup h.2⟩

theorem GaussianFoundations.Curve.MovingDivIn.add : c.MovingDivIn P J → c.MovingDivIn P J' → c.MovingDivIn P fun y => J y + J' y := by
  rintro ⟨I, m, t⟩ ⟨I', m', t'⟩
  obtain ⟨S, s, l⟩ := MovingIn.exists_lies_family m
  obtain ⟨S', s', l'⟩ := MovingIn.exists_lies_family m'
  obtain ⟨g, d⟩ := Site.exists_disjoint s' s
  have k := l'.mono fun _ l n => Lies.compl (Lies.image (l n) g) d
  refine ⟨_, fun n => (m n).mul ((m' n).move g) (l.mono fun _ l => l n) (k.mono fun _ l => l n), ?_⟩
  filter_upwards [t, t', l, k] with y t t' l k using t.mul (t'.copy g) fun n => ⟨S, l n, k n⟩

end
end
end
end

-- MovingDivisors/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {ι : Type} {β : Type*} [Finite ι] {c : Curve L Z}
  [MovingDivisors c]

namespace Div
variable {D D' E E' : c.Div} {y : c.Point} {u : Z} {S S' : Set Z} {B : L.Sub ι}

theorem integrable (D : c.Div) (y) : Integrable (D y) := (D.regular y).integrable

theorem ext (h : ∀ᶠ y in c.generic, D y =ᵐ[volume] D' y) : D = D' := by
  obtain ⟨y, h, e⟩ := (h.and (D.dist_eq D')).exists
  rw [← dist_eq_zero, e]; exact integral_eq_zero_of_ae (h.mono fun v h => by simp [h])

theorem coe_of {J} (h : c.MovingDiv J) : ∀ᶠ y in c.generic, of J y =ᵐ[volume] J y := h.coe_of

theorem of_eq {J} (h : ∀ᶠ y in c.generic, D y =ᵐ[volume] J y) : of J = D :=
  ext (((D.moving.congr (h.mono fun _ => .symm)).coe_of.and h).mono fun _ h => h.1.trans h.2.symm)

theorem coe_zero : ∀ᶠ y in c.generic, (0 : c.Div) y =ᵐ[volume] 0 := (coe_add (0 : c.Div) 0).mono fun _ h => h.mono fun v h => by simpa using h

theorem le_iff : D ≤ D' ↔ ∀ᶠ y in c.generic, D y ≤ᵐ[volume] D' y := by
  rw [← sup_eq_right]
  exact ⟨fun e => (D.coe_sup D').mono fun y h => h.mono fun v h => by simpa [e] using h,
    fun l => ext ((l.and (D.coe_sup D')).mono fun y h => h.2.trans (h.1.mono fun _ => max_eq_right))⟩

instance : OrderBot c.Div where
  bot := 0
  bot_le D := le_iff.2 (coe_zero.mono fun y h => h.trans_le (.of_forall (D.nonneg y)))

@[simp] theorem bot_eq : (⊥ : c.Div) = 0 := rfl
@[simp] protected theorem zero_le (D : c.Div) : 0 ≤ D := bot_le

private theorem add_le_iff : D + E ≤ D' + E ↔ D ≤ D' := by
  simp only [le_iff]; apply eventually_congr
  filter_upwards [D.coe_add E, D'.coe_add E] with y a b; apply eventually_congr
  filter_upwards [a, b] with v a b; simp [a, b]

instance : IsOrderedCancelAddMonoid c.Div :=
  { add_le_add_left _ _ h _ := add_le_iff.2 h
    le_of_add_le_add_left E _ _ := by simp [add_comm E, add_le_iff] }

theorem coe_sum (s : Finset β) (D : β → c.Div) : ∀ᶠ y in c.generic, ∀ᵐ v, (∑ b ∈ s, D b) y v = ∑ b ∈ s, D b y v := by
  induction s using Finset.cons_induction with
  | empty => exact coe_zero
  | cons b s _ ih =>
    filter_upwards [ih, (D b).coe_add (∑ b ∈ s, D b)] with y a b
    filter_upwards [a, b] with v a b; simp [a, b]

theorem coe_nsmul (n : ℕ) (D : c.Div) : ∀ᶠ y in c.generic, ∀ᵐ v, (n • D) y v = n * D y v := by simpa using coe_sum (.range n) fun _ => D

theorem coe_finsetSup (s : Finset β) (D : β → c.Div) : ∀ᶠ y in c.generic, ∀ᵐ v, ∀ a ≥ 0, s.sup D y v ≤ a ↔ ∀ b ∈ s, D b y v ≤ a := by
  induction s using Finset.cons_induction with
  | empty => exact coe_zero.mono fun _ h => h.mono fun _ h => by simp [h]
  | cons b s _ ih =>
    filter_upwards [ih, (D b).coe_sup (s.sup D)] with y a b
    filter_upwards [a, b] with v a b x p; simp [a x p, b]

theorem add_sup (E D D' : c.Div) : E + D ⊔ D' = (E + D) ⊔ (E + D') := ext <| by
  filter_upwards [E.coe_add (D ⊔ D'), D.coe_sup D', (E + D).coe_sup (E + D'), E.coe_add D, E.coe_add D'] with y a b c d e
  filter_upwards [a, b, c, d, e] with v a b c d e; simp [a, b, c, d, e, add_max]

theorem sup_add_inf (D D' : c.Div) : D ⊔ D' + D ⊓ D' = D + D' := ext <| by
  filter_upwards [(D ⊔ D').coe_add (D ⊓ D'), D.coe_sup D', D.coe_inf D', D.coe_add D'] with y a b c d
  filter_upwards [a, b, c, d] with v a b c d; simp [a, b, c, d]

theorem mass_eq (D : c.Div) : ∀ᶠ y in c.generic, ∫ v, D y v = D.mass := by
  filter_upwards [D.dist_eq 0, coe_zero] with y e h
  rw [mass, e]; exact integral_congr_ae (h.mono fun v h => by simp [h, abs_of_nonneg])

@[simp] theorem mass_nonneg (D : c.Div) : 0 ≤ D.mass := dist_nonneg
@[simp] theorem mass_zero : (0 : c.Div).mass = 0 := dist_self _
@[simp] theorem mass_eq_zero : D.mass = 0 ↔ D = 0 := dist_eq_zero
theorem abs_mass_sub_le (D D' : c.Div) : |D.mass - D'.mass| ≤ dist D D' := abs_dist_sub_le ..
theorem continuous_mass : Continuous (mass : c.Div → ℝ) := continuous_id.dist continuous_const

@[simp] theorem mass_add (D D' : c.Div) : (D + D').mass = D.mass + D'.mass := by
  obtain ⟨y, a, b, s, e⟩ := (D.mass_eq.and (D'.mass_eq.and ((D + D').mass_eq.and (D.coe_add D')))).exists
  rw [← a, ← b, ← s, integral_congr_ae e, integral_add' (D.integrable y) (D'.integrable y)]

@[simp] theorem mass_sum (s : Finset β) (D : β → c.Div) : (∑ b ∈ s, D b).mass = ∑ b ∈ s, (D b).mass := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem mass_nsmul (n : ℕ) (D : c.Div) : (n • D).mass = n * D.mass := by simpa using mass_sum (.range n) fun _ => D
theorem mass_sup_add_inf (D D' : c.Div) : (D ⊔ D').mass + (D ⊓ D').mass = D.mass + D'.mass := by simp only [← mass_add, sup_add_inf]
theorem mass_sup_le (D D' : c.Div) : (D ⊔ D').mass ≤ D.mass + D'.mass := by simp [← mass_sup_add_inf D]

theorem dist_of_le (h : D ≤ D') : dist D D' = D'.mass - D.mass := by
  obtain ⟨y, a, b, e, l⟩ := (D.mass_eq.and (D'.mass_eq.and ((D'.dist_eq D).and (le_iff.1 h)))).exists
  rw [← a, ← b, dist_comm, e, ← integral_sub (D'.integrable y) (D.integrable y)]
  exact integral_congr_ae (l.mono fun v l => by simpa)

theorem mass_mono (h : D ≤ D') : D.mass ≤ D'.mass := sub_nonneg.1 (dist_of_le h ▸ dist_nonneg)

private theorem dist_op {f : c.Div → c.Div → c.Div} {φ : ℝ → ℝ → ℝ} (e : ∀ D E, ∀ᶠ y in c.generic, ∀ᵐ v, f D E y v = φ (D y v) (E y v))
    (l : ∀ a b a' b', |φ a b - φ a' b'| ≤ |a - a'| + |b - b'|) (D E D' E') : dist (f D E) (f D' E') ≤ dist D D' + dist E E' := by
  obtain ⟨y, a, b, d, e, e'⟩ := ((D.dist_eq D').and ((E.dist_eq E').and (((f D E).dist_eq (f D' E')).and ((e D E).and (e D' E'))))).exists
  have i (D D' : c.Div) : Integrable fun v => |D y v - D' y v| := ((D.integrable y).sub (D'.integrable y)).abs
  rw [a, b, d, ← integral_add (i _ _) (i _ _)]
  exact integral_mono_ae (i _ _) ((i _ _).add (i _ _)) ((e.and e').mono fun v h => by simp only [h, l])

theorem dist_add_add (D E D' E' : c.Div) : dist (D + E) (D' + E') ≤ dist D D' + dist E E' := dist_op (φ := (· + ·)) coe_add (by grind) ..
theorem dist_sup_sup (D E D' E' : c.Div) : dist (D ⊔ E) (D' ⊔ E') ≤ dist D D' + dist E E' := dist_op (φ := max) coe_sup (by grind) ..
theorem dist_inf_inf (D E D' E' : c.Div) : dist (D ⊓ E) (D' ⊓ E') ≤ dist D D' + dist E E' := dist_op (φ := min) coe_inf (by grind) ..

private theorem continuous_op {f : c.Div → c.Div → c.Div} (h : ∀ a b c d, dist (f a b) (f c d) ≤ dist a c + dist b d) :
    Continuous fun p : c.Div × c.Div => f p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith _ 1 (fun a => (LipschitzWith.mk_one fun b d => by simpa using h a b a d).continuous)
    fun b => .mk_one fun a d => by simpa using h a b d b

instance : ContinuousAdd c.Div := ⟨continuous_op dist_add_add⟩
instance : TopologicalLattice c.Div := { continuous_inf := continuous_op dist_inf_inf, continuous_sup := continuous_op dist_sup_sup }
instance : OrderClosedTopology c.Div := ⟨by simpa using isClosed_eq (continuous_sup (L := c.Div)) continuous_snd⟩

theorem rk_K (D : c.Div) (k : ℕ) : rk (D.K k) = max (k - D.mass) 0 := by
  obtain ⟨y, g, e⟩ := (D.good.and D.mass_eq).exists
  rw [← y.emb.rk_eq (g.dom k), g.apply_K, c.σ.vanLaws.rk_eq (D.regular y), e]

theorem rk_K_inf_T (D : c.Div) {k : ℕ} {w : ℝ} (l : w ≤ k) : rk (D.K k ⊓ c.σ.T k w) = max (w - D.mass) 0 := by
  obtain ⟨y, g, e, t⟩ := (D.good.and (D.mass_eq.and (c.eventually_dom (c.alg_of_const (c.σ.const_T k w))))).exists
  rw [← y.emb.rk_eq (y.Dom.inf (g.dom k) t), y.emb.map_inf (g.dom k) t, g.apply_K, y.map_const (c.σ.const_T k w),
    c.σ.vanLaws.rk_inf_T (D.regular y) l, e]

@[simp] theorem K_zero (k) : (0 : c.Div).K k = ⊤ := rk_eq_card.1 (by simp [rk_K])

@[simp] theorem K_sup (D D' : c.Div) (k) : (D ⊔ D').K k = D.K k ⊓ D'.K k := by
  obtain ⟨y, g, g', s, e⟩ := (D.good.and (D'.good.and ((D ⊔ D').good.and (D.coe_sup D')))).exists
  rw [← y.emb.eq_iff (s.dom k) (y.Dom.inf (g.dom k) (g'.dom k)), y.emb.map_inf (g.dom k) (g'.dom k), g.apply_K, g'.apply_K, s.apply_K,
    c.σ.vanLaws.congr e, c.σ.vanLaws.sup (D.regular y) (D'.regular y)]

theorem K_finsetSup (s : Finset β) (D : β → c.Div) (k) : (s.sup D).K k = s.inf fun b => (D b).K k := by
  induction s using Finset.cons_induction <;> simp [*]

theorem K_anti (h : D ≤ D') (k) : D'.K k ≤ D.K k := by rw [← inf_eq_right, ← K_sup, sup_eq_right.2 h]

theorem comap_widen (D : c.Div) {j k} (h : j ≤ k) : (D.K k).comap (.widen h) = D.K j := by
  obtain ⟨y, g⟩ := D.good.exists
  rw [← y.emb.eq_iff (y.Dom.comap (g.dom k)) (g.dom j), y.emb.map_comap _ (g.dom k), g.apply_K, g.apply_K, c.σ.vanLaws.comap_widen]

@[simp] theorem on_K (D : c.Div) (k) : On c.σ.sites (D.K k) := (on_iff c.σ.countable).2 fun p h => by
  obtain ⟨y, g, d⟩ := (D.good.and (c.eventually_dom ((c.alg_perm (g := p)).2 (D.alg_K k)))).exists
  rw [← y.emb.eq_iff d (g.dom k), y.map_perm, g.apply_K, On.fixed (c.σ.vanLaws.on k _) h]

theorem Good.dist_K (g : D.Good y) (g' : D'.Good y) (k) : dist (D.K k) (D'.K k) = dist (c.σ.van k (D y)) (c.σ.van k (D' y)) := by
  rw [← g.apply_K, ← g'.apply_K, y.emb.dist_eq (g.dom k) (g'.dom k)]

theorem dist_K_le (D D' : c.Div) (k) : dist (D.K k) (D'.K k) ≤ dist D D' := by
  obtain ⟨y, g, g', e⟩ := (D.good.and (D'.good.and (D.dist_eq D'))).exists
  rw [g.dist_K g', e]; exact c.σ.dist_van_le (D.regular y) (D'.regular y) k

theorem eventually_dist_K (D D' : c.Div) : ∀ᶠ k in atTop, dist (D.K k) (D'.K k) = dist D D' := by
  obtain ⟨y, g, g', e⟩ := (D.good.and (D'.good.and (D.dist_eq D'))).exists
  simpa only [g.dist_K g', e] using c.σ.eventually_dist_van (D.regular y) (D'.regular y)

theorem ext_K (h : ∀ k, D.K k = D'.K k) : D = D' := by simpa [h, eq_comm] using (D.eventually_dist_K D').exists
theorem continuous_K (k) : Continuous fun D : c.Div => D.K k := (LipschitzWith.mk_one (dist_K_le · · k)).continuous

theorem excess_kernel_le_mass_sub (D D' : c.Div) (k) : exc (D.K k) (D'.K k) ≤ (D ⊔ D').mass - D.mass := by
  simpa [excess_eq_rank_sub_rank_inf₂, GaussianFoundations.dist_of_le, dist_of_le, dist_comm (D.K k)] using D.dist_K_le (D ⊔ D') k

theorem exc_sections_mem_Icc₂ (D : c.Div) (r : c.Reg B) (b : Bdl B) (o : On c.σ.sitesᶜ B) (k : ℕ) :
    exc (c.σ.Γ k (sheaf B)) ((D.K k).left ι) ∈ Set.Icc (rk B * D.mass - H1 ⊥ (sheaf B) (k - D.mass)) (rk B * D.mass) := by
  obtain ⟨y, g, e, t⟩ := (D.good.and (D.mass_eq.and (c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf B)))))).exists
  rw [← y.emb.exc_apply_apply t (y.Dom.left (g.dom k)), y.emb.map_left (g.dom k), g.apply_K, y.map_const (c.σ.const_Γ _ _), ← e,
    ← lenMod_sheaf (D.regular y).nonneg b]
  exact ⟨sub_le_iff_le_add.2 (c.σ.vanLaws.lenMod_le (c.σ.dom_sheaf r o) (D.regular y) k),
    c.σ.vanLaws.excess_le_lenMod (c.σ.dom_sheaf r o) (D.regular y) k⟩

@[simp] theorem tr_one (D : c.Div) : D.tr 1 = D := ext_K (by simp)
@[simp] theorem tr_tr (D : c.Div) (u u') : (D.tr u).tr u' = D.tr (u * u') := ext_K (by simp)
@[simp] theorem tr_zero : (0 : c.Div).tr u = 0 := ext_K (by simp)

private theorem tr_op {f : c.Div → c.Div → c.Div} {φ} (e : ∀ D E, ∀ᶠ y in c.generic, f D E y =ᵐ[volume] (φ : _ → _ → _) (D y) (E y)) :
    (f D E).tr u = f (D.tr u) (E.tr u) := ext <| by
  filter_upwards [c.eventually_smul (e D E), e (D.tr u) (E.tr u)] with y a b
  simp only [coe_tr] at b ⊢; exact (a u).trans b.symm

@[simp] theorem tr_add : (D + E).tr u = D.tr u + E.tr u := tr_op coe_add
@[simp] theorem tr_sup : (D ⊔ E).tr u = D.tr u ⊔ E.tr u := tr_op coe_sup
@[simp] theorem tr_inf : (D ⊓ E).tr u = D.tr u ⊓ E.tr u := tr_op coe_inf
@[simp] theorem tr_nsmul (n : ℕ) : (n • D).tr u = n • D.tr u := by induction n <;> simp [succ_nsmul, *]
@[simp] theorem tr_sum (s : Finset β) (D : β → c.Div) : (∑ b ∈ s, D b).tr u = ∑ b ∈ s, (D b).tr u := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem tr_finsetSup (s : Finset β) (D : β → c.Div) : (s.sup D).tr u = s.sup fun b => (D b).tr u := by
  induction s using Finset.cons_induction <;> simp [*]
theorem tr_mono (h : D ≤ D') (u) : D.tr u ≤ D'.tr u := by rw [← sup_eq_right, ← tr_sup, sup_eq_right.2 h]

@[simp] theorem dist_tr : dist (D.tr u) (D'.tr u) = dist D D' := by
  obtain ⟨k, a, b⟩ := (((D.tr u).eventually_dist_K (D'.tr u)).and (D.eventually_dist_K D')).exists
  simp [← a, ← b]

@[simp] theorem mass_tr : (D.tr u).mass = D.mass := by rw [mass, ← tr_zero (u := u), dist_tr]; rfl

theorem dist_K (D D' : c.Div) {k : ℕ} (l : (D ⊔ D').mass ≤ k) : dist (D.K k) (D'.K k) = dist D D' := by
  have e {k : ℕ} (l : (D ⊔ D').mass ≤ k) : dist (D.K k) (D'.K k) = 2 * (D ⊔ D').mass - D.mass - D'.mass := by
    have := rk_inf_eq_dist (D.K k) (D'.K k)
    simp only [← K_sup, rk_K] at this
    have := mass_mono (le_sup_left : D ≤ D ⊔ D'); have := mass_mono (le_sup_right : D' ≤ D ⊔ D'); grind
  obtain ⟨j, a, b⟩ := ((D.eventually_dist_K D').and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (D ⊔ D').mass)).exists
  rw [← a, e l, e b]

theorem uniformContinuous_tr (D : c.Div) : UniformContinuous D.tr := by
  obtain ⟨k, l⟩ := exists_nat_ge (D.mass + D.mass)
  have e u u' := (D.tr u).dist_K (D.tr u') (k := k) ((mass_sup_le ..).trans (by simpa))
  simpa only [Metric.uniformContinuous_iff, ← e, K_tr] using c.uniformContinuous_tr (D.K k)

theorem continuous_tr (D : c.Div) : Continuous D.tr := D.uniformContinuous_tr.continuous

@[simp] theorem good_tr : (D.tr u).Good y ↔ D.Good (u • y) :=
  ⟨fun h => ⟨by simpa using h.1, by simpa using h.2⟩, fun h => ⟨by simpa using h.1, by simpa using h.2⟩⟩

theorem Good.dist_eq (g : D.Good y) (g' : D'.Good y) : dist D D' = ∫ v, |D y v - D' y v| := by
  obtain ⟨k, a, b⟩ := ((D.eventually_dist_K D').and (c.σ.eventually_dist_van (D.regular y) (D'.regular y))).exists
  rw [← a, ← b, g.dist_K g']

theorem Good.mass_eq (g : D.Good y) : ∫ v, D y v = D.mass := by
  obtain ⟨k, l⟩ := exists_nat_gt D.mass
  have := y.emb.rk_eq (g.dom k)
  rw [g.apply_K, c.σ.vanLaws.rk_eq (D.regular y), rk_K] at this; grind

theorem good_of {J} (r : c.Regular J) (d : ∀ k, y.Dom (D.K k)) (e : ∀ k, y (D.K k) = c.σ.van k J) : D.Good y :=
  ⟨d, fun k => (e k).trans (c.σ.vanLaws.congr (D.coe_eq r e).symm k)⟩

theorem Good.sup (g : D.Good y) (g' : D'.Good y) : (D ⊔ D').Good y ∧ (D ⊔ D') y =ᵐ[volume] D y ⊔ D' y := by
  have r := c.C.regularLaws.sup (D.regular y) (D'.regular y)
  have e k : y ((D ⊔ D').K k) = c.σ.van k (D y ⊔ D' y) := by
    simp [g.dom, g'.dom, g.apply_K, g'.apply_K, c.σ.vanLaws.sup (D.regular y) (D'.regular y)]
  exact ⟨good_of r (fun k => K_sup D D' k ▸ y.Dom.inf (g.dom k) (g'.dom k)) e, coe_eq _ r e⟩

theorem isClosed_good (y : c.Point) : IsClosed {D : c.Div | D.Good y} := IsSeqClosed.isClosed fun E D g t => by
  obtain ⟨J, r, l⟩ := Constants.Regular.exists_limit (fun n => (E n).regular y) t.cauchySeq fun m n => Good.dist_eq (g m) (g n)
  have t k := ((continuous_K k).tendsto D).comp t
  have d k := Eventually.of_forall (f := atTop) fun n => (g n).dom k
  have d' k := y.closed.of_tendsto (t k) (d k)
  exact good_of r d' fun k => tendsto_nhds_unique (((y.emb.tendsto_iff (d k) (d' k)).2 (t k)).congr fun n => (g n).apply_K k)
    (c.σ.tendsto_van r (fun n => (E n).regular y) l k)

namespace EqOff

protected theorem rfl : D.EqOff D S := by simp [EqOff]
theorem symm (h : D.EqOff D' S) : D'.EqOff D S := by simpa only [EqOff, eq_comm] using h
theorem trans (h : D.EqOff D' S) (h' : D'.EqOff E S) : D.EqOff E S :=
  (h.and h').mono fun _ h => (h.1.and h.2).mono fun _ h n => (h.1 n).trans (h.2 n)
theorem mono (h : D.EqOff D' S) (l : S ⊆ S') : D.EqOff D' S' := Eventually.mono h fun y h => h.mono fun _ h n => h fun m => n (y.Ω_mono l m)
theorem tr (h : D.EqOff D' S) (u) : (D.tr u).EqOff (D'.tr u) ((· * u) '' S) :=
  (c.eventually_smul h).mono fun y h => by simpa only [coe_tr, Point.Ω_smul] using h u

private theorem op {f : c.Div → c.Div → c.Div} (φ : ℝ → ℝ → ℝ) (e : ∀ D E, ∀ᶠ y in c.generic, ∀ᵐ v, f D E y v = φ (D y v) (E y v))
    (h : D.EqOff D' S) (h' : E.EqOff E' S) : (f D E).EqOff (f D' E') S := by
  filter_upwards [h, h', e D E, e D' E'] with y a b c d
  filter_upwards [a, b, c, d] with v a b c d n; rw [c, d, a n, b n]

theorem add : D.EqOff D' S → E.EqOff E' S → (D + E).EqOff (D' + E') S := op (· + ·) coe_add
theorem sup : D.EqOff D' S → E.EqOff E' S → (D ⊔ E).EqOff (D' ⊔ E') S := op max coe_sup
theorem inf : D.EqOff D' S → E.EqOff E' S → (D ⊓ E).EqOff (D' ⊓ E') S := op min coe_inf

end EqOff
end Div

variable (c) {r : ℝ}

theorem cork_sup_code_le (z) {X : L.Sub Unit} (h : c.C X) (e : rk X = rk (c.A 1)) : sheafCorank (sheaf (c.A z) ⊔ sheaf X) ≤ 1 - rk (c.A 1) - c.gap / 2 := by
  rw [sheafCorank_unit, Hom.map_sup, sat_sheaf (c.bdl z), sat_sheaf (c.finiteHeight_of_const h), rk_sup_eq_dist, e, c.rk_code]; linarith [c.gap_le z h]

variable {c} in
theorem Point.rk_code (y : c.Point) (z) : rk (y (c.A z)) = rk (c.A 1) := by simpa using c.rk_code z

variable (l : r < c.gap) (z z' : Z)
include l

theorem cork_sup_code_lt (y : c.Point) : sheafCorank (sheaf (c.A z) ⊔ sheaf (y (c.A z'))) < 1 - rk (c.A 1) - r / 2 := by
  linarith [c.cork_sup_code_le z (y.const _) (y.rk_code z')]

theorem coe_N : ∀ᶠ y : c.Point in c.generic, c.N r z z' y =ᵐ[volume] quantile (sheaf (c.A z) ⊔ sheaf (y (c.A z'))) (1 - rk (c.A 1) - r / 2) :=
  (((MovingIn.const (c.C.sheaves_sheaf (c.C.regular_self z))).sup (.value (c.alg_code z'))).quantile (.of_forall (c.cork_sup_code_lt l z z'))).coe_of

theorem N_pos : ∀ᶠ y : c.Point in c.generic, ∀ᵐ v, 0 < c.N r z z' y v ↔ dist (val v (c.A z)) (val v (y (c.A z'))) < r := by
  filter_upwards [c.coe_N l z z'] with y e
  filter_upwards [e, ae_lt_quantile_iff (sheaf (c.A z) ⊔ sheaf (y (c.A z'))), ae_tail_zero (sheaf (c.A z) ⊔ sheaf (y (c.A z')))] with v e q t
  rw [e, q _ (c.cork_sup_code_lt l z z' y) 0 le_rfl, t, share_sup v (c.bdl z) (y.isBundle_point_apply _), y.rk_code, c.rk_code z]
  simp only [Nat.card_unique, Nat.cast_one]; constructor <;> intro <;> linarith

theorem mass_N_le : (c.N r z z').mass ≤ ht (c.A z) / ((c.gap - r) / 2) := by
  obtain ⟨y, e, m⟩ := ((c.coe_N l z z').and (c.N r z z').mass_eq).exists
  rw [← m, integral_congr_ae e]
  refine (integral_quantile_le (c.cork_sup_code_lt l z z' y)).trans (div_le_div₀ (Degrees.ht_nonneg (c.bdl z)) ?_ (by linarith) ?_)
  · exact (sub_le_self _ (hiddenDegree_nonneg _)).trans ((height_sup_le ..).trans (by rw [height_neutral (y.neutral _)]; simp))
  · linarith [c.cork_sup_code_le z (y.const _) (y.rk_code z')]

theorem N_tr (u) : (c.N r z z').tr u = c.N r z (z' * u) :=
  (Div.of_eq ((c.eventually_smul (c.coe_N l z z')).mono fun y h => by simpa using h u)).symm

end GaussianFoundations.Curve
end
end

-- MovingDivisors/RegularDivisors/Convergence.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {I I' : ℕ → L.Sheaf Unit} {J J' : L.Place → ℝ}

theorem Places.ofReal_lenTo (F : L.Sheaf ι) (v) {a : ℝ} (h : 0 ≤ a) : .ofReal (lenTo F v a) = ∫⁻ e, .ofReal a - e ∂law F v := by
  have l : 0 ≤ Nat.card ι * a - lenTo F v a := by nlinarith [lenTo_le F v h, tail_nonneg F v a]
  have e := lintegral_sub (μ := law F v) (f := fun _ => .ofReal a) (g := fun e => min e (.ofReal a)) (by fun_prop)
    (by simp [lintegral_min_law F v h]) (.of_forall fun _ => min_le_right ..)
  rw [lintegral_min_law F v h, lintegral_const, law_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h, ← ENNReal.ofReal_sub _ l] at e
  simpa [min_comm _ (ENNReal.ofReal a), tsub_min, mul_comm] using e.symm

namespace Sheaf

def waste (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := height F - rk (sat F) * (∫ v, J v) + lenMod J F

theorem hid_le_waste_of_integrable (h : Integrable J) (F : L.Sheaf ι) : hid F ≤ waste J F := by
  unfold waste; linarith [add_le_height h F]

theorem waste_nonneg (h : Integrable J) (F : L.Sheaf ι) : 0 ≤ waste J F := (hiddenDegree_nonneg F).trans (hid_le_waste_of_integrable h F)

def deviation (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := ∫ v, ∫ e in {∞}ᶜ, |e.toReal - J v| ∂law F v

theorem deviation_nonneg (J) (F : L.Sheaf ι) : 0 ≤ deviation J F := by unfold deviation; positivity

theorem deviation_eq (h : Integrable J) (p : 0 ≤ᵐ[volume] J) (F : L.Sheaf ι) : deviation J F = waste J F - hid F + lenMod J F := by
  have e : ∀ᵐ v, ∫ e in {∞}ᶜ, |e.toReal - J v| ∂law F v = locLen F v - rk (sat F) * J v + 2 * lenTo F v (J v) := by
    filter_upwards [p, ae_law_finite F] with v (p : 0 ≤ J v) ⟨m, l⟩
    have f : ∀ᵐ e ∂(law F v).restrict {∞}ᶜ, e ≠ ∞ := ae_restrict_mem (measurableSet_singleton _).compl
    have i : IntegrableOn ENNReal.toReal {∞}ᶜ (law F v) := integrable_toReal_of_lintegral_ne_top aemeasurable_id (by simp [l])
    have j : IntegrableOn (fun e => max (J v - e.toReal) 0) {∞}ᶜ (law F v) := ((integrable_const _).sub i).pos_part
    have a (x : ℝ) : |x - J v| = x - J v + 2 * max (J v - x) 0 := by grind
    simp only [a]
    rw [integral_add (by exact i.sub (integrable_const _)) (j.const_mul 2), integral_sub i (integrable_const _), integral_const_mul]
    congr 2
    · rw [integral_toReal (by fun_prop) (f.mono fun _ h => h.lt_top), l]; simp
    · simp [Measure.real, m]
    rw [integral_eq_lintegral_of_nonneg_ae (by exact .of_forall fun _ => le_max_right ..) j.1, ← ENNReal.toReal_ofReal (lenTo_nonneg ..),
      ofReal_lenTo F v p, ← setLIntegral_eq_of_support_subset (s := {∞}ᶜ) (f := fun e => .ofReal (J v) - e) (by simp)]
    exact congrArg _ (lintegral_congr_ae (f.mono fun e h => by simp [ENNReal.ofReal_sub, h]))
  rw [deviation, integral_congr_ae e, integral_add (by exact (integrable_locLen F).sub (h.const_mul _)) ((integrable_lenTo F h).const_mul 2),
    integral_sub (integrable_locLen F) (h.const_mul _), integral_const_mul, integral_const_mul, waste, hid, lenMod]
  ring

def err (J : L.Place → ℝ) (I : L.Sheaf Unit) : ℝ := sheafCorank I + lenMod J I + |height I - ∫ v, J v|

@[simp] theorem err_nonneg (J) (I : L.Sheaf Unit) : 0 ≤ err J I := add_nonneg (add_nonneg (by simp) (by simp)) (by simp)
@[simp] theorem err_move (J g) (I : L.Sheaf Unit) : err J (move g I) = err J I := by simp [err]

theorem err_congr (h : J =ᵐ[volume] J') (I : L.Sheaf Unit) : err J I = err J' I := by
  rw [err, err, lenMod_congr h, integral_congr_ae h]

theorem err_le (h : Integrable J) (h' : Integrable J') (I : L.Sheaf Unit) : err J I ≤ err J' I + 2 * ∫ v, |J v - J' v| := by
  have a := (abs_lenMod_sub_le h h' I).trans (mul_le_of_le_one_left (by positivity) (rk_le_one _))
  have b := abs_integral_le_integral_abs (μ := volume) (f := fun v => J v - J' v)
  rw [integral_sub h h'] at b
  unfold err; grind

theorem tendsTo_iff_err : TendsTo I J ↔ Integrable J ∧ 0 ≤ᵐ[volume] J ∧ Tendsto (fun n => err J (I n)) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨h.1, h.2, by simpa [err] using (h.cork.add h.lenMod).add (h.height.sub_const (∫ v, J v)).abs⟩, fun ⟨i, p, t⟩ => ?_⟩
  refine ⟨i, p, ?_, ?_, tendsto_iff_dist_tendsto_zero.2 ?_⟩ <;> refine squeeze_zero (by simp) (fun n => ?_) t <;>
    simp only [err, Real.dist_eq] <;> linarith [sheafCorank_nonneg (I n), lenMod_nonneg J (I n), abs_nonneg (height (I n) - ∫ v, J v)]

theorem tendsTo_of_height_le (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (c : Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0))
    (l : Tendsto (fun n => lenMod J (I n)) atTop (𝓝 0)) {u : ℕ → ℝ} (t : Tendsto u atTop (𝓝 (∫ v, J v))) (h : ∀ n, height (I n) ≤ u n) :
    TendsTo I J := by
  refine ⟨i, p, c, l, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ((c.const_sub 1).mul_const (∫ v, J v)).sub l) t (fun n => ?_) h⟩
  simp only [sheafCorank_unit]; linarith [add_le_height i (I n), hiddenDegree_nonneg (I n)]

namespace TendsTo
variable (h : TendsTo I J)
include h

protected theorem err : Tendsto (fun n => err J (I n)) atTop (𝓝 0) := (tendsTo_iff_err.1 h).2.2
protected theorem rk : Tendsto (fun n => rk (sat (I n))) atTop (𝓝 1) := by simpa [sheafCorank_unit] using h.cork.const_sub 1

protected theorem waste : Tendsto (fun n => waste J (I n)) atTop (𝓝 0) := by
  simpa [waste] using (h.height.sub (h.rk.mul_const (∫ v, J v))).add h.lenMod

protected theorem hid : Tendsto (fun n => hid (I n)) atTop (𝓝 0) := squeeze_zero (by simp) (fun _ => hid_le_waste_of_integrable h.1 _) h.waste

theorem integral_nonneg : 0 ≤ ∫ v, J v := integral_nonneg_of_ae h.nonneg

theorem comp {f : ℕ → ℕ} (t : Tendsto f atTop atTop) : TendsTo (fun n => I (f n)) J :=
  ⟨h.1, h.2, h.cork.comp t, h.lenMod.comp t, h.height.comp t⟩

protected theorem move (g : ℕ → Equiv.Perm Site) : TendsTo (fun n => move (g n) (I n)) J := by simpa [tendsTo_iff_err] using h

theorem congr (e : J =ᵐ[volume] J') : TendsTo I J' :=
  tendsTo_iff_err.2 ⟨h.1.congr e, h.2.trans_eq e, by simpa only [err_congr e] using h.err⟩

theorem congr_left (e : I =ᶠ[atTop] I') : TendsTo I' J := tendsTo_iff_err.2 ⟨h.1, h.2, h.err.congr' (e.fun_comp (err J))⟩

end TendsTo

theorem tendsTo_iff_cork_hid_deviation (i : Integrable J) (p : 0 ≤ᵐ[volume] J) : TendsTo I J ↔ Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0) ∧
    Tendsto (fun n => hid (I n)) atTop (𝓝 0) ∧ Tendsto (fun n => deviation J (I n)) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨h.cork, h.hid, by simpa [deviation_eq i p] using (h.waste.sub h.hid).add h.lenMod⟩, fun ⟨c, h, d⟩ => ?_⟩
  refine tendsTo_of_height_le i p c (squeeze_zero (by simp) (fun n => ?_) d) (by simpa using (h.add d).add_const (∫ v, J v)) fun n => ?_
  · linarith [deviation_eq i p (I n), hid_le_waste_of_integrable i (I n)]
  · rw [deviation_eq i p, waste]; nlinarith [lenMod_nonneg J (I n), rk_le_one (sat (I n)), integral_nonneg_of_ae p]

end Sheaf
end GaussianFoundations
end
end

-- MovingDivisors/RegularDivisors/Operations.lean
section
noncomputable section
namespace GaussianFoundations.Vanishing
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {F : L.Sheaf ι} {J J' : L.Place → ℝ}

theorem lenTo_smul_le {I : L.Sheaf Unit} (s : Sheaf.Apart I F) (v) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) :
    lenTo (I • F) v (a + b) ≤ Nat.card ι * lenTo I v a + lenTo F v b := by
  have := lenTo_nonneg I v a
  have := lenTo_nonneg F v b
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) this, ENNReal.ofReal_mul (by simp),
    ofReal_lenTo _ _ p, ofReal_lenTo _ _ q, ofReal_lenTo _ _ (add_nonneg p q), law_smul s, Measure.lintegral_conv (by fun_prop),
    ENNReal.ofReal_add p q]
  refine (lintegral_mono fun _ => lintegral_mono fun _ => add_tsub_add_le_tsub_add_tsub).trans_eq ?_
  simp only [lintegral_add_left measurable_const, lintegral_add_right _ measurable_const, lintegral_const, law_univ]
  rw [lintegral_mul_const _ (by fun_prop)]; simp [mul_comm]

theorem lenMod_smul_le {I : L.Sheaf Unit} (s : Sheaf.Apart I F) (i : Integrable J) (i' : Integrable J') (p : 0 ≤ᵐ[volume] J)
    (p' : 0 ≤ᵐ[volume] J') : lenMod (J + J') (I • F) ≤ Nat.card ι * lenMod J I + lenMod J' F := by
  have j := (integrable_lenTo I i).const_mul (Nat.card ι)
  rw [lenMod, lenMod, lenMod, ← integral_const_mul, ← integral_add j (integrable_lenTo F i')]
  exact integral_mono_of_nonneg (.of_forall (by simp)) (j.add (integrable_lenTo F i')) (p.mp (p'.mono fun v q p => lenTo_smul_le s v p q))

theorem lenMod_inf_le (i : Integrable J) (i' : Integrable J') (F G : L.Sheaf ι) : lenMod (J ⊔ J') (F ⊓ G) ≤ lenMod J F + lenMod J' G := by
  rw [lenMod, lenMod, lenMod, ← integral_add (integrable_lenTo F i) (integrable_lenTo G i')]
  refine integral_mono (integrable_lenTo _ (i.sup i')) ((integrable_lenTo F i).add (integrable_lenTo G i')) fun v => ?_
  obtain l | l := le_total (J v) (J' v)
  · exact le_add_of_nonneg_of_le (by simp) (lenTo_mono inf_le_right v (max_le l le_rfl))
  · exact le_add_of_le_of_nonneg (lenTo_mono inf_le_left v (max_le le_rfl l)) (by simp)

variable {I I' : ℕ → L.Sheaf Unit} (h : TendsTo I J) (h' : TendsTo I' J')
include h h'

theorem mul (s : ∀ n, Sheaf.Apart (I n) (I' n)) : TendsTo (fun n => I n * I' n) (J + J') where
  integrable := h.1.add h'.1
  nonneg := h'.2.mp (h.2.mono fun _ => add_nonneg)
  cork := by simpa only [sheafCorank_unit, rk_mul (s _), mul_one, sub_self] using (h.rk.mul h'.rk).const_sub 1
  lenMod := squeeze_zero (by simp) (fun n => lenMod_smul_le (s n) h.1 h'.1 h.2 h'.2) (by simpa using h.lenMod.add h'.lenMod)
  height := by simpa [height_mul (s _), integral_add h.1 h'.1] using (h'.rk.mul h.height).add (h.rk.mul h'.height)

theorem sup_inf : TendsTo (fun n => I n ⊔ I' n) (J ⊓ J') ∧ TendsTo (fun n => I n ⊓ I' n) (J ⊔ J') := by
  have i := h.1.inf h'.1
  have j := h.1.sup h'.1
  have l := h.lenMod.add h'.lenMod
  rw [add_zero] at l
  have c := squeeze_zero (f := fun n => sheafCorank (I n ⊔ I' n)) (by simp) (fun _ => sheafCorank_anti le_sup_left) h.cork
  have d : Tendsto (fun n => sheafCorank (I n ⊓ I' n)) atTop (𝓝 0) := by simpa [← cork_sup_add_cork_inf (I _)] using (h.cork.add h'.cork).sub c
  have a : Tendsto (fun n => lenMod (J ⊓ J') (I n ⊔ I' n)) atTop (𝓝 0) := squeeze_zero (by simp) (fun n => (lenMod_sup_le i ..).trans <| add_le_add (lenMod_mono_left h.1 (.of_forall fun _ => min_le_left ..) _) (lenMod_mono_left h'.1 (.of_forall fun _ => min_le_right ..) _)) l
  have b := squeeze_zero (by simp) (fun n => lenMod_inf_le h.1 h'.1 (I n) (I' n)) l
  have e : (∫ v, (J ⊓ J') v) + ∫ v, (J ⊔ J') v = (∫ v, J v) + ∫ v, J' v := by
    rw [← integral_add i j, ← integral_add h.1 h'.1]; simp
  constructor
  · have t := (h.height.add h'.height).sub (((d.const_sub 1).mul_const (∫ v, (J ⊔ J') v)).sub b)
    refine tendsTo_of_height_le i (h'.2.mp (h.2.mono fun _ => le_min)) c a (by convert t; linarith) fun n => ?_
    simp only [sheafCorank_unit]; linarith [add_le_height j (I n ⊓ I' n), hiddenDegree_nonneg (I n ⊓ I' n), height_sup_add_inf (I n) (I' n)]
  · have t := (h.height.add h'.height).sub (((c.const_sub 1).mul_const (∫ v, (J ⊓ J') v)).sub a)
    refine tendsTo_of_height_le j (h.2.mono fun _ => le_max_of_le_left) d b (by convert t; linarith) fun n => ?_
    simp only [sheafCorank_unit]; linarith [add_le_height i (I n ⊔ I' n), hiddenDegree_nonneg (I n ⊔ I' n), height_sup_add_inf (I n) (I' n)]

end GaussianFoundations.Vanishing
end
end

-- MovingDivisors/RegularDivisors/Sections.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {α : Type} {I I' : ℕ → L.Sheaf Unit} {J J' : L.Place → ℝ}

protected theorem Sheaf.TendsTo.H0 (h : TendsTo I J) (w) : Tendsto (fun n => H0 ⊥ (I n) w) atTop (𝓝 (max (w - ∫ v, J v) 0)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ((h.rk.const_mul w).sub h.height).max (tendsto_const_nhds (x := 0)))
    (by simpa using h.lenMod.const_add (max (w - ∫ v, J v) 0)) (fun n => ?_) fun n => H0_le bot_le fun G _ l => ?_
  · exact max_le (by linarith [H0_bot (I n) w, H1_nonneg (bot_le (a := I n)) w]) (H0_nonneg bot_le w)
  simp only [height_bot, Lax.map_bot, rk_bot]
  nlinarith [add_le_height h.1 G, hiddenDegree_nonneg G, lenMod_mono h.1 l, rk_le_one (sat G), rk_nonneg (sat G), le_max_left (w - ∫ v, J v) 0,
    le_max_right (w - ∫ v, J v) 0]

protected theorem Sheaf.TendsTo.H1 (h : TendsTo I J) : Tendsto (fun n => H1 ⊥ (I n) (∫ v, J v)) atTop (𝓝 0) := by
  simpa [H0_bot] using (h.H0 (∫ v, J v)).sub ((h.rk.const_mul (∫ v, J v)).sub h.height)

namespace Vanishing
variable {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) {j k : ℕ} {w : ℝ}

theorem exists_dom (r : C.Regular A J) {S : Set Site} (c : S.Countable) : ∃ I, (∀ n, σ.Dom (I n)) ∧ TendsTo I J ∧ ∀ n, Lies Sᶜ (I n) := by
  obtain ⟨I, r, h⟩ := r
  obtain ⟨T, d, l⟩ := exists_lies_family I
  obtain ⟨g, e⟩ := Site.exists_disjoint d (σ.countable.union c)
  rw [Set.disjoint_union_left] at e
  exact ⟨_, fun n => σ.dom_of_lies (C.sheaves_move g (r n)) (Lies.image (l n) g) e.1, h.move _, fun n => Lies.compl (Lies.image (l n) g) e.2⟩

section
variable {σ} (d : ∀ n, σ.Dom (I n)) (h : TendsTo I J)
include d h

theorem tendsto_dist (d' : ∀ n, σ.Dom (I' n)) (h' : TendsTo I' J) (k) : Tendsto (fun n => dist (σ.Γ k (I n)) (σ.Γ k (I' n))) atTop (𝓝 0) := by
  have t := (sup_inf h h').2.H0 k
  have u := (sup_inf h' h).2.H0 k
  simpa [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, ← σ.Γ_inf, σ.rk_Γ, Class.inf, d, d'] using ((h.H0 k).sub t).add ((h'.H0 k).sub u)

theorem cauchySeq_Γ (k) : CauchySeq fun n => σ.Γ k (I n) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, tendsto_iff_seq_tendsto, ← prod_atTop_atTop_eq]
  exact fun x t => tendsto_dist (fun _ => d _) (h.comp t.fst) (fun _ => d _) (h.comp t.snd) k

theorem tendsto_van (k) : Tendsto (fun n => (σ.Γ k (I n)).reindex (.prodPUnit _)) atTop (𝓝 (σ.van k J)) := by
  have e : ∃ I, (∀ n, σ.Dom (I n)) ∧ TendsTo I J := ⟨I, d, h⟩
  rw [Sections.van, dif_pos e]
  obtain ⟨d', h'⟩ := e.choose_spec
  exact (CauchySeq.tendsto_limUnder (by simpa [Metric.cauchySeq_iff] using cauchySeq_Γ d' h' k)).congr_dist (by simpa using tendsto_dist d' h' d h k)

theorem tendsto_pow (k) (ι : Type) [Finite ι] : Tendsto (fun n => σ.Γ k ((I n).pow ι)) atTop (𝓝 ((σ.van k J).left ι)) :=
  (tendsto_left (tendsto_van d h k)).congr fun n => by apply GaussianFoundations.Lin.Sub.ext; intro; simp [σ.mem_Γ_pow (d n)]

theorem tendsto_Γ (k) : Tendsto (fun n => σ.Γ k (I n)) atTop (𝓝 ((σ.van k J).left Unit)) := by simpa using tendsto_pow d h k Unit

end

private theorem van_cases (J) : (∀ k, σ.van k J = ⊤) ∨ ∃ I, (∀ n, σ.Dom (I n)) ∧ TendsTo I J := or_iff_not_imp_right.2 fun n _ => dif_neg n

theorem const_van (k J) : C (σ.van k J) := by
  obtain e | ⟨I, d, h⟩ := van_cases σ J
  · simp [e]
  · exact (C.closed _).mem_of_tendsto (tendsto_van d h k) (.of_forall fun _ => C.reindex (σ.const_Γ ..))

theorem on_van (k J) : On σ.sites (σ.van k J) := by
  obtain e | ⟨I, d, h⟩ := van_cases σ J
  · simp [e]
  refine (on_iff σ.countable).2 fun g e => tendsto_nhds_unique (((perm g).continuous.tendsto _).comp (tendsto_van d h k)) ?_
  simpa [Function.comp_def, σ.Γ_move k _ e] using tendsto_van (fun n => σ.dom_move (d n) e) (h.move fun _ => g) k

theorem van_congr (e : J =ᵐ[volume] J') (k) : σ.van k J = σ.van k J' := by
  obtain a | ⟨I, d, h⟩ := van_cases σ J
  · obtain b | ⟨I, d, h⟩ := van_cases σ J'
    · rw [a, b]
    · exact tendsto_nhds_unique (tendsto_van d (h.congr e.symm) k) (tendsto_van d h k)
  · exact tendsto_nhds_unique (tendsto_van d h k) (tendsto_van d (h.congr e) k)

theorem comap_van (l : j ≤ k) (J) : (σ.van k J).comap (.widen l) = σ.van j J := by
  obtain e | ⟨I, d, h⟩ := van_cases σ J
  · simp [e]
  rw [← left_inj (κ := Unit), left_comap]
  exact tendsto_nhds_unique (tendsto_comapSub _ (tendsto_Γ d h k)) (by simpa only [σ.comap_widen] using tendsto_Γ d h j)

variable (r : C.Regular A J)
include r

theorem rk_van_inf_T (l : w ≤ k) : rk (σ.van k J ⊓ σ.T k w) = max (w - ∫ v, J v) 0 := by
  obtain ⟨I, d, h, -⟩ := exists_dom σ r Set.countable_empty
  obtain p | p := le_total w 0
  · simp [σ.T_eq_bot p, p.trans h.integral_nonneg]
  have t := (continuous_rk.tendsto _).comp ((tendsto_Γ d h k).inf_nhds (tendsto_const_nhds (x := (σ.T k w).left Unit)))
  exact tendsto_nhds_unique (by simpa [Function.comp_def, σ.rk_inf_T (d _) p l, ← left_inf] using t) (h.H0 w)

theorem rk_van (k : ℕ) : rk (σ.van k J) = max (k - ∫ v, J v) 0 := by simpa using rk_van_inf_T σ r (le_refl (k : ℝ))

theorem van_sup (r' : C.Regular A J') (k) : σ.van k (J ⊔ J') = σ.van k J ⊓ σ.van k J' := by
  obtain ⟨I, d, h, -⟩ := exists_dom σ r Set.countable_empty
  obtain ⟨I', d', h', -⟩ := exists_dom σ r' Set.countable_empty
  refine tendsto_nhds_unique (tendsto_van (fun n => σ.Dom.inf (d n) (d' n)) (sup_inf h h').2 k) ?_
  simpa only [σ.Γ_inf k (d _) (d' _), reindex_inf] using (tendsto_van d h k).inf_nhds (tendsto_van d' h' k)

theorem excess_vanishing_le_integral (r' : C.Regular A J') (k) : exc (σ.van k J) (σ.van k J') ≤ ∫ v, max (J' v - J v) 0 := by
  have ⟨I, d, h⟩ := r
  have ⟨I', d', h'⟩ := r'
  have e v : max (J' v - J v) 0 = (J ⊔ J') v - J v := by simp; grind
  have l := integral_mono h.1 (h.1.sup h'.1) le_sup_left
  simp only [e, integral_sub (h.1.sup h'.1) h.1]
  rw [excess_eq_rank_sub_rank_inf₂, ← van_sup σ r r', rk_van σ r, rk_van σ ⟨_, fun n => Class.inf _ (d n) (d' n), (sup_inf h h').2⟩]; grind

end Vanishing
end GaussianFoundations
end
end

-- Integers/Rigidity/TranslateBounds.lean
section
namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι : Type} [Finite ι] {X : L.Sub ι}

theorem exists_ht_le (h : c.Expr X) : ∃ C, ∀ u, ht (c.tr u X) ≤ C * Z.exp u := by
  have bdl {ι : Type} [Finite ι] {X : L.Sub ι} (h : c.Expr X) u := c.isBundle_of_expr (c.expr_tr u h)
  refine Class.adjoin_induction (p := fun X => ∃ C, ∀ u, ht (c.tr u X) ≤ C * Z.exp u) h (fun X k => ⟨0, by simp [k, (c.C.neutral k).2]⟩)
    (fun p => ?_) (fun X Y a b ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, fun u => ?_⟩) (fun f X a => .imp fun C h u => ?_) fun f X a => .imp fun C h u => ?_
  · obtain ⟨C, h⟩ := c.ht_le
    exact ⟨C * Z.exp p.2, fun u => by simpa [ht_perm, mul_assoc] using h (p.2 * u)⟩
  · grw [(c.tr u).map_inf (c.alg_of_expr a) (c.alg_of_expr b), ht_inf_le (bdl a u) (bdl b u), h, k, add_mul]
  · grw [(c.tr u).map_map f (c.alg_of_expr a), ht_map_le f (bdl a u), h]
  · grw [(c.tr u).map_comap f (c.alg_of_expr a), ht_comap_le f (bdl a u), h]

theorem const_of_fixed (h : c.Alg X) (e : ∀ ξ, c.tr (Z.real ξ) X = X) : c.C X := by
  have n : Neutral X := neutral_iff_le.2 <| bdl_and_height_le_of_approximation fun ε p => by
    obtain ⟨B, m : c.Expr B, l⟩ := Metric.mem_closure_iff.1 h ε p
    obtain ⟨C, k⟩ := exists_ht_le m
    obtain ⟨ξ, s⟩ := ((Real.tendsto_exp_atBot.const_mul C).eventually_le_const (u := ε) (by simpa)).exists
    refine ⟨_, c.isBundle_of_expr (c.expr_tr (Z.real ξ) m), ?_, (k _).trans (by simpa)⟩
    rw [← e ξ, (c.tr _).dist_eq (c.alg_of_expr m) h, dist_comm]; exact l.le
  obtain ⟨y, ne, d⟩ := (c.frequently_pure.and_eventually (c.eventually_dom h)).exists
  obtain ⟨v, s, -, p⟩ := nonempty_of_measure_ne_zero ne
  have l := (Places.val v).rk_eq (X ⊔ y (c.tr s X))
  rw [Places.val_sup v n (y.neutral _), p.val_eq d, sup_idem, Spec.rk_eq] at l
  rw [eq_of_le_of_rk_le (excess_eq_zero₂.1 (sub_eq_zero.2 l.symm)) (by simp [d])]; exact y.const _

end GaussianFoundations.Integers.Rigid
end

-- Integers/Minimality/GenericHypothesis.lean
section
namespace GaussianFoundations.Integers
open Lin.Sub Places Filter Topology Galois
variable {K L : Lin} [Tensor K] {δ ε ε' : ℝ}

theorem Controls.map [Tensor L] {D Y X S : K.Sub Unit} (h : Controls D Y X S δ ε) (φ : SitedFieldEmbedding K L) : Controls (φ D) (φ Y) (φ X) (φ S) δ ε :=
  fun Ω _ x P y p => h Ω ⟨⟨x.toLax.comp φ.toLax, by simp⟩, by simp⟩ (P.preimage φ.toHom) (y.comp (φ.toPartialRankEmbedding _) fun _ _ _ => id)
    fun g Z m => show P (φ _) ∧ y (φ _) = perm g (y (φ Z)) by simpa using p g m

theorem Controls.generic [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {D Y X S : L.Sub Unit} (h : Controls D Y X S δ ε)
    (hD : c.Alg D) (hY : c.Alg Y) (hX : c.Alg X) (hS : c.Alg S) (l : ε < ε') :
    ∀ᶠ y : c.Point in c.generic, ∀ v, dist (val v D) (val v (y D)) ≤ δ → exc (val v X) (val v (y S)) ≤ ε' := by
  classical
  by_contra! bad
  choose y k dom using fun s : Finset c.Alg.Members =>
    (bad.and_eventually ((eventually_all_finset s).2 fun X _ => c.eventually_dom X.2.2)).exists
  choose v near far using k
  let 𝒰 : Ultrafilter (Finset c.Alg.Members) := .of atTop
  have d {ι : Type} [Finite ι] {X : L.Sub ι} (a : c.Alg X) : ∀ᶠ s in 𝒰, (y s).Dom X := Ultrafilter.of_le _ <|
    (eventually_ge_atTop {⟨_, X.reindex (Finite.equivFin ι), c.Alg.reindex a⟩}).mono fun s m =>
      (Class.reindex_iff _).1 (dom s _ (Finset.singleton_subset_iff.1 m))
  obtain ⟨Ω, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 (.supported fun s => Fib (v s))
  have a {ι : Type} [Finite ι] (X : L.Sub ι) : Families.supported _ fun s => val (v s) X :=
    (exists_on X).imp fun _ o => ⟨o.1, fun _ => on_val _ o.2⟩
  have b {ι : Type} [Finite ι] (X : L.Sub ι) : Families.supported _ fun s => val (v s) (y s X) :=
    (exists_on X).imp fun _ o => ⟨o.1, fun s => on_val _ ((y s).on o.2)⟩
  let φ : PartialRankEmbedding c.Alg Ω := {
    toFun X := Λ.lim fun s => val (v s) (y s X)
    map_inf h h' := (Λ.lim_congr (b _) (Families.inf _ (b _) (b _)) (by
      filter_upwards [d h, d h'] with s h h' using by simp [h, h', val_inf])).trans (Λ.lim_inf (b _) (b _))
    map_map f _ h := (Λ.lim_congr (b _) (Families.map _ (b _)) ((d h).mono fun s h => by simp [h, val_map])).trans (Λ.lim_map f (b _))
    map_comap f _ h := (Λ.lim_congr (b _) (Families.comap _ (b _)) ((d h).mono fun s h => by simp [h, val_comap])).trans (Λ.lim_comap f (b _))
    rk_eq h := tendsto_nhds_unique (Λ.tendsto_rk (b _)) (tendsto_nhds_of_eventually_eq ((d h).mono fun s h => by simp [h])) }
  refine l.not_ge ((ge_of_tendsto' (Λ.tendsto_excess₂ (a X) (b S)) fun s => (far s).le).trans ?_)
  exact h Ω ⟨Λ.limSpec (fun s => val (v s)) a, by simp [val_perm, a]⟩ c.Alg φ
    (fun g _ m => ⟨c.alg_perm.2 m, by simp [φ, Curve.Point.map_perm, val_perm, b]⟩) hD hY hX hS (le_of_tendsto' (Λ.tendsto_dist (a D) (b D)) near)

end GaussianFoundations.Integers
end

-- CodesAndCurves/Rigidity/Defs.lean
section
namespace GaussianFoundations
open Lin.Sub

class Rigidity : Prop where
  out {Z : Flow} {L K : Lin} [World L] [Sheaves L] [Places L] [World K] [Sheaves K] (c : Curve L Z) (ψ : Emb L K) (A : Z → K.Sub Unit) :
    Rules.SmoothingHypothesisPrice K → (∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), ψ (perm g X) = perm g (ψ X)) →
    (∀ {ι : Type} [Finite ι] (X : L.Sub ι), Neutral (ψ X)) → (∀ z, Bdl (A z)) → (∃ C, ∀ z, ht (A z) ≤ C * Z.exp z) → (∃ z, ht (A z) ≠ 0) →
    (∀ (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) (X : L.Sub (Fin n × Unit)), c.C X →
      rk ((pi fun k => perm (g k) (A (z k))) ⊓ ψ X) = rk ((pi fun k => perm (g k) (c.A (z k))) ⊓ X)) →
    ∃ (C : Constants K) (σ : Sections C A), (∀ {ι : Type} [Finite ι] (Y : K.Sub ι), C Y ↔ ∃ X, c.C X ∧ ψ X = Y) ∧ ∀ z, On σ.sitesᶜ (A z)

end GaussianFoundations
end

