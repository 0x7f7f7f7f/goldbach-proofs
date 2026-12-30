import Conjectures.Bsd.PortErStripZeroFree.L020
import Conjectures.Bsd.PortErStripZeroFree.L033
import Conjectures.Bsd.PortErStripZeroFree.L035

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Ideles/Volume.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function mixedEmbedding Set Module MeasureTheory Measure
open scoped Classical Pointwise ENNReal NNReal

variable {K : Type} [Field K] [NumberField K] {r : ℝ}

instance : MeasurableSpace (Adele K) := borel _
instance : BorelSpace (Adele K) := ⟨rfl⟩

theorem measurableSet_domain : MeasurableSet (domain K) :=
  (continuous_arch.measurable (ZSpan.fundamentalDomain_measurableSet _)).inter isOpen_integral.measurableSet

private theorem addHaar_ne_zero : addHaar (domain K) ≠ 0 := fun h => by
  have := countable K
  have sub : univ ⊆ ⋃ a : K, (· + algebraMap K (Adele K) a) ⁻¹' domain K := fun z _ => by
    obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z
    exact mem_iUnion.2 ⟨a, m⟩
  refine NeZero.ne (addHaar (univ : Set (Adele K))) (measure_mono_null sub (measure_iUnion_null fun a => ?_))
  rwa [measure_preimage_add_right]

private theorem addHaar_ne_top : addHaar (domain K) ≠ ⊤ := by
  obtain ⟨r, -, h⟩ := exists_domain_subset K
  exact measure_ne_top_of_subset h isCompact_cube.measure_ne_top

variable (K) in
private theorem exists_haar : ∃ μ : Measure (Adele K), IsAddHaarMeasure μ ∧ μ (domain K) = 1 :=
  ⟨_, .smul addHaar (ENNReal.inv_ne_zero.2 (addHaar_ne_top (K := K))) (ENNReal.inv_ne_top.2 addHaar_ne_zero),
    ENNReal.inv_mul_cancel addHaar_ne_zero addHaar_ne_top⟩

instance : MeasureSpace (Adele K) := ⟨(exists_haar K).choose⟩

instance : IsAddHaarMeasure (volume : Measure (Adele K)) := (exists_haar K).choose_spec.1

@[simp] theorem volume_domain : volume (domain K) = 1 := (exists_haar K).choose_spec.2

variable (K) in
def covol : ℝ := volume.real (ZSpan.fundamentalDomain (latticeBasis K))

variable (K) in
theorem covol_pos : 0 < covol K :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero _) (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne

theorem volume_cylinder {s : Set (mixedSpace K)} (h : MeasurableSet s) :
    volume.real {z | arch z ∈ s ∧ z ∈ integral K} = volume.real s / covol K := by
  let μ := (volume.restrict (integral K : Set (Adele K))).map arch
  have e {s} (h : MeasurableSet s) : μ s = volume {z | arch z ∈ s ∧ z ∈ integral K} := by
    rw [map_apply continuous_arch.measurable h, Measure.restrict_apply (continuous_arch.measurable h)]; rfl
  have : IsFiniteMeasureOnCompacts μ := ⟨fun s h => e h.measurableSet ▸ (isCompact_cylinder h).measure_lt_top⟩
  have : IsAddLeftInvariant μ := (forall_measure_preimage_add_iff μ).1 fun y s h => by
    rw [e h, e (measurable_const_add y h), eq_comm, ← measure_preimage_add _ (withArch y 0)]
    simp [mem_integral]
  have k {s} (h : MeasurableSet s) : volume.real {z | arch z ∈ s ∧ z ∈ integral K} = addHaarScalarFactor μ volume * volume.real s := by
    rw [Measure.real, ← e h, DFunLike.congr_fun (isAddLeftInvariant_eq_smul μ volume) s]; simp [Measure.real]
  have one : volume.real (domain K) = _ * covol K := k (ZSpan.fundamentalDomain_measurableSet _)
  rw [Measure.real, volume_domain, ENNReal.toReal_one] at one
  rw [k h, eq_div_iff (covol_pos K).ne', mul_right_comm, ← one, one_mul]

theorem volume_cube (h : 0 ≤ r) : volume.real (cube K r) = r ^ finrank ℚ K * volume.real (cube K 1) := by
  have (r : ℝ) : volume.real (cube K r) = volume.real (Metric.closedBall (0 : mixedSpace K) r) / covol K := by
    simpa [cube] using volume_cylinder (K := K) (measurableSet_closedBall (x := 0) (ε := r))
  rw [this, this, addHaar_real_closedBall' _ _ h, mixedEmbedding.finrank, mul_div_assoc]

theorem volume_small_pos {N : ℕ} (n : N ≠ 0) (h : 0 < r) : 0 < volume.real (small K N r) :=
  ENNReal.toReal_pos (measure_pos_of_mem_nhds _ (small_mem_nhds n h)).ne' isCompact_small.measure_ne_top

variable (K) in
theorem volume_cube_pos (h : 0 < r) : 0 < volume.real (cube K r) := by simpa using volume_small_pos (K := K) one_ne_zero h

private theorem char_mul (x : Idele K) (s : Set (Adele K)) : volume.real (x • s) = distribHaarChar (Adele K) x * volume.real s := by
  simp [Measure.real, ← distribHaarChar_mul]

theorem mem_smul {x : Idele K} {s : Set (Adele K)} {z : Adele K} : z ∈ x • s ↔ x⁻¹.1 * z ∈ s := mem_smul_set_iff_inv_smul_mem

private theorem char_unit (x : Idele K) (h : ∀ v, ‖ev v x.1‖ = 1) : distribHaarChar (Adele K) x = inorm x := by
  have m (f) : MeasurableSet (convexBodyLT K f) :=
    .prod (.univ_pi fun _ => measurableSet_ball) (.univ_pi fun _ => measurableSet_ball)
  have pos (w) : 0 < normAtPlace w (arch x.1) := (normAtPlace_nonneg ..).lt_of_ne' ((x.isUnit.map arch).map _).ne_zero
  have inv (w) : normAtPlace w (arch x⁻¹.1) = (normAtPlace w (arch x.1))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_mul, x.inv_mul, map_one, map_one])
  have e : x • {z | arch z ∈ convexBodyLT K 1 ∧ z ∈ integral K} =
      {z | arch z ∈ convexBodyLT K (fun w => .mk _ (pos w).le) ∧ z ∈ integral K} := by
    have mem (f y) : y ∈ convexBodyLT K f ↔ ∀ w, normAtPlace w y < f w := by
      simp only [mem_prod, mem_univ_pi, mem_ball_zero_iff, Subtype.forall, ← normAtPlace_apply_of_isReal, ← normAtPlace_apply_of_isComplex]
      exact ⟨fun h w => w.isReal_or_isComplex.elim (h.1 w) (h.2 w), fun h => by simp [h]⟩
    ext z
    simp only [mem_smul, mem_ofPred, mem, map_mul, inv]
    simp [mem_integral, h, inv, inv_mul_lt_one₀ (pos _)]
  have := char_mul x {z | arch z ∈ convexBodyLT K 1 ∧ z ∈ integral K}
  rw [e, volume_cylinder (m _), volume_cylinder (m _), ← mul_div_assoc, div_left_inj' (covol_pos K).ne'] at this
  simp only [Measure.real, convexBodyLT_volume] at this
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 (convexBodyLTFactor_ne_zero K))
  generalize convexBodyLTFactor K = c at this
  simpa [inorm_eq, h, mixedEmbedding.norm_apply, mul_comm] using this.symm

private theorem char_prime (v : Place K) : distribHaarChar (Adele K) (primeIdele v) = (pnorm v : ℝ)⁻¹ := by
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have mem (z) : z ∈ primeIdele v • cube K 1 ↔ z ∈ cube K 1 ∧ ‖ev v z‖ < 1 := by
    have a : arch (primeIdele v)⁻¹.1 = 1 := arch_eq_one_iff.2 (by simp)
    have b : ‖ev v ((primeIdele v)⁻¹.1 * z)‖ ≤ 1 ↔ ‖ev v z‖ < 1 := by
      rw [map_mul, ev_inv, norm_mul, norm_inv, inv_mul_le_one₀ (norm_ev_pos ..), norm_ev_primeIdele, norm_lt_one_iff]
    have c (v') (n : v' ≠ v) : ev v' ((primeIdele v)⁻¹.1 * z) = ev v' z := by simp [ev_primeIdele_ne n]
    simp only [mem_smul, cube, mem_ofPred, arch.map_mul, a, one_mul, mem_integral]
    refine ⟨fun h => ⟨⟨h.1, fun v' => ?_⟩, b.1 (h.2 v)⟩, fun h => ⟨h.1.1, fun v' => ?_⟩⟩ <;> rcases eq_or_ne v' v with rfl | n
    exacts [(b.1 (h.2 _)).le, c v' n ▸ h.2 v', b.2 h.2, (c v' n).symm ▸ h.1.2 v']
  let S (q : 𝓞 K ⧸ v.asIdeal) := (· + -withArch 0 (algebraMap K _ q.out)) ⁻¹' (primeIdele v • cube K 1)
  have memS (q z) : z ∈ S q ↔ z ∈ cube K 1 ∧ ‖ev v z - algebraMap K _ q.out‖ < 1 := by
    have : -withArch 0 (algebraMap K _ q.out) ∈ integral K := neg_mem (algebraMap_mem_integral q.out)
    simp only [S, mem_preimage, mem]
    simp [cube, add_mem_cancel_right this, sub_eq_add_neg]
  have near (a b : 𝓞 K) : ‖algebraMap K (v.adicCompletion K) a - algebraMap K _ b‖ < 1 ↔
      Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk _ b := by simpa [Ideal.Quotient.eq] using norm_int_lt_iff v (a - b)
  have union : ⋃ q, S q = cube K 1 := by
    refine subset_antisymm (iUnion_subset fun q z m => ((memS q z).1 m).1) fun z m => ?_
    obtain ⟨a, h⟩ := exists_int_near v (m.2 v) one_pos
    exact mem_iUnion.2 ⟨Ideal.Quotient.mk _ a, (memS ..).2 ⟨m, norm_sub_lt h ((near ..).2 (Ideal.Quotient.mk_out _))⟩⟩
  have sum := measureReal_iUnion_fintype (μ := volume) (f := S) (fun p q n => disjoint_left.2 fun z a b => n (by
    rw [memS, norm_sub_rev] at a b
    simpa using (near ..).1 (norm_sub_lt a.2 b.2))) (fun q => measurable_add_const _ (isCompact_cube.smul _).measurableSet)
    fun q => measure_ne_top_of_subset (union ▸ subset_iUnion S q) isCompact_cube.measure_ne_top
  have each (q) : volume.real (S q) = volume.real (primeIdele v • cube K 1) := congrArg ENNReal.toReal (measure_preimage_add_right ..)
  simp only [union, each, char_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.card_eq_fintype_card] at sum
  rw [pnorm, Ideal.absNorm_eq_natCard]
  exact eq_inv_of_mul_eq_one_right ((mul_eq_right₀ (volume_cube_pos K one_pos).ne').1 sum.symm)

theorem volume_smul (x : Idele K) (s : Set (Adele K)) : volume (x • s) = .ofReal (inorm x) * volume s := by
  have : distribHaarChar (Adele K) x = inorm x := by
    induction x using Idele.induction with
    | unit x h => exact char_unit x h
    | step x v n h => simp [h, map_zpow, char_prime]
  rw [← distribHaarChar_mul, ← this, ENNReal.ofReal_coe_nnreal]

theorem exists_algebraMap_mem {s : Set (Adele K)} (m : MeasurableSet s) (h : 1 < volume s) : ∃ a : Kˣ, algebraMap K _ a ∈ s - s := by
  let L := AdeleRing.principalSubgroup (𝓞 K) K
  have := countable K
  have : Countable L := (countable_range (algebraMap K (Adele K))).to_subtype
  have fund : IsAddFundamentalDomain L (domain K) volume := .mk' measurableSet_domain.nullMeasurableSet fun z => by
    obtain ⟨a, p, u⟩ := existsUnique_add_mem_domain z
    simp only [add_comm z] at p u
    exact ⟨⟨_, a, rfl⟩, p, by rintro ⟨_, b, rfl⟩ q; obtain rfl := u b q; rfl⟩
  obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, n, k⟩ := exists_pair_mem_lattice_not_disjoint_vadd fund m.nullMeasurableSet (by simpa)
  obtain ⟨_, ⟨y, p, rfl⟩, z, q, e : algebraMap K _ b + z = algebraMap K _ a + y⟩ := not_disjoint_iff.1 k
  exact ⟨.mk0 (a - b) (sub_ne_zero.2 (by rintro rfl; exact n rfl)), z, q, y, p, by simp; linear_combination e⟩

variable (K) in
theorem exists_compact : ∃ C : Set (Idele K), IsCompact C ∧ ∀ x, inorm x = 1 → ∃ a : Kˣ, x * diag a ∈ C := by
  obtain ⟨r, p, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and (((tendsto_pow_atTop (finrank_pos (R := ℚ) (M := K)).ne').atTop_mul_const
    (volume_cube_pos K one_pos)).eventually_gt_atTop 1)).exists
  rw [← volume_cube p, Measure.real, ← ENNReal.ofReal_lt_iff_lt_toReal zero_le_one isCompact_cube.measure_ne_top] at h
  let X := cube K (r + r)
  have c : IsCompact X := isCompact_cube
  have key (x : Idele K) (one : inorm x = 1) : ∃ a : Kˣ, (x * diag a).1 ∈ X := by
    obtain ⟨a, _, ⟨y, p, rfl⟩, _, ⟨z, q, rfl⟩, e⟩ := exists_algebraMap_mem (s := x⁻¹ • cube K r) (isCompact_cube.smul _).measurableSet
      (by simpa [volume_smul, one] using h)
    exact ⟨a, by simpa [← e, mul_sub, Units.smul_def] using sub_mem_cube p q⟩
  have f := (finite_of_isCompact (c.mul c)).image fun a => algebraMap K (Adele K) a⁻¹
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod ((c.mul f.isCompact).image MulOpposite.continuous_op)),
    fun x one => ?_⟩
  obtain ⟨a, p⟩ := key x one
  obtain ⟨b, q⟩ := key x⁻¹ (by simpa)
  refine ⟨a, p, _, ⟨_, q, _, ⟨(a * b).1, ⟨_, p, _, q, ?_⟩, rfl⟩, rfl⟩, congrArg MulOpposite.op ?_⟩
  · exact congrArg Units.val (show x * diag a * (x⁻¹ * diag b) = diag (a * b) by rw [mul_mul_mul_comm]; simp)
  · dsimp only; rw [← Units.val_inv_eq_inv_val]
    exact congrArg Units.val (show x⁻¹ * diag b * diag (a * b)⁻¹ = (x * diag a)⁻¹ by rw [mul_inv x]; simp [mul_assoc])

theorem isCompact_ker : IsCompact {c : Class K | pos c = 0} := by
  obtain ⟨C, c, h⟩ := exists_compact K
  refine (c.image QuotientGroup.continuous_mk).of_isClosed_subset (isClosed_eq continuous_pos continuous_const)
    (QuotientGroup.forall_mk.2 fun x (e : pos _ = 0) => ?_)
  obtain ⟨a, m⟩ := h x (by simp [inorm_eq_exp, e])
  exact ⟨_, m, QuotientGroup.mk_mul_of_mem _ ⟨a, rfl⟩⟩

end GaussianFoundations.Ideles
end
end

-- Ideles/SiteEquidistribution.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Set Module MeasureTheory
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] {C U : Set (Adele K)} {t : ℝ}

def site (x : Idele K) (z : Adele K) (a : K) : Adele K := z + x.1 * algebraMap K _ a

@[simp] theorem site_zero (x : Idele K) (z) : site x z 0 = z := by simp [site]
@[simp] theorem site_site (x : Idele K) (z a b) : site x (site x z a) b = site x z (a + b) := by simp [site, mul_add, add_assoc]
theorem site_sub (x : Idele K) (z a b) : site x z a - site x z b = x.1 * algebraMap K _ (a - b) := by simp [site, mul_sub]
theorem site_mul_diag (x : Idele K) (b : Kˣ) (z a) : site (x * diag b) z a = site x z (b * a) := by simp [site, mul_assoc]
theorem continuous_site (x : Idele K) (a) : Continuous (site x · a) := continuous_add_const _
theorem measurePreserving_site (x : Idele K) (a) : MeasurePreserving (site x · a) := measurePreserving_add_right ..

theorem finite_sites (h : IsCompact C) (x z) : (site x z ⁻¹' C).Finite :=
  finite_of_isCompact (((Homeomorph.smul x).trans (.addLeft z)).isCompact_preimage.2 h)

variable (K) in
def fine : Filter (Idele K) := comap inorm (𝓝 0)

theorem tendsto_inorm : Tendsto inorm (fine K) (𝓝 0) := tendsto_comap

theorem eventually_fine {P : Idele K → Prop} : (∀ᶠ x in fine K, P x) ↔ ∃ δ > 0, ∀ x, inorm x ≤ δ → P x := by
  simp [fine, (Metric.nhds_basis_closedBall.comap _).eventually_iff, abs_of_pos (inorm_pos _)]

def shrink (x : Idele K) (i : ℕ) : Idele K := x * realIdele K (Real.log i)

theorem inorm_shrink (x : Idele K) {i : ℕ} (h : i ≠ 0) : inorm (shrink x i) = inorm x / i := by
  rw [shrink, map_mul, inorm_realIdele, Real.exp_neg, Real.exp_log (by positivity)]; rfl

theorem shrink_mul (x u : Idele K) (i) : shrink (x * u) i = shrink x i * u := mul_right_comm ..
theorem mul_shrink (u x : Idele K) (i) : shrink (u * x) i = u * shrink x i := mul_assoc ..

theorem tendsto_shrink (x : Idele K) : Tendsto (shrink x) atTop (fine K) :=
  tendsto_comap_iff.2 ((tendsto_const_div_atTop_nhds_zero_nat (inorm x)).congr' ((eventually_ne_atTop 0).mono fun _ h => (inorm_shrink x h).symm))

variable (K) in
theorem exists_reduced : ∃ A ≥ 1, ∀ x, ∀ r ≥ 0, A * inorm x ≤ r ^ finrank ℚ K → ∃ a : Kˣ, (x * diag a).1 ∈ cube K r := by
  have p := volume_cube_pos K one_pos
  refine ⟨2 ^ finrank ℚ K / volume.real (cube K 1) + 1, le_add_of_nonneg_left (by positivity), fun x r q h => ?_⟩
  obtain ⟨a, _, ⟨y, p, rfl⟩, _, ⟨z, q, rfl⟩, e⟩ := exists_algebraMap_mem (s := x⁻¹ • cube K (r / 2)) (isCompact_cube.smul _).measurableSet (by
    rw [volume_smul, ← ofReal_measureReal isCompact_cube.measure_ne_top, ← ENNReal.ofReal_mul (inorm_pos _).le, ENNReal.one_lt_ofReal,
      volume_cube (by positivity), map_inv, div_pow]
    have := inorm_pos x
    grw [← h]
    field_simp
    linarith)
  exact ⟨a, by simpa [← e, mul_sub, Units.smul_def] using sub_mem_cube p q⟩

theorem exists_round {V : Set (Adele K)} (h : V ∈ 𝓝 0) : ∀ᶠ x in fine K, ∀ z, ∃ g : Adele K → K,
    (∀ u, u - site x z (g u) ∈ V) ∧ ∀ A : Set K, A.Finite → volume (g ⁻¹' A) = .ofReal (inorm x * A.ncard) := by
  obtain ⟨N, n, sub⟩ := exists_small_subset h
  obtain ⟨r, p, dom⟩ := exists_domain_subset K
  obtain ⟨A, -, red⟩ := exists_reduced K
  obtain ⟨ε, q, l⟩ := exists_pos_mul_lt (show 0 < (N : ℝ)⁻¹ by positivity) (‖arch (N : Adele K)‖ * r)
  filter_upwards [(tendsto_inorm.const_mul A).eventually_le_const (show A * 0 < ε ^ finrank ℚ K by simp [q])] with x h z
  obtain ⟨b, tiny⟩ : ∃ b : Kˣ, (x * diag b) • domain K ⊆ V := by
    obtain ⟨a, m⟩ := red x ε q.le h
    refine ⟨a * .mk0 (N : K) (mod_cast n), image_subset_iff.2 fun d k => sub (small_mono dvd_rfl l.le ?_)⟩
    convert mul_mem_small (mul_mem_small (z := (N : Adele K)) (N := N) ⟨le_rfl, by simp [mem_multiples]⟩ (dom k)) m using 1
    simp [Units.smul_def]; ring
  have : ∀ u : Adele K, ∃! a : K, u - site x z a ∈ (x * diag b) • domain K := fun u => by
    refine (Equiv.existsUnique_congr (Units.mulLeft (-b)) fun a => ?_).1 (existsUnique_add_mem_domain ((x * diag b)⁻¹.1 * (u - z)))
    rw [← smul_mem_smul_set_iff (a := x * diag b), Units.smul_def (α := Adele K), smul_eq_mul, mul_add, Units.mul_inv_cancel_left]
    simp [site, mul_assoc, ← sub_sub]
  choose g m uniq using this
  refine ⟨g, fun u => tiny (m u), fun A f => ?_⟩
  have fibre (a) : g ⁻¹' {a} = (· + -site x z a) ⁻¹' ((x * diag b) • domain K) := by
    simp only [← sub_eq_add_neg]
    exact Set.ext fun u => ⟨by rintro rfl; exact m u, fun k => (uniq u a k).symm⟩
  lift A to Finset K using f
  rw [← sum_measure_preimage_singleton A fun a _ => fibre a ▸ measurable_add_const _ (measurableSet_domain.const_smul _)]
  simp only [fibre, measure_preimage_add_right, volume_smul]
  simp [ENNReal.ofReal_mul (inorm_pos x).le, mul_comm]

theorem sites_lt (c : IsCompact C) (h : volume.real C < t) : ∀ᶠ x in fine K, ∀ z, inorm x * (site x z ⁻¹' C).ncard < t := by
  obtain ⟨O, sub, o, l⟩ := C.exists_isOpen_lt_of_lt (μ := volume) _ ((ENNReal.lt_ofReal_iff_toReal_lt c.measure_ne_top).2 h)
  obtain ⟨V, m, k⟩ := compact_open_separated_add_right c o sub
  filter_upwards [exists_round m] with x h z
  obtain ⟨g, near, vol⟩ := h z
  refine (ENNReal.ofReal_lt_ofReal_iff'.1 (lt_of_le_of_lt ?_ l)).1
  rw [← vol _ (finite_sites c x z)]
  exact measure_mono fun u m => k ⟨_, m, _, near u, add_sub_cancel ..⟩

theorem lt_sites (c : IsCompact C) (s : U ⊆ C) (h : t < volume.real (interior U)) :
    ∀ᶠ x in fine K, ∀ z, t < inorm x * (site x z ⁻¹' U).ncard := by
  rcases lt_or_ge t 0 with p | p
  · exact .of_forall fun x z => p.trans_le (mul_nonneg (inorm_pos x).le (Nat.cast_nonneg _))
  obtain ⟨D, sub, d, l⟩ := isOpen_interior.exists_lt_isCompact (μ := volume)
    ((ENNReal.ofReal_lt_iff_lt_toReal p (measure_ne_top_of_subset (interior_subset.trans s) c.measure_ne_top)).2 h)
  obtain ⟨V, m, k⟩ := compact_open_separated_add_right d isOpen_interior sub
  filter_upwards [exists_round (neg_mem_nhds_zero _ m)] with x h z
  obtain ⟨g, near, vol⟩ := h z
  refine (ENNReal.ofReal_lt_ofReal_iff'.1 (l.trans_le ?_)).1
  rw [← vol _ ((finite_sites c x z).subset (preimage_mono s))]
  exact measure_mono fun u m => interior_subset (s := U) (k ⟨_, m, _, near u, by simp⟩)

theorem sites_near (c : IsCompact C) (s : U ⊆ C) (null : volume (frontier U) = 0) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ x in fine K, ∀ z, |inorm x * (site x z ⁻¹' U).ncard - volume.real U| < ε := by
  filter_upwards [sites_lt (t := volume.real U + ε) (c.closure_of_subset s) (by simpa [Measure.real, measure_closure_of_null_frontier null]),
    lt_sites (t := volume.real U - ε) c s (by simpa [Measure.real, measure_interior_of_null_frontier null])] with x a b z
  have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (ncard_le_ncard (preimage_mono subset_closure)
    (finite_sites (c.closure_of_subset s) x z))) (inorm_pos x).le
  exact abs_lt.2 ⟨by linarith [b z], by linarith [a z]⟩

theorem tendsto_sites (c : IsCompact C) (s : U ⊆ C) (null : volume (frontier U) = 0) {ι : Type*} {l : Filter ι} {x : ι → Idele K}
    (h : Tendsto x l (fine K)) (z : ι → Adele K) : Tendsto (fun i => inorm (x i) * (site (x i) (z i) ⁻¹' U).ncard) l (𝓝 (volume.real U)) :=
  Metric.tendsto_nhds.2 fun _ p => (h.eventually (sites_near c s null p)).mono fun i k => k (z i)

end GaussianFoundations.Ideles
end
end

-- Ideles/TestFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Set Module MeasureTheory Asymptotics
open mixedEmbedding hiding norm_smul
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α β : Type*} {N M : ℕ} {y y₁ : Adele K → α} {y' : Adele K → β} {δ : ℝ}

def jumps (N : ℕ) (y : Adele K → α) (δ : ℝ) : Set (Adele K) := {z ∈ cube K 1 | ∃ z' ∈ cube K 1, z' - z ∈ small K N δ ∧ y z' ≠ y z}

def edge (N : ℕ) (y : Adele K → α) (δ : ℝ) : Set (Adele K) := {z ∈ cube K 1 | ∃ z', z' - z ∈ small K N δ ∧ ¬(z' ∈ cube K 1 ∧ y z' = y z)}

structure IsTest (N : ℕ) (y : Adele K → α) : Prop where
  ne_zero : N ≠ 0
  level : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, z' - z ∈ small K N 0 → y z' = y z
  finite : (y '' cube K 1).Finite
  measurableSet_eq : ∀ t, MeasurableSet {z ∈ cube K 1 | y z = t}
  isBigO : (fun δ => volume.real (jumps N y δ)) =O[𝓝[>] 0] id

theorem measurableSet_cube {r : ℝ} : MeasurableSet (cube K r) := isCompact_cube.measurableSet

theorem volume_sep_ne_top (P : Adele K → Prop) : volume {z ∈ cube K 1 | P z} ≠ ⊤ :=
  measure_ne_top_of_subset (sep_subset ..) isCompact_cube.measure_ne_top

private theorem isBigO_volume_of_eventually_le {s : ℝ → Set (Adele K)} {f : ℝ → ℝ} (o : f =O[𝓝[>] 0] id) (h : ∀ᶠ δ in 𝓝[>] 0, volume.real (s δ) ≤ f δ) :
    (fun δ => volume.real (s δ)) =O[𝓝[>] 0] id :=
  (IsBigO.of_norm_eventuallyLE (h.mono fun δ l => by simpa [abs_of_nonneg] using l)).trans o

private theorem shell (c : mixedSpace K) {ρ : ℝ} (p : 0 < ρ) {s : ℝ → Set (Adele K)}
    (h : ∀ δ, ∀ z ∈ s δ, z ∈ integral K ∧ ∃ z', ‖arch (z' - z)‖ ≤ δ ∧ ¬(‖arch z' - c‖ ≤ ρ ↔ ‖arch z - c‖ ≤ ρ)) :
    (fun δ => volume.real (s δ)) =O[𝓝[>] 0] id := by
  let f (δ : ℝ) := ((ρ + δ) ^ finrank ℚ K - (ρ - δ) ^ finrank ℚ K) * volume.real (cube K 1)
  have : DifferentiableAt ℝ f 0 := by fun_prop
  refine isBigO_volume_of_eventually_le (f := f) (by simpa [f] using! this.isBigO_sub.mono nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT p] with δ ⟨a, b⟩
  dsimp only [f]
  rw [sub_mul, ← volume_cube (by linarith), ← volume_cube (by linarith),
    ← measureReal_sdiff (cube_mono (by linarith)) measurableSet_cube isCompact_cube.measure_ne_top]
  refine ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset isCompact_cube.measure_ne_top)
    ((measure_mono fun z m => ?_).trans_eq (measure_preimage_add_right _ (-withArch c 0) _))
  obtain ⟨i, z', l, n⟩ := h δ z m
  have := abs_le.1 ((abs_norm_sub_norm_le (arch z' - c) (arch z - c)).trans (by simpa using l))
  have e : arch (z + -withArch c 0) = arch z - c := by simp [sub_eq_add_neg]
  refine ⟨⟨?_, by simpa [mem_integral] using i⟩, fun k => ?_⟩
  · rw [e]; by_contra! k; exact n (iff_of_false (by linarith) (by linarith))
  · have k := k.1; rw [e] at k; exact n (iff_of_true (by linarith) (by linarith))

namespace IsTest

theorem measurableSet (h : IsTest N y) (P : α → Prop) : MeasurableSet {z ∈ cube K 1 | P (y z)} := by
  convert (h.finite.sep P).measurableSet_biUnion (fun t _ => h.measurableSet_eq t) using 1
  apply Subset.antisymm
  · intro z m
    apply mem_iUnion₂.mpr
    exact ⟨y z, ⟨⟨z, m.1, rfl⟩, m.2⟩, m.1, rfl⟩
  · apply iUnion₂_subset
    exact fun t p z m => ⟨m.1, m.2 ▸ p.2⟩

theorem of_dependsOn (h : IsTest N y) (n : M ≠ 0) (d : N ∣ M) (k : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, y z' = y z → y' z' = y' z) :
    IsTest M y' := by
  have e (z) (m : z ∈ cube K 1) : y' (invFunOn y (cube K 1) (y z)) = y' z := k _ m _ (invFunOn_apply_mem m) (invFunOn_apply_eq m)
  refine ⟨n, fun z a z' b m => k z a z' b (h.level z a z' b (small_mono d le_rfl m)), ?_, fun t => ?_, isBigO_volume_of_eventually_le h.isBigO <| .of_forall fun δ =>
    measureReal_mono (fun z ⟨a, z', b, m, n⟩ => ⟨a, z', b, small_mono d le_rfl m, mt (k z a z' b) n⟩) (volume_sep_ne_top _)⟩
  · rw [← image_congr e, ← image_image (fun t => y' (invFunOn y (cube K 1) t))]; exact h.finite.image _
  · convert h.measurableSet fun s => y' (invFunOn y (cube K 1) s) = t using 1
    exact sep_ext_iff.2 fun z m => by rw [e z m]

theorem mono (h : IsTest N y) (n : M ≠ 0) (d : N ∣ M) : IsTest M y := h.of_dependsOn n d fun _ _ _ _ => id
theorem comp (h : IsTest N y) (f : α → β) : IsTest N fun z => f (y z) := h.of_dependsOn h.ne_zero dvd_rfl fun _ _ _ _ => congrArg f

theorem congr (h : IsTest N y) (e : EqOn y y₁ (cube K 1)) : IsTest N y₁ :=
  h.of_dependsOn h.ne_zero dvd_rfl fun _ a _ b k => by rwa [← e a, ← e b]

theorem pi {ι : Type*} [Finite ι] {α : ι → Type*} {y : ∀ i, Adele K → α i} (n : N ≠ 0) (h : ∀ i, IsTest N (y i)) :
    IsTest N fun z i => y i z := by
  have := Fintype.ofFinite ι
  refine ⟨n, fun z a z' b m => funext fun i => (h i).level z a z' b m,
    (Finite.pi' fun i => (h i).finite).subset (image_subset_iff.2 fun z m i => ⟨z, m, rfl⟩), fun t => ?_,
    isBigO_volume_of_eventually_le (.fun_sum (s := .univ) fun i _ => (h i).isBigO) (.of_forall fun δ => le_trans (measureReal_mono ?_
      (measure_ne_top_of_subset (iUnion_subset fun _ => sep_subset _ _) isCompact_cube.measure_ne_top))
      (measureReal_iUnion_fintype_le fun i => jumps N (y i) δ))⟩
  · convert (measurableSet_cube (r := 1)).inter (.iInter fun i => (h i).measurableSet_eq (t i)) using 1
    ext z; simp +contextual [funext_iff]
  · rintro z ⟨a, z', b, m, n⟩
    obtain ⟨i, n⟩ := ne_iff.1 n
    exact mem_iUnion.2 ⟨i, a, z', b, m, n⟩

theorem prod (h : IsTest N y) (k : IsTest N y') : IsTest N fun z => (y z, y' z) :=
  (pi (y := fun (b : Bool) z => cond b (Sum.inl (y z)) (.inr (y' z))) h.ne_zero (Bool.rec (k.comp _) (h.comp _))).of_dependsOn
    h.ne_zero dvd_rfl fun _ _ _ _ e => Prod.ext (Sum.inl.inj (congrFun e true)) (Sum.inr.inj (congrFun e false))

theorem of_finite (n : N ≠ 0) (h : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, z' - z ∈ multiples K N → y z' = y z) : IsTest N y := by
  have := isCompact_iff_compactSpace.1 (isCompact_cube (K := K) (r := 1))
  have c : IsLocallyConstant fun z : cube K 1 => y z := (IsLocallyConstant.iff_exists_open _).2 fun z =>
    ⟨(fun z' : cube K 1 => z'.1 - z) ⁻¹' multiples K N, (isOpen_multiples n).preimage (by fun_prop), by simp, fun z' => h z z.2 z' z'.2⟩
  refine ⟨n, fun z a z' b m => h z a z' b m.2, image_eq_range .. ▸ c.range_finite, fun t => ?_, isBigO_volume_of_eventually_le (isBigO_zero ..) (.of_forall fun δ => ?_)⟩
  · convert measurableSet_cube.subtype_image (c.isOpen_fiber t).measurableSet using 1
    ext z; simp [and_comm]
  · simp [eq_empty_of_forall_notMem (s := jumps N y δ) fun z ⟨a, z', b, m, n⟩ => n (h z a z' b m.2)]

theorem const (n : N ≠ 0) (t : α) : IsTest N fun _ : Adele K => t := of_finite n (by simp)

theorem ball (n : N ≠ 0) (c : mixedSpace K) {ρ : ℝ} (p : 0 < ρ) : IsTest N fun z : Adele K => ‖arch z - c‖ ≤ ρ where
  ne_zero := n
  level z _ z' _ m := by rw [show arch z' = arch z by simpa [sub_eq_zero] using m.1]
  finite := toFinite _
  measurableSet_eq t := measurableSet_cube.inter <| (measurableSet_setOfPred.1
    (isClosed_le (f := fun z : Adele K => ‖arch z - c‖) (by (have fRule := @continuous_arch; fun_prop)) continuous_const).measurableSet) (measurableSet_singleton t)
  isBigO := shell c p fun _ _ ⟨a, z', _, m, n⟩ => ⟨a.2, z', m.1, mt propext n⟩

private theorem volume_near_integer_le {ψ : Adele K → ℝ} (c : Continuous ψ) {e : mixedSpace K} (h : ∀ z (t : ℝ), ψ (z + withArch (t • e) 0) = ψ z + t)
    {s : ℝ} (p : 0 < s) (q : s ≤ 1) :
    volume.real {z ∈ cube K 1 | ∃ m : ℤ, |ψ z - m| ≤ s / 3} ≤ 2 * volume.real (cube K (1 + ‖e‖)) * s := by
  set S := {z ∈ cube K 1 | ∃ m : ℤ, |ψ z - m| ≤ s / 3}
  have m : MeasurableSet S := measurableSet_cube.inter <| measurableSet_setOfPred.2 <| .exists fun m =>
    measurableSet_setOfPred.1 (isClosed_le (by fun_prop) continuous_const).measurableSet
  let T (k : ℕ) := (· + withArch ((k * s) • e) 0) ⁻¹' S
  have lt {k} (h : k ∈ Finset.range ⌊1 / s⌋₊) : (k + 1) * s ≤ 1 :=
    (le_div_iff₀ p).1 (mod_cast (Nat.le_floor_iff (by positivity)).1 (Finset.mem_range.1 h))
  have sub : ⋃ k ∈ Finset.range ⌊1 / s⌋₊, T k ⊆ cube K (1 + ‖e‖) := iUnion₂_subset fun k l z m => by
    have : ‖(k * s) • e‖ ≤ ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [lt l])
    simpa using sub_mem_cube (z' := withArch ((k * s) • e) 0) (s := ‖e‖) m.1 ⟨by rwa [arch_withArch], by simp [mem_integral]⟩
  have dis (j k : ℕ) (l : j < k) (b : k ∈ Finset.range ⌊1 / s⌋₊) : Disjoint (T j) (T k) := by
    refine disjoint_left.2 fun z ⟨_, m, x⟩ ⟨_, n, y⟩ => ?_
    simp only [h, abs_le] at x y
    have l : (j + 1 : ℝ) ≤ k := mod_cast l
    have b := lt b
    have : (0 : ℝ) ≤ j * s := by positivity
    have a : m < n := by rify; nlinarith
    have b : n < m + 1 := by rify; linarith
    omega
  have le := measureReal_mono (μ := volume) sub isCompact_cube.measure_ne_top
  have each (k) : volume (T k) = volume S := measure_preimage_add_right ..
  rw [measureReal_biUnion_finset (fun j a k b n => n.lt_or_gt.elim (dis j k · b) fun l => (dis k j l a).symm)
    (fun _ _ => measurable_add_const _ m) fun k _ => each k ▸ volume_sep_ne_top _] at le
  simp only [show ∀ k, volume.real (T k) = volume.real S from fun k => congrArg ENNReal.toReal (each k), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at le
  have a := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (1 / s))
  have b : (1 : ℝ) ≤ ⌊1 / s⌋₊ := mod_cast Nat.floor_pos.2 ((one_le_div p).2 q)
  have : 1 ≤ 2 * ⌊1 / s⌋₊ * s := by nlinarith
  grw [← le]; nlinarith [measureReal_nonneg (μ := volume) (s := S)]

theorem floor (n : N ≠ 0) (l : mixedSpace K →L[ℝ] ℝ) {g : Adele K → ℝ}
    (h : ∀ z ∈ integral K, ∀ z' ∈ integral K, z' - z ∈ multiples K N → g z' = g z) : IsTest N fun z => ⌊l (arch z) + g z⌋ := by
  rcases eq_or_ne l 0 with rfl | ne
  · exact of_finite n fun z a z' b m => by simp [h z a.2 z' b.2 m]
  obtain ⟨e, one : l e = 1⟩ := LinearMap.surjective (f := l.toLinearMap) (ContinuousLinearMap.coe_injective.ne ne) 1
  let g' (z) := if z ∈ integral K then g z else 0
  have inv (z z') (m : z' - z ∈ multiples K N) : g' z' = g' z := by
    have : z' ∈ integral K ↔ z ∈ integral K := by simpa using add_mem_cancel_left (y := z) (integral_of_multiple m)
    simp only [g', this]; split_ifs with k
    exacts [h z k z' (this.2 k) m, rfl]
  let ψ (z) := l (arch z) + g' z
  have c : Continuous ψ := (l.continuous.comp continuous_arch).add ((IsLocallyConstant.iff_exists_open g').2 fun z =>
    ⟨(· - z) ⁻¹' multiples K N, (isOpen_multiples n).preimage (by fun_prop), by simp, inv z⟩).continuous
  have lip {z z' δ} (m : z' - z ∈ small K N δ) : |ψ z' - ψ z| ≤ ‖l‖ * δ := by simpa [ψ, inv z z' m.2] using l.le_opNorm_of_le m.1
  refine congr (y := fun z => ⌊ψ z⌋) ⟨n, fun z _ z' _ m => congrArg _ (by simpa [sub_eq_zero] using lip m), ?_,
    fun t => measurableSet_cube.inter (c.measurable.floor (measurableSet_singleton t)), ?_⟩ fun z m => by simp [ψ, g', m.2]
  · rw [← image_image Int.floor]
    exact (Int.floor_mono.map_bddBelow (isCompact_cube.image c).bddBelow).finite_of_bddAbove (Int.floor_mono.map_bddAbove (isCompact_cube.image c).bddAbove)
  have p : 0 < 3 * ‖l‖ := mul_pos three_pos (norm_pos_iff.2 ne)
  refine isBigO_volume_of_eventually_le (((isBigO_refl id _).const_mul_left (3 * ‖l‖)).const_mul_left (2 * volume.real (cube K (1 + ‖e‖)))) ?_
  filter_upwards [Ioc_mem_nhdsGT (one_div_pos.2 p)] with δ ⟨a, b⟩
  refine (measureReal_mono ?_ (volume_sep_ne_top _)).trans (volume_near_integer_le c (e := e) (fun z t => ?_) (mul_pos p a) ((le_div_iff₀' p).1 b))
  · rintro z ⟨a, z', -, m, n⟩
    have := abs_le.1 (lip m)
    rw [id]
    rcases n.lt_or_gt with k | k
    · exact ⟨a, ⌊ψ z⌋, abs_le.2 (by constructor <;> linarith [Int.floor_lt.1 k, Int.floor_le (ψ z)])⟩
    · exact ⟨a, ⌊ψ z'⌋, abs_le.2 (by constructor <;> linarith [Int.floor_lt.1 k, Int.floor_le (ψ z')])⟩
  · simp [ψ, inv z (z + withArch (t • e) 0) (by simp [mem_multiples]), one, add_right_comm]

set_option maxHeartbeats 2400000 in
theorem volume_edge (h : IsTest N y) : ∃ C > 0, ∀ δ > 0, volume.real (edge N y δ) ≤ C * δ := by
  have s := shell (K := K) 0 one_pos (s := edge N fun _ => ()) fun δ z ⟨a, z', m, n⟩ => ⟨a.2, z', m.1, fun k =>
    n ⟨⟨by simpa [a.1] using k, by simpa using add_mem (integral_of_multiple m.2) a.2⟩, rfl⟩⟩
  obtain ⟨C, p, k⟩ := (isBigO_volume_of_eventually_le (s := edge N y) (h.isBigO.add s) (.of_forall fun δ => le_trans (measureReal_mono
    (fun z ⟨a, z', m, n⟩ => (em (z' ∈ cube K 1)).imp (fun b => ⟨a, z', b, m, by tauto⟩) fun b => ⟨a, z', m, by tauto⟩)
    (measure_union_ne_top (volume_sep_ne_top _) (volume_sep_ne_top _))) (measureReal_union_le (jumps N y δ) (edge N (fun _ => ()) δ)))).exists_pos
  obtain ⟨ε, q : 0 < ε, k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 k.bound
  refine ⟨max C (volume.real (cube K 1) / ε), by positivity, fun δ a => ?_⟩
  rcases le_total δ ε with l | l
  · grw [← le_max_left]; simpa [abs_of_nonneg, a.le] using k ⟨a, l⟩
  · grw [← le_max_right, ← l, div_mul_cancel₀ _ q.ne']; exact measureReal_mono (sep_subset ..) isCompact_cube.measure_ne_top

theorem null_frontier (h : IsTest N y) (P : α → Prop) : volume (frontier {z ∈ cube K 1 | P (y z)}) = 0 := by
  have sub (δ) (p : 0 < δ) : frontier {z ∈ cube K 1 | P (y z)} ⊆ edge N y δ := fun z m => by
    have n := (continuous_sub_right z).tendsto' z 0 (sub_self z) (small_mem_nhds h.ne_zero p)
    rw [frontier_eq_closure_inter_closure] at m
    obtain ⟨a, a₁, a₂⟩ := mem_closure_iff_nhds.1 m.1 _ n
    obtain ⟨b, b₁, b₂⟩ := mem_closure_iff_nhds.1 m.2 _ n
    refine ⟨closure_minimal (sep_subset ..) isCompact_cube.isClosed m.1, ?_⟩
    by_cases k : P (y z)
    exacts [⟨b, b₁, fun e => b₂ ⟨e.1, e.2 ▸ k⟩⟩, ⟨a, a₁, fun e => k (e.2 ▸ a₂.2)⟩]
  obtain ⟨C, p, k⟩ := h.volume_edge
  rw [← measureReal_eq_zero_iff (measure_ne_top_of_subset (sub 1 one_pos) (volume_sep_ne_top _))]
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε q => (measureReal_mono (sub _ (div_pos q p)) (volume_sep_ne_top _)).trans
    ((k _ (div_pos q p)).trans_eq (mul_div_cancel₀ _ p.ne'))) measureReal_nonneg

end IsTest

theorem closure_edge (n : N ≠ 0) (p : 0 < δ) : closure (edge N y δ) ⊆ edge N y (δ + δ) := fun z m => by
  have near := (continuous_sub_right z).tendsto' z 0 (sub_self z) (small_mem_nhds n p)
  obtain ⟨a, l : a - z ∈ small K N δ, -, b, k, ne⟩ := mem_closure_iff_nhds.1 m _ near
  refine ⟨closure_minimal (s := edge N y δ) (fun _ h => h.1) (isCompact_cube (r := 1)).isClosed m, ?_⟩
  by_cases e : y a = y z
  exacts [⟨b, by simpa using add_mem_small k l, e ▸ ne⟩, ⟨a, small_mono dvd_rfl (by linarith) l, fun h => e h.2⟩]

end GaussianFoundations.Ideles
end
end

-- Ideles/Metric.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function mixedEmbedding Set Module
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {r s : ℝ} {x y : Idele K} {N : ℕ}

instance : T2Space (Class K) := by
  have : DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 K) K) := by
    refine discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _
      (((continuous_sub_right (1 : Adele K)).comp (Units.continuous_val.comp continuous_subtype_val)).tendsto' 1 0 (sub_self _)
        (cube_mem_nhds one_half_pos))
      ((finite_singleton 1).subset ?_))
    rintro ⟨_, a, rfl⟩ (m : algebraMap K (Adele K) a - 1 ∈ cube K (1 / 2))
    obtain rfl : a = 1 := Units.ext (sub_eq_zero.1 (eq_zero_of_mem_cube (r := 1 / 2) (by simpa using m) one_half_lt_one))
    exact Subtype.ext (map_one diag)
  have : IsClosed (IdeleGroup.principalSubgroup (𝓞 K) K : Set (Idele K)) := Subgroup.isClosed_of_discrete
  infer_instance

def Near (r : ℝ) (x : Idele K) : Prop :=
  ‖arch x.1 - 1‖ ≤ Real.exp r - 1 ∧ ∀ N : ℕ, N ≠ 0 → N * r ≤ 1 → x.1 - 1 ∈ multiples K N

theorem Near.nonneg (h : Near r x) : 0 ≤ r := by simpa using (norm_nonneg _).trans h.1

theorem Near.mono (h : Near r x) (l : r ≤ s) : Near s x := ⟨h.1.trans (by gcongr), fun N n k => h.2 N n (le_trans (by gcongr) k)⟩

theorem Near.mul (p : Near r x) (q : Near s y) : Near (r + s) (x * y) := by
  have e {R : Type} [CommRing R] (a b : R) : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  refine ⟨?_, fun N n l => ?_⟩
  · rw [Units.val_mul, map_mul, Real.exp_add, e, e]
    exact norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le p.1 q.1) p.1) q.1
  · have a := (p.mono (le_add_of_nonneg_right q.nonneg)).2 N n l
    have b := (q.mono (le_add_of_nonneg_left p.nonneg)).2 N n l
    rw [Units.val_mul, e]
    exact add_mem (add_mem (mul_mem_small ⟨le_rfl, a⟩ ⟨le_rfl, integral_of_multiple b⟩).2 a) b

theorem near_atTop (x : Idele K) : ∀ᶠ r in atTop, Near r x := by
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop ‖arch x.1 - 1‖] with r a b
  refine ⟨by linarith [Real.add_one_le_exp r], fun N n l => ?_⟩
  nlinarith [show (1 : ℝ) ≤ N from mod_cast n.bot_lt]

theorem near_nhds (h : 0 < r) : ∀ᶠ x : Idele K in 𝓝 1, Near r x := by
  filter_upwards [((Units.continuous_val (M := Adele K)).sub continuous_const).tendsto' 1 0 (sub_self _)
    (small_mem_nhds ⌊1 / r⌋₊.factorial_ne_zero (sub_pos.2 (Real.one_lt_exp_iff.2 h)))] with x m
  exact ⟨by simpa using m.1, fun N n l => multiples_le (Nat.dvd_factorial n.bot_lt (Nat.le_floor ((le_div_iff₀ h).2 l))) m.2⟩

theorem exists_near_subset {V : Set (Idele K)} (h : V ∈ 𝓝 1) : ∃ r > 0, ∀ x, Near r x → Near r x⁻¹ → x ∈ V := by
  have key {W : Set (Adele K)} (h : W ∈ 𝓝 1) : ∀ᶠ r in 𝓝 0, ∀ x : Idele K, Near r x → x.1 ∈ W := by
    obtain ⟨N, n, sub⟩ := exists_small_subset ((continuous_add_const (1 : Adele K)).tendsto' 0 1 (zero_add _) h)
    filter_upwards [(Continuous.tendsto' (f := fun r => Real.exp r - 1) (by fun_prop) 0 0 (by simp)).eventually_le_const
      (show 0 < (N : ℝ)⁻¹ by positivity), ((continuous_const_mul (N : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const one_pos] with r a b x k
    simpa using sub (a := x.1 - 1) ⟨by simpa using k.1.trans a, k.2 N n b⟩
  rw [Units.isInducing_embedProduct.nhds_eq_comap] at h
  obtain ⟨W, m, sub⟩ := h
  obtain ⟨A, a, B, b, k⟩ := mem_nhds_prod_iff.1 m
  obtain ⟨r, p, a, b⟩ := ((key a).and (key (MulOpposite.continuous_op.tendsto _ b))).exists_gt
  exact ⟨r, p, fun x p q => sub (k ⟨a _ p, b _ q⟩)⟩

theorem near_realIdele (t : ℝ) : Near |t| (realIdele K t) := by
  refine ⟨?_, by simp [mem_multiples]⟩
  have : |-t / finrank ℚ K| ≤ |t| := by
    rw [abs_div, abs_neg, Nat.abs_cast]; exact div_le_self (abs_nonneg _) (mod_cast finrank_pos)
  rw [arch_realIdele, ← map_one (algebraMap ℝ (mixedSpace K)), ← map_sub, norm_le_iff_normAtPlace]
  refine fun w => (normAtPlace_real w _).trans_le (abs_le.2 ⟨?_, ?_⟩)
  · change _ ≤ Real.exp _ - 1
    linarith [Real.add_one_le_exp |t|, Real.add_one_le_exp (-t / finrank ℚ K), (abs_le.1 this).1]
  · exact sub_le_sub_right (Real.exp_le_exp.2 (abs_le.1 this).2) 1

private def gauge (c : Class K) : ℝ := sInf {r | ∃ x : Idele K, ↑x = c ∧ Near r x ∧ Near r x⁻¹}

private theorem gauge_le (p : Near r x) (q : Near r x⁻¹) : gauge (x : Class K) ≤ r :=
  csInf_le ⟨0, fun _ ⟨_, _, h, _⟩ => h.nonneg⟩ ⟨x, rfl, p, q⟩

private theorem of_gauge_lt {c : Class K} (h : gauge c < r) : ∃ x : Idele K, ↑x = c ∧ Near r x ∧ Near r x⁻¹ := by
  obtain ⟨s, k⟩ := ((near_atTop c.out).and (near_atTop c.out⁻¹)).exists
  obtain ⟨s, ⟨x, e, p, q⟩, l⟩ := exists_lt_of_csInf_lt (by exact ⟨s, c.out, c.out_eq, k⟩) h
  exact ⟨x, e, p.mono l.le, q.mono l.le⟩

variable (K) in
def seminorm : GroupSeminorm (Class K) where
  toFun := gauge
  map_one' := le_antisymm (gauge_le (x := 1) (by simp [Near]) (by simp [Near])) (Real.sInf_nonneg fun _ ⟨_, _, h, _⟩ => h.nonneg)
  mul_le' a b := le_add_of_forall_lt fun r p s q => by
    obtain ⟨x, rfl, a, a'⟩ := of_gauge_lt p
    obtain ⟨y, rfl, b, b'⟩ := of_gauge_lt q
    exact gauge_le (a.mul b) (mul_inv x y ▸ a'.mul b')
  inv' c := by
    have (c : Class K) : gauge c⁻¹ ≤ gauge c := le_of_forall_gt_imp_ge_of_dense fun r p => by
      obtain ⟨x, rfl, a, a'⟩ := of_gauge_lt p
      exact gauge_le a' a
    exact (this c).antisymm (by simpa using this c⁻¹)

theorem continuous_seminorm : Continuous (seminorm K) := by
  have : Tendsto (seminorm K) (𝓝 1) (𝓝 0) := by
    rw [← QuotientGroup.mk_one, QuotientGroup.nhds_eq, tendsto_map'_iff, Metric.nhds_basis_closedBall.tendsto_right_iff]
    intro r p
    filter_upwards [near_nhds p, (continuous_inv.tendsto' 1 1 inv_one).eventually (near_nhds (K := K) p)] with x a b
    exact mem_closedBall_zero_iff.2 ((abs_of_nonneg (apply_nonneg (seminorm K) _)).trans_le (gauge_le a b))
  exact continuous_iff_continuousAt.2 fun c => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun a => abs_sub_map_le_div (seminorm K) a c) (this.comp ((continuous_div_right' c).tendsto' c 1 (div_self' c)))

theorem eq_one_of_seminorm {c : Class K} (h : seminorm K c = 0) : c = 1 := by
  by_contra n
  obtain ⟨r, p, k⟩ := exists_near_subset (QuotientGroup.continuous_mk.tendsto 1 (compl_singleton_mem_nhds (Ne.symm n)))
  obtain ⟨x, e, a, b⟩ := of_gauge_lt (h.trans_lt p)
  exact k x a b e

variable (K)

def pre : Flow.Pre (Class K) :=
  ⟨pos, pos_mul, continuous_pos, isCompact_ker, real K, real_add, pos_real, fun _ _ => mul_comm .., continuous_real⟩

def flow : Flow :=
  ((pre K).isNorm_supNorm (seminorm K) (fun _ _ => eq_one_of_seminorm) (fun a b => by rw [mul_comm]) continuous_seminorm).flow

def toFlow : Class K ≃ₜ* flow K := .refl _

instance : IsMulCommutative (flow K) := ⟨⟨mul_comm (G := Class K)⟩⟩

variable {K}

@[simp] theorem pos_toFlow (c : Class K) : (flow K).pos (toFlow K c) = pos c := rfl
@[simp] theorem pos_toFlow_symm (z : flow K) : pos ((toFlow K).symm z) = (flow K).pos z := rfl
@[simp] theorem toFlow_real (t : ℝ) : toFlow K (real K t) = (flow K).real t := rfl
@[simp] theorem toFlow_symm_real (t : ℝ) : (toFlow K).symm ((flow K).real t) = real K t := rfl

def archPart : Idele K →* (mixedSpace K)ˣ := Units.map (arch (K := K)).toMonoidHom

@[simp] theorem archPart_val (x : Idele K) : (archPart x).1 = arch x.1 := rfl

theorem mem_level_of (p : x.1 - 1 ∈ multiples K N) (q : x⁻¹.1 - 1 ∈ multiples K N) : archIdele (archPart x⁻¹) * x ∈ level K N := by
  have a := add_mem (integral_of_multiple p) (one_mem _)
  have b := add_mem (integral_of_multiple q) (one_mem _)
  rw [sub_add_cancel] at a b
  simp only [mem_level, Units.val_mul, map_mul, arch_archIdele, archPart_val, ev_archIdele, one_mul]
  exact ⟨by rw [← map_mul, x.inv_mul, map_one], fun v => ⟨(a v).antisymm ((inv_le_one₀ (norm_ev_pos v x)).1 (by simpa using b v)), by simpa using p v⟩⟩

theorem exists_archIdele (n : N ≠ 0) {c c' : Class K} (h : N * (3 * dist (toFlow K c) (toFlow K c')) ≤ 1) :
    ∃ y : (mixedSpace K)ˣ, ∃ u ∈ level K N, c' = ↑(archIdele y * u) * c ∧
      ‖y.1 - 1‖ ≤ 6 * dist (toFlow K c) (toFlow K c') ∧ ‖y⁻¹.1 - 1‖ ≤ 6 * dist (toFlow K c) (toFlow K c') := by
  rcases eq_or_ne c c' with rfl | ne
  · exact ⟨1, 1, one_mem _, by simp⟩
  have p := dist_pos.2 ((toFlow K).injective.ne ne)
  have a : |pos (c⁻¹ * c')| ≤ dist (toFlow K c) (toFlow K c') := le_max_left ..
  have b : gauge (real K (-pos (c⁻¹ * c')) * (c⁻¹ * c')) ≤ dist (toFlow K c) (toFlow K c') := le_max_right |pos (c⁻¹ * c')| _
  generalize dist (toFlow K c) (toFlow K c') = d at *
  generalize pos (c⁻¹ * c') = t at *
  obtain ⟨x, e, p, q⟩ : ∃ x : Idele K, x * c = c' ∧ Near (3 * d) x ∧ Near (3 * d) x⁻¹ := by
    obtain ⟨x, e, p, q⟩ := of_gauge_lt (r := 2 * d) (b.trans_lt (by linarith))
    refine ⟨realIdele K t * x, by simp [e, real, realIdele_neg], ((near_realIdele t).mul p).mono (by linarith), ?_⟩
    rw [mul_inv, ← realIdele_neg]
    exact ((near_realIdele _).mul q).mono (by linarith [abs_neg t])
  have l : Real.exp (3 * d) - 1 ≤ 6 * d := by
    have := Real.abs_exp_sub_one_le (x := 3 * d)
    rw [abs_of_nonneg p.nonneg] at this
    linarith [(abs_le.1 (this ((le_mul_of_one_le_left p.nonneg (mod_cast n.bot_lt)).trans h))).2]
  exact ⟨archPart x, _, mem_level_of (p.2 N n h) (q.2 N n h), by simp [e], p.1.trans l, q.1.trans l⟩

theorem lipschitz_of_arch (n : N ≠ 0) {d : Class K → Class K → ℝ} {B C δ : ℝ} (pos : 0 < δ) (bound : ∀ c c', d c c' ≤ B)
    (h : ∀ (c) (y : (mixedSpace K)ˣ) (ε : ℝ), ε ≤ δ → ‖y.1 - 1‖ ≤ ε → ‖y⁻¹.1 - 1‖ ≤ ε →
      ∀ u ∈ level K N, d c (↑(archIdele y * u) * c) ≤ C * ε) :
    ∃ L > 0, ∀ c c', d c c' ≤ L * dist (toFlow K c) (toFlow K c') := by
  have p : 0 < min (1 / N / 3 : ℝ) (δ / 6) := by positivity
  refine ⟨max 1 (max (C * 6) (|B| / min (1 / N / 3 : ℝ) (δ / 6))), by positivity, fun c c' => ?_⟩
  grw [← le_max_right 1]
  rcases le_total (dist (toFlow K c) (toFlow K c')) (min (1 / N / 3) (δ / 6)) with l | l
  · rw [le_min_iff, le_div_iff₀' three_pos, le_div_iff₀' (by positivity)] at l
    obtain ⟨y, u, m, e, a, b⟩ := exists_archIdele n l.1
    grw [← le_max_left, mul_assoc, ← h c y _ (by linarith [l.2]) a b u m, ← e]
  · grw [← le_max_right, ← l, div_mul_cancel₀ _ p.ne', bound, ← le_abs_self]

end GaussianFoundations.Ideles
end
end

-- Ideles/Main.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function mixedEmbedding Set MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {N M : ℕ} {Z Z' : Flow}

theorem level_le (h : N ∣ M) : level K M ≤ level K N := fun _ m => ⟨m.1, fun v => ⟨(m.2 v).1, (m.2 v).2.trans (norm_nat_le_of_dvd v h)⟩⟩
theorem U_le (h : N ∣ M) : U K M ≤ U K N := Subgroup.map_mono (level_le h)

theorem sub_one_of_level {u : Idele K} (h : u ∈ level K N) : u.1 - 1 ∈ small K N 0 := by
  rw [mem_level] at h; exact ⟨by simp [h.1], fun v => by simpa using (h.2 v).2⟩

theorem inorm_of_level {u : Idele K} (h : u ∈ level K N) : inorm u = 1 := by simp [inorm_apply, h.1, (h.2 _).1]
theorem pos_of_U {c : Class K} (h : c ∈ U K N) : pos c = 0 := by obtain ⟨u, h, rfl⟩ := h; simp [pos_mk, inorm_of_level h]

theorem isCompact_level : IsCompact (level K N : Set (Idele K)) := by
  have sub {u : Idele K} (h : u ∈ level K N) : u.1 ∈ cube K 1 := ⟨by simp [(mem_level.1 h).1, norm_le_iff_normAtPlace], fun v => (h.2 v).1.le⟩
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (isCompact_cube.prod (isCompact_cube.image MulOpposite.continuous_op))).of_isClosed_subset ?_ fun u h => ⟨sub h, _, sub (inv_mem h), rfl⟩
  change IsClosed {x | x ∈ level K N}
  simp only [mem_level, ofPred_and, ofPred_forall]
  exact (isClosed_eq (by (have hA := @continuous_arch; have hV := @continuous_ev; fun_prop)) continuous_const).inter <| isClosed_iInter fun v =>
    (isClosed_eq (by (have hA := @continuous_arch; have hV := @continuous_ev; fun_prop)) continuous_const).inter (isClosed_le (by (have hA := @continuous_arch; have hV := @continuous_ev; fun_prop)) continuous_const)

theorem isCompact_U : IsCompact (U K N : Set (Class K)) := isCompact_level.image QuotientGroup.continuous_mk

theorem exists_U_subset {V : Set (Class K)} (h : V ∈ 𝓝 1) : ∃ N ≠ 0, (U K N : Set (Class K)) ⊆ V := by
  obtain ⟨r, p, k⟩ := exists_near_subset (QuotientGroup.continuous_mk.tendsto 1 h)
  have near {u} (m : u ∈ level K ⌊1 / r⌋₊.factorial) : Near r u := ⟨by simp [(mem_level.1 m).1, p.le],
    fun N n l => multiples_le (Nat.dvd_factorial n.bot_lt (Nat.le_floor ((le_div_iff₀ p).2 l))) (sub_one_of_level m).2⟩
  exact ⟨⌊1 / r⌋₊.factorial, Nat.factorial_ne_zero _, by rintro _ ⟨u, m, rfl⟩; exact k u (near m) (near (inv_mem m))⟩

theorem exists_U_le_ker (χ : Class K →ₜ* Circle) : ∃ N ≠ 0, ∀ u ∈ U K N, χ u = 1 := by
  obtain ⟨N, n, h⟩ := exists_U_subset ((map_continuous χ).tendsto' 1 1 (map_one χ)
    (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial))
  exact ⟨N, n, fun u m => Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ => by simpa using h (pow_mem m k)⟩

theorem independent {v v' : Place K} (ne : v ≠ v') {m n : ℤ} (h : primeClass v ^ m / primeClass v' ^ n ∈ U K N) : m = 0 ∧ n = 0 := by
  obtain ⟨u, mem, e⟩ := h
  obtain ⟨a, e⟩ := (QuotientGroup.eq (a := u) (b := primeIdele v ^ m / primeIdele v' ^ n)).1 e
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain rfl : a = 1 := Units.ext ((algebraMap K w.Completion).injective (by rw [← inf_diag, ← inf_diag, e]; simp [mem.1]))
  rw [map_one, eq_inv_mul_iff_mul_eq, mul_one] at e
  have key (v : Place K) (k : ℤ) : (pnorm v : ℝ) ^ k = 1 ↔ k = 0 := zpow_eq_one_iff_right₀ (pnorm_pos v).le (one_lt_pnorm' v).ne'
  have one (v) : ‖ev v u.1‖ = 1 := (mem.2 v).1
  rw [e, div_eq_mul_inv] at one
  exact ⟨by simpa [ev_primeIdele_ne ne, key] using one v, by simpa [ev_primeIdele_ne ne.symm, key] using one v'⟩

variable (K) in
def onto : Onto K (flow K) := ⟨toFlow K, (toFlow K).surjective, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem onto_map (c : Class K) : (onto K).map c = toFlow K c := rfl

namespace Onto
variable (f : Onto K Z)

def hom : (flow K).Hom Z := ⟨f.map, f.surjective, f.pos_map, f.map_real⟩

def trans (g : Z.Hom Z') : Onto K Z' := ⟨(g.comp f.hom).1, (g.comp f.hom).surjective, (g.comp f.hom).pos_map, (g.comp f.hom).map_real⟩

@[simp] theorem hom_toFlow (c : Class K) : f.hom (toFlow K c) = f.map c := rfl
@[simp] theorem trans_map (g : Z.Hom Z') (c : Class K) : (f.trans g).map c = g (f.map c) := rfl

include f in
theorem isMulCommutative : IsMulCommutative Z := f.hom.isMulCommutative

theorem lie (n : N ≠ 0) (h : ∀ u ∈ U K N, f.map u = 1) : Z.Lie := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (mixedSpace K)
  let E : Multiplicative (mixedSpace K) →* (mixedSpace K)ˣ :=
    MonoidHom.toHomUnits ⟨⟨fun t => NormedSpace.exp t.toAdd, NormedSpace.exp_zero⟩, fun _ _ => NormedSpace.exp_add⟩
  have c : Continuous fun t => (archIdele (E (.ofAdd t))).1 := continuous_withArch NormedSpace.exp_continuous continuous_const
  refine Flow.lie_of_open (E := mixedSpace K) ⟨fun t => f.map (archIdele (E (.ofAdd t))), by simp, by simp⟩
    ((map_continuous f.map).comp (QuotientGroup.continuous_mk.comp (Units.continuous_iff.2 ⟨c, c.comp continuous_neg⟩))) fun V m => ?_
  have ex := HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := .refl ℝ (mixedSpace K)) (hasStrictFDerivAt_exp_zero (𝕂 := ℝ))
  rw [NormedSpace.exp_zero] at ex
  have o : IsOpenMap fun x : Idele K => f.map x := IsOpenMap.comp (Y := Class K) f.hom.isOpenMap QuotientGroup.isOpenMap_coe
  have near : ∀ᶠ x : Idele K in 𝓝 1, x.1 - 1 ∈ multiples K N :=
    (Units.continuous_val.sub continuous_const).tendsto' 1 0 (sub_self _) ((isOpen_multiples n).mem_nhds (zero_mem _))
  refine (show 𝓝 1 ≤ Filter.map (fun x : Idele K => f.map x) (𝓝 1) by simpa using o.nhds_le 1) (mem_map.2 ?_)
  filter_upwards [near, (continuous_inv.tendsto' 1 1 inv_one).eventually near,
    (continuous_arch.comp Units.continuous_val).tendsto' (1 : Idele K) 1 (map_one arch) (ex.ge (image_mem_map (mem_map.1 m)))]
  rintro x a b ⟨t, mem, e⟩
  have := h _ ⟨_, mem_level_of a b, rfl⟩
  simp only [map_mul, map_inv, inv_mul_eq_one, ← show E (.ofAdd t) = archPart x from Units.ext e] at this
  exact mem_of_eq_of_mem (s := V) this.symm mem

theorem exists_level (h : Z.Lie) : ∃ N ≠ 0, ∀ u ∈ U K N, f.map u = 1 := by
  obtain ⟨V, m, k⟩ := h
  obtain ⟨N, n, h⟩ := exists_U_subset ((map_continuous f.map).tendsto' 1 1 (map_one _) m)
  exact ⟨N, n, fun u m => (k ((U K N).map f.map.toMonoidHom) (image_subset_iff.2 h)).le ⟨u, m, rfl⟩⟩

theorem independent (ker : ∀ c, f.map c = 1 → c ∈ U K N) {v v' : Place K} (ne : v ≠ v') {m n : ℤ}
    (h : f.map (primeClass v) ^ m = f.map (primeClass v') ^ n) : m = 0 ∧ n = 0 := Ideles.independent ne (ker _ (by simp [h]))

theorem exists_factor {G : Type*} [Group G] [TopologicalSpace G] (χ : Class K →ₜ* G) (h : ∀ c, f.map c = 1 → χ c = 1) :
    ∃ ψ : Z →ₜ* G, ∀ c, ψ (f.map c) = χ c := by
  let ψ := f.map.toMonoidHom.liftOfSurjective f.surjective ⟨χ.toMonoidHom, h⟩
  have e (c) : ψ (f.map c) = χ c := f.map.toMonoidHom.liftOfRightInverse_comp_apply ..
  exact ⟨⟨ψ, f.hom.isOpenQuotientMap.continuous_comp_iff.1 ((map_continuous χ).congr fun c => (e c).symm)⟩, e⟩

end Onto

section
variable (S : Subgroup (Class K)) (closed : IsClosed (S : Set (Class K))) (zero : ∀ c ∈ S, pos c = 0)

def inFlow : Subgroup (flow K) := S

def quotient : Flow := (flow K).quotient (inFlow S) closed zero

def toQuotient : Onto K (quotient S closed zero) := (onto K).trans ((flow K).toQuotient (inFlow S) closed zero)

instance : IsMulCommutative (quotient S closed zero) := (toQuotient S closed zero).isMulCommutative

variable {S closed zero}

@[simp] theorem toQuotient_eq_one {c : Class K} : (toQuotient S closed zero).map c = 1 ↔ c ∈ S :=
  Flow.toQuotient_eq_one (S := inFlow S) (z := toFlow K c)

theorem lie_quotient (n : N ≠ 0) (h : U K N ≤ S) : (quotient S closed zero).Lie :=
  (toQuotient S closed zero).lie n fun _ m => toQuotient_eq_one.2 (h m)

theorem dist_toQuotient_le (c c' : Class K) :
    dist ((toQuotient S closed zero).map c) ((toQuotient S closed zero).map c') ≤ dist (toFlow K c) (toFlow K c') :=
  Flow.dist_toQuotient_le (S := inFlow S) (toFlow K c) (toFlow K c')

theorem exists_lift (c : Class K) (z : quotient S closed zero) :
    ∃ c', (toQuotient S closed zero).map c' = z ∧ dist (toFlow K c) (toFlow K c') = dist ((toQuotient S closed zero).map c) z :=
  Flow.exists_lift (S := inFlow S) (toFlow K c) z

end

theorem exists_finset {ι : Type*} (S : ι → Subgroup (flow K)) (closed : ∀ i, IsClosed (S i : Set (flow K)))
    (h : ∀ u, (flow K).pos u = 0 → (∀ i, u ∈ S i) → u = 1) (n : N ≠ 0) :
    ∃ T : Finset ι, ∀ c, pos c = 0 → (∀ i ∈ T, toFlow K c ∈ S i) → c ∈ U K N := by
  obtain ⟨T, k⟩ := (lie_quotient n le_rfl).exists_finset (toQuotient (U K N) isCompact_U.isClosed fun _ => pos_of_U).hom S closed
    fun u p m => by rw [h u p m, map_one]
  exact ⟨T, fun c p m => by simpa using k (toFlow K c) p m⟩

private theorem volume_spec : (volume : Measure (Class K)).IsHaarMeasure ∧ MeasurePreserving (pos (K := K)) :=
  have h : ∃ μ : Measure (flow K), μ.IsHaarMeasure ∧ MeasurePreserving (flow K).pos μ := ⟨volume, inferInstance, (flow K).measurePreserving_pos⟩
  Classical.epsilon_spec (p := fun μ : Measure (Class K) => μ.IsHaarMeasure ∧ MeasurePreserving pos μ volume) h

theorem measurePreserving_toFlow : MeasurePreserving (toFlow K) :=
  ⟨measurable_id, Measure.map_id.trans (@Flow.eq_volume (flow K) _ (volume_spec (K := K)).1.toIsMulLeftInvariant volume_spec.2)⟩

instance instFacts : Facts K where
  t2 := inferInstance
  locallyCompact := (inferInstance : LocallyCompactSpace (flow K))
  secondCountable := (inferInstance : SecondCountableTopology (flow K))
  haar := volume_spec.1
  isCompact_preimage_pos := (flow K).isCompact_preimage_pos
  measurePreserving_pos := volume_spec.2
  measurePreserving f := f.hom.measurePreserving.comp measurePreserving_toFlow
  exists_U_subset := exists_U_subset
  exists_U_le_ker := exists_U_le_ker

end GaussianFoundations.Ideles
end
end

-- Ideles/Boxes.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Set Module MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α : Type*} {N : ℕ} {y : Adele K → α} {x u : Idele K} {z z' : Adele K} {a b : K} {δ ε : ℝ}

def box (x : Idele K) (z : Adele K) : Finset K := (finite_sites (isCompact_cube (r := 1)) x z).toFinset

theorem mem_box : a ∈ box x z ↔ site x z a ∈ cube K 1 := Finite.mem_toFinset _
@[simp] theorem zero_mem_box : 0 ∈ box x z ↔ z ∈ cube K 1 := by simp [mem_box]

theorem mem_box_site : b ∈ box x (site x z a) ↔ a + b ∈ box x z := by simp [mem_box]

theorem card_box_site : (box x (site x z a)).card = (box x z).card := Finset.card_equiv (.addLeft a) fun _ => mem_box_site

theorem mem_box_diag {b : Kˣ} : a ∈ box (x * diag b) z ↔ b * a ∈ box x z := by simp [mem_box, site_mul_diag]

theorem sub_mem_of_box (p : a ∈ box x z) (q : b ∈ box x z) : x.1 * algebraMap K _ (a - b) ∈ cube K 2 := by
  rw [← site_sub x z, ← one_add_one_eq_two]; exact sub_mem_cube (mem_box.1 p) (mem_box.1 q)

theorem mem_cube_of_small {r : ℝ} (h : z' - z ∈ small K N 0) (m : z ∈ cube K r) : z' ∈ cube K r := by
  simpa using sub_mem_cube m (small_subset_cube (neg_mem_small.2 h))

theorem site_sub_site (m : z ∈ cube K 1) (h : a ∈ box x z) (p : u.1 - 1 ∈ small K N δ) (q : z' - z ∈ small K N ε) :
    site (u * x) z' a - site x z a ∈ small K N (δ * 2 + ε) := by
  convert add_mem_small (mul_mem_small p (sub_mem_of_box h (zero_mem_box.2 m))) q using 1
  simp [site]; ring

theorem box_level (m : z ∈ cube K 1) (h : u ∈ level K N) : box (u * x) z = box x z := by
  have key (x u) (h : u ∈ level K N) : box x z ⊆ box (u * x) z := fun a k => mem_box.2 <| mem_cube_of_small (N := N)
    (by simpa using site_sub_site (z' := z) (ε := 0) m k (sub_one_of_level h) (by simp [small])) (mem_box.1 k)
  exact subset_antisymm (by simpa using key (u * x) u⁻¹ (inv_mem h)) (key x u h)

theorem IsTest.site_level (t : IsTest N y) (m : z ∈ cube K 1) (h : u ∈ Ideles.level K N) (k : a ∈ box x z) : y (site (u * x) z a) = y (site x z a) :=
  t.level _ (mem_box.1 k) _ (mem_box.1 (by rwa [box_level m h]))
    (by simpa using site_sub_site (z' := z) (ε := 0) m k (sub_one_of_level h) (by simp [small]))

theorem ncard_sites (P : Adele K → Prop) [DecidablePred fun a => P (site x z a)] :
    (site x z ⁻¹' {s ∈ cube K 1 | P s}).ncard = {a ∈ box x z | P (site x z a)}.card := by
  rw [← ncard_coe_finset]; simp [mem_box]

theorem card_box : (box x z).card = (site x z ⁻¹' cube K 1).ncard := (ncard_eq_toFinset_card _ _).symm

theorem null_frontier_cube : volume (frontier (cube K 1)) = 0 := by
  simpa using (IsTest.const (K := K) one_ne_zero ()).null_frontier fun _ => True

theorem card_box_near (p : 0 < ε) : ∀ᶠ x in fine K, ∀ z, |inorm x * (box x z).card - volume.real (cube K 1)| < ε := by
  simpa only [card_box] using sites_near isCompact_cube Subset.rfl (null_frontier_cube (K := K)) p

variable (K) in
theorem card_box_bounds : ∀ᶠ x in fine K, ∀ z,
    volume.real (cube K 1) / 2 ≤ inorm x * (box x z).card ∧ inorm x * (box x z).card ≤ 2 * volume.real (cube K 1) :=
  (card_box_near (half_pos (volume_cube_pos K one_pos))).mono fun x h z => by constructor <;> linarith [abs_lt.1 (h z)]

variable (K) in
def law : Measure (Adele K) := ProbabilityTheory.cond volume (cube K 1)

instance : IsProbabilityMeasure (law K) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (Measure.measure_pos_of_mem_nhds _ (cube_mem_nhds one_pos)).ne' isCompact_cube.measure_ne_top

theorem ae_mem_cube : ∀ᵐ z ∂law K, z ∈ cube K 1 := ProbabilityTheory.ae_cond_mem measurableSet_cube

theorem law_real (s : Set (Adele K)) : (law K).real s = volume.real (cube K 1 ∩ s) / volume.real (cube K 1) := by
  simp [Measure.real, law, ProbabilityTheory.cond_apply measurableSet_cube, div_eq_inv_mul]

theorem proportion_near {P : Adele K → Prop} [DecidablePred P] (null : volume (frontier {s ∈ cube K 1 | P s}) = 0) (p : 0 < ε) :
    ∀ᶠ x in fine K, ∀ z, |{a ∈ box x z | P (site x z a)}.card / ((box x z).card : ℝ) - (law K).real {s | P s}| < ε := by
  have t : Tendsto Prod.fst (fine K ×ˢ 𝓟 (univ : Set (Adele K))) (fine K) := tendsto_fst
  have a := tendsto_sites (isCompact_cube (r := 1)) (U := {s ∈ cube K 1 | P s}) (fun _ h => h.1) null t Prod.snd
  have b := tendsto_sites (isCompact_cube (r := 1)) Subset.rfl null_frontier_cube t Prod.snd
  have c := Metric.tendsto_nhds.1 (a.div b (volume_cube_pos K one_pos).ne') ε p
  simp only [Pi.div_apply, mul_div_mul_left _ _ (inorm_pos _).ne', ncard_sites, ← card_box, Real.dist_eq, eventually_prod_principal_iff,
    mem_univ, true_imp_iff] at c
  rw [law_real, inter_ofPred_eq_sep]
  exact c

theorem IsTest.proportion_near (t : IsTest N y) (P : α → Prop) [DecidablePred P] (p : 0 < ε) :
    ∀ᶠ x in fine K, ∀ z, |{a ∈ box x z | P (y (site x z a))}.card / ((box x z).card : ℝ) - (law K).real {s | P (y s)}| < ε :=
  Ideles.proportion_near (P := fun s => P (y s)) (t.null_frontier P) p

def exceptions (y : Adele K → α) (x : Idele K) (z : Adele K) (x' : Idele K) (z' : Adele K) : Finset K :=
  {a ∈ box x z ∪ box x' z' | ¬(a ∈ box x z ∧ a ∈ box x' z' ∧ y (site x z a) = y (site x' z' a))}

theorem mem_exceptions {x' : Idele K} : a ∈ exceptions y x z x' z' ↔
    (a ∈ box x z ∨ a ∈ box x' z') ∧ ¬(a ∈ box x z ∧ a ∈ box x' z' ∧ y (site x z a) = y (site x' z' a)) := by
  rw [exceptions, Finset.mem_filter, Finset.mem_union]

theorem inorm_le_of_small (h : u.1 - 1 ∈ small K N δ) (l : δ ≤ 1) : inorm u ≤ 2 ^ finrank ℚ K := by
  have := sub_mem_cube (z' := -1) (s := 1) (cube_mono l (small_subset_cube h)) ⟨by simp [norm_le_iff_normAtPlace], neg_mem (one_mem _)⟩
  rw [sub_neg_eq_add, sub_add_cancel, one_add_one_eq_two] at this
  simpa using inorm_le this ∅

theorem IsTest.card_exceptions (t : IsTest N y) : ∃ C > 0, ∀ δ > 0, δ ≤ 1 → ∀ᶠ x in fine K, ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, ∀ u : Idele K,
    z' - z ∈ small K N δ → u.1 - 1 ∈ small K N δ → u⁻¹.1 - 1 ∈ small K N δ →
      ((exceptions y x z (u * x) z').card : ℝ) ≤ C * δ * (box x z).card := by
  obtain ⟨C, p, h⟩ := t.volume_edge
  have vol := volume_cube_pos K one_pos
  refine ⟨(1 + 2 ^ finrank ℚ K) * (7 * C) / (volume.real (cube K 1) / 2), by positivity, fun δ q l => ?_⟩
  have c : IsCompact (closure (edge N y (δ * 2 + δ))) := (isCompact_cube (r := 1)).closure_of_subset fun _ m => m.1
  obtain ⟨ε, e, few⟩ := eventually_fine.1 (sites_lt (t := 7 * C * δ) c <|
    ((measureReal_mono (closure_edge t.ne_zero (by positivity)) (volume_sep_ne_top _)).trans (h _ (by positivity))).trans_lt (by linarith [mul_pos p q]))
  filter_upwards [card_box_bounds K, tendsto_inorm.eventually_le_const e,
    (tendsto_inorm.const_mul _).eventually_le_const (show (2 : ℝ) ^ finrank ℚ K * 0 < ε by simpa)] with x big l₁ l₂ z m z' m' u near a b
  have f₁ := (few x l₁ z).le
  have f₂ := (few (u * x) (by have := inorm_pos x; grw [map_mul, inorm_le_of_small a l, l₂]) z').le
  have sub : (exceptions y x z (u * x) z' : Set K) ⊆
      site x z ⁻¹' closure (edge N y (δ * 2 + δ)) ∪ site (u * x) z' ⁻¹' closure (edge N y (δ * 2 + δ)) := fun s k => by
    obtain ⟨k | k, n⟩ := mem_exceptions.1 k
    · exact .inl (subset_closure ⟨mem_box.1 k, _, site_sub_site m k a near, fun e => n ⟨k, mem_box.2 e.1, e.2.symm⟩⟩)
    · exact .inr (subset_closure ⟨mem_box.1 k, site x z s,
        by simpa using site_sub_site m' k b (neg_sub z' z ▸ neg_mem_small.2 near), fun e => n ⟨mem_box.2 e.1, k, e.2⟩⟩)
  have le := (ncard_le_ncard sub ((finite_sites c _ _).union (finite_sites c _ _))).trans (ncard_union_le ..)
  rw [ncard_coe_finset] at le
  replace f₂ := mul_le_mul (inorm_le_of_small b l) f₂ (mul_nonneg (inorm_pos _).le (Nat.cast_nonneg _)) (by positivity)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel_left] at f₂
  have pos := inorm_pos x
  refine le_of_mul_le_mul_left ?_ pos
  grw [mul_left_comm, ← (big z).1, le, Nat.cast_add, mul_add, f₁, f₂]
  field_simp; rfl

theorem archIdele_mul_sub_one {y : (mixedEmbedding.mixedSpace K)ˣ} (h : ‖y.1 - 1‖ ≤ δ) (m : u ∈ level K N) :
    (archIdele y * u).1 - 1 ∈ small K N δ := by
  rw [mem_level] at m; exact ⟨by simpa [m.1] using h, fun v => by simpa using (m.2 v).2⟩

end GaussianFoundations.Ideles
end
end

-- Ideles/UniformDistributionOfSites.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Set MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α β : Type*} {N j : ℕ} {y : Adele K → α} {x : Idele K} {z : Adele K} {a b : K} {v : Place K}

theorem integral_at_iff : ‖ev v (x.1 * algebraMap K _ a)‖ ≤ 1 ↔ v.valuation K a ≤ WithZero.exp (ord v x) := by
  rw [map_mul, norm_mul, norm_ev, zpow_neg, inv_mul_le_one₀ (zpow_pos (pnorm_pos v) _), ev_algebraMap, norm_le_zpow_iff, valued_algebraMap]

private theorem arch_site : arch (site (x * primeIdele v ^ j) z a) = arch (site x z a) := by simp [site]

private theorem ev_site {v'} (h : v' ≠ v) : ev v' (site (x * primeIdele v ^ j) z a) = ev v' (site x z a) := by simp [site, ev_primeIdele_ne h]

theorem mem_box_prime (v : Place K) (j : ℕ) (m : z ∈ cube K 1) :
    a ∈ box x z ↔ a ∈ box (x * primeIdele v ^ j) z ∧ v.valuation K a ≤ WithZero.exp (ord v x) := by
  have key (x : Idele K) : ‖ev v (site x z a)‖ ≤ 1 ↔ ‖ev v (x.1 * algebraMap K _ a)‖ ≤ 1 := by
    rw [site, map_add, ← mem_integers, ← mem_integers, add_mem_cancel_left (mem_integers.2 (m.2 v))]
  rw [← integral_at_iff, mem_box, mem_box]
  refine ⟨fun h => ⟨⟨by rw [arch_site]; exact h.1, fun v' => ?_⟩, (key x).1 (h.2 v)⟩, fun h => ⟨by rw [← arch_site]; exact h.1.1, fun v' => ?_⟩⟩ <;>
    rcases eq_or_ne v' v with rfl | n
  · rw [key, Units.val_mul, mul_right_comm, map_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((key x).1 (h.2 _))
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_ev_primeIdele]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' _).le)
  · rw [ev_site n]; exact h.2 v'
  · exact (key x).2 h.2
  · rw [← ev_site n]; exact h.1.2 v'

theorem IsTest.site_prime (t : IsTest N y) (n : ‖(N : v.adicCompletion K)‖ = 1) (m : z ∈ cube K 1) (h : a ∈ box x z) :
    y (site (x * primeIdele v ^ j) z a) = y (site x z a) := by
  have k := mem_box.1 ((mem_box_prime v j m).1 h).1
  refine t.level _ (mem_box.1 h) _ k ⟨by simp [arch_site], fun v' => ?_⟩
  rcases eq_or_ne v' v with rfl | ne
  · rw [n]; exact sub_mem k.2 (mem_box.1 h).2 _
  · simp [ev_site ne]

theorem mem_bubble (h : a ∈ box (x * primeIdele v ^ j) z) : b ∈ box x (site (x * primeIdele v ^ j) z a) ↔
    a + b ∈ box (x * primeIdele v ^ j) z ∧ v.valuation K b ≤ WithZero.exp (ord v x) := by
  rw [mem_box_prime v j (mem_box.1 h), mem_box_site]

theorem bubble_eq (h : a ∈ box (x * primeIdele v ^ j) z) :
    {b ∈ box (x * primeIdele v ^ j) z | v.valuation K (b - a) ≤ WithZero.exp (ord v x)} =
      (box x (site (x * primeIdele v ^ j) z a)).map (Equiv.addLeft a).toEmbedding := by
  ext b
  rw [Finset.mem_map_equiv, mem_bubble h]; simp [neg_add_eq_sub]

theorem IsTest.site_bubble (t : IsTest N y) (n : ‖(N : v.adicCompletion K)‖ = 1) (h : a ∈ box (x * primeIdele v ^ j) z)
    (k : b ∈ box x (site (x * primeIdele v ^ j) z a)) :
    y (site (x * primeIdele v ^ j) z (a + b)) = y (site x (site (x * primeIdele v ^ j) z a) b) := by
  rw [← site_site, t.site_prime n (mem_box.1 h) k]

variable (x) in
def differences : Finset K := (finite_sites (isCompact_cube (r := 2)) x 0).toFinset

theorem mem_differences : a ∈ differences x ↔ x.1 * algebraMap K _ a ∈ cube K 2 := by simp [differences, site]

theorem box_subset (m : z ∈ cube K 1) : box x z ⊆ differences x :=
  fun _ h => mem_differences.2 (by simpa using sub_mem_of_box h (zero_mem_box.2 m))

structure IsStep (F : Adele K → β) : Prop where
  finite : (F '' cube K 1).Finite
  measurableSet : ∀ z ∈ cube K 1, MeasurableSet {z' ∈ cube K 1 | F z' = F z}

theorem IsStep.of_dependsOn {F : Adele K → β} (h : IsStep y) (k : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, y z' = y z → F z' = F z) : IsStep F := by
  obtain ⟨S, sub, f, e⟩ := (exists_subset_image_finite_and (p := (· = y '' cube K 1))).1 ⟨_, Subset.rfl, h.finite, rfl⟩
  refine ⟨(f.image F).subset (image_subset_iff.2 fun z m => ?_), fun z _ => ?_⟩
  · obtain ⟨s, p, q⟩ := e.ge ⟨z, m, rfl⟩
    exact ⟨s, p, k z m s (sub p) q⟩
  convert (f.sep (F · = F z)).measurableSet_biUnion (fun s m => h.measurableSet s (sub m.1)) using 1
  apply Subset.antisymm
  · intro z' m
    obtain ⟨s, p, q⟩ := e.ge ⟨z', m.1, rfl⟩
    apply mem_iUnion₂.mpr
    exact ⟨s, ⟨p, (k z' m.1 s (sub p) q).trans m.2⟩, m.1, q.symm⟩
  · apply iUnion₂_subset
    exact fun s p z' m => ⟨m.1, (k s (sub p.1) z' m.1 m.2).trans p.2⟩

theorem IsTest.isStep (t : IsTest N y) : IsStep y := ⟨t.finite, fun _ _ => t.measurableSet_eq _⟩
theorem IsStep.comp (h : IsStep y) (f : α → β) : IsStep fun z => f (y z) := h.of_dependsOn fun _ _ _ _ => congrArg f

theorem IsStep.pi {ι : Type*} [Finite ι] {α : ι → Type*} {y : ∀ i, Adele K → α i} (h : ∀ i, IsStep (y i)) : IsStep fun z i => y i z := by
  refine ⟨(Finite.pi' fun i => (h i).finite).subset (image_subset_iff.2 fun z m i => ⟨z, m, rfl⟩), fun z m => ?_⟩
  convert (measurableSet_cube (r := 1)).inter (.iInter fun i => (h i).measurableSet z m) using 1
  ext z; simp +contextual [funext_iff]

theorem IsStep.prod {y' : Adele K → β} (h : IsStep y) (k : IsStep y') : IsStep fun z => (y z, y' z) :=
  (IsStep.pi (y := fun (b : Bool) z => cond b (Sum.inl (y z)) (.inr (y' z))) (Bool.rec (k.comp _) (h.comp _))).of_dependsOn
    fun _ _ _ _ e => Prod.ext (Sum.inl.inj (congrFun e true)) (Sum.inr.inj (congrFun e false))

theorem IsTest.isStep_of_box (t : IsTest N y) (x : Idele K) {F : Adele K → β} (h : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1,
    box x z' = box x z → (∀ a ∈ box x z, y (site x z' a) = y (site x z a)) → F z' = F z) : IsStep F := by
  let Y (z) : Option α := if z ∈ cube K 1 then y z else none
  have m : ∀ o, MeasurableSet {z | Y z = o}
    | none => by simpa [Y] using (measurableSet_cube (K := K) (r := 1)).mem.not
    | some s => by simpa [Y] using t.measurableSet_eq s
  have step (a : differences x) : IsStep fun z => Y (site x z a) :=
    ⟨((t.finite.image some).insert none).subset (image_subset_iff.2 fun z _ => by
      simp only [Y, mem_preimage]; split_ifs with k
      exacts [.inr ⟨_, ⟨_, k, rfl⟩, rfl⟩, .inl rfl]), fun z _ => measurableSet_cube.inter ((continuous_site x a).measurable (m _))⟩
  refine (IsStep.pi step).of_dependsOn fun z p z' q e => ?_
  have key {z z' a} (p : z ∈ cube K 1) (e : (fun a : differences x => Y (site x z' a)) = fun a : differences x => Y (site x z a)) (k : a ∈ box x z) :
      a ∈ box x z' ∧ y (site x z' a) = y (site x z a) := by simpa [Y, mem_box, mem_box.1 k] using congrFun e ⟨a, box_subset p k⟩
  exact h z p z' q (Finset.ext fun a => ⟨fun k => (key q e.symm k).1, fun k => (key p e k).1⟩) fun a k => (key p e k).2

theorem isStep_box (x : Idele K) : IsStep (box x) := (IsTest.const one_ne_zero ()).isStep_of_box x fun _ _ _ _ e _ => e

theorem IsStep.integrableOn_mul {F f : Adele K → ℝ} (h : IsStep F) (i : IntegrableOn f (cube K 1)) : IntegrableOn (fun z => F z * f z) (cube K 1) := by
  refine ((integrableOn_finite_biUnion (t := fun r => {z ∈ cube K 1 | F z = r}) h.finite).2 (forall_mem_image.2 fun z m => ?_)).mono_set
    fun z m => mem_iUnion₂.2 ⟨F z, ⟨z, m, rfl⟩, m, rfl⟩
  exact IntegrableOn.congr_fun ((i.mono_set (sep_subset ..)).const_mul (F z)) (fun z' k => by simp [k.2]) (h.measurableSet z m)

theorem integrable_law_iff {f : Adele K → ℝ} : Integrable f (law K) ↔ IntegrableOn f (cube K 1) :=
  integrable_inv_smul_measure (Measure.measure_pos_of_mem_nhds _ (cube_mem_nhds one_pos)).ne' isCompact_cube.measure_ne_top

theorem IsStep.integrable {F : Adele K → ℝ} (h : IsStep F) : Integrable F (law K) :=
  integrable_law_iff.2 (by simpa using h.integrableOn_mul (integrable_law_iff.1 (integrable_const 1)))

theorem integral_site (x : Idele K) {f : Adele K → ℝ} (i : Integrable f (law K)) :
    Integrable (fun z => (∑ a ∈ box x z, f (site x z a)) / (box x z).card) (law K) ∧
      ∫ z, (∑ a ∈ box x z, f (site x z a)) / (box x z).card ∂law K = ∫ z, f z ∂law K := by
  let F (a : K) := (cube K 1).indicator fun z => (if -a ∈ box x z then ((box x z).card : ℝ)⁻¹ else 0) * f z
  have int (a) : Integrable (F a) := (integrable_indicator_iff measurableSet_cube).2
    (((isStep_box x).comp fun X => if -a ∈ X then (X.card : ℝ)⁻¹ else 0).integrableOn_mul (integrable_law_iff.1 i))
  have int' (a) : Integrable fun z => F a (site x z a) := (int a).comp_add_right _
  have left : (cube K 1).indicator (fun z => (∑ a ∈ box x z, f (site x z a)) / (box x z).card) = fun z => ∑ a ∈ differences x, F a (site x z a) := by
    ext z
    simp only [F, indicator_apply, ← mem_box, mem_box_site, add_neg_cancel, zero_mem_box, card_box_site]
    split_ifs with m
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (box_subset m), ← Finset.mul_sum, div_eq_inv_mul]
    · simp
  have right : (cube K 1).indicator f = fun z => ∑ a ∈ differences x, F a z := by
    ext z
    rw [Finset.sum_equiv (.neg K) (t := differences x) (g := fun a => F (-a) z) (by simp [mem_differences, cube]) (by simp)]
    by_cases m : z ∈ cube K 1
    · simp [F, m, Finset.inter_eq_right.2 (box_subset m), Finset.ne_empty_of_mem (zero_mem_box.2 m)]
    · simp [F, m]
  constructor
  · rw [integrable_law_iff, ← integrable_indicator_iff measurableSet_cube, left]; exact integrable_finsetSum _ fun a _ => int' a
  simp only [law, ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator measurableSet_cube]
  rw [left, right, integral_finsetSum _ fun a _ => int' a, integral_finsetSum _ fun a _ => int a]
  simp only [site, integral_add_right_eq_self]

end GaussianFoundations.Ideles
end
end

-- Ideles/BoxRadius.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Module mixedEmbedding
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable (K) in
theorem finite_pnorm_le (t : ℝ) : {v : Place K | pnorm v ≤ t}.Finite :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊t⌋₊).preimage (f := fun v : Place K => v.asIdeal)
    fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).subset fun v (h : pnorm v ≤ t) => Nat.le_floor h

def lcmExp (v : Place K) (t : ℝ) : ℕ := Nat.log (pnorm v) ⌊t⌋₊

theorem le_lcmExp {v : Place K} {t : ℝ} (h : 1 ≤ t) {k : ℕ} : k ≤ lcmExp v t ↔ (pnorm v : ℝ) ^ k ≤ t := by
  rw [lcmExp, Nat.le_log_iff_pow_le (one_lt_pnorm v) (Nat.floor_pos.2 h).ne', Nat.le_floor_iff (by positivity), Nat.cast_pow]

theorem lcmExp_mul (v : Place K) {t : ℝ} (h : 1 ≤ t) (j : ℕ) : lcmExp v (t * pnorm v ^ j) = lcmExp v t + j := by
  have key (k) : k + j ≤ lcmExp v (t * pnorm v ^ j) ↔ k ≤ lcmExp v t := by
    rw [le_lcmExp h, le_lcmExp (one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (one_lt_pnorm' v).le)), pow_add,
      mul_le_mul_iff_left₀ (pow_pos (pnorm_pos v) j)]
  have := key (lcmExp v t); have := key (lcmExp v t + 1); omega

variable (K) in
def lcmIdele (t : ℝ) : Idele K := ∏ v ∈ (finite_pnorm_le K t).toFinset, primeIdele v ^ lcmExp v t

theorem arch_lcmIdele_inv (t : ℝ) : arch (lcmIdele K t)⁻¹.1 = 1 := arch_eq_one_iff.2 (by simp [lcmIdele])

theorem norm_lcmIdele (v : Place K) {t : ℝ} (h : 1 ≤ t) : ‖ev v (lcmIdele K t).1‖ = (pnorm v : ℝ)⁻¹ ^ lcmExp v t := by
  rw [lcmIdele, Units.coe_prod, map_prod, Finset.prod_eq_single v (fun v' _ n => by simp [ev_primeIdele_ne n.symm])]
  · simp
  intro n
  have : ¬1 ≤ lcmExp v t := by rw [le_lcmExp h]; simpa using n
  simp [show lcmExp v t = 0 by omega]

theorem chebyshev {t : ℝ} (h : 1 ≤ t) : inorm (lcmIdele K t)⁻¹ ≤ Real.exp (6 * t) ^ finrank ℚ K := by
  have le : (⌊t⌋₊.lcmUpto : ℝ) ≤ Real.exp (6 * t) := by
    rw [← Real.log_le_iff_le_exp (mod_cast Nat.lcmUpto_pos _), ← Chebyshev.psi_eq_log_lcmUpto, ← Chebyshev.psi_eq_psi_coe_floor]
    have : Real.log 4 = 2 * Real.log 2 := by rw [← Real.log_rpow two_pos]; norm_num
    nlinarith [Chebyshev.psi_le_const_mul_self (zero_le_one.trans h), Real.log_two_lt_d9]
  have dvd (v : Place K) : pnorm v ^ lcmExp v t ∣ ⌊t⌋₊.lcmUpto :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨Nat.one_le_pow _ _ (one_lt_pnorm v).le, Nat.pow_log_le_self _ (Nat.floor_pos.2 h).ne'⟩)
  have ne := ⌊t⌋₊.lcmUpto_ne_zero
  generalize ⌊t⌋₊.lcmUpto = L at *
  have : ((lcmIdele K t)⁻¹ * diag (.mk0 (L : K) (mod_cast ne))).1 ∈ cube K (Real.exp (6 * t)) := by
    rw [Units.val_mul, diag_val, Units.val_mk0, map_natCast]
    refine ⟨?_, fun v => ?_⟩
    · rw [map_mul, arch_lcmIdele_inv, one_mul, map_natCast, norm_le_iff_normAtPlace]
      exact fun w => (normAtPlace_real w L).trans_le (by simpa)
    rw [map_mul, ev_inv, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ (norm_ev_pos ..), norm_lcmIdele v h]
    exact (norm_nat_le_of_dvd v (dvd v)).trans (by simpa using (norm_le_pow_iff v _ _).2 (Ideal.pow_mem_pow v.asIdeal.absNorm_mem (lcmExp v t)))
  simpa using inorm_le this ∅

private theorem lower {x : Idele K} (h : x.1 ∈ cube K 2) : (∀ v, (pnorm v : ℝ)⁻¹ ^ lcmExp v (2 ^ finrank ℚ K / inorm x) ≤ ‖ev v x.1‖) ∧
    ∀ w, (normAtPlace w (arch x.1))⁻¹ ≤ 2 ^ finrank ℚ K / inorm x := by
  have p := inorm_pos x
  refine ⟨fun v => ?_, fun w => ?_⟩
  · have one : 1 ≤ 2 ^ finrank ℚ K / inorm x := (one_le_div p).2 (by simpa using inorm_le h ∅)
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (a := ord v x) (by
      have := h.2 v
      rwa [norm_ev, zpow_le_one_iff_right₀ (one_lt_pnorm' v), neg_nonpos] at this)
    have e : ‖ev v x.1‖ = (pnorm v : ℝ)⁻¹ ^ k := by simp [norm_ev, e]
    refine e ▸ pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le) ((le_lcmExp one).2 ?_)
    rw [le_div_comm₀ (pow_pos (pnorm_pos v) k) p]
    simpa [e, div_eq_mul_inv] using inorm_le h {v}
  have pos (w) : 0 < normAtPlace w (arch x.1) := (normAtPlace_nonneg ..).lt_of_ne' ((x.isUnit.map arch).map _).ne_zero
  have le (w) : normAtPlace w (arch x.1) / 2 ≤ 1 := (div_le_one two_pos).2 (norm_le_iff_normAtPlace.1 h.1 w)
  have := Finset.prod_le_prod_of_subset_of_le_one₀ (f := fun w => (normAtPlace w (arch x.1) / 2) ^ w.mult) (Finset.subset_univ {w})
    (fun w _ => (pow_pos (half_pos (pos w)) _).le) fun w _ _ => pow_le_one₀ (half_pos (pos w)).le (le w)
  rw [Finset.prod_singleton] at this
  replace := this.trans ((pow_le_of_le_one (half_pos (pos w)).le (le w) InfinitePlace.mult_ne_zero).trans (half_le_self (pos w).le))
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← mixedEmbedding.norm_apply] at this
  rw [inv_le_comm₀ (pos w) (by positivity), inv_div]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) this
  rw [inorm_eq]; exact mul_le_of_le_one_right (mixedEmbedding.norm_nonneg _) (finprod_le h.2 ∅)

def IsRadius (X : Finset K) (ρ : Kˣ) (size : ℝ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → IsIntegral ℤ (ρ / (a - b)) ∧ ∀ w : InfinitePlace K, w (ρ / (a - b)) ≤ Real.exp size / 2

variable (K) in
theorem exists_radii : ∃ C ≥ 1, ∃ (S : Finset (Place K)) (ρ : Idele K → Kˣ), ∀ x, inorm x ≤ 1 →
    (∀ z, IsRadius (box x z) (ρ x) (C / inorm x)) ∧ (∀ v : Place K, v.valuation K (ρ x) ≤ WithZero.exp (ord v x)) ∧
    ∀ v ∉ S, ∀ j : ℕ, v.valuation K (ρ (x * primeIdele v ^ j)) = v.valuation K (ρ x) := by
  obtain ⟨A, one, red⟩ := exists_reduced K
  have n : finrank ℚ K ≠ 0 := finrank_pos.ne'
  obtain ⟨t, ht⟩ : ∃ t : Idele K → ℝ, ∀ x, t x = 2 ^ finrank ℚ K / inorm x := ⟨_, fun _ => rfl⟩
  have big (x) (h : inorm x ≤ 1) : 1 ≤ t x := ht x ▸ (one_le_div (inorm_pos x)).2 (h.trans (one_le_pow₀ one_le_two))
  have : ∀ x : Idele K, inorm x ≤ 1 → ∃ ρ : Kˣ, ‖arch (x * diag ρ).1‖ ≤ A * Real.exp (6 * t x) ^ finrank ℚ K ∧ ∀ v,
      ‖ev v (x * diag ρ).1‖ ≤ (pnorm v : ℝ)⁻¹ ^ lcmExp v (t x) ∧ (A < pnorm v → (pnorm v : ℝ)⁻¹ ^ lcmExp v (t x) ≤ ‖ev v (x * diag ρ).1‖) := by
    intro x h
    have p := inorm_pos ((lcmIdele K (t x))⁻¹ * x)
    obtain ⟨r, q, e⟩ : ∃ r ≥ 0, r ^ finrank ℚ K = A * inorm ((lcmIdele K (t x))⁻¹ * x) :=
      ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) n⟩
    obtain ⟨ρ, m⟩ := red _ r q e.ge
    have low (v) := inorm_le m {v}
    simp only [inorm.map_mul _ (diag ρ), inorm_diag, e, Finset.prod_singleton, mul_comm A, mul_assoc (inorm _), mul_le_mul_iff_right₀ p] at low
    rw [mul_assoc, Units.val_mul] at m low
    refine ⟨ρ, le_trans (b := r) ?_ (le_of_pow_le_pow_left₀ n (by positivity) (le_trans ?_ (le_self_pow₀ ?_ n))), fun v => ?_⟩
    · have := m.1; rwa [map_mul, arch_lcmIdele_inv, one_mul] at this
    · have := inorm_pos (lcmIdele K (t x))⁻¹
      grw [e, map_mul, h, mul_one, chebyshev (big x h)]
    · exact one_le_mul_of_one_le_of_one_le one (one_le_pow₀ (Real.one_le_exp (by linarith [big x h])))
    rw [← norm_lcmIdele v (big x h), ← inv_mul_le_one₀ (norm_ev_pos ..), ← one_le_inv_mul₀ (norm_ev_pos v (lcmIdele K (t x))),
      ← norm_inv, ← norm_mul, ← ev_inv, ← map_mul]
    refine ⟨m.2 v, fun l => not_lt.1 fun k => (low v).not_gt ?_⟩
    grw [norm_lt_one_iff.1 k]; exact (inv_mul_lt_one₀ (pnorm_pos v)).2 l
  choose! ρ size le ge using this
  refine ⟨(2 * A + finrank ℚ K * 6) * 2 ^ finrank ℚ K, one_le_mul_of_one_le_of_one_le (le_add_of_le_of_nonneg (by linarith) (by positivity))
    (one_le_pow₀ one_le_two), (finite_pnorm_le K A).toFinset, ρ, fun x h => ⟨fun z a p b q ne => ?_, fun v => ?_, fun v m j => ?_⟩⟩
  · obtain ⟨fin, inf⟩ := lower (x := x * diag (.mk0 _ (sub_ne_zero.2 ne))) (sub_mem_of_box p q)
    rw [map_mul, inorm_diag, mul_one, ← ht] at fin inf
    refine ⟨isIntegral_iff.2 fun v => ?_, fun w => ?_⟩
    · have := (div_le_one (norm_ev_pos ..)).2 ((le x h v).trans (fin v))
      simpa only [Units.val_mul, map_mul, norm_mul, mul_div_mul_left _ _ (norm_ev_pos v x).ne', diag_val, ev_algebraMap, Units.val_mk0,
        map_div₀, norm_div] using this
    have := mul_le_mul (norm_le_iff_normAtPlace.1 (size x h) w) (inf w) (inv_nonneg.2 (normAtPlace_nonneg ..)) (by positivity)
    simp only [← div_eq_mul_inv, Units.val_mul, map_mul, mul_div_mul_left _ _ ((x.isUnit.map arch).map (normAtPlace w)).ne_zero, diag_val,
      arch_algebraMap, normAtPlace_apply, Units.val_mk0] at this
    grw [map_div₀, this, mul_div_assoc, ← ht, add_mul, Real.exp_add, mul_assoc _ 6, Real.exp_nat_mul, ← Real.add_one_le_exp (2 * A * t x)]
    linarith [show 0 < Real.exp (6 * t x) ^ finrank ℚ K by positivity]
  · exact integral_at_iff.1 ((le x h v).trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le)))
  have e (x) (h) := (le x h v).antisymm (ge x h v (by simpa using m))
  have := e (x * primeIdele v ^ j) (by
    rw [map_mul, map_pow, inorm_primeIdele]
    exact (mul_le_of_le_one_right (inorm_pos x).le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le))).trans h)
  rw [show t (x * primeIdele v ^ j) = t x * pnorm v ^ j by simp [ht]; field_simp, lcmExp_mul v (big x h), pow_add, ← e x h] at this
  simp only [Units.val_mul, map_mul, norm_mul, Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_ev_primeIdele, diag_val, ev_algebraMap] at this
  rw [mul_right_comm, mul_left_inj' (pow_pos (inv_pos.2 (pnorm_pos v)) j).ne', mul_right_inj' (norm_ev_pos v x).ne'] at this
  simp only [← valued_algebraMap]
  exact (Valued.toNormedField.norm_le_iff.1 this.le).antisymm (Valued.toNormedField.norm_le_iff.1 this.ge)

end GaussianFoundations.Ideles
end
end

-- Theta/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Lin.Sub Finset
open Ideles (Place pnorm IsRadius)
open scoped Classical BigOperators Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L)

structure Line where
  pts : Finset K
  mark : K → L.Sub Unit
  off (b) : On {𝓜.site}ᶜ (mark b)
  neutral (b) : Neutral (mark b)
  mark_eq_top {b} : b ∉ pts → mark b = ⊤

def taylor (b : K) (m D : ℕ) : Big K (Fin m) (Fin D) := fun _ => .of fun k l => (index l).choose (index k) * b ^ (index l - index k)

def cauchy (X : Finset K) (ρ : K) (m α : ℕ) : Big K (X × Fin m) (X × Fin α) := fun n => .of fun a b =>
  let k := index (a.1.2, a.2)
  let l := index (b.1.2, b.2)
  if a.1.1 = b.1.1 then if k = l then 1 else 0 else if k < α * n ! then 0
  else (-1) ^ (k - α * n !) * (k - l - 1).choose (k - α * n !) * (ρ / (a.1.1 - b.1.1)) ^ (k - l)

def fractions (X : Finset K) (ρ : K) (m α : ℕ) : L.Sub (X × Fin m) := image 𝓜 (cauchy X ρ m α) ⊤

namespace Line
variable {𝓜} (X : Line 𝓜)

def unmarkedPoints : Finset K := {a ∈ X.pts | X.mark a = ⊤}

@[simp] theorem mem_unmarkedPoints {a} : a ∈ X.unmarkedPoints ↔ a ∈ X.pts ∧ X.mark a = ⊤ := mem_filter
theorem unmarkedPoints_subset : X.unmarkedPoints ⊆ X.pts := filter_subset ..

def sections (m D : ℕ) : L.Sub (Fin D) := X.pts.inf fun b => preimage 𝓜 (taylor b m D) ((X.mark b).pow (Fin m))

def step (m : ℕ) (a : K) (D : ℕ) : L.Sub Unit := (image 𝓜 (taylor a 1 (D + 1)) (X.sections m (D + 1))).map (.pull fun _ => 0)

def value (m : ℕ) (a : K) (i : ℕ) : L.Sub Unit := X.step m a (i * #X.pts)

theorem class_step {P : Class L} (h : ∀ a, P (𝓜.graph a)) (h' : ∀ b, P (X.mark b)) (m a D) : P (X.step m a D) :=
  P.map (class_image h (P.finsetInf fun b _ => class_preimage h (P.pow (h' b))))

def obey (m l : ℕ) : L.Sub (X.pts × Fin m) := inter fun p : X.pts × Fin m =>
  (if X.mark p.1 = ⊤ ∧ p.2.1 < l then ⊥ else X.mark p.1).comap (.pull fun _ => p)

def window {m l k : ℕ} (h : l + k ≤ m) : Mat (X.pts × Fin m) (X.unmarkedPoints × Fin k) :=
  .pull fun p => (⟨p.1, X.unmarkedPoints_subset p.1.2⟩, ⟨l + p.2, by omega⟩)

def count (g k : ℕ) : ℝ :=
  𝔼 α ∈ range (g * k), 𝔼 l ∈ range (g + 1), rk (X.sections (g * k) (α * #X.pts - l * k * #X.unmarkedPoints)) / (g * k * #X.pts)

def share : ℝ := #X.unmarkedPoints / #X.pts

def restrict (P : K → Prop) : Line 𝓜 where
  pts := X.pts.filter P
  mark b := if P b then X.mark b else ⊤
  off b := by split; exacts [X.off b, Class.top _]
  neutral b := by split; exacts [X.neutral b, Class.top _]
  mark_eq_top {b} h := ite_eq_right_iff.2 fun p => X.mark_eq_top fun m => h (mem_filter.2 ⟨m, p⟩)

def bubble (p : Place K) (θ : ℤ) (a : K) : Line 𝓜 := X.restrict fun b => p.valuation K (b - a) ≤ .exp θ

structure Bubbling (ρ : Kˣ) (p : Place K) (θ : ℤ) (m : ℕ) (s h : ℝ) : Prop where
  s_pos : 0 < s
  h_pos : 0 < h
  one_le : 1 ≤ h * m * s
  valuation_le : p.valuation K ρ ≤ .exp θ
  le_card : ∀ a ∈ X.pts, s ≤ #(X.bubble p θ a).pts
  radius : ∀ a ∈ X.pts, ∃ ρ' : Kˣ, p.valuation K ρ' = p.valuation K ρ ∧
    IsRadius (X.bubble p θ a).pts ρ' (h ^ 2 * s * Real.log (pnorm p))

def drop (g k : ℕ) (p : Place K) (θ : ℤ) : ℝ := 𝔼 a ∈ X.pts, (X.bubble p θ a).count g k - X.count g k

end Line

section
variable {𝓜}
theorem Line.ext {U V : Line 𝓜} (h : U.pts = V.pts) (k : U.mark = V.mark) : U = V := by
  cases U; cases V; cases h; cases k; rfl
@[simp] theorem Line.restrict_pts (U : Line 𝓜) (P : K → Prop) : (U.restrict P).pts = U.pts.filter P := rfl
@[simp] theorem Line.restrict_mark (U : Line 𝓜) (P : K → Prop) (b : K) : (U.restrict P).mark b = if P b then U.mark b else ⊤ := rfl

end

class Lines : Prop where
  step_mono (X : Line 𝓜) (m a) : Monotone (X.step m a)
  step_le_mark (X : Line 𝓜) {m D} (a b) : D < m → X.step m a D ≤ X.mark b
  step_eq_top (X : Line 𝓜) {m a D} : X.mark a = ⊤ → m * (#X.pts - #X.unmarkedPoints) ≤ D → X.step m a D = ⊤
  rk_sections (X : Line 𝓜) {m D} : m * (#X.pts - #X.unmarkedPoints) ≤ D → rk (X.sections m D) = D - m * ∑ b ∈ X.pts, (1 - rk (X.mark b))
  sum_rk_step (X : Line 𝓜) {a} (m D) : X.mark a = ⊤ → ∑ j ∈ range D, rk (X.step m a j) = rk (X.sections m D)
  sum_dist_step (X X' : Line 𝓜) {a} (m D) : X.mark a = ⊤ → X'.mark a = ⊤ →
    ∑ j ∈ range D, dist (X.step m a j) (X'.step m a j) ≤ m * ∑ b ∈ X.pts ∪ X'.pts, dist (X.mark b) (X'.mark b)
  sumExcessStep (X : Line 𝓜) {a} {Z : L.Sub Unit} (m D) : X.mark a = ⊤ → On {𝓜.site}ᶜ Z →
    ∑ j ∈ range D, exc Z (X.step m a j) ≤ m * ∑ b ∈ X.pts, exc Z (X.mark b)
  step_translate (X X' : Line 𝓜) {a} (m) : (∀ b, X'.mark b = X.mark (a + b)) → X'.step m 0 = X.step m a
  step_dilate (X X' : Line 𝓜) {c} (m D) : c ≠ 0 → (∀ b, X'.mark b = X.mark (c * b)) → 0 ∈ X.unmarkedPoints →
    X'.step m 0 D ≤ X.step m 0 (D + #X.pts)
  rk_sections_affine (X X' : Line 𝓜) {a c} (m D) : c ≠ 0 → (∀ b, X'.mark b = X.mark (a + c * b)) →
    rk (X'.sections m D) = rk (X.sections m D)
  rk_fractions (X : Line 𝓜) {ρ m α l} : ρ ≠ 0 → α ≤ m → l ≤ m →
    rk (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l) = rk (X.sections m (α * #X.pts - l * #X.unmarkedPoints))
  layer_le (X : Line 𝓜) {ρ m α l k} (h : l + k ≤ m) : ρ ≠ 0 → α ≤ m → (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l).map (X.window h) ≤
    pi fun a : X.unmarkedPoints => (X.step m a (α * #X.pts - l * #X.unmarkedPoints + k * #X.pts)).pow (Fin k)
  le_layer (X : Line 𝓜) {ρ m α l k D} (h : l + k ≤ m) : ρ ≠ 0 → α ≤ m → D + k * #X.pts + l * #X.unmarkedPoints < α * #X.pts →
    (pi fun a : X.unmarkedPoints => (X.step m a D).pow (Fin k)) ≤ (fractions 𝓜 X.pts ρ m α ⊓ X.obey m l).map (X.window h)

structure Bubbles (C : ℝ) : Prop where
  one_le : 1 ≤ C
  exists_low (X : Line 𝓜) {ρ r} (m : ℕ) : IsRadius X.pts ρ r → 0 ≤ r → ∃ B : K → ℕ → L.Sub Unit, (∀ a i, Bdl (B a i)) ∧
    (∀ a ∈ X.unmarkedPoints, ∑ i ∈ range m, dist (B a i) (X.value m a i) ≤ C) ∧
    ∑ a ∈ X.unmarkedPoints, ∑ i ∈ range m, ht (B a i) ≤ C * r * m ^ 2 * #X.pts
  rk_le (X : Line 𝓜) {ρ r p θ s h m α} : IsRadius X.pts ρ r → X.Bubbling ρ p θ m s h → α ≤ m → rk (X.sections m (α * #X.pts)) ≤
    ∑ a ∈ X.pts, (rk ((X.bubble p θ a).sections m (α * #(X.bubble p θ a).pts)) / #(X.bubble p θ a).pts + C * h * m)
  drop_nonneg (X : Line 𝓜) {ρ r p θ s h} (g k) : IsRadius X.pts ρ r → X.Bubbling ρ p θ (g * k) s h → 0 ≤ X.drop g k p θ + C * h
  sum_drop (X : Line 𝓜) {ρ r h} {θ : Place K → ℤ} {s : Place K → ℝ} (g k) (S : Finset _) : IsRadius X.pts ρ r → 0 ≤ r →
    (∀ p ∈ S, X.Bubbling ρ p (θ p) (g * k) (s p) h) → ∑ p ∈ S, h * s p * Real.log (pnorm p) * (X.drop g k p (θ p) - C * h) ≤ C * r
  congruent (X : Line 𝓜) {ρ r p θ s h h'} {g k : ℕ} : IsRadius X.pts ρ r → X.Bubbling ρ p θ (g * k) s h → h ≤ h' →
    (∀ a ∈ X.pts, |(X.bubble p θ a).share - X.share| ≤ (g : ℝ)⁻¹) →
    ∑ a ∈ X.unmarkedPoints, 𝔼 i ∈ range (g * k), distAt ((h' * (g * k) * s * Real.log (pnorm p)) • 𝓜.div (some p))
      (X.value (g * k) a i) ((X.bubble p θ a).value (g * k) a i) ≤ C * #X.pts * ((g : ℝ)⁻¹ + h' + g * (X.drop g k p θ + C * h))

end GaussianFoundations.Theta
end
end

-- Theta/TestFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter
open Ideles hiding Class
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L)

structure Test where
  N : ℕ
  y : Adele K → L.Sub Unit
  isTest : IsTest N y
  off (z) : On {𝓜.site}ᶜ (y z)
  neutral (z) : Neutral (y z)
  eq_top (z) : y z = ⊤ ↔ 2⁻¹ < ‖arch z‖

variable {𝓜} in
def Test.line (T : Test 𝓜) (x : Idele K) (z : Adele K) : Line 𝓜 where
  pts := Ideles.box x z
  mark a := if a ∈ Ideles.box x z then T.y (site x z a) else ⊤
  off a := by split; exacts [T.off _, Class.top _]
  neutral a := by split; exacts [T.neutral _, Class.top _]
  mark_eq_top h := by simp [h]

section
variable {𝓜}
@[simp] theorem Test.line_pts (T : Test 𝓜) (x : Idele K) (z : Adele K) : (T.line x z).pts = Ideles.box x z := rfl
@[simp] theorem Test.line_mark (T : Test 𝓜) (x : Idele K) (z : Adele K) (a : K) :
    (T.line x z).mark a = if a ∈ Ideles.box x z then T.y (site x z a) else ⊤ := rfl
end

class MarksSeparate : Prop where
  out (u : Idele K) : inorm u = 1 → (u : Ideles.Class K) ≠ 1 → ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∀ a > (0 : ℝ), ∃ T : Test 𝓜, ∀ᶠ m in atTop,
    ∀ x, inorm x ∈ Set.Icc a b → ∀ z ∈ cube K 1, 2⁻¹ < ‖arch z‖ →
      c ≤ 𝔼 i ∈ range m, dist ((T.line (u * x) z).value m 0 i) ((T.line x z).value m 0 i)

end GaussianFoundations.Theta
end
end

-- Theta/MarkedLine/PolynomialModule.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset Filter
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {ι κ : Type} {A B : Ops K} {k l m D E : ℕ}

def blk (A : Ops K) (k l : ℕ) : Large K := ⟨fun n => .of fun p q => (A.val n (X ^ (l * n ! + q))).coeff (k * n ! + p), by
  have : Short (fun x : Σ n, Fin n ! × Fin n ! => x.1) fun x => l * x.1 ! + x.2.2 := (Short.blocks l).add (Short.block.mono fun x => x.2.2.2.le)
  exact (((TamePoly.pow X this).op A).coeff (k := fun x => k * x.1 ! + x.2.1)).imp fun _ h v n p q => h v ⟨n, p, q⟩⟩

@[simp] theorem blk_val (n p q) : (blk A k l).val n p q = (A.val n (X ^ (l * n ! + q))).coeff (k * n ! + p) := rfl

theorem block_eq {a : Big K κ ι} {r c} (h : ∀ n p q, a n (r, p) (c, q) = (blk A k l).val n p q) : block a r c = blk A k l := by
  have e : (fun n => (a n).submatrix (r, ·) (c, ·)) = (blk A k l).1 := by ext; apply h
  simp [block, e]

theorem index_lt {N : ℕ} (h : l < D) (q : Fin N) : l * N + q < D * N := by nlinarith [q.2]

theorem eventually_lt (A : Ops K) (l : ℕ) : ∀ᶠ k in atTop, ∀ n (q : Fin n !), (A.val n (X ^ (l * n ! + q))).natDegree < k * n ! := by
  have : Short (fun x : Σ n, Fin n ! => x.1) fun x => l * x.1 ! + x.2 := (Short.blocks l).add (Short.block.mono fun x => x.2.2.le)
  obtain ⟨C, h⟩ := ((TamePoly.pow X this).op A).1
  filter_upwards [eventually_gt_atTop C] with k hk n q using (h ⟨n, q⟩).trans_lt (Nat.mul_lt_mul_of_pos_right hk n.factorial_pos)

theorem sum_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (D N : ℕ) : ∑ i ∈ range (D * N), f i = ∑ j ∈ range D, ∑ q : Fin N, f (j * N + q) := by
  induction D with
  | zero => simp
  | succ D h => rw [Nat.succ_mul, sum_range_add, h, sum_range_succ, sum_range (n := N)]

theorem blk_mul (A B : Ops K) (k l : ℕ) : ∀ᶠ D in atTop, blk (A * B) k l = ∑ j ∈ range D, blk A k j * blk B j l := by
  filter_upwards [eventually_lt B l] with D h
  ext n p q
  change (A.val n (B.val n _)).coeff _ = _
  rw [as_sum_range' _ _ (h n q), sum_blocks]
  simp [← smul_X_eq_monomial, Matrix.sum_apply, Matrix.mul_apply, mul_comm]

def eventuallyZeroSequences (_ : LargeMatrices K L) : AddSubgroup (ℕ → L.M) :=
  { carrier := {f | ∀ᶠ k in atTop, f k = 0}
    zero_mem' := .of_forall fun _ => rfl
    neg_mem' h := Eventually.mono h fun _ => neg_eq_zero.2, add_mem' h h' := (Eventually.and h h').mono fun _ h => by simp [h] }

def Pol : Type := eventuallyZeroSequences 𝓜

instance : AddCommGroup (Pol 𝓜) := inferInstanceAs (AddCommGroup (eventuallyZeroSequences 𝓜))

variable {𝓜} {f g : Pol 𝓜}

namespace Pol

def val (f : Pol 𝓜) : ℕ → L.M := Subtype.val f
def mk (f : ℕ → L.M) (h : ∀ᶠ k in atTop, f k = 0) : Pol 𝓜 := ⟨f, h⟩

theorem ext (h : ∀ k, f.val k = g.val k) : f = g := Subtype.ext (funext h)
@[simp] theorem mk_val (f h) : (mk f h : Pol 𝓜).val = f := rfl
@[simp] theorem zero_val : (0 : Pol 𝓜).val k = 0 := rfl
@[simp] theorem add_val : (f + g).val k = f.val k + g.val k := rfl
@[simp] theorem sub_val : (f - g).val k = f.val k - g.val k := rfl
@[simp] theorem sum_val (s : Finset ι) (f : ι → Pol 𝓜) : (∑ i ∈ s, f i).val k = ∑ i ∈ s, (f i).val k :=
  map_sum (AddMonoidHom.mk' (val · k) fun _ _ => rfl) ..

end Pol

def below (D : ℕ) : AddSubgroup (Pol 𝓜) :=
  { carrier := {f | ∀ k, D ≤ k → f.val k = 0}
    zero_mem' _ _ := rfl
    neg_mem' h k e := neg_eq_zero.2 (h k e), add_mem' h h' k e := by simp [h k e, h' k e] }

theorem below_mono (h : f ∈ below D) (e : D ≤ E) : f ∈ below E := fun k l => h k (e.trans l)
@[simp] theorem below_zero : f ∈ below 0 ↔ f = 0 := ⟨fun h => Subtype.ext (funext fun k => h k k.zero_le), fun h => h ▸ zero_mem _⟩
theorem eventually_below (f : Pol 𝓜) : ∀ᶠ D in atTop, f ∈ below D := eventually_forall_ge_atTop.2 f.2

theorem finsum_act (h : f ∈ below D) (a : ℕ → Large K) : ∑ᶠ l, 𝓜.act (a l) (f.val l) = ∑ l ∈ range D, 𝓜.act (a l) (f.val l) :=
  finsum_eq_sum_of_support_subset _ fun l e => by by_contra z; simp [h l (by simpa using z)] at e

instance : SMul (Ops K) (Pol 𝓜) where
  smul A f := .mk (fun k => ∑ᶠ l, 𝓜.act (blk A k l) (f.val l)) <| by
    obtain ⟨D, h⟩ := (eventually_below f).exists
    refine ((range D).eventually_all.2 fun l _ => eventually_lt A l).mono fun k e => (finsum_act h _).trans (sum_eq_zero fun l hl => ?_)
    rw [show blk A k l = 0 by ext n p q; exact coeff_eq_zero_of_natDegree_lt (Nat.lt_add_right _ (e l hl n q)), map_zero]; rfl

theorem smul_val (h : f ∈ below D) (A : Ops K) (k) : (A • f).val k = ∑ l ∈ range D, 𝓜.act (blk A k l) (f.val l) := finsum_act h _

theorem index_inj {N : ℕ} {p q : Fin N} : k * N + p = l * N + q ↔ k = l ∧ p = q := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain e | rfl | e := lt_trichotomy k l
  exacts [absurd (index_lt e p) (by omega), by omega, absurd (index_lt e q) (by omega)]

instance : Module (Ops K) (Pol 𝓜) := .ofMinimalAxioms
  (fun A f g => by
    obtain ⟨D, h, h'⟩ := ((eventually_below f).and (eventually_below g)).exists
    apply Pol.ext; intro; simp [smul_val h, smul_val h', smul_val (add_mem h h'), sum_add_distrib])
  (fun A B f => by
    obtain ⟨D, h⟩ := (eventually_below f).exists
    have e k l : blk (A + B) k l = blk A k l + blk B k l := by ext; simp
    apply Pol.ext; intro; simp only [Pol.add_val, smul_val h, e, map_add, ← sum_add_distrib]; rfl)
  (fun A B f => by
    obtain ⟨D, h⟩ := (eventually_below f).exists
    apply Pol.ext; intro k
    obtain ⟨E, h', e⟩ := ((eventually_below (B • f)).and ((range D).eventually_all.2 fun l _ => blk_mul A B k l)).exists
    simp only [smul_val h', smul_val h, map_sum]
    rw [sum_comm]; refine sum_congr rfl fun l hl => ?_
    simp only [e l hl, map_sum, map_mul]; exact AddMonoidHom.finsetSum_apply ..)
  fun f => by
    apply Pol.ext; intro k
    obtain ⟨D, h, hk⟩ := ((eventually_below f).and (eventually_gt_atTop k)).exists
    rw [smul_val h, sum_eq_single_of_mem k (mem_range.2 hk) fun l _ e => ?_, show blk 1 k k = 1 from ?_, map_one]; rfl
    · ext; simp [Matrix.one_apply, Fin.ext_iff]
    · rw [show blk 1 k l = 0 by ext; simp [index_inj, e.symm], map_zero]; rfl

instance : Module (Polys K) (Pol 𝓜) := .compHom _ times

theorem times_smul (Q : Polys K) (f : Pol 𝓜) : times Q • f = Q • f := rfl

theorem smul_val_congr (h : ∀ n p (q : Fin n !), (A.val n p).coeff (k * n ! + q) = (B.val n p).coeff (l * n ! + q)) (f : Pol 𝓜) :
    (A • f).val k = (B • f).val l := finsum_congr fun j => by rw [show blk A k j = blk B l j by ext; apply h]

theorem smul_val_eq (h : ∀ n p (q : Fin n !), (A.val n p).coeff (k * n ! + q) = p.coeff (l * n ! + q)) (f : Pol 𝓜) : (A • f).val k = f.val l := by
  rw [smul_val_congr (B := 1) h, one_smul]

theorem smul_val_zero (h : ∀ n p (q : Fin n !), (A.val n p).coeff (k * n ! + q) = 0) (f : Pol 𝓜) : (A • f).val k = 0 := by
  rw [smul_val_congr (B := 0) (l := 0) h, zero_smul]; rfl

theorem smul_below (h : ∀ n, ∀ i < D * n !, (A.val n (X ^ i)).natDegree < E * n !) (hf : f ∈ below D) : A • f ∈ below E := fun k hk =>
  (smul_val hf ..).trans <| sum_eq_zero fun l hl => by
    rw [show blk A k l = 0 from ?_, map_zero]; rfl
    ext n p q
    exact coeff_eq_zero_of_natDegree_lt ((h _ _ (index_lt (mem_range.1 hl) q)).trans_le (le_add_right (Nat.mul_le_mul_right _ hk)))

theorem smul_val_mem {Y : L.Sub Unit} (hY : On {𝓜.site}ᶜ Y) (h : ∀ k, (fun _ => f.val k) ∈ Y) (A : Ops K) (k) : (fun _ => (A • f).val k) ∈ Y := by
  obtain ⟨D, e⟩ := (eventually_below f).exists
  convert sum_mem (t := range D) fun l _ => act_mem hY (blk A k l) (h l); simp [smul_val e]

theorem proj_apply (j n) : (proj j : Ops K).val n = part (Ico (j * n !) (j * n ! + n !)) := rfl

@[simp] theorem proj_val (j k) (f : Pol 𝓜) : ((proj j : Ops K) • f).val k = if k = j then f.val k else 0 := by
  split_ifs with h
  · exact smul_val_eq (by simp [proj_apply, h]) f
  · refine smul_val_zero (fun n p q => (coeff_part ..).trans (ite_eq_right ?_)) f
    obtain e | e := lt_or_gt_of_ne h
    · simp [index_lt e q]
    · simp; intro; nlinarith

variable (𝓜)

def poly : (Fin D → L.M) →+ Pol 𝓜 :=
  .mk' (fun x => .mk (fun k => if h : k < D then x ⟨k, h⟩ else 0) ((eventually_ge_atTop D).mono fun _ h => by simp [h.not_gt]))
    fun x y => by apply Pol.ext; intro k; by_cases h : k < D <;> simp [h]

variable {𝓜}

@[simp] theorem poly_val (x) (k : Fin D) : (poly 𝓜 x).val k = x k := by simp [poly]
theorem poly_below (x : Fin D → L.M) : poly 𝓜 x ∈ below D := fun k h => by simp [poly, h.not_gt]

theorem exists_poly (h : f ∈ below D) : ∃ x : Fin D → L.M, poly 𝓜 x = f :=
  ⟨fun k => f.val k, by apply Pol.ext; intro k; simpa [poly] using fun e => (h k e).symm⟩

def mat (A : κ → Ops K) (k : κ → ℕ) (D : ℕ) : Big K κ (Fin D) := fun n => .of fun r c => (blk (A r.1) (k r.1) c.1).val n r.2 c.2

theorem smul_poly (A : Ops K) (x : Fin D → L.M) (k) : (A • poly 𝓜 x).val k = ∑ l : Fin D, 𝓜.act (blk A k l) (x l) := by
  simp [smul_val (poly_below x), sum_range]

@[simp] theorem op_mat [Fintype κ] (A : κ → Ops K) (k x r) : op 𝓜 (mat A k D) x r = (A r • poly 𝓜 x).val (k r) := by
  rw [smul_poly, op_apply]; congr! 3; exact block_eq fun _ _ _ => rfl

@[simp] theorem op_taylor (b : K) (x k) : op 𝓜 (Theta.taylor b m D) x k = (aff b 1 • poly 𝓜 x).val k := by
  rw [smul_poly, op_apply]; congr! 3
  exact block_eq fun _ _ _ => by simp [Theta.taylor, index, add_comm (C b), coeff_X_add_C_pow, mul_comm]

end GaussianFoundations.Theta.Jet
end
end

-- Theta/MarkedLine/HermiteInterpolation.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset
open scoped Nat Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {k m D : ℕ} {f g : Pol 𝓜} {a b c : K}
  {Q R U : Polys K} {S : Finset K} {Y : L.Sub Unit}

def T (b : K) : Polys K := pw (X - C b)

def van (S : Finset K) (m : ℕ) : Polys K := ∏ b ∈ S, T b ^ m

theorem T_pow_val (b : K) (m n) : (T b ^ m).val n = (X - C b) ^ (m * n !) := (pow_mul' ..).symm

theorem isCoprime_van (h : a ∉ S) (m) : IsCoprime (van S m) (T a) := .prod_left fun _ e =>
  (isCoprime_factorialPower (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (ne_of_mem_of_not_mem e h)).isUnit)).pow_left

theorem van_erase (h : a ∈ S) (m) : T a ^ m * van (S.erase a) m = van S m := mul_prod_erase S (T · ^ m) h

theorem exists_inv (h : IsCoprime Q (T a)) (m : ℕ) : ∃ U, IsCoprime U (T a) ∧ T a ^ m ∣ U * Q - 1 := by
  obtain ⟨u, v, e⟩ := h.pow_right (n := m + 1)
  exact ⟨u, ⟨Q, v * T a ^ m, by linear_combination e⟩, -v * T a, by linear_combination e⟩

theorem shift_val (m k) (f : Pol 𝓜) : (T (0 : K) ^ m • f).val k = if m ≤ k then f.val (k - m) else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := exists_add_of_le h
    refine smul_val_eq (A := times _) (fun n p q => ?_) f
    rw [times_val, T_pow_val]; simp [coeff_X_pow_mul', add_mul, add_assoc]
  · refine smul_val_zero (A := times _) (fun n p q => ?_) f
    rw [times_val, T_pow_val]; simp [coeff_X_pow_mul', (index_lt (not_le.1 h) q).not_ge]

theorem aff_aff (a c a' c' : K) (f : Pol 𝓜) : aff a c • aff a' c' • f = aff (a' + c' * a) (c' * c) • f := by
  rw [← mul_smul]; exact congrArg (· • f) (ops_ext fun n p => by simp [comp_assoc, mul_add, add_assoc, mul_assoc])

@[simp] theorem aff_id (f : Pol 𝓜) : aff (0 : K) 1 • f = f := by rw [show aff (0 : K) 1 = 1 from ops_ext (by simp), one_smul]

abbrev back (a c : K) : Ops K := aff (-a / c) c⁻¹

theorem back_aff (h : c ≠ 0) (a : K) (f : Pol 𝓜) : back a c • aff a c • f = f := by simp [aff_aff, mul_div_cancel₀, h]
theorem aff_back (h : c ≠ 0) (a : K) (f : Pol 𝓜) : aff a c • back a c • f = f := by simp [aff_aff, div_eq_inv_mul, h]

theorem aff_T {z} (h : a + c * b = z) (m : ℕ) (f : Pol 𝓜) : aff a c • T z ^ m • f = T b ^ m • pw (C c) ^ m • aff a c • f := by
  simp only [← times_smul, ← mul_smul]
  refine congrArg (· • f) (ops_ext fun n p => ?_)
  have : C a + C c * X - C z = (X - C b) * C c := by rw [← h, C_add, C_mul]; ring
  change (((X - C z) ^ n !) ^ m * p).comp (C a + C c * X) = ((X - C b) ^ n !) ^ m * ((C c ^ n !) ^ m * p.comp (C a + C c * X))
  simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, this, mul_pow, mul_assoc]

theorem aff_below (h : f ∈ below D) (a c : K) : aff a c • f ∈ below D := by
  refine smul_below (fun n i e => lt_of_le_of_lt ?_ e) h
  rw [aff_val, X_pow_comp]
  exact (natDegree_pow_le_of_le i (m := 1) (by compute_degree)).trans (by simp)

theorem aff_below_iff (h : c ≠ 0) (a : K) : aff a c • f ∈ below D ↔ f ∈ below D :=
  ⟨fun e => back_aff h a f ▸ aff_below e _ _, fun e => aff_below e _ _⟩

theorem T_below : T a ^ m • f ∈ below D ↔ f ∈ below (D - m) := by
  rw [← aff_below_iff one_ne_zero a, aff_T (b := 0) (by simp), ← aff_below_iff one_ne_zero a (f := f), map_one, map_one, one_pow, one_smul]
  refine ⟨fun h k e => by simpa [shift_val] using h (k + m) (by omega), fun h k e => ?_⟩
  simp [shift_val, h (k - m) (by omega)]

theorem van_below : van S m • f ∈ below D ↔ f ∈ below (D - m * #S) := by
  induction S using Finset.cons_induction generalizing D with
  | empty => simp [van]
  | cons a S h ih => rw [van, prod_cons, mul_smul, T_below, ← van, ih, card_cons, Nat.sub_sub, mul_add_one, add_comm]

def mult (Q : Polys K) : Submodule (Polys K) (Pol 𝓜) := LinearMap.range (LinearMap.lsmul _ _ Q)

theorem mem_mult : f ∈ mult Q ↔ ∃ g : Pol 𝓜, Q • g = f := .rfl
theorem mult_of_dvd (h : Q ∣ R) (f : Pol 𝓜) : R • f ∈ mult Q := h.elim fun U e => mem_mult.2 ⟨U • f, by rw [e, mul_smul]⟩
theorem van_mult (h : a ∈ S) (m) (f : Pol 𝓜) : van S m • f ∈ mult (T a ^ m) := mult_of_dvd ⟨_, (van_erase h m).symm⟩ f

theorem inv_smul_sub (h : R ∣ U * Q - 1) (f : Pol 𝓜) : U • Q • f - f ∈ mult R := by simpa [sub_smul, mul_smul] using mult_of_dvd h f
theorem smul_inv_sub (h : R ∣ U * Q - 1) (f : Pol 𝓜) : Q • U • f - f ∈ mult R := inv_smul_sub (mul_comm U Q ▸ h) f

theorem solve (h : R ∣ U * Q - 1) (e : f - U • g ∈ mult R) : Q • f - g ∈ mult R := by
  simpa [smul_sub] using add_mem (Submodule.smul_mem _ Q e) (smul_inv_sub h g)

theorem aff_mult {z} (e : a + c * b = z) (h : f ∈ mult (T z ^ m)) : aff a c • f ∈ mult (T b ^ m) := by
  obtain ⟨g, rfl⟩ := mem_mult.1 h; rw [aff_T e]; exact mult_of_dvd dvd_rfl _

theorem mult_iff_jet (hc : c ≠ 0) : f ∈ mult (T a ^ m) ↔ ∀ k < m, (aff a c • f).val k = 0 := by
  refine ⟨fun h k l => ?_, fun h => ?_⟩
  · obtain ⟨g, e⟩ := mem_mult.1 (aff_mult (a := a) (c := c) (b := 0) (by simp) h)
    simp [← e, shift_val, l.not_ge]
  rw [← back_aff hc a f]
  generalize aff a c • f = g at h
  refine aff_mult (z := 0) (by ring) (mem_mult.2 ⟨.mk (fun k => g.val (k + m)) ((eventually_below g).mono fun k h => h _ (k.le_add_right m)), ?_⟩)
  apply Pol.ext; intro k; rw [shift_val]; split_ifs with e
  exacts [by simp [e], (h k (not_le.1 e)).symm]

theorem sub_mult_iff (hc : c ≠ 0) : f - g ∈ mult (T a ^ m) ↔ ∀ k < m, (aff a c • f).val k = (aff a c • g).val k := by
  simp [mult_iff_jet hc, smul_sub, sub_eq_zero]

theorem mult_van (h : ∀ a ∈ S, f ∈ mult (T a ^ m)) : f ∈ mult (van S m) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨f, one_smul ..⟩
  | cons a S ha ih =>
    obtain ⟨g, e⟩ := mem_mult.1 (ih fun b e => h b (by simp [e]))
    obtain ⟨g', e'⟩ := mem_mult.1 (h a (by simp))
    obtain ⟨u, v, z⟩ := (isCoprime_van ha m).pow_right (n := m)
    refine mem_mult.2 ⟨u • g' + v • g, ?_⟩
    rw [van, prod_cons, ← van]
    linear_combination (norm := module) (u * van S m) • e' + (v * T a ^ m) • e + z • f

theorem eq_zero_of_mult (hf : f ∈ below (m * #S)) (h : ∀ a ∈ S, f ∈ mult (T a ^ m)) : f = 0 := by
  obtain ⟨g, rfl⟩ := mem_mult.1 (mult_van h)
  rw [van_below, Nat.sub_self, below_zero] at hf; rw [hf, smul_zero]

def rem (a c : K) (m : ℕ) (f : Pol 𝓜) : Pol 𝓜 := back a c • poly 𝓜 fun k : Fin m => (aff a c • f).val k

theorem rem_below : rem a c m f ∈ below m := aff_below (poly_below _) _ _
theorem rem_sub (hc : c ≠ 0) (a m) (f : Pol 𝓜) : rem a c m f - f ∈ mult (T a ^ m) :=
  (sub_mult_iff hc).2 fun k h => by rw [rem, aff_back hc]; exact poly_val _ ⟨k, h⟩

theorem exists_solve (h : IsCoprime Q (T a)) (m : ℕ) (g : Pol 𝓜) : ∃ f ∈ below m, Q • f - g ∈ mult (T a ^ m) :=
  (exists_inv h m).elim fun _ e => ⟨_, rem_below, solve e.2 (rem_sub one_ne_zero ..)⟩

def numer (m : ℕ) (h : S → Pol 𝓜) : Pol 𝓜 := ∑ b : S, van (S.erase b) m • h b

theorem numer_below {h : S → Pol 𝓜} (e : ∀ b, h b ∈ below m) : numer m h ∈ below (m * #S) := sum_mem fun b _ =>
  van_below.2 (below_mono (e b) (by rw [← card_erase_add_one b.2, mul_add_one]; omega))

theorem hermite (m : ℕ) (g : S → Pol 𝓜) : ∃ h : S → Pol 𝓜, (∀ b, h b ∈ below m) ∧ ∀ a : S, numer m h - g a ∈ mult (T a.1 ^ m) := by
  choose h hb e using fun a : S => exists_solve (isCoprime_van (notMem_erase a.1 S) m) m (g a)
  refine ⟨h, hb, fun a => ?_⟩
  rw [numer, ← sum_erase_add _ _ (mem_univ a), add_sub_assoc]
  exact add_mem (sum_mem fun b z => van_mult (mem_erase.2 ⟨fun e => ne_of_mem_erase z (Subtype.ext e.symm), a.2⟩) ..) (e a)

theorem exists_numer (hf : f ∈ below (m * #S)) : ∃ h : S → Pol 𝓜, (∀ b, h b ∈ below m) ∧ numer m h = f :=
  (hermite m fun _ => f).imp fun _ h => ⟨h.1, sub_eq_zero.1 (eq_zero_of_mult (sub_mem (numer_below h.1) hf) fun a e => h.2 ⟨a, e⟩)⟩

def valued (Y : L.Sub Unit) : Submodule (Polys K) (Pol 𝓜) :=
  { carrier := {f | ∀ (A : Ops K) k, (fun _ => (A • f).val k) ∈ Y}
    zero_mem' := by simp, add_mem' h h' A k := by rw [smul_add]; exact add_mem (h A k) (h' A k)
    smul_mem' Q f h A k := by rw [← times_smul, ← mul_smul]; exact h _ k }

theorem smul_valued (h : f ∈ valued Y) (A : Ops K) : A • f ∈ valued Y := fun B k => by rw [← mul_smul]; exact h _ k

theorem mem_valued (hY : On {𝓜.site}ᶜ Y) : f ∈ valued Y ↔ ∀ k, (fun _ => f.val k) ∈ Y :=
  ⟨fun h => by simpa using h 1, smul_val_mem hY⟩

theorem poly_valued (hY : On {𝓜.site}ᶜ Y) {x} : poly 𝓜 x ∈ valued Y ↔ x ∈ Y.pow (Fin D) := by
  rw [mem_valued hY, Lin.Sub.mem_pow]
  exact ⟨fun h k => by simpa using h k, fun h k => by by_cases e : k < D <;> simp [poly, e, h]⟩

def obeys (Y : L.Sub Unit) (b : K) (m : ℕ) : Submodule (Polys K) (Pol 𝓜) := valued Y ⊔ mult (T b ^ m)

@[simp] theorem obeys_top : f ∈ obeys ⊤ b m := Submodule.mem_sup_left fun _ _ => trivial
theorem obeys_of_mult (h : f ∈ mult (T b ^ m)) : f ∈ obeys Y b m := Submodule.mem_sup_right h

theorem smul_obeys {A : Ops K} (hA : ∀ g : Pol 𝓜, g ∈ mult (T a ^ m) → A • g ∈ mult (T b ^ m)) (h : f ∈ obeys Y a m) : A • f ∈ obeys Y b m := by
  obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.1 h
  rw [smul_add]; exact Submodule.add_mem_sup (smul_valued hf A) (hA g hg)

theorem obeys_iff_jet (hY : On {𝓜.site}ᶜ Y) (hc : c ≠ 0) : f ∈ obeys Y a m ↔ ∀ k < m, (fun _ => (aff a c • f).val k) ∈ Y := by
  refine ⟨fun h k l => ?_, fun h => ?_⟩
  · obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.1 h
    simpa [(mult_iff_jet hc).1 hg k l] using hf (aff a c) k
  · rw [← sub_sub_cancel (rem a c m f) f]
    exact Submodule.sub_mem_sup (smul_valued ((poly_valued hY).2 (Lin.Sub.mem_pow.2 fun k => h k k.2)) _) (rem_sub hc ..)

theorem smul_obeys_iff (h : IsCoprime Q (T a)) : Q • f ∈ obeys Y a m ↔ f ∈ obeys Y a m := by
  obtain ⟨U, -, e⟩ := exists_inv h m
  exact ⟨fun h => by simpa using sub_mem (Submodule.smul_mem _ U h) (obeys_of_mult (inv_smul_sub e f)), Submodule.smul_mem _ Q⟩

end GaussianFoundations.Theta.Jet
end
end

-- Theta/MarkedLine/DifferentialOperators.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset
open scoped Nat Classical
variable {K : Type} [Field K] {k m D M : ℕ} {a b c z : K} {p : K[X]}

section
variable {A : Module.End K K[X]}

def diffOp (A : Module.End K K[X]) (M : ℕ) : Module.End K K[X] :=
  ∑ l ∈ range M, ∑ j ∈ range M, .mulLeft K (part (range M) (A (X ^ l) * (-X) ^ j)) ∘ₗ hasseDeriv j ∘ₗ hasseDeriv l

theorem diffOp_apply : diffOp A M p = ∑ l ∈ range M, ∑ j ∈ range M, part (range M) (A (X ^ l) * (-X) ^ j) * hasseDeriv j (hasseDeriv l p) := by
  simp only [diffOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

theorem dvd_part (M) (p : K[X]) : X ^ M ∣ part (range M) p - p := X_pow_dvd_iff.2 fun _ h => by simp [h]

theorem dvd_taylor (M) (p : K[X]) : X ^ M ∣ ∑ j ∈ range M, (-X) ^ j * hasseDeriv j p - C (p.coeff 0) := X_pow_dvd_iff.2 fun i h => by
  have e j : ((-X) ^ j * hasseDeriv j p).coeff i = ((-1) ^ j * i.choose j : ℤ) * p.coeff i := by
    rw [show (-X : K[X]) = C (-1) * X by simp, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with e
    exacts [by simp [hasseDeriv_coeff, e, mul_assoc], by simp [Nat.choose_eq_zero_of_lt (not_le.1 e)]]
  simp only [coeff_sub, finsetSum_coeff, e, ← sum_mul, ← Int.cast_sum]
  rw [eventually_constant_sum (N := i + 1) (fun j e => by simp [Nat.choose_eq_zero_of_lt e]) h, Int.alternating_sum_range_choose, coeff_C]
  split <;> simp [*]

theorem dvd_diffOp_sub (h : ∀ l p, X ^ l ∣ p → X ^ l ∣ A p) : X ^ M ∣ diffOp A M p - A p := by
  have e := h _ _ (dvd_part M p)
  rw [map_sub, ← AdjoinRoot.mk_eq_mk] at e
  rw [← AdjoinRoot.mk_eq_mk, ← e, diffOp_apply, show part (range M) p = ∑ l ∈ range M, p.coeff l • X ^ l by simp [part, smul_X_eq_monomial]]
  simp only [map_sum, map_mul, fun p : K[X] => AdjoinRoot.mk_eq_mk.2 (dvd_part M p)]
  refine sum_congr rfl fun l _ => ?_
  have := AdjoinRoot.mk_eq_mk.2 (dvd_taylor M (hasseDeriv l p))
  simp only [map_sum, map_mul] at this
  simp only [mul_assoc, ← mul_sum, this, A.map_smul]
  simp [hasseDeriv_coeff, smul_eq_C_mul, mul_comm]

theorem dvd_hasseDeriv [CharZero K] {G : K[X]} (h : G ^ m ∣ p) (j) : G ^ (m - j) ∣ hasseDeriv j p := by
  have := pow_sub_dvd_iterate_derivative_of_pow_dvd j h
  rwa [← factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul, ← C_eq_natCast, dvd_C_mul (mod_cast j.factorial_ne_zero)] at this

theorem dvd_diffOp [CharZero K] {G : K[X]} (h : ∀ l p, X ^ l ∣ p → X ^ l ∣ A p) (e : G ^ m ∣ p) : G ^ (m - M) ∣ diffOp A M p := by
  rw [diffOp_apply]; refine dvd_sum fun l _ => dvd_sum fun j _ => ?_
  obtain z | z := le_total (l + j) M
  · exact ((pow_dvd_pow G (by omega)).trans (dvd_hasseDeriv (dvd_hasseDeriv e l) j)).mul_left _
  have : X ^ (l + j) ∣ A (X ^ l) * (-X) ^ j := by rw [pow_add]; exact mul_dvd_mul (h _ _ dvd_rfl) (pow_dvd_pow_of_dvd (by simp) _)
  rw [show part (range M) (A (X ^ l) * (-X) ^ j) = 0 by ext i; simpa using fun e => X_pow_dvd_iff.1 this i (by omega)]; simp

theorem natDegree_diffOp : (diffOp A M p).natDegree ≤ M + p.natDegree := by
  rw [diffOp_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun l _ => natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le_of_le ?_ ?_
  · exact natDegree_le_iff_coeff_eq_zero.2 fun i h => by simp [h.not_gt]
  · have := natDegree_hasseDeriv_le p l; have := natDegree_hasseDeriv_le (hasseDeriv l p) j; omega

end

variable [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {f g : Pol 𝓜} {A B : Ops K}

def Triangular (a b : K) (A : Ops K) : Prop := ∀ n l p, (X - C a) ^ l ∣ p → (X - C b) ^ l ∣ A.val n p

theorem Triangular.trans (h : Triangular a b A) (h' : Triangular b c B) : Triangular a c (B * A) := fun n l p e => h' n l _ (h n l p e)
theorem triangular_times (Q : Polys K) : Triangular a a (times Q) := fun _ _ _ h => h.mul_left _

theorem triangular_aff (h : a + c * b = z) : Triangular z b (aff a c) := by
  rintro n l _ ⟨p, rfl⟩
  rw [aff_val, mul_comp, pow_comp]
  exact (pow_dvd_pow_of_dvd ⟨C c, by simp [← h]; ring⟩ _).mul_right _

theorem triangular_proj (j) : Triangular (0 : K) 0 (proj j) := fun n l p => by simp +contextual [X_pow_dvd_iff, proj_apply]

theorem smul_mult (h : ∀ n p, (X - C b) ^ (m * n !) ∣ A.val n p) (f : Pol 𝓜) : A • f ∈ mult (T b ^ m) :=
  (mult_iff_jet one_ne_zero).2 fun k e => by
    rw [← mul_smul]; refine smul_val_zero (fun n p q => X_pow_dvd_iff.1 ?_ _ (index_lt e q)) f
    simpa using triangular_aff (a := b) (c := 1) (b := 0) (by simp) n _ _ (h n p)

def diff (A : Ops K) (k : ℕ) : Ops K := ⟨fun n => diffOp (A.val n) (k * n !), fun h => by
  simp only [diffOp_apply]
  exact .sum (.blocks k) fun e l hl => .sum (.blocks k) fun e' j hj =>
    (((TamePoly.pow X (hl.comp e')).op A).mul (.pow _ hj)).part.mul ((((h.comp e).deriv hl).comp e').deriv hj)⟩

theorem diff_val (n) : (diff A k).val n = diffOp (A.val n) (k * n !) := rfl

theorem diff_below (h : f ∈ below D) : diff A k • f ∈ below (D + k) :=
  smul_below (fun n i e => by rw [diff_val]; exact natDegree_diffOp.trans_lt (by simp; linarith)) h

theorem diff_sub (h : Triangular 0 0 A) (k) (f : Pol 𝓜) : diff A k • f - A • f ∈ mult (T (0 : K) ^ k) := by
  rw [← sub_smul]; refine smul_mult (fun n p => ?_) f
  rw [C_0, sub_zero]; exact dvd_diffOp_sub (A := A.val n) (by simpa using h n)

theorem diff_mult (h : Triangular 0 0 A) (k) (e : f ∈ mult (T b ^ m)) : diff A k • f ∈ mult (T b ^ (m - k)) := by
  obtain ⟨g, rfl⟩ := mem_mult.1 e
  rw [← times_smul, ← mul_smul]; refine smul_mult (fun n p => ?_) g
  rw [Nat.sub_mul, Ops.mul_val, diff_val, times_val, T_pow_val]; exact dvd_diffOp (by simpa using h n) (dvd_mul_right ..)

def Reach (a : K) (f : Pol 𝓜) (b : K) (g : Pol 𝓜) : Prop := ∃ A : Ops K, Triangular a b A ∧ A • f = g

theorem Reach.refl (a : K) (f : Pol 𝓜) : Reach a f a f := ⟨1, fun _ _ _ h => h, one_smul ..⟩
theorem Reach.op (h : Reach a f b g) (e : Triangular b c A) : Reach a f c (A • g) :=
  h.elim fun _ h => ⟨_, h.1.trans e, by rw [mul_smul, h.2]⟩
theorem Reach.smul (h : Reach a f b g) (Q : Polys K) : Reach a f b (Q • g) := h.op (triangular_times Q)
theorem Reach.aff (h : Reach a f b g) (c : K) : Reach a f 0 (aff b c • g) := h.op (triangular_aff (by simp))
theorem Reach.back (h : Reach a f 0 g) (b c : K) : Reach a f b (back b c • g) := h.op (triangular_aff (by ring))

def sols (X : Line 𝓜) (m : ℕ) : Submodule (Polys K) (Pol 𝓜) := ⨅ b, obeys (X.mark b) b m

theorem mem_sols {X : Line 𝓜} : f ∈ sols X m ↔ ∀ b, f ∈ obeys (X.mark b) b m := Submodule.mem_iInf _

theorem exists_section {X : Line 𝓜} (ha : a ∈ X.unmarkedPoints) (hf : f ∈ sols X m) (hD : f ∈ below D) (h : Reach a f a g) (k : ℕ) :
    ∃ s ∈ sols X m, s ∈ below (D + k * #X.pts) ∧ s - g ∈ mult (T a ^ k) ∧ ∀ b ∈ X.pts.erase a, s ∈ mult (T b ^ k) := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨ha, top⟩ := X.mem_unmarkedPoints.1 ha
  obtain ⟨U, -, hU⟩ := exists_inv (isCoprime_van (notMem_erase a X.pts) k) k
  let B := aff a 1 * (times U * (A * back a 1))
  have hB : Triangular 0 0 B := (((triangular_aff (by ring)).trans hA).trans (triangular_times U)).trans (triangular_aff (by simp))
  refine ⟨van (X.pts.erase a) k • back a 1 • diff B k • aff a 1 • f, mem_sols.2 fun b => ?_, ?_, solve hU ?_, fun b e => van_mult e ..⟩
  · by_cases e : b ∈ X.pts.erase a; swap
    · rw [show X.mark b = ⊤ by by_cases z : b = a; exacts [z ▸ top, X.mark_eq_top (by simpa [z] using e)]]; exact obeys_top
    simp only [← times_smul, ← mul_smul]
    refine smul_obeys (fun g h => ?_) (mem_sols.1 hf b)
    simp only [mul_smul, times_smul]
    have : back a 1 • diff B k • aff a 1 • g ∈ mult (T b ^ (m - k)) := aff_mult (z := b - a) (by ring) (diff_mult hB k (aff_mult (by ring) h))
    obtain ⟨s, z⟩ := mem_mult.1 this
    rw [← z, smul_smul, ← van_erase e, mul_right_comm, ← pow_add]
    exact mult_of_dvd ((pow_dvd_pow _ (by omega)).mul_right _) _
  · exact van_below.2 (below_mono (aff_below (diff_below (aff_below hD _ _)) _ _) (by rw [← card_erase_add_one ha, mul_add_one]; omega))
  · have : back a 1 • _ ∈ mult (T a ^ k) := aff_mult (by ring) (diff_sub hB k (aff a 1 • f))
    simpa only [B, smul_sub, mul_smul, back_aff one_ne_zero, times_smul] using this

end GaussianFoundations.Theta.Jet
end
end

-- Theta/MarkedLine/CauchyMatrix.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Jet
open Polynomial Finset
open scoped Nat Classical
variable {K : Type} [Field K]

theorem coeff_of_dvd {d : K} {p : K[X]} {M E e k : ℕ} (hd : d ≠ 0) (h : X ^ M ∣ p * (X + C d) ^ (e + 1) - X ^ E) (hk : k < M) :
    p.coeff k = if E ≤ k then (-1) ^ (k - E) * (e + (k - E)).choose (k - E) * d⁻¹ ^ (e + (k - E) + 1) else 0 := by
  have z := congrArg (PowerSeries.rescale (-d⁻¹)) (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one K e)
  rw [map_one, map_mul, map_pow, show PowerSeries.rescale (-d⁻¹) (1 - .X) = .C d⁻¹ * (.X + .C d) by
    rw [mul_add, ← map_mul]; simp [hd, add_comm], mul_pow, ← map_pow, ← mul_assoc] at z
  obtain ⟨q, h⟩ := h
  replace h := congrArg ((↑) : K[X] → PowerSeries K) h
  push_cast at h
  have key (s) (z : s * (.X + .C d) ^ (e + 1) = 1) : .X ^ M ∣ (p : PowerSeries K) - .X ^ E * s :=
    ⟨q * s, by linear_combination s * h - (p : PowerSeries K) * z⟩
  have := PowerSeries.X_pow_dvd_iff.1 (key _ z) k hk
  rw [map_sub, sub_eq_zero, coeff_coe] at this
  rw [this, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul_C, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Nat.choose_symm_add]
  congr 1; ring

variable [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} (S : Finset K) (ρ : K) (m α : ℕ)

def unit (a : K) : Polys K := (exists_inv (isCoprime_van (notMem_erase a S) α) m).choose

theorem unit_spec (a : K) : IsCoprime (unit S m α a) (T a) ∧ T a ^ m ∣ unit S m α a * van (S.erase a) α - 1 :=
  (exists_inv (isCoprime_van (notMem_erase a S) α) m).choose_spec

def jets : Pol 𝓜 →+ (S × Fin m → L.M) := .mk' (fun f p => (aff p.1.1 ρ • unit S m α p.1 • f).val p.2) fun _ _ => by ext; simp

variable {S ρ m α}

theorem jets_apply (f : Pol 𝓜) (p) : jets S ρ m α f p = (aff p.1.1 ρ • unit S m α p.1 • f).val p.2 := rfl

theorem level_apply (n) (Q : Polys K) : Polys.level n Q = Q.val n := rfl

theorem block_cauchy (hρ : ρ ≠ 0) (a b : S) (k : Fin m) (l : Fin α) :
    block (cauchy S ρ m α) (a, k) (b, l) = blk (aff a.1 ρ * times (unit S m α a * van (S.erase b) α) * back b.1 ρ) k l := by
  refine block_eq fun n p q => ?_
  have hk : index (k, p) < m * n ! := index_lt k.2 p
  have hl : index (l, q) < α * n ! := index_lt l.2 q
  have lin : (C (-b.1 / ρ) + C ρ⁻¹ * X).comp (C a.1 + C ρ * X) = X + C ((a.1 - b.1) / ρ) := Polynomial.funext fun x => by simp; field_simp; ring
  have dvd {Q : Polys K} (h : T a.1 ^ m ∣ Q) : X ^ (m * n !) ∣ (Polys.level n Q).comp (C a.1 + C ρ * X) := by
    have := map_dvd (Polys.level n) h
    rw [level_apply, T_pow_val] at this
    simpa using triangular_aff (show a.1 + ρ * 0 = a by simp) n _ _ this
  simp only [cauchy, Matrix.of_apply, blk_val, Ops.mul_val, aff_val, times_val]
  rw [mul_comp, X_pow_comp, pow_comp, lin]
  rw [show k * n ! + p = index (k, p) from rfl, show l * n ! + q = index (l, q) from rfl]
  generalize index (k, p) = i, index (l, q) = j at *
  by_cases e : a = b
  · have := X_pow_dvd_iff.1 ((dvd (unit_spec S m α a).2).mul_right (X ^ j)) i hk
    rw [map_sub, map_one, sub_comp, one_comp, sub_mul, one_mul, coeff_sub, sub_eq_zero, coeff_X_pow, level_apply] at this
    rw [← e, ite_eq_left rfl, sub_self, zero_div, C_0, add_zero]; exact this.symm
  have h : T a.1 ^ m ∣ unit S m α a * van (S.erase b) α * T b.1 ^ α - T a.1 ^ α := by
    convert (unit_spec S m α a).2.mul_right (T a.1 ^ α) using 1
    linear_combination unit S m α a * (van_erase b.2 α - van_erase a.2 α)
  generalize unit S m α a * van (S.erase b) α = Q at *
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hl
  have t (b : K) : (Polys.level n (T b ^ α)).comp (C a.1 + C ρ * X) * C ρ⁻¹ ^ (α * n !) = (X + C ((a.1 - b) / ρ)) ^ (α * n !) := by
    rw [level_apply, T_pow_val, pow_comp, ← mul_pow]
    congr 1; exact Polynomial.funext fun x => by simp; field_simp; ring
  replace h := (dvd h).mul_right (C ρ⁻¹ ^ (α * n !))
  rw [map_sub, map_mul, sub_comp, mul_comp, sub_mul, mul_assoc, t, t, sub_self, zero_div, C_0, add_zero] at h
  rw [ite_eq_right e, coeff_of_dvd (e := r) (E := α * n !) (div_ne_zero (sub_ne_zero.2 (Subtype.val_injective.ne e)) hρ) (by rwa [mul_assoc, ← pow_add, ← add_assoc, ← hr]) hk]
  obtain z | z := lt_or_ge i (α * n !)
  · simp [z, z.not_ge]
  · simp [z, z.not_gt, show i - j = r + (i - α * n !) + 1 by omega]

theorem op_cauchy (hρ : ρ ≠ 0) (x) :
    op 𝓜 (cauchy S ρ m α) x = jets S ρ m α (numer α fun b : S => back b.1 ρ • poly 𝓜 fun l => x (b, l)) := by
  ext ⟨a, k⟩
  simp only [op_apply, Fintype.sum_prod_type, block_cauchy hρ, jets_apply, numer, Finset.smul_sum, Pol.sum_val]
  refine sum_congr rfl fun b _ => (smul_poly _ (fun l => x (b, l)) _).symm.trans ?_
  simp only [mul_smul, times_smul]

theorem mem_fractions (hρ : ρ ≠ 0) {y} : y ∈ fractions 𝓜 S ρ m α ↔ ∃ f : Pol 𝓜, f ∈ below (α * #S) ∧ jets S ρ m α f = y := by
  simp only [fractions, Theta.mem_image, op_cauchy hρ]
  refine ⟨fun ⟨x, _, e⟩ => ⟨_, numer_below fun _ => aff_below (poly_below _) _ _, e⟩, ?_⟩
  rintro ⟨f, hf, rfl⟩
  obtain ⟨h, d, rfl⟩ := exists_numer hf
  choose x e using fun b => exists_poly (aff_below (d b) b.1 ρ)
  exact ⟨fun p => x p.1 p.2, trivial, by simp only [e, back_aff hρ]⟩

end GaussianFoundations.Theta.Jet
end
end

-- Motives/Readings/Splitting/Defs.lean
section
namespace GaussianFoundations.Motives

class GaussianBits : Prop where
  out : ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (B : Statement.BitPermutationGraphs L),
    (∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ)) ∧ (Neutral : Class L).HasSwaps ∧ HasReadings L

end GaussianFoundations.Motives
end

