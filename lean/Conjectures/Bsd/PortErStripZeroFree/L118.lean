import Conjectures.Bsd.PortErStripZeroFree.L117

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Assembly/Ideals.lean
section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Filter MeasureTheory Set NumberField IsDedekindDomain
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

theorem basics : Basics where
  embedding _ _ := inferInstance
  semisimplify _ _ _ _ _ := Calculus.semisimplify
  good _ _ _ _ S := ⟨Links.eventually_good, S.eventually_goodAt, fun 𝔭 => ⟨_, Ideals.isFrobAt_frobAt 𝔭⟩⟩
  motives k _ _ _ S ι := by
    choose U e using fun u : {u // u ∈ pieces k.fixingSubgroup (S.char ι)} => Links.mem_pieces.1 u.2
    refine ⟨(pieces _ _).attach.map U, fun σ => ?_⟩
    have t u : ((U u).ρ σ).trace = u.1 σ := by rw [← e]; simp
    have h := congrFun (Characters.sum_pieces (S.isChar ι)) σ
    rw [Pi.multiset_sum_apply] at h
    simp only [Multiset.map_map, Function.comp_def, t]
    rw [Multiset.attach_map_val' _ fun u : GalQ → ℂ => u σ, h]
    simp [GaloisData.char, GaloisData.f]

theorem GaloisData.exists_basis (S : GaloisData k ℓ) (h : 0 < S.r) : ∃ (s : ℕ) (b : GalQ → Fin s → ℤ_[ℓ]), S.IsBasis b :=
  let ⟨_, o, _⟩ := Links.exists_coefs h
  ⟨_, _, Links.isBasis o⟩

namespace Tower
variable (T : Tower D Z)

theorem selects {p : Nat.Primes} {v τ} {𝔭 : HeightOneSpectrum (𝓞 k)} (e : primeOf 𝔭 = p) (l : Motives.inertia p ≤ k.fixingSubgroup)
    (s : Systems.Selects τ 𝔭) (i : τ⁻¹ * T.galois (T.θ (p, v)) ∈ Motives.inertia p) : ∃ g : T.above k, T.Selects (p, v) 𝔭 g := by
  have pow (n : ℕ) : (τ ^ n)⁻¹ * T.galois (T.θ (p, v) ^ n) ∈ Motives.inertia p := by
    rw [← QuotientGroup.eq] at i ⊢; rw [map_pow, QuotientGroup.mk_pow, QuotientGroup.mk_pow, i]
  have mem (n : ℕ) : T.galois (T.θ (p, v) ^ n) ∈ k.fixingSubgroup ↔ degOf 𝔭 ∣ n := by
    rw [← s.pow_mem, ← mul_mem_cancel_right (y := τ ^ n) (l (pow n)), mul_inv_cancel_left]
  exact ⟨⟨Z.phase (T.θ (p, v) ^ degOf 𝔭), Z.pos_phase _, (Packets.galois_phase T _).symm.subst (motive := (· ∈ k.fixingSubgroup)) ((mem _).2 dvd_rfl)⟩,
    degOf 𝔭, ⟨⟨Ideals.degOf_pos 𝔭, (mem _).2 dvd_rfl⟩, fun n h => Nat.le_of_dvd h.1 ((mem n).1 h.2)⟩, by rw [Ideals.normOf_eq, e], rfl, _, s.isFrobAt, pow _⟩

theorem forIdeals (k : IntermediateField ℚ Qbar) [NumberField k] : T.ForIdeals k := by
  have large {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → Q p) : ∀ᶠ p : Nat.Primes in cofinite, Q p :=
    (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ h)).mono fun p h => h p.2
  have u := inertia_le_of_isOpen k.fixingSubgroup_isOpen
  refine ⟨fun σ => ?_, ?_, ?_, fun {ℓ _ S ι U w π} r => ?_⟩
  · obtain ⟨z, e⟩ := T.surjective σ
    rw [← Packets.galois_phase T] at e
    exact ⟨⟨Z.phase z, Z.pos_phase z, e.symm.subst (motive := (· ∈ k.fixingSubgroup)) σ.2⟩, e⟩
  · filter_upwards [large u] with p l
    filter_upwards [T.isFrobenius p] with v ⟨τ, f, i⟩
    obtain ⟨𝔭, a, s, -⟩ := Ideals.exists_selects (k := k) p.2 f l
    exact ⟨𝔭 1, T.selects ((a _).2 ⟨1, rfl⟩) l (s 1) (by simpa using i)⟩
  · filter_upwards [tendsto_primeOf.eventually u] with 𝔭 l
    have q : (primeOf 𝔭).Prime := Ideals.prime_primeOf 𝔭
    obtain ⟨τ, f⟩ := exists_isFrobenius q
    obtain ⟨𝔮, a, s, e⟩ := Ideals.exists_selects (k := k) q f (l q)
    obtain ⟨g, b⟩ := (a 𝔭).1 rfl
    refine ⟨⟨_, q⟩, (frequently_ae_iff.2 (Traces.measure_conjMod_pos T (p := ⟨_, q⟩) k.fixingSubgroup_isOpen (f.conj g⁻¹).mod).ne').mono ?_⟩
    rintro v ⟨h, m, i⟩
    refine T.selects rfl (l q) (b ▸ (e g (g * h⁻¹)).2 ⟨0, by simpa using inv_mem m⟩ ▸ s (g * h⁻¹)) (by simpa [mul_assoc] using i)
  · filter_upwards [r.roots, large (Links.eventually_good (S := S))] with p h good
    filter_upwards [h] with v h 𝔭 g σ ⟨n, least, norm, e, τ, f, i⟩ f'
    have at𝔭 : S.GoodAt 𝔭 := GaloisData.goodAt_iff.2 (by rwa [primeOf, norm, p.2.pow_minFac least.1.1.ne'])
    have G := (good.isGood ι).of_mem (S.isChar ι) U.char_mem
    have G' := ((GaloisData.goodAt_iff.1 at𝔭).isGood ι).of_mem (S.isChar ι) U.char_mem
    rw [h n g ⟨_, least.1.2⟩ e rfl, norm, Nat.cast_pow, ← eigen_char, ← eigen_char]
    congr 1
    exact eigen_congr fun j => (G.apply_pow i j).trans (G'.frobAt_pow U.isMotive.isChar.mem_classes f f' j)

end GaussianFoundations.SlidingFunctions.Tower
end

-- SlidingFunctions/Box/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Box
open Integers (placesOver)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M)

theorem Box.between (K : ℝ) {a : ℝ} (p : 0 ≤ a) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N →
    log n ^ 3 ≤ log n ^ 4 - a ∧ log n ^ 4 - a + 1 ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
  filter_upwards [near_levels 4 (a := 1 / 20) (by simp) 2 K, levels (eventually_log_ge (a + 1))] with N near big n ten l
  have := big n ten
  have one (k) : 1 ≤ log n ^ (k : ℕ) := one_le_pow₀ (by linarith)
  exact ⟨by nlinarith [one 3], by linarith [near n ten l, one 4]⟩

variable [Averaging L] [Values T]

theorem weakBox [WeakBound T c M] : WeakBox T c B where
  out K ε p := by
    obtain ⟨A, e, e0, thin⟩ := thin_contains T c B p
    filter_upwards [levels thin, weak_tight T c B A K e0, between K le_rfl] with N thin tight pos n ten l
    simpa using thin n ten ten (tight n ten l) (isPlain_zero n) 0 0 _ (pos n ten l).1 (pos n ten l).2

variable [Ladder T c M]

theorem Box.eventually_tight (K : ℝ) {e} (p : 0 < e) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → Tight T c B N n δ K e :=
  (tight T c B K).elim fun C h => h.mp ((eventually_small C p).mono fun _ l h n ten δ s => (h n ten δ s).mono l)

theorem Box.contains {h ε : ℝ} (p : 0 < h) (q : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → ∀ i t, ∀ ξ ∉ Ioo (-3 / 2) 0,
    |ξ| + 1 ≤ (N : ℝ) ^ (1 / 20 : ℝ) → Contains T (T.main c B N n δ) (T.natural c M N n δ i) h t ξ ε :=
  let ⟨K, _, e, h⟩ := contains_of_tight T c B p q; (eventually_tight T c B K e).mono fun _ t n ten δ s => h (t n ten δ s)

theorem box_theorem : Box T c B where
  coh := (tight T c B B.top).imp fun C h => h.mono fun N h δ s A a b d => by
    have e (n) : A.marks c N n T.galois = T.main c B N n δ := by ext1; simp [Style.marks, a, b, funext (d _), Tower.main, Tower.natural]
    refine le_of_tendsto ((T.tendsto_atLevel c A (h _ le_rfl δ s).pos).sub_const _).abs ((eventually_ge_atTop (10 * N)).mono fun n l => ?_)
    simp only [Tower.atLevel, Tower.narrow, e]; exact (h n l δ s).abs_le
  responds h p ε q := by
    filter_upwards [contains T c B p q, eventually_log_pow 0 (a := 1 / 20) (by simp) 3] with N h big n ten δ s t
    exact h n ten δ s 0 t (-2) (by norm_num) (le_trans (by norm_num) big)
  prime K p k i g h h0 ε e := by
    replace e : 0 < ε / 5 := by positivity
    have p0 := Integers.log_prime_pos p
    obtain ⟨A, d, d0, thin⟩ := thin_contains T c B e
    obtain ⟨C, -, far⟩ := far_box T c B
    filter_upwards [levels thin, eventually_tight T c B A d0, between K le_rfl, between K (a := k * log p) (by positivity), far, eventually_small C e,
      ((tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_div_atTop C).eventually_le_const e,
      far_gap T c B K (h := h * exp (k * log p) / (ε / 5 * log p)) (by positivity) e] with N thin tight pos low far a (b : C / √√N ≤ _) gap n ten l δ s plain
    replace tight := tight n ten δ s
    have m := T.marked_main c B tight.pos tight.slack s.real
    have y := T.bddFlags_natural c tight.pos tight.slack s.real i
    have r := mean_response_box_bound T m y (T.norm_natural_le c N n δ i) h0 e p k (log n ^ 4 - k * log p)
    grw [thin n ten ten tight plain i 0 _ (low n ten l).1 (low n ten l).2, gap n ten l δ s plain 0 _ (low n ten l).1 p g k, sub_add_cancel] at r
    replace far := far n ten δ s plain (log n ^ 4) (by simpa using (pos n ten l).1) 0
    let f (z v) := max (1 - response v (h * Z.exp z * D.ord p v) (T.natural c M N n δ i (T.θ (p, v) ^ k * z⁻¹)) (T.box c B N n δ 0 z)) 0
    have F : BddReal fun x : Z × _ => f x.1 x.2 := bdd_response T m y h p k
    have H := T.bddReal_height_avg m 0
    have G : BddReal fun z => |‖T.box c B N n δ 0 z‖ ^ 2 - M.s| := (((T.bddFlags_avg m (measurable_const (a := (0:ℝ))) measurable_id').norm.pow 2).sub (.const (M.s:ℝ))).abs
    refine le_trans (le_of_eq ?_) ((ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (unitBand Z (log n ^ 4)))
      ((H.add G).add (F.integral (μ := placesOver D p))).integrable (.of_forall fun z => by simp only [Pi.zero_apply, f]; positivity)).ge.trans ?_)
    · congr 1; ext z
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (abs_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (f := f z) (F.comp (measurable_prodMk_left (x := z))).integrable (.of_forall fun _ => le_max_right ..),
        ENNReal.ofReal_div_of_pos (exp_pos _), ENNReal.ofReal_toReal (T.height_avg_ne_top m 0 z)]
      simp [f, Flow.exp]
    · gcongr; rw [mean_add (H.add G) F.integral, mean_add H G]; linarith [far.1, far.2]
  defect h h0 ε e := by
    obtain ⟨C, C0, point⟩ := gap_le_mean T c B
    obtain ⟨x, x0, small⟩ := exists_between (show 0 < min 1 (ε / 5 / C / 3) by positivity)
    rw [lt_min_iff] at small
    filter_upwards [far_gap T c B 10 h0 (mul_pos x0 x0), eventually_gt_atTop M.slack, levels <| (climb T c B 1 e).and <| high_far.and <|
      (eventually_high (eventually_ge_atTop (-4 * log x))).and <| ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const h0).and (eventually_cast_ge h)]
      with N mean l big n ten t z P a b
    obtain ⟨climb, far, tiny, m⟩ := big _ le_rfl
    suffices _ by simpa [gap] using climb N (by omega) le_rfl h (by rwa [pow_one]) t this n ten z P a b
    refine fun z high p g => (point N (by omega) _ (by omega) h h0 t z p 1 x ⟨x0, small.1.le⟩).trans ?_
    grw [mean _ le_rfl (by simp) 0 (T.isShift_zero c M) (isPlain_zero _) t _ (far _ high) p g 1,
      (le_log_iff_exp_le x0).1 (show -Z.pos z / 4 ≤ _ by linarith [tiny _ high]), mul_self_div_self, ← le_div_iff₀' C0]
    linarith

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Assembly/Tower.lean
section
namespace GaussianFoundations.SlidingFunctions.Tower
open GaussianFoundations.Motives
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) [Values T] [HasReadings L]

include T

theorem hasIntegerTraces : IntegerTraces := T.integerTraces fun ℓ _ M _ h =>
  let ⟨R, ⟨c⟩⟩ := exists_lead L ℓ
  have := weakBound T c h
  ⟨R, c, Classical.arbitrary _, weakBox T c _⟩

theorem hasRelations : Relations :=
  have := T.hasIntegerTraces.facts
  Relations.main T fun ℓ _ => let ⟨R, ⟨c⟩⟩ := exists_lead L ℓ; ⟨R, c, fun _ h B => have := ladder T c h; box_theorem T c B⟩

theorem hasWeights [Thick T] : Weights := by
  have := T.hasIntegerTraces.facts
  have := T.hasRelations
  refine .of T fun ℓ _ => ?_
  obtain ⟨R, ⟨c⟩⟩ := exists_lead L ℓ
  refine ⟨R, c, Relations.tate T c fun _ h B => have := ladder T c h; box_theorem T c B, fun S M o t => ?_⟩
  have h : M.Integral := IntegerFacts.integral o t
  have B : Frame M := Classical.arbitrary _
  have := ladder T c h
  have := box_theorem T c B
  exact ⟨inferInstance, inferInstance, T.noSpikes c B h⟩

end GaussianFoundations.SlidingFunctions.Tower
end

-- SlidingFunctions/Assembly/CommonExtension.lean
section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Polynomial Filter
open GaussianFoundations.Integers (Cover)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : GaussianFoundations.Integers.Theta L} {F : Frobenii Θ.primes} {Z : Flow}

variable (F) in
def Finally (P : ∀ Z, Extension Θ F Z → Prop) : Prop := ∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ Z E, M₀.field ≤ E.field → P Z E

theorem Finally.mono {P Q} (h : Finally F P) (l : ∀ Z E, P Z E → Q Z E) : Finally F Q :=
  let ⟨_, M, h⟩ := h; ⟨_, M, fun _ _ k => l _ _ (h _ _ k)⟩

theorem Coefs.int_eq_of {ℓ : ℕ} [Fact ℓ.Prime] {S S' : GaloisData ⊥ ℓ} {M M' : Coefs ℓ} (o : M.IsModuleOfSystem S) (o' : M'.IsModuleOfSystem S') (e : S.f = S'.f) :
    M.int M.f 0 = M'.int M'.f 0 := funext fun σ => by
  have : M.form 0 σ ⬝ᵥ M.f = M'.form 0 σ ⬝ᵥ M'.f := Subtype.ext ((o σ).trans (e ▸ (o' σ).symm))
  classical
  exact congrArg (fun x : ℤ_[ℓ] => if h : ∃ a : ℤ, x = a then h.choose else 0) this

namespace Ground
variable (G : Ground Θ F)
include G

theorem finally_true : Finally F fun _ _ => True := let ⟨_, M, _⟩ := G.extension; ⟨_, M, fun _ _ _ => trivial⟩

theorem finally_all {I : Type} [Countable I] {P : I → ∀ Z, Extension Θ F Z → Prop} (h : ∀ i, Finally F (P i)) :
    Finally F fun Z E => ∀ i, P i Z E := by
  cases isEmpty_or_nonempty I
  · exact G.finally_true.mono fun _ _ _ => isEmptyElim
  obtain ⟨e, s⟩ := exists_surjective_nat I
  choose Z M h using h
  obtain ⟨_, E, l⟩ := G.exists_extension _ fun n => M (e n)
  exact ⟨_, E.toCover, fun _ _ k => s.forall.2 fun n => h _ _ _ ((l n).trans k)⟩

theorem exists_of_finally {P} (h : Finally F P) : ∃ Z E, P Z E :=
  let ⟨_, M, h⟩ := h
  let ⟨_, E, l⟩ := G.exists_extension _ fun _ => M
  ⟨_, E, h _ _ (l 0)⟩

theorem finally_returns_of_recurs {ℓ r : ℕ} [Fact ℓ.Prime] {M : Coefs ℓ} {β Q} (h : M.RecurrenceHypothesis r β Q) : Finally F fun _ E => E.RecurrenceConclusion M r β := by
  obtain ⟨_, E, -⟩ := G.exists_of_finally G.finally_true
  have := G.readings
  obtain ⟨R, ⟨c⟩⟩ := exists_lead L ℓ
  have B : Frame M := Classical.arbitrary _
  have := ladder (G.tower E) c h.integral
  have := box_theorem (G.tower E) c B
  exact G.recurrence_theorem E c B h

theorem finally_forall_returns_of_recurs (ℓ : ℕ) : Finally F fun _ E =>
    ∀ [Fact ℓ.Prime] (S : GaloisData ⊥ ℓ) (M : Coefs ℓ) (r β Q), M.IsModuleOfSystem S → M.RecurrenceHypothesis r β Q → E.RecurrenceConclusion M r β := by
  by_cases prime : Fact ℓ.Prime; swap
  · exact G.finally_true.mono fun _ _ _ h => absurd h prime
  let I := {f | ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : GaloisData k ℓ), S.f = f}
  have := (Calculus.countable ℓ).to_subtype
  have := (Algebraic.countable ℤ ℂ).to_subtype
  have key (i : I × ℕ × ℕ × {z : ℂ | IsAlgebraic ℤ z}) : Finally F fun _ E => ∀ (S : GaloisData ⊥ ℓ) (M : Coefs ℓ) (Q), S.f = i.1 → M.IsModuleOfSystem S →
      M.RecurrenceHypothesis i.2.1 (Real.logb i.2.2.1 ‖i.2.2.2.1‖) Q → E.RecurrenceConclusion M i.2.1 (Real.logb i.2.2.1 ‖i.2.2.2.1‖) := by
    by_cases! h : ∃ (S : GaloisData ⊥ ℓ) (M : Coefs ℓ) (Q : _), S.f = i.1 ∧ M.IsModuleOfSystem S ∧ M.RecurrenceHypothesis i.2.1 (Real.logb i.2.2.1 ‖i.2.2.2.1‖) Q
    · obtain ⟨S, M, Q, e, o, h⟩ := h
      refine (G.finally_returns_of_recurs h).mono fun _ E r S' M' _ e' o' _ => ?_
      rwa [Frobenius.RecurrenceConclusion, ← Coefs.int_eq_of o o' (e.trans e'.symm)]
    · exact G.finally_true.mono fun _ _ _ S M Q e o r => absurd r (h S M Q e o)
  refine (G.finally_all key).mono fun _ E h _ S M r β Q o R => ?_
  obtain ⟨p, q, u, n⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually (M.unramified.and (eventually_ne_atTop ℓ))).exists
  have g : M.Good p := ⟨q, n, u q⟩
  obtain ⟨z, m⟩ : ∃ z, z ∈ (Q p).aroots ℂ := Multiset.card_pos_iff_exists_mem.1 (by
    rw [IsAlgClosed.card_aroots_eq_natDegree, R.natDegree g]; exact R.pos)
  obtain rfl : Real.logb p ‖z‖ = β := by rw [R.norm_root g z m, Real.logb_rpow (mod_cast q.pos) (mod_cast q.ne_one)]
  exact h (⟨_, _, _, S, rfl⟩, r, p, ⟨z, _, mem_aroots.1 m⟩) S M Q rfl o R

theorem sections : IntegerTraces ∧ Relations ∧ Weights :=
  let ⟨_, E, _⟩ := G.exists_of_finally G.finally_true
  have := G.readings
  ⟨(G.tower E).hasIntegerTraces, (G.tower E).hasRelations, (G.tower E).hasWeights⟩

theorem finally_packets : Finally F fun _ E => HasPackets (G.tower E) := by
  obtain ⟨i, _, _⟩ := G.sections
  have := i.facts
  have := G.readings
  refine (G.finally_all G.finally_forall_returns_of_recurs).mono fun _ E h => ?_
  let T := G.tower E
  have : Packets.Earlier T :=
    { lead ℓ _ := exists_lead L ℓ
      space c _ i := have := ladder T c i; inferInstance
      coherence c M i _ p := have := ladder T c i; T.hasCoherence c M p
      means c _ i := have := ladder T c i; inferInstance
      every c M i _ := have := ladder T c i; have B : Frame M := Classical.arbitrary _; have := box_theorem T c B; T.everyPrime c B
      recurrentFamilyOfRecurs o _ r := h _ _ _ _ _ _ o r }
  exact T.hasPackets

theorem mainTheorems : FrobeniusSystemProperties Θ F where
  extensions := by
    obtain ⟨Z₁, M₁, h⟩ := G.extension
    obtain ⟨Z₂, M₂, k⟩ := G.finally_packets
    obtain ⟨_, E, l⟩ := G.exists_extension (fun n => n.casesOn Z₁ fun _ => Z₂) fun n => n.casesOn M₁ fun _ => M₂
    exact ⟨_, E.toCover, fun Z M m => ⟨h Z M ((l 0).trans m), fun E e => (k Z E (e ▸ (l 1).trans m)).theorems⟩⟩
  ideals E := (G.tower E).forIdeals
  marks ℓ _ := have := G.readings; ⟨(exists_lead L ℓ).nonempty, fun R => R.nonempty_lead⟩
  basis S := S.exists_basis
  colours {Z} E := by
    refine ⟨fun x y (e : Z.real x.1 * x.2 = Z.real y.1 * y.2) => ?_, fun z => ⟨(Z.pos z, ⟨Z.phase z, Z.pos_phase z, ?_⟩), Z.real_mul_phase z⟩⟩
    · have p : x.1 = y.1 := by simpa [Z.pos_mul, Z.pos_real, Z.mem_ker.1 x.2.2.1, Z.mem_ker.1 y.2.2.1] using congrArg Z.pos e
      exact Prod.ext p (by simpa [p] using e)
    · exact IntermediateField.fixingSubgroup_bot.ge (Subgroup.mem_top _)

end GaussianFoundations.SlidingFunctions.Ground
end

-- MotivesFromCodes.lean
section
namespace GaussianFoundations.Fourth
open GaussianFoundations.SlidingFunctions

theorem main : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : GaussianFoundations.Integers.Theta L) (F : Motives.Frobenii Θ.primes),
    GaussianFoundations.Integers.Large L ∧ Motives.Appendix Θ F ∧ FrobeniusSystemProperties Θ F ∧ Consequences.HasFieldsOfMotives Θ F ∧
    ∀ (Z : Flow) (N : GaussianFoundations.Integers.Cover Θ Z) (L' : Lin) [World L'] [Sheaves L'] [Places L'] (R : GaussianFoundations.Integers.Realisation N L') (p),
      (R.ext.weak.primes Θ.primes).ord p =ᵐ[MeasureTheory.volume] R.curve.ord p := by
  obtain ⟨L, _, _, _, Θ, F, l, r, e, s⟩ := Curves.exists_supplies
  have G : Ground Θ F := ⟨l, r, s.appendix, e, fun E =>
    let ⟨T, a, b, M, c, d⟩ := Curves.exists_tower s.spread E; ⟨T, a, b, M, c, fun _ q h => (d _ q h).2⟩⟩
  have := G.sections.2.2
  obtain ⟨_, E, _⟩ := G.exists_of_finally G.finally_packets
  exact ⟨L, _, _, _, Θ, F, l, s.appendix, G.mainTheorems, Consequences.hasFieldsOfMotives G E, fun _ _ _ _ _ _ R => s.spread.ord_eq R⟩

theorem field_of_motives : Consequences.FieldOfMotives :=
  let ⟨L, _, _, _, Θ, F, l, a, m, f, _⟩ := main
  let ⟨Z, M, h⟩ := m.extensions
  let ⟨⟨E, e⟩, t⟩ := h Z M le_rfl
  ⟨L, _, _, _, Θ, F, l, a, ⟨Z, E, t E e⟩, f⟩

private theorem all : IntegerTraces ∧ Weights ∧ Consequences.Theorems ∧ Consequences.LFunctions := by
  obtain ⟨L, _, _, _, Θ, F, G⟩ := exists_ground
  obtain ⟨i, -, w⟩ := G.sections
  obtain ⟨_, E, _⟩ := G.exists_of_finally G.finally_packets
  exact ⟨i, w, Consequences.theorems G E i, Consequences.hasLFunctions G E⟩

theorem integer_traces : IntegerTraces := all.1

theorem trace_fields : TraceFields := all.2.1.traceFields

theorem purity : Purity := all.2.1.purity

theorem basics : Basics := SlidingFunctions.basics

theorem sato_tate : SatoTate.Orthogonality ∧ SatoTate.SatoTateLawOneWeight := have := all.2.1; ⟨SatoTate.orthogonality, SatoTate.law integer_traces⟩

theorem consequences : Consequences.Theorems := all.2.2.1

theorem riemann : Consequences.RiemannForMotives ∧ Consequences.RiemannForSystems := ⟨consequences.motives, consequences.systems⟩

theorem elliptic_curves : EllipticCurves.Theorems := have := all.2.2.2; Elliptic.theorems consequences.choices purity sato_tate.1

theorem first_example : EllipticCurves.FirstExample := have := all.2.2.2; Elliptic.firstExample consequences.choices purity sato_tate.1

theorem tate_modules : TateModules := Elliptic.tateModules

end GaussianFoundations.Fourth
end

