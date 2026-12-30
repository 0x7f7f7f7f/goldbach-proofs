import Conjectures.Bsd.PortErStripZeroFree.L077
import Conjectures.Bsd.PortErStripZeroFree.L085
import Conjectures.Bsd.PortErStripZeroFree.L091
import Conjectures.Bsd.PortErStripZeroFree.L093
import Conjectures.Bsd.PortErStripZeroFree.L096
import Conjectures.Bsd.PortErStripZeroFree.L097

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/GaloisCurves/Transfer.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Places Rules MeasureTheory Filter Topology Set TopologicalSpace
open Integers (placesOver log_prime_pos prime_pos)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow} {D' : PrimeDivisors L' Nat.Primes} (M : FullCurve D' Z)

theorem isSeparable_of_le {α β γ : Type*} [PseudoMetricSpace β] [PseudoMetricSpace γ] [SecondCountableTopology γ] {f : α → β} (g : α → γ)
    (h : ∀ a b, dist (f a) (f b) ≤ dist (g a) (g b)) : IsSeparable (range f) :=
  letI := PseudoMetricSpace.induced g inferInstance
  have : SecondCountableTopology α := secondCountableTopology_induced _ _ g
  isSeparable_range (LipschitzWith.mk_one h).continuous

theorem isSeparable_K (w : ℕ) : IsSeparable (range fun ψ : {ψ : Z → ℝ // IsOpenProfile ψ ∧ mass ψ < w} => M.K w ψ) := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  refine isSeparable_of_le (fun ψ => ψ.2.1.profile.integrable.toL1) fun φ ψ => (M.dist_K_le φ.2.1 ψ.2.1 φ.2.2 ψ.2.2).trans ?_
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
  exact div_le_self (integral_nonneg fun _ => abs_nonneg _) (Nat.one_le_cast.2 (Nat.cast_pos.1 ((mass_nonneg φ.2.1.profile).trans_lt φ.2.2)))

omit [Sheaves L] [Places L] in
theorem isSeparable_chain {T : ℝ → L.Sub Unit} (a : Antitone T) : IsSeparable (range T) := isSeparable_of_le (rk ∘ T) fun s t => by
  obtain l | l := le_total s t
  · rw [dist_comm, dist_of_le (a l)]; exact le_abs_self _
  · rw [dist_of_le (a l), dist_comm]; exact le_abs_self _

theorem comass_le_of_finite {ψ : Z → ℝ} (o : IsOpenProfile ψ) {c : ℝ} (h : ∀ φ, IsOpenProfile φ → M.energy φ ≠ ⊤ → φ ≤ ψ → comass φ ≤ c) : comass ψ ≤ c := by
  refine le_of_forall_sub_le fun ε e => ?_
  obtain ⟨φ, w, -, l⟩ := o.exists_within e
  choose χ p c f m using fun n : ℕ => M.exists_smooth w.isOpen w.continuous (Nat.one_div_pos_of_nat (n := n))
  refine l.le.trans (le_of_tendsto' (x := atTop) ?_ fun n => h _ (p n) (f n) fun z => (m n z).2.trans (w.le o z))
  refine tendsto_integral_of_dominated_convergence _ (fun n => (Z.continuous_exp.mul (c n)).aestronglyMeasurable)
    ((Z.continuous_exp.mul w.continuous).integrable_of_hasCompactSupport w.isOpen.compact.mul_left) (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (Z.exp_pos z).le ((p n).nonneg z))]; exact mul_le_mul_of_nonneg_left (m n z).2 (Z.exp_pos z).le
  · exact .const_mul _ (tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (φ z)) tendsto_const_nhds
      (fun n => (m n z).1) fun n => (m n z).2)

theorem measure_eq_of_le {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ S, IsClosed S → μ S ≤ ν S) : μ = ν :=
  Measure.eq_of_le_of_isProbabilityMeasure <| Measure.le_iff.2 fun S m => by
    rw [m.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ S)]
    exact iSup₂_le fun T l => iSup_le fun c => (h T c).trans (measure_mono l)

variable {M} {s : Span L' L} {D : PrimeDivisors L Nat.Primes} {S : Set (s.P.Sub Unit)} {K : ℕ → (Z → ℝ) → s.P.Sub Unit}

theorem Approaches.crosses {p v} {l : Ultrafilter L'.Place} (a : Approaches s D' D p S l v) (mem : ∀ w ψ, K w ψ ∈ S)
    (up : ∀ {w : ℕ} {ψ}, IsOpenProfile ψ → mass ψ < w → s.i (K w ψ) = M.K w ψ) (g : ∀ᶠ x in l, Crosses D' M.K p x (M.frob (p, x)) ∧ Separates M.K p x) :
    Separates (fun w ψ => s.j (K w ψ)) p v ∧ ∃ θ, Tendsto (fun x => M.frob (p, x)) l (𝓝 θ) ∧ Z.pos θ = Real.log p ∧ Crosses D (fun w ψ => s.j (K w ψ)) p v θ := by
  obtain ⟨θ, pos, (t : Tendsto (fun x => M.frob (p, x)) l _)⟩ := (Z.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))).ultrafilter_le_nhds'
    (l.map fun x => M.frob (p, x)) (Ultrafilter.mem_map.2 (univ_mem' fun x => M.pos_frob (p, x)))
  refine ⟨fun w ξ φ ψ o o' m d i => a.sup (mem ..) (mem ..) (g.mono fun x h => ?_), θ, t, pos, fun w ψ α o o' m h h0 k => ?_⟩
  · rw [up o ((mass_mono o.profile (o.sup o').profile le_sup_left).trans_lt m), up o' ((mass_mono o'.profile (o.sup o').profile le_sup_right).trans_lt m)]
    exact h.2 w ξ φ ψ o o' m d i
  have m' : mass α < w := (mass_mono o'.profile (o.shift θ).profile fun z => (le_or_gt (α z) 0).elim (·.trans (o.nonneg _)) fun q =>
    (le_add_of_nonneg_right (div_pos h0 (Z.exp_pos z)).le).trans (k z q)).trans_lt (by simpa)
  have e u := up (w := w) (o.shift u) (by simpa)
  refine a.redLE (F := fun x => K w (Z.shift (θ * (M.frob (p, x))⁻¹) ψ)) (mem ..) (mem ..) (s.i.isometry.tendsto_nhds_iff.2 ?_)
    (div_pos (mul_pos h0 (log_prime_pos p)) (prime_pos p)) (g.mono fun x g => ?_)
  · simpa [Function.comp_def, e, up o m] using ((M.uniformContinuous_K o m).continuous.tendsto _).comp (t.inv.const_mul θ)
  · rw [e, up o' m']; exact g.1 w _ α (o.shift _) o' (by simpa) h h0 (by simpa [Flow.shift, mul_assoc] using k)

variable (M D)

open Classical in
theorem exists_copy : ∃ S : Set (L'.Sub Unit), IsSeparable S ∧ (∀ {w : ℕ} {ψ}, IsOpenProfile ψ → mass ψ < w → M.K w ψ ∈ S) ∧
    ∀ s : Span L' L, (∀ Y ∈ S, s.i (s.inv Y) = Y) → (∀ p, ∃ U, s.i.div U = D'.div p ∧ s.j.div U = D.div p) →
    ∀ θ : Integers.PrimePlace L → Z, Measurable θ → (∀ x, Z.pos (θ x) = Real.log x.1) →
    (∀ p, ∀ᵐ v ∂placesOver D p, IsPeriod (fun w ψ => s.j (s.inv (M.K w ψ))) v (θ (p, v))) → ∃ C : FullCurve D Z,
      C.good = M.good ∧ C.frob = θ ∧ C.energy = M.energy ∧ ∀ w ψ, C.K w ψ = s.j (if IsOpenProfile ψ ∧ mass ψ < w then s.inv (M.K w ψ) else ⊤) := by
  choose! T anti const rank chain using M.chain_all
  let A := (⋃ w : ℕ, range fun ψ : {ψ : Z → ℝ // IsOpenProfile ψ ∧ mass ψ < w} => M.K w ψ) ∪ ⋃ p ∈ M.good, ⋃ w > 0, range (T p w)
  have sep : IsSeparable A := .union (.iUnion (isSeparable_K M)) (.iUnion fun p => .iUnion fun g => .iUnion fun w => .iUnion fun n => isSeparable_chain (anti p g w n))
  have memK {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : M.K w ψ ∈ A := .inl (mem_iUnion.2 ⟨w, ⟨ψ, o, m⟩, rfl⟩)
  have memT {p w} (g : p ∈ M.good) (n : 0 < w) a : T p w a ∈ A := .inr (mem_iUnion₂.2 ⟨p, g, mem_iUnion₂.2 ⟨w, n, ⟨a, rfl⟩⟩⟩)
  refine ⟨A, sep, memK, fun s dom div θ meas pos per => ?_⟩
  let K (w : ℕ) ψ := if IsOpenProfile ψ ∧ mass ψ < w then s.inv (M.K w ψ) else ⊤
  let S : Set (s.P.Sub Unit) := {⊤} ∪ (s.i ·) ⁻¹' A
  replace sep : IsSeparable S := (countable_singleton _).isSeparable.union (s.i.isometry.isEmbedding.isSeparable_preimage sep)
  have eq {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : K w ψ = s.inv (M.K w ψ) := ite_eq_left ⟨o, m⟩
  have up {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : s.i (K w ψ) = M.K w ψ := eq o m ▸ dom _ (memK o m)
  have mem (w : ℕ) ψ : K w ψ ∈ S := if h : IsOpenProfile ψ ∧ mass ψ < w then .inr (by rw [mem_preimage, up h.1 h.2]; exact memK h.1 h.2) else .inl (ite_eq_right h)
  have mem' {p w} (g : p ∈ M.good) (n : 0 < w) a : s.inv (T p w a) ∈ S := .inr (by rw [mem_preimage, dom _ (memT g n a)]; exact memT g n a)
  obtain ⟨sites, count, on⟩ := exists_on_of_separable sep
  have rk_K {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : rk (s.j (K w ψ)) = 1 - mass ψ / w := by simpa [← up o m] using M.rk_K o m
  have bdl {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : Bdl (K w ψ) ↔ M.energy ψ ≠ ⊤ := by rw [← M.bdl_K o m, ← up o m, Ext.bdl_iff]
  have good {p} (g : p ∈ M.good) := (M.crossing_all p g).and (M.apart_all p g)
  have key p : ∀ᵐ v ∂placesOver D p, ∀ l : Ultrafilter L'.Place, (∀ᶠ x in l, Crosses D' M.K p x (M.frob (p, x)) ∧ Separates M.K p x) → Approaches s D' D p S l v →
      Separates (fun w ψ => s.j (K w ψ)) p v ∧ Tendsto (fun x => M.frob (p, x)) l (𝓝 (θ (p, v))) ∧ Crosses D (fun w ψ => s.j (K w ψ)) p v (θ (p, v)) := by
    filter_upwards [per p] with v h l g a
    obtain ⟨b, u, t, e, c⟩ := a.crosses mem up g
    obtain rfl := b.eq_frob (u := θ (p, v)) rk_K c (by rw [pos, e]) fun w ψ o m => by simpa only [eq o m, eq (w := w) (o.shift _) (by simpa)] using h w ψ o m
    exact ⟨b, t, c⟩
  have law {p} (g : p ∈ M.good) : ProbabilityTheory.IdentDistrib (fun x => M.frob (p, x)) (fun v => θ (p, v)) (placesOver D' p) (placesOver D p) := by
    have m : Measurable fun x => M.frob (p, x) := M.measurable_frob.comp measurable_prodMk_left
    have m' : Measurable fun v => θ (p, v) := meas.comp measurable_prodMk_left
    refine ⟨m.aemeasurable, m'.aemeasurable, measure_eq_of_le fun B c => ?_⟩
    obtain ⟨E, -, l, h⟩ := exists_approaches sep (div p) ((fun x => M.frob (p, x)) ⁻¹' B ∩ {x | Crosses D' M.K p x (M.frob (p, x)) ∧ Separates M.K p x})
    rw [Measure.map_apply m c.measurableSet, Measure.map_apply m' c.measurableSet]
    refine ((measure_inter_conull (good g)).ge.trans l).trans (measure_mono_ae ((key p).mono fun v k e => ?_))
    obtain ⟨l, i, a⟩ := h v e
    exact c.mem_of_tendsto (k l (inter_mem_iff.1 i).2 a).2.1 (inter_mem_iff.1 i).1
  have all {p} (g : p ∈ M.good) := (ae_approaches sep (div p) (good g)).and (key p)
  have K_sup {w : ℕ} {φ ψ} (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass (φ ⊔ ψ) < w) : s.j (K w (φ ⊔ ψ)) = s.j (K w φ) ⊓ s.j (K w ψ) := by
    rw [← Hom.map_inf, s.j.eq_iff, ← s.i.eq_iff, Hom.map_inf, up (o.sup o') m, up o ((mass_mono o.profile (o.sup o').profile le_sup_left).trans_lt m),
      up o' ((mass_mono o'.profile (o.sup o').profile le_sup_right).trans_lt m), M.K_sup o o' m]
  refine (fun chain_all => ⟨{ M with
    K_sup, chain_all
    frob := θ, measurable_frob := meas, pos_frob := pos, sites, countable := count, K w ψ := s.j (K w ψ), rk_K
    on_K w ψ := s.j.on_iff.2 (on _ (mem w ψ))
    bdl_K o m := s.j.bdl_iff.trans (bdl o m)
    ht_K o m e := by rw [← M.ht_K o m e, ← up o m, s.i.ht_eq ((bdl o m).2 e), s.j.ht_eq ((bdl o m).2 e)]
    slopes_K {w ψ X} o m b l := ?slopes
    crossing_all p g := (all g).mono fun v ⟨⟨l, a, b⟩, h⟩ => (h l a b).2.2
    crossing p g := (all g).mono fun v ⟨⟨l, a, b⟩, h⟩ w ψ α o o' _ => (h l a b).2.2 w ψ α o o'
    apart_all p g := (all g).mono fun v ⟨⟨l, a, b⟩, h⟩ => (h l a b).1
    apart p g := (all g).mono fun v ⟨⟨l, a, b⟩, h⟩ w => FullCurveStrips.apart (K := fun ψ => s.j (K w ψ)) rk_K K_sup ((h l a b).1 w)
    conj_frob p g u := ((law g).comp (u := (u * · * u⁻¹)) (by fun_prop)).map_eq.symm.trans ((M.conj_frob p g u).trans (law g).map_eq)
    equidistributed f c k := ?equi
    chain p g w n := (chain_all p g w n).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun _ => FullCurveStrips.vanishes⟩
    one_class p g := (M.one_class p g).imp fun u => (law g).ae_snd ?conj }, rfl, rfl, rfl, fun _ _ => rfl⟩) fun p g w n => ?chain
  case slopes =>
    obtain z | z := (rk_nonneg X).eq_or_lt
    · simpa [← z] using Degrees.ht_nonneg b
    refine (le_div_iff₀ z).1 (comass_le_of_finite M o fun φ o' e k => (le_div_iff₀ z).2 ?_)
    have m' := (mass_mono o'.profile o.profile k).trans_lt m
    simpa [neg_add_eq_sub] using s.keeps (D := 0) (w := comass φ) (m := 0) Bdl.bot ((bdl o' m').2 e) bot_le
      (fun Y y _ l => by simpa [s.i.ht_eq y] using M.slopes_K o' m' (s.i.bdl_iff.2 y) (up o' m' ▸ s.i.mono l)) X b (by simp)
      (l.trans (s.j.mono (s.i.le_iff.1 (by rw [up o m, up o' m']; exact M.K_anti o' o m k))))
  case equi =>
    obtain ⟨b, low⟩ := (k.image Z.continuous_pos).bddBelow
    obtain ⟨B, bad⟩ := (M.eventually_good.image fun p : Nat.Primes => Real.log p).bddAbove
    refine (M.equidistributed f c k).congr' ((eventually_gt_atTop (B - b)).mono fun t l => tsum_congr fun p => congrArg _ ?_)
    by_cases g : p ∈ M.good
    · exact ((law g).comp (u := fun z => f (Z.real (-t) * z)) (by fun_prop)).integral_eq
    have z {u} (e : Z.pos u = Real.log p) : f (Z.real (-t) * u) = 0 := image_eq_zero_of_notMem_tsupport fun m => by
      have := low ⟨_, m, rfl⟩; simp [e] at this; linarith [bad ⟨p, g, rfl⟩]
    simp [z (pos (p, _)), z (M.pos_frob (p, _))]
  case chain =>
    have e a := dom _ (memT g n a)
    refine ⟨fun a => s.j (s.inv (T p w a)), fun a b l => s.j.mono (s.i.le_iff.1 (by rw [e, e]; exact anti p g w n l)),
      fun a => ⟨s.j.neutral_iff.2 (s.i.neutral_iff.1 (by rw [e]; exact (const p g w n a).1)), s.j.on_iff.2 (on _ (mem' g n a))⟩,
      fun a m => by rw [← rank p g w n a m, s.j.rk_eq, ← s.i.rk_eq, e], ?_⟩
    filter_upwards [ae_approaches sep (div p) (chain p g w n)] with v ⟨l, H, A⟩ a h ξ α o m h0 k i
    exact A.redLE (mem' g n a) (mem ..) tendsto_const_nhds (mul_pos (sub_pos.2 i.1) (Real.exp_pos _)) (H.mono fun x H => by rw [e, up o m]; exact H a h ξ α o m h0 k i)
  case conj =>
    obtain ⟨C, c, e⟩ := isSigmaCompact_range (f := fun z : Z => z * u * z⁻¹) (by fun_prop)
    simpa [e, range] using MeasurableSet.iUnion fun n => (c n).measurableSet

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/FlagCodes/LimitGroup.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Set Galois
open Integers (PrimePlace placesOver window most HoldsForMostPlaces primesIn mem_primesIn window_apply weight_pos most_iff Acts locDist)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {Q : PrimePlace L → Prop} {θ : PrimePlace L → Z}

theorem Arms.exists_near (pos : ∀ ω, Z.pos (θ ω) = Real.log ω.1) (e : Equidistributed D θ) (h : ∀ᶠ ω in most D, Q ω) {U : Set Z} (o : IsOpen U) {u} (m : u ∈ U) :
    ∀ᶠ t in atTop, ∃ ω, Q ω ∧ Z.real (-t) * θ ω ∈ U := by
  obtain ⟨f, one, zero, c, b⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := u))
    (o.inter ((isOpen_Ioo (a := Z.pos u - 1) (b := Z.pos u + 1)).preimage Z.continuous_pos)).isClosed_compl (by simpa)
  have p : 0 < ∫ z, f z := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero c (fun z => (b z).1) (x := u) (by simp [one rfl])
  filter_upwards [(((most_iff.2 h 2).comp (tendsto_atTop_add_const_right _ (Z.pos u - 1) tendsto_id)).eventually_lt
    (ENNReal.tendsto_ofReal (e f f.continuous c)) (by simpa))] with t l
  by_contra! n
  have k ω (h : f (Z.real (-t) * θ ω) ≠ 0) : ¬Q ω ∧ Z.pos (θ ω) ∈ Ico (t + (Z.pos u - 1)) (t + (Z.pos u - 1) + 2) := by
    obtain ⟨a, b, c⟩ := not_not.1 (mt (@zero _) h)
    simp only [Z.pos_mul, Z.pos_real] at b c
    exact ⟨fun q => n ω q a, by linarith, by linarith⟩
  refine l.not_ge ?_
  rw [Function.comp, window_apply, tsum_eq_sum (s := primesIn 2 (t + (Z.pos u - 1))) fun p m => ?_]
  · refine (Finset.le_sum_of_subadditive _ (by simp) (fun _ _ => ENNReal.ofReal_add_le) ..).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [ENNReal.ofReal_mul (weight_pos p).le]
    exact mul_le_mul_right (integral_le_measure (fun _ _ => (b _).2) fun v q => (not_not.1 fun h => q (k _ h).1).le) _
  · have this v : f (Z.real (-t) * θ (p, v)) = 0 := not_not.1 fun h => m (mem_primesIn.2 (pos (p, v) ▸ (k _ h).2))
    simp [this]

variable (D) in
def Spreads (θ : PrimePlace L → Z) : Prop := ∀ Q ∈ most D, ∀ V ∈ 𝓝 1, ∀ᶠ t in atTop, ∀ z, Z.pos z = t → ∃ ω ∈ Q, z⁻¹ * θ ω ∈ V

theorem Equidistributed.spreads (e : Equidistributed D θ) (pos : ∀ ω, Z.pos (θ ω) = Real.log ω.1) : Spreads D θ := fun Q q V v => by
  obtain ⟨ε, p, b⟩ := Metric.mem_nhds_iff.1 v
  obtain ⟨s, -, fin, net⟩ := Z.isCompact_ker.finite_cover_balls (half_pos p)
  filter_upwards [fin.eventually_all.2 fun g _ => Arms.exists_near pos e q Metric.isOpen_ball (Metric.mem_ball_self (x := g) (half_pos p))]
  rintro _ h z rfl
  obtain ⟨g, m, d⟩ := mem_iUnion₂.1 (net (Z.pos_phase z))
  refine (h g m).imp fun ω => .imp_right fun l => b ?_
  rw [Metric.mem_ball, ← dist_mul_left (Z.phase z), mul_one]; nth_rw 1 [Z.phase_apply]; rw [mul_assoc, mul_inv_cancel_left]
  linarith [dist_triangle_right (Z.real (-Z.pos z) * θ ω) (Z.phase z) g, l.out, d.out]

theorem Spreads.near (s : Spreads D θ) (h : ∀ᶠ ω in most D, Q ω) {U : Set Z} (o : IsOpen U) {u} (m : u ∈ U) :
    ∀ᶠ t in atTop, ∃ ω, Q ω ∧ Z.real (-t) * θ ω ∈ U :=
  ((tendsto_atTop_add_const_right _ (Z.pos u) tendsto_id).eventually (s _ h _ ((o.preimage (continuous_const_mul u)).mem_nhds (by simpa)))).mono
    fun t k => (k (Z.real t * u) (by simp)).imp fun _ => .imp_right (by simp [mul_assoc, Z.real_neg])

structure CurveInverseLimit (F : Frobenii D) {N : SubField L} (ρ : Acts Z N) where
  frob : PrimePlace L → Z
  measurable_frob : Measurable frob
  pos_frob (x) : Z.pos (frob x) = Real.log x.1
  spreads : Spreads D frob
  isCode {X : L.Sub Unit} : N X → IsCode D frob fun z => ρ z X
  curves {V : Set Z} : V ∈ 𝓝 1 → ∃ (Z' : Flow) (q : Onto Z Z') (C : Curve D Z'), (∀ u, q u = 1 → u ∈ V) ∧
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, C.frob (p, v) = q (frob (p, v))
  galois : Z →ₜ* GalQ
  galois_frob {U : Set GalQ} : U ∈ 𝓝 1 → ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, galois (frob (p, v)) / F (p, v) ∈ U

variable {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} {X : L.Sub Unit} {ε : ℝ}

def Tower.toCurveInverseLimit (T : Tower F ρ) : CurveInverseLimit F ρ :=
  { T with
    spreads := T.equidistributed.spreads T.pos_frob
    curves v := let ⟨Z', q, lie, k⟩ := Integers.exists_lie_hom v
      ⟨Z', .ofHom q, (T.curve (.ofHom q) lie).1, k, .of_forall fun _ => .of_forall fun _ => T.frob_curve ..⟩
    galois_frob u := .of_forall fun p => (T.galois_frob p).mono fun _ e => by simpa [e] using mem_of_mem_nhds u }

omit [Sheaves L] [Places L] in
theorem Arms.near_fixed (ρ : Acts Z N) (q : Onto Z Z') (n : N X) (h : ∀ u, q u = 1 → dist X (ρ u X) ≤ ε) :
    ∃ Y, N Y ∧ dist X Y ≤ 2 * ε ∧ ∀ u, q u = 1 → ρ u Y = Y := by
  have : CompactSpace q.hom.toMonoidHom.ker := isCompact_iff_compactSpace.1 (q.isProperMap.isCompact_preimage isCompact_singleton)
  let α : Action q.hom.toMonoidHom.ker N.lin := ⟨fun g => (N.toLin.comp (ρ g) fun _ _ _ => ρ.mem g).toSitedFieldEmbedding, by simp [ρ.one_apply],
    by intros; simp [ρ.mem], fun X => N.toLin.continuous (fun _ => ρ.mem _ (N.incl_mem X)) ((ρ.continuous (N.incl_mem X)).comp continuous_subtype_val)⟩
  have e g (X : N.lin.Sub Unit) : N.incl (α g X) = ρ g (N.incl X) := by simp [α, ρ.mem]
  obtain ⟨X, rfl⟩ := N.exists_incl n
  obtain ⟨Y, y, d⟩ := α.near_fixed (X := X) (ε := ε) fun g => by simpa [← e] using h g g.2
  exact ⟨N.incl Y, N.incl_mem Y, by simpa, fun u k => by rw [← e ⟨u, k⟩, α.fixed_apply.1 y]⟩

namespace CurveInverseLimit
variable (T : CurveInverseLimit F ρ)

theorem map_frob {G : Type*} [Group G] (γ : GalQ →* G) (c : IsLocallyConstant γ) :
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, γ (T.galois (T.frob (p, v))) = γ (F (p, v)) := by
  simpa only [mem_preimage, mem_singleton_iff, map_div, div_eq_one] using T.galois_frob ((c {1}).mem_nhds γ.map_one)

theorem orbit [Stepanov L] (n : N X) (hε : 0 < ε) : ∃ h > 0, ∀ᶠ p in cofinite,
    placesOver D p {v | ∃ k : ℕ, ε < locDist v (h * Real.log p * D.ord p v) X (ρ (T.frob (p, v) ^ k) X)} ≤ .ofReal ε := by
  have e5 : 0 < ε / 5 := by positivity
  obtain ⟨Z', q, C, small, same⟩ := T.curves (Metric.tendsto_nhds.1 (ρ.tendsto_one n) _ e5)
  obtain ⟨Y, nY, near, fix⟩ := Arms.near_fixed ρ q n fun u e => (dist_comm ..).trans_le (small u e).out.le
  obtain ⟨x, e⟩ : ∃ x : Z' → L.Sub Unit, ∀ z, x (q z) = ρ z Y := ⟨fun z => ρ (Function.surjInv q.surjective z) Y, fun z => by
    dsimp only
    rw [← inv_mul_cancel_right (Function.surjInv ..) z, ρ.mul_apply _ _ nY, fix (_ * _) (by simp [Function.surjInv_eq q.surjective])]⟩
  have c := T.isCode nY
  have code : IsCode D C.frob x := by
    refine ⟨Metric.uniformContinuous_iff.2 fun ε p => ?_, fun ε p => (c.cheap ε p).imp fun A k => q.surjective.forall.2 fun z => by simpa [e] using k z,
      fun ε p => (c.crosses ε p).imp fun h k => ⟨k.1, q.surjective.forall.2 fun z => most_iff.2 ?_⟩⟩
    · have cx : Continuous x := q.isOpenQuotientMap.isQuotientMap.continuous_iff.2 (by simpa only [Function.comp_def, e] using ρ.continuous nY)
      refine (Metric.continuous_iff.1 cx 1 ε p).imp fun r k => ⟨k.1, q.surjective.forall₂.2 fun a b d => ?_⟩
      have := k.2 (q (a * b⁻¹)) (by rwa [← dist_mul_right _ _ (q b), ← map_mul, inv_mul_cancel_right, one_mul])
      rw [← map_one q.hom, e, e, ← (ρ b).dist_eq (ρ.mem _ nY) (ρ.mem _ nY), ← ρ.mul_apply _ _ nY, ← ρ.mul_apply _ _ nY] at this
      simpa [e] using this
    · filter_upwards [most_iff.1 (k.2 z), Integers.most_le_likely (Integers.likely_of_ae (Q := fun ω => C.frob ω = q (T.frob ω)) same)] with ω l s
      simpa only [show _ = _ from s, ← map_inv, ← map_mul, e, q.exp_hom] using l
  refine (Stepanov.orbit_code 1 code e5).imp fun h k => ⟨k.1, (k.2.and same).mono fun p l => le_trans (measure_mono_ae ?_) (l.1.trans (by gcongr; linarith))⟩
  filter_upwards [l.2] with v s ⟨j, bad⟩
  refine ⟨j, ?_⟩
  rw [one_mul, s, ← map_pow, ← map_one q.hom, e, e, ρ.one_apply nY]
  grw [Integers.locDist_le_add _ _ _ _ Y (ρ (T.frob (p, v) ^ j) Y), (ρ _).dist_eq n nY] at bad
  linarith

end CurveInverseLimit
end GaussianFoundations.Motives
end
end

-- Motives/FlagCodes/CodeOrbits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set Galois GaussianFoundations.Flag
open Integers (PrimePlace placesOver Acts locDist)
variable {L : Lin} [World L] {Z : Flow} {N : SubField L} (ρ : Acts Z N) {y z : L.SubspaceFlag} {u u' : Z} {ε : ℝ}

open Classical in
def move (u : Z) (y : L.SubspaceFlag) : L.SubspaceFlag := if h : y.In (N ·) then ⟨fun t => ρ u (y t), fun _ _ l => (ρ u).mono (h _) (h _) (y.antitone l),
  y.law, inferInstance, y.law_univ, fun t => (y.law_Ici t).trans ((ρ u).rk_eq (h t)).symm, y.memLp⟩ else y

variable {ρ}

theorem move_apply (h : y.In (N ·)) (t) : move ρ u y t = ρ u (y t) := by rw [move, dif_pos h]; rfl
theorem move_in (h : y.In (N ·)) : (move ρ u y).In (N ·) := fun t => move_apply h t ▸ ρ.mem u (h t)

theorem move_move (h : y.In (N ·)) : move ρ u' (move ρ u y) = move ρ (u * u') y :=
  Flag.ext fun t => by rw [move_apply (move_in h), move_apply h, move_apply h, ρ.mul_apply _ _ (h t)]

theorem law_move (h : y.In (N ·)) : (move ρ u y).law = y.law := law_eq _ fun t => by rw [move_apply h, law_Ici]; exact ((ρ u).rk_eq (h t)).symm

theorem d2_move (h : y.In (N ·)) (k : z.In (N ·)) : d2 (move ρ u y) (move ρ u z) = d2 y z := by
  rw [d2, d2, joint_eq _ _ (J := joint y z) fun s t => ?_]
  rw [joint_quadrant, move_apply h, move_apply k]
  exact ((ρ u).rk_eq (N.inf (h s) (k t))).symm.trans (congrArg rk ((ρ u).map_inf (h s) (k t)))

theorem smul_in (ρ : Acts Z N) (h : y.In (N ·)) (τ : Aut L) : (τ • y).In (N ·) := fun t => N.map (N.inf (N.comap (h t)) (ρ.constants_le τ.2.1))

theorem move_smul (h : y.In (N ·)) (τ : Aut L) : move ρ u (τ • y) = τ • move ρ u y := Flag.ext fun t => by
  have g : N (Aut.graph τ) := ρ.constants_le τ.2.1
  rw [move_apply (smul_in ρ h τ), Aut.smul_apply, Aut.smul_apply, move_apply h]
  refine ((ρ u).map_map _ (N.inf (N.comap (h t)) g)).trans (congrArg _ (((ρ u).map_inf (N.comap (h t)) g).trans ?_))
  exact congrArg₂ _ ((ρ u).map_comap _ (h t)) (ρ.const u τ.2.1)

theorem exists_steps (ρ : Acts Z N) (h : y.In (N ·)) (e : 0 < ε) : ∃ z : L.SubspaceFlag, z.In (N ·) ∧ z.IsFinite ∧ d2 z y ≤ ε ∧ ∃ b > 0, z.LawSupportedIn (Icc (-b) b) ∧
    ∃ δ > 0, ∀ (u) (d : L.Sub Unit → L.Sub Unit → ℝ), (∀ X Y, d X Y ≤ dist X Y) → (∀ t, d (z t) (ρ u (z t)) ≤ δ) →
      (b - -b) * (2 * ∫ t, d (z t) (move ρ u z t)) ≤ ε ^ 2 := by
  obtain ⟨z, f, d, -, -, i⟩ := exists_isFinite y e
  have n := i _ (isLat_class N.toClass) h
  obtain ⟨S, s⟩ := f.exists_finset_lawSupportedIn
  obtain ⟨b, p, l⟩ := S.finite_toSet.isBounded.subset_closedBall_lt 0 0
  have s : z.LawSupportedIn (Icc (-b) b) := s.mono (by simpa [Real.closedBall_eq_Icc] using l)
  refine ⟨z, n, f, d, b, p, s, ε ^ 2 / (8 * b ^ 2), by positivity, fun u d l k => ?_⟩
  suffices ∫ t, d (z t) (move ρ u z t) ≤ (b + b) * (ε ^ 2 / (8 * b ^ 2)) by rw [sub_neg_eq_add]; grw [this]; field_simp; norm_num
  by_cases i : Integrable fun t => d (z t) (move ρ u z t)
  swap; · rw [integral_undef i]; positivity
  refine (integral_mono (g := (Icc (-b) b).indicator fun _ => ε ^ 2 / (8 * b ^ 2)) i (by simp [integrable_indicator_iff]) fun t => ?_).trans_eq
    (by simp [p.le])
  rw [lawSupportedIn_Icc_iff] at s
  simp only [move_apply n, indicator_apply]; split_ifs with m
  · exact k t
  refine (l ..).trans ?_
  obtain m | m := not_and_or.1 m
  · simp [top_unique (s.1 ▸ z.antitone (le_of_not_ge m))]
  · simp [s.2 t (not_le.1 m)]

theorem lawSupportedIn_move {S} (h : y.In (N ·)) (s : y.LawSupportedIn S) : (move ρ u y).LawSupportedIn S := by rwa [LawSupportedIn, law_move h]

theorem continuous_move (h : y.In (N ·)) : Continuous fun u => Sq.mk (move ρ u y) := Metric.continuous_iff'.2 fun a ε e => by
  obtain ⟨z, n, f, d, b, p, s, δ, q, k⟩ := exists_steps ρ (move_in (ρ := ρ) (u := a) h) (ε := ε / 4) (by positivity)
  filter_upwards [((continuous_const_mul a⁻¹).tendsto' a 1 (by simp)).eventually ((f.eventually_all (p := fun X u => dist (ρ u X) X < δ)).2 (forall_mem_range.2 fun t =>
    Metric.tendsto_nhds.1 ((ρ.continuous (n t)).tendsto' 1 _ (ρ.one_apply (n t))) δ q))] with u c
  have l := k (a⁻¹ * u) dist (fun _ _ => le_rfl) fun t => (dist_comm ..).trans_le (c _ ⟨t, rfl⟩).le
  rw [(integrates_dist ..).eq] at l
  have := le_of_sq_le_sq ((d2_sq_le_dist s (lawSupportedIn_move (ρ := ρ) (u := a⁻¹ * u) n s)).trans (by nlinarith : _ ≤ (ε / 4) ^ 2)) (by positivity)
  have m := d2_move (ρ := ρ) (u := a⁻¹ * u) n (move_in (ρ := ρ) (u := a) h)
  rw [move_move h, mul_inv_cancel_left] at m
  have t := dist_triangle4 (Sq.mk (move ρ a y)) ⟨z⟩ ⟨move ρ (a⁻¹ * u) z⟩ ⟨move ρ u y⟩
  rw [dist_comm]; simp only [Sq.dist_eq] at t ⊢; linarith [d2_comm z (move ρ a y)]

theorem continuous_smul {X : Type*} [TopologicalSpace X] {τ : X → Aut L} {y : X → L.SubspaceFlag} (h : IsLocallyConstant τ) (c : Continuous fun x => Sq.mk (y x)) :
    Continuous fun x => Sq.mk (τ x • y x) := Metric.continuous_iff'.2 fun a ε e => by
  filter_upwards [h.eventually_eq a, Metric.continuous_iff'.1 c a ε e] with x e d; simpa [e] using d

variable (Z) in
structure Line where
  toFun : ℝ → Z
  continuous : Continuous toFun
  add (s t) : toFun (s + t) = toFun s * toFun t
  pos (ξ) : Z.pos (toFun ξ) = ξ

namespace Line
variable (l : Line Z)

def colours : Z →* Z.ker × Z.ker :=
  let c : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  c.prod (c.comp (.mk' (fun z => l.toFun (Z.pos z)) (by simp [l.add])))

def group : Subgroup (Z.ker × Z.ker) := l.colours.range.topologicalClosure

instance : CompactSpace l.group := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

def hom : Z →ₜ* l.group := ⟨l.colours.codRestrict _ fun z => subset_closure ⟨z, rfl⟩, .subtype_mk (.prodMk (Z.continuous_phase.subtype_mk _)
  ((Z.continuous_phase.comp (l.continuous.comp Z.continuous_pos)).subtype_mk _)) _⟩

theorem denseRange : DenseRange l.hom := Subtype.dense_iff.2 (closure_mono fun _ ⟨z, e⟩ => ⟨_, ⟨z, rfl⟩, e⟩)

variable (ρ) in
def Holds (Y : ℝ → L.SubspaceFlag) : Prop := (Y 0).In (N ·) ∧ ∀ ξ, move ρ (l.toFun ξ) (Y 0) = Y ξ

end Line

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {F : Frobenii D} (T : CurveInverseLimit F ρ) {l : Line Z} {γ : GalQ →* Aut L}

def arm (γ : GalQ →* Aut L) (y : L.SubspaceFlag) (g : l.group) : L.SubspaceFlag := γ (T.galois g.1.1) • move ρ (g.1.2 / g.1.1) y

theorem continuous_mk_arm (c : IsLocallyConstant γ) (h : y.In (N ·)) : Continuous fun g : l.group => Sq.mk (arm T γ y g) :=
  continuous_smul (c.comp_continuous (by fun_prop)) ((continuous_move h).comp (f := fun g : l.group => (g.1.2 / g.1.1 : Z)) (by fun_prop))

theorem arm_hom_eq_smul_move (u) : arm T γ y (l.hom u) = γ (T.galois u) • move ρ (l.toFun (Z.pos u) / u) y := by
  change γ (T.galois (Z.phase u)) • move ρ (Z.phase (l.toFun (Z.pos u)) / Z.phase u) y = _
  have e t : T.galois (Z.real t) = 1 := by simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => T.galois (Z.real t)) ((map_continuous T.galois).comp Z.continuous_real) t 0
  rw [← map_div]; simp [Z.phase_apply, l.pos, -map_div, e]

variable (D) in
def smallThicknessLargePrimeFilter : Filter ((ℝ × Nat.Primes) × L.Place) := probably ((𝓝[>] 0).curry cofinite) (placesOver D ·.2)

variable (D) in
abbrev thinDist (x : (ℝ × Nat.Primes) × L.Place) : L.SubspaceFlag → L.SubspaceFlag → ℝ := rampDist x.2 (x.1.1 * Real.log x.1.2 * D.ord x.1.2 x.2)

variable [Averages L]

theorem abs_rampDist_sub (v a) (y z y' z' : L.SubspaceFlag) : |rampDist v a y z - rampDist v a y' z'| ≤ rampDist v a y y' + rampDist v a z z' := by
  have t := rampDist_triangle (L := L) v a; have c := rampDist_comm (L := L) v a
  rw [abs_le]; constructor <;> linarith [t y y' z, t y' z' z, t y' y z', t y z z', c y y', c z z']

theorem abs_rampDist_sub_le (v a) (y z y' z' : L.SubspaceFlag) : |rampDist v a y z - rampDist v a y' z'| ≤ d2 y y' + d2 z z' :=
  (abs_rampDist_sub ..).trans (add_le_add (rampDist_le_l2Dist ..) (rampDist_le_l2Dist ..))

theorem integrable_rampDist (p Δ) (y z : L.SubspaceFlag) : Integrable (fun v => rampDist v (Δ * D.ord p v) y z) (placesOver D p) :=
  .of_bound (measurable_id.rampDist ((Places.measurable_order _).const_mul Δ)).aestronglyMeasurable (d2 y z)
    (.of_forall fun _ => by simpa [abs_of_nonneg] using rampDist_le_l2Dist ..)

theorem smallThicknessLargePrimeFilter_typical (y z : L.SubspaceFlag) (e : 0 < ε) : ∀ᶠ x in smallThicknessLargePrimeFilter D, |d2 y z - thinDist D x y z| ≤ 5 * ε := by
  obtain ⟨y', s, a, -⟩ := exists_simple y e
  obtain ⟨z', s', b, -⟩ := exists_simple z e
  refine probably_iff.2 fun c k => eventually_curry_iff.2 (eventually_nhdsWithin_of_forall fun h (p : 0 < h) => ?_)
  have t (C : ℝ) := (tendsto_const_nhds (x := C).div_atTop (Integers.tendsto_log_prime.const_mul_atTop p)).sqrt
  filter_upwards [((t (2 * y'.height.toReal)).add (t (2 * z'.height.toReal))).eventually_le_const (u := ε * c) (by simp; positivity)] with q l
  have := d2_le_integral_rampDist D q (mul_pos p (Integers.log_prime_pos q)) s.height_ne_top s'.height_ne_top
  have i := integrable_rampDist (D := D) q (h * Real.log q) y' z'
  refine markov ((integrable_const (d2 y' z')).sub i) e (by rw [integral_sub' (integrable_const _) i, integral_const, probReal_univ, one_smul]; linarith)
    (.of_forall fun v => ⟨sub_nonneg.2 (rampDist_le_l2Dist ..), fun l => ?_⟩)
  rw [Pi.sub_apply] at l
  rw [abs_of_nonneg (sub_nonneg.2 (rampDist_le_l2Dist ..))]
  linarith [le_of_abs_le (abs_rampDist_sub_le v (h * Real.log q * D.ord q v) y' z' y z), d2_triangle y y' z, d2_triangle y' z' z, d2_comm y y']

variable [Stepanov L]

theorem smallThicknessLargePrimeFilter_orbit (h : y.In (N ·)) (e : 0 < ε) : ∀ᶠ x in smallThicknessLargePrimeFilter D, ∀ k : ℕ, thinDist D x y (move ρ (T.frob (x.1.2, x.2) ^ k) y) ≤ 3 * ε := by
  obtain ⟨z, n, f, d, b, p, s, δ, q, key⟩ := exists_steps ρ h e
  have step : ∀ X ∈ range z, ∀ᶠ x in smallThicknessLargePrimeFilter D, ∀ k : ℕ,
      locDist x.2 (4 * b * x.1.1 * Real.log x.1.2 * D.ord x.1.2 x.2) X (ρ (T.frob (x.1.2, x.2) ^ k) X) ≤ δ :=
    forall_mem_range.2 fun t => probably_iff.2 fun c k => eventually_curry_iff.2 <| by
      obtain ⟨h₀, p₀, o⟩ := T.orbit (n t) (lt_min q k)
      filter_upwards [nhdsWithin_le_nhds (((continuous_const_mul (4 * b)).tendsto' 0 0 (by simp)).eventually_le_const p₀)] with h (l : _ ≤ _)
      filter_upwards [o] with p o
      refine (measure_mono fun v m => ?_).trans (o.trans (by gcongr; simp))
      refine (not_forall.1 m).imp fun k m => (min_le_left ..).trans_lt ((not_le.1 m).trans_le (Integers.monotone_locDist _ _ _ ?_))
      have := Places.order_nonneg (D.div p) v
      gcongr
  have pos : ∀ᶠ x in smallThicknessLargePrimeFilter D, 0 < x.1.1 ∧ LiesOver D x.1.2 x.2 := probably_of_ae
    (eventually_curry_iff.2 (eventually_nhdsWithin_of_forall fun _ h => .of_forall fun p => (ae_liesOver D p).mono fun _ => And.intro h))
  filter_upwards [f.eventually_all.2 step, pos] with x l ⟨h₁, o⟩ k
  have := o.pos
  have := Integers.log_prime_pos x.1.2
  have l := key _ _ (Integers.locDist_le _ _) fun t => l _ ⟨t, rfl⟩ k
  generalize T.frob (x.1.2, x.2) ^ k = u at *
  have s' := lawSupportedIn_move (ρ := ρ) (u := u) n s
  have : thinDist D x z (move ρ u z) ≤ ε := le_of_sq_le_sq ((rampDist_sq_le _ _ s s').trans (le_trans (mul_le_mul_of_nonneg_left
    (rampDist₁_le_reduced o.regular s s' (by positivity) (by positivity) (le_of_eq (by ring))) (by linarith)) l)) e.le
  have m : |thinDist D x _ _ - thinDist D x _ _| ≤ _ := abs_rampDist_sub_le _ _ z (move ρ u z) y (move ρ u y)
  rw [d2_move n h, abs_le] at m; linarith

theorem smallThicknessLargePrimeFilter_compact {K : Set (Sq (L.Sub Unit))} (c : IsCompact K) (n : ∀ y ∈ K, y.1.In (N ·)) (e : 0 < ε) : ∀ᶠ x in smallThicknessLargePrimeFilter D, ∀ y ∈ K, ∀ z ∈ K, ∀ k k' : ℕ,
    |d2 y.1 z.1 - thinDist D x (move ρ (T.frob (x.1.2, x.2) ^ k) y.1) (move ρ (T.frob (x.1.2, x.2) ^ k') z.1)| ≤ ε := by
  have e : 0 < ε / 15 := by positivity
  obtain ⟨S, sub, f, cov⟩ := c.finite_cover_balls e
  filter_upwards [f.eventually_all.2 fun y m => smallThicknessLargePrimeFilter_orbit T (n y (sub m)) e,
    f.eventually_all.2 fun y _ => f.eventually_all.2 fun z _ => smallThicknessLargePrimeFilter_typical (D := D) y.1 z.1 e] with x o t y hy z hz k k'
  obtain ⟨y', my, dy⟩ := mem_iUnion₂.1 (cov hy)
  obtain ⟨z', mz, dz⟩ := mem_iUnion₂.1 (cov hz)
  have a := o y' my k; have b := o z' mz k'; have t := t y' my z' mz
  generalize T.frob (x.1.2, x.2) ^ k = u at a ⊢
  generalize T.frob (x.1.2, x.2) ^ k' = u' at b ⊢
  have h₁ : |thinDist D x _ _ - thinDist D x _ _| ≤ _ := abs_rampDist_sub_le _ _ (move ρ u y.1) (move ρ u' z.1) (move ρ u y'.1) (move ρ u' z'.1)
  have h₂ : |thinDist D x _ _ - thinDist D x _ _| ≤ _ := abs_rampDist_sub _ _ y'.1 z'.1 (move ρ u y'.1) (move ρ u' z'.1)
  have h₃ := dist_dist_dist_le y z y' z'
  rw [d2_move (n y hy) (n _ (sub my)), d2_move (n z hz) (n _ (sub mz))] at h₁
  simp only [Metric.mem_ball, Sq.dist_eq, Real.dist_eq, abs_le] at dy dz t h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem thinly_dist_arm_le (c : IsLocallyConstant γ) {Y Y' : ℝ → L.SubspaceFlag} (h : l.Holds ρ Y) (h' : l.Holds ρ Y') (u : Z) (e : 0 < ε) : ∀ᶠ x in smallThicknessLargePrimeFilter D, ∀ k k' : ℕ,
    |d2 (arm T γ (Y 0) (l.hom (u * T.frob (x.1.2, x.2) ^ k))) (arm T γ (Y' 0) (l.hom (u * T.frob (x.1.2, x.2) ^ k'))) - thinDist D x
      (γ (F (x.1.2, x.2) ^ k) • Y (Z.pos u + k * Real.log x.1.2)) (γ (F (x.1.2, x.2) ^ k') • Y' (Z.pos u + k' * Real.log x.1.2))| ≤ ε := by
  let K (y : L.SubspaceFlag) := (fun a : GalQ × Z => Sq.mk (γ a.1 • move ρ a.2 y)) '' univ ×ˢ (Z.pos ⁻¹' {Z.pos u})
  have cpt {y : L.SubspaceFlag} (n : y.In (N ·)) : IsCompact (K y) := (isCompact_univ.prod (Z.isCompact_preimage_pos isCompact_singleton)).image
    (continuous_smul (c.comp_continuous continuous_fst) (continuous_move n).snd')
  have mem {y : L.SubspaceFlag} (n : y.In (N ·)) : ∀ z ∈ K y, z.1.In (N ·) := forall_mem_image.2 fun _ _ => smul_in ρ (move_in n) _
  have fr : ∀ᶠ x in smallThicknessLargePrimeFilter D, γ (T.galois (T.frob (x.1.2, x.2))) = γ (F (x.1.2, x.2)) :=
    probably_of_ae (eventually_curry_iff.2 (.of_forall fun _ => T.map_frob γ c))
  filter_upwards [smallThicknessLargePrimeFilter_compact T ((cpt h.1).union (cpt h'.1)) (fun z m => m.elim (mem h.1 z) (mem h'.1 z)) e, fr] with x t fr k k'
  have p : _ = Real.log x.1.2 := T.pos_frob (x.1.2, x.2)
  generalize T.frob (x.1.2, x.2) = θ at t fr p ⊢
  have key {Y : ℝ → L.SubspaceFlag} (h : l.Holds ρ Y) (k : ℕ) : ∃ y ∈ K (Y 0), arm T γ (Y 0) (l.hom (u * θ ^ k)) = γ (T.galois u) • move ρ u⁻¹ y.1 ∧
      γ (F (x.1.2, x.2) ^ k) • Y (Z.pos u + k * Real.log x.1.2) = move ρ (θ ^ k) y.1 := by
    refine ⟨_, ⟨(F (x.1.2, x.2) ^ k, l.toFun (Z.pos u + k * Real.log x.1.2) / θ ^ k), by simp [l.pos, p], rfl⟩, ?_⟩
    simp only [arm_hom_eq_smul_move, move_smul (move_in h.1), move_move h.1, div_mul_cancel, h.2]
    simp [fr, p, mul_smul, div_eq_mul_inv, mul_assoc]
  obtain ⟨y, m, a, b⟩ := key h k
  obtain ⟨y', m', a', b'⟩ := key h' k'
  rw [a, a', b, b', Aut.d2_smul, d2_move (mem h.1 y m) (mem h'.1 y' m')]
  exact t y (.inl m) y' (.inr m') k k'

end GaussianFoundations.Motives.Arms
end
end

-- Motives/FlagCodes/Recurrence.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set GaussianFoundations.Flag Real Galois
open Integers (PrimePlace placesOver window most most_iff Acts)
variable {L : Lin} [World L] {S : Set Site} {A C : ℕ → ℝ × ℝ → L.SubspaceFlag} {K : Ladder L S} {ε : ℝ}

variable (S A) in
structure Family : Prop where
  on (a i) : (A a i).In (On S ·)
  height_le (a κ ξ) : (A a (κ, ξ)).height ≤ .ofReal (exp ξ)
  position (a κ) : UniformContinuous fun ξ => Sq.mk (A a (κ, ξ))
  push (a ξ) : Continuous fun κ => Sq.mk (A a (κ, ξ))

theorem Family.family_of_corrects (h : Family S A) (c : K.Corrects A C) : Family S C := ⟨fun a i => c.on a (h.on · i), fun a κ ξ => c.height_le a (h.height_le · κ ξ),
  fun a κ => c.uniformContinuous a (h.position · κ), fun a ξ => c.continuous a (h.push · ξ)⟩

variable (Q : IndependentSpectators L S (ℕ × ℚ))

def stacked (C : ℕ → ℝ × ℝ → L.SubspaceFlag) (ξ : ℝ) : L.Sub Unit := Q.sum fun i => C i.1 (i.2, ξ)

theorem Family.exists_line (h : Family S C) {Z : Flow} {N : SubField L} {ρ : Acts Z N} (l : LiesAlong ρ (stacked Q C)) :
    ∃ l : Line Z, ∀ a κ, l.Holds ρ fun ξ => C a (κ, ξ) := by
  obtain ⟨n, z, c, add, e⟩ := l
  have rat ξ := Q.recover (ρ (z ξ)) (fun _ n => ⟨ρ.constants_le n, ρ.const _ n⟩) (fun _ => h.on _ _) (fun _ => h.on _ _) n (e ξ).2.symm
  refine ⟨⟨z, c, add, fun ξ => (e ξ).1⟩, fun a κ => ?_⟩
  have m κ : (C a (κ, 0)).In (N ·) := Rat.denseRange_cast.induction_on κ
    ((isClosed_in (N.closed _)).preimage (Sq.continuous_val.comp (h.push a 0))) fun q t => (rat 0 (a, q) t).1
  refine ⟨m κ, fun ξ => congrArg Sq.val (congrFun (Rat.denseRange_cast.equalizer (g := fun κ => Sq.mk (move ρ (z ξ) (C a (κ, 0)))) ?_ (h.push a ξ)
    (funext fun q => Sq.ext (Flag.ext fun t => (move_apply (m _) t).trans (rat ξ (a, q) t).2))) κ)⟩
  simpa only [Metric.continuous_iff', Sq.dist_eq, d2_move (m _) (m _)] using (h.push a 0)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

variable (D) in
def HasPositiveWindowDensity (P : PrimePlace L → Prop) : Prop := ∀ ι > 0, ∃ c > 0, ∀ᶠ t in atTop, c ≤ window D ι t {ω | P ω}

theorem HasPositiveWindowDensity.mp {P P' : PrimePlace L → Prop} (h : HasPositiveWindowDensity D P) (k : ∀ᶠ ω in most D, P ω → P' ω) : HasPositiveWindowDensity D P' := fun ι i => by
  obtain ⟨c, p, h⟩ := h ι i
  refine ⟨c / 2, ENNReal.half_pos p.ne', ?_⟩
  filter_upwards [h, (most_iff.2 k ι).eventually_lt_const (ENNReal.half_pos p.ne')] with t h k
  contrapose! h
  exact ((measure_mono fun ω => by grind).trans (measure_union_le ..)).trans_lt ((ENNReal.add_lt_add h k).trans_eq c.add_halves)

variable (D) in
def IsRecurrentFamily (A : ℕ → ℝ × ℝ → L.SubspaceFlag) : Prop := ∀ s : Finset (ℝ × ℝ), ∀ ε > 0, ∀ᶠ a in atTop, ∃ h > 0,
  HasPositiveWindowDensity D fun ω => ∀ i ∈ s, rampDist ω.2 (lowOrder D h ω) (A a i) (A a (i.1, i.2 - log ω.1)) ≤ ε

theorem most_liesOver : ∀ᶠ ω in most D, LiesOver D ω.1 ω.2 := Integers.most_le_likely (Integers.likely_of_ae (.of_forall (ae_liesOver D)))

variable [Averages L]

theorem Family.recurs (f : Family S A) (c : K.Corrects A C) (r : IsRecurrentFamily D A) (s : Finset (ℕ × ℝ × ℝ)) (e : 0 < ε) : ∃ h > 0,
    HasPositiveWindowDensity D fun ω => ∀ i ∈ s, flagDist ω.2 (lowOrder D h ω) (C i.1 i.2) (C i.1 (i.2.1, i.2.2 - log ω.1)) ≤ ε := by
  have e : 0 < ε / 5 := by positivity
  obtain ⟨l, ⟨h, p, r⟩, c, le⟩ := ((r (s.image Prod.snd) _ e).and ((c _ e).and (s.eventually_all.2 fun i _ => eventually_ge_atTop i.1))).exists
  refine ⟨ε / 5 * h, by positivity, r.mp ?_⟩
  filter_upwards [most_liesOver, s.eventually_all.2 fun i _ => K.most_descend (D := D) (List.Ico i.1 l) e p (f.height_le l i.2.1) i.2.2] with ω o t r i m
  have a : 0 < lowOrder D h ω := mul_pos (mul_pos p (Integers.weight_pos _)) o.pos
  rw [show lowOrder D (ε / 5 * h) ω = ε / 5 * lowOrder D h ω by simp only [lowOrder, mul_assoc]]
  grw [flagDist, reduced_le_rampDist₁ o.regular _ _ a (mul_pos e a), rampDist₁_le, mul_div_cancel_right₀ _ a.ne']
  have := abs_le.1 ((abs_rampDist_sub_le ω.2 (lowOrder D h ω) ..).trans (add_le_add (c _ (le i m) i.2) (c _ (le i m) (i.2.1, i.2.2 - log ω.1))))
  linarith [t i m, r _ (Finset.mem_image_of_mem _ m)]

theorem Family.recurrent [Locals L] (f : Family S A) (c : K.Corrects A C) (r : IsRecurrentFamily D A) : Recurrent D (stacked Q C) := by
  have g := f.family_of_corrects c
  refine ⟨Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε e => ?_, fun ε e => ?_, fun Ξ ε e ι i => ?_⟩
  · obtain ⟨s, h⟩ := (Q.eventually_sum (half_pos e)).exists
    have t := tendsto_finsetSum s fun i _ => tendsto_uniformity_iff_dist_tendsto_zero.1 (g.position i.1 i.2)
    filter_upwards [t.eventually_le_const (u := ε / 2) (by simpa)] with x l
    refine ((h _ fun _ => g.on _ _).2 _ fun _ => g.on _ _).trans (le_trans ?_ (add_halves ε).le)
    gcongr
    exact le_trans (Finset.sum_le_sum fun _ _ => by simpa using dist_le_d2 (α := L.Sub Unit) _ _) l
  · obtain ⟨s, h⟩ := (Q.eventually_sum e).exists
    refine ⟨s.card, fun ξ => ?_⟩
    obtain ⟨X, d, l⟩ := (h (fun i => C i.1 (i.2, ξ)) fun _ => g.on _ _).1
    have := (eheight_le_iff (c := s.card * exp ξ) (by positivity)).1 (l.trans ((Finset.sum_le_sum fun _ _ => g.height_le ..).trans (by simp)))
    exact ⟨X, this.1, d, this.2⟩
  · obtain ⟨s, l⟩ := (Q.eventually_locDist (half_pos e)).exists
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) s.card
    obtain ⟨h, p, r⟩ := f.recurs c r ((s ×ˢ Ξ).image fun i => (i.1.1, i.1.2, i.2)) d
    refine ⟨h, p, r.mp (most_liesOver.mono fun ω o r ξ m => ?_) ι i⟩
    rw [Integers.thickDist, ← mul_assoc]
    refine (l _ o.regular _ (mul_pos (mul_pos p (Integers.weight_pos _)) o.pos) _ _ (fun _ => g.on _ _) fun _ => g.on _ _).trans ?_
    have := Finset.sum_le_card_nsmul s _ δ fun i k => r _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product k m))
    rw [nsmul_eq_mul] at this; linarith

end GaussianFoundations.Motives.Arms
end
end

-- SlidingFunctions/Digits/Scrambling/Criteria.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BesselInequality
open GaussianFoundations.Motives Filter Topology MeasureTheory ProbabilityTheory Set Function
variable {ℓ n N : ℕ} {I B B' : Type} {k : (I → Fin ℓ) → B} {ε ε' : ℝ} {S : Set I} {δ : (I → Fin ℓ) → UnitAddCircle}

theorem NearUniform.nonneg (h : NearUniform ε k) : 0 ≤ ε := by simpa using h.le ∅
theorem NearUniform.mono (h : NearUniform ε k) (l : ε ≤ ε') : NearUniform ε' k := ⟨h.1, fun A => by grw [h.le, l]⟩

theorem NearUniform.equiv (h : NearUniform ε k) (e : B ≃ B') : NearUniform ε fun x => e (k x) :=
  ⟨h.1.map _, fun A => by simpa [Nat.card_congr e] using h.le (A.map e.symm)⟩

theorem NearUniform.scrambles (h : NearUniform ε fun x => lead (ℓ ^ N) (δ x)) (f : Finitary δ) : Scrambles N ε δ :=
  ⟨f, 0, N, zero_add _, by have := h.nonneg; push_cast; positivity, by simpa⟩

variable [l : Fact (1 < ℓ)]

theorem NearUniform.of_le [Finite B] (f : Finitary k) (p : 0 ≤ ε) (h : ∀ b, unif.real {x | k x = b} ≤ (1 + ε) / Nat.card B) : NearUniform ε k := by
  refine ⟨f, fun A => ?_⟩
  have : (A.card : ℝ) / Nat.card B ≤ 1 := div_le_one_of_le₀ (by simpa using ncard_le_card (A : Set B)) (by simp)
  grw [show {x | k x ∈ A} = ⋃ b ∈ A, {x | k x = b} by ext; simp, measureReal_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ _ fun b _ => h b]
  linear_combination ε * this

theorem scrambles_offset (K : Control ℓ I) (h : N ≤ K.digits.card) (p : 0 ≤ ε) : Scrambles N ε K.offset := by
  have f : Finitary K.offset := ⟨_, K.dependsOn_offset⟩
  obtain ⟨m, e⟩ := exists_add_of_le h
  have r := reads_of_gates (m := N) (reads_const ()) (f.map (lead (ℓ ^ N))) (by simp) fun v =>
    (K.exists_add (h := fun _ => (v.val * ℓ ^ m : ℕ)) (S := ∅) (fun _ _ _ => rfl) (by simp)).imp fun γ h x => ⟨rfl, by
      rw [h.2.2, ← lead_add_toAddCircle, ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply, e]
      congr 3; simp [-ZMod.natCast_val, pow_add, field, NeZero.ne]⟩
  refine ((NearUniform.of_le (f.map _) le_rfl fun b => ?_).mono p).scrambles f
  rw [(r.congr (k' := fun x => lead (ℓ ^ N) (K.offset x)) (by simp)).law (by simp)]; simp

theorem exists_matching {Ω : Type} [Finite Ω] (f g : Ω → B) : ∃ σ : Equiv.Perm Ω, ∀ z w, f z ≠ g (σ z) → f z = g (σ w) → f w = g (σ w) := by
  classical
  obtain ⟨σ, h⟩ := Finite.exists_min fun σ : Equiv.Perm Ω => {z | f z ≠ g (σ z)}.ncard
  refine ⟨σ, fun z w a b => by_contra fun c => (h (σ * Equiv.swap z w)).not_gt (ncard_lt_ncard ⟨fun u => ?_, fun s => s a (by simpa)⟩)⟩
  simp only [mem_ofPred_eq, Equiv.Perm.mul_apply]; grind

theorem NearUniform.exists_reads (h : NearUniform ε k) (e : ε < 1 / 2) (c : Nat.card B = ℓ ^ n) (s : DependsOn k S) :
    ∃ k' : _ → B, Reads k' n ∧ DependsOn k' S ∧ unif.real {x | k x ≠ k' x} ≤ ε := by
  classical
  have : Finite B := Nat.finite_of_card_ne_zero (c ▸ NeZero.ne _)
  obtain ⟨T, u, d⟩ := h.1.exists_subset s
  let f z := k (updateFinset 0 T z)
  have back {k : (I → Fin ℓ) → B} (d : DependsOn k T) (x : I → Fin ℓ) : k (updateFinset 0 T (T.restrict x)) = k x := d (restrict_eq_iff_eqOn.1 (by simp))
  have le : n ≤ T.card := by
    by_contra! q
    have two : (2 : ℝ) ≤ ℓ := mod_cast l.out
    have b := h.le (Finset.univ.image f)
    simp only [show ∀ x, k x ∈ Finset.univ.image f from fun x => back d x ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)] at b
    grw [Finset.card_image_le, c] at b
    have : (ℓ : ℝ) ^ T.card / ℓ ^ n ≤ 1 / 2 := by
      grw [div_le_div_iff₀ (by positivity) two_pos, two, ← pow_succ, one_mul]; exact pow_le_pow_right₀ (by linarith) q
    simp at b; linarith
  obtain ⟨U, v, rfl⟩ := T.exists_subset_card_eq le
  obtain ⟨K, rfl⟩ := exists_digitRegister_on U c
  have d' : DependsOn K.read T := fun x y e => (K.read_eq _ _).2 fun i m => e i (v m)
  obtain ⟨σ, best⟩ := exists_matching f fun z => K.read (updateFinset 0 T z)
  let k' x := K.read ((Gate.ofPerm T σ).1 x)
  have r : Reads k' _ := K.reads.gate _
  refine ⟨k', r, ((Gate.ofPerm_on σ).dependsOn d').mono u, ?_⟩
  let A := (k '' {x | k x ≠ k' x}).toFinite.toFinset
  have same y (m : k' y ∈ A) : k y = k' y := by
    obtain ⟨x, m⟩ := (Finite.mem_toFinset _).1 m
    have := best (T.restrict x) (T.restrict y)
    simp only [f, ← Gate.restrict_ofPerm, back d, back d'] at this; exact this m.1 m.2
  have b := (measureReal_mono (s₁ := {x | k x ≠ k' x} ∪ {x | k' x ∈ A}) (s₂ := {x | k x ∈ A}) (μ := unif)
    (union_subset (fun x m => show k x ∈ A from (Finite.mem_toFinset _).2 ⟨x, m, rfl⟩) fun y m => show k y ∈ A from same y m ▸ m)).trans (h.le A)
  have a : unif.real {x | k' x ∈ A} = A.card / Nat.card B := (unif_real_comp_gate (K.finitary.map (· ∈ A)) _).trans (by simpa using K.unif_mem A)
  rw [measureReal_union (s₁ := {x | k x ≠ k' x}) (s₂ := {x | k' x ∈ A}) (disjoint_right.2 fun y m n => n (same y m))
    (r.1.map (· ∈ A)).measurableSet] at b; linarith

theorem bias (f : Finitary δ) (K : Control ℓ I) {α : UnitAddCircle} (d : DependsOn (fun x => δ x - K.u x • α) (↑K.digits)ᶜ) :
    ‖∫ x, wave (δ x) ∂unif‖ * ‖α‖ ≤ K.U⁻¹ := by
  have m := ((f.pair K.reads_u.1).map fun a => wave (a.1 - a.2 • α)).measurable
  have m' := (K.reads_u.1.map fun u => wave (u • α)).measurable
  have i : IndepFun (fun x => wave (δ x - K.u x • α)) (fun x => wave (K.u x • α)) unif :=
    indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t _ _ => (ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)).1 <| by
      obtain ⟨T, u, d⟩ := ((f.pair K.reads_u.1).map fun a => a.1 - a.2 • α).exists_subset d
      rw [ENNReal.toReal_mul]
      exact unif_and (dependsOn_map d (wave · ∈ s)) (dependsOn_map K.dependsOn_u fun u => wave (u • α) ∈ t) (Finset.disjoint_left.2 u)
  let u x : Fin (ℓ ^ K.digits.card) := ⟨_, K.u_lt x⟩
  have r : Reads u _ := K.reads_u.congr (by simp [u])
  have e : ∫ x, wave (K.u x • α) ∂unif = K.U⁻¹ • dirichlet (ℓ ^ K.digits.card) α := by
    rw [← integral_map (φ := u) (f := fun u => wave (u.1 • α)) r.1.measurable.aemeasurable .of_discrete, integral_fintype .of_finite, dirichlet,
      Finset.smul_sum]
    congr! 2 with j
    exact (map_measureReal_apply r.1.measurable .of_discrete).trans ((r.law (by simp) j).trans (by simp [Control.U]))
  have p := i.integral_fun_mul_eq_mul_integral m.aestronglyMeasurable m'.aestronglyMeasurable
  simp only [← wave_add, sub_add_cancel] at p
  grw [p, e, norm_mul, norm_integral_le_of_norm_le_const (C := 1) (by simp), norm_smul, mul_assoc, mul_assoc ‖_‖, norm_dirichlet_mul]
  simp [abs_of_pos K.U_pos]

theorem dist_centre (Q : ℕ) [NeZero Q] (t : UnitAddCircle) : dist t ((lead Q t).toAddCircle + ↑(2 * Q : ℝ)⁻¹) ≤ (2 * Q : ℝ)⁻¹ := by
  induction t using QuotientAddGroup.induction_on with | _ t
  have p : (0 : ℝ) < Q := mod_cast NeZero.pos _
  grw [Motives.Digit.lead_coe, ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_add, ← AddCircle.coe_sub, QuotientAddGroup.norm_mk_le_norm]
  refine abs_le.2 ⟨?_, ?_⟩ <;> field_simp <;> linarith [Int.floor_le (Q * t), Int.lt_floor_add_one (Q * t), mul_comm t Q ▸ Int.lt_floor_add_one (Q * t)]

theorem relation (ι : Type) [Fintype ι] : ∃ A : ℕ, ∀ N > 0, ∀ {I : Type} (δ : ι → (I → Fin ℓ) → UnitAddCircle), (∀ i, Finitary (δ i)) →
    NearUniform ((ℓ : ℝ) ^ N)⁻¹ (fun x i => lead (ℓ ^ N) (δ i x)) ∨ ∃ h : ι → ℤ, h ≠ 0 ∧ (∀ i, |h i| ≤ ℓ ^ (A * N)) ∧
      ∀ (K : Control ℓ I) (α : UnitAddCircle), DependsOn (fun x => ∑ i, h i • δ i x - K.u x • α) (↑K.digits)ᶜ → ‖α‖ ≤ (ℓ : ℝ) ^ (A * N) / K.U := by
  classical
  obtain ⟨A, H⟩ := erdos_turan ι
  refine ⟨A, fun N p I δ f => or_iff_not_imp_right.2 fun no => ?_⟩
  have := NeZero.pos ℓ
  have F : Finitary fun x i => δ i x := by
    choose T d using f
    exact ⟨Finset.univ.biUnion T, fun x y e => funext fun i => d i fun a m => e a (by simp; exact ⟨i, m⟩)⟩
  refine .of_le (F.map fun t i => lead (ℓ ^ N) (t i)) (by positivity) fun b => le_trans ?_ <|
    (H (ℓ ^ N) (Nat.one_lt_pow p.ne' l.out) unif δ (fun i => (f i).measurable) (fun h n b => ?_)
      fun i => (b i).toAddCircle + ↑(2 * (ℓ ^ N : ℕ) : ℝ)⁻¹).trans_eq (by simp)
  · exact measureReal_mono fun x e i => e ▸ dist_centre ..
  · contrapose! no
    refine ⟨h, n, by simpa [pow_mul'] using b, fun K α d => ?_⟩
    have := bias (F.map fun t => ∑ i, h i • t i) K d
    grw [← no.le, inv_mul_le_iff₀ (by positivity)] at this; simpa [pow_mul', div_eq_mul_inv] using this

theorem relation_linear (ι : Type) [Fintype ι] : ∃ A : ℕ, ∀ N > 0, ∀ {I J : Type} [Fintype J] (K : J → Control ℓ I) (α : J → ι → UnitAddCircle),
    Pairwise (Disjoint on fun j => (K j).digits) → NearUniform ((ℓ : ℝ) ^ N)⁻¹ (fun x i => lead (ℓ ^ N) (∑ j, (K j).u x • α j i)) ∨
      ∃ h : ι → ℤ, h ≠ 0 ∧ (∀ i, |h i| ≤ ℓ ^ (A * N)) ∧ ∀ j, ‖∑ i, h i • α j i‖ ≤ (ℓ : ℝ) ^ (A * N) / (K j).U := by
  classical
  refine (relation (ℓ := ℓ) ι).imp fun A H N p I J _ K α d => (H N p (fun i x => ∑ j, (K j).u x • α j i) fun i => ?_).imp_right
    fun ⟨h, n, b, e⟩ => ⟨h, n, b, fun j => e _ _ fun x y e => ?_⟩
  · exact ⟨Finset.univ.biUnion fun j => (K j).digits, fun x y e => Finset.sum_congr rfl fun j _ =>
      congrArg (· • _) ((K j).dependsOn_u fun a m => e a (by simp; exact ⟨j, m⟩))⟩
  · have s x : ∑ i, h i • ∑ j, (K j).u x • α j i = ∑ j, (K j).u x • ∑ i, h i • α j i := by
      simp only [Finset.smul_sum, smul_comm (h _)]; exact Finset.sum_comm
    simp only [s]; simp only [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right]
    exact Finset.sum_congr rfl fun j' m =>
      congrArg (· • ∑ i, h i • α j' i) ((K j').dependsOn_u fun a q => e a (Finset.disjoint_left.1 (d (Finset.ne_of_mem_erase m)) q))

theorem card_le_of_near {s : Finset B} (g : B → ℤ) {D : ℝ} (p : 0 ≤ D) (i : InjOn g s) (h : ∀ a ∈ s, ∀ b ∈ s, g a - g b ≤ D) : s.card ≤ D + 1 := by
  obtain rfl | n := s.eq_empty_or_nonempty
  · simp; positivity
  obtain ⟨b, m, least⟩ := s.exists_min_image g n
  have := Finset.card_le_card_of_injOn (t := .Icc (g b) (g b + ⌊D⌋)) g
    (fun a k => Finset.mem_Icc.2 ⟨least a k, sub_le_iff_le_add'.1 (Int.le_floor.2 (mod_cast h a k b m))⟩) i
  rw [Int.card_Icc] at this
  grw [← Int.floor_le D]; have := Int.floor_nonneg.2 p; norm_cast; omega

open Finset in
theorem card_floor_le (U Q : ℕ) [NeZero Q] {t : ℝ} (n : t ≠ 0) (j : ZMod Q) :
    Finset.card {u : Fin U | (⌊t * u.1⌋ : ZMod Q) = j} ≤ ((|t| * U + 1) / Q + 1) * (|t|⁻¹ + 1) := by
  have p : (0 : ℝ) < Q := mod_cast NeZero.pos _
  rw [card_eq_sum_card_image fun u : Fin U => ⌊t * u.1⌋, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (|t|⁻¹ + 1) fun v _ => card_le_of_near (fun u : Fin U => u.1) (by positivity) (fun _ _ _ _ e => by grind)
    fun a m b k => ?_).trans ?_
  · have := (Int.abs_sub_lt_one_of_floor_eq_floor ((mem_filter.1 m).2.trans (mem_filter.1 k).2.symm)).le
    rw [← mul_sub, abs_mul, ← le_div_iff₀' (by positivity)] at this; simpa using le_of_abs_le this
  rw [nsmul_eq_mul]; gcongr
  have e {v : ℤ} (h : (v : ZMod Q) = j) : v = Q * (v / Q) + j.val := by rw [← h, ZMod.val_intCast, Int.mul_ediv_add_emod]
  refine card_le_of_near (· / (Q : ℤ)) (by positivity) ?_ ?_ <;> simp only [InjOn, mem_coe, Finset.forall_mem_image, mem_filter_univ] <;> intro a m b k
  · intro q; rw [e m, q, ← e k]
  · have x := congrArg (Int.cast (R := ℝ)) (e m); have y := congrArg (Int.cast (R := ℝ)) (e k)
    have : t * (a.1 - b.1) ≤ |t| * U := by
      grw [le_abs_self (_ * _), abs_mul]; gcongr; exact abs_sub_le_of_nonneg_of_le (by simp) (by simp) (by simp) (by simp)
    push_cast at x y
    rw [le_div_iff₀ p]; linarith [Int.floor_le (t * a.1), Int.lt_floor_add_one (t * b.1)]

theorem scrambles_mul (a₁ a₀ : ℝ) (p : 0 < a₀) (ε : ℝ) (e : 0 < ε) : ∀ᶠ N in atTop, ∀ {I : Type} (K : Control ℓ I) (a : ℝ),
    2 * N ≤ K.digits.card → |a| ∈ Icc a₀ a₁ → Scrambles N ε fun x => ↑(a * (K.u x / K.U)) := by
  have o : (1 : ℝ) < ℓ := mod_cast l.out
  have lim (c : ℝ) := ((tendsto_const_nhds (x := c)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt o)).const_add 1
  obtain ⟨m, small⟩ := (((lim (2 / a₀)).mul (lim a₁)).eventually_le_const (u := 1 + ε) (by simpa)).exists
  filter_upwards [eventually_ge_atTop m, (tendsto_natCast_atTop_atTop.const_mul_atTop e).eventually_ge_atTop (m : ℝ)] with N h h' I K a fine ⟨lo, hi⟩
  obtain ⟨r, rfl⟩ := exists_add_of_le h
  have f := K.reads_u.1.map fun u : ℕ => (↑(a * (u / K.U)) : UnitAddCircle)
  refine ⟨f, m, r, rfl, h', .of_le (f.map fun t => lead (ℓ ^ r) (ℓ ^ m • t)) e.le fun j => ?_⟩
  have U := K.U_pos
  have a0 := p.trans_le lo
  let t := ℓ ^ (m + r) * a / K.U
  have abs : |t| = ℓ ^ (m + r) * |a| / K.U := by simp [t, abs_div, abs_of_pos U]
  let u x : Fin (ℓ ^ K.digits.card) := ⟨_, K.u_lt x⟩
  have R : Reads u _ := K.reads_u.congr (by simp [u])
  refine le_trans (measureReal_mono fun x e => ?_) (((NearUniform.of_le R.1 le_rfl fun b => by rw [R.law (by simp)]; simp).le
    {u | (⌊t * u.1⌋ : ZMod (ℓ ^ r)) = j}).trans ?_)
  · rw [mem_ofPred_eq, Finset.mem_filter_univ, ← e, ← AddCircle.coe_nsmul, Motives.Digit.lead_coe]; congr 2; simp [t, u]; ring
  have b : |t| ≤ a₁ / ℓ ^ m := by
    rw [abs, div_le_div_iff₀ U (by positivity), mul_comm _ |a|, mul_assoc, ← pow_add]
    exact mul_le_mul hi (pow_le_pow_right₀ o.le (by omega)) (by positivity) (by linarith)
  have b' : (1 + 1 / ℓ ^ r) / |a| ≤ 2 / a₀ := by gcongr; grw [← one_le_pow₀ o.le]; norm_num
  grw [card_floor_le _ _ (abs_pos.1 (by rw [abs]; positivity)), ← small, ← b, ← b', abs]
  apply le_of_eq; simp [Control.U]; field_simp; ring

instance : ErdosTuran ℓ := ⟨relation, relation_linear, NearUniform.exists_reads, scrambles_mul⟩

end GaussianFoundations.SlidingFunctions.BesselInequality
end
end

-- SlidingFunctions/Digits/Scrambling/Bessel.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BesselInequality
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Function Real
variable {L : Lin} [World L] {ℓ n m r N : ℕ} [l : Fact (1 < ℓ)] {R : Digits L ℓ} (c : Lead R) {I B ι : Type} [Fintype ι] {C ε : ℝ} {Λ : L.SubspaceFlag → ℝ}

theorem nonneg_of_isPairing (R : Digits L ℓ) (h : IsPairing C Λ) : 0 ≤ C := by
  have a := h.lipschitz (R.neutral_q (ones {.inr 0})) (R.neutral_q 0)
  have b := h.lipschitz (R.neutral_q 0) (R.neutral_q (ones {.inr 0}))
  rw [d2_comm] at b; rw [R.d2_q, sub_zero, R.norm_ones] at a b; simp at a b; linarith

structure Free (k : ι → State ℓ → ZMod (ℓ ^ r)) : Prop where
  finitary (i) : Finitary (k i)
  gate (i v) : ∃ γ : Gate Digit (Fin ℓ), ∀ ω, k i (γ.1 ω) = k i ω + v ∧ ∀ j ≠ i, k j (γ.1 ω) = k j ω

namespace Free
variable {k : ι → State ℓ → ZMod (ℓ ^ r)} (f : Free k)
include f

theorem reads (i) : Reads (k i) r := by
  simpa using (reads_of_gates (m := r) (reads_const ()) (f.1 i) (by simp) fun v => (f.2 i v).imp fun _ h ω => ⟨rfl, (h ω).1⟩).congr (by simp)

theorem bessel (R : Digits L ℓ) (h : IsPairing C Λ) {t : ℝ} (p : 0 ≤ t) : ∑ i, Λ (t • R.flag (k i)) ≤ C * (t * √(Fintype.card ι * r)) := by
  classical
  have key (s : Finset ι) : Reads (fun ω (i : s) => k i ω) (s.card * r) ∧ ∑ i ∈ s, Λ (t • R.flag (k i)) ≤ Λ (t • R.flag fun ω (i : s) => k i ω) := by
    induction s using Finset.induction with
    | empty =>
      rw [R.flag_congr (k' := fun _ => ()) (by simp [funext_iff])]
      exact ⟨by simpa using (reads_const ()).congr (by simp [funext_iff]), by simp [h.zero]⟩
    | insert i s n ih =>
      have q := reads_of_gates (m := r) ih.1 (f.1 i) (by simp) fun v => (f.2 i v).imp fun _ h ω =>
        ⟨funext fun j => (h ω).2 j (ne_of_mem_of_not_mem j.2 n), (h ω).1⟩
      rw [Finset.card_insert_of_notMem n, add_one_mul, Finset.sum_insert n, add_comm (Λ _)]
      refine ⟨q.congr (by simp [funext_iff, and_comm]), ?_⟩
      grw [ih.2, h.le_add ((R.neutral_flag ih.1).smul (isLat_class _) t) ((R.neutral_flag (f.reads i)).smul (isLat_class _) t), ← Flag.smul_add _ _ p,
        ← (R.flag_indep ih.1 (f.reads i) q).1]
      exact (congrArg (fun y => Λ (t • y)) (R.flag_congr (by simp [funext_iff, and_comm]))).le
  obtain ⟨q, b⟩ := key .univ
  refine b.trans ?_
  simpa [h.zero, Flag.norm_smul _ p, R.norm_flag q] using h.lipschitz ((R.neutral_flag q).smul (isLat_class _) t) (R.neutral_q 0)

end Free

theorem lead_add_lead (m r : ℕ) (s t : UnitAddCircle) : let b : ZMod (ℓ ^ r) := (lead (ℓ ^ (m + r)) (s + t)).cast
    lead (ℓ ^ r) (ℓ ^ m • s) + lead (ℓ ^ r) (ℓ ^ m • t) ∈ ({b, b - 1} : Finset _) := by
  induction s using QuotientAddGroup.induction_on with | _ s
  induction t using QuotientAddGroup.induction_on with | _ t
  have e (t : ℝ) : (ℓ ^ r : ℕ) * ℓ ^ m • t = (ℓ ^ (m + r) : ℕ) * t := by simp; ring
  simp only [← AddCircle.coe_nsmul, ← AddCircle.coe_add, Motives.Digit.lead_coe, e, mul_add, ZMod.cast_intCast (pow_dvd_pow ℓ (r.le_add_left m))]
  generalize _ * s = s, _ * t = t
  obtain e | e : ⌊s + t⌋ = ⌊s⌋ + ⌊t⌋ ∨ ⌊s + t⌋ = ⌊s⌋ + ⌊t⌋ + 1 := by have := Int.le_floor_add s t; have := Int.le_floor_add_floor s t; omega
  all_goals simp [e]

theorem sum_le_of_free {x e : ι → State ℓ → UnitAddCircle} {ρ : ι → State ℓ → ZMod (ℓ ^ r)} (h : IsPairing C Λ) (N' : m + r = N) (few : m ≤ ε * N)
    (v : ∀ i, IsVariable N (x i + e i)) (f : Free fun i ω => lead (ℓ ^ r) (ℓ ^ m • x i ω) + ρ i ω)
    (rare : ∀ i, unif.real {ω | lead (ℓ ^ r) (ℓ ^ m • e i ω) ≠ ρ i ω} ≤ ε) :
    ∑ i, Λ (c.flag N (x i + e i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  have C0 := nonneg_of_isPairing R h
  have two : (2 : ℝ) ≤ ℓ := mod_cast l.out
  have le : r ≤ N := by omega
  have near i : d2 (c.flag N (x i + e i)) ((√N)⁻¹ • R.flag fun ω => lead (ℓ ^ r) (ℓ ^ m • x i ω) + ρ i ω) ≤ slack c N ε := by
    have p : 0 ≤ ε := measureReal_nonneg.trans (rare i)
    have := (v i).pos
    have b := R.d2_flag_le_of_list (m := ℓ) (ε := ε) (f.reads i) (v i).reads_lead (fun b => {b.cast, b.cast - 1}) (by linarith)
      (fun _ => le_trans (mod_cast Finset.card_le_two) two) <| by
        refine le_trans ?_ (rare i); refine measureReal_mono fun ω n q => n ?_
        subst N'; rw [← q]; exact lead_add_lead ..
    rw [d2_comm, logb_self_eq_one (by linarith), show N - r = m by omega] at b
    have s : √(1 + 1 + ε * r + m) ≤ 2 + 2 * (√ε * √N) := by
      grw [sqrt_le_left (by positivity), few, le, ← sqrt_mul p]
      nlinarith [sq_sqrt (by positivity : 0 ≤ ε * N), sqrt_nonneg (ε * N)]
    grw [c.d2_le_of_lead (v i) b, s]; apply le_of_eq; unfold slack; field_simp; ring
  have b i := (h.lipschitz (c.neutral N (x i + e i)) ((R.neutral_flag (f.reads i)).smul (isLat_class _) (√N)⁻¹)).trans
    (mul_le_mul_of_nonneg_left (near i) C0)
  have s := f.bessel R h (t := (√N)⁻¹) (by positivity)
  have : (√N)⁻¹ * √(Fintype.card ι * r) ≤ √(Fintype.card ι) :=
    inv_mul_le_of_le_mul₀ (by positivity) (by positivity) (by grw [le, mul_comm, sqrt_mul (by positivity)])
  grw [this] at s
  have := Finset.sum_le_sum (s := .univ) fun i _ => b i
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; linarith

theorem sum_le_trivial (h : IsPairing C Λ) (x : ι → _) (large : 1 / 2 ≤ ε) :
    ∑ i, Λ (c.flag N (x i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  have C0 := nonneg_of_isPairing R h
  have := c.C_pos
  have s : 1 ≤ slack c N ε := le_add_of_nonneg_of_le (by positivity) (by linarith [le_sqrt_of_sq_le (x := 1 / 2) (y := ε) (by linarith)])
  have b i : Λ (c.flag N (x i)) ≤ C * 1 := by grw [← c.norm_le N (x i)]; simpa [h.zero] using h.lipschitz (c.neutral N (x i)) (R.neutral_q 0)
  grw [← s, ← sqrt_nonneg, Finset.sum_le_sum fun i _ => b i]; simp [mul_comm]

theorem exists_gate_add [AddGroup B] [Finite B] {k : (I → Fin ℓ) → B} {S : Set I} (h : Reads k n) (card : Nat.card B = ℓ ^ n) (d : DependsOn k S) (v) :
    ∃ γ : Gate I (Fin ℓ), GateOn S γ.1 ∧ ∀ x, k (γ.1 x) = k x + v := by
  obtain ⟨T, u, d⟩ := h.1.exists_subset d
  exact (exists_gate_of_law_eq d (dependsOn_map d (· + v)) (by simp [← eq_sub_iff_add_eq, h.law (by simpa using card)])).imp fun _ h => ⟨h.1.mono u, h.2⟩

theorem NearUniform.omit {δ : (I → Fin ℓ) → UnitAddCircle} (h : NearUniform ε fun x => lead (ℓ ^ (m + r)) (δ x)) :
    NearUniform ε fun x => lead (ℓ ^ r) (ℓ ^ m • δ x) := by
  let f := ZMod.castHom (pow_dvd_pow ℓ (r.le_add_left m)) (ZMod (ℓ ^ r))
  have e (t : UnitAddCircle) : lead (ℓ ^ r) (ℓ ^ m • t) = f (lead _ t) := by
    induction t using QuotientAddGroup.induction_on
    simp only [← AddCircle.coe_nsmul, Motives.Digit.lead_coe, map_intCast]; congr 2; simp; ring
  have card (A : Finset _) : Finset.card {b | f b ∈ A} = A.card * Finset.card {b | f b = 0} := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.sum_const_nat fun b _ => AddMonoidHom.card_fiber_eq_of_mem_range f (ZMod.castHom_surjective _ b) ⟨0, f.map_zero⟩
  simp only [e]
  refine ⟨h.1.map f, fun A => le_trans (by simp) ((h.le {b | f b ∈ A}).trans ?_)⟩
  have u := card .univ
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_eq_nat_card] at u
  rw [card, u, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨0, by simp⟩))]

theorem Scrambles.common {e : ι → (I → Fin ℓ) → UnitAddCircle} [Nonempty ι] (h : ∀ i, Scrambles N ε (e i)) :
    ∃ m r : ℕ, m + r = N ∧ m ≤ ε * N ∧ ∀ i, NearUniform ε fun x => lead (ℓ ^ r) (ℓ ^ m • e i x) := by
  choose m r s few u using fun i => (h i).2
  obtain ⟨j, max⟩ := Finite.exists_max m
  refine ⟨_, _, s j, few j, fun i => ?_⟩
  obtain ⟨a, q⟩ := exists_add_of_le (max i)
  have := u i; rw [show r i = a + r j by grind] at this
  simpa only [smul_smul, ← pow_add, q, add_comm] using this.omit

variable {x : State ℓ → UnitAddCircle}

theorem sum_le {e : ι → State ℓ → UnitAddCircle} {S : ι → Set Digit} (h : IsPairing C Λ) (v : IsVariable N x) (apart : Pairwise (Disjoint on S))
    (d : ∀ i, DependsOn x (S i)ᶜ) (d' : ∀ i, DependsOn (e i) (S i)) (s : ∀ i, Scrambles N ε (e i)) :
    ∑ i, Λ (c.flag N (x + e i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  cases isEmpty_or_nonempty ι
  · simp
  refine (le_or_gt (1 / 2) ε).elim (sum_le_trivial c h _) fun small => ?_
  obtain ⟨m, r, N', few, u⟩ := Scrambles.common s
  choose ρ reads dep rare using fun i => (u i).exists_reads (n := r) small (by simp) (dependsOn_map (d' i) fun t => lead _ (ℓ ^ m • t))
  refine sum_le_of_free c h N' few (fun i => ((v.apart (.const _) (fun _ _ _ => rfl) (d i) (k' := e i) (by simpa using d' i)).add (s i).1
    fun _ _ => congrArg Prod.fst).isVariable) ⟨fun i => (v.2.pair (reads i).1).map fun a => lead _ (ℓ ^ m • a.1) + a.2, fun i w => ?_⟩ rare
  obtain ⟨γ, g, q⟩ := exists_gate_add (reads i) (by simp) (dep i) w
  exact ⟨γ, fun ω => by simpa [g.fix (d i) disjoint_compl_left, q, add_assoc] using fun j n => g.fix (dep j) (apart n) ω⟩

theorem exists_copies {e : (I → Fin ℓ) → B} {S : Set I} (f : Finitary e) (d : DependsOn e S) (inf : S.Infinite) :
    ∃ (γ : ℕ → Gate I (Fin ℓ)) (U : ℕ → Set I), Pairwise (Disjoint on U) ∧ ∀ i, GateOn S (γ i).1 ∧ U i ⊆ S ∧ DependsOn (fun x => e (pull (γ i) x)) (U i) := by
  obtain ⟨T, u, d⟩ := f.exists_subset d
  obtain ⟨j⟩ := nonempty_embedding_nat (ℕ × T)
  let g := j.trans (inf.sdiff T.finite_toSet).natEmbedding
  let U (i : ℕ) : Finset I := .map ⟨fun t => g (i, t), fun _ _ e => by simpa using g.injective (Subtype.ext e)⟩ .univ
  have sub i : ↑(U i) ⊆ S \ T := fun a m => let ⟨_, _, e⟩ := Finset.mem_map.1 m; e ▸ (g _).2
  obtain ⟨K, k⟩ := exists_digitRegister_on (ℓ := ℓ) (V := Fin (ℓ ^ T.card)) T (by simp)
  choose K' k' using fun i => exists_digitRegister_on (ℓ := ℓ) (V := Fin (ℓ ^ T.card)) (U i) (by simp [U])
  choose γ gate swap using fun i => K.exists_swap (K' := K' i) (by rw [k, k']; exact Finset.disjoint_right.2 fun _ m => (sub i m).2)
  refine ⟨γ, (U ·), fun a b n => ?_, fun i => ⟨(gate i).mono ?_, fun _ m => (sub i m).1, fun x y q => d ?_⟩⟩
  · exact Finset.disjoint_coe.2 <| Finset.disjoint_iff_ne.2 <| Finset.forall_mem_map.2 fun _ _ => Finset.forall_mem_map.2 fun _ _ e =>
      n (congrArg Prod.fst (g.injective (Subtype.ext e)))
  · rw [k, k']; exact union_subset u fun _ m => (sub i m).1
  · have := (K.read_eq (pull (γ i) x) (pull (γ i) y)).1 (by simp only [swap, (K' i).read_eq, k']; exact q)
    rwa [k] at this

theorem hides {e : State ℓ → UnitAddCircle} {S : Set Digit} (h : IsPairing C Λ) (inf : S.Infinite)
    (ignores : ∀ γ : Gate Digit (Fin ℓ), GateOn S γ.1 → ∀ y, Λ (R.gate γ • y) = Λ y) (v : IsVariable N x) (d : DependsOn x Sᶜ) (d' : DependsOn e S)
    (s : Scrambles N ε e) : Λ (c.flag N (x + e)) ≤ C * slack c N ε := by
  obtain ⟨γ, U, apart, g⟩ := exists_copies s.1 d' inf
  have same i : Λ (c.flag N (x + fun ω => e (pull (γ i) ω))) = Λ (c.flag N (x + e)) := by
    rw [← ignores _ (g i).1 (c.flag N (x + e)), c.digits_lemma1]
    congr 2; ext ω; exact congrArg (· + _) ((g i).1.inv.fix d disjoint_compl_left ω).symm
  refine ge_of_tendsto (by simpa using (tendsto_const_div_atTop_nhds_zero_nat C).add_const (C * slack c N ε)) ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have := sum_le c (ι := Fin (n ^ 2)) (S := (U ·)) (ε := ε) h v (apart.comp_of_injective Fin.val_injective)
    (fun i => d.mono (compl_subset_compl.2 (g i).2.1)) (fun i => (g i).2.2) fun i => ⟨s.1.gate _, s.2.imp fun m => .imp fun r ⟨a, b, u⟩ =>
      ⟨a, b, u.1.gate (γ i)⁻¹, fun A => (unif_real_comp_gate (u.1.map (· ∈ A)) (γ i)⁻¹).trans_le (u.2 A)⟩⟩
  simp [same] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by field_simp)) (by positivity)

end GaussianFoundations.SlidingFunctions.BesselInequality
end
end

-- SlidingFunctions/Digits/Scrambling/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BesselInequality
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Function Real
variable {L : Lin} [World L] {ℓ s n N : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} (c : Lead R) {ι : Type} [Fintype ι] {C ε η : ℝ} {Λ : L.SubspaceFlag → ℝ}
  {b : Fin s → ℤ_[ℓ]} {δ : Controls ℓ → UnitAddCircle} {S : Set ℕ}

theorem Scrambles.controls (h : Scrambles N ε δ) : Scrambles N ε fun x : State ℓ => δ (x ∘ .inr) :=
  ⟨h.1.controls, h.2.imp fun _ => .imp fun _ ⟨a, b, u⟩ => ⟨a, b, u.1.controls, fun A => (unif_controls (u.1.map (· ∈ A))).trans_le (u.2 A)⟩⟩

theorem coefficient_apart (S : Set ℕ) : DependsOn (coefficient 0 n b) (.inr '' S)ᶜ :=
  (dependsOn_coefficient 0 n b).mono (by rintro _ m ⟨_, _, rfl⟩; simp at m)

theorem shifted_apart (d : DependsOn δ Sᶜ) : DependsOn (fun x => coefficient 0 n b x + δ (x ∘ .inr)) (.inr '' S)ᶜ :=
  fun _ _ e => congrArg₂ _ (coefficient_apart S e) (d fun i m => e _ (by simpa))

theorem isVariable_shifted (v : IsVariable N (coefficient 0 n b)) (f : Finitary δ) : IsVariable N fun x => coefficient 0 n b x + δ (x ∘ .inr) :=
  ((v.apart (.const _) (fun _ _ _ => rfl) (coefficient_apart univ) (k' := fun x => δ (x ∘ .inr)) (by simpa using dependsOn_inr δ)).add f.controls
    fun _ _ => congrArg Prod.fst).isVariable

theorem sum_mark_le {e : ι → Controls ℓ → UnitAddCircle} {S : ι → Set ℕ} (h : IsPairing C Λ) (v : IsVariable N (coefficient 0 n b)) (f : Finitary δ)
    (apart : Pairwise (Disjoint on S)) (d : ∀ i, DependsOn δ (S i)ᶜ) (d' : ∀ i, DependsOn (e i) (S i)) (s : ∀ i, Scrambles N ε (e i)) :
    ∑ i, Λ (c.mark N n b (δ + e i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  simpa only [Lead.mark, Pi.add_def, add_assoc] using sum_le c (S := (.inr '' S ·)) h (isVariable_shifted v f)
    (fun _ _ n => (disjoint_image_iff Sum.inr_injective).2 (apart n)) (fun i => shifted_apart (d i)) (fun i => dependsOn_controls (d' i))
    fun i => (s i).controls

theorem bessel {b : ι → Fin s → ℤ_[ℓ]} {δ : ι → Controls ℓ → UnitAddCircle} (h : IsPairing C Λ) (v : ∀ i, IsVariable N (coefficient 0 n (b i)))
    (f : ∀ i, Finitary (δ i)) (u : NearUniform ε fun x i => lead (ℓ ^ N) (δ i x)) :
    ∑ i, Λ (c.mark N n (b i) (δ i)) ≤ C * (√(Fintype.card ι) + Fintype.card ι * slack c N ε) := by
  classical
  refine (le_or_gt (1 / 2) ε).elim (sum_le_trivial c h _) fun small => ?_
  have card : Nat.card (ι → ZMod (ℓ ^ N)) = ℓ ^ (N * Fintype.card ι) := by simp [pow_mul]
  obtain ⟨ρ, r, d, rare⟩ := u.exists_reads small card (dependsOn_univ _)
  refine sum_le_of_free c (x := fun i => coefficient 0 n (b i)) (e := fun i x => δ i (x ∘ .inr)) (ρ := fun i x => ρ (x ∘ .inr) i) h (zero_add N)
    (by have := u.nonneg; push_cast; positivity) (fun i => isVariable_shifted (v i) (f i))
    ⟨fun i => ((v i).2.pair r.1.controls).map fun a => lead _ (ℓ ^ 0 • a.1) + a.2 i, fun i w => ?_⟩ fun i => ?_
  · obtain ⟨γ, g, q⟩ := exists_gate_add r.controls card (dependsOn_controls d) (Pi.single i w)
    exact ⟨γ, fun ω => by simp +contextual [g.fix (coefficient_apart univ) disjoint_compl_left, q, add_assoc]⟩
  · rw [← unif_controls ((u.1.pair r.1).map fun a => a.1 ≠ a.2)] at rare
    refine le_trans ?_ rare
    exact measureReal_mono fun x n e => n (by simpa using congrFun e i)

theorem bounded (C : ℝ) (p : 0 < η) : ∃ d : ℕ, ∃ ε > 0, ∀ᶠ N in atTop, ∀ {Λ n s δ} {b : Fin s → ℤ_[ℓ]} (e : Fin d → Controls ℓ → UnitAddCircle)
    (S : Fin d → Set ℕ), IsPairing C Λ → IsVariable N (coefficient 0 n b) → Finitary δ → Pairwise (Disjoint on S) → (∀ i, DependsOn δ (S i)ᶜ) →
      (∀ i, DependsOn (e i) (S i)) → (∀ i, Scrambles N ε (e i)) → ∃ i, Λ (c.mark N n b (δ + e i)) < η := by
  obtain ⟨ε, e, small⟩ := slack_small c C (half_pos p)
  obtain ⟨d, large, pos⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop (2 * C)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨d ^ 2, ε, e, small.mono fun N small Λ n s δ b e S h v f apart a a' s => ?_⟩
  by_contra! no
  have := (Finset.sum_le_sum fun i _ => no i).trans (sum_mark_le c h v f apart a a' s)
  simp at this
  linarith [mul_le_mul_of_nonneg_left large pos.le, mul_lt_mul_of_pos_left small (pow_pos pos 2)]

theorem hides_mark {e} (h : IsPairing C Λ) (i : Ignores R S Λ) (inf : S.Infinite) (v : IsVariable N (coefficient 0 n b)) (f : Finitary δ)
    (d : DependsOn δ Sᶜ) (d' : DependsOn e S) (s : Scrambles N ε e) : Λ (c.mark N n b (δ + e)) ≤ C * slack c N ε := by
  simpa only [Lead.mark, Pi.add_def, add_assoc] using hides c h (inf.image Sum.inr_injective.injOn) i (isVariable_shifted v f) (shifted_apart d)
    (dependsOn_controls d') s.controls

instance : Scrambling c where
  bessel := bessel c
  sum_le := sum_mark_le c
  hides := hides_mark c
  offsets C _ p := (bounded c C p).imp fun _ ⟨_, e, H⟩ => H.mono fun _ H _ _ _ _ _ K h v f apart d fine =>
    H _ (fun i => (K i).digits) h v f (fun _ _ n => Finset.disjoint_coe.2 (apart n)) d (fun i => (K i).dependsOn_offset)
      fun i => scrambles_offset _ (fine i) e.le
  hides_mul C a₁ a₀ p η q := by
    obtain ⟨ε, e, small⟩ := slack_small c C q
    filter_upwards [small, scrambles_mul (ℓ := ℓ) a₁ a₀ p ε e] with N small H Λ n s b K a h i v fine m
    simpa using (hides_mark c (δ := 0) h i infinite_univ v (.const _) (fun _ _ _ => rfl) (dependsOn_univ _) (H K a fine m)).trans_lt small
  rational := by
    refine (relation_linear (ℓ := ℓ) Unit).imp fun A rel C η p => ?_
    obtain ⟨d, ε, e, H⟩ := bounded c C p
    have o : (1 : ℝ) < ℓ := mod_cast Fact.out (p := 1 < ℓ)
    filter_upwards [H, eventually_gt_atTop 0, (tendsto_pow_atTop_atTop_of_one_lt o).inv_tendsto_atTop.eventually_le_const e]
      with N H pos small Λ n s b α J h v holds
    choose K k using fun i : Fin d => Control.exists_digits (ℓ := ℓ) (.Ico (i * J) (i * J + J) : Finset ℕ)
    by_contra no
    refine (H (δ := 0) (fun i x => (K i).u x • α) (fun i => (K i).digits) h v (.const _) ((pairwise_disjoint_on _).2 fun i j l => ?_)
      (fun _ _ _ _ => rfl) (fun i => dependsOn_map (K i).dependsOn_u (· • α)) fun i => ?_).elim fun i l => l.not_ge (by simpa using holds _ (by simp [k]))
    · have := Nat.mul_le_mul_right J (show i.1 + 1 ≤ j from l); simp [k, disjoint_left]; grind
    obtain u | ⟨q, n, b, near⟩ := rel N pos (fun _ : Unit => K i) (fun _ _ => α) Subsingleton.pairwise
    · exact NearUniform.scrambles (by simpa using (u.equiv (.funUnique ..)).mono small) ((K i).reads_u.1.map (· • α))
    refine (no ⟨(q ()).natAbs, Int.natAbs_pos.2 fun e => n (funext fun _ => e), by zify; exact b _, ?_⟩).elim
    simpa [norm_natAbs_smul, Control.U, k] using near ()

end GaussianFoundations.SlidingFunctions.BesselInequality
end
end

-- SlidingFunctions/EllipticCurves/Transfer.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology Polynomial Systems EllipticCurves

theorem mean_restrict {X : Type*} [Infinite X] {T : ℕ → Finset X} (lim : Tendsto T atTop atTop) {G : X → Prop} [DecidablePred G] {f g : X → ℝ} {m}
    (e : ∀ᶠ i in cofinite, G i ∧ f i = g i) : Tendsto (fun x => (∑ i ∈ T x, f i) / (T x).card) atTop (𝓝 m) ↔
    Tendsto (fun x => (∑ i ∈ T x with G i, g i) / ((T x).filter G).card) atTop (𝓝 m) := by
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_card_atTop_atTop.comp lim)
  have key {f g : X → ℝ} {m} (e : ∀ᶠ i in cofinite, G i ∧ f i = g i) : Tendsto (fun x => (∑ i ∈ T x, f i) / (T x).card) atTop (𝓝 m) ↔
      Tendsto (fun x => (∑ i ∈ T x with G i, g i) / (T x).card) atTop (𝓝 m) := by
    have s : Summable fun i => (if G i then g i else 0) - f i :=
      summable_of_hasFiniteSupport (Set.Finite.subset e fun i n (h : _ ∧ _) => n (by simp [h]))
    have z := (s.hasSum.comp lim).div_atTop big
    exact ⟨fun h => by simpa [sub_div, Finset.sum_filter] using z.add h, fun h => by simpa [sub_div, Finset.sum_filter] using h.sub z⟩
  have one := (key (f := 1) (g := 1) (e.mono fun _ h => ⟨h.1, rfl⟩)).1
    (tendsto_const_nhds (x := 1) |>.congr' ((big.eventually_ne_atTop 0).mono fun x n => by simpa using (div_self n).symm))
  rw [key e, ← tendsto_mul_iff_of_ne_zero (one.inv₀ one_ne_zero) (by simp), inv_one, mul_one]
  exact tendsto_congr' ((big.eventually_ne_atTop 0).mono fun x n => by
    change ((T x).card : ℝ) ≠ 0 at n
    simpa only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv] using
      (div_div_div_cancel_right₀ n (∑ i ∈ T x with G i, g i) (((T x).filter G).card : ℝ)))

theorem isSquare_of_padic [Calculus] {n : ℤ} (h : ∀ᶠ ℓ : ℕ in atTop, ∀ [Fact ℓ.Prime], IsSquare (n : ℚ_[ℓ])) : IsSquare n := by
  by_contra no
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (n : Qbar) two_pos
  obtain ⟨τ, hτ⟩ : ∃ τ : GalQ, τ x ≠ x := not_forall.1 fun f => by
    obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 f
    exact no (Rat.isSquare_intCast_iff.1 ⟨q, (algebraMap ℚ Qbar).injective (by rw [map_intCast, ← hx, map_mul, sq])⟩)
  replace hτ := (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hx, map_intCast])).resolve_left hτ
  have n0 : 4 * n ≠ 0 := mul_ne_zero four_ne_zero fun e => no (e ▸ .zero)
  obtain ⟨σ, ⟨p, hp, ⟨sq, big⟩, 𝔓, _, m, f⟩, e : σ x = -x⟩ :=
    (Densities.chebotarev (usual_le_atTop (h.and (eventually_gt_atTop (4 * n).natAbs)))).exists_mem_open (Motives.GalQ.isOpen_apply x (-x)) ⟨τ, hτ⟩
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := sq.exists_sq
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := ℤ_[p]) two_pos (hc ▸ isIntegral_intCast n)
  replace hc : (n : ℤ_[p]) = c ^ 2 := Subtype.ext hc
  have : CharP (𝓞 Qbar ⧸ 𝔓) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  let y : 𝓞 Qbar := ⟨x, .of_pow two_pos (hx ▸ isIntegral_intCast n)⟩
  have h₁ := congrArg (Ideal.Quotient.mk 𝔓) (show y ^ 2 = n from Subtype.ext hx)
  have h₂ := Ideal.Quotient.eq.2 ((show σ • y = -y from Subtype.ext e) ▸ f y)
  have h₃ := congrArg (fun c => ZMod.castHom dvd_rfl (𝓞 Qbar ⧸ 𝔓) (PadicInt.toZMod c)) hc
  have h₄ := congrArg (ZMod.castHom dvd_rfl (𝓞 Qbar ⧸ 𝔓)) (ZMod.pow_card (PadicInt.toZMod c))
  simp only [map_pow, map_intCast, map_neg] at h₁ h₂ h₃ h₄
  have h₅ : Ideal.Quotient.mk 𝔓 y ^ p = Ideal.Quotient.mk 𝔓 y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h₁.trans h₃) with e | e <;> rw [e]
    exacts [h₄, (map_neg (frobenius _ p) _).trans (congrArg _ h₄)]
  refine big.not_ge (Int.natAbs_le_of_dvd_ne_zero ((CharP.intCast_eq_zero_iff (𝓞 Qbar ⧸ 𝔓) p _).1 ?_) n0)
  push_cast
  linear_combination -4 * h₁ - 2 * Ideal.Quotient.mk 𝔓 y * (h₂ + h₅)

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K} {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem trace_eq_cos (g : EllipticCurves.IsGood E 𝔭) : trace E 𝔭 = 2 * √𝔭.asIdeal.absNorm * (angle E 𝔭).cos := by
  have pos : 0 < 2 * √𝔭.asIdeal.absNorm := by have := (one_lt_norm 𝔭).pos; positivity
  have := abs_le_of_sq_le_sq' (a := (trace E 𝔭 : ℝ)) (by rw [mul_pow, Real.sq_sqrt (by simp)]; exact mod_cast trace_sq_le g) pos.le
  rw [angle, Real.cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 this.2), mul_div_cancel₀ _ pos.ne']

variable (E 𝔭) in
theorem exists_roots : ∃ u v : ℂ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (EllipticCurves.IsGood E 𝔭 → {u, v} = symAngles 1 (angle E 𝔭)) ∧
    (EllipticCurves.factor E 𝔭).map (Int.castRingHom ℂ) = (1 - C (√𝔭.asIdeal.absNorm * u) * X) * (1 - C (√𝔭.asIdeal.absNorm * v) * X) := by
  by_cases g : EllipticCurves.IsGood E 𝔭
  · obtain ⟨s, p⟩ := sum_and_product (trace_eq_cos g)
    refine ⟨.exp (angle E 𝔭 * .I), .exp (-angle E 𝔭 * .I), by simp, by simp [Complex.norm_exp], fun _ => ?_, ?_⟩
    · rw [Multiset.pair_comm]; norm_num [symAngles, Multiset.range_succ]
    simp only [factor_good g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_C, map_X,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [s, p]; simp only [C_add, C_mul]; ring
  obtain ⟨a, l, e⟩ := factor_bad g
  have one : 1 ≤ √𝔭.asIdeal.absNorm := Real.one_le_sqrt.2 (mod_cast (one_lt_norm 𝔭).le)
  refine ⟨a / √𝔭.asIdeal.absNorm, 0, ?_, by simp, g.elim, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (by positivity), Complex.norm_intCast]
    exact div_le_one_of_le₀ (.trans (mod_cast l) one) (by positivity)
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]; simp [e]

variable {k : Type} [Field k] [NumberField k] (t : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 k)) (norm : ∀ 𝔭, normOf (t 𝔭) = 𝔭.asIdeal.absNorm)
include norm

theorem hasLaw [E.IsElliptic] [Infinite (HeightOneSpectrum (𝓞 k))] {μ d} (mo : HasMoments μ d)
    (h : ∀ n, ∃ f : _ → ℝ, (∀ᶠ 𝔭 in cofinite, f 𝔭 = character n (angle E (t.symm 𝔭))) ∧ Tendsto (fun x : ℕ =>
      (∑ᶠ 𝔭 ∈ {𝔭 | normOf 𝔭 ≤ x}, f 𝔭) / {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard) atTop (𝓝 (if d ∣ n then 1 else 0))) : HasLaw E μ := by
  classical
  have := mo.isProbability
  have := t.infinite_iff.2 ‹_›
  let T (x) := (finite_norm_le (K := K) x).toFinset
  have mono : Monotone T := fun x y l 𝔭 => by simpa [T] using (le_trans · l)
  have lim : Tendsto T atTop atTop := mono.tendsto_atTop_finset fun 𝔭 => ⟨𝔭.asIdeal.absNorm, by simp [T]⟩
  have image (x) : {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x} = (T x).map t.toEmbedding := by ext; simp [T, ← norm]
  have all (f) := weyl (f := f) (T := fun x => (T x).filter (EllipticCurves.IsGood E)) (θ := angle E) mo.ae
    (fun _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) fun n => by
      obtain ⟨f, e, h⟩ := h n
      simp only [image, finsum_mem_coe_finset, Set.ncard_coe_finset, Finset.sum_map, Finset.card_map, ← mo.integral] at h
      exact (mean_restrict lim ((eventually_good E).and ((t.injective.tendsto_cofinite.eventually e).mono (by simp)))).1 h
  have set (x) : {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ EllipticCurves.IsGood E 𝔭} = (T x).filter (EllipticCurves.IsGood E) := by simp [T]
  refine ⟨fun f c => ?_, fun s n => ?_⟩ <;> simp only [set, finsum_mem_coe_finset, Set.ncard_coe_finset]
  · exact all f c
  · simpa [T, and_assoc] using portmanteau (fun _ _ l => Finset.filter_subset_filter _ (mono l)) all n

theorem isLFunction (rank : Module.finrank ℚ k = Module.finrank ℚ K) (mem : ∀ 𝔭 (p : ℕ), (p : 𝓞 k) ∈ (t 𝔭).asIdeal ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {β d r z} (h : Consequences.Continues (Consequences.factorsOver .univ β) (Module.finrank ℚ k * d) r z) (α : _ → Multiset ℂ)
    (b : ∀ 𝔭, (α 𝔭).card ≤ d ∧ ∀ z ∈ α 𝔭, ‖z‖ ≤ 1) (e : ∀ᶠ 𝔭 in cofinite, β (t 𝔭) = α 𝔭) {f : _ → ℂ → ℂ}
    (hf : ∀ 𝔭 s, f 𝔭 s = ((α 𝔭).map fun z => 1 - z * (𝔭.asIdeal.absNorm : ℂ) ^ (-s)).prod⁻¹) : ∃ F, IsLFunction f d r F := by
  obtain ⟨F, L, -⟩ := (h.change (good' := .univ) (α' := α ∘ t.symm)
    ((t.symm.injective.tendsto_cofinite.eventually e).mono (by simp))).exists_isLFunction fun _ _ => b _
  have one (𝔭 s) : Consequences.eulerFactor (α ∘ t.symm) (t 𝔭) s = f 𝔭 s := by simp [Consequences.eulerFactor, hf, norm]
  have all (p s) : Consequences.factorsOver .univ (α ∘ t.symm) p s = factorsOver f p s := by
    rw [Consequences.factorsOver, ← finprod_comp_equiv t]; simp [one, mem, factorsOver]
  refine ⟨F, fun s l => ((t.trans (Equiv.Set.univ _).symm).hasProd_iff.2 (L.hasProd s l)).congr_fun fun 𝔭 => (one 𝔭 s).symm,
    L.holomorphic, L.riemann, L.count, ?_⟩
  simp only [← all, ← rank]
  exact L.completed

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/EllipticCurves/Curves.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology Polynomial EllipticCurves
open Systems (Calculus)

section
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

def rational (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℚ_[ℓ] :=
  ⟨PadicInt.Coe.ringHom.mapMatrix.toMonoidHom.comp ρ.1, ρ.2.matrix_map continuous_subtype_val⟩

theorem hasTrace {ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} {𝔭} {a : ℤ}
    (h : ∀ σ, (InInertiaAt 𝔭 σ → ρ σ = 1) ∧ (IsFrobAt 𝔭 σ → (ρ σ).trace = a ∧ (ρ σ).det = (normOf 𝔭 : ℤ))) : HasTrace (rational ρ) 𝔭 a :=
  ⟨fun σ i => (congrArg PadicInt.Coe.ringHom.mapMatrix ((h σ).1 i)).trans (map_one _),
    fun {σ} f => (AddMonoidHom.map_trace PadicInt.Coe.ringHom (ρ σ)).symm.trans (by rw [((h σ).2 f).1, map_intCast]),
    fun {σ} f => (PadicInt.Coe.ringHom.map_det (ρ σ)).symm.trans (by rw [((h σ).2 f).2, map_intCast]; rfl)⟩

variable (k ℓ) in
theorem eventually_notMem : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 k) in cofinite, (ℓ : 𝓞 k) ∉ 𝔭.asIdeal := by
  simpa using Consequences.finite_over (k := k) .univ hℓ.out

end

variable [Calculus]

theorem tateModules : TateModules := fun k _ E _ ℓ _ => by
  classical
  obtain ⟨e, ρ, act, h⟩ := exists_tate E ℓ
  have all := ((eventually_good E).and (eventually_notMem k ℓ)).mono fun 𝔭 g => And.intro g.1 (hasTrace (h 𝔭 · g.1 g.2))
  obtain ⟨S, r, s⟩ := Calculus.semisimplify (rational ρ) (all.mono fun _ h => h.2.inertia) ⟨1 / 2, 2, densityOne <| all.mono fun 𝔭 ⟨g, t⟩ σ f =>
    ⟨_, t.trace f, by grw [trace_eq_cos g, abs_mul, Real.abs_cos_le_one, abs_of_nonneg (by positivity), mul_one, Real.sqrt_eq_rpow]; rfl⟩⟩
  refine ⟨e, ρ, S, act, r, fun σ => (s σ).2.1.trans ((ρ σ).charpoly_map PadicInt.Coe.ringHom), fun 𝔭 σ g n =>
    ⟨fun i => ⟨(h 𝔭 σ g n).1 i, (s σ).2.2 ((hasTrace (h 𝔭 · g n)).inertia σ i)⟩, fun f => ?_⟩⟩
  simp [Matrix.charpoly_fin_two, (h 𝔭 σ g n).2 f]

variable [Consequences.LFunctions] (c : Consequences.Choices) (purity : Purity) (law : SatoTate.Orthogonality)
  {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] {k : IntermediateField ℚ Qbar} [NumberField k] (e : K ≃+* k)
include c purity law e

theorem of_prime (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : ∃ d ≤ 2, (∀ μ, HasMoments μ (2 * d) → HasType E μ (2 * d)) ∧
    (∃ F, IsLFunction (fun 𝔭 s => (aeval ((𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2))) (EllipticCurves.factor E 𝔭))⁻¹) 2 0 F) ∧
    (d ≠ 0 → ∀ 𝔭 𝔮, IsGood E 𝔭 → IsGood E 𝔮 → trace E 𝔭 ≠ 0 → trace E 𝔮 ≠ 0 → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal → (ℓ : 𝓞 K) ∉ 𝔮.asIdeal →
      IsSquare (((trace E 𝔭 ^ 2 - 4 * 𝔭.asIdeal.absNorm) * (trace E 𝔮 ^ 2 - 4 * 𝔮.asIdeal.absNorm) : ℤ) : ℚ_[ℓ])) := by
  classical
  obtain ⟨t, ht⟩ := exists_transport E e
  choose norm mem good tr using ht
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ →ₜ* Matrix _ _ ℚ_[ℓ], ∀ {𝔭}, IsGood E 𝔭 → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal → HasTrace ρ (t 𝔭) (trace E 𝔭) := by
    obtain ⟨-, ρ, -, h⟩ := exists_tate (E.map e.toRingHom) ℓ
    exact ⟨_, fun {𝔭} g n => tr 𝔭 g ▸ hasTrace (h _ · ((good 𝔭).2 g) ((mem ..).not.2 n))⟩
  have A : HasAngles ρ fun 𝔭 => angle E (t.symm 𝔭) := by
    filter_upwards [eventually_good (E.map e.toRingHom), eventually_notMem k ℓ] with 𝔭
    obtain ⟨𝔭, rfl⟩ := t.surjective 𝔭
    rw [good, mem, normOf, norm, t.symm_apply_apply]
    exact fun g n => ⟨_, hρ g n, trace_eq_cos g⟩
  obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
  obtain ⟨d, l, link, sys⟩ := A.exists_type ι c purity law
  choose S r poles angles mean using sys
  have cont (n) := Consequences.LFunctions.system (S n) ι
  simp only [poles, r] at cont mean
  choose z cont using cont
  have L (n) := isLFunction t norm e.toRatAlgEquiv.toLinearEquiv.finrank_eq.symm mem (cont n)
  replace angles (n) := (eventually_good E).and (t.injective.tendsto_cofinite.eventually (angles n))
  simp only [t.symm_apply_apply] at angles
  have := infinite_primes (k := k)
  refine ⟨d, l, fun μ mo => ⟨hasLaw t norm mo (by simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using mean), fun n => ?_⟩, ?_, ?_⟩
  · refine L n (fun 𝔭 => if IsGood E 𝔭 then symAngles n (angle E 𝔭) else 0) (fun 𝔭 => ?_)
      ((angles n).mono fun _ h => h.2.trans (ite_eq_left h.1).symm) fun 𝔭 s => ?_
    · split_ifs
      exacts [⟨by simp, fun z m => (norm_symAngles _ _ z m).le⟩, by simp]
    · rw [symmetricFactor]
      split_ifs
      exacts [by rw [symAngles, Multiset.map_map]; rfl, by simp]
  · choose u v hu hv same fac using exists_roots E
    specialize L 1
    rw [ite_eq_right (by simp)] at L
    refine L (fun 𝔭 => {u 𝔭, v 𝔭}) (by simp [hu, hv]) ((angles 1).mono fun _ h => h.2.trans (same _ h.1).symm) fun 𝔭 s => congrArg _ ?_
    have : (𝔭.asIdeal.absNorm : ℂ) ^ (-s) = √𝔭.asIdeal.absNorm * (𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2)) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by simp), Complex.ofReal_natCast, ← Complex.cpow_add _ _ (mod_cast (one_lt_norm 𝔭).ne_bot)]
      simp
    rw [this, ← eval_map_algebraMap, algebraMap_int_eq, fac]
    generalize (𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2)) = x
    simp; ring
  · intro ne 𝔭 𝔮 g g' a a' n n'
    have f (𝔭) := (Calculus.ideals k).isFrobAt_frobAt (t 𝔭)
    have := link ne _ _ (((hρ g n).trace (f 𝔭)).trans_ne (mod_cast a)) (((hρ g' n').trace (f 𝔮)).trans_ne (mod_cast a'))
    refine ⟨_, .trans ?_ (this.trans (sq _))⟩
    rw [(hρ g n).trace (f 𝔭), (hρ g' n').trace (f 𝔮), (hρ g n).det (f 𝔭), (hρ g' n').det (f 𝔮)]
    simp [normOf, norm]

theorem holds : Holds E where
  good := eventually_good E
  good_iff := ⟨exists_model, fun ⟨_, m⟩ => (of_model m).1⟩
  solutions m := by rw [(of_model m).2, sub_sub_cancel]; rfl
  factor_eq := factor_good
  hasse g := ⟨trace_sq_le g, trace_eq_cos g⟩
  riemann := by
    obtain ⟨-, -, -, ⟨F, L⟩, -⟩ := of_prime c purity law E e 2
    have re (s : ℂ) : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    refine ⟨fun s => F (s - 1 / 2), fun s l => ?_, L.holomorphic.comp (by fun_prop) fun s l => by simpa using l,
      fun s l z => by linarith [re s, L.riemann _ (by linarith [re s]) z], by simpa only [add_sub_cancel_right]⟩
    have : Northcott fun 𝔭 : HeightOneSpectrum (𝓞 K) => 𝔭.asIdeal.absNorm := ⟨finite_norm_le⟩
    obtain ⟨t, ht⟩ := exists_transport E e
    obtain ⟨a, sum, prod⟩ := hasProd_of_hasse (s := s) (P := EllipticCurves.factor E) one_lt_norm (fun 𝔭 => by
      obtain ⟨u, v, hu, hv, -, e⟩ := exists_roots E 𝔭
      refine ⟨_, _, ?_, ?_, e⟩ <;> rw [norm_mul, Complex.norm_of_nonneg (by positivity)] <;> exact mul_le_of_le_one_right (by positivity) ‹_›) (by linarith)
      (((Statement.Hecke.summable_ideals k (σ := s.re - 1 / 2) (by linarith)).comp_injective (i := fun 𝔭 => (t 𝔭).asIdeal)
        fun _ _ h => t.injective (HeightOneSpectrum.ext h)).congr fun 𝔭 => by simp only [Function.comp, (ht 𝔭).1])
    replace sum : LSeriesHasSum ((↑) ∘ E.LFunction) s a := by
      simpa only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries, card_residue] using sum
    refine ⟨sum.LSeriesSummable, (HasProd.unique ?_ prod).trans sum.LSeries_eq.symm⟩
    simpa only [sub_add_cancel, pow_zero, div_one] using L.hasProd (s - 1 / 2) (by linarith [re s])
  satoTate := by
    obtain ⟨d, l, h, -⟩ := of_prime c purity law E e 2
    interval_cases d
    exacts [.inl (h _ moments_semicircle), .inr (.inl (h _ moments_uniform)), .inr (.inr (h _ moments_mixed))]
  generic := fun ⟨𝔭, 𝔮, g, g', a, a', no⟩ => by_contra fun H => no <| isSquare_of_padic <| by
    have out (𝔭 : HeightOneSpectrum (𝓞 K)) : ∀ᶠ ℓ : ℕ in atTop, ℓ.Prime → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal := by
      obtain ⟨p, hp, m⟩ := exists_prime_mem 𝔭
      filter_upwards [eventually_ne_atTop p] with ℓ ne hℓ m'
      obtain ⟨x, y, e⟩ := ((Nat.coprime_primes hℓ hp).2 ne).cast (R := 𝓞 K)
      exact 𝔭.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ m') (Ideal.mul_mem_left _ _ m))
    filter_upwards [out 𝔭, out 𝔮] with ℓ n n' hℓ
    obtain ⟨d, -, h, -, sq⟩ := of_prime c purity law E e ℓ
    exact sq (by rintro rfl; exact H (h _ moments_semicircle)) 𝔭 𝔮 g g' a a' (n hℓ.out) (n' hℓ.out)

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/EllipticCurves/Example.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology MeasureTheory Real EllipticCurves WeierstrassCurve

def first (R : Type) [CommRing R] : WeierstrassCurve R := ⟨0, 0, 0, 1, 1⟩

theorem first_Δ (R : Type) [CommRing R] : (first R).Δ = -(496 : ℕ) := by norm_num [first, Δ, b₂, b₄, b₆]

theorem first_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (first R).map f = first S := by ext <;> simp [first]

instance : (first ℚ).IsElliptic := ⟨by simp [first_Δ]⟩

def solutions (p : ℕ) : ℕ := Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1 + 1}

theorem some_solutions : solutions 2 = 2 ∧ solutions 5 = 8 ∧ solutions 7 = 4 ∧ solutions 31 = 32 := by
  simp only [solutions, Nat.card_eq_fintype_card]; decide +kernel

def toPrime : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv

theorem first_at {𝔭} {p : ℕ} (h : toPrime 𝔭 = p) :
    𝔭.asIdeal.absNorm = p ∧ (¬p ∣ 496 → IsGood (first ℚ) 𝔭 ∧ trace (first ℚ) 𝔭 = p - solutions p) := by
  have e : 𝓞 ℚ ⧸ 𝔭.asIdeal ≃+* ZMod p := by
    subst h
    have := Fact.mk (Rat.HeightOneSpectrum.primesEquiv 𝔭).2
    exact (exists_residue 𝔭).choose.trans <| (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv 𝔭).toRingEquiv).trans PadicInt.residueField
  have n : 𝔭.asIdeal.absNorm = p := (Ideal.absNorm_eq_natCard _).trans ((Nat.card_congr e.toEquiv).trans (Nat.card_zmod _))
  refine ⟨n, fun d => (of_model (W := first _) ⟨fun m => d ?_, 1, by rw [one_smul]; exact first_map _⟩).imp_right fun t => ?_⟩
  · have := congrArg e (Ideal.Quotient.eq_zero_iff_mem.2 m)
    simpa only [first_Δ, map_neg, map_natCast, map_zero, neg_eq_zero, ZMod.natCast_eq_zero_iff] using this
  · rw [t, n, ← count_equiv _ e, first_map, first_map]
    simp [Motives.Series.count, solutions, Affine.equation_iff, first]

theorem twoFields : HasTwoFields (first ℚ) := by
  obtain ⟨𝔭, h⟩ := toPrime.surjective ⟨5, Nat.prime_five⟩
  obtain ⟨𝔮, h'⟩ := toPrime.surjective ⟨7, Nat.prime_seven⟩
  obtain ⟨n, g⟩ := first_at (p := 5) (congrArg Subtype.val h)
  obtain ⟨n', g'⟩ := first_at (p := 7) (congrArg Subtype.val h')
  exact ⟨𝔭, 𝔮, by simp only [n, n', g (by decide), g' (by decide), some_solutions]; norm_num⟩

def firstAngle (p : ℕ) : ℝ := arccos ((p - solutions p) / (2 * √p))

theorem first_cos {p : ℕ} (hp : p.Prime) : solutions p = p - 2 * √p * cos (firstAngle p) := by
  have le : (p - solutions p : ℤ) ^ 2 ≤ 4 * p := by
    by_cases d : p ∣ 2 ^ 4 * 31
    · obtain rfl | rfl : p = 2 ∨ p = 31 := (hp.dvd_mul.1 d).imp (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two)
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
      all_goals simp [some_solutions]
    obtain ⟨𝔭, h⟩ := toPrime.surjective ⟨p, hp⟩
    obtain ⟨n, g⟩ := first_at (p := p) (congrArg Subtype.val h)
    simpa only [n, g d] using trace_sq_le (g d).1
  have pos : 0 < 2 * √p := by have := hp.pos; positivity
  have := abs_le_of_sq_le_sq' (a := (p - solutions p : ℝ)) (by rw [mul_pow, sq_sqrt (by simp)]; exact mod_cast le) pos.le
  rw [firstAngle, cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 this.2), mul_div_cancel₀ _ pos.ne', sub_sub_cancel]

theorem first_law (h : HasLaw (first ℚ) semicircle) {s} (null : semicircle (frontier s) = 0) :
    Tendsto (fun x : ℕ => ({p | p ≤ x ∧ p.Prime ∧ firstAngle p ∈ s}.ncard / {p | p ≤ x ∧ p.Prime}.ncard : ℝ)) atTop (𝓝 (semicircle.real s)) := by
  classical
  have := toPrime.infinite_iff.2 inferInstance
  have inj := Nat.Primes.coe_nat_injective.comp toPrime.injective
  let T (x) := (finite_norm_le (K := ℚ) x).toFinset
  have mono : Monotone T := fun x y l 𝔭 => by simpa [T] using (le_trans · l)
  have count (x) (Q : ℕ → Prop) : {p | p ≤ x ∧ p.Prime ∧ Q p}.ncard = ((T x).filter fun 𝔭 => Q (toPrime 𝔭)).card := by
    rw [← Finset.card_image_of_injective _ inj, ← Set.ncard_coe_finset]
    refine congrArg _ (Set.ext fun p => ?_)
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, (first_at rfl).1,
      toPrime.symm.surjective.exists, Function.comp, Equiv.apply_symm_apply]
    exact ⟨fun h => ⟨⟨p, h.2.1⟩, ⟨h.1, h.2.2⟩, rfl⟩, fun ⟨q, h, e⟩ => e ▸ ⟨h.1, q.2, h.2⟩⟩
  refine ((mean_restrict (mono.tendsto_atTop_finset fun 𝔭 => ⟨𝔭.asIdeal.absNorm, by simp [T]⟩) (G := IsGood (first ℚ))
    (f := fun 𝔭 => if firstAngle (toPrime 𝔭) ∈ s then 1 else 0) (g := fun 𝔭 => if angle (first ℚ) 𝔭 ∈ s then 1 else 0) ?_).2
    ((h.sets s null).congr fun x => ?_)).congr fun x => ?_
  · filter_upwards [(Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite).eventually_gt_atTop 496] with 𝔭 l
    obtain ⟨n, g⟩ := first_at (𝔭 := 𝔭) rfl
    obtain ⟨g, t⟩ := g (Nat.not_dvd_of_pos_of_lt (by decide) l)
    exact ⟨g, if_congr (by simp [EllipticCurves.angle, firstAngle, n, t]) rfl rfl⟩
  · rw [Finset.sum_boole, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    congr 3 <;> simp [T, and_assoc]
  · have := count x fun _ => True
    simp only [and_true] at this
    rw [count, this]; simp

theorem firstExample_of (h : Holds (first ℚ)) : FirstExample where
  curve := ⟨inferInstanceAs (first ℚ).IsElliptic, twoFields⟩
  angles := ⟨firstAngle, fun _ p => ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, first_cos p⟩, fun _ _ a l b =>
    (semicircle_Icc a l b).2 ▸ first_law (h.generic twoFields).law (semicircle_Icc a l b).1⟩
  haar := by
    intro _ _
    obtain ⟨ν, i, m⟩ := exists_haar
    have := m.isProbability
    have := moments_semicircle.isProbability
    have fin (x) := (finite_norm_le x).subset (t := {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood (first ℚ) 𝔭}) fun _ => And.left
    have law := (h.generic twoFields).law.functions
    simp only [finsum_mem_eq_finite_toFinset_sum _ (fin _), Set.ncard_eq_toFinset_card _ (fin _)] at law
    exact ⟨ν, i, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => tendsto_nhds_unique (weyl m.ae (fun _ => ⟨arccos_nonneg _, arccos_le_pi _⟩)
      (fun n => by rw [m.integral, ← moments_semicircle.integral]; exact law _ (continuous_character n)) f.continuous) (law f f.continuous)⟩

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/EllipticCurves/Main.lean
section
namespace GaussianFoundations.SlidingFunctions.Elliptic

variable [Systems.Calculus] [Consequences.LFunctions] (c : Consequences.Choices) (purity : Purity) (law : SatoTate.Orthogonality)
include c purity law

theorem theorems : EllipticCurves.Theorems := fun K _ _ E _ =>
  let e := (IsAlgClosed.lift : K →ₐ[ℚ] Qbar).equivFieldRange.toRingEquiv
  have := NumberField.of_ringEquiv _ _ e
  holds c purity law E e

theorem firstExample : EllipticCurves.FirstExample := firstExample_of (theorems c purity law ℚ _)

end GaussianFoundations.SlidingFunctions.Elliptic
end

-- SlidingFunctions/SatoTate/Representations.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module MeasureTheory ComplexConjugate Function
open Matrix hiding mul_inv_rev
variable {n d : ℕ}

section
variable {Γ : Type*} [Monoid Γ] {π : Γ →* Mat n}

theorem exists_left_inv {I : Type} [Fintype I] [DecidableEq I] {π : Γ → Mat n} (i : IsIrreducible π) {T : Γ → Matrix I I ℂ} {A : Matrix I (Fin n) ℂ}
    (z : A ≠ 0) (e : ∀ g, T g * A = A * π g) : ∃ B : Matrix (Fin n) I ℂ, B * A = 1 := by
  obtain k | k := i.2 A.toLin'.ker fun g x (m : A *ᵥ x = 0) => show A *ᵥ _ = 0 by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, m, mulVec_zero]
  · obtain ⟨B, e⟩ := A.toLin'.exists_leftInverse_of_injective k
    exact ⟨B.toMatrix', toLin'.injective (by simpa)⟩
  · simp [z] at k

theorem irreducible_of_unitary {Γ : Type*} {π : Γ → Mat n} (pos : 0 < n) (u : ∀ g, ∃ g', star (π g) = π g')
    (s : ∀ M, (∀ g, Commute M (π g)) → ∃ c : ℂ, M = c • 1) : IsIrreducible π := by
  refine ⟨pos, fun V h => ?_⟩
  let W := V.comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  obtain ⟨P, e⟩ := EquivLike.surjective (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) W.starProjection
  have p (x) : P *ᵥ x = W.starProjection (.toLp 2 x) := e ▸ rfl
  have mem (x) : P *ᵥ x ∈ V := p x ▸ W.starProjection_apply_mem _
  have fix {x} (m : x ∈ V) : P *ᵥ x = x := by rw [p, W.starProjection_eq_self_iff.2 m]
  have adj : star P = P := EquivLike.injective (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (by rw [map_star, e]; exact isSelfAdjoint_starProjection W)
  have k (g) : P * π g * P = π g * P := ext_iff_mulVec.2 fun x => by simpa only [← mulVec_mulVec] using fix (h g _ (mem x))
  obtain ⟨c, rfl⟩ := s P fun g => by
    obtain ⟨g', e⟩ := u g
    simpa [commute_iff_eq, ← e, adj, ← mul_assoc, k] using (let hCongr1 := k g'; congr(star ($hCongr1))).symm
  by_cases z : c = 0
  · exact .inl (eq_bot_iff.2 fun x m => by simpa [z] using (fix m).symm)
  · exact .inr (eq_top_iff.2 fun x _ => by simpa [smul_mulVec, V.smul_mem_iff z] using mem x)

end

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

theorem class_mem [TopologicalSpace.MetrizableSpace H] {V : Submodule ℂ C(H, ℂ)} (c : IsClosed (V : Set C(H, ℂ)))
    (h : ∀ (n) (π : H →ₜ* Mat n) (f : C(H, ℂ)), IsIrreducible π → (∀ g, f g = (π g).trace) → f ∈ V) (f : C(H, ℂ))
    (e : ∀ g x, f (g * x * g⁻¹) = f x) : f ∈ V := by
  borelize H
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  obtain ⟨I, χ, k⟩ := Motives.Induction.exists_characters μ
  refine closure_minimal (Submodule.span_le.2 (range_subset_iff.2 fun i => ?_)) c (k.dense f fun x y => by simp [← e y (x * y), mul_assoc])
  obtain ⟨ι, _, _, π, c, u, s, t⟩ := k.rep i
  cases isEmpty_or_nonempty ι
  · simp [show χ i = 0 by ext; simp [t, trace]]
  let e := reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)
  refine h _ ⟨(e : _ →* _).comp π, c.matrix_reindex _ _⟩ _ (irreducible_of_unitary Fintype.card_pos (fun g => ⟨g⁻¹, (let hCongr1 := u g; congr(e ($hCongr1)))⟩) fun M m => ?_)
    fun g => (t g).trans (Equiv.sum_comp (Fintype.equivFin ι).symm _).symm
  obtain ⟨M, rfl⟩ := e.surjective M
  exact (s M fun g => (m g).of_map e.injective).imp fun c h => by rw [h, map_smul, map_one]

theorem connected_of_characters
    (h : ∀ (n) (π : H →ₜ* Mat n), IsIrreducible π → (range π).Finite → ∀ g, π g = 1) : ConnectedSpace H := by
  suffices ∀ W : Set H, IsClopen W → 1 ∈ W → W = univ from connectedSpace_iff_clopen.2 ⟨⟨1⟩, fun W c =>
    (em' (1 ∈ W)).imp (fun m => compl_univ_iff.1 (this _ c.compl m)) (this W c)⟩
  intro W c m
  obtain ⟨N, l⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one c m
  refine eq_univ_of_forall fun g => l ?_
  classical
  have := class_mem (H := H ⧸ N.toSubgroup) (V := (ContinuousMap.evalCLM ℂ (g : H ⧸ N.toSubgroup) - ContinuousMap.evalCLM ℂ (1 : H ⧸ N.toSubgroup) : _ →L[ℂ] ℂ).ker)
    (ContinuousLinearMap.isClosed_ker _) (fun n π f i t => ?_) ⟨fun x => if x = 1 then 0 else 1, continuous_of_discreteTopology⟩ (by simp)
  · simpa using! this
  have : π g = 1 := h n (π.comp ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩) ⟨i.1, fun V s => i.2 V (QuotientGroup.mk_surjective.forall.2 s)⟩
    ((finite_range π).subset (range_comp_subset_range _ π)) g
  simp [t, this]

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

def integralMap : C(H, ℂ) →L[ℂ] ℂ := (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

@[simp] theorem integralMap_apply (f) : integralMap μ f = ∫ x, f x ∂μ :=
  ((L1.integral_eq' ℂ _).symm.trans (L1.integral_eq_integral _)).trans (integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f))

theorem integral_eq_zero {I : Type} [Fintype I] [DecidableEq I] (T : H →ₜ* Matrix I I ℂ) (π : H →ₜ* Mat n)
    (h : ∀ A : Matrix I (Fin n) ℂ, (∀ g, T g * A = A * π g) → A = 0) (a b i j) : ∫ x, T x a b * π x⁻¹ i j ∂μ = 0 := by
  have k (a j) : Integrable (fun x => T x a b * π x⁻¹ i j) μ :=
    (((map_continuous T).matrix_elem a b).mul (((map_continuous π).comp continuous_inv).matrix_elem i j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (let hCongr1 := h (.of fun a j => ∫ x, T x a b * π x⁻¹ i j ∂μ) fun g => ?_; congr(($hCongr1) a j))
  ext a j
  simp only [Matrix.mul_apply, of_apply, ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ fun _ _ => (k ..).const_mul _, ← integral_finsetSum _ fun _ _ => (k ..).mul_const _, eq_comm, ← integral_mul_left_eq_self _ g]
  congr 1 with x
  conv_lhs => simp only [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, ← map_mul]
  simp only [← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

end

def tensor {R : Type*} [CommRing R] (d : ℕ) : Matrix (Fin n) (Fin n) R →* Matrix (Fin d → Fin n) (Fin d → Fin n) R where
  toFun x := .of fun a b => ∏ i, x (a i) (b i)
  map_one' := by ext; simp [Matrix.one_apply, Finset.prod_boole, funext_iff]
  map_mul' x y := by ext; simp [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensor_apply {R : Type*} [CommRing R] (x : Matrix (Fin n) (Fin n) R) (a b) : tensor d x a b = ∏ i, x (a i) (b i) := rfl

theorem isPoly_tensor : IsPoly (tensor d : Mat n → _) := .of_entries fun a b => .prod .univ fun i => IsPoly.id.entry (a i) (b i)

theorem tensor_smul (t : ℂ) (x : Mat n) : tensor d (t • x) = t ^ d • tensor d x := by ext; simp [tensor_apply, Finset.prod_mul_distrib]

theorem polynomials.monomials {P : (Mat n → ℂ) → Prop} {f} (m : f ∈ polynomials (Mat n))
    (entry : ∀ (d) (a b), P (tensor d · a b)) (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (c : ℂ) f, P f → P (c • f)) : P f := by
  let M : Submonoid (Mat n → ℂ) :=
    { carrier := {f | ∃ d a b, f = (tensor d · a b)}
      one_mem' := ⟨0, ![], ![], by ext; simp [tensor_apply]⟩
      mul_mem' := fun ⟨_, a, b, e⟩ ⟨_, a', b', f⟩ => ⟨_, Fin.append a a', Fin.append b b', by ext; simp [e, f, tensor_apply, Fin.prod_univ_add]⟩ }
  have : f ∈ Algebra.adjoin ℂ (M : Set (Mat n → ℂ)) := Algebra.adjoin_le (range_subset_iff.2 fun L => by
    have : ⇑L = ∑ i, ∑ j, L (single i j 1) • fun x : Mat n => x i j := funext fun x => by
      conv_lhs => rw [x.matrix_eq_sum_single]
      simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (L _)]
      simp only [← smul_eq_mul, ← map_smul]; simp
    rw [this]
    exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨1, ![i], ![j], by simp [tensor_apply]⟩)) _) m
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, M.closure_eq] at this
  exact Submodule.span_induction (p := fun f _ => P f) (by rintro _ ⟨d, a, b, rfl⟩; apply entry) (by simpa using smul 0 _ (entry 0 ![] ![]))
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) this

theorem IsForm.exists_tensor {G : Submonoid (Mat n)} {H} (f : IsForm G (mats H)) {m} (π : H →ₜ* Mat m) (i : Fin m) :
    ∃ (d : ℕ) (A : Matrix (Fin d → Fin n) (Fin m) ℂ), (∀ h : H, tensor d h.1.1 * A = A * π h) ∧ A ≠ 0 := by
  have := f.compactSpace
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  have v : Continuous fun h : H => h.1.1 := by fun_prop
  let P : StarSubalgebra ℂ C(H, ℂ) :=
    { __ := ((polynomials (Mat n)).map (AlgHom.pi fun h : H => Pi.evalAlgHom ℂ _ h.1.1)).comap (ContinuousMap.coeFnAlgHom ℂ)
      star_mem' := by
        rintro x ⟨p, m, e⟩
        suffices ∃ q : Mat n → ℂ, IsPoly q ∧ ∀ h ∈ mats H, conj (p h) = q h from
          this.imp fun q k => ⟨k.1.mem, funext fun h => (k.2 _ (val_mem_mats.2 h.2)).symm.trans congr(conj ($e h))⟩
        refine polynomials.induction (motive := fun p _ => ∃ q : Mat n → ℂ, IsPoly q ∧ ∀ h ∈ mats H, conj (p h) = q h) f.real
          (fun c => ⟨_, .const _, fun _ _ => rfl⟩) ?_ ?_ m
        · exact fun _ _ _ _ ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, a.add b, fun h m => by simp [e h m, f h m]⟩
        · exact fun _ _ _ _ ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, a.mul b, fun h m => by simp [e h m, f h m]⟩ }
  have dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints P fun x y e => by
    obtain ⟨a, b, e⟩ : ∃ a b, x.1.1 a b ≠ y.1.1 a b := by contrapose! e; ext; apply e
    exact ⟨_, ⟨⟨_, v.matrix_elem a b⟩, ⟨_, (IsPoly.id.entry a b).mem, rfl⟩, rfl⟩, e⟩
  by_contra! z
  let c : C(H, ℂ) := ⟨fun x => π x⁻¹ i i, ((map_continuous π).comp continuous_inv).matrix_elem i i⟩
  let L := (integralMap μ).comp ((ContinuousLinearMap.mul ℂ _).flip c)
  have : L (star c) = 0 := closure_minimal (s := (P : Set C(H, ℂ))) (t := L.ker) (by
    rintro x ⟨p, m, e⟩
    suffices ∃ y, L y = 0 ∧ ∀ h, y h = p h.1.1 by obtain ⟨y, a, b⟩ := this; rwa [show x = y by ext h; rw [b]; exact congr($e h).symm]
    refine polynomials.monomials (P := fun p => ∃ y, L y = 0 ∧ ∀ h : H, y h = p h.1.1) m (fun d a b => ?_) (fun _ _ ⟨x, a, e⟩ ⟨y, b, f⟩ => ⟨x + y, by simp [a, b, e, f]⟩) fun c _ ⟨x, a, e⟩ => ⟨c • x, by simp [a, e]⟩
    have t (a b) : Continuous fun h : H => tensor d h.1.1 a b := (polynomials.continuous (isPoly_tensor.entry a b).mem).comp v
    exact ⟨⟨_, t a b⟩, (integralMap_apply ..).trans
      (integral_eq_zero μ ⟨(tensor d).comp ((Units.coeHom _).comp H.subtype), continuous_matrix t⟩ π (z d) a b i i), fun _ => rfl⟩) L.isClosed_ker (dense.ge trivial)
  have pos : 0 < ∫ x, ‖c x‖ ^ 2 ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simp [c])
  simp [L, Complex.mul_conj'] at this
  exact pos.ne' (Complex.ofReal_eq_zero.1 (by simpa [← integral_complex_ofReal]))

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

-- SlidingFunctions/RationalRelations/RationalCentralElements.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Systems Filter Topology Matrix Function Set
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {M : Coefs ℓ} {a a' : MotiveIndex S ι → ℂ}

variable (ℓ) in
class Rationality : Prop where
  out {M : Coefs ℓ} {x : Fin M.s → ℤ_[ℓ]} : M.Integral → (∀ i σ, ∀ᶠ g in 𝓝 1, M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x) →
    (∀ o : Orbit M, IsAlgebraic ℚ (fn M o.i (x ·) o.σ)) → ∀ φ : ℚ_[ℓ] →+ ℚ, ∃ y, ∀ o : Orbit M, fn M o.i y o.σ = φ (fn M o.i (x ·) o.σ)

variable (M) in
structure Typed (𝔠 : M.TypeIndex → MotiveIndex S ι → ℂ) : Prop where
  of : M.IsModuleOfSystem S
  integral : M.Integral
  algebraic (i u) : IsIntegral ℚ (𝔠 i u)
  acts {x a} : BelongsToCentralElement₂ (0 : M.TypeIndex) x a → ∀ i, BelongsToCentralElement₂ i x (𝔠 i * a)

variable [Calculus] [IntegerFacts]

omit [Calculus] in
theorem typed_one (o : M.IsModuleOfSystem S) (t : M.t = 0) : Typed M (1 : M.TypeIndex → MotiveIndex S ι → ℂ) :=
  ⟨o, IntegerFacts.integral o t, fun _ _ => isIntegral_one, fun h i => by simpa [show i = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]⟩

omit [IntegerFacts] in
theorem Orbit.frobPow (b : Orbit M) (o : M.IsModuleOfSystem S) : S.FrobPow b.σ := (((Links.coefs_good o).1 b.good).frobPow b.frob).pow _

theorem exists_denominator (r : a ∈ rat S ι) : ∃ d : ℕ, d ≠ 0 ∧ ∀ u, IsIntegral ℤ ((d • a) u) := by
  choose d n i using fun u => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_of_repr (repr_mem r) u).isAlgebraic).exists_integral_multiple
  refine ⟨(∏ u, d u).natAbs, Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ => n u), fun u => ?_⟩
  obtain ⟨c, e⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ u))
  rw [← natCast_zsmul, e, mul_comm, mul_smul]
  exact (i u).zsmul c

theorem exists_typed (o : M.IsModuleOfSystem S) (r : a ∈ rat S ι) : ∃ (M' : Coefs ℓ) (𝔠 : _), Typed M' 𝔠 ∧ M'.s = M.s ∧ M'.t ≤ 1 ∧ 𝔠 0 = 1 ∧
    (∀ i, 𝔠 i ∈ rat S ι ∧ ∀ u, IsIntegral ℤ (𝔠 i u)) ∧ ∃ (i : _) (q : ℚ), a = q • 𝔠 i := by
  by_cases const : ∃ z : ℂ, a = z • 1
  · refine ⟨{M with t := 0, type := fun _ => M.type 0, independent := .of_subsingleton (ι := Fin 1) 0 (M.independent.ne_zero 0)}, 1,
      typed_one (by exact o) rfl, rfl, zero_le_one, rfl, fun _ => ⟨one_mem_rat, fun _ => isIntegral_one⟩, 0, ?_⟩
    obtain ⟨z, rfl⟩ := const
    by_cases e : (1 : MotiveIndex S ι → ℂ) = 0
    · simp [e]
    obtain ⟨j, n⟩ := not_forall.1 (mt (basis S ι).forall_coord_eq_zero_iff.1 e)
    obtain ⟨q, h⟩ := div_mem (repr_mem r j) (repr_mem one_mem_rat j)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (by exact n)] at h
    exact ⟨q, h ▸ algebraMap_smul ℂ q _⟩
  obtain ⟨d, d0, int⟩ := exists_denominator r
  obtain ⟨x, is⟩ := exists_is o (repr_mem (nsmul_mem r d))
  obtain ⟨c, -, e, act⟩ := Links.exists_central (S := S) (x := fn M 0 x) ⟨(range_fn o).le ⟨x, rfl⟩,
    fun σ n => ι.injective (by simp [is σ, tr_off n]), fun g m σ => ι.injective (by rw [is, is]; exact (mem_inf _).2.2 g m σ)⟩
  choose b hb using fun u : MotiveIndex S ι => act ι _ u.mem
  have conv {y : Fin M.s → _} {a'} (h : BelongsToCentralElement₂ 0 y a') (σ) : ι (convolve c (fn M 0 y) σ) = (b * a') ⬝ᵥ tr S ι σ := by
    simp only [convolve, Finsupp.sum, map_sum, map_mul, h _, dotProduct, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
    have := (let hCongr1 := hb u; congr(a' u * mult k.fixingSubgroup (S.char ι) u * ($hCongr1) σ))
    rw [convolve, Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finset.mul_sum] at this
    exact (Finset.sum_congr rfl fun _ _ => by rw [tr]; ring).trans (this.trans (by simp only [tr, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring))
  obtain rfl : b = d • a := ext_tr fun _ σ _ _ => by rw [← is, ← e, ← mul_one b, ← conv (is_f o)]; congr 2; exact funext fun σ => (fn_coe ..).trans (o σ)
  obtain ⟨n, v, n0, hv⟩ := exists_multiple (ℓ := ℓ) (c.sum fun g t j => t * (M.form 0 g j : ℚ_[ℓ]))
  have key {y : Fin M.s → _} {a'} (h : BelongsToCentralElement₂ 0 y a') (σ) : ι (∑ j, ((v ᵥ* M.act σ) j : ℚ_[ℓ]) * y j) = (n • d • a * a') ⬝ᵥ tr S ι σ := by
    rw [smul_mul_assoc, smul_dotProduct, ← conv h, ← map_nsmul]
    congr 1
    have f (w : Fin M.s → ℤ_[ℓ]) : ∑ j, ((w ᵥ* M.act σ) j : ℚ_[ℓ]) * y j = (fun j => (w j : ℚ_[ℓ])) ⬝ᵥ (M.act σ).map (↑) *ᵥ y := by
      rw [dotProduct_mulVec]; simp [vecMul, dotProduct, PadicInt.coe_sum]; rfl
    rw [f, hv, smul_dotProduct, Finsupp.sum, sum_dotProduct]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => (smul_dotProduct (c g) ..).trans ?_)
    simp [← f, fn_apply, Coefs.form]
  have ind : LinearIndependent ℤ_[ℓ] ![M.type 0, v] := LinearIndependent.pair_iff.2 fun s t h => by
    obtain rfl | t0 := eq_or_ne t 0
    · simpa [M.independent.ne_zero 0] using h
    have : ι s • 1 + ι t • n • d • a = 0 := ext_tr fun _ σ _ _ => by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, ← mul_one (n • d • a), ← key (is_f o), ← is_f o, zero_dotProduct]
      have := congr(ι (($h ᵥ* M.act σ) ⬝ᵥ M.f : ℤ_[ℓ]))
      simp only [add_vecMul, smul_vecMul, add_dotProduct, smul_dotProduct] at this
      simpa [dotProduct, PadicInt.coe_sum, fn_apply, Coefs.form] using this
    refine (const ⟨-ι s / (ι t * n * d), funext fun u => ?_⟩).elim
    have e := congrFun this u
    have : ι t ≠ 0 := by simpa
    simp at e ⊢
    field_simp
    linear_combination e
  let M' : Coefs ℓ := {M with t := 1, type := ![M.type 0, v], independent := ind}
  let 𝔠 : Fin 2 → _ := ![1, n • d • a]
  have acts {y : Fin M.s → _} {a'} (h : BelongsToCentralElement₂ 0 y a') : ∀ i, BelongsToCentralElement₂ (M := M') i y (𝔠 i * a') := Fin.forall_fin_two.2 ⟨fun σ => (h σ).trans (by simp [𝔠]), key h⟩
  have good : ∀ i, 𝔠 i ∈ rat S ι ∧ ∀ u, IsIntegral ℤ (𝔠 i u) :=
    Fin.forall_fin_two.2 ⟨⟨one_mem_rat, fun _ => isIntegral_one⟩, nsmul_mem (nsmul_mem r d) n, fun u => (int u).nsmul n⟩
  exact ⟨M', 𝔠, ⟨o, IntegerFacts.integral_of (M := M') (S := S) o (intClass (M := M') (a := 𝔠) o (by simpa only [mul_one] using acts (is_f o))
    (good · |>.1) (good · |>.2)).1, fun i u => ((good i).2 u).tower_top, acts⟩, rfl, le_rfl, rfl, good, (1 : Fin 2), (n * d : ℚ)⁻¹,
      by ext; simp [𝔠, Rat.smul_def]; field_simp⟩

variable [Rationality ℓ]

theorem Typed.mul_mem {𝔠} (t : Typed M 𝔠) (h : ∀ j, (basis S ι).repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) (i) : 𝔠 i * a ∈ rat S ι := by
  obtain ⟨x₀, is⟩ := exists_is t.of h
  obtain ⟨n, x, n0, e⟩ := exists_multiple x₀
  replace is := e ▸ is.nsmul n
  have all := t.acts is
  obtain ⟨φ, l⟩ := (Algebra.linearMap ℚ ℚ_[ℓ]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have conj (i σ) {g} (m : g ∈ k.fixingSubgroup) : fn M i (x ·) (g * σ * g⁻¹) = fn M i (x ·) σ := ι.injective (by rw [all, all, tr_conj m])
  obtain ⟨y, hy⟩ := Rationality.out (x := x) t.integral (fun i σ => mem_of_superset (k.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g m =>
    Subtype.ext (by simpa only [fn_coe] using conj i σ m)) (fun b => ((isIntegral_algHom_iff ι.toRatAlgHom ι.injective).1 (by
      rw [RingHom.toRatAlgHom_apply, all]
      exact .sum _ fun u _ => ((t.algebraic _ u).mul ((isIntegral_of_repr h u).nsmul n)).mul (isIntegral_tr (b.frobPow t.of) u).tower_top)).isAlgebraic) φ
  have hy' (b : Orbit M) : fn M 0 y b.σ = φ (fn M 0 (x ·) b.σ) := hy {b with i := 0}
  obtain ⟨a', is'⟩ := exists_central_of_orbits (ι := ι) (x := y) t.of fun b _ =>
    ⟨fun m => by simp [hy', show fn M 0 (x ·) b.σ = 0 by simpa [tr_off m] using is b.σ],
      fun g m => by rw [hy', ← conj _ _ m, Orbit.σ, ← conj_pow]; exact hy' {b with F := _, frob := b.frob.conj g}⟩
  obtain rfl : a' = n • a := (basis S ι).ext_elem fun j => by
    obtain ⟨p, σ, g, f, r⟩ := basis_spec j
    obtain ⟨q, hq : (q : ℂ) = _⟩ := nsmul_mem (h j) n
    have e : fn M 0 (x ·) σ = q := ι.injective (by rw [is, map_ratCast, hq, r, smul_dotProduct])
    have := hy' ⟨⟨p, g.prime⟩, σ, (Links.coefs_good t.of).2 g, f, 0, 1⟩
    simp only [Orbit.σ, pow_one] at this
    rw [r, r, ← is, ← is', this, e]
    exact congr(ι ($l q : ℚ))
  obtain rfl := fn_injective (funext fun σ => ι.injective ((is' σ).trans (is σ).symm))
  rintro σ ⟨p, F, j, g, f, e⟩
  have := congrArg ι (hy ⟨⟨p, g.prime⟩, F, (Links.coefs_good t.of).2 g, f, i, j⟩)
  rw [all, mul_smul_comm, smul_dotProduct, map_ratCast, nsmul_eq_mul, ← eq_inv_mul_iff_mul_eq₀ (by simpa)] at this
  rw [tr_eq g e, this]
  exact MulMemClass.mul_mem (inv_mem (natCast_mem ..)) (SubfieldClass.ratCast_mem ..)

omit [IntegerFacts] [Rationality ℓ] in
theorem MotiveIndex.exists_coefs (u : MotiveIndex S ι) : ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.t = 0 := Links.exists_coefs <| Nat.pos_of_ne_zero fun z => by
  simpa [(S.isChar ι).eq_zero_of_dim (by simpa)] using u.mem

theorem basis_mem (j) : basis S ι j ∈ rat S ι := by
  classical
  obtain ⟨M, o, t⟩ := j.exists_coefs
  simpa using (typed_one o t).mul_mem (a := basis S ι j) (fun i => by simp [Finsupp.single_apply, apply_ite]) 0

theorem mul_mem_rat (h : a ∈ rat S ι) (h' : a' ∈ rat S ι) : a * a' ∈ rat S ι := by
  obtain _ | ⟨⟨u⟩⟩ := isEmpty_or_nonempty (MotiveIndex S ι)
  · exact Subsingleton.elim a (a * a') ▸ h
  obtain ⟨M, 𝔠, t, -, -, -, -, i, q, rfl⟩ := exists_typed u.exists_coefs.choose_spec.1 h
  exact smul_mul_assoc q _ a' ▸ Submodule.smul_mem _ q (t.mul_mem (repr_mem h') i)

end GaussianFoundations.SlidingFunctions.Relations
end
end

