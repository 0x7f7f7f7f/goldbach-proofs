import Conjectures.Bsd.PortErStripZeroFree.L085
import Conjectures.Bsd.PortErStripZeroFree.L095
import Conjectures.Bsd.PortErStripZeroFree.L099
import Conjectures.Bsd.PortErStripZeroFree.L100

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Integers/Theorems.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology Galois Set

namespace Realisation
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

theorem base_lipschitz : R.base.Lipschitz := R.base.frequently fun D G l cD cG => by
  obtain ⟨b, lip, rich⟩ := R.rich
  obtain ⟨p, s, h⟩ := rich.exists_generic (fun _ _ _ m => R.curve.C.neutral (l m)) cD cG
  exact ⟨_, h, (p.frequently_pure R.base.continuous s).exists, Probe.lipschitzAt (c := R.base) p (rich.rk_eq 1) lip s⟩

theorem fieldOf_eq {A : L.Sub Unit} (a : N.field A) (e : ∀ z, R.curve.A z = R.ext (N.act z A)) : fieldOf (N.act · A) = N.field := by
  have k := constants_le_fieldOf (N.act · A)
  have self := fieldOf_self (N.act · A)
  refine le_antisymm (fieldOf_le.2 ⟨N.act.constants_le, fun _ => N.act.mem _ a⟩) ?_
  generalize fieldOf (N.act · A) = F at *
  refine fun ι _ X m => R.ext.mem_of_above (F := F.toClass) R.keeps R.swaps (R.curve.alg_le (R.ext.closed_above F.closed)
    (fun _ _ _ h => R.ext.neutral_le_above k (R.curve.C.neutral h)) (fun g z => ?_) (R.alg m))
  rw [e, ← R.ext.map_perm]; exact R.ext.above_self (F.perm_mem g (self z))

theorem base_box [RegularDivisors L'] [MovingDivisors R.base] [Graphs R.base] [GraphBoxes R.base] :
    ∃ C : ℝ, ∀ a b, 0 ≤ a → 0 ≤ b → a < 1 → C * b < (1 - a) ^ 2 → GraphBoxes.ℓ R.base 1 a b = 0 :=
  (Rules.box_eq_zero_lipschitz _ R.base_lipschitz).imp fun _ h a b p _ l k => h.2 a b p l k.le

variable [Theory] [PrimeNumbers] [ThetaIsCurve] [CurveTheory] [SameBoxes]

theorem arithmetic (lie : Z.Lie) [RegularDivisors L'] [MovingDivisors R.curve] [PurePlaces R.curve] [Graphs R.curve] [GraphBoxes R.curve] :
    R.curve.Arithmetic := by
  obtain ⟨_, _, _, -, -, -, _⟩ := CurveTheory.out R.base
  exact ⟨R.base_box.imp fun C h a b p q l k => (SameBoxes.out R zero_le_one p q).trans (h a b p q l k), R.eventually_hasLength lie⟩

end Realisation

variable [Theory] [PrimeNumbers] [LowTwists]

instance [ThetaIsCurve] [CurveTheory] [SameBoxes] [CoversAreCurves] : HasFrobenius where
  out N lie := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
    obtain ⟨_, _, _, -, _, _, _⟩ := CurveTheory.out R.curve
    obtain ⟨p₀, Fr, pos, -, h⟩ := R.exists_frobenius lie (R.arithmetic lie).zeros
    exact ⟨p₀, Fr, pos, h⟩

variable {L : Lin} [World L] [HasCopies L] (Θ : Theta L)

theorem theorem4 [Rigidity] : Statement.FieldOfIntegersLaws Θ where
  embeddings τ cl const le := exists_translation cl τ const fun t => le ⟨_, Θ.mem t, rfl⟩
  automorphisms {Ω G _ _ _ _ _} E cl := by
    let K := Θ.cover
    obtain ⟨β, ext, h⟩ := (facts E Θ.constants_le).flow (fun t => K.act (Flow.line.real t)) fun ι _ X m =>
      ⟨fun _ => K.act.mem _ m, K.act.one_apply m, fun s t => K.act.mul_apply (Flow.line.real s) (Flow.line.real t) m, K.act.continuous m⟩
    have theta s t : β s (Θ.A t) = Θ.A (t + s) := (ext s (Θ.mem t)).trans (K.act_theta _ t)
    have const {ι : Type} [Finite ι] s {X : L.Sub ι} (n : Neutral X) : β s X = X := (ext s (Θ.constants_le n)).trans (K.act.const _ n)
    refine ⟨β, theta, fun ι _ X m => ⟨(h m).2.1, (h m).2.2.2.1, fun s => ⟨(h m).1 s, const s, (h m).2.2.1 s, (h m).2.2.2.2 s⟩⟩, fun τ fix le => ?_⟩
    obtain ⟨s, e⟩ := exists_translation cl (τ.restrict E.le) fix fun t => le ⟨_, E.le (Θ.mem t), rfl⟩
    obtain ⟨g, k⟩ := E.conjugate (β s) τ fun _ _ _ => fieldOf_ext _ _ E.le E.le (fun n => (fix _ _ n).trans (const s n).symm) fun t => (e t).trans (theta s t).symm
    refine ⟨(s, g), fun _ _ _ => k, fun ⟨s', g'⟩ k' => ?_⟩
    obtain rfl : s = s' := K.injective_theta (by simpa [(E.fixed_iff.1 (Θ.mem 0)).2, theta] using (e 0).symm.trans (k' _ _ (E.le (Θ.mem 0))))
    refine congrArg _ (mul_inv_eq_one.1 (E.faithful _ fun ι _ X m => ?_))
    rw [E.mul_apply _ _ m, ((β s).eq_iff (E.mem g' m) (E.mem g m)).1 ((k' ι X m).symm.trans (k m)), ← E.mul_apply _ _ m, mul_inv_cancel, E.one_apply m]

variable [Sheaves L] [Places L] [CodeSymmetries]

omit [Sheaves L] [Places L] [CodeSymmetries] [LowTwists] in
theorem exists_lie_cover {F : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field F G) (lie : NoSmallSubgroups G) : ∃ (Z : Flow) (N : Cover Θ Z) (e : G ≃ₜ* Z.ker),
      Z.Lie ∧ N.field = F ∧ ∀ (ι : Type) [Finite ι] (g) (X : L.Sub ι), F X → N.act (e g) X = E g X := by
    have ⟨V, n, small⟩ := lie
    obtain ⟨H, _, _, _, _, _, π, -, c, -, k⟩ := Theory.exists_lie G n
    have := (c.isClosedEmbedding (π.ker_eq_bot_iff.1 (small _ k))).metrizableSpace
    obtain ⟨N, e, act⟩ := exists_cover Θ.cover.toAbove E
    let f : G ≃ₜ* (Flow.prod G).ker := ⟨⟨⟨fun g => ⟨Flow.inr G g, rfl⟩, fun g => Flow.snd G g, fun _ => rfl, fun g => Subtype.ext (Flow.prod_ext (Eq.symm g.2) rfl)⟩,
      fun _ _ => Subtype.ext (map_mul ..)⟩, (map_continuous _).subtype_mk _, (map_continuous (Flow.snd G)).comp continuous_subtype_val⟩
    exact ⟨_, N, f, lie_iff.2 (noSmallSubgroups_of_injective (f.symm : _ →ₜ* G) f.symm.injective lie), e, fun _ _ g _ => act g⟩

theorem theorem2 [ThetaIsCurve] [CurveTheory] [SameBoxes] [CoversAreCurves] : Statement.FieldOfIntegersStructure Θ where
  embeds := LowTwists.closure Θ Θ.cover.toAbove
  acts := exists_lie_cover Θ
  cover := by
    obtain ⟨L', _, _, _, φ, all⟩ := CoversAreCurves.fixed Θ
    obtain ⟨R, e⟩ := all Θ.cover
    refine ⟨L', _, ‹_›, ‹_›, φ, φ.weak.primes Θ.primes, e ▸ R.keeps.slopes, R.swaps, fun _ => rfl, fun N lie => ?_⟩
    clear e R
    obtain ⟨R, rfl⟩ := all N
    obtain ⟨_, _, _, -, _, _, _⟩ := CurveTheory.out R.curve
    obtain ⟨A, a, e⟩ := R.code
    have zeros := (R.arithmetic lie).zeros
    obtain ⟨p₀, Fr, pos, unique, conj, euler⟩ := R.exists_frobenius lie zeros
    obtain ⟨θ, givenSet, code⟩ := N.exists_classes a fun u u' h => R.curve.injective (by simp only [e, h])
    have fin : FiniteHeight (N.act · A) := R.curve.ht_le.imp fun C h z =>
      have b := R.ext.bdl_iff.1 (e z ▸ R.curve.bdl z); ⟨b, by rw [← R.ext.ht_eq b, ← e]; exact h z⟩
    refine ⟨(N.act · A), θ, p₀, Fr, R.fieldOf_eq a e, fun u z => N.act.apply_apply z u a, code a fin,
      most_iff.2 (by simp [givenSet]), fin, ⟨R.curve, e, fun _ _ _ => R.const, pos, unique,
        (likely_iff.1 (R.likely_periodic lie zeros) :)⟩, (likely_iff.1 conj :), euler.hasLFunctions₂⟩

theorem theorem3 [ThetaPeriods] [HasFrobenius] [Rigidity] [Interpolation] [RationalDivisors] [FinitenessCriterion] : Statement.FieldOfIntegersProperties Θ where
  between h ne cl := let ⟨_, _, M, e, le, _⟩ := h.exists_above ne cl; ⟨M.le.trans e.le, le⟩
  galois h := h.isGaloisExt
  symmetries h ne full faithful := by
    obtain ⟨Z', i, N, inj, pos, sym, e, act, near⟩ := h.exists_cover ne full faithful
    exact ⟨Z', i, N, inj, pos, sym, e, act, fun ε p => most_iff.2 ((N.exists_period.filter_mono most_le_likely).and (near ε p))⟩
  unique full a na fa b nb fb := (b.le_of_faithful nb full fb a).antisymm (a.le_of_faithful na full fa b)

end GaussianFoundations.Integers
end
end

-- Integers/Rigidity/Main.lean
section
namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Galois GaussianFoundations.Flow Filter Places Subgroup
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z}

theorem primePoints {b : Curve L' .line} [MovingDivisors b] [Graphs b] [GraphBoxes b] (h : b.Zeros) : PrimePoints b :=
  ⟨fun x x' _ k p e e' => have l := hasLength_zpowers p; let ⟨q, prime, r⟩ := h.prime x (e ▸ l); ⟨⟨⟨q, prime⟩, r⟩, h.meet x x' k (e ▸ l) (e' ▸ l)⟩⟩

variable [Theory] [PrimeNumbers] [ThetaIsCurve] [CurveTheory] [SameBoxes]

theorem exists_translation (R : Realisation N L') (lie : Z.Lie) (τ : PartialFieldEmb Θ.field L)
    (const : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) (mem : ∀ t, N.field (τ (Θ.A t))) : ∃ s, ∀ t, τ (Θ.A t) = Θ.A (t + s) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := CurveTheory.out R.curve
  obtain ⟨_, _, _, _, _, -, _⟩ := CurveTheory.out R.base
  have mem' t := N.le (Θ.mem t)
  obtain ⟨τ', e⟩ := exists_extension R τ const mem
  obtain ⟨i, e'⟩ := exists_extension R ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (by simp) mem'
  have periodic := R.likely_periodic lie (R.arithmetic lie).zeros
  have base : R.base.Arithmetic := ⟨R.base_box, by
    filter_upwards [eventually_prime (exists_of_likely (periodic.and (Θ.likely_period R.ext (c := R.base) fun _ => rfl)))] with p h prime
    obtain ⟨_, ⟨v, rfl, l⟩, m⟩ := h prime
    refine ⟨v.place, _, 1, ⟨v.pos, ⟨_, m, l.symm⟩, fun t m => ?_⟩, by simpa using l.symm⟩
    obtain ⟨u, m, e⟩ := R.exists_mem_stab (t := line.pos t) m
    exact e ▸ (hasLength_zpowers v.pos).dvd u (v.stab_eq ▸ m)⟩
  have moves (τ : Embedding R.base R.curve) {A : line → L.Sub Unit} (e : ∀ t, τ (R.base.A t) = R.ext (A t)) (m : ∀ t, N.field (A t)) :
      ∀ᶠ x in likely (R.ext.weak.primes Θ.primes), Moves (τ.pull (R.curve.place x.2)) := by
    refine ((R.tendsto_dist_val (m (line.real 1)) (m 1)).eventually_const_lt (u := 0) ?_).mono fun x h => ?_
    · rw [← R.ext.dist_eq, ← e, ← e, τ.dist_eq (R.base.alg_code _) (R.base.alg_code _)]; simpa [Curve.gap] using R.base.gap_pos
    · rw [← e, ← e] at h; exact dist_pos.1 h
  have places : PrimePlaces τ' i := (exists_of_likely (periodic.and ((moves τ' e mem).and (moves i e' mem')))).mono <| by
    rintro p ⟨_, ⟨v, rfl, l⟩, h⟩; exact ⟨v, l, h⟩
  have off t := R.ext.toFieldEmbedding.on_iff.1 (R.off t)
  have off' t : On R.curve.σ.sitesᶜ (τ (Θ.A t)) := let ⟨T, l, n, e⟩ := off t; ⟨T, l, n, fun g h => by rw [← τ.map_perm g (Θ.mem t), e g h]⟩
  obtain ⟨s, h⟩ := τ'.exists_translation i (primePoints base.zeros) places (fun z t => by rw [e', e']; exact R.tr_theta ..) fun u => by
    rw [e, e']; exact rarelyDrops R (mem _) (mem' _) (off' _) (off _)
  simp only [e, e', Emb.eq_iff] at h
  exact ⟨line.pos s, h⟩

instance [CoversAreCurves] : Rigidity where
  out {L _ _ Θ Z} N τ const mem := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
    obtain ⟨_, -, -, _, -, -, _⟩ := CurveTheory.out R.base
    obtain ⟨τ', e⟩ := exists_extension R τ const mem
    obtain ⟨Z', f, lie, small⟩ := exists_lie_hom τ'.exists_speed.2
    obtain ⟨M, field, -⟩ := N.exists_quotient f
    obtain ⟨_, _, _, _, ⟨R'⟩⟩ := CoversAreCurves.out M
    refine exists_translation R' lie τ const fun t => field.2 ⟨mem t, fun g h => ?_⟩
    have := small g h (by simp [← f.pos_map, h]) (line.real t)
    rwa [line.real_zero, mul_one, e, R.tr_ext (mem _), Emb.eq_iff] at this

end GaussianFoundations.Integers.Rigid
end

-- Integers/Main.lean
section
namespace GaussianFoundations.Integers

instance : CurveDivisors := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩⟩

instance : CurveTheory :=
  ⟨fun c => ⟨inferInstance, inferInstance, inferInstance, inferInstance, c.hasZeros (Join.weilBound ℚ).zeta, inferInstance, inferInstance⟩⟩

theorem largeExtensions : Statement.LargeExtensions where
  exists_large _ _ _ _ π s := let ⟨L', _, φ, k, h⟩ := GaussianFoundations.Large.exists_large π s; ⟨L', _, φ, k.slopes, h⟩
  solves L _ _ := (Galois.isClosure_self (rich le_rfl)).1 (isClosure_constants L)
  closed L _ _ := isClosure_constants L

theorem fieldOfIntegers : Statement.FieldOfIntegers :=
  let ⟨L, _, h, Θ, _⟩ := exists_level one_ne_zero
  ⟨⟨L, _, inferInstance, inferInstance, h, ⟨Θ⟩⟩, fun _ _ _ _ _ Θ => ⟨theorem2 Θ, theorem3 Θ, theorem4 Θ, theorem6 Θ⟩⟩

end GaussianFoundations.Integers
end

-- Motives/NumberFields/Cover/Tower.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open Filter Topology Places Integers Galois Set
variable {L : Lin} [World L] {Z Z' : Flow} {J : Type} {B : J → Z → L.Sub Unit}

theorem tendsto_one (c : ∀ j, Continuous (B j)) (sep : ∀ g, Z.pos g = 0 → (∀ j, B j g = B j 1) → g = 1) {α : Type} {l : Filter α} {g : α → Z}
    (pos : Tendsto (Z.pos <| g ·) l (𝓝 0)) (h : ∀ j, Tendsto (B j <| g ·) l (𝓝 (B j 1))) : Tendsto g l (𝓝 1) :=
  (Z.isCompact_preimage_pos (isCompact_closedBall 0 1)).tendsto_nhds_of_unique_mapClusterPt (pos (Metric.closedBall_mem_nhds _ one_pos)) fun z _ m =>
    sep z (eq_of_nhds_neBot (ClusterPt.mono (m.continuousAt_comp Z.continuous_pos.continuousAt) pos))
      fun j => eq_of_nhds_neBot (ClusterPt.mono (m.continuousAt_comp (c j).continuousAt) (h j))

variable [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {θ : Classes Θ.primes Z} (full : θ.Full) {ι : Type} [Finite ι]

omit [Sheaves L] [Places L] [HasCopies L] in
variable (Θ) in
theorem not_neutral (A : Z → L.Sub ι) : ∃ z, ¬Neutral ((Θ.A (Z.pos z)).prod (A z)) :=
  ⟨1, fun n => (Θ.code.ht_pos (Flow.line.real (Z.pos 1))).ne' ((prod_mem_iff (F := constants L)).1 n).1.2⟩

include full

theorem exists_translate (N : Cover Θ Z') (u) {A : Z → L.Sub ι} (a : θ.IsCode A) (m : ∀ z, N.field (A z)) :
    ∃ w, Z.pos w = Z'.pos u ∧ ∀ z, N.act u (A z) = A (z * w) := by
  obtain ⟨Ω, cl⟩ := (theorem2 Θ).embeds
  obtain ⟨Y, i, M, e, -, pos, act, fixed⟩ := (θ.isCode_theta.sum a).exists_above (not_neutral Θ A) cl
  have le : M.field ≤ N.field := e ▸ fieldOf_le.2 ⟨N.act.constants_le, fun z => prod_mem_iff.2 ⟨N.le (Θ.mem _), m z⟩⟩
  have k z := prod_mem_iff.1 (e.ge (fieldOf_self _ z))
  obtain ⟨g, h⟩ := M.act.action.conjugate (M.act (Y.real (Z'.pos u))).toSitedFieldEmbedding.toPoint ((N.act u).restrict le).toSitedFieldEmbedding.toPoint fun _ _ X f =>
    N.apply_eq M (Y.pos_real _).symm ((fixed full).le (M.act.fixed_action.le f))
  refine ⟨i (g * Y.real (Z'.pos u)), by rw [pos]; simpa using Y.mem_ker.1 g.2, fun z => ?_⟩
  have := act (g * Y.real (Z'.pos u)) z
  rw [PHom.map_prod _ (k z).1 (k z).2, prod_eq_prod] at this
  rw [← this.2]
  simpa [Acts.incl_action, k] using h (M.field.toLin (A z))

theorem exists_translate_all (N : Cover Θ Z') (u) (b : ∀ j, θ.IsCode (B j)) (m : ∀ j z, N.field (B j z)) :
    ∃ w, Z.pos w = Z'.pos u ∧ ∀ j z, N.act u (B j z) = B j (z * w) := by
  classical
  have key (s : Finset J) : ∀ {ι : Type} [Finite ι] {A : Z → L.Sub ι}, θ.IsCode A → (∀ z, N.field (A z)) →
      ∃ w, Z.pos w = Z'.pos u ∧ (∀ z, N.act u (A z) = A (z * w)) ∧ ∀ j ∈ s, ∀ z, N.act u (B j z) = B j (z * w) := by
    induction s using Finset.induction with
    | empty => intro _ _ _ a k; simpa using exists_translate full N u a k
    | insert j s _ ih =>
      intro _ _ _ a k
      simpa [k, m, prod_eq_prod, forall_and, and_assoc] using ih (a.sum (b j)) fun z => prod_mem_iff.2 ⟨k z, m j z⟩
  have c j := (b j).uniformContinuous.continuous
  simpa [Set.Nonempty] using (Z.isCompact_preimage_pos (isCompact_singleton (x := Z'.pos u))).inter_iInter_nonempty
    (fun j => ⋂ z, {w | N.act u (B j z) = B j (z * w)}) (fun j => isClosed_iInter fun z => isClosed_eq continuous_const (by fun_prop))
    fun s => (key s θ.isCode_theta fun _ => N.le (Θ.mem _)).imp fun w h => ⟨h.1, by simpa using h.2.2⟩

theorem exists_hom [Countable J] (b : ∀ j, θ.IsCode (B j)) (sep : ∀ g, Z.pos g = 0 → (∀ j, B j g = B j 1) → g = 1)
    (sharp : ∀ j, Tendsto (fun x : PrimePlace L => dist (GaussianFoundations.Places.val x.2 (B j 1)) (GaussianFoundations.Places.val x.2 (B j (θ.cls x)⁻¹))) (likely Θ.primes) (𝓝 0)) :
    ∃ (Z' : Flow) (N : Cover Θ Z') (f : Z' →ₜ* Z), (∀ u, Z.pos (f u) = Z'.pos u) ∧
      ∀ V ∈ 𝓝 1, ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z'.pos u = Real.log x.1 → (θ.cls x)⁻¹ * f u ∈ V := by
  have c j := (b j).uniformContinuous.continuous
  obtain ⟨Ω, cl⟩ := (theorem2 Θ).embeds
  obtain ⟨e, dense⟩ := TopologicalSpace.exists_dense_seq Z
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  obtain ⟨Z', N, -, m⟩ := exists_cover_mem Θ.cover.toAbove E (X := fun a : J × ℕ => B a.1 (e a.2)) fun a => by
    obtain ⟨_, _, _, -, le, -⟩ := (θ.isCode_theta.sum (b a.1)).exists_above (not_neutral Θ _) cl
    exact (prod_mem_iff.1 (le (fieldOf_self _ _))).2
  replace m j z : N.field (B j z) := dense.induction_on (p := fun z => N.field (B j z)) z ((N.field.closed _).preimage (c j)) fun n => m (j, n)
  choose f pos act using fun u => exists_translate_all full N u b m
  let F : Z' →* Z := .mk' f fun u v => inv_mul_eq_one.1 <| sep _ (by simp [pos]) fun j => by
    rw [← mul_assoc, ← act, ← act, N.act.apply_apply _ _ (m ..), act, inv_mul_cancel]
  refine ⟨Z', N, ⟨F, continuous_of_continuousAt_one F ?_⟩, pos, fun V v => ?_⟩
  · rw [ContinuousAt, F.map_one]
    exact tendsto_one (g := f) c sep (by simpa [pos] using Z'.continuous_pos.tendsto 1) fun j => by simpa [act] using N.act.tendsto_one (m j 1)
  let P : Set (PrimePlace L × Z') := {y | y.2 ∈ N.act.periods y.1.2 ∧ Z'.pos y.2 = Real.log y.1.1}
  suffices Tendsto (fun y : P => (θ.cls y.1.1)⁻¹ * f y.1.2) (comap (·.1.1) (likely Θ.primes)) (𝓝 1) from
    (eventually_comap.1 (this.eventually_mem v)).mono fun x h u a b => h ⟨(x, u), a, b⟩ rfl
  have zero (y : P) : Z.pos ((θ.cls y.1.1)⁻¹ * f y.1.2) = 0 := by simp [pos, θ.pos_cls, y.2.2]
  refine tendsto_one c sep (by simpa only [zero] using tendsto_const_nhds) fun j => Metric.tendsto_nhds.2 fun ε p => ?_
  filter_upwards [(eventually_forall_dist Z.isCompact_ker (c j) (fun z => N.unramified (m j z) (m j 1)) (half_pos p)).comap _,
    ((sharp j).eventually_lt_const (half_pos p)).comap _] with y h k
  have := h _ (zero y)
  nth_rw 2 [← act] at this
  rw [y.2.1 _ _ (m ..)] at this; rw [dist_comm] at k; linarith

end GaussianFoundations.Motives.Fields
end
end

-- Motives/GaloisCurves/Covers.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places TopologicalSpace
variable {L : Lin} [World L] {Θ Θ' : Integers.Theta L} {Z Z' : Flow} (N : Cover Θ Z) (M : Cover Θ Z')

theorem eq_of_act {u u' : Z} (p : Z.pos u = Z.pos u') (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → N.act u X = N.act u' X) : u = u' :=
  mul_inv_eq_one.1 (N.faithful _ (by simp [p]) fun ι _ X m => by rw [N.act.mul_apply _ _ m, h ι X m]; simp [m])

structure Restricts (q : Onto Z Z') : Prop where
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : M.field X ↔ N.field X ∧ ∀ u, q u = 1 → N.act u X = X
  act {ι : Type} [Finite ι] {X : L.Sub ι} : M.field X → ∀ u, M.act (q u) X = N.act u X

structure SameField (Θ Θ' : Integers.Theta L) : Prop where
  field : Θ'.field = Θ.field
  act (u t) : Θ.cover.act u (Θ'.A t) = Θ'.A (t + Flow.line.pos u)

def SameField.cover (h : SameField Θ Θ') (N : Cover Θ Z) : Cover Θ' Z :=
  ⟨⟨N.field, N.act, h.field ▸ N.le, fun u t => (N.apply_eq Θ.cover.toAbove (u' := Z.toLine u) rfl (h.field.le (Θ'.mem t))).trans (h.act _ t)⟩,
    N.faithful, fun m k => h.field.ge (N.fixed m k)⟩

theorem SameField.symm (h : SameField Θ Θ') : SameField Θ' Θ :=
  ⟨h.field.symm, fun u t => (Θ'.cover.apply_eq (h.cover Θ.cover).toAbove rfl (h.field.ge (Θ.mem t))).trans (Θ.cover.act_theta u t)⟩

variable [HasCopies L]

theorem exists_restricts (le : M.field ≤ N.field) : ∃ q, Restricts N M q := by
  have (u : Z) : ∃ z : Z', Z'.pos z = Z.pos u ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, M.field X → M.act z X = N.act u X := by
    obtain ⟨g, e⟩ := M.facts.conjugate (M.act (Z'.real (Z.pos u))) ((N.act u).restrict le) (SitedFieldEmbedding.id L).toPoint (SitedFieldEmbedding.id L).toPoint
      fun _ _ _ => N.apply_eq M.toAbove (Z'.pos_real _).symm
    exact ⟨g * Z'.real (Z.pos u), by simp [Z'.mem_ker.1 g.2], fun m => (M.act.mul_apply _ _ m).trans (e m).symm⟩
  choose r pos act using this
  let f : Z →ₜ* Z' := ⟨.mk' r fun u u' => eq_of_act M (by simp [pos]) fun _ _ X m => by
    rw [M.act.mul_apply _ _ m, act _ (M.act.mem _ m), act _ m, act _ m, N.act.mul_apply _ _ (le m)], continuous_iff_ultrafilter.2 fun u l h => by
    have t := (Z.continuous_pos.tendsto u).mono_left h
    obtain ⟨z, -, (k : Tendsto r l _)⟩ := (Z'.isCompact_preimage_pos (isCompact_closedBall (Z.pos u) 1)).ultrafilter_le_nhds' (l.map r)
      (by simpa [preimage, pos] using t (Metric.closedBall_mem_nhds _ one_pos))
    rwa [eq_of_act M (u := z) (u' := r u) (tendsto_nhds_unique ((Z'.continuous_pos.tendsto z).comp k) (by simpa [Function.comp_def, pos]))
      fun _ _ X m => tendsto_nhds_unique (((M.act.continuous m).tendsto z).comp k)
        (by simpa only [Function.comp_def, act _ m] using ((N.act.continuous (le m)).tendsto u).mono_left h)] at k⟩
  refine ⟨⟨f, fun z => ?_, pos⟩, ⟨fun m => ⟨le m, fun u (e : r u = 1) => by rw [← act _ m, e, M.act.one_apply m]⟩, fun h => ?_⟩, fun m u => act u m⟩
  · obtain ⟨u, -, (e : f u = _)⟩ := M.facts.subgroup (H := (Z.ker.map f.1).subgroupOf Z'.ker) (g := ⟨z * (r (Z.real (Z'.pos z)))⁻¹, by simp [pos]⟩)
      ((Z.isCompact_ker.image f.continuous).isClosed.preimage continuous_subtype_val) fun _ _ X m h =>
        (M.galExt.fixed_iff.1 (N.fixed (le m) fun g p => (act g m).symm.trans (h ⟨r g, (pos g).trans p⟩ ⟨g, p, rfl⟩))).2 _
    exact ⟨u * Z.real (Z'.pos z), by rw [map_mul, e]; exact inv_mul_cancel_right ..⟩
  · exact N.facts.intermediate M.le le h.1 fun g k => h.2 g (M.faithful _ ((pos g).trans g.2) fun ι _ X m => (act g m).trans (k ι X m))

theorem exists_quotient (q : Onto Z Z') : ∃ M, Restricts N M q := by
  let f := Z.toQuotient q.hom.toMonoidHom.ker (isClosed_singleton.preimage q.hom.continuous) fun u (h : q u = 1) => by simp [← q.pos_hom, h]
  have ker u : f u = 1 ↔ q u = 1 := Flow.toQuotient_eq_one
  obtain ⟨M, mem, act⟩ := N.exists_quotient f
  obtain ⟨r, e⟩ := q.exists_comp (.ofHom f) fun u => (ker u).2
  refine ⟨⟨⟨M.field, M.act.comp r.hom, M.le, fun u t => (M.act_theta _ t).trans (by rw [r.pos_hom])⟩, q.surjective.forall.2 fun g p h => ?_, fun m h => M.fixed m ?_⟩,
    by simp only [mem, ker, implies_true], fun m u => (congrArg (M.act · _) (e u)).trans (act u m)⟩
  · exact (ker g).1 ((e g).symm.trans (M.faithful _ ((r.pos_hom _).trans p) h))
  · exact f.surjective.forall.2 fun g p => (congrArg (M.act · _) (e g)).symm.trans (h (q g) ((q.pos_hom g).trans p))

theorem exists_compositum {α : Type} [Countable α] {Z : α → Flow} (N : ∀ a, Cover Θ (Z a)) : ∃ (Z' : Flow) (M : Cover Θ Z'), ∀ a, (N a).field ≤ M.field := by
  obtain ⟨Ω, ⟨G, _, _, _, _, _, ⟨E⟩⟩, h⟩ := LowTwists.closure Θ Θ.cover.toAbove
  have le a : (N a).field ≤ Ω := by
    have e (F : SubField L) : F.image (.id L) = F := le_antisymm (by rintro _ _ _ ⟨_, m, rfl⟩; exact m) fun _ _ _ m => ⟨_, m, rfl⟩
    have := h L (.id L) (N a).field
    rw [e, e] at this; exact this ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨(N a).galExt⟩⟩
  choose A m _ _ gen using fun a => (N a).exists_generator
  choose e d using fun a => exists_dense_seq (Z a)
  obtain ⟨Z', M, -, h⟩ := exists_cover_mem Θ.cover.toAbove E fun x : α × ℕ => le x.1 ((N x.1).act.mem (e x.1 x.2) (m x.1))
  exact ⟨Z', M, fun a => gen a ▸ fieldOf_le.2 ⟨M.act.constants_le, fun z =>
    (d a).induction_on z ((M.field.closed _).preimage ((N a).act.continuous (m a))) fun n => h (a, n)⟩⟩

variable [Sheaves L] [Places L]

theorem le_fieldOf {B : L.Sub Unit} (m : N.field B) (f : FiniteHeight (N.act · B)) (n : ¬Neutral B) : Θ.field ≤ fieldOf (N.act · B) := by
  obtain ⟨Ω, c⟩ := LowTwists.closure Θ Θ.cover.toAbove
  obtain ⟨A, a, -, i, -⟩ := N.exists_generator
  obtain ⟨θ, -, h⟩ := N.exists_classes a i
  exact ((theorem3 Θ).between (h m f) ⟨1, by simpa [m]⟩ c).1

variable {N M} {q : Onto Z Z'} (r : Restricts N M q) {v : L.Place}
include r

omit [HasCopies L] in
theorem Restricts.period {u} (h : u ∈ N.act.periods v) : q u ∈ M.act.periods v := fun ι _ B m => r.act m u ▸ h ι B (r.mem.1 m).1

theorem Restricts.lift {z} (h : z ∈ M.act.periods v) : ∃ u ∈ N.act.periods v, q u = z := by
  obtain ⟨u, rfl⟩ := q.surjective z
  have : CompactSpace (q.hom.toMonoidHom.ker.subgroupOf Z.ker) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage (q.hom.continuous.comp continuous_subtype_val)).isCompact
  obtain ⟨g, e⟩ := (subExt N.galExt (q.hom.toMonoidHom.ker.subgroupOf Z.ker)).conjugate_point ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (N.act u) (Integers.point v) (Integers.point v)
    fun ι _ X m => by
      rw [fixedBy_apply] at m
      have m := r.mem.2 ⟨m.1, fun g e => m.2 ⟨g, by simp [← q.pos_hom, e]⟩ e⟩
      exact r.act m u ▸ h ι X m
  exact ⟨g.1.1⁻¹ * u, fun ι _ B m => by simpa [m] using show _ = val v (N.act g.1.1 _) from e (N.act.mem g.1.1⁻¹ m), by simp [show q g.1.1 = 1 from g.2]⟩

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/Equidistribution.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers MeasureTheory
variable {Z : Flow} {f g : Z → ℝ}

theorem exists_eq_zero_of_pos_notMem_Icc (k : HasCompactSupport f) : ∃ r ≥ 0, ∀ z, Z.pos z ∉ Icc (-r) r → f z = 0 := by
  obtain ⟨r, p, h⟩ := (k.image Z.continuous_pos).isBounded.exists_pos_norm_le
  exact ⟨r, p.le, fun z n => image_eq_zero_of_notMem_tsupport fun m => n (abs_le.1 (h _ ⟨z, m, rfl⟩))⟩

theorem exists_lie_above (c : Continuous f) (k : HasCompactSupport f) {a : ℝ} (l : ∫ z, f z < a) :
    ∃ (Z' : Flow) (q : Z.Hom Z') (g : Z' → ℝ), Z'.Lie ∧ Continuous g ∧ HasCompactSupport g ∧ f ≤ g ∘ q ∧ ∫ z, g z < a := by
  obtain ⟨r, r0, zero⟩ := exists_eq_zero_of_pos_notMem_Icc k
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (r + r)
  obtain ⟨δ, d, near⟩ := Metric.uniformContinuous_iff.1 (k.uniformContinuous_of_continuous c) ε e
  obtain ⟨Z', q, lie, ker⟩ := exists_lie_hom (Metric.ball_mem_nhds (1 : Z) d)
  let g z := sSup (f '' (q ⁻¹' {z}))
  have eq z : g (q z) = sSup ((fun u => f (z * u)) '' (q ⁻¹' {1})) := by
    rw [← image_image f, image_mul_left]; simp [g, preimage, inv_mul_eq_one, eq_comm (a := q z)]
  have cpt z := q.isProperMap.isCompact_preimage (isCompact_singleton (x := z))
  have cg : Continuous g := q.isOpenQuotientMap.continuous_comp_iff.1 (((cpt 1).continuous_sSup (by fun_prop)).congr fun z => (eq z).symm)
  have out z (n : Z'.pos z ∉ Icc (-r) r) : g z = 0 := by
    simp only [g]
    rw [image_congr (s := q ⁻¹' {z}) fun u (m : q u = z) => zero u (by simpa [← m] using n), Nonempty.image_const (s := q ⁻¹' {z}) (q.surjective z), csSup_singleton]
  have kg := HasCompactSupport.intro (Z'.isCompact_setOf_pos_mem_Icc (-r) r) out
  refine ⟨Z', q, g, lie, cg, kg, fun z => le_csSup ((cpt _).image c).bddAbove ⟨z, rfl, rfl⟩, ?_⟩
  have m : MeasurableSet (Z.pos ⁻¹' Icc (-r) r) := Z.measurable_pos measurableSet_Icc
  have i := (integrableOn_const (C := ε) (μ := volume) (Z.isCompact_setOf_pos_mem_Icc (-r) r).measure_ne_top).integrable_indicator m
  rw [← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable cg.aestronglyMeasurable]
  refine (integral_mono (q.measurePreserving.integrable_comp_of_integrable (cg.integrable_of_hasCompactSupport kg))
    ((c.integrable_of_hasCompactSupport k).add i) fun z => ?_).trans_lt ?_
  · by_cases h : Z.pos z ∈ Icc (-r) r
    · refine (eq z).trans_le (csSup_le ⟨_, 1, by simp, rfl⟩ (forall_mem_image.2 fun u m => ?_))
      rw [Pi.add_apply, indicator_of_mem (by exact h)]
      linarith [(abs_lt.1 (near (a := z * u) (b := z) (by simpa [← dist_mul_left z u] using ker u m))).2]
    · rw [Pi.add_apply, indicator_of_notMem (by exact h)]; simp [zero z h, out (q z) (by rwa [q.pos_map])]
  · rw [integral_add' (c.integrable_of_hasCompactSupport k) i, integral_indicator_const _ (by exact m), Measure.real, Z.volume_pos_mem_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : PrimePlace L → Z}

theorem equidistributed_of_lie (m : Measurable θ) (pos : ∀ x, Z.pos (θ x) = Real.log x.1)
    (h : ∀ (Z' : Flow) (q : Z.Hom Z'), Z'.Lie → Equidistributed D (q ∘ θ)) : Equidistributed D θ := by
  let term (f : Z → ℝ) t (p : Nat.Primes) := Real.log p / p * ∫ v, f (Z.real (-t) * θ (p, v)) ∂placesOver D p
  have sum {f} (k : HasCompactSupport f) t : Summable (term f t) := by
    obtain ⟨r, -, z⟩ := exists_eq_zero_of_pos_notMem_Icc k
    refine summable_zero.congr_cofinite ((tendsto_log_prime.eventually_gt_atTop (t + r)).mono fun p l => ?_)
    simp [term, show ∀ v, f (Z.real (-t) * θ (p, v)) = 0 from fun v => z _ (by simp [pos, l])]
  have int {f : Z → ℝ} (c : Continuous f) (k : HasCompactSupport f) t p : Integrable (fun v => f (Z.real (-t) * θ (p, v))) (placesOver D p) :=
    let ⟨C, b⟩ := c.bounded_above_of_compact_support k
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C (.of_forall fun _ => b _)
  have up {f : Z → ℝ} (c : Continuous f) (k : HasCompactSupport f) {a} (l : ∫ z, f z < a) : ∀ᶠ t in atTop, ∑' p, term f t p < a := by
    obtain ⟨Z', q, g, lie, cg, kg, le, l⟩ := exists_lie_above c k l
    have k' : HasCompactSupport (g ∘ q) := .intro (q.isProperMap.isCompact_preimage kg) fun _ n => image_eq_zero_of_notMem_tsupport (f := g) n
    have : Tendsto (fun t => ∑' p, term (g ∘ q) t p) atTop (𝓝 (∫ z, g z)) := by simpa [term] using h Z' q lie g cg kg
    exact (this.eventually_lt_const l).mono fun t => LE.le.trans_lt <| (sum k t).tsum_le_tsum (g := term (g ∘ q) t)
      (fun p => mul_le_mul_of_nonneg_left (integral_mono (int c k t p) (int (cg.comp (map_continuous q)) k' t p) fun _ => le _) (weight_pos p).le) (sum k' t)
  refine fun f c k => tendsto_order.2 ⟨fun a l => ?_, fun a => up c k⟩
  simpa [term, integral_neg, tsum_neg] using up (f := -f) c.neg k.neg (a := -a) (by simpa [integral_neg])

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/Codes.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Filter Topology Set Galois Rules MeasureTheory Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {F : SubField L} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
  (D : PrimeDivisors L Nat.Primes) (ρ : Acts Z F) (θ : PrimePlace L → Z)

def Agrees (X : L.Sub ι) : Prop := ∀ ε > 0, ∃ h > 0, ∀ z, ∀ᶠ x in most D, thickDist D x (h * Z.exp z) (ρ z X) (ρ (z * (θ x)⁻¹) X) ≤ ε

variable {D ρ θ} in
theorem Agrees.step {X : L.Sub ι} {Y : L.Sub κ} {B : L.Sub μ} (x : Agrees D ρ θ X) (y : Agrees D ρ θ Y) (H : ∀ z, ∃ f, Typical f ∧ ∀ v, RegularPlace v → ∀ a > 0, ∀ u,
    locDist v a (ρ z B) (ρ u B) ≤ 2 * (locDist v a (ρ z X) (ρ u X) + locDist v a (ρ z Y) (ρ u Y) + f v a)) : Agrees D ρ θ B := fun ε e => by
  replace e : 0 < ε / 6 := by positivity
  obtain ⟨h, p, x⟩ := x _ e
  obtain ⟨k, q, y⟩ := y _ e
  refine ⟨min h k, lt_min p q, fun z => ?_⟩
  obtain ⟨f, t, H⟩ := H z
  have n := mul_pos (lt_min p q) (Z.exp_pos z)
  classical
  filter_upwards [x z, y z, t.most D e n, (t.mono (g := fun v a => if RegularPlace v then f v a else ε) (by simp +contextual)).most D e n,
    most_le_likely likely_order_pos] with ω a b c r o
  replace r : RegularPlace ω.2 := by_contra fun k => by linarith [(ite_eq_right k).symm.trans_le (r _ le_rfl)]
  replace a := (monotone_thickDist ω _ _ (mul_le_mul_of_nonneg_right (min_le_left h k) (Z.exp_pos z).le)).trans a
  replace b := (monotone_thickDist ω _ _ (mul_le_mul_of_nonneg_right (min_le_right h k) (Z.exp_pos z).le)).trans b
  exact (H _ r _ (mul_pos n (mul_pos (weight_pos _) o)) _).trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) (c _ le_rfl)) zero_le_two).trans (by linarith))

def agreeing : SubField L where
  Mem X := F X ∧ Agrees D ρ θ X
  top := ⟨by simp, fun ε e => ⟨1, one_pos, fun z => .of_forall fun x => (locDist_le ..).trans (by simp [e.le])⟩⟩
  inf {_ _ X Y} x y := ⟨F.inf x.1 y.1, x.2.step y.2 fun z => ⟨_, (Follows.leaf (ρ z X)).inf (.leaf (ρ z Y)), fun v reg a p u => by
    have r : rk (redAt v a (ρ z (X ⊓ Y))) = rk (redAt v a (ρ u (X ⊓ Y))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (F.inf x.1 y.1)]
    simp only [reg.locDist_eq p]
    rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_inf _ x.1 y.1, PHom.map_inf _ x.1 y.1]
    grw [excess_mono₃ ((redAt v a).inf_le (ρ u X) (Y := ρ u Y)) le_rfl, excess_le_dist₂, dist_triangle_left _ _ (redAt v a (ρ z X) ⊓ redAt v a (ρ z Y)), dist_inf_inf]⟩⟩
  map {_ _ _ _ f X} x := ⟨F.map x.1, x.2.step x.2 fun z => ⟨_, (Follows.leaf (ρ z X)).map f, fun v reg a p u => by
    have r : rk (redAt v a (ρ z (X.map f))) = rk (redAt v a (ρ u (X.map f))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (F.map x.1)]
    simp only [reg.locDist_eq p]
    rw [dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_map _ f x.1, PHom.map_map _ f x.1]
    grw [excess_mono₃ le_rfl ((redAt v a).map_le (ρ u X) f), excess_le_dist₂, dist_triangle_left _ _ ((redAt v a (ρ z X)).map f), dist_map_le]
    linarith [dist_nonneg (x := redAt v a (ρ z X)) (y := redAt v a (ρ u X))]⟩⟩
  comap {_ _ _ _ f X} x := ⟨F.comap x.1, x.2.step x.2 fun z => ⟨_, typical_sup (.map f ⊤) (ρ z X), fun v reg a p u => by
    have r : rk (redAt v a (ρ z (X.comap f))) = rk (redAt v a (ρ u (X.comap f))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (F.comap x.1)]
    simp only [reg.locDist_eq p]
    rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_comap _ f x.1, PHom.map_comap _ f x.1]
    grw [excess_mono₃ ((redAt v a).comap_le (ρ u X) f) le_rfl, excess_le_dist₂, dist_triangle_left _ _ ((redAt v a (ρ z X)).comap f), dist_comap_le]
    rw [dist_comm (Lin.Sub.comap ..), dist_of_le ((redAt v a).comap_le (ρ z X) f), redAt_map (v := v) (a := a) f Neutral.top]
    simp only [Spec.rk_eq, rk_comap, exc, Lax.map_top]
    linarith [dist_nonneg (x := redAt v a (ρ z X)) (y := redAt v a (ρ u X))]⟩⟩
  closed ι _ := isClosed_of_closure_subset fun X m => by
    have x : F X := by
      refine closure_minimal ?_ (F.closed ι) m
      exact fun _ h => h.1
    refine ⟨x, fun ε e => ?_⟩
    replace e : 0 < ε / 3 := by positivity
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m _ e
    refine (y.2 _ e).imp fun h k => ⟨k.1, fun z => (k.2 z).mono fun ω l => (locDist_le_add _ _ _ _ _ _).trans ((add_le_add l le_rfl).trans ?_)⟩
    simp only [PartialRankEmbedding.dist_eq _ x y.1]; linarith
  perm_mem g X x := ⟨F.perm_mem g x.1, by simpa only [Agrees, thickDist, PartialFieldEmb.map_perm _ g x.1, locDist_perm] using x.2⟩

variable {D}

structure Inside (q : Onto Z Z') (C : FullCurve D Z') : Prop where
  mem (w ψ) : F (C.K w ψ)
  act (u) {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → ρ u (C.K w ψ) = C.K w (Z'.shift (q u) ψ)

theorem locDist_shift_le {C : FullCurve D Z'} {α w u z v a} {δ : ℝ} (o : IsOpenProfile α) (d : 0 ≤ δ) (m : (1 + δ) * mass α < (w : ℕ))
    (h : ReductionLE v a (C.K w ((1 + δ) • Z'.shift u α)) (C.K w (Z'.shift z α))) : locDist v a (C.K w (Z'.shift z α)) (C.K w (Z'.shift u α)) ≤ 2 * δ := by
  have n := mass_nonneg o.profile
  have l : mass α < w := by nlinarith
  have o' := (o.shift u).smul (t := 1 + δ) (by linarith)
  grw [locDist_comm, locDist_le_add _ _ _ _ (C.K w ((1 + δ) • Z'.shift u α)) (C.K w (Z'.shift z α))]
  rw [h, dist_self, dist_comm, C.dist_K_of_le (o.shift u) o' (by simpa) (le_smul_of_one_le_left (o.shift u).nonneg (by simpa)), C.rk_K o' (by simpa),
    C.rk_K (o.shift z) (by simpa)]
  simp only [mass_smul, mass_shift, sub_div, mul_div_assoc]
  nlinarith [div_le_one_of_le₀ l.le (n.trans l.le)]

variable {ρ θ} {q : Onto Z Z'} {C : FullCurve D Z'}

theorem Inside.agrees (i : Inside ρ q C) (e : C.frob = q ∘ θ) {α} {w : ℕ} (o : IsOpenProfile α) (k : ∀ z, 0 < α z → -1 ≤ Z'.pos z ∧ α z = 1) (m : mass α < w) :
    agreeing D ρ θ (C.K w α) := by
  refine ⟨i.mem .., fun ε p => ?_⟩
  obtain ⟨δ, l, d, d'⟩ := ((nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun δ => (1 + δ) * mass α) (g := fun _ => (w : ℝ)) (by fun_prop) (by fun_prop)
    (by simpa)) |> Eventually.and) (Ioo_mem_nhdsGT (half_pos p))).exists
  refine ⟨δ * Real.exp (-1), by positivity, fun z => most_le_likely (likely_of_ae (C.eventually_good.mono fun p g => (C.crossing_all p g).mono fun v h => ?_))⟩
  have z0 := Z.exp_pos z
  rw [thickDist, i.act _ o m, i.act _ o m]
  refine (locDist_shift_le o d.le l ?_).trans (by linarith)
  convert h w _ _ ((o.shift (q (z * (θ (p, v))⁻¹))).smul (t := 1 + δ) (by linarith)) (o.shift (q z)) (by simpa) (δ * Real.exp (-1) * Z.exp z) (by positivity)
    fun y n => ?_ using 1
  · ring
  obtain ⟨a, b⟩ := k _ n
  simp only [Z'.pos_mul, Z'.pos_inv, q.pos_hom] at a
  simp [Flow.shift, e, mul_assoc, b, Flow.exp, ← Real.exp_add, div_le_iff₀ (Real.exp_pos _), d]; linarith

def halfBandIndicator (Z : Flow) : Z → ℝ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo 0 (1 / 2))

theorem isOpenProfile_band₃ : IsOpenProfile (halfBandIndicator Z) :=
  Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)

theorem mass_halfBandIndicator : mass (halfBandIndicator Z) = 1 / 2 := by
  simp [mass, halfBandIndicator, constIndicatorProfile, integral_indicator (Z.measurable_pos measurableSet_Ioo), Measure.real, Z.volume_preimage_pos]

@[simp] theorem mass_band_lt_four : mass (halfBandIndicator Z) < 4 := by norm_num [mass_halfBandIndicator]

theorem band_isShort : IsShort (halfBandIndicator Z) := ⟨0, fun _ h => by
  simpa using Ioo_subset_Icc_self (mem_of_indicator_ne_zero (s := Z.pos ⁻¹' Ioo 0 (1 / 2)) (f := fun _ => (1 : ℝ)) h.ne')⟩

theorem pos_and_eq_one_of_halfBandIndicator_pos {z} (h : 0 < halfBandIndicator Z z) : 0 < Z.pos z ∧ halfBandIndicator Z z = 1 := by
  have m := mem_of_indicator_ne_zero (s := Z.pos ⁻¹' Ioo 0 (1 / 2)) (f := fun _ => (1 : ℝ)) h.ne'
  exact ⟨m.1, indicator_of_mem m fun _ => (1 : ℝ)⟩

theorem energy_band (C : FullCurve D Z) : C.energy (halfBandIndicator Z) ≠ ⊤ := C.energy_band _ _ one_pos

theorem ht_K_band_pos (C : FullCurve D Z) : 0 < ht (C.K 4 (halfBandIndicator Z)) := by
  have h := C.ht_K (w := 4) isOpenProfile_band₃ (by simp) (energy_band C)
  have l : mass (halfBandIndicator Z) ≤ comass (halfBandIndicator Z) := mass_mono isOpenProfile_band₃.profile (isOpenProfile_band₃.mul Z.continuous_exp Z.exp_pos).profile fun z => by
    obtain e | p := (isOpenProfile_band₃.nonneg z).eq_or_lt
    exacts [by simp [← e], le_mul_of_one_le_left p.le (Real.one_le_exp (pos_and_eq_one_of_halfBandIndicator_pos p).1.le)]
  simp only [mass_halfBandIndicator, Nat.cast_ofNat] at h l
  linarith [(C.energy (halfBandIndicator Z)).toReal_nonneg]

variable [HasCopies L] {Θ : Integers.Theta L} {N : Cover Θ Z}

theorem Inside.le_fieldOf (i : Inside N.act q C) : Θ.field ≤ fieldOf (N.act · (C.K 4 (halfBandIndicator Z'))) :=
  GaloisCurveConstruction.le_fieldOf N (i.mem ..) ⟨ht (C.K 4 (halfBandIndicator Z')), fun z => by
    simp [i.act z (w := 4) isOpenProfile_band₃ (by simp), C.ht_K_shift (w := 4) isOpenProfile_band₃ (by simp) (energy_band C), mul_comm]⟩ fun n => (ht_K_band_pos C).ne' n.2

theorem isCode_of_curves (h : ∀ (Z' : Flow) (q : Onto Z Z'), Z'.Lie → ∃ C : FullCurve D Z', Inside N.act q C ∧ C.frob = q ∘ θ) {X : L.Sub Unit} (x : N.field X) :
    IsCode D θ (N.act · X) := by
  suffices agreeing D N.act θ X by
    refine ⟨N.act.uniformContinuous x, fun ε e => ?_, by simpa only [most_iff, Agrees] using this.2⟩
    obtain ⟨A, a, d, C, k⟩ := LowTwists.heights N x e
    exact ⟨C, fun z => ⟨_, (k z).1, by rw [dist_comm, PartialRankEmbedding.dist_eq _ x a]; exact d.le, (k z).2⟩⟩
  refine N.facts.intermediate ?_ (fun _ _ _ h => h.1) x fun g fix => ?_
  · obtain ⟨C, i, e⟩ := h _ (.ofHom Z.toLine) Flow.line.lie
    refine i.le_fieldOf.trans (fieldOf_le.2 ⟨fun _ _ X n => ⟨N.act.constants_le n, fun ε e =>
      ⟨1, one_pos, fun z => .of_forall fun x => (locDist_le ..).trans (by simp [N.act.const _ n, e.le])⟩⟩, fun u => ⟨N.act.mem u (i.mem ..), fun ε p => ?_⟩⟩)
    obtain ⟨t, t0, k⟩ := (i.agrees e (w := 4) isOpenProfile_band₃ (fun _ h => (pos_and_eq_one_of_halfBandIndicator_pos h).imp_left (by grind)) (by simp)).2 ε p
    exact ⟨t * Z.exp u, mul_pos t0 (Z.exp_pos u), fun z => by simpa [i.mem, mul_assoc] using k (u * z)⟩
  suffices g = 1 from this ▸ N.act.one_apply x
  by_contra n
  obtain ⟨Z', f, lie, ker⟩ := exists_lie_hom (compl_singleton_mem_nhds (x := g.1) (y := 1) fun e => n (Subtype.ext e.symm))
  obtain ⟨C, i, e⟩ := h Z' (.ofHom f) lie
  obtain ⟨p, good⟩ := C.eventually_good.exists
  obtain ⟨v, s⟩ := (C.apart_all p good).exists
  refine ker g (Separates.eq_one_of_le s C.rk_K (by simpa [Z.mem_ker.1 g.2] using log_prime_pos p) one_pos fun α o k w m => ?_) rfl
  rw [one_mul] at m
  rw [one_smul, ← fix _ _ (i.agrees e o k m)]; exact (congrArg (Places.val v ·) (i.act g o m)).ge

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/ThetaCode.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Galois Rules MeasureTheory Integers
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : FullCurve D .line)

def bandTheta : Integers.Theta L :=
  have ht_eq t := C.ht_K_shift (w := 4) isOpenProfile_band₃ (by simp) (energy_band C) (Flow.line.real t)
  { primes := D
    A t := C.K 4 (Flow.line.shift (Flow.line.real t) (halfBandIndicator _))
    uniformContinuous := (C.uniformContinuous_K isOpenProfile_band₃ (by simp)).comp Flow.line.isometry_real.uniformContinuous
    ht_le := ⟨_, fun t => (ht_eq t).imp_right fun e => (e.trans (mul_comm ..)).le⟩
    exists_ne := ⟨0, 1, fun e => by
      have := congrArg ht e
      simp only [(ht_eq _).2, mul_left_inj' (ht_K_band_pos C).ne', Flow.exp_real, Real.exp_eq_exp, zero_ne_one] at this⟩
    congruent := by
      refine ⟨4, fun h h0 => C.eventually_good.mono fun p g t j _ => ?_⟩
      have e := integral_locDist_mul (C.K 4 (Flow.line.shift (Flow.line.real (t + j * Real.log p)) (halfBandIndicator _))) (C.K 4 (Flow.line.shift (Flow.line.real t) (halfBandIndicator _)))
        (D.div_nonneg p) (mul_pos (mul_pos h0 (Real.exp_pos t)) (log_prime_pos p))
      rw [D.divisorDegree_div, one_mul, ← integral_placesOver] at e
      refine e.ge.trans ((integral_mono_of_nonneg (.of_forall fun _ => locDist_nonneg ..) (integrable_const (4 * h)) ((C.crossing_shift g).mono fun v k => ?_)).trans (by simp))
      obtain l | l := le_total 1 h
      · exact (locDist_le_card ..).trans (by simp; linarith)
      have o := isOpenProfile_band₃.shift (Flow.line.real t)
      refine (locDist_shift_le (δ := 2 * h) isOpenProfile_band₃ (by positivity) (by simp [mass_halfBandIndicator]; linarith) ?_).trans (by simp only; linarith)
      convert k j 4 _ _ (o.smul (t := 1 + 2 * h) (by positivity)) o (band_isShort.shift _) (by simp [mass_halfBandIndicator]; linarith) _ (mul_pos h0 (Real.exp_pos t)) fun z n => ?_ using 2
      · exact funext fun z => congrArg (halfBandIndicator _) (Flow.line.ext (by simp [C.pos_frob]; ring))
      obtain ⟨a, b⟩ := pos_and_eq_one_of_halfBandIndicator_pos n
      simp only [Flow.pos_mul, Flow.pos_inv, Flow.pos_real] at a
      simp [Flow.shift, b, Flow.exp, div_le_iff₀ (Real.exp_pos _), mul_assoc, h0]; linarith }

theorem Inside.sameField [HasCopies L] {Θ : Integers.Theta L} {C : FullCurve D .line} (i : Inside Θ.cover.act (.ofHom (.id _)) C) : SameField Θ (bandTheta C) := by
  have e t : (bandTheta C).A t = Θ.cover.act (Flow.line.real t) (C.K 4 (halfBandIndicator _)) := (i.act _ isOpenProfile_band₃ (by simp)).symm
  refine ⟨le_antisymm (fieldOf_le.2 ⟨Θ.constants_le, fun t => by rw [e]; exact Θ.cover.act.mem _ (i.mem _ _)⟩) (i.le_fieldOf.trans_eq (congrArg fieldOf (funext e)).symm), fun u t => ?_⟩
  rw [e, e, Acts.apply_apply _ _ _ (i.mem _ _)]; rfl

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/ArithmeticCurve.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')

def toBase : Realisation Θ.cover L' := { R with
  curve := R.base
  alg m := (fieldOf_le (F := .preimage R.ext.toFieldEmbedding ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩)).2
    ⟨fun _ _ _ n => R.base.alg_of_const (R.const n), R.base.alg_code⟩ m
  code := ⟨Θ.A 0, Θ.mem 0, fun z => by rw [Θ.cover.act_theta, zero_add]; rfl⟩ }

theorem mem_base_stab {v : L'.Place} {u} (h : u ∈ R.curve.stab v) : Z.toLine u ∈ R.base.stab v := fun _ _ X m =>
  have le : R.base.Alg ≤ R.curve.Alg := Constants.algebraic_mono fun _ => R.alg_theta _
  (congrArg (val v ·) (R.base.alg_ext ((R.curve.tr u).restrict le) _ (fun X n => (R.curve.tr_const n).trans (R.base.tr_const n).symm)
    (fun g z => by rw [R.base.tr_perm, R.base.tr_code]; change R.curve.tr _ _ = _; simp [Realisation.base, R.tr_theta]) m)).symm.trans (h X (le m))

theorem likely_hasLength : ∀ᶠ x in likely (R.ext.weak.primes Θ.primes), Z.HasLength (R.curve.stab x.2) (Real.log x.1) := by
  have := (toBase R).curve.hasZeros (Join.weilBound ℚ).zeta
  filter_upwards [(toBase R).likely_periodic Flow.line.lie ((toBase R).arithmetic Flow.line.lie).zeros] with x ⟨v, e, p⟩
  have h := Flow.hasLength_zpowers v.pos
  rw [← v.stab_eq, e, p] at h
  obtain ⟨u, m, k⟩ := h.mem
  exact ⟨h.pos, k ▸ R.exists_mem_stab m, fun u m => h.dvd _ (mem_base_stab R m)⟩

theorem arithmetic : R.curve.Arithmetic :=
  ⟨R.base_box.imp fun _ h a b p q l k => (SameBoxes.out R zero_le_one p q).trans (h a b p q l k),
    (eventually_prime (exists_of_likely (likely_hasLength R))).mono fun _ h p => (h p).imp fun _ h => ⟨_, 1, h, by simp⟩⟩

variable [Sheaves L] [Places L]

theorem isClosed_exists_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} {Γ : X → Set Y} (s : IsCompact S)
    (c : IsClosed {x : X × Y | x.2 ∈ Γ x.1}) : IsClosed {x | ∃ u ∈ S, u ∈ Γ x} := by
  have := isCompact_iff_compactSpace.1 s
  convert isClosedMap_fst_of_compactSpace _ (c.preimage (continuous_id.prodMap (continuous_subtype_val (p := (· ∈ S))))) using 1
  ext; simp

omit [HasCopies L] in
theorem isClosed_periods {F : SubField L} (ρ : Acts Z F) : IsClosed {x : L.Place × Z | x.2 ∈ ρ.periods x.1} := by
  simp only [Acts.periods, mem_ofPred_eq, ← dist_eq_zero (x := val _ _)]
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun m =>
    isClosed_eq (continuous_dist_val₂ continuous_fst (ρ.continuous m).snd' continuous_const) continuous_const

theorem stab_val {v : L'.Place} {u} (h : u ∈ R.curve.stab v) (ι : Type) [Finite ι] (B : L.Sub ι) (m : N.field B) :
    val v (R.ext (N.act u B)) = val v (R.ext B) := R.tr_ext m u ▸ h _ (R.alg m)

theorem measure_periods_le (D p) {S : Set Z} (s : IsCompact S) :
    placesOver D p {v | ¬∃ u ∈ S, u ∈ N.act.periods v} ≤ placesOver (R.ext.weak.primes D) p {v | ¬∃ u ∈ S, u ∈ R.curve.stab v} :=
  (N.act.placesOver_periods_le R.ext.weak D p s).trans (measure_mono fun _ => mt (.imp fun _ h => ⟨h.1, stab_val R h.2⟩))

theorem ae_periods {D p} {S : Set Z} (s : IsCompact S) (h : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∃ u ∈ S, u ∈ R.curve.stab v) :
    ∀ᵐ v ∂placesOver D p, ∃ u ∈ S, u ∈ N.act.periods v := nonpos_iff_eq_zero.1 ((measure_periods_le R D p s).trans_eq h)

theorem likely_stab {D} {S : Nat.Primes → Set Z} (s : ∀ p, IsCompact (S p)) (h : ∀ᶠ x in likely D, ∀ u ∈ N.act.periods x.2, u ∉ S x.1) :
    ∀ᶠ x in likely (R.ext.weak.primes D), ∀ u ∈ R.curve.stab x.2, u ∉ S x.1 := likely_iff.2 <| tendsto_nhds_bot_mono' (likely_iff.1 h) fun p => by
  have c : IsClosed {x : L'.Place × Z | x.2 ∈ R.curve.stab x.1} := by
    simp only [GaussianFoundations.Curve.mem_stab, ← dist_eq_zero (x := val _ _), ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_dist_val₂ continuous_fst (R.curve.continuous_tr _).snd' continuous_const) continuous_const
  have := tsub_le_tsub_left (measure_periods_le R D p (s p)) 1
  rw [← prob_compl_eq_one_sub (by exact (isClosed_exists_mem (Γ := (R.curve.stab ·)) (s p) c).measurableSet.compl),
    ← prob_compl_eq_one_sub (by exact (isClosed_exists_mem (s p) (isClosed_periods N.act)).measurableSet.compl)] at this
  simpa [compl_ofPred, and_comm] using this

theorem matches_of_true {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) {q} (r : Restricts N M q) : Conductors.Matches ((Flow.snd GalQ).comp q.hom) R.curve := by
  refine ⟨arithmetic R, fun E _ _ => ?_⟩
  set γ := (Flow.snd GalQ).comp q.hom
  have o := E.fixingSubgroup_isOpen
  replace t := t _ (o.mem_nhds (one_mem _))
  have a := likely_stab R (S := fun p => Z.pos ⁻¹' {Real.log p} \ ⋃ σ ∈ {σ | IsFrobenius p σ}, {u | σ⁻¹ * γ u ∈ E.fixingSubgroup})
    (fun p => (Z.isCompact_preimage_pos isCompact_singleton).diff (isOpen_biUnion fun _ _ => o.preimage (by fun_prop)))
    (t.mono fun x ⟨σ, f, h⟩ u m k => k.2 (mem_biUnion f (h _ (r.period m) ((q.pos_hom u).trans k.1))))
  have b := likely_stab R (S := fun _ => Z.ker \ γ ⁻¹' E.fixingSubgroup) (fun _ => Z.isCompact_ker.diff (o.preimage γ.continuous)) <|
    (t.and N.exists_period).mono fun x ⟨⟨σ, _, h⟩, z, n, e⟩ u m k => k.2 <| by
      simpa [mul_assoc, γ] using mul_mem (inv_mem (h _ (r.period n) ((q.pos_hom z).trans e))) (h (q (z * u))
        (r.period fun ι _ B b => (N.act.val_mul m b z).trans (n ι B b)) (by rw [q.pos_hom, Z.pos_mul, e, Z.mem_ker.1 k.1, add_zero]))
  refine (eventually_prime (exists_of_likely ((likely_hasLength R).and (a.and b)))).mono fun p h prime => ?_
  obtain ⟨v, l, a, b⟩ := h prime
  obtain ⟨z, n, e⟩ := l.mem
  obtain ⟨σ, f, k⟩ := mem_iUnion₂.1 (not_and_not_right.1 (a z n) e)
  refine ⟨_, _, R.curve.place v, l, σ, f, fun u m e' => ?_⟩
  simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using
    E.fixingSubgroup.mul_mem k (not_and_not_right.1 (b _ (mul_mem (inv_mem n) m)) (by simp [e, e']))

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/GaloisCurves/Places.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory Sheaf Graphs Crossings

class AllCrossings : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : GaussianFoundations.Curve L Z} : c.Arithmetic → LocalCrossings c ∧ PrimeCrossings c

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z : Flow}

theorem steady_map (φ : Ext L L') (D : PrimeDivisors L' Nat.Primes) {p J P ε X Y} (s : Steady J P ε X Y) (n : 0 ≤ J) (one : ∫ v, J v = 1)
    (h : ∀ B : L.Sub (Unit ⊕ Unit), Bdl B → ∀ t ≥ (0 : ℝ), lenAt (t • D.div p) (.fst + .snd) (φ B) = lenMod (t • J) ((sheaf B).map (.fst + .snd))) :
    Steady (D.ord p) P ε (fun t => φ (X t)) fun t => φ (Y t) := by
  have e (t : ℝ) {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) : excMod (t • D.ord p) (φ X) (φ Y) = excMod (t • J) X Y := by
    obtain l | l := le_total t 0
    · simp [excMod, excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonpos_of_nonneg l (n _)), excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonpos_of_nonneg l (order_nonneg ..))]
    have d := smul_nonneg l (D.div_nonneg p)
    have x' := φ.bdl_iff.2 x
    have y' := φ.bdl_iff.2 y
    have := h _ (Bdl.prod x y) t l
    rw [Lax.map_prod, lenAt_eq_lenMod _ d (Bdl.prod x' y'), sheaf_prod x y, sheaf_prod x' y', ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at this
    rw [← excMod_congr (J' := t • D.ord p) (order_smul (D.div_nonneg p) l), excMod_eq (integrable_order _) (.of_forall (order_nonneg _)) x' y', this,
      excMod_eq ((integrable_of_integral_eq_one one).smul t) (.of_forall (fun v => mul_nonneg l (n v))) x y, integral_order d]
    simp [D.divisorDegree_div, integral_const_mul, one]
  refine ⟨by simpa only [Ext.bdl_iff] using s.bdl, by simp only [← Hom.map_sup, s.sup_eq, Lax.map_top], ?_, fun t => (e _ (s.bdl t).1 (s.bdl t).2).trans (s.crosses t),
    fun {t} a => by simpa [s.apart a] using e 1 (s.bdl t).2 (s.bdl 0).2⟩
  simpa only [← Hom.map_inf, φ.ht_eq (s.bdl 0).1, φ.ht_eq (s.bdl 0).2, φ.ht_eq (Bdl.inf (s.bdl 0).1 (s.bdl 0).2), Emb.rk_eq] using s.ht_lt

def Spread (Θ : Integers.Theta L) (D : PrimeDivisors L Nat.Primes) : Prop := ∀ p : Nat.Primes, ∀ ε > 0, ∃ X Y, Θ.field (X 0) ∧ Θ.field (Y 0) ∧
  (∀ u, Θ.cover.act u (X 0) = X (Flow.line.pos u) ∧ Θ.cover.act u (Y 0) = Y (Flow.line.pos u)) ∧ Steady (D.ord p) (Real.log p) ε X Y

theorem Spread.ord_eq [HasCopies L] {Θ : Integers.Theta L} {D} (s : Spread Θ D) {N : Cover Θ Z} (R : Realisation N L') [PrimeCrossings R.curve] (p) :
    (R.ext.weak.primes D).ord p =ᵐ[volume] R.curve.ord p := by
  refine R.curve.ord_eq (order_nonneg _) ((integral_order (PrimeDivisors.div_nonneg _ p)).trans (PrimeDivisors.divisorDegree_div ..)) fun ε e => ?_
  obtain ⟨X, Y, x, y, act, s⟩ := s p ε e
  have tr u {B : L.Sub Unit} (m : Θ.field B) : R.curve.tr u (R.ext B) = R.ext (Θ.cover.act (Z.toLine u) B) := by
    rw [R.tr_ext (N.le m), N.apply_eq Θ.cover.toAbove (u' := Z.toLine u) rfl m]
  exact ⟨fun t => R.ext (X t), fun t => R.ext (Y t), R.alg (N.le x), R.alg (N.le y), by simp [tr, x, y, act],
    steady_map R.ext _ s (order_nonneg _) ((integral_order (D.div_nonneg p)).trans (D.divisorDegree_div p)) fun B b t l => by
      rw [show (R.ext.weak.primes D).div p = R.ext.div (D.div p) from rfl, ← map_smul, Ext.lenAt_eq, lenAt_eq_lenMod _ (smul_nonneg l (D.div_nonneg p)) b]
      exact lenMod_congr (order_smul (D.div_nonneg p) l) _⟩

theorem exists_spread [AllCrossings] {L₀ : Lin} [World L₀] (Θ : Integers.Theta L₀) (s : (Neutral : Class L₀).HasSwaps) :
    ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (φ : Ext L₀ L) (D : _), Integers.Large L ∧ Saturated L ∧ Spread (Θ.map φ.weak) D := by
  classical
  obtain ⟨L₁, _, φ₁, -, _⟩ := GaussianFoundations.Large.exists_large Θ.primes s
  obtain ⟨L₂, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out (Θ.map φ₁.weak).cover
  have : PrimeCrossings R.base := (AllCrossings.out (arithmetic (toBase R))).2
  let J p v := if ∀ q ≠ p, R.base.ord q v = 0 then R.base.ord p v else 0
  have eq p : R.base.ord p =ᵐ[volume] J p := by
    filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 fun n : q ≠ p => R.base.ord_disjoint n] with v h using by grind
  have pos p : 0 ≤ J p := fun v => ite_nonneg (R.base.ord_nonneg p v) le_rfl
  have j p : Divisible (J p) := .congr (fun _ l => (R.base.regular_ord p l).imp fun _ h => h.2) (eq p)
  obtain ⟨L₃, _, φ₃, u, -, s, dis, h⟩ := exists_divisors L₂
  let D : PrimeDivisors L₃ Nat.Primes := ⟨fun p => u _ (j p), fun p => (h ..).1 (pos p),
    fun p => (h ..).2.1.trans ((integral_congr_ae (eq p)).symm.trans (R.base.integral_ord p)), fun {p q} n => dis _ _ _ _ (funext fun v => by
      have := R.base.ord_nonneg p v; have := R.base.ord_nonneg q v; simp only [Pi.inf_apply, Pi.zero_apply, J]; grind)⟩
  obtain ⟨L, _, φ₄, -, large, c⟩ := exists_large D (s R.swaps)
  let χ := φ₄.comp φ₃
  refine ⟨L, _, inferInstance, inferInstance, χ.comp (R.ext.comp φ₁), φ₄.weak.primes D, large, CopiesDivisors.saturated c large.swaps, fun p ε e => ?_⟩
  set Θ' := Θ.map (χ.comp (R.ext.comp φ₁)).weak
  have const {ι : Type} [Finite ι] {X : L₂.Sub ι} (n : R.base.C X) : Neutral (χ X) := χ.neutral_iff.2 (R.base.C.neutral n)
  let K : SubField L₂ := ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩
  have mem : K ≤ Θ'.field.preimage χ.toFieldEmbedding :=
    R.base.alg_le (SubField.closed _) (fun _ _ _ n => Θ'.constants_le (const n)) fun g z => SubField.perm_mem _ g (Θ'.mem _)
  have act u {X : L₂.Sub Unit} (a : R.base.Alg X) : Θ'.cover.act u (χ X) = χ (R.base.tr u X) :=
    R.base.alg_ext ((Θ'.cover.act u).comp (χ.toFieldEmbedding.toPartialFieldEmb K) mem).1 (χ.toFieldEmbedding.compPartialFieldEmb (F := K) ⟨R.base.tr u, fun _ _ _ => R.base.tr_perm ..⟩).1
      (fun X n => (Θ'.cover.act.const u (const n)).trans (congrArg (χ ·) (R.base.tr_const n).symm)) (fun g z => by
        change Θ'.cover.act u (χ _) = χ (R.base.tr u _)
        rw [R.base.tr_perm, R.base.tr_code, χ.map_perm, χ.map_perm]
        exact ((Θ'.cover.act u).map_perm g (Θ'.mem _)).trans (congrArg (perm g ·) (Θ'.cover.act_theta u _))) a
  obtain ⟨w, ψ, α, o, o', -, -, s⟩ := R.base.exists_steady p e
  have shift {ψ : ℝ → ℝ} (o : Rules.IsOpenProfile (ψ ∘ Flow.line.pos)) u :
      Θ'.cover.act u (χ (R.base.kernel w fun z => ψ (Flow.line.pos z - 0))) = χ (R.base.kernel w fun z => ψ (Flow.line.pos z - Flow.line.pos u)) := by
    simp only [sub_zero]
    exact (act u ((R.base.factor w).alg_K _)).trans (congrArg (χ ·) ((R.base.factor w).tr_K o.profile u))
  refine ⟨fun t => χ (R.base.kernel w fun z => ψ (Flow.line.pos z - t)), fun t => χ (R.base.kernel w fun z => α (Flow.line.pos z - t)),
    mem ((R.base.factor w).alg_K _), mem ((R.base.factor w).alg_K _), fun u => ⟨shift o u, shift o' u⟩,
    steady_map χ _ s (R.base.ord_nonneg p) (R.base.integral_ord p) fun B b t l => ?_⟩
  rw [show (φ₄.weak.primes D).div p = φ₄.div (D.div p) from rfl, ← map_smul]
  exact (φ₄.lenAt_eq _ _ (φ₃ B)).trans (((h ..).2.2.2 _ b t l).trans (lenMod_congr ((eq p).const_smul t).symm _))

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Motives/Recurrence/Translation.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
end GaussianFoundations.Motives.Recurrence
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Recurrence
open Lin.Sub Filter Topology MeasureTheory Galois Integers Integers.Symmetry
open GaussianFoundations.Flow (line)
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X : line → L.Sub ι} {Y : line → L.Sub κ} {A : ℝ → L.Sub Unit} {K : L.Sub ι}

theorem GaussianFoundations.Motives.Recurrence.smallFamily_comp_of_nonexpansive (h : SubspaceFamilyCondition X) (F : L.Sub ι → L.Sub κ) (d : ∀ X Y, dist (F X) (F Y) ≤ dist X Y) (b : ∀ X, Bdl X → Bdl (F X) ∧ ht (F X) ≤ ht X) :
    SubspaceFamilyCondition fun z => F (X z) := fun ε e => (h ε e).imp fun _ h z => have ⟨X, x, l, k⟩ := h z; ⟨F X, (b X x).1, (d ..).trans l, (b X x).2.trans k⟩

theorem GaussianFoundations.Motives.Recurrence.smallFamily_prod (h : SubspaceFamilyCondition X) (k : SubspaceFamilyCondition Y) : SubspaceFamilyCondition fun z => (X z).prod (Y z) := fun ε e => by
  obtain ⟨C, h⟩ := h _ (half_pos e); obtain ⟨C', k⟩ := k _ (half_pos e)
  refine ⟨C + C', fun z => ?_⟩
  obtain ⟨X, x, _, _⟩ := h z; obtain ⟨Y, y, _, _⟩ := k z
  exact ⟨X.prod Y, Bdl.prod x y, by rw [dist_prod]; linarith, by rw [Degrees.ht_prod x y]; linarith⟩

variable [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

def GaussianFoundations.Motives.Recurrence.global {ℓ : ℝ} (p : 0 < ℓ) : Classes D line where
  givenSet := .univ
  cls x := line.real (Real.log x.1)
  measurableSet := .univ
  measurable := (Measurable.of_discrete (f := fun p : Nat.Primes => line.real (Real.log p))).comp measurable_fst
  pos_cls _ := rfl
  length := ℓ
  heavy := (exists_between (ENNReal.ofReal_pos.2 p)).imp fun _ => .imp_right (PrimeWeights.tendsto_window D p.le).eventually_const_le

def GaussianFoundations.Motives.Recurrence.drift (X : line → L.Sub ι) (z : line) (q : ℝ × PrimePlace L) : ℝ := thickDist D q.2 q.1 (X z) (X (z * (line.real (Real.log q.2.1))⁻¹))

def GaussianFoundations.Motives.Recurrence.good (A : ℝ → L.Sub Unit) : Filter (ℝ × PrimePlace L) :=
  (⨆ ℓ, inMeasure ((𝓝[>] (0 : ℝ)).curry atTop) fun q => (window D ℓ q.2).map (Prod.mk q.1)) ⊓
    ⨅ z, (𝓝 0).comap (drift D (fun z => A (line.pos z)) z)

structure GaussianFoundations.Motives.Recurrence.Follows (A : ℝ → L.Sub Unit) (X : line → L.Sub ι) : Prop where
  uniformContinuous : UniformContinuous X
  cheap : SubspaceFamilyCondition X
  tendsto (z) : Tendsto (drift D X z) (good D A) (𝓝 0)

variable {D}

theorem GaussianFoundations.Motives.Recurrence.mem_thin {Q : Set (ℝ × PrimePlace L)} {ℓ} : Q ∈ inMeasure ((𝓝[>] (0 : ℝ)).curry atTop) (fun q => (window D ℓ q.2).map (Prod.mk q.1)) ↔
    ∀ c > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ P in atTop, window D ℓ P {x | (h, x) ∉ Q} < c := by
  simp only [inMeasure, mem_comk, (measurableEmbedding_prodMk_left _).map_apply, ENNReal.nhds_zero_basis.tendsto_right_iff]; rfl

theorem GaussianFoundations.Motives.Recurrence.eventually_good {Q : ℝ × PrimePlace L → Prop} (h : ∀ h > 0, ∀ᶠ x in most D, Q (h, x)) : ∀ᶠ q in good D A, Q q :=
  mem_inf_of_left (mem_iSup.2 fun ℓ => mem_thin.2 fun _ p => eventually_nhdsWithin_of_forall fun t o => (most_iff.2 (h t o) ℓ).eventually_lt_const p)

theorem GaussianFoundations.Motives.Recurrence.good_pos : ∀ᶠ q in good D A, 0 < q.1 * depth D q.2 := eventually_good fun _ p => (most_depth_pos D).mono fun _ => mul_pos p

theorem GaussianFoundations.Motives.Recurrent.follows (h : Recurrent D A) : GaussianFoundations.Motives.Recurrence.Follows D A fun z => A (line.pos z) :=
  ⟨h.uniformContinuous, h.cheap, fun z => tendsto_inf_right (tendsto_iInf' z tendsto_comap)⟩

theorem GaussianFoundations.Motives.Recurrent.exists_good (h : Recurrent D A) {Q : ℝ × PrimePlace L → Prop} (k : ∀ᶠ q in good D A, Q q) {ℓ : ℝ} (p : 0 < ℓ) :
    ∀ᶠ P in atTop, ∃ q, Q q ∧ Real.log q.2.1 ∈ Set.Ico P (P + ℓ) := by
  obtain ⟨s, m, t, n, k⟩ := eventually_inf.1 k
  obtain ⟨Ξ, U, u, rfl⟩ := ((mem_iInf_finite t).1 n).imp fun _ => mem_iInf_finset.1
  obtain ⟨ε, e, small⟩ := ((eventually_all_finset Ξ (l := 𝓝 (0 : ℝ))).2 fun z m =>
    have ⟨V, v, l⟩ := u z m; (eventually_closedBall_subset v).mono fun _ k => (Set.preimage_mono k).trans l).exists_gt
  obtain ⟨t, o, c, pos, heavy⟩ := h.recurs Ξ ε e ℓ p
  obtain ⟨t', m, l⟩ := ((mem_thin.1 (mem_iSup.1 m ℓ) c pos).and (Ioo_mem_nhdsGT o)).exists
  filter_upwards [heavy, m] with P heavy light
  by_contra! no
  refine light.not_ge (heavy.trans (measure_mono_ae ((ae_window D ℓ P).mono fun x w g a => no _ (k _ ⟨a, Set.mem_iInter₂.2 fun z m => ?_⟩) w.1)))
  exact small z m (mem_closedBall_zero_iff.2 ((Real.norm_of_nonneg (locDist_nonneg ..)).trans_le ((thickDist_mono x _ _ l.2.le).trans (g z m))))

theorem GaussianFoundations.Motives.Recurrence.follows_theta (Θ : Theta L) : Follows Θ.primes A fun z => Θ.A (line.pos z) := by
  have code {ℓ} (p : 0 < ℓ) := (global Θ.primes p).isCode_theta
  refine ⟨Θ.uniformContinuous, (code one_pos).cheap, fun z => Metric.tendsto_nhds.2 fun δ d => mem_inf_of_left (mem_iSup.2 fun ℓ => mem_thin.2 fun c pos => ?_)⟩
  obtain n | p := le_or_gt ℓ 0
  · have e P : primesIn ℓ P = ∅ := by ext; simp; intro; linarith
    simp [window_apply, e, pos]
  obtain ⟨ε, e, l, l'⟩ := ((eventually_lt_nhds d).and ((ENNReal.continuous_ofReal.tendsto' 0 0 (by simp)).eventually_lt_const pos)).exists_gt
  obtain ⟨t, o, k⟩ := (code p).crosses ε e
  filter_upwards [Ioo_mem_nhdsGT (mul_pos o (line.exp_pos z))] with h m
  refine (k z).mono fun P k => (k.trans' (measure_mono fun x n => ⟨trivial, ?_⟩)).trans_lt l'
  exact l.trans_le ((not_lt.1 n).trans (((dist_zero_right _).trans (Real.norm_of_nonneg (locDist_nonneg ..))).trans_le (thickDist_mono x _ _ m.2.le)))

namespace GaussianFoundations.Motives.Recurrence.Follows
end GaussianFoundations.Motives.Recurrence.Follows
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Recurrence GaussianFoundations.Motives.Recurrence.Follows
variable (h : Follows D A X)
include h

theorem GaussianFoundations.Motives.Recurrence.Follows.typical (k : Neutral K) (z) : Tendsto (fun q : ℝ × PrimePlace L => drift D X z q + (locLoss q.2.2 (q.1 * depth D q.2) (X z) K +
    locLoss q.2.2 (q.1 * depth D q.2) (X (z * (line.real (Real.log q.2.1))⁻¹)) K)) (good D A) (𝓝 0) := by
  refine add_zero (0 : ℝ) ▸ (h.tendsto z).add (tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (add_nonneg (locLoss_nonneg ..) (locLoss_nonneg ..)),
    fun ε e => eventually_good fun t p => ?_⟩)
  exact ((tendsto_loss D p (X z) k.1).add (tendsto_loss_low D h.1 h.2 p k (global D one_pos) z)).eventually_lt_const (by simpa)

theorem GaussianFoundations.Motives.Recurrence.Follows.op (F : L.Sub ι → L.Sub κ) (d : ∀ X Y, dist (F X) (F Y) ≤ dist X Y) (b : ∀ X, Bdl X → Bdl (F X) ∧ ht (F X) ≤ ht X) (k : Neutral K)
    (l : ∀ v X Y, ∀ a > 0, locDist v a (F X) (F Y) ≤ locDist v a X Y + (locLoss v a X K + locLoss v a Y K)) : Follows D A fun z => F (X z) :=
  ⟨(LipschitzWith.mk_one d).uniformContinuous.comp h.1, smallFamily_comp_of_nonexpansive h.2 F d b, fun z =>
    squeeze_zero' (.of_forall fun _ => locDist_nonneg ..) (good_pos.mono fun _ => l _ _ _ _) (h.typical k z)⟩

theorem GaussianFoundations.Motives.Recurrence.Follows.map (f : Mat ι κ) : Follows D A fun z => (X z).map f :=
  h.op _ (dist_map_le f) (fun _ x => ⟨Bdl.map x, ht_map_le f x⟩) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun v X Y _ p => locDist_map_le v X Y p f

theorem GaussianFoundations.Motives.Recurrence.Follows.comap (f : Mat κ ι) : Follows D A fun z => (X z).comap f :=
  h.op _ (dist_comap_le f) (fun _ x => ⟨Bdl.comap x, ht_comap_le f x⟩) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun v X Y _ p => locDist_comap_le v X Y p f

theorem GaussianFoundations.Motives.Recurrence.Follows.copy (g) : Follows D A fun z => perm g (X z) :=
  h.op (K := ⊤) (perm g ·) (by simp) (fun _ b => ⟨Invariant.bdl_perm g b, (Invariant.ht_perm g b).le⟩) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun _ _ _ _ _ => by simp [add_nonneg, locLoss_nonneg]

theorem GaussianFoundations.Motives.Recurrence.Follows.prod (k : Follows D A Y) : Follows D A fun z => (X z).prod (Y z) := by
  refine ⟨?_, smallFamily_prod h.2 k.2, fun z => add_zero (0 : ℝ) ▸ ((h.3 z).add (k.3 z)).congr fun _ => (locDist_prod ..).symm⟩
  have h := h.1; have k := k.1
  rw [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero] at *
  simpa [dist_prod] using h.add k

theorem GaussianFoundations.Motives.Recurrence.Follows.inf {Y : line → L.Sub ι} (k : Follows D A Y) : Follows D A fun z => X z ⊓ Y z := by convert (h.prod k).comap (.pair (1 : Mat ι ι) 1) using 2; apply Lin.Sub.ext; intro; simp

theorem GaussianFoundations.Motives.Recurrence.Follows.translate (u) : Follows D A fun z => X (u * z) :=
  ⟨h.1.comp (isometry_mul_left u).uniformContinuous, fun ε e => (h.2 ε e).elim fun C k => ⟨C * line.exp u, fun z => by simpa [mul_assoc] using k (u * z)⟩,
    fun z => (h.3 (u * z)).congr fun _ => by simp only [drift, mul_assoc]⟩

theorem GaussianFoundations.Motives.Recurrence.Follows.dist_eq (r : Recurrent D A) (k : Neutral K) (u) : dist (X u) K = dist (X 1) K := by
  suffices ∀ u, Tendsto (fun P => dist (X (line.real (-P))) K) atTop (𝓝 (dist (X u) K)) from tendsto_nhds_unique (this u) (this 1)
  refine fun u => Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, d, cont⟩ := Metric.uniformContinuous_iff.1 h.1 _ (half_pos e)
  filter_upwards [(tendsto_atTop_add_const_right _ (line.pos u) tendsto_id).eventually
    (r.exists_good (good_pos.and ((h.typical k u).eventually_lt_const (half_pos e))) d)] with P ⟨q, ⟨p, l⟩, m⟩
  have a := (abs_dist_sub_le q.2.2 _ _ K p).trans_lt l
  have b := (abs_dist_sub_le (α := L.Sub ι) _ _ K).trans_lt (@cont (line.real (-P)) (u * (line.real (Real.log q.2.1))⁻¹) (by simp [Flow.line.dist_eq]; grind))
  rw [Real.dist_eq]; clear * - a b; grind

end

theorem GaussianFoundations.Motives.Recurrence.Follows.pi {n : ℕ} {X : Fin n → line → L.Sub ι} (h : ∀ k, Follows D A (X k)) : Follows D A fun z => .pi (X · z) :=
  Families.pi (L := fun _ : line => L) ⟨Follows D A, ⟨uniformContinuous_const, fun _ e => ⟨0, fun _ => ⟨⊤, by simp [e.le]⟩⟩, fun _ =>
    squeeze_zero (fun _ => locDist_nonneg ..) (fun _ => (locDist_le ..).trans (dist_self _).le) tendsto_const_nhds⟩, (·.inf ·), (·.map _), (·.comap _)⟩ h

theorem GaussianFoundations.Motives.Recurrence.exists_above {Θ : Theta L} (r : Recurrent Θ.primes A) : ∃ F : Above Θ line, (∀ ξ, F.field (A ξ)) ∧ (∀ u ξ, F.act u (A ξ) = A (ξ + line.pos u)) ∧
    (∀ N : SubField L, Θ.field ≤ N → (∀ ξ, N (A ξ)) → F.field ≤ N) ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F.field X → SubspaceFamilyCondition (F.act · X) := by
  let B (z : line) := (A (line.pos z)).prod (Θ.A (line.pos z))
  have h : Follows Θ.primes A B := r.follows.prod (follows_theta Θ)
  obtain ⟨ρ, act⟩ := exists_acts h.1.continuous (.id _) fun u => mem_symmetries_iff.2 <| by
    rintro _ ⟨n, g, z, K, k, rfl⟩; exact (Follows.pi fun k => (h.translate (z k)).copy (g k)).dist_eq r k u
  have mem (f : Mat _ Unit) t := (fieldOf B).map (f := f) (fieldOf_self B (line.real t))
  have eq (f : Mat _ Unit) u t := ((ρ u).map_map f (fieldOf_self B (line.real t))).trans (congrArg _ (act ..))
  refine ⟨⟨_, ρ, fieldOf_le.2 ⟨constants_le_fieldOf _, by simpa [B] using mem .snd⟩, by simpa [B] using eq .snd⟩, by simpa [B] using mem .fst,
    by simpa [B] using eq .fst, fun N l a => fieldOf_le.2 ⟨Θ.constants_le.trans l, fun z => N.prod (a _) (l (Θ.mem _))⟩, fun ι _ X x ε e => ?_⟩
  let P := (fieldOf B).toClass.sep (fun X => Follows Θ.primes A (ρ · X)) (fun {κ} _ => by convert h.comap (0 : Mat κ _) using 2; apply Lin.Sub.ext; intro; simp)
    (fun X Y x y c c' => by simpa only [(ρ _).map_inf x y] using c.inf c') (fun f X x c => by simpa only [(ρ _).map_map f x] using c.map f)
    fun f X x c => by simpa only [(ρ _).map_comap f x] using c.comap f
  have le : fieldOf B ≤ .ofClass P fun g _ k => ⟨(fieldOf B).perm_mem g k.1, by simpa only [(ρ _).map_perm g k.1] using k.2.copy g⟩ :=
    fieldOf_le.2 ⟨fun _ _ K (k : Neutral K) => P.le_closure ⟨ρ.constants_le k, by
      simpa [k] using h.op (K := ⊤) (fun _ => K) (by simp) (fun _ b => ⟨k.1, k.2.trans_le (Degrees.ht_nonneg b)⟩) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
        fun _ _ _ _ _ => (locDist_le ..).trans (by simp [add_nonneg, locLoss_nonneg, locDist_nonneg])⟩,
      fun z => P.le_closure ⟨fieldOf_self B z, by simp only [act]; exact h.translate z⟩⟩
  obtain ⟨Y, ⟨y, k⟩, d⟩ := Class.closure_iff.1 (le x) _ (half_pos e)
  exact (k.cheap _ (half_pos e)).imp fun _ k z => (k z).imp fun V k => ⟨k.1, by
    linarith [dist_triangle_right V (ρ z X) (ρ z Y), (ρ z).dist_eq x y, k.2.1], k.2.2⟩

end
end
end

-- Motives/Recurrence/LowPointRecurrence.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Recurrence
end GaussianFoundations.Motives.Recurrence
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Recurrence
open Filter Topology MeasureTheory Places Sheaf Galois Integers Integers.Symmetry Integers.Interpolation Probe Metric
open GaussianFoundations.Flow (line)
variable {L L₁ L' : Lin} [World L] [World L₁] [World L'] [Sheaves L] [Places L] [Sheaves L'] [Places L'] {𝒰 : Ultrafilter ℕ}
  (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁) (φ : Ext L₁ L') {P : ℕ → ℝ} {ℓ h : ℝ} {V : L₁.Div} {D : PrimeDivisors L Nat.Primes}

theorem GaussianFoundations.Motives.Recurrence.sumRk_sup {X Y X' Y' : L.Sub Unit} {S : Set Site} (x : Bdl X ∧ On S X) (y : Bdl Y ∧ On S Y) (x' : Bdl X' ∧ On Sᶜ X') (y' : Bdl Y' ∧ On Sᶜ Y')
    (v a) : 1 - sumRk v a (X ⊔ X') (Y ⊔ Y') = (1 - sumRk v a X Y) * (1 - sumRk v a X' Y') := by
  have i {X Y : L.Sub Unit} (x : Bdl X ∧ On S X) (y : Bdl Y ∧ On Sᶜ Y) := apart_sheaf (On.indep_compl x.2 y.2)
  rw [sumRk_eq v a x.1 y.1, sumRk_eq v a x'.1 y'.1, sumRk_eq v a (Bdl.sup x.1 x'.1) (Bdl.sup y.1 y'.1), Cross.sheaf_sup_indep (On.indep_compl x.2 x'.2) x.1 x'.1,
    Cross.sheaf_sup_indep (On.indep_compl y.2 y'.2) y.1 y'.1, sup_sup_sup_comm, tail_sup (((i x x').sup_right (i x y')).sup_left ((i y x').sup_right (i y y')))]
  simp

theorem GaussianFoundations.Motives.Recurrence.integral_thickDist (p : 0 < h) (X Y : L.Sub Unit) (P) : Integrable (thickDist D · h X Y) (window D ℓ P) ∧
    ∫ x, thickDist D x h X Y ∂window D ℓ P = lenDist (h • windowDiv D ℓ P) X Y / h := by
  have i : Integrable (thickDist D · h X Y) (window D ℓ P) := .of_mem_Icc 0 (dist X Y)
    (measurable_locDist X Y measurable_snd (measurable_depth.const_mul h)).aemeasurable (.of_forall fun _ => ⟨locDist_nonneg .., locDist_le ..⟩)
  rw [← setIntegral_univ, integral_window .univ i]
  simp only [windowDiv, lenDist, Finset.smul_sum, smul_smul, map_sum, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one]
  rw [Reduction.mul_distAt_primes D fun q _ => (mul_pos p (weight_pos q)).le, Finset.sum_div]
  refine ⟨i, Finset.sum_congr rfl fun q _ => ?_⟩
  simp only [Set.preimage_univ, setIntegral_univ, thickDist, ← mul_assoc h, integral_locDist_mul X Y (D.div_nonneg q) (mul_pos p (weight_pos q)), D.divisorDegree_div]
  field_simp

theorem GaussianFoundations.Motives.Recurrence.frequently_near (p : 0 < h) (v0 : 0 ≤ V) (hV : ∀ n, Λ.term n V = windowDiv D ℓ (P n)) {X Y : ℕ → L.Sub Unit} {X' Y'} (x : Λ.To X X')
    (y : Λ.To Y Y') (b : ∀ n, Bdl (X n) ∧ Bdl (Y n)) {c s t : ℝ} (pos : 0 < c) (l : s < t) (l' : t ≤ 1)
    (heavy : ∀ᶠ n in 𝒰, c ≤ (window D ℓ (P n)).real {x | sumRk x.2 (h * depth D x) (X n) (Y n) ≤ s}) :
    ∃ᵐ v : L'.Place, order (φ.div V) v ≠ 0 ∧ rk (val v (φ X') ⊔ val v (φ Y')) < t := fun no => by
  simp only [not_and, not_lt] at no
  obtain ⟨S, cS, o, o'⟩ := Site.exists_large ((eventually_countable_forall.2 fun n => (eventually_on (X n)).and (eventually_on (Y n))).and
    ((eventually_on (φ X')).and (eventually_on (φ Y'))))
  have power (j : ℕ) : ∃ (A B : ℕ → L.Sub Unit) (A' B' : _), Λ.To A A' ∧ Λ.To B B' ∧ (∀ n, Bdl (A n) ∧ Bdl (B n)) ∧
      (∀ n v a, 1 - sumRk v a (A n) (B n) = (1 - sumRk v a (X n) (Y n)) ^ j) ∧
      ∀ v, 1 - rk (val v (φ A') ⊔ val v (φ B')) ≤ (1 - rk (val v (φ X') ⊔ val v (φ Y'))) ^ j := by
    induction j with
    | zero =>
      have t : Λ.To (fun _ => ⊥) (⊥ : L₁.Sub Unit) := by simpa using x.map (0 : Mat Unit Unit)
      exact ⟨_, _, _, _, t, t, by simp [sumRk_eq]⟩
    | succ j ih =>
      obtain ⟨A, B, A', B', a, a', k, e, le⟩ := ih
      obtain ⟨T, cT, u, u'⟩ := Site.exists_large ((eventually_countable_forall.2 fun n => (eventually_on (A n)).and (eventually_on (B n))).and
        ((eventually_on (φ A')).and (eventually_on (φ B'))))
      obtain ⟨g, d⟩ := Site.exists_disjoint cT cS
      replace k n := (k n).imp (Invariant.bdl_perm g) (Invariant.bdl_perm g)
      refine ⟨_, _, _, _, x.sup (Λ.to_perm g a), y.sup (Λ.to_perm g a'), fun n => ⟨Bdl.sup (b n).1 (k n).1, Bdl.sup (b n).2 (k n).2⟩, fun n v a => ?_, fun v => ?_⟩
      · rw [sumRk_sup ⟨(b n).1, (o n).1⟩ ⟨(b n).2, (o n).2⟩ ⟨(k n).1, On.compl (On.image (u n).1 g) d⟩ ⟨(k n).2, On.compl (On.image (u n).2 g) d⟩,
          sumRk_perm, e, pow_succ']
      have i := (On.indep ((On _).sup (on_val v o'.1) (on_val v o'.2)) (On.image ((On _).sup (on_val v u'.1) (on_val v u'.2)) g) d).rk_sup
      have := rk_mono (sup_le_sup ((val v).sup_le (φ X') (perm g (φ A'))) ((val v).sup_le (φ Y') (perm g (φ B'))))
      rw [val_perm, val_perm, sup_sup_sup_comm, ← (perm g).map_sup, i, Emb.rk_eq] at this
      simp only [Hom.map_sup, φ.map_perm, pow_succ']
      linarith [mul_le_mul_of_nonneg_left (le v) (sub_nonneg.2 (rk_le_one (val v (φ X') ⊔ val v (φ Y'))))]
  have s0 : 0 < 1 - s := by linarith
  obtain ⟨j, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sub_nonneg.2 l') s0.le) ((div_lt_one s0).2 (by linarith))).const_mul
    (ddeg V)).eventually_lt_const (by simpa : ddeg V * 0 < c)).exists
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos s0 j)] at small
  obtain ⟨A, B, A', B', a, a', -, e, le⟩ := power j
  have lower : 2 * (1 - s) ^ j * c ≤ ddeg V * (2 - (rk A' + rk B')) - lenDist (h • V) A' B' / h := by
    refine ge_of_tendsto (((Λ.tendsto_divisorDegree V).mul ((a.tendsto_rk.add a'.tendsto_rk).const_sub 2)).sub
      ((tendsto_lenDist Λ a a' (smul_nonneg p.le v0)).div_const h)) (heavy.mono fun n k => ?_)
    obtain ⟨i, eq⟩ := integral_thickDist (D := D) (ℓ := ℓ) p (A n) (B n) (P n)
    have total : (window D ℓ (P n)).real .univ = ddeg (windowDiv D ℓ (P n)) := by
      simp [Measure.real, window_apply, windowDiv, D.divisorDegree_div, ENNReal.toReal_sum, (weight_pos _).le]
    refine ((mul_le_mul_of_nonneg_left (k.trans (measureReal_mono fun x m => ?_)) (by positivity)).trans (mul_meas_ge_le_integral_of_nonneg
      (f := fun x => 2 - (rk (A n) + rk (B n)) - thickDist D x h (A n) (B n)) (.of_forall fun x => ?_) ((integrable_const _).sub i) _)).trans_eq ?_
    · have d : 0 ≤ h * depth D x := mul_nonneg p.le (mul_nonneg (weight_pos _).le (order_nonneg ..))
      have : locRk x.2 (h * depth D x) (A n) (B n) ≤ sumRk x.2 (h * depth D x) (A n) (B n) :=
        (intervalIntegral.integral_mono_on zero_le_one (integrable_sumRk ..) intervalIntegrable_const fun t m =>
          monotone_sumRk _ _ _ (mul_le_of_le_one_left d m.2)).trans (by simp)
      simp only [Set.mem_ofPred_eq, thickDist, locDist_eq] at m ⊢
      linarith [e n x.2 (h * depth D x), pow_le_pow_left₀ s0.le (sub_le_sub_left m 1) j]
    · simp only [Pi.zero_apply, thickDist, locDist_eq]; linarith [(locRk_le x.2 (h * depth D x) (A n) (B n)).trans (rk_le_one _)]
    · rw [integral_sub (integrable_const _) i]; simp [eq, total, hV]
  have w := φ.div_nonneg v0
  have upper : ddeg V * (2 - (rk A' + rk B') - 2 * (1 - t) ^ j) ≤ lenDist (h • V) A' B' / h := by
    convert integral_mono_ae ((integrable_order (φ.div V)).mul_const (2 - (rk A' + rk B') - 2 * (1 - t) ^ j))
      (integrable_locDist (φ A') (φ B') (integrable_order (φ.div V)) ((measurable_order (φ.div V)).const_mul h)) (no.mono fun v k => ?_) using 1
    · rw [integral_mul_const, integral_order w, φ.divisorDegree_div]
    · rw [integral_locDist_mul _ _ w p, ← map_smul, φ.distAt_eq, φ.divisorDegree_div]; simp [lenDist, mul_assoc, p.ne']
    by_cases z : order (φ.div V) v = 0
    · simp [z]
    refine mul_le_mul_of_nonneg_left ((le_locDist ..).trans' ?_) (order_nonneg ..)
    have := (le v).trans (pow_le_pow_left₀ (sub_nonneg.2 (rk_le_one _)) (sub_le_sub_left (k z) 1) j)
    simp only [rk_sup_eq_dist, Spec.rk_eq, φ.rk_eq] at this; linarith
  linarith

theorem GaussianFoundations.Motives.Recurrent.frequently_near {A : ℝ → L.Sub Unit} (r : Recurrent D A) {ξ ε : ℝ} (e : 0 < ε) (p : 0 < ℓ)
    (rank : ∀ t, rk (A t) = rk (A ξ)) (room : rk (A ξ) + 9 * ε ≤ 1) (cont : ∀ ⦃s t⦄, dist s t ≤ ℓ → dist (A s) (A t) ≤ ε) (far : Tendsto P 𝒰 atTop)
    (v0 : 0 ≤ V) (hV : ∀ n, Λ.term n V = windowDiv D ℓ (P n)) {X Y} (x : Λ.To (fun _ => A ξ) X) (y : Λ.To (fun n => A (ξ + -P n)) Y) :
    ∃ᵐ v : L'.Place, order (φ.div V) v ≠ 0 ∧ dist (val v (φ X)) (val v (φ Y)) ≤ 22 * ε := by
  obtain ⟨C, k⟩ := r.cheap ε e
  choose B b d l using k
  have lim {u : ℕ → ℝ} (h : ∀ᶠ n in 𝒰, u n ≤ ξ) := Λ.exists_lim (X := fun n => B (u n)) (.of_ht_le (C := |C| * Real.exp ξ) (h.mono fun n h =>
    ⟨b _, (div_one _).trans_le ((l _).trans (by gcongr; exact le_abs_self C))⟩))
  obtain ⟨X', x'⟩ := lim (.of_forall fun _ => le_rfl)
  obtain ⟨Y', y'⟩ := lim (u := fun n => ξ + -P n) (by simpa using far.eventually_ge_atTop 0)
  obtain ⟨h, o, c, pos, heavy⟩ := r.recurs {ξ} ε e ℓ p
  refine (Recurrence.frequently_near Λ φ (half_pos o) v0 hV x' y' (fun _ => ⟨b _, b _⟩) (s := rk (A ξ) + 8 * ε)
    (ENNReal.toReal_pos pos.ne' (ne_top_of_le_ne_top (measure_ne_top _ _) heavy.exists.choose_spec)) (by linarith) room
    ((far.eventually heavy).mono fun n k => ENNReal.toReal_mono (measure_ne_top _ _) (k.trans (measure_mono_ae ?_)))).mono fun v => .imp_right fun k => ?_
  · filter_upwards [ae_window D ℓ (P n)] with ω w g
    have h₁ : locDist ω.2 (h * depth D ω) _ _ ≤ ε := g ξ (by simp)
    have h₂ := locDist_le_add ω.2 (h * depth D ω) (A ξ) (A (ξ + -P n)) (A ξ) (A (ξ - Real.log ω.1))
    have h₃ := @cont (ξ + -P n) (ξ - Real.log ω.1) (by have := w.1; rw [Real.dist_eq]; clear * - this; grind)
    have part {s t : ℝ} (l : s ≤ t) := intervalIntegral.integral_mono_on l intervalIntegrable_const (integrable_sumRk ω.2 (h * depth D ω) (A ξ) (A (ξ + -P n)) s t)
      fun u m => monotone_sumRk ω.2 (A ξ) (A (ξ + -P n)) (mul_le_mul_of_nonneg_right m.1 (mul_pos o w.2).le)
    have h₄ := add_le_add (@part 0 2⁻¹ (by norm_num)) (@part 2⁻¹ 1 (by norm_num))
    rw [intervalIntegral.integral_add_adjacent_intervals (integrable_sumRk ..) (integrable_sumRk ..), ← locRk, ← mul_assoc 2⁻¹, inv_mul_eq_div] at h₄
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h₄
    rw [dist_self, locDist_eq] at h₂
    show sumRk _ _ _ _ ≤ _
    linarith [sumRk_le_add ω.2 (h / 2 * depth D ω) (B ξ) (B (ξ + -P n)) (A ξ) (A (ξ + -P n)), (excess_le_dist₂ ..).trans (d ξ), (excess_le_dist₂ ..).trans (d (ξ + -P n)),
      rank (ξ + -P n), (rk_mono le_sup_left).trans (le_sumRk ω.2 (0 * (h * depth D ω)) (A ξ) (A (ξ + -P n))), (val ω.2).rk_eq (A ξ)]
  have near {u : ℕ → ℝ} {X X'} (x : Λ.To (fun n => A (u n)) X) (x' : Λ.To (fun n => B (u n)) X') :
      rk (val v (φ X)) = rk (A ξ) ∧ exc (val v (φ X)) (val v (φ X')) ≤ ε :=
    ⟨by simpa [rank, eq_comm] using x.tendsto_rk, ((val v).excess_spec_le ..).trans ((excess_le_dist₂ ..).trans
      (by simpa [dist_comm] using le_of_tendsto' (x'.tendsto_dist x) fun _ => d _))⟩
  obtain ⟨_, _⟩ := near x x'; obtain ⟨_, _⟩ := near y y'
  linarith [rk_sup_eq_dist (val v (φ X)) (val v (φ Y)), rk_le_rk_add_excess (val v (φ X) ⊔ val v (φ Y)) (val v (φ X') ⊔ val v (φ Y')),
    excess_sup_sup (val v (φ X)) (val v (φ Y)) (val v (φ X')) (val v (φ Y'))]

variable {Θ : Theta L} (j : Ext L L₁) (diag : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (j X))
include diag

theorem GaussianFoundations.Motives.Recurrence.ae_pure_limit (F : Above Θ line) (p : 0 < ℓ) (far : Tendsto P 𝒰 atTop) (v0 : 0 ≤ V) (hV : ∀ n, Λ.term n V = windowDiv Θ.primes ℓ (P n))
    {ψ : PartialFieldEmb F.field L₁} (k : ∀ {B : L.Sub Unit}, F.field B → Λ.To (fun n => F.act (line.real (-P n)) B) (ψ B)) :
    ∀ᵐ v : L'.Place, order (φ.div V) v ≠ 0 → ∃ σ ∈ closedBall 1 ℓ, ∀ t, val v (φ (j (Θ.A t))) = val v (φ (ψ (F.act σ (Θ.A t)))) := by
  let q (B : L.Sub Unit) (v : L'.Place) (σ : line) := rk (val v (φ (j B)) ⊓ val v (φ (ψ (F.act σ B))))
  have eq {B} (m : F.field B) v σ : q B v σ = rk B - dist (val v (φ (j B))) (val v (φ (ψ (F.act σ B)))) / 2 := by simp [q, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, m]
  have le B v σ : q B v σ ≤ rk B := (rk_mono inf_le_left).trans (by simp)
  have cont {B} (m : F.field B) : Continuous ↿(q B) := ((continuous_const (y := rk B)).sub ((continuous_dist_val₂ (X := fun _ => φ (j B)) continuous_fst
    continuous_const ((φ.continuous.comp (ψ.continuous (fun σ => F.act.mem σ m) (F.act.continuous m))).comp continuous_snd)).div_const 2)).congr
      fun x => (eq m ..).symm
  have I := isCompact_closedBall (1 : line) ℓ
  have one {B} (b : Θ.field B) (pos : 0 < rk B) : ∀ᵐ v : L'.Place, order (φ.div V) v ≠ 0 → ∃ σ ∈ closedBall 1 ℓ, rk B ≤ q B v σ := by
    have m := F.le b
    have c := I.continuous_sSup (cont m)
    choose σ mem e max using fun v => I.exists_sSup_image_eq_and_ge ⟨1, by simp [p.le]⟩ ((cont m).uncurry_left (f := q B) v).continuousOn
    simp only [e] at c
    have abs v : |q B v (σ v)| ≤ 1 := (abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_one _)
    have i := (integrable_order (φ.div V)).mul_bdd c.aestronglyMeasurable (.of_forall abs)
    have deg : ddeg V = ℓ := tendsto_nhds_unique (Λ.tendsto_divisorDegree V) (((PrimeWeights.tendsto_sum p.le).comp far).congr (by simp [hV, windowDiv, Θ.primes.divisorDegree_div]))
    have mean : ℓ ≤ (∫ v, order (φ.div V) v * q B v (σ v)) / rk B := le_of_forall_lt_imp_le_of_dense fun a l => (le_div_iff₀' pos).2 <|
      mean_le ((global Θ.primes p).isCode_of_theta F b) (fun z => (F.act z).rk_eq m) pos
        (((ENNReal.tendsto_toReal (by simp)).comp (PrimeWeights.tendsto_window Θ.primes p.le)).eventually_const_le (by simpa [p.le])) Λ φ far
        (Y := fun σ => ψ (F.act σ B)) (X := j B) hV (by simpa [m] using diag B) (fun σ => by simpa [m] using k (F.act.mem σ m)) c.measurable abs
        fun v σ i => max v σ (by simpa [global, abs_of_pos p] using i)
    have up := Eventually.of_forall (f := ae volume) fun v => mul_le_mul_of_nonneg_left (le B v (σ v)) (order_nonneg (φ.div V) v)
    have i' := (integrable_order (φ.div V)).mul_const (rk B)
    filter_upwards [(integral_eq_iff_of_ae_le i i' up).1 ((integral_mono_ae i i' up).antisymm (by
      rwa [integral_mul_const, integral_order (φ.div_nonneg v0), φ.divisorDegree_div, deg, ← le_div_iff₀ pos]))] with v e n
    exact ⟨_, mem v, (mul_left_cancel₀ n e).ge⟩
  have prod (s : Finset ℚ) : ∃ B, Θ.field B ∧ 0 < rk B ∧ ∀ v σ, rk B ≤ q B v σ → ∀ t ∈ s, rk (Θ.A t) ≤ q (Θ.A t) v σ := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⊤, by simp⟩
    | cons t s _ ih =>
      obtain ⟨B, b, pos, h⟩ := ih
      simp only [Finset.forall_mem_cons]
      obtain z | z := le_or_gt (rk (Θ.A t)) 0
      · exact ⟨B, b, pos, fun v σ l => ⟨z.trans (rk_nonneg _), h v σ l⟩⟩
      obtain ⟨g, i⟩ := exists_indep (Θ.A t) B
      refine ⟨_, Θ.field.inf (Θ.mem t) (Θ.field.perm_mem g b), by simpa [i.rk_inf] using mul_pos z pos, fun v σ l => ?_⟩
      have e : q (Θ.A t ⊓ perm g B) v σ = q (Θ.A t) v σ * q B v σ :=
        rk_val_inf ((φ.comp j).toFieldEmbedding.toPartialFieldEmb _) ((φ.toFieldEmbedding.compPartialFieldEmb ψ).comp (F.act σ) fun _ _ _ => F.act.mem σ) v (F.le (Θ.mem t)) (F.le b) i
      rw [e, i.rk_inf, Emb.rk_eq] at l
      have n B : 0 ≤ q B v σ := rk_nonneg _
      exact ⟨by nlinarith [le B v σ, n (Θ.A t)], h v σ (by nlinarith [le (Θ.A t) v σ, n B])⟩
  choose B b pos prod using prod
  filter_upwards [ae_all_iff.2 fun s => one (b s) (pos s)] with v h n
  have m t := F.le (Θ.mem t)
  obtain ⟨σ, i, all⟩ := I.inter_iInter_nonempty (fun t : ℚ => {σ | rk (Θ.A t) ≤ q (Θ.A t) v σ})
    (fun t => isClosed_le continuous_const ((cont (m t)).uncurry_left v)) fun s => (h s n).imp fun σ e => ⟨e.1, Set.mem_iInter₂.2 (prod s v σ e.2)⟩
  have c := Θ.uniformContinuous.continuous
  have c' := ψ.continuous (fun t => F.act.mem σ (m t)) ((F.act σ).continuous m c)
  exact ⟨σ, i, fun t => Rat.denseRange_cast.induction_on t (isClosed_eq ((val v).continuous.comp (φ.continuous.comp (j.continuous.comp c))) ((val v).continuous.comp (φ.continuous.comp c'))) fun t =>
    dist_le_zero.1 (by linarith [eq (m t) v σ, (Set.mem_iInter.1 all t).out])⟩

theorem GaussianFoundations.Motives.Recurrence.frequently_limit (c : GaussianFoundations.Curve L' line) (theta : ∀ z, c.A z = φ (j (Θ.A (line.pos z))))
    (const : ∀ (ι : Type) [Finite ι] (X : L₁.Sub ι), Neutral X → c.C (φ X)) :
    ∃ᶠ y : c.Point in c.generic, ∃ P : ℕ → ℝ, Tendsto P 𝒰 atTop ∧ ∀ z, y (c.A z) = φ (Λ.lim fun n => Θ.A (line.pos z + -P n)) := by
  let F := Θ.cover.toAbove
  have code (ι : Type) [Finite ι] (B : L.Sub ι) (b : F.field B) := (global Θ.primes one_pos).isCode_of_theta F b
  have far {t : ℝ} (p : 0 < t) : Tendsto (fun n : ℕ => n * t) 𝒰 atTop := (tendsto_natCast_atTop_atTop.atTop_mul_const p).mono_left Λ.le_atTop
  choose ψ low lim using fun i : ℝ => exists_low Λ F code j φ @diag const (far i.exp_pos)
  let O i := givenSet F (φ.comp j) (φ.toFieldEmbedding.compPartialFieldEmb (ψ i))
  have disjoint : Pairwise (Function.onFun Disjoint O) := (pairwise_disjoint_on O).2 fun i k l => Set.disjoint_left.2 fun v h h' => by
    obtain ⟨σ, e, -⟩ := pure_of_given h
    obtain ⟨τ, e', -⟩ := pure_of_given h'
    obtain ⟨Y, n, y⟩ := Interpolation.exists_neutral Λ (code _ _ (F.le (Θ.mem (line.pos τ - line.pos σ)))).cheap (far (sub_pos.2 (Real.exp_lt_exp.2 l)))
    refine (c.gap_pos.trans_le (c.gap_le 1 (const _ _ n))).ne' ?_
    rw [theta, φ.dist_eq, ← dist_eq_zero.2 ((e 0).symm.trans (e' 0)),
      c.dist_val_const v ((low i).const (F.le (Θ.mem _))) ((low k).const (F.le (Θ.mem _)))]
    refine (tendsto_nhds_unique ((diag _).tendsto_dist y) (((lim i _).tendsto_dist (lim k _)).congr fun n => ?_)).trans (φ.dist_eq ..).symm
    rw [← (F.act (line.real (n * i.exp - line.pos σ))).dist_eq (F.le (Θ.mem _)) (F.le (Θ.mem _))]
    simp only [F.act_theta, line.pos_real, line.pos_one]; ring_nf
  refine c.frequently (p := fun Y => ∃ P : ℕ → ℝ, Tendsto P 𝒰 atTop ∧ ∀ z, Y z = φ (Λ.lim fun n => Θ.A (line.pos z + -P n))) fun D G hD cD cG => ?_
  have := cG.to_subtype
  have keeps n (g : Fin n → G) K (m : D K) : ∀ᶠ i in cocountable, ∀ z : Fin n → line, ∀ v ∈ O i,
      rk (val v (.pi fun k => perm (g k) (c.A (z k))) ⊓ val v K) = rk ((Lin.Sub.pi fun k => perm (g k) (c.A (z k))) ⊓ K) := by
    refine eventually_closed (.of_forall fun i => ?_) fun z =>
      eventually_rk_val (fun _ => isOpen_interior) disjoint (Bdl.pi fun k => Invariant.bdl_perm _ (c.bdl _)) (c.finiteHeight_of_const (hD m))
    simp only [Set.ofPred_forall]
    have cp : Continuous fun z : Fin n → line => Lin.Sub.pi fun k => perm (g k) (c.A (z k)) :=
      Lin.Sub.continuous_piSub.comp (continuous_pi fun k => (perm (g k)).continuous.comp (c.continuous.comp (continuous_apply k)))
    exact isClosed_biInter fun v _ => isClosed_eq
      (continuous_rk.comp (((val v).continuous.comp cp).inf continuous_const)) (continuous_rk.comp (cp.inf continuous_const))
  obtain ⟨i, generic⟩ := (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun g =>
    (eventually_countable_ball (cD (Fin n × Unit))).2 (keeps n g)).exists
  obtain ⟨v, m⟩ := (low i).nonempty
  obtain ⟨s, e, -⟩ := pure_of_given m
  have k t := (low i).const (F.le (Θ.mem t))
  refine ⟨fun z => φ.toFieldEmbedding.compPartialFieldEmb (ψ i) (Θ.A (line.pos (z * s))), ⟨fun z => k _, fun n g z K hg hK => ?_⟩, ⟨v, 1, fun z => by simpa [theta] using e _⟩,
    _, tendsto_atTop_add_const_right _ (-line.pos s) (far i.exp_pos), fun z => by simp [← (lim i _).lim_eq, add_assoc]⟩
  rw [← generic n (fun k => ⟨g k, hg k⟩) K hK z v m, ← (val v).rk_eq,
    val_inf v (c.C.neutral (c.C.pi fun _ => c.C.perm _ (k _))) (c.C.neutral (hD hK))]
  simp only [Lax.map_pi, val_perm, line.pos_mul, ← e, theta, Ext.comp_apply]

end
end
end

-- Motives/Assembly/EulerLFunctions.lean
section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Integers Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {ℓ r : ℕ} [Fact ℓ.Prime]

def Join.colour (Z : Flow) : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase

theorem Curve.colour_eq {D} (c : Curve (L := L) D Z) (x) : c.colour x = Join.colour Z (c.frob x) := rfl

open Polynomial in
theorem Join.det_ne_zero {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {n} (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (g)
    (p : Nat.Primes) {s : ℂ} (h : 0 < s.re) : (1 - (p.1 : ℂ) ^ (-s) • π g).det ≠ 0 := fun e => by
  have l : 1 < ‖(p.1 : ℂ) ^ s‖ := by rw [Complex.norm_natCast_cpow_of_pos p.2.pos]; exact Real.one_lt_rpow (mod_cast p.2.one_lt) h
  refine l.not_ge (Induction.norm_root π g _ ((mem_roots (Matrix.charpoly_monic _).ne_zero).2 ?_))
  have := Matrix.det_smul (1 - (p.1 : ℂ) ^ (-s) • π g) ((p.1 : ℂ) ^ s)
  rw [e, mul_zero, smul_sub, Complex.cpow_neg, smul_inv_smul₀ (norm_pos_iff.1 (one_pos.trans l))] at this
  simpa [Matrix.eval_charpoly, Matrix.smul_one_eq_diagonal] using this

namespace Curve.BelongsTo
variable [Integers.Large L] {N : Cover Θ Z} {c : Curve Θ.primes Z} [c.OneClass] (b : c.BelongsTo N) (lie : Z.Lie)
include b lie

theorem exists_classes : ∃ (n : ℕ) (g : ℕ → Z.ker), Statement.HasLFunctions n g ∧
    ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, IsConj (g p) (c.colour (p, v)) := by
  obtain ⟨L', _, _, _, φ, D, -, -, -, h⟩ := (fieldOfIntegers.2 L Θ).1.cover
  obtain ⟨A, θ, n, Fr, -, -, -, -, -, ⟨_, -, -, o⟩, t, h⟩ := h N lie
  refine ⟨n, _, h, ?_⟩
  filter_upwards [c.eventually_good, t.eventually_lt_const one_pos] with p good l
  obtain ⟨g, hg⟩ := OneClass.out p good
  have : ∃ᵐ v ∂placesOver Θ.primes p, ∃ u ∈ N.act.periods v, IsConj (Fr p) u := fun a =>
    l.ne ((measure_congr (ae_eq_univ.2 a)).trans measure_univ)
  obtain ⟨v, ⟨u, m, k⟩, e, j⟩ := (this.and_eventually ((b.periods p good).and hg)).exists
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (e.subset m)
  obtain rfl : i = 1 := by
    obtain ⟨x, e⟩ := isConj_iff.1 k
    have := congrArg Z.pos e
    simpa [o.pos, c.pos_frob, (log_prime_pos p).ne'] using this
  rw [zpow_one] at k
  exact hg.mono fun v h => (Join.colour Z).map_isConj ((k.trans j.symm).trans h)

theorem hasLFunctions : c.HasLFunctions := by
  classical
  obtain ⟨m, g, h, e⟩ := b.exists_classes lie
  obtain ⟨t, ht⟩ : ∃ t : Finset Nat.Primes, ∀ p ∉ t, (∀ᵐ v ∂placesOver Θ.primes p, IsConj (g p) (c.colour (p, v))) ∧ p ∈ c.good ∧ m ≤ p :=
    ⟨(eventually_cofinite.1 (e.and (c.eventually_good.and (eventually_primes_iff.2 ((eventually_ge_atTop m).mono fun _ h _ => h))))).toFinset,
      fun p h => not_not.1 fun k => h ((Finite.mem_toFinset _).2 k)⟩
  choose! z hz using OneClass.out (c := c)
  let g' (p : Nat.Primes) := if p ∈ t then Join.colour Z (z p) else g p
  refine ⟨g', fun p good => ?_, fun n π => ?_⟩
  · unfold g'; split
    exacts [(hz p good).mono fun _ => (Join.colour Z).map_isConj, (ht p ‹_›).1]
  obtain ⟨k, f, h⟩ : ∃ k f, Statement.IsLFunction (fun p => π (g p)) m k f := ⟨_, h n π⟩
  let a (U : Set Nat.Primes) (g : Nat.Primes → Z.ker) (s : ℂ) := U.mulIndicator fun p => (1 - (p.1 : ℂ) ^ (-s) • π (g p)).det⁻¹
  have ne (U g) {s : ℂ} (l : 0 < s.re) (p) : a U g s p ≠ 0 := by
    by_cases i : p ∈ U <;> simp [a, i, Join.det_ne_zero π _ p l]
  have d (U g p) : DifferentiableOn ℂ (a U g · p) {s | 0 < s.re} := by
    by_cases i : p ∈ U <;> simp only [a, i, mulIndicator_of_mem, not_false_eq_true, mulIndicator_of_notMem, differentiableOn_const]
    refine .inv (Differentiable.differentiableOn ?_) fun s => Join.det_ne_zero π _ p
    have : NeZero p.1 := ⟨p.2.ne_zero⟩
    simp only [Matrix.det_apply', Matrix.sub_apply, Matrix.smul_apply]; fun_prop
  have iff (U : Set Nat.Primes) (g : Nat.Primes → Z.ker) (s x : ℂ) :
      HasProd (fun p : U => (1 - (p.1.1 : ℂ) ^ (-s) • π (g p)).det⁻¹) x ↔ HasProd (a U g s) x := by
    rw [← hasProd_subtype_iff_mulIndicator, Function.comp_def]
  let U : Set Nat.Primes := {p | m ≤ p}
  refine ⟨k, fun s => f s * ((∏ p ∈ t, a c.good g' s p) / ∏ p ∈ t, a U (g ·) s p),
    h.holomorphic.mul (.div (.fun_finsetProd fun _ _ => d _ _ _) (.fun_finsetProd fun _ _ => d _ _ _) fun s l => Finset.prod_ne_zero_iff.2 fun p _ => ne _ _ l p),
    fun s l e => h.riemann s l (by simpa [Finset.prod_eq_zero_iff, ne _ _ l] using e), fun s l => ?_⟩
  have : HasProd (a U (g ·) s) (f s / (s - 1) ^ k) :=
    let j : U ≃ {p : ℕ // p.Prime ∧ m ≤ p} := ⟨fun p => ⟨p.1, p.1.2, p.2⟩, fun p => ⟨⟨p, p.2.1⟩, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    (iff ..).1 ((j.hasProd_iff.2 (h.hasProd s l)).congr_fun fun p => by rw [Function.comp, show (j p).1 = p.1.1 from rfl])
  rw [mul_div_right_comm]
  exact (iff ..).2 (this.congr_cofinite₀ (g := a c.good g' s) (fun p _ => ne _ _ (one_pos.trans l) p)
    fun p i => by simp [a, U, g', i, (ht p i).2])

theorem obeysRiemann {S : GaloisData ℓ r} : c.HasTraces S → S.ObeysRiemann := (b.hasLFunctions lie).obeysRiemann

end Curve.BelongsTo
end GaussianFoundations.Motives
end

-- Motives/Assembly/NumberFieldCurve.lean
section
namespace GaussianFoundations.Motives
open Filter MeasureTheory Integers Set NumberField
open Rules (IsOpenProfile comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {F : Frobenii Θ.primes} {M : Cover Θ Z}

theorem Join.isOpenProfile_constIndicatorProfile_of_pos {h a b : ℝ} {U : Set Z} (p : 0 < h) (o : IsOpen U) (s : U ⊆ Z.pos ⁻¹' Icc a b) : IsOpenProfile (constIndicatorProfile h U) where
  nonneg := indicator_nonneg fun _ _ => p.le
  lsc := o.lowerSemicontinuous_indicator p.le
  bdd := ⟨h, forall_mem_range.2 (indicator_le_self' fun _ _ => p.le)⟩
  compact := .intro (Z.isCompact_preimage_pos isCompact_Icc) fun _ n => indicator_of_notMem (fun m => n (s m)) _

theorem HasTower.numberFields (H : HasTower F M) : ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    ∃ (Z : Flow) (N : Cover Θ Z) (c : FullCurve Θ.primes Z) (e : Z.ker ≃* (E ≃ₐ[ℚ] E)), Z.Lie ∧ c.BelongsTo N ∧
      (∀ p : Nat.Primes, ¬(p.1 : ℤ) ∣ discr E → p ∈ c.good ∧ ∀ᵐ v ∂placesOver Θ.primes p,
        ∃ 𝔭 : Ideal (𝓞 E), 𝔭.IsPrime ∧ (p.1 : 𝓞 E) ∈ 𝔭 ∧ ∀ x : 𝓞 E, e (c.colour (p, v)) • x - x ^ p.1 ∈ 𝔭) ∧
      ∀ (g : Z.ker) (ξ : ℝ), ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
        let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g}
        c.energy ψ ≤ .ofReal (C * h * comass ψ * (genus E + Real.log ι⁻¹)) := by
  obtain ⟨T, H⟩ := H
  refine T.energy_strip.imp fun C hC E _ _ _ => ?_
  obtain ⟨K, ⟨i⟩⟩ : ∃ K : IntermediateField ℚ Qbar, Nonempty (E ≃ₐ[ℚ] K) := ⟨_, ⟨(IsAlgClosed.lift : E →ₐ[ℚ] Qbar).equivFieldRange⟩⟩
  have : NumberField K := .of_ringEquiv _ _ i.toRingEquiv
  have : IsGalois ℚ K := .of_algEquiv i
  have disc := discr_eq_discr_of_algEquiv E i
  obtain ⟨Y, q, c, lie, (e : ∀ z, c (q z) = GalQ.res K (T.galois z)), inj, real, good⟩ :=
    T.exists_finite_curve ⟨GalQ.res K, InfiniteGalois.restrictNormalHom_continuous K⟩
  obtain ⟨N, b, -⟩ := H Y q lie
  have phase z : c (Y.phase z) = c z := by rw [Y.phase_apply, map_mul, ← real, e, T.galois_real, map_one, one_mul]
  let j : Y.ker ≃* Gal(K/ℚ) := .ofBijective (c.toMonoidHom.comp Y.ker.subtype) ⟨fun x y h => Subtype.ext (inj x y (x.2.trans y.2.symm) h),
    (GalQ.res_surjective K).forall.2 fun σ => let ⟨z, a, b⟩ := T.exists_galois_eq σ 0; ⟨⟨q z, (q.pos_hom z).trans a⟩, b ▸ e z⟩⟩
  refine ⟨Y, N, T.curve q lie, j.trans i.symm.autCongr, lie, b, fun p n => ?_, fun g ξ h pos ι m => ?_⟩
  · have u := (inertia_le_iff_not_dvd K p.2).2 (disc ▸ n)
    refine ⟨good p (T.pos_inertia p) fun σ m => (GalQ.res_eq_one K).2 (u m), ?_⟩
    filter_upwards [F.isFrobenius p, T.galois_frob p] with v (f : IsFrobMod p _) g
    obtain ⟨P, _, m, h⟩ := f.res K u
    have : j ((T.curve q lie).colour (p, v)) = GalQ.res K (F (p, v)) := (phase _).trans (by rw [T.frob_curve, e, g])
    refine ⟨P.comap (RingOfIntegers.mapRingEquiv i.toRingEquiv), inferInstance, by simpa using m, fun x => ?_⟩
    rw [Ideal.mem_comap, map_sub, map_pow, MulEquiv.trans_apply, this]
    convert h (RingOfIntegers.mapRingEquiv i.toRingEquiv x) using 2
    exact RingOfIntegers.ext (i.apply_symm_apply _)
  intro ψ
  obtain ⟨σ, s⟩ := GalQ.res_surjective K (c g)
  have k z : Y.phase z = g ↔ c z = c g := ⟨fun h => by rw [← h, phase], fun h => inj _ _ ((Y.pos_phase z).trans g.2.symm) ((phase z).trans h)⟩
  have o : IsOpenProfile ψ := Join.isOpenProfile_constIndicatorProfile_of_pos pos (by
    simp only [k]; exact (isOpen_Ioo.preimage Y.continuous_pos).and ((isOpen_discrete {c g}).preimage c.continuous)) fun _ h => Ioo_subset_Icc_self h.1
  have x : ψ ∘ q = constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ σ⁻¹ * T.galois z ∈ K.fixingSubgroup} := by
    classical
    ext z; simp only [ψ, constIndicatorProfile, Function.comp, indicator, mem_ofPred, k, q.pos_hom, e, ← GalQ.res_eq_one, map_mul, map_inv, s, inv_mul_eq_one, eq_comm (a := c g)]
  rw [T.energy_curve q lie o, ← q.comass_comp o.lsc.measurable, x, show genus E = genus K by simp only [genus, rootDiscr_def, disc, i.toLinearEquiv.finrank_eq]]
  exact hC K σ ξ h pos ι m

end GaussianFoundations.Motives
end

-- Motives/NumberFields/Cover/Main.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Fields
open Filter Topology Places Integers Set
variable {Z : Flow} (f : Z →ₜ* Flow.prod GalQ) (pos : ∀ u, (Flow.prod GalQ).pos (f u) = Z.pos u)

include pos in
theorem map_real (t) : f (Z.real t) = (Flow.prod GalQ).real t := Flow.prod_ext (by simp [pos]) <| by
  simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => Flow.snd GalQ (f (Z.real t))) ((Flow.snd GalQ).continuous.comp (f.continuous.comp Z.continuous_real)) t 0

include pos in
theorem surjective_of_frobenius (h : ∀ U ∈ 𝓝 1, ∀ᶠ p : Nat.Primes in cofinite, ∃ σ u, IsFrobenius p σ ∧ σ⁻¹ * Flow.snd GalQ (f u) ∈ U) :
    Function.Surjective f := fun z => by
  let H := Z.ker.map ((Flow.snd GalQ).comp f).toMonoidHom
  suffices Flow.snd GalQ z ∈ H by
    obtain ⟨u, k, e⟩ := this
    exact ⟨Z.real (Flow.pos _ z) * u, Flow.prod_ext (by simpa [pos] using k) (by simpa [map_real f pos] using e)⟩
  have c : IsClosed (H : Set GalQ) := (Z.isCompact_ker.image (map_continuous ((Flow.snd GalQ).comp f))).isClosed
  by_contra n
  obtain ⟨U, s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (c.isOpen_compl.preimage (f := fun σ => Flow.snd GalQ z * σ⁻¹) (by fun_prop)) (by simpa)
  have o := U.isOpen.mem_nhds U.one_mem
  have top := eq_top_of_frobenius (H := H ⊔ U.toSubgroup) (mem_of_superset o fun _ => Subgroup.mem_sup_right) <|
    eventually_primes_iff.1 <| (h _ o).mono fun p ⟨σ, u, F, m⟩ => ⟨σ, by
      have k : Flow.snd GalQ (f u) ∈ H := ⟨_, Z.pos_phase u, by simp [Z.phase_apply, map_real f pos]⟩
      simpa using Subgroup.mul_mem_sup k (U.toSubgroup.inv_mem m), F⟩
  obtain ⟨a, k, b, m, e⟩ := Subgroup.mem_sup_of_normal_right.1 (top.ge (Subgroup.mem_top (Flow.snd GalQ z)))
  exact s m (by simpa [← e])

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L]

theorem exists_cover (Θ : Integers.Theta L) (S : Splitting L) (e : ∀ p, S.div p = Θ.primes.div p)
    (codes : ∀ n, ∀ g ≠ 1, ∃ A, IsFieldCode (S.part n) A ∧ A 0 g ≠ A 0 1) : ∃ N : Cover Θ (.prod GalQ), TrueFrobenius N := by
  obtain ⟨D, T, h₁, h₂, h₃, h₄⟩ := Θ
  obtain rfl : S.toPrimeDivisors = D := (PrimeDivisors.mk.injEq ..).mpr (funext e)
  set Θ : Integers.Theta L := ⟨_, T, h₁, h₂, h₃, h₄⟩
  obtain ⟨θ, s⟩ := S.exists_selects
  choose A a ne using fun j : Σ n, {g : Gal(layer n/ℚ) // g ≠ 1} => codes j.1 _ j.2.2
  obtain ⟨Z, N, f, pos, near⟩ := exists_hom (Θ := Θ) s.full (fun j => s.isCode (a j)) (fun g p h => Flow.prod_ext p <| AlgEquiv.ext fun x => by
    obtain ⟨n, m⟩ := exists_mem_layer x
    exact (GalQ.res_eq_one (layer n)).1 (by_contra fun k => ne ⟨n, _, k⟩ (by simpa [Splitting.inflate, p] using h ⟨n, _, k⟩)) ⟨x, m⟩)
    fun j => (s.sharp (a j)).tendsto
  replace near {U} (h : U ∈ 𝓝 1) := near _ ((map_continuous (Flow.snd GalQ)).tendsto' 1 1 (map_one _) h)
  have onto := surjective_of_frobenius f pos fun U h => (exists_of_likely (N.exists_period.and (near h))).mono
    fun p ⟨v, ⟨u, m, l⟩, k⟩ => ⟨_, u, s.isFrobenius (p, v), by simpa using k u m l⟩
  obtain ⟨M, field, act⟩ := N.exists_quotient ⟨f, onto, pos, map_real f pos⟩
  obtain ⟨X, m, -, inj⟩ := M.exists_primitive
  refine ⟨M, fun U h => ?_⟩
  obtain ⟨V, v, mul⟩ := exists_nhds_one_split h
  obtain ⟨u, per⟩ := Filter.skolem.1 N.exists_period
  filter_upwards [per, near v, M.asymptotic m inj le_rfl (θ := fun x => f (u x)) (tendsto_const_nhds.congr' (per.mono fun x h => by
    have e : M.act (f (u x)⁻¹) X = _ := act (u x)⁻¹ m
    rw [map_inv] at e
    simp [e, (field.1 m).1, ← N.act.val_mul h.1 (field.1 m).1 (u x)⁻¹])) ((map_continuous (Flow.snd GalQ)).tendsto' 1 1 (map_one _) v)] with x p k l
  exact ⟨_, s.isFrobenius x, fun w a b => by simpa [mul_assoc] using mul _ (k _ p.1 p.2) _ (l w a (by rw [pos, p.2, b]))⟩

end GaussianFoundations.Motives.Fields
end
end

-- Motives/Recurrence/Main.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Galois Integers Integers.Interpolation Metric Recurrence
open GaussianFoundations.Flow (line)
variable {L M : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [Tensor M] [Complete M] {Θ : Theta L} {A : ℝ → L.Sub Unit} {ξ : ℝ}

theorem Recurrence.isGaloisExt_of_le {K F N : SubField M} (h : IsGaloisExt K N) (rich : K.Rich) (l : K ≤ F) (l' : F ≤ N) : IsGaloisExt F N := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  let H : Subgroup G := E.action.fixing (F.preimage N.incl)
  have mem {g} : g ∈ H ↔ ∀ (ι : Type) [Finite ι] (X : M.Sub ι), F X → E g X = X :=
    ⟨fun h _ _ X m => by obtain ⟨X, rfl⟩ := N.exists_incl (l' m); rw [← E.incl_action, h m],
      fun h _ _ X m => N.incl.eq_iff.1 ((E.incl_action ..).trans (h _ _ m))⟩
  have e : fixedBy E H = F := SubField.ext fun _ _ X => (fixedBy_apply ..).trans
    ⟨fun h => ((Theory.out M).facts E rich).intermediate l l' h.1 fun g k => h.2 g (mem.2 k), fun m => ⟨l' m, fun _ h => mem.1 h _ _ m⟩⟩
  exact ⟨H, _, _, inferInstance, isCompact_iff_compactSpace.1 (E.action.isClosed_fixing _).isCompact, inferInstance, ⟨e ▸ subExt E H⟩⟩

namespace Recurrent
variable (r : Recurrent Θ.primes A)
include r

theorem interpolates (F : Above Θ line) (mem : ∀ ξ, F.field (A ξ)) (act : ∀ u ξ, F.act u (A ξ) = A (ξ + line.pos u))
    (cheap : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F.field X → SubspaceFamilyCondition (F.act · X)) (i : SitedFieldEmbedding M L) (le : Θ.field ≤ i.range) (le' : i.range ≤ F.field)
    {B : M.Sub Unit} (e : i B = A ξ) (lt : rk (A ξ) < 1) :
    Interpolates (Θ.field.preimage i) B 1 1 ∧ ∀ η > 0, ∃ π > 0, Interpolates (Θ.field.preimage i) B η π := by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨j, keeps, -, diag⟩ := Λ.exists_ext
  obtain ⟨L', _, _, _, φ, c, keeps', swaps, theta, const⟩ := ThetaIsCurve.out (Θ.map j.weak) (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨reg, _, _, _⟩ := CurveGraphs.out c
  have above : c.Alg ≤ (φ.comp j).above Θ.field.toClass := c.alg_le (Ext.closed_above _ Θ.field.closed)
    (fun _ _ _ h => Ext.neutral_le_above _ Θ.constants_le (c.C.neutral h)) fun g z => by
      simpa [theta, Theta.map, j.map_perm, φ.map_perm] using (φ.comp j).above_self (Θ.field.perm_mem g (Θ.mem (line.pos z)))
  rw [i.range_le] at le'
  let Shares (y : c.Point) (ψ : PartialFieldEmb F.field L₁) (η π : ℝ) := ∃ χ Ω, IsProfile χ ∧ 0 < ∫ σ, χ σ ∧ MeasurableSet Ω ∧
    π * ∫ σ, χ σ ≤ ∫ v in Ω, y.graph χ v ∧ ∀ v ∈ Ω, ∀ σ, y.Pure v σ → dist (val v (φ (j (A ξ)))) (val v (φ (ψ (F.act σ (A ξ))))) ≤ η
  let Low (y : c.Point) (ψ : PartialFieldEmb F.field L₁) := (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F.field X → c.C (φ (ψ X))) ∧
    ∀ v σ, y.Pure v σ → ∀ D : L.Sub Unit, Θ.field D → val v (φ (j D)) = val v (φ (ψ (F.act σ D)))
  have key {η π} (p : 0 < π) (h : ∃ᶠ y in c.generic, ∃ ψ, Low y ψ ∧ Shares y ψ η π) : Interpolates (Θ.field.preimage i) B η π := by
    intro X E a τ m t0 bound H
    obtain n | pos := le_or_gt a 0
    · have := bound ⊥ (Class.bot _); simp at this; nlinarith [rk_nonneg E]
    refine interpolate_mean (c := c) (X := φ (j (i X))) (h.mono fun y ⟨ψ, ⟨k, same⟩, χ, Ω, p, mass, meas, share, near⟩ => ?_) pos t0 fun U u => ?_
    · refine ⟨χ, Ω, p, mass, meas, share, fun σ => φ (ψ (F.act σ (i E))), φ.continuous.comp (ψ.continuous (fun σ => F.act.mem σ (le' E)) (F.act.continuous (le' E))),
        fun σ => ⟨k (F.act.mem σ (le' E)), by simp [le' E]⟩, fun v m σ u => ?_⟩
      let τ := (φ.toFieldEmbedding.compPartialFieldEmb ψ).comp (F.act σ) fun _ _ _ => F.act.mem σ
      let w : PartialRankEmbedding (Neutral (L := L')) (Fib v) := ⟨⟨fun X => val v X, val_inf v, fun f _ => val_map v f, fun f _ => val_comap v f⟩, fun _ => (val v).rk_eq _⟩
      rw [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq]
      exact sub_le_sub_left (H (Fib v) ⟨⟨(val v).toLax.comp (φ.toLax.comp (j.toLax.comp i.toLax)), by simp⟩, by simp [φ.map_perm, j.map_perm, val_perm]⟩
        ⟨(w.comp τ.toPartialRankEmbedding fun _ _ _ m => c.C.neutral (k (F.act.mem σ m))).compEmb i.toEmb le', fun g X => by simp [w, τ.map_perm g (le' X), val_perm]⟩
        (fun D => same v σ u (i D)) (by simpa [w, τ, e] using near v m σ u)) _
    obtain ⟨V, v, eq, l, -⟩ := (φ.comp j).exists_near (keeps'.comp keeps) swaps (above (reg u)) (i X)
    obtain ⟨V, -, rfl⟩ := le v
    simp only [excess_eq_rank_sub_rank_inf₂, Ext.comp_apply, Emb.rk_eq, ← Hom.map_inf] at eq l
    have := bound V v; rw [inf_comm] at this ⊢; rw [← eq]; linarith
  have low : ∃ᶠ y in c.generic, ∃ ψ, Low y ψ ∧ Shares y ψ 1 1 ∧ ∀ η > 0, ∀ᶠ π in 𝓝[>] 0, Shares y ψ η π := by
    refine ((frequently_limit Λ φ j @diag c theta const).and_eventually c.fine).mono fun y ⟨⟨P, far, point⟩, f⟩ => ?_
    obtain ⟨ψ, k⟩ := exists_emb Λ F.act cheap far
    have lim t : ψ (Θ.A t) = Λ.lim fun n => Θ.A (t + -P n) := by simpa [F.act_theta] using (k (F.le (Θ.mem t))).2.lim_eq.symm
    have pure v σ : y.Pure v σ ↔ ∀ t, val v (φ (j (Θ.A t))) = val v (φ (ψ (F.act σ (Θ.A t)))) :=
      Iff.trans (forall_congr' fun z => by rw [point, theta, F.act_theta, lim]; rfl) (Function.RightInverse.surjective line.pos_real).forall.symm
    have p {ℓ : ℝ} := IsProfile.const (isOpen_ball (x := (1 : line)) (ε := ℓ)).measurableSet isBounded_ball zero_le_one
    have mass {ℓ : ℝ} (l : 0 < ℓ) : 0 < ∫ σ : line, (ball 1 ℓ).indicator (fun _ => (1 : ℝ)) σ := by
      rw [integral_indicator_const _ measurableSet_ball]; exact smul_pos (ENNReal.toReal_pos (measure_ball_pos _ _ l).ne' measure_ball_ne_top) one_pos
    refine ⟨ψ, ⟨fun m => const _ _ (k m).1, fun v σ u D d => ?_⟩, ⟨_, .univ, p, mass one_pos, .univ,
      by rw [one_mul, setIntegral_univ, f.integral_graph p.2.1], fun _ _ _ _ => (Galois.dist_le_card ..).trans (by simp)⟩, fun η o => ?_⟩
    · obtain ⟨ψ', low, t⟩ := exists_low Λ Θ.cover.toAbove (fun _ _ _ => (global Θ.primes one_pos).isCode_of_theta _) j φ @diag const far
      have gen s : φ (ψ' (Θ.cover.act σ (Θ.A s))) = φ (ψ (F.act σ (Θ.A s))) := by rw [F.act_theta, Θ.cover.act_theta, lim, (t _).lim_eq]
      refine (low.val_eq (fun s => ((pure v σ).1 u s).trans (congrArg _ (gen s).symm)) d).trans (congrArg (val v ·) ?_)
      refine fieldOf_ext ((φ.toFieldEmbedding.compPartialFieldEmb ψ').comp (Θ.cover.act σ) fun _ _ _ => Θ.cover.act.mem σ) ((φ.toFieldEmbedding.compPartialFieldEmb ψ).comp (F.act σ) fun _ _ _ => F.act.mem σ)
        le_rfl F.le (fun {_ _ X} n => ?_) gen d
      rw [PartialFieldEmb.comp_apply, Acts.const _ _ n, low.fix n]
      simpa [n] using (diag X).unique (by simpa [n] using (k (F.act.constants_le n)).2)
    obtain ⟨ε, e, small, room⟩ := ((eventually_le_nhds (show 0 < η / 24 by positivity)).and (eventually_le_nhds (show 0 < (1 - rk (A ξ)) / 9 by linarith))).exists_gt
    obtain ⟨ℓ, l, cont⟩ := Metric.uniformContinuous_iff_le.1 r.uniformContinuous ε e
    obtain ⟨V, v0, hV⟩ := exists_div_le Λ (D := Θ.primes) (ℓ := ℓ) (P := P) (fun _ => sum_primes_nonneg _ _) fun _ => le_rfl
    let Ω := {v : L'.Place | dist (val v (φ (j (A ξ)))) (val v (φ (ψ (A ξ)))) ≤ 22 * ε} ∩ y.offset ⁻¹' closedBall 1 ℓ
    have pos : 0 < ∫ v in Ω, y.graph ((ball 1 (ℓ + 1)).indicator fun _ => 1) v := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (y.graph_nonneg p)) (f.integrable_graph p.2).integrableOn, pos_iff_ne_zero, ← frequently_ae_mem_iff]
      refine (r.frequently_near Λ φ e l (fun t => by simpa [act] using (F.act (line.real (t - ξ))).rk_eq (mem ξ)) (by linarith) cont far v0 hV (diag _)
        (Y := ψ (A ξ)) (by simpa [act] using (k (mem ξ)).2)).mp ?_
      filter_upwards [ae_pure_limit Λ φ j @diag F l far v0 hV fun m => (k m).2, f.ae_unit_pos] with v h unit ⟨n, near⟩
      obtain ⟨σ, m, u⟩ := h n
      rw [← pure] at u; rw [← u.offset_eq] at m
      exact ⟨mul_ne_zero (unit ⟨σ, trivial, u⟩).ne' (by simpa using closedBall_subset_ball (lt_add_one ℓ) m), near, m⟩
    replace mass := mass (add_pos l one_pos)
    filter_upwards [Ioo_mem_nhdsGT (div_pos pos mass)] with π h
    refine ⟨_, Ω, p, mass, (measurableSet_le (continuous_dist_val ..).measurable measurable_const).inter (y.measurable_offset measurableSet_closedBall),
      ((lt_div_iff₀ mass).1 h.2).le, fun v m σ u => ((dist_triangle _ _ _).trans (add_le_add m.1.out (((val v).dist_le ..).trans (c := ε) ?_))).trans
        (show 22 * ε + ε ≤ η by linarith)⟩
    rw [act, φ.dist_eq, ψ.dist_eq (mem _) (mem _)]
    exact cont (by simpa [u.offset_eq, Flow.line.dist_eq] using m.2)
  refine ⟨key one_pos (low.mono fun _ ⟨ψ, l, s, _⟩ => ⟨ψ, l, s⟩), fun η o => ?_⟩
  obtain ⟨π, p, h⟩ := exists_frequently (p := fun y π => ∃ ψ, Low y ψ ∧ Shares y ψ η π) (low.mono fun _ ⟨ψ, l, _, s⟩ => (s η o).mono fun _ s => ⟨ψ, l, s⟩)
  exact ⟨π, p, key p h⟩

theorem mem_closure {Ω : SubField L} (cl : IsClosure Θ.field Ω) (ξ) : Ω (A ξ) := by
  obtain z | pos := (rk_nonneg (A ξ)).eq_or_lt'
  · exact rk_eq_zero.1 z ▸ Ω.bot
  obtain z | lt := (rk_le_one (A ξ)).eq_or_lt
  · exact (rk_eq_card (X := A ξ)).1 (by simpa) ▸ Ω.top
  obtain ⟨F, mem, act, -, cheap⟩ := exists_above r
  obtain ⟨M, _, _, i, B, e, range, gen⟩ := Recurrence.exists_adjoin Θ.field (A ξ)
  have le : Θ.field ≤ i.range := range ▸ le_sup_left
  have im : (Θ.field.preimage i).image i = Θ.field := ((SubField.gc _).l_u_le _).antisymm fun _ _ _ k => by obtain ⟨U, -, rfl⟩ := le k; exact ⟨U, k, rfl⟩
  have rich : (Θ.field.preimage i).Rich := .of_image i (im.symm ▸ rich Θ.constants_le)
  obtain ⟨sep, near⟩ := r.interpolates F mem act cheap i le (range ▸ sup_le F.le (SubField.single_le.2 (mem ξ))) e lt
  obtain ⟨Ω₁, _, _, σ, N, gal, sub⟩ := exists_galois rich gen (by rwa [← i.rk_eq, e]) sep near
  obtain ⟨inv, back⟩ := σ.exists_inverse
  obtain ⟨Ω₂, _, _, j, τ, ext⟩ := (isGaloisExt_of_le gal (rich.image σ) ((SubField.gc σ).monotone_l le_top) sub).extend
    ((SubField.Rich.of_image i (Integers.rich (Θ.constants_le.trans le))).image σ) (i.compPartialFieldEmb inv)
  have same {ι : Type} [Finite ι] (X : M.Sub ι) : τ (σ X) = j (i X) := (ext (σ.range_self X)).trans (congrArg (j <| i ·) (back X))
  have eq : (τ.restrict gal.le).range = ((Θ.field.preimage i).image i).image j := by apply SubField.ext; intro _ _ _; simp [PartialFieldEmb.range_apply, same]
  simpa [e] using cl.2 _ j τ.range (im ▸ eq ▸ gal.map τ) ⟨_, sub (σ.range_self B), same B⟩

theorem liesAlong {Z : Flow} (N : Cover Θ Z) (m : ∀ ξ, N.field (A ξ)) : LiesAlong N.act A := by
  obtain ⟨F, mem, act, least, -⟩ := exists_above r
  have le := least _ N.le m
  let S : Subgroup Z := ⟨⟨⟨{u | ∀ ξ, N.act u (A ξ) = A (ξ + Z.pos u)}, fun a b ξ => by rw [N.act.mul_apply _ _ (m ξ), a, b, Z.pos_mul, add_assoc]⟩, by simp [m]⟩,
    fun {u} a ξ => by simpa [m] using congrArg (N.act u⁻¹ ·) (a (ξ + Z.pos u⁻¹)).symm⟩
  obtain ⟨Z', i, -, pos, range⟩ := Symmetry.exists_subflow S (by
      show IsClosed {u | ∀ ξ, _}; rw [Set.ofPred_forall]
      exact isClosed_iInter fun ξ => isClosed_eq (N.act.continuous (m ξ)) (r.uniformContinuous.continuous.comp (continuous_const.add Z.continuous_pos))) fun t => by
    obtain ⟨Ω, _, _, j, τ, ext⟩ := (isGaloisExt_of_le N.isGaloisExt (rich Θ.constants_le) F.le le).extend (rich F.act.constants_le) (F.act (line.real t))
    obtain ⟨g, k⟩ := N.galExt.conjugate (j.compPartialFieldEmb (N.act (Z.real t))) τ fun _ _ Y y =>
      (ext (F.le y)).trans (congrArg (j ·) (F.apply_eq N.toAbove (by simp) y))
    refine ⟨g * Z.real t, fun ξ => ?_, by simp [Z.mem_ker.1 g.2]⟩
    simpa [act, m] using (k (m ξ)).symm.trans (ext (mem ξ))
  exact ⟨m 0, fun t => i (Z'.real t), i.continuous.comp Z'.continuous_real, by simp [Z'.real_add], fun ξ =>
    ⟨by simp [pos], by simpa [pos] using (range.le ⟨Z'.real ξ, rfl⟩ 0).symm⟩⟩

theorem exists_tower {F : Frobenii Θ.primes} {Ω : SubField L} (cl : IsClosure Θ.field Ω)
    (h : ∀ X : ℕ → L.Sub Unit, (∀ n, Ω (X n)) → ∃ (Z : Flow) (N : Cover Θ Z), Nonempty (Tower F N.act) ∧ ∀ n, N.field (X n)) :
    ∃ (Z : Flow) (N : Cover Θ Z), Nonempty (Tower F N.act) ∧ LiesAlong N.act A := by
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq ℝ
  obtain ⟨Z, N, T, m⟩ := h _ fun n => r.mem_closure cl (u n)
  exact ⟨Z, N, T, r.liesAlong N fun ξ => dense.induction_on ξ ((N.field.closed _).preimage r.uniformContinuous.continuous) m⟩

end Recurrent
end GaussianFoundations.Motives
end
end

-- Motives/Readings/Values/Approximation.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function GaussianFoundations.Flag Filter Topology
variable {L : Lin} [World L] {κ : ℝ}

def Bits.lists (B : Bits L) (pos : 0 < κ) (rate : Tendsto (fun n => B.var n / n) atTop (𝓝 κ)) : Lists L Site Bool where
  gate := B.gate
  value T := (√κ)⁻¹ • B.value T
  same h := by rw [aut_smul, B.gate_smul_value_of_eqOn_iff h]
  near ε p := by
    obtain ⟨C, h⟩ : BddAbove (range fun n => |B.var n / κ - n| - ε ^ 2 / 2 * n) := IsBoundedUnder.bddAbove_range <| isBoundedUnder_of_eventually_le (a := 0) <| by
      filter_upwards [Metric.tendsto_nhds.1 (rate.div_const κ) (ε ^ 2 / 2) (by positivity), eventually_gt_atTop 0] with n l q
      grw [← l, show B.var n / κ - n = (B.var n / n / κ - κ / κ) * n by field_simp]; simp [Real.dist_eq]
    have c : 0 ≤ C := (h ⟨0, rfl⟩).trans' (by simp)
    refine ⟨√(2 * C), fun S T l => ?_⟩
    have le : (S.card : ℝ) ≤ T.card := by gcongr
    grw [d2_smul _ _ (by positivity), Real.le_sqrt_of_sq_le (B.d2_value l), inv_mul_eq_div, ← Real.sqrt_div' _ pos.le]
    refine sqrt_le_add (by positivity) (by positivity) ?_
    grw [← pow_add_pow_le (by positivity) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by simp), Real.sq_sqrt (by linarith), sub_div]
    linarith [(abs_le.1 (sub_le_iff_le_add.1 (h ⟨S.card, rfl⟩))).1, (abs_le.1 (sub_le_iff_le_add.1 (h ⟨T.card, rfl⟩))).2, mul_le_mul_of_nonneg_left le (sq_nonneg ε)]

instance hasRough : HasRough := ⟨fun {L} _ B ℓ two => by
  have := Fin.nontrivial_iff_two_le.2 two.out
  obtain ⟨B, κ, ⟨pos, -⟩, rate⟩ := (exists_bits B).some.exists_rate
  have site := Nat.pairEquiv.toEmbedding.trans (Infinite.natEmbedding Site)
  choose N big c le small using fun n : ℕ => exists_powers two.out (δ := 1 / (n + 1) / (n + 1)) (by positivity) (n + 1)
  have N0 n : 0 < N n := n.succ_pos.trans_le (big n)
  replace big : Tendsto N atTop atTop := tendsto_atTop_mono big (tendsto_add_atTop_nat 1)
  choose G E mul fin rare same using fun n => exists_stage site (.range n) (le n)
  have card N T : (block site N T).card = T.card * N := by simp [block]
  have sub (T : Finset ℕ) : ∀ᶠ n in atTop, T ⊆ .range n := tendsto_finset_range.eventually_ge_atTop T
  have gateOn_image (γ : Gate ℕ (Fin ℓ)) : ∀ᶠ n in atTop, GateOn (Finset.range n) γ.1 := let ⟨T, h⟩ := Gate.exists_finset γ; (sub T).mono fun _ l => h.mono l
  refine ⟨fun n γ => B.gate (G n γ), fun γ δ => ?_, fun n T => (√(κ * N n))⁻¹ • B.value (block site (N n) T), fun n T => ((B.centred_value _).smul _).neutral,
    site, fun n i => (((B.centred_value _).smul _).mono (by simp [block, Set.subset_def])).lies,
    fun i f C h k => by simpa [card] using B.gaussian pos rate (T := fun n => block site (N n) {i}) (by simpa [card]) C h k, fun {S T} d => ?_, fun {γ S T} h => ?_⟩
  · filter_upwards [gateOn_image γ, gateOn_image δ] with n h k; rw [mul n γ δ h k, map_mul]
  · have lim (k : ℕ) : Tendsto (fun n => B.var (k * N n) / (κ * N n)) atTop (𝓝 k) := by
      obtain rfl | p := k.eq_zero_or_pos
      · simpa using ((tendsto_natCast_atTop_atTop.comp big).const_mul_atTop pos).const_div_atTop (B.var 0)
      convert ((rate.comp (big.const_mul_atTop' p)).div_const κ).mul_const (k : ℝ) using 2 <;> simp [field]
    refine squeeze_zero (fun _ => d2_nonneg ..) (fun n => ?_) (by simpa using (((lim (S.card + T.card)).sub (lim S.card)).sub (lim T.card)).sqrt)
    grw [← Flag.smul_add _ _ (by positivity), d2_smul _ _ (by positivity), show block site (N n) (S ∪ T) = block site (N n) S ∪ block site (N n) T by simp [block, Finset.map_union],
      Real.le_sqrt_of_sq_le (B.d2_add_value (by simp [block, Finset.disjoint_product, d])), inv_mul_eq_div, ← Real.sqrt_div' _ (by positivity)]
    simp only [card, sub_div, add_mul, le_rfl]
  have r : Reads (S.restrict : (ℕ → Fin ℓ) → _) T.card := .of_iff_gate_eqOn fun x y => restrict_eq_iff_eqOn.trans (h x y)
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p √T.card
  let V := B.lists pos rate
  obtain ⟨δ, q, C, key⟩ := V.usually p
  filter_upwards [gateOn_image γ, sub S, sub T, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q,
    ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp big)).const_div_atTop C).eventually_lt_const (sub_pos.2 l)] with n g s t q l
  have k := key (.digits (block site (N n) S)) ((Reads.digits (block site (N n) T)).gate (G n γ)) (fin n)
    (by grw [rare, small, ← q, Finset.card_range, ← mul_comm_div]; exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by simp) (by positivity)))
    fun x y a b => by simpa only [restrict_eq_iff_eqOn] using (same n γ g S s T t h x y a b).2
  rw [V.flag_eq (γ := 1) (k := Finset.restrict _) fun _ _ => restrict_eq_iff_eqOn, V.flag_eq (γ := G n γ) fun _ _ => restrict_eq_iff_eqOn, ← d2_aut (V.gate (G n γ)), card, card,
    ((Reads.digits S).le r .rfl).antisymm (r.le (.digits S) .rfl), inv_one, map_one, one_smul, map_inv, smul_inv_smul, sub_self] at k
  have e T : (√(κ * N n))⁻¹ • B.value T = (√(N n))⁻¹ • V.value T := .trans (by simp) (Flag.smul_smul _ (by positivity) (by positivity)).symm
  have := N0 n
  grw [Real.dist_0_eq_abs, abs_of_nonneg (d2_nonneg ..), e, e, aut_smul, d2_smul _ _ (by positivity), show B.gate = V.gate from rfl, k]
  exact (lt_sub_iff_add_lt'.1 l).trans_eq' (by simp [field])⟩

end GaussianFoundations.Motives.Readings.Values
end
end

