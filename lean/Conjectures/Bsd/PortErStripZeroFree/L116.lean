import Conjectures.Bsd.PortErStripZeroFree.L110
import Conjectures.Bsd.PortErStripZeroFree.L112
import Conjectures.Bsd.PortErStripZeroFree.L113
import Conjectures.Bsd.PortErStripZeroFree.L114

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Packets/Matching.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology Set

section
variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {χ : G → ℂ} {d : ℕ} {P : Finset (G → ℂ)}

open scoped Matrix.Norms.L2Operator in
theorem IsUnitary.norm_eigen (h : IsUnitary H χ) {g a} (m : g ∈ H) (e : a ∈ eigen χ g) : ‖a‖ = 1 := by
  obtain ⟨n, π, -, rfl⟩ := h
  exact spectrum.norm_eq_one_of_unitary (π ⟨g, m⟩).2 <| Matrix.mem_spectrum_iff_isRoot_charpoly.2 <|
    Polynomial.isRoot_of_mem_roots (Multiset.subset_of_le (eigen_char (matrices π) ⟨g, m⟩).le e)

theorem IsPacket.mem_classes (h : IsPacket H d P) : packet d P ∈ classes ℂ H :=
  Submodule.sum_smul_mem _ _ fun χ m => (h.unitary χ m).isIrr.isChar.mem_classes

open Classical in
theorem IsPacket.coefs_eq [Characters G] (h : IsPacket H d P) : coefs H (packet d P) χ = if χ ∈ P then (dim χ / d : ℂ) else 0 :=
  coefs_sum (fun χ m => (h.unitary χ m).isIrr) _

theorem IsPacket.mem_iff [Characters G] (h : IsPacket H d P) (pos : 0 < d) : χ ∈ P ↔ coefs H (packet d P) χ ≠ 0 := by
  simpa [h.coefs_eq, pos.ne'] using fun m => (h.unitary χ m).isIrr.dim_pos.ne'

end

theorem exists_filter_tendsto_powerSum : ∃ f ≤ (atTop : Filter ℕ), f.NeBot ∧ ∀ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ = 1) → Tendsto (fun j => (s.map (· ^ j)).sum) f (𝓝 s.sum) := by
  obtain ⟨u, le, lim⟩ := mapClusterPt_iff_ultrafilter.1 (mapClusterPt_self_atTop_pow (id : Circle → Circle))
  refine ⟨u, le, inferInstance, fun s h => ?_⟩
  simpa using tendsto_multiset_sum (f := fun z (j : ℕ) => z ^ j) (a := id) s fun z m =>
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.1 lim ⟨z, mem_sphere_zero_iff_norm.2 (h z m)⟩)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {u v : GalQ → ℂ} {w : ℤ} {φ ψ χ : Z → ℂ}
  {P Q : Finset (Z → ℂ)}

def Matches (w : ℤ) (u : GalQ → ℂ) (φ : Z → ℂ) : Prop := ∀ᶠ z in cofiniteFrobeniusFilter T, ∀ j : ℕ, u (T.galois (z ^ j)) = size w (z ^ j) * φ (z ^ j)

structure HasPacket (H : Subgroup GalQ) (w : ℤ) (u : GalQ → ℂ) (P : Finset (Z → ℂ)) : Prop extends IsPacket (pre T H) (dim u) P where
  periodic : packet (dim u) P ∈ periodic Z
  fades : TendsToZeroInMeanSquare T atTop (normalised T u w - packet (dim u) P)
  agrees : Matches T w u (packet (dim u) P)

variable {T}

namespace Matches

theorem zero : Matches T w 0 0 := by simp [Matches]

theorem add (h : Matches T w u φ) (k : Matches T w v ψ) : Matches T w (u + v) (φ + ψ) :=
  (Eventually.and h k).mono fun _ h j => by simp only [Pi.add_apply, h, mul_add]

theorem mul (h : Matches T w u φ) (f : GalQ → ℂ) : Matches T w (f * u) (f ∘ T.galois * φ) :=
  Eventually.mono h fun _ h j => by simp only [Pi.mul_apply, h, mul_left_comm, Function.comp]

theorem smul (h : Matches T w u φ) (c : ℂ) : Matches T w (c • u) (c • φ) := h.mul fun _ => c

theorem sum {I : Type} {s : Finset I} {u : I → _} {φ : I → _} (h : ∀ i ∈ s, Matches T w (u i) (φ i)) : Matches T w (∑ i ∈ s, u i) (∑ i ∈ s, φ i) := by
  filter_upwards [s.eventually_all.2 h] with z h j
  simp +contextual only [Finset.sum_apply, h, Finset.mul_sum]

protected theorem conjugate (h : Matches T w u φ) (g : Z) : Matches T w (conjugate (T.galois g) u) (conjugate g φ) :=
  (frobs_conj h g).mono fun z h j => by
    have e := conj_pow (a := g⁻¹) (b := z) (i := j)
    rw [inv_inv] at e
    simpa [e, Systems.conjugate, size] using h j

theorem unique (h : Matches T w u φ) (k : Matches T w u ψ) (p : φ ∈ periodic Z) (q : ψ ∈ periodic Z) : φ = ψ := funext fun z =>
  have ⟨_, le, _, _, lim⟩ := exists_approach T z
  tendsto_nhds_unique_of_eventuallyEq (lim φ p) (lim ψ q) (le ((Eventually.and h k).mono fun _ h => by simpa using (h.1 1).symm.trans (h.2 1)))

theorem inj (h : Matches T w u φ) (k : Matches T w v φ) (a : u ∈ adic ι) (b : v ∈ adic ι) : u = v := funext <| T.surjective.forall.2 fun z =>
  have ⟨_, le, _, lim, _⟩ := exists_approach T z
  (isClosed_eq_of_adic a b).mem_of_tendsto lim (le ((Eventually.and h k).mono fun _ h => by simpa using (h.1 1).trans (h.2 1).symm))

theorem dim_eq (h : Matches T w u φ) : dim u = dim φ := by
  obtain ⟨f, le, _, -⟩ := exists_approach T 1
  obtain ⟨z, e⟩ := (Eventually.filter_mono le h).exists
  rw [dim, dim, show u 1 = φ 1 by simpa [size] using e 0]

end Matches

theorem eigen_of_powers {z : Z} (c : IsChar H u) (m : T.galois z ∈ H) (h : ∀ j : ℕ, u (T.galois (z ^ j)) = size w (z ^ j) * φ (z ^ j)) (j : ℕ) :
    φ (z ^ j) = (((eigen u (T.galois z)).map (· / (size w z : ℂ))).map (· ^ j)).sum := by
  simp only [Multiset.map_map, Function.comp, div_pow, Multiset.sum_map_div, ← c.apply_pow m, ← map_pow, h]
  simp [size_pow]

variable [Calculus]

theorem IsPacket.periodic {d} (h : IsPacket (pre T k.fixingSubgroup) d P) : packet d P ∈ periodic Z :=
  Submodule.sum_smul_mem _ _ fun χ m => (h.unitary χ m).periodic (isOpen_pre T k.fixingSubgroup_isOpen)

variable [IntegerFacts] [Relations] [Weights] [Earlier T]

theorem every_prime (wt : OfWeight (S.char ι) w) {P : (parts k.fixingSubgroup (S.char ι)) → Finset (Z → ℂ)}
    (h : ∀ u : (parts k.fixingSubgroup (S.char ι)), IsPacket (pre T k.fixingSubgroup) (dim u.1) (P u) ∧ TendsToZeroInMeanSquare T atTop (normalised T u w - packet (dim u.1) (P u))) {p : Nat.Primes}
    (good : S.Good p) (un : ∀ u : (parts k.fixingSubgroup (S.char ι)), T.inertia p ≤ kernel (packet (dim u.1) (P u))) (u : (parts k.fixingSubgroup (S.char ι))) {z} (cls : T.InClass p z) (j : ℕ) :
    u.1 (T.galois (z ^ j)) = size w (z ^ j) * packet (dim u.1) (P u) (z ^ j) := by
  have m := mem_parts.1 u.2
  have c := (isIrr_of_mem m).isChar
  obtain ⟨v, ⟨g, i, e⟩, lim, frob⟩ := ((frequently_orbit cls k.fixingSubgroup_isOpen).and_eventually
    ((tendsto_powers T wt (fun u => (h u).1.periodic) (fun u => (h u).2) good un u).and (T.isFrobenius p))).exists
  suffices u.1 (T.galois (T.θ (p, v) ^ j)) = size w (T.θ (p, v) ^ j) * packet (dim u.1) (P u) (T.θ (p, v) ^ j) by
    have e : (g * z ^ j * g⁻¹)⁻¹ * T.θ (p, v) ^ j ∈ T.inertia p := QuotientGroup.eq.1 (by rw [← conj_pow]; exact (let hCongr1 := QuotientGroup.eq.2 e; congr(($hCongr1) ^ j)))
    rw [eq_of_mem_kernel (un u e), eq_of_mem_kernel (σ := T.galois (g * z ^ j * g⁻¹))
      (((good.isGood ι).of_mem (S.isChar ι) m).le (by simpa using T.galois_inertia p _ e))] at this
    simpa [mul_assoc, (h u).1.mem_classes.2 g i, c.mem_classes.2 (T.galois g) i, size, T.pos_θ, pos_of_inClass cls] using this
  by_cases i : T.galois (T.θ (p, v) ^ j) ∈ k.fixingSubgroup; swap
  · rw [c.eq_zero i, (h u).1.mem_classes.1 _ i, mul_zero]
  have norm := PureSystem.norm_eigen m (wt.of_mem (S.isChar ι) m) good frob (map_pow T.galois .. ▸ i)
  rw [← map_pow, ← size_eq (T.pos_θ (p, v)) p.2, ← size_pow] at norm
  obtain rfl | pos := j.eq_zero_or_pos
  · have := congrArg (Nat.cast : ℕ → ℂ) (h u).1.sum
    simp only [Nat.cast_sum, sq, Nat.cast_mul] at this
    simp +contextual [size, packet, ← c.cast_dim, fun χ m => ((h u).1.unitary χ m).isIrr.isChar.cast_dim.symm, div_mul_eq_mul_div, ← Finset.sum_div, this]
  have lim := lim.comp (tendsto_id.const_mul_atTop' pos)
  simp only [Function.comp_def, pow_mul, id] at lim
  generalize T.θ (p, v) ^ j = y at *
  obtain ⟨f, le, _, back⟩ := exists_filter_tendsto_powerSum
  have e := eigen_of_powers (w := w) (φ := fun z => u.1 (T.galois z) / size w z) c i (by simp [mul_div_cancel₀])
  have a := back ((eigen u.1 (T.galois y)).map (· / (size w y : ℂ))) (by simp +contextual [norm])
  simp only [← e, Multiset.sum_map_div, Multiset.map_id', c.sum_eigen i] at a
  rw [mul_comm, ← div_eq_iff (by simp), ← sub_eq_zero]
  refine tendsto_nhds_unique (a.sub ?_) (lim.mono_left le)
  simp only [packet, Finset.sum_apply]
  refine tendsto_finsetSum _ fun χ m => .const_mul _ ?_
  have un := (h u).1.unitary χ m
  simpa only [← un.isIrr.isChar.apply_pow i, un.isIrr.isChar.sum_eigen i] using back _ fun _ => un.norm_eigen (g := y) i

variable (T) in
theorem hasPackets_of_system (wt : OfWeight (S.char ι) w) (pos : 0 < S.r) :
    ∃ P : (parts k.fixingSubgroup (S.char ι)) → Finset (Z → ℂ), (∀ u v, ∀ χ ∈ P u, χ ∈ P v → u = v) ∧ ∀ u : (parts k.fixingSubgroup (S.char ι)), HasPacket T k.fixingSubgroup w u (P u) := by
  obtain ⟨P, disj, h⟩ := packets_of_system T wt pos
  refine ⟨P, disj, fun u => ⟨(h u).1, (h u).1.periodic, (h u).2, eventually_frobs.2 ?_⟩⟩
  filter_upwards [Rankin.eventually_good S, eventually_all.2 fun u => unramified T (h u).1.periodic] with p good un z using every_prime wt h good un u

omit [IntegerFacts] in
theorem exists_pure (m : u ∈ (parts k.fixingSubgroup (S.char ι))) (wt : OfWeight u w) : ∃ S' : GaloisData k ℓ, OfWeight (S'.char ι) w ∧ u ∈ parts k.fixingSubgroup (S'.char ι) ∧
    parts k.fixingSubgroup (S'.char ι) ⊆ (parts k.fixingSubgroup (S.char ι)) ∧ ∀ p, S.Good p → S'.Good p := by
  obtain ⟨S', good, mem, all, -⟩ := (S.relations ι).orbit u (mem_parts.1 m)
  exact ⟨S', (S'.isChar ι).sum_pieces ▸ .multiset_sum fun v i => ((PureSystem.conjugates (mem_parts.1 m) ((all v).1 i).choose_spec).2 w).1 wt,
    mem_parts.2 mem, fun v i => mem_parts.2 ((all v).1 (mem_parts.1 i)).choose_spec.mem, good⟩

variable (T) in
theorem exists_hasPacket (h : IsMotive ι H u) (wt : OfWeight u w) : ∃ P, HasPacket T H w u P := by
  obtain ⟨_, ⟨k, _, S, rfl, rfl⟩, m⟩ := h
  obtain ⟨S, wt, m, -⟩ := exists_pure (mem_parts.2 m) wt
  obtain ⟨P, -, h⟩ := hasPackets_of_system T wt (Rankin.r_pos (mem_parts.1 m))
  exact ⟨_, h ⟨u, m⟩⟩

theorem HasPacket.eq_of_mem (p : HasPacket T H w u P) (q : HasPacket T H w v Q) (h : IsMotive ι H u) (h' : IsMotive ι H v) (wt : OfWeight u w)
    (wt' : OfWeight v w) (m : χ ∈ P) (n : χ ∈ Q) : u = v := by
  obtain ⟨⟨f, s, a⟩, f', s', b⟩ := And.intro h h'
  obtain ⟨k, _, S, rfl, e⟩ := PureMotives.isSystem_part (s.add s') w
  have mem : u ∈ parts k.fixingSubgroup (S.char ι) ∧ v ∈ parts k.fixingSubgroup (S.char ι) := by
    simp [e, pieces_weightPart, s.isChar.pieces_add s'.isChar, a, b, wt, wt']
  obtain ⟨R, disj, has⟩ := hasPackets_of_system T (e ▸ ofWeight_weightPart) (Rankin.r_pos (mem_parts.1 mem.1))
  have same {P} (u) (p : HasPacket T k.fixingSubgroup w (Subtype.val u) P) (m : χ ∈ P) : χ ∈ R u := by
    have pos := (isIrr_of_mem (mem_parts.1 u.2)).dim_pos
    rwa [(has u).mem_iff pos, (has u).agrees.unique p.agrees (has u).periodic p.periodic, ← p.mem_iff pos]
  exact congrArg Subtype.val (disj ⟨u, mem.1⟩ ⟨v, mem.2⟩ χ (same _ p m) (same _ q n))

theorem every_good {p : Nat.Primes} (good : S.Good p) (un : ∀ v ∈ (parts k.fixingSubgroup (S.char ι)), OfWeight v w → ∃ ψ ∈ periodic Z, Matches T w v ψ ∧ T.inertia p ≤ kernel ψ)
    (m : u ∈ (parts k.fixingSubgroup (S.char ι))) (wt : OfWeight u w) (h : Matches T w u φ) (per : φ ∈ periodic Z) {z} (cls : T.InClass p z) (j : ℕ) :
    u (T.galois (z ^ j)) = size w (z ^ j) * φ (z ^ j) := by
  obtain ⟨S', wt, m, sub, more⟩ := exists_pure m wt
  obtain ⟨P, -, has⟩ := hasPackets_of_system T wt (Rankin.r_pos (mem_parts.1 m))
  rw [h.unique (has ⟨u, m⟩).agrees per (has _).periodic]
  refine every_prime wt (fun v => ⟨(has v).1, (has v).fades⟩) (more p good) (fun v => ?_) ⟨u, m⟩ cls j
  obtain ⟨ψ, per, h, le⟩ := un v (sub v.2) (wt.of_mem (S'.isChar ι) (mem_parts.1 v.2))
  rwa [(has v).agrees.unique h (has v).periodic per]

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Packets/Irreducible.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology Set Matrix
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : ℚ_[ℓ] →+* ℂ} {H N : Subgroup GalQ} {f u v x : GalQ → ℂ} {w : ℤ} {φ ψ χ : Z → ℂ} {P : Finset (Z → ℂ)}

theorem IsPacket.nonempty {H d} (h : IsPacket H d P) (pos : 0 < d) : P.Nonempty := Finset.nonempty_of_sum_ne_zero (h.sum.trans_ne (by positivity))

theorem IsPacket.eq_of_subset {H d} (h : IsPacket H d P) (m : χ ∈ P) (all : ∀ ψ ∈ P, ψ = χ) : packet d P = χ := by
  obtain rfl := Finset.eq_singleton_iff_unique_mem.2 ⟨m, all⟩
  obtain rfl : dim χ = d := by simpa using h.sum
  simp [packet, (h.unitary χ m).isIrr.dim_pos.ne']

theorem exists_approach_in (o : IsOpen (H : Set GalQ)) (g : pre T H) : ∃ f : Filter (pre T H), f.NeBot ∧ Tendsto (↑) f (cofiniteFrobeniusFilter T) ∧
    Tendsto (T.galois ·.1) f (𝓝 (T.galois g)) ∧ ∀ {n} (π : pre T H →ₜ* unitaryGroup (Fin n) ℂ), IsIrreducible (matrices π) → Tendsto π f (𝓝 (π g)) := by
  obtain ⟨f, le, ne, gal, lim⟩ := exists_approach T g
  have := finiteIndex_of_isOpen o
  refine ⟨f.comap (↑), ne.comap_of_range_mem (mem_of_superset (gal (o.mem_nhds g.2)) fun z m => ⟨⟨z, m⟩, rfl⟩), tendsto_comap.mono_right le,
    gal.comp tendsto_comap, fun π irr => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)⟩
  simpa [Function.comp_def, trace_mul_single] using (lim _ (translates_le_periodic (IsUnitary.periodic ⟨_, π, irr, rfl⟩ (isOpen_pre T o))
    ((Characters.mem_translates_char irr.semisimple).2 ⟨single j i 1, rfl⟩))).comp (tendsto_comap (f := ((↑) : pre T H → Z)))

variable [Calculus] [IntegerFacts] [Relations] [Weights] [Earlier T]

theorem exists_isUnitary_matches_of_neat (h : IsMotive ι N v) (wt : OfWeight v w) (neat : ∀ σ ∈ N, HasNoRootOfUnityRatio {z | z ∈ eigen v σ}) :
    ∃ ψ, IsUnitary (pre T N) ψ ∧ Matches T w v ψ := by
  obtain ⟨P, has⟩ := exists_hasPacket T h wt
  have pos := h.isIrr.dim_pos
  have := (has.nonempty pos).to_subtype
  choose n π irr eq using fun χ : P => has.unitary χ χ.2
  have d (χ : P) : dim χ.1 = n χ := eq χ ▸ (dim_char (matrices (π χ))).trans (by simp)
  obtain ⟨χ, le⟩ := exists_large (d := dim v) (fun χ => (irr χ).1) (MonoidHom.pi fun χ => (π χ).toMonoidHom)
    (fun g => have ⟨f, _, le, _, lim⟩ := exists_approach_in T h.isOpen g
      mem_closure_of_tendsto (tendsto_pi_nhds.2 fun χ => lim _ (irr χ))
        (image_mem_map (le.eventually ((eventually_eigen T h.isChar wt).and has.agrees))))
    (span_pi (ρ := fun χ => matrices (π χ)) irr (by simp [eq])) fun g ⟨norm, e⟩ => by
      refine ⟨(eigen v (T.galois g)).map (· / (size w g.1 : ℂ)), by simpa using h.isChar.card_eigen g.2, by simp +contextual [norm g.2], fun k pos => ?_, fun k => ?_⟩
      · exact Multiset.forall_mem_map_iff.2 fun a i => Multiset.forall_mem_map_iff.2 fun b j e => by rw [neat _ g.2 k pos i j (by simpa [div_pow] using e)]
      rw [← eigen_of_powers h.isChar g.2 e, packet, ← P.sum_coe_sort, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [d, ← eq, Pi.smul_apply, ← Subgroup.coe_pow, char_coe]
      simp [← mul_assoc, mul_div_cancel₀, pos.ne']
  refine ⟨χ, has.unitary χ χ.2, has.eq_of_subset χ.2 (fun ψ m => by_contra fun ne => ?_) ▸ has.agrees⟩
  have := (Finset.add_le_sum (f := (dim · ^ 2)) (by simp) m χ.2 ne).trans has.sum.le
  have := (has.unitary ψ m).isIrr.dim_pos
  rw [← d] at le; nlinarith

theorem HasPacket.mem_translates (has : HasPacket T H w u P) (c : IsChar H f) (wt : OfWeight f w) (mot : ∀ u ∈ pieces H f, IsMotive ι H u)
    (h : Matches T w f φ) (per : φ ∈ Packets.periodic Z) (m : u ∈ pieces H f) (i : χ ∈ P) : χ ∈ translates (pre T H) φ := by
  classical
  choose! Q all using fun u m => exists_hasPacket T (mot u m) (wt.of_mem c m)
  simp only [← mem_parts] at all m
  have e := h.unique (ψ := ∑ u ∈ parts H f, (mult H f u : ℂ) • packet (dim u) (Q u))
    (by simpa only [Nat.cast_smul_eq_nsmul, c.sum_parts] using Matches.sum fun u m => (all u m).agrees.smul (mult H f u)) per
    (Submodule.sum_smul_mem _ _ fun u m => (all u m).periodic)
  obtain ⟨un, eq⟩ := expand (isOpen_pre T (mot u (mem_parts.1 m)).isOpen) per (e ▸ Submodule.sum_smul_mem _ _ fun u m => (all u m).mem_classes)
  suffices ne : coefs (pre T H) φ χ ≠ 0 from (eq _ subset_rfl).1 ▸
    mem_translates_sum (fun χ m => (un χ (Finsupp.mem_support_iff.1 m)).1.isIrr) (Finsupp.mem_support_iff.2 ne) ne
  have pos := (isIrr_of_mem (mem_parts.1 m)).dim_pos
  refine Complex.ne_zero_of_re_pos ?_
  rw [e, map_sum, Finset.sum_apply', Complex.re_sum]
  refine Finset.sum_pos' (fun u m => ?_) ⟨u, m, ?_⟩
  · by_cases i : χ ∈ Q u <;> simp [(all u m).coefs_eq, i]; positivity
  rw [(all u m).agrees.unique has.agrees (all u m).periodic has.periodic]
  simp [has.coefs_eq, i, mult_pos.2 (mem_parts.1 m), pos, (has.unitary χ i).isIrr.dim_pos]

omit [IntegerFacts] [Relations] [Weights] in
theorem induce_stable [N.Normal] [N.FiniteIndex] (le : N ≤ H) (c : IsChar N f) (cls : f ∈ classes ℂ H) (mot : ∀ v ∈ pieces N f, IsMotive ι N v) :
    induce N H f = (N.relIndex H : ℂ) • f ∧ (∀ u ∈ pieces H (induce N H f), IsMotive ι H u) ∧
      translates H f ⊓ classes ℂ H ≤ .span ℂ (parts H (induce N H f)) := by
  have e : induce N H f = (N.relIndex H : ℂ) • f := by rw [← c.unit_mul, induce_mul cls, induce_unit, smul_mul_assoc, Nat.cast_smul_eq_nsmul]
  refine ⟨e, fun u m => ?_, .trans (inf_le_inf_right _ (translates_le_of_mem ?_)) (Characters.inf_classes (c.induce le) le_rfl).le⟩
  · obtain ⟨v, i, m⟩ := Multiset.mem_bind.1 (c.pieces_induce le ▸ m)
    exact (mot v i).of_induce le m
  · exact (Submodule.smul_mem_iff _ (s := (N.relIndex H : ℂ)) (Nat.cast_ne_zero.2 (relIndex_ne_zero N H))).1 (e ▸ self_mem_translates)

theorem exists_partner [N.Normal] [N.FiniteIndex] (le : N ≤ H) (c : IsChar N f) (cls : f ∈ classes ℂ H) (mot : ∀ v ∈ pieces N f, IsMotive ι N v)
    (wt : OfWeight f w) {V : Submodule ℂ (Z → ℂ)} (m : x ∈ translates H f ⊓ classes ℂ H)
    (all : ∀ u ∈ pieces H (induce N H f), ∀ P, HasPacket T H w u P → packet (dim u) P ∈ V) : ∃ φ ∈ V, Matches T w x φ := by
  obtain ⟨-, mot, sub⟩ := induce_stable le c cls mot
  choose! P has using fun u m => exists_hasPacket T (mot u m) (wt.induce.of_mem (c.induce le) m)
  obtain ⟨a, -, rfl⟩ := Submodule.mem_span_finset.1 (sub m)
  simp only [← mem_parts] at all has
  exact ⟨_, V.sum_smul_mem a fun u m => all u m _ (has u m), .sum fun u m => (has u m).agrees.smul _⟩

theorem exists_coset [N.Normal] (mot : IsMotive ι N v) (wt : OfWeight v w) (un : IsUnitary (pre T N) ψ) (h : Matches T w v ψ) {g}
    (m : φ ∈ translates (pre T N) ψ) (tw : Twisted (pre T N) g φ) : ∃ x ∈ translates N v, Matches T w (fun σ => x (σ * T.galois g)) fun z => φ (z * g) := by
  have := mot.finiteIndex
  obtain rfl | ne := eq_or_ne φ 0
  · exact ⟨0, zero_mem _, .zero⟩
  obtain ⟨fixed, line⟩ := tw.unique un.isIrr m ne
  have fixed := (fixed ▸ h.conjugate g).inj h (comp_mem_adic mot.mem_adic (by fun_prop)) mot.mem_adic
  obtain ⟨x, m, tw, ne⟩ := exists_twisted mot.isIrr fixed
  have zero {σ} := eq_zero_of_mem_translates (g := σ) m fun _ => mot.isChar.eq_zero
  let C := conjugationStabilizer₂ v ⊓ conjugationStabilizer₂ fun σ => x (σ * T.galois g)
  have le : N ≤ C := fun y i => ⟨mot.isChar.mem_classes.2 y i, fun σ => by simp [mul_assoc, tw y i]⟩
  have mem : T.galois g ∈ C := by
    refine ⟨fun σ => by simpa [conjugate] using (congrFun fixed (T.galois g * σ)).symm, fun σ => ?_⟩
    by_cases i : T.galois g * σ * T.galois g ∈ N
    · simpa [mul_assoc] using tw _ i 1
    · exact (zero i).trans (zero (by rwa [‹N.Normal›.mem_comm_iff, ← mul_assoc])).symm
  have cls : v ∈ classes ℂ C := ⟨fun _ n => mot.isChar.eq_zero (mt (le ·) n), fun _ i => i.1⟩
  have single : ∀ u ∈ pieces N v, IsMotive ι N u := by simpa [mot.isIrr.pieces_eq]
  obtain ⟨e, above, -⟩ := induce_stable le mot.isChar cls single
  obtain ⟨Y, ⟨i, inv⟩, agree⟩ := exists_partner T le mot.isChar cls single wt (V := translates (pre T C) ψ ⊓ classes ℂ (pre T C))
    ⟨translate_mem_of_mem (translates_mono le m) mem, fun σ n => zero fun i => n ((C.mul_mem_cancel_right mem).1 (le i)), fun _ i => i.2⟩
    fun u m P has => ⟨Submodule.sum_smul_mem _ _ fun χ => (translates_le_of_mem (Submodule.smul_mem _ _ self_mem_translates) <|
      has.mem_translates T (mot.isChar.induce le) wt.induce above (e ▸ h.smul _) (Submodule.smul_mem _ _ (un.periodic (isOpen_pre T mot.isOpen))) m ·), has.mem_classes⟩
  obtain ⟨c, eq⟩ := line _ (unit_mul_mem (fun _ => un.isIrr.isChar.eq_zero) (translate_mem_of_mem i (inv_mem (x := g) mem)))
    (twisted_coset (fun y i => inv.2 y (le i)) g)
  have agree : Matches T w (fun σ => x (σ * T.galois g)) fun z => (c • φ) (z * g) := by
    convert agree.mul fun σ => unit N (σ * T.galois g) using 2
    · exact (congrFun (unit_mul fun _ => zero) _).symm
    · rw [← eq]; exact (let hCongr1 := unit_congr (by simp); let hCongr2 := mul_inv_cancel_right ..; congr(($hCongr1) * Y ($hCongr2)))
  have : c ≠ 0 := fun e => ne <| funext fun σ => by
    simpa using congrFun (agree.inj (v := 0) (by simpa [e] using! Matches.zero)
      (comp_mem_adic (mem_adic_of_mem_translates mot.mem_adic m) (by fun_prop)) (zero_mem _)) (σ * (T.galois g)⁻¹)
  exact ⟨c⁻¹ • x, Submodule.smul_mem _ _ m, by simpa [Pi.smul_def, this] using agree.smul c⁻¹⟩

theorem exists_coefficient [N.Normal] (h : IsMotive ι H u) (wt : OfWeight u w) (le : N ≤ H) (o : IsOpen (N : Set GalQ)) (cls : unit N * u ∈ classes ℂ H)
    (neat : ∀ σ ∈ N, HasNoRootOfUnityRatio {z | z ∈ eigen u σ}) (has : HasPacket T H w u P) (m : χ ∈ P) : ∃ x ∈ translates H (unit N * u), Matches T w x χ := by
  have := finiteIndex_of_isOpen o
  have c := h.isChar.restrict le
  have mot (v) := h.of_restrict (w := v) le o
  have pure (v) := wt.restrict.of_mem (u := v) c
  choose! ψ un agree using fun v m => exists_isUnitary_matches_of_neat T (mot v m) (pure v m) fun σ i n pos => (neat σ i n pos).mono fun z e =>
    Multiset.subset_of_le (eigen_congr (v := u) (τ := σ) (by simp [pow_mem i])).le (Rankin.mem_eigen c m i e)
  obtain ⟨e, above, -⟩ := induce_stable le c cls mot
  have sum := Matches.sum (s := parts N (unit N * u)) fun v m => (agree v (mem_parts.1 m)).smul (mult N (unit N * u) v)
  simp only [Nat.cast_smul_eq_nsmul, c.sum_parts] at sum
  have chars (v) (m : v ∈ parts N (unit N * u)) := (un v (mem_parts.1 m)).isIrr.isChar.nsmul (mult N (unit N * u) v)
  have inside := translates_le_of_mem (Submodule.smul_mem _ _ self_mem_translates) <| has.mem_translates T (c.induce le) wt.restrict.induce above
    (e ▸ sum.smul _) (Submodule.smul_mem _ _ (sum_mem fun v m => nsmul_mem ((un v (mem_parts.1 m)).periodic (isOpen_pre T o)) _))
    (h.isIrr.mem_induce_restrict le) m
  let V : Submodule ℂ (Z → ℂ) :=
    { carrier := {φ | ∃ x ∈ translates H (unit N * u), Matches T w x φ}
      zero_mem' := ⟨0, zero_mem _, .zero⟩, add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, b.add d⟩
      smul_mem' := fun c _ ⟨_, a, b⟩ => ⟨_, Submodule.smul_mem _ c a, b.smul c⟩ }
  refine mem_of_cosets (V := V) (N := pre T N) (H := pre T H) (Subgroup.comap_mono le) (.sum chars) inside (has.unitary χ m).isIrr.isChar.mem_classes
    fun g i ψ' m φ inside tw => ?_
  obtain ⟨v, j, m⟩ := Multiset.mem_sum.1 (pieces_sum chars ▸ m)
  rw [mem_parts] at j
  rw [(un v j).isIrr.isChar.pieces_nsmul, (un v j).isIrr.pieces_eq] at m
  obtain rfl := Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul m)
  obtain ⟨x, m, agree⟩ := exists_coset T (mot v j) (pure v j) (un v j) (agree v j) inside tw
  exact ⟨_, translate_mem_of_mem (g := T.galois g) (translates_mono le (translates_le_of_mem (c.mem_translates j) m)) i, agree⟩

theorem exists_unitary (h : IsMotive ι H u) (wt : OfWeight u w) : ∃ χ, IsUnitary (pre T H) χ ∧ Matches T w u χ := by
  obtain ⟨F, sys, piece⟩ := id h
  obtain ⟨N, le, o, normal, A, neat, small⟩ := exists_neat_open_subgroup sys
  have := finiteIndex_of_isOpen o
  have := h.finiteIndex
  have c := h.isChar.restrict le
  have mot (v) := h.of_restrict (w := v) le o
  have cls : unit N * u ∈ classes ℂ H := ⟨fun σ n => by simp [h.isChar.eq_zero n],
    fun g i σ => by simp [h.isChar.mem_classes.2 g i, unit_congr (normal.mem_comm_iff (a := g))]⟩
  obtain ⟨-, above, -⟩ := induce_stable le c cls mot
  obtain ⟨P, has⟩ := exists_hasPacket T h wt
  obtain ⟨χ, m⟩ := has.nonempty h.isIrr.dim_pos
  have irr := (has.unitary χ m).isIrr
  obtain ⟨x, mem, agree⟩ := exists_coefficient T h wt le o cls
    (fun σ i n pos => (neat n pos).mono fun z e => small σ i z (Rankin.mem_eigen sys.isChar piece (le i) e)) has m
  have adic := mem_adic_of_mem_translates (mul_mem (unit_mem_adic o) h.mem_adic) mem
  have central : x ∈ classes ℂ H := ⟨fun _ => eq_zero_of_mem_translates mem cls.1, T.surjective.forall.2 fun g i σ => by
    have : x = conjugate (T.galois g) x :=
      agree.inj (conjugate_of_mem irr.isChar.mem_classes (g := g) i ▸ agree.conjugate g) adic (by exact comp_mem_adic adic (by fun_prop))
    rw [congrFun this, conjugate, inv_mul_cancel_left]⟩
  refine ⟨χ, has.unitary χ m, has.eq_of_subset m (fun ψ n => by_contra fun ne => ?_) ▸ has.agrees⟩
  obtain ⟨φ, ⟨per, eq⟩, other⟩ := exists_partner T le c cls mot wt.restrict
    (V := periodic Z ⊓ (((dim ψ : ℂ) • Finsupp.lapply χ).eqLocus ((dim χ : ℂ) • Finsupp.lapply ψ)).comap (coefs (pre T H))) ⟨mem, central⟩
    fun v i Q q => ⟨q.periodic, by
      obtain rfl | ne := eq_or_ne u v
      · simp [q.agrees.unique has.agrees q.periodic has.periodic, has.coefs_eq, m, n]; ring
      have no {χ} (m) : χ ∉ Q := mt (has.eq_of_mem q h (above v i) wt (wt.restrict.induce.of_mem (c.induce le) i) m) ne
      simp [q.coefs_eq, no m, no n]⟩
  obtain rfl := other.unique agree per ((has.unitary χ m).periodic (isOpen_pre T h.isOpen))
  simp [coefs_irr irr, ne, (has.unitary ψ n).isIrr.dim_pos.ne'] at eq

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Packets/Positions.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology Set Matrix ComplexConjugate
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ n : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {u : GalQ → ℂ} {w : ℤ} {ψ : Z → ℂ}

theorem scalar_real {π : pre T H →ₜ* unitaryGroup (Fin n) ℂ} (irr : IsIrreducible (matrices π)) (ξ) : ∃ c : ℂ, (π ⟨_, real_mem_pre T ξ⟩).1 = c • 1 :=
  exists_scalar irr fun g => Commute.map (x := g) (y := ⟨_, real_mem_pre T ξ⟩) (Subtype.ext (Z.real_comm ..).symm) (matrices π)

theorem IsUnitary.real_mul (h : IsUnitary (pre T H) ψ) {ξ} (e : ψ (Z.real ξ) = ψ 1) (z) : ψ (Z.real ξ * z) = ψ z := by
  by_cases m : z ∈ pre T H; swap
  · rw [h.isIrr.isChar.eq_zero m, h.isIrr.isChar.eq_zero (by simpa using m)]
  obtain ⟨n, π, irr, rfl⟩ := id h
  obtain ⟨c, eq⟩ := scalar_real T irr ξ
  have all (g : pre T H) : char (fun g => (π g).1) (Z.real ξ * g) = c * char (fun g => (π g).1) g :=
    (char_coe _ (⟨_, real_mem_pre T ξ⟩ * g)).trans (by simp [eq])
  rw [all ⟨z, m⟩, show c = 1 by simpa [e, h.isIrr.one_ne_zero] using all 1, one_mul]

theorem conjugate_mem_periodic (h : ψ ∈ periodic Z) (g) : conjugate g ψ ∈ periodic Z :=
  have := h.2
  ⟨bounded_translate h.1 g⁻¹ g, Submodule.finiteDimensional_of_le (S₂ := (translates ⊤ ψ).map (.funLeft ℂ ℂ (g⁻¹ * ·)))
    (translates_le.2 fun z _ => ⟨_, translate_mem ψ (Subgroup.mem_top (z * g)), by ext; simp [conjugate, mul_assoc]⟩)⟩

variable [Calculus] [IntegerFacts] [Relations] [Weights]

theorem det_pow (h : IsMotive ι H u) (wt : OfWeight u w) : ∃ m > 0, ∃ V : Set GalQ, IsOpen V ∧ V.Nonempty ∧
    ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ V → T.galois z ∈ H → ((eigen u (T.galois z)).map (· / (size w z : ℂ))).prod ^ (m : ℕ) = 1 := by
  have := h.finiteIndex
  obtain ⟨w', pos, wt'⟩ := PureMotives.exists_weight h
  lift w to ℕ using wt'.unique wt h.isIrr ▸ pos
  obtain ⟨_, ⟨k, _, S, rfl, rfl⟩, mem⟩ := id h
  obtain ⟨S, wt, mem, -⟩ := exists_pure (mem_parts.2 mem) wt
  rw [mem_parts] at mem
  obtain ⟨E, _, field⟩ := (S.relations ι).field
  obtain ⟨m, pos, V, o, ne, real⟩ := exists_real_powers E
  refine ⟨2 * m, by positivity, V, o, ne, eventually_frobs.2 ?_⟩
  filter_upwards [real, Rankin.eventually_good S, eventually_frobs.1 (eventually_eigen T (S.isChar ι) wt)] with p real good norm z cls near i
  have frob := isFrobMod_of_inClass cls
  have j : T.galois z ^ 1 ∈ k.fixingSubgroup := pow_mem i 1
  have sub {a} (e : a ∈ eigen u (T.galois z)) : a ∈ eigen (S.char ι) (T.galois z ^ 1) := by simpa using Rankin.mem_eigen (S.isChar ι) mem i e
  have norm (τ : ℂ ≃+* ℂ) : ‖τ (eigen u (T.galois z)).prod‖ = size w z ^ dim u := by
    refine (map_multiset_prod (normHom.toMonoidHom.comp τ.toMonoidHom) _).trans ?_
    rw [Multiset.map_congr rfl (g := fun _ => size w z), Multiset.map_const', Multiset.prod_replicate, h.isChar.card_eigen i]
    exact fun a e => norm z cls i _ (by simpa using Rankin.map_mem_eigen good frob j (sub e) τ)
  have top {s : Multiset ℂ} (h : ∀ j, (s.map (· ^ j)).sum ∈ E) : s.prod ∈ E := by simpa [Multiset.esymm] using Traces.esymm_mem h s.card
  have := real _ near frob (eigen u (T.galois z)).prod
    (top fun j => h.isChar.apply_pow i j ▸ field u mem _ ((good.frobPow frob).pow j))
    (.multiset_prod fun a e => Rankin.isIntegral_eigen good frob j (sub e)) (w * dim u) fun τ => by
      rw [norm, pow_right_comm, size_eq (pos_of_inClass cls) p.2, radius_sq, zpow_natCast, pow_mul]
  rw [Multiset.prod_map_div, Multiset.map_id', div_pow, two_mul, pow_add]
  nth_rw 2 [this]
  rw [← mul_pow, Complex.mul_conj', show ‖(eigen u _).prod‖ = _ from norm 1]
  simp [h.isChar.card_eigen i, ← two_mul, pow_mul]

variable [Earlier T]

theorem real_of_top (h : IsMotive ι ⊤ u) (wt : OfWeight u w) (un : IsUnitary (pre T ⊤) ψ) (agree : Matches T w u ψ) (ξ) : ψ (Z.real ξ) = ψ 1 := by
  obtain ⟨n, π, irr, rfl⟩ := un
  obtain ⟨m, pos, V, o, ⟨σ, mem⟩, one⟩ := det_pow T h wt
  obtain ⟨z, rfl⟩ := T.surjective σ
  have all (g : pre T ⊤) (mem : T.galois g ∈ V) : (π g).1.det ^ m = 1 := by
    obtain ⟨f, _, le, gal, lim⟩ := exists_approach_in T h.isOpen g
    refine (isClosed_eq (f := fun A : unitaryGroup (Fin n) ℂ => A.1.det ^ m) (by fun_prop) continuous_const).mem_of_tendsto (lim π irr) ?_
    filter_upwards [le.eventually one, le.eventually agree, gal (o.mem_nhds mem)] with g one e mem
    rw [← one mem trivial, ← eigen_eq (eigen_of_powers h.isChar trivial e), det_eq_prod_roots_charpoly]
    exact (let hCongr1 := eigen_char (matrices π) g; congr(($hCongr1).prod ^ m)).symm
  obtain ⟨c, eq⟩ := scalar_real T irr (ξ / ↑(n * m))
  have := all (⟨_, real_mem_pre T (ξ / ↑(n * m))⟩ * ⟨z, trivial⟩) (by simpa)
  rw [map_mul, Submonoid.coe_mul, det_mul, mul_pow, all ⟨z, trivial⟩ mem, eq] at this
  rw [← mul_div_cancel₀ ξ (Nat.cast_ne_zero.2 (mul_pos irr.1 pos).ne'), Z.real_nat_mul]
  refine (char_coe (fun g => (π g).1) (⟨_, real_mem_pre T (ξ / ↑(n * m))⟩ ^ (n * m))).trans (.trans ?_ (char_one (matrices π)).symm)
  rw [map_pow, SubmonoidClass.coe_pow, eq, smul_pow, show c ^ (n * m) = 1 by simpa [pow_mul] using this]
  simp

structure IsPartner (H : Subgroup GalQ) (w : ℤ) (u : GalQ → ℂ) (ψ : Z → ℂ) : Prop where
  unitary : IsUnitary (pre T H) ψ
  periodic : ψ ∈ periodic Z
  agrees : Matches T w u ψ
  real_mul (ξ z) : ψ (Z.real ξ * z) = ψ z

theorem exists_isPartner (h : IsMotive ι H u) (wt : OfWeight u w) : ∃ ψ, IsPartner T H w u ψ := by
  have := h.finiteIndex
  obtain ⟨ψ, un, agree⟩ := exists_unitary T h wt
  have per := un.periodic (isOpen_pre T h.isOpen)
  refine ⟨ψ, un, per, agree, fun ξ => un.real_mul T ?_⟩
  have c := h.isChar.induce le_top
  obtain ⟨φ, per', e, other⟩ : ∃ φ ∈ periodic Z, φ (Z.real ξ) = φ 1 ∧ Matches T w (induce H ⊤ u) φ := by
    refine c.sum_pieces ▸ Multiset.sum_induction (fun f => ∃ φ ∈ periodic Z, φ (Z.real ξ) = φ 1 ∧ Matches T w f φ) _
      (fun _ _ ⟨_, a, b, c⟩ ⟨_, d, e, f⟩ => ⟨_, add_mem a d, by simp [b, e], c.add f⟩) ⟨0, zero_mem _, rfl, .zero⟩ fun v m => ?_
    have h := h.of_induce le_top m
    obtain ⟨φ, un, agree⟩ := exists_unitary T h (wt.induce.of_mem c m)
    exact ⟨φ, un.periodic (isOpen_pre T h.isOpen), real_of_top T h (wt.induce.of_mem c m) un agree ξ, agree⟩
  choose lift eq using T.surjective
  obtain rfl := other.unique (ψ := ∑ g ∈ reps H ⊤, conjugate (lift g) ψ) (.sum fun g _ => by simpa only [eq] using agree.conjugate (lift g)) per'
    (sum_mem fun g _ => conjugate_mem_periodic per _)
  simpa [conjugate, mul_assoc, Z.real_comm, card_reps (relIndex_ne_zero H ⊤), Subgroup.FiniteIndex.index_ne_zero] using e

variable (k) in
def colour : pre T k.fixingSubgroup →ₜ* T.above k :=
  ⟨(Z.phase.comp (Subgroup.subtype _)).codRestrict _ fun g => ⟨Z.pos_phase _, show T.galois (Z.phase g) ∈ k.fixingSubgroup from (galois_phase T g).symm ▸ g.2⟩,
    (Z.continuous_phase.comp continuous_subtype_val).subtype_mk _⟩

omit [NumberField k] [Calculus] [IntegerFacts] [Relations] [Weights] [Earlier T] in
theorem colour_coe (g : T.above k) : colour T k ⟨g, g.2.2⟩ = g :=
  Subtype.ext (show Z.phase g = g by simp [Z.phase_apply, show Z.pos g = 0 from g.2.1])

variable {T} {U : Motive S ι} {π : T.above k →ₜ* unitaryGroup (Fin U.d) ℂ}

omit [Calculus] [IntegerFacts] [Relations] [Weights] [Earlier T] in
theorem IsPartner.roots (h : IsPartner T k.fixingSubgroup w U.char ψ) (tr : ∀ g, (π g).1.trace = ψ g) {p : Nat.Primes} {z} (pos : Z.pos z = Real.log p)
    (e : ∀ j : ℕ, U.char (T.galois (z ^ j)) = size w (z ^ j) * ψ (z ^ j)) (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup) (a : g = Z.phase (z ^ n))
    (b : σ = T.galois (z ^ n)) : (π g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w : ℝ) / 2) : ℝ) : ℂ)) := eq_of_sums fun j => by
  rw [← Real.rpow_pow_comm (by simp), ← radius, ← size_eq pos p.2, ← size_pow, ← eigen_char U.ρ, b,
    ← eigen_of_powers (φ := ψ) (isChar_char U.ρ) (b ▸ σ.2) (by simp only [← pow_mul, e, implies_true]), ← Induction.trace_pow, ← SubmonoidClass.coe_pow,
    ← map_pow, tr, Subgroup.coe_pow, a, ← map_pow, Z.phase_apply, h.real_mul]

variable (T U) in
set_option maxHeartbeats 1800000 in
theorem exists_realises : ∃ w π, T.Realises U w π := by
  obtain ⟨w, -, wt⟩ := PureMotives.exists_weight U.isMotive
  obtain ⟨ψ, h⟩ := exists_isPartner T U.isMotive wt
  obtain ⟨n, π, irr, rfl⟩ := h.unitary
  obtain rfl : U.d = n := by simpa using h.agrees.dim_eq.trans (dim_char (matrices π))
  let i : T.above k →ₜ* pre T k.fixingSubgroup := ⟨Subgroup.inclusion inf_le_right, continuous_inclusion (inf_le_right (a := Z.ker))⟩
  refine ⟨w, π.comp i, PureSystem.hasWeight_iff.2 wt, ⟨irr.1, fun V s => irr.2 V fun g => ?_⟩, (eventually_frobs.1 h.agrees).mono fun p e =>
    (ae_inClass T p).mono fun v m => h.roots (fun g => (char_coe (matrices π) (i g)).symm) (T.pos_θ _) (e _ m)⟩
  convert s (colour T k g) using 4
  change matrices π g = matrices π (⟨_, real_mem_pre T _⟩ * g)
  rw [map_mul, (mem_kernel_char (ρ := matrices π) (g := ⟨_, real_mem_pre T _⟩) irr.semisimple).1
    fun z => (congrArg _ (Z.real_comm _ z).symm).trans (h.real_mul _ z), one_mul]

theorem partner_of_realises (h : T.Realises U w π) : ∃ ψ, IsPartner T k.fixingSubgroup w U.char ψ ∧ ∀ g, (π g).1.trace = ψ g := by
  obtain ⟨ψ, part⟩ := exists_isPartner T U.isMotive (PureSystem.hasWeight_iff.1 h.weight)
  let χ := char (matrices (π.comp (colour T k)))
  have un : IsUnitary (pre T k.fixingSubgroup) χ := ⟨_, π.comp (colour T k),
    ⟨h.irreducible.1, fun V s => h.irreducible.2 V fun g => colour_coe T g ▸ s ⟨g, g.2.2⟩⟩, rfl⟩
  have per := un.periodic (isOpen_pre T k.fixingSubgroup_isOpen)
  refine ⟨ψ, part, fun g => ?_⟩
  obtain ⟨f, le, _, -, lim⟩ := exists_approach T g
  refine .trans (by simp [χ, char_of_mem _ (show g.1 ∈ pre T _ from g.2.2), colour_coe]) (tendsto_nhds_unique_of_eventuallyEq (lim χ per) (lim ψ part.periodic)
    (le (eventually_frobs.2 ?_)))
  filter_upwards [h.roots, eventually_frobs.1 part.agrees, unramified T per, unramified T part.periodic] with p roots agree a b z cls
  obtain ⟨v, ⟨g, i, e⟩, roots, cls⟩ := ((frequently_orbit cls k.fixingSubgroup_isOpen).and_eventually (roots.and (ae_inClass T p))).exists
  suffices χ (T.θ (p, v)) = ψ (T.θ (p, v)) by
    simpa [eq_of_mem_kernel (a e), eq_of_mem_kernel (b e), mul_assoc, un.isIrr.isChar.mem_classes.2 g i, part.unitary.isIrr.isChar.mem_classes.2 g i] using this
  by_cases m : T.θ (p, v) ∈ pre T k.fixingSubgroup; swap
  · rw [un.isIrr.isChar.eq_zero m, part.unitary.isIrr.isChar.eq_zero m]
  have := congrArg Multiset.sum (roots 1 (colour T k ⟨_, m⟩) ⟨_, m⟩ (by rw [pow_one]; rfl) (by rw [pow_one]; rfl))
  rw [Multiset.sum_map_div, Multiset.map_id', ← trace_eq_sum_roots_charpoly, ← trace_eq_sum_roots_charpoly, pow_one, ← radius,
    ← size_eq (T.pos_θ (p, v)) p.2, ← char_coe U.ρ] at this
  exact (char_of_mem _ m).trans (this.trans (div_eq_of_eq_mul (by simp) (by simpa [mul_comm] using! agree _ cls 1)))

theorem every_realises {w : Motive S ι → ℤ} {π : ∀ U : Motive S ι, T.above k →ₜ* unitaryGroup (Fin U.d) ℂ} {p : Nat.Primes} {z}
    (h : ∀ U, T.Realises U (w U) (π U)) (good : S.Good p) (un : ∀ U (g : T.above k), g.1 ∈ T.inertia p → π U g = 1) (cls : T.InClass p z) (U) :
    ∀ (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup), g = Z.phase (z ^ n) → σ = T.galois (z ^ n) →
      (π U g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w U : ℝ) / 2) : ℝ) : ℂ)) := by
  choose ψ part tr using fun U => partner_of_realises (h U)
  have wt (U) := PureSystem.hasWeight_iff.1 (h U).weight
  refine (part U).roots (tr U) (pos_of_inClass cls) (every_good good (fun v m other => ?_) (mem_parts.2 U.char_mem) (wt U) (part U).agrees (part U).periodic cls)
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 (mem_parts.1 m)
  refine ⟨ψ U, (part U).periodic, (wt U).unique other U.isMotive.isIrr ▸ (part U).agrees, fun g i z => ?_⟩
  have mem : g ∈ T.above k := ⟨T.pos_inertia p g i, good.inertia_le (T.galois_inertia p g i)⟩
  by_cases m : z ∈ pre T k.fixingSubgroup
  · have := (tr U (colour T k ⟨z, m⟩ * ⟨g, mem⟩)).symm
    rw [map_mul, un U ⟨g, mem⟩ i, mul_one, tr] at this
    exact (((part U).real_mul ..).symm.trans (congrArg _ (mul_assoc ..).symm)).trans (this.trans ((part U).real_mul ..))
  · rw [(part U).unitary.isIrr.isChar.eq_zero m, (part U).unitary.isIrr.isChar.eq_zero (mt (Subgroup.mul_mem_cancel_right _ mem.2).1 m)]

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Packets/Dimension.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter MeasureTheory Module Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ}

theorem slides_iff [Space T c M] (t : M.t = 0) {φ : Z → ℝ} (m : Measurable φ) (b : IsLocallyBounded φ) :
    T.Slides c (fun ζ => M.form 0 (T.galois ζ)) φ ↔ ∃ ψ : C(Z, ℝ), T.Slide c M (fun _ => ψ) ∧ φ =ᵐ[volume] ψ := by
  rw [← T.slide_iff_slides (φ := fun _ => φ) t]
  refine ⟨fun h => ?_, fun ⟨ψ, h, e⟩ => Space.congr h fun _ => ⟨m, b, e.symm⟩⟩
  obtain ⟨ψ, e⟩ := Space.exists_continuous h
  exact ⟨ψ 0, Space.congr h fun _ => ⟨(ψ 0).2.measurable, Means.locallyBounded (ψ 0).2, e 0⟩, e 0⟩

theorem slides_iff_complex [Space T c M] (t : M.t = 0) {φ : Z → ℂ} (m : Measurable φ) (b : IsLocallyBounded φ) :
    T.Slides c (fun ζ => M.form 0 (T.galois ζ)) (fun ζ => (φ ζ).re) ∧ T.Slides c (fun ζ => M.form 0 (T.galois ζ)) (fun ζ => (φ ζ).im) ↔
      ∃ ψ ∈ (slides T c M).map (.proj 0), φ =ᵐ[volume] ψ := by
  rw [slides_iff T c t (by fun_prop) fun B => (b B).imp fun _ h z l => (Complex.abs_re_le_norm _).trans (h z l),
    slides_iff T c t (by fun_prop) fun B => (b B).imp fun _ h z l => (Complex.abs_im_le_norm _).trans (h z l)]
  refine ⟨fun ⟨⟨x, a, e⟩, y, b, f⟩ => ⟨_, ⟨_, add_mem (mem_slides a) (Submodule.smul_mem _ Complex.I (mem_slides b)), rfl⟩,
    (e.and f).mono fun _ h => by simpa [Complex.ext_iff] using h⟩, ?_⟩
  rintro ⟨_, ⟨Φ, h, rfl⟩, e⟩
  have part (r : ℂ →L[ℝ] ℝ) : ∃ ψ : C(Z, ℝ), T.Slide c M (fun _ => ψ) ∧ r ∘ φ =ᵐ[volume] ψ :=
    ⟨⟨_, r.continuous.comp (h.1 0)⟩, (T.slide_iff_slides t).2 ((T.slide_iff_slides t).1 (h.2 r.toLinearMap)), e.fun_comp r⟩
  exact ⟨part Complex.reCLM, part Complex.imCLM⟩

variable [Calculus] [IntegerFacts] [Relations] [Weights] [Earlier T]

theorem slides_eq [Space T c M] (of : M.IsModuleOfSystem S) (t : M.t = 0) {w : Motive S ι → ℤ} {ψ : Motive S ι → Z → ℂ} (wt : ∀ U, OfWeight U.char (w U))
    (h : ∀ U, IsPartner T k.fixingSubgroup (w U) U.char (ψ U)) :
    M.s ≤ finrank ℂ (slides T c M) ∧ (slides T c M).map (.proj 0) = ⨆ U, translates ⊤ fun z => size (w U) z * ψ U z := by
  classical
  have := Earlier.means (T := T) c (IntegerFacts.integral of t)
  obtain ⟨_, le⟩ := finrank_slides T c M
  let Φ (U z) := size (w U) z * ψ U z
  have irr (U) : IsIrr (pre T k.fixingSubgroup) (Φ U) := (h U).unitary.isIrr.twist ⟨⟨fun z => size (w U) z, by simp [size]⟩, by simp [size_mul]⟩
  have agree (U) : Matches T 0 U.char (Φ U) := Eventually.mono (h U).agrees fun z e j => by simp only [e]; simp [Φ, size]
  have sub : ⨆ U, translates ⊤ (Φ U) ≤ (slides T c M).map (.proj 0) := iSup_le fun U => translates_le.2 fun z _ => by
    obtain ⟨P, has⟩ := exists_hasPacket T U.isMotive (wt U)
    have := slides_of_tendsToZeroInMeanSquare T c U.char_mem (wt U) ((S.relations ι).spans of t _ U.char_mem) rfl has.periodic has.fades
    rw [has.agrees.unique (h U).agrees has.periodic (h U).periodic] at this
    exact ⟨_, slides_translate (mem_slidingSubmodule.1 this) z, by simp [Φ]⟩
  choose U eq using fun u : parts k.fixingSubgroup (S.char ι) => Links.mem_pieces.1 (mem_parts.1 u.2)
  have := Submodule.finiteDimensional_of_le sub
  have big : M.s ≤ finrank ℂ ↥(⨆ U, translates ⊤ (Φ U)) := by
    refine le_of_eq_of_le ((finrank_finset (X := Finset.univ.image fun u => Φ (U u)) (Finset.forall_mem_image.2 fun _ _ => irr _)).trans ?_).symm
      (Submodule.finrank_mono (translates_le.2 fun g m => ?_))
    · rw [Links.s_eq of ι, index_pre, ← Finset.sum_coe_sort (parts ..), Finset.sum_image fun u _ v _ e => Subtype.ext <| by
        simpa only [eq] using (agree (U u)).inj (by rw [show Φ (U u) = _ from e]; exact agree (U v)) (U u).isMotive.mem_adic (U v).isMotive.mem_adic]
      simp only [← (agree _).dim_eq, eq]
    exact sum_mem (S := (⨆ U, translates ⊤ (Φ U)).comap (.funLeft ℂ ℂ (· * g)))
      (Finset.forall_mem_image.2 fun u _ => Submodule.mem_iSup_of_mem (U u) (translate_mem _ m))
  have := Submodule.finrank_map_le (.proj 0) (slides T c M)
  exact ⟨(big.trans (Submodule.finrank_mono sub)).trans this, (Submodule.eq_of_le_of_finrank_le sub ((this.trans le).trans big)).symm⟩

theorem theorem2 (of : M.IsModuleOfSystem S) (t : M.t = 0) (top : k.fixingSubgroup = ⊤) : T.SlidingFunctionCoherence S c fun ζ => M.form 0 (T.galois ζ) := by
  have := Earlier.space (T := T) c (IntegerFacts.integral of t)
  refine ⟨Earlier.coherence c (IntegerFacts.integral of t), ?_, fun ι w π Φ h eq φ m b => ?_⟩
  · obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
    choose w _ wt using fun U : Motive S ι => PureMotives.exists_weight U.isMotive
    choose ψ h using fun U : Motive S ι => exists_isPartner T U.isMotive (wt U)
    obtain ⟨𝒮, _, le, mem⟩ := Space.finrank_le (T := T) (c := c) (M := M)
    have : Unique M.TypeIndex := ⟨⟨0⟩, fun i => Fin.ext (by have := i.2; simp; omega)⟩
    let e := LinearEquiv.funUnique M.TypeIndex ℝ C(Z, ℝ)
    refine ⟨𝒮.map e.toLinearMap, inferInstance, ?_, fun φ m b => (slides_iff T c t m b).trans
      (exists_congr fun ψ => and_congr_left' ((Submodule.mem_map_equiv 𝒮 (e := e)).trans (mem _)).symm)⟩
    rw [e.finrank_map_eq, le.antisymm ((slides_eq T c of t wt h).1.trans (finrank_slides_le mem).2), Links.s_eq of ι, Links.finrank_entries ι,
      Subgroup.index_eq_one.2 top, one_mul]
  choose ψ part tr using fun U => partner_of_realises (h U)
  have eq (U z) : size (w U) z * ψ U z = Φ U z := by
    have := eq U (Z.pos z) ⟨Z.phase z, by simp [Frobenius.above, top]⟩
    rw [Z.real_mul_phase, tr] at this
    exact (this.trans (congrArg _ ((part U).real_mul ..))).symm
  rw [slides_iff_complex T c t m b, (slides_eq T c of t (fun U => PureSystem.hasWeight_iff.1 (h U).weight) part).2]
  simp only [eq, translates, ← Submodule.span_iUnion]
  congr! 5; ext; simp [eq_comm]

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Packets/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Packets Filter Topology Set Matrix
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} [GaussianFoundations.SlidingFunctions.Systems.Calculus] [IntegerFacts] [Weights]

variable (S ι) in
theorem Packets.exists_neat_div_norm_mem : ∃ N ≤ k.fixingSubgroup, IsOpen (N : Set GalQ) ∧ ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ N → ∃ B : Submonoid ℂ, HasNoRootOfUnityRatio B ∧
    ∀ a ∈ eigen (S.char ι) (T.galois z), a ≠ 0 ∧ a / ‖a‖ ∈ B := by
  have cyc := (IsSystem.unit (ι := ι) k.fixingSubgroup_isOpen).twist 1
  obtain ⟨N, le, o, -, A, neat, small⟩ := exists_neat_open_subgroup ((S.isSystem ι).add cyc)
  refine ⟨N, le, o, eventually_frobs.2 ((Rankin.eventually_good S).mono fun p good z cls m => ?_)⟩
  have frob := isFrobMod_of_inClass cls
  have small := small _ m
  simp only [(S.isChar ι).eigen_add (le m) cyc.isChar, Multiset.mem_add] at small
  obtain ⟨B, neat, mem⟩ := div_norm_mem_of_neat neat p.2 (small _ (.inr (by
    rw [eigen_eq (s := {(p : ℂ)}) fun j => by
      rw [Pi.mul_apply, map_pow]; simp [pow_mem (le m), Operations.cyclo_frob p.2 good.ne frob]]
    simp)))
  refine ⟨B, neat, fun a e => ⟨((S.isChar ι).mem_eigen_dual (le m) e).1, ?_⟩⟩
  obtain ⟨u, i, f⟩ := Multiset.mem_bind.1 ((S.isChar ι).eigen_eq_bind (le m) ▸ e)
  obtain ⟨w, pos, wt⟩ := PureMotives.exists_weight ⟨_, S.isSystem ι, i⟩
  lift w to ℕ using pos
  rw [← pow_one (T.galois z)] at e f
  have j := pow_mem (le m) 1
  exact mem a (fun τ => small _ (.inl (by simpa using Rankin.map_mem_eigen good frob j e τ))) (Rankin.isIntegral_eigen good frob j e) w
    (by simp [PureSystem.norm_eigen i wt good frob j a f, radius_sq])

variable [Relations] [Earlier T]

theorem Packets.connected {w : Motive S ι → ℤ} {π : ∀ U : Motive S ι, T.above k →ₜ* unitaryGroup (Fin U.d) ℂ} (h : ∀ U, T.Realises U (w U) (π U)) :
    ∃ N : Subgroup GalQ, IsOpen (N : Set GalQ) ∧ N ≤ k.fixingSubgroup ∧ IsPreconnected ((fun g U => π U g) '' {g | T.galois g.1 ∈ N}) := by
  obtain ⟨N, le, o, neat⟩ := exists_neat_div_norm_mem T S ι
  choose ψ part tr using fun U => partner_of_realises (h U)
  have wt (U) := PureSystem.hasWeight_iff.1 (h U).weight
  have agree : ∀ᶠ z in cofiniteFrobeniusFilter T, ∀ U (j : ℕ), U.char (T.galois (z ^ j)) = size (w U) (z ^ j) * ψ U (z ^ j) := by
    choose U eq using fun u : parts k.fixingSubgroup (S.char ι) => Links.mem_pieces.1 (mem_parts.1 u.2)
    filter_upwards [eventually_all.2 fun u => (part (U u)).agrees] with z all V
    obtain ⟨U, e, h⟩ : ∃ U : Motive S ι, U.char = V.char ∧ ∀ j : ℕ, U.char (T.galois (z ^ j)) = size (w U) (z ^ j) * ψ U (z ^ j) :=
      ⟨_, eq ⟨_, mem_parts.2 V.char_mem⟩, all _⟩
    have same := (e ▸ wt U).unique (wt V) V.isMotive.isIrr
    have other := (part U).agrees
    rw [e, same] at h other
    rwa [other.unique (part V).agrees (part U).periodic (part V).periodic] at h
  have : CompactSpace (T.above k) := isCompact_iff_compactSpace.1 <|
    Z.isCompact_ker.inter_right (Subgroup.isClosed_of_isOpen _ (isOpen_pre T k.fixingSubgroup_isOpen))
  let G := (pre T N).subgroupOf (T.above k)
  refine ⟨N, o, le, preconnected_of_powers (K := G.map (.pi fun U => (π U).toMonoidHom))
    (((Subgroup.isClosed_of_isOpen _ (isOpen_pre T o)).preimage continuous_subtype_val).isCompact.image (continuous_pi fun U => (π U).continuous)) ?_⟩
  rintro e pos _ ⟨g, m, rfl⟩
  obtain ⟨f, _, late, gal, lim⟩ := exists_approach_in T k.fixingSubgroup_isOpen ⟨g, g.2.2⟩
  have lim (U) := lim ((π U).comp (colour T k)) ⟨(h U).irreducible.1, fun V s => (h U).irreducible.2 V fun g => colour_coe T g ▸ s ⟨g, g.2.2⟩⟩
  rw [← colour_coe T g]
  refine isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.2 lim) (f := fun z U => π U (colour T k z)) ?_
  filter_upwards [late.eventually neat, late.eventually agree, gal (o.mem_nhds m),
    late.eventually (eventually_frobs.2 ((Rankin.eventually_good S).mono fun p good z cls => (⟨p, good, cls⟩ : ∃ p : Nat.Primes, S.Good p ∧ T.InClass p z)))]
    with z neat agree m ⟨p, good, cls⟩
  obtain ⟨B, neat, mem⟩ := neat m
  obtain ⟨f, _, lim⟩ := exists_roots neat ((eigen (S.char ι) (T.galois z)).finite_toSet.image fun a : ℂ => a / ‖a‖)
    (forall_mem_image.2 fun a i => ⟨(mem a i).2, by simp [(mem a i).1]⟩) pos
  refine mem_closure_of_tendsto (f := fun n => ((fun U => π U (colour T k z)) ^ n) ^ e) (b := f) (tendsto_pi_nhds.2 fun U => tendsto_powers_of_roots fun a i => lim a ?_)
    (.of_forall fun n => mem_image_of_mem _ (pow_mem (Subgroup.mem_map_of_mem _ (x := colour T k z) (show T.galois (Z.phase z) ∈ N by simpa using m)) n))
  rw [(part U).roots (tr U) (pos_of_inClass cls) (agree U) 1 _ ⟨_, z.2⟩ (by rw [pow_one]; rfl) (by rw [pow_one]; rfl), ← eigen_char] at i
  obtain ⟨a, j, rfl⟩ := Multiset.mem_map.1 i
  refine ⟨a, Rankin.mem_eigen (S.isChar ι) U.char_mem z.2 j, ?_⟩
  simp [PureSystem.norm_eigen U.char_mem (wt U) good (isFrobMod_of_inClass cls) (pow_mem (x := T.galois z) z.2 1) a (by simpa using j), radius]

instance Tower.hasPackets : HasPackets T where
  theorems := ⟨exists_realises T, fun S _ c _ pos basis => by
    obtain ⟨M, of, t, rfl, e⟩ := Links.exists_coefs_of_basis pos basis
    exact eq_of_heq e ▸ theorem2 T c of t IntermediateField.fixingSubgroup_bot⟩
  every := every_realises
  connected := Packets.connected T

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Values/Crossing/Congruence.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Crossing
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window log_prime_pos)
open Marks (MeanLE)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h ξ d : ℝ} {n : ℕ} {p : Nat.Primes}

theorem meanLE_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f φ} (h : MeanLE μ d f)
    (m : MeasurePreserving φ ν μ) : MeanLE ν d fun x => f (φ x) :=
  let ⟨η, i, j, k⟩ := h
  ⟨η ∘ φ, m.integrable_comp_of_integrable i, (integral_map m.aemeasurable (m.map_eq ▸ i.1)).ge.trans (m.map_eq ▸ j), m.quasiMeasurePreserving.ae k⟩

variable (D) in
abbrev onPrime (p : Nat.Primes) : Measure (PrimePlace L) := (placesOver D p).map (Prod.mk p)

@[simp] theorem integral_onPrime (f : PrimePlace L → ℝ) : ∫ ω, f ω ∂onPrime D p = ∫ v, f (p, v) ∂placesOver D p :=
  (measurableEmbedding_prodMk_left p).integral_map f

instance : IsProbabilityMeasure (onPrime D p) := ⟨by simp [Measure.map_apply measurable_prodMk_left]⟩

theorem excess_pair_le {ω} (o : A.At ω) (ph : 0 < h) (l : h ≤ A.R) (X z τ) (k : ℕ) :
    letI a := D.thick (h / 4) (Z.pos z - A.t) ω
    letI z' := z * A.C.frob ω ^ k
    exc (redAt ω.2 a (A.Y z τ)) (redAt ω.2 a (A.Y z' τ)) ≤
      2 * (surplus A h z X (A.Y z τ) + surplus A h z' X (A.Y z' τ) + (rk (A.Y z τ) - filled A h X ω.2 a z)) := by
  have c := (o.crosses (u := 3 / 4 * h) (d := h / 4) (by positivity) (by positivity) (by linarith) l z k).le o.regular (Marks.thick_pos o.1 (by positivity) _)
  generalize D.thick _ _ ω = a, z * A.C.frob ω ^ k = z' at c ⊢
  have e := (excess_redAt_le ω.2 a ..).trans ((excess_mono₃ le_rfl (sup_le_sup_left (A.K_le_K' (u := 3 / 4 * h) (by positivity) (by linarith) l z') _)).trans
    (exc_sup_eq_mul_surplus (X := X) ph l (A.on_Y z' τ)).le)
  have rN := A.rk_K' (h := 3 / 4 * h) (by positivity) (by linarith) z'; have oN := A.on_K' (3 / 4 * h) z'
  generalize A.K' _ z' = N at c e rN oN
  rw [redAt_sup_indep ⟨_, A.on_Y .., oN⟩] at e
  have lies (z) := on_redAt (v := ω.2) (a := a) (A.on_Y z τ)
  have pμ := mul_pos ph A.μ_pos
  have one : exc (redAt ω.2 a (A.Y z τ)) (redAt _ _ X ⊔ redAt _ _ (A.K h z)) ≤
      h * A.μ * (surplus A h z X (A.Y z τ) + (rk (A.Y z τ) - filled A h X ω.2 a z)) := by
    grw [filled_eq ph l, surplus, share, exc, exc, exc, sup_left_comm, ← sup_assoc, rk_mono (sup_le_sup_right ((redAt ω.2 a).sup_le X (A.Y z τ)) _), rk_mono ((redAt ω.2 a).sup_le (X ⊔ A.Y z τ) (A.K h z))]
    simp only [Spec.rk_eq, A.rk_K ph.le l, sub_sub_cancel]; have := A.μ_pos; field_simp; linarith
  have t := excess_triangle₄ (redAt ω.2 a (A.Y z τ)) (redAt _ _ X ⊔ redAt _ _ (A.K h z)) (redAt _ _ (A.Y z' τ) ⊔ redAt _ _ N)
  grw [one, excess_sup_le₂, e, excess_eq_zero₂.2 (le_sup_of_le_right c), exc, ← sup_assoc, A.rk_sup_red ((On _).sup (lies z) (lies z')) oN, A.rk_sup_red (lies z') oN, rN] at t
  have two := mul_le_mul_of_nonneg_right (show A.μ ≤ 3 / 2 * A.μ' by nlinarith only [A.μ_le, A.small, A.μ'_pos])
    (exc_nonneg (redAt ω.2 a (A.Y z τ)) (redAt ω.2 a (A.Y z' τ)))
  unfold exc at two ⊢
  exact le_of_mul_le_mul_left (by linear_combination 2 * t + h * two) pμ

theorem Grid.crossing (G : Grid A n) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R ^ 7 ≤ exp ξ) (g : p ∈ A.C.good)
    (fills : ∀ i, Fills A h ξ p (G.τ i) (G.r i) (n : ℝ)⁻¹) (H : ∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D A.Y A.C.frob (window D 1 P) h A.t ξ' ≤ d) (k : ℕ) :
    defect D A.Y (A.C.frob · ^ k) (onPrime D p) (h / 4) A.t ξ ≤ 16 / 3 * d + 104 * (A.b / n) := by
  choose F Ξ low fills using fills
  have pn := G.pos; have := A.b_pos; have := A.C.measurable_frob; have pε := A.ε_pos; have ph := (inv_pos.2 A.R_pos).trans_le m.1
  have l : h ≤ A.R := by linarith [m.2]
  have mean (ξ') (j : ξ ≤ ξ') := G.mean_surplus low m (by linarith [m.1, A.le_pow 7, exp_le_exp.2 j]) (H ξ' j)
  have snd := measurePreserving_snd (μ := placesOver D p) (ν := onBand Z ξ)
  have up := meanLE_comp (mean (ξ + k * log p) (by have := log_prime_pos p; simp; positivity)) <| measurePreserving_snd.comp <|
    (MeasurePreserving.id (placesOver D p)).skew_product (μc := onBand Z ξ) (g := fun v z => z * A.C.frob (p, v) ^ k) (measurable_snd.mul ((A.C.measurable_frob.comp ((measurable_prodMk_left (x := p)).comp measurable_fst)).pow_const k))
      (.of_forall fun v => by simpa [A.C.pos_frob] using (preserving_mul (A.C.frob (p, v) ^ k) ξ).map_eq)
  have rest (i) : MeanLE ((placesOver D p).prod (onBand Z ξ)) (2 / n) fun x =>
      rk (A.Y x.2 (G.τ i)) - filled A h (Ξ i) x.1 (D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1)) x.2 := by
    obtain ⟨S, s, v, k⟩ := ((G.level i).rk_eq f).exists_set
    refine ((meanLE_comp ((MeanLE.const _ (G.r i + A.ε)).add (.of ((integrable_const 1).indicator s))) snd).add
      (.of (integrable_filled (X := Ξ i) ph l).neg)).mono ?_ (.of_forall fun x => add_le_add_left ?_ _)
    · grw [integral_indicator_const _ s, smul_eq_mul, v, integral_neg', ← fills i, probReal_univ, div_eq_mul_inv]
      nlinarith only [A.small, pε, show 2 * A.ε ≤ (n : ℝ)⁻¹ by grw [G.small]; field_simp; linarith [G.big]]
    by_cases e : x.2 ∈ S
    · rw [indicator_of_mem e]; linarith [(G.level i).mem.1, rk_le_one (A.Y x.2 (G.τ i))]
    · rw [indicator_of_notMem e]; linarith [le_of_abs_le (k _ e)]
  have i : Integrable (fun x => flagDist x.1 (D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1)) (A.Y x.2) (A.Y (x.2 * A.C.frob (p, x.1) ^ k)))
    ((placesOver D p).prod (onBand Z ξ)) :=
    ((A.bddFlags_Y.comp measurable_snd).flagDist (A.bddFlags_Y.comp (measurable_snd.mul ((A.C.measurable_frob.comp ((measurable_prodMk_left (x := p)).comp measurable_fst)).pow_const k)))
      measurable_fst (measurable_thick_comp (D := D) (measurable_const (a := h / 4)) ((Z.measurable_pos.comp measurable_snd).sub_const A.t) ((measurable_prodMk_left (x := p)).comp measurable_fst))).integrable
  simp only [defect, integral_onPrime]
  refine (integral_prod_symm _ i).ge.trans (MeanLE.integral_le ((((((meanLE_comp (mean ξ le_rfl) snd).add up).add
    ((MeanLE.sum (.range n) rest).mul (c := A.b / n) (by positivity))).add (.const _ (A.b / n))).mul (c := 8) (by simp)).mono ?_
    (Measure.quasiMeasurePreserving_fst.ae (A.ae_at g) |>.mono fun x o => ?_)) i)
  · rw [probReal_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ pn.ne']; linarith
  have e := (abs_le.1 (G.flagDist_near o.regular (Marks.thick_pos o.1 (div_pos ph four_pos) (Z.pos x.2 - A.t)) x.2 (x.2 * A.C.frob (p, x.1) ^ k))).2
  grw [Finset.sum_le_sum fun i _ => excess_pair_le o ph l (Ξ i) x.2 (G.τ i) k, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at e
  dsimp only [Function.comp] at e ⊢; linarith

theorem stage_crossing (l : A.HasLevels) (big : (100 : ℝ) ≤ n) (small : A.ε ≤ ((n : ℝ) ^ 3)⁻¹) (m : h ∈ Icc (n : ℝ)⁻¹ n) (f : A.R ^ 20 ≤ exp ξ)
    (g : p ∈ A.C.good) (c : A.R ^ 6 ≤ log p ∨ A.Tiles ∧ log p * A.ε ≤ ((n : ℝ) ^ 3)⁻¹ ∧ 2 * h * log p + 4 * A.b ≤ A.w)
    (H : ∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D A.Y A.C.frob (window D 1 P) h A.t ξ' ≤ d) (k : ℕ) :
    defect D A.Y (A.C.frob · ^ k) (onPrime D p) (h / 4) A.t ξ ≤ 16 / 3 * d + 104 * (A.b / n) := by
  have pn : (0 : ℝ) < n := by linarith
  have ph := (inv_pos.2 pn).trans_le m.1; have pε := A.ε_pos; have := A.R_pos
  obtain ⟨G⟩ := exists_grid l big (by grw [small]; field_simp; linarith)
  have nR : 2 * n ≤ A.R := le_trans (by field_simp; nlinarith) ((inv_le_inv₀ A.R_pos (by positivity)).1 (A.inv_le.trans small))
  have mem : h ∈ Icc A.R⁻¹ (A.R / 2) := ⟨(inv_anti₀ pn (by linarith)).trans m.1, by linarith [m.2]⟩
  refine G.crossing mem ((A.pow_le 7 20).trans f) g (fun i => ?_) H k
  obtain c | ⟨tiles, e, w⟩ := c
  · exact (fills_large (G.level i) ⟨mem.1, by linarith [m.2]⟩ ((A.le_pow 20).trans f) c).mono (by grw [small, ← m.1]; field_simp; nlinarith)
  refine (fills_small (G.level i) tiles mem ?_ ?_ g w).mono (le_of_eq_of_le (b := 8 * (log p * A.ε) * (22 + 8 / h)) (by ring) ?_)
  · grw [exp_sub, ← f, exp_one_lt_three]; field_simp; linarith [A.gap 0 10]
  · rw [← one_div, le_div_iff₀ pε]; exact e.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  · grw [e, ← m.1]; field_simp; nlinarith

end GaussianFoundations.SlidingFunctions.Cells.Crossing
end
end

-- SlidingFunctions/Values/ReducedFlags/CommonFlag.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Value
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window log_prime_pos)
open Marks (Term)
open RampLaws (hat)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (A : Stage D Z) {h P s s' b ξ : ℝ} {z : Z} {n : ℕ}
  {τ r : ℕ → ℝ} {β : Type*} [Lattice β] [BoundedOrder β] [RankLattice β] {Φ : Flag.Map (L.Sub Unit) β}

theorem share_near {L : Lin} [Ranked L] {K N : L.Sub Unit} {e : ℝ} (l : K ≤ N) (p : rk N < 1) (q : 0 ≤ e) (h : 1 - rk K ≤ (1 + e) * (1 - rk N)) (X) :
    |share N X - share K X| ≤ e := by
  have a : exc X N ≤ exc X K := excess_mono₃ le_rfl l
  have b := excess_triangle₄ X N K; have c := rk_mono l
  have f {N : L.Sub Unit} (p : rk N < 1) : exc X N = share N X * (1 - rk N) := (div_mul_cancel₀ _ (sub_pos.2 p).ne').symm
  rw [f p, f (c.trans_lt p)] at a b; rw [excess_of_ge₂ l] at b
  refine abs_le.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_right ?_ (sub_pos.2 p) <;> nlinarith [share_nonneg K X, share_le_one K X]

def Spanned (h : ℝ) (z : Z) (P s : ℝ) (X : L.Sub Unit) (U : ∀ ω, A.Red h z ω) : Prop :=
  ∃ E : Term {p : _ × _ // A.Maps h z P p.1 p.2}, E.size ≤ s ∧ X ≤ E.eval (·.1.1 ⊔ A.K h z) ∧ ∀ ω, E.eval (·.1.2 ω) ≤ U ω

structure Row (Φ : Flag.Map (L.Sub Unit) β) (b : ℝ) (n : ℕ) (τ : ℕ → ℝ) (h : ℝ) (z : Z) (P : ℝ) (F : L.SubspaceFlag) (U : PrimePlace L → L.SubspaceFlag) : Prop where
  left : F.LawSupportedIn (Icc (-b) b)
  right (ω) : (U ω).LawSupportedIn (Icc (-b) b)
  mean (ω) : (U ω).mean = 0
  spanned (k) : Spanned A h z P (2 * n) (F (τ k)) fun ω => A.red h z ω (U ω (τ k))
  lower : ∀ k < n, Nearly (window D 1 P) A.ε fun ω => rk (U ω (τ k)) ≤ rk (Φ (F (τ k))) + (n : ℝ)⁻¹

structure Reads (Φ : Flag.Map (L.Sub Unit) β) (b : ℝ) (n : ℕ) (τ : ℕ → ℝ) (h : ℝ) (z : Z) (P : ℝ) : Prop where
  grid : Grid b n τ
  allows : A.Allows h (Z.pos z) P
  small : A.ε ≤ (1000 * n ^ 3 : ℝ)⁻¹
  top : rk (⊤ : β) = 1
  rk_le (X) : rk (Φ X) ≤ share (A.K h z) X + 3 * A.ε

variable {A}

namespace Spanned
variable {X Y : L.Sub Unit} {U V : ∀ ω, A.Red h z ω}

theorem of_maps (m : A.Maps h z P X U) : Spanned A h z P 1 X U := ⟨.leaf ⟨(X, U), m⟩, le_rfl, le_sup_left, fun _ => le_rfl⟩
theorem mono (m : Spanned A h z P s X U) (a : s ≤ s') (b : Y ≤ X) (c : ∀ ω, U ω ≤ V ω) : Spanned A h z P s' Y V :=
  m.imp fun _ k => ⟨k.1.trans a, b.trans k.2.1, fun ω => (k.2.2 ω).trans (c ω)⟩
theorem sup : Spanned A h z P s X U → Spanned A h z P s' Y V → Spanned A h z P (s + s') (X ⊔ Y) fun ω => U ω ⊔ V ω :=
  fun ⟨E, a, b, c⟩ ⟨F, d, e, f⟩ => ⟨.sup E F, add_le_add a d, sup_le_sup b e, fun ω => sup_le_sup (c ω) (f ω)⟩

theorem rk_le (m : Spanned A h z P s X U) (l : s ≤ 4 * n) (c : Reads A Φ b n τ h z P) :
    Nearly (window D 1 P) (12 * n * A.ε) fun ω => rk (Φ X) ≤ rk (U ω) + (n : ℝ)⁻¹ := by
  obtain ⟨E, a, x, u⟩ := m
  have one := c.grid.one_le; have := A.ε_pos
  have e : 12 * (4 * n) * A.ε + 3 * A.ε ≤ (n : ℝ)⁻¹ := by grw [c.small]; field_simp; nlinarith
  refine (Maps.le_rk c.allows (fun p : {p : _ × _ // A.Maps h z P p.1 p.2} => p.2) E ?_).mono (by grw [a, l]; linarith) fun ω k => ?_
  · grw [a, l, ← (inv_le_inv₀ A.R_pos (by positivity)).1 (A.inv_le.trans c.small)]; linarith [le_self_pow₀ one three_ne_zero]
  · grw [c.rk_le, share_mono x, ← shares_eq, k, rk_mono (u ω), a, l, add_assoc, e]

end Spanned

variable {F G : L.SubspaceFlag} {U V : PrimePlace L → L.SubspaceFlag}

theorem Row.like (w : Row A Φ b n τ h z P F U) (c : Reads A Φ b n τ h z P) :
    Nearly (window D 1 P) 0.02 fun ω => Like b n τ (F.map Φ) (hat ω.2 (D.thick h (Z.pos z - A.t) ω) (U ω)) := by
  have one := c.grid.one_le
  refine (Nearly.all (.range n) fun k m => ((w.spanned k).rk_le (by linarith) c).and (w.lower k (by simpa using m))).mono
    (by grw [c.small, Finset.card_range]; field_simp; nlinarith) fun ω k => ⟨w.left.map _, (w.right ω).map _, by simp [w.mean], fun i m => ?_⟩
  have := k i (by simpa); simp [abs_le] at this ⊢; constructor <;> linarith

theorem Row.closer (u : Row A Φ b n τ h z P F U) (v : Row A Φ b n τ h z P G V) (c : Reads A Φ b n τ h z P) {η : ℝ} (e : η ∈ Icc 0 1)
    (l : 304 * (b ^ 2 / n) ≤ η ^ 2) : Nearly (window D 1 P) 0.1 fun ω => letI r := hat ω.2 (D.thick h (Z.pos z - A.t) ω)
      pair (r (U ω)) (r (V ω)) ≤ pair (centre (F.map Φ)) (centre (G.map Φ)) + η ∧ d2 (centre (F.map Φ)) (centre (G.map Φ)) ≤ d2 (r (U ω)) (r (V ω)) + η := by
  have one := c.grid.one_le
  refine (((u.like c).and (v.like c)).and (Nearly.all (.range n) fun k _ => Nearly.all (.range n) fun i _ =>
    ((u.spanned k).sup (v.spanned i)).rk_le (by linarith) c)).mono (by grw [c.small, Finset.card_range]; field_simp; norm_num) fun ω k => ?_
  have := c.grid.closer c.top (by simp) k.1.1 k.1.2 fun i a j d => (rk_mono (Φ.le_sup ..)).trans (k.2 i (by simpa) j (by simpa))
  refine ⟨by nlinarith [e.1, e.2, this.1], le_of_sq_le_sq ?_ (add_nonneg (d2_nonneg ..) e.1)⟩
  grw [this.2, l, add_sq]; simp [mul_nonneg, e.1]

theorem Reads.row_flag (c : Reads A Φ b n τ h z P) (s : F.LawSupportedIn (Icc (-b) b)) (m : F.mean = 0) (e : ∀ t, rk (Φ (F t)) = rk (F t))
    (k : ∀ t, A.Matches h z P (F t) (A.red h z · (F t))) : Row A Φ b n τ h z P F fun _ => F :=
  ⟨s, fun _ => s, fun _ => m, fun _ => (Spanned.of_maps (k _).toMaps).mono (by linarith [c.grid.one_le]) le_rfl fun _ => le_rfl,
    fun _ _ => .of_forall (by simp [e]) A.ε_pos.le⟩

theorem row_values {X : ℕ → L.Sub Unit} (x : ∀ k, A.Level (τ k) (r k) (X k)) (l : A.b ≤ b) (s : F.LawSupportedIn (Icc (-b) b))
    (f : ∀ t, F t = if t ≤ -b then ⊤ else ((Finset.range n).filter (t ≤ τ ·)).sup X) (a : A.Allows h ξ P) :
    Nearly (onBand Z ξ) (4 * n * A.ε) fun z => ∀ {β : Type*} [Lattice β] [BoundedOrder β] [RankLattice β] {Φ : Flag.Map (L.Sub Unit) β},
      Reads A Φ b n τ h z P → ∀ γ ∈ Aut.on (L := L) A.S, (∀ k < n, r k + A.ε ≤ rk (Φ (γ • X k)) + (n : ℝ)⁻¹) →
        Row A Φ b n τ h z P (γ • F) fun ω => γ • A.Y (z * A.C.frob ω) := by
  have := A.R_pos
  have e : A.R ^ 7 ≤ exp (ξ + P) := by grw [exp_add, ← a.low, ← a.far]; field_simp; exact one_le_pow₀ A.one_le_R
  have sY (z) := (A.cellLawSupportedInIcc z).mono (Icc_subset_Icc (neg_le_neg l) l)
  refine (Nearly.all (.range n) fun k _ => ((x k).maps a (one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans e))).and
    (A.translates (ξ := ξ) a.far' fun _ j => (x k).rk_eq (by grw [j, e]))).mono (by simp; linarith) ?_
  intro z good β _ _ _ Φ c γ o lower
  refine ⟨by simpa, by simp [sY], by simp [A.mean_Y], fun k => ?_, fun k m => (good k (by simpa)).2.imp fun ω j => ?_⟩
  · have one := c.grid.one_le
    rw [Aut.smul_apply, f]; split_ifs with t
    · exact (Spanned.of_maps (c.allows.constant (On _).top Neutral.top z).toMaps).mono (by linarith) le_top fun ω =>
        (redAt _ _).mono (by simp [top_le_iff.1 ((lawSupportedIn_Icc_iff.1 (sY (z * A.C.frob ω))).1.ge.trans (Flag.step_le _ t))])
    have key (S : Finset ℕ) (m : ∀ i ∈ S, i ∈ Finset.range n ∧ τ k ≤ τ i) :
        Spanned A h z P (S.card + 1) (γ • S.sup X) fun ω => A.red h z ω (γ • A.Y (z * A.C.frob ω) (τ k)) := by
      induction S using Finset.cons_induction with
      | empty => exact (Spanned.of_maps (c.allows.constant (On _).bot Neutral.bot z).toMaps).mono (by simp) (by simp) (by simp [Stage.red])
      | cons i S new ih =>
        rw [Finset.forall_mem_cons] at m
        exact ((Spanned.of_maps ((good i m.1.1).1 γ o)).sup (ih m.2)).mono (by simp [add_comm, new]) (by simp) fun ω =>
          sup_le ((redAt _ _).mono (by simpa using Flag.step_le _ m.1.2)) le_rfl
    exact (key _ fun _ => Finset.mem_filter.1).mono (by grw [Finset.card_filter_le]; simp; linarith) le_rfl fun _ => le_rfl
  · have : γ • X k ≤ (γ • F) (τ k) := by rw [Aut.smul_apply, Aut.smul_le_smul, f]; split_ifs; exacts [le_top, Finset.le_sup (by simpa)]
    grw [← rk_mono (show Φ (γ • X k) ≤ Φ ((γ • F) (τ k)) from Φ.mono' this), ← lower k m]; simp; linarith [le_of_abs_le j]

structure IsJets (Φ : Flag.Map (L.Sub Unit) β) (T : Set Site) (v : L.Place) (a : ℝ) (K : L.Sub Unit) : Prop where
  rk_eq (X) : rk (Φ X) = share (redAt v a K) (redAt v a X)
  rk_on {X} : On Tᶜ X → rk (Φ X) = rk X
  sup {X Y} : Neutral X → Neutral Y → Φ (X ⊔ Y) = Φ X ⊔ Φ Y
  joint_on {y z : L.SubspaceFlag} : y.In (On Tᶜ ·) → z.In (On Tᶜ ·) → joint (y.map Φ) (z.map Φ) = joint (hat v a y) (hat v a z)
  rk_smul {γ : Aut L} (X) : γ ∈ Aut.on Tᶜ → rk (Φ (γ • X)) = rk (Φ X)
  joint_smul {γ : Aut L} (y z : L.SubspaceFlag) : γ ∈ Aut.on Tᶜ → joint ((γ • y).map Φ) ((γ • z).map Φ) = joint (y.map Φ) (z.map Φ)

theorem isJets {T v a} {K : L.Sub Unit} (o : On T K) (p : rk K < 1) {f : Flag.Map ((Loc v a).Sub Unit) β} (r : ∀ X, rk (f X) = share (redAt v a K) X)
    (s : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y) : IsJets (f.comp (redMap v a)) T v a K := by
  replace o : On Tᶜᶜ K := by simpa
  have inf (X Y) : rk (f X ⊓ f Y) = rk (f X) + rk (f Y) - rk (f (X ⊔ Y)) := by rw [s]; linarith [rk_sup_add_inf (f X) (f Y)]
  have same {U} (u : On Tᶜ U) : rk (f U) = rk U := by rw [r, share, excess_eq_rank_sub_rank_inf₂, rk_inf_redAt u o, Spec.rk_eq, div_eq_iff (sub_pos.2 p).ne']; ring
  have act {γ : Aut L} (g : γ ∈ Aut.on Tᶜ) (U) : rk (f (γ • U)) = rk (f U) := by
    simp only [r, share, exc]; rw [← Aut.rk_loc_smul γ (U ⊔ _), Aut.loc_smul_sup, Aut.smul_redAt, Aut.smul_eq_self g o]
  refine ⟨fun _ => r _, fun u => (same (on_redAt u)).trans (by simp), fun x y => by simp [redAt_sup x y, s], fun u w => joint_eq _ _ fun i j => ?_,
    fun X g => by simpa using act g (redAt v a X), fun y z g => joint_eq _ _ fun i j => ?_⟩
  · simp only [joint_quadrant, map_apply, Map.comp_apply, redMap_apply, inf]
    rw [same (on_redAt (u i)), same (on_redAt (w j)), same ((On _).sup (on_redAt (u i)) (on_redAt (w j))), ← rk_sup_add_inf, add_sub_cancel_left]
  · simp only [joint_quadrant, map_apply, Map.comp_apply, redMap_apply, inf, Aut.smul_apply, ← Aut.smul_redAt, ← Aut.loc_smul_sup, act g]

theorem IsJets.mean {T v a K} (j : IsJets Φ T v a K) {y : L.SubspaceFlag} (o : y.In (On Tᶜ ·)) : (y.map Φ).mean = y.mean := by
  rw [← mean_fst _ (y.map Φ), j.joint_on o o]; simp

theorem IsJets.exists_pairing [CompleteSpace β] {v a K} (j : IsJets Φ A.C.sites v a K) (W : Flag β) :
    ∃ Λ, IsPairing ‖W‖ Λ ∧ ∀ y : L.SubspaceFlag, y.In (On A.S ·) → Λ y = pair W (y.map Φ) := by
  refine Value.exists_pairing A.countable A.C.countable A.disjoint _ (by simp) fun y z c d e f => ⟨?_, ?_⟩
  · rw [W.pair_comm, W.pair_comm, mul_comm]
    refine (le_of_abs_le (abs_pair_sub_le ..)).trans (mul_le_mul_of_nonneg_right ?_ W.norm_nonneg)
    rw [d2, j.joint_on e f]; exact (isSpec_redMap v a).d2_le y z
  · rw [eq_of_le_of_mean_le (map_add_le fun s t => j.sup (c s) (d t)) (by simp [j.mean e, j.mean f, j.mean (e.add f (isLat_class _) (On.closed ..))])]
    exact le_pair_add_right ..

omit [Sheaves L] [Places L] in
theorem pairing_mono {C C' : ℝ} {Λ : L.SubspaceFlag → ℝ} (h : IsPairing C Λ) (l : C ≤ C') : IsPairing C' Λ :=
  ⟨h.zero, fun a b => (h.lipschitz a b).trans (mul_le_mul_of_nonneg_right l (d2_nonneg ..)), h.le_add⟩

structure IsTest (S : Set Site) (b : ℝ) (y : L.SubspaceFlag) : Prop where
  neutral : y.In (Neutral ·)
  lies : y.In (On S ·)
  mean : y.mean = 0
  isTestLawSupportedInIcc : y.LawSupportedIn (Icc (-b) b)

variable (A) in
structure IsCommon (b h η P₀ P : ℝ) (v : L.Place) (z z' : Z) (Λ : L.SubspaceFlag → ℝ) : Prop where
  pairing : Nearly (window D 1 P) 0.1 fun ω => IsPairing (‖A.Y (z' * A.C.frob ω)‖ + η) Λ
  holds {y} : IsTest A.S b y → Nearly (window D 1 P₀) 0.1 fun ω => letI r := hat ω.2 (D.thick h (Z.pos z - A.t) ω)
    pair (r y) (r (A.Y (z * A.C.frob ω))) ≤ Λ y + η
  fixed {y} {γ : Aut L} : IsTest A.S b y → γ ∈ Aut.on A.S → Nearly (window D 1 P) 0.1 fun ω => letI r := hat ω.2 (D.thick h (Z.pos z' - A.t) ω)
    |Λ (γ • y) - Λ y| ≤ (d2 (r (γ⁻¹ • A.Y (z' * A.C.frob ω))) (r (A.Y (z' * A.C.frob ω))) + η) * ‖y‖
  value {y} : IsTest A.S b y → ∃ a > 0, Nearly (window D 1 P) 0.1 fun ω => letI r := hat ω.2 (D.thick h (Z.pos z' - A.t) ω)
    Λ y - pair (hat v a (A.Y z')) (hat v a y) ≤ (d2 (r (A.Y (z' * A.C.frob ω))) (r (A.Y z')) + η) * ‖y‖

theorem common (levels : A.HasLevels) {ω} (o : A.At ω) {η κ P₀ : ℝ} (hb : A.b ≤ b) (one : (1 : ℝ) ≤ n) (e : η ∈ Icc 0 1) (fine : 304 * (b ^ 2 / n) ≤ η ^ 2)
    (small : A.ε ≤ (1000 * n ^ 3 : ℝ)⁻¹) (εκ : A.ε ≤ κ) (κn : 7 * κ ≤ (n : ℝ)⁻¹) (wide : 6 * A.b ≤ κ * A.w) (thick : A.w ≤ κ ^ 2 * h)
    (a₀ : A.Allows h ξ P₀) (a : A.Allows h ξ P) (k : ℕ) :
    Nearly (onBand Z ξ) (10 * n * κ) fun z => ∃ Λ, IsCommon A b h η P₀ P ω.2 z (z * A.C.frob ω ^ k) Λ := by
  have pε := A.ε_pos; have ph := a.pos; have pb := A.b_pos.trans_le hb; have tiny := A.small
  obtain ⟨τ, r, X, mem, x⟩ := levels.grid (δ := 2 * b / n) (by grw [← hb, ← A.one_le_b, div_eq_mul_inv]; linarith) (-b)
  have g : Grid b n τ := ⟨pb, one, mem⟩
  obtain ⟨V, sV, eV⟩ := exists_flag X τ n pb.le g.le
  have up : 0 ≤ Z.pos (A.C.frob ω ^ k) := by have := log_prime_pos ω.1; simp only [Z.pos_pow, A.C.pos_frob]; positivity
  have pa := Marks.thick_pos o.1 (mul_pos pε ph) (ξ - A.t)
  refine (((row_values x hb sV eV a₀).and (.mul (A.C.frob ω ^ k) (row_values x hb sV eV (a.mono (le_add_of_nonneg_right up))))).and
    (Nearly.all (.range n) fun i _ => (x i).fills o ph a.le pa εκ wide thick ξ)).mono_ae (by grw [εκ]; simp; linarith)
    (ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun z m ⟨⟨low, high⟩, fills⟩ => ?_)
  have pu : 0 < (1 - A.ε) * h := mul_pos (by linarith) ph
  have uh : (1 - A.ε) * h ≤ h := by nlinarith
  have rK := A.rk_K' pu.le (uh.trans a.le) (z * A.C.frob ω ^ k)
  have lt := rK.trans_lt (sub_lt_self 1 (mul_pos pu A.μ'_pos))
  have near {y} (l : redAt ω.2 (D.thick (A.ε * h) (ξ - A.t) ω) (A.K h y) ≤ redAt _ _ (A.K' ((1 - A.ε) * h) (z * A.C.frob ω ^ k))) :=
    share_near (e := 3 * A.ε) l (by simpa) (by positivity) (by
      have := A.μ'_pos; grw [Spec.rk_eq, Spec.rk_eq, rK, A.rk_K ph.le a.le, A.μ_le, sub_sub_cancel, sub_sub_cancel]; field_simp; nlinarith)
  have l₀ := ((o.crosses (h := h) pu.le (mul_pos pε ph) (by linarith) a.le z k).mono (Marks.thick_le o.1 (by positivity) le_rfl (sub_le_sub_right m.1 _))).le o.regular pa
  obtain ⟨β, _, _, _, _, f, rf, sf⟩ := exists_quotient (N := redAt ω.2 (D.thick (A.ε * h) (ξ - A.t) ω) (A.K' ((1 - A.ε) * h) (z * A.C.frob ω ^ k))) (by simpa)
  have J := isJets (T := A.C.sites) (A.C.on_K ..) lt (f := f) (fun X => (rf X).trans (by simp [share, K'])) sf
  generalize f.comp (redMap _ _) = Φ at J
  have off {ι} [Finite ι] {X : L.Sub ι} (o : On A.S X) : On A.C.sitesᶜ X := On.mono o A.disjoint.subset_compl_right
  have reads {y P} (a : A.Allows h (Z.pos y) P) (l) : Reads A Φ b n τ h y P := ⟨g, a, small, by simpa using J.rk_on (On _).top, fun X => by
    grw [J.rk_eq, ← K', sub_le_iff_le_add'.1 (le_of_abs_le (near (y := y) l _)), share, excess_redAt_le, Spec.rk_eq, share]; exact sub_nonneg.2 (rk_le_one _)⟩
  have c₀ := reads (a₀.mono m.1) l₀
  have c := reads (y := z * A.C.frob ω ^ k) (a.mono (by rw [Z.pos_mul]; linarith [m.1])) ((redAt _ _).mono (A.K_le_K' pu.le uh a.le _))
  have lower {γ : Aut L} (o : γ ∈ Aut.on A.S) (i) (l : i < n) : r i + A.ε ≤ rk (Φ (γ • X i)) + (n : ℝ)⁻¹ := by
    rw [J.rk_smul _ (off o), J.rk_eq, ← K']; linarith [fills i (by simpa), (abs_le.1 (near l₀ (redAt _ _ (X i)))).1]
  have v₀ := low c₀ 1 (one_mem _) (lower (one_mem _)); have v := high c 1 (one_mem _) (lower (one_mem _))
  simp only [one_smul (Aut L)] at v₀ v
  have test {y z P} (t : IsTest A.S b y) (c : Reads A Φ b n τ h z P) :=
    c.row_flag t.isTestLawSupportedInIcc t.mean (fun s => J.rk_on (off (t.lies s))) fun s => c.allows.constant (t.lies s) (t.neutral s) z
  have mean {y} (t : IsTest A.S b y) : (y.map Φ).mean = 0 := (J.mean fun s => off (t.lies s)).trans t.mean
  have norm {y} (t : IsTest A.S b y) : ‖y.map Φ‖ = ‖y‖ := have o (s) := off (t.lies s)
    (sq_eq_sq₀ (by simp) (by simp)).1 (by rw [← pair_self, pair, J.joint_on o o, ← pair]; simp)
  obtain ⟨Λ, pairing, eq⟩ := J.exists_pairing (centre (V.map Φ))
  refine ⟨Λ, ?_, fun t => (v₀.closer (test t c₀) c₀ e fine).imp fun _ k => ?_,
    fun {y γ} t o => ((high c γ⁻¹ (inv_mem o) (lower (inv_mem o))).closer v c e fine).imp fun _ k => ?_, fun {y} t => ⟨_, pa, ?_⟩⟩
  · refine (v.closer (test (y := 0) ⟨(isLat_class _).zero, (isLat_class _).zero, by simp, ?_⟩ c) c e fine).imp fun _ k =>
      pairing_mono pairing (by simpa [centre_eq (y := (0 : Flag β)), hat, (isSpec_redMap _ _).norm] using k.2)
    exact lawSupportedIn_comp _ (.const 0) measurableSet_Icc (by simp [pb.le])
  · rw [Flag.pair_comm, eq _ t.lies, ← centre_eq (mean t)]; exact k.1
  · have t' : IsTest A.S b (γ • y) := ⟨fun s => by simpa using t.neutral s, fun s => Aut.on_smul o (t.lies s), by simp [t.mean], by simp [t.isTestLawSupportedInIcc]⟩
    have : pair (centre (V.map Φ)) ((γ • y).map Φ) = pair (centre ((γ⁻¹ • V).map Φ)) (y.map Φ) := by
      simp only [centre, pair_shift_left, mean t, mean t', mul_zero]; rw [pair, pair, ← J.joint_smul (γ⁻¹ • V) y (off o), smul_inv_smul]
    rw [eq _ t.lies, eq _ t'.lies, this, ← norm t]; exact (abs_pair_sub_le ..).trans (mul_le_mul_of_nonneg_right k.2 (by simp))
  · have oY (s) := off (A.on_Y (z * A.C.frob ω ^ k) s)
    refine (v.closer (c.row_flag ((A.cellLawSupportedInIcc _).mono (Icc_subset_Icc (neg_le_neg hb) hb)) (A.mean_Y _) (fun s => J.rk_on (oY s)) (c.allows.average _)) c e fine).imp
      fun _ k => ?_
    have oy (s) := off (t.lies s)
    refine le_trans ?_ ((le_of_abs_le (abs_pair_sub_le _ _ (y.map Φ))).trans (mul_le_mul k.2 (norm t).le (by simp) (add_nonneg (by simp) e.1)))
    simp only [eq _ t.lies, centre, pair_shift_left, mean t, mul_zero, add_zero]; simp only [pair, J.joint_on oY oy, le_rfl]

end GaussianFoundations.SlidingFunctions.Cells.Value
end
end

-- SlidingFunctions/Values/ReducedFlags/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Value
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window)
open RampLaws (hat)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Tower D Z} {S : Set Site} {B G η h δ P₀ P : ℝ}

theorem abs_response_sub_le (v : L.Place) (a) {y y' z z' : L.SubspaceFlag} (p : d2 y' y ≤ η) (q : d2 z' z ≤ η) (r : ‖y‖ ≤ G) (s : ‖z'‖ ≤ G) :
    |response v a y' z' - response v a y z| ≤ 2 * (G * η) := by
  have := (d2_nonneg ..).trans p; have := y.norm_nonneg.trans r
  have u := (abs_rampPairing_sub_left v a y' y z').trans (mul_le_mul ((rampDist_le_l2Dist ..).trans p) s (by simp) ‹_›)
  have w := (abs_rampPairing_sub_right v a y z' z).trans (mul_le_mul r q (by simp) this)
  linarith [abs_sub_le (response v a y' z') (response v a y z') (response v a y z)]

theorem IsCommon.isValue {A : Stage D Z'} {q : Onto Z Z'} {Y : Z → L.SubspaceFlag} {b v z z' Λ} (c : IsCommon A b h η P₀ P v (q z) (q z') Λ)
    (frob : ∀ ω, A.C.frob ω = q (T.θ ω)) (sub : S ⊆ A.S) (a₀ : A.Allows h (-2) P₀) (a : A.Allows h (-2) P) (pη : 0 < η) (big : 4 ≤ G) (BG : B ≤ G - 2)
    (Gη : G ≤ η⁻¹) (hb : max A.b (η⁻¹ ^ 3) ≤ b) (δη : δ ≤ η) (norm : ∀ z, ‖Y z‖ ≤ G - 2) (here : d2 (A.Y (q z')) (Y z') ≤ η)
    (low : Nearly (window D 1 P₀) 0.1 fun ω => d2 (A.Y (q (z * T.θ ω))) (Y (z * T.θ ω)) ≤ η)
    (high : Nearly (window D 1 P) 0.1 fun ω => d2 (A.Y (q (z' * T.θ ω))) (Y (z' * T.θ ω)) ≤ η) {ε} (l : 10 * (G * η) ≤ ε) :
    T.IsValue Y S B G (h / η) δ ε A.t P₀ P v z z' Λ := by
  have ph := a.pos
  have ηG : η ≤ G * η := by nlinarith
  have one : η ≤ 1 := (one_le_inv₀ pη).1 (by linarith)
  have bound {y y' : L.SubspaceFlag} (d : d2 y' y ≤ η) (n : ‖y‖ ≤ G - 2) : ‖y'‖ + η ≤ G ∧ ‖y'‖ ≤ G ∧ ‖y‖ ≤ G := by
    and_intros <;> linarith [le_of_abs_le (abs_norm_sub_le y' y)]
  have cut {y : L.SubspaceFlag} (k : IsConstant S B y) : ∃ y', IsTest A.S b y' ∧ d2 y' y ≤ η ∧ ‖y'‖ ≤ G ∧ ‖y‖ ≤ G := by
    obtain ⟨φ, f, -, s, m, d⟩ := Marks.exists_truncation (by simp) (big.trans Gη) k.mean_eq (k.moment.mono (by linarith))
    rw [inv_inv] at d
    exact ⟨_, ⟨k.neutral.comp (isLat_class _) f, fun t => On.mono (k.on.comp (isLat_class _) f t) sub, m,
      (lawSupportedIn_comp _ f measurableSet_Icc s).mono (by gcongr <;> exact le_of_max_le_right hb)⟩, d, (bound d ((k.moment.mono BG).norm_le (by linarith))).2⟩
  have find {P} {Q R : PrimePlace L → Prop} (a : A.Allows h (-2) P) (u : Nearly (window D 1 P) (0.1 + 0.1) Q) (w : window D 1 P {ω | R ω} ≤ 2⁻¹) :
      ∃ ω, (Q ω ∧ ¬R ω) ∧ LiesOver D ω.1 ω.2 :=
    ((u.and ((Nearly.iff_le (P := fun ω => ¬R ω) (ε := 2⁻¹) (by simp)).2 (by simpa [ENNReal.ofReal_inv_of_pos] using w))).and (.of_ae Marks.ae_lies le_rfl)).existsModel
      (by linarith [(abs_le.1 (A.weight a.far')).1, A.small])
  have ramps {ω : PrimePlace L} (o : LiesOver D ω.1 ω.2) (ξ) := ramps_le ω.2 (Marks.thick_pos o ph ξ) (Marks.thick_pos o (div_pos ph pη) ξ)
  have ratio {ω : PrimePlace L} (o : LiesOver D ω.1 ω.2) (ξ) : D.thick h ξ ω / D.thick (h / η) ξ ω = η := by
    have := Marks.thick_pos o one_pos ξ; rw [thick_eq h, thick_eq (h / η)]; field_simp
  have close {ω : PrimePlace L} (o : LiesOver D ω.1 ω.2) {ξ} {y y' w w' : L.SubspaceFlag} (i : d2 y' y ≤ η) (j : d2 w' w ≤ η) (k : ¬δ < rampDist ω.2 (D.thick (h / η) ξ ω) w y) :
      d2 (hat ω.2 (D.thick h ξ ω) y') (hat _ _ w') + η ≤ 5 * η := by
    have t := rampDist_triangle ω.2 (D.thick (h / η) ξ ω); have s := rampDist_le_l2Dist ω.2 (D.thick (h / η) ξ ω)
    rw [rampDist_comm] at k
    linarith [(ramps o ξ y' w').2, ratio o ξ, t y' y w', t y w w', s y' y, s w w', d2_comm w w']
  have pairing : IsPairing G Λ := by
    obtain ⟨ω, ⟨⟨i, j⟩, -⟩, -⟩ := find (R := fun _ => False) a (c.pairing.and high) (by simp)
    exact pairing_mono i (by simpa [frob] using (bound j (norm _)).1)
  have lip {y y' : L.SubspaceFlag} (n : y.In (Neutral ·)) (n' : y'.In (Neutral ·)) (d : d2 y' y ≤ η) : Λ y' - Λ y ≤ G * η ∧ Λ y - Λ y' ≤ G * η :=
    ⟨by grw [pairing.lipschitz n' n, d], by grw [pairing.lipschitz n n', d2_comm, d]⟩
  refine ⟨pairing, fun {y r} k w => ?_, fun {y γ} k g w => ?_, fun {y} k w => ?_⟩ <;> obtain ⟨y', t, d, n', n⟩ := cut k <;> have e := lip k.neutral t.neutral d
  · obtain ⟨ω, ⟨⟨i, j⟩, w⟩, o⟩ := find a₀ ((c.holds t).and low) w
    have x := (ramps o (Z.pos z - A.t) y' (A.Y (q (z * T.θ ω)))).1
    grw [ratio o, (bound j (norm _)).2.1] at x
    rw [frob, ← map_mul, q.pos_hom] at i
    linarith [abs_le.1 (abs_response_sub_le ω.2 (D.thick (h / η) (Z.pos z - A.t) ω) d j n (bound j (norm _)).2.1)]
  · obtain ⟨ω, ⟨⟨i, j⟩, w⟩, o⟩ := find a ((c.fixed t (On.mono g sub)).and high) w
    rw [frob, ← map_mul, q.pos_hom] at i; rw [← rampDist_aut _ _ γ⁻¹, inv_smul_smul] at w
    replace i := abs_le.1 (i.trans (mul_le_mul (close o (by simpa using j) j w) n' (by simp) (by positivity)))
    have := lip (y := γ • y) (y' := γ • y') (fun s => by simpa using k.neutral s) (fun s => by simpa using t.neutral s) (by simpa)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨s, ps, u⟩ := c.value t
    obtain ⟨ω, ⟨⟨i, j⟩, w⟩, o⟩ := find a (u.and high) w
    rw [frob, ← map_mul, q.pos_hom] at i
    replace i := i.trans (mul_le_mul (close o j here w) n' (by simp) (by positivity))
    replace hb := le_of_max_le_left hb
    filter_upwards [eventually_le_rampPairing_of_small_defect v ps (A.b_pos.trans_le hb) pη ((A.cellLawSupportedInIcc (q z')).mono (by gcongr)) t.isTestLawSupportedInIcc] with x f
    linarith [abs_le.1 (abs_response_sub_le v x here d (bound here (norm _)).2.2 n')]

variable (T) in
theorem thick [HasModels T] [Averaging L] (B : ℝ) : ∃ C, ∀ ε > 0, ∃ h > 0, ∃ δ > 0, ∀ U ∈ 𝓝 (1 : Z), ∀ᶠ j : ℕ in atTop, ∀ H m, Tame j H →
    IsMarking B (1 / 2) m → T.Steady U H δ m → ∀ S : Set Site, S.Countable → ∀ (t) (p : Nat.Primes), inertia p ≤ H →
    (∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ) → ∀ᵐ v ∂placesOver D p, ∀ k : ℕ, log j ^ 2 ≤ k * log p → ∀ P₀ ≥ log j ^ 2, ∀ P ≥ log j ^ 2,
      volume {z ∈ unitBand Z (-2) | ¬∃ Λ, T.IsValue (T.avg m t) S B C h δ ε t P₀ P v z (z * T.θ (p, v) ^ k) Λ} ≤ .ofReal ε := by
  obtain ⟨G, big, BG, BG'⟩ := ((eventually_ge_atTop (4 : ℝ)).and ((eventually_ge_atTop (B + 2)).and (eventually_ge_atTop (4096 * B + 2)))).exists
  refine ⟨G, fun ε pε => ?_⟩
  obtain ⟨η, pη, small⟩ := exists_between (show 0 < min G⁻¹ (ε / (10 * G)) by positivity)
  rw [lt_min_iff, lt_inv_comm₀ pη (by positivity), lt_div_iff₀ (by positivity)] at small
  obtain ⟨b, δ, pδ, models⟩ := HasModels.steady (T := T) B (η * (η / 20)) (by positivity)
  obtain ⟨n, one, fine⟩ := ((eventually_cast_ge 1).and (eventually_cast_ge (304 * max (b : ℝ) (η⁻¹ ^ 3) ^ 2 / η ^ 2))).exists
  obtain ⟨κ, pκ, eκ⟩ : ∃ κ > 0, 10 * n * κ = η := ⟨η / (10 * n), by positivity, by field_simp⟩
  obtain ⟨w, wb, wide⟩ := ((eventually_ge_atTop (4 * b)).and (eventually_cast_ge (6 * b / κ))).exists
  obtain ⟨h, h₁, thick⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (w / κ ^ 2))).exists
  refine ⟨h / η, by positivity, min δ η, by positivity, fun U u => ?_⟩
  obtain ⟨K, pK, models⟩ := models w wb (min (1 / 10000) (min κ (1000 * n ^ 3 : ℝ)⁻¹)) ⟨by positivity, min_le_left ..⟩ U u
  filter_upwards [models, eventually_cast_ge (2 * h), eventually_cast_ge (exp 2), eventually_log_ge (K * 20)] with j models jh je jK H m tame marking
    ⟨e, e₁, e₂, e₃⟩ S cS t p good fixed
  obtain ⟨Z', q, A, M, eb, ew, eε, eR, -, mem⟩ := models H m tame marking ⟨e, e₁, e₂.trans (min_le_left ..), e₃⟩ t S p cS
  filter_upwards [A.ae_at (mem good fixed)] with v o k _ P₀ f₀ P f
  have jR : j ≤ A.R := eR ▸ le_self_pow₀ (by linarith) pK.ne'
  have allows {P} (f : log j ^ 2 ≤ P) : A.Allows h (-2) P := ⟨⟨by linarith [A.inv_le, A.small], by linarith⟩, by grw [exp_neg, ← jR, ← je]; linarith, by
    rw [← log_le_iff_le_exp (pow_pos A.R_pos _), eR, log_pow, log_pow]; push_cast; nlinarith [log_natCast_nonneg j]⟩
  have η₁ : η ≤ 1 := (one_le_inv₀ pη).1 (by linarith)
  have near := M.nearly marking.marked pη le_rfl
  have moved {P} (f : log j ^ 2 ≤ P) (ξ) := Nearly.translates (μ := window D 1 P) (ξ := ξ) (c := 0.1) (η := η) (fun p : Nat.Primes => log p) T.measurable_θ
    measurable_fst T.pos_θ (.of_forall fun _ => near _) (by norm_num) (by grw [A.window_le (allows f).far']; linarith)
  have c := (common (b := max (b : ℝ) (η⁻¹ ^ 3)) (κ := κ) M.levels o (by simp [eb]) one ⟨pη.le, η₁⟩
    (by rwa [← mul_div_assoc, div_le_comm₀ (by positivity) (by positivity)]) (by simp [eε]) (by simp [eε])
    (by field_simp; nlinarith) (by rwa [eb, ew, ← div_le_iff₀' pκ]) (by rwa [ew, ← div_le_iff₀' (by positivity)]) (allows f₀) (allows f) k).onto q
  have all := ((c.and (moved f₀ _)).and (.mul (T.θ (p, v) ^ k) ((moved f _).and (near _)))).le (η := ε) (by nlinarith)
  rw [Nearly.iff_le pε.le, Measure.restrict_apply' (band_measurableSet ..)] at all
  refine all.trans' (measure_mono fun z bad => ⟨fun ⟨⟨⟨Λ, c⟩, low⟩, high, here⟩ => bad.2 ⟨Λ, ?_⟩, bad.1⟩)
  rw [M.frob, ← map_pow, ← map_mul] at c
  simpa only [M.t_eq] using c.isValue (Y := T.avg m t) (B := B) M.frob M.subset (allows f₀) (allows f) pη big (by linarith) small.1.le (by rw [eb]) (min_le_right δ η)
    (fun z => ((T.momentLE_avg marking t z).mono (by linarith)).norm_le (by linarith)) here low high (ε := ε) (by linarith)

end GaussianFoundations.SlidingFunctions.Cells.Value
end
end

-- SlidingFunctions/Values/Crossing/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Crossing
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {T : Tower D Z} {h h' t η s B : ℝ}
  {μ : Measure (PrimePlace L)} [IsFiniteMeasure μ] {θ : PrimePlace L → Z} {m Y Y' : Z → L.SubspaceFlag}

theorem eventually_pow_le (K : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ ξ ≥ log j ^ 2, (j : ℝ) ^ K ≤ exp ξ := by
  filter_upwards [eventually_log_ge K, eventually_gt_atTop 0] with j k p ξ l
  rw [← log_le_iff_le_exp (by positivity), log_pow]; nlinarith [log_natCast_nonneg j]

theorem window_le (P) : (window D 1 P).real univ ≤ 4 := ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using window_one_le D P)

private theorem bv_at {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {F : α × β → ℝ}
    (b : BddReal F) (p : α) : BddReal fun x : β => F (p,x) :=
  b.comp (g := fun x : β => (p,x)) measurable_prodMk_left

private theorem bv_rt {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {F : α × β → ℝ}
    (b : BddReal F) (p : β) : BddReal fun x : α => F (x,p) :=
  b.comp (g := fun x : α => (x,p)) measurable_prodMk_right

private theorem bv_outer {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {F : α × β → ℝ}
    (b : BddReal F) (ν : Measure α) [IsFiniteMeasure ν] : BddReal fun x : β => ∫ y, F (y,x) ∂ν :=
  BddReal.integral (μ := ν) (f := fun x y => F (y,x)) (b.comp (g := fun x : β × α => (x.2,x.1)) measurable_swap)

private theorem bv_inner {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {F : α × β → ℝ}
    (b : BddReal F) (ν : Measure β) [IsFiniteMeasure ν] : BddReal fun x : α => ∫ y, F (x,y) ∂ν :=
  BddReal.integral (μ := ν) (f := fun x y => F (x,y)) b

private theorem bv_flag (D : PrimeDivisors L Nat.Primes) (y : BddFlags Y) (k : Measurable θ) (h t : ℝ) :
    BddReal fun x : Z × PrimePlace L => flagDist x.2.2 (D.thick h (Z.pos x.1 - t) x.2) (Y x.1) (Y (x.1 * θ x.2)) :=
  (y.comp measurable_fst).flagDist (y.comp (measurable_fst.mul (k.comp measurable_snd))) (measurable_snd.comp measurable_snd)
    (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const t) measurable_snd)

private theorem bv_ramp (D : PrimeDivisors L Nat.Primes) (y : BddFlags Y) (k : Measurable θ) (h t : ℝ) :
    BddReal fun x : Z × PrimePlace L => rampDist x.2.2 (D.thick h (Z.pos x.1 - t) x.2) (Y x.1) (Y (x.1 * θ x.2)) :=
  (y.comp measurable_fst).rampDist (y.comp (measurable_fst.mul (k.comp measurable_snd))) (measurable_snd.comp measurable_snd)
    (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const t) measurable_snd)

set_option maxHeartbeats 1000000 in
theorem defect_le (y : BddFlags Y) (y' : BddFlags Y') (k : Measurable θ) (o : ∀ᵐ ω ∂μ, LiesOver D ω.1 ω.2) (p : 0 < h)
    (near : ∀ ξ, ∫ z in unitBand Z ξ, d2 (Y z) (Y' z) ≤ η) (t ξ) : defect D Y θ μ h t ξ ≤ defect D Y' θ μ h t ξ + μ.real univ * (2 * η) := by
  have swap {Y : Z → L.SubspaceFlag} (y : BddFlags Y) :
      defect D Y θ μ h t ξ = ∫ ω, (∫ z in unitBand Z ξ, flagDist ω.2 (D.thick h (Z.pos z - t) ω) (Y z) (Y (z * θ ω))) ∂μ :=
    integral_integral_swap (bv_flag D y k h t).integrable
  have a := bv_flag D y k h t
  have a' := bv_flag D y' k h t
  have j := bv_outer a (volume.restrict (unitBand Z ξ))
  have j' := bv_outer a' (volume.restrict (unitBand Z ξ))
  rw [swap y, swap y', ← smul_eq_mul, ← integral_const, ← integral_add j'.integrable (integrable_const _)]
  refine integral_mono_ae j.integrable (j'.add (.const _)).integrable (o.mono fun ω o => ?_)
  have b := bv_rt a' ω
  have u := y.d2 y'
  have v := u.comp (measurable_mul_const (θ ω))
  refine (integral_mono (bv_rt a ω).integrable (b.add (u.add v)).integrable fun z => (flagDist_le_add _ _ _ (Marks.thick_pos o p _) (Y' z)
    (Y' (z * θ ω))).trans (add_le_add le_rfl (add_le_add (Averages.dist_le_d2 ..) (Averages.dist_le_d2 ..)))).trans ?_
  rw [integral_add b.integrable (u.add v).integrable, integral_add u.integrable v.integrable,
    (preserving_mul (θ ω) ξ).integral_comp (measurableEmbedding_mulRight _) fun z => d2 (Y z) (Y' z)]
  exact add_le_add le_rfl ((add_le_add (near ξ) (near (ξ + Z.pos (θ ω)))).trans_eq (two_mul η).symm)

theorem ae_onPrime (p) : ∀ᵐ ω ∂onPrime D p, LiesOver D ω.1 ω.2 := (measurableEmbedding_prodMk_left p).ae_map_iff.2 (ae_liesOver D p)

set_option maxHeartbeats 1000000 in
theorem ramps_le (y : BddFlags Y) (k : Measurable θ) (o : ∀ᵐ ω ∂μ, LiesOver D ω.1 ω.2) (b : 1 ≤ B) (moment : ∀ z, (Y z).MomentLE B) (ps : 0 < s)
    (p : 0 < h') (l : 4 * (B / s) * h' ≤ h) (t ξ) : ∫ z in unitBand Z ξ, ∫ ω, rampDist ω.2 (D.thick h' (Z.pos z - t) ω) (Y z) (Y (z * θ ω)) ∂μ ≤
      μ.real univ * (3 * s) + B / s ^ 2 * defect D Y θ μ h t ξ := by
  have r := bv_ramp D y k h' t
  have a := bv_flag D y k h t
  have bJ := (BddReal.const (B / s ^ 2)).mul a
  have c := (BddReal.const (3 * s)).add bJ
  have tail (z) : √((Y z).sqTail ((B / s) ^ 2)) ≤ s := sqrt_le_iff.2 ⟨ps.le,
    Boxes.sqTail_le (le_trans (moment z) (ENNReal.ofReal_le_ofReal (by field_simp; exact b))) (by positivity) (sq_nonneg s)⟩
  calc _ ≤ ∫ z in unitBand Z ξ, ∫ ω, 3 * s + B / s ^ 2 * flagDist ω.2 (D.thick h (Z.pos z - t) ω) (Y z) (Y (z * θ ω)) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => rampDist_nonneg ..) (bv_inner c μ).integrable <| .of_forall fun z =>
          integral_mono_ae (bv_at r z).integrable (bv_at c z).integrable <| o.mono fun ω o => by
            have root {x} (n : 0 ≤ x) : √(4 * (B / s) * x) ≤ s + B / s ^ 2 * x :=
              sqrt_le_iff.2 ⟨by positivity, le_of_eq_of_le (by field_simp) (four_mul_le_sq_add ..)⟩
            dsimp only
            grw [rampDist_le_reduced (R := B / s) (b := D.thick h (Z.pos z - t) ω) o.regular _ _ (Marks.thick_pos o p _) (by positivity)
              (le_of_eq_of_le (by simp [PrimeDivisors.thick, mul_assoc]) (Marks.thick_le o (by positivity) l le_rfl)), tail, tail, ← flagDist,
              root (flagDist_nonneg ..)]
            linarith
    _ = _ := by
      rw [integral_congr_ae (.of_forall fun z => integral_add (integrable_const _) (bv_at bJ z).integrable),
        integral_add (integrable_const _) (bv_inner bJ μ).integrable]
      simp [integral_const_mul, defect]

variable [Averaging L]

set_option maxHeartbeats 900000 in
theorem defect_near {S} {q : Onto Z Z'} {A} (M : Models T m t η S q A) (b : Marked m) (o : ∀ᵐ ω ∂μ, LiesOver D ω.1 ω.2) (p : 0 < h) (k : ℕ) (ξ) :
    |defect D (T.avg m t) (T.θ · ^ k) μ h t ξ - defect D A.Y (A.C.frob · ^ k) μ h A.t ξ| ≤ μ.real univ * (2 * η) := by
  have y := A.bddFlags_Y.comp q.measurePreserving.measurable; have := A.C.measurable_frob
  have y' : BddFlags fun z => T.avg m t z := T.bddFlags_avg b (measurable_const (a := t)) measurable_id'
  have e : defect D A.Y (A.C.frob · ^ k) μ h A.t ξ = defect D (fun z => A.Y (q z)) (T.θ · ^ k) μ h t ξ := by
    rw [defect, ← onBand, ← (preserving_onto q ξ).map_eq, integral_map (preserving_onto q ξ).aemeasurable (bv_inner (bv_flag D A.bddFlags_Y (A.C.measurable_frob.pow_const k) h A.t) μ).measurable.aestronglyMeasurable]
    simp [defect, M.frob, M.t_eq, q.pos_hom]
  rw [e, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨defect_le y' y (T.measurable_θ.pow_const k) o p (by simpa only [d2_comm] using M.near) .., defect_le y y' (T.measurable_θ.pow_const k) o p M.near ..⟩

theorem window_near {S} {q : Onto Z Z'} {A} (M : Models T m t η S q A) (b : Marked m) (p : 0 < h) (n : 0 ≤ η) (ξ P) :
    |defect D (T.avg m t) T.θ (window D 1 P) h t ξ - defect D A.Y A.C.frob (window D 1 P) h A.t ξ| ≤ 8 * η := by
  have := defect_near (μ := window D 1 P) M b Marks.ae_lies p 1 ξ
  simp only [pow_one] at this; grw [window_le] at this; linarith

variable (T) [HasModels T]

theorem crossing_pow (a : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ h ∈ Icc ((j : ℝ) ^ a)⁻¹ (j ^ a), ∀ d, ∀ ξ ≥ log j ^ 2,
    (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D (T.avg m t) T.θ (window D 1 P) h t ξ' ≤ d) → ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ,
      defect D (T.avg m t) (T.θ · ^ k) (onPrime D p) (h / 4) t ξ ≤ 16 / 3 * d + ((j : ℝ) ^ a)⁻¹ := by
  obtain ⟨b, models⟩ := HasModels.fine (T := T) (a + 1)
  obtain ⟨K, one⟩ := models (b + 1) (by omega) ((b + a + 1) * 3) (by omega)
  obtain ⟨K', two⟩ := models (K * 6 + (b + a + 1)) (by omega) (K * 6 + (b + a + 1) * 3) (by omega)
  filter_upwards [one, two, eventually_pow_le (K * 20), eventually_pow_le (K' * 20), eventually_cast_ge 200] with j one two f f' big H m fine t h mem d ξ far hyp p good k
  have j₁ : (1 : ℝ) ≤ j := by linarith
  have ph : 0 < h := lt_of_lt_of_le (by positivity) mem.1
  have := log_prime_pos p
  obtain ⟨Z', q, A, M, eb, small, far, g, c⟩ : ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Models T m t ((j : ℝ) ^ (a + 1))⁻¹ ∅ q A ∧ A.b = j ^ b ∧
      A.ε ≤ (((j : ℝ) ^ (b + a + 1)) ^ 3)⁻¹ ∧ A.R ^ 20 ≤ exp ξ ∧ p ∈ A.C.good ∧
      (A.R ^ 6 ≤ log p ∨ A.Tiles ∧ log p * A.ε ≤ (((j : ℝ) ^ (b + a + 1)) ^ 3)⁻¹ ∧ 2 * h * log p + 4 * A.b ≤ A.w) := by
    obtain l | l := le_total ((j : ℝ) ^ (K * 6)) (log p)
    · obtain ⟨Z', q, A, M, eb, -, e, R, -, g⟩ := one H m fine t ∅ countable_empty
      exact ⟨Z', q, A, M, eb, by rw [e, pow_mul], by rw [R, ← pow_mul]; exact f ξ far, g p good, .inl (by rwa [R, ← pow_mul])⟩
    obtain ⟨Z', q, A, M, eb, w, e, R, tiles, g⟩ := two H m fine t ∅ countable_empty
    refine ⟨Z', q, A, M, eb, by rw [e, ← pow_mul]; gcongr; omega, by rw [R, ← pow_mul]; exact f' ξ far, g p good, .inr ⟨tiles, ?_, ?_⟩⟩
    · grw [e, l, ← pow_mul, pow_add _ (K * 6)]; field_simp; rfl
    have le {i} (k : i ≤ K * 6 + (b + a)) : 200 * (j : ℝ) ^ i ≤ j ^ (K * 6 + (b + a + 1)) := by grw [big, ← pow_succ']; exact pow_le_pow_right₀ j₁ (by omega)
    grw [eb, w, l, mem.2, mul_assoc, ← pow_add, Nat.cast_pow]
    linarith [le (i := b) (by omega), le (i := a + K * 6) (by omega), one_le_pow₀ (n := b) j₁]
  have le : (j : ℝ) ^ a ≤ j ^ (b + a + 1) := pow_le_pow_right₀ j₁ (by omega)
  have key := stage_crossing (n := j ^ (b + a + 1)) (h := h) (d := d + 8 * ((j : ℝ) ^ (a + 1))⁻¹) M.levels
    (by push_cast; linarith [le_self_pow₀ j₁ (b + a).add_one_ne_zero]) (by rwa [Nat.cast_pow])
    (by push_cast; exact ⟨le_trans (by grw [le]) mem.1, mem.2.trans le⟩) far g (by rwa [Nat.cast_pow])
    (fun ξ' l => (hyp ξ' l).mono fun P k => by linarith [(abs_le.1 (window_near M fine.marked ph (by positivity) ξ' P)).1]) k
  grw [sub_le_iff_le_add.1 (le_of_abs_le (defect_near M fine.marked (ae_onPrime p) (div_pos ph four_pos) k ξ)), key, eb, probReal_univ]
  simp only [Nat.cast_pow]; simp only [pow_add]; field_simp; linarith

theorem crossing : ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∀ ε ≥ (j : ℝ)⁻¹, ∀ ξ ≥ log j ^ 2,
    (∀ ξ' ≥ ξ, ∃ᶠ P in atTop, ∫ z in unitBand Z ξ',
      ∫ ω, flagDist ω.2 (D.thick (4 * h) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε) →
    ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ, ∫ z in unitBand Z ξ,
      ∫ v, flagDist v (D.thick h (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ 100 * ε := by
  filter_upwards [crossing_pow T 2, eventually_cast_ge 4] with j c big H m fine t h mem ε l ξ far hyp p good k
  have pj : 0 < (j : ℝ)⁻¹ := by positivity
  have le : ((j : ℝ) ^ 2)⁻¹ ≤ (j : ℝ)⁻¹ := by gcongr; nlinarith
  have := c H m fine t (4 * h) ⟨by linarith [mem.1], by nlinarith [mem.2]⟩ ε ξ far hyp p good k
  simp only [defect, integral_onPrime, mul_div_cancel_left₀ h four_ne_zero] at this; linarith

theorem thin (A : ℕ) : ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ ξ ≥ log j ^ 2, ∀ p : Nat.Primes, inertia p ≤ H → ∀ k : ℕ,
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick ((j : ℝ) ^ C)⁻¹ (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤
      ((j : ℝ) ^ A)⁻¹ := by
  obtain ⟨b, models⟩ := HasModels.fine (T := T) (A * 3 + 13)
  obtain ⟨K, one⟩ := models (b + 1) (by omega) ((b + (A * 3 + 13)) * 2) (by omega)
  use K + A + 11
  filter_upwards [one, crossing_pow T (K + (A * 3 + 13)), eventually_pow_le (K * 20), eventually_cast_ge 1000] with j one c f big H m fine t ξ far p good k
  have j₁ : (1 : ℝ) ≤ j := by linarith
  have marked := fine.marked
  obtain ⟨Z', q, S, M, eb, -, e, R, -⟩ := one H m fine t ∅ countable_empty
  obtain ⟨G⟩ := exists_grid (n := j ^ (b + (A * 3 + 13))) M.levels (by push_cast; exact le_trans (by linarith) (le_self_pow₀ j₁ (by omega)))
    (by rw [e, pow_mul, Nat.cast_pow])
  replace c := c H m fine t ((j : ℝ) ^ K)⁻¹ ⟨by gcongr; omega, (inv_le_one_of_one_le₀ (one_le_pow₀ j₁)).trans (one_le_pow₀ j₁)⟩ (108 / j ^ (A * 3 + 13)) ξ far
    (fun ξ' l => (tendsto_exp_atTop.eventually_ge_atTop (S.R ^ 20)).frequently.mono fun P k => by
      grw [← R, sub_le_iff_le_add.1 (le_of_abs_le (window_near M marked (inv_pos.2 S.R_pos) (by positivity) ξ' P)),
        G.thin (by rw [R, ← pow_mul]; exact f ξ' (le_trans far l)) k, eb, Nat.cast_pow, pow_add _ b]
      field_simp; norm_num) p good k
  have r := ramps_le (Y := fun z => T.avg m t z) (θ := (T.θ · ^ k)) (B := j ^ 9) (s := ((j : ℝ) ^ (A + 1))⁻¹) (h' := ((j : ℝ) ^ (K + A + 11))⁻¹)
    (h := ((j : ℝ) ^ K)⁻¹ / 4) (T.bddFlags_avg marked (measurable_const (a := t)) measurable_id') (T.measurable_θ.pow_const k) (ae_onPrime (D := D) p) (one_le_pow₀ j₁)
    (fun z => le_trans (T.momentLE_avg fine.1 t z) (ENNReal.ofReal_le_ofReal (by
      grw [show 8 * log j + 4 ≤ (j : ℝ) ^ 2 by nlinarith only [big, log_le_self j.cast_nonneg]]; linarith))) (by positivity) (by positivity)
    (by simp only [pow_add]; field_simp; linarith) t ξ
  simp only [integral_onPrime] at r
  grw [r, c, probReal_univ, ← pow_le_pow_right₀ j₁ (Nat.le_add_left (A * 3 + 13) K)]; simp only [pow_add, pow_mul]; field_simp; nlinarith only [big]

theorem thin_steady (B : ℝ) : ∀ ε > 0, ∃ δ > 0, ∀ U ∈ 𝓝 (1 : Z), ∀ᶠ j : ℕ in atTop, ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m →
    ∀ t, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      ∫ ω, rampDist ω.2 (D.thick (exp (-log j ^ 2)) (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) ∂window D 1 P ≤ ε := by
  intro ε pε
  obtain ⟨C, one, large⟩ := exists_ge_ge 1 ((8 * (1 / 2) + 4) ^ 4 * B)
  obtain ⟨b, δ, pδ, models⟩ := HasModels.steady (T := T) B ((ε / 24) ^ 3 / C) (by positivity)
  obtain ⟨n, big, small⟩ := ((eventually_cast_ge 100).and ((tendsto_const_div_atTop_nhds_zero_nat (b : ℝ)).eventually_le_const
    (u := (ε / 24) ^ 3 / C / 25) (by positivity))).exists
  refine ⟨δ, pδ, fun U u => ?_⟩
  obtain ⟨K, -, models⟩ := models _ le_rfl ((n : ℝ) ^ 2)⁻¹ ⟨by positivity, by grw [← big]; norm_num⟩ U u
  filter_upwards [models, eventually_pow_le (K * 20), eventually_pow_le (K + 1), eventually_cast_ge (4 * (C / (ε / 24))), eventually_gt_atTop 0]
    with j models f f' l pj H m tame marking steady t ξ far P far'
  have marked := marking.marked
  obtain ⟨Z', q, A, M, eb, -, e, R, -⟩ := models H m tame marking steady t ∅ default countable_empty
  obtain ⟨G⟩ := exists_grid M.levels big e.le
  rw [pow_mul, ← R] at f
  refine (ramps_le (Y := fun z => T.avg m t z) (s := ε / 24) (h := A.R⁻¹) (T.bddFlags_avg marked (measurable_const (a := t)) measurable_id') T.measurable_θ Marks.ae_lies one
    (fun z => le_trans (T.momentLE_avg marking t z) (ENNReal.ofReal_le_ofReal large)) (by positivity) (exp_pos _)
    (by grw [l, exp_neg, ← f' _ le_rfl, R, pow_succ]; field_simp; rfl) t ξ).trans ?_
  grw [sub_le_iff_le_add.1 (le_of_abs_le (window_near M marked (inv_pos.2 A.R_pos) (by positivity) ξ P)), G.thin (f ξ far) (f P far'), eb, small, window_le]
  field_simp; norm_num

end GaussianFoundations.SlidingFunctions.Cells.Crossing
end
end

-- SlidingFunctions/Curves/Covers.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Motives Motives.GaloisCurveConstruction Places
open Integers (placesOver Cover Realisation CoversAreCurves)
open Rules (IsOpenProfile mass)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Z Z' : Flow}
  {N : Cover Θ Z} {F : Frobenii Θ.primes} (s : Spread Θ Θ.primes)

omit [Integers.Large L] in
private theorem exists_place {p} {Q : L.Place → Prop} (h : ∀ᵐ v ∂placesOver Θ.primes p, Q v) : ∃ v, Q v := h.exists

include s

theorem exists_sharp (R : Realisation N L') (θ : Choice Θ.primes N) (q : Onto Z Z') (lie : Z'.Lie) : ∃ C : FullCurve Θ.primes Z', Inside N.act q C ∧ C.frob = q ∘ θ ∧
    (∀ w ψ u, q u = 1 → N.act u (C.K w ψ) = C.K w ψ) ∧ (∀ ψ, C.energy ψ = R.curve.energy (ψ ∘ q)) ∧ (∀ p, p ∈ C.good ↔ Bounds Θ.primes R p q.hom.toMonoidHom.ker) ∧
    C.Sharp ∧ ∀ p ∈ C.good, ∃ x z, Z.HasLength (R.curve.stab x) (Real.log p) ∧ q '' R.curve.stab x = Subgroup.zpowers z ∧ Z'.pos z = Real.log p ∧
      ∀ᵐ v ∂placesOver Θ.primes p, IsConj (q (θ (p, v))) z := by
  obtain ⟨M, K, energy, good, per⟩ := R.curve.exists_curve q (s.ord_eq R) lie
  have := Zeros.riemann Main.riemann; have := Crossings.arith (arithmetic R)
  have := sharp_quotient q (s.ord_eq R) M K per
  obtain ⟨S, sep, mem, h⟩ := Motives.GaloisCurveConstruction.exists_copy M Θ.primes
  obtain ⟨t, div, dom, alg⟩ := exists_span R sep Θ.primes.div
  replace alg {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) := alg _ (mem o m) (K w ψ ▸ (R.curve.factor w).alg_K _)
  have act u {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : N.act u (t.j (t.inv (M.K w ψ))) = t.j (t.inv (M.K w (Z'.shift (q u) ψ))) := by
    rw [(alg o m).2, K, K]; congr 2
    exact ((R.curve.factor w).tr_K (q.isOpenProfile o).profile u).trans (congrArg _ (by ext; simp [Flow.shift]))
  obtain ⟨C, g, f, e, k⟩ := h t dom div (q ∘ θ) (q.hom.continuous.measurable.comp θ.measurable') (fun x => (q.pos_hom _).trans (θ.pos x))
    fun p => (θ.period p).mono fun v h w ψ o m => (congrArg (val v ·) (act _ o m).symm).trans (h _ _ (alg o m).1)
  obtain ⟨sharp, lim⟩ := sharp_copy t div M C g.le fun o m => ⟨_, dom _ (mem o m), by simp [k, o, m]⟩
  refine ⟨C, ⟨fun w ψ => ?_, fun u w ψ o m => by simpa [k, o, m, o.shift] using act u o m⟩, f, fun w ψ u e => ?_, e ▸ energy, g ▸ good, sharp, fun p i => ?_⟩
  · rw [k]; split_ifs with h; exacts [(alg h.1 h.2).1, by simp]
  · rw [k]; split_ifs with h; exacts [by simp [act u h.1 h.2, e], by simp]
  obtain ⟨c, conj⟩ := M.one_class p (g ▸ i)
  obtain ⟨x, l, st, j⟩ := ((s.ae_hasLength R p).and ((per p (g ▸ i)).and conj)).exists
  exact ⟨x, _, l, st, M.pos_frob _, (lim p i {z | IsConj c z} conj).mono fun v m => .trans (.symm (by rwa [(isClosed_isConj c).closure_eq, f] at m)) j⟩

theorem exists_lFunctions (θ : Choice Θ.primes N) (lie : Z.Lie) {c : Nat.Primes → Z} (pos : ∀ p, Z.pos (c p) = Real.log p)
    (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, IsConj (c p) (θ (p, v))) :
    ∃ (n : ℕ) (g : ℕ → Z.ker), Statement.HasLFunctions n g ∧ ∀ p : Nat.Primes, g p = Z.phase (c p) := by
  have := Zeros.riemann Main.riemann
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨C, -, -, -, -, -, -, k⟩ := exists_sharp s R θ (.ofHom (.id Z)) lie
  obtain ⟨κ, S, solved, -⟩ := exists_spectrum (arithmetic R)
  obtain ⟨n, h⟩ := eventually_atTop.1 (Integers.eventually_prime (C.eventually_good.and h))
  refine ⟨n, _, (Zeros.GivesEulerProducts.out (θ := fun p => if h : p.Prime then c ⟨p, h⟩ else 1) solved.crosses solved.gives solved.integral
    fun p prime l => ?_).hasLFunctions₂, fun p => by simp only [p.2, dite_true]; rfl⟩
  obtain ⟨x, z, -, st, e, a⟩ := k _ (h p l prime).1
  obtain ⟨v, a, b⟩ := exists_place (a.and (h p l prime).2)
  replace st : R.curve.periods (R.curve.place x) = .zpowers z := SetLike.coe_injective ((image_id _).symm.trans st)
  have P : 0 < Z.pos z := e ▸ Integers.log_prime_pos _
  simp only [prime, dite_true]
  refine ⟨pos _, fun j i => ?_⟩
  rw [((b.trans a).pow j).conjugatesOf_eq, ← show Z.pos z = Real.log p from e]
  exact solved.frobenius P (st ▸ Cross.orbits_point (R.curve.place x) (st ▸ Z.hasLength_zpowers P)) i

omit s [Integers.Large L] in
def choice (E : Extension Θ F Z) : Choice Θ.primes E.toCover := ⟨E.θ, fun _ => E.measurable_θ.comp measurable_prodMk_left, E.pos_θ, E.period⟩

theorem matches_galois (E : Extension Θ F Z) (R : Realisation E.toCover L') : Conductors.Matches E.galois R.curve := by
  refine ⟨arithmetic R, fun K _ gal => ?_⟩
  have n := (InfiniteGalois.normal_iff_isGalois K).2 gal
  obtain ⟨Z', q, lie, ker⟩ := Integers.exists_lie_hom ((K.fixingSubgroup_isOpen.preimage E.galois.continuous).mem_nhds (x := 1) (by simp))
  obtain ⟨C, -, -, -, -, -, -, k⟩ := exists_sharp s R (choice E) (.ofHom q) lie
  filter_upwards [Integers.eventually_prime C.eventually_good, eventually_inertia_subset (K.fixingSubgroup_isOpen.mem_nhds (one_mem _))] with p good le prime
  obtain ⟨x, z, l, st, e, a⟩ := k _ (good prime)
  obtain ⟨v, a, σ, f, i⟩ := exists_place (a.and (E.isFrobenius _))
  obtain ⟨g, (a : q g * q (E.θ (⟨p, prime⟩, v)) * _ = _)⟩ := q.surjective.exists.1 (isConj_iff.1 a)
  refine ⟨_, _, R.curve.place x, l, _, f.conj (E.galois g), fun u m t => ?_⟩
  obtain ⟨j, (b : _ = q u)⟩ := Subgroup.mem_zpowers_iff.1 (st.subset ⟨u, m, rfl⟩)
  obtain rfl : j = 1 := by simpa [e, t, l.pos.ne'] using congrArg Z'.pos b
  simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using K.fixingSubgroup.mul_mem (n.conj_mem _ (le prime i) (E.galois g))
    (show E.galois _ ∈ _ from ker ((g * E.θ (⟨p, prime⟩, v) * g⁻¹)⁻¹ * u) (by simp [← b, ← a, mul_assoc]))

theorem exists_tower (E : Extension Θ F Z) : ∃ T : Tower Θ.primes Z, T.toFrobenius = E.toFrobenius ∧ T.HasLFunctions ∧ ∃ M : Motives.Tower F E.act, T.Curves M ∧
    ∀ (Z' : Flow) (q : Onto Z Z') (h), Spectral (M.curve q h).toCurve ∧ ∃ N, (M.curve q h).BelongsTo N ∧ Restriction E.toCover N q := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out E.toCover
  choose I₀ least using exists_inertia Θ.primes R
  let I p := (Subgroup.normalClosure (I₀ p : Set Z)).topologicalClosure
  replace least p (H : Subgroup Z) [H.Normal] (c : IsClosed (H : Set Z)) : Bounds Θ.primes R p H ↔ I p ≤ H := (least p H c).trans
    ⟨fun l => Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal l) c, (Subgroup.le_normalClosure.trans (Subgroup.le_topologicalClosure _)).trans⟩
  choose C inside frob fixed energy good sharp _ using fun Z' => exists_sharp s (Z' := Z') R (choice E)
  have mat := matches_galois s E R
  obtain ⟨C₀, strips⟩ := Conductors.Strips.out mat
  let M : Motives.Tower F E.act := {
    frob := E.θ, measurable_frob := E.measurable_θ, pos_frob := E.pos_θ, curve := C _, energy := R.curve.energy, inertia := I, galois := E.galois
    equidistributed := equidistributed_of_lie E.measurable_θ E.pos_θ fun _ q l => (frob _ (.ofHom q) l).subst (C ..).equidistributed
    isCode := isCode_of_curves fun _ q l => ⟨_, inside _ q l, frob ..⟩
    exists_lie m e := by
      obtain ⟨Z', f, M, lie, le, act, Y, y, d⟩ := E.toCover.exists_lie m e
      exact ⟨Z', .ofHom f, Y, lie, le y, d, fun u (h : f u = 1) => by rw [← act u y, h, M.act.one_apply y]⟩
    frob_curve q l := congrFun (frob _ q l)
    mem_K q l := (inside _ q l).mem
    act_K q l := (inside _ q l).act
    energy_curve q l _ _ := energy ..
    good_iff q l p := (good ..).trans (least p _ (isClosed_singleton.preimage q.hom.continuous))
    pos_inertia p := (least p Z.ker Z.isCompact_ker.isClosed).1 (.of_forall fun _ _ _ => id)
    surjective := E.surjective
    galois_frob := E.galois_θ
    galois_inertia p := (least p ((inertia p).comap E.galois.toMonoidHom) ((isClosed_inertia p).preimage E.galois.continuous)).1 <| by
      filter_upwards [s.ae_hasLength R p, (Integers.placesOver_ac _ p).ae_le (Conductors.AllPrimes.out mat)] with v l h u using (h p p.2 l).inertia l
    energy_strip := ⟨C₀, fun E _ _ g ξ h p ι m => (ite_eq_left (strips E g ξ h p ι m).1).trans_le (ENNReal.ofReal_le_ofReal (strips E g ξ h p ι m).2)⟩ }
  let T := tower M (fun _ => Subgroup.is_normal_topologicalClosure _) (fun _ => Subgroup.isClosed_topologicalClosure _) fun p _ m => ⟨(choice E).measurable p m, E.exists_div p m⟩
  have belongs Z' (q : Onto Z Z') lie : Spectral (C _ q lie).toCurve ∧ ∃ N, (C _ q lie).BelongsTo N ∧ Restriction E.toCover N q := by
    obtain ⟨N, r⟩ := exists_quotient E.toCover q
    have mem w ψ : N.field ((C _ q lie).K w ψ) := r.mem.2 ⟨M.mem_K q lie w ψ, fixed _ q lie w ψ⟩
    have b := belongsTo ⟨mem, q.surjective.forall.2 fun u _ _ o m => (r.act (mem ..) u).trans (M.act_K q lie u o m)⟩
      fun p => (E.period p).mono fun v h => frob _ q lie ▸ r.period h
    obtain ⟨_, _, _, _, ⟨R'⟩⟩ := CoversAreCurves.out N
    obtain ⟨_, S, solved, -⟩ := exists_spectrum (arithmetic R')
    exact ⟨⟨_, S, solved.gives, fun _ o => (energy ..).trans (s.energy_eq R r b.periods R' o)⟩, N, b, fun _ _ _ => ⟨r.mem, r.act⟩⟩
  refine ⟨T, rfl, ⟨fun q lie => ?_⟩, M, ⟨rfl, rfl, rfl, sharp _, fun q lie _ _ => (belongs _ q lie).1.exists_auxiliaryFunction, fun {Z'} q lie χ t => ?_⟩, belongs⟩
  · obtain ⟨N, r⟩ := exists_quotient E.toCover q
    exact exists_lFunctions s ⟨q ∘ E.θ, fun p => q.hom.continuous.measurable.comp ((choice E).measurable p), fun _ => (q.pos_hom _).trans (E.pos_θ _),
      fun p => (E.period p).mono fun _ => r.period⟩ lie (fun p => (q.pos_hom _).trans (T.pos_cls p))
        ((C _ q lie).eventually_good.mono fun p g => ae_isConj T q ((M.good_iff q lie p).1 g))
  obtain ⟨_, S, solved, -⟩ := exists_spectrum (arithmetic R)
  obtain ⟨h, pos, le⟩ := (Z'.isCompact_ker.image t.continuous).isBounded.exists_pos_norm_le
  have fin : R.curve.square.energy.Fin ((Z.pos ⁻¹' Ioo 0 1).indicator (χ ∘ q)) := by
    rw [← funext q.pos_hom]; exact (Crossings.energy_ne_top _).1 ((energy _ q lie _).symm.trans_ne t.finite)
  refine (tsum_energy_part_le_of_hump (h := h) fin (fun z => ⟨t.nonneg _, ?_⟩) (fun ξ => (q.surjective (Z'.real ξ)).imp fun u e => ?_) solved.gives
    (t.continuous.comp q.hom.continuous) (C₀ * h)).imp fun _ H K _ gal => ?_
  · simpa [Z'.phase_apply, Z'.real_comm, t.mul_real] using (le_abs_self _).trans (le _ ⟨_, Z'.pos_phase (q z), rfl⟩)
  · exact ⟨by simp [← q.pos_hom, e], fun z => by simpa [e, Z'.real_neg] using t.mul_real (q z) (-ξ)⟩
  have := (InfiniteGalois.normal_iff_isGalois K).2 gal
  have := K.fixingSubgroup.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  have := QuotientGroup.discreteTopology K.fixingSubgroup_isOpen
  refine H ((QuotientGroup.mk' K.fixingSubgroup).comp E.galois.toMonoidHom) ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp E.galois.continuous))
    _ (Motives.Arithmetic.one_le_genus K) fun ι i ξ => QuotientGroup.forall_mk.2 fun g => ?_
  have := strips K g ξ h pos ι i
  simp only [← QuotientGroup.eq, eq_comm (a := (g : GalQ ⧸ K.fixingSubgroup))] at this
  exact this

end GaussianFoundations.SlidingFunctions.Curves
end
end

-- SlidingFunctions/Curves/Main.lean
section
namespace GaussianFoundations.SlidingFunctions
open Motives

theorem exists_ground_spectral : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : GaussianFoundations.Integers.Theta L) (F : Frobenii Θ.primes), Ground Θ F ∧
    ∀ {Z : Flow} (E : Extension Θ F Z), ∃ T : Tower Θ.primes Z, T.toFrobenius = E.toFrobenius ∧ T.HasLFunctions ∧ ∃ M : Motives.Tower F E.act, T.Curves M ∧
      ∀ (Z' : Flow) (q : Onto Z Z') (h), Curves.Spectral (M.curve q h).toCurve ∧ ∃ N, (M.curve q h).BelongsTo N ∧ Restriction E.toCover N q := by
  obtain ⟨L, _, _, _, Θ, F, l, r, e, s⟩ := Curves.exists_supplies
  refine ⟨L, _, _, _, Θ, F, ⟨l, r, s.appendix, e, fun E => ?_⟩, Curves.exists_tower s.spread⟩
  obtain ⟨T, a, b, M, c, d⟩ := Curves.exists_tower s.spread E
  exact ⟨T, a, b, M, c, fun _ q h => (d _ q h).2⟩

theorem exists_ground : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : GaussianFoundations.Integers.Theta L) (F : Frobenii Θ.primes), Ground Θ F :=
  let ⟨L, _, _, _, Θ, F, G, _⟩ := exists_ground_spectral; ⟨L, _, _, _, Θ, F, G⟩

end GaussianFoundations.SlidingFunctions
end

-- SlidingFunctions/Systems/Calculus.lean
section
namespace GaussianFoundations.SlidingFunctions

instance : Systems.Calculus := by
  obtain ⟨L, _, _, _, Θ, F, G⟩ := exists_ground
  obtain ⟨Z, M, h⟩ := G.extension
  exact Systems.calculus (G.tower (h Z M le_rfl).choose)

end GaussianFoundations.SlidingFunctions
end

-- SlidingFunctions/Consequences/ZetaExample.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems hiding frobAt
open Filter MeasureTheory Asymptotics Polynomial
open scoped Convolution

theorem exists_window : ∃ η, IsWindow η := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let b (x) := 2 * β.normed volume x
  have s := contDiff_const (c := (2 : ℝ)).mul (β.contDiff_normed (μ := volume) (n := ⊤))
  have k : HasCompactSupport b := β.hasCompactSupport_normed.mul_left
  have even (x) : b (-x) = b x := congrArg (2 * ·) (β.normed_neg x)
  have n (x) : 0 ≤ b x := mul_nonneg zero_le_two (β.nonneg_normed x)
  have c : Continuous b := s.continuous
  have int {f : ℝ → ℝ} (h : Continuous f) : Integrable fun x => b x * f x := (c.mul h).integrable_of_hasCompactSupport k.mul_right
  have sq (γ) : cosine (b ⋆ b) γ = cosine b γ ^ 2 := by
    have C := int (f := fun x => Real.cos (γ * x)) (by fun_prop)
    have S := int (f := fun x => Real.sin (γ * x)) (by fun_prop)
    have odd := integral_neg_eq_self (fun x => b x * Real.sin (γ * x)) volume
    simp only [even, mul_neg, Real.sin_neg, integral_neg, neg_eq_self] at odd
    have := integral_sub (C.integrable_convolution (.lsmul ℝ ℝ) C) (S.integrable_convolution (.lsmul ℝ ℝ) S)
    rw [integral_convolution _ C C, integral_convolution _ S S, odd] at this
    refine Eq.trans (congrArg (integral volume) (funext fun x => ?_)) (this.trans (by simp [cosine, sq]))
    simp only [convolution_lsmul, smul_eq_mul, mul_assoc]
    rw [← integral_mul_const, ← integral_sub (int (by fun_prop)) (int (by fun_prop))]
    congr 1; ext y; rw [show γ * x = γ * y + γ * (x - y) by ring, Real.cos_add]; ring
  refine ⟨b ⋆ b, k.contDiff_convolution_right _ c.locallyIntegrable s, k.convolution _ k, fun _ => convolution_neg_of_neg_eq _ (.of_forall even) (.of_forall even),
    fun _ => integral_nonneg fun _ => mul_nonneg (n _) (n _), fun γ => sq γ ▸ sq_nonneg _, fun {γ} l => sq γ ▸ one_le_pow₀ ?_⟩
  refine le_trans (by simp [b, integral_mul_const, integral_const_mul, β.integral_normed])
    (integral_mono (int (continuous_const (y := 1 / 2))) (int (f := fun x => Real.cos (γ * x)) (by fun_prop)) fun x => ?_)
  by_cases z : β.normed volume x = 0
  · simp [b, z]
  have near : |x| ≤ 1 := (mem_ball_zero_iff.1 (β.support_normed_eq.subset z)).le
  refine mul_le_mul_of_nonneg_left ?_ (n x)
  grw [← Real.one_sub_sq_div_two_le_cos, ← sq_abs, abs_mul, l, near]; norm_num

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)

theorem exists_power (j : ℕ) : ∃ S : GaloisData ⊥ ℓ, S.char ι = cycloPow ι j ∧ ∀ p, S.Good p ↔ p.Prime ∧ p ≠ ℓ := by
  obtain ⟨S, e⟩ := (IsSystem.twist (ι := ι) Operations.one j).exists_rational
  rw [mul_one] at e
  exact ⟨S, e, fun p => ⟨fun g => ⟨g.1, g.2⟩, fun g => (GaloisData.isGood_iff (ι := ι) (by rw [← S.dim_char ι, e, dim, map_one]; simp)).1
    (e ▸ (Operations.isGood_cyclo g.1 g.2).comp (· ^ (j : ℤ)))⟩⟩

theorem exists_hasExponent (j : ℕ) : ∃ (r : ℕ) (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]), HasExponent ρ j ∧ (fun σ => ι (ρ σ).trace) = cyclo ι ^ j ∧
    ∀ p, (IsGoodPrime ρ p ↔ p.Prime ∧ p ≠ ℓ) ∧ ∀ σ, p.Prime → p ≠ ℓ → Motives.IsFrobenius p σ → (ρ σ).trace = (p ^ j : ℤ) := by
  obtain ⟨S, e, good⟩ := exists_power ι j
  let ρ := S.ρ.comp ⟨(MonoidHom.id _).codRestrict _ mem_rational, continuous_id.subtype_mk _⟩
  have tr (σ) : ι (ρ σ).trace = cyclo ι σ ^ j := (congrArg ι (dite_eq_left (mem_rational σ) : S.f σ = _)).symm.trans (congrFun e σ)
  have iff (p) : IsGoodPrime ρ p ↔ p.Prime ∧ p ≠ ℓ := ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, fun _ i => (((good p).2 g).unramified i).2⟩⟩
  have val (p σ) (h : Nat.Prime p) (n : p ≠ ℓ) (f : Motives.IsFrobenius p σ) : (ρ σ).trace = (p ^ j : ℤ) :=
    ι.injective (by simp [tr, Operations.cyclo_frob h n f.mod])
  exact ⟨_, ρ, ⟨j.cast_nonneg, (eventually_ne_atTop ℓ).mono fun p n h => ((iff p).2 ⟨h, n⟩).2.2, 1,
    (eventually_ne_atTop ℓ).mono fun p n h σ f => ⟨_, val p σ h n f, by simp⟩⟩, funext tr, fun p => ⟨iff p, val p⟩⟩

include ι in
theorem SquareRootCancellation.zeta (h : SquareRootCancellation) (j : ℕ) :
    (fun x : ℝ => (∑ p ∈ .Iic ⌊x⌋₊ with p.Prime ∧ p ≠ ℓ, (p : ℝ) ^ j * Real.log p) - x ^ (j + 1) / (j + 1))
      =O[atTop] fun x => x ^ (j + 1 / 2 : ℝ) * Real.log x ^ 2 := by
  obtain ⟨r, ρ, exp, tr, val⟩ := exists_hasExponent ι j
  obtain ⟨a, e, O⟩ := h ℓ r ρ j ι exp
  have irr : IsIrr ⊤ (cyclo ι ^ j) := by simpa using! isIrr_hom (H := ⊤) (cycloPow ι j)
  simp only [tr, Nat.floor_natCast, occurrences_single irr.isChar, irr.mult_eq, ite_true, Nat.cast_one, one_mul] at O
  refine O.congr_left fun x => congrArg (· - _) (Finset.sum_congr (by ext p; simp [(val p).1]) fun p m => ?_)
  have g := (Finset.mem_filter.1 m).2
  simp [Int.cast_injective ((e p _ ((val p).1.2 g) (isFrobenius_frobOf g.1)).symm.trans ((val p).2 _ g.1 g.2 (isFrobenius_frobOf g.1)))]

theorem exists_zeta : ∃ (S : GaloisData ⊥ ℓ) (U : Motive S ι), U.IsPower ∧ ∀ F, IsLFunction {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) U.d 1 F →
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → F s = (s - 1) * (1 - (ℓ : ℂ) ^ (-s)) * riemannZeta s := by
  obtain ⟨S, e, good⟩ := exists_power ι 0
  replace e : S.char ι = unit (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by ext; simp [e]
  obtain ⟨U, one⟩ := (Links.mem_pieces (S := S) (ι := ι) (u := 1)).1 (by rw [e, isIrr_unit.pieces_eq]; simp)
  refine ⟨S, U, U.isPower_iff.2 ⟨0, by ext; simp [one]⟩, fun F h => ?_⟩
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have factor {p} (prime : Nat.Prime p) (s) :
      factorsOver {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) p s = if p = ℓ then 1 else (1 - (p : ℂ) ^ (-s))⁻¹ := by
    obtain ⟨𝔭, all, sel, same⟩ := @Ideals.exists_selects ⊥ inferInstance _ _ _ prime (isFrobenius_frobOf prime) fun _ _ => mem_rational _
    have under := (all _).2 ⟨1, rfl⟩
    have set : {𝔮 ∈ {𝔭 | S.GoodAt 𝔭} | ↑p ∈ 𝔮.asIdeal} = {𝔮 | 𝔮 = 𝔭 1 ∧ p ≠ ℓ} := by
      ext 𝔮; simp only [Set.mem_ofPred_eq, GaloisData.goodAt_iff, good, Ideals.natCast_mem prime]
      have := all 𝔮; have (g : GalQ) := (same g 1).2 ⟨0, mem_rational _⟩; grind
    rw [factorsOver, set]; split_ifs with n
    · simp [n]
    simp [n, eulerFactor, angles, ← eigen_char, one, eigen_eq (u := (1 : GalQ → ℂ)) (s := {1}), Ideals.normOf_eq, selects_rational (sel 1), under]
  have right (s : ℂ) (l : 1 < s.re) : F s = (1 - (ℓ : ℂ) ^ (-s)) * riemannZeta₁ s := by
    have ne : s ≠ 1 := by rintro rfl; simp at l
    have zeta : HasProd ({p : ℕ | p.Prime}.mulIndicator fun p => (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) := by
      rw [← hasProd_subtype_iff_mulIndicator]; exact riemannZeta_eulerProduct_hasProd l
    have := (hasProd_factorsOver (h.hasProd s l)).unique (((hasProd_ite_eq ℓ (1 - (ℓ : ℂ) ^ (-s))).mul zeta).congr_fun fun p => by
      have := Complex.one_sub_prime_cpow_ne_zero (Fact.out : ℓ.Prime) l
      by_cases prime : p.Prime
      · simp only [prime, factor prime, Set.mulIndicator_apply, Set.mem_ofPred_eq, ite_true]; by_cases e : p = ℓ <;> simp [e, this]
      · simp [prime, show p ≠ ℓ from fun e => prime (e ▸ Fact.out)])
    rw [riemannZeta_eq_inv_sub_mul ne] at this
    have := sub_ne_zero.2 ne; grind
  intro s l ne
  have o := Zeros.LFun.isOpen_re
  rw [(h.holomorphic.analyticOnNhd (o 0)).eqOn_of_preconnected_of_eventuallyEq (g := fun s => (1 - (ℓ : ℂ) ^ (-s)) * riemannZeta₁ s)
    (fun _ _ => Differentiable.analyticAt (by fun_prop) _) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp)
    (eventually_of_mem ((o 1).mem_nhds (by simp)) right) l, riemannZeta_eq_inv_sub_mul ne]
  have := sub_ne_zero.2 ne; field_simp

include ι in
theorem RiemannForMotives.zeta (h : RiemannForMotives) {s : ℂ} (l : 0 < s.re) (z : riemannZeta s = 0) : s.re = 1 / 2 := by
  obtain ⟨S, U, power, e⟩ := exists_zeta ι
  obtain ⟨F, h⟩ := h ⊥ ℓ S ι U
  rw [ite_eq_left power] at h
  exact h.riemann s l (by simp [e F h s l fun e => riemannZeta_one_ne_zero (e ▸ z), z])

end GaussianFoundations.SlidingFunctions.Consequences
end
end

