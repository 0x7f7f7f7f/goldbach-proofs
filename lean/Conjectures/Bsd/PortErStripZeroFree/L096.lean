import Conjectures.Bsd.PortErStripZeroFree.L084
import Conjectures.Bsd.PortErStripZeroFree.L087
import Conjectures.Bsd.PortErStripZeroFree.L090

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Systems/Constituents.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix
open scoped Classical
variable {G X : Type} [Group G] {H H' : Subgroup G} {f f' u v : G → ℂ} {σ g : G}

theorem isIrr_of_mem (h : u ∈ pieces H f) : IsIrr H u := by
  unfold pieces at h; split_ifs at h with k
  exacts [k.choose_spec.1 u h, by simp at h]

@[simp] theorem mem_parts : u ∈ parts H f ↔ u ∈ pieces H f := Multiset.mem_toFinset
theorem mult_pos : 0 < mult H f u ↔ u ∈ pieces H f := Multiset.count_pos
theorem mult_eq_zero : mult H f u = 0 ↔ u ∉ pieces H f := Multiset.count_eq_zero

theorem IsChar.kernel_le {K : Type} [Field K] {f : G → K} (h : IsChar H f) (n : f 1 ≠ 0) : kernel f ≤ H :=
  fun g m => by_contra fun o => n (by rw [← m 1, one_mul, h.eq_zero o])

theorem IsIrr.kernel_le (h : IsIrr H u) : kernel u ≤ H := h.isChar.kernel_le h.one_ne_zero

theorem IsChar.eq_zero_of_dim (h : IsChar H f) (e : dim f = 0) : f = 0 := by
  obtain ⟨d, ρ, rfl⟩ := h
  obtain rfl : d = 0 := by simpa using e
  exact char_eq (by simp) (by simp)

theorem conj_mem_kernel {K : Type} [Field K] {f : G → K} (h : f ∈ classes K H) (m : σ ∈ kernel f) (g) (i : g ∈ H) : g⁻¹ * σ * g ∈ kernel f := fun a => by
  rw [← mul_assoc, ← h.2 g i, ← mul_assoc, ← mul_assoc, m, mul_assoc, h.2 g i, inv_mul_cancel_right]

section
variable [Characters G]

theorem IsIrr.pieces_eq (h : IsIrr H u) : pieces H u = {u} := by simpa using Characters.pieces_sum (H := H) (s := {u}) (by simpa)
theorem IsIrr.mult_eq (h : IsIrr H u) : mult H u v = if v = u then 1 else 0 := by rw [mult, h.pieces_eq, Multiset.count_singleton]
@[simp] theorem pieces_zero : pieces H (0 : G → ℂ) = 0 := Characters.pieces_sum (s := 0) (by simp)

theorem mem_kernel_char {K : Type} [Field K] [CharZero K] {r} {ρ : H →* Matrix (Fin r) (Fin r) K} (s : IsSemisimple ρ) {g : H} :
    g.1 ∈ kernel (char ρ) ↔ ρ g = 1 := by
  refine ⟨fun m => ext_iff_trace_mul_right.2 fun A => ?_, fun e σ => ?_⟩
  · have := mem_kernel_of_mem_translates ((Characters.mem_translates_char s).2 ⟨A, rfl⟩) (conj_mem_kernel (isChar_char ρ).mem_classes m) 1
    rwa [one_mul, ← H.coe_one, char_coe, char_coe, map_one] at this
  by_cases k : σ ∈ H
  · lift σ to H using k; rw [← H.coe_mul, char_coe]; simp [e]
  · simp [char, H.mul_mem_cancel_right g.2, k]

namespace IsChar

theorem sum_pieces (h : IsChar H f) : (pieces H f).sum = f := Characters.sum_pieces h

theorem sum_parts (h : IsChar H f) : ∑ u ∈ parts H f, mult H f u • u = f := (Finset.sum_multiset_count _).symm.trans h.sum_pieces

theorem pieces_add (h : IsChar H f) (k : IsChar H f') : pieces H (f + f') = pieces H f + pieces H f' := by
  conv_lhs => rw [← h.sum_pieces, ← k.sum_pieces, ← Multiset.sum_add]
  exact Characters.pieces_sum fun u m => (Multiset.mem_add.1 m).elim isIrr_of_mem isIrr_of_mem

theorem mult_add (h : IsChar H f) (k : IsChar H f') : mult H (f + f') u = mult H f u + mult H f' u := by simp [mult, h.pieces_add k]

theorem map_eq {M : Type} [AddCancelCommMonoid M] (h : IsChar H f) (Φ : (G → ℂ) → M) (a : ∀ x y, IsChar H x → IsChar H y → Φ (x + y) = Φ x + Φ y) :
    Φ f = ((pieces H f).map Φ).sum := by
  suffices ∀ s : Multiset _, (∀ u ∈ s, IsChar H u) → Φ s.sum = (s.map Φ).sum by
    simpa only [h.sum_pieces] using this (pieces H f) fun _ m => (isIrr_of_mem m).isChar
  intro s k
  induction s using Multiset.induction with
  | empty => simpa using a 0 0 .zero .zero
  | cons u s i => rw [Multiset.forall_mem_cons] at k; simp [a _ _ k.1 (.multiset_sum k.2), i k.2]

theorem pieces_bind (h : IsChar H f) (Φ : (G → ℂ) → G → ℂ) (a : ∀ x y, Φ (x + y) = Φ x + Φ y) (c : ∀ x, IsChar H x → IsChar H' (Φ x)) :
    pieces H' (Φ f) = (pieces H f).bind fun u => pieces H' (Φ u) :=
  h.map_eq (fun u => pieces H' (Φ u)) fun x y i j => by rw [a, (c x i).pieces_add (c y j)]

theorem pieces_map (h : IsChar H f) (Φ : (G → ℂ) → G → ℂ) (a : ∀ x y, Φ (x + y) = Φ x + Φ y) (c : ∀ x, IsIrr H x → IsIrr H' (Φ x)) :
    pieces H' (Φ f) = (pieces H f).map Φ := by
  rw [h.map_eq Φ fun x y _ _ => a x y]; exact Characters.pieces_sum (Multiset.forall_mem_map_iff.2 fun u m => c u (isIrr_of_mem m))

theorem pieces_twist (h : IsChar H f) (χ : G →* ℂ) : pieces H (⇑χ * f) = (pieces H f).map (⇑χ * ·) := h.pieces_map _ (mul_add _) fun _ i => i.twist χ
theorem pieces_dual (h : IsChar H f) : pieces H (dual f) = (pieces H f).map dual := h.pieces_map _ (fun _ _ => rfl) fun _ => .dual

theorem pieces_conjugate (h : IsChar H f) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : pieces H' (conjugate g f) = (pieces H f).map (conjugate g) :=
  h.pieces_map _ (fun _ _ => rfl) fun _ i => i.conjugate e

theorem mult_dual (h : IsChar H f) : mult H (dual f) (dual u) = mult H f u := by
  rw [mult, h.pieces_dual, Multiset.count_map_eq_count' _ _ (Function.Involutive.injective dual_dual), mult]

theorem mult_twist (h : IsChar H f) (χ : G →* ℂ) : mult H (⇑χ * f) (⇑χ * u) = mult H f u := by
  rw [mult, h.pieces_twist, Multiset.count_map_eq_count' _ _ (Pi.isUnit_iff.2 fun g => (Group.isUnit g).map χ).mul_right_injective, mult]

theorem pieces_mul (h : IsChar H f) (k : IsChar H f') : pieces H (f * f') = (pieces H f).bind fun u => (pieces H f').bind fun v => pieces H (u * v) :=
  (h.pieces_bind (· * f') (add_mul · · _) fun _ i => i.mul k).trans
    (Multiset.bind_congr fun u m => k.pieces_bind (u * ·) (mul_add u) fun _ => (isIrr_of_mem m).isChar.mul)

theorem pieces_restrict (h : IsChar H' f) (l : H ≤ H') : pieces H (unit H * f) = (pieces H' f).bind fun u => pieces H (unit H * u) :=
  h.pieces_bind _ (mul_add _) fun _ i => i.restrict l

theorem pieces_induce [H.FiniteIndex] (h : IsChar H f) (l : H ≤ H') : pieces H' (induce H H' f) = (pieces H f).bind fun u => pieces H' (induce H H' u) :=
  h.pieces_bind _ (fun _ _ => Finset.sum_add_distrib) fun _ i => i.induce l

theorem eigen_eq_bind (h : IsChar H f) (i : σ ∈ H) : eigen f σ = (pieces H f).bind (eigen · σ) := h.map_eq (eigen · σ) fun _ _ a => a.eigen_add i

theorem mem_translates (h : IsChar H f) (m : u ∈ pieces H f) : u ∈ translates H f := ((Characters.mem_pieces_iff h le_rfl).1 m).2

theorem kernel_le_of_mem (h : IsChar H f) (m : u ∈ pieces H f) : kernel f ≤ kernel u :=
  fun _ k => mem_kernel_of_mem_translates (h.mem_translates m) (conj_mem_kernel h.mem_classes k)

end IsChar

theorem pieces_sum {s : Finset X} {f : X → G → ℂ} (h : ∀ i ∈ s, IsChar H (f i)) : pieces H (∑ i ∈ s, f i) = ∑ i ∈ s, pieces H (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ i => rw [Finset.forall_mem_cons] at h; rw [Finset.sum_cons, Finset.sum_cons, h.1.pieces_add (.sum h.2), i h.2]

theorem IsChar.pieces_nsmul (h : IsChar H f) (j : ℕ) : pieces H (j • f) = j • pieces H f := by
  simpa only [Finset.sum_const, Finset.card_range] using pieces_sum (s := .range j) fun _ _ => h

theorem pieces_part (P : Finset (G → ℂ)) : pieces H (∑ u ∈ P, mult H f u • u) = (pieces H f).filter (· ∈ P) := by
  convert Characters.pieces_sum (H := H) (s := (pieces H f).filter (· ∈ P)) fun _ m => isIrr_of_mem (Multiset.mem_of_mem_filter m)
  rw [Finset.sum_multiset_count_of_subset _ P fun _ => by simp]
  exact Finset.sum_congr rfl fun u m => by rw [Multiset.count_filter_of_pos m, mult]

variable [Products G]

theorem IsIrr.mult_mul_dual (h : IsIrr H u) (k : IsIrr H v) : mult H (u * dual v) (unit H) = if v = u then 1 else 0 := by
  rw [Products.mult_mul_dual h.isChar k, h.mult_eq]

theorem IsIrr.mult_induce [H.FiniteIndex] (h : IsIrr H u) (k : IsIrr H' v) (l : H ≤ H') : mult H' (induce H H' u) v = mult H (unit H * v) u := by
  have r := k.isChar.restrict l
  rw [Products.mult_induce h.isChar l k, ← Products.mult_mul_dual r h, ← (r.mul h.isChar.dual).mult_dual, dual_unit, mul_right_comm, h.isChar.dual.unit_mul]
  congr 1; ext; simp [dual]

theorem IsIrr.mem_induce [H.FiniteIndex] (h : IsIrr H u) (k : IsIrr H' v) (l : H ≤ H') : v ∈ pieces H' (induce H H' u) ↔ u ∈ pieces H (unit H * v) := by
  rw [← mult_pos, h.mult_induce k l, mult_pos]

omit [Products G] in
theorem IsChar.exists_mem (h : IsChar H f) (n : f 1 ≠ 0) : ∃ u, u ∈ pieces H f :=
  Multiset.exists_mem_of_ne_zero fun e => n (by rw [← h.sum_pieces, e]; rfl)

theorem IsIrr.mem_induce_restrict [H.FiniteIndex] (k : IsIrr H' v) (l : H ≤ H') : v ∈ pieces H' (induce H H' (unit H * v)) := by
  obtain ⟨u, m⟩ := (k.isChar.restrict l).exists_mem (by simpa using k.one_ne_zero)
  rw [(k.isChar.restrict l).pieces_induce l]
  exact Multiset.mem_bind.2 ⟨u, m, ((isIrr_of_mem m).mem_induce k l).2 m⟩

theorem IsIrr.mem_restrict_induce [H.FiniteIndex] (h : IsIrr H u) (l : H ≤ H') : u ∈ pieces H (unit H * induce H H' u) := by
  have i := relIndex_ne_zero H H'
  obtain ⟨v, m⟩ := (h.isChar.induce l).exists_mem (by simpa [induce_apply, card_reps i, i] using h.one_ne_zero)
  rw [(h.isChar.induce l).pieces_restrict l]
  exact Multiset.mem_bind.2 ⟨v, m, (h.mem_induce (isIrr_of_mem m) l).1 m⟩

end
end GaussianFoundations.SlidingFunctions.Systems
end
end

-- SlidingFunctions/Systems/Basic.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Filter Topology Set NumberField IsDedekindDomain Matrix
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} {H H' : Subgroup GalQ} {f f' u v w : GalQ → ℂ} {σ τ g : GalQ}

namespace Systems

theorem usual_of_eventually {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → Q p) : ∀ᶠ p in usual, Q p := by
  obtain ⟨B, b⟩ := eventually_atTop.1 h
  have : (fun _ => 1 : ℝ → ℝ) =o[atTop] fun x => x / Real.log x :=
    (Asymptotics.isLittleO_mul_iff_isLittleO_div (Real.tendsto_log_atTop.eventually_ne_atTop 0)).1 (by simpa using! Real.isLittleO_log_id_atTop)
  refine (Asymptotics.isBigO_of_le' _ (c := B) fun x => ?_).trans_isLittleO this.natCast_atTop
  simp only [Real.norm_natCast, norm_one, mul_one, Nat.cast_le]
  exact (ncard_le_ncard (s := {p : ℕ | ¬ Q p ∧ p.Prime ∧ p ≤ x}) (t := Iio B) (fun p m => not_le.1 fun l => m.1 (b p l m.2.1)) (finite_Iio B)).trans (by simp)

theorem usual_prime : ∀ᶠ p in usual, p.Prime := usual_of_eventually (by simp)
theorem usual_le_atTop : usual ≤ atTop := fun s h => usual_of_eventually (Q := (· ∈ s)) (mem_of_superset h fun _ m _ => m)

theorem finiteIndex_of_isOpen (o : IsOpen (H : Set GalQ)) : H.FiniteIndex := have := H.quotient_finite_of_isOpen o; H.finiteIndex_of_finite_quotient

instance : k.fixingSubgroup.FiniteIndex := finiteIndex_of_isOpen k.fixingSubgroup_isOpen

theorem exists_field (o : IsOpen (H : Set GalQ)) : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k), k.fixingSubgroup = H := by
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  have := (InfiniteGalois.isOpen_iff_finite (.fixedField H)).1 (by rwa [e])
  exact ⟨_, {}, e⟩

theorem inertia_le_of_isOpen (o : IsOpen (H : Set GalQ)) : ∀ᶠ p : ℕ in atTop, p.Prime → inertia p ≤ H := eventually_inertia_subset (o.mem_nhds H.one_mem)

theorem continuous_char {K n : Type} [Field K] [TopologicalSpace K] [ContinuousAdd K] [Fintype n] (o : IsOpen (H : Set GalQ)) {ρ : H → Matrix n n K}
    (c : Continuous ρ) : Continuous (char ρ) := by
  rw [← continuousOn_univ, ← union_compl_self (H : Set GalQ)]
  exact .union_of_isOpen (continuousOn_iff_continuous_domRestrict.2 (c.matrix_trace.congr fun g => (char_coe ρ g).symm))
    (continuousOn_const.congr fun _ => char_of_notMem ρ) o (H.isClosed_of_isOpen o).isOpen_compl

theorem continuous_unit {K : Type} [Field K] [TopologicalSpace K] (o : IsOpen (H : Set GalQ)) : Continuous (unit H : GalQ → K) :=
  IsClopen.continuous_indicator ⟨H.isClosed_of_isOpen o, o⟩ continuous_const

namespace IsGood
variable {K X Y W : Type} [Field K] {x y : GalQ → K}

theorem comp₂ {x : GalQ → X} {y : GalQ → Y} (h : IsGood ℓ x p) (k : IsGood ℓ y p) (φ : X → Y → W) : IsGood ℓ (fun σ => φ (x σ) (y σ)) p :=
  ⟨h.1, h.2, fun _ m σ => congrArg₂ φ (h.3 m σ) (k.3 m σ)⟩

theorem comp {x : GalQ → X} (h : IsGood ℓ x p) (φ : X → Y) : IsGood ℓ (fun σ => φ (x σ)) p := h.comp₂ h fun _ => φ
theorem add (h : IsGood ℓ x p) (k : IsGood ℓ y p) : IsGood ℓ (x + y) p := h.comp₂ k (· + ·)
theorem mul (h : IsGood ℓ x p) (k : IsGood ℓ y p) : IsGood ℓ (x * y) p := h.comp₂ k (· * ·)

theorem restrict (h : IsGood ℓ x p) (l : inertia p ≤ H) : IsGood ℓ (unit H * x) p :=
  mul ⟨h.1, h.2, fun _ m σ => by by_cases i : σ ∈ H <;> simp [i, H.mul_mem_cancel_right (l m)]⟩ h

theorem of_mem_translates (h : IsGood ℓ x p) (m : y ∈ translates H x) : IsGood ℓ y p := ⟨h.1, h.2, le_kernel_of_mem_translates m h.3⟩

protected theorem dual (h : IsGood ℓ x p) : IsGood ℓ (dual x) p := ⟨h.1, h.2, fun _ m _ => eq_of_mk_eq (f := x) h.3 (by simpa)⟩

protected theorem conjugate (h : IsGood ℓ x p) (g) : IsGood ℓ (conjugate g x) p := ⟨h.1, h.2, fun _ m _ => eq_of_mk_eq (f := x) h.3 (by simpa)⟩

protected theorem induce (h : IsGood ℓ x p) : IsGood ℓ (induce H H' x) p :=
  ⟨h.1, h.2, fun _ m σ => by simp only [induce, Finset.sum_apply, (h.conjugate _).3 m σ]⟩

theorem of_mem [Characters GalQ] (h : IsGood ℓ f p) (c : IsChar H f) (m : u ∈ pieces H f) : IsGood ℓ u p := h.of_mem_translates (c.mem_translates m)

theorem apply_pow {x : GalQ → X} (h : IsGood ℓ x p) (m : τ⁻¹ * σ ∈ inertia p) (j : ℕ) : x (σ ^ j) = x (τ ^ j) :=
  eq_of_mk_eq h.3 (by simp [QuotientGroup.eq.2 m])

theorem frob_pow (h : IsGood ℓ x p) (c : x ∈ classes K ⊤) (s : IsFrobMod p σ) (t : IsFrobMod p τ) (j : ℕ) : x (σ ^ j) = x (τ ^ j) := by
  obtain ⟨g, m⟩ := t.exists_conj h.1 s
  rw [h.apply_pow m, conj_pow, ← c.2 g⁻¹ trivial, inv_mul_cancel_left]

theorem frobAt_pow [Ideals k] {𝔭} {σ τ : k.fixingSubgroup} (h : IsGood ℓ x (primeOf 𝔭)) (c : x ∈ classes K k.fixingSubgroup) (s : IsFrobAt 𝔭 σ)
    (t : IsFrobAt 𝔭 τ) (j : ℕ) : x (σ.1 ^ j) = x (τ.1 ^ j) := by
  obtain ⟨g, m⟩ := Ideals.isFrobAt_exists_conj t s
  rw [h.apply_pow (τ := g * τ * g.1⁻¹) (Ideals.inInertiaAt_inInertia m).mem, conj_pow, ← c.2 _ (inv_mem g.2), inv_mul_cancel_left]

end IsGood

theorem eigen_congr (h : ∀ j : ℕ, u (σ ^ j) = v (τ ^ j)) : eigen u σ = eigen v τ := by
  classical
  exact congrArg (fun a : ℕ → ℂ => if h : ∃ s : Multiset ℂ, ∀ j, a j = (s.map (· ^ j)).sum then h.choose else 0) (funext h)

theorem tendsto_primeOf [Ideals k] : Tendsto (primeOf (k := k)) cofinite atTop :=
  Nat.cofinite_eq_atTop ▸ Tendsto.cofinite_of_finite_preimage_singleton fun p => (idealsOver k p).finite_toSet.subset fun _ => Ideals.mem_idealsOver.2

variable [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ}

theorem mem_adic {x : GalQ → ℚ_[ℓ]} (c : Continuous x) : (fun σ => ι (x σ)) ∈ adic ι := Algebra.subset_adjoin ⟨x, c, rfl⟩

theorem mem_adic_iff : u ∈ adic ι ↔ u ∈ Submodule.span ℂ (along ι '' {x | Continuous x}) := by
  let s : Submonoid (GalQ → ℂ) := (continuousSubmonoid GalQ ℚ_[ℓ]).map (ι.compLeft GalQ)
  have : adic ι = Algebra.adjoin ℂ s := by
    refine congrArg (Algebra.adjoin ℂ) (Set.ext fun _ => ?_)
    exact ⟨fun ⟨x, c, e⟩ => ⟨x, c, e.symm⟩, fun ⟨x, c, e⟩ => ⟨x, c, e.symm⟩⟩
  rw [this, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, s.closure_eq]; rfl

theorem comp_mem_adic (h : u ∈ adic ι) {φ : GalQ → GalQ} (c : Continuous φ) : (fun σ => u (φ σ)) ∈ adic ι := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨_, k, rfl⟩ := h; exact mem_adic (k.comp c)
  | algebraMap a => exact (adic ι).algebraMap_mem a
  | add _ _ _ _ h k => exact (adic ι).add_mem h k
  | mul _ _ _ _ h k => exact (adic ι).mul_mem h k

theorem mem_adic_of_mem_translates (h : f ∈ adic ι) (m : u ∈ translates H f) : u ∈ adic ι :=
  (translates_le (V := (adic ι).toSubmodule)).2 (fun g _ => comp_mem_adic h (continuous_mul_const g)) m

theorem unit_mem_adic (o : IsOpen (H : Set GalQ)) : unit H ∈ adic ι := by
  convert mem_adic (ι := ι) (continuous_unit o); simp [unit_apply]

theorem isClosed_eq_of_adic (h : u ∈ adic ι) (k : v ∈ adic ι) : IsClosed {σ | u σ = v σ} := by
  simpa [sub_eq_zero] using isClosed_zeros ι (mem_adic_iff.1 (sub_mem h k))

theorem eq_of_adic [Densities] (h : u ∈ adic ι) (k : v ∈ adic ι) (e : ∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → u σ = v σ) : u = v :=
  funext ((Densities.chebotarev e).induction (fun σ ⟨_, _, e, f⟩ => e σ f) (isClosed_eq_of_adic h k))

variable (ι) in
def cycloPow (j : ℤ) : GalQ →* ℂ where
  toFun σ := cyclo ι σ ^ j
  map_one' := by simp [cyclo, show (1 : GalQ).toRingEquiv = 1 from rfl]
  map_mul' σ τ := by simp [cyclo, show (σ * τ).toRingEquiv = σ.toRingEquiv * τ.toRingEquiv from rfl, mul_zpow]

@[simp] theorem cycloPow_apply (j σ) : cycloPow ι j σ = cyclo ι σ ^ j := rfl

theorem cyclo_ne_zero : cyclo ι σ ≠ 0 := by simpa using ((Group.isUnit σ).map (cycloPow ι 1)).ne_zero

end Systems

variable [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ}

namespace GaloisData
variable (S : GaloisData k ℓ) (ι)

def hom : k.fixingSubgroup →* Matrix (Fin S.r) (Fin S.r) ℂ := ι.mapMatrix.toMonoidHom.comp S.ρ.toMonoidHom

theorem f_eq_char : S.f = Systems.char S.ρ.toMonoidHom := rfl
theorem char_hom : Systems.char (S.hom ι) = S.char ι := char_eq (fun _ h => by simp only [char, f, h, dite_false, map_zero]) (by simp [char, f_eq_char, hom, trace])
theorem isSystem : IsSystem ι k.fixingSubgroup (S.char ι) := ⟨k, ‹_›, S, rfl, rfl⟩
theorem isChar : IsChar k.fixingSubgroup (S.char ι) := ⟨_, _, S.char_hom ι⟩
theorem isChar_f : IsChar k.fixingSubgroup S.f := ⟨_, _, S.f_eq_char.symm⟩
theorem continuous_f : Continuous S.f := continuous_char k.fixingSubgroup_isOpen (map_continuous S.ρ)
@[simp] theorem dim_char : dim (S.char ι) = S.r := by simp [← char_hom]

theorem eigen_char (σ : k.fixingSubgroup) : eigen (S.char ι) σ = ((S.ρ σ).charpoly.map ι).roots := by
  rw [← char_hom, Systems.eigen_char, ← charpoly_map]; rfl

@[simp] theorem kernel_char : kernel (S.char ι) = kernel S.f := by ext; simp [mem_kernel, char, ι.injective.eq_iff]

variable {S ι}

theorem Good.inertia_le (h : S.Good p) : inertia p ≤ k.fixingSubgroup :=
  (Motives.inertia_le (InfiniteGalois.fixingSubgroup_isClosed k)).2 fun _ m => (h.unramified m).1

theorem goodAt_iff [Ideals k] {𝔭} : S.GoodAt 𝔭 ↔ S.Good (primeOf 𝔭) :=
  ⟨fun ⟨_, g, m⟩ => (Ideals.natCast_mem g.1).1 m ▸ g, fun g => ⟨_, g, (Ideals.natCast_mem g.1).2 rfl⟩⟩

variable [Links S]

theorem Good.isGood (h : S.Good p) (ι : ℚ_[ℓ] →+* ℂ) : IsGood ℓ (S.char ι) p := (Links.good_iff.1 h).2.comp ι

theorem isGood_iff (r : 0 < S.r) : IsGood ℓ (S.char ι) p ↔ S.Good p :=
  ⟨fun h => Links.good_iff.2 ⟨h.3.trans ((S.isChar ι).kernel_le (by simpa [← (S.isChar ι).cast_dim] using r.ne')), h.1, h.2, by simpa using h.3⟩, (·.isGood ι)⟩

variable (S) in
theorem eventually_goodAt [Ideals k] : ∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭 :=
  (tendsto_primeOf.eventually Links.eventually_good).mono fun 𝔭 h => goodAt_iff.2 (h (Ideals.prime_primeOf 𝔭))

end GaloisData

namespace Systems
namespace IsSystem

theorem isChar (h : IsSystem ι H f) : IsChar H f := by obtain ⟨k, _, S, rfl, rfl⟩ := h; exact S.isChar ι
theorem isOpen (h : IsSystem ι H f) : IsOpen (H : Set GalQ) := by obtain ⟨k, _, -, rfl, -⟩ := h; exact k.fixingSubgroup_isOpen
theorem finiteIndex (h : IsSystem ι H f) : H.FiniteIndex := finiteIndex_of_isOpen h.isOpen
protected theorem mem_adic (h : IsSystem ι H f) : f ∈ adic ι := by obtain ⟨k, _, S, rfl, rfl⟩ := h; exact mem_adic S.continuous_f

theorem exists_system (h : IsSystem ι H f) (e : k.fixingSubgroup = H) : ∃ S : GaloisData k ℓ, S.char ι = f := by
  obtain ⟨k', _, S, rfl, h⟩ := h
  obtain rfl : k = k' := by simpa only [InfiniteGalois.fixedField_fixingSubgroup] using congrArg IntermediateField.fixedField e
  exact ⟨S, h⟩

theorem exists_rational (h : IsSystem ι ⊤ f) : ∃ S : GaloisData ⊥ ℓ, S.char ι = f := h.exists_system (by simp)

variable [Calculus]

theorem eventually_good (h : IsSystem ι H f) : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ f p := by
  obtain ⟨k, _, S, rfl, rfl⟩ := h; exact (Links.eventually_good (S := S)).mono fun _ g h => (g h).isGood ι

theorem add (h : IsSystem ι H f) (k : IsSystem ι H f') : IsSystem ι H (f + f') := Operations.add h k
theorem mul (h : IsSystem ι H f) (k : IsSystem ι H f') : IsSystem ι H (f * f') := Operations.mul h k
theorem restrict (h : IsSystem ι H' f) (l : H ≤ H') (o : IsOpen (H : Set GalQ)) : IsSystem ι H (unit H * f) := Operations.restrict h l o
protected theorem conjugate (h : IsSystem ι H f) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : IsSystem ι H' (conjugate g f) := Operations.conjugate h g e
protected theorem induce (h : IsSystem ι H f) (l : H ≤ H') : IsSystem ι H' (induce H H' f) := Operations.induce h l
protected theorem unit (o : IsOpen (H : Set GalQ)) : IsSystem ι H (unit H) := by simpa using (Operations.one (ι := ι)).restrict le_top o

theorem sum {X : Type} {s : Finset X} {f : X → GalQ → ℂ} (o : IsOpen (H : Set GalQ)) (h : ∀ i ∈ s, IsSystem ι H (f i)) : IsSystem ι H (∑ i ∈ s, f i) :=
  s.sum_induction _ _ (fun _ _ => add) (Operations.zero o) h

theorem nsmul (h : IsSystem ι H f) (j : ℕ) : IsSystem ι H (j • f) := by
  simpa only [Finset.sum_const, Finset.card_range] using sum (s := .range j) h.isOpen fun _ _ => h

theorem pow_mul (h : IsSystem ι H' f') (k : IsSystem ι H f) (l : H ≤ H') : ∀ j : ℕ, IsSystem ι H (f' ^ j * f)
  | 0 => by simpa
  | j + 1 => by convert (h.restrict l k.isOpen).mul (h.pow_mul k l j) using 1; nth_rw 1 [← k.isChar.unit_mul]; ring

theorem pow (h : IsSystem ι H f) {j : ℕ} (n : j ≠ 0) : IsSystem ι H (f ^ j) := by simpa only [pow_sub_one_mul n] using h.pow_mul h le_rfl (j - 1)

theorem twist (h : IsSystem ι H f) (j : ℕ) : IsSystem ι H (⇑(cycloPow ι j) * f) := by
  convert Operations.cyclo.pow_mul h le_top j; ext; simp

end IsSystem

theorem cyclo_frobAt [Calculus] {𝔭} {σ : k.fixingSubgroup} (h : IsFrobAt 𝔭 σ) (l : inertia (primeOf 𝔭) ≤ k.fixingSubgroup) (n : primeOf 𝔭 ≠ ℓ) :
    cyclo ι σ = normOf 𝔭 := by
  obtain ⟨τ, s, m⟩ := Ideals.isFrobAt_exists_pow h l
  have q : (primeOf 𝔭).Prime := Ideals.prime_primeOf 𝔭
  simpa [eq_of_mem_kernel ((Operations.isGood_cyclo (ι := ι) q n).3 m), Operations.cyclo_frob q n s.1.mod, Ideals.normOf_eq] using
    map_pow (cycloPow ι 1) τ (degOf 𝔭)

namespace IsMotive

theorem isIrr (h : IsMotive ι H u) : IsIrr H u := let ⟨_, _, m⟩ := h; isIrr_of_mem m
theorem isChar (h : IsMotive ι H u) : IsChar H u := h.isIrr.isChar
theorem isOpen (h : IsMotive ι H u) : IsOpen (H : Set GalQ) := let ⟨_, s, _⟩ := h; s.isOpen
theorem finiteIndex (h : IsMotive ι H u) : H.FiniteIndex := finiteIndex_of_isOpen h.isOpen

variable [Calculus]

protected theorem mem_adic (h : IsMotive ι H u) : u ∈ adic ι := let ⟨_, s, m⟩ := h; mem_adic_of_mem_translates s.mem_adic (s.isChar.mem_translates m)

theorem eventually_good (h : IsMotive ι H u) : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ u p :=
  let ⟨_, s, m⟩ := h; s.eventually_good.mono fun _ g h => (g h).of_mem s.isChar m

protected theorem unit (o : IsOpen (H : Set GalQ)) : IsMotive ι H (unit H) := ⟨_, .unit o, by simp [isIrr_unit.pieces_eq]⟩

theorem twist (h : IsMotive ι H u) (j : ℕ) : IsMotive ι H (⇑(cycloPow ι j) * u) :=
  let ⟨_, s, m⟩ := h; ⟨_, s.twist j, s.isChar.pieces_twist _ ▸ Multiset.mem_map_of_mem _ m⟩

protected theorem conjugate (h : IsMotive ι H u) (e : ∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) : IsMotive ι H' (conjugate g u) :=
  let ⟨_, s, m⟩ := h; ⟨_, s.conjugate e, s.isChar.pieces_conjugate e ▸ Multiset.mem_map_of_mem _ m⟩

theorem of_mul (h : IsMotive ι H u) (k : IsMotive ι H v) (i : w ∈ pieces H (u * v)) : IsMotive ι H w :=
  let ⟨_, s, m⟩ := h; let ⟨_, t, n⟩ := k
  ⟨_, s.mul t, s.isChar.pieces_mul t.isChar ▸ Multiset.mem_bind.2 ⟨u, m, Multiset.mem_bind.2 ⟨v, n, i⟩⟩⟩

theorem of_restrict (h : IsMotive ι H' u) (l : H ≤ H') (o : IsOpen (H : Set GalQ)) (i : w ∈ pieces H (unit H * u)) : IsMotive ι H w :=
  let ⟨_, s, m⟩ := h; ⟨_, s.restrict l o, s.isChar.pieces_restrict l ▸ Multiset.mem_bind.2 ⟨u, m, i⟩⟩

theorem of_induce (h : IsMotive ι H u) (l : H ≤ H') (i : w ∈ pieces H' (induce H H' u)) : IsMotive ι H' w :=
  have := h.finiteIndex; let ⟨_, s, m⟩ := h; ⟨_, s.induce l, s.isChar.pieces_induce l ▸ Multiset.mem_bind.2 ⟨u, m, i⟩⟩

end IsMotive
end Systems

namespace Motive
variable [Calculus] {S S' : GaloisData k ℓ} (U : Motive S ι)

theorem char_mem : U.char ∈ pieces k.fixingSubgroup (S.char ι) := Links.mem_pieces.2 ⟨U, rfl⟩

theorem isMotive : IsMotive ι k.fixingSubgroup U.char := ⟨_, S.isSystem ι, U.char_mem⟩

theorem isTwist_iff (U' : Motive S' ι) : U.IsTwist U' ↔ ∃ j, U'.char = ⇑(cycloPow ι j) * U.char := exists_congr fun j => by
  have := Characters.mem_pieces_iff_hom (irreducible_twistRep U.irreducible (cycloPow ι j)) (ρ := U'.ρ) fun V s => (U'.irreducible.2 V s).elim (fun e => ⟨⊤, fun _ _ _ => trivial, e ▸ isCompl_bot_top⟩)
    fun e => ⟨⊥, by simp [IsStable], e ▸ isCompl_top_bot⟩
  rw [char_twistRep, IsIrr.pieces_eq ⟨_, _, U'.irreducible, rfl⟩, Multiset.mem_singleton, eq_comm] at this
  simpa [twistRep] using this.symm

omit [Calculus] in
theorem isPower_iff : U.IsPower ↔ ∃ j, U.char = unit k.fixingSubgroup * ⇑(cycloPow ι j) := exists_congr fun j => by
  obtain ⟨d, ρ, i, -⟩ := U
  constructor <;> intro h
  · obtain rfl : d = 1 := by
      have : Nonempty (Fin d) := ⟨0, i.1⟩
      have := (i.2 (ℂ ∙ 1) fun σ x m => by simpa [show ρ σ = _ from h σ, smul_mulVec] using Submodule.smul_mem _ _ m).resolve_left (by simp)
      have e := finrank_span_singleton (K := ℂ) (one_ne_zero (α := Fin d → ℂ))
      rw [this] at e; simpa using e
    exact char_eq (fun _ h => by simp [unit_of_notMem h]) fun σ => by simp [show ρ σ = _ from h σ, unit_of_mem σ.2]
  · obtain rfl : d = 1 := by simpa [char_one, -cycloPow_apply] using congrFun h 1
    intro σ; ext a b
    simpa [Subsingleton.elim a 0, Subsingleton.elim b 0, trace, unit_of_mem σ.2] using congrFun h σ

end GaussianFoundations.SlidingFunctions.Motive
end
end

-- SlidingFunctions/Systems/Ideals.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives GaussianFoundations.Motives.Arithmetic NumberField IsDedekindDomain Module
open scoped Pointwise Classical
variable {𝔓 𝔔 : Ideal (𝓞 Qbar)} {p n m j : ℕ} {σ τ g : GalQ}

def Raises (𝔓 : Ideal (𝓞 Qbar)) (n : ℕ) (σ : GalQ) : Prop := ∀ x, σ • x - x ^ n ∈ 𝔓

theorem raises_iff : Raises 𝔓 n σ ↔ ∀ x, Ideal.Quotient.mk 𝔓 (σ • x) = Ideal.Quotient.mk 𝔓 x ^ n := by simp only [Raises, ← map_pow, Ideal.Quotient.eq]

namespace Raises

theorem pow (h : Raises 𝔓 n σ) (j : ℕ) : Raises 𝔓 (n ^ j) (σ ^ j) := by
  rw [raises_iff] at *
  induction j with
  | zero => simp
  | succ j ih => intro x; rw [pow_succ', mul_smul, h, ih, pow_succ, pow_mul]

theorem conj (h : Raises 𝔓 n σ) (g : GalQ) : Raises (g • 𝔓) n (g * σ * g⁻¹) := conj_mem h g

variable [𝔓.IsPrime]

theorem smul_eq (h : Raises 𝔓 n σ) (z : n ≠ 0) : σ • 𝔓 = 𝔓 := by
  rw [smul_eq_iff_eq_inv_smul]; ext x
  rw [Ideal.mem_inv_pointwise_smul_iff, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, raises_iff.1 h, pow_eq_zero_iff z]

theorem div (h : Raises 𝔓 n σ) (k : Raises 𝔓 n τ) (x) : (σ⁻¹ * τ) • x - x ∈ 𝔓 := by
  rw [raises_iff] at h k
  refine Ideal.Quotient.eq_zero_iff_mem.1 (eq_zero_of_pow_eq_zero (n := n) ?_)
  rw [← h, smul_sub, mul_smul, smul_inv_smul, map_sub, h, k, sub_self]

theorem cyclo {ℓ : ℕ} [l : Fact ℓ.Prime] (h : Raises 𝔓 n σ) (q : p.Prime) (ne : p ≠ ℓ) (m : (p : 𝓞 Qbar) ∈ 𝔓) :
    (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1 = n := by
  refine PadicInt.ext_of_toZModPow.1 fun j => ?_
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (ℓ ^ j)
  let x := z.toInteger
  have o : x ^ ℓ ^ j = 1 := z.toInteger_isPrimitiveRoot.pow_eq_one
  have : σ • x = x ^ n := by
    have := geom_sum₂_mul (σ • x) (x ^ n) (ℓ ^ j)
    rw [← smul_pow', pow_right_comm x n (ℓ ^ j), o, smul_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
    refine this.resolve_left fun e => ?_
    have : CharP (𝓞 Qbar ⧸ 𝔓) p := (CharP.charP_iff_prime_eq_zero q).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
    replace e := congrArg (Ideal.Quotient.mk 𝔓) e
    simp [raises_iff.1 h, geom_sum₂_self, ((IsUnit.of_pow_eq_one o (NeZero.ne _)).map (Ideal.Quotient.mk 𝔓)).ne_zero, CharP.cast_eq_zero_iff _ p,
      Nat.prime_dvd_prime_iff_eq q l.out, ne] at e
  have e := (cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ z.pow_eq_one).symm.trans (show σ ζ = ζ ^ n from congrArg Subtype.val this)
  rw [(z.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← z.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
  simpa using e

end Raises

namespace Proof

theorem finite_field {F : Type} [Field F] [Finite F] [CharP F p] (q : p.Prime) (c : Nat.card F = p ^ n) : (∀ j, (∀ x : F, x ^ p ^ j = x) ↔ n ∣ j) ∧
    ∀ {R : Type} [CommRing R] [IsDomain R] (φ ψ : F →+* R), ∃ j, ∀ x, ψ x = φ x ^ p ^ j := by
  have := Fact.mk q
  let _ := ZMod.algebra F p
  let fr := FiniteField.frobeniusAlgHom (ZMod p) F
  have e (j : ℕ) x : (fr ^ j) x = x ^ p ^ j := by rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  have d : finrank (ZMod p) F = n := Nat.pow_right_injective q.two_le (by simpa [c] using (natCard_eq_pow_finrank (K := ZMod p) (V := F)).symm)
  refine ⟨fun j => ?_, fun {R} _ _ φ ψ => ?_⟩
  · simp only [← d, ← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff, ← e]; rfl
  have := charP_of_injective_ringHom φ.injective p
  let _ := ZMod.algebra R p
  let a (φ : F →+* R) : F →ₐ[ZMod p] R := ⟨φ, RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ..)) _)⟩
  obtain ⟨j, h⟩ := (Function.Injective.bijective_of_nat_card_le (f := fun j : Fin (finrank (ZMod p) F) => (a φ).comp (fr ^ j.1))
    (fun i j h => (FiniteField.bijective_frobeniusAlgHom_pow _ F).1 (AlgHom.ext fun x => φ.injective congr($h x)))
    (by simpa using card_algHom_le_finrank (ZMod p) F R)).2 (a ψ)
  exact ⟨j, fun x => by rw [← map_pow, ← e]; exact congr($h x).symm⟩

variable {k : IntermediateField ℚ Qbar} [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k))
local instance fgx1154_1 : FoundationFieldType (@Ideal.Quotient.field) := @Ideal.Quotient.field

theorem residue : (primeOf 𝔭).Prime ∧ 0 < degOf 𝔭 ∧ normOf 𝔭 = primeOf 𝔭 ^ degOf 𝔭 ∧ CharP (𝓞 k ⧸ 𝔭.asIdeal) (primeOf 𝔭) := by
  let _ := Fintype.ofFinite (𝓞 k ⧸ 𝔭.asIdeal)
  obtain ⟨p, c, n, q, e⟩ := FiniteField.card' (𝓞 k ⧸ 𝔭.asIdeal)
  replace e : normOf 𝔭 = p ^ n.1 := by
    rw [normOf, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    exact e
  rw [degOf, primeOf, e, q.pow_minFac n.2.ne', Nat.log_pow q.one_lt]
  exact ⟨q, n.2, rfl, c⟩

theorem natCast_mem (q : p.Prime) : (p : 𝓞 k) ∈ 𝔭.asIdeal ↔ primeOf 𝔭 = p := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, (residue 𝔭).2.2.2.cast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq (residue 𝔭).1 q]

theorem primeOf_mem (𝔓 : Ideal (𝓞 Qbar)) [𝔓.LiesOver 𝔭.asIdeal] : (primeOf 𝔭 : 𝓞 Qbar) ∈ 𝔓 := by
  simpa using (𝔓.mem_of_liesOver 𝔭.asIdeal _).1 ((natCast_mem 𝔭 (residue 𝔭).1).2 rfl)

theorem exists_over : ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭.asIdeal :=
  (Ideal.exists_maximal_ideal_liesOver_of_isIntegral 𝔭.asIdeal).imp fun _ h => ⟨h.1.isPrime, h.2⟩

variable (k) in
theorem exists_under [𝔓.IsPrime] (q : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔓) : ∃ 𝔭 : HeightOneSpectrum (𝓞 k), primeOf 𝔭 = p ∧ 𝔓.LiesOver 𝔭.asIdeal :=
  have : (p : 𝓞 k) ∈ 𝔓.under (𝓞 k) := by simpa [Ideal.mem_under]
  ⟨⟨𝔓.under _, inferInstance, fun e => by simp [e, q.ne_zero] at this⟩, (natCast_mem _ q).1 this, ⟨rfl⟩⟩

theorem mem_idealsOver : 𝔭 ∈ idealsOver k p ↔ primeOf 𝔭 = p := by
  suffices {𝔭 : HeightOneSpectrum (𝓞 k) | primeOf 𝔭 = p}.Finite by simp [idealsOver, this]
  obtain rfl | z := eq_or_ne p 0
  · simp [(residue _).1.ne_zero]
  exact (Ideal.finite_factors (I := .span {(p : 𝓞 k)}) (by simpa)).subset fun 𝔭 e => Ideal.dvd_span_singleton.2 ((natCast_mem 𝔭 (e ▸ (residue 𝔭).1)).2 e)

omit [NumberField k] in
theorem smul_integer (m : g ∈ k.fixingSubgroup) (y : 𝓞 k) : g • algebraMap _ (𝓞 Qbar) y = algebraMap _ _ y := Subtype.ext (m y.1)

omit [NumberField k] in
theorem liesOver_smul (m : g ∈ k.fixingSubgroup) (h : 𝔓.LiesOver 𝔭.asIdeal) : (g • 𝔓).LiesOver 𝔭.asIdeal :=
  ⟨h.1.trans (Ideal.ext fun y => by simp [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_integer (inv_mem m)])⟩

section
variable (𝔓) [𝔓.IsPrime] [𝔓.LiesOver 𝔭.asIdeal]
include 𝔭

theorem exists_raises (h : ∀ y : 𝓞 k, g • algebraMap _ (𝓞 Qbar) y - algebraMap _ _ y ^ primeOf 𝔭 ^ j ∈ 𝔓) :
    ∃ σ ∈ k.fixingSubgroup, Raises 𝔓 (primeOf 𝔭 ^ j) (g * σ) := by
  obtain ⟨ψ, s, e⟩ := exists_pow_hom (residue 𝔭).1 (primeOf_mem 𝔭 𝔓) j
  obtain ⟨σ, m, i⟩ := exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed k) (φ := (Ideal.Quotient.mk 𝔓).comp (MulSemiringAction.toRingHom _ _ g))
    (Ideal.Quotient.mk_surjective.comp (MulAction.surjective g)) s fun x i => by
      rw [e]; exact Ideal.Quotient.eq.2 (h ⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup k).le fun g => congrArg Subtype.val (i g g.2)⟩,
        (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩)
  exact ⟨σ, m, raises_iff.2 (by simpa [e, mul_smul] using i)⟩

theorem dvd_iff : degOf 𝔭 ∣ j ↔ ∃ σ ∈ k.fixingSubgroup, Raises 𝔓 (primeOf 𝔭 ^ j) σ := by
  obtain ⟨q, -, e, _⟩ := residue 𝔭
  rw [normOf, Ideal.absNorm_eq_natCard] at e
  rw [← (finite_field (F := 𝓞 k ⧸ 𝔭.asIdeal) q e).1, Ideal.Quotient.mk_surjective.forall]
  conv_lhs => intro y; rw [eq_comm, ← map_pow, Ideal.Quotient.eq, 𝔓.mem_of_liesOver 𝔭.asIdeal, map_sub, map_pow]
  exact ⟨fun h => by simpa using exists_raises 𝔓 𝔭 (g := 1) (by simpa), fun ⟨σ, m, h⟩ y => by simpa [smul_integer m] using h (algebraMap _ _ y)⟩

theorem exists_raises_mul (h : (g⁻¹ • 𝔓).LiesOver 𝔭.asIdeal) : ∃ j, ∃ σ ∈ k.fixingSubgroup, Raises 𝔓 (primeOf 𝔭 ^ j) (g * σ) := by
  obtain ⟨q, -, e, _⟩ := residue 𝔭
  rw [normOf, Ideal.absNorm_eq_natCard] at e
  obtain ⟨j, i⟩ := (finite_field (F := 𝓞 k ⧸ 𝔭.asIdeal) q e).2 (algebraMap _ (𝓞 Qbar ⧸ 𝔓))
    (Ideal.Quotient.lift _ ((Ideal.Quotient.mk 𝔓).comp ((MulSemiringAction.toRingHom _ _ g).comp (algebraMap ..))) fun y m =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_inv_pointwise_smul_iff.1 (h.1.le m)))
  exact ⟨j, exists_raises 𝔓 𝔭 fun y => Ideal.Quotient.eq.1 (i (Ideal.Quotient.mk _ y))⟩

theorem exists_smul_over [𝔔.IsPrime] (h : 𝔔.LiesOver 𝔭.asIdeal) : ∃ σ ∈ k.fixingSubgroup, σ • 𝔓 = 𝔔 := by
  obtain ⟨g, rfl⟩ := exists_smul_prime (residue 𝔭).1 (primeOf_mem 𝔭 𝔓) (primeOf_mem 𝔭 𝔔)
  obtain ⟨j, σ, m, r⟩ := exists_raises_mul 𝔓 𝔭 (g := g⁻¹) (by rwa [inv_inv])
  exact ⟨σ, m, by rw [← inv_smul_eq_iff, ← mul_smul, r.smul_eq (pow_ne_zero _ (residue 𝔭).1.ne_zero)]⟩

theorem selects (h : Raises 𝔓 (primeOf 𝔭) τ) (l : inertia (primeOf 𝔭) ≤ k.fixingSubgroup) : Selects τ 𝔭 := by
  refine ⟨⟨𝔓, ‹_›, primeOf_mem 𝔭 𝔓, h⟩, fun {j} => ?_, 𝔓, ‹_›, ‹_›, (residue 𝔭).2.2.1 ▸ h.pow _⟩
  rw [dvd_iff 𝔓]
  exact ⟨fun m => ⟨_, m, h.pow j⟩, fun ⟨σ, m, r⟩ => (Subgroup.mul_mem_cancel_left _ (inv_mem m)).1 (l (InInertia.mem ⟨𝔓, ‹_›, primeOf_mem 𝔭 𝔓, r.div (h.pow j)⟩))⟩

end

theorem exists_conj {σ τ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → IsFrobAt 𝔭 τ → ∃ g, InInertiaAt 𝔭 ((g * σ * g⁻¹)⁻¹ * τ) := fun ⟨𝔓, _, _, s⟩ ⟨𝔔, q, o, t⟩ => by
  obtain ⟨g, m, rfl⟩ := exists_smul_over 𝔓 𝔭 o
  exact ⟨⟨g, m⟩, _, q, o, (Raises.conj s g).div t⟩

theorem exists_selects (q : p.Prime) (h : IsFrobenius p τ) (l : inertia p ≤ k.fixingSubgroup) : ∃ 𝔭 : GalQ → HeightOneSpectrum (𝓞 k),
    (∀ 𝔮, primeOf 𝔮 = p ↔ ∃ g, 𝔭 g = 𝔮) ∧ (∀ g, Selects (g⁻¹ * τ * g) (𝔭 g)) ∧ ∀ g g', 𝔭 g = 𝔭 g' ↔ ∃ j : ℕ, g⁻¹ * τ ^ j * g' ∈ k.fixingSubgroup := by
  obtain ⟨𝔓, _, m, (h : Raises 𝔓 p τ)⟩ := h
  choose 𝔭 e o using fun g : GalQ => exists_under k q (natCast_mem_smul m g⁻¹)
  have eq {g 𝔮} (h : (g⁻¹ • 𝔓).LiesOver 𝔮.asIdeal) : 𝔭 g = 𝔮 := HeightOneSpectrum.ext ((o g).1.trans h.1.symm)
  refine ⟨𝔭, fun 𝔮 => ⟨?_, fun ⟨g, h⟩ => h ▸ e g⟩, fun g => selects (g⁻¹ • 𝔓) _ (by simpa [e] using h.conj g⁻¹) (by rwa [e]),
    fun g g' => ⟨fun i => ?_, fun ⟨j, i⟩ => eq ?_⟩⟩
  · rintro rfl
    obtain ⟨𝔔, _, i⟩ := exists_over 𝔮
    obtain ⟨g, rfl⟩ := exists_smul_prime q m (primeOf_mem 𝔮 𝔔)
    exact ⟨g⁻¹, eq (by rwa [inv_inv])⟩
  · obtain ⟨j, σ, i, r⟩ := exists_raises_mul (g'⁻¹ • 𝔓) (𝔭 g') (g := g'⁻¹ * g) (by simpa [mul_smul, i] using o g)
    rw [e] at r
    exact ⟨j, by simpa [mul_assoc] using mul_mem i (l (InInertia.mem ⟨_, inferInstance, natCast_mem_smul m _, r.div ((h.pow j).conj _)⟩))⟩
  · simpa [mul_smul, (h.pow j).smul_eq (pow_ne_zero _ q.ne_zero)] using liesOver_smul _ i (o g')

theorem induce_pow {x} (q : p.Prime) (h : IsFrobenius p τ) (l : inertia p ≤ k.fixingSubgroup) (c : x ∈ classes ℂ k.fixingSubgroup) (i : inertia p ≤ kernel x) :
    induce k.fixingSubgroup ⊤ x (τ ^ j) = ∑ 𝔭 ∈ idealsOver k p with degOf 𝔭 ∣ j, degOf 𝔭 * x ((frobAt 𝔭).1 ^ (j / degOf 𝔭)) := by
  obtain ⟨𝔭, e, s, eq⟩ := exists_selects q h l
  have w (g : GalQ) (j : ℕ) : (g⁻¹ * τ * g) ^ j = g⁻¹ * τ ^ j * g := by simpa using conj_pow (a := g⁻¹)
  rw [induce_apply, ← Finset.sum_fiberwise_of_maps_to (g := 𝔭) fun g _ => (mem_idealsOver _).2 ((e _).2 ⟨g, rfl⟩), Finset.sum_filter]
  refine Finset.sum_congr rfl fun 𝔮 m => ?_
  obtain rfl := (mem_idealsOver _).1 m
  rw [← mul_ite_zero, ← nsmul_eq_mul]
  refine (Finset.sum_eq_card_nsmul fun g m => ?_).trans (congrArg (· • _) ?_)
  · have s := (Finset.mem_filter.1 m).2 ▸ s g
    rw [← w]; split_ifs with d
    · obtain ⟨u, 𝔓, _, _, m⟩ := exists_conj 𝔮 (Classical.epsilon_spec ⟨_, s.3⟩) s.3
      conv_lhs => rw [← Nat.mul_div_cancel' d, pow_mul]
      rw [IsGood.apply_pow ⟨q, q.ne_zero, i⟩ (τ := u * frobAt 𝔮 * u.1⁻¹) (InInertia.mem ⟨𝔓, ‹_›, primeOf_mem _ _, m⟩), conj_pow,
        ← c.2 _ (inv_mem u.2), inv_mul_cancel_left]
    · exact c.1 _ (mt s.2.1 d)
  obtain ⟨g, m⟩ := (e 𝔮).1 rfl
  choose r a b using fun j : ℕ => existsUnique_reps (σ := τ ^ j * g) (relIndex_ne_zero k.fixingSubgroup ⊤) trivial
  have mod i j : r i = r j ↔ i ≡ j [MOD degOf 𝔮] := by
    wlog le : i ≤ j generalizing i j
    · rw [eq_comm, Nat.ModEq.comm, this j i (le_of_not_ge le)]
    obtain ⟨j, rfl⟩ := exists_add_of_le le
    rw [Nat.left_modEq_add_iff, ← m, ← (s g).2, w, ← Subgroup.mul_mem_cancel_left _ (a i).2,
      show (r i)⁻¹ * (τ ^ i * g) * (g⁻¹ * τ ^ j * g) = (r i)⁻¹ * (τ ^ (i + j) * g) by group]
    exact ⟨fun e => e ▸ (a _).2, fun h => b _ _ ⟨(a i).1, h⟩⟩
  refine (Finset.card_bij (s := .range _) (fun j _ => r j) (fun j _ => ?_) (fun i u j v e => ((mod i j).1 e).eq_of_lt_of_lt (by simpa using u) (by simpa using v))
    fun g' u => ?_).symm.trans (Finset.card_range _)
  · exact Finset.mem_filter.2 ⟨(a j).1, m ▸ (eq ..).2 ⟨j, (a j).2⟩⟩
  · rw [Finset.mem_filter, ← m, eq] at u
    obtain ⟨u, j, v⟩ := u
    exact ⟨j % degOf 𝔮, Finset.mem_range.2 (Nat.mod_lt _ (residue 𝔮).2.1), ((mod ..).2 (Nat.mod_modEq ..)).trans (b _ _ ⟨u, v⟩).symm⟩

end Proof

open Proof in
instance ideals {k : IntermediateField ℚ Qbar} [NumberField k] : Ideals k where
  prime_primeOf 𝔭 := (residue 𝔭).1
  degOf_pos 𝔭 := (residue 𝔭).2.1
  normOf_eq 𝔭 := (residue 𝔭).2.2.1
  natCast_mem := Proof.natCast_mem _
  mem_idealsOver := mem_idealsOver _
  sum_degOf_le p := by
    obtain e | ⟨𝔭, m⟩ := (idealsOver k p).eq_empty_or_nonempty
    · simp [e]
    have q : p.Prime := by rw [← (mem_idealsOver _).1 m]; exact (residue 𝔭).1
    have : ∏ 𝔭 ∈ idealsOver k p, 𝔭.asIdeal ∣ .span {(p : 𝓞 k)} :=
      Finset.prod_dvd_of_coprime (fun 𝔭 _ 𝔮 _ n => Ideal.isCoprime_of_isMaximal (mt HeightOneSpectrum.ext n))
        fun 𝔭 m => Ideal.dvd_span_singleton.2 ((Proof.natCast_mem 𝔭 q).2 ((mem_idealsOver _).1 m))
    replace := map_dvd Ideal.absNorm this
    have e 𝔭 (m : 𝔭 ∈ idealsOver k p) : 𝔭.asIdeal.absNorm = p ^ degOf 𝔭 := by rw [← (mem_idealsOver _).1 m, ← (residue 𝔭).2.2.1, normOf]
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
      Finset.prod_congr rfl e, Finset.prod_pow_eq_pow_sum] at this
    exact (Nat.pow_dvd_pow_iff_le_right q.one_lt).1 this
  isFrobAt_frobAt 𝔭 := by
    obtain ⟨𝔓, _, _⟩ := exists_over 𝔭
    obtain ⟨σ, m, r⟩ := (dvd_iff 𝔓 𝔭).1 dvd_rfl
    exact Classical.epsilon_spec (p := IsFrobAt 𝔭) ⟨⟨σ, m⟩, 𝔓, ‹_›, ‹_›, (residue 𝔭).2.2.1 ▸ r⟩
  isFrobAt_conj := fun ⟨_, _, o, h⟩ g => ⟨_, inferInstance, liesOver_smul _ g.2 o, conj_mem h g.1⟩
  isFrobAt_exists_conj := exists_conj _
  inInertiaAt_inInertia := fun ⟨𝔓, q, _, h⟩ => ⟨𝔓, q, primeOf_mem .., h⟩
  exists_inInertiaAt q := fun ⟨𝔓, i, m, h⟩ => (exists_under k q m).imp fun _ o => ⟨o.1, 𝔓, i, o.2, h⟩
  isFrobAt_exists_pow {𝔭 σ} := fun ⟨𝔓, i, _, h⟩ l => by
    obtain ⟨τ, t⟩ := exists_frobenius_at (residue 𝔭).1 (primeOf_mem 𝔭 𝔓)
    exact ⟨τ, selects 𝔓 𝔭 t l, InInertia.mem ⟨𝔓, i, primeOf_mem .., (Raises.pow t _).div ((residue 𝔭).2.2.1 ▸ h)⟩⟩
  exists_selects := exists_selects
  induce_pow q := fun ⟨τ, h, m⟩ l c i j => ((IsGood.induce ⟨q, q.ne_zero, i⟩).apply_pow m j).trans (induce_pow q h l c i)

variable {k : IntermediateField ℚ Qbar} [NumberField k]

theorem exists_degree_one (q : p.Prime) (h : IsFrobenius p σ) (m : σ ∈ k.fixingSubgroup) : ∃ 𝔭, normOf 𝔭 = p ∧ IsFrobAt 𝔭 ⟨σ, m⟩ := by
  obtain ⟨𝔓, i, a, h⟩ := h
  obtain ⟨𝔭, rfl, o⟩ := Proof.exists_under k q a
  have e := (Proof.residue 𝔭).2.2.1
  rw [Nat.dvd_one.1 ((Proof.dvd_iff 𝔓 𝔭).2 ⟨σ, m, by rwa [pow_one]⟩), pow_one] at e
  exact ⟨𝔭, e, 𝔓, i, o, e ▸ h⟩

theorem isFrobenius_normOf {𝔭} {σ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → IsFrobenius (normOf 𝔭) σ := fun ⟨𝔓, i, _, h⟩ =>
  ⟨𝔓, i, by simpa [normOf] using (𝔓.mem_of_liesOver 𝔭.asIdeal _).1 𝔭.asIdeal.absNorm_mem, h⟩

end GaussianFoundations.SlidingFunctions.Systems
end
end

-- SlidingFunctions/RationalRelations/Orbits.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Filter Matrix Function Set
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : Coefs ℓ} {x y : Fin M.s → ℚ_[ℓ]}

variable (M) in
def fn (i : M.TypeIndex) : (Fin M.s → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] GalQ → ℚ_[ℓ] := mulVecLin (.of fun σ j => (M.form i σ j : ℚ_[ℓ]))

theorem fn_apply (i x σ) : fn M i x σ = ∑ j, (M.form i σ j : ℚ_[ℓ]) * x j := rfl

theorem fn_coe (i) (x : Fin M.s → ℤ_[ℓ]) (σ) : fn M i (x ·) σ = (M.form i σ ⬝ᵥ x : ℤ_[ℓ]) := by simp [fn_apply, dotProduct, PadicInt.coe_sum]

theorem continuous_form (i) : Continuous (M.form i) := continuous_const.matrix_vecMul (map_continuous M.act)

theorem continuous_fn (i x) : Continuous (fn M i x) := by
  rw [funext (fn_apply i x)]
  exact continuous_finsetSum _ fun j _ => .mul_const (continuous_subtype_val.comp ((continuous_apply j).comp (continuous_form i))) _

theorem exists_multiple {s : ℕ} (x : Fin s → ℚ_[ℓ]) : ∃ (n : ℕ) (y : Fin s → ℤ_[ℓ]), n ≠ 0 ∧ (fun j => (y j : ℚ_[ℓ])) = n • x := by
  obtain ⟨n, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).smul_const x).norm.eventually_le_const
    (u := 1) (by simp)).exists
  exact ⟨ℓ ^ n, fun j => ⟨_, (norm_le_pi_norm _ j).trans h⟩, NeZero.ne _, by ext; simp⟩

theorem fn_injective : Injective (fn M 0) := (injective_iff_map_eq_zero _).2 fun x h => by
  obtain ⟨n, y, z, e⟩ := exists_multiple x
  obtain rfl := M.faithful y fun σ => Subtype.ext ((fn_coe 0 y σ).symm.trans (by rw [e, map_nsmul, h, smul_zero]; rfl))
  exact (smul_eq_zero_iff_right z).1 e.symm

theorem act_eq {p σ τ} (g : M.Good p) (h : σ⁻¹ * τ ∈ inertia p) : M.act τ = M.act σ := by
  rw [← mul_inv_cancel_left σ τ, map_mul, g.unramified _ h, mul_one]

variable (M) in
structure Orbit where
  p : Nat.Primes
  F : GalQ
  good : M.Good p
  frob : IsFrobMod p F
  i : M.TypeIndex
  k : ℕ

namespace Orbit
variable (o : Orbit M)

abbrev σ : GalQ := o.F ^ o.k

def form (j : Fin M.s) : ℚ_[ℓ] := M.form o.i o.σ j

def pow (α : ℂ) : ℂ := (α * Real.log o.p).exp ^ o.k

end Orbit

structure Free {n : ℕ} (o : Fin n → Orbit M) : Prop where
  primes : Injective fun j => (o j).p
  forms : LinearIndependent ℚ_[ℓ] fun j => (o j).form

theorem Free.cons_primes {n} {o : Fin n → Orbit M} (h : Free o) {b : Orbit M} (m : b.p ∉ range fun j => (o j).p) :
    Injective fun j => (vecCons b o j).p := by
  convert Fin.cons_injective_of_injective m h.primes using 1
  exact Fin.comp_cons Orbit.p b o

theorem Free.bijective {o : Fin M.s → Orbit M} (h : Free o) : Bijective fun x j => (o j).form ⬝ᵥ x :=
  have u := (linearIndependent_rows_iff_isUnit (A := .of fun j => (o j).form)).1 h.forms
  ⟨mulVec_injective_iff_isUnit.2 u, mulVec_surjective_iff_isUnit.2 u⟩

def Nearly {𝕜 : Type} [NormedField 𝕜] (w : Orbit M → 𝕜) : Prop := ∀ (b : Orbit M) (o : Fin M.s → Orbit M) (a : Fin (M.s + 1) → ℤ), Free o →
  b.p ∉ range (fun j => (o j).p) → (∀ x, ∃ j, (vecCons b o j).form ⬝ᵥ x ≠ a j) → ∀ K ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ m : Fin (M.s + 1) → ℤ, (∀ j, |(m j : ℝ)| ≤ (ℓ ^ 6) ^ N) ∧ m ⬝ᵥ a ≠ 0 ∧ K ^ N * ‖∑ j, m j * w (vecCons b o j)‖ < 1

variable [Systems.Densities]

variable (M) in
theorem ext_orbits {E : Set Nat.Primes} (fin : E.Finite) {f g : GalQ → ℚ_[ℓ]} (c : Continuous f) (c' : Continuous g)
    (h : ∀ o : Orbit M, o.p ∉ E → o.i = 0 → f o.σ = g o.σ) : f = g := by
  have e : ∀ᶠ p : ℕ in atTop, p ∉ (·.1) '' E := Nat.cofinite_eq_atTop ▸ (fin.image _).eventually_cofinite_notMem
  refine c.ext_on (Systems.Densities.chebotarev (Systems.usual_le_atTop (e.and (M.unramified.and (eventually_ne_atTop ℓ))))) c' ?_
  rintro σ ⟨p, hp, ⟨n, u, l⟩, F⟩
  simpa [Orbit.σ] using h ⟨⟨p, hp⟩, σ, ⟨hp, l, u hp⟩, F.mod, 0, 1⟩ (fun m => n ⟨_, m, rfl⟩) rfl

variable (M) in
theorem exists_free {E : Set Nat.Primes} (fin : E.Finite) {n} (le : n ≤ M.s) : ∃ o : Fin n → Orbit M, Free o ∧ ∀ j, (o j).p ∉ E := by
  induction n with
  | zero => exact ⟨![], ⟨injective_of_subsingleton _, linearIndependent_empty_type⟩, by simp⟩
  | succ n ih
  obtain ⟨o, f, off⟩ := ih (by omega)
  suffices ∃ b : Orbit M, b.p ∉ E ∪ range (fun j => (o j).p) ∧ b.form ∉ Submodule.span ℚ_[ℓ] (range fun j => (o j).form) by
    obtain ⟨b, m, i⟩ := this
    refine ⟨vecCons b o, ⟨f.cons_primes (m <| .inr ·), ?_⟩, Fin.cases (m <| .inl ·) off⟩
    convert linearIndependent_finCons.2 ⟨f.forms, i⟩ using 1
    exact Fin.comp_cons Orbit.form b o
  by_contra! h
  obtain ⟨x, z, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := mulVecLin (.of fun j => (o j).form)) (by simpa))
  refine n (fn_injective (ext_orbits M (fin.union (finite_range fun j => (o j).p)) (continuous_fn ..) (continuous_fn ..) fun b m e => ?_))
  rw [map_zero, ← e]
  exact Submodule.span_le (p := LinearMap.ker ((dotProductBilin ℚ_[ℓ] ℚ_[ℓ]).flip x)).2 (range_subset_iff.2 (congrFun z)) (h b m)

end GaussianFoundations.SlidingFunctions.Relations
end
end

-- SlidingFunctions/Consequences/IndependenceOfChoices.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems
open scoped Classical
variable {G G' : Type} [Group G] [Group G'] {H : Subgroup G} {f : G → ℂ}

theorem isIrreducible_comp {X Y : Type} {n} {ρ : X → Matrix (Fin n) (Fin n) ℂ} {e : Y → X} (s : e.Surjective) : IsIrreducible (ρ ∘ e) ↔ IsIrreducible ρ := by
  simp only [IsIrreducible, IsStable, s.forall, Function.comp]

theorem isSemisimple_of_irreducible {X : Type} {n} {ρ : X → Matrix (Fin n) (Fin n) ℂ} (h : IsIrreducible ρ) : IsSemisimple ρ := fun V s => by
  obtain rfl | rfl := h.2 V s
  exacts [⟨⊤, by simp [IsStable], isCompl_bot_top⟩, ⟨⊥, by simp [IsStable], isCompl_top_bot⟩]

theorem isChar_trace {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ) : IsChar ⊤ fun g => (ρ g).trace :=
  isChar_of (fun g => ρ g) ρ.map_one (by simp) (by simp) fun _ => rfl

theorem isIrr_trace {n} {ρ : G →* Matrix (Fin n) (Fin n) ℂ} (h : IsIrreducible ρ) : IsIrr ⊤ fun g => (ρ g).trace :=
  ⟨n, ρ.comp (Subgroup.subtype ⊤), (isIrreducible_comp (ρ := ρ) (e := ((↑) : (⊤ : Subgroup G) → G)) fun g => ⟨⟨g, trivial⟩, rfl⟩).2 h, char_eq (by simp) fun _ => rfl⟩

variable [Calculus]

theorem splits_pieces (c : IsChar H f) (e : G' ≃* H) : Splits (fun g => f (e g)) ((pieces H f).map fun (u : G → ℂ) g => u (e g)) := by
  refine ⟨funext fun g => by rw [← congrFun c.sum_pieces, Pi.multiset_sum_apply, Pi.multiset_sum_apply, Multiset.map_map]; rfl, Multiset.forall_mem_map_iff.2 fun u m => ?_⟩
  obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem m
  exact ⟨d, ρ.comp e.toMonoidHom, (isIrreducible_comp (ρ := ρ) (e := e) e.surjective).2 i, funext fun g => char_coe ρ (e g)⟩

theorem splits_iff (c : IsChar H f) (e : G' ≃* H) {s} : Splits (fun g => f (e g)) s ↔ s = (pieces H f).map fun (u : G → ℂ) g => u (e g) := by
  refine ⟨fun ⟨sum, irr⟩ => ?_, fun h => h ▸ splits_pieces c e⟩
  have (ψ) (m : ψ ∈ s) : ∃ u, IsIrr H u ∧ ∀ g, u (e g) = ψ g := by
    obtain ⟨d, ρ, i, rfl⟩ := irr ψ m
    exact ⟨_, ⟨d, ρ.comp e.symm.toMonoidHom, (isIrreducible_comp e.symm.surjective).2 i, rfl⟩, by simp⟩
  choose! up irr eq using this
  have : f = (s.map up).sum := funext fun σ => by
    rw [Pi.multiset_sum_apply, Multiset.map_map]
    by_cases m : σ ∈ H
    · obtain ⟨g, rfl⟩ : ∃ g, (e g).1 = σ := ⟨e.symm ⟨σ, m⟩, by simp⟩
      rw [← congrFun sum g, Pi.multiset_sum_apply]
      exact congrArg _ (Multiset.map_congr rfl fun ψ m => (eq ψ m g).symm)
    · exact (c.eq_zero m).trans (Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun ψ i => (irr ψ i).isChar.eq_zero m)).symm
  rw [this, Characters.pieces_sum (Multiset.forall_mem_map_iff.2 irr), Multiset.map_map]
  exact s.map_id.symm.trans (Multiset.map_congr rfl fun ψ m => (funext (eq ψ m)).symm)

theorem occurrences_eq (c : IsChar H f) (e : G' ≃* H) (X) : occurrences (fun g => f (e g)) X = (pieces H f).countP fun u => (fun g => u (e g)) ∈ X := by
  rw [occurrences, (splits_iff c e).1 (Classical.epsilon_spec ⟨_, (splits_iff c e).2 rfl⟩), Multiset.countP_map, Multiset.countP_eq_card_filter]

theorem occurrences_single (c : IsChar ⊤ f) (u) : occurrences f {u} = mult ⊤ f u :=
  (occurrences_eq c Subgroup.topEquiv.symm _).trans (Multiset.countP_congr rfl fun _ _ => propext eq_comm)

theorem choices : Choices where
  splits G _ d ρ := ⟨_, (splits_iff (isChar_trace ρ) Subgroup.topEquiv.symm).2 rfl, fun _ => (splits_iff (isChar_trace ρ) Subgroup.topEquiv.symm).1⟩
  frobenius _ _ := Ideals.isFrobAt_frobAt
  good k _ ℓ _ S := ⟨S.eventually_goodAt, fun 𝔭 σ good h => by
    replace good := GaloisData.goodAt_iff.1 good
    obtain ⟨g, i⟩ := Ideals.isFrobAt_exists_conj h (Ideals.isFrobAt_frobAt 𝔭)
    replace i := @Ideals.inInertiaAt_inInertia k ‹_› _ _ _ i
    have conj {M : Type} [Monoid M] (ρ : k.fixingSubgroup →* M) (e : ρ ((g * σ * g⁻¹)⁻¹ * frobAt 𝔭) = 1) : IsConj (ρ σ) (ρ (frobAt 𝔭)) :=
      ρ.eq_iff.2 e ▸ ρ.map_isConj (isConj_iff.2 ⟨g, rfl⟩)
    exact ⟨conj S.ρ.toMonoidHom (good.unramified i).2, fun ι U => conj U.ρ <|
      (mem_kernel_char (isSemisimple_of_irreducible U.irreducible)).1 (((good.isGood ι).of_mem (S.isChar ι) U.char_mem).le i.mem)⟩⟩

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Consequences/MatrixCoefficients.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems Matrix Module
variable {G : Type} [Group G] [Calculus] {f u x : G → ℂ}

theorem entry_mem {H : Subgroup G} {d} {ρ : H →* Matrix (Fin d) (Fin d) ℂ} (h : IsSemisimple ρ) (i j) :
    ∃ x ∈ translates H (char ρ), ∀ g : H, x g = ρ g i j :=
  ⟨_, (Characters.mem_translates_char h).2 ⟨single j i 1, rfl⟩, by simp [trace_mul_single]⟩

theorem irreducible_of_isIrr {d} {ρ : G →* Matrix (Fin d) (Fin d) ℂ} (h : IsIrr ⊤ fun g => (ρ g).trace) : IsIrreducible ρ := by
  have e : dim (fun g => (ρ g).trace) = d := by simp [dim]
  let T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] G → ℂ := .pi fun g => (traceLinearMap ..).comp (.mulLeft ℂ (ρ g))
  have top : Submodule.span ℂ (Set.range ρ) = ⊤ := Submodule.eq_of_le_of_finrank_le le_top <| by
    refine le_trans ?_ ((Submodule.finrank_mono (translates_le (H := ⊤) (V := (Submodule.span ℂ (Set.range ρ)).map T) (f := fun g => (ρ g).trace).2 fun g _ =>
      ⟨_, Submodule.subset_span ⟨g, rfl⟩, by ext; simp [T]⟩)).trans (Submodule.finrank_map_le T _))
    simp [(Characters.finrank_translates h.isChar le_rfl (by simp)).2, parts, h.pieces_eq, e, finrank_matrix, sq]
  refine ⟨e ▸ h.dim_pos, fun V s => or_iff_not_imp_left.2 fun ne => eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨x, m, ne⟩ := V.ne_bot_iff.1 ne
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  have (A : Matrix (Fin d) (Fin d) ℂ) : A *ᵥ x ∈ V := Submodule.span_le (p := V.comap ((mulVecBilin ℂ ℂ).flip x)).2 (Set.range_subset_iff.2 fun g => s g x m) (top.ge trivial)
  simpa [vecMulVec_mulVec, inv_mul_cancel₀ ne] using this (vecMulVec y (Pi.single i (x i)⁻¹))

open MeasureTheory in
theorem integral_char [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (h : IsChar ⊤ f) (c : Continuous f) : ∫ g, f g ∂μ = mult ⊤ f 1 := by
  classical
  have int {x : G → ℂ} (c : Continuous x) : Integrable x μ := c.integrable_of_hasCompactSupport (.of_compactSpace x)
  have cont {u} (m : u ∈ parts ⊤ f) := continuous_of_mem_translates (h.mem_translates (mem_parts.1 m)) c
  conv_lhs => rw [← h.sum_parts]; simp only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul (α := ℂ)]
  rw [integral_finsetSum _ fun u m => (int (cont m)).const_mul _, Finset.sum_eq_single 1 (fun u m n => ?_) (by simp +contextual [mult_eq_zero.2])]
  · simp
  replace cont := cont m
  obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem (mem_parts.1 m)
  obtain ⟨c, -, keep, kill⟩ := Characters.separate 1 {1} i
  have zero : ∑ g ∈ c.support, c g = 0 := by
    simpa [convolve, Finsupp.sum] using congrFun (kill 1 (by simp) (by simpa using isIrr_unit (H := (⊤ : Subgroup G))) n.symm) 1
  simp only [mul_one] at keep
  rw [integral_const_mul, ← keep]; simp only [convolve, Finsupp.sum]
  rw [integral_finsetSum _ fun g _ => int (by fun_prop)]
  simp [integral_const_mul, integral_mul_left_eq_self, ← Finset.sum_mul, zero]

variable (𝒞 : Subsemiring (G → ℂ)) (c : ∀ f ∈ 𝒞, IsChar ⊤ f)

def coefs : Subalgebra ℂ (G → ℂ) :=
  { carrier := {x | ∃ f ∈ 𝒞, x ∈ translates ⊤ f}
    mul_mem' := fun ⟨f, a, x⟩ ⟨g, b, y⟩ => ⟨_, mul_mem a b, Products.translates_mul (c f a) (c g b) ▸ Submodule.mul_mem_mul x y⟩, add_mem' := fun ⟨f, a, x⟩ ⟨g, b, y⟩ => ⟨_, add_mem a b, by
      simp only [Characters.translates_eq (c _ (add_mem a b)) le_rfl, (c f a).pieces_add (c g b), Multiset.mem_add, iSup_or, iSup_sup_eq,
        ← Characters.translates_eq (c f a) le_rfl, ← Characters.translates_eq (c g b) le_rfl]
      exact Submodule.add_mem_sup x y⟩
    algebraMap_mem' a := ⟨1, one_mem _, Algebra.algebraMap_eq_smul_one (A := G → ℂ) a ▸ Submodule.smul_mem _ a self_mem_translates⟩ }

variable {𝒞 c}

theorem mem_coefs (h : IsChar ⊤ f) : f ∈ coefs 𝒞 c ↔ ∀ u ∈ pieces ⊤ f, ∃ g ∈ 𝒞, u ∈ pieces ⊤ g :=
  ⟨fun ⟨g, a, t⟩ _ m => ⟨g, a, (Characters.mem_pieces_iff (c g a) le_rfl).2 ⟨isIrr_of_mem m, translates_le_of_mem t (h.mem_translates m)⟩⟩,
    fun all => h.sum_pieces ▸ multiset_sum_mem _ fun u m => (all u m).imp fun g a => ⟨a.1, (c g a.1).mem_translates a.2⟩⟩

theorem dual_mem_coefs (h : ∀ f ∈ 𝒞, dual f ∈ coefs 𝒞 c) : x ∈ coefs 𝒞 c → dual x ∈ coefs 𝒞 c := fun ⟨f, a, t⟩ => (h f a).imp fun g b => ⟨b.1,
  translates_le (V := (translates ⊤ g).comap (.funLeft ℂ ℂ (·⁻¹))).2 (fun y _ => by
    convert translate_mem_of_mem b.2 (Subgroup.mem_top y⁻¹) using 0
    refine Iff.of_eq (congrArg (· ∈ translates ⊤ g) (funext fun z => ?_))
    simpa [dual] using (c f a).mem_classes.2 z⁻¹ trivial y) t⟩

theorem star_mem_coefs (h : ∀ f ∈ 𝒞, star f ∈ coefs 𝒞 c) : x ∈ coefs 𝒞 c → star x ∈ coefs 𝒞 c := fun ⟨f, a, t⟩ => (h f a).imp fun g b => ⟨b.1,
  translates_le (H := ⊤) (f := f) (V := (translates ⊤ g).comap (starLinearEquiv ℂ).toLinearMap).2 (fun _ m => by exact translate_mem_of_mem b.2 m) t⟩

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Systems/Densities.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Asymptotics NumberField IsDedekindDomain
open GaussianFoundations.Integers (placesOver window primesIn mem_primesIn weight_pos most HoldsForMostPlaces)
open scoped Classical
variable {s : Set ℕ} {x : ℕ} {l P : ℝ}

def primeCount (s : Set ℕ) (x : ℕ) : ℝ := {p ∈ s | p.Prime ∧ p ≤ x}.ncard

def primeWeight (s : Set ℕ) (l P : ℝ) : ℝ := ∑ p ∈ primesIn l P with p.1 ∈ s, log p / p

namespace Proof

theorem finite_primes (s : Set ℕ) (x : ℕ) : {p ∈ s | p.Prime ∧ p ≤ x}.Finite := (finite_Iic x).subset fun _ m => m.2.2
theorem count_nonneg : 0 ≤ primeCount s x := Nat.cast_nonneg _
theorem weight_nonneg : 0 ≤ primeWeight s l P := Finset.sum_nonneg fun p _ => (weight_pos p).le

theorem weight_le (h : exp (P + l) ≤ x) : primeWeight s l P ≤ primeCount s x * (log x / exp P) := by
  have k (p : Nat.Primes) (m : p ∈ primesIn l P) : exp P ≤ p ∧ (p : ℝ) ≤ x := by
    rw [mem_primesIn, mem_Ico, le_log_iff_exp_le (mod_cast p.2.pos), log_lt_iff_lt_exp (mod_cast p.2.pos)] at m
    exact ⟨m.1, m.2.le.trans h⟩
  refine (Finset.sum_le_card_nsmul _ _ (log x / exp P) fun p m => ?_).trans ?_
  · obtain ⟨a, b⟩ := k p (Finset.mem_filter.1 m).1
    exact div_le_div₀ (log_natCast_nonneg _) (log_le_log (mod_cast p.2.pos) b) (exp_pos _) a
  rw [nsmul_eq_mul, primeCount, ← ncard_coe_finset]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  exact ncard_le_ncard_of_injOn Subtype.val (fun p m => have m := Finset.mem_filter.1 m; ⟨m.2, p.2, Nat.cast_le.1 (k p m.1).2⟩)
    Subtype.val_injective.injOn (finite_primes ..)

theorem count_le {x : ℝ} (h : 2 < x) : primeCount s ⌊x⌋₊ ≤ primeCount s ⌊x / 2⌋₊ + primeWeight s 1 (log (x / 2)) / (log (x / 2) / x) := by
  have pos : 0 < log (x / 2) := log_pos (by linarith)
  let F := {p ∈ {p ∈ primesIn 1 (log (x / 2)) | p.1 ∈ s} | p.1 ≤ x}
  trans primeCount s ⌊x / 2⌋₊ + F.card
  · rw [primeCount, primeCount, ← Finset.card_image_of_injective F Nat.Primes.coe_nat_injective, ← ncard_coe_finset, ← Nat.cast_add, Nat.cast_le]
    refine (ncard_le_ncard (fun p m => or_iff_not_imp_left.2 fun n => ?_) ((finite_primes ..).union (Finset.finite_toSet _))).trans (ncard_union_le ..)
    obtain ⟨m, q, b⟩ := m
    have a := Nat.lt_of_floor_lt (not_le.1 fun k => n ⟨m, q, k⟩)
    rw [Nat.le_floor_iff (by linarith)] at b
    refine Finset.mem_image.2 ⟨⟨p, q⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_primesIn.2 ⟨log_le_log (by linarith) a.le, ?_⟩, m⟩, b⟩, rfl⟩
    rw [log_div (by linarith) two_ne_zero]
    exact (log_le_log (mod_cast q.pos) b).trans_lt (by linarith [log_two_lt_d9])
  gcongr
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul]
  refine (F.card_nsmul_le_sum _ _ fun p m => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p _ _ => (weight_pos p).le)
  simp only [F, Finset.mem_filter, mem_primesIn] at m
  exact div_le_div₀ (log_natCast_nonneg _) m.1.1.1 (mod_cast p.2.pos) m.2

theorem tendsto_weight (h : ∀ᶠ p in usual, p ∉ s) (l) : Tendsto (primeWeight s l) atTop (𝓝 0) := by
  replace h : primeCount s =o[atTop] fun x => x / log x := compl_mem_comk.1 h
  have e := tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ l tendsto_id)
  have := ((h.tendsto_div_nhds_zero.comp tendsto_nat_ceil_atTop).mul tendsto_nat_ceil_div_atTop).comp e |>.mul_const (exp l)
  rw [zero_mul, zero_mul] at this
  refine squeeze_zero (fun _ => weight_nonneg) (fun P => (weight_le (Nat.le_ceil _)).trans_eq ?_) this
  simp only [Function.comp_apply, id, exp_add]; field_simp

theorem isLittleO_sqrt : (fun x : ℕ => √x + 1) =o[atTop] fun x => x / log x := by
  refine IsLittleO.natCast_atTop (f := fun x : ℝ => √x + 1) (g := fun x => x / log x) ((isLittleO_mul_iff_isLittleO_div (tendsto_log_atTop.eventually_ne_atTop 0)).1 ?_)
  simp only [mul_add, mul_one]
  exact (((isLittleO_log_rpow_atTop one_half_pos).mul_isBigO (isBigO_refl sqrt _)).congr' .rfl
    ((eventually_ge_atTop 0).mono fun x h => by simp only [← sqrt_eq_rpow, mul_self_sqrt h])).add isLittleO_log_id_atTop

theorem usual_of_weight (h : Tendsto (primeWeight s 1) atTop (𝓝 0)) : ∀ᶠ p in usual, p ∉ s := by
  refine compl_mem_comk.2 (show primeCount s =o[atTop] fun x => x / log x from .of_bound fun ε pos => ?_)
  obtain ⟨X, b⟩ := eventually_atTop.1 <| (eventually_gt_atTop 2).and <| (tendsto_log_atTop.eventually_ge_atTop (4 * log 2)).and <|
    (h.comp (tendsto_log_atTop.comp (tendsto_id.atTop_div_const two_pos))).eventually_le_const (show 0 < ε / 8 by positivity)
  have k (n : ℕ) (x : ℝ) (one : 1 < x) (le : x ≤ n) : primeCount s ⌊x⌋₊ ≤ primeCount s ⌊X⌋₊ + ε / 2 * (x / log x) := by
    induction n generalizing x with
    | zero => push_cast at le; linarith
    | succ n ih =>
    have := log_pos one
    obtain c | c := le_total x X
    · exact le_add_of_le_of_nonneg (Nat.cast_le.2 (ncard_le_ncard (fun p m => ⟨m.1, m.2.1, m.2.2.trans (Nat.floor_mono c)⟩) (finite_primes ..))) (by positivity)
    obtain ⟨two, a, w⟩ := b x c
    have : 0 < log (x / 2) := log_pos (by linarith)
    dsimp at w; push_cast at le
    grw [count_le two, ih _ (by linarith) (by linarith), w, add_assoc, add_le_add_iff_left]
    field_simp; linarith [log_div (x := x) (by linarith) two_ne_zero]
  filter_upwards [eventually_gt_atTop 1, (isLittleO_sqrt.const_mul_left (primeCount s ⌊X⌋₊)).bound (half_pos pos)] with x one b
  have a := k x x (mod_cast one) le_rfl
  rw [Nat.floor_natCast] at a
  rw [norm_of_nonneg (r := x / log x) (by positivity)] at b ⊢
  rw [norm_of_nonneg count_nonneg]
  linarith [(le_norm_self _).trans b, mul_nonneg (count_nonneg (s := s) (x := ⌊X⌋₊)) (sqrt_nonneg x)]

section
variable {k : IntermediateField ℚ Qbar} [NumberField k] (u : Set (HeightOneSpectrum (𝓞 k)))

theorem finite_ideals (x) : {𝔭 ∈ u | normOf 𝔭 ≤ x}.Finite :=
  ((Ideal.finite_setOfPred_absNorm_le x).preimage HeightOneSpectrum.asIdeal_injective.injOn).subset fun _ m => m.2

theorem count_ideals : primeCount (normOf '' u) =O[atTop] (fun x => ({𝔭 ∈ u | normOf 𝔭 ≤ x}.ncard : ℝ)) ∧
    (fun x => ({𝔭 ∈ u | normOf 𝔭 ≤ x}.ncard : ℝ)) =O[atTop] fun x : ℕ => primeCount (normOf '' u) x + (√x + 1) := by
  refine ⟨isBigO_of_le _ fun x => ?_, isBigO_of_le' _ (c := Module.finrank ℚ k) fun x => ?_⟩
  · simp only [primeCount, Real.norm_natCast, Nat.cast_le]
    exact (ncard_le_ncard (by rintro _ ⟨⟨𝔭, m, rfl⟩, -, l⟩; exact ⟨𝔭, ⟨m, l⟩, rfl⟩) ((finite_ideals u x).image normOf)).trans (ncard_image_le (finite_ideals u x))
  grw [Real.norm_natCast, ← le_norm_self, ← nat_sqrt_le_real_sqrt, primeCount]
  norm_cast
  let F := (finite_primes (normOf '' u) x).toFinset ∪ .Iic x.sqrt
  refine (ncard_le_ncard (s := {𝔭 ∈ u | normOf 𝔭 ≤ x}) (t := F.biUnion (idealsOver k)) fun 𝔭 ⟨m, l⟩ => Finset.mem_biUnion.2 ⟨_, ?_, (mem_idealsOver 𝔭).2 rfl⟩).trans ?_
  · obtain ⟨q, d, e, -⟩ := residue 𝔭
    rw [Finset.mem_union, Finite.mem_toFinset, Finset.mem_Iic, Nat.le_sqrt']
    obtain d | d : degOf 𝔭 = 1 ∨ 2 ≤ degOf 𝔭 := by omega
    · rw [d, pow_one] at e; exact .inl ⟨⟨𝔭, m, e⟩, q, e ▸ l⟩
    · exact .inr ((Nat.pow_le_pow_right q.pos d).trans (e ▸ l))
  grw [ncard_coe_finset, F.card_biUnion_le_card_mul _ (Module.finrank ℚ k) fun p _ => ?_, mul_comm, Finset.card_union_le, Nat.card_Iic, ← ncard_eq_toFinset_card _ (finite_primes ..)]
  exact (Finset.card_eq_sum_ones _).trans_le ((Finset.sum_le_sum fun 𝔭 _ => (residue 𝔭).2.1).trans (Ideals.sum_degOf_le p))

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {U : Set GalQ}

theorem window_eq (s : Set ℕ) : window D l P {ω | ω.1.1 ∈ s} = .ofReal (primeWeight s l P) := by
  rw [Integers.window_apply, primeWeight, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by split_ifs with h <;> simp [h]

theorem most_iff {Q : ℕ → Prop} : HoldsForMostPlaces D (fun ω => Q ω.1) ↔ ∀ᶠ p in usual, Q p := by
  have e l P := window_eq (D := D) (l := l) (P := P) {p | ¬Q p}
  simp only [mem_ofPred_eq] at e
  simp only [HoldsForMostPlaces, e]
  refine ⟨fun h => (usual_of_weight (s := {p | ¬Q p}) ?_).mono (by simp), fun h l => by simpa using ENNReal.tendsto_ofReal (tendsto_weight (by simpa) l)⟩
  simpa [Function.comp_def, weight_nonneg] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h 1)

theorem exists_galois (σ : GalQ) (ξ : ℝ) : ∃ z, T.galois z = σ ∧ Z.pos z = ξ := by
  obtain ⟨z, rfl⟩ := T.surjective σ
  exact ⟨Z.real (ξ - Z.pos z) * z, by simpa using TotallyDisconnectedSpace.eq_of_continuous _ (T.galois.continuous.comp Z.continuous_real) _ 0, by simp⟩

theorem le_window (o : IsOpen U) (n : U.Nonempty) {Q : Integers.PrimePlace L → Prop} (h : ∀ᶠ ω in most D, Q ω) :
    ∃ c > 0, ∀ᶠ P in atTop, .ofReal c ≤ window D 1 P {ω | Q ω ∧ T.galois (T.θ ω) ∈ U} := by
  obtain ⟨σ, m⟩ := n
  obtain ⟨z, rfl, e⟩ := exists_galois T σ (1 / 2)
  obtain ⟨f, one, zero, c, b⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := z))
    ((o.preimage (map_continuous T.galois)).inter ((isOpen_Ioo (a := 0) (b := 1)).preimage Z.continuous_pos)).isClosed_compl (by norm_num [e, m])
  have pos := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := z) c (fun z => (b z).1) (by simp [one rfl])
  refine ⟨(∫ z, f z) / 3, by positivity, ?_⟩
  filter_upwards [(T.equidistributed f f.2 c).eventually_const_le (u := (∫ z, f z) / 3 + (∫ z, f z) / 3) (by linarith),
    (Integers.most_iff.2 h 1).eventually_le_const (ENNReal.ofReal_pos.2 (div_pos pos three_pos))] with P a h
  have zero ω (k : ¬(T.galois (T.θ ω) ∈ U ∧ ω.1 ∈ primesIn 1 P)) : f (Z.real (-P) * T.θ ω) = 0 := zero fun ⟨i, j⟩ => by
    have : T.galois (Z.real (-P)) = 1 := by simpa using TotallyDisconnectedSpace.eq_of_continuous _ (T.galois.continuous.comp Z.continuous_real) _ 0
    simp only [mem_preimage, Z.pos_mul, Z.pos_real, T.pos_θ, mem_Ioo] at j
    exact k ⟨by simpa [this] using i, mem_primesIn.2 ⟨by linarith, by linarith⟩⟩
  rw [tsum_eq_sum (s := primesIn 1 P) fun p m => by simp only [zero (p, _) (mt And.right m), integral_zero, mul_zero]] at a
  refine ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := (∫ z, f z) / 3)) (le_trans (b := window D 1 P {ω | T.galois (T.θ ω) ∈ U}) ?_ ?_)
  · grw [← ENNReal.ofReal_add (by positivity) (by positivity), a, Integers.window_apply,
      ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (weight_pos p).le (integral_nonneg fun _ => (b _).1)]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [ENNReal.ofReal_mul (weight_pos p).le]; gcongr
    exact integral_le_measure (fun _ _ => (b _).2) fun v m => (zero _ (mt And.left m)).le
  · grw [← h, ← measure_union_le]; exact measure_mono fun ω m => (em (Q ω)).imp_left (⟨·, m⟩)

include T in
theorem le_count (o : IsOpen U) (n : U.Nonempty) : (fun x : ℕ => x / log x) =O[atTop] primeCount {p | ∃ σ ∈ U, IsFrobenius p σ} := by
  obtain ⟨g, m⟩ := n
  obtain ⟨E, _, -, l⟩ := GalQ.exists_field ((o.preimage (continuous_const_mul g)).mem_nhds (by simpa))
  obtain ⟨c, pos, h⟩ := le_window T (E.fixingSubgroup_isOpen.preimage (continuous_const_mul g⁻¹)) ⟨g, by simp⟩ <| Integers.most_le_likely <|
    Integers.likely_of_ae (Q := fun ω => IsFrobMod ω.1 (T.galois (T.θ ω)) ∧ inertia ω.1 ≤ E.fixingSubgroup) <| by
      filter_upwards [eventually_primes_iff.2 (eventually_inertia_le E)] with p a
      exact (T.isFrobenius p).mono fun v h => ⟨h, a⟩
  refine .of_bound (exp 1 / c) ?_
  filter_upwards [(tendsto_atTop_add_const_right _ (-1) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually h, eventually_gt_atTop 1] with x h one
  have : 0 < log x := log_pos (mod_cast one)
  replace h := (h.trans (measure_mono <| by
    rintro ω ⟨⟨⟨σ, f, i⟩, b⟩, (m : _ ∈ E.fixingSubgroup)⟩
    exact ⟨σ, by simpa [mul_assoc] using l (Subgroup.mul_mem _ m (inv_mem (b i))), f⟩)).trans_eq (window_eq {p | ∃ σ ∈ U, IsFrobenius p σ})
  have e := exp_log (x := x) (by positivity)
  replace h := ((ENNReal.ofReal_le_ofReal_iff weight_nonneg).1 h).trans (weight_le (x := x) (by simp [e]))
  rw [Function.comp_apply, exp_add, e, exp_neg] at h
  rw [norm_of_nonneg (by positivity), norm_of_nonneg count_nonneg]
  field_simp at h ⊢; linarith

include T in
theorem chebotarev {Q : ℕ → Prop} (h : ∀ᶠ p in usual, Q p) : Dense {σ | ∃ p, p.Prime ∧ Q p ∧ IsFrobenius p σ} := dense_iff_inter_open.2 fun U o n => by
  by_contra no
  refine isLittleO_irrefl ((eventually_gt_atTop 1).frequently.mono fun x (h : 1 < x) => (div_pos (by positivity) (log_pos (mod_cast h))).ne')
    (((le_count T o n).trans (isBigO_of_le _ fun x => ?_)).trans_isLittleO (mem_comk.1 h))
  simp only [primeCount, Real.norm_natCast, Nat.cast_le]
  exact ncard_le_ncard (fun p ⟨⟨σ, m, f⟩, q⟩ => ⟨fun k => no ⟨σ, m, p, q.1, k, f⟩, q⟩) (finite_primes ..)

include T in
theorem densityOne_iff {k : IntermediateField ℚ Qbar} [NumberField k] {u : Set (HeightOneSpectrum (𝓞 k))} :
    DensityOne u ↔ ∀ᶠ p in usual, ∀ 𝔭, normOf 𝔭 = p → 𝔭 ∈ u := by
  let N (u : Set (HeightOneSpectrum (𝓞 k))) x : ℝ := {𝔭 ∈ u | normOf 𝔭 ≤ x}.ncard
  have low : (fun x : ℕ => x / log x) =O[atTop] N univ := by
    refine ((le_count T k.fixingSubgroup_isOpen ⟨1, one_mem _⟩).trans (isBigO_of_le _ fun x => ?_)).trans (count_ideals univ).1
    simp only [primeCount, Real.norm_natCast, Nat.cast_le]
    refine ncard_le_ncard (fun p ⟨⟨σ, m, f⟩, q⟩ => ⟨?_, q⟩) (finite_primes ..)
    exact (exists_degree_one q.1 f m).imp fun _ h => ⟨trivial, h.1⟩
  have up : N univ =O[atTop] fun x : ℕ => x / log x := by
    refine (count_ideals univ).2.trans (.add (.of_bound (log 4 + 1) ?_) isLittleO_sqrt.isBigO)
    filter_upwards [(Chebyshev.eventually_primeCounting_le one_pos).natCast_atTop] with x h
    grw [norm_of_nonneg count_nonneg, ← le_norm_self, mul_div, ← h, primeCount, Nat.cast_le, Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting, ← ncard_coe_finset]
    exact ncard_le_ncard fun p m => Nat.mem_primesLE.2 m.2.symm
  have nz : ∀ᶠ x in atTop, N univ x ≠ 0 := (isLittleO_sqrt.isBigO.trans low).eq_zero_imp.mono fun x h => mt h (by positivity)
  trans N uᶜ =o[atTop] N univ
  · rw [isLittleO_iff_tendsto' (nz.mono fun _ n e => (n e).elim), DensityOne, ← tendsto_const_sub_iff 1, sub_self]
    refine tendsto_congr' (nz.mono fun x n => ?_)
    have : N u x + N uᶜ x = N univ x := by
      rw [← Nat.cast_add, ← ncard_union_eq (disjoint_compl_right.mono (sep_subset ..) (sep_subset ..)) (finite_ideals u x) (finite_ideals uᶜ x), ← sep_union]
      simp [N, em]
    simp only [N, sep_univ] at this n ⊢
    field_simp; linarith
  trans primeCount (normOf '' uᶜ) =o[atTop] fun x => x / log x
  · exact ⟨fun h => (count_ideals _).1.trans_isLittleO (h.trans_isBigO up), fun h => (count_ideals _).2.trans_isLittleO ((h.add isLittleO_sqrt).trans_isBigO low)⟩
  · rw [show normOf '' uᶜ = {p | ∀ 𝔭, normOf 𝔭 = p → 𝔭 ∈ u}ᶜ by ext; simp [and_comm]]; rfl

theorem identDistrib {φ : GalQ → ℂ} {p : Nat.Primes} (m : Measurable fun z => φ (T.galois z)) (i : inertia p ≤ kernel φ) (g) :
    ProbabilityTheory.IdentDistrib (fun v => conjugate g φ (T.galois (T.θ (p, v)))) (fun v => φ (T.galois (T.θ (p, v)))) (placesOver D p) (placesOver D p) := by
  obtain ⟨a, rfl, z⟩ := exists_galois T g 0
  have m' : Measurable fun z => conjugate (T.galois a) φ (T.galois z) := by simpa [conjugate, Function.comp_def] using m.comp (f := (a⁻¹ * · * a)) (by fun_prop)
  have t := T.measurable_θ.comp (measurable_prodMk_left (x := p))
  have law {φ : GalQ → ℂ} (m : Measurable fun z => φ (T.galois z)) (i : inertia p ≤ kernel φ) {B} (b : MeasurableSet B) :=
    (Measure.map_apply (m.comp t) b).trans (T.law p (m b) fun z h u k => by simpa [i (T.galois_inertia p u k) _] using h)
  refine ⟨(m'.comp t).aemeasurable, (m.comp t).aemeasurable, Measure.ext fun B b =>
    (law m' (IsGood.conjugate ⟨p.2, p.2.ne_zero, i⟩ _).3 b).trans (.trans (.trans (congrArg _ ?_) (measure_preimage_mul _ a⁻¹ _)) (law m i b).symm)⟩
  ext; simp [unitBand, z, conjugate, mul_assoc]

theorem integral_places {H : Subgroup GalQ} {p : Nat.Primes} {x τ} (o : IsOpen (H : Set GalQ)) (c : x ∈ classes ℂ H) (i : inertia p ≤ kernel x) (f : IsFrobMod p τ) :
    Integrable (fun v => x (T.galois (T.θ (p, v)))) (placesOver D p) ∧ ∫ v, x (T.galois (T.θ (p, v))) ∂placesOver D p = induce H ⊤ x τ / H.index := by
  have := finiteIndex_of_isOpen o
  have : CompactSpace (inertia p) := isCompact_iff_compactSpace.1 (isClosed_inertia p).isCompact
  let Φ (a : GalQ × inertia p) := a.1 * τ * a.1⁻¹ * a.2
  have r : range Φ = {σ | IsFrobMod p σ} := subset_antisymm (range_subset_iff.2 fun a => (f.conj _).mul a.2.2) fun σ h =>
    let ⟨g, m⟩ := f.exists_conj p.2 h; ⟨⟨g, _, m⟩, mul_inv_cancel_left ..⟩
  have l : IsLocallyConstant (x ∘ Φ) := (IsLocallyConstant.iff_exists_open _).2 fun a =>
    ⟨_, o.preimage (continuous_fst.mul_const a.1⁻¹), by simp, fun b m => (i b.2.2 _).trans
      (.trans (by simpa [conjugate, mul_assoc] using (congrFun (conjugate_of_mem c m) (b.1 * τ * b.1⁻¹)).symm) (i a.2.2 _).symm)⟩
  have cl B : MeasurableSet (T.galois ⁻¹' (x ⁻¹' B ∩ range Φ)) := by
    rw [← image_preimage_eq_inter_range]
    exact (((isOpen_compl_iff.1 (l Bᶜ)).isCompact.image (by fun_prop)).isClosed.preimage (map_continuous _)).measurableSet
  let φ := (range Φ).indicator x
  have m : Measurable fun z => φ (T.galois z) := fun B b => by
    change MeasurableSet (T.galois ⁻¹' (φ ⁻¹' B))
    rw [indicator_preimage]; exact (cl B).union ((measurable_const b).diff (by simpa using! cl univ))
  have k : inertia p ≤ kernel φ := fun u m σ => by
    have : IsFrobMod p (σ * u) ↔ IsFrobMod p σ := ⟨fun h => by simpa using h.mul (inv_mem m), (·.mul m)⟩
    by_cases h : IsFrobMod p σ <;> simp [φ, r, this, h, i m σ]
  have e {σ} (h : IsFrobMod p σ) : φ σ = x σ := indicator_of_mem (r ▸ h) x
  have ae : _ =ᵐ[placesOver D p] _ := (T.isFrobenius p).mono fun v => e
  obtain ⟨B, b⟩ := (isCompact_range l.continuous).isBounded.exists_norm_le
  have int : Integrable (fun v => φ (T.galois (T.θ (p, v)))) (placesOver D p) := .of_bound (identDistrib T m k 1).aemeasurable_snd.aestronglyMeasurable B <|
    (T.isFrobenius p).mono fun v h => b _ (by rw [e h, range_comp, r]; exact ⟨_, h, rfl⟩)
  refine ⟨int.congr ae, ?_⟩
  rw [← integral_congr_ae ae, eq_div_iff (mod_cast H.index_ne_zero_of_finite), mul_comm, ← nsmul_eq_mul, ← H.relIndex_top_right, ← card_reps (relIndex_ne_zero H ⊤),
    ← Finset.sum_eq_card_nsmul fun g _ => (identDistrib T m k g).integral_eq, ← integral_finsetSum _ fun g _ => (identDistrib T m k g).integrable_iff.2 int]
  refine integral_eq_const ((T.isFrobenius p).mono fun v (h : IsFrobMod ..) => ?_)
  have := (IsGood.induce ⟨p.2, p.2.ne_zero, i⟩).frob_pow (induce_mem_classes c le_top) h f 1
  rw [pow_one, pow_one, induce_apply] at this
  exact (Finset.sum_congr rfl fun g _ => e (by simpa using h.conj g⁻¹)).trans this

end Proof

open Proof in
theorem densities {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) : Densities where
  densityOne_iff := densityOne_iff T
  most_iff := most_iff
  chebotarev := chebotarev T
  dense_places T _ h := dense_iff_inter_open.2 fun _ o n => by
    obtain ⟨c, pos, h⟩ := le_window T o n (Integers.most_iff.1 h)
    obtain ⟨ω, q, m⟩ := nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.2 pos).trans_le h.exists.choose_spec).ne'
    exact ⟨_, m, ω, q, rfl⟩
  integral_places := integral_places

end GaussianFoundations.SlidingFunctions.Systems
end
end

-- SlidingFunctions/Packets/CompactGroup.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Systems Filter Topology MeasureTheory Set Matrix Zeros ComplexConjugate
variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {φ χ : G → ℂ}

def IsUnitary (H : Subgroup G) (χ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (π : H →ₜ* unitaryGroup (Fin n) ℂ), IsIrreducible (fun g => (π g).1) ∧ char (fun g => (π g).1) = χ

abbrev matrices {H : Type} [Group H] [TopologicalSpace H] {n : ℕ} (π : H →ₜ* unitaryGroup (Fin n) ℂ) : H →* Matrix (Fin n) (Fin n) ℂ :=
  ⟨⟨fun g => (π g).1, by simp⟩, by simp⟩

theorem IsUnitary.isIrr : IsUnitary H χ → IsIrr H χ := fun ⟨n, π, h⟩ => ⟨n, matrices π, h⟩

variable (G) in
def bounded : Submodule ℂ (G → ℂ) :=
  { carrier := {φ | Continuous φ ∧ ∃ C, ∀ g, ‖φ g‖ ≤ C}
    zero_mem' := ⟨continuous_const, 0, by simp⟩, add_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨a.add c, _, fun g => norm_add_le_of_le (b g) (d g)⟩
    smul_mem' := fun c _ ⟨a, _, b⟩ => ⟨a.const_smul c, _, fun g => norm_mul_le_of_le le_rfl (b g)⟩ }

variable [IsTopologicalGroup G]

theorem bounded_translate (h : φ ∈ bounded G) (a b : G) : (fun g => φ (a * g * b)) ∈ bounded G :=
  ⟨h.1.comp (by fun_prop), h.2.imp fun _ h _ => h _⟩

theorem translates_le_bounded (h : φ ∈ bounded G) : translates H φ ≤ bounded G :=
  translates_le.2 fun g _ => by simpa using bounded_translate h 1 g

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem exists_bounded_rep (b : φ ∈ bounded G) (fin : FiniteDimensional ℂ (translates ⊤ φ)) :
    ∃ (n : ℕ) (ρ : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (M : _) (C : _), IsCompact C ∧ (∀ g, ρ g ∈ C) ∧ ∀ g, φ g = (M * ρ g).trace := by
  set V := translates ⊤ φ
  let R : G →* Module.End ℂ V := ⟨⟨fun g => (LinearMap.funLeft ℂ ℂ (· * g)).restrict fun _ m => translate_mem_of_mem m (Subgroup.mem_top g),
    by ext f x; exact congrArg f.1 (mul_one x)⟩, fun _ _ => by ext f x; exact congrArg f.1 (mul_assoc ..).symm⟩
  let ev (x : G) : Module.Dual ℂ V := .proj x ∘ₗ V.subtype
  have all (l : Module.Dual ℂ V) (f : V) : (fun g => l (R g f)) ∈ bounded G := by
    induction FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := ev) (K := l) (fun f m => by
      simp [show f = 0 from Subtype.ext (funext ((Submodule.mem_iInf _).1 m))]) using Submodule.span_induction with
    | mem _ m => obtain ⟨x, rfl⟩ := m; simpa using! bounded_translate (translates_le_bounded b f.2) x 1
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul c _ _ a => exact Submodule.smul_mem _ c a
  let e := Module.finBasis ℂ V
  let m := LinearMap.toMatrixAlgEquiv e
  have entry (i j) : (fun g => m (R g) i j) ∈ bounded G := by simpa [m, LinearMap.toMatrixAlgEquiv_apply] using all (e.coord i) (e j)
  choose c C le using entry
  refine ⟨_, ⟨(m : _ →* _).comp R, continuous_matrix c⟩, m ((ev 1).smulRight ⟨φ, self_mem_translates⟩), _,
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall 0 (C i j), fun g i _ j _ => mem_closedBall_zero_iff.2 (le i j g), fun g => ?_⟩
  change _ = (m _ * m (R g)).trace
  rw [← map_mul]
  exact (congrArg φ (one_mul g).symm).trans ((LinearMap.trace_smulRight (ev 1 ∘ₗ R g) ⟨φ, self_mem_translates⟩).symm.trans (LinearMap.trace_eq_matrix_trace ℂ e _))

theorem exists_hull (H : Subgroup G) (b : φ ∈ bounded G) (fin : FiniteDimensional ℂ (translates ⊤ φ)) :
    ∃ (K : Flow) (j : H →ₜ* K.ker), DenseRange j ∧ ∃ p ∈ polys K, ∀ g : H, φ g = p (j g) := by
  obtain ⟨n, ρ, M, C, compact, mem, eq⟩ := exists_bounded_rep b fin
  let u := (ρ.toMonoidHom.comp H.subtype).toHomUnits
  let K := u.range.topologicalClosure
  have : CompactSpace K := isCompact_iff_compactSpace.1 <| (Submonoid.units_isCompact (S := (MonoidHom.mrange ρ).topologicalClosure)
    (compact.closure_of_subset (range_subset_iff.2 mem))).closure_of_subset
      (range_subset_iff.2 fun g => ⟨subset_closure ⟨g, rfl⟩, subset_closure ⟨g⁻¹, rfl⟩⟩)
  have val : Continuous fun g : K => g.1.1 := Units.continuous_val.comp continuous_subtype_val
  have : TopologicalSpace.MetrizableSpace K :=
    have : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (TopologicalSpace.MetrizableSpace (_ → _ → ℂ))
    (val.isClosedEmbedding (Units.val_injective.comp Subtype.val_injective)).metrizableSpace
  let i : H →ₜ* K := ⟨u.codRestrict K fun g => subset_closure ⟨g, rfl⟩,
    (Continuous.of_coeHom_comp (f := u) (ρ.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let e : K →ₜ* (Flow.prod K).ker := ⟨(Flow.inr K).toMonoidHom.codRestrict _ Flow.pos_inr, (Flow.inr K).continuous.subtype_mk _⟩
  obtain ⟨B, σ, unit, sim⟩ := exists_conj_unitary (Z := Flow.prod K) ⟨⟨⟨fun g => (Flow.snd K g).1.1, rfl⟩, fun _ _ => rfl⟩, val.comp (by fun_prop)⟩
  have dense : DenseRange i := Subtype.dense_iff.2 (by rw [← range_comp]; rfl)
  refine ⟨_, e.comp i, .comp (g := e) (Function.Surjective.denseRange fun z => ⟨Flow.snd K z, Subtype.ext (Flow.prod_ext z.2.symm rfl)⟩) dense e.continuous,
    _, (URep.ofKer σ unit).coeff_mem (B * M * B⁻¹.1), fun g => ?_⟩
  change _ = (_ * σ (toKer _ (e (i g)))).trace
  rw [toKer_coe, sim, ← mul_assoc, trace_mul_comm]
  simpa only [mul_assoc, Units.inv_mul_cancel_left] using! eq g

omit [IsTopologicalGroup G] in
theorem isUnitary_of_dense {K : Flow} {j : H →ₜ* K.ker} (dense : DenseRange j) {p} (m : p ∈ Irr K) (o : ∀ g ∉ H, χ g = 0) (eq : ∀ g : H, χ g = p (j g)) :
    IsUnitary H χ := by
  obtain ⟨σ, irr, rfl⟩ := m
  let e := (Fintype.equivFin σ.ι).symm
  refine ⟨_, ⟨.mk' (fun g => ⟨(σ.hom (j g)).submatrix e e, mem_unitaryGroup_iff.2 (by simp [star_eq_conjTranspose, σ.conjTranspose_hom])⟩) (by simp),
    Continuous.subtype_mk ((σ.continuous.comp j.continuous.subtype_val).matrix_submatrix ..) _⟩, ⟨irr.dim_pos, fun V st => ?_⟩,
    char_eq o fun g => (trace_reindex ..).trans (eq g).symm⟩
  by_contra! no
  obtain ⟨v, m, nv⟩ := V.ne_bot_iff.1 no.1
  obtain ⟨l, nl, ker⟩ := V.exists_le_ker_of_lt_top no.2.lt_top
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℂ _).surjective l
  obtain ⟨⟨a, wa⟩, b, vb⟩ := And.intro (Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff _).1 nl)) (Function.ne_iff.1 nv)
  have zero (g : K.ker) : ∑ x : _ × _, w x.1 * v x.2 * σ.hom g (e x.1) (e x.2) = 0 :=
    dense.induction_on g (isClosed_eq (by have ce := σ.continuous_entry; fun_prop) continuous_const) fun g => by
      simpa [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_comm (v _)] using! ker (st g v m)
  have : ∫ g, (∑ x : _ × _, w x.1 * v x.2 * σ.hom g (e x.1) (e x.2)) * conj (σ.hom g (e a) (e b)) ∂haar K = 0 := by simp [zero]
  simp only [Finset.sum_mul, mul_assoc] at this
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by have ce := σ.continuous_entry; fun_prop)] at this
  simp [integral_const_mul, irr.schur, Fintype.sum_prod_type, ite_and, irr.dim_pos.ne', show w a ≠ 0 from wa, show v b ≠ 0 from vb] at this

variable [Characters G]

variable (H) in
def coefs : (G → ℂ) →ₗ[ℂ] (G → ℂ) →₀ ℂ := (Module.Basis.extend (Characters.independent H)).constr ℂ fun χ => .single χ.1 1

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem coefs_irr (h : IsIrr H χ) : coefs H χ = .single χ 1 := by
  simpa only [Module.Basis.extend_apply_self] using! (Module.Basis.extend (Characters.independent H)).constr_basis ℂ
    (fun χ => Finsupp.single χ.1 (1 : ℂ)) ⟨χ, LinearIndepOn.subset_extend _ _ h⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
open Classical in
theorem coefs_sum {X : Finset (G → ℂ)} (h : ∀ χ ∈ X, IsIrr H χ) (a : (G → ℂ) → ℂ) : coefs H (∑ χ ∈ X, a χ • χ) χ = if χ ∈ X then a χ else 0 := by
  simp +contextual [coefs_irr, h, Finsupp.single_apply]

variable [MeasurableSpace G] [BorelSpace G]

def HasNorm (H : Subgroup G) (φ : G → ℂ) (m : ℝ) : Prop := ∀ (ν : Measure G) [IsFiniteMeasure ν] (c : ℝ), (∀ g ∈ H, ∫ x, ‖φ (x * g)‖ ^ 2 ∂ν ≤ c) →
  ν.real H * m ≤ c ∧ (c ≤ ν.real H * m → ∀ g ∈ H, ∫ x, ‖φ (x * g)‖ ^ 2 ∂ν = c)

omit [Characters G] [IsTopologicalGroup G] in
theorem hasNorm_of_dense {K : Flow} {j : H →ₜ* K.ker} (o : IsOpen (H : Set G)) (dense : DenseRange j) {p : K.ker → ℂ} (cont : Continuous p)
    (zero : ∀ g ∉ H, φ g = 0) (eq : ∀ g : H, φ g = p (j g)) : HasNorm H φ (∫ g, ‖p g‖ ^ 2 ∂haar K) := by
  intro ν _ c le
  let μ := (ν.comap (Subtype.val : H → G)).map j
  let Q (g : K.ker) := ∫ x, ‖p (x * g)‖ ^ 2 ∂μ
  have cQ : Continuous Q := by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := fun g x => ‖p (x * g)‖ ^ 2) (by fun_prop) isCompact_univ
  have e (g : H) : Q (j g) = ∫ x, ‖φ (x * g)‖ ^ 2 ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (H : Set G)) fun x n => by simp [zero _ (mt (H.mul_mem_cancel_right g.2).1 n)],
      ← integral_subtype_comap o.measurableSet]
    exact (integral_map j.continuous.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))).trans (by simp [← map_mul, ← eq]; rfl)
  have total : ∫ g, c - Q g ∂haar K = c - ν.real H * ∫ g, ‖p g‖ ^ 2 ∂haar K := by
    have : μ.real univ = ν.real H := congrArg ENNReal.toReal <| (Measure.map_apply j.continuous.measurable .univ).trans <|
      (comap_subtype_coe_apply o.measurableSet ν univ).trans (by simp)
    rw [integral_sub (integrable_const _) (integrable_haar cQ),
      integral_integral_swap (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
    simp [integral_mul_left_eq_self fun g => ‖p g‖ ^ 2, this]
  have pos (g) : 0 ≤ c - Q g := dense.induction_on g (isClosed_le continuous_const (by fun_prop)) fun g => sub_nonneg.2 ((e g).trans_le (le g g.2))
  refine ⟨sub_nonneg.1 (total ▸ integral_nonneg pos), fun l g m => by_contra fun no => l.not_gt (sub_pos.1 (total ▸ ?_))⟩
  exact (continuous_const.sub cQ).integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) pos (x := j ⟨g, m⟩)
    (sub_ne_zero.2 (e _ ▸ Ne.symm no))

theorem expansion (o : IsOpen (H : Set G)) (b : φ ∈ bounded G) (fin : FiniteDimensional ℂ (translates ⊤ φ)) (cls : φ ∈ classes ℂ H) :
    ∃ (X : Finset (G → ℂ)) (a : (G → ℂ) → ℂ), (∀ χ ∈ X, IsUnitary H χ) ∧ φ = ∑ χ ∈ X, a χ • χ ∧ HasNorm H φ (∑ χ ∈ X, ‖a χ‖ ^ 2) := by
  classical
  obtain ⟨K, j, dense, p, poly, eq⟩ := exists_hull H b fin
  have cont := polys.continuous poly
  have inv (g z : K.ker) : p (g * z * (g : K)⁻¹) = p z := dense.induction_on₂ (p := fun g z : K.ker => p (g.1 * z * g.1⁻¹) = p z)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun g z => by
      have := eq (g * z * g⁻¹)
      simpa [← eq, mul_assoc, cls.2 g g.2] using this.symm) g z
  obtain ⟨a, X, sub, -, sum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 (polys.mean_conj poly)
  have sum (g : K.ker) : p g = ∑ χ ∈ X, a χ * χ g := by simpa [inv] using (congrFun sum g).symm
  let pull (χ : K → ℂ) (g : G) := if h : g ∈ H then χ (j ⟨g, h⟩) else 0
  have inj : InjOn pull X := fun χ m ψ n e => funext fun z => by
    have c := Irr.continuous (sub m)
    have d := Irr.continuous (sub n)
    rw [← K.real_mul_phase z, Irr.real_mul (sub m), Irr.real_mul (sub n)]
    exact dense.induction_on (p := fun g : K.ker => χ g.1 = ψ g) (toKer K z) (isClosed_eq (by fun_prop) (by fun_prop)) fun g => by simpa [pull] using congrFun e g
  have left (χ) (m : χ ∈ X) : Function.invFunOn pull X (pull χ) = χ := inj.leftInvOn_invFunOn m
  refine ⟨X.image pull, a ∘ Function.invFunOn pull X, Finset.forall_mem_image.2 fun χ m =>
    isUnitary_of_dense dense (sub m) (fun _ n => dite_eq_right n) fun g => dite_eq_left g.2, funext fun g => ?_, ?_⟩ <;> rw [Finset.sum_image inj]
  · simp +contextual only [Function.comp, left]
    by_cases m : g ∈ H
    · simpa [pull, m] using (eq ⟨g, m⟩).trans (sum _)
    · simp [pull, m, cls.1 g m]
  convert hasNorm_of_dense o dense (p := fun g => p g) (by fun_prop) cls.1 eq
  refine Complex.ofReal_injective (.trans ?_ integral_complex_ofReal)
  simp only [Complex.ofReal_pow, Complex.ofReal_sum, ← Complex.mul_conj', sum, map_sum, map_mul, Finset.sum_mul_sum, ← Finset.sum_product',
    show ∀ (χ) (x y z : ℂ), a χ * x * (conj y * conj z) = (conj y * a χ) * (x * conj z) by intros; ring]
  rw [integral_finsetSum, Finset.sum_product]
  · refine Finset.sum_congr rfl fun χ m => ?_
    rw [Finset.sum_congr rfl fun ψ n => by rw [integral_const_mul, Irr.orthonormal (sub m) (sub n)]]
    simp [m, left, mul_comm]
  intro x m
  have c := Irr.continuous (sub (Finset.mem_product.1 m).1)
  have d := Irr.continuous (sub (Finset.mem_product.1 m).2)
  exact integrable_haar (by fun_prop)

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/EllipticCurves/Motives.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology Systems
open Consequences (poles)
open scoped Classical

variable [Calculus] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {S : GaloisData k ℓ}

theorem dense_frobenius {Q : HeightOneSpectrum (𝓞 k) → Prop} (h : ∀ᶠ 𝔭 in cofinite, Q 𝔭) :
    Dense {σ | ∃ 𝔭, Q 𝔭 ∧ (normOf 𝔭).Prime ∧ IsFrobAt 𝔭 σ} := by
  have o := k.fixingSubgroup_isOpen
  have big := ((eventually_cofinite.1 h).image primeOf).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at big
  refine ((Densities.chebotarev ((usual_of_eventually (inertia_le_of_isOpen o)).and (usual_le_atTop big))).preimage o.isOpenMap_subtype_val).mono ?_
  rintro σ ⟨p, hp, ⟨l, n⟩, f⟩
  obtain ⟨𝔭, e, s, -⟩ := Ideals.exists_selects hp f l
  replace e := (e _).2 ⟨1, rfl⟩
  have d : degOf (𝔭 1) = 1 := Nat.dvd_one.1 ((s 1).pow_mem.1 (by simp only [inv_one, one_mul, mul_one, pow_one]; exact σ.2))
  exact ⟨𝔭 1, by_contra fun q => n ⟨_, q, e⟩, by simpa [Ideals.normOf_eq, d, e], by simpa [d] using (s 1).isFrobAt⟩

theorem infinite_primes : Infinite (HeightOneSpectrum (𝓞 k)) :=
  ⟨fun _ => by simpa using (dense_frobenius (k := k) (Q := fun _ => False) (by simp)).nonempty⟩

theorem poles_eq (c : Consequences.Choices) :
    poles S ι = (pieces k.fixingSubgroup (S.char ι)).countP fun u => ∃ j, u = unit k.fixingSubgroup * ⇑(cycloPow ι j) := by
  have s : Consequences.Splits (fun σ => ι (S.ρ σ).trace) ((pieces k.fixingSubgroup (S.char ι)).map fun u σ => u σ.1) := by
    refine ⟨funext fun σ => ?_, Multiset.forall_mem_map_iff.2 fun u m => ?_⟩
    · simpa [Pi.multiset_sum_apply, GaloisData.char, S.f_eq_char] using congrFun (S.isChar ι).sum_pieces σ
    obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem m
    exact ⟨d, ρ, i, by simp⟩
  have u := c.splits _ _ (S.hom ι)
  rw [show (fun σ => (S.hom ι σ).trace) = fun σ => ι (S.ρ σ).trace from funext fun _ => (map_sum ι ..).symm] at u
  rw [poles, Consequences.occurrences, u.unique (Classical.epsilon_spec ⟨_, s⟩) s, Multiset.countP_map, Multiset.countP_eq_card_filter]
  refine congrArg _ (Multiset.filter_congr fun u m => exists_congr fun j => ⟨fun e => funext fun σ => ?_, fun e => funext fun σ => by simp [e]⟩)
  by_cases h : σ ∈ k.fixingSubgroup
  · simpa [unit_of_mem h] using (congrFun e ⟨σ, h⟩).symm
  · simp [unit_of_notMem h, (isIrr_of_mem m).isChar.eq_zero h]

theorem hasMult {H : Subgroup GalQ} {f} (h : IsChar H f) (χ : GalQ →* ℂ) : HasMult (fun σ : H => f σ) (fun σ => χ σ) (mult H f (unit H * ⇑χ)) := by
  obtain ⟨d, ρ, i, e⟩ := isIrr_hom (H := H) χ
  obtain ⟨c, sub, a, b⟩ := Characters.separate 1 (parts H f) i
  simp only [mul_one, e] at a b
  let I : (H → ℂ) →ₗ[ℂ] ℂ := ∑ g : c.support, c g • .proj ⟨g, sub g.2⟩
  have key (u : GalQ → ℂ) (σ) : I (fun g => u (g * σ)) = convolve c u σ := by
    simpa [I, convolve, Finsupp.sum] using c.support.sum_attach fun g => c g * u (g * σ)
  refine ⟨I, .trans (congrArg I (by simp)) ((key (unit H * ⇑χ) 1).trans (by rw [a]; simp)), fun σ => (key f σ).trans ?_⟩
  have : convolve c f σ = ∑ u ∈ parts H f, mult H f u * convolve c u σ := by
    conv_lhs => rw [← h.sum_parts]
    simp only [convolve, Finsupp.sum, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, nsmul_eq_mul (α := ℂ), mul_left_comm (c _)]
    exact Finset.sum_comm
  rw [this, Finset.sum_eq_single (unit H * ⇑χ) (fun u m n => by simp [b u m (isIrr_of_mem (mem_parts.1 m)) n])
    fun n => by simp [mult_eq_zero.2 (mem_parts.not.1 n)], a]
  simp

variable (S ι) in
def IsPure (w : ℤ) : Prop := ∀ᶠ 𝔭 in cofinite, ∀ z ∈ ((S.ρ (frobAt 𝔭)).charpoly.map ι).roots, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2)

variable {w : ℤ} (h : IsPure ι S w)
include h

theorem IsPure.weight_eq {u} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) {v : ℤ}
    (e : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 k) in cofinite, ∀ z ∈ eigen u (frobAt 𝔭).1, ‖z‖ = (normOf 𝔭 : ℝ) ^ ((v : ℝ) / 2)) : v = w := by
  have := infinite_primes (k := k)
  obtain ⟨𝔭, a, b⟩ := (e.and h).exists
  have i := isIrr_of_mem m
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (i.dim_pos.trans_eq (i.isChar.card_eigen (frobAt 𝔭).2).symm)
  rw [← S.eigen_char, (S.isChar ι).eigen_eq_bind (frobAt 𝔭).2] at b
  have one : (1 : ℝ) < normOf 𝔭 := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  simpa [Real.rpow_right_inj (one_pos.trans one) one.ne'] using (a z hz).symm.trans (b z (Multiset.mem_bind.2 ⟨u, m, hz⟩))

theorem IsPure.power {j} (m : unit k.fixingSubgroup * ⇑(cycloPow ι j) ∈ pieces k.fixingSubgroup (S.char ι)) : 2 * j = w :=
  h.weight_eq m <| S.eventually_goodAt.mono fun 𝔭 g => by
    rw [GaloisData.goodAt_iff] at g
    rw [eigen_eq (s := {cycloPow ι j (frobAt 𝔭).1}) fun n => by rw [Pi.mul_apply, unit_of_mem (pow_mem (frobAt 𝔭).2 n), map_pow]; simp]
    simp [cyclo_frobAt (Ideals.isFrobAt_frobAt 𝔭) g.inertia_le g.ne]

theorem IsPure.poles_odd (c : Consequences.Choices) (o : Odd w) : poles S ι = 0 := by
  rw [poles_eq c, Multiset.countP_eq_zero]
  rintro _ m ⟨j, rfl⟩
  have := h.power m
  grind

theorem IsPure.poles_even (c : Consequences.Choices) {j} (e : w = 2 * j) :
    HasMult (fun σ => ι (S.ρ σ).trace) (fun σ => cyclo ι σ ^ j) (poles S ι) := by
  convert hasMult (S.isChar ι) (cycloPow ι j) using 2
  · simp [GaloisData.char, S.f_eq_char]
  · rfl
  rw [poles_eq c]
  refine Multiset.countP_congr rfl fun u m => propext ⟨?_, fun e => ⟨j, e.symm⟩⟩
  rintro ⟨i, rfl⟩
  rw [show i = j by have := h.power m; omega]

omit h in
theorem mean_motive (law : SatoTate.Orthogonality) {U : Motive S ι} (hU : U.HasWeight w) :
    SatoTate.HasMean (fun 𝔭 : HeightOneSpectrum (𝓞 k) => U.char (frobAt 𝔭) / SatoTate.size w 𝔭)
      (if ∃ j, U.char = unit k.fixingSubgroup * ⇑(cycloPow ι j) then 1 else 0) := by
  obtain ⟨S', e⟩ := (IsSystem.unit (ι := ι) k.fixingSubgroup_isOpen).exists_system rfl
  obtain ⟨V, hV⟩ := (Links.mem_pieces (S := S') (ι := ι) (u := unit k.fixingSubgroup)).1 (by simp [e, isIrr_unit.pieces_eq])
  have one (σ) : (V.ρ σ).trace = 1 := by simpa using congrFun hV σ.1
  have zero : V.HasWeight 0 := fun 𝔭 σ _ _ => by
    rw [← Systems.eigen_char, eigen_eq (s := {1}) fun n => by simpa [one, -SubmonoidClass.coe_pow, -map_pow] using char_coe V.ρ (σ ^ n)]
    simp
  have twist : U.IsTwist V ↔ ∃ j, U.char = unit k.fixingSubgroup * ⇑(cycloPow ι j) := by
    rw [U.isTwist_iff, hV, neg_surjective.exists]
    refine exists_congr fun j => funext_iff.trans (.trans (forall_congr' fun σ => ?_) funext_iff.symm)
    simp only [Pi.mul_apply, cycloPow_apply, zpow_neg]
    rw [eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ cyclo_ne_zero), mul_comm, eq_comm]
  have := law k ℓ S S' ι U V w 0 hU zero frobAt (.of_forall Ideals.isFrobAt_frobAt)
  have size (𝔭 : HeightOneSpectrum (𝓞 k)) : SatoTate.size 0 𝔭 = 1 := by simp [SatoTate.size]
  rw [if_congr twist rfl rfl] at this
  simpa only [one, size, div_one, map_one, mul_one, char_coe] using this

theorem IsPure.mean (c : Consequences.Choices) (purity : Purity) (law : SatoTate.Orthogonality) :
    Tendsto (fun x : ℕ => (∑ᶠ 𝔭 ∈ {𝔭 | normOf 𝔭 ≤ x}, ι (S.ρ (frobAt 𝔭)).trace / SatoTate.size w 𝔭) /
      {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard) atTop (𝓝 (poles S ι)) := by
  choose T hT using fun x => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) x).preimage (f := HeightOneSpectrum.asIdeal)
    fun _ _ _ _ => HeightOneSpectrum.ext).exists_finset_coe
  replace hT (x) : {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x} = T x := (hT x).symm
  have sum (σ : k.fixingSubgroup) : ι (S.ρ σ).trace = (pieces k.fixingSubgroup (S.char ι)).sum σ := by
    simp [(S.isChar ι).sum_pieces, GaloisData.char, S.f_eq_char]
  simp only [poles_eq c, sum]
  obtain ⟨s, e, sub⟩ : ∃ s, pieces k.fixingSubgroup (S.char ι) = s ∧ s ⊆ pieces k.fixingSubgroup (S.char ι) := ⟨_, rfl, fun _ => id⟩
  rw [e]
  clear e
  induction s using Multiset.induction with | empty => simp | cons u s ih => ?_
  obtain ⟨m, rest⟩ := Multiset.cons_subset.1 sub
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
  obtain ⟨v, hv, -⟩ := purity k ℓ S ι U
  obtain rfl : v = w := h.weight_eq m (S.eventually_goodAt.mono fun 𝔭 g => Systems.eigen_char U.ρ _ ▸ hv 𝔭 _ g (Ideals.isFrobAt_frobAt 𝔭))
  simpa only [Multiset.countP_cons, hT, finsum_mem_coe_finset, Multiset.sum_cons, Pi.add_apply, add_div, Finset.sum_add_distrib, Nat.add_comm _ (ite ..),
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using (mean_motive law hv).natural.add (ih rest)

end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/EllipticCurves/SymmetricPowerSystems.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology Systems
open Polynomial hiding map_ne_zero
open Consequences (poles)
open Complex (I exp)

def symAngles (n : ℕ) (θ : ℝ) : Multiset ℂ := (Finset.range (n + 1)).val.map fun j : ℕ => exp ((n - 2 * j) * θ * I)

@[simp] theorem card_symAngles (n θ) : (symAngles n θ).card = n + 1 := by simp [symAngles]

theorem norm_symAngles (n θ) : ∀ z ∈ symAngles n θ, ‖z‖ = 1 := Multiset.forall_mem_map_iff.2 fun _ _ => by simp [Complex.norm_exp]

theorem sum_and_product {a : ℤ} {q : ℕ} {θ : ℝ} (h : a = 2 * √q * θ.cos) :
    a = √q * exp (θ * I) + √q * exp (-θ * I) ∧ q = √q * exp (θ * I) * (√q * exp (-θ * I)) := by
  constructor
  · rw [← mul_add, ← Complex.two_cos, ← Complex.ofReal_intCast, h]; push_cast; ring
  · rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.ofReal_mul, Real.mul_self_sqrt q.cast_nonneg]; simp

theorem sym_eq {A : Matrix (Fin 2) (Fin 2) ℂ} {a : ℤ} {q : ℕ} {θ : ℝ} (h : a = 2 * √q * θ.cos) (t : A.trace = a) (d : A.det = q) (n : ℕ) :
    (sym n A).charpoly.roots = (symAngles n θ).map (fun z : ℂ => (√q ^ n : ℝ) * z) ∧ ∃ b : ℤ, (sym n A).trace = b ∧ b = √q ^ n * character n θ := by
  obtain ⟨s, p⟩ := sum_and_product h
  have roots : (sym n A).charpoly.roots = (symAngles n θ).map (fun z : ℂ => (√q ^ n : ℝ) * z) := by
    refine .trans (congrArg _ ?_) (roots_multiset_prod_X_sub_C _)
    rw [charpoly_sym (t.trans s) (d.trans p), symAngles, Multiset.map_map, Multiset.map_map, ← Finset.prod_eq_multiset_prod, Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => congrArg (X - C ·) ?_
    simp only [mul_pow, Function.comp, Complex.ofReal_pow]
    rw [mul_mul_mul_comm, pow_sub_mul_pow _ i.is_le, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub i.is_le]
    ring_nf
  obtain ⟨b, e⟩ : ∃ b : ℤ, (sym n A).trace = b := by
    clear roots
    generalize √q * exp (θ * I) = α, √q * exp (-θ * I) = β at s p
    have succ (n) : (sym (n + 1) A).trace = α ^ (n + 1) + (sym n A).trace * β := by
      simp only [trace_sym (t.trans s) (d.trans p)]
      rw [Fin.sum_univ_succ]; simp [Finset.sum_mul, pow_succ, mul_assoc]
    have zero : (sym 0 A).trace = 1 := by simp [trace_sym (t.trans s) (d.trans p)]
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨1, by rw [zero, Int.cast_one]⟩
    | one => exact ⟨a, by rw [succ, zero, s]; ring⟩
    | more n hb hc =>
      obtain ⟨b, hb⟩ := hb
      obtain ⟨c, hc⟩ := hc
      exact ⟨a * c - q * b, by push_cast; rw [← hb, ← hc, succ, succ, s, p]; ring⟩
  refine ⟨roots, b, e, ?_⟩
  rw [← Complex.intCast_re, ← e, Matrix.trace_eq_sum_roots_charpoly, roots, Multiset.sum_map_mul_left, Complex.re_ofReal_mul, Multiset.map_id', symAngles,
    ← Finset.sum_eq_multiset_sum]
  simp [character, Complex.exp_re]

theorem pow_ne {a : ℤ} {p j : ℕ} {α β : ℂ} (hp : p.Prime) (s : a = α + β) (m : p = α * β) (n : ¬(p : ℤ) ∣ a) (pos : 0 < j) : α ^ j ≠ β ^ j := fun e => by
  obtain ⟨a0, b0⟩ := mul_ne_zero_iff.1 (m ▸ Nat.cast_ne_zero.2 hp.ne_zero)
  have int {x y : ℂ} (e : x ^ j = y ^ j) (h : y ≠ 0) : IsIntegral ℤ (x / y + 1) :=
    (IsIntegral.of_pow pos (by simpa [div_pow, e, h] using isIntegral_one)).add isIntegral_one
  have := (int e b0).add (int e.symm a0)
  rw [show α / β + 1 + (β / α + 1) = algebraMap ℚ ℂ (a ^ 2 / p) by simp only [eq_ratCast]; push_cast; rw [s, m]; field_simp; ring,
    isIntegral_algebraMap_iff] at this
  obtain ⟨c, h⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  rw [eq_div_iff (Nat.cast_ne_zero.2 hp.ne_zero), eq_intCast] at h
  exact n ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (n := 2) (Dvd.intro_left c (mod_cast h)))

theorem sqrt_pow (q n : ℕ) : (q : ℝ) ^ ((n : ℝ) / 2) = √q ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul q.cast_nonneg]; ring_nf

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
  (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) (θ : HeightOneSpectrum (𝓞 k) → ℝ)

structure HasTrace (𝔭 : HeightOneSpectrum (𝓞 k)) (a : ℤ) : Prop where
  inertia (σ) : InInertiaAt 𝔭 σ → ρ σ = 1
  trace {σ} : IsFrobAt 𝔭 σ → (ρ σ).trace = a
  det {σ} : IsFrobAt 𝔭 σ → (ρ σ).det = normOf 𝔭

def HasAngles : Prop := ∀ᶠ 𝔭 in cofinite, ∃ a, HasTrace ρ 𝔭 a ∧ a = 2 * √(normOf 𝔭) * (θ 𝔭).cos

variable [Calculus] {ρ θ}

theorem densityOne {s : Set (HeightOneSpectrum (𝓞 k))} (h : s ∈ cofinite) : DensityOne s := by
  have big := (h.image normOf).eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at big
  exact Densities.densityOne_iff.2 (usual_le_atTop (big.mono fun p n 𝔭 e => by_contra fun m => n ⟨𝔭, m, e⟩))

namespace HasAngles
variable (h : HasAngles ρ θ)
include h

theorem exists_system (n : ℕ) : ∃ S : GaloisData k ℓ, S.r = n + 1 ∧ (∀ σ, ι (S.ρ σ).trace = (sym n ((ρ σ).map ι)).trace) ∧ ∀ᶠ 𝔭 in cofinite,
    ((S.ρ (frobAt 𝔭)).charpoly.map ι).roots = (symAngles n (θ 𝔭)).map (fun z : ℂ => (√(normOf 𝔭) ^ n : ℝ) * z) ∧
      ι (S.ρ (frobAt 𝔭)).trace = (√(normOf 𝔭) ^ n * character n (θ 𝔭) : ℝ) := by
  have tr (σ) : ι (sym n (ρ σ)).trace = (sym n ((ρ σ).map ι)).trace := by rw [← sym_map, AddMonoidHom.map_trace]
  have key {𝔭 a σ} (t : HasTrace ρ 𝔭 a) (e : a = 2 * √(normOf 𝔭) * (θ 𝔭).cos) (f : IsFrobAt 𝔭 σ) := sym_eq (A := (ρ σ).map ι) e
    (by rw [← AddMonoidHom.map_trace, t.trace f, map_intCast]) ((ι.map_det _).symm.trans (by rw [t.det f, map_natCast])) n
  obtain ⟨S, r, e⟩ := Calculus.semisimplify ⟨(symHom n).comp ρ.1, continuous_sym.comp ρ.2⟩
    (h.mono fun 𝔭 ⟨_, t, _⟩ σ i => (congrArg (symHom n) (t.inertia σ i)).trans (map_one _))
    ⟨n / 2, n + 1, densityOne <| h.mono fun 𝔭 ⟨_, t, e⟩ σ f => by
      obtain ⟨-, b, e, e'⟩ := key t e f
      refine ⟨b, ι.injective ((tr σ).trans (by rw [e, map_intCast])), ?_⟩
      grw [e', sqrt_pow, abs_mul, abs_of_nonneg (by positivity), character, Finset.abs_sum_le_sum_abs, mul_comm]
      gcongr
      exact (Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _).trans (by simp)⟩
  have tr' (σ) := (congrArg ι (e σ).1).trans (tr σ)
  refine ⟨S, r, tr', h.mono fun 𝔭 ⟨_, t, c⟩ => ?_⟩
  obtain ⟨r, b, u, v⟩ := key t c (Ideals.isFrobAt_frobAt 𝔭)
  exact ⟨by rw [← r, (e _).2.1, ← sym_map, Matrix.charpoly_map]; rfl, by rw [tr', u, ← v]; rfl⟩

theorem det (σ) : (ρ σ).det = (cyclotomicCharacter Qbar ℓ σ.1.toRingEquiv).1 := by
  obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
  obtain ⟨S, -⟩ := h.exists_system ι 0
  refine congrFun (ρ.2.matrix_det.ext_on (dense_frobenius (h.and S.eventually_goodAt))
    (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[ℓ])).comp ((cyclotomicCharacter.continuous ℓ ℚ Qbar).comp continuous_subtype_val))) ?_) σ
  rintro σ ⟨𝔭, ⟨⟨_, t, -⟩, g⟩, -, f⟩
  rw [GaloisData.goodAt_iff] at g
  exact (t.det f).trans (ι.injective ((map_natCast ..).trans (cyclo_frobAt f g.inertia_le g.ne).symm))

theorem period : ∃ d ≤ 2, HasPeriod (ι.mapMatrix.toMonoidHom.comp ρ.1) d := by
  obtain ⟨σ, ⟨𝔭, ⟨⟨a, t, e⟩, big⟩, p, f⟩, ne⟩ := (dense_frobenius (h.and (finite_norm_le 4).eventually_cofinite_notMem)).exists_mem_open
    (isOpen_ne_fun (map_continuous ρ).matrix_trace (continuous_const (y := 0))) ⟨1, by simp⟩
  obtain ⟨s, m⟩ := sum_and_product e
  refine exists_period (g := σ) ((AddMonoidHom.map_trace ι (ρ σ)).symm.trans (by rw [t.trace f, map_intCast, s]))
    ((ι.map_det (ρ σ)).symm.trans (by rw [t.det f, map_natCast]; exact m)) fun j => pow_ne p s m fun d => ?_
  have le : (a : ℝ) ^ 2 ≤ 4 * normOf 𝔭 := by grw [e, mul_pow, Real.cos_sq_le_one]; norm_num [mul_pow]
  replace le : |a| ^ 2 ≤ 4 * normOf 𝔭 := by rw [sq_abs]; exact mod_cast le
  have := Int.le_abs_of_dvd (fun z => ne (by simp [t.trace f, z])) d
  have : (4 : ℤ) < normOf 𝔭 := mod_cast not_le.1 big
  nlinarith

theorem exists_type (c : Consequences.Choices) (purity : Purity) (law : SatoTate.Orthogonality) : ∃ d ≤ 2,
    (d ≠ 0 → ∀ σ τ, (ρ σ).trace ≠ 0 → (ρ τ).trace ≠ 0 → Linked (ρ σ) (ρ τ)) ∧
    ∀ n, ∃ S : GaloisData k ℓ, S.r = n + 1 ∧ poles S ι = (if 2 * d ∣ n then 1 else 0) ∧
      (∀ᶠ 𝔭 in cofinite, Consequences.angles ((S.ρ (frobAt 𝔭)).map ι) = symAngles n (θ 𝔭)) ∧
      ∃ f : _ → ℝ, (∀ᶠ 𝔭 in cofinite, f 𝔭 = character n (θ 𝔭)) ∧
        Tendsto (fun x : ℕ => (∑ᶠ 𝔭 ∈ {𝔭 | normOf 𝔭 ≤ x}, f 𝔭) / {𝔭 : HeightOneSpectrum (𝓞 k) | normOf 𝔭 ≤ x}.ncard) atTop (𝓝 (poles S ι)) := by
  obtain ⟨d, l, P⟩ := h.period ι
  have tr (σ) : (ι.mapMatrix.toMonoidHom.comp ρ.1 σ).trace = ι (ρ σ).trace := (AddMonoidHom.map_trace ι _).symm
  have det (σ) : (ι.mapMatrix.toMonoidHom.comp ρ.1 σ).det = ι (ρ σ).det := (ι.map_det _).symm
  refine ⟨d, l, fun n σ τ a b => ι.injective ?_, fun n => ?_⟩
  · have := P.linked (σ := σ) (τ := τ) n (by simpa only [tr, map_ne_zero]) (by simpa only [tr, map_ne_zero])
    rw [Linked, ← map_mul, tr, tr, tr, det, det] at this
    simpa [map_ofNat] using this
  obtain ⟨S, r, t, e⟩ := h.exists_system ι n
  have pos (𝔭 : HeightOneSpectrum (𝓞 k)) : 0 < √(normOf 𝔭) ^ n := by have := (one_lt_norm 𝔭).pos; unfold normOf; positivity
  have norm {𝔭 z} (m : z ∈ symAngles n (θ 𝔭)) : ‖(√(normOf 𝔭) ^ n : ℝ) * z‖ = √(normOf 𝔭) ^ n := by
    rw [norm_mul, norm_symAngles _ _ z m, Complex.norm_of_nonneg (pos 𝔭).le, mul_one]
  have pure : IsPure ι S n := e.mono fun 𝔭 e => e.1 ▸ Multiset.forall_mem_map_iff.2 fun z m => (norm m).trans (sqrt_pow ..).symm
  refine ⟨S, r, ?_, e.mono fun 𝔭 e => ?_, fun 𝔭 => (ι (S.ρ (frobAt 𝔭)).trace / SatoTate.size n 𝔭).re, e.mono fun 𝔭 e => ?_, ?_⟩
  · obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
    · have := pure.poles_even c (j := j) rfl
      simp only [t, zpow_natCast, cyclo, ← h.det, ← det] at this
      simp only [Nat.mul_dvd_mul_iff_left two_pos]
      exact Nat.cast_injective ((P.mult this).trans (by simp))
    · rw [pure.poles_odd c ⟨j, rfl⟩, ite_eq_right fun e => by have := dvd_of_mul_right_dvd e; omega]
  · rw [Consequences.angles, Matrix.charpoly_map, e.1, Multiset.map_map]
    refine (Multiset.map_congr rfl fun z m => ?_).trans (Multiset.map_id' _)
    simp only [Function.comp, norm m]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (pos 𝔭).ne')
  · simp only [e.2, SatoTate.size, Int.cast_natCast, sqrt_pow, Complex.div_ofReal_re, Complex.ofReal_re]
    exact mul_div_cancel_left₀ _ (pos 𝔭).ne'
  · refine ((Complex.continuous_re.tendsto _).comp (pure.mean c purity law)).congr fun x => (Complex.div_natCast_re ..).trans ?_
    exact congrArg (· / _) (Complex.reAddGroupHom.map_finsum_mem _ (finite_norm_le x))

end HasAngles
end GaussianFoundations.SlidingFunctions.Elliptic
end
end

-- SlidingFunctions/RationalRelations/Classes.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Systems Filter Matrix Function Set
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ)

abbrev MotiveIndex : Type := parts k.fixingSubgroup (S.char ι)

def tr (σ : GalQ) (u : MotiveIndex S ι) : ℂ := mult k.fixingSubgroup (S.char ι) u * u.1 σ

def rat : Submodule ℚ (MotiveIndex S ι → ℂ) :=
  { carrier := {a | ∀ σ, S.FrobPow σ → a ⬝ᵥ tr S ι σ ∈ (⊥ : IntermediateField ℚ ℂ)}
    zero_mem' := by simp, add_mem' h k σ f := by rw [add_dotProduct]; exact add_mem (h σ f) (k σ f)
    smul_mem' q _ h σ f := by rw [smul_dotProduct]; exact IntermediateField.smul_mem _ (h σ f) }

variable {S ι} {M : Coefs ℓ} {x : Fin M.s → ℚ_[ℓ]} {a a' : MotiveIndex S ι → ℂ} {σ : GalQ}

def BelongsToCentralElement₂ (i : M.TypeIndex) (x : Fin M.s → ℚ_[ℓ]) (a : MotiveIndex S ι → ℂ) : Prop := ∀ σ, ι (fn M i x σ) = a ⬝ᵥ tr S ι σ

theorem BelongsToCentralElement₂.nsmul {i} (h : BelongsToCentralElement₂ i x a) (n : ℕ) : BelongsToCentralElement₂ i (n • x) (n • a) := fun σ => by rw [map_nsmul, Pi.smul_apply, map_nsmul, h, smul_dotProduct]

theorem MotiveIndex.mem (u : MotiveIndex S ι) : u.1 ∈ pieces k.fixingSubgroup (S.char ι) := mem_parts.1 u.2

theorem MotiveIndex.mult_ne (u : MotiveIndex S ι) : (mult k.fixingSubgroup (S.char ι) u : ℂ) ≠ 0 := mod_cast (mult_pos.2 u.mem).ne'

theorem tr_off (h : σ ∉ k.fixingSubgroup) : tr S ι σ = 0 := funext fun u => mul_eq_zero_of_right _ ((isIrr_of_mem u.mem).isChar.eq_zero h)

theorem tr_conj {g} (h : g ∈ k.fixingSubgroup) : tr S ι (g * σ * g⁻¹) = tr S ι σ := funext fun u => by
  rw [tr, mul_assoc, (isIrr_of_mem u.mem).isChar.mem_classes.2 g h, inv_mul_cancel_right, tr]

theorem mem_span_parts {y} : y ∈ Submodule.span ℂ (parts k.fixingSubgroup (S.char ι) : Set (GalQ → ℂ)) ↔ ∃ a, ∀ σ, y σ = a ⬝ᵥ tr S ι σ := by
  rw [Submodule.mem_span_finset']
  refine ⟨fun ⟨a, e⟩ => ⟨fun u => a u / mult k.fixingSubgroup (S.char ι) u, ?_⟩, fun ⟨a, e⟩ => ⟨fun u => a u * mult k.fixingSubgroup (S.char ι) u, ?_⟩⟩
  · simp only [← e, dotProduct, tr, ← mul_assoc, div_mul_cancel₀ _ (MotiveIndex.mult_ne _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, implies_true]
  · ext; simp only [e, dotProduct, tr, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem range_fn (o : M.IsModuleOfSystem S) : LinearMap.range (fn M 0) = translates ⊤ S.f := by
  have e (g) : fn M 0 ((M.act g *ᵥ M.f) ·) = fun σ => S.f (σ * g) := funext fun σ => by
    rw [fn_coe, ← o, dotProduct_mulVec]; simp [Coefs.form]
  refine le_antisymm ?_ (translates_le.2 fun g _ => ⟨_, e g⟩)
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, y, z, h⟩ := exists_multiple x
  rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ_[ℓ]) |>.2 z), Nat.cast_smul_eq_nsmul, ← map_nsmul, ← h]
  exact Submodule.span_le (p := (((translates ⊤ S.f).comap (fn M 0)).restrictScalars ℤ_[ℓ]).comap ((Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft _)).2
    (range_subset_iff.2 fun g => by exact mem_of_eq_of_mem (s := translates ⊤ S.f) (e g) (translate_mem _ (Subgroup.mem_top g))) (M.span_f.ge (x := y) trivial)

variable [Calculus]

theorem one_tr : 1 ⬝ᵥ tr S ι σ = S.char ι σ := by
  rw [one_dotProduct]; refine .trans ?_ (congrFun (S.isChar ι).sum_parts σ)
  rw [Finset.sum_apply, ← Finset.sum_coe_sort (parts ..)]; simp [tr]

theorem is_f (o : M.IsModuleOfSystem S) : BelongsToCentralElement₂ 0 (M.f ·) (1 : MotiveIndex S ι → ℂ) := fun σ => by rw [fn_coe, o, one_tr]; rfl

theorem mem_inf (a : MotiveIndex S ι → ℂ) : (a ⬝ᵥ tr S ι ·) ∈ translates ⊤ (S.char ι) ⊓ classes ℂ k.fixingSubgroup :=
  Characters.inf_classes (S.isChar ι) le_top ▸ mem_span_parts.2 ⟨a, fun _ => rfl⟩

theorem tr_adic (a : MotiveIndex S ι → ℂ) : (a ⬝ᵥ tr S ι ·) ∈ adic ι := mem_adic_of_mem_translates (S.isSystem ι).mem_adic (mem_inf a).1

theorem ext_tr (h : ∀ p σ, S.Good p → IsFrobMod p σ → a ⬝ᵥ tr S ι σ = a' ⬝ᵥ tr S ι σ) : a = a' := by
  have e := eq_of_adic (tr_adic a) (tr_adic a') ((usual_of_eventually (Links.eventually_good (S := S))).mono fun p g σ f => h p σ g f.mod)
  have i : LinearIndependent ℂ fun u : MotiveIndex S ι => u.1 := (Characters.independent k.fixingSubgroup).comp
    (fun u : MotiveIndex S ι => ⟨u, isIrr_of_mem u.mem⟩) fun _ _ e => Subtype.ext congr(($e).1)
  let m (u : MotiveIndex S ι) : ℂ := mult k.fixingSubgroup (S.char ι) u
  refine funext fun u => mul_right_cancel₀ u.mult_ne (Fintype.linearIndependent_iffₛ.1 i (a * m) (a' * m) (funext fun σ => ?_) u)
  simpa [dotProduct, tr, mul_assoc, m] using congrFun e σ

variable (S ι) in
theorem exists_basis : ∃ b : Module.Basis (MotiveIndex S ι) ℂ (MotiveIndex S ι → ℂ), ∀ j, ∃ p σ, S.Good p ∧ IsFrobMod p σ ∧ ∀ a, b.repr a j = a ⬝ᵥ tr S ι σ := by
  classical
  have sp : ⊤ ≤ Submodule.span ℂ {φ : Module.Dual ℂ (MotiveIndex S ι → ℂ) | ∃ p σ, S.Good p ∧ IsFrobMod p σ ∧ ∀ a, φ a = a ⬝ᵥ tr S ι σ} :=
    (Submodule.span_eq_top_of_ne_zero fun a n => by
      contrapose! n
      exact ext_tr fun p σ g f => (n ((dotProductBilin ℂ ℂ).flip (tr S ι σ)) ⟨p, σ, g, f, fun _ => rfl⟩).trans (zero_dotProduct _).symm).ge
  let b := (Module.Basis.ofSpan sp).dualBasis.map (Module.evalEquiv ℂ _).symm
  refine ⟨b.reindex (b.indexEquiv (Pi.basisFun ..)), fun j => ?_⟩
  simpa [b] using Module.Basis.ofSpan_subset sp ⟨(b.indexEquiv (Pi.basisFun ..)).symm j, rfl⟩

variable (S ι) in
def basis : Module.Basis (MotiveIndex S ι) ℂ (MotiveIndex S ι → ℂ) := (exists_basis S ι).choose

theorem basis_spec (j) : ∃ p σ, S.Good p ∧ IsFrobMod p σ ∧ ∀ a, (basis S ι).repr a j = a ⬝ᵥ tr S ι σ := (exists_basis S ι).choose_spec j

theorem repr_mem (h : a ∈ rat S ι) (j) : (basis S ι).repr a j ∈ (⊥ : IntermediateField ℚ ℂ) :=
  have ⟨_, σ, g, f, e⟩ := basis_spec j; e a ▸ h σ (g.frobPow f)

theorem exists_central (o : M.IsModuleOfSystem S) (h : fn M 0 x ∈ classes ℚ_[ℓ] k.fixingSubgroup) : ∃ a : MotiveIndex S ι → ℂ, BelongsToCentralElement₂ 0 x a :=
  mem_span_parts.1 <| (Characters.inf_classes (S.isChar ι) le_top).le <| (inf_classes_along ι S.f).ge <|
    Submodule.subset_span ⟨_, ⟨(range_fn o).le ⟨x, rfl⟩, h⟩, rfl⟩

theorem exists_central_of_orbits (o : M.IsModuleOfSystem S) (h : ∀ b : Orbit M, b.i = 0 → (b.σ ∉ k.fixingSubgroup → fn M 0 x b.σ = 0) ∧
    ∀ g ∈ k.fixingSubgroup, fn M 0 x (g * b.σ * g⁻¹) = fn M 0 x b.σ) : ∃ a : MotiveIndex S ι → ℂ, BelongsToCentralElement₂ 0 x a := by
  have c := continuous_fn 0 x
  refine exists_central o ⟨fun σ n => ?_, fun g m σ => ?_⟩
  · rw [ext_orbits M finite_empty c ((continuous_unit k.fixingSubgroup_isOpen).mul c) fun b _ e => ?_, Pi.mul_apply, unit_of_notMem n, zero_mul]
    rw [Pi.mul_apply, unit_apply]; split_ifs with m; exacts [(one_mul _).symm, by rw [(h b e).1 m, mul_zero]]
  · simpa [mul_assoc] using congrFun (ext_orbits M (f := fun σ => fn M 0 x (g * σ * g⁻¹)) finite_empty (by fun_prop) c fun b _ e => (h b e).2 g m) (σ * g)

theorem exists_is (o : M.IsModuleOfSystem S) (h : ∀ j, (basis S ι).repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) : ∃ x : Fin M.s → _, BelongsToCentralElement₂ 0 x a := by
  let _ := ι.toAlgebra
  obtain ⟨φ, l⟩ := (Algebra.linearMap ℚ_[ℓ] ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
  obtain ⟨t, c, c'⟩ := mem_inf a
  obtain ⟨x, e⟩ := (range_fn o).ge ((Submodule.span_eq _).le (comp_mem_span ((translates_along ι S.f).le t) φ))
  obtain ⟨a', i⟩ := exists_central (ι := ι) (x := x) o (e ▸ ⟨fun σ n => (congrArg φ (c σ n)).trans φ.map_zero, fun g m σ => congrArg φ (c' g m σ)⟩)
  suffices a' = a from ⟨x, this ▸ i⟩
  refine (basis S ι).ext_elem fun j => ?_
  obtain ⟨_, σ, -, -, r⟩ := basis_spec j
  obtain ⟨q, hq : (q : ℂ) = _⟩ := h j
  rw [r a', ← i, e, Function.comp, ← r, ← hq, ← map_ratCast ι]
  exact congr(ι ($l q))

theorem tr_eq {p τ} (g : S.Good p) (h : σ⁻¹ * τ ∈ inertia p) : tr S ι τ = tr S ι σ := funext fun u =>
  congrArg (_ * ·) (eq_of_mem_kernel (((g.isGood ι).of_mem (S.isChar ι) u.mem).le h))

variable [IntegerFacts]

variable (S ι) in
theorem tr_pow : ∃ C : ℕ, ∀ {p F}, S.Good p → IsFrobMod p F → ∀ (j : ℕ) u,
    IsIntegral ℤ (tr S ι (F ^ j) u) ∧ ‖tr S ι (F ^ j) u‖ ≤ ‖tr S ι 1 u‖ * (p ^ C) ^ j := by
  obtain ⟨β, s⟩ := S.small
  refine ⟨⌈β⌉₊, fun {p F} g f j u => ?_⟩
  by_cases m : F ^ j ∈ k.fixingSubgroup
  swap; · rw [tr_off m, Pi.zero_apply, norm_zero]; exact ⟨isIntegral_zero, by positivity⟩
  obtain ⟨Q, e, le⟩ := IntegerFacts.charpoly_pow g f m
  have c := (isIrr_of_mem u.mem).isChar
  have root {z} (h : z ∈ eigen u.1 (F ^ j)) : z ∈ Q.aroots ℂ := by
    have : z ∈ eigen (S.char ι) (F ^ j) := (S.isChar ι).eigen_eq_bind m ▸ Multiset.mem_bind.2 ⟨_, u.mem, h⟩
    rwa [S.eigen_char ι ⟨_, m⟩, e, Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℤ ℂ)] at this
  refine ⟨(isIntegral_natCast _).mul (c.sum_eigen m ▸ .multiset_sum fun z h =>
    ⟨Q, Polynomial.monic_of_injective (RingHom.injective_int _) (e ▸ charpoly_monic _), (Polynomial.mem_aroots.1 (root h)).2⟩), ?_⟩
  rw [tr, tr, norm_mul, norm_mul, mul_assoc, ← c.cast_dim, Complex.norm_natCast (dim _), ← Real.rpow_natCast p]
  grw [c.norm_le m fun z h => le β s z (root h)]
  gcongr; exacts [mod_cast g.prime.pos, Nat.le_ceil β]

theorem isIntegral_tr (h : S.FrobPow σ) (u) : IsIntegral ℤ (tr S ι σ u) :=
  have ⟨_, _, j, g, f, e⟩ := h; tr_eq (ι := ι) g e ▸ ((tr_pow S ι).choose_spec g f j u).1

theorem one_mem_rat : 1 ∈ rat S ι := fun σ ⟨_, _, j, g, f, e⟩ => by
  obtain ⟨a, h, -⟩ := IntegerFacts.f_pow g f j
  rw [tr_eq g e, one_tr, GaloisData.char, h, map_intCast]; exact intCast_mem ..

theorem isIntegral_of_repr (h : ∀ j, (basis S ι).repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) (u) : IsIntegral ℚ (a u) := by
  let A := algebraicClosure ℚ ℂ
  obtain ⟨φ, l⟩ := (Algebra.linearMap A ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  suffices (fun u => (φ (a u)).1) = a from this ▸ (φ (a u)).2
  refine (basis S ι).ext_elem fun j => ?_
  obtain ⟨_, σ, g, f, r⟩ := basis_spec j
  refine .trans ?_ congr(($l ⟨_, bot_le (a := A) (h j)⟩).1)
  change _ = (φ ((basis S ι).repr a j)).1
  simp only [r, dotProduct, map_sum, IntermediateField.coe_sum, mul_comm _ (tr ..)]
  exact Finset.sum_congr rfl fun u _ => (let hCongr1 := φ.map_smul ⟨_, (isIntegral_tr (g.frobPow f) u).tower_top⟩ (a u); congr(($hCongr1).1)).symm

theorem exists_int (r : a ∈ rat S ι) (i : ∀ u, IsIntegral ℤ (a u)) : ∃ C : ℕ, ∀ {p F}, S.Good p → IsFrobMod p F → ∀ j : ℕ,
    ∃ n : ℤ, a ⬝ᵥ tr S ι (F ^ j) = n ∧ (0 < j → |(n : ℝ)| ≤ (p ^ C) ^ j) := by
  obtain ⟨C, h⟩ := tr_pow S ι
  obtain ⟨C', big⟩ := pow_unbounded_of_one_lt (∑ u, ‖a u‖ * ‖tr S ι 1 u‖) one_lt_two
  refine ⟨C' + C, fun {p F} g f j => ?_⟩
  obtain ⟨n, e⟩ := (IsIntegral.sum _ fun u _ => (i u).mul (h g f j u).1 : IsIntegral ℤ (a ⬝ᵥ tr S ι (F ^ j))).exists_int_iff_exists_rat.1
    (r _ ((g.frobPow f).pow j))
  replace e := e.symm
  refine ⟨n, e, fun pos => ?_⟩
  rw [← Complex.norm_intCast, ← e, pow_add, mul_pow]
  refine (norm_sum_le_of_le (n := fun u => ‖a u‖ * ‖tr S ι 1 u‖ * (p ^ C) ^ j) _ fun u _ => by grw [norm_mul, (h g f j u).2, mul_assoc]).trans ?_
  grw [← Finset.sum_mul, big, le_self_pow₀ (one_le_pow₀ (n := C') (one_le_two (α := ℝ))) pos.ne']
  gcongr; exact mod_cast g.prime.two_le

theorem intClass (o : M.IsModuleOfSystem S) {x : Fin M.s → ℤ_[ℓ]} {a : M.TypeIndex → MotiveIndex S ι → ℂ} (h : ∀ i, BelongsToCentralElement₂ i (x ·) (a i)) (r : ∀ i, a i ∈ rat S ι)
    (int : ∀ i u, IsIntegral ℤ (a i u)) : M.IntClass S x := by
  have inj {b c : ℤ_[ℓ]} (e : ι b = ι c) : b = c := Subtype.ext (ι.injective e)
  simp only [BelongsToCentralElement₂, fn_coe] at h
  have val {i σ} {n : ℤ} (e : a i ⬝ᵥ tr S ι σ = n) : M.form i σ ⬝ᵥ x = M.int x i σ ∧ M.int x i σ = n := by
    have e : M.form i σ ⬝ᵥ x = n := inj (by simp [h, e])
    simp [Coefs.int, e]
  choose C l using fun i => exists_int (r i) (int i)
  have small {p F} (g : S.Good p) (f : IsFrobMod p F) (j) (pos : 0 < j) : M.Small x (F ^ j) ((p ^ ∑ i, C i) ^ j) := fun i => by
    obtain ⟨n, e, le⟩ := l i g f j
    refine ⟨(val e).1, (val e).2 ▸ (le pos).trans ?_⟩
    gcongr; exacts [mod_cast g.prime.pos, Finset.single_le_sum (by simp) (by simp)]
  exact ⟨⟨∑ i, C i, fun p σ g f => by simpa using small ((Links.coefs_good o).1 g) f.mod 1⟩,
    fun i σ ⟨_, _, j, g, f, e⟩ => (val ((congrArg _ (tr_eq g e)).trans (l i g f j).choose_spec.1)).1, fun g f => ⟨_, small g f⟩,
    fun i σ n => inj (by simp [h, tr_off n]), fun i σ g m => inj (by rw [h, h, tr_conj m])⟩

end GaussianFoundations.SlidingFunctions.Relations
end
end

