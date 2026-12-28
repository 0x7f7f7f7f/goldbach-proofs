import Mathlib
import Conjectures.Goldbach.Ogp01Holomorphic.Primes
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
-- BSDSpec.Trace.Template.Descend
section
open Filter
noncomputable section
namespace CurveBSD
open Filter Topology NumberField
open Function Set
namespace BSDSpec.Trace.Template
open BSD BSD.P7
open scoped Abelian
variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]
structure Native (T : Template ℓ Γ E) (v : FPlace E) where
  runs : Nonempty (Run (standard ℚ) T)
  embed : v.Completion →+* ℂ
  aboveLink (x : E) : embed (algebraMap E _ x) = T.ιℓ x
  t : E
  ne : t ≠ 0
  integral (x : 𝓞 E) : ‖algebraMap E v.Completion (t*x)‖ ≤ 1 → ∃ y : 𝓞 E, (y:E) = t*x
  c : Γ → LocalInt v.Completion
  χ : Γ →* LocalInt v.Completion
  match_c (g) : embed (c g) = T.ιℓ t * T.c g
  match_χ (g) : embed (χ g) = T.χ g
  cont : Continuous c
  continuous : Continuous χ
  unit : ∃ g, IsUnit (c g)
section existence
variable (T : Template ℓ Γ E) (r : Run (standard ℚ) T)
section
omit [Places E]
include r
private lemma dense_test (S : Set Γ) (hs : IsClosed S)
    (hc : ∀ g h, h ∈ S → g * h * g⁻¹ ∈ S)
    (hp : ∀ p ∉ r.bad, r.π ((standard ℚ).frob p) ∈ S)
    (g : Γ) : g ∈ S := by
  obtain ⟨g,rfl⟩ := r.onto g
  have cf : ∀ᶠ q in cofinite, ∀ u, r.π (u * (standard ℚ).frob q * u⁻¹) ∈ S := by
    filter_upwards [r.bad.finite_toSet.compl_mem_cofinite] with q h u
    rw [map_mul, map_mul, map_inv]
    exact hc _ _ (hp _ h)
  by_contra h
  have ev : ∀ᶠ x in 𝓝 g, r.π x ∉ S := (hs.isOpen_compl.preimage r.cont).mem_nhds h
  obtain ⟨q,⟨u,hu⟩,hq⟩ := ((P1.Density.frequent ev).and_eventually cf).exists
  exact hu (hq u)
private lemma chi_one : T.χ 1 = 1 := by
  rw [← map_one r.π, r.cyclo, map_one]
private lemma chi_mul (g h) : T.χ (g*h) = T.χ g * T.χ h := by
  obtain ⟨g,rfl⟩ := r.onto g
  obtain ⟨h,rfl⟩ := r.onto h
  rw [← map_mul, r.cyclo, r.cyclo, r.cyclo, map_mul]
end
variable (v : FPlace E) [NormedAlgebra ℚ_[ℓ] v.Completion]
  [FiniteDimensional ℚ_[ℓ] v.Completion]
  (j : v.Completion →ₐ[ℚ_[ℓ]] ℂ)
include r
private lemma transfer_c (hj : ∀ x, j (algebraMap E _ x) = T.ιℓ x) :
    ∃ c : Γ → v.Completion, Continuous c ∧ ∀ g, j (c g) = T.c g := by
  let S := LinearMap.range j.toLinearMap
  have h : ∀ g, T.c g ∈ S := by
    apply dense_test T r {g | T.c g ∈ S} (T.weak.isClosed_mem S)
    · intro g h hh
      change T.c _ ∈ S
      rw [T.central, inv_mul_cancel_left]
      exact hh
    · intro p hp
      change T.c _ ∈ S
      rw [← r.frob p hp, ← hj]
      exact ⟨_,rfl⟩
  choose c hc using (show ∀ g, ∃ x, j x = T.c g from h)
  exact ⟨c, Weak.continuous_lift j.toLinearMap j.injective
    (T.weak.congr fun g => (hc g).symm), hc⟩
open Common in
private lemma transfer_chi [T2Space Γ] :
    ∃ χ : Γ →* LocalInt v.Completion, Continuous χ ∧ ∀ g, j (χ g) = T.χ g := by
  have h (g) : ∃ x : LocalInt v.Completion, j x = T.χ g := by
    obtain ⟨g,rfl⟩ := r.onto g
    rw [r.cyclo, cyclo_apply, ← j.commutes]
    refine ⟨⟨_, ?_⟩,rfl⟩
    change ‖algebraMap ℚ_[ℓ] v.Completion _‖ ≤ 1
    rw [norm_algebraMap']
    exact (cyc ℚ ℓ g).val.property
  choose χ hχ using h
  have ji : Injective j := j.injective
  have one : χ 1 = 1 :=
    Subtype.ext (ji (by rw [hχ, chi_one T r]; exact (map_one _).symm))
  have mul (g h) : χ (g*h) = χ g * χ h :=
    Subtype.ext (ji (by rw [hχ, chi_mul T r, ← hχ, ← hχ, ← map_mul]; rfl))
  have wt : Weak ℓ T.χ :=
    Weak.of_comp (r.cont.isClosedMap.isQuotientMap r.cont r.onto)
      ((cyclo_weak ℚ ℓ).congr fun g => (r.cyclo g).symm)
  exact ⟨⟨⟨χ,one⟩,mul⟩,
    continuous_induced_rng.mpr (Weak.continuous_lift j.toLinearMap j.injective
      (wt.congr fun g => (hχ g).symm)), hχ⟩
theorem exists_innate [CompactSpace Γ] [T2Space Γ] (hc : T.c ≠ 0) :
    ∃ v : FPlace E, Nonempty (Native T v) := by
  obtain ⟨v,va,j,hfd,hj⟩ := FPlace.factors_completion (ratPlace ℓ) T.ιℓ
  change NormedAlgebra ℚ_[ℓ] v.Completion at va
  change v.Completion →ₐ[ℚ_[ℓ]] ℂ at j
  change FiniteDimensional ℚ_[ℓ] v.Completion at hfd
  obtain ⟨χ,χc,hχ⟩ := transfer_chi T r v j
  obtain ⟨c,cc,h⟩ := transfer_c T r v j hj
  obtain ⟨g,_,m⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cc.norm.continuousOn
  have mp : 0 < ‖c g‖ := by
    by_contra! h0
    apply hc
    funext y
    rw [← h, norm_le_zero_iff.mp ((m (mem_univ y)).trans h0), map_zero]
    rfl
  obtain ⟨t,ht,i⟩ := v.exists_scale (c g)⁻¹ (inv_ne_zero (norm_pos_iff.mp mp))
  rw [norm_inv] at ht
  let s := algebraMap E v.Completion t
  refine ⟨v,⟨{
    runs := ⟨r⟩
    embed := j.toRingHom
    aboveLink := hj
    t := t
    ne := ?_
    integral := i
    c := fun y => ⟨s * c y, show ‖s*c y‖ ≤ 1 from ?_⟩
    χ := χ
    match_c := ?_
    match_χ := hχ
    cont := (continuous_const.mul cc).subtype_mk _
    continuous := χc
    unit := ?_
  }⟩⟩
  · exact (map_ne_zero _).mp (norm_pos_iff.mp (ht.symm ▸ inv_pos.mpr mp))
  · rw [norm_mul, ht, inv_mul_le_iff₀ mp, mul_one]
    exact m (mem_univ y)
  · intro y
    change j (s * c y) = _
    rw [map_mul, h, hj]
  · refine ⟨g,LocalInt.isUnit_iff.mpr ?_⟩
    change ‖s * c g‖ = _
    rw [norm_mul, ht, inv_mul_cancel₀ mp.ne']
end existence
namespace Native
variable {T : Template ℓ Γ E} {v : FPlace E} (d : Native T v)
def i : (LocalInt v.Completion) →+* ℂ := d.embed.comp (localSubring _).subtype
lemma inj : Injective d.i := d.embed.injective.comp Subtype.val_injective
lemma ic (g) : d.i (d.c g) = T.ιℓ d.t * T.c g := d.match_c g
lemma iχ (g) : d.i (d.χ g) = T.χ g := d.match_χ g
lemma central (g h) : d.c (g*h) = d.c (h*g) := by
  apply d.inj
  rw [ic, ic, T.central]
variable (r : Run (standard ℚ) T)
lemma inertia_c (p : Nat.Primes) (hp : p ∉ r.bad) (g) (hg : g ∈ (ratPlace p).inertia) (y) :
    d.c (r.π g * y) = d.c y := by
  obtain ⟨h,rfl⟩ := r.onto y
  apply d.inj
  rw [ic, ic, ← map_mul, r.unram p hp g hg h]
lemma inertia_chi (p : Nat.Primes) (hp : p ∉ r.bad) (g) (hg : g ∈ (ratPlace p).inertia) :
    d.χ (r.π g) = 1 := by
  apply d.inj
  rw [iχ, map_one, r.cyclo, cyclo_inertia (ratPlace p) (r.small p hp) hg]
lemma cyclo (p : Nat.Primes) (hp : p ∉ r.bad) :
    d.χ (r.π (ratPlace p).arithFrob) = p.val := by
  apply d.inj
  rw [iχ, map_natCast, r.cyclo, cyclo_frob (ratPlace p) (r.small p hp)]
  rfl
lemma conj : d.χ (r.π qbarConj) = -1 := by
  apply d.inj
  rw [iχ, map_neg, map_one, r.cyclo, cyclo_apply, Common.cyc_qbarConj]
  simp
lemma val_local (p : Nat.Primes) (hp : p ∉ r.bad) :
    algebraMap E v.Completion (d.t * r.val p) = d.c (r.π (ratPlace p).arithFrob) := by
  apply d.embed.injective
  rw [d.aboveLink, map_mul, r.frob p hp, d.match_c]
lemma integral_val (p : Nat.Primes) : ∃ y : 𝓞 E, (y:E) = d.t * r.val p := by
  by_cases hp : p ∈ r.bad
  · exact ⟨0, by simp [r.zero p hp]⟩
  · exact d.integral _ (by rw [d.val_local r p hp]; exact LocalInt.norm_le_one _)
def val (p : Nat.Primes) := (d.integral_val r p).choose
lemma val_eq (p : Nat.Primes) : (d.val r p:E) = d.t * r.val p := (d.integral_val r p).choose_spec
lemma val_frob (p : Nat.Primes) (hp : p ∉ r.bad) :
    d.c (r.π (ratPlace p).arithFrob) = v.intMap (d.val r p) := by
  apply Subtype.ext
  exact ((congrArg _ (d.val_eq r p)).trans (d.val_local r p hp)).symm
lemma val_zero (p : Nat.Primes) (hp : p ∈ r.bad) : d.val r p = 0 :=
  Subtype.ext ((d.val_eq r p).trans (by simp [r.zero p hp]; rfl))
def bound := Finset.univ.sup' Finset.univ_nonempty
  (fun j : InfinitePlace E => j d.t * T.bound)
lemma val_bound (p : Nat.Primes) (j : InfinitePlace E) {C : ℝ} (h : d.bound ≤ C) :
    j (d.val r p) ≤ C * (p : ℝ) ^ T.α j := by
  have cj : j d.t * T.bound ≤ C :=
    (Finset.le_sup' (fun i : InfinitePlace E => i d.t * T.bound) (Finset.mem_univ j)).trans h
  rw [val_eq, map_mul]
  apply (mul_le_mul_of_nonneg_left (r.growth p j) (j.val.nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right cj (Real.rpow_nonneg (Nat.cast_nonneg _) _)
end Native
end BSDSpec.Trace.Template
end CurveBSD
end
end
-- BSDSpec.Trace.Template.Table
section
open Filter
noncomputable section
namespace CurveBSD
open Filter Topology NumberField
open Function Set
open Matrix hiding mul_inv_rev
open Module
namespace BSDSpec.Trace.Template
open BSD BSD.P7
open scoped Abelian
variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]
section Lattice
variable {A I X : Type} [CommRing A] [Fintype I] [DecidableEq I]
structure Grid (v : X → I → A) where
  mat : Matrix I I A
  det : mat.det ≠ 0
  coord : X → I → A
  eq (x) : mat *ᵥ coord x = v x
  pivot : I → X
  col (i j) : mat i j = v (pivot j) i
namespace Grid
variable {v : X → I → A}
omit [DecidableEq I] in
private lemma left {J : Type} [Fintype J]
    (h : ∀ y, (∀ x, y ⬝ᵥ v x = 0) → y = 0)
    {M : Matrix I J A} {c : X → J → A} (e : ∀ x, M *ᵥ c x = v x) :
    Injective M.vecMulLinear := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  change y ᵥ* M = 0 at hy
  apply h y
  intro x
  rw [← e, dotProduct_mulVec, hy, zero_dotProduct]
variable [IsDomain A]
theorem exists_grid [IsPrincipalIdealRing A] [IsLocalRing A]
    (h : ∀ y, (∀ x, y ⬝ᵥ v x = 0) → y = 0) :
    Nonempty (Grid v) := by
  let S := Submodule.span A (range v)
  let f (x : X) : S := ⟨v x,Submodule.subset_span (mem_range_self x)⟩
  have hf : Submodule.span A (range f) = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← range_comp, Submodule.map_subtype_top]
    rfl
  have := Module.finitePresentation_of_finite A S
  obtain ⟨J,a,b,hb⟩ := exists_basis_of_span_of_flat f hf
  have : Finite J := Module.Finite.finite_basis b
  let := Fintype.ofFinite J
  let M : Matrix I J A := Matrix.of (fun i j => v (a j) i)
  let c (x) : J → A := b.repr (f x)
  have hc (x) : M *ᵥ c x = v x := by
    funext i
    have e := congrArg ((LinearMap.proj i).comp S.subtype) (b.sum_repr (f x))
    simp only [map_sum, map_smul, hb] at e
    change ∑ j, c x j * M i j = _ at e
    exact (dotProduct_comm _ _).trans e
  have lo := LinearMap.finrank_le_finrank_of_injective (left h hc)
  have hi := S.finrank_le
  rw [finrank_pi, finrank_pi] at lo
  rw [finrank_eq_card_basis b, finrank_pi] at hi
  let u : I ≃ J := Fintype.equivOfCardEq (lo.antisymm hi)
  let mat : Matrix I I A := Matrix.of (fun i j => M i (u j))
  let coord (x) := c x ∘ u
  have eq (x) : mat *ᵥ coord x = v x := by
    rw [← hc]
    funext i
    exact u.sum_comp (fun j => M i j * c x j)
  refine ⟨⟨mat, ?_, coord, eq, a ∘ u, fun _ _ => rfl⟩⟩
  intro he
  obtain ⟨y,hy,hy0⟩ := exists_vecMul_eq_zero_iff.mpr he
  exact hy ((injective_iff_map_eq_zero _).mp (left h eq) y hy0)
variable (b : Grid v)
lemma unique : Injective (b.mat.mulVec) := by
  intro y z eq
  by_contra h
  apply b.det
  exact exists_mulVec_eq_zero_iff.mp ⟨y-z, sub_ne_zero.mpr h, by rw [mulVec_sub, eq, sub_self]⟩
lemma coord_pivot (i) : b.coord (b.pivot i) = Pi.single i 1 := by
  apply b.unique
  rw [b.eq, mulVec_single, MulOpposite.op_one, one_smul]
  exact funext fun _ => (b.col _ _).symm
lemma continuous_coord [TopologicalSpace X] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [IsTopologicalRing A]
    (hv : Continuous v) : Continuous b.coord := by
  have h : Continuous (b.mat.mulVec) := continuous_const.matrix_mulVec continuous_id
  apply (h.isClosedEmbedding b.unique).isEmbedding.continuous_iff.mpr
  exact hv.congr fun x => (b.eq x).symm
end Grid
end Lattice
section Evaluation
omit [Places E]
variable (T : Template ℓ Γ E)
def eval (g : Γ) : Dual ℂ (translates T.c) :=
  (LinearMap.proj g).comp (translates T.c).subtype
lemma exists_eval_basis :
    ∃ (b : Basis (Fin T.rank) ℂ (Dual ℂ (translates T.c)))
      (z : Fin T.rank → Γ), ∀ j, T.eval (z j) = b j := by
  let := T.rank_finite
  have h : ⊤ ≤ Submodule.span ℂ (range T.eval) := by
    refine ge_of_eq (Submodule.span_eq_top_of_ne_zero ?_)
    intro f hf
    by_contra! he
    exact hf (Subtype.ext (funext fun g => he _ (mem_range_self g)))
  let b := Basis.ofSpan h
  let e := b.indexEquiv (Module.finBasis ℂ (translates T.c)).dualBasis
  choose z hz using fun j : Fin T.rank =>
    Basis.ofSpan_subset h (mem_range_self (f:=b) (e.symm j))
  exact ⟨b.reindex e,z,fun j => by erw [hz, Basis.reindex_apply] <;> rfl⟩
def eb := T.exists_eval_basis.choose
def point := T.exists_eval_basis.choose_spec.choose
lemma eb_eval (j) (f : translates T.c) : T.eb j f = f.1 (T.point j) :=
  DFunLike.congr_fun (T.exists_eval_basis.choose_spec.choose_spec j).symm _
def shift (h : Γ) : translates T.c :=
  ⟨fun g => T.c (h*g),Submodule.subset_span ⟨h,rfl⟩⟩
lemma dual_zero (L : Dual ℂ (translates T.c))
    (h : ∀ g, L (T.shift g) = 0) : L = 0 := by
  refine LinearMap.ext (fun f => ?_)
  rcases f with ⟨f,hf⟩
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨g,rfl⟩ := hf; exact h g
  | zero => change L 0 = 0; exact map_zero _
  | add f g hf hg ef eg =>
    change L (⟨f,hf⟩+⟨g,hg⟩) = 0
    rw [map_add, ef, eg]; exact zero_add _
  | smul c f hf ef =>
    change L (c • (⟨f,hf⟩: translates T.c)) = 0
    rw [map_smul, ef]
    exact smul_zero _
end Evaluation
namespace Native
variable {T : Template ℓ Γ E} {v : FPlace E} (d : Native T v)
def raw (h : Γ) (j) := d.c (h * T.point j)
def functionalRow (h : Γ) := (T.ιℓ d.t) • T.shift h
lemma func_eq (h k) : (d.functionalRow h).1 k = d.i (d.c (h*k)) :=
  (d.ic _).symm
lemma func_raw (h j) : T.eb j (d.functionalRow h) = d.i (d.raw h j) :=
  (T.eb_eval _ _).trans (d.func_eq ..)
lemma raw_grid : Nonempty (Grid d.raw) := by
  refine Grid.exists_grid (fun y hy => ?_)
  have e : ∑ j, d.i (y j) • T.eb j = 0 := by
    refine T.dual_zero _ (fun h => ?_)
    have he : (∑ j, d.i (y j) • T.eb j) (d.functionalRow h) = 0 := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, func_raw, smul_eq_mul]
      exact (RingHom.map_dotProduct _ _ _).symm.trans (by rw [hy, map_zero])
    rw [functionalRow, map_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left ((map_ne_zero _).mpr d.ne)
  exact funext fun j => d.inj
    ((Fintype.linearIndependent_iff.mp T.eb.linearIndependent _ e j).trans (map_zero _).symm)
def sink : Grid d.raw := Classical.choice d.raw_grid
def row := d.sink.coord
def col (g : Γ) (j) := d.c (g⁻¹ * d.sink.pivot j)
lemma row_pivot (j) : d.row (d.sink.pivot j) = Pi.single j 1 :=
  d.sink.coord_pivot j
lemma col_point (k j) : d.sink.mat k j = d.col (T.point k)⁻¹ j := by
  rw [Grid.col, raw, col, inv_inv, d.central]
lemma pairing (g h) : d.row h ⬝ᵥ d.col g = d.c (g⁻¹*h) := by
  have e (L : Dual ℂ (translates T.c)) :
      ∑ j, d.i (d.row h j) * L (d.functionalRow (d.sink.pivot j)) =
        L (d.functionalRow h) := by
    have e : ∑ j, d.i (d.row h j) • (Dual.eval ℂ _ (d.functionalRow (d.sink.pivot j))) =
        Dual.eval ℂ _ (d.functionalRow h) := by
      apply T.eb.ext
      intro k
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Dual.eval_apply, func_raw, smul_eq_mul]
      simp only [← d.sink.col k]
      have ek := congrFun (d.sink.eq h) k
      rw [← ek, mulVec, dotProduct_comm, RingHom.map_dotProduct]
      rfl
    have := DFunLike.congr_fun e L
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Dual.eval_apply, smul_eq_mul] using this
  specialize e (T.eval g⁻¹)
  apply d.inj
  rw [d.central _ h, ← d.func_eq, RingHom.map_dotProduct]
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro j _
  change d.i _ * d.i (d.col g j) = _ * (d.functionalRow _).1 _
  rw [func_eq, col, d.central g⁻¹]
lemma continuous_row [IsTopologicalGroup Γ] : Continuous d.row :=
  d.sink.continuous_coord (continuous_pi fun _ =>
    d.cont.comp (continuous_id.mul continuous_const))
lemma col_separates (y) (h : ∀ g, d.col g ⬝ᵥ y = 0) : y = 0 := by
  apply d.sink.unique
  rw [mulVec_zero]
  funext k
  exact (congrArg (· ⬝ᵥ y) (funext (d.col_point k))).trans (h _)
lemma col_pick (g) : ∃ y, y ⬝ᵥ d.col g = 1 := by
  obtain ⟨h,u,e⟩ := d.unit
  refine ⟨(u⁻¹.val : (LocalInt v.Completion)) • d.row (g*h), ?_⟩
  rw [smul_dotProduct, pairing, inv_mul_cancel_left, smul_eq_mul, ← e]
  exact u.inv_val
lemma row_unique {y z} (h : ∀ g, y ⬝ᵥ d.col g = z ⬝ᵥ d.col g) : y = z := by
  apply sub_eq_zero.mp (d.col_separates _ _)
  intro g
  rw [dotProduct_comm, sub_dotProduct, h, sub_self]
lemma row_mul (g h) :
    d.row (g*h) = ∑ j, d.row h j • d.row (g * d.sink.pivot j) := by
  apply d.row_unique
  intro x
  rw [pairing, ← mul_assoc]
  have t : x⁻¹*g = (g⁻¹*x)⁻¹ := by simp
  rw [t, sum_dotProduct]
  simp only [smul_dotProduct, pairing, ← mul_assoc, t]
  exact (d.pairing _ _).symm
lemma row_mul' (g h) :
    d.row (g*h) = ∑ j, d.row g j • d.row (d.sink.pivot j * h) := by
  apply d.row_unique
  intro x
  have e (y) : d.row (y*h) ⬝ᵥ d.col x = d.c ((x*h⁻¹)⁻¹*y) := by
    rw [pairing, ← mul_assoc, d.central, ← mul_assoc, mul_inv_rev, inv_inv]
  rw [e, ← d.pairing, sum_dotProduct]
  simp only [smul_dotProduct, e]
  rfl
end Native
end BSDSpec.Trace.Template
end CurveBSD
end
end
-- BSDSpec.Trace.Template.Native.Augment
section
open Filter
noncomputable section
namespace CurveBSD
open Filter Topology NumberField
open Function Set
open Matrix Module
namespace BSDSpec.Trace.Template
open BSD BSD.P7
open scoped Abelian
variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]
namespace Native
variable {T : Template ℓ Γ E} {v : FPlace E} (d : Native T v)
include d in
lemma independent_powers :
    LinearIndependent ℂ (fun j : ℕ => (translates T.c).mkQ (T.χ^j)) := by
  obtain ⟨r⟩ := d.runs
  obtain ⟨p,hp⟩ : ∃ p : Nat.Primes, p ∉ r.bad := Infinite.exists_notMem_finset _
  let g := r.π (ratPlace p).arithFrob
  let F := LinearMap.funLeft ℂ ℂ (g * ·)
  let S := translates T.c
  have hF : S ≤ S.comap F := by
    rw [show S = Submodule.span _ _ from rfl, Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨x*g, funext fun y => congrArg T.c (mul_assoc _ _ _)⟩
  apply Module.End.eigenvectors_linearIndependent' (S.mapQ S F hF) (fun j : ℕ => (p.val:ℂ)^j)
  · intro i j e
    dsimp only at e
    have : p.val^i = p.val^j := by exact_mod_cast e
    exact (pow_right_strictMono₀ p.property.one_lt).injective this
  · intro j
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change S.mkQ (F (T.χ^j)) = _
      rw [← S.mkQ.map_smul]
      congr 1
      funext x
      change T.χ (g*x)^j = (p.val:ℂ)^j * T.χ x ^ j
      rw [← d.iχ, map_mul, d.cyclo r p hp, map_mul, map_natCast, d.iχ, mul_pow]
    · exact fun h => T.excludes _ (Submodule.Quotient.mk_eq_zero _ |>.mp h)
variable (u : ℕ)
def aug (g : Γ) (j : Fin u) := d.χ g⁻¹ ^ j.val
def full (g : Γ) := Fin.append (d.col g) (d.aug u g)
lemma col_shift (j) : (fun g => d.i (d.col g⁻¹ j)) ∈ translates T.c := by
  let h := d.functionalRow (d.sink.pivot j)
  have e : h.1 = fun g => d.i (d.col g⁻¹ j) := by
    funext g
    rw [col, inv_inv, d.central _ (d.sink.pivot j)]
    exact d.func_eq _ _
  exact e ▸ h.property
lemma full_separates {x : Fin T.rank → (LocalInt v.Completion)} {y : Fin u → (LocalInt v.Completion)}
    (h : ∀ g, d.col g ⬝ᵥ x + y ⬝ᵥ d.aug u g = 0) : x = 0 ∧ y = 0 := by
  let S := translates T.c
  have mem : ∑ j, d.i (y j) • T.χ ^ j.val ∈ S := by
    have a : -(∑ j, d.i (x j) • (fun g => d.i (d.col g⁻¹ j))) ∈ S :=
      S.neg_mem (S.sum_mem (fun j _ => S.smul_mem _ (d.col_shift j)))
    refine Eq.mp (congrArg (· ∈ S) ?_) a
    funext g
    rw [Pi.neg_apply, neg_eq_iff_add_eq_zero]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, ← d.iχ,
      ← map_pow d.i, ← map_mul, ← map_sum, ← map_add]
    rw [← map_zero d.i]
    specialize h g⁻¹
    rw [dotProduct_comm (d.col _)] at h
    simpa only [dotProduct, aug, inv_inv] using congrArg d.i h
  have hy : y = 0 := by
    have q : S.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero S).mpr mem
    simp only [map_sum, map_smul] at q
    have q0 := Fintype.linearIndependent_iff.mp
      (d.independent_powers.comp (Fin.val (n:=u)) Fin.val_injective) (fun j => d.i (y j)) q
    exact funext fun j => d.inj ((q0 j).trans (map_zero _).symm)
  refine ⟨d.col_separates _ (fun g => ?_), hy⟩
  simpa only [hy, zero_dotProduct, add_zero] using h g
lemma full_grid : Nonempty (Grid (d.full u)) := by
  apply Grid.exists_grid
  intro y h
  obtain ⟨l,r⟩ := d.full_separates u (x:= y ∘ Fin.castAdd u) (y:= y ∘ Fin.natAdd T.rank)
    (by
      intro g
      rw [dotProduct_comm (d.col _)]
      specialize h g
      rw [dotProduct, Fin.sum_univ_add] at h
      simp only [full, Fin.append_left, Fin.append_right] at h
      exact h)
  exact funext (Fin.addCases (fun j => congrFun l j) (fun j => congrFun r j))
def source := Classical.choice (d.full_grid u)
theorem exists_decoder :
    ∃ k : ℕ, ∃ D : Matrix (Fin (T.rank+u)) (Fin (T.rank+u)) (LocalInt v.Completion), ∀ g,
      D *ᵥ d.full u g = (v.base^k) • (d.source u).coord g := by
  let M := (d.source u).mat
  have hd : 0 < ‖M.det‖ := norm_pos_iff.mpr (d.source u).det
  obtain ⟨k,hk⟩ := (v.root_decay.eventually (gt_mem_nhds hd)).exists
  obtain ⟨a,e⟩ : M.det ∣ v.base ^ k := LocalInt.dvd_iff.mpr hk.le
  refine ⟨k,a • M.adjugate, fun g => ?_⟩
  rw [← (d.source u).eq, smul_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    smul_smul, e, mul_comm a]
def loss := (d.exists_decoder u).choose
def decoder := (d.exists_decoder u).choose_spec.choose
lemma decode (g) :
    d.decoder u *ᵥ d.full u g = (v.base ^ d.loss u) • (d.source u).coord g :=
  (d.exists_decoder u).choose_spec.choose_spec g
lemma coord_low {g h}
    (e : (v.locWord (d.loss u + 1)) ∘ d.full u g =
      (v.locWord (d.loss u + 1)) ∘ d.full u h)
    (j) :
    v.base ∣ (d.source u).coord g j - (d.source u).coord h j := by
  have ed :
      v.locWord (d.loss u + 1) ((d.decoder u *ᵥ d.full u g) j) =
      v.locWord (d.loss u + 1) ((d.decoder u *ᵥ d.full u h) j) := by
    rw [RingHom.map_mulVec, RingHom.map_mulVec, e]
  rwa [decode, decode, v.locWord_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_sub, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ v.base_ne)] at ed
variable (b : ℕ)
def D :
    ((Fin T.rank → (v.rad.W b)) × (Fin u → (v.rad.W b))) →ₗ[(v.rad.W b)] (Fin (T.rank+u) → (v.rad.W b)) :=
  ((d.decoder u).map (v.locWord b)).mulVecLin.comp (σ₁₂ := RingHom.id (v.rad.W b)) {
    toFun := fun x => Fin.append x.1 x.2
    map_add' := by
      intro x y
      ext i; cases i using Fin.addCases <;> simp
    map_smul' := by
      intro x y
      ext i; cases i using Fin.addCases <;> simp
  }
lemma D_aug (g) :
    d.D u b (v.locWord b ∘ d.col g, v.locWord b ∘ d.aug u g) =
      (v.rad.t b ^ d.loss u) • (v.locWord b ∘ (d.source u).coord g) := by
  have e : Fin.append (v.locWord b ∘ d.col g) (v.locWord b ∘ d.aug u g) =
      v.locWord b ∘ d.full u g := by
    ext i
    cases i using Fin.addCases <;> simp [full]
  change ((d.decoder u).map _ *ᵥ Fin.append _ _) = _
  rw [e]
  ext j
  rw [← RingHom.map_mulVec, decode, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, map_pow, v.locWord_base]
  rfl
lemma D_surj (i) :
    ∃ x, d.D u b x = Pi.single i (v.rad.t b ^ d.loss u) := by
  refine ⟨_,(d.D_aug u b ((d.source u).pivot i)).trans ?_⟩
  rw [Grid.coord_pivot]
  ext j
  by_cases h : j=i
  · subst j; simp
  · simp [h]
end Native
end BSDSpec.Trace.Template
end CurveBSD
end
end
