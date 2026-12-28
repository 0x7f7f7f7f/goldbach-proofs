import Mathlib

open Polynomial Module
open scoped DirectSum
namespace Orbit81
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

abbrev Block (F : Type) [Field F] (n : ℕ) :=
  F[X] ⧸ Ideal.span ({X ^ n} : Set F[X])

theorem decomp (φ : Module.End F V) (h : IsNilpotent φ) :
    ∃ (d : ℕ) (k : Fin d → ℕ), Nonempty (AEval' φ ≃ₗ[F[X]] ∀ i, Block F (k i)) := by
  obtain ⟨n, hn⟩ := h
  have ht : Module.IsTorsion' (AEval' φ) (Submonoid.powers (X : F[X])) := by
    intro m
    obtain ⟨v, rfl⟩ := (AEval'.of φ).surjective m
    refine ⟨⟨X ^ n, n, rfl⟩, ?_⟩
    change (X ^ n : F[X]) • AEval'.of φ v = 0
    rw [AEval'.X_pow_smul_of, hn, zero_smul, map_zero]
  obtain ⟨d,k,⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition (irreducible_X (R := F)) ht
  exact ⟨d,k,⟨e.trans (DirectSum.linearEquivFunOnFintype _ _ _)⟩⟩

abbrev Shape (a : ℕ) := Σ d : Fin (a+1), Fin d.val → Fin (a+1)
abbrev Model (F : Type) [Field F] {a : ℕ} (s : Shape a) :=
  ∀ i : Fin s.1.val, Block F (s.2 i).val

set_option maxHeartbeats 1600000 in
theorem classify (φ : Module.End F V) (h : IsNilpotent φ) :
    ∃ s : Shape (finrank F V), Nonempty (AEval' φ ≃ₗ[F[X]] Model F s) := by
  classical
  obtain ⟨d,k,⟨e⟩⟩ := decomp φ h
  let I := {i : Fin d // k i ≠ 0}
  let : ∀ i : Fin d, Module.Finite F (Block F (k i)) :=
    fun i => (monic_X.pow (k i)).finite_quotient
  have dim (i : Fin d) : finrank F (Block F (k i)) = k i := by
    unfold Block
    rw [finrank_quotient_span_eq_natDegree, natDegree_X_pow]
  let p : (∀ i, Block F (k i)) →ₗ[F[X]] (∀ i : I, Block F (k i.val)) :=
    { toFun := fun x i => x i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hp : Function.Bijective p := by
    constructor
    · intro x y he
      funext i
      by_cases hi : k i = 0
      · have : Subsingleton (Block F (k i)) := Module.finrank_zero_iff.mp ((dim i).trans hi)
        exact Subsingleton.elim _ _
      exact congrFun he (⟨i,hi⟩ : I)
    · intro y
      refine ⟨fun i => if hi : k i ≠ 0 then y ⟨i,hi⟩ else 0, ?_⟩
      funext i
      exact dite_eq_left i.property
  let b := Fintype.equivFin I
  let l := fun i => k (b.symm i).val
  let u := (e.trans (LinearEquiv.ofBijective p hp)).trans
    (LinearEquiv.piCongrLeft' F[X] (fun i : I => Block F (k i.val)) b)
  have hs : finrank F V = ∑ i, l i := by
    have hd := ((AEval'.of φ).trans (u.restrictScalars F)).finrank_eq
    rw [hd, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => dim _
  have hc : Fintype.card I ≤ finrank F V := by
    rw [hs]
    calc
      _ = ∑ _ : Fin (Fintype.card I), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr (b.symm i).property
  have hl (i) : l i ≤ finrank F V := by
    rw [hs]
    exact Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨⟨⟨_, Nat.lt_succ_of_le hc⟩, fun i => ⟨l i, Nat.lt_succ_of_le (hl i)⟩⟩, ⟨u⟩⟩

abbrev Mat (F : Type) (a : ℕ) := Matrix (Fin a) (Fin a) F

set_option maxHeartbeats 1600000 in
theorem representatives (F : Type) [Field F] (a : ℕ) :
    ∃ T : Finset (Mat F a), (∀ Y ∈ T, IsNilpotent Y) ∧
      ∀ X : Mat F a, IsNilpotent X → ∃ Y ∈ T, ∃ g : (Mat F a)ˣ,
        (g : Mat F a) * Y * ↑g⁻¹ = X := by
  classical
  let L : Mat F a ≃ₐ[F] Module.End F (Fin a → F) := Matrix.toLinAlgEquiv'
  let N := {x : Mat F a // IsNilpotent x}
  have H (x : N) := classify (L x.val) (x.property.map L)
  let s := fun x : N => (H x).choose
  let e := fun x : N => Classical.choice (H x).choose_spec
  let r : Set.range s → N := fun i => i.property.choose
  refine ⟨Finset.univ.image (fun i => (r i).val), ?_, ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact (r i).property
  intro x hx
  let z : N := ⟨x,hx⟩
  let i : Set.range s := ⟨s z,z,rfl⟩
  let y := r i
  refine ⟨y.val, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
  have eq : s y = s z := i.property.choose_spec
  have iso : Nonempty (AEval' (L y.val) ≃ₗ[F[X]] Model F (s z)) := by
    rw [← eq]
    exact ⟨e y⟩
  obtain ⟨u⟩ := iso
  let t := u.trans (e z).symm
  let B := ((AEval'.of (L y.val)).trans (t.restrictScalars F)).trans (AEval'.of (L x)).symm
  let g : (Mat F a)ˣ := ⟨L.symm B.toLinearMap, L.symm B.symm.toLinearMap,
    by rw [← map_mul, show B.toLinearMap * B.symm.toLinearMap = 1 by apply LinearMap.ext; intro v; exact B.apply_symm_apply v, map_one],
    by rw [← map_mul, show B.symm.toLinearMap * B.toLinearMap = 1 by apply LinearMap.ext; intro v; exact B.symm_apply_apply v, map_one]⟩
  refine ⟨g, ?_⟩
  have comm : (g : Mat F a) * y.val = x * g := by
    apply L.injective
    rw [map_mul, map_mul, show L (g : Mat F a) = B.toLinearMap from L.apply_symm_apply _]
    apply LinearMap.ext
    intro v
    change (AEval'.of (L x)).symm (t (AEval'.of (L y.val) (L y.val v))) =
      L x ((AEval'.of (L x)).symm (t (AEval'.of (L y.val) v)))
    rw [← AEval'.X_smul_of, map_smul, AEval'.of_symm_X_smul]
  rw [comm, mul_assoc, Units.mul_inv, mul_one]

theorem residues {K : Type} [NontriviallyNormedField K] [ProperSpace K]
    (a : ℕ) (ha : 0 < a) (w : Kˣ)
    (hw : ∀ u : Kˣ, ∃ z : ℤ, ∃ v : Kˣ, ‖(v : K)‖ = 1 ∧ u = w ^ z * v) :
    ∃ R : Set Kˣ, IsCompact R ∧
      (∀ u : Kˣ, ∃ v : Kˣ, ∃ r ∈ R, u = v ^ a * r) ∧
      (∀ r ∈ R, ∃ i : Fin a, ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ r = w ^ i.val * u) := by
  let S := {u : Kˣ | ‖(u : K)‖ = 1}
  have hs : IsCompact S := by
    apply Units.isEmbedding_val₀.isCompact_iff.mpr
    have eq : Units.val '' S = Metric.sphere (0 : K) 1 := by
      ext x
      simp only [Metric.mem_sphere, dist_zero_right]
      constructor
      · rintro ⟨u,h,rfl⟩
        exact h
      intro h
      exact ⟨Units.mk0 x (norm_ne_zero_iff.mp (by rw [h]; norm_num)), h, rfl⟩
    rw [eq]
    exact isCompact_sphere _ _
  let f := fun (i : Fin a) (u : Kˣ) => w ^ i.val * u
  refine ⟨⋃ i, f i '' S, isCompact_iUnion fun i => hs.image (continuous_const.mul continuous_id), ?_, ?_⟩
  · intro u
    obtain ⟨z,v,hv,rfl⟩ := hw u
    have ha' : (0 : ℤ) < a := by omega
    have h₁ := Int.emod_nonneg z ha'.ne'
    have h₂ := Int.emod_lt_of_pos z ha'
    let i : Fin a := ⟨(z % a).toNat, by omega⟩
    refine ⟨w ^ (z / (a : ℤ)), f i v, Set.mem_iUnion.mpr ⟨i,v,hv,rfl⟩, ?_⟩
    change w ^ z * v = _ * (w ^ i.val * v)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_natCast w i.val, ← zpow_add]
    have hi : (i.val : ℤ) = z % a := Int.toNat_of_nonneg h₁
    rw [hi, mul_comm (z / (a : ℤ)), add_comm, Int.emod_add_mul_ediv]
  · intro r hr
    obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hr
    exact ⟨i,u,hu,rfl⟩

open Matrix.GeneralLinearGroup

def diagUnit {K : Type} [Field K] {a : ℕ} (i : Fin a) (r : Kˣ) : (Mat K a)ˣ := by
  refine ⟨Matrix.diagonal fun j => if j = i then r.val else 1,
    Matrix.diagonal fun j => if j = i then r⁻¹.val else 1, ?_, ?_⟩
  <;> rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  <;> congr 1 <;> funext j <;> split_ifs <;> simp

def act {K : Type} [Field K] {a : ℕ} (g : (Mat K a)ˣ) (x : Mat K a) :=
  (g : Mat K a) * x * ↑g⁻¹

theorem act_mul {K : Type} [Field K] {a : ℕ} (g h : (Mat K a)ˣ) (x : Mat K a) :
    act (g*h) x = act g (act h x) := by simp [act, mul_assoc]

set_option maxHeartbeats 1600000 in
theorem compactReps {K : Type} [NontriviallyNormedField K] {a : ℕ} (i : Fin a)
    {E : Type} [TopologicalSpace E] (j : Mat K a → E) (hj : Continuous j)
    (R : Set Kˣ) (hr : IsCompact R) (cover : ∀ u : Kˣ, ∃ v : Kˣ, ∃ r ∈ R, u = v ^ a * r) :
    ∃ C : Set E, IsCompact C ∧ ∀ x : Mat K a, IsNilpotent x →
      ∃ y : Mat K a, j y ∈ C ∧ ∃ g : (Mat K a)ˣ, det g = 1 ∧ x = act g y := by
  classical
  obtain ⟨T,_,ht⟩ := representatives K a
  let f := fun y r => j (act (diagUnit i r) y)
  have hc (y) : Continuous (f y) := by
    have hd : Continuous (fun r : Kˣ => (diagUnit i r).val) := by
      apply Continuous.matrix_diagonal
      apply continuous_pi
      intro k
      by_cases h : k = i
      · simpa [h] using (Units.continuous_val : Continuous (fun r : Kˣ => r.val))
      · simp [h, continuous_const]
    exact hj.comp ((hd.mul continuous_const).mul (hd.comp continuous_inv))
  refine ⟨⋃ y ∈ T, f y '' R, T.finite_toSet.isCompact_biUnion (fun y _ => hr.image (hc y)), ?_⟩
  intro x hx
  obtain ⟨y,hy,g,rfl⟩ := ht x hx
  obtain ⟨v,r,hr',eq⟩ := cover (det g)
  let d := diagUnit i r
  have hd : det d = r := by simp [d, diagUnit, det]
  let c := scalar (Fin a) v
  refine ⟨act d y, Set.mem_iUnion₂.mpr ⟨y,hy,r,hr',rfl⟩, g * c⁻¹ * d⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, map_inv, hd, eq, show det c = v ^ a by simp [c, det_scalar]]
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  · rw [← act_mul, inv_mul_cancel_right, act_mul]
    have he : act c⁻¹ y = y := by
      unfold act
      rw [show c⁻¹ = scalar (Fin a) v⁻¹ from (map_inv _ _).symm, coe_scalar,
        Matrix.scalar_comm _ (Commute.all _), mul_assoc, ← coe_scalar, Units.mul_inv, mul_one]
    rw [he]
    rfl

open MeasureTheory Filter Topology

theorem lc {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (h : ∀ x, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = f x) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U,ho,hx,he⟩ := h x
  exact (continuousAt_const (y := f x)).congr (Filter.eventuallyEq_of_mem (ho.mem_nhds hx)
    (fun y hy => (he y hy).symm))

theorem small {K E : Type} [NontriviallyNormedField K] [ProperSpace K] [IsUltrametricDist K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    (x : E) (U : Set E) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ B : Set E, IsOpen B ∧ IsCompact B ∧ x ∈ B ∧ B ⊆ U := by
  let e := (Module.finBasis K E).equivFun.toContinuousLinearEquiv.toHomeomorph
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((ho.preimage e.symm.continuous).mem_nhds
    (show e x ∈ e.symm ⁻¹' U by simpa using hx))
  refine ⟨e ⁻¹' Metric.closedBall (e x) (r/2),
    (IsUltrametricDist.isOpen_closedBall _ (by positivity)).preimage e.continuous,
    e.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _),
    Metric.mem_closedBall_self (by positivity), ?_⟩
  intro y hy
  have h := hs (Metric.closedBall_subset_ball (by linarith : r/2 < r) hy)
  change e.symm (e y) ∈ U at h
  simpa using h

theorem estimate {A E : Type} [TopologicalSpace A] [T2Space A] [MeasurableSpace A]
    [BorelSpace A] [TopologicalSpace E] (j : A → E) (hj : Continuous j)
    (N O : Set A) (hno : O ⊆ N)
    (hemb : IsClosedEmbedding (fun x : N => j x.val))
    (μ : Measure A) (hμ : μ Oᶜ = 0) (hfin : ∀ K : Set A, IsCompact K → μ K < ⊤)
    (w : A → ℂ) (hw : ContinuousOn w O) (hn : ∀ x, ‖w x‖ = 1)
    (K : Set E) (hk : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : E → ℂ) (r : ℝ), Continuous f → 0 ≤ r →
      tsupport f ⊆ K → (∀ y, ‖f y‖ ≤ r) →
      Integrable (fun x => f (j x) * w x) μ ∧ ‖∫ x, f (j x) * w x ∂μ‖ ≤ B * r := by
  let S := (Subtype.val : N → A) '' ((fun x : N => j x.val) ⁻¹' K)
  have hs : IsCompact S := (hemb.isCompact_preimage hk).image continuous_subtype_val
  refine ⟨μ.real S, by positivity, ?_⟩
  intro f r hf hr hK hb
  have ha : ∀ᵐ x ∂μ, x ∈ O := ae_iff.mpr hμ
  have hm : AEMeasurable w μ := by
    have hh := hw.aemeasurable₀ (μ := μ) (by simpa using (NullMeasurableSet.of_null hμ).compl)
    rw [Measure.restrict_eq_self_of_ae_mem ha] at hh
    exact hh
  have hi : Integrable (S.indicator (fun _ => r)) μ :=
    (integrableOn_const (hfin S hs).ne).integrable_indicator hs.measurableSet
  have hle : ∀ᵐ x ∂μ, ‖f (j x) * w x‖ ≤ S.indicator (fun _ => r) x := by
    filter_upwards [ha] with x hx
    rw [norm_mul, hn, mul_one]
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
      exact hb _
    rw [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport (f := f)
      (show j x ∉ tsupport f from fun hp => h ⟨⟨x,hno hx⟩,hK hp,rfl⟩), norm_zero]
  refine ⟨hi.mono' (((hf.comp hj).aemeasurable.mul hm).aestronglyMeasurable) hle, ?_⟩
  simpa only [integral_indicator_const _ hs.measurableSet, smul_eq_mul] using
    norm_integral_le_of_norm_le hi hle

theorem witness {K A E : Type} [NontriviallyNormedField K] [ProperSpace K] [IsUltrametricDist K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (j : A → E) (hj : Continuous j) (N O : Set A) (hno : O ⊆ N)
    (hemb : IsClosedEmbedding (fun x : N => j x.val))
    (μ : Measure A) (hμ : μ Oᶜ = 0) (hfin : ∀ K : Set A, IsCompact K → μ K < ⊤)
    (hpos : ∀ U : Set A, IsOpen U → (U ∩ O).Nonempty → 0 < μ U)
    (w : A → ℂ) (x : A) (hx : x ∈ O) (hn : w x ≠ 0)
    (hl : ∀ᶠ y in 𝓝[O] x, w y = w x) :
    ∃ B : Set E, IsOpen B ∧ IsCompact B ∧
      (∫ y, B.indicator (fun _ => (1 : ℂ)) (j y) * w y ∂μ) ≠ 0 := by
  obtain ⟨U,hu,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hl
  let z : N := ⟨x,hno hx⟩
  have hv : (Subtype.val : N → A) ⁻¹' U ∈ 𝓝 z :=
    continuous_subtype_val.continuousAt hu
  rw [hemb.isInducing.nhds_eq_comap] at hv
  obtain ⟨V,hv,hsub⟩ := Filter.mem_comap.mp hv
  obtain ⟨G,hg,hgo,hxg⟩ := mem_nhds_iff.mp hv
  obtain ⟨B,ho,hc,hb,hsb⟩ := small (K := K) (j x) G hgo hxg
  refine ⟨B,ho,hc,?_⟩
  let S := j ⁻¹' B
  have ha : ∀ᵐ y ∂μ, y ∈ O := ae_iff.mpr hμ
  have he : (fun y => B.indicator (fun _ => (1 : ℂ)) (j y) * w y) =ᵐ[μ]
      S.indicator (fun _ => w x) := by
    filter_upwards [ha] with y hy
    by_cases h : j y ∈ B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ S from h), one_mul]
      exact hs ⟨hsub (show (⟨y,hno hy⟩ : N) ∈ _ from hg (hsb h)), hy⟩
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ S from h), zero_mul]
  have hp : 0 < μ S := hpos S (ho.preimage hj) ⟨x,hb,hx⟩
  have hf : μ S < ⊤ := by
    apply lt_of_le_of_lt _ (hfin _ ((hemb.isCompact_preimage hc).image continuous_subtype_val))
    apply measure_mono_ae
    filter_upwards [ha] with y hy h
    exact ⟨⟨y,hno hy⟩,h,rfl⟩
  rw [integral_congr_ae he, integral_indicator_const _ (ho.preimage hj).measurableSet]
  exact smul_ne_zero (ENNReal.toReal_pos hp.ne' hf.ne).ne' hn

theorem nilJ (K : Type) [Field K] (a : ℕ) :
    IsNilpotent (show Mat K a from fun i j => if j.val = i.val + 1 then 1 else 0) := by
  let J : Mat K a := fun i j => if j.val = i.val + 1 then 1 else 0
  have ht : J.IsUpperTriangular := by
    intro i j h
    exact ite_eq_right (by change j < i at h; omega)
  have h := Matrix.aeval_self_charpoly J
  rw [Matrix.charpoly_of_isUpperTriangular J ht] at h
  have hd (i) : J i i = 0 := ite_eq_right (by omega)
  exact ⟨a, by simpa [hd] using h⟩

theorem nilAct {K : Type} [Field K] {a : ℕ} (g : (Mat K a)ˣ) (y : Mat K a)
    (h : IsNilpotent y) : IsNilpotent (act g y) := by
  obtain ⟨n,hn⟩ := h
  have hp (m : ℕ) : (act g y)^m = act g (y^m) := by
    induction m with
    | zero => simp [act]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp [act, mul_assoc]
  exact ⟨n, by rw [hp, hn]; simp [act]⟩
end Orbit81

open Orbit81 MeasureTheory Filter Topology

set_option maxHeartbeats 4000000 in
theorem Conjectures.EdgePublic.HcUnitCharacterOrbitDistributions : (by
  classical
  exact (∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      [MeasurableSpace F] [BorelSpace F]
      (p a : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    let J : M := fun i j => if j.val = i.val + 1 then 1 else 0
    let Ad := fun (g : Mˣ) (X : M) => (g : M) * X * ((g⁻¹ : Mˣ) : M)
    let O := Set.range (fun g : Mˣ => Ad g J)
    let Q := Fˣ ⧸ (powMonoidHom (α := Fˣ) a).range
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace F E]
      (j : M →L[F] E) (A : Mˣ → E ≃L[F] E)
      (δ : M → Q) (μ : MeasureTheory.Measure M) (ϖ : Fˣ),
      Function.Surjective j → j.ker = Submodule.span F ({(1 : M)} : Set M) →
      Topology.IsClosedEmbedding (fun X : {X : M // IsNilpotent X} => j X.val) →
      (∀ (g : Mˣ) (X : M), A g (j X) = j (Ad g X)) →
      ContinuousOn δ O →
      (∀ g : Mˣ, δ (Ad g J) = QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) →
      μ Oᶜ = 0 →
      (∀ K : Set M, IsCompact K → μ K < ⊤) →
      (∀ U : Set M, IsOpen U → (U ∩ O).Nonempty → 0 < μ U) →
      (∀ g : Mˣ, MeasureTheory.Measure.map (Ad g) μ = μ) →
      ‖(ϖ : F)‖ < 1 →
      (∀ u : Fˣ, ∃ z : ℤ, ∃ v : Fˣ, ‖(v : F)‖ = 1 ∧ u = ϖ ^ z * v) →
    let D := Submodule.span ℂ
      {f : E → ℂ | (∀ x, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = f x) ∧
        IsCompact (tsupport f)}
    ∃ T : Finset M, ∃ R : Set Fˣ, ∃ C : Set E,
      (∀ Y ∈ T, IsNilpotent Y) ∧
      (∀ X : M, IsNilpotent X → ∃ Y ∈ T, ∃ g : Mˣ, Ad g Y = X) ∧
      IsCompact R ∧
      (∀ u : Fˣ, ∃ v : Fˣ, ∃ r ∈ R, u = v ^ a * r) ∧
      (∀ r ∈ R, ∃ i : Fin a, ∃ u : Fˣ, ‖(u : F)‖ = 1 ∧ r = ϖ ^ i.val * u) ∧
      IsCompact C ∧
      (∀ X : M, IsNilpotent X → ∃ Y ∈ C, ∃ g : Mˣ,
        Matrix.GeneralLinearGroup.det g = 1 ∧ j X = A g Y) ∧
      ∀ χ : Q →* ℂˣ,
        (∀ q, ∃ U : Set Q, IsOpen U ∧ q ∈ U ∧ ∀ r ∈ U, χ r = χ q) →
        (∀ q, ‖(χ q : ℂ)‖ = 1) →
        ∃ W : D →ₗ[ℂ] ℂ,
          (∀ f : D,
            MeasureTheory.Integrable
              (fun X : M => f.val (j X) * (χ (δ X) : ℂ)) μ ∧
            W f = MeasureTheory.integral μ
              (fun X : M => f.val (j X) * (χ (δ X) : ℂ))) ∧
          (∀ K : Set E, IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
            ∀ (f : D) (r : ℝ), 0 ≤ r → tsupport f.val ⊆ K →
              (∀ y, ‖f.val y‖ ≤ r) → ‖W f‖ ≤ B * r) ∧
          (∃ B : Set E, IsOpen B ∧ IsCompact B ∧
            ∃ f : D, (∀ y ∈ B, f.val y = 1) ∧
              (∀ y, y ∉ B → f.val y = 0) ∧ W f ≠ 0) ∧
          (∀ (g : Mˣ) (f h : D), Matrix.GeneralLinearGroup.det g = 1 →
            (∀ y, h.val y = f.val (A (g⁻¹) y)) → W h = W f) ∧
          (∀ f : D, (∀ X : M, IsNilpotent X → f.val (j X) = 0) → W f = 0))) := by
  classical
  intro F _ _ _ _ _ p a _ _ ha _ M J Ad O Q E _ _ j A δ μ w hj _ he hA hδ hd hμ hf hp hi _ hw D
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hJ : IsNilpotent J := nilJ F a
  let N : Set M := {x | IsNilpotent x}
  have hno : O ⊆ N := by
    rintro _ ⟨g,rfl⟩
    exact nilAct g J hJ
  obtain ⟨T,ht,ht'⟩ := representatives F a
  obtain ⟨R,hr,hr',hr''⟩ := residues a (by omega) w hw
  obtain ⟨C,hc,hc'⟩ := compactReps (⟨0,by omega⟩ : Fin a) j j.continuous R hr hr'
  refine ⟨T,R,C,ht,ht',hr,hr',hr'',hc,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,g,hg,eq⟩ := hc' x hx
    exact ⟨j y,hy,g,hg,(congrArg j eq).trans (hA g y).symm⟩
  intro χ hl hn
  let weight := fun x => (χ (δ x) : ℂ)
  have hcont : ContinuousOn weight O := by
    have hh : Continuous (fun q => (χ q : ℂ)) := by
      apply lc
      intro q
      obtain ⟨U,hu,hq,h⟩ := hl q
      exact ⟨U,hu,hq,fun r hr => congrArg Units.val (h r hr)⟩
    exact hh.comp_continuousOn hδ
  have est := estimate j j.continuous N O hno he μ hμ hf weight hcont (fun x => hn (δ x))
  have reg (f : D) : Continuous f.val ∧ HasCompactSupport f.val := by
    refine Submodule.span_induction (p := fun g _ => Continuous g ∧ HasCompactSupport g)
      ?_ ?_ ?_ ?_ f.property
    · intro g hg
      exact ⟨lc hg.1,hg.2⟩
    · exact ⟨continuous_const,HasCompactSupport.zero⟩
    · intro x y _ _ hx hy
      exact ⟨hx.1.add hy.1,hx.2.add hy.2⟩
    · intro c x _ hx
      exact ⟨continuous_const.smul hx.1, HasCompactSupport.smul_left (f := fun _ => c) hx.2⟩
  let I := fun (f : D) (x : M) => f.val (j x) * weight x
  have int (f : D) : Integrable (I f) μ := by
    obtain ⟨h,k⟩ := reg f
    obtain ⟨r,hr⟩ := k.exists_bound_of_continuous h
    obtain ⟨_,_,H⟩ := est _ k
    exact (H f.val r h ((norm_nonneg _).trans (hr 0)) (Set.Subset.rfl) hr).1
  let W : D →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, I f x ∂μ
      map_add' := by
        intro f g
        change (∫ x, (f.val (j x) + g.val (j x)) * weight x ∂μ) = _
        simp only [add_mul]
        exact integral_add (int f) (int g)
      map_smul' := by
        intro c f
        change (∫ x, (c * f.val (j x)) * weight x ∂μ) = c * ∫ x, I f x ∂μ
        simp only [mul_assoc]
        exact integral_const_mul c (I f) }
  refine ⟨W,fun f => ⟨int f,rfl⟩,?_,?_,?_,?_⟩
  · intro K hK
    obtain ⟨B,hB,H⟩ := est K hK
    exact ⟨B,hB,fun f r hr hs hb => (H f.val r (reg f).1 hr hs hb).2⟩
  · have : FiniteDimensional F E := Module.Finite.of_surjective j.toLinearMap hj
    let x := Ad 1 J
    have hx : x ∈ O := ⟨1,rfl⟩
    obtain ⟨U,hu,hq,h⟩ := hl (δ x)
    have hl' : ∀ᶠ y in 𝓝[O] x, weight y = weight x := by
      filter_upwards [hδ x hx (hu.mem_nhds hq)] with y hy
      exact congrArg Units.val (h _ hy)
    obtain ⟨B,ho,hk,hnz⟩ := witness (K := F) j j.continuous N O hno he μ hμ hf hp
      weight x hx (χ (δ x)).ne_zero hl'
    let f := B.indicator (fun _ => (1 : ℂ))
    have hon (y) (hy : y ∈ B) : f y = 1 := Set.indicator_of_mem hy _
    have hoff (y) (hy : y ∉ B) : f y = 0 := Set.indicator_of_notMem hy _
    have hmem : f ∈ D := by
      apply Submodule.subset_span
      constructor
      · intro y
        by_cases hy : y ∈ B
        · exact ⟨B,ho,hy,fun z hz => (hon z hz).trans (hon y hy).symm⟩
        exact ⟨Bᶜ,hk.isClosed.isOpen_compl,hy,fun z hz => (hoff z hz).trans (hoff y hy).symm⟩
      · exact HasCompactSupport.intro' hk hk.isClosed hoff
    exact ⟨B,ho,hk,⟨f,hmem⟩,hon,hoff,hnz⟩
  · intro g f h hg hh
    have hm : Continuous (Ad g⁻¹) := (continuous_const.mul continuous_id).mul continuous_const
    have hme : AEStronglyMeasurable (I f) (Measure.map (Ad g⁻¹) μ) := by
      rw [hi]
      exact (int f).aestronglyMeasurable
    have eq := integral_map hm.aemeasurable hme
    rw [hi] at eq
    refine Eq.trans (integral_congr_ae ?_) eq.symm
    have ha' : ∀ᵐ x ∂μ, x ∈ O := ae_iff.mpr hμ
    filter_upwards [ha'] with x hx
    obtain ⟨k,rfl⟩ := hx
    have ha' : Ad g⁻¹ (Ad k J) = Ad (g⁻¹*k) J := (act_mul _ _ _).symm
    have hd' : δ (Ad g⁻¹ (Ad k J)) = δ (Ad k J) := by
      rw [ha', hd, hd, map_mul, map_inv, hg, inv_one, one_mul]
    simp only [I, weight, hh, hA, hd']
  · intro f h
    change (∫ x, I f x ∂μ) = 0
    have ha' : ∀ᵐ x ∂μ, x ∈ O := ae_iff.mpr hμ
    apply integral_eq_zero_of_ae
    filter_upwards [ha'] with x hx
    exact (congrArg (· * weight x) (h x (hno hx))).trans (zero_mul _)

