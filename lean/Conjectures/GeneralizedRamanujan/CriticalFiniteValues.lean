import Mathlib

set_option maxHeartbeats 400000 in
theorem grVec {A K : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [Field K] [Algebra ℂ K] (g : (A → ℂ) →ₐ[ℂ] K) (hg : Function.Surjective g)
    (d : Derivation ℂ K K) :
    ∃ V : A → A, ∀ l : Module.Dual ℂ A, g (fun x => l (V x)) = d (g (fun x => l x)) := by
  classical
  let b := Module.finBasis ℂ A
  choose f hf using fun i => hg (d (g (fun x => b.coord i x)))
  refine ⟨fun x => ∑ i, f i x • b i, fun l => ?_⟩
  have h1 : (fun x => l (∑ i, f i x • b i)) = ∑ i, (l (b i)) • (f i) := by
    ext x
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : (fun x => l x) = ∑ i, (l (b i)) • (fun x => b.coord i x) := by
    ext x
    conv => lhs; rw [← b.sum_repr x, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hf, map_smul, Derivation.map_smul]



set_option maxHeartbeats 400000 in
theorem grChain {A K : Type} [AddCommGroup A] [Module ℂ A]
    [Field K] [Algebra ℂ K] (g : (A → ℂ) →ₐ[ℂ] K) (d : Derivation ℂ K K)
    (V : A → A) (hV : ∀ l : Module.Dual ℂ A, g (fun x => l (V x)) = d (g (fun x => l x)))
    (q : MvPolynomial (Module.Dual ℂ A) ℂ) :
    ∃ w : A → ℂ, g w = d (g (fun x => MvPolynomial.eval (fun l => l x) q)) ∧
      ∀ x : A, HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun l => l (x + t • V x)) q) (w x) 0 := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, fun x => ?_⟩
    · simp only [MvPolynomial.eval_C, map_zero]
      change 0 = d (g (algebraMap ℂ (A → ℂ) c))
      rw [g.commutes, d.map_algebraMap]
    · simp only [MvPolynomial.eval_C, Pi.zero_apply]
      exact hasDerivAt_const _ _
  | add p q hp hq =>
    obtain ⟨w, hw, hw'⟩ := hp
    obtain ⟨z, hz, hz'⟩ := hq
    refine ⟨w + z, ?_, fun x => ?_⟩
    · simp only [map_add, hw, hz]
      rw [← map_add, ← map_add]
      rfl
    · have he : (fun t : ℂ => MvPolynomial.eval (fun l => l (x + t • V x)) (p + q)) =
          (fun t : ℂ => MvPolynomial.eval (fun l => l (x + t • V x)) p) +
          (fun t : ℂ => MvPolynomial.eval (fun l => l (x + t • V x)) q) :=
        funext fun _ => map_add _ _ _
      rw [he]
      exact (hw' x).add (hz' x)
  | mul_X p l hp =>
    obtain ⟨w, hw, hw'⟩ := hp
    let F := fun x : A => MvPolynomial.eval (fun k => k x) p
    let L := fun x => l x
    let D := fun x => l (V x)
    refine ⟨w * L + F * D, ?_, fun x => ?_⟩
    · simp only [map_mul, MvPolynomial.eval_X]
      change g (w * L + F * D) = d (g (F * L))
      have he : g D = d (g L) := hV l
      change g w = d (g F) at hw
      rw [map_add, map_mul, map_mul, map_mul, hw, he, d.leibniz, smul_eq_mul, smul_eq_mul]
      exact (add_comm _ _).trans (congrArg (_ + ·) (mul_comm _ _))
    · have hl : HasDerivAt (fun t : ℂ => l (x + t • V x)) (l (V x)) 0 := by
        simp only [map_add, map_smul, smul_eq_mul]
        exact (hasDerivAt_mul_const (l (V x))).const_add (l x)
      simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.mul_apply, F, D, L]
      have h := (hw' x).mul hl
      simp only [zero_smul, add_zero] at h
      exact h



open TrivSqZeroExt in
theorem grSmoothLift {K R : Type} [Field K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
    [Algebra R K] [IsScalarTower ℂ R K] [Algebra.FormallySmooth R K]
    (f : R →ₐ[ℂ] TrivSqZeroExt K K) (hf : ∀ r, (f r).fst = algebraMap R K r) :
    ∃ d : Derivation ℂ K K, ∀ r, d (algebraMap R K r) = (f r).snd := by
  letI : Algebra R (TrivSqZeroExt K K) := f.toRingHom.toAlgebra
  letI : @IsScalarTower ℂ R (TrivSqZeroExt K K) _ f.toRingHom.toAlgebra.toSMul _ := IsScalarTower.of_algHom f
  let g : TrivSqZeroExt K K →ₐ[R] K :=
    { (fstHom K K K).toRingHom with commutes' := hf }
  have hg : Function.Surjective g := fun y => ⟨inl y, rfl⟩
  have hn : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq K K⟩
  let u := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) g hg hn
  have hu (x : K) : (u x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R K) g hg hn x
  let D : K →ₗ[ℂ] K := ((sndHom K K).restrictScalars ℂ).comp (u.restrictScalars ℂ).toLinearMap
  have hd (x y : K) : D (x * y) = x • D y + y • D x := by
    change (u (x * y)).snd = x • (u y).snd + y • (u x).snd
    rw [map_mul, snd_mul, hu, hu, op_smul_eq_smul]
  refine ⟨Derivation.mk' D hd, fun r => ?_⟩
  change (u (algebraMap R K r)).snd = (f r).snd
  rw [u.commutes]
  rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem grAdjoinSmooth {K ι : Type} [Field K] [Algebra ℂ K]
    {v : ι → K} (h : IsTranscendenceBasis ℂ v) :
    Algebra.FormallySmooth (Algebra.adjoin ℂ (Set.range v)) K := by
  let B := Algebra.adjoin ℂ (Set.range v)
  let F := IntermediateField.adjoin ℂ (Set.range v)
  haveI : Algebra.IsAlgebraic F K := h.isAlgebraic_field
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  haveI : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  haveI : Algebra.FormallySmooth B F := .of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallySmooth.comp B F K

set_option maxHeartbeats 400000 in
theorem grDerLift {K : Type} [Field K] [Algebra ℂ K] (z : K) (hz : Transcendental ℂ z) :
    ∃ d : Derivation ℂ K K, d z ≠ 0 := by
  have hi : AlgebraicIndepOn ℂ id ({z} : Set K) := algebraicIndependent_unique_type_iff.mpr hz
  obtain ⟨s, hs, h⟩ := exists_isTranscendenceBasis_superset hi
  let v : s → K := Subtype.val
  let B := Algebra.adjoin ℂ (Set.range v)
  haveI : Algebra.FormallySmooth B K := grAdjoinSmooth h
  let e : MvPolynomial s ℂ ≃ₐ[ℂ] B := h.1.aevalEquiv
  let w : s → TrivSqZeroExt K K := fun i => ⟨v i, 1⟩
  let f : B →ₐ[ℂ] TrivSqZeroExt K K :=
    (MvPolynomial.aeval w).comp e.symm.toAlgHom
  have hw : (TrivSqZeroExt.fstHom ℂ K K).comp (MvPolynomial.aeval w) =
      MvPolynomial.aeval v := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  have hf (r : B) : (f r).fst = algebraMap B K r := by
    obtain ⟨p, rfl⟩ := e.surjective r
    change (MvPolynomial.aeval w (e.symm (e p))).fst = algebraMap B K (e p)
    rw [e.symm_apply_apply]
    exact (DFunLike.congr_fun hw p).trans (h.1.algebraMap_aevalEquiv p).symm
  obtain ⟨d, hd⟩ := grSmoothLift f hf
  let i : s := ⟨z, hs (Set.mem_singleton z)⟩
  have hx := hd (e (MvPolynomial.X i))
  change d (MvPolynomial.aeval v (MvPolynomial.X i)) =
    (MvPolynomial.aeval w (e.symm (e (MvPolynomial.X i)))).snd at hx
  rw [e.symm_apply_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hx
  exact ⟨d, ne_of_eq_of_ne hx one_ne_zero⟩

section
open MvPolynomial

theorem grPolynomialRepresent {A ι : Type} [AddCommGroup A] [Module ℂ A] [Fintype ι]
    (b : Module.Basis ι ℂ A) (q : MvPolynomial (Module.Dual ℂ A) ℂ) :
    ∃ r : MvPolynomial ι ℂ, ∀ y : A, eval (fun i => b.coord i y) r =
      eval (fun l => l y) q := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by intro y; simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨r + s, by intro y; simp only [map_add, hr y, hs y]⟩
  | mul_X p l hp =>
    obtain ⟨r, hr⟩ := hp
    refine ⟨r * ∑ i, X i * C (l (b i)), ?_⟩
    intro y
    simp only [map_mul, map_sum, eval_X, eval_C, hr y]
    congr 1
    have h := congrArg l (b.sum_repr y)
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h

theorem grPolyDerivSpan {ι : Type} (f : ℂ → ι → ℂ)
    (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0)
    (T : Finset (MvPolynomial ι ℂ))
    (ht : ∀ q ∈ T, eval (f 0) q = 0 ∧ HasDerivAt (fun t => eval (f t) q) 0 0)
    (r : MvPolynomial ι ℂ) (hr : r ∈ Submodule.span (MvPolynomial ι ℂ) (T : Set _)) :
    HasDerivAt (fun t => eval (f t) r) 0 0 := by
  have hdiff : ∀ a : MvPolynomial ι ℂ,
      DifferentiableAt ℂ (fun t => eval (f t) a) 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [eval_C]
      exact differentiableAt_const _
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, eval_X]
      exact hp.mul (hf i)
  have h : eval (f 0) r = 0 ∧ HasDerivAt (fun t => eval (f t) r) 0 0 := by
    induction hr using Submodule.span_induction with
    | mem q hq => exact ht q hq
    | zero =>
      simp only [map_zero]
      exact ⟨trivial, hasDerivAt_const _ _⟩
    | add p q hp hq ihp ihq =>
      simp only [map_add]
      exact ⟨by rw [ihp.1, ihq.1, add_zero], by
        have hd := ihp.2.add ihq.2
        rw [zero_add] at hd
        exact hd⟩
    | smul a q hq ih =>
      simp only [smul_eq_mul, map_mul]
      refine ⟨by rw [ih.1, mul_zero], ?_⟩
      have hd := (hdiff a).hasDerivAt.mul ih.2
      simp only [ih.1, mul_zero, add_zero] at hd
      exact hd
  exact h.2

theorem grFinite {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (S : Set A) :
    ∃ T : Finset (MvPolynomial (Module.Dual ℂ A) ℂ),
    (∀ q ∈ T, ∀ x ∈ S, MvPolynomial.eval (fun l => l x) q = 0) ∧
    ∀ x ∈ S, ∀ v : A,
    (∀ q ∈ T, HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun l => l (x + t • v)) q) 0 0) →
    ∀ q : MvPolynomial (Module.Dual ℂ A) ℂ, (∀ y ∈ S, MvPolynomial.eval (fun l => l y) q = 0) →
    HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun l => l (x + t • v)) q) 0 0 := by
  classical
  let ι := Fin (Module.finrank ℂ A)
  let b : Module.Basis ι ℂ A := Module.finBasis ℂ A
  let I : Ideal (MvPolynomial ι ℂ) := {
    carrier := {q | ∀ x ∈ S, eval (fun i => b.coord i x) q = 0}
    zero_mem' := fun x hx => map_zero _, add_mem' := by
      intro p q hp hq y hy
      rw [map_add, hp y hy, hq y hy, add_zero]
    smul_mem' := by
      intro a q hq y hy
      rw [smul_eq_mul, map_mul, hq y hy, mul_zero] }
  obtain ⟨T, hT⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance I
  change Submodule.span (MvPolynomial ι ℂ) (T : Set _) = I at hT
  have hm : ∀ r ∈ T, ∀ y ∈ S, eval (fun i => b.coord i y) r = 0 := by
    intro r hr
    change r ∈ I
    rw [← hT]
    exact Submodule.subset_span hr
  let u : MvPolynomial ι ℂ → MvPolynomial (Module.Dual ℂ A) ℂ := rename b.coord
  have hu (r : MvPolynomial ι ℂ) (y : A) :
      eval (fun l => l y) (u r) = eval (fun i => b.coord i y) r :=
    eval_rename _ _ _
  refine ⟨T.image u, ?_, ?_⟩
  · intro q hq y hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact (hu r y).trans (hm r hr y hy)
  intro x hx v hv q hq
  obtain ⟨r, hr⟩ := grPolynomialRepresent b q
  simp_rw [← hr]
  apply grPolyDerivSpan (fun t i => b.coord i (x + t • v)) _ T _ r
  · rw [hT]
    change ∀ y ∈ S, eval (fun i => b.coord i y) r = 0
    intro y hy
    exact (hr y).trans (hq y hy)
  · intro i
    simp only [map_add, map_smul, smul_eq_mul]
    fun_prop
  · intro s hs
    constructor
    · simpa only [zero_smul, add_zero] using hm s hs x hx
    · have h := hv (u s) (Finset.mem_image_of_mem u hs)
      simp_rw [hu] at h
      exact h
end

noncomputable instance grUltraAlg {A : Type} (F : Filter A) : Algebra ℂ (Filter.Germ F ℂ) :=
  ((Filter.Germ.coeRingHom F).comp (Pi.constRingHom A ℂ)).toAlgebra

open Filter in
theorem grUltra {A : Type} (S : Set A) (p : A → ℂ) (h : (p '' S).Infinite) :
    ∃ U : Ultrafilter A, S ∈ U.toFilter ∧ Transcendental ℂ (↑p : Filter.Germ U.toFilter ℂ) := by
  haveI : NeBot (comap p cofinite ⊓ principal S) := by
    rw [neBot_inf_comap_iff_map', map_principal]
    exact h.cofinite_inf_principal_neBot
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (comap p cofinite ⊓ principal S)
  refine ⟨U, le_principal_iff.mp (hU.trans inf_le_right), ?_⟩
  intro ha
  have hm := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure ℂ (Germ U.toFilter ℂ))] at hm
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
  change ((fun _ : A => c) : Germ U.toFilter ℂ) = (p : Germ U.toFilter ℂ) at hc
  have ht : Tendsto p U.toFilter cofinite := tendsto_iff_comap.mpr (hU.trans inf_le_left)
  obtain ⟨x, hx, hy⟩ := ((ht.eventually (eventually_cofinite_ne c)).and
    (Germ.coe_eq.mp hc.symm)).exists
  exact hx hy


open Filter in
set_option maxHeartbeats 400000 in
theorem Conjectures.GeneralizedRamanujan.CriticalFiniteValues : (by
  classical
  exact ∀ (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      (S : Set A) (p : MvPolynomial (Module.Dual ℂ A) ℂ),
    let E := fun (q : MvPolynomial (Module.Dual ℂ A) ℂ) (x : A) =>
      MvPolynomial.eval (fun l => l x) q
    (∀ x ∈ S, ∀ v : A,
      (∀ q : MvPolynomial (Module.Dual ℂ A) ℂ, (∀ y ∈ S, E q y = 0) →
        HasDerivAt (fun t : ℂ => E q (x + t • v)) 0 0) →
      HasDerivAt (fun t : ℂ => E p (x + t • v)) 0 0) →
    Set.Finite (E p '' S)) := by
  classical
  intro A _ _ _ S p
  let ev := fun (q : MvPolynomial (Module.Dual ℂ A) ℂ) (x : A) =>
    MvPolynomial.eval (fun l => l x) q
  dsimp only
  intro h
  by_contra hInf
  obtain ⟨U, hS, ht⟩ := grUltra S (ev p) hInf
  let K := Germ U.toFilter ℂ
  let g : (A → ℂ) →ₐ[ℂ] K :=
    { (Germ.coeRingHom U.toFilter) with commutes' := fun _ => rfl }
  have hg : Function.Surjective g := fun z => Germ.inductionOn z fun f => ⟨f, rfl⟩
  have hz (f : A → ℂ) : g f = 0 ↔ ∀ᶠ x in U.toFilter, f x = 0 :=
    Germ.coe_eq (f := f) (g := fun _ => 0)
  obtain ⟨d, hd⟩ := grDerLift (g (ev p)) ht
  obtain ⟨V, hV⟩ := grVec g hg d
  obtain ⟨T, hT, hgen⟩ := grFinite S
  have hs : ∀ᶠ x in U.toFilter, x ∈ S := hS
  have hT' : ∀ᶠ x in U.toFilter, ∀ q ∈ T,
      HasDerivAt (fun t : ℂ => ev q (x + t • V x)) 0 0 := by
    rw [eventually_all_finset]
    intro q hq
    obtain ⟨w, hw, hw'⟩ := grChain g d V hV q
    have hq0 : g (ev q) = 0 := (hz _).mpr (hs.mono (hT q hq))
    have hw0 : g w = 0 := hw.trans (by change d (g (ev q)) = 0; rw [hq0, map_zero])
    filter_upwards [(hz w).mp hw0] with x hx
    exact hx ▸ hw' x
  obtain ⟨w, hw, hw'⟩ := grChain g d V hV p
  apply hd
  refine hw.symm.trans ((hz w).mpr ?_)
  filter_upwards [hs, hT'] with x hx hx'
  exact (hw' x).unique (h x hx (V x) (hgen x hx (V x) hx'))
