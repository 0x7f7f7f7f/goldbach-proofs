import Mathlib
import Conjectures.Goldbach.Ogp01Holomorphic.Start
import Conjectures.Goldbach.Ogp01Holomorphic.Supplement
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
-- BSD.FPlace.Local
section
open Filter
noncomputable section
namespace CurveBSD
open Filter Topology NumberField
open Function Set
namespace BSD.FPlace
open P7
variable {E : Type} [Field E] [NumberField E] [Places E] (v : FPlace E)
lemma existsBase :
    ∃ b : 𝓞 E, ∃ h : ℕ, 0 < h ∧ Ideal.span {b} = v.asIdeal ^ h := by
  let I : nonZeroDivisors (Ideal (𝓞 E)) :=
    ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.toPrime.ne_bot⟩
  let h := orderOf (ClassGroup.mk0 I)
  have : Submodule.IsPrincipal (v.asIdeal ^ h) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ h).property).mp
    change ClassGroup.mk0 (I ^ h) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  exact ⟨_, h, orderOf_pos _, Ideal.span_singleton_generator _⟩
abbrev rad : Radix where
  E := E
  π := v.existsBase.choose
  ne := by
    obtain ⟨h,_,e⟩ := v.existsBase.choose_spec
    rw [Ne, ← Ideal.span_singleton_eq_bot,e]
    exact pow_ne_zero h v.toPrime.ne_bot
  pp := by
    obtain ⟨h,hp,e⟩ := v.existsBase.choose_spec
    rw [e, map_pow, ← v.q_eq, ← v.card_localRes]
    let := Fintype.ofFinite (LocalRes v.Completion)
    rw [Nat.card_eq_fintype_card]
    exact (FiniteField.isPrimePow_card _).pow hp.ne'
lemma base_span :
    ∃ h : ℕ, 0 < h ∧ Ideal.span {(v.rad.π : 𝓞 E)} = v.asIdeal ^ h :=
  v.existsBase.choose_spec
def base := v.intMap v.rad.π
lemma base_ne : v.base ≠ 0 := fun h => v.rad.ne (v.intMap_injective (h.trans (map_zero _).symm))
open IsLocalRing
private lemma span_base_local {k : ℕ} (e : Ideal.span {(v.rad.π : 𝓞 E)} = v.asIdeal ^ k) :
    Ideal.span {v.base} = maximalIdeal (LocalInt v.Completion) ^ k := by
  rw [← v.map_asIdeal, ← Ideal.map_pow, ← e, Ideal.map_span, image_singleton]
  rfl
lemma norm_base : ‖v.base‖ < 1 := by
  obtain ⟨k,p,e⟩ := v.base_span
  rw [← LocalInt.mem_maximalIdeal_iff]
  refine Ideal.pow_le_self p.ne' ?_
  rw [← v.span_base_local e]
  exact Ideal.mem_span_singleton_self _
lemma root_decay : Tendsto (fun m : ℕ => ‖v.base ^ m‖) atTop (𝓝 0) := by
  simp only [norm_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) v.norm_base
lemma base_dvd (m : ℕ) (x : 𝓞 E) :
    v.base ^ m ∣ v.intMap x ↔ v.rad.π ^ m ∣ x := by
  obtain ⟨k,_,e⟩ := v.base_span
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
    v.span_base_local e, e, ← pow_mul, ← pow_mul, v.intMap_mem_pow]
lemma exists_digit_reduction (m : ℕ) :
    ∃ d : LocalInt v.Completion →+* v.rad.W m,
      (∀ x : 𝓞 E, d (v.intMap x) = v.rad.wd _ x) ∧
      (∀ y, d y = 0 ↔ v.base ^ m ∣ y) := by
  let I := Ideal.span {v.base ^ m}
  let f := Ideal.Quotient.mk I
  let g := f.comp v.intMap
  have hg : Surjective g := v.intMap_quotient_surjective (by
    exact mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero m v.base_ne))
  have h (x : 𝓞 E) : g x = 0 ↔ v.rad.wd m x = 0 := by
    rw [show g x = Ideal.Quotient.mk I (v.intMap x) from rfl,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, base_dvd, v.rad.wd_eq_zero]
  let d := g.liftOfRightInverse _ hg.hasRightInverse.choose_spec ⟨v.rad.wd m,
    fun x hx => (h x).mp hx⟩
  have eq (x) : d (g x) = v.rad.wd m x := by
    exact RingHom.liftOfRightInverse_comp_apply ..
  refine ⟨d.comp f, eq, fun y => ?_⟩
  obtain ⟨x,hx⟩ := hg (f y)
  rw [RingHom.comp_apply, ← hx, eq, ← h, hx]
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def locWord (m : ℕ) := (v.exists_digit_reduction m).choose
lemma locWord_int (m : ℕ) (x : 𝓞 E) : v.locWord m (v.intMap x) = v.rad.wd _ x :=
  (v.exists_digit_reduction m).choose_spec.1 _
lemma locWord_base (m : ℕ) : v.locWord m v.base = v.rad.t m :=
  v.locWord_int _ _
lemma locWord_zero {m : ℕ} {x} : v.locWord m x = 0 ↔ v.base ^ m ∣ x :=
  (v.exists_digit_reduction m).choose_spec.2 _
lemma locWord_eq {m : ℕ} {x y} :
    v.locWord m x = v.locWord m y ↔ v.base ^ m ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, locWord_zero]
lemma locally_locWord (m : ℕ) : IsLocallyConstant (v.locWord m) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have : 0 < ‖v.base ^ m‖ := norm_pos_iff.mpr (pow_ne_zero m v.base_ne)
  refine ⟨Metric.ball x ‖v.base ^ m‖, Metric.isOpen_ball, Metric.mem_ball_self this, ?_⟩
  intro y hy
  rw [locWord_eq, LocalInt.dvd_iff, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le
lemma red_locWord {m s : ℕ} (h : s ≤ m) (x) :
    v.rad.red h (v.locWord m x) = v.locWord s x := by
  let : TopologicalSpace (v.rad.W s) := ⊥
  have : DiscreteTopology (v.rad.W s) := ⟨rfl⟩
  refine v.denseRange_intMap.induction_on x
    (isClosed_eq ((v.locally_locWord m).comp _).continuous (v.locally_locWord s).continuous) ?_
  intro x
  rw [locWord_int, v.rad.red_wd, locWord_int]
lemma eventually_locWord_two :
    ∀ᶠ m : ℕ in atTop, (-1 : v.rad.W m) ≠ 1 := by
  have : (-1 : LocalInt v.Completion) - 1 ≠ 0 := by norm_num
  filter_upwards [v.root_decay.eventually (gt_mem_nhds (norm_pos_iff.mpr this))] with m hm
  have : v.locWord m (-1) ≠ v.locWord m 1 := by
    rw [Ne, locWord_eq, LocalInt.dvd_iff]
    exact hm.not_ge
  rwa [map_neg, map_one] at this
lemma exists_scale (z : v.Completion) (hz : z ≠ 0) :
    ∃ t : E, ‖algebraMap E v.Completion t‖ = ‖z‖ ∧
      ∀ x : 𝓞 E, ‖algebraMap E v.Completion (t * x)‖ ≤ 1 →
        ∃ y : 𝓞 E, (y:E) = t * x := by
  obtain ⟨m,hm⟩ := ((v.root_decay.mul tendsto_const_nhds).eventually
    (gt_mem_nhds (by simp : (0:ℝ) * ‖z‖ < 1))).exists
  let u : 𝓞 E := v.rad.π ^ m
  have eu : v.intMap u = v.base ^ m := map_pow ..
  let i := algebraMap E v.Completion
  have hu : (u:E) ≠ 0 := by exact_mod_cast pow_ne_zero m v.rad.ne
  have hp : 0 < ‖i u‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr hu)
  let target : LocalInt v.Completion :=
    ⟨i u * z, show ‖i u * z‖ ≤ 1 by rw [norm_mul]; rw [← eu] at hm; exact hm.le⟩
  have ht : 0 < ‖i u * z‖ := by rw [norm_mul]; exact mul_pos hp (norm_pos_iff.mpr hz)
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp v.denseRange_intMap target ‖i u * z‖ ht
  rw [dist_comm] at ha
  refine ⟨a / u, ?_, ?_⟩
  · have e : ‖i a‖ = ‖i u * z‖ := LocalFld.norm_eq_of_close _ ha
    change ‖i _‖ = _
    rw [map_div₀, norm_div, e, norm_mul, mul_div_cancel_left₀ _ hp.ne']
  · intro x
    rw [div_mul_eq_mul_div, show (a:E)*x = ((a*x:𝓞 E):E) by rfl]
    generalize a*x = b
    rw [map_div₀, norm_div, div_le_one hp]
    intro h
    have d : u ∣ b := (v.base_dvd m _).mp <| by
      rw [← eu, LocalInt.dvd_iff]
      exact h
    obtain ⟨y,rfl⟩ := d
    exact ⟨y,(mul_div_cancel_left₀ _ hu).symm⟩
private lemma factor_product {I F : Type} [Finite I] [Field F] [Algebra F ℂ]
    {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra F (K i)]
    (f : (∀ i, K i) →ₐ[F] ℂ) :
    ∃ i : I, ∃ g : K i →ₐ[F] ℂ, ∀ x, f x = g (x i) := by
  classical
  let := Fintype.ofFinite I
  have h : ∑ i : I, f (Pi.single i ((1 : ∀ i, K i) i)) ≠ 0 := by
    rw [← map_sum, Finset.univ_sum_single (1 : ∀ i, K i), map_one]
    exact one_ne_zero
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  let g (x : K i) := f (Pi.single i x)
  have fg (x) : g (x i) = f x := by
    apply mul_left_cancel₀ hi
    rw [show g _ = _ from rfl, ← map_mul, ← map_mul]
    congr 1
    ext j
    by_cases e : j=i
    · subst j; simp
    · simp [e]
  let u := Pi.evalAlgHom F K i
  have fg' (x) : g (u x) = f x := fg x
  have hu : Surjective u := fun x => ⟨Pi.single i x, by simp [u]⟩
  refine ⟨i, {
    toFun := g
    map_zero' := by rw [← map_zero u, fg', map_zero]
    map_one' := by rw [← map_one u, fg', map_one]
    map_add' := ?_
    map_mul' := ?_
    commutes' := fun x => by rw [← u.commutes, fg', f.commutes]
  }, fun x => (fg x).symm⟩ <;> rintro x y <;> obtain ⟨x,rfl⟩ := hu x <;> obtain ⟨y,rfl⟩ := hu y
  · rw [← map_mul, fg', fg', fg', map_mul]
  · rw [← map_add, fg', fg', fg', map_add]
open scoped TensorProduct
lemma factors_completion (p : FPlace ℚ) [Algebra p.Completion ℂ] (i : E →+* ℂ) :
    ∃ (v : FPlace E) (_ : NormedAlgebra p.Completion v.Completion)
      (j : v.Completion →ₐ[p.Completion] ℂ),
      FiniteDimensional p.Completion v.Completion ∧
      (∀ x, j (algebraMap E _ x) = i x) := by
  let I := {v : FPlace E // v.below ℚ = p}
  let w (a : I) := a.val
  let (a : I) := (w a).completionAlg a.property
  have t (a : I) : p.IsCompletionTower (w a) := isCompletionTower _ _
  let e := tensorEquiv w t Subtype.val_injective (fun v h => ⟨⟨v,h⟩,rfl⟩)
  let f := Algebra.TensorProduct.lift (Algebra.ofId p.Completion ℂ) i.toRatAlgHom
    (fun _ _ => Commute.all ..)
  obtain ⟨a,g,h⟩ := factor_product (f.comp e.symm.toAlgHom)
  refine ⟨w a, inferInstance, g, (t a).finiteDimensional, fun x => ?_⟩
  specialize h (e (1 ⊗ₜ[ℚ] x))
  change f (e.symm (e _)) = _ at h
  rw [e.symm_apply_apply] at h
  unfold f e at h
  erw [Algebra.TensorProduct.lift_tmul, tensorEquiv_tmul, map_one, one_mul, map_one, one_mul] at h
  exact h.symm
end BSD.FPlace
end CurveBSD
end
end
-- BSDSpec.Trace.Weak.Weak
section
open Filter
noncomputable section
namespace CurveBSD.BSDSpec.Trace
open scoped Abelian
open Function Set Module Filter Topology
namespace Weak
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : X → ℂ}
theorem const (c : ℂ) : Weak ℓ (fun _ : X => c) :=
  fun _ => continuous_const
theorem congr (hf : Weak ℓ f) (h : ∀ x, f x = g x) : Weak ℓ g :=
  funext h ▸ hf
theorem comp (hf : Weak ℓ f) {h : Y → X} (hh : Continuous h) :
    Weak ℓ (fun y => f (h y)) :=
  fun φ => (hf φ).comp hh
theorem of_comp {h : Y → X} (hh : IsQuotientMap h) (hf : Weak ℓ (fun y => f (h y))) :
    Weak ℓ f :=
  fun φ => hh.continuous_iff.mpr (hf φ)
theorem locally (h : ∀ x, ∃ g : X → ℂ, Weak ℓ g ∧ f =ᶠ[𝓝 x] g) :
    Weak ℓ f := by
  intro φ
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨g, hg, hfg⟩ := h x
  exact (hg φ).continuousAt.congr (hfg.mono fun _ hy => congrArg _ hy.symm)
theorem of_isLocallyConstant (hf : IsLocallyConstant f) : Weak ℓ f :=
  fun φ => (hf.comp φ).continuous
theorem linear (hf : Weak ℓ f) (L : ℂ →ₗ[ℚ_[ℓ]] ℂ) :
    Weak ℓ (fun x => L (f x)) :=
  fun φ => hf (φ.comp L)
theorem const_mul (hf : Weak ℓ f) (c : ℂ) : Weak ℓ (fun x => c * f x) :=
  hf.linear (LinearMap.mulLeft _ c)
theorem mul_const (hf : Weak ℓ f) (c : ℂ) : Weak ℓ (fun x => f x * c) :=
  hf.linear (LinearMap.mulRight _ c)
theorem neg (hf : Weak ℓ f) : Weak ℓ (fun x => -f x) :=
  hf.linear (-LinearMap.id)
theorem smul {a : X → ℚ_[ℓ]} (hf : Weak ℓ f) (ha : Continuous a) :
    Weak ℓ (fun x => a x • f x) :=
  fun φ => (ha.smul (hf φ)).congr fun _ => (φ.map_smul _ _).symm
theorem add (hf : Weak ℓ f) (hg : Weak ℓ g) : Weak ℓ (fun x => f x + g x) :=
  fun φ => ((hf φ).add (hg φ)).congr fun _ => (φ.map_add _ _).symm
theorem sub (hf : Weak ℓ f) (hg : Weak ℓ g) : Weak ℓ (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
variable {ι : Type*}
theorem sum {s : Finset ι} {u : ι → X → ℂ} (h : ∀ i ∈ s, Weak ℓ (u i)) :
    Weak ℓ (fun x => ∑ i ∈ s, u i x) := by
  intro φ
  simp only [map_sum]
  exact continuous_finsetSum s fun i hi => h i hi φ
theorem isClosed_mem (hf : Weak ℓ f) (S : Submodule ℚ_[ℓ] ℂ) :
    IsClosed {x | f x ∈ S} := by
  rw [isClosed_iff_frequently]
  intro x h
  change f x ∈ S
  by_contra h'
  obtain ⟨φ, hne, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h' inferInstance
  apply hne
  refine isClosed_iff_frequently.mp (isClosed_eq (hf φ) continuous_const) x ?_
  refine h.mono fun y hy => ?_
  have : φ (f y) ∈ S.map φ := ⟨_, hy, rfl⟩
  rwa [hφ] at this
theorem isClosed_eq (hf : Weak ℓ f) (hg : Weak ℓ g) :
    IsClosed {x | f x = g x} := by
  simpa only [Submodule.mem_bot, sub_eq_zero] using (hf.sub hg).isClosed_mem ⊥
variable {E : Type*} [AddCommGroup E] [Module ℚ_[ℓ] E]
theorem continuous_coordinate {u : X → E} (i : E →ₗ[ℚ_[ℓ]] ℂ) (hi : Injective i)
    (h : Weak ℓ (fun x => i (u x))) (L : E →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Continuous (fun x => L (u x)) := by
  obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine (h (L.comp j)).congr fun x => ?_
  change L ((j.comp i) _) = _
  rw [hj]
  rfl
section
variable [Module.Finite ℚ_[ℓ] E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℚ_[ℓ] E] {u : X → E}
theorem continuous_lift (i : E →ₗ[ℚ_[ℓ]] ℂ) (hi : Injective i)
    (h : Weak ℓ (fun x => i (u x))) : Continuous u := by
  let b := Module.finBasis ℚ_[ℓ] E
  have : Continuous (fun x => ∑ j, b.coord j (u x) • b j) :=
    continuous_finsetSum _ (fun j _ => (h.continuous_coordinate i hi (b.coord j)).smul continuous_const)
  exact this.congr fun x => b.sum_repr (u x)
theorem of_continuous [T2Space E] (i : E →ₗ[ℚ_[ℓ]] ℂ) (h : Continuous u) :
    Weak ℓ (fun x => i (u x)) :=
  fun φ => (φ.comp i).continuous_of_finiteDimensional.comp h
end
variable [CompactSpace X]
omit [Algebra ℚ_[ℓ] ℂ] in
private theorem finite_of_span {u : X → E} (hs : ⊤ ≤ Submodule.span ℚ_[ℓ] (range u))
    (h : ∀ L : E →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous (fun x => L (u x))) :
    Module.Finite ℚ_[ℓ] E := by
  obtain ⟨σ, b, hb⟩ : ∃ (σ : Set E) (b : Basis σ ℚ_[ℓ] E), range b ⊆ range u :=
    ⟨_, Basis.ofSpan hs, Basis.ofSpan_subset hs⟩
  cases finite_or_infinite σ
  · exact Module.Finite.of_basis b
  let e := Infinite.natEmbedding σ
  choose a ha using fun n : ℕ => NormedField.exists_lt_norm ℚ_[ℓ] (n : ℝ)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (h ((b.constr ℚ_[ℓ]) (extend e a 0))).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨x, hx⟩ := hb (mem_range_self (f := b) (e n))
  specialize hC x (mem_univ _)
  rw [hx, Basis.constr_basis, e.injective.extend_apply] at hC
  exact (not_lt_of_ge hC (hn.trans (ha n))).elim
theorem finite_span (hf : Weak ℓ f) :
    Module.Finite ℚ_[ℓ] (Submodule.span ℚ_[ℓ] (range f)) := by
  let S := Submodule.span ℚ_[ℓ] (range f)
  let u (x : X) : S := ⟨f x, Submodule.subset_span (mem_range_self _)⟩
  apply finite_of_span (u := u) _ (continuous_coordinate S.subtype S.subtype_injective hf)
  apply ge_of_eq
  apply Submodule.map_injective_of_injective S.subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span, ← range_comp]
  rfl
theorem expansion (hf : Weak ℓ f) :
    ∃ (n : ℕ) (b : Fin n → ℂ) (c : Fin n → X → ℚ_[ℓ]), (∀ i, Continuous (c i)) ∧
      (∀ x, ∑ i, c i x • b i = f x) := by
  let S := Submodule.span ℚ_[ℓ] (range f)
  have : Module.Finite ℚ_[ℓ] S := hf.finite_span
  let u (x : X) : S := ⟨f x, Submodule.subset_span (mem_range_self _)⟩
  let b := Module.finBasis ℚ_[ℓ] S
  refine ⟨_, fun i => S.subtype (b i), fun i x => b.coord i (u x),
    fun i => continuous_coordinate S.subtype S.subtype_injective hf (b.coord i), fun x => ?_⟩
  simpa only [map_sum, map_smul] using! congrArg S.subtype (b.sum_repr (u x))
theorem mul (hf : Weak ℓ f) (hg : Weak ℓ g) : Weak ℓ (fun x => f x * g x) := by
  obtain ⟨n, b, c, hc, hf'⟩ := hf.expansion
  have : Weak ℓ (fun x => ∑ i, c i x • (b i * g x)) :=
    sum fun i _ => (hg.const_mul _).smul (hc i)
  apply this.congr
  intro x
  rw [← hf', Finset.sum_mul]
  simp only [smul_mul_assoc]
theorem pow (hf : Weak ℓ f) (n : ℕ) : Weak ℓ (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const 1 : Weak ℓ (fun _ : X => 1))
  | succ n ih => simpa only [pow_succ] using ih.mul hf
theorem prod {s : Finset ι} {u : ι → X → ℂ} (h : ∀ i ∈ s, Weak ℓ (u i)) :
    Weak ℓ (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Weak
end CurveBSD.BSDSpec.Trace
end
end
-- BSD.Common.Conj
section
noncomputable section
namespace CurveBSD.BSD.Common
@[simp] theorem cycMod_qbarConj (n : ℕ) [NeZero n] : cycMod ℚ n qbarConj = -1 := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (n+1)
    apply Units.ext
    change _ = -1
    rw [cycMod_unique _ hζ, ZMod.val_neg_one]
    have inj : Function.Injective qbarComplex := qbarComplex.injective
    apply inj
    rw [qbarComplex_qbarConj, map_pow]
    have h := hζ.map_of_injective inj
    rw [← Complex.inv_eq_conj (h.norm'_eq_one (Nat.succ_ne_zero n))]
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ, h.pow_eq_one]
@[simp] theorem cyc_qbarConj (p : Nat.Primes) : cyc ℚ p qbarConj = -1 := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro i
  simp [cyc_toZModPow]
end CurveBSD.BSD.Common
end
end
-- BSD.P1.Density.Density
section
open Filter
section
namespace CurveBSD.BSD.P1.Density
open GalAbs Filter Topology
private theorem fq {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (i : L →ₐ[ℚ] AlgebraicClosure ℚ) (g : Gal(L/ℚ)) :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ u, quotient i (u * (ratPlace q).arithFrob * u⁻¹) = g := by
  intro h
  let := Places.canonical L
  have hev := FPlace.eventually_inertia_le (quotient_openKer i)
  obtain ⟨w, hw, h1, h2⟩ := ((P1.frequently_frobOver_eq g).and_eventually
    (FPlace.tendsto_p.eventually (h.and hev))).exists
  obtain ⟨j, hj⟩ := (ratPlace w.p).exists_over w.below_rat
  obtain ⟨τ,hτ,he⟩ := (ratPlace w.p).exists_frobOver_lift j
  rw [quotient_ker_eq i j] at h2
  have ht : quotient j τ = 1 := h2 hτ
  rw [hj, hw, map_mul, ht, one_mul] at he
  obtain ⟨σ,hσ⟩ := quotient_conj j i
  obtain ⟨u,rfl⟩ := quotient_surjective i σ
  apply h1
  exact ⟨u, by rw [map_mul, map_mul, map_inv, ← hσ, he]⟩
theorem frequent {g : GalAbs ℚ} {P : GalAbs ℚ → Prop} (h : ∀ᶠ x in 𝓝 g, P x) :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ u, P (u * (ratPlace q).arithFrob * u⁻¹) := by
  have ht : Tendsto (g * ·) (𝓝 1) (𝓝 g) := by
    simpa using (continuous_id.const_mul g).tendsto (1 : GalAbs ℚ)
  obtain ⟨L,hL⟩ := exists_quotient_ker_subset (ht.eventually h)
  let : NumberField L := NumberField.of_module_finite ℚ _
  let : IsGalois ℚ L := L.isGalois
  apply (fq L.val (quotient L.val g)).mono
  rintro q ⟨u,hu⟩
  use u
  rw [← mul_inv_cancel_left g (u * _ * _)]
  apply hL
  change quotient L.val _ = 1
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact hu.symm
open Common
end CurveBSD.BSD.P1.Density
end
end
