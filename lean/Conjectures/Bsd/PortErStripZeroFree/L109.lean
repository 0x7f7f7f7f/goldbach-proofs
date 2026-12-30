import Conjectures.Bsd.PortErStripZeroFree.L103
import Conjectures.Bsd.PortErStripZeroFree.L105
import Conjectures.Bsd.PortErStripZeroFree.L106
import Conjectures.Bsd.PortErStripZeroFree.L108

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Purity/Induced.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Polynomial Matrix
open scoped Classical

theorem exists_rep {G : Type} [Group G] {H : Subgroup G} [H.FiniteIndex] {f : G → ℂ} (h : IsChar H f) : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (π : G →* Matrix n n ℂ) (Λ : Matrix n n ℂ →+ ℂ), (∀ σ, (π σ).trace = induce H ⊤ f σ) ∧ ∀ σ, Λ (π σ) = f σ := by
  have cl := h.mem_classes
  obtain ⟨d, ρ, rfl⟩ := h
  let E σ := if h : σ ∈ H then ρ ⟨σ, h⟩ else 0
  have tr (σ) : ∑ i, E σ i i = char ρ σ := by by_cases i : σ ∈ H <;> simp [E, char, i, trace]
  have R (σ) := existsUnique_reps (σ := σ) (relIndex_ne_zero H ⊤) trivial
  obtain ⟨o, ⟨mo, io⟩, -⟩ := R 1
  refine ⟨_, inferInstance, inferInstance, (compRingEquiv (reps H ⊤) (Fin d) ℂ).toMonoidHom.comp ⟨⟨fun σ => of fun a b => E (a.1⁻¹ * σ * b), ?_⟩, fun σ τ => ?_⟩,
    .mk' (fun A => ∑ i, A (⟨o, mo⟩, i) (⟨o, mo⟩, i)) fun _ _ => Finset.sum_add_distrib, fun σ => ?_,
    fun σ => (tr _).trans (congrFun (conjugate_of_mem cl (g := o) (by simpa using io)) σ)⟩
  · ext a b : 1
    obtain rfl | ne := eq_or_ne a b
    · simpa [E, -map_one] using! map_one ρ
    · have : a.1⁻¹ * b ∉ H := fun k => ne (Subtype.ext ((R b).unique ⟨a.2, k⟩ ⟨b.2, by simp⟩))
      simp [E, ne, this]
  · ext a c : 1
    obtain ⟨b, ⟨m, k⟩, u⟩ := R (σ⁻¹ * a)
    replace k : a.1⁻¹ * σ * b ∈ H := by simpa using inv_mem k
    rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨b, m⟩ fun b' ne => ?_]
    · have e : a.1⁻¹ * (σ * τ) * c = a.1⁻¹ * σ * b * (b⁻¹ * τ * c) := by simp [mul_assoc]
      simp only [of_apply, e]
      by_cases i : b⁻¹ * τ * c ∈ H <;> simp [E, H.mul_mem_cancel_left k, k, i, ← map_mul]
    · have : a.1⁻¹ * σ * b' ∉ H := fun k => ne (Subtype.ext (u _ ⟨b'.2, by simpa using inv_mem k⟩))
      simp [E, this]
  · rw [induce_apply, ← Finset.sum_coe_sort, trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => tr (a.1⁻¹ * σ * a)

theorem sum_coeff_eq_zero {H : Subgroup GalQ} [H.FiniteIndex] {f : GalQ → ℂ} (h : IsChar H f) {Q : ℤ[X]} {σ} (m : Q.Monic)
    (e : eigen (induce H ⊤ f) σ = Q.aroots ℂ) (a b) : ∑ j ∈ .range (Q.natDegree + 1), Q.coeff j • f (a * σ ^ j * b) = 0 := by
  obtain ⟨n, _, _, π, Λ, t, l⟩ := exists_rep h
  rw [eigen_eq (s := (π σ).charpoly.roots) fun j => by simpa [← t, aroots] using Arithmetic.trace_pow ℂ (π σ) j] at e
  have : aeval (π σ) Q = 0 := by
    rw [← aeval_map_algebraMap ℂ, (IsAlgClosed.splits _).eq_prod_roots_of_monic (m.map _), ← aroots, ← e,
      ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _), aeval_self_charpoly]
  have := congrArg (fun A => Λ (π a * A * π b)) this
  simpa only [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_zsmul, ← map_pow, ← map_mul, l,
    mul_zero, zero_mul, map_zero] using this

variable {k : IntermediateField ℚ Qbar} [NumberField k] {p ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {M : Coefs ℓ} {w : ℤ} {σ : GalQ}
  [Calculus] [IntegerFacts]

theorem exists_charpoly {S : GaloisData ⊥ ℓ} (ι) (g : S.Good p) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q.natDegree = S.r ∧ ¬(ℓ : ℤ) ∣ Q.coeff 0 ∧ ∀ σ, IsFrobMod p σ → eigen (S.char ι) σ = Q.aroots ℂ := by
  have f := (isFrobenius_frobOf g.prime).mod
  have m : frobOf p ^ 1 ∈ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by simp
  obtain ⟨Q, e, -⟩ := IntegerFacts.charpoly_pow g f m
  have mo : Q.Monic := monic_of_injective (RingHom.injective_int _) (e ▸ charpoly_monic _)
  refine ⟨Q, mo, by simp [← mo.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← e], ?_, fun σ h => ?_⟩
  · have := Traces.norm_det (S := S) ⟨_, m⟩
    rw [det_eq_sign_charpoly_coeff, e] at this
    exact Padic.norm_intCast_lt_one_iff.not.1 (Eq.not_lt (by simpa using this))
  · rw [eigen_congr ((g.isGood ι).frob_pow (isSystem_top S ι).isChar.mem_classes h f), ← pow_one (frobOf p), S.eigen_char ι ⟨_, m⟩, e,
      Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℤ ℂ)]

variable [Relations] [Cancellation ℓ]

theorem norm_eigen {S : GaloisData ⊥ ℓ} (h : OfWeight (S.char ι) w) (g : S.Good p) (f : IsFrobMod p σ) : ∀ z ∈ eigen (S.char ι) σ, ‖z‖ = radius p w := by
  intro z e
  obtain ⟨u, m, e⟩ := Multiset.mem_bind.1 ((S.isChar ι).eigen_eq_bind (σ := σ) (by simp) ▸ e)
  simpa using norm_map_eigen (j := 1) (z := z) m (h.of_mem (S.isChar ι) m) g f (by simp) (by simpa) 1

theorem exists_pure {S : GaloisData k ℓ} (of : M.IsModuleOfSystem S) (h : OfWeight (S.char ι) w) : ∃ Q, M.Pure (k.fixingSubgroup.index * S.r) (w / 2) Q ∧
    ∀ p σ, S.Good p → IsFrobMod p σ → eigen (induce k.fixingSubgroup ⊤ (S.char ι)) σ = (Q p).aroots ℂ := by
  obtain ⟨S', e, r, good⟩ := exists_induced S ι
  have h' : OfWeight (S'.char ι) w := e ▸ h.induce
  choose! Q mo deg unit roots using fun p (g : S'.Good p) => exists_charpoly ι g
  have G {p} (g : M.Good p) := good ((Links.coefs_good of).1 g)
  refine ⟨Q, ⟨fun g => mo _ (G g), fun g => r ▸ deg _ (G g), fun g => unit _ (G g), fun g => ?_, fun {p σ} g f => ?_⟩,
    fun p σ g f => e ▸ roots p (good g) σ f⟩
  · have f := (isFrobenius_frobOf g.prime).mod
    exact roots _ (G g) _ f ▸ norm_eigen h' (G g) f
  refine toLin'.map_eq_zero_iff.1 (LinearMap.ext_on_range M.span_f fun b => M.faithful _ fun a => PadicInt.coe_eq_zero.1 (ι.injective ?_))
  have t (j : ℕ) : (M.type 0 ᵥ* M.act a ⬝ᵥ (M.act σ ^ j) *ᵥ M.act b *ᵥ M.f : ℤ_[ℓ]) = S.f (a * σ ^ j * b) := by
    rw [← of]; simp [Coefs.form, dotProduct_mulVec, mul_assoc]
  simp only [toLin'_apply, aeval_eq_sum_range, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [zsmul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast, t]
  simpa [GaloisData.char] using sum_coeff_eq_zero (S.isChar ι) (mo p (G g)) (e ▸ roots p (G g) σ f.mod) a b

end GaussianFoundations.SlidingFunctions.Rankin
end
end

-- SlidingFunctions/Digits/Main.lean
section
namespace GaussianFoundations.SlidingFunctions

theorem exists_lead (L : Lin) [World L] [Motives.HasReadings L] (ℓ : ℕ) [Fact (1 < ℓ)] : ∃ R : Digits L ℓ, Nonempty (Lead R) :=
  let ⟨R⟩ := nonempty_digits L ℓ; ⟨R, R.nonempty_lead⟩

end GaussianFoundations.SlidingFunctions
end

-- Motives/Crossings/VanishingOnBands.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Sheaf Places Graphs MeasureTheory Set Metric
variable {Z : Flow} {a b d h t r x ξ : ℝ} {p : Nat.Primes} {A B P C₁ C₂ : Z → ℝ}
  {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {J : L.Place → ℝ}

theorem excAt_sup_indep {X Y Q : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (q : Bdl Q) (i : Indep Q X) (j : Indep Q Y) (a) :
    excessAtDepth X (Q ⊔ Y) v a = (1 - rk Q) * excessAtDepth X Y v a := by
  rw [excAt_eq x (Bdl.sup q y), excAt_eq x y, sheaf_sup_indep j q y, sup_left_comm, tail_sup ((apart_sheaf i).sup_right (apart_sheaf j)),
    tail_sheaf, sheafCorank_sheaf q, j.rk_sup]; simp; ring

variable (c : Curve L Z) [MovingDivisors c] [Graphs c]

def Kills (J : L.Place → ℝ) (B : Z → ℝ) (v : L.Place) (d : ℝ) : Prop := ∀ k : ℕ, mass B < k → excessUpToDepth (c.σ.van k J) (c.K k B) v d = 0

variable {c}

theorem Kills.eventually (h : Kills c J B v d) : ∀ᶠ k in atTop, excessUpToDepth (c.σ.van k J) (c.K k B) v d = 0 :=
  (tendsto_natCast_atTop_atTop.eventually_gt_atTop _).mono h

variable [GraphBoxes c]

theorem Kills.of_le (b : IsProfile B) {e : ℕ → ℝ} (t : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ k in atTop, excessUpToDepth (c.σ.van k J) (c.K k B) v d ≤ e k) :
    Kills c J B v d := fun j m => le_antisymm (ge_of_tendsto t (h.mp ((eventually_ge_atTop j).mono fun k l => le_trans <| by
  simpa only [c.σ.vanLaws.comap_widen] using excTo_widen (c := c) l b m (c.σ.van k J)))) (excessUpToDepth_nonneg ..)

theorem width_mul_excess_sections_van_le (f : Frame c) {X Y : L.Sub Unit} (x : f.Good X) (y : f.Good Y) (J : c.regulars) :
    f.factor.width * exc (f.factor.Γ X ⊔ f.factor.Γ Y) (f.factor.van J) ≤ lenMod J.1 (sheaf X ⊔ sheaf Y) := by
  have dom := Class.sup _ (f.dom_sheaf x) (f.dom_sheaf y)
  have le {X} (x : f.Good X) l := (f.Γ_eq x le_rfl rfl).trans_le (f.sec_mono (f.dom_sheaf x) dom l)
  grw [← c.σ.vanLaws.excess_le_lenMod (f.dom dom) J.2 f.k, ← f.mul_exc_put_put (f.off_Γ dom) (Class.left _ (f.off_van J.1)), f.place_left_eq_pack]
  exact mul_le_mul_of_nonneg_left (excess_mono₃ (sup_le (le x le_sup_left) (le y le_sup_right)) le_rfl) f.pos.le

theorem excess_vanishing_le (cr : Crossing c.square 0 A P) (hid : c.square.cross 0 A P ≤ ∫ v, c.crossLen A P v) (J : c.regulars)
    (bound : ∀ᵐ v, c.crossTail A P v (J.1 v) = 0) {H : GaussianFoundations.Rules.Factor c.square} (l : mass (0 + A + P) < H.width) (f : Frame c)
    (dis : Disjoint H.sites f.factor.sites) (wide : ∫ v, J.1 v ≤ f.factor.width) :
    f.factor.width * exc (f.factor.van J) (f.factor.Γ (H.K A) ⊔ f.factor.Γ (H.K P)) ≤ h1 ⊥ (H.K A ⊓ H.K P) f.factor.width := by
  obtain ⟨top, len, -⟩ := cr.plain H l
  have bA := H.bundle_kernel_of_finite cr.2; have bP := H.bundle_kernel_of_finite cr.3; have j : c.Regular J.1 := J.2
  have mod : height (sheaf (H.K A) ⊔ sheaf (H.K P)) ≤ (∫ v, J.1 v) - lenMod J.1 (sheaf (H.K A) ⊔ sheaf (H.K P)) := by
    refine le_of_mul_le_mul_left (len.trans_le (hid.trans_eq ?_)) H.width_pos
    rw [lenMod, ← integral_sub j.integrable (integrable_lenTo _ j.integrable), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bound, j.nonneg] with v z n
    simp [crossLen_eq cr.2.profile cr.3.profile z, crossTo, ← width_mul_tail_sub_cork_eq_crossTail H cr l, lenTo_eq _ v n, integral_const_mul, sheafCorank, top, -Hom.map_sup]
  have near := width_mul_excess_sections_van_le f ⟨⟨H.reg_K A, On.compl (H.on_K A) dis.symm⟩, bA⟩ ⟨⟨H.reg_K P, On.compl (H.on_K P) dis.symm⟩, bP⟩ J
  generalize f.factor = F at dis wide near ⊢
  have rv : _ = F.width - ∫ v, J.1 v := (F.rk_van J).trans (max_eq_left (sub_nonneg.2 wide))
  rw [Hom.map_sup, sat_sheaf bA, sat_sheaf bP] at top
  have r := congrArg (F.width * ·) (rk_sup_add_inf (F.Γ (H.K A)) (F.Γ (H.K P))); have r' := congrArg (F.width * ·) (rk_sup_add_inf (H.K A) (H.K P))
  simp only [mul_add] at r; simp only [top, rk_top, Nat.card_unique, Nat.cast_one] at r'
  rw [← F.Γ_inf, F.rk_Γ (H.K A), F.rk_Γ (H.K P), F.rk_Γ (H.K A ⊓ H.K P), h0_eq, h0_eq, h0_eq] at r
  rw [excess_swap₂]; linarith [height_sheaf_sup bA bP, h1_nonneg (isSubbundlePair_bot₂ bA) F.width, h1_nonneg (isSubbundlePair_bot₂ bP) F.width]

theorem kills_of_crossing (cr : Crossing c.square 0 A P) (hid : c.square.cross 0 A P ≤ ∫ v, c.crossLen A P v) (J : c.regulars)
    (bound : ∀ᵐ v, c.crossTail A P v (J.1 v) = 0) (b : c.square.Fin B) (q₁ : c.square.Fin C₁) (q₂ : c.square.Fin C₂) (pos : 0 < mass C₁)
    (f₁ : Fits c.square.box A C₁ B) (f₂ : Fits c.square.box P C₂ B) (n : 0 ≤ d) (van : c.Vanishes C₂ C₁ v d) : Kills c J.1 B v d := by
  obtain ⟨H, dis, l₁, l₂, l₃⟩ := ((wide_disjoint (C := c.square) c.σ.countable).and <| (wide_gt (mass (0 + A + P))).and <|
    (wide_gt (mass (C₁ ⊔ C₂))).and (wide_gt (mass C₁))).exists
  have m : 0 < 1 - rk (H.K C₁) := pos_of_mul_pos_right (by linarith [rk_K_eq H q₁.profile l₃.le]) H.width_pos.le
  have t := (((tendsto_h1 (isSubbundlePair_bot₂ (Bdl.inf (H.bundle_kernel_of_finite cr.2) (H.bundle_kernel_of_finite cr.3)))).comp tendsto_natCast_atTop_atTop).mul_const d).div_const (1 - rk (H.K C₁))
  rw [zero_mul, zero_div] at t
  refine .of_le b.profile t ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J.1 v)] with k p wide
  obtain ⟨f, rfl, dis'⟩ := Rules.exists_frame c p H.countable
  have e a : excessAtDepth (c.σ.van f.k J.1) (c.K f.k B) v a = f.factor.width * excessAtDepth (f.factor.van J) (f.factor.K B) v a :=
    (mul_div_cancel₀ _ f.pos.ne').symm.trans (congrArg _ (excAt_const f (c.σ.vanLaws.const _ J.1) (c.σ.vanLaws.on ..) b v a).symm)
  replace dis : Disjoint H.sites f.factor.sites := disjoint_union_right.2 ⟨dis.symm, dis'.symm⟩
  rw [le_div_iff₀ m]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (excess_vanishing_le cr hid J bound l₁ f dis wide) n)
  simp only [excessUpToDepth, e]
  generalize f.factor = F at dis ⊢
  have tri {P C} (p : c.square.Fin P) (q : c.square.Fin C) (f : Fits c.square.box P C B) : F.Γ (H.K P) ≤ H.K C ⊔ F.K B := by
    simpa using Factor.triangle dis p.1 q.profile b.profile f .zero .zero
  have z : excessUpToDepth (F.Γ (H.K A) ⊔ F.Γ (H.K P)) (H.K C₁ ⊔ F.K B) v d ≤ 0 := by
    grw [(Clean.of_sheaf (F.neutral_Γ _).1 (F.neutral_Γ _).1 (sheaf_sup (F.neutral_Γ _) (F.neutral_Γ _))).excTo_sup, excTo_of_le (tri cr.2 q₁ f₁),
      excTo_mono (tri cr.3 q₂ f₂) le_rfl, (Clean.of_sheaf (H.bundle_kernel_of_finite q₂) (F.bundle_kernel_of_finite b) (sheaf_sup_indep H.indep (H.bundle_kernel_of_finite q₂) (F.bundle_kernel_of_finite b))).excTo_sup,
      excTo_of_le (le_sup_right (b := F.K B)), excTo_mono le_rfl (le_sup_left (a := H.K C₁)), (vanishes_iff H q₁.profile q₂.profile l₂.le).1 van]; simp
  have le := excessUpToDepth_le (F.van J) (H.K C₁ ⊔ F.K B) (F.Γ (H.K A) ⊔ F.Γ (H.K P)) (H.K C₁ ⊔ F.K B) v n
  grw [z, excess_self₃] at le
  simp only [excessUpToDepth, excAt_sup_indep (F.neutral_van J).1 (F.bundle_kernel_of_finite b) (H.bundle_kernel_of_finite q₁) (On.indep (H.on_K _) (F.on_van J) dis) (On.indep (H.on_K _) (F.on_K _) dis),
    integral_const_mul] at le ⊢
  linarith [mul_le_mul_of_nonneg_left le F.width_pos.le]

theorem kills_band_of_short (l : Z.HasLength (c.stab v) r) (n : 0 ≤ h) {δ : ℝ} (q : 0 < δ) (k : ∀ a ≥ ξ, ∀ b ≤ a + δ, Kills c J (intervalSlab Z h a b) v d)
    (le : b ≤ ξ + r) : Kills c J (intervalSlab Z h ξ b) v d := by
  obtain ⟨i, lt⟩ := exists_lt_nsmul q (b - ξ)
  induction i generalizing b with
  | zero => exact k _ le_rfl _ (by simp at lt; linarith)
  | succ i ih =>
    refine (le_total ..).elim (k _ le_rfl _) fun _ => .of_le (isProfile_band n) tendsto_const_nhds ?_
    filter_upwards [(ih (b := b - δ) (by linarith) (by rw [succ_nsmul] at lt; linarith)).eventually, (k (b - δ) (by linarith) b (by simp)).eventually,
      K_band_eq_inf_of_adjacent (a := ξ) (s := b - δ) (b := b) n (by linarith) (by linarith) fun u m _ => l.short u m (by linarith)] with k h₁ h₂ h
    grw [h.2, h.1.excTo_inf, h₁, h₂, add_zero]

theorem Over.kills [Arith c] (o : Over c p v) (pt : 0 < t) (n : 0 ≤ h) (l : h ≤ x) (lt : x + h / Real.exp t < r) (le : b ≤ ξ + Real.log p) :
    Kills c (fun v => (c.κ v).real (level Z t) * r) (intervalSlab Z h ξ b) v ((x - h) * Real.exp ξ * (c.κ v).real (level Z t)) := by
  have nx := n.trans l; have nr : 0 < r := lt.trans_le' (by positivity); have := sub_nonneg.2 l
  have nd : 0 ≤ (x - h) * Real.exp ξ * (c.κ v).real (level Z t) := by positivity
  obtain ⟨g, w, lim⟩ := exists_outer (isCompact_level (Z := Z) (-t)) (by simpa using pt.ne')
  have q i := (w i).1.smul (t := Real.exp t * r) (by positivity)
  have key i : Kills c (fun v => ∫ z, ((Real.exp t * r) • g i) z ∂c.κ v) (intervalSlab Z h ξ b) v ((x - h) * Real.exp ξ * (c.κ v).real (level Z t)) := by
    obtain ⟨A, P, a, k, l₁, l₂, z, hid, bound⟩ := Inside.bound (c := c) (B := fun _ => h) (C := fun _ => x * Real.exp t)
      ⟨(q i).isOpen, ⟨isCompact_level 0, continuous_const, fun _ => n⟩, ⟨isCompact_level (-t), continuous_const, fun _ => by dsimp; positivity⟩,
        fun a (e : _ = _) b m => (binomial c).below n (div_nonneg (by positivity) (Z.exp_pos a).le) (by
          simp [Flow.exp, e, (w i).2 (a * b) (by simpa [e] using m)]; field_simp at lt; linarith)⟩ ((q i).4 · rfl)
    obtain ⟨δ, pδ, h₁, h₂⟩ := ((near_level (t := 0) a.2 (f := fun δ => δ + Real.exp δ * h) (by fun_prop) fun z (e : _ = _) => by
      simpa [Flow.adj, Flow.exp, e] using l₁ z⁻¹).and (near_level k.2 (f := fun δ => δ + (x - h) * Real.exp t + Real.exp (δ + t) * h) (by fun_prop)
        fun z m => by simp; linarith [l₂ z m])).exists_gt
    have n₂ : 0 ≤ δ + (x - h) * Real.exp t := by positivity
    refine kills_band_of_short o.length n pδ (fun s ge b le => ?_) le
    have fits {P : Z → ℝ} {η t} (p : 0 ≤ η) (k : ∀ z, |Z.pos z - -t| ≤ δ → η + Real.exp (δ + t) * h ≤ P z) :
        Fits c.square.box P (intervalSlab Z η (s - t) (s + δ - t)) (intervalSlab Z h s b) := fun y z => by
      simp only [intervalSlab_apply, Z.pos_mul]; split_ifs <;> try simp
      refine (binomial c).box p (mul_nonneg (inv_pos.2 (Z.exp_pos y)).le n) (le_trans ?_ (k y (by grind)))
      rw [Flow.exp, ← Real.exp_neg]; gcongr; grind
    refine kills_of_crossing ⟨.zero, a.1, k.1, z⟩ hid ⟨_, regular_within (q i)⟩ (c.isLocal.mono (bound · _ ·.1)) (square_finite_band c n) (square_finite_band c pδ.le)
      (square_finite_band c n₂) (by rw [mass_intervalSlab (by linarith)]; simp [pδ.ne']) (fits (t := 0) pδ.le (by simpa using h₁)) (fits n₂ h₂) nd
      ((o.crosses (h := (x - h) * Real.exp t * Real.exp ξ) (isOpenProfile_band pδ.le) (isOpenProfile_band n₂) pt.ne' (by positivity) fun θ _ e z p => ?_).of_le
        (by apply le_of_eq; field_simp))
    have := pos_mem_Ioo_of_band_ne_zero p.ne'
    grw [intervalSlab_le pδ.le, intervalSlab_apply, ite_eq_left (by rw [Z.pos_mul, Z.pos_inv]; grind), add_le_add_iff_left, div_le_iff₀ (Z.exp_pos z), Flow.exp]; gcongr; linarith
  intro k m
  have fin := c.crosses_total.radon.level pt.ne'
  have j := regular_real c (measurableSet_level t) fin nr.le
  have e : ∫ v, (c.κ v).real (level Z t) * r = Real.exp t * r * c.κTotal.real (level Z (-t)) := by
    rw [← integral_real c (measurableSet_level _) (c.crosses_total.radon.level (neg_ne_zero.2 pt.ne')), ← integral_const_mul]
    exact integral_congr_ae (c.isLocal.mono fun v h => by dsimp only; rw [← h.real_inv subset_rfl, level_inv]; ring)
  have to0 := (((lim _ c.crosses_total.radon).const_mul (Real.exp t * r)).sub_const (Real.exp t * r * c.κTotal.real (level Z (-t)))).mul_const
    ((x - h) * Real.exp ξ * (c.κ v).real (level Z t))
  rw [sub_self, zero_mul] at to0
  refine le_antisymm (ge_of_tendsto' to0 fun i => ?_) (excessUpToDepth_nonneg ..)
  have j' := regular_within (c := c) (q i)
  refine (excessUpToDepth_le _ _ _ (c.K k (intervalSlab Z h ξ b)) v nd).trans ((congrArg (· + _) (key i k m)).trans_le ?_)
  grw [excess_self₃, zero_add, add_zero, c.σ.vanLaws.exc_le j j', ← e, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ((integral_congr_ae ?_).trans ((integral_sub j'.integrable j.integrable).trans
    (congrArg (· - _) (integral_total (c.crosses_total.radon.integrable (q i))).2.2.symm)))) nd
  filter_upwards [c.isLocal] with v h
  refine max_eq_left (sub_nonneg.2 (le_trans ?_ (setIntegral_le_integral (s := level Z (-t)) (h.radon.integrable (q i)) (.of_forall (q i).3))))
  rw [setIntegral_congr_fun (g := fun _ => Real.exp t * r) (measurableSet_level _) fun z m => by simp [(w i).2 z m], ← h.real_inv subset_rfl, level_inv]
  simp [mul_assoc]

end GaussianFoundations.Crossings
end
end

-- Motives/Crossings/Ergodic.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Sheaf Places Graphs MeasureTheory Set Lin.Sub
variable {Z : Flow} {r ε : ℝ} {p : Nat.Primes} {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {ι κ : Type} [Finite ι] [Finite κ]
  {X V W : L.Sub ι} {f : Mat ι κ} (c : Curve L Z)

def Plain : Class L where
  Mem X := c.Alg X ∧ Bdl X ∧ ∀ u, Z.pos u = 0 → c.tr u X = X
  top := ⟨Class.top _, Class.top _, by simp⟩
  inf h k := ⟨Class.inf _ h.1 k.1, Class.inf _ h.2.1 k.2.1, fun u e => by rw [(c.tr u).map_inf h.1 k.1, h.2.2 u e, k.2.2 u e]⟩
  map h := ⟨Class.map _ h.1, Class.map _ h.2.1, fun u e => by rw [(c.tr u).map_map _ h.1, h.2.2 u e]⟩
  comap h := ⟨Class.comap _ h.1, Class.comap _ h.2.1, fun u e => by rw [(c.tr u).map_comap _ h.1, h.2.2 u e]⟩

def Small (f : Mat ι κ) (X : L.Sub ι) (v : L.Place) (r : ℝ) : Prop := ∀ t : ℚ, rk ((val v (c.tr (Z.real t) X)).map f) ≤ r

variable {c} in
theorem exists_off (x : Plain c X) (f : Mat ι κ) :
    ∃ Y, Plain c Y ∧ On c.σ.sitesᶜ Y ∧ rk (Y.map f) = rk (X.map f) ∧ ∀ u v, rk ((val v (c.tr u Y)).map f) = rk ((val v (c.tr u X)).map f) := by
  obtain ⟨S, n, o⟩ := Site.exists_large (eventually_on X)
  obtain ⟨g, d⟩ := Site.exists_disjoint n c.σ.countable
  exact ⟨perm g X, ⟨c.alg_perm.2 x.1, by simpa using x.2.1, by simpa using x.2.2⟩, On.compl (On.image o g) d,
    by rw [← Hom.map_map, Emb.rk_eq], fun u v => by rw [c.tr_perm, val_perm, ← Hom.map_map, Emb.rk_eq]⟩

variable [MovingDivisors c] [Graphs c]

def Exact (v : L.Place) : Prop :=
  ∀ k B C, IsProfile B → IsProfile C → excessAtDepth (c.K k B) (c.K k C) v 0 = exc (val v (c.K k B)) (val v (c.K k C))

theorem ae_exact : ∀ᵐ v, Exact c v := ae_all_iff.2 fun k => ae_excAt_val <| by
  obtain ⟨T, f, e⟩ : ∃ (T : Type) (f : T → Z → ℝ), range f = {φ | IsProfile φ} := ⟨_, _, Subtype.range_coe⟩
  have p t : IsProfile (f t) := e.le ⟨t, rfl⟩
  let _ : PseudoMetricSpace T := .induced (fun t => (p t).integrable.toL1 _) inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ _
  rw [← e, ← range_comp]
  refine TopologicalSpace.isSeparable_range (LipschitzWith.mk_one fun t t' => (c.dist_K_le (p t) (p t') k).trans_eq ?_).continuous
  change _ = dist (Integrable.toL1 _ _) (Integrable.toL1 _ _)
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

variable {c} [GraphBoxes c]

theorem Small.eventually_excess_band_le (s : Small c f X v r) (ex : Exact c v) (x : Plain c X) (o : On c.σ.sitesᶜ X) (hε : 0 < ε) : ∃ h > 0, ∀ ℓ ≥ 0,
    (∀ u ∈ c.stab v, |Z.pos u| < ℓ → Z.pos u = 0) → ∀ᶠ k in atTop,
      exc (val v ((c.σ.Γ k (sheaf X)).map (f.right _))) ((val v (c.K k (intervalSlab Z h 0 ℓ))).left κ) ≤ (r + ε) * (ℓ * h) := by
  replace s t : rk ((val v (c.tr (Z.real t) X)).map f) ≤ r := Rat.denseRange_cast.induction_on t (isClosed_le
    (continuous_rk.comp' <| (continuous_map f).comp' <| (val v).continuous.comp' <| (c.continuous_tr X).comp' Z.continuous_real) continuous_const) s
  obtain ⟨δ, q, drift⟩ := c.exists_drift_le x.1 hε
  have pr {a b} := isProfile_band (Z := Z) (a := a) (b := b) q.le
  have one {a b} (l : a ≤ b) (l' : b ≤ a + δ) k :
      exc (val v ((c.σ.Γ k (sheaf X)).map (f.right _))) ((val v (c.K k (intervalSlab Z δ a b))).left κ) ≤ (r + ε) * ((b - a) * δ) := by
    have h := c.exc_sections_le_of_drift_le x.1 (c.alg_tr (Z.real a) x.1) x.2.1 o (c.on_tr _ o) (pr (a := a) (b := b)) (ε := ε) (fun σ p => by
      have := pos_mem_Ioo_of_band_ne_zero p.ne'
      rw [c.tr_tr, ← Z.real_mul_phase (_ * _), Z.real_comm, ← c.tr_tr, x.2.2 _ (Z.pos_phase _)]
      exact drift _ (by rw [← Z.real_zero, Z.dist_real]; simp; grind) _ (intervalSlab_le q.le)) k
    replace h := (excess_map_le₃ (f.right _) ..).trans (((val v).excess_spec_le ..).trans h)
    have i := On.indep_compl (c.on_K k (intervalSlab Z δ a b)) (c.on_tr (Z.real a) o)
    have le (U : (Fib v).Sub (Fin k)) : (U.left ι).map (f.right _) ≤ U.left κ := map_le_iff.2 fun x m => mem_comap.2 <| mem_left.2 fun j => by
      convert f.app_mem (x := fun i a => x (a, i)) (mem_left.1 m) j with a
      simpa using f.app_natural (Pi.evalAddMonoidHom _ a) (fun i a => x (a, i)) j
    grw [← val_map v _ (c.C.neutral (c.σ.const_Γ ..)), val_left_sup_right v i, Lin.Sub.map_sup, ← right_map, ← excess_mono₃ le_rfl (sup_le_sup (le _) le_rfl), ← mass, mass_intervalSlab l] at h
    grw [excess_triangle₄, h, excess_of_ge₂ le_sup_left, rk_left_sup_right (On.indep_compl (on_val v (c.on_K ..)) (Class.map _ (on_val v (c.on_tr _ o)))), rk_left,
      Spec.rk_eq, Nat.card_fin]
    have : k - rk (c.K k (intervalSlab Z δ a b)) ≤ (b - a) * δ := by rw [c.rk_K pr, ← mass, mass_intervalSlab l]; grind
    linarith [mul_le_mul this (s a) (rk_nonneg _) (mul_nonneg (sub_nonneg.2 l) q.le)]
  refine ⟨δ, q, fun ℓ n short => ?_⟩
  obtain ⟨i, lt⟩ := exists_lt_nsmul q ℓ
  induction i generalizing ℓ with
  | zero => simp at lt; linarith
  | succ i ih =>
    obtain l | l := le_total ℓ δ; exact .of_forall (by simpa using one n (by simpa))
    filter_upwards [ih (ℓ - δ) (by linarith) (fun u m _ => short u m (by linarith)) (by rw [succ_nsmul] at lt; linarith),
      K_band_eq_inf_of_adjacent (c := c) (v := v) q.le (sub_nonneg.2 l) (sub_le_self _ q.le) (by simpa)] with k h cl
    have e : val v (c.K k (intervalSlab Z δ 0 ℓ)) = val v (c.K k (intervalSlab Z δ 0 (ℓ - δ))) ⊓ val v (c.K k (intervalSlab Z δ (ℓ - δ) ℓ)) :=
      cl.2 ▸ eq_of_le_of_rk_le (Lax.inf_le ..) (by simpa only [Clean, ex k _ _ pr pr, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, sub_le_sub_iff_left] using cl.1)
    grw [e, left_inf, excess_inf_le₂, h, one (sub_le_self _ q.le) (by simp)]; linarith

theorem Small.periodic (s : Small c f X v r) (ex : Exact c v) (x : Plain c X) (top : X.map f = ⊤) (l : r < Nat.card κ) : ∃ u ∈ c.stab v, Z.pos u ≠ 0 := by
  replace top := congrArg rk top
  wlog o : On c.σ.sitesᶜ X generalizing X
  · obtain ⟨Y, y, o, e, e'⟩ := exists_off x f; exact this (by simpa only [Small, e']) y (e.trans top) o
  by_contra! no
  have pos := half_pos (sub_pos.2 l)
  obtain ⟨h, q, all⟩ := s.eventually_excess_band_le ex x o pos
  obtain ⟨ℓ, n, big⟩ := ((eventually_ge_atTop 0).and (((tendsto_id.atTop_mul_const q).const_mul_atTop pos).eventually_gt_atTop (H1 ⊥ (sheaf X) 0))).exists
  obtain ⟨k, le, wide⟩ := ((all ℓ n fun u m _ => no u m).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (ℓ * h))).exists
  have := c.σ.le_rk_map_Γ f (c.σ.dom_sheaf (c.reg_of_alg x.1) o) le_rfl k.cast_nonneg
  replace le := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl le)
  rw [Spec.rk_eq, rk_left, Spec.rk_eq, c.rk_K (isProfile_band q.le), ← mass, mass_intervalSlab n, max_eq_left (by linarith)] at le
  rw [sat_sheaf x.2.1, top, rk_top] at this; dsimp at big; linarith

variable [Arith c]

theorem Small.ae (s : Small c f X v r) (ex : Exact c v) (x : Plain c X) (ov : Over c p v) (ge : ∀ᵐ w, r ≤ rk ((val w X).map f)) :
    ∀ᵐ w, 0 < c.ord p w → rk ((val w X).map f) ≤ r := by
  wlog o : On c.σ.sitesᶜ X generalizing X
  · obtain ⟨Y, y, o, -, e⟩ := exists_off x f
    have e' := e 1; simp only [c.tr_one] at e'
    simpa only [e'] using this (by simpa only [Small, e]) y (by simpa only [e']) o
  have P := log_pos p; have nr := (rk_nonneg _).trans (s 0)
  have int {J : L.Place → ℝ} (i : Integrable J) : Integrable fun w => J w * (rk ((val w X).map f) - r) := by
    simpa only [mul_sub] using (integrable_mul_rk f i X).sub' (i.mul_const r)
  have n : 0 ≤ᵐ[volume] fun w => c.ord p w * (rk ((val w X).map f) - r) := ge.mono fun w l => mul_nonneg (ord_nonneg ..) (sub_nonneg.2 l)
  refine ((integral_eq_zero_iff_of_nonneg_ae n (int (integrable_ord c p))).1 (le_antisymm ?_ (integral_nonneg_of_ae n))).mono
    fun w z p => sub_nonpos.1 (nonpos_of_mul_nonpos_right z.le p)
  refine le_of_forall_mul (2 * (1 + 2 * Nat.card κ)) fun ε hε => ?_
  obtain ⟨h, q, all⟩ := s.eventually_excess_band_le ex x o hε
  obtain ⟨j, one, lt⟩ := ((eventually_ge_atTop 1).and (((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const P)).const_div_atTop h).eventually (gt_mem_nhds (mul_pos hε q)))).exists
  have pj : 0 < j * Real.log p := by positivity
  have half {w} (l : c.IsLocal w (c.κ w)) : Real.log p * c.ord p w ≤ 2 * (c.κ w).real (level Z (j * Real.log p)) := by
    rw [log_mul_ord]
    refine (le_or_gt _ 0).elim (·.trans (by positivity)) fun pos => ?_
    have := le_level l.1 ((two_le p).trans (exp_log p).ge) (mul_inv_cancel₀ pos.ne').ge one
    rwa [← mul_assoc, le_mul_inv_iff₀ pos, one_mul, mul_comm] at this
  have kills := ov.kills (x := h + ε * h) (r := h + 2 * ε * h) pj q.le (by simp; positivity) (by dsimp at lt; linarith) (zero_add _).ge
  have reg := regular_real c (t := h + 2 * ε * h) (measurableSet_level _) (c.crosses_total.radon.level pj.ne') (by positivity)
  have deg : ∫ w, (c.κ w).real (level Z (j * Real.log p)) * (h + 2 * ε * h) = Real.log p * (h + 2 * ε * h) := by
    rw [integral_mul_const, integral_level c p (by omega)]
  have lo := integral_mono_ae ((int (integrable_ord c p)).const_mul (Real.log p * h / 2)) (int reg.integrable) (by
    filter_upwards [c.isLocal, ge] with w l ge
    rw [← mul_assoc]; gcongr ?_ * _
    nlinarith [half l, mul_pos hε q, measureReal_nonneg (μ := c.κ w) (s := level Z (j * Real.log p))])
  obtain ⟨J, e⟩ : ∃ J : L.Place → ℝ, ∀ w, (c.κ w).real (level Z (j * Real.log p)) * (h + 2 * ε * h) = J w := ⟨_, fun _ => rfl⟩
  simp only [e] at kills reg deg lo
  have dom := c.σ.dom_sheaf (c.reg_of_alg x.1) o
  have mid : ∫ w, J w * rk ((val w X).map f) ≤ lenMod J ((sheaf X).map f) := integral_mono_ae (integrable_mul_rk f reg.integrable X)
    (integrable_lenTo _ reg.integrable) (reg.nonneg.mono fun w (n : 0 ≤ J w) => by dsimp only; grw [← le_lenTo _ w n, tail_le_share, share_map _ _ x.2.1, sub_sub_cancel])
  suffices lenMod J ((sheaf X).map f) - (r + ε + 2 * ε * Nat.card κ) * (Real.log p * h) ≤ 0 + 0 by
    rw [integral_const_mul] at lo
    conv_rhs at lo => simp only [mul_sub]; rw [integral_sub (integrable_mul_rk f reg.integrable X) (reg.integrable.mul_const r), integral_mul_const, deg]
    exact le_of_mul_le_mul_left (by linarith [show 0 ≤ Real.log p * ε * h * r by positivity]) (mul_pos P q)
  refine ge_of_tendsto ((c.σ.tendsto_excess_sections_map f dom).add ((tendsto_H1 (bot_le (a := (sheaf X).map f))).comp
    (tendsto_atTop_add_const_right _ (-∫ w, J w) tendsto_natCast_atTop_atTop))) ?_
  filter_upwards [all _ P.le ov.length.short, kills.eventually, tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log p * h)] with k le z wide
  have pos := pos_of_mul_pos_right ((mul_pos P (ov.ord_pos ov.length)).trans_le (half ov.1)) two_pos.le
  replace z := (excess_val_le_excessAt ..).trans (excTo_eq_zero.1 z 0 ⟨le_rfl, by rw [add_sub_cancel_left]; positivity⟩).le
  replace z : exc (val v (c.K k (intervalSlab Z h 0 (Real.log p)))) (val v (c.σ.van k J)) ≤ 2 * ε * (Real.log p * h) := by
    rw [excess_swap₂, Spec.rk_eq, Spec.rk_eq, c.σ.vanLaws.rk_eq reg, deg, c.rk_K (isProfile_band q.le), ← mass, mass_intervalSlab P.le, max_eq_left (by linarith)]
    grw [← le_max_left]; linarith
  have : exc ((c.σ.Γ k (sheaf X)).map (f.right _)) ((c.σ.van k J).left κ) ≤ (r + ε) * (Real.log p * h) + Nat.card κ * (2 * ε * (Real.log p * h)) := by
    grw [← le, ← z, ← excess_left₂, ← excess_triangle₄, ← Lax.map_left, exc, exc,
      ← val_sup v (Class.map _ (c.C.neutral (c.σ.const_Γ ..))) (Class.left _ (c.C.neutral (c.σ.vanLaws.const ..))), Spec.rk_eq, Spec.rk_eq]
  grw [c.σ.vanLaws.lenMod_le (Class.map _ dom) reg k, excess_triangle₄ _ ((c.σ.Γ k (sheaf X)).map (f.right _)) ((c.σ.van k J).left κ), this]
  simp only [Function.comp, ← sub_eq_add_neg]; linarith

def less (f : Mat ι Unit) (W V : L.Sub ι) (v : L.Place) : ℝ := ((law ((sheaf W).map f) v).prod (law ((sheaf V).map f) v)).real {e | e.1 < e.2}

theorem ae_le_less (f : Mat ι Unit) (w : Plain c W) (u : Plain c V) (i : Indep V W) (le : ∀ v, less f W V v ≤ r) : ∀ᵐ v, Over c p v →
    (∀ t : ℚ, r ≤ less f (c.tr (Z.real t) W) (c.tr (Z.real t) V) v) → ∀ᵐ v, 0 < c.ord p v → r ≤ less f W V v := by
  have e z : ∀ᵐ v, rk ((val v (c.tr z (W.prod V ⊓ .ker (f.comp .snd - f.comp .fst)))).map .fst) = rk W - less f (c.tr z W) (c.tr z V) v := by
    have b := (c.bundle_translate_and_height w.1 w.2.1 z).1; have b' := (c.bundle_translate_and_height u.1 u.2.1 z).1
    obtain ⟨S, o, o'⟩ := i
    have m := Bdl.inf (Bdl.prod b b') (Bdl.comap (f := f.comp .snd - f.comp .fst) Bdl.bot)
    rw [(c.tr z).map_inf (Class.prod _ w.1 u.1) (Class.comap _ (Class.bot _)), (c.tr z).map_prod w.1 u.1, c.tr_const (Class.comap _ (Class.bot _))]
    filter_upwards [tail_inf_comap f b (Lies.apart_compl (Class.map (f := f) _ (lies_sheaf (c.on_tr z o))) (lies_sheaf (c.on_tr z o'))),
      ae_tail_zero (sheaf (c.tr z W) ⊓ ((sheaf (c.tr z V)).map f).comap f)] with v h k
    have := share_map v .fst m
    rw [sheaf_inf (Bdl.prod b b') (Bdl.comap Bdl.bot), sheaf_prod b b', sheaf_ker, show Lin.Sub.map _ _ = sheaf (c.tr z W) ⊓ ((sheaf (c.tr z V)).map f).comap f by
      apply Lin.Sub.ext; intro; simp [(Equiv.sumArrowEquivProdArrow ..).exists_congr_left, sub_eq_zero]; grind] at this
    rw [c.rk_tr] at h; rw [less]; linarith
  filter_upwards [ae_all_iff.2 fun t : ℚ => e (Z.real t), ae_exact c] with v h ex o l
  specialize e 1; simp only [c.tr_one] at e
  filter_upwards [e, Small.ae (fun t => (h t).trans_le (sub_le_sub_left (l t) _)) ex (Class.inf _ (Class.prod _ w u) (Class.comap _ (Class.bot _))) o
    (e.mono fun v e => e ▸ sub_le_sub_left (le v) _)] with v e k p
  linarith [k p]

end GaussianFoundations.Crossings
end
end

-- Motives/Crossings/Uniqueness.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Sheaf Places Graphs MeasureTheory Set Lin.Sub
open scoped ENNReal
variable {Z : Flow} {a s x ε : ℝ} {p : Nat.Primes} {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {X Y : L.Sub Unit} {j : ℕ}
  {J : L.Place → ℝ}

theorem less_bounds (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : ℝ≥0∞) :
    (1 - μ.real (Ioi a)) * ν.real (Ioi a) ≤ (μ.prod ν).real {e | e.1 < e.2} ∧
      (μ.prod ν).real {e | e.1 < e.2} ≤ (1 - μ.real (Ioi a)) * ν.real (Ioi 0) + μ.real (Ioi a) * ν.real (Ioi a) := by
  simp only [← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi, ← measureReal_prod_prod]
  refine ⟨measureReal_mono fun e m => m.1.out.trans_lt m.2, .trans (measureReal_mono fun e m => ?_) (measureReal_union_le ..)⟩
  exact (le_or_gt e.1 a).imp (⟨·, m.out.bot_lt⟩) fun l => ⟨l, mem_Ioi.2 (lt_trans l m.out)⟩

theorem map_prod_sheaf (x : Bdl X) (y : Bdl Y) : (sheaf (X.prod Y)).map (.fst + .snd) = sheaf X ⊔ sheaf Y := by rw [sheaf_prod x y, ← Lin.Sub.sup_eq_map]

variable (c : Curve L Z)

structure Tight (x : ℝ) (X Y : L.Sub Unit) : Prop where
  left : Plain c X
  right : Plain c Y
  sup_eq : X ⊔ Y = ⊤
  lt : height (sheaf X ⊔ sheaf Y) < (1 - rk Y) * x

variable {c} [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem tr_disc (F : GaussianFoundations.Rules.Factor c.square) {h δ t} (n : 0 ≤ h) (u) : c.tr u (F.K (disc Z h δ t)) = F.K (disc Z h δ (Z.pos u + t)) :=
  (F.tr_K (isProfile_band n) u).trans (by rw [shift_band_eq, disc]; ring_nf)

variable [Arith c]

theorem plain_disc (F : GaussianFoundations.Rules.Factor c.square) {h δ t} (n : 0 ≤ h) : Plain c (F.K (disc Z h δ t)) :=
  ⟨F.alg_K _, F.bundle_kernel_of_finite (square_finite_band c n), fun u e => by rw [tr_disc F n, e, zero_add]⟩

omit [Arith c] in
theorem less_mem (F : GaussianFoundations.Rules.Factor c.square) {B C} (b : c.square.Fin B) (q : c.square.Fin C) (m : mass B + mass C ≤ F.width) (x : Bdl X) (y : Bdl Y) (v a) :
    less (.fst + .snd) ((F.K C).prod (F.K B)) (X.prod Y) v ∈
      Icc ((1 - c.crossTail B C v a / F.width) * (1 - rk Y - excessAtDepth X Y v a)) (1 - rk Y - c.crossTail B C v a / F.width * excessAtDepth X Y v a) := by
  have e₁ : tail (sheaf (F.K C) ⊔ sheaf (F.K B)) v a = c.crossTail B C v a / F.width := by
    have := excAt_kernel F b.profile q.profile (by linarith [mass_sup_add_inf b.profile q.profile, mass_nonneg (b.profile.inf q.profile)]) v a
    rw [excAt_eq (F.bundle_kernel_of_finite q) (F.bundle_kernel_of_finite b), Nat.card_unique, Nat.cast_one] at this
    exact eq_div_of_mul_eq F.width_pos.ne' (by linarith [rk_K_eq F b.profile (by linarith [mass_nonneg q.profile])])
  have e₂ a : tail (sheaf X ⊔ sheaf Y) v a = 1 - rk Y - excessAtDepth X Y v a := by simp [excAt_eq x y]
  have := less_bounds (law (sheaf (F.K C) ⊔ sheaf (F.K B)) v) (law (sheaf X ⊔ sheaf Y) v) (.ofReal a)
  rw [← ENNReal.ofReal_zero, ← tail, ← tail, ← tail, e₁, e₂, e₂] at this
  rw [less, map_prod_sheaf (F.bundle_kernel_of_finite q) (F.bundle_kernel_of_finite b), map_prod_sheaf x y]
  exact ⟨this.1, by linarith [this.2, mul_nonneg (sub_nonneg.2 (e₁.ge.trans (tail_le_one ..))) (excAt_nonneg X Y v 0)]⟩

theorem Tight.hasLength (T : Tight c x X Y) (ex : Exact c v) (dvd : ∀ u ∈ c.stab v, ∃ n : ℤ, Z.pos u = n * Real.log p) {a : ℚ → ℝ}
    (h : ∀ t : ℚ, excessAtDepth (c.tr (Z.real t) X) (c.tr (Z.real t) Y) v (a t) = 0) : Z.HasLength (c.stab v) (Real.log p) := by
  obtain ⟨u, m, nz⟩ := Small.periodic (X := X.prod Y) (r := rk Y) (f := .fst + .snd) (fun t => by
    rw [(c.tr _).map_prod T.1.1 T.2.1, Lax.map_prod, ← Lin.Sub.sup_eq_map]
    simpa [exc] using (excess_val_le_excessAt ..).trans (h t).le) ex ((Plain c).prod T.left T.right :) (by rw [← Lin.Sub.sup_eq_map, T.sup_eq])
    (by simpa using (rk_le_one Y).lt_of_ne fun e => T.lt.not_ge (by simp [e]))
  obtain ⟨ℓ, l⟩ := exists_hasLength (t := 1 / 2 * Real.log p) (c.isClosed_stab v) m nz fun u m e => by
    obtain ⟨n, k⟩ := dvd u m
    have : (2 * n : ℝ) = 1 := by linarith [mul_right_cancel₀ (log_pos p).ne' (e.symm.trans k)]
    norm_cast at this; omega
  obtain ⟨r, rfl⟩ := exists_prime l; obtain ⟨u, m, e⟩ := l.mem; obtain ⟨n, k⟩ := dvd u m
  exact prime_eq (p := r) (q := p) (n := n) one_ne_zero (by simp [← e, k]) ▸ l

theorem Tight.le (T : Tight c (x * Real.log p) X Y) : ∀ᵐ v, (∀ u ∈ c.stab v, ∃ n : ℤ, Z.pos u = n * Real.log p) →
    ∀ d, (∀ t : ℚ, excessUpToDepth (c.tr (Z.real t) X) (c.tr (Z.real t) Y) v (d * Real.exp t) = 0) → d ≤ Real.log p * c.ord p v * x := by
  have P := log_pos p; have bX := T.1.2.1; have bY := T.2.2.1
  have px := pos_of_mul_pos_left (pos_of_mul_pos_right ((height_nonneg _).trans_lt T.lt) (sub_nonneg.2 (rk_le_one _))) P.le
  have ev {f : ℝ → ℝ} {a b} (l : f a < b) (h : Continuous f) := h.continuousAt.eventually (gt_mem_nhds l)
  obtain ⟨y, lt, py, big⟩ := ((lt_mem_nhds px).and (((tendsto_id.mul_const _).const_mul _).eventually (lt_mem_nhds T.lt))).exists_lt
  obtain ⟨δ, q, l₁, l₂⟩ := ((ev (f := (2 * ·)) (a := 0) (b := Real.log p / 2) (by simpa) (by fun_prop)).and
    (ev (f := fun δ => Real.exp δ * (δ + (δ + y * Real.exp δ))) (b := x) (by simpa) (by fun_prop))).exists_gt
  have n : 0 ≤ δ + y * Real.exp δ := by positivity
  obtain ⟨F, wide, o, o'⟩ := ((wide_gt (C := c.square) (2 * δ * (δ + (δ + y * Real.exp δ)))).and ((wide_off X).and (wide_off Y))).exists
  have pA := plain_disc F (δ := δ) (t := Real.log p) n; have pB := plain_disc F (δ := δ) (t := 0) q.le
  have key t := less_mem F (square_finite_band c (a := t - δ) (b := t + δ) q.le) (square_finite_band c (a := t + Real.log p - δ) (b := t + Real.log p + δ) n)
    (by rw [mass_intervalSlab, mass_intervalSlab] <;> linarith) (c.bundle_translate_and_height T.1.1 bX (Z.real t)).1 (c.bundle_translate_and_height T.2.1 bY (Z.real t)).1
  have zero v a := (key 0 v a).2
  simp only [Z.real_zero, c.tr_one, zero_add (Real.log p)] at zero
  have i := On.indep_compl ((On F.sites).prod (F.on_K (disc Z (δ + y * Real.exp δ) δ (Real.log p))) (F.on_K (disc Z δ δ 0)) :) ((On F.sitesᶜ).prod o o' :)
  have le v := (zero v 0).trans (sub_le_self _ (mul_nonneg (div_nonneg (crossTail_nonneg (isProfile_band q.le) (isProfile_band n)) F.width_pos.le) (excAt_nonneg ..)))
  have all := ae_le_less (p := p) _ ((Plain c).prod pA pB :) ((Plain c).prod T.left T.right :) i.symm le
  simp only [(c.tr _).map_prod pA.1 pB.1, (c.tr _).map_prod T.1.1 T.2.1, tr_disc F n, tr_disc F q.le, Z.pos_real, add_zero] at all
  filter_upwards [c.isLocal, ae_exact c, all] with v loc ex all dvd d h
  by_contra! gt
  have := ord_nonneg c p v
  replace h (t : ℚ) := excTo_eq_zero.1 (h t) (Real.log p * c.ord p v * x * Real.exp t) ⟨by positivity, by gcongr⟩
  have ov : Over c p v := ⟨loc, T.hasLength ex dvd h⟩
  replace all := all ov fun t => le_trans (by
    have := bound_disc (t := t) loc.1 q.le n l₁ (half_lt_self P) l₂
    rw [ov.real_Ioo ⟨half_pos P, half_le_self P.le⟩, ← mul_assoc] at this
    simp [this, h]) (key t v (Real.log p * c.ord p v * x * Real.exp t)).1
  have reg := regular_ord c p (mul_pos py P).le
  have z : excMod ((y * Real.log p) • c.ord p) X Y = 0 := integral_eq_zero_of_ae <| by
    filter_upwards [all, c.isLocal] with v le loc
    refine excTo_eq_zero.2 fun a m => le_antisymm ?_ (excAt_nonneg ..)
    have := (le (pos_of_mul_pos_right (m.1.trans_lt m.2) (mul_pos py P).le)).trans (zero v a)
    have e := vanishes_disc (δ := δ) (t := 0) loc.1 q.le py.le P.ne' a ⟨m.1, m.2.trans_eq (by simp [← log_mul_ord]; ring)⟩
    rw [zero_add] at e
    rw [e, mass_intervalSlab (by linarith), le_sub_self_iff] at this
    exact nonpos_of_mul_nonpos_right this (by simp [F.width_pos, q])
  have := ht_add_le_height reg.integrable (sheaf X ⊔ sheaf Y)
  rw [excMod_eq reg.integrable reg.nonneg bX bY] at z
  simp [bX, bY, T.3, integral_const_mul, integral_ord] at this z big; linarith

variable (c)

theorem tight_disc (pos : 0 < s) (lt : c.κTotal.real (level Z s) < x) : ∀ᶠ δ in 𝓝[>] 0, mass (disc Z (δ + Real.exp δ) δ s) < 1 / 2 ∧
    mass (disc Z δ δ 0) < 1 / 2 ∧ Tight c x (c.kernel 1 (disc Z (δ + Real.exp δ) δ s)) (c.kernel 1 (disc Z δ δ 0)) := by
  have fin {r} (l : r < s) : c.κTotal (Z.pos ⁻¹' Ioo (s - r) (s + r)) ≠ ∞ :=
    measure_ne_top_of_subset (preimage_mono Ioo_subset_Icc_self) (c.crosses_total.finite (Z.isCompact_setOf_pos_mem_Icc ..) (by simp [l.not_ge])).ne
  have t := tendsto_measure_thickening_of_isClosed (μ := c.κTotal.map Z.pos) (s := {s})
  simp only [Metric.thickening_singleton, Real.ball_eq_Ioo, Measure.map_apply Z.measurable_pos measurableSet_Ioo,
    Measure.map_apply Z.measurable_pos (.singleton s)] at t
  replace t := (ENNReal.tendsto_toReal (c.crosses_total.radon.level pos.ne')).comp (t ⟨_, half_pos pos, fin (half_lt_self pos)⟩ isClosed_singleton)
  obtain ⟨r, lt, pr, l⟩ := ((t.eventually (gt_mem_nhds lt)).and (Ioo_mem_nhdsGT pos)).exists
  have ev (f : ℝ → ℝ) {a b} (l : f a < b) (h : Continuous f) := h.continuousAt.eventually (gt_mem_nhds l)
  obtain ⟨y, one, lt⟩ := (ev (c.κTotal.real (Z.pos ⁻¹' Ioo (s - r) (s + r)) * ·) ((mul_one _).trans_lt lt) (by fun_prop)).exists_gt
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [ev (2 * ·) (a := 0) (b := r) (by simpa) (by fun_prop), ev (fun δ => Real.exp δ * (δ + (δ + Real.exp δ))) (a := 0) (b := y) (by simpa) (by fun_prop),
    ev (fun δ => 2 * δ * (δ + Real.exp δ)) (a := 0) (b := 1 / 2) (by simp) (by fun_prop)] with δ l₁ l₂ l₃ (q : 0 < δ)
  have n : 0 ≤ δ + Real.exp δ := by positivity
  have m₁ : mass (disc Z (δ + Real.exp δ) δ s) < 1 / 2 := by rw [mass_intervalSlab] <;> linarith
  have m₂ : mass (disc Z δ δ 0) ∈ Ioo 0 (1 / 2) := by rw [mass_intervalSlab (by linarith)]; constructor <;> nlinarith [Real.exp_pos δ]
  have d : Disjoint (tsupport (disc Z δ δ 0)) (tsupport (disc Z (δ + Real.exp δ) δ s)) :=
    disjoint_left.2 fun z m m' => by linarith [(tsupport_band_subset m).2, (tsupport_band_subset m').1]
  have cr : Crossing c.square 0 _ _ := ⟨.zero, square_finite_band c q.le, square_finite_band c n, inf_eq_zero (isOpenProfile_band q.le).1 (isOpenProfile_band n).1 d⟩
  obtain ⟨top, len, rank⟩ := cr.plain (c.factor 1) (by rw [zero_add, mass_add cr.2.profile cr.3.profile, c.width_factor one_pos]; push_cast; linarith [m₂.2])
  simp only [c.width_factor one_pos, Nat.cast_one, one_mul] at len rank
  refine ⟨m₁, m₂.2, plain_disc _ n, plain_disc _ q.le,
    by rwa [Hom.map_sup, sat_sheaf (Factor.bundle_kernel_of_finite _ cr.2), sat_sheaf (Factor.bundle_kernel_of_finite _ cr.3), sup_comm] at top, ?_⟩
  obtain ⟨i, e⟩ := integral_crossLen cr.2 cr.3 d
  have me := Z.measurable_pos (measurableSet_Ioo (a := s - r) (b := s + r)); have py := one_pos.trans one
  rw [sup_comm, len, rank, ← e, mul_comm]
  refine (mul_lt_mul_of_pos_right lt m₂.1).trans_le' ?_
  rw [← integral_real c me (fin l), ← integral_mul_const, ← integral_mul_const]
  exact integral_mono_ae i ((regular_real c me (fin l) py.le).integrable.mul_const _) (c.isLocal.mono fun v h =>
    crossLen_le cr.2.profile cr.3.profile (by positivity) (by simpa [disc] using bound_disc (t := 0) h.1 q.le n l₁ l l₂))

variable {c} in
theorem excTo_disc {δ κ} (lim : c.IsLimit v κ) (q : 0 ≤ δ) (m : mass (disc Z δ δ 0) < 1 / 2) (nz : s ≠ 0) (t) :
    excessUpToDepth (c.kernel 1 (disc Z (δ + Real.exp δ) δ (t + s))) (c.kernel 1 (disc Z δ δ t)) v (κ.real (level Z s) * Real.exp t) = 0 := by
  simpa using (vanishes_disc (δ := δ) (t := t) lim q zero_le_one nz).excessUpToDepth_kernel_eq_zero (j := 1) (isProfile_band q) (isProfile_band (by positivity))
    (by rw [mass_intervalSlab (by linarith)] at m ⊢; push_cast; linarith)

theorem level_eq (p : Nat.Primes) (nz : j ≠ 0) : ∀ᵐ v, (c.κ v).real (level Z (j * Real.log p)) = Real.log p * c.ord p v := by
  have P := log_pos p; have pos : 0 < j * Real.log p := by positivity
  refine (integral_eq_iff_of_ae_le (by simpa using (regular_real c (measurableSet_level _) (c.crosses_total.radon.level pos.ne') zero_le_one).integrable)
    ((integrable_ord c p).const_mul _) ?_).1 (by simp [integral_level c p nz, integral_const_mul, integral_ord])
  obtain ⟨x, -, gt, lim⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  choose δ q _ m T using fun n => (eventually_mem_nhdsWithin.and (tight_disc c (x := x n * Real.log p) pos (by simp [Measure.real, total_level c p nz, P, P.le, gt]))).exists
  filter_upwards [ae_all_iff.2 (T · |>.le), ae_over_level c p nz] with v h o
  refine (le_or_gt _ 0).elim (·.trans (mul_nonneg P.le (ord_nonneg ..))) fun l => ge_of_tendsto' (by simpa using lim.const_mul (Real.log p * c.ord p v))
    fun n => h n (o l).length.dvd _ fun t => ?_
  have q := (q n).out.le
  rw [tr_disc _ q, tr_disc _ (by positivity), Z.pos_real, add_zero, excTo_disc (o l).1.1 q (m n) pos.ne']

theorem ae_kills (p : Nat.Primes) : ∀ᵐ v, 0 < c.ord p v → ∀ a h ξ b, 0 ≤ h → h * Real.log p < a → b ≤ ξ + Real.log p →
    Kills c (a • c.ord p) (intervalSlab Z h ξ b) v ((a - h * Real.log p) * Real.exp ξ * c.ord p v) := by
  have P := log_pos p
  filter_upwards [ae_over c p, ae_all_iff.2 fun j => eventually_imp_distrib_left.2 (level_eq c (j := j) p)] with v o e pos a h ξ b n lt le k m
  refine excTo_eq_zero.2 fun d l => ?_
  obtain ⟨x, lt, ge, big⟩ := ((le_mem_nhds ((lt_div_iff₀ P).2 lt)).and (Continuous.tendsto' (f := fun x => (x - h) * Real.exp ξ * (Real.log p * c.ord p v))
    (by fun_prop) _ _ (by field_simp) (lt_mem_nhds l.2))).exists_lt
  obtain ⟨j, nz, lt⟩ := ((eventually_ne_atTop 0).and (((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const P)).const_div_atTop h).eventually (gt_mem_nhds (sub_pos.2 lt)))).exists
  have := (o pos).kills (by positivity) n ge (lt_sub_iff_add_lt'.1 lt) le k m
  rw [e j nz, c.σ.vanLaws.congr (J' := a • c.ord p) ((level_eq c p nz).mono fun v e => by simp [e]; field_simp)] at this
  exact excTo_eq_zero.1 this d ⟨l.1, big⟩

theorem exists_steady (p : Nat.Primes) (hε : 0 < ε) : ∃ (w : ℕ) (ψ α : ℝ → ℝ), IsOpenProfile (ψ ∘ Z.pos) ∧ IsOpenProfile (α ∘ Z.pos) ∧
    mass (ψ ∘ Z.pos) < w ∧ mass (α ∘ Z.pos) < w ∧
    Steady (c.ord p) (Real.log p) ε (fun t => c.kernel w fun z => ψ (Z.pos z - t)) fun t => c.kernel w fun z => α (Z.pos z - t) := by
  have P := log_pos p
  obtain ⟨δ, ⟨m₁, m₂, T⟩, q, small⟩ := ((tight_disc c (x := Real.log p + ε) P (by simp [Measure.real, total_log c p.2.one_lt,
    ArithmeticFunction.vonMangoldt_apply_prime p.2, P.le, hε])).and (Ioo_mem_nhdsGT (half_pos hε))).exists
  have n : 0 ≤ δ + Real.exp δ := by positivity
  have e h s t : (fun z => disc Z h δ s (Z.real (Z.pos z - t))) = disc Z h δ (t + s) := by ext; simp only [intervalSlab_apply, Z.pos_real]; grind
  have e' h s : (disc Z h δ s ∘ Z.real) ∘ Z.pos = disc Z h δ s := by ext; simp [intervalSlab_apply]
  refine ⟨1, disc Z (δ + Real.exp δ) δ (Real.log p) ∘ Z.real, disc Z δ δ 0 ∘ Z.real, ?_⟩
  simp only [e', Function.comp_apply, e, add_zero, Nat.cast_one]
  refine ⟨isOpenProfile_band n, isOpenProfile_band q.le, by linarith, by linarith, fun t => ⟨(plain_disc _ n).2.1, (plain_disc _ q.le).2.1⟩, by simpa using T.3,
    by simpa [height_sheaf_sup T.1.2.1 T.2.2.1] using T.4, fun t => integral_eq_zero_of_ae (c.isLocal.mono fun v h => ?_), fun {t} far => ?_⟩
  · refine .trans (congrArg _ ?_) (excTo_disc h.1 q.le m₂ P.ne' t); simp [← log_mul_ord]; ring
  have o {t} : IsOpenProfile (disc Z δ δ t) := isOpenProfile_band q.le
  have ms : mass (disc Z δ δ t) = mass (disc Z δ δ 0) := by rw [mass_intervalSlab, mass_intervalSlab] <;> linarith
  have ap {v} (h : Over c p v) x y (p : 0 < disc Z δ δ 0 x) (q : 0 < disc Z δ δ t y) : x⁻¹ * y ∉ c.stab v := fun m => by
    obtain ⟨n, k⟩ := h.length.dvd _ m
    have := pos_mem_Ioo_of_band_ne_zero p.ne'; have := pos_mem_Ioo_of_band_ne_zero q.ne'; have := far n; rw [Z.pos_mul, Z.pos_inv] at k; grind
  have w : (c.factor 1).width = 1 := by simp [c.width_factor]
  rw [← mul_one (1 - _), ← congrArg (_ * ·) (integral_ord c p), ← integral_const_mul]
  refine integral_congr_ae ((ae_over c p).mono fun v h => (excTo_of_const (ord_nonneg ..) fun a m => ?_).trans (mul_comm ..))
  replace ap := ap (h (m.1.trans m.2))
  have := excAt_kernel (c.factor 1) o.profile o.profile (by rw [inf_of_apart o o ap]; linarith) v a
  rw [crossTail_of_le o.profile o.profile (crossTail_of_apart o o ap) m.1.le] at this
  have r := rk_K_eq (c.factor 1) (@o 0).profile (by linarith)
  rw [w] at this r; linarith

variable {c} in
theorem ord_eq (n : 0 ≤ J) (one : ∫ v, J v = 1) (h : ∀ ε > 0, ∃ X Y, c.Alg (X 0) ∧ c.Alg (Y 0) ∧
    (∀ u, c.tr u (X 0) = X (Z.pos u) ∧ c.tr u (Y 0) = Y (Z.pos u)) ∧ Steady J (Real.log p) ε X Y) : J =ᵐ[volume] c.ord p := by
  have P := log_pos p; have i := integrable_of_integral_eq_one one
  obtain ⟨ε, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose X Y x y tr S using fun k => h _ (mul_pos (pos k) P)
  have T k : Tight c ((1 + ε k) * Real.log p) (X k 0) (Y k 0) := ⟨⟨x k, ((S k).1 0).1, by simp +contextual [tr]⟩, ⟨y k, ((S k).1 0).2, by simp +contextual [tr]⟩,
    (S k).2, by rw [height_sheaf_sup ((S k).1 0).1 ((S k).1 0).2]; linarith [(S k).3]⟩
  have cr k (t : ℚ) := (integral_eq_zero_iff_of_nonneg (fun _ => excessUpToDepth_nonneg ..) (integrable_excessUpToDepth _ _ (i.smul _))).1 ((S k).crosses t)
  have ap k (t : ℚ) : ∀ᵐ v, (∀ n : ℤ, ε k * Real.log p ≤ |t - n * Real.log p|) → 0 < J v → 1 - rk (Y k 0) ≤ exc (val v (Y k t)) (val v (Y k 0)) := by
    refine eventually_imp_distrib_left.2 fun far => ?_
    have le v a : excessAtDepth (Y k t) (Y k 0) v a ≤ 1 - rk (Y k 0) := (excessAt_le_excess ..).trans (sub_le_sub_right (rk_le_one _) _)
    filter_upwards [ae_excAt_zero (Y k t) (Y k 0), (integral_eq_iff_of_ae_le (integrable_excessUpToDepth (Y k t) (Y k 0) i) (i.mul_const (1 - rk (Y k 0))) (.of_forall fun v =>
      (excessUpToDepth_le_mul _ _ _ (n v)).trans (mul_le_mul_of_nonneg_left (le ..) (n v)))).1 (((S k).apart far).trans (by simp [integral_mul_const, one]))] with v z e pos
    refine z ▸ le_of_not_gt fun lt => ?_
    obtain ⟨a, lt, q, l⟩ := ((((continuousWithinAt_excessAtDepth ..).mono Ioi_subset_Ici_self).eventually (gt_mem_nhds lt)).and (Ioo_mem_nhdsGT pos)).exists
    have := intervalIntegral.integral_mono (μ := volume) l.le (monotone_excAt ..).intervalIntegrable intervalIntegrable_const (le v)
    rw [← excTo_sub _ _ _ q.le l.le, intervalIntegral.integral_const, smul_eq_mul] at this
    linarith [excessUpToDepth_le_mul (Y k t) (Y k 0) v q.le, mul_lt_mul_of_pos_left lt q]
  refine (integral_eq_iff_of_ae_le i (integrable_ord c p) ?_).1 (one.trans (integral_ord c p).symm)
  filter_upwards [ae_all_iff.2 (T · |>.le), ae_all_iff.2 (ae_all_iff.2 <| cr ·), ae_all_iff.2 (ae_all_iff.2 <| ap ·)] with v le cr ap
  refine (le_or_gt _ 0).elim (·.trans (ord_nonneg ..)) fun q => ge_of_tendsto' (by simpa using (lim.const_add 1).const_mul (c.ord p v)) fun k =>
    le_of_mul_le_mul_left ((le k (fun u m => ?_) _ fun t => ?_).trans_eq (mul_assoc ..)) P
  · by_contra! no
    obtain ⟨r, pr, far⟩ := Metric.mem_nhds_iff.1 (((Homeomorph.mulRight₀ _ P.ne').isClosedMap _ Real.isClosedEmbedding_intCast.isClosed_range).compl_mem_nhds (x := Z.pos u)
      (by simpa [eq_comm] using no))
    obtain ⟨k, lt⟩ := ((lim.mul_const (Real.log p)).eventually (gt_mem_nhds (a := r / 2) (by simpa))).exists
    have co : Continuous (Y k) := by simpa [Function.comp_def, tr] using (c.continuous_tr (Y k 0)).comp Z.continuous_real
    obtain ⟨t, d, l⟩ := Rat.denseRange_cast.mem_nhds (inter_mem (Metric.ball_mem_nhds _ (half_pos pr)) (Continuous.tendsto'
      (f := fun t => exc (val v (Y k t)) (val v (Y k 0))) (continuous_excess₃ ((val v).continuous.comp co) continuous_const) (Z.pos u) 0 (by rw [← (tr k u).2, c.mem_stab.1 m _ (y k), excess_self₃])
      (gt_mem_nhds (pos_of_mul_pos_left ((height_nonneg _).trans_lt (T k).lt) (by have := pos k; positivity)))))
    refine (ap k t (fun n => le_of_not_gt fun h => far (a := n * Real.log p) ?_ ⟨n, ⟨n, rfl⟩, rfl⟩) q).not_gt l
    rw [Metric.mem_ball, Real.dist_eq] at d ⊢; linarith [abs_sub_le (n * Real.log p) t (Z.pos u), abs_sub_comm (n * Real.log p) t,
      show ε k * Real.log p < r / 2 from lt]
  · simpa [tr, mul_comm, mul_left_comm, mul_assoc] using cr k t

end GaussianFoundations.Crossings
end
end

-- Motives/Crossings/Equidistribution.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square MeasureTheory Set Metric ArithmeticFunction
open Zeros (corr)
variable {Z Z' : Flow} {B C g : Z → ℝ} {U : Set Z} {κ : Measure Z} {𝓔 : Zeros.Energy Z}

theorem eventually_high (k : HasCompactSupport g) (a : ℝ) : ∀ᶠ u in comap Z.pos atTop, ∀ z ∈ tsupport (Z.shift u g), a < Z.pos z := by
  obtain ⟨b, h⟩ := IsCompact.bddBelow_image k Z.continuous_pos.continuousOn
  filter_upwards [tendsto_comap.eventually_gt_atTop (a - b)] with u l z m
  have := h ⟨_, (tsupport_shift u).le m, rfl⟩; simp at this; linarith

theorem eventually_integrable (r : Zeros.RadonOn {1}ᶜ κ) (co : Continuous g) (k : HasCompactSupport g) :
    ∀ᶠ u in comap Z.pos atTop, Integrable (Z.shift u g) κ := (eventually_high k 0).mono fun u h =>
  have k := k.comp_homeomorph (.mulRight u⁻¹)
  Zeros.integrable_of_finite (co.comp (by fun_prop)) k (r.finite k fun z m e => (h z m).ne' (e ▸ Z.pos_one))

theorem tendsto_integral_shift_corr (k : 𝓔.Crosses κ) (b : 𝓔.Tame B) (q : 𝓔.Tame C) :
    Tendsto (fun u => (∫ z, Z.shift u (corr B C) z ∂κ) / Z.exp u) (comap Z.pos atTop) (𝓝 (mass B * comass C)) := by
  have t : Tendsto (fun u => (Z.exp u)⁻¹) (comap Z.pos atTop) (𝓝 0) := (Real.tendsto_exp_atTop.comp tendsto_comap).inv_tendsto_atTop
  have t₁ : Tendsto (fun u => 𝓔.E (Zeros.shift u⁻¹ B)) (comap Z.pos atTop) (𝓝 0) := by simpa [(𝓔.shift _ b.1).2] using t.mul_const _
  have t₂ : Tendsto (fun u => 𝓔.E (C + Zeros.shift u⁻¹ B)) (comap Z.pos atTop) (𝓝 (𝓔.E C)) := by
    refine tendsto_order.2 ⟨fun a l => ?_, fun a l => (((t₁.sqrt.const_add √(𝓔.E C)).pow 2).eventually (gt_mem_nhds (by simpa [𝓔.nonneg q.1]))).mono
      fun u => (Real.sqrt_le_iff.1 (𝓔.add q.1 (b.shift _).1).2).2.trans_lt⟩
    obtain ⟨δ, p, h⟩ := 𝓔.cancel q.1 q.2 _ (half_pos (sub_pos.2 l))
    exact (t₁.eventually (ge_mem_nhds p)).mono fun u l => by linarith [h _ (b.shift u⁻¹).1 (b.shift u⁻¹).2 l]
  have := ((t.mul_const (comass B * mass C)).const_add (mass B * comass C)).sub ((t₂.sub t₁).sub_const (𝓔.E C))
  simp only [zero_mul, add_zero, sub_zero, sub_self] at this
  obtain ⟨a, le⟩ := IsCompact.bddAbove_image b.compact Z.continuous_pos.continuousOn
  refine this.congr' ((eventually_high q.compact a).mono fun u h => eq_div_of_mul_eq (Z.exp_pos u).ne' ?_)
  have e := 𝓔.len_shift (b.shift u⁻¹) q u
  rw [show Zeros.shift u (Zeros.shift u⁻¹ B) = B by ext; simp [Zeros.shift],
    k.len .zero b (q.shift u) (disjoint_left.2 fun z m m' => (h z m').not_ge (le ⟨z, m, rfl⟩))] at e
  refine .trans ?_ (e.symm.trans (by simp only [Flow.shift, Zeros.shift, corr, mul_assoc]))
  simp only [Zeros.Energy.len, zero_add, 𝓔.energy_zero, add_comm C, show Zeros.mass = mass (Z := Z) from rfl, show Zeros.comass = comass (Z := Z) from rfl,
    show Zeros.shift = Z.shift from rfl, mass_shift, comass_shift, Z.exp_inv]; ring

variable {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem tendsto_total (co : Continuous g) (k : HasCompactSupport g) :
    Tendsto (fun u => (∫ z, Z.shift u g z ∂c.κTotal) / Z.exp u) (comap Z.pos atTop) (𝓝 (comass g)) := by
  have ev {g : Z → ℝ} := eventually_integrable (g := g) c.crosses_total.radon
  have int {g : Z → ℝ} (co : Continuous g) (k : HasCompactSupport g) : Integrable fun z => Z.exp z * g z :=
    (Z.continuous_exp.mul co).integrable_of_hasCompactSupport k.mul_left
  wlog n : 0 ≤ g generalizing g
  · have k₁ : HasCompactSupport (g ⊔ 0) := k.sup .zero; have c₁ : Continuous (g ⊔ 0) := co.sup continuous_const
    convert ((this c₁ k₁ le_sup_right).sub (this (c₁.sub co) (k₁.sub k) (sub_nonneg.2 le_sup_left))).congr' ?_ using 2
    · rw [comass, comass, comass, ← integral_sub (int c₁ k₁) (int (c₁.sub co) (k₁.sub k))]; simp [mul_sub]
    · filter_upwards [ev c₁ k₁, ev (c₁.sub co) (k₁.sub k)] with u i j
      rw [← sub_div, ← integral_sub i j]; simp [Flow.shift]
  have near {C} (q : c.square.energy.Tame C) {η} (p : 0 < η) : ∃ f, Zeros.Within (cthickening 1 (tsupport C)) f ∧ (∀ z, |f z - C z| ≤ η) ∧
      Tendsto (fun u => (∫ z, Z.shift u f z ∂c.κTotal) / Z.exp u) (comap Z.pos atTop) (𝓝 (comass C)) := by
    obtain ⟨δ, p, h⟩ := q.self.abs_crossCorrelation_sub_le p
    obtain ⟨B, ⟨b, f, m⟩, d⟩ := ((thin_within (c := c) (inter_mem (ball_mem_nhds 1 p) (closedBall_mem_nhds 1 one_pos))).and (c.square.eventually_diagonal one_pos)).exists
    refine ⟨(mass B)⁻¹ • corr B C, ((b.corr q.self).mono ((b.corr q.self).4.trans (mul_subset_iff.2 fun x i y j => mem_cthickening_of_dist_le _ y _ _ j ?_))).smul (by positivity),
      fun z => ?_, ?_⟩
    · rw [← dist_mul_left x⁻¹, ← dist_mul_right _ _ y⁻¹, dist_comm]; simpa using (b.4 i).2
    · have := h B (b.mono fun _ m => (b.4 m).1) z
      rw [show Zeros.comass B = mass B from d.comass, ← inv_mul_le_iff₀ m, ← abs_of_pos (inv_pos.2 m), ← abs_mul] at this
      simpa [mul_sub, m.ne'] using this
    · simpa [Flow.shift, integral_const_mul, mul_div_assoc, m.ne'] using (tendsto_integral_shift_corr c.crosses_total ⟨f, b.1⟩ q).const_mul (mass B)⁻¹
  obtain ⟨Q, q, -, one⟩ := c.square.energy.exists_one_le (IsCompact.cthickening (r := 1) k) isOpen_univ (subset_univ _)
  obtain ⟨G, w, close, tG⟩ := near q one_half_pos
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (5 * comass Q + 5)
  obtain ⟨C, t, lo, hi⟩ := c.square.energy.exists_tame_le co k n p
  obtain ⟨f, w', close', tf⟩ := near t p
  have bound z : |g z - C z| ≤ η * Q z ∧ |g z - f z| ≤ 4 * η * G z := by
    by_cases m : z ∈ cthickening 1 (tsupport g)
    · have := abs_le.1 (close z); have := abs_le.1 (close' z); have := one z m; have := lo z; have := hi z
      simp only [abs_le]; and_intros <;> nlinarith
    · have e := image_eq_zero_of_notMem_tsupport (mt (self_subset_cthickening _ ·) m)
      simpa [e, ((lo z).trans e.le).antisymm (t.nonneg z), p, image_eq_zero_of_notMem_tsupport (f := f)
        (mt (cthickening_subset_of_subset _ (Zeros.tsupport_subset_of_le t.nonneg lo) <| w'.4 ·) m)] using And.intro (q.nonneg z) (w.3 z)
  have l₁ : |comass g - comass C| ≤ η * comass Q := by
    rw [comass, comass, comass, ← integral_sub (int co k) t.integrable_exp, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (q.integrable_exp.const_mul η) (.of_forall fun z => by
      simpa [← mul_sub, mul_left_comm η, abs_of_pos, Z.exp_pos] using (bound z).1)
  filter_upwards [ev co k, ev w.1 w.2, ev w'.1 w'.2, tG.eventually (ge_mem_nhds (lt_add_one _)), Metric.tendsto_nhds.1 tf η p] with u i j i' l₂ l₃
  have l₄ := norm_integral_le_of_norm_le (f := Z.shift u g - Z.shift u f) (j.const_mul (4 * η)) (.of_forall fun z => (bound _).2)
  rw [integral_sub' i i', integral_const_mul, ← div_le_div_iff_of_pos_right (abs_pos.2 (Z.exp_pos u).ne'), Real.norm_eq_abs, ← abs_div, sub_div,
    abs_of_pos (Z.exp_pos u), mul_div_assoc] at l₄
  grw [l₂] at l₄
  grw [dist_triangle4 _ ((∫ z, Z.shift u f z ∂c.κTotal) / Z.exp u) (comass C), l₃.le, dist_comm (comass C), Real.dist_eq, Real.dist_eq, l₁, l₄]; linarith

variable [Arith c]

theorem integrable_rest : IntegrableOn (fun z => (Z.exp z)⁻¹) (Z.pos ⁻¹' (Ioi 1 \ range fun p : Nat.Primes => Real.log p)) c.κTotal := by
  have m : MeasurableSet (Ioi 1 \ range fun p : Nat.Primes => Real.log p) := measurableSet_Ioi.diff (countable_range _).measurableSet
  refine Integrable.comp_measurable (g := fun x => (Real.exp x)⁻¹) ?_ Z.measurable_pos
  rw [← Measure.restrict_map Z.measurable_pos m, ← Measure.restrict_restrict_of_subset (sdiff_subset.trans (Ioi_subset_Ioi zero_le_one)),
    (Arith.solved (c := c)).choose_spec.full, ← IntegrableOn, ← integrable_indicator_iff m, Zeros.integrable_primeMeasure]
  refine ⟨((integrableOn_exp_neg_Ioi 0).const_mul (1 - Real.exp (-2 * 1))⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop (disch := exact m)))
    (.of_forall fun x => ?_), (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_⟩
  · have p : 0 < 1 - Real.exp (-2 * 1) := by simp
    unfold indicator; split_ifs with h; swap; rw [smul_zero, norm_zero]; positivity
    have l : 1 - Real.exp (-2 * 1) ≤ 1 - Real.exp (-2 * x) := by gcongr 2; linarith [h.1.out]
    have := p.trans_le l
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), Real.exp_neg x]; gcongr
  · have e : vonMangoldt.residueClass (0 : ZMod 1) n = vonMangoldt n := by simp [vonMangoldt.residueClass, eq_iff_true_of_subsingleton]
    rw [e]; unfold indicator; split_ifs with h p
    · exact (h.2 ⟨⟨n, p⟩, rfl⟩).elim
    · obtain rfl | p := n.eq_zero_or_pos <;> simp [Real.exp_log, div_eq_mul_inv, *]
    · simp
    · rw [norm_zero, mul_zero]; positivity

theorem tendsto_primes (co : Continuous g) (k : HasCompactSupport g) :
    Tendsto (fun u => ∑' p : Nat.Primes, (p : ℝ)⁻¹ * ∫ z in level Z (Real.log p), Z.shift u g z ∂c.κTotal) (comap Z.pos atTop) (𝓝 (∫ z, g z)) := by
  have co' : Continuous fun z => (Z.exp z)⁻¹ * g z := (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne').mul co
  obtain ⟨b, le⟩ := co.bounded_above_of_compact_support k
  have rest := tendsto_integral_filter_of_dominated_convergence (l := comap Z.pos atTop) (F := fun u z => (Z.exp z)⁻¹ * Z.shift u g z) (f := 0) _
    (.of_forall fun u => Measurable.aestronglyMeasurable (by unfold Flow.shift; have me := @Flow.measurable_exp; fun_prop)) (.of_forall fun u => .of_forall fun z => norm_mul_le_of_le le_rfl (le _))
    ((integrable_rest c).norm.mul_const b) (.of_forall fun z => tendsto_const_nhds.congr' ((eventually_high k (Z.pos z)).mono fun u h => by
      simp [image_eq_zero_of_notMem_tsupport (mt (h z) (lt_irrefl _))]))
  have := (tendsto_total c co' k.mul_left).sub rest
  simp only [comass, mul_inv_cancel_left₀ (Z.exp_pos _).ne', integral_zero', sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_integrable c.crosses_total.radon co' k.mul_left, eventually_high k 1] with u i h
  have e z : Z.shift u (fun z => (Z.exp z)⁻¹ * g z) z / Z.exp u = (Z.exp z)⁻¹ * Z.shift u g z := by have := Z.exp_pos u; simp [Flow.shift]; field_simp
  replace i := i.div_const (Z.exp u)
  simp only [← integral_div, e] at i ⊢
  have m (p : Nat.Primes) := measurableSet_level (Z := Z) (Real.log p)
  rw [← integral_add_compl (.iUnion m) i, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Z.pos ⁻¹' (Ioi 1 \ range fun p : Nat.Primes => Real.log p))
    (MeasurableSet.iUnion m).compl (fun z m => by simpa [eq_comm] using m.2) fun z m => by
      rw [image_eq_zero_of_notMem_tsupport (mt (h z) fun l => m.2 ⟨l, by simpa [eq_comm] using m.1⟩), mul_zero], add_sub_cancel_right,
    integral_iUnion m (fun p q ne => .preimage _ (disjoint_singleton.2 fun e => ne (prime_eq (n := 1) one_ne_zero (by simpa)))) i.integrableOn]
  exact tsum_congr fun p => (setIntegral_congr_fun (m p) fun z (e : _ = _) => by rw [Flow.exp, e, exp_log]).trans (integral_const_mul ..)

variable {c} in
theorem equidistributed {q : Motives.Onto Z Z'} {θ : Nat.Primes → L.Place → Z'} (pos : ∀ p v, Z'.pos (θ p v) = Real.log p)
    (h : ∀ᶠ p in cofinite, IsFrob c q p (θ p)) {f : Z' → ℝ} (co : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun t => ∑' p : Nat.Primes, Real.log p / p * ∫ v, f (Z'.real (-t) * θ p v) ∂volume.withDensity fun v => .ofReal (c.ord p v)) atTop (𝓝 (∫ z, f z)) := by
  choose u e using fun t => q.surjective (Z'.real t)
  have me := q.measurePreserving.measurable
  obtain ⟨a, le⟩ := ((eventually_cofinite.1 h).image fun p : Nat.Primes => Real.log p).bddAbove
  rw [← q.measurePreserving.map_eq, integral_map me.aemeasurable co.aestronglyMeasurable]
  refine ((tendsto_primes c (g := f ∘ q) (co.comp q.hom.continuous) (.intro (q.isProperMap.isCompact_preimage k) fun _ => image_eq_zero_of_notMem_tsupport (f := f))).comp
    (f := u) (tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp [← q.pos_hom, e]))).congr' ?_
  filter_upwards [(tendsto_comap_iff (f := Z'.real) |>.2 (tendsto_id.congr (by simp))).eventually (eventually_high k a)] with t high
  have eq z : f (Z'.real (-t) * z) = Z'.shift (Z'.real t) f z := by rw [Z'.real_comm, Z'.real_neg]; rfl
  have eq' z : Z.shift (u t) (f ∘ q) z = Z'.shift (Z'.real t) f (q z) := by simp [Flow.shift, e]
  have co : Continuous (Z'.shift (Z'.real t) f) := co.comp (by fun_prop)
  refine tsum_congr fun p => ?_
  simp only [eq, eq']
  by_cases good : IsFrob c q p (θ p)
  · rw [← integral_map me.aemeasurable co.aestronglyMeasurable, ← good.law, integral_smul_measure, integral_map good.1.aemeasurable co.aestronglyMeasurable,
      ENNReal.toReal_ofReal (log_pos p).le, smul_eq_mul]; ring
  have zero z (e : Z'.pos z = Real.log p) := image_eq_zero_of_notMem_tsupport (mt (high z) (le ⟨p, good, e.symm⟩).not_gt)
  rw [setIntegral_eq_zero_of_forall_eq_zero (t := level Z _) fun z m => zero _ ((q.pos_hom z).trans m)]; simp [zero _ (pos p _)]

end GaussianFoundations.Crossings
end
end

-- Motives/Crossings/Main.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Graphs Places MeasureTheory Set
open Motives (Onto constIndicatorProfile)
open Integers (placesOver)
variable {Z Z' : Flow} {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c] (q : Onto Z Z')
  {h ε : ℝ} {B C : Z → ℝ} {w : ℕ} {v : L.Place}

theorem exists_smooth {φ : Z' → ℝ} (o : IsOpenProfile φ) (co : Continuous φ) (p : 0 < ε) :
    ∃ ψ, IsOpenProfile ψ ∧ Continuous ψ ∧ c.square.Fin (ψ ∘ q) ∧ ∀ z, ψ z ∈ Icc (φ z - ε) (φ z) := by
  obtain ⟨A, a, lo, hi⟩ := c.square.energy.exists_tame_le (co.comp q.hom.continuous) (q.isOpenProfile o).4 (q.isOpenProfile o).1 p
  let N := q.hom.toMonoidHom.ker
  have k : IsCompact (N : Set Z) := q.isProperMap.isCompact_preimage isCompact_singleton
  have : CompactSpace N := isCompact_iff_compactSpace.1 k
  let μ : Measure N := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have one (n : N) : q n = 1 := n.2
  have := a.2
  obtain ⟨ψ, e⟩ := (Function.factorsThrough_iff (f := q) fun z => ∫ n, A (z * n) ∂μ).1 fun x y e => by
    simpa [mul_assoc] using integral_mul_left_eq_self (μ := μ) (fun n => A (y * n)) ⟨y⁻¹ * x, show q _ = 1 by simp [e]⟩
  have co' : Continuous (ψ ∘ q) := e ▸ by simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := fun z n => A (z * n)) (by fun_prop) isCompact_univ
  have cψ := q.isOpenQuotientMap.continuous_comp_iff.1 co'
  have le : ∀ z, 0 ≤ ψ z ∧ ψ z ∈ Icc (φ z - ε) (φ z) := q.surjective.forall.2 fun z => by
    rw [show ψ _ = _ from (congrFun e z).symm]
    exact ⟨integral_nonneg fun _ => a.nonneg _, (convex_Icc ..).integral_mem isClosed_Icc (.of_forall fun n => by simpa [one] using And.intro (hi (z * n)) (lo (z * n)))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))⟩
  refine ⟨ψ, .of_continuous (.of_continuous cψ (o.4.mono fun z n => (((le z).1.lt_of_ne' n).trans_le (le z).2.2).ne') (le · |>.1)) cψ, cψ, ?_, (le · |>.2)⟩
  exact (Zeros.Formula.average (μ := μ) (p := fun n => (1, (n⁻¹ : N))) a.1 (isCompact_singleton.prod k) (integrable_const 1) (by simp) (by fun_prop)
    (fun n _ => ⟨rfl, n⁻¹.2⟩) co' fun z => by rw [← e]; simp [Zeros.Formula.move, Zeros.Formula.half, ← q.pos_hom, one]).1.1

theorem energy_ne_top : c.energy B ≠ ⊤ ↔ c.square.Fin B := by simp [Curve.energy]

theorem energy_smul (p : 0 < h) (u) : c.energy (h • Z.shift u B) = .ofReal (h ^ 2 * Z.exp u) * c.energy B := by
  have := Z.exp_pos u
  by_cases f : c.square.Fin B
  · simp only [Curve.energy, f, (f.shift u).1.smul p.le, f.shift u, ite_true, ← mul_assoc]; exact ENNReal.ofReal_mul (by positivity)
  · rw [Curve.energy, Curve.energy, ite_eq_right f, ENNReal.mul_top (by positivity), ite_eq_right fun k => f ?_]
    simpa [p.ne', Flow.shift_shift] using ((k.smul (inv_pos.2 p).le).1.shift u⁻¹).1

variable [Arith c]

theorem fin_strip (p : 0 < h) (a b : ℝ) {U : Set Z} (k : IsClopen U) : c.square.Fin (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b ∩ U)) := by
  obtain ⟨A, t, s, one⟩ := c.square.energy.exists_one_le ((Z.isCompact_setOf_pos_mem_Icc a b).inter_right k.1) k.2 inter_subset_right
  convert ((square_finite_band c (a := a) (b := b) p.le).lattice (t.smul p.le).1).2.1 using 1
  ext z; simp only [Pi.inf_apply, intervalSlab, constIndicatorProfile, Pi.smul_apply, smul_eq_mul]
  by_cases m : z ∈ Z.pos ⁻¹' Ioo a b; swap; simpa [-mem_preimage, m, p] using t.nonneg z
  by_cases u : z ∈ U
  · simpa [-mem_preimage, m, u, p] using one z ⟨⟨m.1.le, m.2.le⟩, u⟩
  · simp [-mem_preimage, m, u, image_eq_zero_of_notMem_tsupport (mt (s ·) u), p.le]

theorem exists_chain (p : Nat.Primes) (pos : 0 < w) : ∃ T : ℝ → L.Sub Unit, Antitone T ∧ (∀ a, Neutral (T a) ∧ On (c.factor w).sites (T a)) ∧
    (∀ a ∈ Icc (0 : ℝ) w, rk (T a) = 1 - a / w) ∧ ∀ᵐ v, 0 < c.ord p v → ∀ a h ξ α, IsProfile α → mass α < w → 0 ≤ h →
      α ≤ intervalSlab Z h ξ (ξ + Real.log p) → h * Real.log p < a → Motives.ReductionLE v ((a - h * Real.log p) * Real.exp ξ * c.ord p v) (T a) (c.kernel w α) := by
  obtain ⟨f, rfl, e⟩ := c.exists_frame_eq pos
  have reg a := regular_ord c p (le_max_right a 0)
  simp only [Curve.kernel, e]
  refine ⟨fun a => f.factor.van ⟨_, reg a⟩, fun a b l => pack_mono (c.σ.van_anti (reg a) (reg b) (.of_forall fun v =>
    mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (ord_nonneg ..)) _), fun a => ⟨Factor.neutral_van .., Factor.on_van ..⟩, fun a m => ?_, ?_⟩
  · have : f.k * _ = max (f.k - ∫ v, max a 0 * c.ord p v) 0 := f.factor.rk_van ⟨_, reg a⟩
    rw [one_sub_div f.pos.ne', eq_div_iff f.pos.ne', mul_comm, this]; simp [integral_const_mul, integral_ord, m.1, m.2]
  filter_upwards [ae_kills c p] with v kills o a h ξ α b m n le lt
  have pa := (mul_nonneg n (log_pos p).le).trans lt.le
  have : Kills c (max a 0 • c.ord p) α v _ := .of_le b tendsto_const_nhds ((kills o a h ξ _ n lt le_rfl).eventually.mono fun k z =>
    (excTo_mono (by rw [max_eq_left pa]) (c.K_anti b (isProfile_band n) le k)).trans z.le)
  refine redLE_of_excTo (by have := sub_pos.2 lt; positivity) (excTo_eq_zero.2 fun d l => ?_)
  obtain ⟨g, x, fin⟩ := exists_approx c.square b
  refine (tendsto_nhds_unique ((tendsto_excAt tendsto_const_nhds (x.K f.factor) v d).congr fun i =>
    excAt_const f (c.σ.vanLaws.const ..) (c.σ.vanLaws.on ..) (fin i) v d) ((tendsto_excAt tendsto_const_nhds (x.curve f.k) v d).div_const _)).trans ?_
  rw [excTo_eq_zero.1 (this _ m) d l, zero_div]

theorem ae_apart (p : Nat.Primes) : ∀ᵐ v, 0 < c.ord p v → ∀ (w : ℕ) ξ B C, IsOpenProfile B → IsOpenProfile C → mass (B ⊔ C) < w →
    (∀ z, 0 < (B ⊔ C) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → (∀ u ∈ c.stab v, Z.pos u = 0 → ∀ z, min (B z) (C (z * u)) = 0) →
      val v (c.kernel w B) ⊔ val v (c.kernel w C) = ⊤ := by
  filter_upwards [ae_over c p, ae_all_iff.2 fun w => ae_excAt_val (c.factor w).isSeparable_K] with v o ex pos w ξ B C b k m near z
  have ap x y (p : 0 < B x) (q : 0 < C y) : x⁻¹ * y ∉ c.stab v := fun m => (lt_min p q).ne' <| by
    have := near x (lt_max_of_lt_left p); have := near y (lt_max_of_lt_right q)
    simpa using z _ m ((o pos).length.short _ m (by rw [Z.pos_mul, Z.pos_inv]; grind)) x
  rw [← c.width_factor (w := w) (mod_cast (mass_nonneg (b.sup k).profile).trans_lt m)] at m
  have := excAt_kernel _ b.profile k.profile m.le v 0
  rw [crossTail_of_apart b k ap, ex w _ _ k.profile b.profile, exc, sup_comm, Spec.rk_eq] at this
  refine eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ (c.factor w).width_pos)
  rw [rk_top, Nat.card_unique, Nat.cast_one]; linarith [rk_K_eq _ b.profile ((mass_mono b.profile (b.sup k).profile le_sup_left).trans m.le)]

set_option maxRecDepth 6500 in
theorem exists_curve {D : PrimeDivisors L Nat.Primes} (e : ∀ p, D.ord p =ᵐ[volume] c.ord p) (lie : Z'.Lie) :
    ∃ M : Motives.FullCurve D Z', (∀ w ψ, M.K w ψ = c.kernel w (ψ ∘ q)) ∧ (∀ ψ, M.energy ψ = c.energy (ψ ∘ q)) ∧
      (∀ p, p ∈ M.good ↔ ∀ᵐ v ∂placesOver D p, ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1) ∧
      ∀ p ∈ M.good, ∀ᵐ v ∂placesOver D p, q '' c.stab v = Subgroup.zpowers (M.frob (p, v)) := by
  choose θ me pos frob using exists_frob c q
  have law p : placesOver D p = volume.withDensity fun v => .ofReal (c.ord p v) := withDensity_congr_ae ((e p).fun_comp ENNReal.ofReal)
  have ae {p} {Q : L.Place → Prop} : (∀ᵐ v ∂placesOver D p, Q v) ↔ ∀ᵐ v, 0 < c.ord p v → Q v := by simp [law, ae_withDensity_iff (measurable_ord c p).ennreal_ofReal]
  have ms {ψ} (o : IsOpenProfile ψ) := q.mass_comp o.2.measurable; have cs {ψ} (o : IsOpenProfile ψ) := q.comass_comp o.2.measurable
  have wd {ψ : Z' → ℝ} {w : ℕ} (o : IsOpenProfile ψ) (m : mass ψ < w) := c.width_factor (w := w) (mod_cast (mass_nonneg o.profile).trans_lt m)
  have lt {ψ : Z' → ℝ} {w : ℕ} (o : IsOpenProfile ψ) (m : mass ψ < w) : mass (ψ ∘ q) < (c.factor w).width := by rwa [ms o, wd o m]
  have op {ψ : Z' → ℝ} (o : IsOpenProfile ψ) := q.isOpenProfile o
  have rk_K {w : ℕ} {ψ : Z' → ℝ} (o : IsOpenProfile ψ) (m : mass ψ < w) : rk (c.kernel w (ψ ∘ q)) = 1 - mass ψ / w := by
    rw [← wd o m, one_sub_div (Factor.width_pos _).ne', ← ms o, ← rk_K_eq _ (op o).profile (lt o m).le, mul_div_cancel_left₀ _ (Factor.width_pos _).ne']
  have clopen {h : ℝ} (a b : ℝ) {U : Set Z'} (p : 0 < h) (k : IsClopen U) : c.energy (constIndicatorProfile h (Z'.pos ⁻¹' Ioo a b ∩ U) ∘ q) ≠ ⊤ := (energy_ne_top c).2 (by
    convert fin_strip c p a b (k.preimage q.hom.continuous) using 1; ext
    rw [← funext q.pos_hom]; rfl)
  refine (fun crossing_all chain_all apart_all => ⟨{
    rk_K, chain_all, apart_all
    good := {p | Unramified c q p}
    eventually_good := eventually_unramified c q lie
    frob x := θ x.1 x.2
    measurable_frob := measurable_from_prod_countable_right me
    pos_frob x := pos ..
    sites := ⋃ w, (c.factor w).sites
    countable := countable_iUnion fun _ => Factor.countable _
    K w ψ := c.kernel w (ψ ∘ q)
    on_K w ψ := On.mono (Factor.on_K ..) (subset_iUnion (fun w => (c.factor w).sites) w)
    K_sup o o' _ := Factor.K_sup _ (op o).profile (op o').profile
    energy ψ := c.energy (ψ ∘ q)
    energy_smul u _ p := by
      obtain ⟨u, rfl⟩ := q.surjective u
      rw [q.exp_hom, ← energy_smul c p]; congr 1; ext; simp [Flow.shift]
    energy_clopen := clopen
    energy_band a b p := by simpa using clopen a b p isClopen_univ
    energy_strip ξ g p _ := clopen _ _ p (Motives.FullCurveStrips.isClopen_phase g)
    exists_smooth o k p := by simpa only [energy_ne_top] using exists_smooth c q o k p
    bdl_K o m := .trans ⟨fun b => Factor.finite_of_bundle₂ _ (op o) (lt o m) le_rfl (by simpa [Factor.T_width]), Factor.bundle_kernel_of_finite _⟩ (energy_ne_top c).symm
    ht_K o m f := by
      rw [energy_ne_top] at f
      have := Factor.ht_K_T _ f (lt o m) le_rfl
      rw [Factor.T_width] at this; simpa [Curve.energy, f, f.nonneg, wd o m, ms o, cs o] using this
    slopes_K o _ b l := cs o ▸ Factor.comass_mul_le _ (op o) b l
    crossing_all
    crossing p good := (crossing_all p good).mono fun _ h w ψ α o o' _ => h w ψ α o o'
    conj_frob p good := law p ▸ (frob p good).conj
    equidistributed f co k := by simpa only [law] using equidistributed pos ((eventually_unramified c q lie).mono frob) co k
    chain p good w n := (chain_all p good w n).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun _ => Motives.FullCurveStrips.vanishes⟩
    apart p good := (apart_all p good).mono fun _ h w => Motives.FullCurveStrips.apart (K := fun ψ => c.kernel w (ψ ∘ q)) rk_K
      (fun o o' _ => Factor.K_sup _ (op o).profile (op o').profile) (h w)
    one_class p good := ((frob p good).one_class good).imp fun _ => ae.2 },
    fun _ _ => rfl, fun _ => rfl, fun p => (unramified_iff c q).trans ae.symm, fun p good => ae.2 (frob p good).image_stab⟩)
    (fun p good => ae.2 ?_) (fun p _ w n => ?_) fun p good => ae.2 ?_
  · filter_upwards [ae_over c p, (frob p good).2, e p] with v ov f e pos w ψ α o o' m h n l
    rw [e]; exact (ov pos).redLE (op o) (op o') (ms o ▸ m) n fun u m e z p => by simpa [f pos u m e] using l _ p
  · obtain ⟨T, anti, const, rank, h⟩ := exists_chain c p n
    refine ⟨T, anti, fun a => ⟨(const a).1, On.mono (const a).2 (subset_iUnion (fun w => (c.factor w).sites) w)⟩, rank, ae.2 ?_⟩
    filter_upwards [h, e p] with v k e pos a h ξ α o m n le l
    rw [e]; refine k pos a h ξ _ (op o).profile (ms o ▸ m) n.le (fun z => (le _).trans (show intervalSlab Z' .. ≤ _ from ?_)) l.1
    have := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (two_le p))
    simp only [intervalSlab_apply, q.pos_hom]
    by_cases hm : ξ < Z.pos z ∧ Z.pos z < ξ + 1 / 2
    · have hg : ξ < Z.pos z ∧ Z.pos z < ξ + Real.log p := ⟨hm.1, by linarith only [hm.2,this]⟩
      rw [if_pos hm, if_pos hg]
    · rw [if_neg hm]
      split_ifs <;> first | exact n.le | exact le_rfl
  · filter_upwards [ae_apart c p, (unramified_iff c q).1 good] with v h u pos w ξ φ ψ o o' m z near
    exact h pos w ξ _ _ (op o) (op o') ((ms (o.sup o')).trans_lt m) (fun z p => q.pos_hom z ▸ near _ p) fun x m e y => by simpa [u pos x m e] using congrFun z (q y)

instance : PrimeCrossings c where
  measurable_ord := measurable_ord c
  ord_nonneg := ord_nonneg c
  integral_ord := integral_ord c
  regular_ord p _ := regular_ord c p
  ord_disjoint {p r} ne := by
    filter_upwards [ae_over c p, ae_over c r] with v h k
    by_contra! z
    exact ne (prime_eq (n := 1) one_ne_zero (by
      simpa using hasLength_unique (h ((ord_nonneg ..).lt_of_ne' z.1)).length (k ((ord_nonneg ..).lt_of_ne' z.2)).length))
  ord_pos_iff p := by filter_upwards [ae_over c p, c.isLocal] with v o h using ⟨(o · |>.length), h.ord_pos⟩
  kernel_le p := (ae_over c p).mono fun _ o pos _ _ _ q b m _ => (o pos).redLE q b m
  exists_steady p _ := exists_steady c p
  ord_eq := ord_eq
  exists_curve q := exists_curve c q

end Crossings

theorem Curve.Arithmetic.primeCrossings {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c]
    [GraphBoxes c] (h : c.Arithmetic) : PrimeCrossings c :=
  have := GaussianFoundations.Zeros.riemann Main.riemann; have := Crossings.arith h; inferInstance

end GaussianFoundations
end
end

-- SlidingFunctions/Curves/Crossings.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Places Graphs Rules GaussianFoundations.Crossings
open Motives (Onto constIndicatorProfile FullCurve)
open Integers (placesOver)
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {p : Nat.Primes} {v : L.Place}

theorem ae_excAt_K (C : FullCurve D Z) (p) : ∀ᵐ v ∂placesOver D p, ∀ {w : ℕ} {φ α}, IsOpenProfile φ → IsOpenProfile α → mass φ < w → mass α < w →
    excessAtDepth (C.K w φ) (C.K w α) v 0 = exc (val v (C.K w φ)) (val v (C.K w α)) := by
  classical
  refine ae_all_iff.2 fun w => (Integers.placesOver_ac D p).ae_le ?_
  refine (ae_excAt_val (K := fun ψ => if IsOpenProfile ψ ∧ mass ψ < w then C.K w ψ else ⊤)
    (((Motives.GaloisCurveConstruction.isSeparable_K C w).union (countable_singleton ⊤).isSeparable).mono (image_subset_iff.2 fun ψ _ => ?_))).mono
      fun v h φ α o o' m m' => by simpa only [o, o', m, m', and_self, ite_true] using h φ α o.profile o'.profile
  rw [mem_preimage]; split
  exacts [.inl ⟨⟨ψ, ‹_›⟩, rfl⟩, .inr rfl]

variable {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c]

theorem crossTo_single (o : Over c p v) {B C : Z → ℝ} {m : ℝ} (b : IsOpenProfile B) (q : IsOpenProfile C) (cb : Continuous B) (cc : Continuous C)
    (s : ∀ z ∈ tsupport B, ∀ u ∈ c.stab v, z * u ∈ tsupport C → Z.pos u = Real.log p) (n : 0 ≤ m)
    (l : ∀ z ∈ tsupport B, ∀ y, Z.exp z * (B z + C y) < m) : crossTo c C B v (m * Real.log p * c.ord p v) = ∫ z in level Z (Real.log p), Zeros.corr B C z ∂c.κ v := by
  have P := log_pos p
  have zero : c.crossTail B C v (m * Real.log p * c.ord p v) = 0 := by
    obtain ⟨U, op, sub, cl, k⟩ := exists_open_between_and_isCompact_closure (IsCompact.mul (IsCompact.inv b.compact) q.compact)
      ((c.isClosed_stab v).inter (isClosed_le (continuous_const (y := Real.log p)) (Z.continuous_pos.sub (continuous_const (y := Real.log p))).abs)).isOpen_compl
      (mul_subset_iff.2 fun x i y j h => P.not_ge (by simpa [-Flow.pos_mul, s _ i _ h.1 (by simpa using j)] using h.2))
    have pos {u} (i : u ∈ closure U) (j : u ∈ c.stab v) : Z.pos u = Real.log p := by
      obtain ⟨θ, t, e⟩ := o.length.mem
      simpa [e, ← sub_eq_add_neg, sub_eq_zero] using o.length.short _ (mul_mem j (inv_mem t)) (by simpa [e, j, ← sub_eq_add_neg] using cl i)
    have pr := IsProfile.const op.measurableSet (k.isBounded.subset subset_closure) n
    obtain ⟨B₁, C₁, b₁, c₁, l₁, l₂, -, -, z⟩ := Inside.bound (c := c) (P := constIndicatorProfile m U) (B := Z.adj B) (C := C)
      ⟨⟨pr.1, op.lowerSemicontinuous_indicator n, ⟨m, forall_mem_range.2 (indicator_le_self' fun _ _ => n)⟩, pr.3⟩,
        ⟨IsCompact.inv b.compact, continuous_adj cb, b.adj.nonneg⟩, ⟨q.compact, cc, q.nonneg⟩, fun x i y j =>
        (binomial c).below (b.adj.nonneg x) (div_nonneg (q.nonneg y) (Z.exp_pos x).le) (by
          rw [constIndicatorProfile, indicator_of_mem (sub (mul_mem_mul i j))]; simpa [Flow.adj, mul_add, div_eq_inv_mul] using l _ i y)⟩
      fun i => P.ne (by simpa using pos (closure_mono support_indicator_subset i) (one_mem _))
    refine crossTail_of_le b.profile q.profile (((crossTail_mono b.profile q.profile b₁.self.profile c₁.self.profile (fun x => ?_) fun x => ?_).trans
      (z v _ o.1.1).le).antisymm (crossTail_nonneg b.profile q.profile)) ?_
    · by_cases i : x ∈ tsupport B
      · simpa [Flow.adj, Z.exp_pos] using (l₁ x⁻¹ (inv_mem_inv.2 i)).le
      · exact (image_eq_zero_of_notMem_tsupport i).trans_le (b₁.nonneg x)
    · by_cases i : x ∈ tsupport C
      exacts [(l₂ x i).le, (image_eq_zero_of_notMem_tsupport i).trans_le (c₁.nonneg x)]
    rw [constIndicatorProfile, integral_indicator_const _ op.measurableSet, mul_assoc, log_mul_ord, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (o.radon.level P.ne') (measure_mono_ae (o.ae_mem.mono fun u j i => pos (subset_closure i) j))) n
  rw [← crossLen_eq q.profile b.profile (crossTail_comm b.profile q.profile (c := c) ▸ zero), crossLen_comm q.profile b.profile,
    o.len ⟨cb, b.compact, b.nonneg, subset_univ _⟩ ⟨cc, q.compact, q.nonneg, fun z j i => P.ne (by simpa using s z i 1 (one_mem _) (by simpa using j))⟩]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero (o.ae_mem.mono fun u j => not_imp_comm.1 fun ne => ?_)).symm
  obtain ⟨z, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
  simp only [mul_ne_zero_iff] at ne
  exact s z (subset_tsupport _ ne.1.2) u j (subset_tsupport _ ne.2)

set_option maxHeartbeats 1800000 in
theorem sharp_quotient (q : Onto Z Z') (e : ∀ p, D.ord p =ᵐ[volume] c.ord p) (M : FullCurve D Z') (K : ∀ w ψ, M.K w ψ = c.kernel w (ψ ∘ q))
    (per : ∀ p ∈ M.good, ∀ᵐ v ∂placesOver D p, q '' c.stab v = Subgroup.zpowers (M.frob (p, v))) : M.Sharp := by
  refine ⟨fun p good => ?_⟩
  filter_upwards [per p good, Integers.ae_order_pos D p, ae_excAt_K M p, (Integers.placesOver_ac D p).ae_le ((e p).and ((ae_over c p).and
    (ae_all_iff.2 fun j => ae_all_iff.2 (level_eq (j := j) c p))))] with v per pos zero ⟨(e : D.ord p v = _), ov, lev⟩
  replace ov := ov (e ▸ pos)
  have P := log_pos p
  have pow {u} (m : u ∈ c.stab v) : ∃ k : ℤ, q u = M.frob (p, v) ^ k ∧ Z.pos u = k * Real.log p :=
    (Subgroup.mem_zpowers_iff.1 (per.subset ⟨u, m, rfl⟩)).imp fun k h => ⟨h.symm, by simp [← q.pos_hom, ← h, M.pos_frob]⟩
  have pow' {u} (k : ℤ) (m : u ∈ c.stab v) (h : Z.pos u = k * Real.log p) : q u = M.frob (p, v) ^ k := by
    obtain ⟨j, a, b⟩ := pow m
    rwa [Int.cast_injective (mul_right_cancel₀ P.ne' (h.symm.trans b))]
  have op {ψ : Z' → ℝ} (o : IsOpenProfile ψ) := q.isOpenProfile o
  have ms {ψ} (o : IsOpenProfile ψ) := q.mass_comp o.2.measurable
  have wd {x : ℝ} {w : ℕ} (n : 0 ≤ x) (m : x < w) := c.width_factor (w := w) (mod_cast n.trans_lt m)
  refine ⟨pos, fun {w ψ} k o m => ?_, fun {w ψ α h} k o o' m n l => ?_, zero, fun {w w' χ φ α} x o o' m m' a => ?_, fun {w φ α d} o o' co co' m s n l => ?_⟩
  · obtain ⟨u, i, h⟩ := per.superset (Subgroup.zpow_mem_zpowers _ k)
    rw [K, K, ← (show val v (c.tr u (c.kernel w (ψ ∘ q))) = val v (c.kernel w (ψ ∘ q)) from i _ ((c.factor w).alg_K _)),
      show c.tr u _ = _ from (c.factor w).tr_K (op o).profile u]
    congr 2; ext; simp [Flow.shift, ← h]
  · have le : α ≤ Z'.shift (M.frob (p, v) ^ k) ψ := fun z => (le_or_gt (α z) 0).elim (·.trans (o.1 _)) fun a => by
      simpa [Flow.shift] using le_of_add_le_of_nonneg_left (l (z * (M.frob (p, v) ^ k)⁻¹) (by simpa using a)) (div_pos n (Z'.exp_pos _)).le
    rw [K, K]
    refine redLE_of_excTo (mul_pos (mul_pos n P) pos) (GaussianFoundations.Curve.Vanishes.excessUpToDepth_kernel_eq_zero ?_ (op o').profile (op o).profile
      ((ms o').trans_lt ((mass_mono o'.profile (o.shift _).profile le).trans_lt (by simpa))))
    obtain rfl | nz := eq_or_ne k 0
    · exact .refl (op o').profile (op o).profile fun z => by simpa using le (q z)
    refine (ov.crosses (t := k * Real.log p) (h := h * Real.exp (k * Real.log p)) (op o') (op o) (by positivity) (by positivity) fun u i t z a => ?_).of_le
      (by simp [lev k nz, e, mul_assoc])
    have := l (q z * (M.frob (p, v) ^ k)⁻¹) (by simpa using a)
    simpa [pow' k i t, Flow.exp, q.pos_hom, M.pos_frob, ← sub_eq_add_neg, Real.exp_sub, div_div_eq_mul_div] using this
  · have a₁ := wd (add_nonneg (mass_nonneg x.profile) (mass_nonneg (o.sup o').profile)) m
    have a₂ := wd (mass_nonneg (o.sup o').profile) m'
    have s : mass (φ ∘ q ⊔ α ∘ q) = mass (φ ⊔ α) := by
      rw [show (φ ∘ q ⊔ α ∘ q) = (φ ⊔ α) ∘ q from rfl]
      exact ms (o.sup o')
    have := excAt_factors (c.factor w) (c.factor w') (op x).profile IsOpenProfile.zero.profile (op o).profile (op o').profile
      (by rw [a₁, s, ms x]; exact m.le) (by simpa [a₂, s] using m'.le) v a
    rw [a₁, a₂, zero_add, zero_add] at this
    simp only [K]; exact this
  have a₁ := wd (mass_nonneg (o.sup o').profile) m
  have sub (ψ : Z' → ℝ) := tsupport_comp_subset_preimage ψ q.hom.continuous
  have := crossTo_single ov (op o) (op o') (co.comp q.hom.continuous) (co'.comp q.hom.continuous) (fun z i u j k => by
    obtain ⟨r, a, b⟩ := pow j
    simpa [not_imp_not.1 (s r · _ (sub φ i)) (by simpa [a] using sub α k)] using b) n fun z i y => by simpa using l _ (sub φ i) (q y)
  rw [crossTo_eq (c.factor w) (op o').profile (op o).profile (by rw [a₁, sup_comm]; exact (ms (o.sup o')).trans_le m.le)
    (mul_nonneg (mul_nonneg n P.le) (ord_nonneg ..)), a₁, ms o'] at this
  rw [K, K, e, this, log_mul_ord, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_congr_ae (measurableSet_level _) (ov.ae_mem.mono fun u i t => ?_)
  rw [← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable (by have cm := @Flow.measurable_exp; have cc := @Flow.continuous_exp; fun_prop)]
  simp [Zeros.corr, pow' 1 i (by simpa using t)]

end GaussianFoundations.SlidingFunctions.Curves
end
end

-- SlidingFunctions/Curves/LimitPlaces.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Places Graphs Rules TopologicalSpace Motives Motives.GaloisCurveConstruction
open Integers (placesOver log_prime_pos)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {D : PrimeDivisors L Nat.Primes}
  {D' : PrimeDivisors L' Nat.Primes} {Z : Flow} {p : Nat.Primes} {v : L.Place}

theorem ae_tendsto {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace A] [SeparableSpace A] {𝒰 μ μ'} {J : Joint 𝒰 μ μ'}
    {f : Ω → A → ℝ × ℝ} {g : Ω' → A → ℝ × ℝ} (s : ∀ a, J.Same (f · a) (g · a)) (e : Equicontinuous f) (c : ∀ v, Continuous (g v))
    {G : Ω → Prop} (h : ∀ᵐ x ∂μ, G x) :
    ∀ᵐ v ∂μ', ∃ l : Ultrafilter Ω, (∀ᶠ x in l, G x) ∧ ∀ {a F}, Tendsto F l (𝓝 a) → Tendsto (fun x => f x (F x)) l (𝓝 (g v a)) := by
  obtain ⟨S, count, d⟩ := exists_countable_dense A
  have := count.to_subtype
  let τ x (a : S) := f x a
  filter_upwards [((Joint.Same.pi fun a : S => s a).ae_iff (P := (· ∈ closure (τ '' {x | G x}))) isClosed_closure.measurableSet).1
    (h.mono fun x h => subset_closure ⟨x, h, rfl⟩)] with v m
  have : (comap τ (𝓝 fun a => g v a) ⊓ 𝓟 {x | G x}).NeBot := by
    rw [← map_neBot_iff τ, Filter.push_pull', map_principal]; exact mem_closure_iff_clusterPt.1 m
  obtain ⟨l, k⟩ := Ultrafilter.exists_le (comap τ (𝓝 fun a => g v a) ⊓ 𝓟 {x | G x})
  rw [le_inf_iff, ← tendsto_iff_comap, le_principal_iff] at k
  refine ⟨l, k.2, fun {a F} t => Tendsto.congr_uniformity (closure_minimal (fun a i => tendsto_pi_nhds.1 k.1 ⟨a, i⟩) (e.isClosed_setOfPred_tendsto (c v)) (d a))
    fun U u => (t.eventually (e a U u)).mono fun x h => h x⟩

def sees (v : L.Place) (o Δ : ℝ) (X Y : L.Sub Unit) : ℝ × ℝ := (excessUpToDepth X Y v (Δ * o) / o, dist (val v X) (val v Y))

theorem excTo_le_add (X Y X' Y' : L.Sub Unit) (v a b) : excessUpToDepth X Y v a ≤ excessUpToDepth X' Y' v b + |a - b| + (dist X X' + dist Y Y') * |a| := by
  obtain n | n := le_total a 0
  · rw [excessUpToDepth_of_nonpos _ _ _ n]; have := excessUpToDepth_nonneg X' Y' v b; positivity
  grw [excessUpToDepth_le X Y X' Y' v n, excess_le_dist₂, excess_le_dist₂, dist_comm Y', abs_of_nonneg n, add_le_add_iff_right]
  obtain l | l := le_total a b
  · exact le_add_of_le_of_nonneg (monotone_excessUpToDepth _ _ _ l) (abs_nonneg _)
  have := (Crossings.excTo_sub X' Y' v (le_max_right b 0) (max_le l n)).trans_le (intervalIntegral.integral_mono (max_le l n) (monotone_excAt ..).intervalIntegrable
    (intervalIntegrable_const (c := 1)) fun x => (excessAt_le_excess ..).trans (by rw [exc]; linarith [rk_le_one (X' ⊔ Y'), rk_nonneg Y']))
  have z := excessUpToDepth_nonneg X' Y' v b
  obtain k | k := le_total b 0 <;> simp [k] at this <;> linarith [le_abs_self (a - b)]

theorem equicontinuous_sees {P : Lin} [World P] (i : Ext P L) (V : L.Div) (S : Set (P.Sub Unit)) :
    Equicontinuous fun v (a : ℝ × S × S) => sees v (order V v) a.1 (i a.2.1.1) (i a.2.2.1) := fun a => by
  refine Metric.equicontinuousAt_of_continuity_modulus (fun b : ℝ × S × S => |a.1 - b.1| + (dist a.2.1.1 b.2.1.1 + dist a.2.2.1 b.2.2.1) * (1 + |a.1| + |b.1|))
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)) _ <| .of_forall fun b v => max_le ?_ ((dist_dist_dist_le ..).trans ?_)
  · obtain z | z := (order_nonneg V v).eq_or_lt
    · simp only [sees, ← z, div_zero, dist_self]; positivity
    have h := excTo_le_add (i a.2.1.1) (i a.2.2.1) (i b.2.1.1) (i b.2.2.1) v (a.1 * order V v) (b.1 * order V v)
    have k := excTo_le_add (i b.2.1.1) (i b.2.2.1) (i a.2.1.1) (i a.2.2.1) v (b.1 * order V v) (a.1 * order V v)
    simp only [← sub_mul, abs_mul, abs_of_pos z, i.dist_eq, abs_sub_comm b.1, dist_comm b.2.1.1, dist_comm b.2.2.1] at h k
    have n : 0 ≤ (dist a.2.1.1 b.2.1.1 + dist a.2.2.1 b.2.2.1) * order V v := by positivity
    simp only [sees, Real.dist_eq, ← sub_div, abs_div, abs_of_pos z, div_le_iff₀ z, abs_sub_le_iff]
    constructor <;> nlinarith [abs_nonneg a.1, abs_nonneg b.1]
  grw [(val v).dist_le, (val v).dist_le, i.dist_eq, i.dist_eq]
  exact le_add_of_nonneg_of_le (abs_nonneg _) (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg a.1, abs_nonneg b.1]))

theorem same_sees (s : Span L' L) {U} (e : s.i.div U = D'.div p) (e' : s.j.div U = D.div p) (Δ : ℝ) (X Y : s.P.Sub Unit) :
    (SubspaceLimitRule.overSpan s.i s.j e e').joint.Same (fun x => sees x (D'.ord p x) Δ (s.i X) (s.i Y)) fun v => sees v (D.ord p v) Δ (s.j X) (s.j Y) := by
  refine .prod ?_ ((SubspaceLimitRule.overSpan s.i s.j e e').same_dist_val (SubspaceLimitRule.to_ofSpan ..) (SubspaceLimitRule.to_ofSpan ..))
  obtain n | n := le_or_gt Δ 0
  · simpa only [excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonpos_of_nonneg n (order_nonneg ..)), zero_div] using Joint.Same.const (0 : ℝ)
  refine (((SubspaceLimitRule.overSpan s.i s.j e e').same_locDist (SubspaceLimitRule.to_ofSpan _ _ X) (SubspaceLimitRule.to_ofSpan _ _ Y) n).comp
    (Φ := fun d => Δ * (d + rk X - rk Y) / 2) (by fun_prop)).congr ?_ ?_
  all_goals
    filter_upwards [Integers.ae_order_pos _ p] with v h
    simp only [excTo_eq_locDist _ _ _ (mul_pos n h).le, Emb.rk_eq, PrimeDivisors.ord]; field_simp

theorem eventually_zpow {S : Set Z} (s : IsCompact S) {θ : Z} (n : 0 < Z.pos θ) : ∀ᶠ u in 𝓝 θ, Z.pos u = Z.pos θ → ∀ k : ℤ, u ^ k ∈ S → θ ^ k ∈ S := by
  have fin := tendsto_cofinite_cocompact_iff.1 Int.tendsto_coe_cofinite _ (s.image (Z.continuous_pos.div_const (Z.pos θ)))
  filter_upwards [fin.eventually_all.2 fun k _ => eventually_imp_distrib_left.2 fun h : θ ^ k ∉ S =>
    (continuous_zpow k).continuousAt.eventually (s.isClosed.isOpen_compl.eventually_mem h)] with u h e k m
  exact not_imp_not.1 (h k ⟨_, m, by simp [e, n.ne']⟩) m

theorem sharp_copy (s : Span L' L) (div : ∀ p, ∃ U, s.i.div U = D'.div p ∧ s.j.div U = D.div p) (M : FullCurve D' Z) [M.Sharp] (C : FullCurve D Z)
    (good : C.good ⊆ M.good) (rel : ∀ {w : ℕ} {ψ}, IsOpenProfile ψ → mass ψ < w → s.Rel (M.K w ψ) (C.K w ψ)) : C.Sharp ∧
      ∀ p ∈ C.good, ∀ G : Set Z, (∀ᵐ x ∂placesOver D' p, M.frob (p, x) ∈ G) → ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ closure G := by
  have key {p} (g : p ∈ C.good) {G : L'.Place → Prop} (h : ∀ᵐ x ∂placesOver D' p, G x) : ∀ᵐ v ∂placesOver D p, ∃ l : Ultrafilter L'.Place, (∀ᶠ x in l, G x) ∧
      Tendsto (fun x => M.frob (p, x)) l (𝓝 (C.frob (p, v))) ∧ (∀ k : ℤ, IsPeriod C.K v (C.frob (p, v) ^ k)) ∧
      ∀ {w : ℕ} {φ α u z} (Δ), IsOpenProfile φ → IsOpenProfile α → mass φ < w → mass α < w → Tendsto u l (𝓝 z) →
        Tendsto (fun x => sees x (D'.ord p x) Δ (M.K w (Z.shift (u x) φ)) (M.K w α)) l (𝓝 (sees v (D.ord p v) Δ (C.K w (Z.shift z φ)) (C.K w α))) := by
    let S : Set (s.P.Sub Unit) := (s.i ·) ⁻¹' ⋃ w : ℕ, range fun ψ : {ψ : Z → ℝ // IsOpenProfile ψ ∧ mass ψ < w} => M.K w ψ
    have : SeparableSpace S := (s.i.isometry.isEmbedding.isSeparable_preimage (.iUnion (isSeparable_K M))).separableSpace
    replace rel {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : ∃ X : S, s.i X.1 = M.K w ψ ∧ s.j X.1 = C.K w ψ :=
      let ⟨X, h⟩ := rel o m; ⟨⟨X, mem_iUnion.2 ⟨w, ⟨ψ, o, m⟩, h.1.symm⟩⟩, h⟩
    choose K up down using @rel
    obtain ⟨U, e, e'⟩ := div p
    filter_upwards [ae_tendsto (fun a : ℝ × S × S => same_sees s e e' a.1 a.2.1 a.2.2) (equicontinuous_sees s.i _ S)
      (equicontinuous_sees s.j _ S).continuous (h.and (M.sharp (good g))), C.crossing_all p g, C.apart_all p g] with v ⟨l, h, t⟩ cr (sep : Separates C.K p v)
    replace t {w : ℕ} {φ α u z} (Δ) (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass φ < w) (m' : mass α < w) (k : Tendsto u l (𝓝 z)) :
        Tendsto (fun x => sees x (D'.ord p x) Δ (M.K w (Z.shift (u x) φ)) (M.K w α)) l (𝓝 (sees v (D.ord p v) Δ (C.K w (Z.shift z φ)) (C.K w α))) := by
      have c : Continuous fun z => K (w := w) (o.shift z) (by simpa) := continuous_induced_rng.2
        (s.i.isometry.isEmbedding.continuous_iff.2 ((M.uniformContinuous_K o m).continuous.congr fun _ => (up ..).symm))
      simpa only [Function.comp, up, down] using t ((tendsto_const_nhds (x := Δ)).prodMk_nhds (((c.tendsto z).comp k).prodMk_nhds (tendsto_const_nhds (x := K o' m'))))
    obtain ⟨θ, pos, (lim : Tendsto (fun x => M.frob (p, x)) l _)⟩ := (Z.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))).ultrafilter_le_nhds'
      (l.map fun x => M.frob (p, x)) (Ultrafilter.mem_map.2 (univ_mem' fun x => M.pos_frob (p, x)))
    have per (k : ℤ) : IsPeriod C.K v (θ ^ k) := fun w ψ o m => dist_eq_zero.1 (tendsto_nhds_unique (t 0 o o m m (lim.zpow k)).snd_nhds
      (tendsto_nhds_of_eventually_eq (h.mono fun x h => dist_eq_zero.2 (h.2.period k o m))))
    obtain rfl := sep.eq_frob C.rk_K cr (pos.trans (C.pos_frob (p, v)).symm) (zpow_one θ ▸ per 1)
    exact ⟨l, h.mono fun _ => And.left, lim, per, t⟩
  refine ⟨⟨fun p g => ?_⟩, fun p g G h => (key g h).mono fun v ⟨l, h, t, _⟩ => mem_closure_of_tendsto t h⟩
  filter_upwards [key g (M.sharp (good g)), Integers.ae_order_pos D p, ae_excAt_K C p] with v ⟨l, H, lim, per, t⟩ (pos : 0 < D.ord p v) zero
  have t₁ {w : ℕ} {φ α} (Δ) (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass (φ ⊔ α) < w) :
      Tendsto (fun x => w * (excessUpToDepth (M.K w φ) (M.K w α) x (Δ * D'.ord p x) / D'.ord p x)) l (𝓝 (w * (excessUpToDepth (C.K w φ) (C.K w α) v (Δ * D.ord p v) / D.ord p v))) := by
    simpa [sees] using (t Δ o o' (masses o o' m).1 (masses o o' m).2 (tendsto_const_nhds (x := 1))).fst_nhds.const_mul (w : ℝ)
  have P := log_prime_pos p
  refine ⟨pos, fun k => per k _ _, fun {w ψ α h} k o o' m n le => ?_, zero, fun {w w' χ φ α} x o o' m m' => ?_, fun {w φ α d} o o' c c' m far n le => ?_⟩
  · have m' : mass α < w := (mass_mono o'.profile (o.shift (C.frob (p, v) ^ k)).profile fun z => (le_or_gt (α z) 0).elim (·.trans (o.1 _)) fun q => by
      simpa [Flow.shift] using le_of_add_le_of_nonneg_left (le (z * (C.frob (p, v) ^ k)⁻¹) (by simpa using q)) (div_pos n (Z.exp_pos _)).le).trans_lt (by simpa)
    have := tendsto_nhds_unique (t (h * Real.log p) o o' m m' ((lim.pow k).inv.const_mul (C.frob (p, v) ^ k))).fst_nhds <|
      tendsto_nhds_of_eventually_eq (H.mono fun x H => div_eq_zero_iff.2 (.inl ((reductionLE_iff_excTo (mul_pos (mul_pos n P) H.ord_pos)).1
        (H.crossing k (o.shift _) o' (by simpa) n fun z q => by
          simpa [Flow.shift, mul_assoc, Flow.exp, C.pos_frob, M.pos_frob] using le (z * M.frob (p, x) ^ k * (C.frob (p, v) ^ k)⁻¹) (by simpa using q)))))
    exact (reductionLE_iff_excTo (by positivity)).2 (by simpa [sees, pos.ne'] using this)
  · refine Crossings.excAt_of_excTo fun a => ?_
    have := tendsto_nhds_unique_of_eventuallyEq (t₁ (w := w) (a / D.ord p v) (x.add o) (x.add o') (by rwa [← add_sup, mass_add x.profile (o.sup o').profile]))
      (t₁ (a / D.ord p v) o o' m') (H.mono fun y H => by simp only [← mul_div_assoc, excessUpToDepth, ← integral_const_mul, H.twist x o o' m m'])
    simpa [← mul_div_assoc, pos.ne'] using this
  have co : Continuous fun u => ∫ z, Z.exp z * φ z * α (z * u) := continuousOn_univ.1 (continuousOn_integral_of_compact_support o.compact
    (Continuous.continuousOn (by have := Z.continuous_exp; fun_prop)) fun _ z _ h => by simp [image_eq_zero_of_notMem_tsupport h])
  have := tendsto_nhds_unique_of_eventuallyEq ((t₁ (d * Real.log p) o o' m).const_sub (d * Real.log p * mass α))
      (((co.tendsto _).comp lim).const_mul (Real.log p)) <| by
    filter_upwards [H, lim.eventually (eventually_zpow (IsCompact.mul (IsCompact.inv o.compact) o'.compact) ((C.pos_frob (p, v)).symm ▸ P))] with x H near
    have := H.length o o' c c' m (fun k ne z i j => by
      obtain ⟨a, i, b, j, e⟩ := near (by rw [M.pos_frob, C.pos_frob]) k ⟨z⁻¹, inv_mem_inv.2 i, _, j, by simp⟩
      exact far k ne _ i (by simpa [← e] using j)) n le
    have _ := H.ord_pos
    simp only [Function.comp]; generalize ∫ z, Z.exp z * φ z * α (z * M.frob (p, x)) = I at *
    generalize excessUpToDepth (M.K w φ) _ _ _ = X at *; field_simp; linarith
  generalize ∫ z, Z.exp z * φ z * α (z * C.frob (p, v)) = I at *
  generalize excessUpToDepth (C.K w φ) _ _ _ = X at *; field_simp at this; linarith

end GaussianFoundations.SlidingFunctions.Curves
end
end

-- Motives/Boxes/Flatness.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Function Filter Real
open Integers (PrimePlace placesOver window primesIn mem_primesIn)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (R : Readings L ℓ Digit) (S : GaloisData ℓ r)

theorem eventually_good : ∀ᶠ j in atTop, ∀ p : Nat.Primes, Far j (log p) → S.Good p := by
  obtain ⟨p₀, h⟩ := eventually_atTop.1 S.pure
  filter_upwards [(eventually_ge_atTop (p₀ : ℝ)).far] with j k p f
  exact h p (Nat.cast_le.1 ((k _ f).trans (log_le_self (by positivity)))) p.2

theorem bounded_mono {m : Marking L} {a b : ℝ} (h : m.Bounded a) (l : a ≤ b) : m.Bounded b :=
  ⟨h.genus.trans l, momentLE_mono h.moment l, fun p k => h.good p (l.trans_lt k)⟩

theorem bounded_wide : ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ≤ 2 * j, (wide R S N n).Bounded (j ^ 10) := by
  filter_upwards [eventually_bounded L S, eventually_cast_ge 1] with j h l N f n hn
  refine (h N f).2.2 n hn _ rfl (momentLE_mono (momentLE_wide ..) (mul_le_mul_of_nonneg_right ?_ gauss4_nonneg))
  exact le_trans (by gcongr; omega) (pow_le_pow_right₀ l (show 2 ≤ 9 by omega))

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) {ι : ℝ}

omit [Averages L] in
theorem isMarks_upper (m : Marking L) (ι t ξ k) : IsMarks D fun ω => m.upper F ι t ξ ω k :=
  (isMarks_act F m).map₂ (.of_prime fun p => m.avg F ι t (ξ + k * log p)) (· ^ k • ·)

theorem integrable_mid (m : Marking L) (ι t h ξ P z) :
    Integrable (fun ω => midRampPairing ω.2 (D.thick h (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1) z) (window D 1 P) :=
  Marks.window_eq_loads (D := D) ▸ (IsMarks.const _).integrable_midRampPairing (isMarks_upper F m ι t ξ 1) (.const z) (Marks.measurable_thick _ _)

theorem integrable_rampDist₂ (m : Marking L) (ι t h ξ P) :
    Integrable (fun ω => rampDist ω.2 (D.thick h (ξ - t) ω) (m.avg F ι t ξ) (m.upper F ι t ξ ω 1)) (window D 1 P) :=
  Marks.window_eq_loads (D := D) ▸ (IsMarks.const _).integrable_rampDist (isMarks_upper F m ι t ξ 1) (Marks.measurable_thick _ _)

theorem test_fixes (hι : ι ≤ 1) (C : ℕ) {K : ℝ} (hK : 0 < K) : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ ε j ∧ ∀ N : ℕ, N ≤ log j ^ 2 → ∀ m ≤ j, ∀ i ≤ N,
    ∀ (c : ℤ) (e : S.V N (j + m)) (t ξ), e.1 = S.term N i (c / ℓ ^ (j + m)) → Far j ξ → ξ + 1 ≤ K * (N + 2) ^ C * √j →
      |(c : ℝ)| ≤ exp (K * (N + 2) ^ C * √j) → let Y := (wide R S N (j + m)).avg F ι t ξ; d2 (R.gate (test m S N (j + m) e) • Y) Y ≤ ε j := by
  have l1 : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
  have lp := log_pos l1
  have T := Tiny.rpow_neg l1 (c := 16⁻¹) (by simp)
  refine ⟨fun j => 2 * √(2 * j + 6) * ((ℓ : ℝ) ^ (-(16⁻¹ * j : ℝ))) ^ (3⁻¹ : ℝ), by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [eventually_good S, eventually_ge_atTop 16, eventually_log_pow_le (C + 1) (c := log ℓ / 8 / (K * (r + |S.β| + 1))) (by positivity)]
    with j good hj small
  refine ⟨by positivity, fun N hN m hm i hi c e t ξ he far hξ hc => ?_⟩
  have a := avg_wide R S F ι t ξ 1 N (j + m)
  have w := wideBox_eq R S F ι t ξ 1 N (j + m)
  simp only [wideBox, map_one, one_smul, inv_one, mul_one] at a w
  dsimp only
  rw [w, ← average_aut a]
  refine ((a.map (R.gate (test m S N _ e) • ·)).d2_le_of_le a.marks (ae_loads.2 fun q hq => ?_)).trans
    (mul_le_of_le_one_left (by positivity) (degree_windowLoads_le ι ξ))
  have hq := mem_primesIn.1 (support_windowLoads ▸ Finsupp.mem_support_iff.2 hq.ne')
  have g := good q (far.mono hq.1)
  have ξ0 := far.nonneg
  have tr : |(S.intTrace q 1 : ℝ)| ≤ exp ((r + |S.β|) * (ξ + 1)) := by
    grw [g.abs_intTrace_le, rpow_def_of_pos (Integers.prime_pos q), add_mul, exp_add, Nat.cast_one, one_mul]
    gcongr ?_ * exp ?_
    · exact le_trans (by nlinarith) (add_one_le_exp _)
    · nlinarith [le_abs_self S.β, abs_nonneg S.β, hq.1, hq.2]
  have size : |(c : ℝ)| * |(S.intTrace q 1 : ℝ)| ^ i < ℓ ^ (j / 4) := calc
    _ ≤ exp ((1 + N * (r + |S.β|)) * (K * (N + 2) ^ C * √j)) := by grw [tr, hc, hξ, ← exp_nat_mul, hi, ← exp_add]; ring_nf; rfl
    _ ≤ exp ((N + 2) * (r + |S.β| + 1) * (K * (N + 2) ^ C * √j)) := by gcongr exp (?_ * _); nlinarith [abs_nonneg S.β]
    _ = exp ((N + 2) ^ (C + 1) * (K * (r + |S.β| + 1)) * √j) := by ring_nf
    _ ≤ exp (j / 8 * log ℓ) := by grw [hN, small, exp_le_exp]; field_simp; simp
    _ < exp ((j / 4 : ℕ) * log ℓ) := by gcongr; rw [div_lt_iff₀ (by simp)]; norm_cast; omega
    _ = _ := by rw [exp_nat_mul, exp_log (by linarith)]
  filter_upwards [F.isFrobenius q] with v fr
  refine (d2_test_wide R (k := j / 8) (by omega) ?_).trans ?_
  · have := g.value_term (N := N) (i := i) fr 1 c (j + m)
    rw [pow_one] at this
    grw [he, this, QuotientAddGroup.norm_mk_le_norm]
    simp only [norm_mul, norm_div, norm_pow, norm_eq_abs, Nat.abs_cast, div_mul_eq_mul_div, ← mul_div_assoc]
    rw [div_lt_one (by positivity)]
    exact (mul_lt_mul_of_pos_left size (by positivity)).trans_le (by rw [← pow_add]; exact pow_le_pow_right₀ l1.le (by omega))
  · gcongr
    · norm_cast; omega
    · rw [rpow_neg (by positivity), Nat.cast_pow, ← rpow_natCast]; gcongr
      · exact l1.le
      · rw [inv_mul_le_iff₀ (by simp)]; norm_cast; omega

variable {S} {N j m n : ℕ} {v : L.Place} {a ε η : ℝ}

theorem test_fixes_upper {σ : GalQ} {d : ℕ} (e : ℕ → S.V N n) (Y : ℕ → L.SubspaceFlag) (Z : L.SubspaceFlag) (kill : ∑ k ∈ .range (d + 1), σ ^ k • e k = 0)
    (fix : ∀ k ≤ d, d2 (R.gate (test m S N n (e k)) • Y k) (Y k) ≤ ε)
    (near : ∀ k, rampDist v a Z ((wide R S N n).act (σ ^ (k + 1)) • Y (k + 1)) ≤ η) :
    rampDist v a (R.gate (test m S N n (e 0)) • Z) Z ≤ d * (ε + 2 * η) := by
  rw [Finset.sum_range_succ', pow_zero, one_smul] at kill
  rw [eq_neg_of_add_eq_zero_right kill, AddChar.map_neg_eq_inv, map_inv, ← rampDist_aut v a (R.gate _), smul_inv_smul, rampDist_comm]
  refine (Finset.le_sum_of_subadditive (fun e => rampDist v a (R.gate (test m S N n e) • Z) Z) (by simp) (fun e e' => ?_) _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (ε + 2 * η) fun k l => ?_).trans (by simp only [Finset.card_range, nsmul_eq_mul, le_rfl]))
  · rw [AddChar.map_add_eq_mul, map_mul, mul_smul, add_comm]
    exact (rampDist_triangle v a _ (R.gate (test m S N n e) • Z) _).trans (by simp)
  set τ := R.gate (test m S N n (σ ^ (k + 1) • e (k + 1)))
  set X := (wide R S N n).act (σ ^ (k + 1)) • Y (k + 1)
  have : rampDist v a (τ • X) X ≤ ε := by
    have : τ * (wide R S N n).act (σ ^ (k + 1)) = (wide R S N n).act (σ ^ (k + 1)) * R.gate (test m S N n (e (k + 1))) := by
      simp only [τ, wide_act, ← map_mul, test, Register.act_mul_push]
    rw [smul_smul, this, mul_smul, rampDist_aut]
    exact (rampDist_le_l2Dist ..).trans (fix _ (Finset.mem_range.1 l))
  linarith [rampDist_triangle v a (τ • Z) (τ • X) Z, rampDist_triangle v a (τ • X) X Z, rampDist_aut v a τ Z X, rampDist_comm v a X Z, near k]

theorem stair_le {y y' : L.SubspaceFlag} (o : R.From (block (S.rank N) true 0 (j + m)) y) (o' : R.From (block (S.rank N) true 0 (j + m)) y')
    (b) {c : ℤ} (unit : ¬(ℓ : ℤ) ∣ c) {e : S.V N (j + m)} (he : e.1 = S.term N (S.basisDeg N b) (c / ℓ ^ (j + m))) :
    midRampPairing v a y y' (R.q (stair (S.rank N) j m 1 0)) -
      midRampPairing v a y y' ((wide R S N (j + m)).act (S.translateBasisElement N b)⁻¹ • R.q (stair (S.rank N) j m (update 1 b 0) 0)) ≤
        (rampDist v a (R.gate (test m S N _ e) • y) y + rampDist v a (R.gate (test m S N _ e) • y') y') / 2 * √m := by
  have d : Disjoint (block (S.rank N) true 0 (j + m) : Set Digit) (spares m) := disjoint_right.2 (by simp)
  have s := R.from_neg_ones (spares m)
  rw [← stair_add_test j m b unit (e := S.translateBasisElement N b • e) (by rw [S.vec_apply, ← he]; rfl), aut_add, wide_act, act_stair j m le_rfl (.inl rfl),
    smul_smul, ← map_mul, test, Register.act_mul_push, inv_smul_smul, map_mul, mul_smul, s.fix (Register.act_on _ _) d, ← test]
  have zero : midRampPairing v a y y' (R.q (-ones (spares m))) = 0 := by
    simpa [show midRampPairing v a y y' 0 = 0 by simpa using abs_midRampPairing_le v a y y' 0] using
      R.midRampPairing_add_right d v a o o' (R.isLat_isMadeWithAuxDigits _).zero s
  generalize R.gate (test m S N _ e) = τ
  have := abs_midRampPairing_sub_left v a (τ • y) (τ • y') y y' (τ • R.q (-ones (spares m)))
  rw [midRampPairing_aut, zero, norm_aut, norm_opposite (R.q_add_neg _), R.norm_ones, card_spares] at this
  linarith [le_of_abs_le this, le_midRampPairing_add v a y y' (R.neutral_q (stair (S.rank N) j m 1 0)) ((in_neutral_aut τ).2 (R.neutral_q (-ones (spares m))))]

theorem low_le_sum (y y' : L.SubspaceFlag) : midRampPairing v a y y' (lowWide R S N j (j + m)) ≤ ∑ b : Fin (S.rank N),
    (midRampPairing v a y y' (R.q (stair (S.rank N) j m 1 0)) - midRampPairing v a y y' (R.q (stair (S.rank N) j m (update 1 b 0) 0))) := by
  have add (c c') := R.q_add c c' ▸ le_midRampPairing_add v a y y' (R.neutral_q c) (R.neutral_q c')
  have h := Finset.le_sum_of_subadditive (fun c => -midRampPairing v a y y' (R.q c))
    (by simp [show midRampPairing v a y y' 0 = 0 by simpa using abs_midRampPairing_le v a y y' 0]) (fun c c' => by linarith [add c c'])
    .univ fun b : Fin (S.rank N) => stair (S.rank N) j m (update 1 b 0) 0
  have := (add _ _).trans_eq (congrArg (fun c => midRampPairing v a y y' (R.q c)) (sum_stair (S.rank N) j m))
  rw [R.q_smul _ (by positivity), midRampPairing_smul_right _ _ _ _ _ (by positivity)] at this
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h ⊢
  linarith

variable (S) [PrimeWeights] [GaloisMarks F S.Good] (hι : ι ∈ Ioc 0 (1 / 2)) {M : ℕ → ℝ}
include hι

theorem midMean_stair (hM : Moderate M) : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ m ≤ j, ∀ t, ∀ h ∈ Ioc 0 (M j), ∀ b,
    let Λ := (wide R S N (j + m)).midMean F ι t h (√j) (3 * √j)
    Λ (R.q (stair (S.rank N) j m 1 0)) - Λ ((wide R S N (j + m)).act (S.translateBasisElement N b)⁻¹ • R.q (stair (S.rank N) j m (update 1 b 0) 0)) ≤ ε j := by
  obtain ⟨C, coeff⟩ := S.exists_coeff_chi_le
  obtain ⟨ε, hε, fix⟩ := test_fixes R S F (show ι ≤ 1 by linarith [hι.2]) (2 * r + 1) (K := 4 * C + 6) (by positivity)
  obtain ⟨δ, hδ, cross⟩ := GaloisMarks.ramp_bound_small (F := F) (ok := S.Good) hι (Moderate.index.pow 10)
  refine ⟨fun j => 2 * |j * √j * δ j + (1 + j) * √j * ε j|, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [fix, cross, bounded_wide R S, eventually_good S, eventually_window D, eventually_far one_pos one_half_pos, eventually_cast_ge 1,
    eventually_log_pow_le (2 * r + 1) one_pos, (show Moderate fun j => M j * (4 * √j) by (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div)).le_exp one_pos]
    with j ⟨ε0, fix⟩ cross bounded good mass far j1 small big N hN m hm t h ⟨h0, h1⟩ b
  rw [one_mul, ← sqrt_eq_rpow] at far
  have s1 : 1 ≤ √j := one_le_sqrt.2 j1
  dsimp only [Marking.midMean]
  rw [← integral_sub (integrable_mid ..) (integrable_mid ..)]
  refine (integral_window_le ((integrable_mid ..).sub (integrable_mid ..)) fun p hp => ?_).trans
    (mul_le_mul_of_nonneg_right (mass _ (far.mono (by linarith))).2 (abs_nonneg _))
  obtain ⟨p3, p4⟩ := mem_primesIn.1 hp
  replace p4 : log p ≤ 4 * √j := by linarith
  have p0 := Integers.log_prime_pos p
  have g := good p (far.mono (by linarith))
  have hi := S.basisDeg_le N b
  set χ := S.chi p (S.basisDeg N b)
  have deg : (χ.natDegree : ℝ) ≤ (N + 2) ^ (2 * r + 1) := mod_cast (g.natDegree_chi _).trans (by gcongr ?_ ^ ?_ <;> omega)
  let e (k) : S.V N (j + m) := ⟨_, S.term_mem hi (χ.coeff k) _⟩
  have fix (k) (l : k ≤ χ.natDegree) := fix N hN m hm _ hi _ (e k) t (√j + k * log p) rfl (far.mono (le_add_of_nonneg_right (by positivity)))
    (by grw [l, deg, p4]; nlinarith [one_le_pow₀ (n := 2 * r + 1) (show (1 : ℝ) ≤ N + 2 by linarith), show 0 ≤ C * (N + 2) ^ (2 * r + 1) * √j by positivity])
    (calc _ ≤ (p : ℝ) ^ (C * (S.basisDeg N b + 1) ^ (2 * r + 1)) := mod_cast coeff p g _ k
      _ ≤ exp (C * (N + 2) ^ (2 * r + 1) * (4 * √j)) := by
        rw [← exp_log (Integers.prime_pos p), ← exp_nat_mul]; push_cast; gcongr; simp
      _ ≤ _ := exp_le_exp.2 (by nlinarith [show 0 ≤ (N + 2) ^ (2 * r + 1) * √j by positivity]))
  refine withError_affine (cross _ (bounded N hN (j + m) (by omega)) t p ⟨g.inertia_le N _, g⟩ (√j + log p) (far.mono (by linarith))) _ _
    (by positivity) (le_abs_self _) ?_
  filter_upwards [F.isFrobenius p, ae_ord_pos D p] with v fr o η near
  replace near (k) := near k (D.thick h (√j - t) (p, v)) (by unfold PrimeDivisors.thick; positivity) (by
    refine mul_le_mul_of_nonneg_right ?_ o.le
    dsimp only
    grw [p4, h1, big _ far, ← exp_add, exp_le_exp]; linarith)
  have η0 := (rampDist_nonneg ..).trans (near 0)
  have up := test_fixes_upper R (v := v) (a := D.thick h (√j - t) (p, v)) (σ := F (p, v)) (η := η) e _ ((wide R S N (j + m)).upper F ι t √j (p, v) 1)
    (Subtype.ext (by simpa [e, smul_comm (χ.coeff _), χ, div_eq_mul_inv, ← map_zsmul] using g.sum_chi_term fr N (S.basisDeg N b) (ℓ ^ (j + m))⁻¹)) fix fun k => by
      rw [Marking.upper, pow_one, map_pow, pow_succ', mul_smul, rampDist_aut]
      convert near k using 2 <;> simp only [Marking.upper, Nat.cast_one, Nat.cast_add] <;> ring_nf
  refine (stair_le R (by simpa [wideBox] using from_wideBox R S F ι t √j 1 N (j + m))
    (by simpa only [Marking.upper, pow_one] using from_wideBox R S F ι t _ _ N _) b (g.not_dvd_chi _) (e := e 0) rfl).trans ?_
  have down := fix 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, zero_mul, add_zero] at down
  grw [up, rampDist_le_l2Dist, down, deg, hN, small, one_mul, show √m ≤ √j by gcongr,
    show √j * (ε j + 2 * η) ≤ j * (ε j + 2 * η) by gcongr; exact sqrt_le_left j.cast_nonneg |>.2 (by nlinarith)]
  nlinarith [show 0 ≤ (1 + j) * √j * ε j by positivity]

theorem midMean_flat (hM : Moderate M) : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ∈ Icc j (2 * j), ∀ t ξ P, ∀ h ∈ Ioc 0 (M j),
    h⁻¹ ≤ M j → Far j ξ → Far j P → (wide R S N n).midMean F ι t h ξ P (lowWide R S N j n) ≤ ε j := by
  obtain ⟨ε, hε, low⟩ := midMean_stair R S F hι hM
  obtain ⟨δ, hδ, alike⟩ := GaloisMarks.alike_of_fixed (F := F) (ok := S.Good) hι ((Moderate.index.pow 10).max hM)
  refine ⟨fun j => j * |ε j + 2 * δ j| + 2 * δ j, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [low, alike, bounded_wide R S, eventually_bounded L S, eventually_far one_pos one_half_pos, eventually_cast_ge 16, eventually_cast_ge gauss4]
    with j low alike bounded size far j1 j4 N hN n ⟨l, hm⟩ t ξ P h hh inv hξ hP
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  obtain ⟨rank, index, -⟩ := size N hN
  have rank : (S.rank N + 1 : ℝ) ≤ j := by have := S.rank_pos N; norm_cast; omega
  have mj : m ≤ j := by omega
  rw [one_mul, ← sqrt_eq_rpow] at far
  have far' : Far j (3 * √j) := far.mono (by linarith [sqrt_nonneg j])
  replace alike (c : Digit →₀ ℝ) (l : c.sum (fun _ a => a ^ 2) ≤ (S.rank N * m + m) * (2 * j) ^ 2) :=
    alike _ (bounded_mono (bounded N hN _ hm) le_sup_left) t h hh.1 (le_sup_of_le_right hh.2) (le_sup_of_le_right inv) _ (R.neutral_q c) (R.mean_q c) <| by
      rw [MomentLE, R.law_q, lintegral_gauss4]
      refine ENNReal.ofReal_le_ofReal (le_sup_of_le_left ?_)
      have := gauss4_nonneg
      grw [l, coe_toNNReal _ (by positivity), ← add_one_mul, rank, mj, j4]
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) j) 9]
  obtain ⟨c, move⟩ := alike (ones (block (S.rank N) true j (j + m)))
    (le_trans (by simp) (le_mul_of_one_le_right (by positivity) (by nlinarith))) ⊤ (by simp)
    (le_sup_of_le_left (by simpa using one_le_pow₀ (by linarith))) fun g _ => act_low ..
  replace move (ξ P a b) := abs_le.1 (move ξ P a b 1)
  simp only [map_one, one_smul] at move
  suffices (wide R S N (j + m)).midMean F ι t h (√j) (3 * √j) (lowWide R S N j (j + m)) ≤ j * |ε j + 2 * δ j| by
    linarith [(move _ _ hξ hP).2, (move _ _ far far').1]
  have I (z z') := (integrable_mid F (wide R S N (j + m)) ι t h √j (3 * √j) z).sub' (integrable_mid F (wide R S N (j + m)) ι t h √j _ z')
  refine (integral_mono (integrable_mid ..) (integrable_finsetSum _ fun _ _ => I _ _) fun _ => low_le_sum R _ _).trans ?_
  rw [integral_finsetSum _ fun _ _ => I _ _]
  refine (Finset.sum_le_card_nsmul _ _ |ε j + 2 * δ j| fun b _ => le_trans ?_ (le_abs_self _)).trans (by rw [Finset.card_fin, nsmul_eq_mul]; gcongr; linarith)
  have le : update (1 : ℕ → ℕ) b 0 ≤ 1 := by simp
  obtain ⟨c, move⟩ := alike _ ((sum_stair_sq (S.rank N) j m le).trans (by gcongr)) (S.kernel N 1) (S.finrank_field N 1 ▸ Module.finrank_pos.ne')
    (le_sup_of_le_left ((Nat.cast_le.2 index).trans (le_self_pow₀ (by linarith) (by simp)))) fun g k => act_stair j m le (.inr k)
  have one := move _ _ far far' 1
  rw [map_one, one_smul] at one
  have other := move _ _ far far' (S.translateBasisElement N b)⁻¹
  have := low N hN m mj t h hh b
  rw [integral_sub (integrable_mid ..) (integrable_mid ..)]
  simp only [Marking.midMean, abs_le] at this one other
  linarith

theorem wideBox_flat : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → ∀ n ∈ Icc j (2 * j), ∀ t ξ g, Far j ξ →
    pair (wideBox R S F ι t ξ g N n) (lowWide R S N j n) ≤ ε j := by
  obtain ⟨ε, hε, flat⟩ := midMean_flat R S F hι (.const 1)
  refine ⟨fun j => 4 * ε j, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [flat, eventually_window D] with j flat mass N hN n hn t ξ g far
  have pos (ξ g) := pair_wideBox_low R S F ι t ξ g N (j := j) (n := n) (by grind)
  have e : pair (wideBox R S F ι t ξ g N n) (lowWide R S N j n) = pair ((wide R S N n).avg F ι t ξ) (lowWide R S N j n) := by
    rw [← pair_aut ((wide R S N n).act g) (Marking.avg ..), wideBox, wide_act, act_low]
  have := (integral_mono (integrable_const (pair (wideBox R S F ι t ξ g N n) (lowWide R S N j n) / 2)) (integrable_mid ..) fun ω => ?_).trans
    (flat N hN n hn t ξ ξ 1 (by simp) (by simp) far far)
  · rw [integral_const, smul_eq_mul] at this; nlinarith [(mass ξ far).1, pos ξ g]
  · dsimp only
    grw [div_le_iff₀' two_pos, ← le_midRampPairing, ← pair_le_rampPairing, ← pair_le_rampPairing, e, Marking.upper, pow_one, ← pos, add_zero]

end GaussianFoundations.Motives.Boxes
end
end

