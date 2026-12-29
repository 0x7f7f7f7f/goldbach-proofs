import Mathlib

section WLDiscGroup

/-! A finite wild image can be separated from one by a single finite quotient.
Equality in that quotient together with equality on all tame coordinates
then determines a unique image in the original group. -/

namespace WL

theorem avoid_finite {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q]
    [CompactSpace Q] [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q]
    (P : Set Q) (hP : P.Finite) :
    ∃ N : Subgroup Q, N.Normal ∧ IsOpen (N : Set Q) ∧ ∀ x ∈ P, x ∈ N → x = 1 := by
  have hopen : IsOpen (P \ {1})ᶜ := (hP.sdiff.isClosed).isOpen_compl
  have hmem : (1 : Q) ∈ (P \ {1})ᶜ := fun h => h.2 rfl
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hmem
  refine ⟨M.toSubgroup, M.isNormal', M.isOpen', fun x hx hmx => ?_⟩
  by_contra hn
  exact hM hmx ⟨hx, hn⟩

theorem finite_quotient {Q : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q]
    [IsTopologicalGroup Q] (N : Subgroup Q) (hn : IsOpen (N : Set Q)) : Finite (Q ⧸ N) :=
  N.quotient_finite_of_isOpen hn

variable {G Q H β Z : Type} [Group G] [Group Q] [Group H]
  [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Q]

private theorem finite_coordinates (σ : G →* Q) (χ : G → β → Z)
    (hσ : ∀ M : Subgroup Q, IsOpen (M : Set Q) → IsClopen (σ ⁻¹' (M : Set Q)))
    (hχ : ∀ b, IsOpen {g | χ g b ≠ χ 1 b})
    (N : Subgroup Q) (hn : IsOpen (N : Set Q))
    (ha : ∀ g, χ g = χ 1 → σ g ∈ N → σ g = 1)
    (M : Subgroup Q) (hm : IsOpen (M : Set Q)) :
    ∃ S : Finset β, ∀ g, σ g ∈ N → (∀ b ∈ S, χ g b = χ 1 b) → σ g ∈ M := by
  let C := (σ ⁻¹' (N : Set Q)) ∩ (σ ⁻¹' (M : Set Q))ᶜ
  have hC : IsCompact C :=
    ((hσ N hn).isClosed.inter (hσ M hm).isOpen.isClosed_compl).isCompact
  let U := fun b : β => {g | χ g b ≠ χ 1 b}
  have hcover : C ⊆ ⋃ b, U b := by
    intro g hg
    have he : χ g ≠ χ 1 := by
      intro he
      apply hg.2
      change σ g ∈ M
      rw [ha g he hg.1]
      exact M.one_mem
    exact Set.mem_iUnion.mpr (Function.ne_iff.mp he)
  obtain ⟨S, hS⟩ := hC.elim_finite_subcover U hχ hcover
  refine ⟨S, fun g hgn hfix => ?_⟩
  by_contra hgm
  obtain ⟨b, hb, hne⟩ := Set.mem_iUnion₂.mp (hS (show g ∈ C from ⟨hgn, hgm⟩))
  exact hne (hfix b hb)

theorem combine (σ : G →* Q) (χ : G → β → Z)
    (hσ : ∀ M : Subgroup Q, IsOpen (M : Set Q) → IsClopen (σ ⁻¹' (M : Set Q)))
    (hχ : ∀ b, IsOpen {g | χ g b ≠ χ 1 b})
    (hc : ∀ x y : G, χ x = χ y → χ (x⁻¹ * y) = χ 1)
    (N : Subgroup Q) [N.Normal] (hn : IsOpen (N : Set Q))
    (ha : ∀ g, χ g = χ 1 → σ g ∈ N → σ g = 1)
    (f : H →* Q ⧸ N) (ψ : H → β → Z)
    (hex : ∀ h, ∃ g, χ g = ψ h ∧ QuotientGroup.mk' N (σ g) = f h)
    (hmul : ∀ h h' g g', χ g = ψ h → χ g' = ψ h' → χ (g * g') = ψ (h * h')) :
    ∃ τ : H →* Q,
      (∀ h g, χ g = ψ h → QuotientGroup.mk' N (σ g) = f h → τ h = σ g) ∧
      ∀ M : Subgroup Q, IsOpen (M : Set Q) →
        ∃ S : Finset β, ∀ h, f h = 1 → (∀ b ∈ S, ψ h b = χ 1 b) → τ h ∈ M := by
  choose lift hcoord hquot using hex
  have huniq (h : H) (g : G) (he : χ g = ψ h) (hf : QuotientGroup.mk' N (σ g) = f h) :
      σ (lift h) = σ g := by
    have hmem : σ ((lift h)⁻¹ * g) ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' N (σ ((lift h)⁻¹ * g)) = 1
      rw [map_mul, map_inv, map_mul, map_inv, hquot, hf, inv_mul_cancel]
    have hval := ha _ (hc _ _ ((hcoord h).trans he.symm)) hmem
    rw [map_mul, map_inv] at hval
    exact inv_mul_eq_one.mp hval
  have hgroup (h h' : H) : σ (lift (h * h')) = σ (lift h) * σ (lift h') := by
    rw [← map_mul]
    apply huniq _ _ (hmul h h' _ _ (hcoord h) (hcoord h'))
    rw [map_mul, map_mul, hquot, hquot, map_mul]
  refine ⟨MonoidHom.mk' (fun h => σ (lift h)) hgroup, huniq, fun M hm => ?_⟩
  obtain ⟨S, hS⟩ := finite_coordinates σ χ hσ hχ N hn ha M hm
  refine ⟨S, fun h hh he => hS (lift h) ?_ ?_⟩
  · exact (QuotientGroup.eq_one_iff _).mp ((hquot h).trans hh)
  · rw [hcoord h]
    exact he

end WL

end WLDiscGroup

section WLDiscKrull

/-! Krull compactness over a possibly imperfect field. On each finite
subextension there are only finitely many restrictions of automorphisms. -/

namespace WL

open Filter
open scoped Topology

variable {E L : Type} [Field E] [Field L] [Algebra E L]

private theorem restriction_value (U : Ultrafilter Gal(L/E)) (F : IntermediateField E L)
    [FiniteDimensional E F] : ∃ φ : F →ₐ[E] L, ∀ᶠ g : Gal(L/E) in U, ∀ x : F, g x = φ x := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact Eventually.of_forall fun g => ⟨g.toAlgHom.comp F.val, fun _ => rfl⟩

variable [Algebra.IsIntegral E L]

private theorem limit_value (U : Ultrafilter Gal(L/E)) (x : L) :
    ∃ y : L, ∀ᶠ g : Gal(L/E) in U, g x = y := by
  let F := IntermediateField.adjoin E ({x} : Set L)
  have : FiniteDimensional E F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  obtain ⟨φ, hφ⟩ := restriction_value U F
  let x' : F := ⟨x, IntermediateField.mem_adjoin_simple_self E x⟩
  exact ⟨φ x', hφ.mono fun _ hg => hg x'⟩

private theorem limit_automorphism (U : Ultrafilter Gal(L/E)) :
    ∃ σ : Gal(L/E), ∀ x : L, ∀ᶠ g : Gal(L/E) in U, g x = σ x := by
  choose f hf using limit_value U
  let φ : L →ₐ[E] L := {
    toFun := f
    map_zero' := by
      obtain ⟨g, hg⟩ := (hf 0).exists
      exact hg.symm.trans (map_zero g)
    map_one' := by
      obtain ⟨g, hg⟩ := (hf 1).exists
      exact hg.symm.trans (map_one g)
    map_add' := by
      intro x y
      obtain ⟨g, hg, hx, hy⟩ := ((hf (x + y)).and ((hf x).and (hf y))).exists
      rw [← hg, ← hx, ← hy, map_add]
    map_mul' := by
      intro x y
      obtain ⟨g, hg, hx, hy⟩ := ((hf (x * y)).and ((hf x).and (hf y))).exists
      rw [← hg, ← hx, ← hy, map_mul]
    commutes' := by
      intro r
      obtain ⟨g, hg⟩ := (hf (algebraMap E L r)).exists
      exact hg.symm.trans (g.commutes r)
  }
  exact ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), hf⟩

theorem compact_gal (E L : Type) [Field E] [Field L] [Algebra E L] [Algebra.IsIntegral E L] :
    CompactSpace Gal(L/E) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr ?_⟩
  intro U _
  obtain ⟨σ, hσ⟩ := limit_automorphism U
  refine ⟨σ, Set.mem_univ _, ?_⟩
  intro S hS
  have hpre : (fun g => σ * g) ⁻¹' S ∈ 𝓝 1 :=
    ((continuous_const.mul continuous_id).tendsto' 1 σ (mul_one σ)) hS
  obtain ⟨F, hF, hsub⟩ := (krullTopology_mem_nhds_one_iff E L _).mp hpre
  obtain ⟨φ, hφ⟩ := restriction_value U F
  have he (x : F) : φ x = σ x := by
    obtain ⟨g, hg, hx⟩ := (hφ.and (hσ x)).exists
    exact (hg x).symm.trans hx
  apply mem_of_superset hφ
  intro g hg
  have hfix : σ⁻¹ * g ∈ F.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change σ.symm (g x) = x
    rw [show g x = σ x from (hg ⟨x, hx⟩).trans (he _)]
    exact σ.symm_apply_apply x
  have hgS : σ * (σ⁻¹ * g) ∈ S := hsub hfix
  rwa [mul_inv_cancel_left] at hgS

variable {Q : Type} [Group Q] [TopologicalSpace Q]

theorem sigma_clopen (σ : Gal(L/E) →* Q)
    (hσ : ∀ M : Subgroup Q, IsOpen (M : Set Q) →
      ∃ T : Finset L, ∀ g : Gal(L/E), (∀ x ∈ T, g x = x) → σ g ∈ M)
    (M : Subgroup Q) (hm : IsOpen (M : Set Q)) :
    IsClopen (σ ⁻¹' (M : Set Q)) := by
  obtain ⟨T, hT⟩ := hσ M hm
  have ho : IsOpen (⋂ x ∈ T, (MulAction.stabilizer Gal(L/E) x : Set Gal(L/E))) :=
    isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral x
  have h1 : (1 : Gal(L/E)) ∈ ⋂ x ∈ T, (MulAction.stabilizer Gal(L/E) x : Set Gal(L/E)) :=
    Set.mem_iInter₂.mpr fun _ _ => Subgroup.one_mem _
  have hop : IsOpen ((M.comap σ) : Set Gal(L/E)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    apply mem_of_superset (ho.mem_nhds h1)
    exact fun g hg => hT g fun x hx => Set.mem_iInter₂.mp hg x hx
  exact ⟨(M.comap σ).isClosed_of_isOpen hop, hop⟩

theorem moved_open (E : Type) [Field E] [Algebra E L] [Algebra.IsIntegral E L] (x : L) :
    IsOpen {g : Gal(L/E) | g x ≠ x} :=
  ((MulAction.stabilizer Gal(L/E) x).isClosed_of_isOpen
    (stabilizer_isOpen_of_isIntegral x)).isOpen_compl

theorem combine_gal {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (S : Set L) (σ : Gal(L/E) →* Q)
    (hσ : ∀ M : Subgroup Q, IsOpen (M : Set Q) →
      ∃ T : Finset L, ∀ g : Gal(L/E), (∀ x ∈ T, g x = x) → σ g ∈ M)
    (N : Subgroup Q) [N.Normal] (hn : IsOpen (N : Set Q))
    (ha : ∀ g : Gal(L/E), (∀ b : S, g b = b.val) → σ g ∈ N → σ g = 1)
    (f : Gal(Ω/K) →* Q ⧸ N) (ψ : Gal(Ω/K) → S → L)
    (hex : ∀ h, ∃ g : Gal(L/E), (∀ b : S, g b = ψ h b) ∧ QuotientGroup.mk' N (σ g) = f h)
    (hmul : ∀ h h' (g g' : Gal(L/E)), (∀ b : S, g b = ψ h b) → (∀ b : S, g' b = ψ h' b) →
      ∀ b : S, (g * g') b = ψ (h * h') b) :
    ∃ τ : Gal(Ω/K) →* Q,
      (∀ h (g : Gal(L/E)), (∀ b : S, g b = ψ h b) → QuotientGroup.mk' N (σ g) = f h →
        τ h = σ g) ∧
      ∀ M : Subgroup Q, IsOpen (M : Set Q) →
        ∃ T : Finset S, ∀ h, f h = 1 → (∀ b ∈ T, ψ h b = b.val) → τ h ∈ M := by
  let := compact_gal E L
  let χ := fun g : Gal(L/E) => fun b : S => g b
  have hc (x y : Gal(L/E)) (h : χ x = χ y) : χ (x⁻¹ * y) = χ 1 := by
    funext b
    change x.symm (y b) = b.val
    rw [← show x b = y b from congrFun h b]
    exact x.symm_apply_apply _
  obtain ⟨τ, hτ, hfin⟩ := combine σ χ (sigma_clopen σ hσ) (fun b => moved_open E b.val)
    hc N hn (fun g he => ha g (congrFun he)) f ψ
    (fun h => (hex h).imp fun _ he => ⟨funext he.1, he.2⟩)
    (fun h h' g g' he he' => funext (hmul h h' g g' (congrFun he) (congrFun he')))
  exact ⟨τ, fun h g he => hτ h g (funext he), hfin⟩

end WL

end WLDiscKrull

section WLDiscCohom

/-! The scalar extension and splitting conditions for relative lifting. -/

namespace WL

variable {Γ Δ : Type} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]

def H1Onto (p : ℕ) (φ : Δ →* Γ) : Prop :=
  ∀ c : Δ →* Multiplicative (ZMod p), IsLocallyConstant c →
    ∃ b : Γ →* Multiplicative (ZMod p), IsLocallyConstant b ∧ ∀ x, b (φ x) = c x

def H2Pull (p : ℕ) (a : Δ →* Γ) : Prop :=
  ∀ c : Γ → Γ → ZMod p, IsLocallyConstant (Function.uncurry c) →
    (∀ x y z, c x y + c (x * y) z = c y z + c x (y * z)) →
    ∃ b : Δ → ZMod p, IsLocallyConstant b ∧ ∀ x y, b (x * y) = b x + b y + c (a x) (a y)

end WL

end WLDiscCohom

section WLDiscStep

/-! A change of variables on two groups preserving the restriction map. -/

namespace WL

variable {Γ Δ : Type} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]

structure Steps (φ : Δ →* Γ) (step : (Γ →* Γ) → (Δ →* Δ) → Prop) : Prop where
  refl : step (MonoidHom.id Γ) (MonoidHom.id Δ)
  comp : ∀ {a d a' d'}, step a d → step a' d' → step (a.comp a') (d.comp d')
  continuous_left : ∀ {a d}, step a d → Continuous a
  continuous_right : ∀ {a d}, step a d → Continuous d
  comm : ∀ {a d}, step a d → ∀ x, a (φ x) = φ (d x)

def overSubgroup (φ : Δ →* Γ) (U : Subgroup Γ) : U.comap φ →* U :=
  MonoidHom.mk' (fun x => ⟨φ x, x.property⟩) fun _ _ => Subtype.ext (map_mul φ _ _)

def onSubgroup (a : Γ →* Γ) (U : Subgroup Γ) (ha : ∀ x ∈ U, a x ∈ U) : U →* U :=
  MonoidHom.mk' (fun x => ⟨a x, ha x x.property⟩) fun _ _ => Subtype.ext (map_mul a _ _)

def Splits {p : ℕ} (a : Γ →* Γ) (c : Γ → Γ → ZMod p) : Prop :=
  ∃ b : Γ → ZMod p, IsLocallyConstant b ∧ ∀ x y, b (x * y) = b x + b y + c (a x) (a y)

def Cocycle {p : ℕ} (c : Γ → Γ → ZMod p) : Prop :=
  IsLocallyConstant (Function.uncurry c) ∧
    ∀ x y z, c x y + c (x * y) z = c y z + c x (y * z)

structure SolvableOn (p : ℕ) (φ : Δ →* Γ) (step : (Γ →* Γ) → (Δ →* Δ) → Prop)
    (U : Subgroup Γ) : Prop where
  h1 : H1Onto p (overSubgroup φ U)
  h2 : ∀ (I : Type) [Finite I] (c : I → U → U → ZMod p), (∀ i, Cocycle (c i)) →
    ∃ (a : Γ →* Γ) (d : Δ →* Δ) (ha : ∀ x ∈ U, a x ∈ U),
      step a d ∧ ∀ i, Splits (onSubgroup a U ha) (c i)

end WL

end WLDiscStep

section WLDiscCoords

/-! Passing from a scalar extension property to a finite elementary abelian kernel. -/

namespace WL

open scoped IsMulCommutative

variable {p : ℕ} {M Γ Δ : Type} [Group M] [Group Γ] [Group Δ]
variable [TopologicalSpace Γ] [TopologicalSpace Δ]

theorem lc_pi {I X Y : Type} [Finite I] [TopologicalSpace X] {f : X → I → Y}
    (hf : ∀ i, IsLocallyConstant (fun x => f x i)) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h : ∀ᶠ y in nhds x, ∀ i, f y i = f x i :=
    Filter.eventually_all.mpr fun i => (hf i).eventually_eq x
  exact h.mono fun _ hy => funext hy

theorem lc_subtype {X Y : Type} [TopologicalSpace X] {S : Y → Prop} {f : X → Subtype S}
    (hf : IsLocallyConstant fun x => (f x).val) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  exact fun x => (hf.eventually_eq x).mono fun _ hy => Subtype.ext hy

private theorem basis_coords {V : Type} [AddCommGroup V] [Fact p.Prime] [Finite V]
    [Module (ZMod p) V] :
    ∃ (I : Type) (_ : Finite I), Nonempty (V ≃+ (I → ZMod p)) := by
  let e := (Module.finBasis (ZMod p) V).equivFun
  exact ⟨_, inferInstance, ⟨e.toAddEquiv⟩⟩

theorem elementary_coords {M : Type} [CommGroup M] [Fact p.Prime] [Finite M]
    (hp : ∀ m : M, m ^ p = 1) :
    ∃ (I : Type) (_ : Finite I) (e : M ≃ (I → ZMod p)), ∀ x y, e (x * y) = e x + e y := by
  have hz (m : Additive M) : p • m = 0 := by
    apply Additive.toMul.injective
    rw [toMul_nsmul, hp, toMul_zero]
  let _ : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule hz
  have : Finite (Additive M) := Finite.of_equiv M Additive.ofMul
  obtain ⟨I, hI, ⟨e⟩⟩ := basis_coords (p := p) (V := Additive M)
  exact ⟨I, hI, Additive.ofMul.trans e.toEquiv,
    fun x y => map_add e (Additive.ofMul x) (Additive.ofMul y)⟩

theorem H1Onto.elementary [Fact p.Prime] [IsMulCommutative M] [Finite M]
    {φ : Δ →* Γ} (hφ : H1Onto p φ) (hp : ∀ m : M, m ^ p = 1)
    (c : Δ →* M) (hc : IsLocallyConstant c) :
    ∃ b : Γ →* M, IsLocallyConstant b ∧ ∀ x, b (φ x) = c x := by
  obtain ⟨I, hI, e, he⟩ := elementary_coords hp
  let d : I → Δ →* Multiplicative (ZMod p) := fun i =>
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (e (c x) i)) (by
      intro x y
      rw [map_mul, he, Pi.add_apply, ofAdd_add])
  have hd (i : I) : IsLocallyConstant (d i) :=
    hc.comp (fun m => Multiplicative.ofAdd (e m i))
  choose b hb hbc using fun i => hφ (d i) (hd i)
  let w := fun x : Γ => fun i : I => (b i x).toAdd
  have hw : IsLocallyConstant w := lc_pi fun i => (hb i).comp Multiplicative.toAdd
  have hmul (x y : Γ) : e.symm (w (x * y)) = e.symm (w x) * e.symm (w y) := by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    funext i
    dsimp only [w, Pi.add_apply]
    rw [map_mul, toAdd_mul]
  refine ⟨MonoidHom.mk' (fun x => e.symm (w x)) hmul, hw.comp e.symm, fun x => ?_⟩
  change e.symm (w (φ x)) = c x
  apply e.symm_apply_eq.mpr
  funext i
  dsimp only [w]
  rw [hbc]
  rfl

end WL

end WLDiscCoords

section WLDiscDefect

/-! Correcting a local homomorphism by a character of the global group. -/

namespace WL

variable {Γ Δ H B : Type} [Group Γ] [Group Δ] [Group H] [Group B]
variable [TopologicalSpace Γ] [TopologicalSpace Δ]

def CentralOver (π : H →* B) (f : Γ →* B) : Prop :=
  ∀ g : Γ, ∀ x : H, π x = f g → ∀ m : π.ker, Commute x (m : H)

theorem correct_local {p : ℕ} [Fact p.Prime] (π : H →* B)
    [IsMulCommutative π.ker] [Finite π.ker] (hp : ∀ m : π.ker, m ^ p = 1)
    (f : Γ →* B) (hcen : CentralOver π f) (φ : Δ →* Γ) (hφ : Continuous φ)
    (hs : H1Onto p φ) (h : Δ →* H) (hh : IsLocallyConstant h)
    (hhf : ∀ δ, π (h δ) = f (φ δ)) (a : Γ →* H) (ha : IsLocallyConstant a)
    (haf : ∀ g, π (a g) = f g) :
    ∃ τ : Γ →* H, IsLocallyConstant τ ∧ (∀ g, π (τ g) = f g) ∧ ∀ δ, τ (φ δ) = h δ := by
  let d : Δ → π.ker := fun δ => ⟨h δ * (a (φ δ))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hhf, haf, mul_inv_cancel]⟩
  have hd (δ : Δ) : (d δ : H) * a (φ δ) = h δ := inv_mul_cancel_right _ _
  have hdm (δ ε : Δ) : d (δ * ε) = d δ * d ε := by
    apply Subtype.ext
    apply mul_right_cancel (b := a (φ (δ * ε)))
    rw [hd, Subgroup.coe_mul, map_mul, map_mul, map_mul]
    have hc := hcen (φ δ) _ (haf _) (d ε)
    rw [← hd δ, ← hd ε, mul_assoc, ← mul_assoc (a (φ δ)), hc.eq]
    group
  have hdl : IsLocallyConstant d :=
    lc_subtype (f := d) (hh.comp₂ (ha.comp_continuous hφ) (fun x y => x * y⁻¹))
  obtain ⟨b, hb, hbd⟩ := hs.elementary hp (MonoidHom.mk' d hdm) hdl
  let t := fun g => (b g : H) * a g
  have ht (x y : Γ) : t (x * y) = t x * t y := by
    have hc := hcen x _ (haf x) (b y)
    dsimp only [t]
    rw [map_mul, map_mul, Subgroup.coe_mul, mul_assoc (b x : H) (a x), ← mul_assoc (a x), hc.eq]
    group
  refine ⟨MonoidHom.mk' t ht, hb.comp₂ ha (fun m x => (m : H) * x), ?_, ?_⟩
  · intro g
    change π ((b g : H) * a g) = f g
    rw [map_mul, MonoidHom.mem_ker.mp (b g).property, one_mul, haf]
  · intro δ
    change (b (φ δ) : H) * a (φ δ) = h δ
    rw [hbd]
    exact hd δ

end WL

end WLDiscDefect

section WLDiscCentral

/-! A finite list of scalar obstructions for a relative central embedding problem. -/

namespace WL

open scoped IsMulCommutative

variable {Γ H B : Type} [Group Γ] [Group H] [Group B]
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

private theorem factor_set (π : H →* B) (hπ : Function.Surjective π)
    (f : Γ →* B) (hf : IsLocallyConstant f) (hcen : CentralOver π f) :
    ∃ (s : Γ → H) (c : Γ → Γ → π.ker),
      IsLocallyConstant s ∧ (∀ x, π (s x) = f x) ∧
      IsLocallyConstant (Function.uncurry c) ∧
      (∀ x y, (c x y : H) * s (x * y) = s x * s y) ∧
      ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z) := by
  choose r hr using hπ
  let s := r ∘ f
  have hs : IsLocallyConstant s := hf.comp r
  have he (x : Γ) : π (s x) = f x := hr _
  let c : Γ → Γ → π.ker := fun x y => ⟨s x * s y * (s (x * y))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, he, he, he, map_mul, mul_inv_cancel]⟩
  have hc (x y : Γ) : (c x y : H) * s (x * y) = s x * s y := inv_mul_cancel_right _ _
  have hl : IsLocallyConstant (Function.uncurry c) := by
    apply lc_subtype
    exact ((hs.comp_continuous continuous_fst).comp₂ (hs.comp_continuous continuous_snd)
      (· * ·)).comp₂ (hs.comp_continuous continuous_mul) (fun x y => x * y⁻¹)
  refine ⟨s, c, hs, he, hl, hc, fun x y z => ?_⟩
  apply Subtype.ext
  apply mul_right_cancel (b := s (x * y * z))
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, hc, ← mul_assoc, hc]
  rw [mul_assoc x y z, mul_assoc (c y z : H), hc, ← mul_assoc (c y z : H)]
  rw [← (hcen x _ (he x) (c y z)).eq, mul_assoc, mul_assoc, hc]

omit [IsTopologicalGroup Γ] in
private theorem split_section {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] (π : H →* B)
    (f : Γ →* B) (hcen : CentralOver π f) (s : Γ → H) (c : Γ → Γ → π.ker)
    (hs : IsLocallyConstant s) (he : ∀ x, π (s x) = f x)
    (hc : ∀ x y, (c x y : H) * s (x * y) = s x * s y)
    (a : Γ' →* Γ) (ha : Continuous a) (b : Γ' → π.ker)
    (hb : IsLocallyConstant b) (hbc : ∀ x y, b (x * y) = b x * b y * c (a x) (a y)) :
    ∃ τ : Γ' →* H, IsLocallyConstant τ ∧ ∀ g, π (τ g) = f (a g) := by
  let t := fun g => (b g : H) * s (a g)
  have ht (x y : Γ') : t (x * y) = t x * t y := by
    dsimp only [t]
    rw [hbc, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, hc]
    rw [mul_assoc (b x : H) (s (a x)), ← mul_assoc (s (a x)), (hcen _ _ (he _) (b y)).eq]
    group
  refine ⟨MonoidHom.mk' t ht, hb.comp₂ (hs.comp_continuous ha) (fun m x => (m : H) * x), ?_⟩
  intro g
  change π ((b g : H) * s (a g)) = f (a g)
  rw [map_mul, MonoidHom.mem_ker.mp (b g).property, one_mul, he]

theorem finite_obstruction {p : ℕ} [Fact p.Prime] (π : H →* B)
    [IsMulCommutative π.ker] [Finite π.ker] (hp : ∀ m : π.ker, m ^ p = 1)
    (hπ : Function.Surjective π) (f : Γ →* B) (hf : IsLocallyConstant f)
    (hcen : CentralOver π f) :
    ∃ (I : Type) (_ : Finite I) (c : I → Γ → Γ → ZMod p), (∀ i, Cocycle (c i)) ∧
      ∀ (Γ' Δ' : Type) [Group Γ'] [Group Δ'] [TopologicalSpace Γ'] [TopologicalSpace Δ']
        (a : Γ' →* Γ), Continuous a →
        (∀ i, ∃ b : Γ' → ZMod p, IsLocallyConstant b ∧
          ∀ x y, b (x * y) = b x + b y + c i (a x) (a y)) →
        ∀ φ : Δ' →* Γ', Continuous φ → H1Onto p φ →
          ∀ h : Δ' →* H, IsLocallyConstant h → (∀ δ, π (h δ) = f (a (φ δ))) →
            ∃ τ : Γ' →* H, IsLocallyConstant τ ∧ (∀ g, π (τ g) = f (a g)) ∧
              ∀ δ, τ (φ δ) = h δ := by
  obtain ⟨I, hI, e, he⟩ := elementary_coords hp
  obtain ⟨s, c, hs, heq, hl, hc, hcoc⟩ := factor_set π hπ f hf hcen
  let d := fun i : I => fun x y : Γ => e (c x y) i
  refine ⟨I, hI, d, ?_, ?_⟩
  · intro i
    refine ⟨hl.comp (fun x => e x i), ?_⟩
    intro x y z
    have h := congrArg e (hcoc x y z)
    rw [he, he] at h
    exact congrFun h i
  intro Γ' Δ' _ _ _ _ a ha hsplit φ hφ h₁ h hh hhf
  choose b hb hbc using hsplit
  let v := fun x : Γ' => e.symm (fun i => b i x)
  have hv : IsLocallyConstant v := (lc_pi (f := fun x i => b i x) hb).comp e.symm
  have hvc (x y : Γ') : v (x * y) = v x * v y * c (a x) (a y) := by
    apply e.injective
    dsimp only [v]
    rw [he, he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    exact funext fun i => hbc i x y
  obtain ⟨τ, hτ, hτf⟩ := split_section π f hcen s c hs heq hc a ha v hv hvc
  exact correct_local π hp (f.comp a) (fun g => hcen (a g)) φ hφ h₁ h hh hhf τ hτ hτf

end WL

end WLDiscCentral

section WLDiscPGroup

/-! Successive central lifts along finite p-groups. The next change of
variables is chosen only after the preceding lift has been constructed. -/

namespace WL

variable {Γ Δ H B : Type} [Group Γ] [Group Δ] [Group H] [Group B]
variable [TopologicalSpace Γ] [TopologicalSpace Δ] {p : ℕ}

def SplitSteps (p : ℕ) (step : (Γ →* Γ) → (Δ →* Δ) → Prop) : Prop :=
  ∀ (I : Type) [Finite I] (c : I → Γ → Γ → ZMod p), (∀ i, Cocycle (c i)) →
    ∃ (a : Γ →* Γ) (d : Δ →* Δ), step a d ∧ ∀ i, Splits a (c i)

def LiftAfter (φ : Δ →* Γ) (step : (Γ →* Γ) → (Δ →* Δ) → Prop) (π : H →* B)
    (f : Γ →* B) (h : Δ →* H) : Prop :=
  ∃ (a : Γ →* Γ) (d : Δ →* Δ) (τ : Γ →* H), step a d ∧ IsLocallyConstant τ ∧
    (∀ g, π (τ g) = f (a g)) ∧ ∀ δ, τ (φ δ) = h (d δ)

variable [Fact p.Prime]

private theorem central_part [Finite H] (hH : IsPGroup p H) (π : H →* B) (hn : π.ker ≠ ⊥) :
    ∃ C : Subgroup H, C ≤ π.ker ∧ C ≤ Subgroup.center H ∧ Nat.card C = p ∧
      Nat.card (H ⧸ C) < Nat.card H := by
  have := hH.isNilpotent
  let Z := π.ker ⊓ Subgroup.center H
  have hZ : Z ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hn
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ
  have hd : p ∣ Nat.card Z :=
    ((hH.to_subgroup Z).dvd_orderOf hx).trans (orderOf_dvd_natCard x)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Z) p hd
  let C := Subgroup.zpowers (y : H)
  have hc : Nat.card C = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hy]
  have hle : C ≤ Z := Subgroup.zpowers_le.mpr y.property
  refine ⟨C, hle.trans inf_le_left, hle.trans inf_le_right, hc, ?_⟩
  rw [C.card_eq_card_quotient_mul_card_subgroup, hc]
  exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : Nat.Prime p).one_lt

variable [IsTopologicalGroup Γ]
variable {φ : Δ →* Γ} {step : (Γ →* Γ) → (Δ →* Δ) → Prop}

private theorem central_lift [Finite H] (hφ : Continuous φ) (hs : Steps φ step)
    (h₁ : H1Onto p φ) (h₂ : SplitSteps p step) (π : H →* B) (hπ : Function.Surjective π)
    (hz : π.ker ≤ Subgroup.center H) (hp : Nat.card π.ker = p)
    (f : Γ →* B) (hf : IsLocallyConstant f) (h : Δ →* H) (hh : IsLocallyConstant h)
    (hhf : ∀ δ, π (h δ) = f (φ δ)) : LiftAfter φ step π f h := by
  have hcomm (x : H) (m : π.ker) : x * m = m * x :=
    Subgroup.mem_center_iff.mp (hz m.property) x
  have : IsMulCommutative π.ker := ⟨⟨fun x y => Subtype.ext (hcomm x y)⟩⟩
  have hexp (m : π.ker) : m ^ p = 1 := by rw [← hp, pow_card_eq_one']
  have hcen : CentralOver π f := fun _ x _ m => hcomm x m
  obtain ⟨I, hI, c, hc, hsolve⟩ := finite_obstruction π hexp hπ f hf hcen
  obtain ⟨a, d, hstep, hsplit⟩ := h₂ I c hc
  have hhf' (δ : Δ) : π (h (d δ)) = f (a (φ δ)) := by rw [hs.comm hstep, hhf]
  obtain ⟨τ, hτ, hτf, hτφ⟩ := hsolve Γ Δ a (hs.continuous_left hstep) hsplit φ hφ h₁
    (h.comp d) (hh.comp_continuous (hs.continuous_right hstep)) hhf'
  exact ⟨a, d, τ, hstep, hτ, hτf, hτφ⟩


theorem pgroup_lift [Finite H] (hφ : Continuous φ) (hs : Steps φ step)
    (h₁ : H1Onto p φ) (h₂ : SplitSteps p step) (hH : IsPGroup p H)
    (π : H →* B) (hπ : Function.Surjective π)
    (f : Γ →* B) (hf : IsLocallyConstant f) (h : Δ →* H) (hh : IsLocallyConstant h)
    (hhf : ∀ δ, π (h δ) = f (φ δ)) : LiftAfter φ step π f h := by
  suffices ∀ n : ℕ, Nat.card H ≤ n → LiftAfter φ step π f h from this _ le_rfl
  intro n
  induction n generalizing H with
  | zero => exact fun hzero => False.elim (Nat.not_lt_of_ge hzero Nat.card_pos)
  | succ n ih =>
    intro hbound
    by_cases hk : π.ker = ⊥
    · let e := MulEquiv.ofBijective π ⟨π.ker_eq_bot_iff.mp hk, hπ⟩
      refine ⟨MonoidHom.id Γ, MonoidHom.id Δ, e.symm.toMonoidHom.comp f,
        hs.refl, hf.comp e.symm, fun g => e.apply_symm_apply (f g), fun δ => ?_⟩
      exact e.symm_apply_eq.mpr (hhf δ).symm
    obtain ⟨C, hC, hz, hp, hlt⟩ := central_part hH π hk
    have : C.Normal := Subgroup.normal_of_le_center hz
    let q := QuotientGroup.mk' C
    let π' := QuotientGroup.lift C π hC
    have hπ' : Function.Surjective π' :=
      QuotientGroup.lift_surjective_of_surjective C π hπ hC
    have hbound' : Nat.card (H ⧸ C) ≤ n := Nat.le_of_lt_succ (hlt.trans_le hbound)
    have hm (δ : Δ) : π' (q (h δ)) = f (φ δ) := hhf δ
    obtain ⟨a, d, v, had, hv, hvf, hvh⟩ := ih (H := H ⧸ C) (hH.to_quotient C)
      π' hπ' (q.comp h) (hh.comp q) hm hbound'
    have hq : q.ker = C := QuotientGroup.ker_mk' C
    have hqz : q.ker ≤ Subgroup.center H := hq.le.trans hz
    have hqp : Nat.card q.ker = p := by rw [hq, hp]
    have hm' (δ : Δ) : q (h (d δ)) = v (φ δ) := (hvh δ).symm
    obtain ⟨a', d', τ, had', hτ, hτv, hτh⟩ := central_lift hφ hs h₁ h₂ q
      (QuotientGroup.mk'_surjective C) hqz hqp v hv (h.comp d)
      (hh.comp_continuous (hs.continuous_right had)) hm'
    refine ⟨a.comp a', d.comp d', τ, hs.comp had had', hτ, ?_, hτh⟩
    intro g
    exact (congrArg π' (hτv g)).trans (hvf (a' g))

end WL

end WLDiscPGroup

section WLDiscRestrict

/-! Restricting a family of changes of variables to a pair of subgroups. -/

namespace WL

variable {Γ Δ : Type} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]

def SubSteps (φ : Δ →* Γ) (step : (Γ →* Γ) → (Δ →* Δ) → Prop) (U : Subgroup Γ)
    (a : U →* U) (d : U.comap φ →* U.comap φ) : Prop :=
  ∃ (A : Γ →* Γ) (D : Δ →* Δ), step A D ∧
    (∀ x : U, (a x : Γ) = A x) ∧ ∀ x : U.comap φ, (d x : Δ) = D x

variable {φ : Δ →* Γ} {step : (Γ →* Γ) → (Δ →* Δ) → Prop}

theorem continuous_overSubgroup (hφ : Continuous φ) (U : Subgroup Γ) :
    Continuous (overSubgroup φ U) :=
  (hφ.comp continuous_subtype_val).subtype_mk fun x => x.property

private theorem continuous_submap {U : Subgroup Γ} {a : U →* U} {A : Γ →* Γ}
    (hA : Continuous A) (ha : ∀ x : U, (a x : Γ) = A x) : Continuous a := by
  have hc : Continuous (fun x : U => (a x : Γ)) := by
    rw [funext ha]
    exact hA.comp continuous_subtype_val
  exact hc.subtype_mk (fun x => (a x).property)

theorem Steps.subgroup (hs : Steps φ step) (U : Subgroup Γ) :
    Steps (overSubgroup φ U) (SubSteps φ step U) where
  refl := ⟨_, _, hs.refl, fun _ => rfl, fun _ => rfl⟩
  comp := by
    rintro a d b e ⟨A, D, h, ha, hd⟩ ⟨B, E, h', hb, he⟩
    refine ⟨_, _, hs.comp h h', fun x => ?_, fun x => ?_⟩
    · exact (ha (b x)).trans (congrArg A (hb x))
    · exact (hd (e x)).trans (congrArg D (he x))
  continuous_left := by
    rintro a d ⟨A, D, h, ha, _⟩
    exact continuous_submap (hs.continuous_left h) ha
  continuous_right := by
    rintro a d ⟨A, D, h, _, hd⟩
    exact continuous_submap (hs.continuous_right h) hd
  comm := by
    rintro a d ⟨A, D, h, ha, hd⟩ x
    exact Subtype.ext ((ha (overSubgroup φ U x)).trans
      ((hs.comm h x).trans (congrArg φ (hd x).symm)))

theorem SolvableOn.splitSteps {p : ℕ} {U : Subgroup Γ} (h : SolvableOn p φ step U)
    (hs : Steps φ step) : SplitSteps p (SubSteps φ step U) := by
  intro I _ c hc
  obtain ⟨a, d, ha, hstep, hsplit⟩ := h.h2 I c hc
  have hd (δ : Δ) (hδ : δ ∈ U.comap φ) : d δ ∈ U.comap φ := by
    rw [Subgroup.mem_comap, ← hs.comm hstep]
    exact ha _ hδ
  exact ⟨onSubgroup a U ha, onSubgroup d (U.comap φ) hd,
    ⟨a, d, hstep, fun _ => rfl, fun _ => rfl⟩, hsplit⟩

end WL

end WLDiscRestrict

section WLDiscBalance

/-! A multiplicative barycentre on tuples in a fibre with abelian kernel.
The balancing condition is invariant under permutations of the entries. -/

namespace WL

open scoped IsMulCommutative

variable {H B I : Type} [Group H] [Group B] [Fintype I]
variable (π : H →* B) [IsMulCommutative π.ker]

def Balanced (w : I → H) (x : H) : Prop :=
  ∃ a : I → π.ker, (∀ i, w i = (a i : H) * x) ∧ ∏ i, a i = 1

namespace Balanced

theorem const (x : H) : Balanced π (fun _ : I => x) x :=
  ⟨fun _ => 1, fun _ => (one_mul _).symm, Finset.prod_const_one⟩

variable {π} {w z : I → H} {x y : H}

theorem map_eq (h : Balanced π w x) (i : I) : π (w i) = π x := by
  obtain ⟨a, ha, _⟩ := h
  rw [ha, map_mul, MonoidHom.mem_ker.mp (a i).property, one_mul]

theorem perm (h : Balanced π w x) (e : I ≃ I) : Balanced π (fun i => w (e i)) x := by
  obtain ⟨a, ha, hprod⟩ := h
  exact ⟨fun i => a (e i), fun i => ha (e i), (Equiv.prod_comp e a).trans hprod⟩

theorem mul (hw : Balanced π w x) (hz : Balanced π z y) :
    Balanced π (fun i => w i * z i) (x * y) := by
  obtain ⟨a, ha, hpa⟩ := hw
  obtain ⟨b, hb, hpb⟩ := hz
  let c : MulAut π.ker := MulAut.conjNormal x
  refine ⟨fun i => a i * c (b i), fun i => ?_, ?_⟩
  · change w i * z i = (a i : H) * (x * (b i : H) * x⁻¹) * (x * y)
    rw [ha, hb]
    group
  · rw [Finset.prod_mul_distrib, hpa, ← map_prod, hpb, map_one, one_mul]

theorem exists_of_fibre (π : H →* B) [IsMulCommutative π.ker] {p : ℕ}
    (hp : IsPGroup p π.ker) (hc : p.Coprime (Fintype.card I))
    (w : I → H) (i₀ : I) (h : ∀ i, π (w i) = π (w i₀)) :
    ∃ x, Balanced π w x := by
  let a : I → π.ker := fun i => ⟨w i * (w i₀)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h i, mul_inv_cancel]⟩
  obtain ⟨u, hu⟩ := (hp.powEquiv hc).surjective (∏ i, a i)
  rw [IsPGroup.powEquiv_apply] at hu
  refine ⟨(u : H) * w i₀, fun i => a i * u⁻¹, fun i => ?_, ?_⟩
  · change w i = w i * (w i₀)⁻¹ * (u : H)⁻¹ * ((u : H) * w i₀)
    group
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      inv_pow, hu, mul_inv_cancel]

theorem unique {p : ℕ} (hp : IsPGroup p π.ker) (hc : p.Coprime (Fintype.card I))
    (i₀ : I) (hx : Balanced π w x) (hy : Balanced π w y) : x = y := by
  obtain ⟨a, ha, hpa⟩ := hx
  obtain ⟨b, hb, hpb⟩ := hy
  let u := (b i₀)⁻¹ * a i₀
  have hd (i : I) : ((b i)⁻¹ * a i : π.ker).val = y * x⁻¹ := by
    have hi := (ha i).symm.trans (hb i)
    change (b i : H)⁻¹ * (a i : H) = y * x⁻¹
    rw [← eq_mul_inv_iff_mul_eq] at hi
    rw [hi]
    group
  have hu (i : I) : (b i)⁻¹ * a i = u := Subtype.ext ((hd i).trans (hd i₀).symm)
  have he : u ^ Fintype.card I = 1 := by
    calc
      u ^ Fintype.card I = ∏ _ : I, u := by rw [Finset.prod_const, Finset.card_univ]
      _ = ∏ i, ((b i)⁻¹ * a i) := Finset.prod_congr rfl fun i _ => (hu i).symm
      _ = 1 := by rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hpa, hpb, inv_one, one_mul]
  have hu1 : u = 1 := (hp.powEquiv hc).injective (he.trans (one_pow _).symm)
  have hxy : y * x⁻¹ = 1 := (hd i₀).symm.trans (congrArg Subtype.val hu1)
  exact (mul_inv_eq_one.mp hxy).symm

end Balanced

end WL

end WLDiscBalance

section WLDiscTransfer

/-! Relative lifting from a subgroup of index prime to p. Representatives
in the image of the prescribed local group make each row of the induced
cocycle constant on that group. -/

namespace WL

variable {Γ Δ H B : Type} [Group Γ] [Group Δ] [Group H] [Group B]

private theorem induced_rows (φ : Δ →* Γ) (π : H →* B) (U : Subgroup Γ)
    (hs : Function.Surjective (fun δ : Δ => (φ δ : Γ ⧸ U)))
    (f : Γ →* B) (h : Δ →* H) (v : U →* H)
    (hh : ∀ δ, π (h δ) = f (φ δ)) (hv : ∀ u : U, π (v u) = f u)
    (he : ∀ δ (hd : φ δ ∈ U), v ⟨φ δ, hd⟩ = h δ) :
    ∃ w : Γ → Γ ⧸ U → H, (∀ g i, π (w g i) = f g) ∧
      (∀ g g' i, w (g * g') i = w g (g' • i) * w g' i) ∧
      (∀ δ i, w (φ δ) i = h δ) ∧
      (∀ g ∈ (v.ker.map U.subtype).normalCore, ∀ i, w g i = 1) := by
  choose r hr using hs
  have hr' (i : Γ ⧸ U) : (φ (r i) : Γ ⧸ U) = i := hr i
  let c : Γ → Γ ⧸ U → U := fun g i =>
    ⟨(φ (r (g • i)))⁻¹ * (g * φ (r i)), by
      apply QuotientGroup.eq.mp
      change (φ (r (g • i)) : Γ ⧸ U) = g • (φ (r i) : Γ ⧸ U)
      rw [hr', hr']⟩
  let w := fun g : Γ => fun i : Γ ⧸ U => h (r (g • i)) * v (c g i) * (h (r i))⁻¹
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro g i
    dsimp only [w]
    rw [map_mul, map_mul, map_inv, hh, hh, hv]
    dsimp only [c]
    rw [map_mul, map_mul, map_inv]
    group
  · intro g g' i
    have hc : c (g * g') i = c g (g' • i) * c g' i := by
      apply Subtype.ext
      simp only [c, Subgroup.coe_mul, mul_smul]
      group
    dsimp only [w]
    rw [hc, map_mul, mul_smul]
    group
  · intro δ i
    let ε := (r (φ δ • i))⁻¹ * (δ * r i)
    have heq : φ ε = (c (φ δ) i : Γ) := by
      dsimp only [ε, c]
      rw [map_mul, map_mul, map_inv]
    have hm : φ ε ∈ U := heq.symm ▸ (c (φ δ) i).property
    have hve : v (c (φ δ) i) = h ε := by
      rw [← he ε hm]
      exact congrArg v (Subtype.ext heq.symm)
    dsimp only [w]
    rw [hve]
    dsimp only [ε]
    rw [map_mul, map_mul, map_inv]
    group
  · intro g hg i
    have hm : (φ (r i))⁻¹ * (g * φ (r i)) ∈ v.ker.map U.subtype := by
      simpa only [inv_inv, mul_assoc] using hg ((φ (r i))⁻¹)
    obtain ⟨a, ha, heq⟩ := hm
    change (a : Γ) = (φ (r i))⁻¹ * (g * φ (r i)) at heq
    have hfix : g • i = i := by
      have hm : (φ (r i))⁻¹ * (g * φ (r i)) ∈ U := heq ▸ a.property
      have hi := QuotientGroup.eq.mpr hm
      change (φ (r i) : Γ ⧸ U) = g • (φ (r i) : Γ ⧸ U) at hi
      rw [hr'] at hi
      exact hi.symm
    have hc : c g i = a := by
      apply Subtype.ext
      dsimp only [c]
      rw [hfix, heq]
    dsimp only [w]
    rw [hfix, hc, MonoidHom.mem_ker.mp ha, mul_one, mul_inv_cancel]

theorem relative_lift (φ : Δ →* Γ) (π : H →* B) [IsMulCommutative π.ker] {p : ℕ}
    (hp : IsPGroup p π.ker) (U : Subgroup Γ) [U.FiniteIndex] (hc : p.Coprime U.index)
    (hs : Function.Surjective (fun δ : Δ => (φ δ : Γ ⧸ U)))
    (f : Γ →* B) (h : Δ →* H) (v : U →* H)
    (hh : ∀ δ, π (h δ) = f (φ δ)) (hv : ∀ u : U, π (v u) = f u)
    (he : ∀ δ (hd : φ δ ∈ U), v ⟨φ δ, hd⟩ = h δ) :
    ∃ τ : Γ →* H, (∀ g, π (τ g) = f g) ∧ (∀ δ, τ (φ δ) = h δ) ∧
      (v.ker.map U.subtype).normalCore ≤ τ.ker := by
  let := U.fintypeQuotientOfFiniteIndex
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨w, hw, hw_mul, hw_φ, hw_core⟩ := induced_rows φ π U hs f h v hh hv he
  let i₀ : Γ ⧸ U := default
  have hex (g : Γ) : ∃ x, Balanced π (w g) x :=
    Balanced.exists_of_fibre π hp hc (w g) i₀ fun i => (hw g i).trans (hw g i₀).symm
  choose a ha using hex
  have hmul (g g' : Γ) : a (g * g') = a g * a g' := by
    apply Balanced.unique hp hc i₀ (ha _)
    rw [show w (g * g') = fun i => w g (g' • i) * w g' i from funext (hw_mul g g')]
    exact ((ha g).perm (MulAction.toPerm g')).mul (ha g')
  refine ⟨MonoidHom.mk' a hmul, fun g => ((ha g).map_eq i₀).symm.trans (hw g i₀), ?_, ?_⟩
  · intro δ
    apply Balanced.unique hp hc i₀ (ha (φ δ))
    rw [show w (φ δ) = fun _ => h δ from funext (hw_φ δ)]
    exact Balanced.const π _
  · intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Balanced.unique hp hc i₀ (ha g)
    rw [show w g = fun _ => 1 from funext (hw_core g hg)]
    exact Balanced.const π _

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem locally_constant_iff_open_ker (f : Γ →* H) :
    IsLocallyConstant f ↔ IsOpen (f.ker : Set Γ) := by
  refine ⟨fun hf => hf.isOpen_fiber 1, fun hf => IsLocallyConstant.iff_isOpen_fiber_apply.mpr ?_⟩
  intro g
  have heq : f ⁻¹' {f g} = (fun y => g⁻¹ * y) ⁻¹' (f.ker : Set Γ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
      MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact eq_comm
  rw [heq]
  exact hf.preimage (continuous_const.mul continuous_id)

theorem relative_lift_open [CompactSpace Γ] (φ : Δ →* Γ) (π : H →* B)
    [IsMulCommutative π.ker] {p : ℕ} (hp : IsPGroup p π.ker)
    (U : Subgroup Γ) (ho : IsOpen (U : Set Γ)) (hc : p.Coprime U.index)
    (hs : Function.Surjective (fun δ : Δ => (φ δ : Γ ⧸ U)))
    (f : Γ →* B) (h : Δ →* H) (v : U →* H)
    (hh : ∀ δ, π (h δ) = f (φ δ)) (hv : ∀ u : U, π (v u) = f u)
    (he : ∀ δ (hd : φ δ ∈ U), v ⟨φ δ, hd⟩ = h δ) (hvo : IsOpen (v.ker : Set U)) :
    ∃ τ : Γ →* H, (∀ g, π (τ g) = f g) ∧ (∀ δ, τ (φ δ) = h δ) ∧ IsOpen (τ.ker : Set Γ) := by
  have : U.FiniteIndex := U.finiteIndex_iff_finite_quotient.mpr (U.quotient_finite_of_isOpen ho)
  obtain ⟨τ, hτ, hτφ, hk⟩ := relative_lift φ π hp U hc hs f h v hh hv he
  let V := v.ker.map U.subtype
  have hV : IsOpen (V : Set Γ) := ho.isOpenMap_subtype_val _ hvo
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (show IsClopen (V : Set Γ) from ⟨V.isClosed_of_isOpen hV, hV⟩) V.one_mem
  have hn : N.toSubgroup ≤ V.normalCore := Subgroup.normal_le_normalCore.mpr hN
  exact ⟨τ, hτ, hτφ, Subgroup.isOpen_mono (hn.trans hk) N.isOpen'⟩

end WL

end WLDiscTransfer

section WLDiscLift

/-! Relative lifting with an abelian p-kernel. The inverse image of the
chosen p-subgroup is treated by central induction before transfer. -/

namespace WL

variable {Γ Δ H B : Type} [Group Γ] [Group Δ] [Group H] [Group B] [Finite H]
variable [TopologicalSpace Γ] [TopologicalSpace Δ] [IsTopologicalGroup Γ]
variable {φ : Δ →* Γ} {step : (Γ →* Γ) → (Δ →* Δ) → Prop}
variable {p : ℕ} [Fact p.Prime]

private theorem restricted_lift (hφ : Continuous φ) (hs : Steps φ step)
    (π : H →* B) (hπ : Function.Surjective π) (hp : IsPGroup p π.ker)
    (f : Γ →* B) (hf : IsLocallyConstant f) (h : Δ →* H) (hh : IsLocallyConstant h)
    (hhf : ∀ δ, π (h δ) = f (φ δ)) (U : Subgroup Γ)
    (hu : IsPGroup p (f.comp U.subtype).range) (hsol : SolvableOn p φ step U) :
    ∃ (A : Γ →* Γ) (D : Δ →* Δ) (v : U →* H), step A D ∧ IsLocallyConstant v ∧
      (∀ u : U, π (v u) = f (A u)) ∧ ∀ δ (hδ : φ δ ∈ U), v ⟨φ δ, hδ⟩ = h (D δ) := by
  let F := (f.comp U.subtype).range
  let V := F.comap π
  have hV : IsPGroup p V := hu.comap_of_ker_isPGroup π hp
  let q : V →* F := MonoidHom.mk' (fun v => ⟨π v, v.property⟩) fun _ _ => Subtype.ext (map_mul π _ _)
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨x, hx⟩ := hπ b
    exact ⟨⟨x, show π x ∈ F from hx.symm ▸ b.property⟩, Subtype.ext hx⟩
  let f₀ : U →* F := (f.comp U.subtype).rangeRestrict
  let h₀ : U.comap φ →* V := MonoidHom.mk' (fun δ => ⟨h δ,
    show π (h δ) ∈ F from ⟨overSubgroup φ U δ, (hhf _).symm⟩⟩)
    fun _ _ => Subtype.ext (map_mul h _ _)
  have hf₀ : IsLocallyConstant f₀ := lc_subtype (f := f₀) (hf.comp_continuous continuous_subtype_val)
  have hh₀ : IsLocallyConstant h₀ := lc_subtype (f := h₀) (hh.comp_continuous continuous_subtype_val)
  have hz (δ : U.comap φ) : q (h₀ δ) = f₀ (overSubgroup φ U δ) := Subtype.ext (hhf δ)
  obtain ⟨a, d, τ, ⟨A, D, hstep, ha, hd⟩, hτ, hτf, hτh⟩ :=
    pgroup_lift (continuous_overSubgroup hφ U) (hs.subgroup U) hsol.h1 (hsol.splitSteps hs)
      hV q hq f₀ hf₀ h₀ hh₀ hz
  refine ⟨A, D, V.subtype.comp τ, hstep, hτ.comp V.subtype, ?_, ?_⟩
  · intro u
    exact (congrArg Subtype.val (hτf u)).trans (congrArg f (ha u))
  · intro δ hδ
    let x : U.comap φ := ⟨δ, hδ⟩
    exact (congrArg Subtype.val (hτh x)).trans (congrArg h (hd x))

theorem step_lift [CompactSpace Γ] (hφ : Continuous φ) (hs : Steps φ step)
    (π : H →* B) [IsMulCommutative π.ker] (hπ : Function.Surjective π)
    (hp : IsPGroup p π.ker) (f : Γ →* B) (hf : IsLocallyConstant f)
    (h : Δ →* H) (hh : IsLocallyConstant h) (hhf : ∀ δ, π (h δ) = f (φ δ))
    (U : Subgroup Γ) (ho : IsOpen (U : Set Γ)) (hc : p.Coprime U.index)
    (hsur : Function.Surjective (fun δ : Δ => (φ δ : Γ ⧸ U)))
    (hu : IsPGroup p (f.comp U.subtype).range) (hsol : SolvableOn p φ step U) :
    LiftAfter φ step π f h := by
  obtain ⟨A, D, v, had, hv, hvf, hvh⟩ := restricted_lift hφ hs π hπ hp f hf h hh hhf U hu hsol
  have hm (δ : Δ) : π (h (D δ)) = f (A (φ δ)) := by rw [hhf, hs.comm had]
  obtain ⟨τ, hτf, hτh, hoτ⟩ := relative_lift_open φ π hp U ho hc hsur
    (f.comp A) (h.comp D) v hm hvf hvh ((locally_constant_iff_open_ker v).mp hv)
  exact ⟨A, D, τ, had, (locally_constant_iff_open_ker τ).mpr hoτ, hτf, hτh⟩

end WL

end WLDiscLift

section WLDiscKernel

/-! A normal p-kernel is reduced by the centre of the kernel. Each
substitution used in this induction preserves the same subgroup. -/

namespace WL

variable {Γ Δ H B : Type} [Group Γ] [Group Δ] [Group H] [Group B] [Finite H]
variable {p : ℕ} [Fact p.Prime]

private theorem kernel_center {π : H →* B} (hp : IsPGroup p π.ker) (hk : π.ker ≠ ⊥) :
    ∃ C : Subgroup H, C ≤ π.ker ∧ C.Normal ∧ IsMulCommutative C ∧
      Nat.card (H ⧸ C) < Nat.card H := by
  have : Nontrivial π.ker := π.ker.nontrivial_iff_ne_bot.mpr hk
  let Z := Subgroup.center π.ker
  let C := Z.map π.ker.subtype
  have hne : C ≠ ⊥ := by
    intro he
    exact hp.bot_lt_center.ne' ((Z.map_eq_bot_iff_of_injective
      (f := π.ker.subtype) Subtype.coe_injective).mp he)
  refine ⟨C, Subgroup.map_subtype_le Z, inferInstance, inferInstance, ?_⟩
  rw [C.card_eq_card_quotient_mul_card_subgroup]
  exact lt_mul_of_one_lt_right Nat.card_pos ((C.one_lt_card_iff_ne_bot).mpr hne)

variable [TopologicalSpace Γ] [TopologicalSpace Δ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable {φ : Δ →* Γ} {step : (Γ →* Γ) → (Δ →* Δ) → Prop}

private theorem stable_kernel_lift (hφ : Continuous φ) (hs : Steps φ step)
    (π : H →* B) (hπ : Function.Surjective π) (hp : IsPGroup p π.ker)
    (f : Γ →* B) (hf : IsLocallyConstant f)
    (h : Δ →* H) (hh : IsLocallyConstant h) (hhf : ∀ δ, π (h δ) = f (φ δ))
    (U : Subgroup Γ) (ho : IsOpen (U : Set Γ)) (hc : p.Coprime U.index)
    (hsur : Function.Surjective (fun δ : Δ => (φ δ : Γ ⧸ U)))
    (hu : IsPGroup p (f.comp U.subtype).range) (hsol : SolvableOn p φ step U)
    (hst : ∀ {a d}, step a d → ∀ x ∈ U, a x ∈ U) :
    LiftAfter φ step π f h := by
  suffices ∀ n : ℕ, Nat.card H ≤ n → LiftAfter φ step π f h from this _ le_rfl
  intro n
  induction n generalizing H with
  | zero => exact fun hzero => False.elim (Nat.not_lt_of_ge hzero Nat.card_pos)
  | succ n ih =>
    intro hbound
    by_cases hk : π.ker = ⊥
    · let e := MulEquiv.ofBijective π ⟨π.ker_eq_bot_iff.mp hk, hπ⟩
      refine ⟨MonoidHom.id Γ, MonoidHom.id Δ, e.symm.toMonoidHom.comp f,
        hs.refl, hf.comp e.symm, fun g => e.apply_symm_apply (f g), fun δ => ?_⟩
      exact e.symm_apply_eq.mpr (hhf δ).symm
    obtain ⟨C, hC, hN, hcom, hlt⟩ := kernel_center hp hk
    let q := QuotientGroup.mk' C
    let π' := QuotientGroup.lift C π hC
    have hπ' : Function.Surjective π' :=
      QuotientGroup.lift_surjective_of_surjective C π hπ hC
    have hp' : IsPGroup p π'.ker := by
      rw [QuotientGroup.ker_lift]
      exact hp.map q
    have hbound' : Nat.card (H ⧸ C) ≤ n := Nat.le_of_lt_succ (hlt.trans_le hbound)
    have hm (δ : Δ) : π' (q (h δ)) = f (φ δ) := hhf δ
    obtain ⟨a, d, v, had, hv, hvf, hvh⟩ := ih (H := H ⧸ C) π' hπ' hp'
      (q.comp h) (hh.comp q) hm hbound'
    have hvp : IsPGroup p (v.comp U.subtype).range := by
      apply (hu.comap_of_ker_isPGroup π' hp').to_le
      rintro x ⟨u, rfl⟩
      exact ⟨⟨a u, hst had u u.property⟩, (hvf u).symm⟩
    have hq : q.ker = C := QuotientGroup.ker_mk' C
    have : IsMulCommutative q.ker := by rw [hq]; exact hcom
    have hqp : IsPGroup p q.ker := hp.to_le (hq.le.trans hC)
    have hm' (δ : Δ) : q (h (d δ)) = v (φ δ) := (hvh δ).symm
    obtain ⟨a', d', τ, had', hτ, hτv, hτh⟩ := step_lift hφ hs q
      (QuotientGroup.mk'_surjective C) hqp v hv (h.comp d)
      (hh.comp_continuous (hs.continuous_right had)) hm' U ho hc hsur hvp hsol
    refine ⟨a.comp a', d.comp d', τ, hs.comp had had', hτ, ?_, hτh⟩
    intro g
    exact (congrArg π' (hτv g)).trans (hvf (a' g))

theorem kernel_lift (hφ : Continuous φ) (hs : Steps φ step)
    (π : H →* B) (hπ : Function.Surjective π) (hp : IsPGroup p π.ker)
    (f : Γ →* B) (hf : IsLocallyConstant f)
    (h : Δ →* H) (hh : IsLocallyConstant h) (hhf : ∀ δ, π (h δ) = f (φ δ))
    (U : Subgroup Γ) (ho : IsOpen (U : Set Γ)) (hc : p.Coprime U.index)
    (hsur : Function.Surjective (fun δ : Δ => (φ δ : Γ ⧸ U)))
    (hu : IsPGroup p (f.comp U.subtype).range) (hsol : SolvableOn p φ step U) :
    LiftAfter φ step π f h := by
  let keep := fun a d => step a d ∧ ∀ x ∈ U, a x ∈ U
  have hkeep : Steps φ keep := {
    refl := ⟨hs.refl, fun _ hx => hx⟩
    comp := fun h h' => ⟨hs.comp h.1 h'.1, fun x hx => h.2 _ (h'.2 x hx)⟩
    continuous_left := fun h => hs.continuous_left h.1
    continuous_right := fun h => hs.continuous_right h.1
    comm := fun h => hs.comm h.1
  }
  have hsol' : SolvableOn p φ keep U := by
    refine ⟨hsol.h1, ?_⟩
    intro I _ c hcoc
    obtain ⟨a, d, ha, had, hsplit⟩ := hsol.h2 I c hcoc
    exact ⟨a, d, ha, ⟨had, ha⟩, hsplit⟩
  obtain ⟨a, d, τ, had, hτ, hτf, hτh⟩ := stable_kernel_lift hφ hkeep π hπ hp f hf h hh hhf
    U ho hc hsur hu hsol' (fun h => h.2)
  exact ⟨a, d, τ, had.1, hτ, hτf, hτh⟩

end WL

end WLDiscKernel
