import Conjectures.GeneralizedRamanujan.AdelicGroupTopology

/- EDGE IV C3. Unitary degree twists preserve genericity and absolute coefficients. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {F K : Type} [Field F] [Field K] {n : ℕ} [Algebra F K]

theorem geometric_vanish (H : GroupModel F n) (p : Reg n F)
    (h : ∀ x ∈ H.geom, eval₂ (algebraMap F (AlgebraicClosure F)) (entriesInv x) p = 0)
    (x : MatGroup n K) (hx : x ∈ H.points K) :
    eval₂ (algebraMap F K) (entriesInv x) p = 0 := by
  let L := AlgebraicClosure K
  let f : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let i : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  let y := Matrix.GeneralLinearGroup.map i.toRingHom x
  have hy : y ∈ H.points L := (modelBaseChange H i x).mpr hx
  let ev := eval₂Hom f.toRingHom (entriesInv y)
  have he (q : Reg n F) : ev (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) q) =
      eval₂ (algebraMap F L) (entriesInv y) q := by
    unfold ev
    rw [eval₂Hom_map_hom,show f.toRingHom.comp (algebraMap F (AlgebraicClosure F)) =
      algebraMap F L from RingHom.ext fun a => f.commutes a]
    rfl
  have hi : Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' H.equations)
      ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,he]
    exact (H.cut L y).mp hy q hq
  have eq : entriesInv y = i.toRingHom ∘ entriesInv x := by
    funext j
    unfold entriesInv y
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  rw [← map_eq_zero_iff i.toRingHom i.injective, eval₂_comp_left,
    show i.toRingHom.comp (algebraMap F K) = algebraMap F L from
      RingHom.ext fun a => i.commutes a, ← eq, ← he, ← RingHom.mem_ker]
  apply hi
  apply H.geometricIdeal
  intro a ha
  rw [← eval₂_eq_eval_map]
  exact h a ha

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

theorem unipotent_character_one {H : Subgroup (MatGroup n K)}
    (χ : H →* Kˣ) (hc : Nat.Prime (ringChar K)) (x : H)
    (hx : IsNilpotent (x.val.val - 1)) : χ x = 1 := by
  rcases isEmpty_or_nonempty (Fin n) with h | hne
  ·
    have : x = 1 := Subtype.ext (Units.ext (Subsingleton.elim _ _))
    rw [this,map_one]
  let p := ringChar K
  have : Fact p.Prime := ⟨hc⟩
  obtain ⟨d,hd⟩ := hx
  have h := pow_eq_zero_of_le (Nat.lt_two_pow_self (n := d) |>.le.trans
    (Nat.pow_le_pow_left hc.two_le d)) hd
  rw [sub_pow_char_pow_of_commute p d (Commute.one_right _),one_pow,sub_eq_zero] at h
  have he : x ^ p ^ d = 1 := by
    apply Subtype.ext
    apply Units.ext
    exact h
  have he' : (χ x : K) ^ p ^ d = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, he, map_one, Units.val_one]
  apply Units.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := p ^ d)
  rw [sub_pow_char_pow,he',Units.val_one,one_pow,sub_self]

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial GroupModel
variable {F K : Type} [Field F] [Field K] {n : ℕ} [Algebra F K]
  {H U : GroupModel F n}

theorem RationalCharacter.trivial_unipotent (c : RationalCharacter H)
    (hc : Nat.Prime (ringChar F)) (h : U.geom ≤ H.geom) (hu : AllUnipotent U.geom)
    (x : H.points K) (hx : x.val ∈ U.points K) : c.χ K x = 1 := by
  have ht : ∀ a ∈ U.geom, eval₂ (algebraMap F (AlgebraicClosure F)) (entriesInv a)
      (c.p - 1) = 0 := by
    intro a ha
    have hp : Nat.Prime (ringChar (AlgebraicClosure F)) := by
      rw [← Algebra.ringChar_eq F (AlgebraicClosure F)]
      exact hc
    have e := unipotent_character_one (c.χ (AlgebraicClosure F)) hp ⟨a,h ha⟩ (hu a ha)
    have hv := c.value (AlgebraicClosure F) ⟨a,h ha⟩
    rw [e,Units.val_one] at hv
    rw [eval₂_sub,eval₂_one,sub_eq_zero]
    exact hv.symm
  have hv := geometric_vanish U _ ht x.val hx
  rw [eval₂_sub,eval₂_one,sub_eq_zero] at hv
  exact Units.ext ((c.value K x).trans hv)

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n : ℕ} {H U : GroupModel F n}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : H.adelic →* ℂˣ}

theorem UnitaryDegreeCharacter.unipotent (hη : UnitaryDegreeCharacter k η)
    (h : U.geom ≤ H.geom) (hu : AllUnipotent U.geom) (u : U.adelic) :
    η (adelicMap h u) = 1 := by
  obtain ⟨_,_,o,d,c,z,_,_,e⟩ := hη
  have hp : Nat.Prime (ringChar F) := by
    rw [← Algebra.ringChar_eq (RatFunc k) F, ← Algebra.ringChar_eq k (RatFunc k)]
    exact CharP.prime_ringChar k
  have ho (i : Fin d) (v : Ramanujan.Place F) : orderAt o (c i) (adelicMap h u) v = 0 := by
    let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    have he : (c i).component v (adelicMap h u v) = 1 :=
      (c i).trivial_unipotent hp h hu (localMap h v (u v)) (u v).property
    exact congrArg (fun x => (o.ord v x).toAdd) he |>.trans (by rw [map_one];rfl)
  rw [e]
  apply Finset.prod_eq_one
  intro i _
  simp [characterDegree,ho]

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n : ℕ} {H U : GroupModel F n}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : H.adelic →* ℂˣ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : H.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}

theorem UnitaryDegreeCharacter.period (hη : UnitaryDegreeCharacter k η)
    (h : U.geom ≤ H.geom) (hu : AllUnipotent U.geom) (ψ : U.adelic →* ℂˣ)
    (L : V → ℂ) :
    HasPeriod k (twistAction π η) e h ψ L ↔ HasPeriod k π e h ψ L := by
  have eq : periodValue (twistAction π η) e h ψ = periodValue π e h ψ := by
    funext x u
    unfold periodValue
    have he : twistAction π η (adelicMap h u)⁻¹ = π (adelicMap h u)⁻¹ := by
      change (η (adelicMap h u)⁻¹ : ℂ) • π (adelicMap h u)⁻¹ = _
      rw [map_inv,hη.unipotent h hu,inv_one,Units.val_one,one_smul]
    rw [he]
  unfold HasPeriod
  rw [eq]

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}

theorem UnitaryDegreeCharacter.cusp (hη : UnitaryDegreeCharacter k η)
    (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e)
    (hu : Cuspidal G k π e) (hg : GloballyGeneric G k π e) :
    RationalEval k (twistAction π η) e ∧ CompactModuloCenter G k (twistAction π η) e ∧
      Cuspidal G k (twistAction π η) e ∧ GloballyGeneric G k (twistAction π η) e := by
  refine ⟨?_,?_,?_,?_⟩
  · intro g h x
    have he : η g = 1 := hη.1 h
    change e (((η g : ℂ) • π g) x) = _
    rw [he,Units.val_one,one_smul,hr g h]
  · intro x
    obtain ⟨C,hC,h⟩ := hc x
    refine ⟨C,hC,fun g hn => h g ?_⟩
    intro he
    apply hn
    change e ((η g : ℂ) • π g x) = 0
    rw [map_smul,he,smul_zero]
  · intro P hP
    obtain ⟨U,h,rad,hp⟩ := hu P hP
    exact ⟨U,h,rad,(hη.period h rad.2.2.2.1 1 0).mpr hp⟩
  · obtain ⟨U,h,ψ,L,rad,reg,hp,hn⟩ := hg
    exact ⟨U,h,ψ,L,rad,reg,(hη.period h rad.2.2.2.1 ψ L).mpr hp,hn⟩

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {A V : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : A →* Module.End ℂ V} {η : A →* ℂˣ}

theorem smooth_twist (hη : IsOpen (η.ker : Set A)) {x : V} (hx : SmoothVector π x) :
    SmoothVector (twistAction π η) x := by
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  let U := (η.ker : Set A) ∩ {g | π g x = x}
  have ho : IsOpen U := hη.inter hx
  refine ⟨(fun b => a⁻¹ * b) ⁻¹' U, ?_, ho.preimage (continuous_const.mul continuous_id), ?_⟩
  · intro b hb
    have he : η (a⁻¹*b) = 1 := hb.1
    have hh : π (a⁻¹*b) x = x := hb.2
    change twistAction π η b x = x
    rw [← mul_inv_cancel_left a b,map_mul,mul_apply_eq_comp]
    have e : twistAction π η (a⁻¹*b) x = x := by
      change (η (a⁻¹*b) : ℂ) • π (a⁻¹*b) x = x
      rw [he,Units.val_one,one_smul,hh]
    rw [e]
    exact ha
  · change a⁻¹ * a ∈ U
    rw [inv_mul_cancel]
    exact ⟨η.ker.one_mem,show π 1 x = x by rw [map_one];rfl⟩

theorem admissible_twist (hη : IsOpen (η.ker : Set A))
    (hp : SmoothAdmissibleUnitary π) (K : Subgroup A) (ho : IsOpen (K : Set A))
    (hc : IsCompact (K : Set A)) : FiniteDimensional ℂ (fixedSpace (twistAction π η) K) := by
  have inc : fixedSpace (twistAction π η) K ≤ fixedSpace π (K ⊓ η.ker) := by
    intro x hx a ha
    have he : η a = 1 := ha.2
    have eq : (η a : ℂ) • π a x = x := hx a ha.1
    rwa [he,Units.val_one,one_smul] at eq
  let := hp.2.2.2.2 (K ⊓ η.ker) (ho.inter hη) (hc.inter_right (η.ker.isClosed_of_isOpen hη))
  exact FiniteDimensional.of_injective (Submodule.inclusion inc) (Submodule.inclusion_injective inc)

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {A V : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : A →* Module.End ℂ V} {η : A →* ℂˣ}

theorem unitary_twist (hη : IsOpen (η.ker : Set A)) (hn : ∀ a, ‖(η a : ℂ)‖ = 1)
    (hp : SmoothAdmissibleUnitary π) : SmoothAdmissibleUnitary (twistAction π η) := by
  refine ⟨⟨hp.1.1,?_⟩,fun x => smooth_twist hη (hp.2.1 x),?_,?_,admissible_twist hη hp⟩
  · intro S hs
    apply hp.1.2 S
    intro a x hx
    have e : (η a : ℂ) • π a x ∈ S := hs a x hx
    have f := S.smul_mem (↑(η a)⁻¹ : ℂ) e
    rwa [← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at f
  · intro a x y
    change inner ℂ ((η a : ℂ) • π a x) ((η a : ℂ) • π a y) = _
    rw [inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',
      hn,Complex.ofReal_one,one_pow,one_mul,hp.2.2.1]
  · obtain ⟨χ,hχ,e⟩ := hp.2.2.2.1
    refine ⟨(η.comp (Subgroup.center A).subtype) * χ,fun z => ?_, fun z x => ?_⟩
    · change ‖(η z.val : ℂ) * (χ z : ℂ)‖ = 1
      rw [norm_mul,hn,hχ,one_mul]
    · change (η z.val : ℂ) • π z.val x = ((η z.val : ℂ) * (χ z : ℂ)) • x
      rw [e,mul_smul]

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V}

theorem UnitaryDegreeCharacter.norm_one (h : UnitaryDegreeCharacter k η) (a : G.group.adelic) :
    ‖(η a : ℂ)‖ = 1 := by
  obtain ⟨_,_,o,d,c,z,hn,_,e⟩ := h
  rw [e,Units.coe_prod,norm_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [Units.val_zpow_eq_zpow_val,norm_zpow,hn,one_zpow]

variable [IsTopologicalGroup G.group.adelic]

theorem UnitaryDegreeCharacter.generic (h : UnitaryDegreeCharacter k η)
    (hp : GenericUnitaryCusp G k π) : GenericUnitaryCusp G k (twistAction π η) := by
  obtain ⟨hs,e,he,hr,hc,hu,hg⟩ := hp
  exact ⟨unitary_twist h.2.1 h.norm_one hs,e,he,h.cusp hr hc hu hg⟩

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Filter
open scoped RestrictedProduct
variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

theorem place_continuous [DecidableEq ι] (K : ∀ i, Subgroup (G i)) (v : ι) :
    Continuous (atPlace K v) := by
  let S : Set ι := {v}ᶜ
  have hs : cofinite ≤ 𝓟 S := le_principal_iff.mpr (by simp [S])
  let f : G v → Πʳ i, [G i, (K i : Set (G i))]_[𝓟 S] :=
    fun x => ⟨Pi.mulSingle v x, by
      rw [eventually_principal]
      intro i hi
      rw [Pi.mulSingle_eq_of_ne (show i ≠ v from hi)]
      exact (K i).one_mem⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro i
    change Continuous (fun x : G v => Pi.mulSingle v x i)
    by_cases h : i = v
    · subst i; simp; exact continuous_id
    · simp [Pi.mulSingle_eq_of_ne h]; exact continuous_const
  exact (RestrictedProduct.continuous_inclusion hs).comp hf

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V}

variable {v : Ramanujan.Place F}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {τ : G.group.localPoints v →* Module.End ℂ W}

def localDegree (η : G.group.adelic →* ℂˣ) (v : Ramanujan.Place F) :
    G.group.localPoints v →* ℂˣ := by
  classical
  exact η.comp (atPlace G.group.level v)

theorem UnitaryDegreeCharacter.local_factor (h : UnitaryDegreeCharacter k η)
    (ht : LocalFactor G π v τ) :
    LocalFactor G (twistAction π η) v (twistAction τ (localDegree η v)) := by
  classical
  obtain ⟨hs,T,hn,he⟩ := ht
  have ho : IsOpen ((localDegree η v).ker : Set (G.group.localPoints v)) :=
    h.2.1.preimage (place_continuous G.group.level v)
  refine ⟨unitary_twist ho (fun g => h.norm_one (atPlace G.group.level v g)) hs,T,hn,?_⟩
  intro g x
  change T ((localDegree η v g : ℂ) • τ g x) =
    (localDegree η v g : ℂ) • π (atPlace G.group.level v g) (T x)
  rw [map_smul,he]

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V}

variable {v : Ramanujan.Place F}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {τ : G.group.localPoints v →* Module.End ℂ W}

theorem UnitaryDegreeCharacter.tempered_iff (h : UnitaryDegreeCharacter k η)
    (ht : LocalFactor G π v τ) :
    TemperedAt G v (twistAction τ (localDegree η v)) ↔ TemperedAt G v τ := by
  have hs := (h.local_factor ht).1.2.1
  have eq (x y : W) (c : G.group.localPoints v ⧸ Subgroup.center _ → ℝ) :
      Descends (twistAction τ (localDegree η v)) x y c ↔ Descends τ x y c := by
    classical
    unfold Descends
    apply forall_congr'
    intro g
    change _ = ‖inner ℂ ((localDegree η v g : ℂ) • τ g x) y‖ ↔ _
    have hn : ‖(localDegree η v g : ℂ)‖ = 1 :=
      h.norm_one (atPlace G.group.level v g)
    rw [inner_smul_left,norm_mul,RCLike.norm_conj,hn,one_mul]
  constructor
  · rintro ⟨μ,hm,hc⟩
    refine ⟨μ,hm,fun x y _ _ => ?_⟩
    obtain ⟨c,hd,hp⟩ := hc x y (hs x) (hs y)
    exact ⟨c,(eq x y c).mp hd,hp⟩
  · rintro ⟨μ,hm,hc⟩
    refine ⟨μ,hm,fun x y _ _ => ?_⟩
    obtain ⟨c,hd,hp⟩ := hc x y (ht.1.2.1 x) (ht.1.2.1 y)
    exact ⟨c,(eq x y c).mpr hd,hp⟩

end
end ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.DegreeTwistCuspFactors :
  (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V) (η : G.group.adelic →* ℂˣ), ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp G k π → ResearchSupport.Defs.Ramanujan.C3.UnitaryDegreeCharacter k η → ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp G k (ResearchSupport.Defs.Ramanujan.C3.twistAction π η) ∧ ∀ (v : ResearchSupport.Defs.Ramanujan.Place F) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (τ : G.group.localPoints v →* Module.End ℂ W), ResearchSupport.Defs.Ramanujan.C3.LocalFactor G π v τ → (let θ := η.comp (ResearchSupport.Defs.Ramanujan.atPlace G.group.level v); ResearchSupport.Defs.Ramanujan.C3.LocalFactor G (ResearchSupport.Defs.Ramanujan.C3.twistAction π η) v (ResearchSupport.Defs.Ramanujan.C3.twistAction τ θ) ∧ (ResearchSupport.Defs.Ramanujan.C3.TemperedAt G v (ResearchSupport.Defs.Ramanujan.C3.twistAction τ θ) ↔ ResearchSupport.Defs.Ramanujan.C3.TemperedAt G v τ))) := by
  classical
  intro F k _ _ _ _ _ n G V _ _ π η hp hη
  let : IsTopologicalGroup G.group.adelic :=
    Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n G.group
  refine ⟨hη.generic hp, ?_⟩
  intro v W _ _ τ ht
  exact ⟨hη.local_factor ht,hη.tempered_iff ht⟩
