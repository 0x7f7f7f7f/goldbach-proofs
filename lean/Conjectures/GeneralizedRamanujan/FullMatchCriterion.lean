import Conjectures.GeneralizedRamanujan.FullJointSupport

/- EDGE volume IV, C3 lines 325-330. A single conjugator on Frobenius, inertia and monodromy. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)
  (T : BundleOperators k I J Λ B)


variable (c : ExcursionWord (absoluteGaloisGroup F) B.G B.J → ℂ)
  (hf : BundleFinite k I J Λ) (hπ : SmoothAdmissibleUnitary π)
  (comm : ∀ K i j, Commute (T K i) (T K j))
  (compat : BundleCompatible k I J Λ T) (hecke : BundleHecke k I J Λ T)
  (K L : BundleLevel G.group.adelic)

variable (r : ∀ D, OperatorRelations (T D) B.sub ι)

include hf r in
theorem support_to_values (hs : c ∈ fullJointSupport k I J Λ hr hc hu hz T) :
    ∃! E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι,
      OccurringValues k I J Λ hr hc hu hz T E ∧ E.readWord = c := by
  obtain ⟨D,P,hp,x,hx⟩ := hs
  let _ := hf D
  obtain ⟨φ,hφ,_⟩ := (r D).joint_projection (r D).commute c P hp _ hx
  refine ⟨(r D).values φ,⟨⟨D,P,?_,x,hx⟩,hφ⟩,?_⟩
  · rw [hφ]; exact hp
  · intro E he
    exact ExcursionValues.read_injective B.sub (he.2.trans hφ.symm)

def HasUniqueRealization {A W Γ : Type} [Ring A] [Algebra ℂ A]
    [Module.Finite ℂ A] [Group Γ] [TopologicalSpace Γ] [AddCommGroup W] [Module ℂ W]
    {H N : Subgroup Aˣ} {h : N ≤ H}
    {S : ExcursionWord Γ H N → Module.End ℂ W} (a : OperatorRelations S h ι)
    (E : ExcursionValues H N Γ ℓ ι) : Prop :=
  ∃! χ : wordAlgebra S →ₐ[ℂ] ℂ, a.values χ = E

theorem unique_character_of_projection {A W Γ : Type} [Ring A] [Algebra ℂ A]
    [Module.Finite ℂ A] [Group Γ] [TopologicalSpace Γ] [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] {H N : Subgroup Aˣ} {h : N ≤ H}
    {S : ExcursionWord Γ H N → Module.End ℂ W} (a : OperatorRelations S h ι)
    (E : ExcursionValues H N Γ ℓ ι) (P : Module.End ℂ W) (hp : JointProjection S E.readWord P)
    (y : W) (hn : P y ≠ 0) :
    HasUniqueRealization a E := by
  obtain ⟨χ,hχ,_⟩ := a.joint_projection a.commute E.readWord P hp y hn
  have he : a.values χ = E := ExcursionValues.read_injective h hχ
  exact ⟨χ,he,fun ψ hψ => a.values_injective (hψ.trans he.symm)⟩

include hf hπ compat hecke comm in
theorem spectrum_localize (x : fixedSpace π K.group) (hx : x ≠ 0)
    (ho : ∃ D, InBundleSpectrum k I J Λ hr hc hu hz T c D) :
    InBundleSpectrum k I J Λ hr hc hu hz T c K := by
  let _ := hf K
  obtain ⟨P,hp,_⟩ := jointProject (T K) (comm K) c
  exact ⟨P,hp,x,(spectrum_test k I J Λ hr hc hu hz T c hf hπ comm compat hecke K x hx P hp).mp ho⟩

include hf hπ compat hecke r in
theorem support_at_level (x : fixedSpace π K.group) (hx : x ≠ 0)
    (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι)
    (ho : OccurringValues k I J Λ hr hc hu hz T E) :
    HasUniqueRealization (r K) E := by
  let _ := hf K
  obtain ⟨P,hp,y,hn⟩ := spectrum_localize k I J Λ hr hc hu hz T E.readWord hf hπ
    (fun D => (r D).commute) compat hecke K x hx ho
  exact unique_character_of_projection (r K) E P hp _ hn



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    {G J : Subgroup Aˣ} {Γ Δ : Type} [Group Γ] [Group Δ]
    [TopologicalSpace Γ] [TopologicalSpace Δ]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

def ExcursionWord.mapLegs (f : Δ → Γ) (i : ExcursionWord Δ G J) :
    ExcursionWord Γ G J where
  arity := i.arity
  legs := f ∘ i.legs
  test := i.test
  invariant := i.invariant

def ExcursionValues.restrictAlong (E : ExcursionValues G J Γ ℓ ι)
    (f : Δ →* Γ) (hf : Continuous f) : ExcursionValues G J Δ ℓ ι where
  value n x := E.value n (f ∘ x)
  substitution u x g := by
    rw [E.substitution]
    have he : LegExpr.applyTo u (f ∘ x) = f ∘ LegExpr.applyTo u x :=
      funext fun i => (LegExpr.natural f x (u i)).symm
    rw [he]
  continuous n g := (E.continuous n g).comp (continuous_pi fun i => hf.comp (continuous_apply i))

theorem ExcursionValues.read_restrict (E : ExcursionValues G J Γ ℓ ι)
    (f : Δ →* Γ) (hf : Continuous f) (i : ExcursionWord Δ G J) :
    (E.restrictAlong f hf).readWord i = E.readWord (i.mapLegs f) := rfl

theorem restrict_joint_values (E : ExcursionValues G J Γ ℓ ι)
    (f : Δ →* Γ) (hf : Continuous f) (σ : Γ →* G) (he : E.readWord = jointValue σ) :
    (E.restrictAlong f hf).readWord = jointValue (σ.comp f) := by
  funext i
  rw [E.read_restrict,he]
  rfl


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

def PlaceLift.pullValues (p : PlaceLift v)
    (E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι) :
    ExcursionValues B.G B.J p.weil ℓ ι :=
  E.restrictAlong p.toGlobal (by
    change Continuous (fun a : p.weil => a.val.2.val)
    fun_prop)

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)

theorem place_read :
    (p.pullValues (B := B) s.values).readWord = jointValue (s.σ.comp p.toGlobal) := rfl

theorem place_inertia_trivial (hu : UnramifiedAt s.σ v)
    (i : ExcursionWord p.frame.degree.ker B.G B.J) :
    (p.pullValues (B := B) s.values).readWord (i.mapLegs p.frame.degree.ker.subtype) =
      tupleEval i.test (fun _ => 1) := by
  rw [place_read]
  apply congrArg (tupleEval i.test)
  funext j
  exact congrArg Subtype.val (p.unramifiedRestriction s.σ hu (i.legs j))

theorem place_inertia_expansion (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    (hp : WDRestriction s p t P) :
    ∃ n : ℕ, 2 ≤ n ∧ P.N^n = 0 ∧
    ∀ i : ExcursionWord p.frame.degree.ker B.G B.J,
      ∃ g : Fin i.arity → (Module.End ℂ V)ˣ,
        (∀ j, (g j).val = (P.r (i.legs j).val).val.val * truncated n P.N (tameValue t ι (i.legs j))) ∧
        (p.pullValues (B := B) s.values).readWord (i.mapLegs p.frame.degree.ker.subtype) =
          tupleEval i.test g := by
  obtain ⟨_,n,hn,hN,ha⟩ := hp
  exact ⟨n,hn,hN,fun i => ⟨fun j => (s.σ (p.toGlobal (i.legs j).val)).val,
    fun j => ha (i.legs j),rfl⟩⟩



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {A : Type} [Ring A] [Algebra ℂ A]

theorem conjugate_product (u : Aˣ) (x y : A) :
    conjMap u (x*y) = conjMap u x * conjMap u y := by
  simp [conj_apply,mul_assoc]

theorem conjugate_power (u : Aˣ) (x : A) (n : ℕ) :
    conjMap u (x^n) = (conjMap u x)^n := by
  induction n with
  | zero => simp [conj_apply]
  | succ n ih => rw [pow_succ,conjugate_product,ih,pow_succ]

theorem conjugate_cancel (u : Aˣ) (x : A) :
    conjMap u⁻¹ (conjMap u x) = x := by
  rw [Integration.conj_mul]
  simp [conj_apply]

theorem conjugate_injective (u : Aˣ) : Function.Injective (conjMap u) :=
  Function.LeftInverse.injective (conjugate_cancel u)

theorem conjugate_truncated (u : (Module.End ℂ V)ˣ) (n : ℕ) (X : Module.End ℂ V) (z : ℂ) :
    conjMap u (truncated n X z) = truncated n (conjMap u X) z := by
  simp only [truncated,map_sum,map_smul,conjugate_power]


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {W H : Type} [Group W] [Group H]

def rebaseWeil (u : H) (r : W →* H) : W →* H :=
  (MulAut.conj u).toMonoidHom.comp r

theorem rebase_apply (u : H) (r : W →* H) (a : W) :
    rebaseWeil u r a = u * r a * u⁻¹ := rfl

theorem rebase_kernel (u : H) (r : W →* H) (I : Subgroup W) :
    ((rebaseWeil u r).comp I.subtype).ker = (r.comp I.subtype).ker := by
  ext a
  change MulAut.conj u (r a.val) = 1 ↔ r a.val = 1
  exact map_eq_one_iff _ (MulAut.conj u).injective

theorem rebase_finite (u : H) (r : W →* H) (I : Subgroup W)
    (hf : Finite (inertiaImage r I)) : Finite (inertiaImage (rebaseWeil u r) I) := by
  let f : inertiaImage r I → H := fun a => MulAut.conj u a.val
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_range f).subset
  rintro _ ⟨a,rfl⟩
  exact ⟨(r.comp I.subtype).rangeRestrict a,rfl⟩

theorem rebase_covariance (u g : (Module.End ℂ V)ˣ) (X : Module.End ℂ V) (z : ℂ)
    (h : conjMap g X = z • X) :
    conjMap (u*g*u⁻¹) (conjMap u X) = z • conjMap u X := by
  rw [Integration.conj_mul,inv_mul_cancel_right,← Integration.conj_mul,h,map_smul]


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W V}

def LocalWD.rebase (Q : LocalWD D B) (u : B.G) (hu : u.val ∈ B.J)
    (hs : Module.End.IsSemisimple (conjMap u.val (Q.r D.frob).val.val)) :
    LocalWD D B where
  r := rebaseWeil u Q.r
  overAction w := by
    let _ := B.groupDelta
    rw [rebase_apply,map_mul,map_mul,map_inv,(B.kernel u).mpr hu,Q.overAction]
    simp
  inertiaFinite := rebase_finite u Q.r _ Q.inertiaFinite
  inertiaSmooth := by rw [rebase_kernel]; exact Q.inertiaSmooth
  frobeniusSemisimple := hs
  N := conjMap u.val Q.N
  tangent := Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J u.val
    (B.normal _ u.property) Q.N Q.tangent
  nilpotent := by
    obtain ⟨n,hn⟩ := Q.nilpotent
    exact ⟨n,by rw [← conjugate_power,hn,map_zero]⟩
  covariance w := rebase_covariance u.val (Q.r w).val _ _ (Q.covariance w)

theorem LocalWD.rebase_matches (Q : LocalWD D B) (u : B.G) (hu : u.val ∈ B.J)
    (hs : Module.End.IsSemisimple (conjMap u.val (Q.r D.frob).val.val)) :
    Matches (Q.rebase u hu hs) Q := by
  refine ⟨u⁻¹,B.J.inv_mem hu,fun w => ?_,conjugate_cancel u.val Q.N⟩
  change u⁻¹ * (u * Q.r w * u⁻¹) * (u⁻¹)⁻¹ = Q.r w
  group



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))

def InertialFormula (u : B.G) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Q.N^n = 0 ∧ ∀ a : p.frame.degree.ker,
    (s.σ (p.toGlobal a.val)).val.val = conjMap u.val
      ((Q.r a.val).val.val * truncated n Q.N (tameValue t ι a))

def SingleConjugator : Prop :=
  ∃ u : B.G, u.val ∈ B.J ∧
    FrobeniusPart (conjMap u.val (Q.r p.geometricFrob).val.val)
      (s.σ (p.toGlobal p.geometricFrob)).val.val ∧ InertialFormula s p t Q u

theorem SingleConjugator.full (h : SingleConjugator s p t Q) : FullMatchAt s p t Q := by
  obtain ⟨u,hu,hf,n,hn,hN,ha⟩ := h
  refine ⟨Q.rebase u hu hf.1,⟨hf,n,hn,?_,?_⟩,Q.rebase_matches u hu hf.1⟩
  · change (conjMap u.val Q.N)^n = 0
    rw [← conjugate_power,hN,map_zero]
  · intro a
    rw [ha,conjugate_product,conjugate_truncated]
    rfl

theorem full_single_conjugator (h : FullMatchAt s p t Q) : SingleConjugator s p t Q := by
  obtain ⟨P,⟨hf,n,hn,hN,ha⟩,g,hg,hr,hM⟩ := h
  have he (w : p.weil) :
      conjMap g.val⁻¹ (Q.r w).val.val = (P.r w).val.val := by
    rw [← hr]
    exact conjugate_cancel g.val _
  refine ⟨g⁻¹,B.J.inv_mem hg,?_,n,hn,?_,?_⟩
  · change FrobeniusPart (conjMap g.val⁻¹ (Q.r p.geometricFrob).val.val) _
    rw [he]
    exact hf
  · rw [← hM,← conjugate_power,hN,map_zero]
  · intro a
    rw [ha,conjugate_product,conjugate_truncated,← hM]
    exact congrArg₂ (· * ·) (he a.val).symm
      (congrArg (fun X => truncated n X (tameValue t ι a)) (conjugate_cancel g.val P.N).symm)

theorem full_iff_single : FullMatchAt s p t Q ↔ SingleConjugator s p t Q :=
  ⟨full_single_conjugator s p t Q,SingleConjugator.full s p t Q⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem truncated_zero_direction (n : ℕ) (hn : 2 ≤ n) (z : ℂ) :
    truncated n (0 : Module.End ℂ V) z = 1 := by
  unfold truncated
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i _ hi
    simp [zero_pow hi]

theorem truncated_zero_time (n : ℕ) (hn : 2 ≤ n) (X : Module.End ℂ V) :
    truncated n X 0 = 1 := by
  unfold truncated
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i _ hi
    simp [zero_pow hi]

theorem exponential_top_term (X : Module.End ℂ V) (z : ℂ) (n k : ℕ)
    (hn : 2 ≤ n) (hk : X^(k+2) = 0) :
    truncated n X z * X^k = X^k + z • X^(k+1) := by
  unfold truncated
  rw [Finset.sum_mul]
  have h : Finset.range 2 ⊆ Finset.range n := Finset.range_mono hn
  rw [← Finset.sum_subset h]
  · simp [Finset.sum_range_succ,pow_succ']
  · intro i _ hi
    have hle : k+2 ≤ i+k := by simp only [Finset.mem_range] at hi; omega
    rw [smul_mul_assoc,← pow_add,pow_eq_zero_of_le hle hk,smul_zero]

theorem exponential_detects_nilpotent (X : Module.End ℂ V) (z : ℂ) (hz : z ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) (hnil : IsNilpotent X) (he : truncated n X z = 1) :
    X = 0 := by
  obtain ⟨m,hm⟩ := hnil
  suffices ∀ j : ℕ, X^(j+1) = 0 → X = 0 by
    apply this m
    rw [pow_succ,hm,zero_mul]
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have ht := exponential_top_term X z n j hn hj
    rw [he,one_mul] at ht
    apply ih
    exact (smul_eq_zero.mp (add_left_cancel (ht.symm.trans (add_zero _).symm))).resolve_left hz


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))


def GlobalLabel.inertiaRep (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) :
    p.frame.degree.ker →* B.G :=
  s.σ.comp (p.toGlobal.comp p.frame.degree.ker.subtype)

theorem inertia_read_zero_time (h : WDRestriction s p t Q)
    (a : p.frame.degree.ker) (ha : tameValue t ι a = 0) :
    s.inertiaRep p a = Q.r a.val := by
  obtain ⟨_,n,hn,_,he⟩ := h
  apply Subtype.ext
  apply Units.ext
  change (s.σ (p.toGlobal a.val)).val.val = (Q.r a.val).val.val
  simpa only [ha,truncated_zero_time n hn,mul_one] using he a

theorem inertia_read_zero_monodromy (h : WDRestriction s p t Q) (hN : Q.N = 0) :
    s.inertiaRep p = Q.r.comp p.frame.degree.ker.subtype := by
  obtain ⟨_,n,hn,_,he⟩ := h
  apply MonoidHom.ext
  intro a
  apply Subtype.ext
  apply Units.ext
  change (s.σ (p.toGlobal a.val)).val.val = (Q.r a.val).val.val
  simpa only [hN,truncated_zero_direction n hn,mul_one] using he a

theorem inertia_detects_monodromy (h : WDRestriction s p t Q)
    (a : p.frame.degree.ker) (ha : tameValue t ι a ≠ 0)
    (he : s.inertiaRep p a = Q.r a.val) : Q.N = 0 := by
  obtain ⟨_,n,hn,_,hi⟩ := h
  apply exponential_detects_nilpotent Q.N _ ha n hn Q.nilpotent
  have eq := hi a
  change (s.inertiaRep p a).val.val = _ at eq
  rw [he] at eq
  exact (Q.r a.val).val.isUnit.mul_left_cancel (eq.symm.trans (mul_one _).symm)




end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))


theorem common_inertia_power {I H : Type} [Group I] [Group H] (r q : I →* H)
    (hr : Finite r.range) (hq : Finite q.range) (a : I) :
    ∃ k : ℕ, k ≠ 0 ∧ r (a^k) = q (a^k) := by
  let R := r.rangeRestrict
  let S := q.rangeRestrict
  let k := orderOf (R a) * orderOf (S a)
  have hk : k ≠ 0 := mul_ne_zero (orderOf_pos _).ne' (orderOf_pos _).ne'
  have hR : R (a^k) = 1 := by
    unfold k
    rw [map_pow,pow_mul,pow_orderOf_eq_one,one_pow]
  have hS : S (a^k) = 1 := by
    unfold k
    rw [map_pow,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  exact ⟨k,hk,(congrArg Subtype.val hR).trans (congrArg Subtype.val hS).symm⟩

theorem tame_pow_nonzero (a : p.frame.degree.ker) (ha : tameValue t ι a ≠ 0)
    (k : ℕ) (hk : k ≠ 0) : tameValue t ι (a^k) ≠ 0 := by
  have hpow : tameValue t ι (a^k) = k • tameValue t ι a := by
    simp [tameValue]
  rw [hpow,nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast hk) ha

theorem finite_inertia_monodromy (h : WDRestriction s p t Q)
    (ht : ∃ a, tameValue t ι a ≠ 0) :
    Finite (s.inertiaRep p).range ↔ Q.N = 0 := by
  constructor
  · intro hf
    obtain ⟨a,ha⟩ := ht
    obtain ⟨k,hk,he⟩ := common_inertia_power (s.inertiaRep p)
      (Q.r.comp p.frame.degree.ker.subtype) hf Q.inertiaFinite a
    exact inertia_detects_monodromy s p t Q h _ (tame_pow_nonzero p t a ha k hk) he
  · intro hn
    rw [inertia_read_zero_monodromy s p t Q h hn]
    exact Q.inertiaFinite


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))


def FiniteInertiaMatch : Prop :=
  Q.N = 0 ∧ ∃ u : (localDual B p).G, u.val ∈ B.J ∧
    FrobeniusPart (conjMap u.val (Q.r p.geometricFrob).val.val)
      (s.σ (p.toGlobal p.geometricFrob)).val.val ∧
    ∀ a : p.frame.degree.ker, s.inertiaRep p a = u * Q.r a.val * u⁻¹

theorem finite_match_full (h : FiniteInertiaMatch s p Q) : FullMatchAt s p t Q := by
  obtain ⟨hN,u,hu,hf,ha⟩ := h
  apply (full_iff_single s p t Q).mpr
  refine ⟨u,hu,hf,2,le_rfl,by simp [hN],?_⟩
  intro a
  rw [hN,truncated_zero_direction 2 le_rfl,mul_one]
  exact congrArg (fun g : B.G => g.val.val) (ha a)

theorem full_finite_match (hf : Finite (s.inertiaRep p).range)
    (ht : ∃ a, tameValue t ι a ≠ 0) (h : FullMatchAt s p t Q) :
    FiniteInertiaMatch s p Q := by
  obtain ⟨P,hp,g,hg,hr,hM⟩ := h
  have hn := (finite_inertia_monodromy s p t P hp ht).mp hf
  have he (w : p.weil) : g⁻¹ * Q.r w * (g⁻¹)⁻¹ = P.r w := by
    rw [← hr]
    group
  refine ⟨by rw [← hM,hn,map_zero],g⁻¹,B.J.inv_mem hg,?_,?_⟩
  · have eq := congrArg (fun x : (localDual B p).G => x.val.val) (he p.geometricFrob)
    change conjMap g.val⁻¹ (Q.r p.geometricFrob).val.val = _ at eq
    exact eq.symm ▸ hp.1
  · intro a
    exact (DFunLike.congr_fun (inertia_read_zero_monodromy s p t P hp hn) a).trans (he a.val).symm

theorem full_iff_finite_match (hf : Finite (s.inertiaRep p).range)
    (ht : ∃ a, tameValue t ι a ≠ 0) :
    FullMatchAt s p t Q ↔ FiniteInertiaMatch s p Q :=
  ⟨full_finite_match s p t Q hf ht,finite_match_full s p t Q⟩


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))


theorem finite_inertia_change_tame (hf : Finite (s.inertiaRep p).range)
    (t' : TameSystem p ℓ) (ht : ∃ a, tameValue t ι a ≠ 0)
    (ht' : ∃ a, tameValue t' ι a ≠ 0) :
    FullMatchAt s p t Q ↔ FullMatchAt s p t' Q :=
  (full_iff_finite_match s p t Q hf ht).trans (full_iff_finite_match s p t' Q hf ht').symm

theorem inertia_trivial_finite (hu : UnramifiedAt s.σ v) :
    Finite (s.inertiaRep p).range := by
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_singleton (1 : B.G)).subset
  rintro _ ⟨a,rfl⟩
  exact p.unramifiedRestriction s.σ hu a

theorem full_iff_unramified (hu : UnramifiedAt s.σ v) (ht : ∃ a, tameValue t ι a ≠ 0) :
    FullMatchAt s p t Q ↔
      Q.N = 0 ∧ (∀ a : p.frame.degree.ker, Q.r a.val = 1) ∧
      ∃ u : B.G, u.val ∈ B.J ∧ FrobeniusPart (conjMap u.val (Q.r p.geometricFrob).val.val)
        (s.σ (p.toGlobal p.geometricFrob)).val.val := by
  rw [full_iff_finite_match s p t Q (inertia_trivial_finite s p hu) ht]
  constructor
  · rintro ⟨hn,g,hg,hf,he⟩
    refine ⟨hn,?_,g,hg,hf⟩
    intro a
    have ha : s.inertiaRep p a = 1 := p.unramifiedRestriction s.σ hu a
    apply (MulAut.conj g).injective
    rw [map_one]
    exact (he a).symm.trans ha
  · rintro ⟨hn,hr,g,hg,hf⟩
    refine ⟨hn,g,hg,hf,?_⟩
    intro a
    have hg' : s.inertiaRep p a = 1 := p.unramifiedRestriction s.σ hu a
    exact hg'.trans ((map_one (MulAut.conj g)).symm.trans (congrArg (MulAut.conj g) (hr a).symm))



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))


theorem matched_inertia_finite (h : FullMatchAt s p t Q) (ht : ∃ a, tameValue t ι a ≠ 0) :
    Finite (s.inertiaRep p).range ↔ Q.N = 0 := by
  refine ⟨fun hf => (full_finite_match s p t Q hf ht h).1,?_⟩
  intro hn
  obtain ⟨P,hp,g,_,_,he⟩ := h
  apply (finite_inertia_monodromy s p t P hp ht).mpr
  apply conjugate_injective g.val
  rw [he,hn,map_zero]


end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.FullMatchCriterion :
  (by
  classical
  exact ∀ (F V : Type) [Field F] [AddCommGroup V] [Module ℂ V] (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame (Field.absoluteGaloisGroup F) V) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (v : ResearchSupport.Defs.Ramanujan.C3.Place F) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ) (Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)), (ResearchSupport.Defs.Ramanujan.C3.FullMatchAt s p t Q ↔ ∃ u : B.G, u.val ∈ B.J ∧ ResearchSupport.Defs.Ramanujan.C3.FrobeniusPart (ResearchSupport.Defs.Ramanujan.Integration.conjMap u.val (Q.r p.geometricFrob).val.val) (s.σ (p.toGlobal p.geometricFrob)).val.val ∧ ∃ n : ℕ, 2 ≤ n ∧ Q.N^n = 0 ∧ ∀ a : p.frame.degree.ker, (s.σ (p.toGlobal a.val)).val.val = ResearchSupport.Defs.Ramanujan.Integration.conjMap u.val ((Q.r a.val).val.val * ResearchSupport.Defs.Ramanujan.Integration.truncated n Q.N (ResearchSupport.Defs.Ramanujan.C3.tameValue t ι a))) ∧ (ResearchSupport.Defs.Ramanujan.C3.FullMatchAt s p t Q → (∃ a, ResearchSupport.Defs.Ramanujan.C3.tameValue t ι a ≠ 0) → (Finite (s.σ.comp (p.toGlobal.comp p.frame.degree.ker.subtype)).range ↔ Q.N = 0))) := by
  classical
  intro F V _ _ _ ℓ _ ι B s v p t Q
  exact ⟨full_iff_single s p t Q, matched_inertia_finite s p t Q⟩
