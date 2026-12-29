import Mathlib
import Conjectures.GeneralizedRamanujan.PureZeroTransport

namespace ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)

def UniformEntries : Prop :=
  ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ w, ‖l (ρ w x)‖ ≤ C

def UnitSpan (A : End ℂ V) : Prop :=
  Submodule.span ℂ {x | ∃ z : ℂ, ‖z‖ = 1 ∧ A x = z • x} = ⊤

theorem eigen_pow_action (g : W) (x : V) (z : ℂ) (h : ρ g x = z • x) (n : ℕ) :
    ρ (g ^ n) x = z ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,map_mul,mul_apply_eq_comp,h,map_smul,ih,smul_smul,mul_comm,pow_succ]

theorem inverse_eigen (g : W) {x : V} (hx : x ≠ 0) {z : ℂ} (h : ρ g x = z • x) :
    z ≠ 0 ∧ ρ g⁻¹ x = z⁻¹ • x := by
  have he := congrArg (ρ g⁻¹) h
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_smul] at he
  have hz : z ≠ 0 := by intro ez;rw [ez,zero_smul] at he;exact hx he
  exact ⟨hz,by nth_rw 2 [he];rw [inv_smul_smul₀ hz]⟩

theorem eigen_norm_le (hb : UniformEntries ρ) (g : W) {x : V} (hx : x ≠ 0)
    {z : ℂ} (h : ρ g x = z • x) : ‖z‖ ≤ 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  obtain ⟨C,hC⟩ := hb x l
  by_contra! ha
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / ‖l x‖) ha
  have hu := hC (g^n)
  rw [eigen_pow_action ρ g x z h,map_smul,norm_smul,norm_pow] at hu
  exact (not_lt.mpr hu) ((div_lt_iff₀ (norm_pos_iff.mpr hl)).mp hn)

theorem eigen_norm_eq (hb : UniformEntries ρ) (g : W) {x : V} (hx : x ≠ 0)
    {z : ℂ} (h : ρ g x = z • x) : ‖z‖ = 1 := by
  obtain ⟨hz,hi⟩ := inverse_eigen ρ g hx h
  have h' := eigen_norm_le ρ hb _ hx hi
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr hz)] at h'
  exact le_antisymm (eigen_norm_le ρ hb g hx h) h'
end ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)


theorem jordan_action (g : W) (x y : V) (z : ℂ) (hx : ρ g x = z • x)
    (hy : ρ g y = x + z • y) (n : ℕ) :
    ρ (g^(n+1)) y = ((n+1 : ℕ) : ℂ) • (z^n • x) + z^(n+1) • y := by
  induction n with
  | zero => simp [hy]
  | succ n ih =>
    rw [pow_succ g (n+1),map_mul,mul_apply_eq_comp,hy,map_add,map_smul,ih,
      eigen_pow_action ρ g x z hx,smul_add,smul_comm z,smul_smul z,smul_smul z,
      ← pow_succ',← pow_succ',Nat.cast_succ (n+1),add_smul,one_smul]
    rw [← add_assoc,add_comm (z^(n+1) • x)]

theorem no_jordan (hb : UniformEntries ρ) (g : W) (z : ℂ) (y : V)
    (h : ((ρ g - z • 1)^2 : End ℂ V) y = 0) : (ρ g - z • 1) y = 0 := by
  let x := (ρ g - z • 1) y
  have hx : ρ g x = z • x := by
    rw [sq,mul_apply_eq_comp] at h
    change (ρ g - z • 1) x = 0 at h
    rwa [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at h
  have hy : ρ g y = x + z • y := by simp [x]
  by_contra hn
  have hz := eigen_norm_eq ρ hb g (x := x) hn hx
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ (show x ≠ 0 from hn)
  obtain ⟨C,hC⟩ := hb y l
  obtain ⟨n,hN⟩ := exists_nat_gt ((C + ‖l y‖) / ‖l x‖)
  have e := congrArg l (jordan_action ρ g x y z hx hy n)
  rw [map_add,map_smul,map_smul,map_smul] at e
  have b := (norm_sub_le (l (ρ (g^(n+1)) y)) (z^(n+1) • l y)).trans
    (add_le_add_left (hC _) _)
  rw [e,add_sub_cancel_right,norm_smul,norm_smul,norm_smul,norm_pow,norm_pow,hz,
    one_pow,one_pow,one_mul,one_mul,Complex.norm_natCast] at b
  have q := (div_lt_iff₀ (norm_pos_iff.mpr hl)).mp hN
  push_cast at b
  nlinarith [norm_nonneg (l x)]
end ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum
open Module
variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (ρ : W →* End ℂ V)



theorem bounded_unit_span [FiniteDimensional ℂ V] (hb : UniformEntries ρ) (g : W) :
    UnitSpan (ρ g) := by
  unfold UnitSpan
  apply top_unique
  rw [← (ρ g).iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro z x hx
  obtain ⟨n,hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hx
  let A := ρ g - z • 1
  have h (m : ℕ) (hm : (A ^ m) x = 0) : A x = 0 := by
    induction m with
    | zero => simp only [pow_zero,one_apply_eq_self] at hm;rw [hm,map_zero]
    | succ m ih =>
      cases m with
      | zero => simpa using hm
      | succ m =>
        apply ih
        rw [pow_succ',mul_apply_eq_comp]
        apply no_jordan ρ hb g z
        change (A ^ 2) ((A ^ m) x) = 0
        rw [← mul_apply_eq_comp,← pow_add,add_comm]
        exact hm
  have he := h n hn
  simp only [A,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at he
  by_cases hz : x = 0
  · rw [hz];exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨z,eigen_norm_eq ρ hb g hz he,he⟩

theorem eigen_int_norm (g : W) {x : V} (hx : x ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (h : ρ g x = z • x) (m : ℤ) (l : V →ₗ[ℂ] ℂ) :
    ‖l (ρ (g ^ m) x)‖ = ‖l x‖ := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,eigen_pow_action ρ g x z h];simp [hz]
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow,eigen_pow_action ρ _ _ _ (inverse_eigen ρ g hx h).2]
    simp [hz]

theorem bounded_powers (g : W) (hs : UnitSpan (ρ g)) (x : V) (l : V →ₗ[ℂ] ℂ) :
    ∃ c : ℝ, ∀ m : ℤ, ‖l (ρ (g ^ m) x)‖ ≤ c := by
  have h : x ∈ Submodule.span ℂ {x | ∃ z : ℂ, ‖z‖ = 1 ∧ ρ g x = z • x} := by
    rw [show Submodule.span ℂ _ = ⊤ from hs];trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,he⟩ := hx
    refine ⟨‖l x‖,fun m => ?_⟩
    by_cases h : x = 0
    · simp [h]
    exact (eigen_int_norm ρ g h hz he m l).le
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    refine ⟨a+b,fun m => ?_⟩
    rw [map_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add (ha m) (hb m))
  | smul z x _ ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨‖z‖ * c,fun m => ?_⟩
    rw [map_smul,map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hc m) (norm_nonneg _)
end ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (φ : W × SL →* B.G)

def weilAction : W →* End ℂ V := (Units.coeHom _).comp (weilUnits φ)

omit [FiniteDimensional ℂ V] in
theorem complete_inertia (h : Completes P φ) (i : D.degree.ker) :
    weilAction φ i.val = (P.r i.val).val.val := by
  have e := h.1.1 i.val
  have he : D.half i.val = 1 := halfNorm_inertia _ _ _ i
  rw [he,map_one] at e
  exact congrArg (fun a : B.G => a.val.val) e

theorem bounded_iff_frobenius (h : Completes P φ) :
    BoundedWeil (B := B) φ ↔ UnitSpan (weilAction φ D.frob) := by
  refine ⟨fun hb => bounded_unit_span (weilAction φ) hb D.frob,?_⟩
  intro hs x l
  let I := inertiaImage P.r D.degree.ker
  have : Finite I := P.inertiaFinite
  choose C hC using fun a : I => bounded_powers (weilAction φ) D.frob hs x (l.comp a.val.val.val)
  obtain ⟨R,hR⟩ := (Set.finite_range C).bddAbove
  refine ⟨R,fun w => ?_⟩
  let k := (D.degree w).toAdd
  let i : D.degree.ker := ⟨w * (D.frob ^ k)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    simp [D.degree_frob,k]⟩
  let a : I := ⟨P.r i.val,⟨i,rfl⟩⟩
  have hw : w = i.val * D.frob ^ k := (inv_mul_cancel_right _ _).symm
  change ‖l (weilAction φ w x)‖ ≤ R
  rw [hw,map_mul,mul_apply_eq_comp,complete_inertia P φ h]
  exact (hC a k).trans (hR (Set.mem_range_self a))

theorem pure_iff_frobenius :
    PureZero P ↔ ∃ ψ : W × SL →* B.G,
      Completes P ψ ∧ UnitSpan (weilAction ψ D.frob) := by
  exact exists_congr fun ψ => and_congr_right fun h => bounded_iff_frobenius P ψ h
end
end ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum
open Module Integration Matrix.SpecialLinearGroup
noncomputable section
abbrev AxisChar := ℂˣ →* ℂ
def chars := Submodule.span ℂ (Set.range fun a : AxisChar => (a : ℂˣ → ℂ))

theorem char_mem (a : AxisChar) : (a : ℂˣ → ℂ) ∈ chars :=
  Submodule.subset_span (Set.mem_range_self a)

theorem times_char {f : ℂˣ → ℂ} (hf : f ∈ chars) (a : AxisChar) :
    (fun t => f t * a t) ∈ chars := by
  unfold chars at hf
  induction hf using Submodule.span_induction with
  | mem y hy => obtain ⟨b,rfl⟩ := hy;exact char_mem (b*a)
  | zero => simp only [Pi.zero_apply,zero_mul];exact chars.zero_mem
  | add x y _ _ hx hy => simpa only [Pi.add_def,add_mul] using chars.add_mem hx hy
  | smul c x _ hx => simpa only [Pi.smul_def,smul_eq_mul,mul_assoc] using chars.smul_mem c hx

theorem poly_chars (p : Integration.Poly) :
    (fun t => MvPolynomial.eval (entries (diagonal t)) p) ∈ chars := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [Pi.smul_def] using chars.smul_mem c (char_mem 1)
  | add p q hp hq => simpa [Pi.add_def] using chars.add_mem hp hq
  | mul_X p i hp =>
    rcases i with ⟨i,j⟩
    have h := times_char hp (Units.coeHom ℂ)
    have k := times_char hp ((Units.coeHom ℂ).comp (invMonoidHom (α := ℂˣ)))
    have hd (t : ℂˣ) : diagonal t = diag2 (t : ℂ) (Units.ne_zero t) := rfl
    fin_cases i <;> fin_cases j <;>
      simp [entries,hd,diag2_coe] at h k ⊢
    all_goals first | exact h | exact k | exact chars.zero_mem
end
end ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum
open Module Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : ℂˣ →* End ℂ V)
theorem axis_vec_sum (h : ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, (fun t => l (ρ t x)) ∈ chars) (x : V) :
    ∃ (s : Finset AxisChar) (v : AxisChar → V),
      ∀ t, ρ t x = ∑ a ∈ s, a t • v a := by
  classical
  let b := finBasis ℂ V
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp
    (h x (b.coord i))
  let s := Finset.univ.biUnion fun i => (c i).support
  refine ⟨s,fun a => ∑ i, (c i) a • b i,fun t => ?_⟩
  conv_lhs => rw [← b.sum_repr (ρ t x)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro i hi
  have he := congrFun (hc i) t
  change b.coord i _ • _ = _
  rw [← he]
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,smul_smul]
  rw [← Finset.sum_subset (show (c i).support ⊆ s from Finset.subset_biUnion_of_mem (fun j => (c j).support) hi)
    (f := fun a => (a t * (c i) a) • b i) (by
      intro a _ ha
      simp [Finsupp.notMem_support_iff.mp ha])]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

omit [FiniteDimensional ℂ V] in
theorem shift_vec_eigen (T : End ℂ V) (x : V) (z : ℂ) (t : ℂˣ)
    (ht : ∀ u, T (ρ u x) = z • ρ (t*u) x) {s : Finset AxisChar} {v : AxisChar → V}
    (he : ∀ t, ρ t x = ∑ a ∈ s, a t • v a)
    (a : AxisChar) (ha : a ∈ s) :
    T (v a) = (z * a t) • v a := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have hi := (linearIndependent_monoidHom ℂˣ ℂ)
  apply linearIndependent_iff'.mp hi s (fun b =>
    l (T (v b) - (z * b t) • v b)) _ a ha
  funext u
  have h := congrArg l (ht u)
  rw [he,he] at h
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,Finset.mul_sum] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    map_sub,map_smul,sub_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
  · intro i _;ring
  · intro i _;ring
end
end ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (φ : W × SL →* B.G)

def axisAction : ℂˣ →* End ℂ V :=
  (Units.coeHom _).comp (B.G.subtype.comp (φ.comp ((MonoidHom.inr W SL).comp diagonal)))

omit [FiniteDimensional ℂ V] in
theorem shift_action (h : Completes P φ) (u : ℂˣ) :
    weilAction φ D.frob * axisAction φ u =
    axisAction φ ((D.half D.frob)⁻¹ * u) * (P.r D.frob).val.val := by
  rw [← h.1.1]
  let A : W × SL →* End ℂ V := (Units.coeHom _).comp (B.G.subtype.comp φ)
  change A (D.frob,1) * A (1,diagonal u) =
    A (1,diagonal ((D.half D.frob)⁻¹ * u)) * A (D.frob,diagonal (D.half D.frob))
  rw [← map_mul,← map_mul]
  congr 1
  simp only [Prod.mk_mul_mk,mul_one,one_mul,← map_mul]
  rw [mul_comm _ (D.half D.frob),← mul_assoc,mul_inv_cancel,one_mul]

def UnitRoots (T : End ℂ V) : Prop := ∀ x : V, x ≠ 0 → ∀ z : ℂ, T x = z • x → ‖z‖ = 1

theorem roots_span (h : Completes P φ) (hu : UnitRoots (weilAction φ D.frob)) :
    UnitSpan (weilAction φ D.frob) := by
  unfold UnitSpan
  apply top_unique
  rw [← P.frobeniusSemisimple.iSup_eigenspace_eq_top]
  apply iSup_le
  intro z x hx
  have he := End.mem_eigenspace_iff.mp hx
  have hm (y : V) (l : V →ₗ[ℂ] ℂ) : (fun t => l (axisAction φ t y)) ∈ chars := by
    obtain ⟨p,hp⟩ := h.2.2 y l
    rw [show (fun t => l (axisAction φ t y)) = (fun t => MvPolynomial.eval (entries (diagonal t)) p) from funext fun t => hp (diagonal t)]
    exact poly_chars p
  obtain ⟨s,v,hv⟩ := axis_vec_sum _ hm x
  have eq := hv 1
  rw [map_one,one_apply_eq_self] at eq
  rw [eq]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  by_cases hz : v a = 0
  · rw [hz];exact Submodule.zero_mem _
  have e := shift_vec_eigen (axisAction φ) (weilAction φ D.frob) x z (D.half D.frob)⁻¹
    (fun u => by rw [← mul_apply_eq_comp,shift_action P φ h,mul_apply_eq_comp,he,map_smul]) hv a ha
  exact Submodule.subset_span ⟨_,hu _ hz _ e,e⟩

theorem pure_iff_roots :
    PureZero P ↔ ∃ ψ : W × SL →* B.G,
      Completes P ψ ∧ UnitRoots (weilAction ψ D.frob) := by
  refine ⟨?_,?_⟩
  · rintro ⟨ψ,h,hb⟩
    exact ⟨ψ,h,fun _ hx _ he => eigen_norm_eq (weilAction ψ) hb D.frob hx he⟩
  · rintro ⟨ψ,h,hu⟩
    exact (pure_iff_frobenius P).mpr ⟨ψ,h,roots_span P ψ h hu⟩
end
end ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum

theorem Conjectures.GeneralizedRamanujan.PureZeroFrobeniusCriterion : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B),
    ResearchSupport.Defs.Ramanujan.C3.PureZero P ↔ (∃ ψ : W × ResearchSupport.Defs.Ramanujan.Integration.SL →* B.G, ResearchSupport.Defs.Ramanujan.C3.Completes P ψ ∧
      ∀ x : V, x ≠ 0 → ∀ z : ℂ, (ψ (D.frob, 1)).val.val x = z • x → ‖z‖ = 1)) := by
  intro W V _ _ _ _ _ D B P
  exact ResearchSupport.Defs.Ramanujan.C3.FrobeniusSpectrum.pure_iff_roots P
