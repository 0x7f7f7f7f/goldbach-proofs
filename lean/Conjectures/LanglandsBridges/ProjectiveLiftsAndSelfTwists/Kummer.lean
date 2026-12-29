import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Tactic.Choose
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/- 几何核上的 Kummer 特征，有限层下降、Hilbert 90 与 Frobenius 共轭差分。 -/

section
noncomputable section
namespace PL.Kum

variable {G E k : Type} [Group G] [Field E] [Field k] [IsAlgClosed k]

theorem extend_units {M N : Type} [CommGroup M] [CommGroup N]
    (f : M →* N) (hf : Function.Injective f) (g : M →* kˣ) :
    ∃ φ : N →* kˣ, ∀ x, φ (f x) = g x := by
  let : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn x
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : k) (Nat.pos_of_ne_zero hn)
    have hy0 : y ≠ 0 := by
      intro he
      rw [he, zero_pow hn] at hy
      exact x.toMul.ne_zero hy.symm
    refine ⟨Additive.ofMul (Units.mk0 y hy0), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    exact hy)
  let : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have hin : Function.Injective (MonoidHom.toAdditive f) := fun _ _ h =>
    Additive.toMul.injective (hf (congrArg Additive.toMul h))
  obtain ⟨p,hp⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f) hin (MonoidHom.toAdditive g)
  refine ⟨MonoidHom.toAdditive.symm p, fun x => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hp (Additive.ofMul x))

theorem change_character (E : Type) [Field E] [IsAlgClosed E] [CharZero k]
    [TopologicalSpace G] (r : ℕ) [Fact r.Prime] (hr : (r : E) ≠ 0)
    (D : G →* kˣ) (hd : IsLocallyConstant D) (hpow : ∀ h, D h ^ r = 1) :
    ∃ (δ : G →* Eˣ) (φ : Eˣ →* kˣ), IsLocallyConstant δ ∧
      (∀ h, (δ h : E) ^ r = 1) ∧ (∀ h, φ (δ h) = D h) := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  have : NeZero (r : E) := ⟨hr⟩
  have : NeZero (r : k) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne r)⟩
  let e : rootsOfUnity r k ≃* rootsOfUnity r E :=
    mulEquivOfPrimeCardEq (HasEnoughRootsOfUnity.natCard_rootsOfUnity k r)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity E r)
  let f := (rootsOfUnity r E).subtype.comp e.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨φ,hφ⟩ := extend_units f hf (rootsOfUnity r k).subtype
  let d := D.codRestrict (rootsOfUnity r k) (fun h => (mem_rootsOfUnity r _).mpr (hpow h))
  refine ⟨f.comp d, φ, ?_, ?_, fun h => hφ (d h)⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro h
    exact (hd.eventually_eq h).mono fun y hy => congrArg f (show d y = d h from Subtype.ext hy)
  · intro h
    exact (mem_rootsOfUnity' r _).mp (e (d h)).property

end PL.Kum
end
end

section
noncomputable section
namespace PL.Kum

open scoped Topology

variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {H : Subgroup Gal(E/F)}

def restr (U : IntermediateField F E) (x : H) : U →ₐ[F] E :=
  (x : Gal(E/F)).toAlgHom.comp U.val

theorem control (δ : H →* Eˣ) (hd : IsLocallyConstant δ) :
    ∃ U : IntermediateField F E, FiniteDimensional F U ∧
      ∀ x y : H, restr U x = restr U y → δ x = δ y := by
  have ho : IsOpen (δ.ker : Set H) := hd.isOpen_fiber 1
  obtain ⟨O,hO,hpre⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : Gal(E/F)) ∈ O := by
    change (1 : H) ∈ Subtype.val ⁻¹' O
    rw [hpre]
    exact δ.ker.one_mem
  obtain ⟨U,hU,hu⟩ := (krullTopology_mem_nhds_one_iff F E O).mp (hO.mem_nhds h1)
  refine ⟨U,hU,?_⟩
  intro x y he
  have hm : ((x : Gal(E/F))⁻¹ * (y : Gal(E/F))) ∈ U.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    have he' : (x : Gal(E/F)) z = (y : Gal(E/F)) z :=
      DFunLike.congr_fun he (⟨z,hz⟩ : U)
    change (x : Gal(E/F)).symm ((y : Gal(E/F)) z) = z
    rw [← he', AlgEquiv.symm_apply_apply]
  have hd' : x⁻¹ * y ∈ δ.ker := by
    change x⁻¹ * y ∈ (δ.ker : Set H)
    rw [← hpre]
    exact hu hm
  rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hd'

theorem sum_nonzero (U : IntermediateField F E) (s : Set (U →ₐ[F] E))
    [Fintype s] (s₀ : s) (c : s → E) (hc : c s₀ ≠ 0) :
    ∃ z : U, ∑ i : s, c i * (i : U →ₐ[F] E) z ≠ 0 := by
  have hlin : LinearIndependent E (fun i : s => fun x => (i : U →ₐ[F] E) x) :=
    (linearIndependent_monoidHom U E).comp (fun i : s => i.val.toRingHom.toMonoidHom)
      (fun _ _ he => Subtype.ext (AlgHom.ext fun x => DFunLike.congr_fun he x))
  by_contra! h
  have hz : (∑ i : s, c i • (fun x => (i : U →ₐ[F] E) x)) = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h x
  exact hc ((Fintype.linearIndependent_iff.mp hlin) c hz s₀)

theorem eigenchar (δ : H →* Eˣ) (hd : IsLocallyConstant δ)
    (hfix : ∀ x y : H, (x : Gal(E/F)) (δ y : E) = δ y) :
    ∃ a : E, a ≠ 0 ∧ ∀ x : H, (x : Gal(E/F)) a = (δ x : E) * a := by
  classical
  obtain ⟨U,hU,he⟩ := control δ hd
  let s : Set (U →ₐ[F] E) := Set.range (fun x : H => restr U x)
  let rep (i : s) : H := Classical.choose i.property
  have hr (i : s) : restr U (rep i) = i.val := Classical.choose_spec i.property
  let act (x : H) (i : s) : s :=
    ⟨(x : Gal(E/F)).toAlgHom.comp i.val, x * rep i, by rw [← hr i]; rfl⟩
  have ha (x : H) (i : s) (z : U) :
      (act x i).val z = (x : Gal(E/F)) (i.val z) := rfl
  let c (i : s) := (δ (rep i) : E)⁻¹
  let s₀ : s := ⟨restr U (1 : H), 1, rfl⟩
  obtain ⟨u,hu⟩ := sum_nonzero U s s₀ c (inv_ne_zero (δ (rep s₀)).ne_zero)
  refine ⟨_,hu,?_⟩
  intro x
  let e : s ≃ s :=
    { toFun := act x
      invFun := act x⁻¹
      left_inv := fun i => Subtype.ext (AlgHom.ext fun z =>
        (x : Gal(E/F)).symm_apply_apply (i.val z))
      right_inv := fun i => Subtype.ext (AlgHom.ext fun z =>
        (x : Gal(E/F)).apply_symm_apply (i.val z)) }
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hδ : δ (rep (e i)) = δ x * δ (rep i) := by
    rw [← map_mul]
    apply he
    rw [hr]
    change (x : Gal(E/F)).toAlgHom.comp i.val = _
    rw [← hr i]
    rfl
  have hact : (e i).val u = (x : Gal(E/F)) (i.val u) := ha x i u
  simp only [c, map_mul, map_inv₀, hfix, hact, hδ, Units.val_mul]
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (δ x).ne_zero, one_mul]

end PL.Kum
end
end

section
noncomputable section
namespace PL.Kum

theorem telescope {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] {H : Subgroup G} [H.Normal] (t : G) (C : H →* A) (hc : IsLocallyConstant C)
    (d : ℕ) : ∃ χ : H →* A, IsLocallyConstant χ ∧ ∀ h : H,
      χ (MulAut.conjNormal t h) * C h = C (MulAut.conjNormal (t ^ d) h) * χ h := by
  induction d with
  | zero =>
    refine ⟨1, IsLocallyConstant.const 1, fun h => ?_⟩
    simp
  | succ d ih =>
    obtain ⟨χ,hχ,he⟩ := ih
    let f : MulAut H := MulAut.conjNormal (t ^ d)
    have hcont : Continuous f := by
      apply Continuous.subtype_mk
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    refine ⟨χ * C.comp f.toMonoidHom, hχ.comp₂ (hc.comp_continuous hcont) (· * ·), ?_⟩
    intro h
    change χ (MulAut.conjNormal t h) * C (f (MulAut.conjNormal t h)) * C h =
      C (MulAut.conjNormal (t ^ (d + 1)) h) * (χ h * C (f h))
    have hs : f (MulAut.conjNormal t h) = MulAut.conjNormal (t ^ (d+1)) h := by
      rw [pow_succ, map_mul]
      rfl
    rw [hs, mul_right_comm, he]
    dsimp only [f]
    ac_rfl

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]

theorem period (t : Gal(E/F)) (a : E) : ∃ d : ℕ, 0 < d ∧ (t ^ d) a = a := by
  let U := IntermediateField.adjoin F {a}
  have : FiniteDimensional F U := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral a)
  let f (n : ℕ) : U →ₐ[F] E := (t ^ n).toAlgHom.comp U.val
  obtain ⟨i,j,hij,he⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  refine ⟨j-i, Nat.sub_pos_of_lt hij, ?_⟩
  apply (t ^ i).injective
  have hm : a ∈ U := IntermediateField.mem_adjoin_simple_self F a
  have h : (t ^ i) a = (t ^ j) a := DFunLike.congr_fun he (⟨a,hm⟩ : U)
  change ((t ^ i) * (t ^ (j-i))) a = _
  rw [← pow_add, Nat.add_sub_of_le hij.le, ← h]

theorem locally_const (H : Subgroup Gal(E/F)) (b : E) :
    IsLocallyConstant (fun h : H => (h : Gal(E/F)) b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hcont : Continuous (fun h : H => (x : Gal(E/F))⁻¹ * (h : Gal(E/F))) :=
    continuous_const.mul continuous_subtype_val
  have hop := (stabilizer_isOpen_of_isIntegral (K := F) b).preimage hcont
  have hx : (x : Gal(E/F))⁻¹ * (x : Gal(E/F)) ∈ MulAction.stabilizer Gal(E/F) b := by
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  apply (hop.eventually_mem (show x ∈ _ from hx)).mono
  intro y hy
  change (x : Gal(E/F)).symm ((y : Gal(E/F)) b) = b at hy
  exact (x : Gal(E/F)).symm_apply_eq.mp hy

end PL.Kum
end
end

section
noncomputable section
namespace PL.Kum

variable {F E : Type} [Field F] [Field E] [Algebra F E] {H : Subgroup Gal(E/F)}

theorem ratio_char [Algebra.IsAlgebraic F E] (δ : H →* Eˣ)
    (hfix : ∀ h : H, ∀ x : E, ∀ m : ℕ, 0 < m → x ^ m = 1 → (h : Gal(E/F)) x = x)
    {r m : ℕ} (hr : 0 < r) (hm : 0 < m) (hpow : ∀ h, (δ h : E) ^ r = 1)
    {b : E} (hb : b ≠ 0) (he : ∀ h : H, (h : Gal(E/F)) (b ^ m) = (δ h : E) * b ^ m) :
    ∃ C : H →* Eˣ, IsLocallyConstant C ∧
      (∀ h, (C h : E) * b = (h : Gal(E/F)) b) ∧
      (∀ h, (C h : E) ^ m = (δ h : E)) := by
  let f (h : H) := (h : Gal(E/F)) b / b
  have h0 (h : H) : f h ≠ 0 := div_ne_zero (((h : Gal(E/F)).map_ne_zero_iff).mpr hb) hb
  have hf (h : H) : f h * b = (h : Gal(E/F)) b := div_mul_cancel₀ _ hb
  have hm' (h : H) : f h ^ m = (δ h : E) := by
    dsimp only [f]
    rw [div_pow, ← map_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]
  have hfix' (g h : H) : (g : Gal(E/F)) (f h) = f h :=
    hfix _ _ (m*r) (Nat.mul_pos hm hr) (by rw [pow_mul, hm', hpow])
  have hmul (g h : H) : f (g*h) = f g * f h := by
    apply mul_right_cancel₀ hb
    rw [hf]
    change (g : Gal(E/F)) ((h : Gal(E/F)) b) = _
    rw [← hf h, map_mul, hfix', ← hf g]
    ac_rfl
  let C : H →* Eˣ :=
    { toFun := fun h => Units.mk0 (f h) (h0 h)
      map_one' := by
        apply Units.ext
        exact div_self hb
      map_mul' := fun g h => Units.ext (hmul g h) }
  refine ⟨C, ?_, hf, hm'⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro h
  refine ((locally_const H b).eventually_eq h).mono fun g hg => ?_
  apply Units.ext
  change (g : Gal(E/F)) b / b = (h : Gal(E/F)) b / b
  rw [hg]

theorem unit_power (t : Gal(E/F)) {q : ℕ}
    (ht : ∀ x : E, ∀ m : ℕ, 0 < m → x ^ m = 1 → t x = x ^ q)
    {x : E} {m : ℕ} (hm : 0 < m) (h : x ^ m = 1) (d : ℕ) :
    (t ^ d) x = x ^ (q ^ d) := by
  induction d with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ d ih =>
    rw [pow_succ, pow_succ]
    change (t ^ d) (t x) = _
    rw [ht _ _ hm h, map_pow, ih, pow_mul]

theorem ratio_action [H.Normal] (t : Gal(E/F)) (q : ℕ)
    (hfix : ∀ h : H, ∀ x : E, ∀ m : ℕ, 0 < m → x ^ m = 1 → (h : Gal(E/F)) x = x)
    (ht : ∀ x : E, ∀ m : ℕ, 0 < m → x ^ m = 1 → t x = x ^ q)
    {d m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hqm : q ^ d = m + 1)
    {b : E} (hb : b ≠ 0) (hp : (t ^ d) (b ^ m) = b ^ m)
    (δ C : H →* Eˣ) (hc : ∀ h, (C h : E) * b = (h : Gal(E/F)) b)
    (hδ : ∀ h, (C h : E) ^ m = (δ h : E)) (hpow : ∀ h, (δ h : E) ^ r = 1)
    (h : H) : C (MulAut.conjNormal (t ^ d) h) = δ h * C h := by
  let y : H := MulAut.conjNormal (t ^ d) h
  let u := (t ^ d) b / b
  have hu : u * b = (t ^ d) b := div_mul_cancel₀ _ hb
  have hup : u ^ m = 1 := by
    dsimp only [u]
    rw [div_pow, ← map_pow, hp, div_self (pow_ne_zero _ hb)]
  have hy : (y : Gal(E/F)) * t ^ d = t ^ d * (h : Gal(E/F)) := by
    change (t ^ d * (h : Gal(E/F)) * (t ^ d)⁻¹) * t ^ d = _
    rw [inv_mul_cancel_right]
  have hr' : (C h : E) ^ (m * r) = 1 := by rw [pow_mul, hδ, hpow]
  have h₁ : (t ^ d) (C h : E) = (δ h : E) * (C h : E) := by
    rw [unit_power t ht (Nat.mul_pos hm hr) hr', hqm, pow_succ, hδ]
  apply Units.ext
  apply mul_right_cancel₀ (((t ^ d : Gal(E/F)).map_ne_zero_iff).mpr hb)
  calc
    (C y : E) * (t ^ d) b = (y : Gal(E/F)) ((t ^ d) b) := by
      rw [← hu, map_mul, hfix y u m hm hup, mul_left_comm, hc]
    _ = (t ^ d) ((h : Gal(E/F)) b) := DFunLike.congr_fun hy b
    _ = _ := by
      rw [← hc h, map_mul, h₁, Units.val_mul]
      rfl

end PL.Kum
end
end

section
noncomputable section
namespace PL

theorem kummer_diff {F E k : Type} [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] [IsAlgClosed E] [Field k] [CharZero k] [IsAlgClosed k]
    (H : Subgroup Gal(E/F)) (t : Gal(E/F)) (q : ℕ) (hq : 1 < q) (hn : H.Normal)
    (hfix : ∀ h : H, ∀ x : E, ∀ m : ℕ, 0 < m → x ^ m = 1 → (h : Gal(E/F)) x = x)
    (ht : ∀ x : E, ∀ m : ℕ, 0 < m → x ^ m = 1 → t x = x ^ q)
    (r : ℕ) [Fact r.Prime] (hr : (r : E) ≠ 0)
    (D : H →* kˣ) (hd : IsLocallyConstant D) (hpow : ∀ h, D h ^ r = 1) :
    ∃ χ : H →* kˣ, IsLocallyConstant χ ∧ ∀ h h' : H,
      t * (h : Gal(E/F)) = (h' : Gal(E/F)) * t → χ h' = D h * χ h := by
  have hr0 : 0 < r := (Fact.out : r.Prime).pos
  obtain ⟨δ,φ,hcδ,hδ,hφ⟩ := Kum.change_character E r hr D hd hpow
  obtain ⟨a,ha,he⟩ := Kum.eigenchar δ hcδ (fun x y => hfix x _ r hr0 (hδ y))
  obtain ⟨d,hd0,hper⟩ := Kum.period t a
  let m := q ^ d - 1
  have hqd : 1 < q ^ d := one_lt_pow₀ hq hd0.ne'
  have hm : 0 < m := Nat.sub_pos_of_lt hqd
  have hqm : q ^ d = m + 1 := (Nat.sub_add_cancel hqd.le).symm
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a hm
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow hm.ne'] at hb
    exact ha hb.symm
  rw [← hb] at hper he
  obtain ⟨C,hC,hcb,hCδ⟩ := Kum.ratio_char δ hfix hr0 hm hδ hb0 he
  have hact := Kum.ratio_action t q hfix ht hm hr0 hqm hb0 hper δ C hcb hCδ hδ
  obtain ⟨χ,hχ,hprod⟩ := Kum.telescope t C hC d
  refine ⟨φ.comp χ, hχ.comp φ, ?_⟩
  intro x y hxy
  have hy : MulAut.conjNormal t x = y := by
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hxy, mul_inv_cancel_right]
  have heq : χ y = δ x * χ x := by
    have h := hprod x
    rw [hy, hact, mul_right_comm (δ x)] at h
    exact mul_right_cancel h
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, heq, map_mul, hφ]

end PL
end
end

section
noncomputable section
namespace PL.Geo

variable {F E : Type} [Field F] [Field E] [Algebra F E]

def Vanish (F E : Type) [Field F] [Field E] [Algebra F E] : Prop :=
  ∀ (L : FiniteGaloisIntermediateField F E) (f : Gal(L/F) → Gal(L/F) → Lˣ),
    (∀ σ τ ρ : Gal(L/F), σ (f τ ρ : L) * f σ (τ * ρ) = f (σ * τ) ρ * f σ τ) →
    ∃ u : Gal(L/F) → Lˣ, ∀ σ τ, (f σ τ : L) = σ (u τ : L) * u σ * (u (σ * τ) : L)⁻¹

def Factor (F E : Type) [Field F] [Field E] [Algebra F E] : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [Finite Y] [DiscreteTopology Y]
    (z : Gal(E/F) × Gal(E/F) → Y), Continuous z →
    ∃ (L : FiniteGaloisIntermediateField F E) (zL : Gal(L/F) → Gal(L/F) → Y),
      ∀ σ τ : Gal(E/F), zL (AlgEquiv.restrictNormalHom L σ)
        (AlgEquiv.restrictNormalHom L τ) = z (σ, τ)

abbrev restrict (L : FiniteGaloisIntermediateField F E) : Gal(E/F) →* Gal(L/F) :=
  AlgEquiv.restrictNormalHom L

theorem fixed {r : ℕ} (hμ : ∀ x : E, x ^ r = 1 → ∃ y : F, algebraMap F E y = x)
    (σ : Gal(E/F)) {x : E} (hx : x ^ r = 1) : σ x = x := by
  obtain ⟨y,rfl⟩ := hμ x hx
  exact σ.commutes y

theorem descend_root {r : ℕ} (hμ : ∀ x : E, x ^ r = 1 → ∃ y : F, algebraMap F E y = x)
    (L : FiniteGaloisIntermediateField F E) (x : rootsOfUnity r E) :
    ∃ y : Lˣ, algebraMap L E (y : L) = (x.val : E) := by
  obtain ⟨a,ha⟩ := hμ _ ((mem_rootsOfUnity' r _).mp x.property)
  have he : algebraMap L E (algebraMap F L a) = (x.val : E) := by
    rw [← IsScalarTower.algebraMap_apply, ha]
  have hn : algebraMap F L a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact x.val.ne_zero he.symm
  exact ⟨Units.mk0 _ hn,he⟩

theorem stage [IsGalois F E] (hvan : Vanish F E) (hfac : Factor F E)
    {r : ℕ} [NeZero r] (hμ : ∀ x : E, x ^ r = 1 → ∃ y : F, algebraMap F E y = x)
    (C : Gal(E/F) → Gal(E/F) → rootsOfUnity r E)
    (hlc : IsLocallyConstant (fun p : Gal(E/F) × Gal(E/F) => C p.1 p.2))
    (hc : ∀ x y z, C y z * C x (y*z) = C (x*y) z * C x y) :
    ∃ (L : FiniteGaloisIntermediateField F E) (u : Gal(L/F) → Lˣ),
      (∀ x y, (u (x*y) : L) ^ r = x ((u y : L) ^ r) * (u x : L) ^ r) ∧
      ∀ x y : Gal(E/F), ((C x y).val : E) =
        x (algebraMap L E (u (restrict L y) : L)) * algebraMap L E (u (restrict L x) : L) *
          (algebraMap L E (u (restrict L (x*y)) : L))⁻¹ := by
  let : TopologicalSpace (rootsOfUnity r E) := ⊥
  have : DiscreteTopology (rootsOfUnity r E) := ⟨rfl⟩
  obtain ⟨L,z,hz⟩ := hfac _ hlc.continuous
  choose α hα using descend_root hμ L
  let f (x y : Gal(L/F)) := α (z x y)
  let π := restrict L
  have hπ : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective (K₁ := L) (F := F) E
  have hf (x y : Gal(E/F)) : algebraMap L E (f (π x) (π y) : L) = ((C x y).val : E) := by
    change algebraMap L E (α (z (AlgEquiv.restrictNormalHom L x)
      (AlgEquiv.restrictNormalHom L y)) : L) = _
    rw [hα, hz]
  have hp (x y : Gal(L/F)) : (f x y : L) ^ r = 1 := by
    apply (algebraMap L E).injective
    rw [map_pow, map_one, show f x y = α (z x y) from rfl, hα]
    exact (mem_rootsOfUnity' r _).mp (z x y).property
  have hact (x : Gal(E/F)) (v : L) : algebraMap L E (π x v) = x (algebraMap L E v) :=
    AlgEquiv.restrictNormal_commutes x L v
  have hfc (x y w : Gal(L/F)) :
      x (f y w : L) * f x (y*w) = f (x*y) w * f x y := by
    obtain ⟨x,rfl⟩ := hπ x
    obtain ⟨y,rfl⟩ := hπ y
    obtain ⟨w,rfl⟩ := hπ w
    apply (algebraMap L E).injective
    rw [← map_mul π, ← map_mul π, map_mul (algebraMap L E), map_mul (algebraMap L E),
      hact, hf, hf, hf, hf,
      fixed hμ x ((mem_rootsOfUnity' r _).mp (C y w).property)]
    exact congrArg (fun v : rootsOfUnity r E => (v.val : E)) (hc x y w)
  obtain ⟨u,hu⟩ := hvan L f hfc
  refine ⟨L,u,?_,?_⟩
  · intro x y
    have h := hp x y
    rw [hu, mul_pow, mul_pow, inv_pow, ← map_pow] at h
    exact (mul_inv_eq_one₀ (pow_ne_zero _ (u (x*y)).ne_zero)).mp h |>.symm
  · intro x y
    change _ = x (algebraMap L E (u (π y) : L)) * algebraMap L E (u (π x) : L) *
      (algebraMap L E (u (π (x*y)) : L))⁻¹
    rw [← hf, hu, map_mul π, map_mul (algebraMap L E), map_mul (algebraMap L E),
      map_inv₀, hact]

end PL.Geo
end
end

section
noncomputable section
namespace PL.Geo

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem hilbert {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
    (f : Gal(L/F) → L) (hf : ∀ x, f x ≠ 0)
    (hmul : ∀ x y : Gal(L/F), f (x*y) = x (f y) * f x) :
    ∃ a : L, a ≠ 0 ∧ ∀ x : Gal(L/F), x a = f x * a := by
  classical
  have hlin : LinearIndependent L (fun x : Gal(L/F) => fun z => x z) :=
    (linearIndependent_monoidHom L L).comp (fun x : Gal(L/F) => x.toAlgHom.toRingHom.toMonoidHom)
      (fun _ _ h => AlgEquiv.ext fun z => DFunLike.congr_fun h z)
  obtain ⟨z,hz⟩ : ∃ z : L, (∑ x : Gal(L/F), (f x)⁻¹ * x z) ≠ 0 := by
    by_contra! h
    have he : (∑ x : Gal(L/F), (f x)⁻¹ • (fun z => x z)) = 0 := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact h w
    exact inv_ne_zero (hf 1) ((Fintype.linearIndependent_iff.mp hlin) (fun x => (f x)⁻¹) he 1)
  refine ⟨_,hz,?_⟩
  intro x
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective (fun y => x*y) (Group.mulLeft_bijective x) _ _ fun y => ?_
  rw [map_mul, map_inv₀, hmul, mul_inv_rev, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (hf x), one_mul]
  rfl

theorem locally_restrict (L : FiniteGaloisIntermediateField F E) :
    IsLocallyConstant (restrict L) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hcont : Continuous (fun y : Gal(E/F) => x⁻¹ * y) := continuous_const.mul continuous_id
  have ho := L.toIntermediateField.fixingSubgroup_isOpen.preimage hcont
  have hx : x⁻¹ * x ∈ L.toIntermediateField.fixingSubgroup := by
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  apply (ho.eventually_mem (show x ∈ _ from hx)).mono
  intro y hy
  apply AlgEquiv.ext
  intro a
  apply (algebraMap L E).injective
  change algebraMap L E (y.restrictNormal L a) = algebraMap L E (x.restrictNormal L a)
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
  have hxy := (IntermediateField.mem_fixingSubgroup_iff L.toIntermediateField (x⁻¹*y)).mp hy a a.2
  exact x.symm_apply_eq.mp hxy

theorem normalize [IsGalois F E] [IsSepClosed E]
    {r : ℕ} (hr : (r : E) ≠ 0)
    (hμ : ∀ x : E, x ^ r = 1 → ∃ y : F, algebraMap F E y = x)
    (C : Gal(E/F) → Gal(E/F) → rootsOfUnity r E)
    (L : FiniteGaloisIntermediateField F E) (u : Gal(L/F) → Lˣ)
    (hu : ∀ x y : Gal(L/F), (u (x*y) : L) ^ r = x ((u y : L) ^ r) * (u x : L) ^ r)
    (hC : ∀ x y : Gal(E/F), ((C x y).val : E) =
      x (algebraMap L E (u (restrict L y) : L)) * algebraMap L E (u (restrict L x) : L) *
        (algebraMap L E (u (restrict L (x*y)) : L))⁻¹) :
    ∃ b : Gal(E/F) → rootsOfUnity r E, IsLocallyConstant b ∧
      ∀ x y, b (x*y) = b x * b y * C x y := by
  have : NeZero (r : E) := ⟨hr⟩
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, Nat.cast_zero])
  obtain ⟨a,ha,he⟩ := hilbert (fun x => (u x : L) ^ r)
    (fun x => pow_ne_zero r (u x).ne_zero) hu
  obtain ⟨z,hz⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap L E a) r
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hr0] at hz
    exact ha ((algebraMap L E).injective (hz.symm.trans (map_zero _).symm))
  let v (x : Gal(E/F)) := algebraMap L E (u (restrict L x) : L)
  have hv (x) : v x ≠ 0 := (map_ne_zero_iff _ (algebraMap L E).injective).mpr (u _).ne_zero
  have hpow (x : Gal(E/F)) : x (z ^ r) = v x ^ r * z ^ r := by
    have h := congrArg (algebraMap L E) (he (restrict L x))
    rw [map_mul, map_pow] at h
    rw [hz, ← AlgEquiv.restrictNormal_commutes x L]
    exact h
  let w (x : Gal(E/F)) := x z / (z * v x)
  have hw (x) : w x * (z * v x) = x z := div_mul_cancel₀ _ (mul_ne_zero hz0 (hv x))
  have hrw (x) : w x ^ r = 1 := by
    dsimp only [w]
    rw [div_pow, mul_pow, ← map_pow, hpow, mul_comm, div_self]
    exact mul_ne_zero (pow_ne_zero r hz0) (pow_ne_zero r (hv x))
  have hw0 (x) : w x ≠ 0 := by
    intro h
    exact zero_ne_one ((zero_pow hr0).symm.trans ((congrArg (· ^ r) h).symm.trans (hrw x)))
  let b (x) : rootsOfUnity r E :=
    ⟨Units.mk0 (w x) (hw0 x), (mem_rootsOfUnity' r _).mpr (hrw x)⟩
  refine ⟨b,?_,?_⟩
  · have hvloc : IsLocallyConstant v := (locally_restrict L).comp
      (fun y => algebraMap L E (u y : L))
    have hloc : IsLocallyConstant (fun x : Gal(E/F) => x z) :=
      (Kum.locally_const (⊤ : Subgroup Gal(E/F)) z).comp_continuous
        (continuous_id.subtype_mk fun _ => Subgroup.mem_top _)
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    apply ((hloc.eventually_eq x).and (hvloc.eventually_eq x)).mono
    rintro y ⟨hy,hv'⟩
    apply Subtype.ext
    apply Units.ext
    change y z / (z * v y) = x z / (z * v x)
    rw [hy,hv']
  · intro x y
    apply Subtype.ext
    apply Units.ext
    change w (x*y) = w x * w y * ((C x y).val : E)
    apply mul_right_cancel₀ (mul_ne_zero hz0 (hv (x*y)))
    have hxy : ((C x y).val : E) * v (x*y) = x (v y) * v x :=
      (mul_inv_eq_iff_eq_mul₀ (hv (x*y))).mp (hC x y).symm |>.symm
    rw [hw]
    change x (y z) = _
    calc
      _ = w y * (w x * (z * v x) * x (v y)) := by
        rw [← hw y, map_mul, map_mul, fixed hμ x (hrw y), hw x]
      _ = w x * w y * z * (x (v y) * v x) := by ac_rfl
      _ = _ := by rw [← hxy]; ac_rfl

end PL.Geo
end
end

section
noncomputable section
namespace PL

theorem geometric_split {F E k : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    [IsSepClosed E] [Field k] [CharZero k] [IsAlgClosed k]
    (hvan : Geo.Vanish F E) (hfac : Geo.Factor F E)
    (r : ℕ) [Fact r.Prime] (hr : (r : E) ≠ 0)
    (hμ : ∀ x : E, x ^ r = 1 → ∃ y : F, algebraMap F E y = x)
    (c : Gal(E/F) → Gal(E/F) → kˣ)
    (hlc : IsLocallyConstant (fun p : Gal(E/F) × Gal(E/F) => c p.1 p.2))
    (hc : ∀ x y z, c y z * c x (y*z) = c (x*y) z * c x y)
    (hp : ∀ x y, c x y ^ r = 1) :
    ∃ b : Gal(E/F) → kˣ, IsLocallyConstant b ∧
      (∀ x y, b (x*y) = b x * b y * c x y) ∧ ∀ x, b x ^ r = 1 := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  have : NeZero (r : E) := ⟨hr⟩
  have : NeZero (r : k) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne r)⟩
  let e : rootsOfUnity r k ≃* rootsOfUnity r E :=
    mulEquivOfPrimeCardEq (HasEnoughRootsOfUnity.natCard_rootsOfUnity k r)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity E r)
  let μ (x y : Gal(E/F)) : rootsOfUnity r k := ⟨c x y, (mem_rootsOfUnity r _).mpr (hp x y)⟩
  let C (x y : Gal(E/F)) := e (μ x y)
  have hC : IsLocallyConstant (fun p : Gal(E/F) × Gal(E/F) => C p.1 p.2) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    exact (hlc.eventually_eq p).mono fun _ h => congrArg e (Subtype.ext h)
  have hCC (x y z : Gal(E/F)) : C y z * C x (y*z) = C (x*y) z * C x y := by
    dsimp only [C]
    rw [← map_mul, ← map_mul]
    exact congrArg e (Subtype.ext (hc x y z))
  obtain ⟨L,u,hu,hf⟩ := Geo.stage hvan hfac hμ C hC hCC
  obtain ⟨b,hb,he⟩ := Geo.normalize hr hμ C L u hu hf
  refine ⟨fun x => (e.symm (b x)).val, hb.comp (fun a => (e.symm a).val), ?_, ?_⟩
  · intro x y
    have h : e.symm (b (x*y)) = e.symm (b x) * e.symm (b y) * μ x y := by
      rw [he, map_mul e.symm, map_mul e.symm, show C x y = e (μ x y) from rfl,
        e.symm_apply_apply]
    exact congrArg (fun v : rootsOfUnity r k => v.val) h
  · exact fun x => (mem_rootsOfUnity r _).mp (e.symm (b x)).property

end PL
end
end
