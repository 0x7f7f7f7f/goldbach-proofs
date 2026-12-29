import Mathlib

/- The Hasse-Davenport lifting proof below is adapted from constantterm/gln.
   Upstream revision https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
   Apache License 2.0, upstream authors. The following 14 source modules
   are joined here, with unrelated statements removed and porting changes.
   The adaptation ends after hasseDavenportLifting_holds. -/

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.JacobiSumStatements
namespace PadicSections.G

def HasseDavenportLifting : Prop :=
  ∀ (F F' R : Type) [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']
    [CommRing R] [IsDomain R] (χ : MulChar F R) (ψ : AddChar F R), ψ ≠ 1 →
    -gaussSum (MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm F (S := F')))))
        (ψ.compAddMonoidHom (Algebra.trace F F').toAddMonoidHom) =
      (-gaussSum χ ψ) ^ Module.finrank F F'

end PadicSections.G

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.PolynomialCharacter
noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [CommRing R]

def lam (χ : MulChar F R) (ψ : AddChar F R) (f : F[X]) : R :=
  ψ (-(f.nextCoeff)) * χ ((-1) ^ f.natDegree * f.coeff 0)

theorem lam_mul (χ : MulChar F R) (ψ : AddChar F R) {f g : F[X]} (hf : f.Monic) (hg : g.Monic) :
    lam χ ψ (f * g) = lam χ ψ f * lam χ ψ g := by
  unfold lam
  rw [hf.nextCoeff_mul hg, hf.natDegree_mul hg, mul_coeff_zero, neg_add, AddChar.map_add_eq_mul,
    show ((-1 : F) ^ (f.natDegree + g.natDegree) * (f.coeff 0 * g.coeff 0)) =
      ((-1) ^ f.natDegree * f.coeff 0) * ((-1) ^ g.natDegree * g.coeff 0) by ring, map_mul]
  ring

theorem lam_one (χ : MulChar F R) (ψ : AddChar F R) : lam χ ψ 1 = 1 := by
  simp [lam, nextCoeff]

theorem lam_pow (χ : MulChar F R) (ψ : AddChar F R) {f : F[X]} (hf : f.Monic) (k : ℕ) :
    lam χ ψ (f ^ k) = lam χ ψ f ^ k := by
  induction k with
  | zero => simp [lam_one]
  | succ k ih => rw [pow_succ, lam_mul χ ψ (hf.pow k) hf, ih, pow_succ]

end HasseDavenportLift
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MonicPolynomials
noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [CommRing R]

def mk (n : ℕ) (a : Fin n → F) : F[X] := X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

theorem mk_monic (n : ℕ) (a : Fin n → F) : (mk n a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

theorem natDegree_mk (n : ℕ) (a : Fin n → F) : (mk n a).natDegree = n := by
  unfold mk
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt a

theorem coeff_mk (n : ℕ) (a : Fin n → F) (i : Fin n) : (mk n a).coeff i = a i := by
  unfold mk
  rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    intro h; exact hj (Fin.ext h.symm)
  · simp

theorem mk_coeff {f : F[X]} (hf : f.Monic) : mk f.natDegree (fun i => f.coeff i) = f := by
  unfold mk
  conv_rhs => rw [hf.as_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]

theorem mk_injective (n : ℕ) : Function.Injective (mk (F := F) n) := by
  intro a b h
  funext i
  rw [← coeff_mk n a i, ← coeff_mk n b i, h]

end HasseDavenportLift
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MonicCharacterSums
noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [Fintype F] [CommRing R]

def A (χ : MulChar F R) (ψ : AddChar F R) (n : ℕ) : R := ∑ a : Fin n → F, lam χ ψ (mk n a)

theorem lam_mk_pos (χ : MulChar F R) (ψ : AddChar F R) {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) :
    lam χ ψ (mk n a) = ψ (-(a ⟨n - 1, by omega⟩)) * χ ((-1) ^ n * a ⟨0, by omega⟩) := by
  unfold lam
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_mk]; omega), natDegree_mk]
  have h1 : (mk n a).coeff (n - 1) = a ⟨n - 1, by omega⟩ := coeff_mk n a ⟨n - 1, by omega⟩
  have h2 : (mk n a).coeff 0 = a ⟨0, by omega⟩ := coeff_mk n a ⟨0, by omega⟩
  rw [h1, h2]

theorem A_zero (χ : MulChar F R) (ψ : AddChar F R) : A χ ψ 0 = 1 := by
  simp [A, mk, lam_one]

theorem A_one (χ : MulChar F R) (ψ : AddChar F R) : A χ ψ 1 = gaussSum χ ψ := by
  unfold A gaussSum
  simp_rw [lam_mk_pos χ ψ le_rfl]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) F).symm]
  rw [← Equiv.sum_comp (Equiv.neg F)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp [mul_comm]

theorem A_ge_two [IsDomain R] (χ : MulChar F R) (ψ : AddChar F R) (hψ : ψ ≠ 1) {n : ℕ}
    (hn : 2 ≤ n) : A χ ψ n = 0 := by
  obtain ⟨t0, ht0⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra h; push Not at h; exact hψ (by ext t; simpa using h t)
  let j : Fin n := ⟨n - 1, by omega⟩
  have hshift : ∀ a : Fin n → F, lam χ ψ (mk n (a + Pi.single j (-t0))) =
      ψ t0 * lam χ ψ (mk n a) := by
    intro a
    rw [lam_mk_pos χ ψ (by omega), lam_mk_pos χ ψ (by omega)]
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ j := by
      intro h; have := congrArg Fin.val h; simp [j] at this; omega
    simp only [Pi.add_apply, Pi.single_eq_of_ne h0, add_zero]
    rw [show ((⟨n - 1, by omega⟩ : Fin n)) = j from rfl, Pi.single_eq_same, neg_add, neg_neg,
      AddChar.map_add_eq_mul]
    ring
  have hS : A χ ψ n = ψ t0 * A χ ψ n := by
    unfold A
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single j (-t0)))]
    exact Finset.sum_congr rfl (fun a _ => hshift a)
  have : (1 - ψ t0) * A χ ψ n = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm ht0))

end HasseDavenportLift
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MonicIrreducibleProducts
noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset UniqueFactorizationMonoid

variable {F R : Type} [Field F] [CommRing R]

abbrev MonicIrreducible (F : Type) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

def Phi (D : MonicIrreducible F →₀ ℕ) : F[X] := D.prod fun x k => x.1 ^ k

theorem Phi_eq (D : MonicIrreducible F →₀ ℕ) : Phi D = ((Finsupp.toMultiset D).map Subtype.val).prod := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Phi,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem Phi_monic (D : MonicIrreducible F →₀ ℕ) : (Phi D).Monic :=
  monic_prod_of_monic _ _ (fun x _ => x.2.1.pow _)

theorem natDegree_Phi (D : MonicIrreducible F →₀ ℕ) :
    (Phi D).natDegree = D.sum (fun x e => e * x.1.natDegree) := by
  unfold Phi Finsupp.prod Finsupp.sum
  rw [natDegree_prod_of_monic _ _ (fun x _ => x.2.1.pow _)]
  exact Finset.sum_congr rfl (fun x _ => x.2.1.natDegree_pow _)

theorem lam_prod {ι : Type} (χ : MulChar F R) (ψ : AddChar F R) (s : Finset ι) (f : ι → F[X])
    (hf : ∀ i ∈ s, (f i).Monic) : lam χ ψ (∏ i ∈ s, f i) = ∏ i ∈ s, lam χ ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lam_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      lam_mul χ ψ (hf a (mem_insert_self a s)) (monic_prod_of_monic _ _
        (fun i hi => hf i (mem_insert_of_mem hi))),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

theorem lam_Phi (χ : MulChar F R) (ψ : AddChar F R) (D : MonicIrreducible F →₀ ℕ) :
    lam χ ψ (Phi D) = D.prod fun x e => lam χ ψ x.1 ^ e := by
  unfold Phi Finsupp.prod
  rw [lam_prod χ ψ _ _ (fun x _ => x.2.1.pow _)]
  exact Finset.prod_congr rfl (fun x _ => lam_pow χ ψ x.2.1 _)

theorem Phi_injective : Function.Injective (Phi (F := F)) := by
  classical
  intro D E h
  rw [Phi_eq, Phi_eq] at h
  have key : ∀ G : MonicIrreducible F →₀ ℕ, normalizedFactors (((Finsupp.toMultiset G).map Subtype.val).prod)
      = (Finsupp.toMultiset G).map Subtype.val := by
    intro G
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq]
    · conv_rhs => rw [← Multiset.map_id ((Finsupp.toMultiset G).map Subtype.val)]
      refine Multiset.map_congr rfl (fun p hp => ?_)
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
      exact x.2.1.normalize_eq_self
    · intro p hp
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
      exact x.2.2
  have h2 := congrArg normalizedFactors h
  rw [key, key] at h2
  have h3 := congrArg Multiset.toFinsupp (Multiset.map_injective Subtype.val_injective h2)
  simpa [Finsupp.toMultiset_toFinsupp] using h3

theorem Phi_surjective {f : F[X]} (hf : f.Monic) : ∃ D : MonicIrreducible F →₀ ℕ, Phi D = f := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  let M := normalizedFactors f
  have hM : ∀ p ∈ M, p.Monic ∧ Irreducible p := fun p hp => by
    have := (Polynomial.mem_normalizedFactors_iff hf0).mp hp
    exact ⟨this.2.1, this.1⟩
  let M' : Multiset (MonicIrreducible F) := M.attach.map (fun p => ⟨p.1, hM p.1 p.2⟩)
  refine ⟨Multiset.toFinsupp M', ?_⟩
  rw [Phi_eq, Multiset.toFinsupp_toMultiset]
  have hmap : M'.map Subtype.val = M := by
    simp only [M', Multiset.map_map, Function.comp_def]
    exact Multiset.attach_map_val M
  rw [hmap]
  have hMm : (M.map id).prod.Monic := monic_multiset_prod_of_monic M id (fun p hp => (hM p hp).1)
  rw [Multiset.map_id] at hMm
  exact eq_of_monic_of_associated hMm hf (UniqueFactorizationMonoid.prod_normalizedFactors hf0)

end HasseDavenportLift
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonStatement
noncomputable section

namespace PadicSections
namespace G
namespace EffectiveDivisorNewtonIdentity

def effSum {R : Type} [CommRing R] {X : Type} (d : X → ℕ) (c : X → R) (n : ℕ) : R :=
  ∑ᶠ D ∈ {D : X →₀ ℕ | (D.sum fun x e => e * d x) = n}, D.prod fun x e => c x ^ e

def powSum {R : Type} [CommRing R] {X : Type} (d : X → ℕ) (c : X → R) (m : ℕ) : R :=
  ∑ᶠ x ∈ {x : X | d x ∣ m}, (d x : R) * c x ^ (m / d x)

def EulerProductNewtonIdentity : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) (d : X → ℕ) (c : X → R), (∀ x, 1 ≤ d x) →
    (∀ n : ℕ, {x : X | d x = n}.Finite) →
    effSum d c 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
      (n : R) * effSum d c n = ∑ m ∈ Finset.Icc 1 n, powSum d c m * effSum d c (n - m)

end EffectiveDivisorNewtonIdentity
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.IrreduciblesFinite
noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [Fintype F] [CommRing R]

theorem mk_coeff_of {n : ℕ} {f : F[X]} (hf : f.Monic) (hn : f.natDegree = n) :
    mk n (fun i => f.coeff i) = f := by
  subst hn; exact mk_coeff hf

theorem effSum_eq (χ : MulChar F R) (ψ : AddChar F R) (n : ℕ) :
    EffectiveDivisorNewtonIdentity.effSum (fun x : MonicIrreducible F => x.1.natDegree) (fun x => lam χ ψ x.1) n = A χ ψ n := by
  unfold EffectiveDivisorNewtonIdentity.effSum A
  trans ∑ᶠ a ∈ (Set.univ : Set (Fin n → F)), lam χ ψ (mk n a)
  swap
  · rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  refine finsum_mem_eq_of_bijOn (fun (D : MonicIrreducible F →₀ ℕ) (i : Fin n) => (Phi D).coeff i) ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩ ?_
  · intro D hD E hE h
    simp only [Set.mem_ofPred_eq] at hD hE
    apply Phi_injective
    rw [← mk_coeff_of (Phi_monic D) ((natDegree_Phi D).trans hD),
      ← mk_coeff_of (Phi_monic E) ((natDegree_Phi E).trans hE)]
    exact congrArg (mk n) h
  · intro a _
    obtain ⟨D, hD⟩ := Phi_surjective (mk_monic n a)
    refine ⟨D, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [← natDegree_Phi, hD, natDegree_mk]
    · funext i; simp only [hD, coeff_mk]
  · intro D hD
    simp only [Set.mem_ofPred_eq] at hD
    rw [← lam_Phi, mk_coeff_of (Phi_monic D) ((natDegree_Phi D).trans hD)]

theorem MI_one_le_natDegree (x : MonicIrreducible F) : 1 ≤ x.1.natDegree :=
  Irreducible.natDegree_pos x.2.2

theorem MI_finite_setOf_natDegree_eq (n : ℕ) : {x : MonicIrreducible F | x.1.natDegree = n}.Finite := by
  refine (Set.finite_range (mk (F := F) n)).preimage Subtype.val_injective.injOn |>.subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  exact ⟨_, mk_coeff_of x.2.1 hx⟩

end HasseDavenportLift
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MinimalPolynomialFibres
noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset IntermediateField
open scoped Classical

variable {F F' : Type} [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']

theorem finiteDimensional_finite_field_extension : FiniteDimensional F F' := Module.Finite.of_finite

theorem isIntegral_finite_field_extension (x : F') : IsIntegral F x :=
  haveI := finiteDimensional_finite_field_extension (F := F) (F' := F'); IsIntegral.of_finite F x

def minpolyMonicIrreducible (x : F') : MonicIrreducible F :=
  ⟨minpoly F x, minpoly.monic (isIntegral_finite_field_extension x), minpoly.irreducible (isIntegral_finite_field_extension x)⟩

theorem splits_of_dvd (P : MonicIrreducible F) (hd : P.1.natDegree ∣ Module.finrank F F') :
    Splits (P.1.map (algebraMap F F')) := by
  have h1 := (Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X P.2.2
    (n := Module.finrank F F')).mp hd
  have hc : Nat.card F ^ Module.finrank F F' = Fintype.card F' := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := F')]
  rw [hc] at h1
  refine (FiniteField.isSplittingField_sub F' F).splits.of_dvd ?_ (Polynomial.map_dvd _ h1)
  exact Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card)

theorem minpoly_eq_of_root (P : MonicIrreducible F) {x : F'} (hx : aeval x P.1 = 0) : minpoly F x = P.1 :=
  (minpoly.eq_of_irreducible_of_monic P.2.2 hx P.2.1).symm

theorem fiber_card (P : MonicIrreducible F) (hd : P.1.natDegree ∣ Module.finrank F F') :
    (univ.filter (fun x : F' => minpolyMonicIrreducible x = P)).card = P.1.natDegree := by
  classical
  have hsep : P.1.Separable := PerfectField.separable_of_irreducible P.2.2
  have h := card_rootSet_eq_natDegree (K := F') hsep (splits_of_dvd P hd)
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe] at h
  rw [← h]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, Multiset.mem_toFinset]
  rw [mem_aroots]
  constructor
  · intro hx
    rw [← hx]
    exact ⟨(minpolyMonicIrreducible x).2.1.ne_zero, minpoly.aeval F x⟩
  · rintro ⟨_, hx⟩
    exact Subtype.ext (minpoly_eq_of_root P hx)

theorem image_eq : ((univ.image (minpolyMonicIrreducible (F := F) (F' := F')) : Finset (MonicIrreducible F)) : Set (MonicIrreducible F)) =
    {P : MonicIrreducible F | P.1.natDegree ∣ Module.finrank F F'} := by
  classical
  ext P
  simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    exact minpoly.degree_dvd (isIntegral_finite_field_extension x)
  · intro hd
    have hs := splits_of_dvd P hd
    have hdeg : degree (P.1.map (algebraMap F F')) ≠ 0 := by
      rw [degree_map]; exact (Irreducible.degree_pos P.2.2).ne'
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hdeg
    rw [eval_map_algebraMap] at hx
    exact ⟨x, Subtype.ext (minpoly_eq_of_root P hx)⟩

end HasseDavenportLift
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.LiftedGaussSum
noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset IntermediateField
open scoped Classical

variable {F F' R : Type} [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']
  [CommRing R]

theorem value_eq (χ : MulChar F R) (ψ : AddChar F R) (x : F') :
    lam χ ψ (minpoly F x) ^ (Module.finrank F F' / (minpoly F x).natDegree) =
      ψ (Algebra.trace F F' x) * χ (Algebra.norm F x) := by
  have := finiteDimensional_finite_field_extension (F := F) (F' := F')
  have hx := isIntegral_finite_field_extension (F := F) x
  set k := Module.finrank F⟮x⟯ F' with hk
  have hm : Module.finrank F F' = (minpoly F x).natDegree * k := by
    rw [← adjoin.finrank hx, Module.finrank_mul_finrank]
  have hd : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx
  rw [hm, Nat.mul_div_cancel_left _ hd]
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, Algebra.norm_eq_norm_adjoin F x]
  have hn : Algebra.norm F (AdjoinSimple.gen F x) =
      (-1) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hx)
    rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim] at this
    exact this
  rw [hn, ← hk]
  unfold lam
  rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← map_pow]

theorem lift_gauss (χ : MulChar F R) (ψ : AddChar F R) :
    gaussSum (MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm F (S := F')))))
        (ψ.compAddMonoidHom (Algebra.trace F F').toAddMonoidHom) =
      ∑ x : F', ψ (Algebra.trace F F' x) * χ (Algebra.norm F x) := by
  have := finiteDimensional_finite_field_extension (F := F) (F' := F')
  unfold gaussSum
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [AddChar.compAddMonoidHom_apply, mul_comm]
  congr 1
  by_cases h0 : x = 0
  · subst h0
    rw [MulChar.map_nonunit _ not_isUnit_zero, Algebra.norm_zero, MulChar.map_zero]
  · have := MulChar.ofUnitHom_coe (χ.toUnitHom.comp (Units.map (Algebra.norm F (S := F'))))
      (Units.mk0 x h0)
    rw [Units.val_mk0] at this
    rw [this, MonoidHom.comp_apply, MulChar.coe_toUnitHom, Units.coe_map, Units.val_mk0]

end HasseDavenportLift
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.PowerSumIdentity
noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset IntermediateField
open scoped Classical

variable {F F' R : Type} [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']
  [CommRing R]

theorem powSum_eq (χ : MulChar F R) (ψ : AddChar F R) :
    EffectiveDivisorNewtonIdentity.powSum (fun P : MonicIrreducible F => P.1.natDegree) (fun P => lam χ ψ P.1) (Module.finrank F F') =
      ∑ x : F', ψ (Algebra.trace F F' x) * χ (Algebra.norm F x) := by
  unfold EffectiveDivisorNewtonIdentity.powSum
  rw [← image_eq (F' := F'), finsum_mem_coe_finset]
  rw [← Finset.sum_fiberwise_of_maps_to (g := minpolyMonicIrreducible (F := F) (F' := F')) (t := univ.image minpolyMonicIrreducible)
    (fun x _ => mem_image_of_mem _ (mem_univ x))]
  refine sum_congr rfl (fun P hP => ?_)
  have hd : P.1.natDegree ∣ Module.finrank F F' := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hP
    exact minpoly.degree_dvd (isIntegral_finite_field_extension x)
  have hv : ∀ x ∈ univ.filter (fun x : F' => minpolyMonicIrreducible x = P),
      ψ (Algebra.trace F F' x) * χ (Algebra.norm F x) =
        lam χ ψ P.1 ^ (Module.finrank F F' / P.1.natDegree) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [← value_eq]
    have : minpoly F x = P.1 := congrArg Subtype.val hx
    rw [this]
  rw [sum_congr rfl hv, sum_const, fiber_card P hd, nsmul_eq_mul]

end HasseDavenportLift
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.FiniteDegree
noncomputable section

namespace PadicSections
namespace G
namespace EffectiveDivisorDegree

variable {X : Type} (d : X → ℕ)

def deg (D : X →₀ ℕ) : ℕ := D.sum fun x e => e * d x

lemma deg_add (D E : X →₀ ℕ) : deg d (D + E) = deg d D + deg d E := by
  unfold deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma deg_single (x : X) (j : ℕ) : deg d (Finsupp.single x j) = j * d x := by
  unfold deg
  exact Finsupp.sum_single_index (zero_mul _)

lemma le_deg (D : X →₀ ℕ) (x : X) : D x * d x ≤ deg d D := by
  classical
  unfold deg Finsupp.sum
  by_cases hx : x ∈ D.support
  · exact Finset.single_le_sum (f := fun y => D y * d y) (fun _ _ => Nat.zero_le _) hx
  · have : D x = 0 := by simpa using hx
    rw [this, zero_mul]; exact Nat.zero_le _

lemma finite_le (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ) :
    {x : X | d x ≤ n}.Finite := by
  have : {x : X | d x ≤ n} = ⋃ k ∈ Set.Iic n, {x : X | d x = k} := by
    ext x; simp
  rw [this]
  exact (Set.finite_Iic n).biUnion fun k _ => hfin k

lemma finite_setOf_finsupp_deg_eq (hd : ∀ x, 1 ≤ d x) (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ) :
    {D : X →₀ ℕ | deg d D = n}.Finite := by
  classical
  let Y := (finite_le d hfin n).toFinset
  let M : X →₀ ℕ := ∑ x ∈ Y, Finsupp.single x n
  apply (Set.finite_Icc (0 : X →₀ ℕ) M).subset
  intro D hD
  simp only [Set.mem_ofPred_eq] at hD
  rw [Set.mem_Icc]
  refine ⟨zero_le, Finsupp.le_def.mpr fun x => ?_⟩
  have h1 := le_deg d D x
  rw [hD] at h1
  by_cases h0 : D x = 0
  · rw [h0]; exact Nat.zero_le _
  · have hxY : x ∈ Y := by
      rw [Set.Finite.mem_toFinset]
      show d x ≤ n
      exact le_trans (Nat.le_mul_of_pos_left (d x) (Nat.pos_of_ne_zero h0)) h1
    have hDn : D x ≤ n := le_trans (Nat.le_mul_of_pos_right (D x) (hd x)) h1
    have hM : M x = n := by
      simp only [M, Finsupp.finsetSum_apply, Finsupp.single_apply]
      simp [Finset.sum_ite_eq', hxY]
    rw [hM]; exact hDn

end EffectiveDivisorDegree
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.Shift
noncomputable section

namespace PadicSections
namespace G
namespace EffectiveDivisorWeight

open EffectiveDivisorDegree

variable {R : Type} [CommRing R] {X : Type} (d : X → ℕ) (c : X → R)

def cp (D : X →₀ ℕ) : R := D.prod fun x e => c x ^ e

lemma divisorProduct_add (D E : X →₀ ℕ) : cp c (D + E) = cp c D * cp c E :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma divisorProduct_single (x : X) (j : ℕ) : cp c (Finsupp.single x j) = c x ^ j :=
  Finsupp.prod_single_index (pow_zero _)

def S (hd : ∀ x, 1 ≤ d x) (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ) :
    Finset (X →₀ ℕ) := (finite_setOf_finsupp_deg_eq d hd hfin n).toFinset

lemma mem_S (hd : ∀ x, 1 ≤ d x) (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ)
    (D : X →₀ ℕ) : D ∈ S d hd hfin n ↔ deg d D = n := by
  unfold S; rw [Set.Finite.mem_toFinset]; rfl

lemma shift (hd : ∀ x, 1 ≤ d x) (hfin : ∀ n : ℕ, {x : X | d x = n}.Finite) (n : ℕ)
    (x : X) (j : ℕ) (hj : j * d x ≤ n) :
    ∑ D ∈ (S d hd hfin n).filter (fun D => j ≤ D x), cp c D
      = c x ^ j * ∑ D ∈ S d hd hfin (n - j * d x), cp c D := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun D => D - Finsupp.single x j) (fun D => D + Finsupp.single x j)
    ?_ ?_ ?_ ?_ ?_
  · intro D hD
    rw [Finset.mem_filter, mem_S] at hD
    rw [mem_S]
    have hs : Finsupp.single x j ≤ D := Finsupp.single_le_iff.mpr hD.2
    have := deg_add d (D - Finsupp.single x j) (Finsupp.single x j)
    rw [tsub_add_cancel_of_le hs, deg_single, hD.1] at this
    omega
  · intro D hD
    rw [mem_S] at hD
    rw [Finset.mem_filter, mem_S, deg_add, deg_single, hD]
    refine ⟨by omega, ?_⟩
    simp
  · intro D hD
    rw [Finset.mem_filter] at hD
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hD.2)
  · intro D _
    exact add_tsub_cancel_right D _
  · intro D hD
    rw [Finset.mem_filter] at hD
    have hs : Finsupp.single x j ≤ D := Finsupp.single_le_iff.mpr hD.2
    conv_lhs => rw [← tsub_add_cancel_of_le hs]
    rw [divisorProduct_add, divisorProduct_single, mul_comm]

end EffectiveDivisorWeight
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonIdentity
noncomputable section

namespace PadicSections
namespace G

open EffectiveDivisorDegree EffectiveDivisorWeight

private lemma sum_Icc_ite_dvd_eq_sum_mul {R : Type} [CommRing R] (k n : ℕ) (hk : 0 < k) (G : ℕ → R) :
    ∑ m ∈ Finset.Icc 1 n, (if k ∣ m then G m else 0)
      = ∑ j ∈ Finset.Icc 1 n, (if j * k ≤ n then G (j * k) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun j => j * k) (fun m => m / k) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨Nat.mul_pos hj.1.1 hk, hj.2⟩, dvd_mul_left k j⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd h1 h3) hk, le_trans (Nat.div_le_self m k) h2⟩, ?_⟩
    rw [Nat.div_mul_cancel h3]; exact h2
  · intro j _
    exact Nat.mul_div_cancel j hk
  · intro m hm
    simp only [Finset.mem_filter] at hm
    exact Nat.div_mul_cancel hm.2
  · intro j _
    rfl

namespace EffectiveDivisorNewtonIdentity

theorem newton_holds : EulerProductNewtonIdentity := by
  intro R _ X d c hd hfin
  classical
  have hA : ∀ n, effSum d c n = ∑ D ∈ S d hd hfin n, cp c D := fun n =>
    finsum_mem_eq_finite_toFinset_sum (fun D : X →₀ ℕ => D.prod fun x e => c x ^ e)
      (finite_setOf_finsupp_deg_eq d hd hfin n)
  have hdeg0 : ∀ n (D : X →₀ ℕ), D ∈ S d hd hfin n → ∀ x, D x * d x ≤ n := by
    intro n D hD x
    have := le_deg d D x
    rw [(mem_S d hd hfin n D).mp hD] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [hA, Finset.sum_eq_single (0 : X →₀ ℕ)]
    · exact Finsupp.prod_zero_index
    · intro D hD hne
      exfalso; apply hne
      ext x
      rw [Finsupp.zero_apply]
      have h1 := hdeg0 0 D hD x
      have h2 := hd x
      rcases mul_eq_zero.mp (Nat.le_zero.mp h1) with h | h
      · exact h
      · omega
    · intro h0; exfalso; apply h0
      rw [mem_S]; unfold deg; exact Finsupp.sum_zero_index
  · intro n hn
    set Y := (finite_le d hfin n).toFinset with hYdef
    have memY : ∀ x, x ∈ Y ↔ d x ≤ n := fun x => by rw [hYdef, Set.Finite.mem_toFinset]; rfl
    have hsupp : ∀ D ∈ S d hd hfin n, D.support ⊆ Y := by
      intro D hD x hx
      rw [memY]
      have hx' : D x ≠ 0 := Finsupp.mem_support_iff.mp hx
      exact le_trans (Nat.le_mul_of_pos_left (d x) (Nat.pos_of_ne_zero hx')) (hdeg0 n D hD x)
    have hnD : ∀ D ∈ S d hd hfin n,
        (n : R) = ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n, (if j ≤ D x then (d x : R) else 0) := by
      intro D hD
      have e1 : n = ∑ x ∈ Y, D x * d x := by
        have := (mem_S d hd hfin n D).mp hD
        unfold deg at this
        rw [Finsupp.sum_of_support_subset D (hsupp D hD) (fun x e => e * d x)
          (fun _ _ => zero_mul _)] at this
        exact this.symm
      have e2 : (n : R) = ((∑ x ∈ Y, D x * d x : ℕ) : R) := congrArg _ e1
      rw [e2, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      have hDx : D x ≤ n := le_trans (Nat.le_mul_of_pos_right (D x) (hd x)) (hdeg0 n D hD x)
      have : (Finset.Icc 1 n).filter (fun j => j ≤ D x) = Finset.Icc 1 (D x) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [this, Nat.card_Icc, Nat.add_sub_cancel]
    have hL : (n : R) * ∑ D ∈ S d hd hfin n, cp c D
        = ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n, (if j * d x ≤ n then
            (d x : R) * (c x ^ j * ∑ D ∈ S d hd hfin (n - j * d x), cp c D) else 0) := by
      calc (n : R) * ∑ D ∈ S d hd hfin n, cp c D
          = ∑ D ∈ S d hd hfin n, ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n,
              (if j ≤ D x then (d x : R) * cp c D else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D hD => ?_
            rw [hnD D hD, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [ite_mul, zero_mul]
        _ = ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n, ∑ D ∈ S d hd hfin n,
              (if j ≤ D x then (d x : R) * cp c D else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            split_ifs with hj
            · rw [shift d c hd hfin n x j hj]
            · rw [Finset.sum_eq_zero, mul_zero]
              intro D hD
              exfalso; apply hj
              rw [Finset.mem_filter] at hD
              exact le_trans (Nat.mul_le_mul_right _ hD.2) (hdeg0 n D hD.1 x)
    have hP : ∀ m, 1 ≤ m → m ≤ n →
        powSum d c m = ∑ x ∈ Y.filter (fun x => d x ∣ m), (d x : R) * c x ^ (m / d x) := by
      intro m hm hmn
      unfold powSum
      have hset : {x : X | d x ∣ m} = ↑(Y.filter (fun x => d x ∣ m)) := by
        ext x
        rw [Finset.mem_coe, Finset.mem_filter, memY]
        exact ⟨fun h => ⟨le_trans (Nat.le_of_dvd hm h) hmn, h⟩, fun h => h.2⟩
      rw [hset, finsum_mem_coe_finset]
    have hR : ∑ m ∈ Finset.Icc 1 n, powSum d c m * ∑ D ∈ S d hd hfin (n - m), cp c D
        = ∑ x ∈ Y, ∑ j ∈ Finset.Icc 1 n, (if j * d x ≤ n then
            (d x : R) * (c x ^ j * ∑ D ∈ S d hd hfin (n - j * d x), cp c D) else 0) := by
      calc _ = ∑ m ∈ Finset.Icc 1 n, ∑ x ∈ Y, (if d x ∣ m then
              (d x : R) * (c x ^ (m / d x) * ∑ D ∈ S d hd hfin (n - m), cp c D) else 0) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_Icc] at hm
            rw [hP m hm.1 hm.2, Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
        _ = ∑ x ∈ Y, ∑ m ∈ Finset.Icc 1 n, (if d x ∣ m then
              (d x : R) * (c x ^ (m / d x) * ∑ D ∈ S d hd hfin (n - m), cp c D) else 0) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            refine (sum_Icc_ite_dvd_eq_sum_mul (d x) n (hd x) (fun m => (d x : R) *
              (c x ^ (m / d x) * ∑ D ∈ S d hd hfin (n - m), cp c D))).trans ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Nat.mul_div_cancel j (hd x)]
    simp only [hA]
    rw [hL, hR]

end EffectiveDivisorNewtonIdentity
end G
end PadicSections

end

-- AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.HasseDavenportLifting
noncomputable section

namespace PadicSections
namespace G

open Finset HasseDavenportLift

theorem hasseDavenportLifting_holds : PadicSections.G.HasseDavenportLifting := by
  intro F F' R _ _ _ _ _ _ _ χ ψ hψ
  obtain ⟨_, hrec⟩ := EffectiveDivisorNewtonIdentity.newton_holds R (MonicIrreducible F) (fun P => P.1.natDegree) (fun P => lam χ ψ P.1)
    MI_one_le_natDegree MI_finite_setOf_natDegree_eq
  simp_rw [effSum_eq] at hrec
  set s := EffectiveDivisorNewtonIdentity.powSum (fun P : MonicIrreducible F => P.1.natDegree) (fun P => lam χ ψ P.1) with hs
  have key : ∀ n : ℕ, -s (n + 1) = (-gaussSum χ ψ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h1 := hrec 1 le_rfl
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, A_zero, A_one] at h1
      simp only [Nat.cast_one, one_mul, mul_one] at h1
      rw [zero_add, pow_one, ← h1]
    | succ n ih =>
      have h2 := hrec (n + 2) (by omega)
      rw [A_ge_two χ ψ hψ (by omega : 2 ≤ n + 2), mul_zero,
        Finset.sum_eq_add (n + 2) (n + 1) (by omega)] at h2
      · rw [Nat.sub_self, A_zero, show n + 2 - (n + 1) = 1 by omega, A_one] at h2
        rw [pow_succ, ← ih]
        linear_combination h2
      · intro m hm hne
        rw [Finset.mem_Icc] at hm
        rw [A_ge_two χ ψ hψ (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
  have : FiniteDimensional F F' := finiteDimensional_finite_field_extension
  have hm : 0 < Module.finrank F F' := Module.finrank_pos
  rw [lift_gauss, ← powSum_eq]
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank F F' = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hk]
  exact key k

end G
end PadicSections

end

namespace KT

open scoped Classical

abbrev HasseDavenportLifting := PadicSections.G.HasseDavenportLifting

noncomputable def normLift {k : Type} (E : Type) [Field k] [Field E] [Algebra k E]
    (χ : MulChar k ℂ) : MulChar E ℂ :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm k (S := E))))

theorem normLift_apply {k E : Type} [Field k] [Field E] [Fintype E] [Algebra k E]
    (χ : MulChar k ℂ) (x : E) : normLift E χ x = χ (Algebra.norm k x) := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, Algebra.norm_zero, MulChar.map_zero]
  · let u := Units.mk0 x hx
    change MulChar.ofUnitHom _ (u : E) = _
    rw [MulChar.ofUnitHom_coe]
    rfl

theorem normLift_one (k E : Type) [Field k] [Field E] [Fintype E] [Algebra k E] :
    normLift E (1 : MulChar k ℂ) = 1 := by
  apply MulChar.ext
  intro u
  rw [normLift_apply, MulChar.one_apply_coe, MulChar.one_apply (u.isUnit.map _)]

theorem normLift_mul {k : Type} (E : Type) [Field k] [Field E] [Fintype E] [Algebra k E]
    (χ ψ : MulChar k ℂ) : normLift E (χ * ψ) = normLift E χ * normLift E ψ := by
  apply MulChar.ext'
  intro x
  simp only [normLift_apply, MulChar.mul_apply]

theorem normLift_ne_one {k : Type} (E : Type) [Field k] [Field E] [Fintype E] [Algebra k E]
    {χ : MulChar k ℂ} (h : χ ≠ 1) : normLift E χ ≠ 1 := by
  intro he
  apply h
  apply MulChar.ext'
  intro x
  obtain ⟨y, rfl⟩ := FiniteField.norm_surjective k E x
  rw [← normLift_apply, ← normLift_apply, he, normLift_one]

theorem normJacobi_nontriv (hd : HasseDavenportLifting) {k : Type} (E : Type)
    [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (χ ψ : MulChar k ℂ) (h : χ * ψ ≠ 1) :
    -jacobiSum (normLift E χ) (normLift E ψ) =
      (-jacobiSum χ ψ)^Module.finrank k E := by
  let φ := AddChar.FiniteField.primitiveChar_to_Complex k
  have hp : φ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k
  have hφ : φ ≠ 1 := by
    simpa only [AddChar.mulShift_one] using hp (a := 1) one_ne_zero
  let Φ := φ.compAddMonoidHom (Algebra.trace k E).toAddMonoidHom
  have hl (σ : MulChar k ℂ) :
      -gaussSum (normLift E σ) Φ = (-gaussSum σ φ)^Module.finrank k E :=
    hd k E ℂ σ φ hφ
  have hE := normLift_ne_one E h
  rw [normLift_mul] at hE
  have hc : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn := gaussSum_ne_zero_of_nontrivial hc h hp
  apply mul_left_cancel₀ (pow_ne_zero (Module.finrank k E) (neg_ne_zero.mpr hn))
  rw [← mul_pow, neg_mul_neg, jacobiSum_mul_nontrivial h, ← neg_mul_neg (gaussSum χ φ),
      mul_pow, ← hl, ← hl, ← hl, normLift_mul, neg_mul_neg, neg_mul_neg,
      jacobiSum_mul_nontrivial hE]

theorem jacobiLift (hd : HasseDavenportLifting) (k E : Type) [Field k] [Fintype k] [DecidableEq k] [Field E] [Fintype E] [Algebra k E]
    (χ ψ : MulChar k ℂ) :
    let N := Algebra.norm k (S := E)
    let q : ℂ := Fintype.card k
    let d := Module.finrank k E
    (∑ x : E, χ (N x) * ψ (N (1-x))) =
      (q^d - 2) * (if χ = 1 ∧ ψ = 1 then 1 else 0) -
      ((q-2) * (if χ = 1 ∧ ψ = 1 then 1 else 0) - ∑ x : k, χ x * ψ (1-x))^d := by
  dsimp only
  have he : (∑ x : E, χ (Algebra.norm k x) * ψ (Algebra.norm k (1-x))) =
      jacobiSum (normLift E χ) (normLift E ψ) := by
    simp only [jacobiSum, normLift_apply]
  rw [he, ← jacobiSum]
  by_cases h : χ = 1 ∧ ψ = 1
  · rw [ite_eq_left h, h.1, h.2, normLift_one, jacobiSum_one_one, jacobiSum_one_one,
        Module.card_eq_pow_finrank (K := k) (V := E), Nat.cast_pow, mul_one, mul_one,
        sub_self, zero_pow Module.finrank_pos.ne', sub_zero]
  rw [ite_eq_right h, mul_zero, mul_zero, zero_sub, zero_sub]
  by_cases hc : χ * ψ = 1
  · have hx : χ ≠ 1 := fun heq => h ⟨heq, by simpa only [heq, one_mul] using hc⟩
    have hl : normLift E χ * normLift E ψ = 1 := by
      rw [← normLift_mul, hc, normLift_one]
    rw [← inv_eq_of_mul_eq_one_right hl, jacobiSum_nontrivial_inv (normLift_ne_one E hx),
        ← inv_eq_of_mul_eq_one_right hc, jacobiSum_nontrivial_inv hx, neg_neg, normLift_apply,
        ← map_pow]
    have hh := Algebra.norm_algebraMap (S := E) (-1 : k)
    rw [map_neg, map_one] at hh
    rw [hh]
  · rw [← normJacobi_nontriv hd E χ ψ hc, neg_neg]

end KT

namespace KT

theorem roots (k Ω : Type) [Field k] [Fintype k] [DecidableEq k] [Field Ω]
    [Algebra k Ω] (z : Ω) (hz : z ≠ 0) :
    (∀ b : kˣ, (algebraMap k Ω (b:k) * z)^(Fintype.card k - 1) =
       z^(Fintype.card k - 1)) ∧
    Function.Injective (fun b : kˣ => algebraMap k Ω (b:k) * z) ∧
    ∀ y : Ω, y^(Fintype.card k - 1) = z^(Fintype.card k - 1) →
      ∃ b : kˣ, algebraMap k Ω (b:k) * z = y := by
  classical
  let r := Fintype.card k - 1
  have hr : 0 < r := Nat.sub_pos_of_lt Fintype.one_lt_card
  let f := fun b : kˣ => algebraMap k Ω (b:k) * z
  have hp (b : kˣ) : (f b)^r = z^r := by
    dsimp [f, r]
    rw [mul_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ b.ne_zero, map_one, one_mul]
  have hi : Function.Injective f := by
    intro a b hab
    exact Units.ext ((algebraMap k Ω).injective (mul_right_cancel₀ hz hab))
  refine ⟨hp, hi, ?_⟩
  let S := Polynomial.nthRoots r (z^r)
  have he : Finset.univ.image f = S.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hr).mpr (hp b))
    · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_units]
      exact S.toFinset_card_le.trans (Polynomial.card_nthRoots r (z^r))
  intro y hy
  have hm : y ∈ Finset.univ.image f := by
    rw [he, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots hr).mpr hy
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm
  exact ⟨b, hb⟩

theorem frob (k E Ω : Type) [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] [Field Ω] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    (x : E) (z : Ω) (hz : z^(Fintype.card k - 1) = algebraMap E Ω x) (b : kˣ) :
    algebraMap k Ω (Algebra.norm k x * (b:k)) * z =
      (algebraMap k Ω (b:k) * z) ^ Fintype.card E := by
  have hd : Fintype.card k - 1 ∣ Fintype.card E - 1 := by
    have hh := Subgroup.card_dvd_of_injective
      (Units.map (algebraMap k E).toMonoidHom)
      (Units.map_injective (algebraMap k E).injective)
    simpa only [Nat.card_units, Nat.card_eq_fintype_card] using hh
  have hn : algebraMap k Ω (Algebra.norm k x) = z ^ (Fintype.card E - 1) := by
    rw [IsScalarTower.algebraMap_apply k E Ω, FiniteField.algebraMap_norm_eq_pow,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, map_pow, ← hz, ← pow_mul,
      Nat.mul_div_cancel' hd]
  have hb : (algebraMap k Ω (b:k)) ^ Fintype.card E = algebraMap k Ω (b:k) := by
    rw [IsScalarTower.algebraMap_apply k E Ω, ← map_pow, FiniteField.pow_card]
  rw [map_mul, hn, mul_pow, hb, mul_comm (z ^ _), mul_assoc, ← pow_succ,
    Nat.sub_add_cancel Fintype.card_pos]

theorem torsor (k E : Type) [Field k] [Fintype k] [DecidableEq k] [Field E]
    [Fintype E] [Algebra k E] :
    let A := kˣ × kˣ
    let N := Algebra.norm k (S := E)
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra E Ω]
        [IsScalarTower k E Ω] (x : E), x ≠ 0 → x ≠ 1 →
        let r := Fintype.card k - 1
        let F := { z : Ω × Ω // z.1^r = algebraMap E Ω x ∧
          z.2^r = algebraMap E Ω (1-x) }
        ∃ (a : A) (e : A ≃ F),
          (a.1 : k) = N x ∧ (a.2 : k) = N (1-x) ∧
          (∀ b : A, (e b).val =
            (algebraMap k Ω (b.1 : k) * (e 1).val.1,
             algebraMap k Ω (b.2 : k) * (e 1).val.2)) ∧
          ∀ b : A, (e (a*b)).val =
            ((e b).val.1 ^ Fintype.card E, (e b).val.2 ^ Fintype.card E) := by
  intro A N Ω _ _ _ _ _ x hx hx1 r F
  have hy : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hr : 0 < r := Nat.sub_pos_of_lt Fintype.one_lt_card
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω x) hr
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω (1-x)) hr
  have hz0 : z ≠ 0 := by
    intro e
    rw [e, zero_pow hr.ne'] at hz
    exact ((map_ne_zero_iff (algebraMap E Ω) (algebraMap E Ω).injective).mpr hx) hz.symm
  have hw0 : w ≠ 0 := by
    intro e
    rw [e, zero_pow hr.ne'] at hw
    exact ((map_ne_zero_iff (algebraMap E Ω) (algebraMap E Ω).injective).mpr hy) hw.symm
  obtain ⟨zp, zi, zs⟩ := roots k Ω z hz0
  obtain ⟨wp, wi, ws⟩ := roots k Ω w hw0
  let f : A → F := fun b =>
    ⟨(algebraMap k Ω (b.1 : k) * z, algebraMap k Ω (b.2 : k) * w),
      (zp b.1).trans hz, (wp b.2).trans hw⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      exact Prod.ext (zi (congrArg (fun y : F => y.val.1) h))
        (wi (congrArg (fun y : F => y.val.2) h))
    · intro y
      obtain ⟨u, hu⟩ := zs y.val.1 (y.property.1.trans hz.symm)
      obtain ⟨v, hv⟩ := ws y.val.2 (y.property.2.trans hw.symm)
      exact ⟨(u,v), Subtype.ext (Prod.ext hu hv)⟩
  refine ⟨(Units.mk0 (N x) (Algebra.norm_ne_zero_iff.mpr hx),
    Units.mk0 (N (1-x)) (Algebra.norm_ne_zero_iff.mpr hy)),
    Equiv.ofBijective f hf, rfl, rfl, ?_, ?_⟩
  · intro b
    simp [f, A]
  · intro b
    exact Prod.ext (frob k E Ω x z hz b.1) (frob k E Ω (1-x) w hw b.2)

end KT

namespace KT

open Finset
open scoped Classical

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]
variable {n : ℕ}

noncomputable def proj (ρ : kˣ × kˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (χ ψ : MulChar k ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Fintype.card (kˣ × kˣ) : ℂ)⁻¹ •
    ∑ a : kˣ × kˣ, (χ (a.1 : k) * ψ (a.2 : k)) • (ρ a⁻¹).val

lemma proj_act (ρ : kˣ × kˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (χ ψ : MulChar k ℂ) (b : kˣ × kˣ) :
    (ρ b).val * proj ρ χ ψ = (χ (b.1 : k) * ψ (b.2 : k)) • proj ρ χ ψ := by
  unfold proj
  rw [mul_smul_comm, smul_comm (χ _ * ψ _) (_ : ℂ)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum (r := χ _ * ψ _)]
  symm
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective b) _ _ ?_
  intro a
  have e : b * (b*a)⁻¹ = a⁻¹ := by simp [mul_inv_rev, mul_left_comm b]
  have em : (ρ b).val * (ρ (b*a)⁻¹).val = (ρ a⁻¹).val := by
    rw [← Units.val_mul, ← map_mul, e]
  simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_smul_comm,
    smul_smul, em, map_mul χ, map_mul ψ]
  congr 1
  ring

lemma proj_char [Fintype (MulChar k ℂ)] (x : kˣ) :
    ∑ χ : MulChar k ℂ, χ (x : k) = if x = 1 then (Fintype.card kˣ : ℂ) else 0 := by
  by_cases hx : x = 1
  · have hc := Fintype.card_congr (MulChar.mulEquiv_units k ℂ).some.toEquiv
    simp [hx, hc]
  rw [ite_eq_right hx]
  obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity k ℂ
    (show (x : k) ≠ 1 from fun h => hx (Units.ext h))
  refine eq_zero_of_mul_eq_self_left hχ ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' => rfl

lemma proj_coeff (k : Type) [Field k] [Fintype k] [DecidableEq k] :
    (Fintype.card kˣ : ℂ)⁻¹ * (Fintype.card kˣ : ℂ)⁻¹ *
      ((Fintype.card kˣ : ℂ) * (Fintype.card kˣ : ℂ)) = 1 := by
  have h : (Fintype.card kˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma proj_sum [Fintype (MulChar k ℂ)] (ρ : kˣ × kˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∑ χ : MulChar k ℂ, ∑ ψ : MulChar k ℂ, proj ρ χ ψ = 1 := by
  unfold proj
  simp only [← Finset.smul_sum]
  simp_rw [Finset.sum_comm (β := Matrix (Fin n) (Fin n) ℂ)
    (s := (Finset.univ : Finset (MulChar k ℂ))) (t := (Finset.univ : Finset (kˣ × kˣ)))]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, ← Finset.sum_mul, proj_char]
  rw [Finset.sum_eq_single (1 : kˣ × kˣ)]
  · rw [← smul_assoc]
    simp [Fintype.card_prod, smul_eq_mul, proj_coeff]
  · intro a _ ha
    by_cases h : a.1 = 1
    · have h₂ : a.2 ≠ 1 := fun h₂ => ha (Prod.ext h h₂)
      simp [h₂]
    · simp [h]
  · simp

lemma proj_unit (χ : MulChar k ℂ) :
    (∑ x : kˣ, χ (x : k)) = if χ = 1 then (Fintype.card kˣ : ℂ) else 0 := by
  by_cases h : χ = 1
  · simp [h, MulChar.one_apply_coe]
  rw [ite_eq_right h]
  have hx : ∃ x : kˣ, χ (x : k) ≠ 1 := by
    by_contra! hc
    apply h
    apply MulChar.ext
    intro x
    rw [hc, MulChar.one_apply_coe]
  obtain ⟨b,hb⟩ := hx
  refine eq_zero_of_mul_eq_self_left hb ?_
  simp only [Finset.mul_sum, ← map_mul, ← Units.val_mul]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective b) _ _ fun _ => rfl

lemma proj_avg (ρ : kˣ × kˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (χ ψ : MulChar k ℂ) :
    ((Fintype.card (kˣ × kˣ) : ℂ)⁻¹ • ∑ a : kˣ × kˣ, (ρ a).val) * proj ρ χ ψ =
      (if χ = 1 ∧ ψ = 1 then (1 : ℂ) else 0) • proj ρ χ ψ := by
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [proj_act, ← Finset.sum_smul, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, proj_unit, smul_smul]
  by_cases h : χ = 1 <;> by_cases g : ψ = 1 <;>
    simp [h, g, Fintype.card_prod, proj_coeff]

lemma proj_power (T R : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (h : T * R = z • R) (d : ℕ) :
    T ^ d * R = z ^ d • R := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ']

theorem matrix_lift (k E : Type) [Field k] [Fintype k] [DecidableEq k]
    [Field E] [Fintype E] [Algebra k E]
    (lift : ∀ (χ ψ : MulChar k ℂ),
      let N := Algebra.norm k (S := E)
      let q : ℂ := Fintype.card k
      let d := Module.finrank k E
      (∑ x : E, χ (N x) * ψ (N (1-x))) =
        (q^d - 2) * (if χ = 1 ∧ ψ = 1 then 1 else 0) -
        ((q-2) * (if χ = 1 ∧ ψ = 1 then 1 else 0) - ∑ x : k, χ x * ψ (1-x))^d)
    (n : ℕ) (ρ : kˣ × kˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : ∀ a, Commute B (ρ a).val) :
    let q : ℂ := Fintype.card k
    let d := Module.finrank k E
    let W := fun x y : k =>
        if h : x ≠ 0 ∧ y ≠ 0 then (ρ (Units.mk0 x h.1, Units.mk0 y h.2)).val
        else (0 : Matrix (Fin n) (Fin n) ℂ)
    let P := (Fintype.card (kˣ × kˣ) : ℂ)⁻¹ • ∑ a : kˣ × kˣ, (ρ a).val
    let J := ∑ x : k, W x (1-x)
    let N := Algebra.norm k (S := E)
    ((∑ x : E, (B^d * W (N x) (N (1-x))).trace) =
        (q^d - 2) * (B^d * P).trace - ((B * ((q-2) • P - J))^d).trace) := by
  intro q d W P J N
  let : Fintype (MulChar k ℂ) := Fintype.ofFinite _
  have hW (χ ψ : MulChar k ℂ) (x y : k) :
      W x y * proj ρ χ ψ = (χ x * ψ y) • proj ρ χ ψ := by
    dsimp only [W]
    split
    · exact proj_act ρ χ ψ _
    · rename_i h
      push Not at h
      by_cases hx : x = 0
      · simp [hx, MulChar.map_zero]
      · simp [h hx, MulChar.map_zero]
  have hP : Commute B P := by
    apply Commute.smul_right
    exact Commute.sum_right _ _ _ fun i _ => hB i
  have hJ : Commute B J := by
    apply Commute.sum_right
    intro x _
    dsimp only [W]
    split
    · exact hB _
    · exact Commute.zero_right _
  let T := (q-2) • P - J
  have hT : Commute B T := (hP.smul_right _).sub_right hJ
  have hp (χ ψ : MulChar k ℂ) :
      T * proj ρ χ ψ =
       ((q-2) * (if χ = 1 ∧ ψ = 1 then 1 else 0) - ∑ x : k, χ x * ψ (1-x)) •
         proj ρ χ ψ := by
    dsimp only [T, P, J]
    rw [sub_mul, smul_mul_assoc, proj_avg, Finset.sum_mul]
    simp only [hW, ← Finset.sum_smul, smul_smul, sub_smul]
  have he (χ ψ : MulChar k ℂ) :
      (∑ x : E, W (N x) (N (1-x))) * proj ρ χ ψ =
        ((q^d-2) • P - T^d) * proj ρ χ ψ := by
    rw [Finset.sum_mul, sub_mul, smul_mul_assoc, proj_power _ _ _ (hp χ ψ)]
    dsimp only [P]
    rw [proj_avg]
    simp only [hW, ← Finset.sum_smul, ← sub_smul, smul_smul]
    exact congrArg (fun c : ℂ => c • proj ρ χ ψ) (lift χ ψ)
  have hm : (∑ x : E, W (N x) (N (1-x))) = (q^d-2) • P - T^d := by
    have f := congrArg (fun Y => (∑ x : E, W (N x) (N (1-x))) * Y) (proj_sum ρ)
    have g := congrArg (fun Y => ((q^d-2) • P - T^d) * Y) (proj_sum ρ)
    simp only [mul_one, Finset.mul_sum, he] at f g
    exact f.symm.trans g
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hm, hT.mul_pow,
      mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

end KT

theorem Conjectures.Liuxiv.KummerFrobeniusTrace : (∀ (k E : Type) [Field k] [Fintype k] [DecidableEq k] [Field E] [Fintype E] [Algebra k E]
      (n : ℕ),
    let I := Fin n
    let M := Matrix I I ℂ
    let A := kˣ × kˣ
    let q : ℂ := Fintype.card k
    let d := Module.finrank k E
    ∀ (ρ : A →* Matrix.GeneralLinearGroup I ℂ) (B : M),
      (∀ a, Commute B (ρ a).val) →
      let W := fun x y : k =>
        if h : x ≠ 0 ∧ y ≠ 0 then (ρ (Units.mk0 x h.1, Units.mk0 y h.2)).val else (0 : M)
      let P := (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (ρ a).val
      let J := ∑ x : k, W x (1-x)
      let N := Algebra.norm k (S := E)
      ((∑ x : E, (B^d * W (N x) (N (1-x))).trace) =
        (q^d - 2) * (B^d * P).trace - ((B * ((q-2) • P - J))^d).trace) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra E Ω]
        [IsScalarTower k E Ω] (x : E), x ≠ 0 → x ≠ 1 →
        let r := Fintype.card k - 1
        let F := { z : Ω × Ω // z.1^r = algebraMap E Ω x ∧
          z.2^r = algebraMap E Ω (1-x) }
        ∃ (a : A) (e : A ≃ F),
          (a.1 : k) = N x ∧ (a.2 : k) = N (1-x) ∧
          (∀ b : A, (e b).val =
            (algebraMap k Ω (b.1 : k) * (e 1).val.1,
             algebraMap k Ω (b.2 : k) * (e 1).val.2)) ∧
          ∀ b : A, (e (a*b)).val =
            ((e b).val.1 ^ Fintype.card E, (e b).val.2 ^ Fintype.card E)) := by
  classical
  intro k E _ _ _ _ _ _ n
  exact fun ρ B hB =>
    ⟨KT.matrix_lift k E (KT.jacobiLift PadicSections.G.hasseDavenportLifting_holds k E)
      n ρ B hB, KT.torsor k E⟩
