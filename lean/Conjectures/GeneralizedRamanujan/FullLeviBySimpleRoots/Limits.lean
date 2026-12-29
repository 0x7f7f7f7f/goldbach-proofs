import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Detection
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Exchange
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.FixedPoints
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.ProjectiveOrbits
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Semisimple

/- SPDX-License-Identifier: Apache-2.0 -/

section
/-! A specialization lemma for the orbit map. The parameter over a
generic translate is never a zero divisor on the source base change.
We only need this statement after localizing away from zero in A. -/
namespace FL
open scoped TensorProduct nonZeroDivisors
open Algebra.TensorProduct
noncomputable section

section
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

theorem tmul_left_cancel (F : Type) [Field F] [Algebra A F] [Algebra F C]
    [IsScalarTower A F C] {t : C} [IsDomain C] (ht : t ≠ 0)
    (y : C ⊗[A] B) (hy : (t ⊗ₜ[A] (1:B)) * y = 0) : y = 0 := by
  let u := LinearMap.mulLeft F t
  have hu : Function.Injective u := fun _ _ h => mul_left_cancel₀ ht h
  obtain ⟨v,hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let V := (v.restrictScalars A).rTensor B
  have back (w : C ⊗[A] B) : V ((t ⊗ₜ[A] (1:B))*w) = w := by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => rw [mul_add,map_add,ha,hb]
    | tmul c b =>
      rw [tmul_mul_tmul,one_mul]
      have e : v (t*c) = c := DFunLike.congr_fun hv c
      exact congrArg (fun x => x ⊗ₜ[A] b) e
  simpa only [hy,map_zero] using (back y).symm

set_option maxHeartbeats 800000 in
theorem tensor_specialize [IsDomain A] [IsDomain B] [IsDomain C] [FaithfulSMul A B]
    (e : C →ₐ[A] B) (t : C) (ht : t ≠ 0) (y : C ⊗[A] B)
    (hy : IsNilpotent ((t ⊗ₜ[A] (1:B)) * y)) :
    lift e (AlgHom.id A B) (fun _ _ => Commute.all _ _) y = 0 := by
  let S := (A⁰).map (algebraMap A C)
  let U := Localization S
  let L := FractionRing B
  let F := FractionRing A
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective _ _
  have hs (x : C) (hx : x ∈ S) : e x ≠ 0 := by
    obtain ⟨a,ha,rfl⟩ := hx
    rw [e.commutes]
    exact (map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have hS : S ≤ C⁰ := by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h => hs x hx (h ▸ map_zero e)
  let _ : IsDomain U := IsLocalization.isDomain_of_le_nonZeroDivisors U hS
  let i : C →ₐ[A] U := IsScalarTower.toAlgHom A C U
  let j : B →ₐ[A] L := IsScalarTower.toAlgHom A B L
  have jinj : Function.Injective j := IsFractionRing.injective B L
  have hu : ∀ x : A⁰, IsUnit (algebraMap A U x.val) := by
    intro x
    rw [IsScalarTower.algebraMap_apply A C U]
    exact IsLocalization.map_units U (⟨_,x.val,x.property,rfl⟩ : S)
  let _ : Algebra F U := (IsLocalization.lift (S:=F) hu).toAlgebra
  let _ : IsScalarTower A F U := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq (S:=F) hu a).symm
  have hju : ∀ x : S, IsUnit ((j.comp e) x.val) := fun x =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff j jinj).mpr (hs x.val x.property))
  let ev : U →ₐ[A] L := IsLocalization.liftAlgHom hju
  have hev (c : C) : ev (i c) = j (e c) := IsLocalization.lift_eq hju c
  let q : C ⊗[A] B →ₐ[A] U ⊗[A] B := Algebra.TensorProduct.map i (AlgHom.id A B)
  have ht' : i t ≠ 0 := (map_ne_zero_iff i (IsLocalization.injective U hS)).mpr ht
  have hz : IsNilpotent (q y) := by
    obtain ⟨n,hn⟩ := hy.map q
    rw [map_mul,Algebra.TensorProduct.map_tmul,map_one,mul_pow] at hn
    refine ⟨n,?_⟩
    suffices ∀ m : ℕ, (i t ⊗ₜ[A] (1:B))^m * (q y)^n = 0 → (q y)^n = 0 from this n hn
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_assoc]
      exact fun h => ih (tmul_left_cancel F ht' _ h)
  let p := lift ev j (fun _ _ => Commute.all _ _)
  let p' := lift e (AlgHom.id A B) (fun _ _ => Commute.all _ _)
  have eq (x : C ⊗[A] B) : p (q x) = j (p' x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change ev (i a) * j b = j (e a * b)
      rw [hev,map_mul]
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  apply jinj
  change j (p' y) = _
  rw [←eq,map_zero]
  exact (hz.map p).eq_zero

end
end
end FL
end

section
namespace FL
open scoped TensorProduct
open Algebra.TensorProduct PI.SS
noncomputable section

variable {K A B C : Type} [Field K] [IsAlgClosed K]
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [IsDomain C] [Algebra K C] [Algebra.FiniteType K C]

set_option maxHeartbeats 1600000 in
theorem generic_over [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra A B] [Algebra A C] [IsScalarTower K A B] [IsScalarTower K A C]
    [FaithfulSMul A B] (e : C →ₐ[A] B) (t : C) (ht : t ≠ 0) (y : C ⊗[K] B)
    (hy : lift (e.restrictScalars K) (AlgHom.id K B) (fun _ _ => Commute.all _ _) y ≠ 0) :
    ∃ (φ : C →ₐ[K] K) (ψ : B →ₐ[K] K), φ t ≠ 0 ∧
      (∀ a : A, φ (algebraMap A C a) = ψ (algebraMap A B a)) ∧
      lift φ ψ (fun _ _ => Commute.all _ _) y ≠ 0 := by
  let _ : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType K A B
  let _ : IsScalarTower K A (C ⊗[A] B) :=
    IsScalarTower.of_algebraMap_eq fun k => by
      rw [Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.algebraMap_apply,
        IsScalarTower.algebraMap_apply K A C]
  let _ : Algebra.FiniteType K (C ⊗[A] B) :=
    Algebra.FiniteType.trans (S:=C) inferInstance inferInstance
  let i : C →ₐ[K] C ⊗[A] B := includeLeft
  let j : B →ₐ[K] C ⊗[A] B := (includeRight : B →ₐ[A] C ⊗[A] B).restrictScalars K
  let Q := lift i j (fun _ _ => Commute.all _ _)
  have pair (a : A) : i (algebraMap A C a) = j (algebraMap A B a) :=
    Algebra.TensorProduct.algebraMap_apply' a
  by_contra hn
  have htq : IsNilpotent ((t ⊗ₜ[A] (1:B)) * Q y) := by
    apply nilpotent_of_vanishes (K:=K)
    intro s
    rw [map_mul]
    by_cases h : s (i t) = 0
    · change s (i t) * _ = _
      rw [h,zero_mul]
    have hh (z : C ⊗[K] B) :
        s (Q z) = lift (s.comp i) (s.comp j) (fun _ _ => Commute.all _ _) z := by
      induction z using TensorProduct.inductionOn with
      | tmul c b =>
        change s (i c * j b) = s (i c) * s (j b)
        rw [map_mul]
      | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    by_cases hz : s (Q y) = 0
    · rw [hz,mul_zero]
    exact False.elim (hn ⟨s.comp i,s.comp j,h,fun a => congrArg s (pair a),
      (hh y).symm.trans_ne hz⟩)
  have he := tensor_specialize e t ht (Q y) htq
  let r := lift e (AlgHom.id A B) (fun _ _ => Commute.all _ _)
  have hh (z : C ⊗[K] B) : r (Q z) =
      lift (e.restrictScalars K) (AlgHom.id K B) (fun _ _ => Commute.all _ _) z := by
    induction z using TensorProduct.inductionOn with
    | tmul c b =>
      change r (i c * j b) = e c * b
      rw [map_mul]
      change e c * 1 * (e 1 * b) = _
      rw [map_one,mul_one,one_mul]
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  exact hy ((hh y).symm.trans he)

set_option maxHeartbeats 1600000 in
theorem generic_pair {ι : Type} (e : C →ₐ[K] B) (u : ι → C) (v : ι → B)
    (he : ∀ i, e (u i) = v i)
    (hker : ∀ p : MvPolynomial ι K, MvPolynomial.aeval (R:=K) v p = 0 → MvPolynomial.aeval (R:=K) u p = 0)
    (t : C) (ht : t ≠ 0) (y : C ⊗[K] B)
    (hy : lift e (AlgHom.id K B) (fun _ _ => Commute.all _ _) y ≠ 0) :
    ∃ (φ : C →ₐ[K] K) (ψ : B →ₐ[K] K), φ t ≠ 0 ∧
      (∀ i, φ (u i) = ψ (v i)) ∧ lift φ ψ (fun _ _ => Commute.all _ _) y ≠ 0 := by
  let A := (MvPolynomial.aeval (R:=K) v).range
  let π : MvPolynomial ι K →ₐ[K] A := (MvPolynomial.aeval (R:=K) v).rangeRestrict
  have hs : Function.Surjective π := AlgHom.rangeRestrict_surjective _
  have hle : RingHom.ker π.toRingHom ≤ RingHom.ker (MvPolynomial.aeval (R:=K) u).toRingHom :=
    fun p hp => hker p (congrArg Subtype.val hp)
  let f : A →ₐ[K] C := AlgHom.liftOfSurjective π hs (MvPolynomial.aeval (R:=K) u) hle
  have hf (p) : f (π p) = MvPolynomial.aeval (R:=K) u p := AlgHom.liftOfSurjective_apply _ _ _ _ _
  let _ : Algebra A C := f.toRingHom.toAlgebra
  let _ : IsScalarTower K A C := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let E : C →ₐ[A] B :=
    { e.toRingHom with
      commutes' := by
        intro a
        obtain ⟨p,rfl⟩ := hs a
        change e (f (π p)) = MvPolynomial.aeval (R:=K) v p
        rw [hf,MvPolynomial.comp_aeval_apply,funext he] }
  obtain ⟨φ,ψ,ht',hp,hy'⟩ := generic_over (K:=K) E t ht y hy
  refine ⟨φ,ψ,ht',fun i => ?_,hy'⟩
  have hh := hp (π (MvPolynomial.X i))
  change φ (f (π (MvPolynomial.X i))) = ψ (MvPolynomial.aeval (R:=K) v (MvPolynomial.X i)) at hh
  rwa [hf,MvPolynomial.aeval_X,MvPolynomial.aeval_X] at hh

end
end FL
end

section
namespace FL
open scoped TensorProduct
open PI PI.SS ST MvPolynomial
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section

variable {K : Type} [Field K] {n : ℕ} {G : Subgroup (MatGroup n K)}

theorem mixed_test {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (i : Rg G →ₐ[K] C) (j : Rg G →ₐ[K] B)
    (f : G → K) (hf : RegOn (ST.coords G) f) :
    ∃ y : C ⊗[K] B, ∀ (φ : C →ₐ[K] K) (ψ : B →ₐ[K] K) (g h : G),
      (∀ a : Rg G, φ (i a) = a.val g) → (∀ a : Rg G, ψ (j a) = a.val h) →
      Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _) y = f (g⁻¹*h) := by
  let U (x : PI.Slot n) := i (regGen (ST.coords G) x)
  let V (x : PI.Slot n) := j (regGen (ST.coords G) x)
  let X (x : PI.Slot n) : C ⊗[K] B :=
    if x.1 then ∑ k : Fin n, U (false,x.2.1,k) ⊗ₜ[K] V (true,k,x.2.2)
    else ∑ k : Fin n, U (true,k,x.2.2) ⊗ₜ[K] V (false,x.2.1,k)
  obtain ⟨p,hp⟩ := hf
  refine ⟨aeval X p,?_⟩
  intro φ ψ g h hg hh
  let Φ := Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _)
  have he : (fun x => Φ (X x)) = ST.coords G (g⁻¹*h) := by
    funext x
    rcases x with ⟨e,u,v⟩
    cases e
    · simp only [X,Bool.false_eq_true,↓reduceIte,map_sum,Φ,Algebra.TensorProduct.lift_tmul,
        U,V,hg,hh]
      change (∑ k, g.val.val k v * (h.val⁻¹).val u k) =
        (((g⁻¹*h).val)⁻¹).val u v
      rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,Units.val_mul,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [X,↓reduceIte,map_sum,Φ,Algebra.TensorProduct.lift_tmul,U,V,hg,hh]
      change (∑ k, (g.val⁻¹).val u k * h.val.val k v) = (g⁻¹*h).val.val u v
      rw [Subgroup.coe_mul,Subgroup.coe_inv,Units.val_mul,Matrix.mul_apply]
  change Φ (aeval X p) = _
  rw [comp_aeval_apply,he,aeval_eq_eval,hp]

theorem mixed_nonzero {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (e : C →ₐ[K] B) (φ : B →ₐ[K] K) (y : C ⊗[K] B)
    (h : Algebra.TensorProduct.lift (φ.comp e) φ (fun _ _ => Commute.all _ _) y ≠ 0) :
    Algebra.TensorProduct.lift e (AlgHom.id K B) (fun _ _ => Commute.all _ _) y ≠ 0 := by
  have eq : φ (Algebra.TensorProduct.lift e (AlgHom.id K B) (fun _ _ => Commute.all _ _) y) =
      Algebra.TensorProduct.lift (φ.comp e) φ (fun _ _ => Commute.all _ _) y := by
    clear h
    induction y using TensorProduct.inductionOn with
    | tmul a b => exact map_mul φ (e a) b
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  intro he
  rw [he,map_zero] at eq
  exact h eq.symm

abbrev Lines (G : Subgroup (MatGroup n K)) := Polynomial (Rg G)
abbrev Arcs (G : Subgroup (MatGroup n K)) := Polynomial (Lines G)

def lineBase (G : Subgroup (MatGroup n K)) : Rg G →ₐ[K] Lines G :=
  IsScalarTower.toAlgHom K _ _

def arcBase (G : Subgroup (MatGroup n K)) : Lines G →ₐ[K] Arcs G :=
  IsScalarTower.toAlgHom K _ _

def arcZero (G : Subgroup (MatGroup n K)) : Arcs G →ₐ[K] Lines G :=
  (Polynomial.aeval (0 : Lines G)).restrictScalars K

def lineAt (g : G) (a : K) : Lines G →ₐ[K] K :=
  let f := (Pi.evalAlgHom K (fun _ : G => K) g).comp (Rg G).val
  Polynomial.eval₂AlgHom f a (fun _ => Commute.all _ _)

theorem lineAt_base (g : G) (a : K) (b : Rg G) :
    lineAt g a (lineBase G b) = b.val g := by
  change Polynomial.eval₂ _ a (Polynomial.C b) = _
  rw [Polynomial.eval₂_C]
  rfl

theorem lineAt_var (g : G) (a : K) :
    lineAt g a Polynomial.X = a := by
  change Polynomial.eval₂ _ a Polynomial.X = _
  rw [Polynomial.eval₂_X]

theorem arcZero_base (G : Subgroup (MatGroup n K)) (a : Lines G) :
    arcZero G (arcBase G a) = a := (Polynomial.aeval (0:Lines G)).commutes a

theorem arcZero_var (G : Subgroup (MatGroup n K)) :
    arcZero G Polynomial.X = 0 := Polynomial.aeval_X _

variable {V : Type} [AddCommGroup V] [Module K V]
    {I : Type} [Fintype I]

theorem arc_coords (ρ : G →* Module.End K V) (hr : Regular (ST.coords G) ρ)
    (b : Module.Basis I K V) (u : K → V)
    (hu : ∀ l : V →ₗ[K] K, ∃ p : Polynomial K, ∀ t, l (u t) = p.eval t) :
    ∃ Q : I → Arcs G, ∀ (φ : Arcs G →ₐ[K] K) (g : G),
      (∀ d : Rg G, φ (arcBase G (lineBase G d)) = d.val g) → ∀ i,
      φ (Q i) = b.equivFun (φ (arcBase G Polynomial.X) • ρ g (u (φ Polynomial.X))) i := by
  classical
  choose p hp using fun i => hu (b.coord i)
  let Y (i j : I) : Rg G := ⟨fun x => (b.coord i) (ρ x (b j)),
    (mem_regAlg _ _).mpr (hr (b j) (b.coord i)).1⟩
  let X : Arcs G := Polynomial.X
  let Q (i : I) : Arcs G := ∑ j,
    arcBase G Polynomial.X * (Polynomial.aeval X (p j)) * arcBase G (lineBase G (Y i j))
  refine ⟨Q,fun φ g h i => ?_⟩
  have hu' := b.sum_repr (u (φ Polynomial.X))
  change φ (Q i) = b.coord i (_ • ρ g (u (φ Polynomial.X)))
  conv_rhs => rw [← hu',map_sum,Finset.smul_sum,map_sum]
  rw [show Q i = _ from rfl,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,h,← Polynomial.aeval_algHom_apply]
  rw [map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hp' : b.repr (u (φ Polynomial.X)) j = Polynomial.aeval (φ X) (p j) := hp _ _
  rw [hp',mul_assoc]

theorem arc_limit (G : Subgroup (MatGroup n K)) (Q : I → Arcs G) (ρ : G →* Module.End K V)
    (b : Module.Basis I K V) (u : K → V)
    (hQ : ∀ (φ : Arcs G →ₐ[K] K) (g : G),
      (∀ d : Rg G, φ (arcBase G (lineBase G d)) = d.val g) → ∀ i,
      φ (Q i) = b.equivFun (φ (arcBase G Polynomial.X) • ρ g (u (φ Polynomial.X))) i)
    (ψ : Lines G →ₐ[K] K) (g : G) (hg : ∀ d : Rg G, ψ (lineBase G d) = d.val g) (i : I) :
    ψ (arcZero G (Q i)) = b.equivFun (ψ Polynomial.X • ρ g (u 0)) i := by
  have h := hQ (ψ.comp (arcZero G)) g
    (fun d => by rw [AlgHom.comp_apply,arcZero_base,hg]) i
  simpa only [AlgHom.comp_apply,arcZero_base,arcZero_var,map_zero] using h

set_option maxHeartbeats 900000 in
theorem lifted_generic [IsAlgClosed K]
    {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    [IsDomain B] [IsDomain C] [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    (hc : ZClosed G) (ρ : G →* Module.End K V) (b : Module.Basis I K V)
    (u : K → V) (hne : ∀ t, u t ≠ 0)
    (horb : ∀ t, ∃ (g : G) (k : K), u t = k • ρ g (u 0))
    (f : G → K) (hf : RegOn (ST.coords G) f) (h1 : f 1 ≠ 0)
    (i : Rg G →ₐ[K] C) (j : Rg G →ₐ[K] B) (e : C →ₐ[K] B)
    (he : ∀ x, e (i x) = j x) (X Y : C) (ht : X * Y ≠ 0) (W : B) (Q : I → C)
    (hQ : ∀ (φ : C →ₐ[K] K) (g : G), (∀ d : Rg G, φ (i d) = d.val g) → ∀ t,
      φ (Q t) = b.equivFun (φ Y • ρ g (u (φ X))) t)
    (hZ : ∀ (ψ : B →ₐ[K] K) (g : G), (∀ d : Rg G, ψ (j d) = d.val g) → ∀ t,
      ψ (e (Q t)) = b.equivFun (ψ W • ρ g (u 0)) t)
    (atLine : G → K → (B →ₐ[K] K))
    (at_base : ∀ g s d, atLine g s (j d) = d.val g)
    (at_var : ∀ g s, atLine g s W = s) :
    ∃ t : K, t ≠ 0 ∧ ∃ (g : G) (k : K), f g ≠ 0 ∧ k ≠ 0 ∧ u t = k • ρ g (u 0) := by
  let Z := fun t => e (Q t)
  have params (φ : C →ₐ[K] K) : ∃ g : G, ∀ d : Rg G, φ (i d) = d.val g :=
    closed_point hc (φ.comp i)
  have eq (g : G) (s : K) (t) : atLine g s (Z t) = b.equivFun (s • ρ g (u 0)) t := by
    simpa only [at_var] using hZ (atLine g s) g (at_base _ _) t
  have ker (p : MvPolynomial I K) (hp : aeval Z p = 0) :
      aeval Q p = 0 := by
    refine (nilpotent_of_vanishes (K:=K) (aeval Q p) ?_).eq_zero
    intro φ
    obtain ⟨g,hg⟩ := params φ
    obtain ⟨h,k,hk⟩ := horb (φ X)
    have he : (fun t => φ (Q t)) =
        (fun t => atLine (g*h) (φ Y*k) (Z t)) := by
      funext t
      rw [hQ _ _ hg,eq]
      rw [hk,(ρ g).map_smul,smul_smul,map_mul,mul_apply_eq_comp]
    rw [comp_aeval_apply,he,←comp_aeval_apply,hp,map_zero]
  obtain ⟨y,hy⟩ := mixed_test i j f hf
  have hy' : Algebra.TensorProduct.lift e (AlgHom.id K B)
      (fun _ _ => Commute.all _ _) y ≠ 0 := by
    apply mixed_nonzero _ (atLine (1:G) 1)
    rw [hy _ _ 1 1 (fun d => by rw [AlgHom.comp_apply,he,at_base]) (at_base _ _),inv_one,one_mul]
    exact h1
  obtain ⟨φ,ψ,ht',huv,hy₁⟩ :=
    generic_pair e Q Z (fun _ => rfl) ker _ ht y hy'
  obtain ⟨g,hg⟩ := params φ
  obtain ⟨h,hh⟩ := closed_point hc (ψ.comp j)
  have hh' : ∀ d : Rg G, ψ (j d) = d.val h := hh
  rw [hy _ _ g h hg hh'] at hy₁
  rw [map_mul] at ht'
  have hx := left_ne_zero_of_mul ht'
  have hyy := right_ne_zero_of_mul ht'
  have H : φ Y • ρ g (u (φ X)) = ψ W • ρ h (u 0) := by
    apply b.equivFun.injective
    funext t
    exact (hQ φ g hg t).symm.trans
      ((huv t).trans (hZ ψ h hh' t))
  have HH := congrArg (ρ g⁻¹) H
  rw [map_smul,map_smul,←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,
    one_apply_eq_self,←mul_apply_eq_comp,←map_mul] at HH
  have hfinal : u (φ X) = ((φ Y)⁻¹ * ψ W) • ρ (g⁻¹*h) (u 0) := by
    rw [mul_smul,←HH,inv_smul_smul₀ hyy]
  exact ⟨φ X,hx,g⁻¹*h,_,hy₁,fun h => hne _ (by rw [hfinal,h,zero_smul]),hfinal⟩

set_option maxHeartbeats 1200000 in
theorem orbit_curve_lift [IsAlgClosed K] [Module.Finite K V]
    (hc : ZClosed G) (hi : ZIrreducible G) (ρ : G →* Module.End K V)
    (hr : Regular (ST.coords G) ρ) (u : K → V)
    (hu : ∀ l : V →ₗ[K] K, ∃ p : Polynomial K, ∀ t, l (u t) = p.eval t)
    (hne : ∀ t, u t ≠ 0)
    (horb : ∀ t, ∃ (g : G) (k : K), u t = k • ρ g (u 0))
    (f : G → K) (hf : RegOn (ST.coords G) f) (h1 : f 1 ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ ∃ (g : G) (k : K), f g ≠ 0 ∧ k ≠ 0 ∧ u t = k • ρ g (u 0) := by
  classical
  let _ : CommRing (Arcs G) := AddMonoidAlgebra.commRing (R:=Lines G) (M:=ℕ)
  let _ : IsDomain (Rg G) := domain_of_irred hi
  let _ : Algebra.FiniteType K (Rg G) := reg_finite _
  let _ : Algebra.FiniteType K (Lines G) :=
    Algebra.FiniteType.trans (S:=Rg G) inferInstance inferInstance
  let _ : Algebra.FiniteType K (Arcs G) :=
    Algebra.FiniteType.trans (S:=Lines G) inferInstance inferInstance
  let b := Module.finBasis K V
  obtain ⟨Q,hQ⟩ := arc_coords ρ hr b u hu
  let i := (arcBase G).comp (lineBase G)
  let j := lineBase G
  let X : Arcs G := Polynomial.X
  let Y := arcBase G Polynomial.X
  have ht : X * Y ≠ 0 := by
    refine mul_ne_zero Polynomial.X_ne_zero ?_
    exact fun h => Polynomial.X_ne_zero
      (Polynomial.C_injective (h.trans (map_zero Polynomial.C).symm))
  exact lifted_generic (B:=Lines G) (C:=Arcs G) hc ρ b u hne horb f hf h1 i j (arcZero G)
    (fun d => arcZero_base G (lineBase G d)) X Y ht Polynomial.X Q hQ
    (arc_limit G Q ρ b u hQ) lineAt lineAt_base lineAt_var

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3 PI PI.SS ST Module Finset

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V}

def natRep (G : Subgroup (MatGroup n K)) : G →* Module.End K (Fin n → K) where
  toFun g := Matrix.toLin' g.val.val
  map_one' := Matrix.toLin'_one
  map_mul' _ _ := Matrix.toLin'_mul _ _

theorem nat_regular (G : Subgroup (MatGroup n K)) : Regular (ST.coords G) (natRep G) := by
  intro v l
  let f : ST.Mat n K →ₗ[K] K :=
    l.comp ((LinearMap.applyₗ (R:=K) v).comp (Matrix.toLin').toLinearMap)
  let p (b : Bool) : Reg n K := ∑ i, ∑ j, MvPolynomial.X (b,i,j) *
    MvPolynomial.C (f (Matrix.single i j 1))
  constructor
  · refine ⟨p true,fun g => ?_⟩
    simp only [p,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    exact (linear_eq f g.val.val).symm
  · refine ⟨p false,fun g => ?_⟩
    simp only [p,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    exact (linear_eq f ((g.val)⁻¹).val).symm

def Linked (δ a b : Weight r) : Prop := ∃ m : ℤ, b = a + m • δ

theorem Linked.refl (δ a : Weight r) : Linked δ a a := ⟨0,by simp⟩

theorem Linked.symm {δ a b : Weight r} (h : Linked δ a b) : Linked δ b a := by
  obtain ⟨m,rfl⟩ := h
  exact ⟨-m,by rw [neg_smul]; abel⟩

theorem Linked.trans {δ a b c : Weight r} (h : Linked δ a b) (k : Linked δ b c) :
    Linked δ a c := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := k
  exact ⟨m+n,by rw [add_smul,add_assoc]⟩

namespace VSplit
variable (D : VSplit T ρ)

open scoped Classical in
def block (δ a : Weight r) : Module.End K V :=
  ∑ b ∈ D.S with Linked δ a b, D.P b

variable [IsAlgClosed K]

theorem part_mem (W : Submodule K V) (hs : ∀ t, ∀ v ∈ W, ρ (torusMon T t) v ∈ W)
    (a : Weight r) (ha : a ∈ D.S) {v : V} (hv : v ∈ W) : D.P a v ∈ W := by
  by_contra h
  obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_notMem h
  let c := fun i => l (D.P i v)
  have he : ∑ i ∈ D.S, c i • (ST.ev i : SplitPoints r K → K) = 0 := by
    funext t
    have hz := LinearMap.mem_ker.mp (hker (hs t v hv))
    rw [D.decompose_action,map_sum] at hz
    refine Eq.trans ?_ hz
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply,map_smul,smul_eq_mul,c,mul_comm]
  exact hl (linearIndependent_iff'.mp (PI.CQ.char_independent (K:=K)) D.S c he a ha)

theorem block_mem (W : Submodule K V)
    (hs : ∀ t, ∀ v ∈ W, ρ (torusMon T t) v ∈ W)
    (δ a : Weight r) {v : V} (hv : v ∈ W) : D.block δ a v ∈ W := by
  classical
  rw [block,LinearMap.sum_apply]
  exact W.sum_mem fun b hb => D.part_mem W hs b (mem_filter.mp hb).1 hv

open scoped Classical in
theorem block_pure {v : V} {b : Weight r} (hw : VWeight T ρ b v) (δ a : Weight r) :
    D.block δ a v = if Linked δ a b then v else 0 := by
  by_cases h0 : v = 0
  · simp [h0]
  obtain ⟨hb,eh⟩ := D.project_self hw h0
  rw [block,LinearMap.sum_apply]
  split
  · rename_i h
    rw [sum_eq_single_of_mem b (mem_filter.mpr ⟨hb,h⟩)]
    · exact eh
    · exact fun i hi ne => Classical.byContradiction fun hne =>
        ne (D.project_eq hw (mem_filter.mp hi).1 hne).symm
  · rename_i h
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact Classical.byContradiction fun hne => h ((D.project_eq hw hi hne).symm ▸ hj)

theorem blocks_eq (δ : Weight r) (g : G)
    {a : Weight r} {v : V} (hw : VWeight T ρ a v)
    (h : ∀ b ∈ D.S, D.P b (ρ g v) ≠ 0 → Linked δ a b) (e : Weight r) :
    D.block δ e (ρ g v) = ρ g (D.block δ e v) := by
  classical
  rw [D.block_pure hw]
  conv_lhs => rw [← D.apply_total (ρ g v),map_sum]
  by_cases he : Linked δ e a
  · rw [ite_eq_left he]
    conv_rhs => rw [← D.apply_total (ρ g v)]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hn : D.P b (ρ g v) = 0
    · rw [hn,map_zero]
    rw [D.block_pure (D.is_weight hb _),ite_eq_left (he.trans (h b hb hn))]
  · rw [ite_eq_right he,map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    by_cases hn : D.P b (ρ g v) = 0
    · rw [hn,map_zero]
    rw [D.block_pure (D.is_weight hb _),ite_eq_right
      (show ¬ Linked δ e b from fun he' => he (he'.trans (h b hb hn).symm))]

theorem block_comm (δ : Weight r) (g : G) (hr : Regular (ST.coords G) ρ)
    (hg : g.val ∈ aligned T δ) (e : Weight r) (v : V) :
    D.block δ e (ρ g v) = ρ g (D.block δ e v) := by
  rw [← D.apply_total v,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  exact D.blocks_eq δ g (D.is_weight ha _) (fun _ hb hn =>
    D.aligned_proj hr g hg (D.is_weight ha _) hb hn) e

end VSplit

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3 PI PI.SS ST Module Finset
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V}

theorem act_inj (ρ : G →* Module.End K V) (g : G) : Function.Injective (ρ g) := by
  intro x y h
  simpa only [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    using congrArg (ρ g⁻¹) h

theorem map_rank_eq [Module.Finite K V] (ρ : G →* Module.End K V)
    (g : G) (W : Submodule K V) :
    finrank K (W.map (ρ g)) = finrank K W := by
  refine le_antisymm (Submodule.finrank_map_le _ _) ?_
  have e : (W.map (ρ g)).map (ρ g⁻¹) = W := by
    rw [←Submodule.map_comp]
    have h : (ρ g⁻¹).comp (ρ g) = LinearMap.id := by
      change ρ g⁻¹ * ρ g = (1:Module.End K V)
      rw [←map_mul,inv_mul_cancel,map_one]
    rw [h,Submodule.map_id]
  have hh := Submodule.finrank_map_le (ρ g⁻¹) (W.map (ρ g))
  rwa [e] at hh

theorem map_commute (F : Submodule K V) (P Q : Module.End K V)
    (h : ∀ y ∈ F, P (Q y) = Q (P y)) :
    F.map (P.comp Q) = (F.map P).map Q := by
  rw [←Submodule.map_comp]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,(h _ hy).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,h _ hy⟩

theorem block_step [Module.Finite K V] (ρ : G →* Module.End K V)
    (g : G) (F U : Submodule K V) (hf : F ≤ U)
    (hd : finrank K U = finrank K F + 1)
    (A : Module.End K V) (hm : ∀ y ∈ F, A y ∈ F)
    (hc : ∀ y ∈ F, A (ρ g y) = ρ g (A y))
    (hr : finrank K (U.map (A.comp (ρ g))) ≤ finrank K (U.map A))
    (x : V) (hx : x ∈ U) (hx0 : x ∉ F) (he : A x = 0) (hg : A (ρ g x) = ρ g x) :
    False := by
  have heq : F ⊔ Submodule.span K {x} = U := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hf (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
    have hlt : F < F ⊔ Submodule.span K {x} :=
      lt_of_le_not_ge le_sup_left fun h => hx0 (h (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_singleton _))))
    exact hd.trans_le (Submodule.finrank_lt_finrank_of_lt hlt)
  have ha : U.map A = F.map A := by
    rw [← heq,Submodule.map_sup,Submodule.map_span,Set.image_singleton,he]
    simp
  have hlt : F.map (A.comp (ρ g)) < U.map (A.comp (ρ g)) := by
    refine lt_of_le_not_ge (Submodule.map_mono hf) fun hn => ?_
    have hmem : ρ g x ∈ U.map (A.comp (ρ g)) := ⟨x,hx,hg⟩
    obtain ⟨y,hy,hy'⟩ := hn hmem
    exact hx0 (((act_inj ρ g) ((hc _ hy).symm.trans hy')) ▸ hm _ hy)
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [map_commute F A _ hc,map_rank_eq] at h
  rw [ha] at hr
  exact h.not_ge hr

variable [IsAlgClosed K]

theorem VSplit.flag_grades [Module.Finite K V]
    (D : VSplit T ρ) (δ : Weight r)
    (w : G) (hn : w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e)
    (F : ℕ → Submodule K V) (hm : Monotone F)
    (hd : ∀ i ≤ finrank K V, finrank K (F i) = i)
    (hs : ∀ t i, ∀ v ∈ F i, ρ (torusMon T t) v ∈ F i)
    (hr : ∀ i ≤ finrank K V, ∀ b,
      finrank K ((F i).map ((D.block δ b).comp (ρ w))) ≤ finrank K ((F i).map (D.block δ b))) :
    ∀ a : Weight r, ∀ x : V, x ≠ 0 → VWeight T ρ a x → Linked δ a (e a) := by
  classical
  have induction' (i : ℕ) (hi : i ≤ finrank K V) :
      ∀ a : Weight r, ∀ x ∈ F i, x ≠ 0 → VWeight T ρ a x → Linked δ a (e a) := by
    induction i with
    | zero =>
      intro a x hx h0 _
      rw [Submodule.finrank_eq_zero.mp (hd 0 hi),Submodule.mem_bot] at hx
      exact False.elim (h0 hx)
    | succ i ih =>
      have hle : i ≤ finrank K V := by omega
      intro a x hx h0 ha
      by_cases hx0 : x ∈ F i
      · exact ih hle a x hx0 h0 ha
      by_contra hbad
      let b := e a
      have hc (y : V) (hy : y ∈ F i) :
          D.block δ b (ρ w y) = ρ w (D.block δ b y) := by
        rw [←D.apply_total y,map_sum,map_sum,map_sum,map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases he0 : D.P j y = 0
        · rw [he0,map_zero,map_zero,map_zero]
        have hj' := D.part_mem (F i) (fun t => hs t i) _ hj hy
        have hweight := D.is_weight hj y
        have link := ih hle j _ hj' he0 hweight
        refine D.blocks_eq δ w hweight (fun k hk hne => ?_) b
        have eq := D.project_eq (hweight.move w hn he) hk hne
        exact eq ▸ link
      apply block_step ρ w (F i) (F (i+1)) (hm (by omega))
        (by rw [hd _ hi,hd _ hle]) (D.block δ b)
        (fun _ h => D.block_mem _ (fun t => hs t i) _ _ h) hc (hr _ hi b) x hx hx0
      · rw [D.block_pure ha,ite_eq_right (show ¬ Linked δ b a from fun h => hbad h.symm)]
      · rw [D.block_pure (ha.move w hn he),ite_eq_left (Linked.refl _ _)]
  intro a x hx h
  exact induction' _ le_rfl a x
    (by rw [Submodule.eq_top_of_finrank_eq (hd _ le_rfl)];exact Submodule.mem_top) hx h

end
end FL
end

section
namespace FL
noncomputable section
open PI PI.SS Module
open ResearchSupport.Defs.Ramanujan.C3
variable {K : Type} [Field K] {n : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem reg_det_endo (M : G → End K V)
    (hr : ∀ v : V, ∀ l : V →ₗ[K] K, RegOn (ST.coords G) (fun g => l (M g v))) :
    RegOn (ST.coords G) (fun g => LinearMap.det (M g)) := by
  classical
  let I := Fin (finrank K V)
  let b := Module.finBasis K V
  let A (i j : I) : G → K := fun g => b.coord i (M g (b j))
  have e : (fun g => LinearMap.det (M g)) =
      ∑ σ : Equiv.Perm I, (fun _ : G => ((Equiv.Perm.sign σ : ℤ) : K)) *
        ∏ i : I, A (σ i) i := by
    funext g
    rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
    simp only [A,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,
      LinearMap.toMatrix_apply,Basis.coord_apply]
    rfl
  rw [e]
  apply (mem_regAlg _ _).mp
  refine (Rg G).sum_mem fun σ _ => (Rg G).mul_mem (scalar_reg _ _) ?_
  exact (Rg G).prod_mem fun i _ => (mem_regAlg _ _).mpr (hr _ _)

theorem rank_open (W : Submodule K (Fin n → K)) (P : End K (Fin n → K)) (w : G) :
    ∃ f : G → K, RegOn (ST.coords G) f ∧ f 1 ≠ 0 ∧
      ∀ g : G, f g ≠ 0 → finrank K (W.map (P.comp (Matrix.toLin' w.val.val))) ≤
        finrank K (W.map (P.comp (Matrix.toLin' (g*w).val.val))) := by
  let Q (g : G) := P.comp (standard G g)
  let X := W.map (Q w)
  let q : W →ₗ[K] X := (Q w |>.comp W.subtype).codRestrict X
    (fun x => ⟨x.val,x.property,rfl⟩)
  have surj : q.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective surj
  obtain ⟨p,hp⟩ := X.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype X)
  let M : G → End K X := fun g => p.comp ((Q (g*w)).comp (W.subtype.comp s))
  have he : M 1 = 1 := by
    apply LinearMap.ext
    intro x
    have hx : q (s x) = x := DFunLike.congr_fun hs x
    change p (Q (1*w) (s x).val) = x
    rw [one_mul]
    change p (q (s x)).val = x
    rw [hx]
    exact DFunLike.congr_fun hp x
  refine ⟨fun g => LinearMap.det (M g),reg_det_endo M ?_,by simpa only [he,map_one] using (one_ne_zero : (1:K) ≠ 0),?_⟩
  · intro x l
    apply (mem_regAlg _ _).mp
    have h : Morph G (fun g => g*w) := (morph_id G).mul (morph_const G w)
    exact h.precomp ((mem_regAlg _ _).mpr
      ((standard_regular G) (s x).val ((l.comp p).comp P)).1)
  intro g hg
  have unit : IsUnit (M g) := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg)
  have sur := LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp unit)
  have hy : (W.map (Q (g*w))).map p = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨_,⟨(s x).val,(s x).property,rfl⟩,rfl⟩
  have h := Submodule.finrank_map_le p (W.map (Q (g*w)))
  rw [hy,finrank_top] at h
  exact h

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3 PI PI.SS ST Module Finset
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G}

omit [IsAlgClosed K] in
theorem aligned_on_entries (D : VSplit T (natRep G)) (δ : Weight r)
    (w : G) (hn : w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e)
    (hc : ∀ a : Weight r, ∀ x : Fin n → K, x ≠ 0 → VWeight T (natRep G) a x →
      Linked δ a (e a)) :
    rayEntries δ (fun t => T.t t * w.val * (T.t t)⁻¹) := by
  classical
  let ρ := natRep G
  let A (a : Weight r) := LinearMap.toMatrix' (ρ w * D.P a)
  have matrix_eq (t : SplitPoints r K) :
      (T.t t * w.val * (T.t t)⁻¹).val = ∑ a ∈ D.S, ST.ev (e a-a) t • A a := by
    apply (Matrix.toLin').injective
    change ρ (torusMon T t * w * (torusMon T t)⁻¹) = _
    rw [map_sum]
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← D.apply_total v,map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h := D.is_weight ha v
    have hw := h.move w hn he
    have heq : ST.ev a t⁻¹ * ST.ev (e a) t = ST.ev (e a-a) t := by
      refine congrArg Units.val (show wtEval a t⁻¹ * wtEval (e a) t = wtEval (e a - a) t from ?_)
      rw [wt_sub,div_eq_mul_inv,mul_comm]
      simp only [wtEval,Pi.inv_apply,inv_zpow,Finset.prod_inv_distrib]
    change natRep G _ _ = _
    rw [map_mul,mul_apply_eq_comp,←map_inv,h t⁻¹,map_smul,map_mul,mul_apply_eq_comp,hw,
        smul_smul,heq,map_smul,LinearMap.smul_apply]
    simp only [A,Matrix.toLin'_toMatrix',mul_apply_eq_comp,ρ]
  intro i j
  simp_rw [matrix_eq]
  have heq : (fun t => (∑ a ∈ D.S, ST.ev (e a-a) t • A a) i j) =
      ∑ a ∈ D.S, fun t : SplitPoints r K => ST.ev (e a-a) t * A a i j := by
    funext t
    simp only [Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [heq]
  refine Subalgebra.sum_mem _ fun a ha => ?_
  by_cases h0 : ∀ x, D.P a x = 0
  · have ha0 : D.P a = 0 := LinearMap.ext h0
    simp only [A,ha0,mul_zero,map_zero,Matrix.zero_apply,mul_zero]
    exact const_mem _ _
  obtain ⟨v,hv⟩ := not_forall.mp h0
  obtain ⟨m,hm⟩ := hc _ _ hv (D.is_weight ha v)
  have hh : e a - a = m • δ := by rw [hm]; abel
  simp only [hh,ST.ev,wt_smul]
  exact (rayAlg δ).mul_mem (power_mem δ m) (const_mem δ _)

theorem aligned_of_grade (D : VSplit T (natRep G)) (δ : Weight r)
    (w : G) (hn : w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e)
    (hc : ∀ a : Weight r, ∀ x : Fin n → K, x ≠ 0 → VWeight T (natRep G) a x →
      Linked δ a (e a)) :
    w.val ∈ aligned T δ := by
  have hi : (w⁻¹).val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) :=
    (Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hn
  obtain ⟨f,hf⟩ := weight_equiv T w⁻¹ hi
  refine ⟨aligned_on_entries D δ w hn he hc,aligned_on_entries D δ w⁻¹ hi hf ?_⟩
  intro a x hx ha
  have h := ha.move w⁻¹ hi hf
  have h' := h.move w hn he
  have hi' : natRep G w (natRep G w⁻¹ x) = x := by
    rw [←mul_apply_eq_comp,←map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
  rw [hi'] at h'
  have ea := h'.unique ha hx
  have hq := hc _ _ (action_ne (natRep G) hx w⁻¹) h
  rw [ea] at hq
  exact hq.symm

theorem block_rank (D : VSplit T (natRep G)) (δ b : Weight r) (w : G)
    (hw : w.val ∈ aligned T δ) (d : G)
    (W : Submodule K (Fin n → K)) (hd : ∀ x ∈ W, natRep G d x ∈ W) :
    finrank K (W.map ((D.block δ b).comp (natRep G (w*d)))) ≤
    finrank K (W.map (D.block δ b)) := by
  rw [← map_rank_eq (natRep G) w (W.map (D.block δ b))]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,⟨_,hd x hx,rfl⟩,?_⟩
  rw [LinearMap.comp_apply,map_mul,mul_apply_eq_comp,
    D.block_comm δ w (nat_regular G) hw b]

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3 PI PI.SS ST Module Finset
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V} {C : Set V}

/-- On an orbit arc with an aligned punctured lift and limiting flag w⋅v,
any specified principal open neighborhood of 1 contains an element that
sends w⋅v to an aligned translate of v. -/
theorem pick_aligned (hc : HomCone ρ C) (T : TorusChart r G) (δ : Weight r)
    {v : V} (hv : v ≠ 0) (u : K → V)
    (hu : ∀ l : V →ₗ[K] K, ∃ p : Polynomial K, ∀ t, l (u t) = p.eval t)
    (w : G) (hend : ∃ c : K, c ≠ 0 ∧ u 0 = c • ρ w v)
    (hreg : ∀ t : K, t ≠ 0 → ∃ (g : G) (k : K),
      g.val ∈ aligned T δ ∧ k ≠ 0 ∧ u t = k • ρ g v)
    (f : G → K) (hf : RegOn (ST.coords G) f) (h1 : f 1 ≠ 0) :
    ∃ g : G, f g ≠ 0 ∧ ∃ h d : G, h.val ∈ aligned T δ ∧ d.val ∈ LineStab ρ v ∧ g*w = h*d := by
  obtain ⟨c,hnc,hc0⟩ := hend
  have hne (t : K) : u t ≠ 0 := by
    rcases eq_or_ne t 0 with rfl|h
    · rw [hc0]
      exact smul_ne_zero hnc (action_ne ρ hv w)
    obtain ⟨g,k,_,hk,he⟩ := hreg t h
    rw [he]
    exact smul_ne_zero hk (action_ne ρ hv g)
  have horb (t : K) : ∃ (g : G) (k : K), u t = k • ρ g (u 0) := by
    rcases eq_or_ne t 0 with rfl|h
    · exact ⟨1,1,by simp⟩
    obtain ⟨g,k,_,_,he⟩ := hreg t h
    refine ⟨g*w⁻¹,k*c⁻¹,?_⟩
    rw [he,hc0,map_smul,←mul_apply_eq_comp,←map_mul,inv_mul_cancel_right,
      mul_smul,inv_smul_smul₀ hnc]
  obtain ⟨t,ht,g,k,hfg,hk,he⟩ := orbit_curve_lift hc.hc hc.hi ρ hc.hr u hu hne horb f hf h1
  obtain ⟨h,l,hh,_,hl⟩ := hreg t ht
  let d := h⁻¹ * (g*w)
  have eq : h*d = g*w := mul_inv_cancel_left _ _
  refine ⟨g,hfg,h,d,hh,(mem_lineStab ρ v d).mpr ?_,eq.symm⟩
  rw [hl,hc0,(ρ g).map_smul,smul_smul,←mul_apply_eq_comp,←map_mul,←eq,map_mul,
    mul_apply_eq_comp,←(ρ h).map_smul,←(ρ h).map_smul] at he
  have e : l • v = (k*c) • ρ d v := act_inj ρ h he
  exact ⟨(k*c)⁻¹*l,by rw [mul_smul,e,inv_smul_smul₀ (mul_ne_zero hk hnc)]⟩

set_option maxHeartbeats 750000 in
theorem VSplit.aligned_endpoint (D : VSplit T ρ) (hc : HomCone ρ C)
    (hf : LineFlags ρ C) {v : V} (hv : v ∈ C) (hv0 : v ≠ 0)
    (ht : T.t.range ≤ LineStab ρ v)
    (u w : G) {δ b : Weight r}
    (hu : u.val ∈ aligned T δ)
    (hw : w.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    (hb : b ∈ D.S)
    (htop : ∀ i ∈ D.S, D.P i (ρ u v) ≠ 0 → i ≠ b → pairing i δ < pairing b δ)
    (he : ∃ k : K, k ≠ 0 ∧ D.P b (ρ u v) = k • ρ w v) :
    w.val ∈ aligned T δ := by
  classical
  let Y := D.contract (ρ u v) b δ
  have hend : ∃ k : K, k ≠ 0 ∧ Y 0 = k • ρ w v := by
    unfold Y
    rwa [D.contract_zero _ _ _ hb htop]
  have hreg (t : K) (ht' : t ≠ 0) : ∃ (g : G) (k : K),
      g.val ∈ aligned T δ ∧ k ≠ 0 ∧ Y t = k • ρ g v := by
    let z := Units.mk0 t ht'
    let s := coEval δ z⁻¹
    refine ⟨torusMon T s * u,(z ^ pairing b δ).val,
      (aligned T δ).mul_mem (torus_aligned T δ ⟨s,rfl⟩) hu,Units.ne_zero _,?_⟩
    rw [map_mul,mul_apply_eq_comp]
    exact D.contract_eq _ _ _ htop z
  obtain ⟨F,hm,hd,hs⟩ := hf v hv hv0
  obtain ⟨E⟩ := split_rep T (natRep G) (nat_regular G)
  obtain ⟨e,he'⟩ := weight_equiv T w hw
  have hn : finrank K (Fin n → K) = n := by simp
  refine aligned_of_grade E δ w hw he'
    (E.flag_grades δ w hw he' F hm (fun i hi => hd i (hn ▸ hi))
      (fun t i x hx => hs _ (ht ⟨t,rfl⟩) i x hx) ?_)
  intro i _ a
  obtain ⟨f,hr,h1,hopen⟩ := rank_open (F i) (E.block δ a) w
  obtain ⟨g,hfg,h,d,hh,hD,eq⟩ :=
    pick_aligned hc T δ hv0 Y (D.contract_poly _ _ _) w hend hreg f hr h1
  have hle := hopen g hfg
  rw [eq] at hle
  exact hle.trans (block_rank E δ a h hh d _ (hs _ hD i))

end
end FL
end
