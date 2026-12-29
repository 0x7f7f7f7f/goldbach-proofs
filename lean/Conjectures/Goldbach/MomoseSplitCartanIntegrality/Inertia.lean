import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.GoodReduction
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.GaloisCharacters
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TorsionLines

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.Inertia in the Goldbach archive (Apache-2.0).

section GoodInertiaMatchRoots

/-!
Choosing a nearby root over an algebraically closed valued field and
bounding the orbit of a root under an automorphism. No separability
or invariance of the valuation is required.
-/

open Polynomial
open scoped Classical
noncomputable section
namespace MazurLocal.GoodInertia

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem nearby_root [IsAlgClosed K] (v : Valuation K Γ) {F : K[X]} (hm : F.Monic)
    {x : K} (hx : v (F.eval x) < 1) : ∃ y : K, F.IsRoot y ∧ v (x-y) < 1 := by
  rw [(IsAlgClosed.splits F).eval_eq_prod_roots_of_monic hm, map_multiset_prod,
    Multiset.map_map] at hx
  by_contra! h
  exact hx.not_ge (Multiset.one_le_prod_map fun y hy => h y ((mem_roots hm.ne_zero).mp hy))

variable {B : Type} [Field B] [Algebra B K] (σ : K ≃ₐ[B] K)

theorem power_fixed {x : K} (h : σ x = x) (i : ℕ) : (σ^i) x = x := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

/-- Pigeonhole among the first d+1 iterates. The return time divides d!. -/
theorem fixed_factorial {F : K[X]} (hne : F ≠ 0) {d : ℕ} (hd : F.natDegree ≤ d)
    {x : K} (hx : ∀ k : ℕ, F.IsRoot ((σ^k) x)) :
    (σ ^ Nat.factorial d) x = x := by
  have hcard : F.roots.toFinset.card < (Finset.range (d+1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans ((card_roots' F).trans hd))
  have hm : Set.MapsTo (fun i : ℕ => (σ^i) x) (Finset.range (d+1)) F.roots.toFinset :=
    fun i _ => Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hx i))
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hm
  have step (a b : ℕ) (hab : a < b) (hb : b ∈ Finset.range (d+1))
      (e : (σ^a) x = (σ^b) x) : (σ ^ Nat.factorial d) x = x := by
    have h : (σ^(b-a)) x = x := by
      apply (σ^a).injective
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, e]
    have hb' := Finset.mem_range.mp hb
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) (show b-a ≤ d by omega)
    rw [hk, pow_mul]
    exact power_fixed _ h k
  rcases lt_or_gt_of_ne hij with h | h
  · exact step i j h hj he
  · exact step j i h hi he.symm

end MazurLocal.GoodInertia

end
end GoodInertiaMatchRoots

section FrobChange

/-!
A uniform field-of-definition bound for a change between two fixed
Weierstrass equations. Fix the twelfth power of u first, then read
s, r and t from a₁, b₂ and a₃.
-/

open WeierstrassCurve Polynomial
noncomputable section
namespace MazurLocal.GoodInertia

variable {B K : Type} [Field B] [Field K] [Algebra B K]
    {A W : WeierstrassCurve K} {σ : K ≃ₐ[B] K}

structure FixedEquation (σ : K ≃ₐ[B] K) (A : WeierstrassCurve K) : Prop where
  disc : σ A.Δ = A.Δ
  one : σ A.a₁ = A.a₁
  two : σ A.b₂ = A.b₂
  three : σ A.a₃ = A.a₃

theorem FixedEquation.of_map (h : A.map σ.toAlgHom.toRingHom = A) : FixedEquation σ A :=
  ⟨(WeierstrassCurve.map_Δ A σ.toAlgHom.toRingHom).symm.trans (congrArg (·.Δ) h),
    congrArg (·.a₁) h,
    (WeierstrassCurve.map_b₂ A σ.toAlgHom.toRingHom).symm.trans (congrArg (·.b₂) h),
    congrArg (·.a₃) h⟩

theorem FixedEquation.base (σ : K ≃ₐ[B] K) (E : WeierstrassCurve B) :
    FixedEquation σ (E.baseChange K) := by
  constructor <;> simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ,
    WeierstrassCurve.map_b₂,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃,σ.commutes]

theorem FixedEquation.pow (h : FixedEquation σ A) (n : ℕ) : FixedEquation (σ^n) A :=
  ⟨power_fixed _ h.disc n,power_fixed _ h.one n,power_fixed _ h.two n,power_fixed _ h.three n⟩

structure FixedChange (σ : K ≃ₐ[B] K) (C : VariableChange K) : Prop where
  scale : σ (C.u : K) = C.u
  shift : σ C.r = C.r
  shear : σ C.s = C.s
  trans : σ C.t = C.t

variable {C : VariableChange K}

private theorem fix_scale [A.IsElliptic] (h : C • W = A)
    (ha : FixedEquation σ A) (hw : FixedEquation σ W) :
    (σ ^ Nat.factorial 12) (C.u : K) = C.u := by
  have he : (C.u : K)^12 * A.Δ = W.Δ := by
    rw [←h,variableChange_Δ,←mul_assoc,←mul_pow,C.u.mul_inv,one_pow,one_mul]
  have hu : σ ((C.u : K)^12) = (C.u : K)^12 := by
    apply mul_right_cancel₀ A.isUnit_Δ.ne_zero
    rw [←ha.disc,←map_mul,he,hw.disc,ha.disc,he]
  let F := X^12 - Polynomial.C ((C.u : K)^12)
  have hF : F.Monic := monic_X_pow_sub_C _ (by decide)
  have hd : F.natDegree ≤ 12 := (natDegree_sub_le _ _).trans (by simp)
  apply fixed_factorial σ hF.ne_zero hd
  intro i
  rw [IsRoot.def]
  simp only [F,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,←map_pow]
  exact power_fixed σ hu i

private theorem fix_rest [CharZero K] (h : C • W = A)
    (ha : FixedEquation σ A) (hw : FixedEquation σ W) (hu : σ (C.u : K) = C.u) :
    FixedChange σ C := by
  have h₁ : (C.u : K) * A.a₁ = W.a₁ + 2*C.s := by
    rw [←h,variableChange_a₁,←mul_assoc,C.u.mul_inv,one_mul]
  have h₂ : (C.u : K)^2 * A.b₂ = W.b₂ + 12*C.r := by
    rw [←h,variableChange_b₂,←mul_assoc,←mul_pow,C.u.mul_inv,one_pow,one_mul]
  have h₃ : (C.u : K)^3 * A.a₃ = W.a₃ + C.r * W.a₁ + 2*C.t := by
    rw [←h,variableChange_a₃,←mul_assoc,←mul_pow,C.u.mul_inv,one_pow,one_mul]
  have hr : σ C.r = C.r := by
    have he := congrArg σ h₂
    rw [map_mul,map_pow,hu,ha.two,h₂,map_add,hw.two,map_mul,map_ofNat] at he
    exact (mul_left_cancel₀ (by norm_num : (12:K) ≠ 0) (add_left_cancel he)).symm
  refine ⟨hu,hr,?_,?_⟩
  · have he := congrArg σ h₁
    rw [map_mul,hu,ha.one,h₁,map_add,hw.one,map_mul,map_ofNat] at he
    exact (mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) (add_left_cancel he)).symm
  · have he := congrArg σ h₃
    rw [map_mul,map_pow,hu,ha.three,h₃,map_add,map_add,hw.three,map_mul,hr,hw.one,
      map_mul,map_ofNat] at he
    exact (mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) (add_left_cancel he)).symm

theorem fixed_change [CharZero K] [A.IsElliptic] (h : C • W = A)
    (ha : FixedEquation σ A) (hw : FixedEquation σ W) :
    FixedChange (σ ^ Nat.factorial 12) C :=
  fix_rest h (ha.pow _) (hw.pow _) (fix_scale h ha hw)

end MazurLocal.GoodInertia

end
end FrobChange

section GoodInertiaAffine

/-!
An inertia element acts on integral abscissae of a good model by an
affine transformation modulo the open unit ball. The sixth power of
the linear part is trivial by the discriminant identity. We work with
differences, so neither the original abscissa nor the translation in
the change of variables has to be integral.
-/

namespace MazurLocal.GoodInertia

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

/-- Iterating a congruence on differences. -/
private theorem step_pow (z : ℕ → K) (d : K) (hd : v d ≤ 1)
    (hstep : ∀ i j : ℕ, v (d * (z (i+1) - z (j+1)) - (z i - z j)) < 1)
    (i j n : ℕ) :
    v (d ^ n * (z (i+n) - z (j+n)) - (z i - z j)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have small : v (d ^ n * (d * (z (i+n+1) - z (j+n+1)) - (z (i+n) - z (j+n)))) < 1 := by
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hd)).trans_lt (hstep _ _)
    change v (d ^ (n+1) * (z (i+n+1) - z (j+n+1)) - (z i - z j)) < 1
    rw [pow_succ]
    convert v.map_add_lt small ih using 2
    ring

/-- A translation in the residue field is killed by the residue characteristic. -/
private theorem translation (z : ℕ → K) (hz : ∀ n, v (z n) ≤ 1)
    (hstep : ∀ i j : ℕ, v ((z (i+6) - z (j+6)) - (z i - z j)) < 1)
    {ℓ : ℕ} (hℓ : v (ℓ : K) < 1) :
    v (z (6*ℓ) - z 0) < 1 := by
  have aux (n : ℕ) : v ((z (6*n) - z 0) - (n : K) * (z 6 - z 0)) < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep (6*n) 0
      rw [zero_add] at hs
      rw [Nat.mul_succ, Nat.cast_succ]
      convert v.map_add_lt hs ih using 2
      ring
  have small : v ((ℓ : K) * (z 6 - z 0)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (v.map_sub_le (hz 6) (hz 0))).trans_lt hℓ
  simpa only [sub_add_cancel] using v.map_add_lt (aux ℓ) small

/-- The affine change is x ↦ a*x+c, with good discriminant a^6*D.
The element D is fixed by the automorphism of the ground field extension. -/
theorem abscissa {B : Type} [Field B] [Algebra B K] (σ : K ≃ₐ[B] K)
    (hσ : ∀ y : K, v y ≤ 1 → v (σ y - y) < 1)
    {ℓ : ℕ} (hℓ : v (ℓ : K) < 1)
    {a c D x : K} (ha : a ≠ 0) (hD : σ D = D) (hΔ : v (a ^ 6 * D) = 1)
    (hz : ∀ n : ℕ, v (a * (σ ^ n) x + c) ≤ 1) :
    v ((a * (σ ^ (6*ℓ)) x + c) - (a * x + c)) < 1 := by
  let z (n : ℕ) := a * (σ ^ n) x + c
  let d := σ a / a
  have h6 : v (d ^ 6 - 1) < 1 := by
    have eq : d ^ 6 * (a ^ 6 * D) = σ (a ^ 6 * D) := by
      rw [map_mul, map_pow, hD, ← mul_assoc, ← mul_pow, show d * a = σ a from div_mul_cancel₀ _ ha]
    have h := hσ (a ^ 6 * D) hΔ.le
    rw [← eq, ← sub_one_mul, map_mul, hΔ, mul_one] at h
    exact h
  have hd : v d ≤ 1 := by
    have hl : v (d ^ 6 - 1) < v 1 := by rwa [map_one]
    have h := v.map_eq_of_sub_lt hl
    rw [map_pow, map_one] at h
    exact le_of_not_gt fun he => (one_lt_pow₀ he (by decide : 6 ≠ 0)).ne h.symm
  have step (i j : ℕ) : v (d * (z (i+1) - z (j+1)) - (z i - z j)) < 1 := by
    have eq : d * (z (i+1) - z (j+1)) = σ (z i - z j) := by
      dsimp only [z]
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub,
        ← mul_assoc, show d * a = σ a from div_mul_cancel₀ _ ha, map_mul, map_sub,
        pow_succ', pow_succ']
      rfl
    rw [eq]
    exact hσ _ (v.map_sub_le (hz i) (hz j))
  have six (i j : ℕ) : v ((z (i+6) - z (j+6)) - (z i - z j)) < 1 := by
    have small : v ((d ^ 6 - 1) * (z (i+6) - z (j+6))) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (v.map_sub_le (hz _) (hz _))).trans_lt h6
    convert v.map_sub_lt (step_pow v z d hd step i j 6) small using 2
    ring
  have e0 : z 0 = a * x + c := by
    dsimp only [z]
    rw [pow_zero]
    rfl
  have h := translation v z hz six hℓ
  rw [e0] at h
  exact h

end MazurLocal.GoodInertia

end GoodInertiaAffine

section GoodInertiaCore

/-!
Potentially good reduction and prime-power torsion. A basis supplies
a finite subgroup with p-power cardinality on the good model. The
affine calculation on its reduced abscissae is valid at 2 and 3 too.
-/

open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine MazurTate
noncomputable section
namespace MazurLocal.GoodInertia

variable {p n ℓ : ℕ}

section Torsion

variable {G A : Type} [AddCommGroup G] [AddCommGroup A] {R T : G}

/-- Only the containment in a finite p-group is needed; the exact
cardinality of the full torsion subgroup is immaterial. -/
theorem torsion_group (hp : p.Prime) (h : LineBasis (p^n) R T) (f : G →+ A) :
    ∃ H : AddSubgroup A, (∃ k : ℕ, Nat.card H = p^k) ∧
      ∀ X : G, p^n • X = 0 → f X ∈ H := by
  let S := AddSubgroup.zmultiples (f T)
  let U := AddSubgroup.zmultiples (f R)
  let g : S × U →+ A := S.subtype.coprod U.subtype
  have hS : Nat.card S ∣ p^n := by
    rw [show Nat.card S = addOrderOf (f T) from Nat.card_zmultiples _]
    exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, h.killed, map_zero])
  have hU : Nat.card U ∣ p^n := by
    rw [show Nat.card U = addOrderOf (f R) from Nat.card_zmultiples _]
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul, ← h.order, addOrderOf_nsmul_eq_zero, map_zero]
  have hd : Nat.card g.range ∣ p^(n+n) := by
    refine (AddSubgroup.card_range_dvd g).trans ?_
    rw [Nat.card_prod, pow_add]
    exact mul_dvd_mul hS hU
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨g.range, ⟨k, hk⟩, ?_⟩
  intro X hx
  obtain ⟨i, j, he⟩ := h.span X hx
  refine ⟨(⟨i • f T, AddSubgroup.mem_zmultiples_iff.mpr ⟨i, rfl⟩⟩,
    ⟨j • f R, AddSubgroup.mem_zmultiples_iff.mpr ⟨j, rfl⟩⟩), ?_⟩
  change i • f T + j • f R = f X
  rw [he, map_add, map_zsmul, map_zsmul]

theorem long_of_card (hp : p.Prime) (hlarge : 11 ≤ p) {H : AddSubgroup A}
    {k : ℕ} (hk : Nat.card H = p^k) : FiveOrbit.Long H := by
  intro X hX hn
  have hd : addOrderOf X ∣ p^k := by
    rw [← hk, ← Nat.card_zmultiples]
    exact AddSubgroup.card_dvd_of_le (AddSubgroup.zmultiples_le.mpr hX)
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hi0 : i ≠ 0 := by
    intro e
    rw [e, pow_zero] at hi
    exact hn (AddMonoid.addOrderOf_eq_one_iff.mp hi)
  rw [hi]
  exact hlarge.trans (Nat.le_self_pow hi0 p)

end Torsion

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [CharZero K] [IsAlgClosed K] [DecidableEq K]

/-- Retain the coefficient of x, not just the existence of an isomorphism:
its sixth power rescales the discriminant. -/
theorem goodEquiv (A : WeierstrassCurve K) [A.IsElliptic] (hj : v A.j ≤ 1) :
    ∃ W : WeierstrassCurve K, ∃ _ : W.IsElliptic, Good v W ∧
      ∃ f : A.toAffine.Point ≃+ W.toAffine.Point, ∃ a c : K, a ≠ 0 ∧
      a^6 * A.Δ = W.Δ ∧
      ∀ P : A.toAffine.Point, P ≠ 0 → FiveOrbit.X (f P) = a * FiveOrbit.X P + c := by
  obtain ⟨W, hW, hg, he⟩ := good_model v hj
  obtain ⟨C, hc⟩ := exists_variableChange_of_j_eq W A he
  clear hj he
  subst A
  refine ⟨W, hW, hg, Point.equivVariableChange W C, (C.u : K)^2, C.r,
    pow_ne_zero _ C.u.ne_zero, ?_, ?_⟩
  · rw [variableChange_Δ, ← pow_mul, show 2 * 6 = (12 : ℕ) by decide,
      ← mul_assoc, ← mul_pow, C.u.mul_inv, one_pow, one_mul]
  · intro P hn
    cases P with
    | zero => exact (hn rfl).elim
    | some => rfl

variable {B : Type} [Field B] [Algebra B K]
    {E : WeierstrassCurve B} [E.IsElliptic]
    {R T : (E.toAffine.baseChange K).Point}

/-- The sixth power followed by the residue characteristic fixes the
abscissa, hence sends each point to itself or its negative. -/
theorem sign (hp : p.Prime) (hlarge : 11 ≤ p) (hu : v (p : K) = 1)
    (hℓ : v (ℓ : K) < 1) (hj : v (algebraMap B K E.j) ≤ 1)
    (h : LineBasis (p^n) R T)
    (σ : K ≃ₐ[B] K) (hσ : ∀ y : K, v y ≤ 1 → v (σ y - y) < 1)
    (P : (E.toAffine.baseChange K).Point) (hP : p^n • P = 0) :
    Point.map (W' := E.toAffine) (σ ^ (6*ℓ)).toAlgHom P = P ∨
      Point.map (W' := E.toAffine) (σ ^ (6*ℓ)).toAlgHom P = -P := by
  by_cases hzero : P = 0
  · exact Or.inl (by rw [hzero, map_zero])
  obtain ⟨W, hW, hg, f, a, c, ha, hdisc, hx⟩ :=
    goodEquiv v (E.map (algebraMap B K)) (by rw [WeierstrassCurve.map_j]; exact hj)
  obtain ⟨H, ⟨k,hk⟩, hmem⟩ := torsion_group hp h f.toAddMonoidHom
  let : Finite H := Nat.finite_of_card_ne_zero (by rw [hk]; exact (pow_pos hp.pos k).ne')
  have hl := long_of_card hp hlarge hk
  have hunit : v (Nat.card H : K) = 1 := by rw [hk, Nat.cast_pow, map_pow, hu, one_pow]
  let Y (i : ℕ) := Point.map (W' := E.toAffine) (σ ^ i).toAlgHom P
  have hY (i : ℕ) : Y i ≠ 0 :=
    (map_ne_zero_iff _ (Point.map_injective (W' := E.toAffine) (σ ^ i).toAlgHom)).mpr hzero
  have hYm (i : ℕ) : f (Y i) ∈ H :=
    hmem _ (by dsimp only [Y]; rw [← map_nsmul, hP, map_zero])
  have hX (i : ℕ) : FiveOrbit.X (f (Y i)) = a * (σ ^ i) (FiveOrbit.X P) + c := by
    rw [hx _ (hY i)]
    have eq : FiveOrbit.X (Y i) = (σ ^ i) (FiveOrbit.X P) := by
      unfold Y
      cases P with
      | zero => exact (map_zero _).symm
      | some => rfl
    exact congrArg (fun z : K => a * z + c) eq
  have hb (i : ℕ) : v (a * (σ ^ i) (FiveOrbit.X P) + c) ≤ 1 := by
    rw [← hX]
    exact good_X_integral v H hl hunit hg.coeff _ (hYm i)
      ((map_ne_zero_iff f f.injective).mpr (hY i))
  have hd : σ (E.map (algebraMap B K)).Δ = (E.map (algebraMap B K)).Δ := by
    rw [WeierstrassCurve.map_Δ, σ.commutes]
  have hs := abscissa v σ hσ hℓ (x := FiveOrbit.X P) (c := c) ha hd
    (by rw [hdisc]; exact hg.disc) hb
  let Q := Y (6*ℓ)
  change Q = P ∨ Q = -P
  by_contra! hne
  have eq := good_X_apart v H hl hunit hg (f Q) (hYm _) (f P) (hmem P hP)
    ((map_ne_zero_iff f f.injective).mpr (hY _))
    ((map_ne_zero_iff f f.injective).mpr hzero)
    (fun e => hne.1 (f.injective e))
    (fun e => hne.2 (f.injective (e.trans (map_neg f P).symm)))
  change v (FiveOrbit.X (f (Y (6*ℓ))) - FiveOrbit.X (f P)) = 1 at eq
  rw [hX, hx P hzero] at eq
  exact hs.ne eq

/-- A single exponent works on the entire torsion group, including in
residue characteristic two or three. -/
theorem fixed (hp : p.Prime) (hlarge : 11 ≤ p) (hu : v (p : K) = 1)
    (hℓ : v (ℓ : K) < 1) (hj : v (algebraMap B K E.j) ≤ 1)
    (h : LineBasis (p^n) R T)
    (σ : K ≃ₐ[B] K) (hσ : ∀ y : K, v y ≤ 1 → v (σ y - y) < 1)
    (P : (E.toAffine.baseChange K).Point) (hP : p^n • P = 0) :
    Point.map (W' := E.toAffine) (σ ^ (12*ℓ)).toAlgHom P = P := by
  let τ := σ ^ (6*ℓ)
  let g := Point.map (W' := E.toAffine) τ.toAlgHom
  have hg : Point.map (W' := E.toAffine) (σ ^ (12*ℓ)).toAlgHom P = g (g P) := by
    rw [show 12*ℓ = 6*ℓ + 6*ℓ by omega, pow_add]
    cases P <;> rfl
  rw [hg]
  have hs : g P = P ∨ g P = -P := sign v hp hlarge hu hℓ hj h σ hσ P hP
  rcases hs with e | e
  · rw [e, e]
  · rw [e, map_neg, e, neg_neg]

end MazurLocal.GoodInertia

end
end GoodInertiaCore

section GoodInertiaPoints

/-!
Coordinatewise specialization on an integral Weierstrass equation.
The input maps are the inclusion in the fraction field and the residue
map. Working with the graph keeps all choices of integral lifts local.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace MazurLocal.GoodInertia

variable {O K k : Type} [CommRing O] [Field K] [Field k]
    (W : Affine O) [W.IsElliptic] (i : O →+* K) (π : O →+* k)

/-- A common lift of two affine points, or the two points at infinity. -/
def Red (P : (W.map i).Point) (Q : (W.map π).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ x y : O, ∃ h : W.Equation x y,
    P = Point.mk (h.map i) ∧ Q = Point.mk (h.map π)

namespace Red

variable {W i π} {P Q : (W.map i).Point} {P' Q' : (W.map π).Point}

theorem zero : Red W i π 0 0 := Or.inl ⟨rfl, rfl⟩

theorem mk {x y : O} (h : W.Equation x y) :
    Red W i π (Point.mk (h.map i)) (Point.mk (h.map π)) :=
  Or.inr ⟨x, y, h, rfl, rfl⟩

theorem eq_zero_iff (h : Red W i π P P') : P' = 0 ↔ P = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a,b,he,rfl,rfl⟩
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Point.some_ne_zero _) (Point.some_ne_zero _)

theorem unique (h : Red W i π P P') (hi : Function.Injective i)
    (g : Red W i π P Q') : P' = Q' := by
  rcases h with ⟨hp, hp'⟩ | ⟨a,b,e,rfl,rfl⟩
  · exact hp'.trans ((g.eq_zero_iff).mpr hp).symm
  rcases g with ⟨hp, _⟩ | ⟨c,d,u,eq,rfl⟩
  · exact (Point.some_ne_zero _ hp).elim
  have hxy : i a = i c ∧ i b = i d := Point.some.inj eq
  rw [Point.mk, Point.mk, Point.some.injEq]
  exact ⟨congrArg π (hi hxy.1), congrArg π (hi hxy.2)⟩

private theorem mk_neg {x y : O} (h : W.Equation x y) (f : O →+* K) :
    -Point.mk (h.map f) = Point.mk (((equation_neg ..).mpr h).map f) := by
  rw [Point.mk, Point.mk, Point.neg_some, Point.some.injEq]
  exact ⟨rfl, map_negY f x y⟩

theorem neg (h : Red W i π P P') : Red W i π (-P) (-P') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a,b,e,rfl,rfl⟩
  · simpa only [neg_zero] using (zero (W := W) (i := i) (π := π))
  exact Or.inr ⟨a, W.negY a b, (equation_neg ..).mpr e, mk_neg e i, mk_neg e π⟩

/-- A secant with unit denominator has the same slope formula after
applying either ring homomorphism. -/
private theorem chord [DecidableEq K] (f : O →+* K) {x y u w t : O}
    (h : W.Equation x y) (g : W.Equation u w)
    (hd : IsUnit (x-u)) (ht : t * (x-u) = y-w) :
    ∃ e : (W.map f).Equation (f (W.addX x u t)) (f (W.addY x u y t)),
      Point.mk (h.map f) + Point.mk (g.map f) = Point.mk e := by
  have hn : f x ≠ f u := sub_ne_zero.mp (by rw [← map_sub]; exact (hd.map f).ne_zero)
  have hs : (W.map f).slope (f x) (f u) (f y) (f w) = f t := by
    rw [slope_of_X_ne hn]
    apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
    rw [← map_sub, ← map_sub, ← map_mul, ht]
  have e := equation_add (h.map f) (g.map f) (fun he => hn he.1)
  rw [hs, map_addX, map_addY] at e
  refine ⟨e, ?_⟩
  unfold Point.mk
  rw [Point.add_of_X_ne hn, Point.some.injEq, hs, map_addX, map_addY]
  exact ⟨rfl, rfl⟩

theorem add_mk [DecidableEq K] [DecidableEq k] (hi : Function.Injective i)
    {x y u w : O} (e : W.Equation x y) (g : W.Equation u w)
    (hd : IsUnit (x-u)) :
    Red W i π (Point.mk (e.map i) + Point.mk (g.map i))
      (Point.mk (e.map π) + Point.mk (g.map π)) := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp hd
  let t := (y-w) * b
  have ht : t * (x-u) = y-w := by rw [show t = (y-w) * b from rfl, mul_assoc, hb, mul_one]
  obtain ⟨h, hk⟩ := chord i e g hd ht
  obtain ⟨_, hr⟩ := chord π e g hd ht
  have he : W.Equation (W.addX x u t) (W.addY x u y t) :=
    (W.map_equation hi _ _).mp h
  exact Or.inr ⟨_, _, he, hk, hr⟩

end Red
end MazurLocal.GoodInertia

end
end GoodInertiaPoints

section GoodInertiaReduction

/-!
On an integral model with unit discriminant, prime-to-residue-characteristic
torsion specializes injectively. Doubling follows from the secant through
2P and -P. Thus no tangent formula in the residue field is required.
-/

open scoped Classical
open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
namespace MazurLocal.GoodInertia

section Group

variable {A D : Type} [AddCommGroup A] [AddCommGroup D]

/-- Extend the secant law to doubling and opposite points. -/
private theorem add_of_secants (f : A → D) (hz : f 0 = 0)
    (hn : ∀ P, f (-P) = -f P)
    (hl : ∀ P : A, P ≠ 0 → 2 • P ≠ 0 ∧ 3 • P ≠ 0)
    (hs : ∀ P Q : A, P ≠ 0 → Q ≠ 0 → P ≠ Q → P ≠ -Q → f (P+Q) = f P + f Q)
    (P Q : A) : f (P+Q) = f P + f Q := by
  by_cases hp : P = 0
  · rw [hp, zero_add, hz, zero_add]
  by_cases hq : Q = 0
  · rw [hq, add_zero, hz, add_zero]
  by_cases ho : P = -Q
  · rw [ho, neg_add_cancel, hz, hn, neg_add_cancel]
  by_cases he : P = Q
  · subst Q
    have h₂ := (hl P hp).1
    have h₃ := (hl P hp).2
    have ne : 2 • P ≠ -P := by
      intro e
      apply h₃
      rw [show 3 = 2 + (1 : ℕ) by decide, succ_nsmul, e, neg_add_cancel]
    have no : 2 • P ≠ -(-P) := by
      rw [neg_neg, two_smul]
      exact fun e => hp (add_right_cancel (e.trans (zero_add P).symm))
    have h := hs (2 • P) (-P) h₂ (neg_ne_zero.mpr hp) ne no
    rw [two_smul, add_neg_cancel_right, hn, ← sub_eq_add_neg] at h
    exact sub_eq_iff_eq_add.mp h.symm
  exact hs P Q hp hq he ho

end Group

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (W : Affine v.integer) [W.IsElliptic]

/-- The generic and special fibres of a single Weierstrass equation. -/
abbrev generic := W.map v.integer.subtype
abbrev special := W.map (residue v.integer)
abbrev Reduces := Red W v.integer.subtype (residue v.integer)

theorem generic_good : Good v (generic v W) := by
  refine ⟨bounded_of_integral v W.a₁.property W.a₂.property W.a₃.property
    W.a₄.property W.a₆.property, ?_⟩
  change v (W.map v.integer.subtype).Δ = 1
  rw [WeierstrassCurve.map_Δ]
  exact (Valuation.integer.integers v).one_of_isUnit W.isUnit_Δ

variable [DecidableEq K]
    {H : AddSubgroup (generic v W).Point} [Finite H]
    (hl : FiveOrbit.Long H) (hu : v (Nat.card H : K) = 1)

include hl hu in
theorem reduces_exists (P : H) : ∃ Q : (special v W).Point, Reduces v W P.val Q := by
  obtain ⟨P, hP⟩ := P
  cases P with
  | zero => exact ⟨0, Red.zero⟩
  | some x y e =>
    have hx : v x ≤ 1 := good_X_integral v H hl hu (generic_good v W).coeff
      _ hP (Point.some_ne_zero e)
    have hy : v y ≤ 1 := good_Y_integral v H hl hu W.a₁.property W.a₂.property
      W.a₃.property W.a₄.property W.a₆.property _ hP (Point.some_ne_zero e)
    let a : v.integer := ⟨x, hx⟩
    let b : v.integer := ⟨y, hy⟩
    have h : W.Equation a b :=
      (W.map_equation (f := v.integer.subtype) (fun _ _ h => Subtype.ext h) a b).mp e.1
    exact ⟨Point.mk (h.map (residue v.integer)), Red.mk h⟩

include hl hu in
theorem reduces_add_of_apart {P Q : H} {P' Q' : (special v W).Point}
    (hP : Reduces v W P.val P') (hQ : Reduces v W Q.val Q')
    (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P ≠ Q) (hopp : P ≠ -Q) :
    Reduces v W (P.val + Q.val) (P' + Q') := by
  have hp0 : P.val ≠ 0 := fun h => hp (Subtype.ext h)
  have hq0 : Q.val ≠ 0 := fun h => hq (Subtype.ext h)
  have he := good_X_apart v H hl hu (generic_good v W) P.val P.property Q.val Q.property
    hp0 hq0 (fun h => hne (Subtype.ext h)) (fun h => hopp (Subtype.ext h))
  rcases hP with ⟨hz, _⟩ | ⟨a,b,e,h₁,rfl⟩
  · exact (hp0 hz).elim
  rcases hQ with ⟨hz, _⟩ | ⟨c,d,g,h₂,rfl⟩
  · exact (hq0 hz).elim
  rw [h₁, h₂] at he ⊢
  have hd : IsUnit (a-c) := (Valuation.integer.integers v).isUnit_of_one' (x := a-c) he
  exact Red.add_mk (fun _ _ h => Subtype.ext h) e g hd

/-- The specialization homomorphism on any finite long subgroup of unit order. -/
def specialize (hl : FiveOrbit.Long H) (hu : v (Nat.card H : K) = 1) :
    H →+ (special v W).Point := by
  choose f hf using reduces_exists v W hl hu
  have hi : Function.Injective v.integer.subtype := fun _ _ h => Subtype.ext h
  have hz : f 0 = 0 := (hf 0).eq_zero_iff.mpr rfl
  have hn (P : H) : f (-P) = -f P := (hf (-P)).unique hi (hf P).neg
  have ht (P : H) (hp : P ≠ 0) : 2 • P ≠ 0 ∧ 3 • P ≠ 0 := by
    have h : 11 ≤ addOrderOf P.val := hl P.val P.property (fun e => hp (Subtype.ext e))
    have h' : 11 ≤ addOrderOf P := by
      rw [← addOrderOf_injective H.subtype H.subtype_injective P]
      exact h
    exact ⟨FiveOrbit.alive h' (by decide) (by decide),
      FiveOrbit.alive h' (by decide) (by decide)⟩
  refine { toFun := f, map_zero' := hz, map_add' := add_of_secants f hz hn ht ?_ }
  intro P Q hp hq he ho
  exact (hf (P+Q)).unique hi (reduces_add_of_apart v W hl hu (hf P) (hf Q) hp hq he ho)

theorem specialize_spec (P : H) : Reduces v W P.val (specialize v W hl hu P) :=
  (reduces_exists v W hl hu P).choose_spec

theorem specialize_injective : Function.Injective (specialize v W hl hu) := by
  intro P Q h
  apply sub_eq_zero.mp
  have he : specialize v W hl hu (P-Q) = 0 := by rw [map_sub, h, sub_self]
  exact Subtype.ext ((specialize_spec v W hl hu (P-Q)).eq_zero_iff.mp he)

end MazurLocal.GoodInertia

end
end GoodInertiaReduction

section GoodInertiaModel

/-!
An integral equation with prescribed integral j and invertible discriminant.
The two root estimates follow Workbench.PotentialGood.good_two and good_odd.
Here the five coefficients are retained in the valuation ring itself, so
both fibres and the reduction of j can be used without extracting data
from a bound on the Kummer coefficients.
-/

open WeierstrassCurve IsLocalRing
noncomputable section
namespace MazurLocal.GoodInertia

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {j : K}

private theorem of_coefficients (W : WeierstrassCurve v.integer) (A : WeierstrassCurve K)
    (hW : W.map v.integer.subtype = A)
    (hd : v A.Δ = 1) (hc : A.c₄^3 = j * A.Δ) :
    ∃ _ : W.IsElliptic, v.integer.subtype W.j = j := by
  have hu : v (v.integer.subtype W.Δ) = 1 := by rw [← map_Δ, hW, hd]
  have hE : W.IsElliptic :=
    W.isElliptic_iff.mpr ((Valuation.integer.integers v).isUnit_of_one' (x := W.Δ) hu)
  have he : (W.map v.integer.subtype).c₄^3 = j * (W.map v.integer.subtype).Δ := by
    rw [hW, hc]
  refine ⟨hE, (map_j W v.integer.subtype).symm.trans ?_⟩
  have hn := (W.map v.integer.subtype).isUnit_Δ.ne_zero
  rw [j_eq, he, mul_left_comm, inv_mul_cancel₀ hn, mul_one]

def twoCurve {R : Type} [CommRing R] (x : R) : WeierstrassCurve R := ⟨x,0,1,0,0⟩
def oddCurve {R : Type} [CommRing R] (x : R) : WeierstrassCurve R := ⟨0,x,0,-1,0⟩

variable [CharZero K]

theorem model_two_at (hj : v j ≤ 1) (h2 : v 2 < 1) {x y : K}
    (he : y*(y-24)^3 = j*(y-27)) (hx : x^3 = y) :
    ∃ a : v.integer, ∃ _ : (twoCurve a).IsElliptic,
      a.val = x ∧ v.integer.subtype (twoCurve a).j = j ∧ v (y-27) = 1 := by
  have h3 : v 3 = 1 := by
    rw [show (3:K) = 1 + 2 by norm_num, v.map_add_eq_of_lt_left (by rwa [map_one]),map_one]
  have h24 : v 24 < 1 := by
    rw [show (24:K) = 2 * 12 by norm_num,map_mul]
    exact (mul_le_of_le_one_right zero_le (by simpa using nat_bound v 12)).trans_lt h2
  have h27 : v 27 = 1 := by rw [show (27:K) = 3^3 by norm_num,map_pow,h3,one_pow]
  have hy : v y ≤ 1 := by
    by_contra! ht
    have hv := congrArg v he
    rw [map_mul,map_pow,v.map_sub_eq_of_lt_left (h24.trans ht),map_mul,
      v.map_sub_eq_of_lt_left (h27.trans_lt ht)] at hv
    exact (mul_lt_mul_of_pos_left (one_lt_pow₀ ht (by decide : 3 ≠ 0))
      (zero_lt_one.trans ht) |>.trans_le hv.le).not_ge
        (by rw [mul_one];exact mul_le_of_le_one_left zero_le hj)
  have hΔ : v (y-27) = 1 := by
    refine (v.map_sub_le hy h27.le).eq_or_lt.resolve_right fun h => ?_
    have uy : v y = 1 := by
      rw [show y = (y-27)+27 by ring,v.map_add_eq_of_lt_right (h.trans_eq h27.symm),h27]
    have hv := congrArg v he
    rw [map_mul,map_pow,v.map_sub_eq_of_lt_left (h24.trans_eq uy.symm),uy,one_pow,one_mul,
      map_mul] at hv
    exact ((mul_le_of_le_one_left zero_le hj).trans_lt h).ne hv.symm
  have ux : v x ≤ 1 := le_of_pow v (hx.symm ▸ hy : v (x^3) ≤ 1) (by decide : 3 ≠ 0)
  let A : WeierstrassCurve K := ⟨x,0,1,0,0⟩
  have hd : A.Δ = y-27 := by
    rw [← hx]
    simp [A, Δ, b₂, b₄, b₆, b₈] <;> ring
  have hc : A.c₄ = x*(y-24) := by
    rw [← hx]
    simp [A, c₄, b₂, b₄] <;> ring
  let a : v.integer := ⟨x,ux⟩
  obtain ⟨hW, hw⟩ := of_coefficients v (j := j) (twoCurve a) A rfl
    (by rwa [hd]) (by rw [hc, hd, mul_pow, hx, he])
  exact ⟨a, hW, rfl, hw, hΔ⟩

theorem model_odd_at (hj : v j ≤ 1) (h2 : v 2 = 1) {x y : K}
    (he : 256*(y+3)^3 = j*(y+4)) (hx : x^2 = y) :
    ∃ a : v.integer, ∃ _ : (oddCurve a).IsElliptic,
      a.val = x ∧ v.integer.subtype (oddCurve a).j = j ∧ v (y+4) = 1 := by
  have h3 : v 3 ≤ 1 := by simpa using nat_bound v 3
  have h4 : v 4 = 1 := by rw [show (4:K) = 2^2 by norm_num,map_pow,h2,one_pow]
  have h16 : v 16 = 1 := by rw [show (16:K) = 2^4 by norm_num,map_pow,h2,one_pow]
  have h256 : v 256 = 1 := by rw [show (256:K) = 2^8 by norm_num,map_pow,h2,one_pow]
  have hy : v y ≤ 1 := by
    by_contra! ht
    have hv := congrArg v he
    rw [map_mul,h256,one_mul,map_pow,v.map_add_eq_of_lt_left (h3.trans_lt ht),map_mul,
      v.map_add_eq_of_lt_left (h4.trans_lt ht)] at hv
    have hh : v y < v y ^ 3 := by
      rw [show 3 = (1:ℕ)+2 by decide,pow_add,pow_one]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans ht) (one_lt_pow₀ ht (by decide))
    exact hh.not_ge (hv.le.trans (mul_le_of_le_one_left zero_le hj))
  have hΔ : v (y+4) = 1 := by
    refine (v.map_add_le hy h4.le).eq_or_lt.resolve_right fun h => ?_
    have uy : v (y+3) = 1 := by
      rw [show y+3 = (y+4)-1 by ring,v.map_sub_eq_of_lt_right (by rwa [map_one]),map_one]
    have hv := congrArg v he
    rw [map_mul,h256,one_mul,map_pow,uy,one_pow,map_mul] at hv
    exact ((mul_le_of_le_one_left zero_le hj).trans_lt h).ne hv.symm
  have ux : v x ≤ 1 := le_of_pow v (hx.symm ▸ hy : v (x^2) ≤ 1) (by decide : 2 ≠ 0)
  let A : WeierstrassCurve K := ⟨0,x,0,-1,0⟩
  have hd : A.Δ = 16*(y+4) := by
    rw [← hx]
    simp [A, Δ, b₂, b₄, b₆, b₈] <;> ring
  have hc : A.c₄ = 16*(y+3) := by
    rw [← hx]
    simp [A, c₄, b₂, b₄] <;> ring
  let a : v.integer := ⟨x,ux⟩
  have hrel : A.c₄^3 = j * A.Δ := by
    rw [hc, hd]
    linear_combination 16 * he
  obtain ⟨hW, hw⟩ := of_coefficients v (oddCurve a) A rfl
    (by rw [hd, map_mul, h16, hΔ, one_mul]) hrel
  exact ⟨a, hW, rfl, hw, hΔ⟩

/-- Together with map_j this identifies both j-invariants, without
requiring j or j - 1728 to be a unit. -/
theorem integral_model [IsAlgClosed K] (hj : v j ≤ 1) :
    ∃ W : WeierstrassCurve v.integer, ∃ _ : W.IsElliptic,
      v.integer.subtype W.j = j ∧
      (W.map (residue v.integer)).j = residue v.integer (⟨j, hj⟩ : v.integer) := by
  have h2 : v 2 ≤ 1 := by simpa using nat_bound v 2
  obtain ⟨W, hW, he⟩ : ∃ W : WeierstrassCurve v.integer, ∃ _ : W.IsElliptic,
      v.integer.subtype W.j = j := by
    rcases h2.eq_or_lt with h | h
    · obtain ⟨y,he⟩ := root_odd j
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) (by decide)
      obtain ⟨a,hW,_,hw,_⟩ := model_odd_at v hj h he hx
      exact ⟨oddCurve a,hW,hw⟩
    · obtain ⟨y,he⟩ := root_two j
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 3) (by decide)
      obtain ⟨a,hW,_,hw,_⟩ := model_two_at v hj h he hx
      exact ⟨twoCurve a,hW,hw⟩
  exact ⟨W, hW, he, (map_j W (residue v.integer)).trans
    (congrArg (residue v.integer) (Subtype.ext he))⟩

end MazurLocal.GoodInertia

end
end GoodInertiaModel

section GoodInertiaTorsion

/-!
Specialization on all p-power torsion. Only the subgroup generated
by two points needs to be finite. Uniqueness of coordinate reduction
makes the maps on these subgroups agree.
-/

open scoped Classical
open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
namespace MazurLocal.GoodInertia

variable {p n : ℕ}

private theorem pair_group {A : Type} [AddCommGroup A] (hp : p.Prime)
    {P Q : A} (hP : p^n • P = 0) (hQ : p^n • Q = 0) :
    ∃ H : AddSubgroup A, (∃ k : ℕ, Nat.card H = p^k) ∧ P ∈ H ∧ Q ∈ H := by
  let S := AddSubgroup.zmultiples P
  let T := AddSubgroup.zmultiples Q
  let g : S × T →+ A := S.subtype.coprod T.subtype
  have hd : Nat.card g.range ∣ p^(n+n) := by
    refine (AddSubgroup.card_range_dvd g).trans ?_
    rw [Nat.card_prod, pow_add, show Nat.card S = addOrderOf P from Nat.card_zmultiples _,
      show Nat.card T = addOrderOf Q from Nat.card_zmultiples _]
    exact mul_dvd_mul (addOrderOf_dvd_of_nsmul_eq_zero hP) (addOrderOf_dvd_of_nsmul_eq_zero hQ)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨g.range, ⟨k, hk⟩, ⟨(⟨P, AddSubgroup.mem_zmultiples P⟩, 0), add_zero P⟩,
    ⟨(0, ⟨Q, AddSubgroup.mem_zmultiples Q⟩), zero_add Q⟩⟩

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (W : Affine v.integer) [W.IsElliptic] [DecidableEq K]

private theorem pair_reduces (hp : p.Prime) (hlarge : 11 ≤ p) (hu : v (p : K) = 1)
    {P Q : (generic v W).Point} (hP : p^n • P = 0) (hQ : p^n • Q = 0) :
    ∃ P' Q' : (special v W).Point, Reduces v W P P' ∧ Reduces v W Q Q' ∧
      Reduces v W (P+Q) (P'+Q') := by
  obtain ⟨H, ⟨k,hk⟩, hm, hm'⟩ := pair_group hp hP hQ
  let : Finite H := Nat.finite_of_card_ne_zero (by rw [hk]; exact (pow_pos hp.pos k).ne')
  have hl := long_of_card hp hlarge hk
  have hunit : v (Nat.card H : K) = 1 := by rw [hk, Nat.cast_pow, map_pow, hu, one_pow]
  let X : H := ⟨P,hm⟩
  let Y : H := ⟨Q,hm'⟩
  refine ⟨_, _, specialize_spec v W hl hunit X, specialize_spec v W hl hunit Y, ?_⟩
  rw [← map_add]
  exact specialize_spec v W hl hunit (X+Y)

/-- Specialization after any injective homomorphism into the generic
fibre. The graph identifies the specialization on both coordinates. -/
theorem torsion_specialization {G : Type} [AddCommGroup G] (hp : p.Prime)
    (hlarge : 11 ≤ p) (hu : v (p : K) = 1)
    (f : G →+ (generic v W).Point) (hi : Function.Injective f) :
    ∃ ρ : AddSubgroup.torsionBy G ((p^n : ℕ) : ℤ) →+ (special v W).Point,
      Function.Injective ρ ∧ ∀ X, Reduces v W (f X.val) (ρ X) := by
  let A := AddSubgroup.torsionBy G ((p^n : ℕ) : ℤ)
  have hk (X : A) : p^n • f X.val = 0 := by
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp X.property, map_zero]
  have he (X : A) : ∃ P : (special v W).Point, Reduces v W (f X.val) P := by
    obtain ⟨P, _, h, _⟩ := pair_reduces v W hp hlarge hu (hk X) (hk X)
    exact ⟨P, h⟩
  choose g hg using he
  have hv : Function.Injective v.integer.subtype := fun _ _ e => Subtype.ext e
  have hz : g 0 = 0 := (Red.eq_zero_iff (hg 0)).mpr (map_zero f)
  have ha (X Y : A) : g (X+Y) = g X + g Y := by
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := pair_reduces v W hp hlarge hu (hk X) (hk Y)
    apply Red.unique (hg (X+Y)) hv
    change Reduces v W (f (X.val + Y.val)) (g X + g Y)
    rw [map_add, Red.unique (hg X) hv hP, Red.unique (hg Y) hv hQ]
    exact hPQ
  let ρ : A →+ (special v W).Point := { toFun := g, map_zero' := hz, map_add' := ha }
  refine ⟨ρ, ?_, hg⟩
  intro X Y h
  apply sub_eq_zero.mp
  have e : ρ (X-Y) = 0 := by rw [map_sub, h, sub_self]
  exact Subtype.ext (hi (((Red.eq_zero_iff (hg (X-Y))).mp e).trans (map_zero f).symm))

/-- The coordinate change is retained so further endomorphisms and
Galois actions can be compared on the two fibres. -/
theorem model_equiv [IsAlgClosed K] (A : WeierstrassCurve K) [A.IsElliptic]
    (hj : (generic v W).j = A.j) :
    ∃ f : A.toAffine.Point ≃+ (generic v W).Point,
      ∃ C : VariableChange K, C • generic v W = A ∧
      ∀ P : A.toAffine.Point, P ≠ 0 →
        FiveOrbit.X (f P) = (C.u : K)^2 * FiveOrbit.X P + C.r ∧
        FiveOrbit.Y (f P) = (C.u : K)^3 * FiveOrbit.Y P +
          (C.u : K)^2 * C.s * FiveOrbit.X P + C.t := by
  obtain ⟨C,hC⟩ := exists_variableChange_of_j_eq (generic v W) A hj
  subst A
  refine ⟨Point.equivVariableChange (generic v W) C, C, rfl, ?_⟩
  intro P hp
  cases P with
  | zero => exact (hp rfl).elim
  | some => exact ⟨rfl, rfl⟩

end MazurLocal.GoodInertia

open MazurLine MazurLocal.GoodInertia
namespace MazurQuotient

/-- Integral model over the valuation ring of the fixed algebraic closure,
with the specified special j and an additive injection on all p^n-torsion. -/
theorem good_specialization {B Γ : Type} [Field B] [CharZero B] [Algebra B L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}
    {p n : ℕ} {b : B} (hp : p.Prime) (hlarge : 11 ≤ p)
    (hu : v (p : L) = 1) (hb : v (algebraMap B L b) ≤ 1) :
    ∃ W : Affine v.integer, ∃ _ : W.IsElliptic,
      v.integer.subtype W.j = algebraMap B L b ∧
      (special v W).j = residue v.integer (⟨algebraMap B L b, hb⟩ : v.integer) ∧
      ∃ f : ((ofJ b).toAffine.baseChange L).Point ≃+ (generic v W).Point,
      ∃ ρ : AddSubgroup.torsionBy ((ofJ b).toAffine.baseChange L).Point
          ((p^n : ℕ) : ℤ) →+ (special v W).Point,
        Function.Injective ρ ∧ ∀ X, Reduces v W (f X.val) (ρ X) := by
  obtain ⟨W, hW, hj, hs⟩ := integral_model v hb
  have he : (generic v W).j = ((ofJ b).map (algebraMap B L)).j :=
    (WeierstrassCurve.map_j W v.integer.subtype).trans (hj.trans (by
      rw [WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j]))
  obtain ⟨f, _⟩ := model_equiv v W _ he
  exact ⟨W, hW, hj, hs, f, torsion_specialization v W hp hlarge hu f.toAddMonoidHom f.injective⟩

end MazurQuotient

end
end GoodInertiaTorsion

section FrobCoordinates

/-!
Coordinatewise Frobenius on the special fibre, independent of a choice
of lifts.  The equation of the special fibre can later be replaced by
an equal equation without transporting any of the coordinate proofs.
-/

open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
open MazurLine MazurQuotient
open scoped Classical
noncomputable section
namespace MazurLocal.GoodInertia

variable {K : Type} [Field K] {A : Affine K}

def coords (P : A.Point) : Option (K × K) :=
  if P = 0 then none else some (FiveOrbit.X P,FiveOrbit.Y P)

theorem coords_injective : Function.Injective (coords (A := A)) := by
  intro P Q h
  cases P <;> cases Q <;>
    simp [coords,← Point.zero_def,FiveOrbit.X,FiveOrbit.Y,Point.some_ne_zero] at h ⊢
  exact h

def raised (q : ℕ) : Option (K × K) → Option (K × K) :=
  Option.map fun xy => (xy.1^q,xy.2^q)

variable {Γ B : Type} [LinearOrderedCommGroupWithZero Γ] [Field B] [Algebra B K]
    {v : Valuation K Γ} {W : Affine v.integer} [W.IsElliptic]
    {σ : K ≃ₐ[B] K} {q : ℕ}

def Raises (v : Valuation K Γ) (σ : K ≃ₐ[B] K) (q : ℕ) : Prop :=
  ∀ x : K, v x ≤ 1 → v (σ x - x^q) < 1

theorem Raises.power (h : Raises v σ q) (hv : ∀ x, v (σ x) = v x) (i : ℕ) :
    Raises v (σ^i) (q^i) := by
  induction i with
  | zero =>
    intro x _
    rw [pow_zero,pow_zero,pow_one]
    change v (x-x) < 1
    rw [sub_self,map_zero]
    exact zero_lt_one
  | succ i ih =>
    intro x hx
    have hi := ih x hx
    have hb : v (x^(q^i)) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hx
    have ht := h _ hb
    rw [pow_succ',AlgEquiv.mul_apply,pow_succ,pow_mul]
    rw [←sub_add_sub_cancel (σ ((σ^i) x)) (σ (x^(q^i))) ((x^(q^i))^q)]
    apply lt_of_le_of_lt (v.map_add _ _) (max_lt _ ht)
    rw [←map_sub,hv]
    exact hi

theorem Red.raise {P Q : (generic v W).Point} {P' Q' : (special v W).Point}
    (hp : Reduces v W P P') (hq : Reduces v W Q Q')
    (h : Raises v σ q) (hz : P = 0 ↔ Q = 0)
    (hx : P ≠ 0 → FiveOrbit.X Q = σ (FiveOrbit.X P) ∧
      FiveOrbit.Y Q = σ (FiveOrbit.Y P)) :
    coords Q' = raised q (coords P') := by
  have he {x y : v.integer} (hy : (y:K) = σ (x:K)) :
      residue v.integer y = residue v.integer x ^ q := by
    rw [←map_pow,←sub_eq_zero,←map_sub,reduction_zero v]
    change v (v.integer.subtype (y - x^q)) < 1
    rw [map_sub,map_pow]
    change v ((y:K) - (x:K)^q) < 1
    rw [hy]
    exact h x x.property
  by_cases hpz : P = 0
  · rw [hp.eq_zero_iff.mpr hpz,hq.eq_zero_iff.mpr (hz.mp hpz)]
    simp [coords,raised]
  obtain ⟨x,y,_,rfl,rfl⟩ := hp.resolve_left (fun e => hpz e.1)
  obtain ⟨u,w,_,rfl,rfl⟩ := hq.resolve_left (fun e => hpz (hz.mpr e.1))
  obtain ⟨h₁,h₂⟩ := hx hpz
  unfold Point.mk
  rw [coords,coords,ite_eq_right (Point.some_ne_zero _),ite_eq_right (Point.some_ne_zero _)]
  exact congrArg some (Prod.ext (he (x := x) (y := u) h₁) (he (x := y) (y := w) h₂))

variable {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F}
    {τ : L ≃ₐ[F] L} {D : Affine L} {C : VariableChange L}

theorem FixedChange.compatible (hc : FixedChange τ C)
    (f : Points E ≃+ D.Point)
    (hf : ∀ P : Points E, P ≠ 0 →
        FiveOrbit.X (f P) = (C.u : L)^2 * FiveOrbit.X P + C.r ∧
        FiveOrbit.Y (f P) = (C.u : L)^3 * FiveOrbit.Y P +
          (C.u : L)^2 * C.s * FiveOrbit.X P + C.t) (P : Points E) :
    (f P = 0 ↔ f (conjugate E τ P) = 0) ∧
    (f P ≠ 0 → FiveOrbit.X (f (conjugate E τ P)) = τ (FiveOrbit.X (f P)) ∧
      FiveOrbit.Y (f (conjugate E τ P)) = τ (FiveOrbit.Y (f P))) := by
  have hz : conjugate E τ P = 0 ↔ P = 0 :=
    (map_eq_zero_iff _ (conjugate_inj τ))
  constructor
  · rw [map_eq_zero_iff _ f.injective,map_eq_zero_iff _ f.injective,hz]
  intro hp
  have hn : P ≠ 0 := fun e => hp (by rw [e,map_zero])
  have h₁ := hf P hn
  have h₂ := hf _ (mt hz.mp hn)
  have hx : FiveOrbit.X (conjugate E τ P) = τ (FiveOrbit.X P) := by
    cases P with
    | zero => exact (hn rfl).elim
    | some => rfl
  have hy : FiveOrbit.Y (conjugate E τ P) = τ (FiveOrbit.Y P) := by
    cases P with
    | zero => exact (hn rfl).elim
    | some => rfl
  simp only [h₁.1,h₁.2,h₂.1,h₂.2,map_add,map_mul,map_pow,
    hc.scale,hc.shift,hc.shear,hc.trans,hx,hy,and_self]

end MazurLocal.GoodInertia

end
end FrobCoordinates

section GoodInertiaMatchPolys

/-!
Monic polynomials for the free coefficient in the two families.
Degree twelve suffices even at residue characteristic two.
-/

open Polynomial
noncomputable section
namespace MazurLocal.GoodInertia

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {j j₁ j₂ x : K}

/-- The period condition applies to every automorphism fixing the input j. -/
def CoeffPeriod (j x : K) : Prop :=
  ∀ {B : Type} [Field B] [Algebra B K] (σ : K ≃ₐ[B] K),
    σ j = j → (σ ^ Nat.factorial 12) x = x

private def twoPoly (j : K) : K[X] :=
  X^3 * (X^3 - C 24)^3 - C j * (X^3 - C 27)

private def oddPoly (j : K) : K[X] :=
  (X^2 + C 3)^3 - C (j/256) * (X^2 + C 4)

private theorem twoPoly_info (j : K) : (twoPoly j).Monic ∧ (twoPoly j).natDegree ≤ 12 := by
  have h₁ : (X^3 : K[X]).Monic := monic_X.pow 3
  have h₂ : ((X^3 - C 24)^3 : K[X]).Monic := (monic_X_pow_sub_C _ (by decide)).pow 3
  have hd : (X^3 * (X^3 - C 24)^3 : K[X]).natDegree = 12 := by
    rw [natDegree_mul h₁.ne_zero h₂.ne_zero, natDegree_X_pow, natDegree_pow,
      natDegree_X_pow_sub_C]
  have hl : (C j * (X^3 - C 27)).natDegree < (X^3 * (X^3 - C 24)^3 : K[X]).natDegree := by
    rw [hd]
    exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X_pow_sub_C]; decide)
  exact ⟨(h₁.mul h₂).sub_of_left (degree_lt_degree hl),
    (natDegree_sub_eq_left_of_natDegree_lt hl).trans_le hd.le⟩

private theorem oddPoly_info (j : K) : (oddPoly j).Monic ∧ (oddPoly j).natDegree ≤ 12 := by
  have hm : ((X^2 + C 3)^3 : K[X]).Monic := (monic_X_pow_add_C _ (by decide)).pow 3
  have hd : ((X^2 + C 3)^3 : K[X]).natDegree = 6 := by
    rw [natDegree_pow, natDegree_X_pow_add_C]
  have hl : (C (j/256) * (X^2 + C 4)).natDegree < ((X^2 + C 3)^3 : K[X]).natDegree := by
    rw [hd]
    exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X_pow_add_C]; decide)
  exact ⟨hm.sub_of_left (degree_lt_degree hl),
    (natDegree_sub_eq_left_of_natDegree_lt hl).trans_le (hd.trans_le (by decide))⟩

theorem two_period (he : x^3 * (x^3-24)^3 = j * (x^3-27)) : CoeffPeriod j x := by
  intro B _ _ σ hj
  obtain ⟨hm,hd⟩ := twoPoly_info j
  apply fixed_factorial σ hm.ne_zero hd
  intro i
  rw [IsRoot.def]
  simp only [twoPoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_eq_zero]
  simpa only [map_mul, map_sub, map_pow, map_ofNat, power_fixed σ hj i] using
    congrArg (σ^i) he

theorem two_near [IsAlgClosed K] (h : v (j₁-j₂) < 1)
    (he : x^3 * (x^3-24)^3 = j₁ * (x^3-27)) (hu : v (x^3-27) = 1) :
    ∃ z : K, z^3 * (z^3-24)^3 = j₂ * (z^3-27) ∧ v (x-z) < 1 := by
  have hs : v ((twoPoly j₂).eval x) < 1 := by
    simp only [twoPoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    rw [he, ← sub_mul, map_mul, hu, mul_one]
    exact h
  obtain ⟨z,hz,hxz⟩ := nearby_root v (twoPoly_info j₂).1 hs
  exact ⟨z, by simpa only [IsRoot.def, twoPoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    sub_eq_zero] using hz, hxz⟩

variable [CharZero K]

private theorem oddPoly_eval (j x : K) :
    (oddPoly j).eval x = (256 * (x^2+3)^3 - j * (x^2+4)) / 256 := by
  simp only [oddPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

private theorem oddPoly_root (j x : K) :
    (oddPoly j).IsRoot x ↔ 256 * (x^2+3)^3 = j * (x^2+4) := by
  rw [IsRoot.def, oddPoly_eval, div_eq_zero_iff, or_iff_left (by norm_num), sub_eq_zero]

theorem odd_period (he : 256 * (x^2+3)^3 = j * (x^2+4)) : CoeffPeriod j x := by
  intro B _ _ σ hj
  obtain ⟨hm,hd⟩ := oddPoly_info j
  apply fixed_factorial σ hm.ne_zero hd
  intro i
  apply (oddPoly_root _ _).mpr
  simpa only [map_mul, map_add, map_pow, map_ofNat, power_fixed σ hj i] using
    congrArg (σ^i) he

theorem odd_near [IsAlgClosed K] (h2 : v 2 = 1) (h : v (j₁-j₂) < 1)
    (he : 256 * (x^2+3)^3 = j₁ * (x^2+4)) (hu : v (x^2+4) = 1) :
    ∃ z : K, 256 * (z^2+3)^3 = j₂ * (z^2+4) ∧ v (x-z) < 1 := by
  have h256 : v 256 = 1 := by rw [show (256:K) = 2^8 by norm_num, map_pow, h2, one_pow]
  have hs : v ((oddPoly j₂).eval x) < 1 := by
    rw [oddPoly_eval, he, ← sub_mul, map_div₀, h256, div_one, map_mul, hu, mul_one]
    exact h
  obtain ⟨z,hz,hxz⟩ := nearby_root v (oddPoly_info j₂).1 hs
  exact ⟨z, (oddPoly_root _ _).mp hz, hxz⟩

end MazurLocal.GoodInertia

end
end GoodInertiaMatchPolys

section GoodInertiaMatch

/-!
Two integral j-invariants with the same residue have integral elliptic
models with literally equal special fibres. On the generic fibre, the
factorial power of any automorphism fixing j fixes the chosen equation.
-/

open IsLocalRing WeierstrassCurve
noncomputable section
namespace MazurLocal.GoodInertia

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {j j₁ j₂ : K}

/-- One equation, with quantified descent for every choice of base field. -/
def ModelPeriod (j : K) (W : WeierstrassCurve K) : Prop :=
  ∀ {B : Type} [Field B] [Algebra B K] (σ : K ≃ₐ[B] K), σ j = j →
    W.map (σ ^ Nat.factorial 12).toAlgHom.toRingHom = W

private theorem map_two {R S : Type} [CommRing R] [CommRing S] (a : R) (f : R →+* S) :
    (twoCurve a).map f = twoCurve (f a) := by
  simp only [twoCurve, WeierstrassCurve.map, map_zero, map_one]

private theorem map_odd {R S : Type} [CommRing R] [CommRing S] (a : R) (f : R →+* S) :
    (oddCurve a).map f = oddCurve (f a) := by
  simp only [oddCurve, WeierstrassCurve.map, map_zero, map_neg, map_one]

private theorem same_residue {a b : v.integer} (h : v (a.val - b.val) < 1) :
    residue v.integer a = residue v.integer b := by
  rw [← sub_eq_zero, ← map_sub]
  exact (reduction_zero v (a-b)).mpr h

/-- The two period conditions are independent. In particular the same
automorphism may be applied at any power fixing the corresponding j. -/
theorem match_models [CharZero K] [IsAlgClosed K] (h₁ : v j₁ ≤ 1) (h₂ : v j₂ ≤ 1)
    (h : v (j₁-j₂) < 1) :
    ∃ W₁ W₂ : WeierstrassCurve v.integer, ∃ _ : W₁.IsElliptic, ∃ _ : W₂.IsElliptic,
      (generic v W₁).j = j₁ ∧ (generic v W₂).j = j₂ ∧
      special v W₁ = special v W₂ ∧
      ModelPeriod j₁ (generic v W₁) ∧ ModelPeriod j₂ (generic v W₂) := by
  have h2 : v 2 ≤ 1 := by simpa using nat_bound v 2
  rcases h2.eq_or_lt with ho | ht
  · obtain ⟨y,hy⟩ := root_odd j₁
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) (by decide)
    have he : 256 * (x^2+3)^3 = j₁ * (x^2+4) := by rw [hx,hy]
    obtain ⟨a,hA,ha,hjA,hu⟩ := model_odd_at v h₁ ho (x := x) he rfl
    obtain ⟨z,hz,hxz⟩ := odd_near v ho h he hu
    obtain ⟨b,hB,hb,hjB,_⟩ := model_odd_at v h₂ ho (x := z) hz rfl
    have hr : residue v.integer a = residue v.integer b :=
      same_residue v (by rw [ha, hb]; exact hxz)
    refine ⟨oddCurve a, oddCurve b, hA, hB,
      (map_j (oddCurve a) v.integer.subtype).trans hjA,
      (map_j (oddCurve b) v.integer.subtype).trans hjB, ?_, ?_, ?_⟩
    · exact (map_odd a (residue v.integer)).trans
        ((congrArg oddCurve hr).trans (map_odd b (residue v.integer)).symm)
    · have hg : generic v (oddCurve a) = oddCurve x :=
        (map_odd a v.integer.subtype).trans (congrArg oddCurve ha)
      rw [hg]
      intro B _ _ σ hj
      rw [map_odd]
      exact congrArg oddCurve (odd_period he σ hj)
    · have hg : generic v (oddCurve b) = oddCurve z :=
        (map_odd b v.integer.subtype).trans (congrArg oddCurve hb)
      rw [hg]
      intro B _ _ σ hj
      rw [map_odd]
      exact congrArg oddCurve (odd_period hz σ hj)
  · obtain ⟨y,hy⟩ := root_two j₁
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 3) (by decide)
    have he : x^3 * (x^3-24)^3 = j₁ * (x^3-27) := by rw [hx,hy]
    obtain ⟨a,hA,ha,hjA,hu⟩ := model_two_at v h₁ ht (x := x) he rfl
    obtain ⟨z,hz,hxz⟩ := two_near v h he hu
    obtain ⟨b,hB,hb,hjB,_⟩ := model_two_at v h₂ ht (x := z) hz rfl
    have hr : residue v.integer a = residue v.integer b :=
      same_residue v (by rw [ha, hb]; exact hxz)
    refine ⟨twoCurve a, twoCurve b, hA, hB,
      (map_j (twoCurve a) v.integer.subtype).trans hjA,
      (map_j (twoCurve b) v.integer.subtype).trans hjB, ?_, ?_, ?_⟩
    · exact (map_two a (residue v.integer)).trans
        ((congrArg twoCurve hr).trans (map_two b (residue v.integer)).symm)
    · have hg : generic v (twoCurve a) = twoCurve x :=
        (map_two a v.integer.subtype).trans (congrArg twoCurve ha)
      rw [hg]
      intro B _ _ σ hj
      rw [map_two]
      exact congrArg twoCurve (two_period he σ hj)
    · have hg : generic v (twoCurve b) = twoCurve z :=
        (map_two b v.integer.subtype).trans (congrArg twoCurve hb)
      rw [hg]
      intro B _ _ σ hj
      rw [map_two]
      exact congrArg twoCurve (two_period hz σ hj)

end MazurLocal.GoodInertia

end
end GoodInertiaMatch
