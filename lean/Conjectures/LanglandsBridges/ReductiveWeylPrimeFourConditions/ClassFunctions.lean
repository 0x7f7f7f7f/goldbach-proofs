import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Conjugacy
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Curves
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Restriction

/- 正则类函数的延拓、整性和环面上的取值。 -/

namespace LiuWeyl

noncomputable section
namespace WN.Regular
open WY WG WC MvPolynomial

variable {k S ι : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

def Rep (G : Set (M k n)) (D : P k n) (f : ↥G → k) : Prop :=
  ∃ m : ℕ, ∃ q : P k n, ∀ x : ↥G, ev x.val q = ev x.val D ^ m * f x

variable {D : P k n} {f g : ↥G → k}

theorem Rep.const (c : k) : Rep G D (fun _ => c) :=
  ⟨0, C c, fun x => by simp [ev]⟩

theorem Rep.add (hf : Rep G D f) (hg : Rep G D g) : Rep G D (fun x => f x + g x) := by
  obtain ⟨d,p,hp⟩ := hf
  obtain ⟨m,q,hq⟩ := hg
  refine ⟨d+m,D^m * p + D^d * q,fun x => ?_⟩
  rw [map_add,map_mul,map_mul,map_pow,map_pow,hp,hq,pow_add]
  ring

theorem Rep.mul (hf : Rep G D f) (hg : Rep G D g) : Rep G D (fun x => f x * g x) := by
  obtain ⟨d,p,hp⟩ := hf
  obtain ⟨m,q,hq⟩ := hg
  refine ⟨d+m,p*q,fun x => ?_⟩
  rw [map_mul,hp,hq,pow_add]
  ring

theorem Rep.more (hf : Rep G D f) (E : P k n) : Rep G (D*E) f := by
  obtain ⟨d,p,hp⟩ := hf
  refine ⟨d,p * E^d,fun x => ?_⟩
  rw [map_mul,hp,map_pow,map_mul,mul_pow]
  ring

theorem of_rat (hu : units G) {f : M k n → k} (hf : rational f) :
    Rep G (detPoly k n) (fun x => f x.val) := by
  obtain ⟨d,p,hp⟩ := hf
  exact ⟨d,p,fun x => by rw [ev_detPoly,hp _ (hu _ x.property)]⟩

theorem zero_or (hi : irred G) (hd : ∀ x : ↥G, ev x.val D ≠ 0)
    (hf : Rep G D f) (hg : Rep G D g) (hz : ∀ x, f x * g x = 0) :
    (∀ x, f x = 0) ∨ ∀ x, g x = 0 := by
  obtain ⟨d,p,hp⟩ := hf
  obtain ⟨m,q,hq⟩ := hg
  have he : WG.zero G (p*q) := by
    intro x hx
    rw [← ev_self,map_mul,hp ⟨x,hx⟩,hq ⟨x,hx⟩,mul_mul_mul_comm,hz,mul_zero]
  rcases hi p q he with h|h
  · left
    intro x
    exact (mul_eq_zero.mp ((hp x).symm.trans ((ev_self _ _).trans (h _ x.property)))).resolve_left
      (pow_ne_zero _ (hd x))
  · right
    intro x
    exact (mul_eq_zero.mp ((hq x).symm.trans ((ev_self _ _).trans (h _ x.property)))).resolve_left
      (pow_ne_zero _ (hd x))

abbrev gen (z : ι → S → k) := Algebra.adjoin k (Set.range z)
def evalAt (z : ι → S → k) (s : S) : gen z →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : S => k) s).comp (gen z).val

theorem sep (z : ι → S → k) : separating (evalAt z) :=
  fun _ h => Subtype.ext (funext h)

def coord (z : ι → S → k) (i : ι) : gen z := ⟨z i,Algebra.subset_adjoin (Set.mem_range_self _)⟩

theorem finite_gen [Finite ι] (z : ι → S → k) : Algebra.FiniteType k (gen z) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range z)

theorem of_gen {z : ι → S → k} (r : ↥G → S)
    (h : ∀ i, Rep G D (fun x => z i (r x))) (a : gen z) :
    Rep G D (fun x => evalAt z (r x) a) := by
  obtain ⟨a,ha⟩ := a
  change Rep G D (fun x => a (r x))
  induction ha using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨i,rfl⟩ := hb
    exact h i
  | algebraMap c => exact Rep.const c
  | add _ _ _ _ hu hv => exact hu.add hv
  | mul _ _ _ _ hu hv => exact hu.mul hv

theorem domain [Nonempty ↥G] {z : ι → ↥G → k}
    (hi : irred G) (hd : ∀ x : ↥G, ev x.val D ≠ 0)
    (h : ∀ i, Rep G D (z i)) : IsDomain (gen z) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,inferInstance⟩
  intro a b hab
  exact (zero_or hi hd (of_gen (z:=z) id h a) (of_gen (z:=z) id h b)
    (fun x => by rw [← map_mul,hab,map_zero])).imp (sep z a) (sep z b)

theorem domain_prod [Nonempty ↥G] [Nonempty ↥H] {z : ι → ↥G × ↥H → k}
    (hi : irred G) (hj : irred H) {E : P k n}
    (hd : ∀ x : ↥G, ev x.val D ≠ 0) (he : ∀ y : ↥H, ev y.val E ≠ 0)
    (h : ∀ y i, Rep G D (fun x => z i (x,y)))
    (h' : ∀ x i, Rep H E (fun y => z i (x,y))) : IsDomain (gen z) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,inferInstance⟩
  intro a b hab
  have one (x : ↥G) := zero_or hj he (of_gen (fun y => (x,y)) (h' x) a)
    (of_gen (fun y => (x,y)) (h' x) b) (fun y => by rw [← map_mul,hab,map_zero])
  by_cases hz : ∀ s, evalAt z s a = 0
  · exact Or.inl (sep z _ hz)
  push Not at hz
  obtain ⟨⟨x₀,y₀⟩,hn⟩ := hz
  right
  apply sep z
  rintro ⟨x,y⟩
  have hh (u : ↥G) : evalAt z (u,y₀) a * evalAt z (u,y) b = 0 := by
    rcases one u with hu | hu
    · rw [hu y₀,zero_mul]
    · rw [hu y,mul_zero]
  exact (zero_or hi hd (of_gen (fun u => (u,y₀)) (h y₀) a)
    (of_gen (fun u => (u,y)) (h y) b) hh).resolve_left (fun e => hn (e x₀)) x

end WN.Regular
end

namespace WN.Ring

variable {k A B D : Type} [Field k] [CommRing A] [CommRing B] [CommRing D]

theorem finite_restrict [IsNoetherianRing A] (f : A →+* B) (g : B →+* D)
    (hg : Function.Injective g) (h : (g.comp f).Finite) : f.Finite := by
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  have hf : Module.Finite A D := h
  let j : B →ₗ[A] D :=
    { toFun := g
      map_add' := map_add g
      map_smul' := by
        intro a b
        change g (f a * b) = g (f a) * g b
        rw [map_mul] }
  exact Module.Finite.of_injective j hg

theorem Frobenius_finite (k : Type) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra k A] [Algebra.FiniteType k A] [CharP A p] (e : ℕ) :
    (iterateFrobenius A p e).Finite := by
  have he : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  rw [RingHom.finite_iff_isIntegral_and_finiteType]
  constructor
  · intro x
    refine ⟨_,Polynomial.monic_X_pow_sub_C x he.ne',?_⟩
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C,iterateFrobenius_def,sub_self]
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A)
    have hn : Function.Surjective (iterateFrobenius k p e) :=
      fun x => IsAlgClosed.exists_pow_nat_eq x he
    have hmap : (iterateFrobenius A p e).comp (algebraMap k A) =
        (algebraMap k A).comp (iterateFrobenius k p e) := by
      ext x
      simp [iterateFrobenius_def]
    rw [hmap]
    have ht : (algebraMap k A).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
    exact ht.comp (RingHom.Finite.of_surjective _ hn).finiteType

theorem pure_finite (k : Type) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra k A] [Algebra.FiniteType k A] [CharP A p] [IsNoetherianRing A]
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra A K] [Algebra A L] [IsScalarTower A K L]
    [CharP K p] [IsPurelyInseparable K L] [FiniteDimensional K L]
    (hfin : Module.Finite A (integralClosure A K))
    (f : A →+* B) (j : B →+* L) (hj : Function.Injective j)
    (hfj : ∀ x, j (f x) = algebraMap A L x) (hi : ∀ z, IsIntegral A (j z)) :
    f.Finite := by
  let e := IsPurelyInseparable.exponent K L
  let r := IsPurelyInseparable.iterateFrobenius K L p (show e ≤ e from le_rfl)
  have hr (x) : algebraMap K L (r x) = x^(p^e) :=
    IsPurelyInseparable.algebraMap_iterateFrobenius K p le_rfl x
  have hmem (z) : r (j z) ∈ integralClosure A K := by
    change IsIntegral A _
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).mp
    change IsIntegral A (algebraMap K L _)
    rw [hr]
    exact (hi z).pow _
  let m := (r.comp j).codRestrict (integralClosure A K).toSubring hmem
  have hm : Function.Injective m := fun x y hxy => hj (r.injective (congrArg Subtype.val hxy))
  refine finite_restrict f m hm ?_
  have heq : m.comp f =
      (algebraMap A (integralClosure A K)).comp (iterateFrobenius A p e) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    apply (algebraMap K L).injective
    change algebraMap K L (r (j (f x))) = algebraMap K L (algebraMap A K (x^(p^e)))
    rw [hr,hfj, map_pow, map_pow, IsScalarTower.algebraMap_apply A K L]
  rw [heq]
  have hj' : (algebraMap A (integralClosure A K)).Finite := RingHom.finite_algebraMap.mpr hfin
  exact hj'.comp (Frobenius_finite k p e)

end WN.Ring

namespace WN.Ring

theorem finite_from_normal (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  let L := FractionRing B
  let K := FractionRing A
  let _ := FractionRing.liftAlgebra A L
  let D := separableClosure K L
  have hAL : IsScalarTower A D L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply A K L x).trans (by
      rw [IsScalarTower.algebraMap_apply A K D, ← IsScalarTower.algebraMap_apply K D L])
  have hD : Module.Finite A (integralClosure A D) :=
    IsIntegralClosure.finite A K D _
  let hA : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  let hK : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective A K) p
  let hD' : CharP D p := charP_of_injective_algebraMap (algebraMap K D).injective p
  let C := integralClosure B L
  let f := (algebraMap B C).comp (algebraMap A B)
  have hf : f.Finite := by
    refine pure_finite k p D L hD f C.val.toRingHom Subtype.val_injective ?_ ?_
    · intro x
      exact (IsScalarTower.algebraMap_apply A B L x).symm
    · intro z
      exact isIntegral_trans _ z.property
  exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite hf)

theorem finite_normalization (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (B : Type) [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg k B
  let A := MvPolynomial (Fin s) k
  let _ := g.toRingHom.toAlgebra
  have hT : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  have hF : Module.Finite A B := hf
  exact finite_from_normal k p A B

end WN.Ring

namespace WN.Ring

variable {A : Type} [CommRing A]

theorem point_of_ne_top (k : Type) [Field k] [IsAlgClosed k]
    [Algebra k A] [Algebra.FiniteType k A] (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ s : A →ₐ[k] k, ∀ x ∈ I, s x = 0 := by
  obtain ⟨J,hJ,hIJ⟩ := Ideal.exists_le_maximal I hI
  let : Field (A ⧸ J) := Ideal.Quotient.field J
  have hdim : Module.Finite k (A ⧸ J) := finite_of_finite_type_of_isJacobsonRing k _
  let e : (A ⧸ J) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨e.comp (Ideal.Quotient.mkₐ k J), fun x hx => ?_⟩
  change e (Ideal.Quotient.mk J x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx), map_zero]

variable [IsDomain A]

theorem denominator [Module.Finite A (integralClosure A (FractionRing A))] :
    ∃ d : A, d ≠ 0 ∧ ∀ x : FractionRing A, IsIntegral A x →
      IsLocalization.IsInteger A (d • x) := by
  let B := integralClosure A (FractionRing A)
  obtain ⟨m,g,hg⟩ := Module.Finite.exists_fin (R := A) (M := B)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun i => (g i : FractionRing A))
  refine ⟨d, nonZeroDivisors.ne_zero d.property, fun x hx => ?_⟩
  let y : B := ⟨x,hx⟩
  have hy : y ∈ Submodule.span A (Set.range g) := by rw [hg]; exact Submodule.mem_top
  change IsLocalization.IsInteger A (d.val • (y : FractionRing A))
  clear_value y
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact hd i
  | zero =>
    change IsLocalization.IsInteger A (d.val • (0 : FractionRing A))
    rw [smul_zero]
    exact IsLocalization.isInteger_zero
  | add z w _ _ hz hw =>
    change IsLocalization.IsInteger A (d.val • ((z : FractionRing A) + w))
    rw [smul_add]
    exact IsLocalization.isInteger_add hz hw
  | smul a z _ hz =>
    change IsLocalization.IsInteger A (d.val • a • (z : FractionRing A))
    rw [smul_comm]
    exact IsLocalization.isInteger_smul hz

omit [IsDomain A] in
theorem transport_int (u : A ≃+* A) (x : FractionRing A) (hx : IsIntegral A x) :
    IsIntegral A (IsFractionRing.ringEquivOfRingEquiv (L := FractionRing A) u x) := by
  let f := algebraMap A (FractionRing A)
  let e : FractionRing A ≃+* FractionRing A := IsFractionRing.ringEquivOfRingEquiv u
  have he : e.toRingHom.comp f = f.comp u.toRingHom := RingHom.ext fun a =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap u a
  have hi := RingHom.IsIntegralElem.map (show f.IsIntegralElem x from hx) e.toRingHom
  rw [he] at hi
  exact RingHom.isIntegralElem.of_comp _ _ hi

theorem normal_of_transitive (k : Type) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (B : Type) [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B]
    (htr : ∀ s t : B →ₐ[k] k, ∃ u : B ≃+* B, ∀ a, s (u a) = t a) :
    IsIntegrallyClosed B := by
  have hfin := finite_normalization k p B
  obtain ⟨d,hd,hc⟩ := denominator (A := B)
  let K := FractionRing B
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  let I : Ideal B := (LinearMap.range (Algebra.linearMap B K)).comap
    (LinearMap.toSpanSingleton B K x)
  have hm (u : B ≃+* B) : u d ∈ I := by
    let e : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv u
    obtain ⟨b,hb⟩ := hc (e.symm x) (transport_int u.symm x hx)
    refine ⟨u b, ?_⟩
    change algebraMap B K (u b) = u d • x
    rw [Algebra.smul_def, ← IsFractionRing.ringEquivOfRingEquiv_algebraMap u (K := K),
      ← IsFractionRing.ringEquivOfRingEquiv_algebraMap u (K := K), hb, Algebra.smul_def]
    exact (map_mul e _ _).trans (by rw [e.apply_symm_apply])
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨s,hs⟩ := point_of_ne_top k I hn
    apply hd
    apply IsNilpotent.eq_zero
    apply WC.nil_of_points k
    intro t
    obtain ⟨u,hu⟩ := htr s t
    rw [← hu d]
    exact hs _ (hm u)
  have h1 : (1 : B) ∈ I := hI.symm ▸ Submodule.mem_top
  obtain ⟨a,ha⟩ := h1
  change algebraMap B K a = (1 : B) • x at ha
  exact ⟨a, ha.trans (one_smul B x)⟩

end WN.Ring

noncomputable section
namespace WN.Regular
open WY WG WC

variable {k A B S : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {n : ℕ} {G : Set (M k n)}

structure Source (G : Set (M k n)) (u : ↥G → A →ₐ[k] k) (x : M A n) : Prop where
  sep : separating u
  spec : ∀ s, x.map (u s) = s.val
  unit : IsUnit x.det
  rep : ∀ a, Rep G (detPoly k n) (fun s => u s a)

theorem source (h : GroupData G) (hi : irred G) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
      (_ : IsDomain A) (u : ↥G → A →ₐ[k] k) (x : M A n), Source G u x := by
  let z (i : Bool × IX n) (s : ↥G) := coords (if i.1 then s.val else s.val⁻¹) i.2
  let v := evalAt z
  let X (b : Bool) : M (gen z) n := Matrix.of fun i j => coord z (b,i,j)
  have hu : units G := fun _ hy => h.det hy
  have hr (i) : Rep G (detPoly k n) (z i) := by
    rcases i with ⟨_|_,i,j⟩
    · exact of_rat hu (rat_inv i j)
    · exact of_rat hu (rat_entry i j)
  have hd (s : ↥G) : ev s.val (detPoly k n) ≠ 0 := by
    rw [ev_detPoly]
    exact (h.det s.property).ne_zero
  have : Nonempty ↥G := ⟨1,h.one⟩
  refine ⟨gen z,inferInstance,inferInstance,finite_gen z,domain hi hd hr,
    v,X true,sep z,fun _ => rfl,?_,fun a => of_gen id hr a⟩
  exact (sep z).unit (y:=X false) (fun s => Matrix.mul_nonsing_inv _ (h.det s.property))

variable {u : ↥G → A →ₐ[k] k} {x : M A n}

theorem Source.clear (c : Source G u x) (a : A) :
    ∃ m : ℕ, ∃ f : P k n, ev x f = x.det^m * a := by
  obtain ⟨m,f,hf⟩ := c.rep a
  refine ⟨m,f,c.sep.eq fun s => ?_⟩
  rw [ev_map,map_mul,map_pow,AlgHom.map_det]
  change ev (x.map (u s)) f = (x.map (u s)).det ^ m * u s a
  rw [c.spec, hf s, ev_detPoly]

theorem Source.char (c : Source G u x) (hc : closed G) (e : A →ₐ[k] k) :
    ∃ s, e = u s := by
  have hp : point G x := c.sep.pt fun s => by rw [c.spec]; exact s.property
  let s : ↥G := ⟨x.map e,hc _ (map_unit c.unit e) (point_map hp e)⟩
  refine ⟨s,DFunLike.ext _ _ fun a => ?_⟩
  obtain ⟨m,f,hf⟩ := c.clear a
  have h₁ := congrArg e hf
  have h₂ := congrArg (u s) hf
  rw [ev_map,map_mul,map_pow,AlgHom.map_det] at h₁ h₂
  change ev s.val f = s.val.det ^ m * e a at h₁
  change ev (x.map (u s)) f = (x.map (u s)).det ^ m * u s a at h₂
  rw [c.spec] at h₂
  exact mul_left_cancel₀ (pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (map_unit c.unit e)).ne_zero) (h₁.symm.trans h₂)

theorem Source.pull (c : Source G u x)
    {v : S → B →ₐ[k] k} (hv : separating v) (r : S → ↥G)
    (y : M B n) (hyu : IsUnit y.det) (hy : ∀ s, y.map (v s) = (r s).val) :
    ∃ φ : A →ₐ[k] B, ∀ s a, v s (φ a) = u (r s) a := by
  have hl (a : A) : ∃ b : B, ∀ s, v s b = u (r s) a := by
    obtain ⟨m,f,hf⟩ := c.rep a
    let a' := (↑(hyu.unit⁻¹) : B)
    have ha : a' * y.det = 1 := hyu.unit.inv_val
    refine ⟨a'^m * ev y f,fun s => ?_⟩
    have hd : v s a' * (r s).val.det = 1 := by
      rw [← hy]
      change v s a' * ((v s).mapMatrix y).det = 1
      rw [← AlgHom.map_det, ← map_mul, ha, map_one]
    rw [map_mul,map_pow,ev_map,hy,hf (r s),ev_detPoly, ← mul_assoc, ← mul_pow,hd,
      one_pow,one_mul]
  choose φ hφ using hl
  refine ⟨{ toFun := φ
            map_one' := hv.eq fun s => by rw [hφ,map_one,map_one]
            map_mul' := fun a b => hv.eq fun s => by rw [hφ,map_mul,map_mul,hφ,hφ]
            map_zero' := hv.eq fun s => by rw [hφ,map_zero,map_zero]
            map_add' := fun a b => hv.eq fun s => by rw [hφ,map_add,map_add,hφ,hφ]
            commutes' := fun t => hv.eq fun s => by rw [hφ,AlgHom.commutes,AlgHom.commutes] },fun s a => hφ a s⟩

theorem Source.translate (h : GroupData G) (c : Source G u x) (g : ↥G) :
    ∃ φ : A →ₐ[k] A, ∀ s a, u s (φ a) =
      u ⟨g.val * s.val,(h.group _ g.property).2.2 _ s.property⟩ a := by
  refine c.pull c.sep _ (g.val.map (algebraMap k A) * x) ?_ ?_
  · rw [Matrix.det_mul]
    apply IsUnit.mul _ c.unit
    change IsUnit ((algebraMap k A).mapMatrix g.val).det
    rw [← RingHom.map_det]
    exact (h.det g.property).map _
  · intro s
    rw [Matrix.map_mul,c.spec]
    have he : (g.val.map (algebraMap k A)).map (u s) = g.val := by
      ext i j
      exact (u s).commutes _
    rw [he]

theorem Source.normal [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [IsDomain A]
    [Algebra.FiniteType k A] (h : GroupData G) (hc : closed G) (c : Source G u x) :
    IsIntegrallyClosed A := by
  apply WN.Ring.normal_of_transitive k p
  intro s t
  obtain ⟨a,rfl⟩ := c.char hc s
  obtain ⟨b,rfl⟩ := c.char hc t
  let g : ↥G := ⟨b.val * a.val⁻¹, (h.group _ b.property).2.2 _ (h.group _ a.property).2.1⟩
  let g' : ↥G := ⟨g.val⁻¹,(h.group _ g.property).2.1⟩
  obtain ⟨φ,hφ⟩ := c.translate h g
  obtain ⟨ψ,hψ⟩ := c.translate h g'
  have hl : Function.LeftInverse ψ φ := by
    intro z
    apply c.sep.eq
    intro s
    rw [hψ,hφ]
    exact congrArg (fun w => u w z) (Subtype.ext
      (Matrix.mul_nonsing_inv_cancel_left _ _ (h.det g.property)))
  have hr : Function.RightInverse ψ φ := by
    intro z
    apply c.sep.eq
    intro s
    rw [hφ,hψ]
    exact congrArg (fun w => u w z) (Subtype.ext
      (Matrix.nonsing_inv_mul_cancel_left _ _ (h.det g.property)))
  refine ⟨RingEquiv.ofBijective φ (Function.bijective_iff_has_inverse.mpr ⟨ψ,hl,hr⟩),?_⟩
  intro z
  change u a (φ z) = u b z
  rw [hφ]
  exact congrArg (fun w => u w z) (Subtype.ext
    (Matrix.nonsing_inv_mul_cancel_right _ _ (h.det a.property)))

end WN.Regular
end

noncomputable section
namespace WN.Regular
open WY WG WC

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
    {n : ℕ} {G : Set (M k n)}

abbrev Index (G : Set (M k n)) := ↥G × ↥(regTor G)

structure Sample (G : Set (M k n)) (v : Index G → B →ₐ[k] k) (g t : M B n) : Prop where
  sep : separating v
  specG : ∀ s, g.map (v s) = s.1.val
  specT : ∀ s, t.map (v s) = s.2.val
  gu : IsUnit g.det
  tu : IsUnit t.det
  reg : IsUnit (ev t (discr G))

def entries (G : Set (M k n)) : Option (Bool × Bool × IX n) → Index G → k
  | none => fun s => (ev s.2.val (discr G))⁻¹
  | some (a,b,i) => fun s => coords (if a then (if b then s.1.val else s.1.val⁻¹)
      else (if b then s.2.val else s.2.val⁻¹)) i

theorem entries_left (h : GroupData G) (y : ↥(regTor G)) (i) :
    Rep G (detPoly k n) (fun x => entries G i (x,y)) := by
  have hu : units G := fun _ hy => h.det hy
  rcases i with _|⟨_|_,b,i,j⟩
  · exact Rep.const ((ev y.val (discr G))⁻¹)
  · exact Rep.const ((if b then y.val else y.val⁻¹) i j)
  · cases b
    · exact of_rat hu (rat_inv i j)
    · exact of_rat hu (rat_entry i j)

theorem entries_right (h : GroupData G) (x : ↥G) (i) :
    Rep (regTor G) (detPoly k n * discr G) (fun y => entries G i (x,y)) := by
  have hu : units (regTor G) := fun _ hy => h.det hy.1.1
  rcases i with _|⟨_|_,b,i,j⟩
  · refine ⟨1,detPoly k n,fun y => ?_⟩
    rw [map_mul,pow_one,entries,mul_assoc,mul_inv_cancel₀ y.property.2,mul_one]
  · cases b
    · exact (of_rat hu (rat_inv i j)).more _
    · exact (of_rat hu (rat_entry i j)).more _
  · exact Rep.const ((if b then x.val else x.val⁻¹) i j)

theorem sample [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (_ : IsDomain B) (v : Index G → B →ₐ[k] k) (g t : M B n), Sample G v g t := by
  let z := entries G
  let v := evalAt z
  let X (a b : Bool) : M (gen z) n := Matrix.of fun i j => coord z (some (a,b,i,j))
  have hd (s : ↥G) : ev s.val (detPoly k n) ≠ 0 := by
    rw [ev_detPoly]
    exact (h.det s.property).ne_zero
  have he (s : ↥(regTor G)) : ev s.val (detPoly k n * discr G) ≠ 0 := by
    rw [map_mul,ev_detPoly]
    exact mul_ne_zero (h.det s.property.1.1).ne_zero s.property.2
  have : Nonempty ↥G := ⟨1,h.one⟩
  have : Nonempty ↥(regTor G) := (regTor_ne h hi hc ht hm).to_subtype
  have hdom := domain_prod (z:=z) hi (irr_regTor h ht) hd he (entries_left h) (entries_right h)
  refine ⟨gen z,inferInstance,inferInstance,finite_gen z,hdom,
    v,X true true,X false true,sep z,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · exact (sep z).unit (y:=X true false)
      (fun s => Matrix.mul_nonsing_inv _ (h.det s.1.property))
  · exact (sep z).unit (y:=X false false)
      (fun s => Matrix.mul_nonsing_inv _ (h.det s.2.property.1.1))
  · suffices e : ev (X false true) (discr G) * coord z none = 1 from
      ⟨⟨_,_,e,(mul_comm _ _).trans e⟩,rfl⟩
    apply (sep z).eq
    intro s
    rw [map_mul,map_one,ev_map]
    exact mul_inv_cancel₀ s.2.property.2

variable {v : Index G → B →ₐ[k] k} {g t : M B n}

theorem Sample.char (c : Sample G v g t) (hc : closed G) (e : B →ₐ[k] k) :
    g.map e ∈ G ∧ t.map e ∈ regTor G := by
  have hp : point G g := c.sep.pt fun s => by rw [c.specG]; exact s.1.property
  have hq : point {t | T G t} t := c.sep.pt fun s => by rw [c.specT]; exact s.2.property.1
  refine ⟨hc _ (map_unit c.gu e) (point_map hp e),
    tor_closed hc _ (map_unit c.tu e) (point_map hq e),?_⟩
  rw [← ev_map]
  exact (c.reg.map e).ne_zero

end WN.Regular
end

noncomputable section
namespace WN.Regular
open WY WG WC

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {n : ℕ} {G : Set (M k n)} {u : ↥G → A →ₐ[k] k} {x : M A n}
    {v : Index G → B →ₐ[k] k} {g t : M B n}

def base (h : GroupData G) (s : Index G) : ↥G :=
  ⟨ad s.1.val s.2.val,(h.group _ ((h.group _ s.1.property).2.2 _ s.2.property.1.1)).2.2 _
    (h.group _ s.1.property).2.1⟩

theorem cover [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (c : Source G u x) (d : Sample G v g t) :
    ∃ φ : A →ₐ[k] B, Function.Injective φ ∧ x.map φ = ad g t ∧
      ∀ s a, v s (φ a) = u (base h s) a := by
  have hy (s : Index G) : (ad g t).map (v s) = (base h s).val := by
    rw [ad_map d.gu,d.specG,d.specT]
    rfl
  have hu : IsUnit (ad g t).det := by
    rw [ad,Matrix.det_mul,Matrix.det_mul]
    exact (d.gu.mul d.tu).mul (Matrix.isUnit_nonsing_inv_det _ d.gu)
  obtain ⟨φ,hφ⟩ := c.pull d.sep (base h) (ad g t) hu hy
  refine ⟨φ,?_,?_,hφ⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨m,q,hq⟩ := c.rep a
    have hz : WG.zero G q := by
      apply dense_regular h hi hc ht hm h hi (Set.Subset.refl _) (fun _ H => H.1)
      rintro _ ⟨y,hyg,z,hzt,rfl⟩
      let s : Index G := (⟨y,hyg⟩,⟨z,hzt⟩)
      change MvPolynomial.eval (coords (base h s).val) q = 0
      simp only [← ev_self,hq,← hφ,ha,map_zero,mul_zero]
    apply c.sep
    intro s
    have he := hz _ s.property
    rw [← ev_self,hq s,ev_detPoly] at he
    exact ((h.det s.property).pow _).mul_right_eq_zero.mp he
  · apply d.sep.mat
    intro s
    rw [hy,← c.spec (base h s)]
    exact Matrix.ext fun i j => hφ s (x i j)

theorem Sample.diagonal (d : Sample G v g t) :
    t = Matrix.diagonal (fun i => t i i) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp
  rw [Matrix.diagonal_apply_ne _ he]
  apply d.sep
  intro s
  change t.map (v s) i j = 0
  rw [d.specT]
  exact s.2.property.1.2 _ _ he

variable [Algebra A B] [IsScalarTower k A B]

theorem Sample.integral (d : Sample G v g t) (hx : x.map (algebraMap A B) = ad g t)
    (f : P k n) : IsIntegral A (ev t f) := by
  have hd (i) : IsIntegral A (t i i) := by
    refine ⟨x.charpoly,x.charpoly_monic,?_⟩
    change Polynomial.aeval (t i i) x.charpoly = 0
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,← Matrix.charpoly_map,hx,
      ad,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ d.gu,
      Matrix.one_mul,d.diagonal,Matrix.charpoly_diagonal,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [ev,MvPolynomial.aeval_C,IsScalarTower.algebraMap_apply k A B]
    exact isIntegral_algebraMap
  | add f z hf hz =>
    rw [map_add]
    exact hf.add hz
  | mul_X f j hf =>
    rw [map_mul]
    apply hf.mul
    rw [ev,MvPolynomial.aeval_X,coords]
    by_cases he : j.1 = j.2
    · rw [he]
      exact hd _
    rw [d.diagonal,Matrix.diagonal_apply_ne _ he]
    exact isIntegral_zero

end WN.Regular
end

noncomputable section
namespace WN.Regular
open WY WG WC

variable {k C : Type} [Field k] [CommRing C] [Algebra k C]
    {n : ℕ} {G : Set (M k n)}

def twist (σ : Equiv.Perm (Fin n)) (u : M C n) : M C n :=
  Matrix.diagonal fun i => u (σ i) (σ i)

theorem twist_map (σ : Equiv.Perm (Fin n)) (u : M C n) (e : C →ₐ[k] k) :
    (twist σ u).map e = twist σ (u.map e) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [twist]
  simp [twist,h]

theorem ev_scaled (u v : M C n) (d : C) (he : ∀ i j, d * u i j = d * v i j)
    (f : P k n) : d * ev u f = d * ev v f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev]
  | add f g hf hg => rw [map_add,map_add,mul_add,mul_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,← mul_assoc,hf,mul_assoc,mul_comm (ev v f),← mul_assoc]
    rw [show ev (k:=k) u (MvPolynomial.X i) = u i.1 i.2 from MvPolynomial.aeval_X _ _,
      he,show ev (k:=k) v (MvPolynomial.X i) = v i.1 i.2 from MvPolynomial.aeval_X _ _]
    ring

theorem perm_scaled (r u v : M C n) (hu : u = Matrix.diagonal (fun i => u i i))
    (hv : v = Matrix.diagonal (fun i => v i i)) (he : r * u = v * r)
    (σ : Equiv.Perm (Fin n)) (f : P k n) :
    (∏ i, r i (σ i)) * ev (twist σ u) f = (∏ i, r i (σ i)) * ev v f := by
  apply ev_scaled
  intro i j
  by_cases h : i = j
  · subst j
    rw [twist,Matrix.diagonal_apply_eq]
    have eq := congrArg (fun z : M C n => z i (σ i)) he
    rw [hu,hv] at eq
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at eq
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem (fun l => r l (σ l)) (Finset.mem_univ i)
    rw [hc,mul_comm (r i (σ i)),mul_assoc,eq,mul_comm (v i i),← mul_assoc]
  rw [twist,Matrix.diagonal_apply_ne _ h,hv,Matrix.diagonal_apply_ne _ h]

def admissible (G : Set (M k n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x : Norm G, ∀ i, x.val i (σ i) ≠ 0

def Invariant (G : Set (M k n)) (f : P k n) : Prop :=
  ∀ σ, admissible G σ → ∀ t, T G t → ev (twist σ t) f = ev t f

theorem exact_overlap [IsAlgClosed k] [Algebra.FiniteType k C]
    (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    (r u v : M C n) (hu : u = Matrix.diagonal (fun i => u i i))
    (hv : v = Matrix.diagonal (fun i => v i i)) (he : r * u = v * r)
    (hp : ∀ e : C →ₐ[k] k, r.map e ∈ G ∧ u.map e ∈ regTor G ∧ v.map e ∈ regTor G)
    (f : P k n) (hf : ∀ σ, admissible G σ → ev (twist σ u) f = ev u f) :
    ev u f = ev v f := by
  by_contra hn
  let z := ev u f - ev v f
  let J : Ideal C := LinearMap.ker (LinearMap.mul C C z)
  have hne : J ≠ ⊤ := by
    intro hJ
    have h1 : 1 ∈ J := hJ.symm ▸ Submodule.mem_top
    change z * 1 = 0 at h1
    exact hn (sub_eq_zero.mp ((mul_one z).symm.trans h1))
  obtain ⟨e,hJ⟩ := WN.Ring.point_of_ne_top k J hne
  obtain ⟨hr,hx,hy⟩ := hp e
  have ha : ad (r.map e) (u.map e) = v.map e := by
    rw [ad, ← Matrix.map_mul,he,Matrix.map_mul,Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hr)]
  have hnorm := regular_normal h ht hm hr hx.1.2 (discr_Cartan hx.2)
    (by rw [ha]; exact hy.1.2) (by rw [ha]; exact discr_Cartan hy.2)
  obtain ⟨σ,hσ⟩ := nz_perm _ (h.det hr)
  have heq := perm_scaled r u v hu hv he σ f
  rw [hf σ ⟨⟨_,hnorm⟩,hσ⟩] at heq
  have he' : (∏ i, r i (σ i)) ∈ J := by
    change z * _ = 0
    rw [mul_comm,show z = ev u f - ev v f from rfl,mul_sub,heq,sub_self]
  have hz := hJ _ he'
  rw [map_prod] at hz
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => hσ i) hz

end WN.Regular
end

noncomputable section
namespace WN.Regular
open WY WG WC
open scoped TensorProduct nonZeroDivisors

variable {k A B C : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] {n : ℕ} {G : Set (M k n)} {u : ↥G → A →ₐ[k] k} {x : M A n}
    {v : Index G → B →ₐ[k] k} {g t : M B n}

theorem Sample.diag_map (d : Sample G v g t) (i : B →ₐ[k] C) :
    t.map i = Matrix.diagonal (fun l => t.map i l l) := by
  ext l m
  by_cases h : l = m
  · subst m
    simp
  have he := congrArg (fun z : M B n => z l m) d.diagonal
  simp only [Matrix.diagonal_apply_ne _ h] at he
  simp [h,he]

theorem Sample.twist_invariance (d : Sample G v g t) {f : P k n} (hf : Invariant G f)
    (i : B →ₐ[k] C) (σ) (hσ : admissible G σ) : ev (twist σ (t.map i)) f = ev (t.map i) f := by
  have he : ev (twist σ t) f = ev t f := by
    apply d.sep.eq
    intro s
    rw [ev_map,ev_map,twist_map,d.specT]
    exact hf σ hσ _ s.2.property.1
  have eq : (twist σ t).map i = twist σ (t.map i) := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [twist]
    simp [twist,h]
  rw [← eq,← ev_map,← ev_map,he]

theorem inv_map (x : M B n) (hx : IsUnit x.det) (i : B →ₐ[k] C) :
    x⁻¹.map i = (x.map i)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul,Matrix.mul_nonsing_inv _ hx,Matrix.map_one _ (map_zero _) (map_one _)]

theorem Sample.exact [IsAlgClosed k] [Algebra.FiniteType k C]
    (h : GroupData G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (d : Sample G v g t) (i j : B →ₐ[k] C) (he : (ad g t).map i = (ad g t).map j)
    {f : P k n} (hf : Invariant G f) : i (ev t f) = j (ev t f) := by
  let r := g⁻¹.map j * g.map i
  rw [ev_map,ev_map]
  refine exact_overlap h ht hm r _ _ (d.diag_map i) (d.diag_map j) ?_ ?_ f (d.twist_invariance hf i)
  · have hu (w : B →ₐ[k] C) : IsUnit (g.map w).det := by
      change IsUnit (w.mapMatrix g).det
      rw [← AlgHom.map_det]
      exact d.gu.map _
    rw [ad_map d.gu,ad_map d.gu] at he
    unfold ad at he
    unfold r
    rw [inv_map g d.gu,Matrix.mul_assoc]
    have eq := congrArg (fun z : M C n => z * g.map i) he
    simp only [Matrix.nonsing_inv_mul_cancel_right _ _ (hu i)] at eq
    rw [eq,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ (hu j),
      Matrix.mul_assoc]
  · intro e
    obtain ⟨hi,hi'⟩ := d.char hc (e.comp i)
    obtain ⟨hj,hj'⟩ := d.char hc (e.comp j)
    refine ⟨?_,hi',hj'⟩
    unfold r
    rw [Matrix.map_mul]
    change g⁻¹.map (e.comp j) * g.map (e.comp i) ∈ G
    rw [inv_map g d.gu]
    exact (h.group _ (h.group _ hj).2.1).2.2 _ hi

variable [Algebra A B] [IsScalarTower k A B] [Algebra.FiniteType k B]

theorem Sample.tensor [IsAlgClosed k] (h : GroupData G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (d : Sample G v g t)
    (hx : x.map (algebraMap A B) = ad g t)
    {f : P k n} (hf : Invariant G f) : ev t f ⊗ₜ[A] 1 = 1 ⊗ₜ[A] ev t f := by
  let C := B ⊗[A] B
  let i : B →ₐ[A] C := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[A] C := Algebra.TensorProduct.includeRight
  have hf' : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  have ht' : Algebra.FiniteType k C := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k B) (inferInstance : Algebra.FiniteType B C)
  refine d.exact h hc ht hm (i.restrictScalars k) (j.restrictScalars k) ?_ hf
  rw [← hx]
  ext a b
  change i (algebraMap A B (x a b)) = j (algebraMap A B (x a b))
  rw [i.commutes,j.commutes]

end WN.Regular
end

noncomputable section
namespace WN.Regular
open WY WG WC
open scoped nonZeroDivisors

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {G : Set (M k n)}

theorem on_reg (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G)
    {f : P k n} (hf : Invariant G f) :
    ∃ (m : ℕ) (q : P k n), ∀ g ∈ G, ∀ t ∈ regTor G,
      ev (ad g t) q = t.det^m * ev t f := by
  obtain ⟨A,_,_,_,_,u,x,c⟩ := source h hi
  obtain ⟨B,_,_,_,_,v,g,t,d⟩ := sample h hi hc ht hm
  obtain ⟨φ,hφ,hx,he⟩ := cover h hi hc ht hm c d
  have hA := c.normal p h hc
  let _ := φ.toAlgebra
  have hnd (a : A) (ha : a ≠ 0) : algebraMap A B a ∈ B⁰ :=
    mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff φ hφ).mpr ha)
  obtain ⟨a,ha⟩ := integral_equalizer hnd (ev t f) (d.integral hx f) (d.tensor h hc ht hm hx hf)
  obtain ⟨m,q,hq⟩ := c.rep a
  refine ⟨m,q,fun b hb z hz => ?_⟩
  let s : Index G := (⟨b,hb⟩,⟨z,hz⟩)
  have hv : u (base h s) a = ev z f := by
    rw [← he]
    change v s (algebraMap A B a) = _
    rw [ha,ev_map,d.specT]
  have hdet : (ad b z).det = z.det := by
    rw [ad,Matrix.det_mul,Matrix.det_mul,mul_comm b.det, mul_assoc,← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ (h.det hb),Matrix.det_one,mul_one]
  exact (hq (base h s)).trans (by
    change ev (ad b z) (detPoly k n)^m * u (base h s) a = _
    rw [ev_detPoly,hdet,hv])

theorem extend_class (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G)
    {f : P k n} (hf : Invariant G f) :
    ∃ (m : ℕ) (q : P k n),
      (∀ g ∈ G, ∀ x ∈ G, ev (ad g x) q = ev x q) ∧
      ∀ t, T G t → ev t q = t.det^m * ev t f := by
  obtain ⟨m,q,hq⟩ := on_reg p h hi hc ht hm hf
  refine ⟨m,q,?_,?_⟩
  · intro g hg x hx
    have hz : WG.zero G (WC.conj g q - q) := by
      apply dense_regular h hi hc ht hm h hi (Set.Subset.refl _) (fun _ H => H.1)
      rintro _ ⟨b,hb,z,hz,rfl⟩
      rw [← ev_self,map_sub,conj_eval,← ad_mul,hq _ ((h.group _ hg).2.2 _ hb) _ hz,
        hq _ hb _ hz,sub_self]
    rw [← conj_eval,← sub_eq_zero,← map_sub,ev_self]
    exact hz _ hx
  · intro t ht'
    have hz : WG.zero (regTor G) (q-detPoly k n ^ m * f) := by
      intro z hz
      rw [← ev_self,map_sub,map_mul,map_pow,ev_detPoly,← ad_one z, hq _ h.one _ hz,
        ad_one, sub_self]
    have he := zero_regTor h hi hc ht hm hz _ ht'
    rwa [← ev_self,map_sub,map_mul,map_pow,ev_detPoly,sub_eq_zero] at he

end WN.Regular
end

end LiuWeyl
