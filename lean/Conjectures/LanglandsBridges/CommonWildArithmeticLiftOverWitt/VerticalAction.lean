import Mathlib
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GaussAction
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.RationalApproximation
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.TameTests
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.WildInertia

section WLAct

/-! The two induced actions for a fixed specialization. -/
namespace WL

theorem induced {T k K V Ω E : Type} [CommRing T] [Field k] [Field K]
    [Algebra (PowerSeries T) K] [NontriviallyNormedField V] [CompleteSpace V]
    [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω]
    [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (s : T →+* k) (hs : Function.Surjective s)
    (b : K →+* V) (j : AlgebraicClosure K →+* Ω) (res : Ω → AlgebraicClosure E)
    (hV : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (hj : ∀ x : K, j (algebraMap K (AlgebraicClosure K) x) = algebraMap V Ω (b x))
    (hna : ∀ x y : Ω, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hz : ∀ x : Ω, ‖x‖ ≤ 1 → (res x = 0 ↔ ‖x‖ < 1))
    (hop : ∀ x y : Ω, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      res (x+y) = res x + res y ∧ res (x*y) = res x * res y)
    (honto : ∀ a : AlgebraicClosure E, ∃ x : Ω, ‖x‖ ≤ 1 ∧ res x = a)
    (hA : ∀ x : PowerSeries T,
      let y := algebraMap V Ω (b (algebraMap (PowerSeries T) K x))
      ‖y‖ ≤ 1 ∧ res y = algebraMap E (AlgebraicClosure E)
        (algebraMap (PowerSeries k) E (PowerSeries.map s x))) :
    ∃ (ρ : (Ω ≃ₐ[V] Ω) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
      (ν : (Ω ≃ₐ[V] Ω) →* (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)),
      (∀ t x, j (ρ t x) = t (j x)) ∧ (∀ t x, ‖x‖ ≤ 1 → res (t x) = ν t (res x)) := by
  obtain ⟨ρ,hρ⟩ := restrict_aut b j hj
  have R : ResidueLaws res := ⟨hna,hz,hop,honto⟩
  have hfix (f : AlgebraicClosure E →+* AlgebraicClosure E)
      (hf : ∀ x : V, ‖algebraMap V Ω x‖ ≤ 1 →
        f (res (algebraMap V Ω x)) = res (algebraMap V Ω x)) :
      ∀ a : E, f (algebraMap E (AlgebraicClosure E) a) = algebraMap E (AlgebraicClosure E) a := by
    have hPS (a : PowerSeries k) :
        f (algebraMap E (AlgebraicClosure E) (algebraMap (PowerSeries k) E a)) =
          algebraMap E (AlgebraicClosure E) (algebraMap (PowerSeries k) E a) := by
      obtain ⟨x,rfl⟩ := PowerSeries.map_surjective s hs a
      obtain ⟨hb,he⟩ := hA x
      rw [← he]
      exact hf _ hb
    intro a
    obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries k) a
    rw [map_div₀, map_div₀, hPS, hPS]
  obtain ⟨ν,hν⟩ := R.induce_group hV hfix
  exact ⟨ρ,ν,hρ,hν⟩

end WL

end WLAct

section WLActRoots

/-! Reduction on the union of the tame root sets. -/
namespace WL

private theorem separate_exponents {F : Type} [Field F] {z : F} (hz : z ≠ 0)
    (hi : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) {m n : ℕ} (he : z^m = z^n) : m = n := by
  have hlt (a b : ℕ) (hab : a < b) : z^a ≠ z^b := by
    intro h
    apply hi (b-a) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero a hz)
    rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one, h]
  exact le_antisymm (le_of_not_gt fun h => hlt n m h he.symm) (le_of_not_gt fun h => hlt m n h he)

private theorem unit_root {p : ℕ} {F Ω : Type} [Field F] [NontriviallyNormedField Ω]
    (j : F →+* Ω) {z x : F} (hz : ‖j z‖ = 1) (hx : IsRootData p z x) : ‖j x‖ = 1 := by
  obtain ⟨n,hn,_,he⟩ := hx
  apply norm_of_power hn
  rw [← map_pow]
  rcases he with h|h
  · rw [h,map_one,norm_one]
  · rw [h,hz]

private theorem separate_roots {p : ℕ} [Fact p.Prime] {F Ω L : Type} [Field F]
    [NontriviallyNormedField Ω] [Field L] [CharP L p]
    (j : F →+* Ω) {res : Ω → L} (R : ResidueLaws res) {z : F} (hz : ‖j z‖ = 1)
    (hi : ∀ n : ℕ, 0 < n → res (j z) ^ n ≠ 1) {x y : F}
    (hx : IsRootData p z x) (hy : IsRootData p z y) (h : res (j x) = res (j y)) : x = y := by
  have bx := unit_root j hz hx
  have by' := unit_root j hz hy
  obtain ⟨n,hn,hpn,he⟩ := hx
  obtain ⟨m,hm,hpm,hf⟩ := hy
  have hinj {q : ℕ} (hqn : ¬ p ∣ q) (hq : x^q = y^q) : x = y := by
    have hq' : (q : L) ≠ 0 := mt (CharP.cast_eq_zero_iff L p q).mp hqn
    exact j.injective (R.power_inj hq' bx by' (by rw [← map_pow, ← map_pow, hq]) h)
  have hpow : res (j (x^n)) ^ m = res (j (y^m)) ^ n := by
    rw [map_pow, map_pow, R.power bx, R.power by', h, ← pow_mul, ← pow_mul, mul_comm]
  rcases he with he|he <;> rcases hf with hf|hf
  · have hp : p.Prime := Fact.out
    apply hinj (q := n*m) (fun hq => (hp.dvd_mul.mp hq).elim hpn hpm)
    rw [pow_mul, he, one_pow, mul_comm, pow_mul, hf, one_pow]
  · rw [he, hf, map_one, R.res_one, one_pow] at hpow
    exact (hi n hn hpow.symm).elim
  · rw [he, hf, map_one, R.res_one, one_pow] at hpow
    exact (hi m hm hpow).elim
  · rw [he,hf] at hpow
    have heq := separate_exponents (R.unit_ne hz) hi hpow
    subst m
    exact hinj hpn (he.trans hf.symm)

theorem root_reduction (p : ℕ) [Fact p.Prime] {K E Ω : Type} [Field K] [Field E] [CharP E p]
    [NontriviallyNormedField Ω] (zK : K) (zE : E) (j : AlgebraicClosure K →+* Ω)
    (res : Ω → AlgebraicClosure E) (R : ResidueLaws res)
    (hzK : ‖j (algebraMap K (AlgebraicClosure K) zK)‖ = 1)
    (hzres : res (j (algebraMap K (AlgebraicClosure K) zK)) =
      algebraMap E (AlgebraicClosure E) zE) (hz0 : zE ≠ 0)
    (hzinf : ∀ n : ℕ, 0 < n → zE ^ n ≠ 1) : RootReduction p zK zE j res := by
  have hz : algebraMap E (AlgebraicClosure E) zE ≠ 0 :=
    fun h => hz0 ((algebraMap E (AlgebraicClosure E)).injective (h.trans (map_zero _).symm))
  have hi (n : ℕ) (hn : 0 < n) :
      res (j (algebraMap K (AlgebraicClosure K) zK)) ^ n ≠ 1 := by
    rw [hzres, ← map_pow]
    exact fun h => hzinf n hn
      ((algebraMap E (AlgebraicClosure E)).injective (h.trans (map_one _).symm))
  refine ⟨fun _ hx => unit_root j hzK hx, ?_, ?_, ?_⟩
  · intro x hx
    apply (isRootData_iff hz).mp
    have hb := unit_root j hzK (show IsRootData p _ x from hx)
    obtain ⟨n,hn,hpn,he⟩ := hx
    refine ⟨n,hn,hpn,?_⟩
    change res (j x) ^ n = 1 ∨ res (j x) ^ n = _
    rw [← R.power hb, ← map_pow]
    rcases he with h|h
    · exact Or.inl (by rw [h,map_one,R.res_one])
    · exact Or.inr (by rw [h,hzres])
  · intro x hx y hy h
    exact separate_roots (p := p) j R hzK hi hx hy h
  · intro y hy
    obtain ⟨n,hn,hpn,he⟩ := (isRootData_iff (p := p) hz).mpr hy
    have hnL : (n : AlgebraicClosure E) ≠ 0 :=
      mt (CharP.cast_eq_zero_iff _ p n).mp hpn
    rcases he with h|h
    · have hb : ‖j 1‖ = 1 := by rw [map_one,norm_one]
      obtain ⟨x,hx,hxy⟩ := R.lift_power j hn hnL hb (y := y) (by rw [h,map_one,R.res_one])
      exact ⟨x,⟨n,hn,hpn,Or.inl hx⟩,hxy⟩
    · obtain ⟨x,hx,hxy⟩ := R.lift_power j hn hnL hzK (h.trans hzres.symm)
      exact ⟨x,⟨n,hn,hpn,Or.inr hx⟩,hxy⟩

end WL

end WLActRoots

section WLActX

/-! The class of the parameter in the fraction field has infinite multiplicative order. -/
namespace WL

theorem parameter_order (k E : Type) [Field k] [Field E]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E] :
    algebraMap (PowerSeries k) E PowerSeries.X ≠ 0 ∧
    ∀ n : ℕ, 0 < n → algebraMap (PowerSeries k) E PowerSeries.X ^ n ≠ 1 := by
  have hi := IsFractionRing.injective (PowerSeries k) E
  constructor
  · exact fun h => PowerSeries.X_ne_zero (hi (h.trans (map_zero _).symm))
  · intro n hn he
    rw [← map_pow] at he
    have h := congrArg PowerSeries.constantCoeff (hi (he.trans (map_one _).symm))
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hn.ne', map_one] at h
    exact zero_ne_one h

end WL

end WLActX

section WLSeriesCover

/-! A tensor product combines finitely many finite étale algebras inside
one common target. Only containment of the images is needed. -/

namespace WL

open scoped TensorProduct

variable {D L : Type} [CommRing D] [CommRing L] [Algebra D L]

theorem merge_covers {C B : Type} [CommRing C] [CommRing B] [Algebra D C] [Algebra D B]
    [Module.Finite D C] [Algebra.Etale D C] [Module.Finite D B] [Algebra.Etale D B]
    (e : C →ₐ[D] L) (f : B →ₐ[D] L) :
    ∃ (G : Type) (_ : CommRing G) (_ : Algebra D G) (g : G →ₐ[D] L),
      Module.Finite D G ∧ Algebra.Etale D G ∧
      Set.range e ⊆ Set.range g ∧ Set.range f ⊆ Set.range g := by
  let g : C ⊗[D] B →ₐ[D] L := Algebra.TensorProduct.lift e f (fun _ _ => Commute.all _ _)
  refine ⟨C ⊗[D] B, inferInstance, inferInstance, g, inferInstance,
    Algebra.Etale.comp D C _, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x ⊗ₜ[D] (1 : B), by simp [g]⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(1 : C) ⊗ₜ[D] x, by simp [g]⟩

theorem finite_cover (D : Type) [CommRing D] {L : Type} [CommRing L] [Algebra D L]
    (S : Finset L)
    (hs : ∀ x ∈ S, ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C) (e : C →ₐ[D] L),
      Module.Finite D C ∧ Algebra.Etale D C ∧ x ∈ Set.range e) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C) (e : C →ₐ[D] L),
      Module.Finite D C ∧ Algebra.Etale D C ∧ ∀ x ∈ S, x ∈ Set.range e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨D, inferInstance, inferInstance, Algebra.ofId D L, inferInstance, inferInstance, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨C,_,_,e,_,_,he⟩ := hs x (Finset.mem_insert_self _ _)
    obtain ⟨B,_,_,f,_,_,hf⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨G,gc,ga,g,fg,eg,h₁,h₂⟩ := merge_covers e f
    refine ⟨G,gc,ga,g,fg,eg,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact h₁ he
    · exact h₂ (hf y h)

end WL

end WLSeriesCover

section WLSeriesEtale

/-! Monic equations with unit derivative give finite étale covers. -/

namespace WL
open Polynomial
variable {D L : Type} [CommRing D] [CommRing L] [Algebra D L]

theorem etale_of_derivative (f : D[X]) (hf : f.Monic)
    (hd : IsUnit (aeval (AdjoinRoot.root f) (derivative f))) :
    Algebra.Etale D (AdjoinRoot f) := by
  let P : StandardEtalePair D := ⟨f,hf,derivative f,1,0,1,by simp⟩
  have hx : P.HasMap (AdjoinRoot.root f) :=
    ⟨(AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self, hd⟩
  let e := P.lift _ hx
  let g := AdjoinRoot.liftAlgHom f (Algebra.ofId D P.Ring) P.X P.hasMap_X.1
  have he : e P.X = AdjoinRoot.root f := P.lift_X _ hx
  have hg : g (AdjoinRoot.root f) = P.X := AdjoinRoot.liftAlgHom_root _ _ _ _
  have eg : e.comp g = AlgHom.id D (AdjoinRoot f) := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply,hg,he,AlgHom.id_apply]
  have ge : g.comp e = AlgHom.id D P.Ring := by
    apply P.hom_ext
    rw [AlgHom.comp_apply,he,hg,AlgHom.id_apply]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom e g eg ge)

theorem monic_cover (f : D[X]) (hf : f.Monic)
    (hd : IsUnit (aeval (AdjoinRoot.root f) (derivative f)))
    (x : L) (hx : aeval x f = 0) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C) (e : C →ₐ[D] L),
      Module.Finite D C ∧ Algebra.Etale D C ∧ x ∈ Set.range e := by
  exact ⟨AdjoinRoot f, inferInstance, inferInstance,
    AdjoinRoot.liftAlgHom f (Algebra.ofId D L) x hx,
    hf.finite_adjoinRoot, etale_of_derivative f hf hd,
    AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root _ _ _ _⟩

theorem radical_cover (u : D) (hu : IsUnit u) (n : ℕ) (hn : 0 < n)
    (hn' : IsUnit (n : D)) (x : L) (hx : x ^ n = algebraMap D L u) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C) (e : C →ₐ[D] L),
      Module.Finite D C ∧ Algebra.Etale D C ∧ x ∈ Set.range e := by
  let f := X^n - C u
  have hroot (A : Type) [CommRing A] [Algebra D A] (a : A) :
      aeval a f = 0 ↔ a ^ n = algebraMap D A u := by
    simp only [f,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]
  refine monic_cover f (monic_X_pow_sub_C _ hn.ne') ?_ x ((hroot _ x).mpr hx)
  have he := (hroot _ (AdjoinRoot.root f)).mp
    ((AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self)
  have hr : IsUnit (AdjoinRoot.root f) :=
    isUnit_of_dvd_unit (dvd_pow_self _ hn.ne') (he.symm ▸ hu.map (algebraMap D (AdjoinRoot f)))
  rw [show derivative f = C (n : D) * X ^ (n-1) by
    simp only [f,map_sub,derivative_X_pow,derivative_C,sub_zero]]
  rw [map_mul,aeval_C,map_pow,aeval_X]
  exact (hn'.map _).mul (hr.pow _)

end WL

end WLSeriesEtale

section WLSeriesTame

/-! A finite collection of tame radicals lies in one finite étale cover
after the parameter has been inverted. -/

namespace WL

theorem tame_cover (p : ℕ) {T k : Type} [CommRing T] [IsLocalRing T] [Field k] [CharP k p]
    (s : T →+* k) (hs : Function.Surjective s)
    (d : PowerSeries T) (hx : PowerSeries.X ∣ d)
    {L : Type} [Field L] [Algebra (PowerSeries T) L] [Algebra (Localization.Away d) L]
    [IsScalarTower (PowerSeries T) (Localization.Away d) L]
    (S : Finset L) (hS : ∀ x ∈ S, ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧
      (x ^ n = 1 ∨ x ^ n = algebraMap (PowerSeries T) L PowerSeries.X)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra (Localization.Away d) C)
      (e : C →ₐ[Localization.Away d] L),
      Module.Finite (Localization.Away d) C ∧ Algebra.Etale (Localization.Away d) C ∧
      ∀ x ∈ S, x ∈ Set.range e := by
  let D := Localization.Away d
  apply finite_cover D S
  intro x hx'
  obtain ⟨n,hn,hp,he⟩ := hS x hx'
  have ht : IsUnit (n : T) := by
    rw [← IsLocalRing.notMem_maximalIdeal,
      ← IsLocalRing.ker_eq_maximalIdeal s hs, RingHom.mem_ker, map_natCast,
      CharP.cast_eq_zero_iff k p]
    exact hp
  have hA : IsUnit (n : PowerSeries T) := by
    simpa only [map_natCast] using ht.map (algebraMap T (PowerSeries T))
  have hD : IsUnit (n : D) := by
    simpa only [map_natCast] using hA.map (algebraMap (PowerSeries T) D)
  rcases he with he | he
  · exact radical_cover (1 : D) isUnit_one n hn hD x (he.trans (map_one _).symm)
  · have hu : IsUnit (algebraMap (PowerSeries T) D PowerSeries.X) :=
      IsLocalization.Away.isUnit_of_dvd d hx
    rw [IsScalarTower.algebraMap_apply (PowerSeries T) D L] at he
    exact radical_cover _ hu n hn hD x he

end WL

end WLSeriesTame

section WLCoverBridge

noncomputable section
open scoped Classical
namespace WL

/-! A finite quotient and finitely many tame coordinates can be detected
by one finite étale algebra on the very same open subset. -/

variable {K T k : Type} [Field K] [CommRing T] [Field k]

def Detected (D : Type) [CommRing D] [Algebra D K] (P : AG K → Prop) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C)
    (e : C →ₐ[D] AlgebraicClosure K), Module.Finite D C ∧ Algebra.Etale D C ∧
    ∀ g : AG K, (∀ x, g (e x) = e x) → P g

theorem Detected.mono {D : Type} [CommRing D] [Algebra D K] {P Q : AG K → Prop}
    (h : Detected D P) (he : ∀ g, P g → Q g) : Detected D Q := by
  obtain ⟨C,c,a,e,hf,ht,hd⟩ := h
  exact ⟨C,c,a,e,hf,ht,fun g hg => he g (hd g hg)⟩

theorem Detected.inter {D : Type} [CommRing D] [Algebra D K] {P Q : AG K → Prop}
    (h : Detected D P) (h' : Detected D Q) : Detected D (fun g => P g ∧ Q g) := by
  obtain ⟨C,c,a,e,hf,ht,hd⟩ := h
  obtain ⟨C',c',a',e',hf',ht',hd'⟩ := h'
  obtain ⟨B,b,i,f,hb,hb',he,he'⟩ := merge_covers e e'
  refine ⟨B,b,i,f,hb,hb',fun g hg => ⟨hd g ?_,hd' g ?_⟩⟩
  · intro x
    obtain ⟨y,hy⟩ := he (Set.mem_range_self (f := e) x)
    rw [← hy,hg]
  · intro x
    obtain ⟨y,hy⟩ := he' (Set.mem_range_self (f := e') x)
    rw [← hy,hg]

theorem Detected.ring_form {D : Type} [CommRing D] [Algebra D K] {P : AG K → Prop}
    (h : Detected D P) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C) (e : C →+* AlgebraicClosure K),
      Module.Finite D C ∧ Algebra.Etale D C ∧
      (∀ x : D, e (algebraMap D C x) =
        algebraMap K (AlgebraicClosure K) (algebraMap D K x)) ∧
      ∀ g : AG K, (∀ x, g (e x) = e x) → P g := by
  obtain ⟨C,c,a,e,hf,ht,hd⟩ := h
  exact ⟨C,c,a,e.toRingHom,hf,ht, fun x =>
    (e.commutes x).trans (IsScalarTower.algebraMap_apply D K _ x),hd⟩

abbrev par (T K : Type) [CommRing T] [Field K] [Algebra (PowerSeries T) K] :=
  algebraMap (PowerSeries T) K PowerSeries.X

theorem detect_coordinates (p : ℕ) [CharP k p] [IsLocalRing T]
    (s : T →+* k) (hs : Function.Surjective s)
    (d : PowerSeries T) (hx : PowerSeries.X ∣ d) [Algebra (PowerSeries T) K]
    [Algebra (Localization.Away d) K] [IsScalarTower (PowerSeries T) (Localization.Away d) K]
    (S : Finset (AlgebraicClosure K)) (hS : ∀ x ∈ S, IsRootData p (inc (par T K)) x) :
    Detected (Localization.Away d) (fun g : AG K => ∀ x ∈ S, g x = x) := by
  obtain ⟨C,c,a,e,hf,ht,hd⟩ := tame_cover p s hs d hx S hS
  refine ⟨C,c,a,e,hf,ht,fun g hg x h => ?_⟩
  obtain ⟨y,rfl⟩ := hd x h
  exact hg y

end WL

end

end WLCoverBridge

section WLVertical

noncomputable section
open scoped Classical
namespace WL

/-! Vertical specialization is expressed entirely in terms of the maps
and norm laws from the statement. -/

variable {T k E : Type} [CommRing T] [Field k] [Field E] [Algebra (PowerSeries k) E]
    [IsFractionRing (PowerSeries k) E] {K V Ω : Type} [Field K] [Algebra (PowerSeries T) K]
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω]

structure Vertical (s : T →+* k) (b : K →+* V)
    (j : AlgebraicClosure K →+* Ω) (res : Ω → AlgebraicClosure E) : Prop
    extends ResidueLaws res where
  dense : DenseRange b
  norm : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖
  compat : ∀ x : K, j (inc x) = algebraMap V Ω (b x)
  ps : ∀ x : PowerSeries T,
      let y := algebraMap V Ω (b (algebraMap (PowerSeries T) K x))
      ‖y‖ ≤ 1 ∧ res y = inc (algebraMap (PowerSeries k) E (PowerSeries.map s x))

variable {s : T →+* k} {b : K →+* V} {j : AlgebraicClosure K →+* Ω}
    {res : Ω → AlgebraicClosure E} {p : ℕ} [Fact p.Prime] [CharP k p]

omit [IsFractionRing (PowerSeries k) E] [CompleteSpace V] [IsAlgClosure V Ω] in
theorem Vertical.base (v : Vertical s b j res) (x : PowerSeries T) :
    ‖j (inc (algebraMap (PowerSeries T) K x))‖ ≤ 1 ∧
      res (j (inc (algebraMap (PowerSeries T) K x))) =
        inc (algebraMap (PowerSeries k) E (PowerSeries.map s x)) := by
  rw [v.compat]
  exact v.ps x

omit [CompleteSpace V] [IsAlgClosure V Ω] in
theorem Vertical.roots (v : Vertical s b j res) (p : ℕ) [Fact p.Prime] [CharP k p] :
    RootReduction p (par T K) (par k E) j res := by
  have hE : CharP E p :=
    charP_of_injective_ringHom ((algebraMap (PowerSeries k) E).comp PowerSeries.C).injective p
  obtain ⟨h0,hinf⟩ := parameter_order k E
  obtain ⟨h1,h2⟩ := v.base PowerSeries.X
  rw [PowerSeries.map_X] at h2
  have h3 : ‖j (inc (par T K))‖ = 1 := by
    apply le_antisymm h1
    by_contra! hh
    have hz := (v.zero_iff _ h1).mpr hh
    rw [h2] at hz
    exact h0 ((algebraMap E (AlgebraicClosure E)).injective (hz.trans (map_zero _).symm))
  exact root_reduction p _ _ _ _ v.toResidueLaws h3 h2 h0 hinf

theorem Vertical.actions (v : Vertical s b j res) (hs : Function.Surjective s) :
    ∃ (ρ : Gal(Ω/V) →* AG K) (ν : Gal(Ω/V) →* AG E),
      (∀ t x, j (ρ t x) = t (j x)) ∧
      (∀ t x, ‖x‖ ≤ 1 → res (t x) = ν t (res x)) := by
  obtain ⟨⟨hna,hz,hop,honto⟩,_,hn,hj,hp⟩ := v
  exact induced s hs b j res hn hj hna hz hop honto hp

end WL

end

end WLVertical

section WLActVertical

/-! Surjectivity on the residue Galois group. A principal coefficient kernel
allows any bounded quotient of power series to be written with denominator
of norm one, after cancelling common factors. -/
namespace WL.Vertical

private theorem bounded_fraction {A E Ω : Type} [CommRing A] [Field E]
    [NontriviallyNormedField Ω] {res : Ω → AlgebraicClosure E} (R : ResidueLaws res)
    (i : A →+* Ω) (r : A →+* E)
    (hi : ∀ a, ‖i a‖ ≤ 1 ∧ res (i a) = inc (r a))
    (π : A) (hπ : r π = 0) (hk : ∀ a, r a = 0 → π ∣ a)
    (x : Ω) (hx : ‖x‖ ≤ 1) (a b : A) (hb : i b ≠ 0) (he : x * i b = i a) :
    res x ∈ Set.range inc := by
  have hp : ‖i π‖ < 1 := (R.zero_iff _ (hi π).1).mp (by rw [(hi π).2,hπ,map_zero])
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hb) hp
  clear hb
  induction n generalizing a b with
  | zero =>
    rw [pow_zero] at hn
    exact ((hi b).1.not_gt hn).elim
  | succ n ih =>
    have hr : res x * inc (r b) = inc (r a) := by
      rw [← (hi b).2,← (R.operations x _ hx (hi b).1).2,he,(hi a).2]
    by_cases h : r b = 0
    · have ha : r a = 0 := by
        apply inc.injective
        rw [← hr,h,map_zero,mul_zero]
      obtain ⟨a,rfl⟩ := hk _ ha
      obtain ⟨b,rfl⟩ := hk _ h
      rw [pow_succ',map_mul,norm_mul] at hn
      have hne : i π ≠ 0 := by
        intro hz
        simp [hz] at hn
      have hn' := lt_of_mul_lt_mul_left hn (norm_nonneg _)
      rw [map_mul,map_mul,mul_left_comm] at he
      exact ih a b (mul_left_cancel₀ hne he) hn'
    · refine ⟨r a / r b,?_⟩
      rw [map_div₀]
      exact ((eq_div_iff ((map_ne_zero inc).mpr h)).mpr hr).symm

variable {T k E : Type} [CommRing T] [Field k] [Field E]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    {K V Ω : Type} [Field K] [Algebra (PowerSeries T) K] [IsFractionRing (PowerSeries T) K]
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] {s : T →+* k} {b : K →+* V}
    {j : AlgebraicClosure K →+* Ω} {res : Ω → AlgebraicClosure E}

private theorem factor_series (s : T →+* k) {π : T}
    (hπ : RingHom.ker s = Ideal.span {π}) (w : PowerSeries T) (hw : PowerSeries.map s w = 0) :
    PowerSeries.C π ∣ w := by
  have h (n : ℕ) : π ∣ PowerSeries.coeff n w := by
    rw [← Ideal.mem_span_singleton,← hπ,RingHom.mem_ker,← PowerSeries.coeff_map,hw,map_zero]
  choose a ha using h
  refine ⟨PowerSeries.mk a,?_⟩
  ext n
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,← ha]

omit [CompleteSpace V] [IsAlgClosure V Ω] in
theorem residue_range (v : Vertical s b j res) (hp : ∃ a : T, RingHom.ker s = Ideal.span {a})
    (x : V) (hx : ‖x‖ ≤ 1) : res (algebraMap V Ω x) ∈ Set.range inc := by
  obtain ⟨π,hπ⟩ := hp
  obtain ⟨z,hz⟩ := v.dense.exists_dist_lt x zero_lt_one
  rw [dist_eq_norm] at hz
  let u := algebraMap V Ω
  have he : ‖u x - u (b z)‖ < 1 := by rw [← map_sub,v.norm]; exact hz
  have hi : ‖u x‖ ≤ 1 := (v.norm x).le.trans hx
  have hj : ‖u (b z)‖ ≤ 1 := by
    have h := v.bounded_add hi (show ‖-(u x - u (b z))‖ ≤ 1 by rw [norm_neg]; exact he.le)
    rwa [neg_sub,add_sub_cancel] at h
  rw [(v.equal_iff hi hj).mpr he]
  let i := (u.comp b).comp (algebraMap (PowerSeries T) K)
  let r := (algebraMap (PowerSeries k) E).comp (PowerSeries.map s)
  have hr : r (PowerSeries.C π) = 0 := by
    have hs : s π = 0 := by
      rw [← RingHom.mem_ker,hπ,Ideal.mem_span_singleton]
    rw [RingHom.comp_apply,PowerSeries.map_C,hs,map_zero,map_zero]
  have hk (w) (hw : r w = 0) : PowerSeries.C π ∣ w := by
    apply factor_series s hπ
    apply IsFractionRing.injective (PowerSeries k) E
    rw [map_zero]
    exact hw
  have : Nontrivial (PowerSeries T) := (algebraMap (PowerSeries T) K).domain_nontrivial
  obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective (PowerSeries T) z
  have hd' : i d ≠ 0 :=
    (map_ne_zero (u.comp b)).mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)
  apply bounded_fraction v.toResidueLaws i r v.ps _ hr hk _ hj a d hd'
  rw [map_div₀,map_div₀]
  exact div_mul_cancel₀ (i a) hd'

theorem surjective (v : Vertical s b j res) (hp : ∃ a : T, RingHom.ker s = Ideal.span {a})
    (ν : Gal(Ω/V) →* AG E) (hν : ∀ t x, ‖x‖ ≤ 1 → res (t x) = ν t (res x)) :
    Function.Surjective ν := by
  have hc : Continuous ν := by
    apply PL.continuous_gal_of_stabilizers
    intro y
    obtain ⟨x,hx,rfl⟩ := v.onto y
    change IsOpen (((MulAction.stabilizer (AG E) (res x)).comap ν) : Set Gal(Ω/V))
    refine Subgroup.isOpen_mono ?_ (stabilizer_isOpen_of_isIntegral (K := V) x)
    intro g hg
    exact (hν g x hx).symm.trans (congrArg res hg)
  let := compact_gal V Ω
  apply gal_surjective_of_fixed ν hc
  intro y hy σ
  obtain ⟨x,hx,rfl⟩ := v.onto y
  exact v.toResidueLaws.fixed_of_conjugate v.norm (v.residue_range hp) hx
    (fun g => (hν g x hx).trans (hy g)) σ

end WL.Vertical

end WLActVertical

section WLSeriesHensel

/-! Hensel factorization of a lifted coordinate. The constant unit
is separated into a root of unity and an n-th power, and the latter
root then lifts from constants to series. -/

namespace WL
open IsLocalRing

open Polynomial in
theorem hensel_power {A : Type} [CommRing A] (I : Ideal A) [HenselianRing A I]
    {n : ℕ} (hn : n ≠ 0) (hn' : IsUnit (n : A)) {u a : A}
    (ha : IsUnit a) (h : a^n-u ∈ I) : ∃ b : A, b^n = u ∧ b-a ∈ I := by
  let P := X^n - C u
  have he : P.eval a ∈ I := by rw [show P = _ from rfl,eval_sub,eval_pow,eval_X,eval_C]; exact h
  have hd : IsUnit (Ideal.Quotient.mk I (P.derivative.eval a)) := by
    unfold P
    rw [derivative_sub,derivative_X_pow,derivative_C,sub_zero,eval_mul,eval_C,eval_pow,eval_X]
    exact (hn'.mul (ha.pow _)).map _
  obtain ⟨b,hb,hi⟩ := HenselianRing.is_henselian P (monic_X_pow_sub_C _ hn) a he hd
  unfold P at hb
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hb
  exact ⟨b,hb,hi⟩

theorem residue_unit {T k : Type} [CommRing T] [IsLocalRing T] [Field k]
    {s : T →+* k} (hs : Function.Surjective s) {a : T} (ha : s a ≠ 0) : IsUnit a := by
  by_contra hn
  exact ha (RingHom.mem_ker.mp (by rw [ker_eq_maximalIdeal s hs]; exact hn))

theorem unit_power_factor {p n : ℕ} {T k : Type} [CommRing T] [IsLocalRing T]
    [Field k] [Finite k] [CharP k p] {s : T →+* k} (hs : Function.Surjective s)
    [IsAdicComplete (RingHom.ker s) T] (hn : 0 < n) (hp : ¬ p ∣ n) {a : T} (ha : IsUnit a) :
    ∃ ζ y : T, ζ ^ (Nat.card k - 1) = 1 ∧ IsUnit y ∧ y^n * ζ = a := by
  let := Fintype.ofFinite k
  have hq : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hq' : IsUnit ((Nat.card k - 1 : ℕ) : T) := by
    apply residue_unit hs
    rw [map_natCast,Nat.cast_sub hq.le,Nat.card_eq_fintype_card,FiniteField.cast_card_eq_zero,
      Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have he : a^(Nat.card k-1)-1 ∈ RingHom.ker s := by
    rw [RingHom.mem_ker,map_sub,map_pow,map_one,sub_eq_zero,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ (ha.map s).ne_zero
  obtain ⟨ζ,hζ,hζ'⟩ := hensel_power (RingHom.ker s) (by omega : Nat.card k - 1 ≠ 0) hq' ha he
  rw [RingHom.mem_ker,map_sub,sub_eq_zero] at hζ'
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_pow_eq_one hζ (by omega))
  have hn' : IsUnit (n : T) := by
    apply residue_unit hs
    rwa [map_natCast,Ne,CharP.cast_eq_zero_iff k p]
  have h1 : (1 : T)^n-a*z ∈ RingHom.ker s := by
    rw [one_pow,RingHom.mem_ker,map_sub,map_one,map_mul,← hζ',← map_mul,hz,map_one,sub_self]
  obtain ⟨y,hy,hy'⟩ := hensel_power (RingHom.ker s) hn.ne' hn' isUnit_one h1
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hy'
  exact ⟨ζ,y,hζ,residue_unit hs (hy' ▸ one_ne_zero),by rw [hy,mul_assoc,mul_comm z,hz,mul_one]⟩

open PowerSeries in
theorem parameter_factor {p n : ℕ} {T k : Type} [CommRing T] [IsLocalRing T]
    [Field k] [Finite k] [CharP k p] {s : T →+* k} (hs : Function.Surjective s)
    [IsAdicComplete (RingHom.ker s) T] (hn : 0 < n) (hp : ¬ p ∣ n) {U : PowerSeries T}
    (h₀ : constantCoeff U = 0) (h₁ : IsUnit (coeff 1 U)) :
    ∃ (ζ : T) (L : PowerSeries T), ζ ^ (Nat.card k - 1) = 1 ∧ IsUnit L ∧
      U = X * L^n * C ζ := by
  obtain ⟨V,hV⟩ := X_dvd_iff.mpr h₀
  rw [hV,coeff_one_mul] at h₁
  have ha : IsUnit (constantCoeff V) := by simpa using h₁
  obtain ⟨ζ,y,hζ,hy,he⟩ := unit_power_factor hs hn hp ha
  have hq : 1 < Nat.card k := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_pow_eq_one hζ (by omega))
  have hn' : IsUnit (n : PowerSeries T) := by
    have hu : IsUnit (n : T) := residue_unit hs
      (by rwa [map_natCast,Ne,CharP.cast_eq_zero_iff k p])
    simpa only [map_natCast] using hu.map (C (R := T))
  let I := Ideal.span ({X} : Set (PowerSeries T))
  have h : (C y)^n - V * C z ∈ I := by
    rw [show I = _ from rfl,Ideal.mem_span_singleton,X_dvd_iff,map_sub,map_pow,map_mul,
      constantCoeff_C,constantCoeff_C,← he,mul_assoc,hz,mul_one,sub_self]
  obtain ⟨L,hL,hL'⟩ := hensel_power I hn.ne' hn' (hy.map C) h
  rw [show I = _ from rfl,Ideal.mem_span_singleton,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero] at hL'
  refine ⟨ζ,L,hζ,isUnit_iff_constantCoeff.mpr (hL'.symm ▸ hy),?_⟩
  rw [hV,hL,mul_assoc X,mul_assoc V,← map_mul,mul_comm z,hz,map_one,mul_one]

end WL

end WLSeriesHensel

section WLSeriesRootChange

/-! Tame root agreement is preserved after multiplying the parameter
by a prime-to-p root of unity and a suitable n-th power. -/

namespace WL

variable {p : ℕ} {K E Ω : Type} [Field K] [Field E] [NontriviallyNormedField Ω]

theorem split_parameter_root [hp : Fact p.Prime] {z l a : K} (hz : z ≠ 0) (hl : l ≠ 0)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hpm : ¬ p ∣ m) (hpn : ¬ p ∣ n)
    (ha : a^m = 1) {x : AlgebraicClosure K} (hx : x^n = inc (z*l^n*a)) :
    ∃ y w, IsRootData p (inc z) y ∧ IsRootData p (inc z) w ∧ x = y*w*inc l := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (inc z) hn
  have hy0 : y ≠ 0 := by
    intro he
    rw [he,zero_pow hn.ne'] at hy
    exact (map_ne_zero inc).mpr hz hy.symm
  have hyl := mul_ne_zero hy0 ((map_ne_zero inc).mpr hl)
  let w := x / (y*inc l)
  have hw : w^n = inc a := by
    apply mul_left_cancel₀ (pow_ne_zero n hyl)
    rw [← mul_pow,show y*inc l * w = x from mul_div_cancel₀ x hyl,hx,
      mul_pow,hy,map_mul,map_mul,map_pow]
  have hpm' : ¬ p ∣ n*m := fun h => (hp.out.dvd_mul.mp h).elim hpn hpm
  refine ⟨y,w,⟨n,hn,hpn,Or.inr hy⟩,⟨n*m,Nat.mul_pos hn hm,hpm',Or.inl ?_⟩,?_⟩
  · rw [pow_mul,hw,← map_pow,ha,map_one]
  · rw [mul_right_comm]
    exact (mul_div_cancel₀ x hyl).symm

theorem RootAgree.product {z : K} {h : AG K} {g : AG E}
    {j : AlgebraicClosure K →+* Ω} {res : Ω → AlgebraicClosure E}
    (hg : RootAgree p z (res ∘ j) h g) (R : ResidueLaws res)
    (hu : ∀ a, IsRootData p (inc z) a → ‖j a‖ = 1)
    {y w : AlgebraicClosure K} (hy : IsRootData p (inc z) y) (hw : IsRootData p (inc z) w)
    {l : K} (hl : ‖j (inc l)‖ ≤ 1) (hgl : g (res (j (inc l))) = res (j (inc l))) :
    g (res (j (y*w*inc l))) = res (j (h (y*w*inc l))) := by
  have he (a b : AlgebraicClosure K) (ha : IsRootData p (inc z) a)
      (hb : IsRootData p (inc z) b) :
      res (j (a*b*inc l)) = res (j a) * res (j b) * res (j (inc l)) := by
    have hab : ‖j a * j b‖ ≤ 1 := by rw [norm_mul,hu a ha,hu b hb,mul_one]
    rw [map_mul,map_mul,(R.operations _ _ hab hl).2,
      (R.operations _ _ (hu _ ha).le (hu _ hb).le).2]
  have hy' : g (res (j y)) = res (j (h y)) := hg y hy
  have hw' : g (res (j w)) = res (j (h w)) := hg w hw
  rw [he _ _ hy hw,map_mul h,map_mul h,h.commutes,he _ _ (hy.gal h) (hw.gal h),
    map_mul,map_mul,hy',hw',hgl]

end WL

end WLSeriesRootChange

section WLSeriesAgree

/-! A single automorphism on the residue side simultaneously matches
the ordinary variable and an arbitrary lifted coordinate. -/

namespace WL
open PowerSeries

theorem card_sub_one_tame (k : Type) [Field k] [Finite k] (p : ℕ) [CharP k p] :
    0 < Nat.card k - 1 ∧ ¬ p ∣ Nat.card k - 1 := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  have h : 1 < Fintype.card k := Fintype.one_lt_card
  refine ⟨by omega,?_⟩
  rw [← CharP.cast_eq_zero_iff k p,Nat.cast_sub h.le,FiniteField.cast_card_eq_zero,
    Nat.cast_one,zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

namespace Vertical

variable {T k E : Type} [CommRing T] [Field k] [Field E] [Algebra (PowerSeries k) E]
    [IsFractionRing (PowerSeries k) E] {K V Ω : Type} [Field K] [Algebra (PowerSeries T) K]
    [NontriviallyNormedField V] [NontriviallyNormedField Ω] [Algebra V Ω]
    {s : T →+* k} {b : K →+* V} {j : AlgebraicClosure K →+* Ω} {res : Ω → AlgebraicClosure E}
    (v : Vertical s b j res)

include v

theorem parameter_norm (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    ‖j (inc (par T K))‖ = 1 :=
  (v.roots p).unit _ ⟨1,Nat.one_pos,hp.out.not_dvd_one,Or.inr (pow_one _)⟩

theorem agree_lift {p : ℕ} [Fact p.Prime] [CharP k p] [Finite k] [IsLocalRing T]
    [IsAdicComplete (RingHom.ker s) T] (hs : Function.Surjective s)
    {U : PowerSeries T} (h₀ : constantCoeff U = 0) (h₁ : IsUnit (coeff 1 U))
    {h : AG K} {g : AG E} (hg : RootAgree p (par T K) (res ∘ j) h g) :
    RootAgree p (algebraMap (PowerSeries T) K U) (res ∘ j) h g := by
  rintro x ⟨n,hn,hp,hx|hx⟩
  · exact hg x ⟨n,hn,hp,Or.inl hx⟩
  obtain ⟨ζ,L,hζ,hL,hU⟩ := parameter_factor hs hn hp h₀ h₁
  let f := algebraMap (PowerSeries T) K
  have hX : par T K ≠ 0 := by
    intro he
    have h' := v.parameter_norm p
    rw [he,map_zero,map_zero,norm_zero] at h'
    exact zero_ne_one h'
  have ha : f (C ζ) ^ (Nat.card k - 1) = 1 := by rw [← map_pow,← map_pow,hζ,map_one,map_one]
  have hx' : x^n = inc (par T K * f L ^ n * f (C ζ)) := by
    rw [hx,hU,map_mul f,map_mul f,map_pow f]
  obtain ⟨hm,hpm⟩ := card_sub_one_tame k p
  obtain ⟨y,w,hy,hw,he⟩ := split_parameter_root hX (hL.map f).ne_zero hm hn hpm hp ha hx'
  obtain ⟨hl,hl'⟩ := v.base L
  rw [he]
  exact hg.product v.toResidueLaws (v.roots p).unit hy hw hl
    (by rw [hl',g.commutes])

theorem agree_parameter (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k] [IsLocalRing T]
    [IsAdicComplete (RingHom.ker s) T] {B : Type} [CommRing B] [IsNoetherianRing B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Algebra B T]
    (r : B →+* k) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (hb : ∀ a, s (algebraMap B T a) = r a) (hs : Function.Surjective s)
    {U : PowerSeries T} (h₀ : constantCoeff U = 0) (h₁ : IsUnit (coeff 1 U))
    (h : AG K) : ∃ g : AG E, RootAgree p (par T K) (res ∘ j) h g ∧
      RootAgree p (algebraMap (PowerSeries T) K U) (res ∘ j) h g := by
  let ι := (algebraMap (PowerSeries T) K).comp (C.comp (algebraMap B T))
  have hB (a : B) : ‖j (inc (ι a))‖ ≤ 1 ∧ res (j (inc (ι a))) =
      inc (algebraMap (PowerSeries k) E (C (r a))) := by
    have he := v.base (C (algebraMap B T a))
    rw [map_C,hb] at he
    exact he
  have hw := (v.base X).2
  rw [map_X] at hw
  obtain ⟨g,hg⟩ := mixed_series p B k K E Ω r hr hk ι (par T K) j res
    v.toResidueLaws hB (v.parameter_norm p) hw h
  exact ⟨g,hg,v.agree_lift hs h₀ h₁ hg⟩

end Vertical
end WL

end WLSeriesAgree

section WLActAgree

/-! From equality on the vertical Galois group and a finite set of tame
coordinates to exact compatibility on the whole absolute Galois group. -/
namespace WL.Vertical

variable {T k E : Type} [CommRing T] [Field k] [Field E] [Algebra (PowerSeries k) E]
    [IsFractionRing (PowerSeries k) E] {K V Ω : Type} [Field K] [Algebra (PowerSeries T) K]
    [NontriviallyNormedField V] [NontriviallyNormedField Ω] [Algebra V Ω]
    {s : T →+* k} {b : K →+* V} {j : AlgebraicClosure K →+* Ω} {res : Ω → AlgebraicClosure E}
    (v : Vertical s b j res)

include v

theorem lifted_unit {U : PowerSeries T} (h₁ : IsUnit (PowerSeries.coeff 1 U)) :
    ‖j (inc (algebraMap (PowerSeries T) K U))‖ = 1 := by
  obtain ⟨hu,he⟩ := v.base U
  refine le_antisymm hu (le_of_not_gt ?_)
  intro h
  have hz := (v.zero_iff _ hu).mpr h
  rw [he,map_eq_zero_iff inc (inc (F := E)).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (PowerSeries k) E)] at hz
  apply (h₁.map s).ne_zero
  rw [← PowerSeries.coeff_map,hz,map_zero]

omit [IsFractionRing (PowerSeries k) E] in
private theorem match_power {p : ℕ} [CharP k p] {z : K}
    (hz : ‖j (inc z)‖ = 1) (ρ : Gal(Ω/V) →* AG K) (ν : Gal(Ω/V) →* AG E)
    (hρ : ∀ t x, j (ρ t x) = t (j x))
    (hν : ∀ t x, ‖x‖ ≤ 1 → res (t x) = ν t (res x))
    (t : Gal(Ω/V)) {h : AG K} (ht : RootAgree p z (res ∘ j) h (ν t))
    {e : ℕ} (he : 0 < e) (hpe : ¬p ∣ e) (x : AlgebraicClosure K)
    (hx : x^e = 1 ∨ x^e = inc z) : ρ t x = h x := by
  have : CharP E p := charP_of_injective_ringHom
    ((algebraMap (PowerSeries k) E).comp PowerSeries.C).injective p
  have he' : (e : AlgebraicClosure E) ≠ 0 := mt (CharP.cast_eq_zero_iff _ p e).mp hpe
  have hp (g : AG K) : j (g x)^e = j (x^e) := by
    rw [← map_pow,← map_pow]
    rcases hx with hy|hy
    · rw [hy,map_one]
    · rw [hy,g.commutes]
  have hn : ‖j (x^e)‖ = 1 := by
    rcases hx with hy|hy
    · rw [hy,map_one,norm_one]
    · rw [hy,hz]
  have hu (g : AG K) : ‖j (g x)‖ = 1 := norm_of_power he (by rw [hp,hn])
  have hu' : ‖j x‖ = 1 := norm_of_power he (by rw [← map_pow,hn])
  apply j.injective
  apply v.toResidueLaws.power_inj he' (hu _) (hu _) ((hp _).trans (hp _).symm)
  rw [hρ,hν _ _ hu'.le]
  exact ht x ⟨e,he,hpe,hx⟩

theorem tame_compatible (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k] [IsLocalRing T]
    [IsAdicComplete (RingHom.ker s) T] [IsFractionRing (PowerSeries T) K]
    [CompleteSpace V] [IsAlgClosure V Ω] {B : Type} [CommRing B] [IsNoetherianRing B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Algebra B T]
    (r : B →+* k) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (hb : ∀ a, s (algebraMap B T a) = r a) (hs : Function.Surjective s)
    (hp : ∃ a : T, RingHom.ker s = Ideal.span {a})
    {U : PowerSeries T} (h₀ : PowerSeries.constantCoeff U = 0) (h₁ : IsUnit (PowerSeries.coeff 1 U))
    (ρ : Gal(Ω/V) →* AG K) (ν : Gal(Ω/V) →* AG E)
    (hρ : ∀ t x, j (ρ t x) = t (j x))
    (hν : ∀ t x, ‖x‖ ≤ 1 → res (t x) = ν t (res x))
    {H Z : Type} [Group H] [Group Z] (θ : AG E →* H) (q : H →* Z)
    (hq : ∀ h, q h = 1 → ∃ w ∈ wild p (par k E), θ w = h)
    (f : AG K →* H) (hf : ∀ t, f (ρ t) = θ (ν t))
    {e : ℕ} (he : 0 < e) (hpe : ¬p ∣ e) {y : AlgebraicClosure K}
    (hy : y ^ e = inc (algebraMap (PowerSeries T) K U))
    (hcontrol : ∀ g h : AG K, g y = h y → (∀ c, c^e = 1 → g c = h c) → q (f g) = q (f h)) :
    ∀ h, ∃ g, RootAgree p (par T K) (res ∘ j) h g ∧ θ g = f h := by
  intro h
  obtain ⟨g,hg,hg'⟩ := v.agree_parameter p r hr hk hb hs h₀ h₁ h
  obtain ⟨t,rfl⟩ := v.surjective hp ν hν g
  have heq := v.match_power (v.lifted_unit h₁) ρ ν hρ hν t hg' he hpe
  have he' := hcontrol (ρ t) h (heq y (Or.inr hy)) (fun c hc => heq c (Or.inl hc))
  rw [hf] at he'
  have hz : q ((θ (ν t))⁻¹ * f h) = 1 := by rw [map_mul,map_inv,he',inv_mul_cancel]
  obtain ⟨w,hw,hw'⟩ := hq _ hz
  refine ⟨ν t * w,?_,by rw [map_mul,hw',mul_inv_cancel_left]⟩
  intro x hx
  have hspec : SpecialRoot p (inc (par k E)) ((res ∘ j) x) := ((v.roots p).bij.1 hx).1
  rw [AlgEquiv.mul_apply,hw _ hspec,hg _ hx]

end WL.Vertical

namespace WL

variable {F K H Z : Type} [Field F] [Field K] [Group H] [Group Z]

noncomputable def tameCoordinates (y : AlgebraicClosure F) (e : ℕ) :
    Finset (AlgebraicClosure F) := by
  classical
  exact insert y (Polynomial.nthRootsFinset e 1)

theorem transfer_control (q : H →* Z) (h : AG F →* H) (y : AlgebraicClosure F)
    {e : ℕ} (he : 0 < e)
    (hc : ∀ g g' : AG F, g y = g' y → (∀ c, c^e = 1 → g c = g' c) → q (h g) = q (h g'))
    (i : AlgebraicClosure F →+* AlgebraicClosure K) (f : AG K →* H) (h₀ : H)
    (ha : ∀ g : AG K, ∃ a : AG F, h a = f g ∧
      ∀ z ∈ tameCoordinates y e, g (i z) = i (a z)) :
    ∀ g g' : AG K, g (i y) = g' (i y) → (∀ c, c^e = 1 → g c = g' c) →
      q (h₀⁻¹ * f g * h₀) = q (h₀⁻¹ * f g' * h₀) := by
  classical
  intro g g' hy hμ
  obtain ⟨a,hg,hg'⟩ := ha g
  obtain ⟨b,hb,hb'⟩ := ha g'
  have hu (x) (hx : x ∈ tameCoordinates y e) (heq : g (i x) = g' (i x)) : a x = b x :=
    i.injective (((hg' x hx).symm.trans heq).trans (hb' x hx))
  have hc' : q (h a) = q (h b) := by
    apply hc _ _ (hu y (by simp [tameCoordinates]) hy)
    intro c hce
    apply hu c
    · unfold tameCoordinates
      exact Finset.mem_insert_of_mem ((Polynomial.mem_nthRootsFinset he 1).mpr hce)
    · exact hμ _ (by rw [← map_pow,hce,map_one])
  rw [← hg,← hb,map_mul,map_mul,map_mul,map_mul,hc']

end WL

namespace WL

/-- A single separating conjugate with compatible residues transfers the
vertical action, including the conjugation arising from the local coordinate. -/
theorem vertical_compatible {F E K J Ω₀ Ω G H : Type} [Field F] [Field E] [Field K] [Field J]
    [NontriviallyNormedField Ω₀] [NontriviallyNormedField Ω] [Group G] [Group H]
    (j₀ : AlgebraicClosure F →+* Ω₀) (res₀ : Ω₀ → AlgebraicClosure J)
    (j : AlgebraicClosure K →+* Ω) (res : Ω → AlgebraicClosure E)
    (i : AlgebraicClosure F →+* AlgebraicClosure K)
    (q : AlgebraicClosure J →+* AlgebraicClosure E)
    (π : AG E →* AG J) (hπ : ∀ g x, g (q x) = q (π g x))
    (θ₀ : AG J →* H) (θ : AG E →* H) (w : H)
    (hθ : ∀ g, θ₀ (π g) = w * θ g * w⁻¹)
    (h : AG F →* H) (x : AlgebraicClosure F)
    (sep : ∀ a a' : AG F, res₀ (j₀ (a x)) = res₀ (j₀ (a' x)) ↔ h a = h a')
    (φ : G →* AG F) (ν₀ : G →* AG J) (hν₀ : Function.Surjective ν₀)
    (hφ : ∀ d, h (φ d) = θ₀ (ν₀ d))
    (act : ∀ d, res₀ (j₀ (φ d x)) = ν₀ d (res₀ (j₀ x)))
    (f : AG K →* H) (hmatch : ∀ g : AG K, ∃ a : AG F, h a = f g ∧ g (i x) = i (a x))
    (align : ∀ a : AG F, ‖j (i (a x))‖ ≤ 1 ∧ res (j (i (a x))) = q (res₀ (j₀ (a x))))
    (g : AG K) (u : AG E) (hu : ∀ z, ‖j z‖ ≤ 1 → res (j (g z)) = u (res (j z))) :
    w⁻¹ * f g * w = θ u := by
  obtain ⟨a,ha,hax⟩ := hmatch g
  obtain ⟨d,hd⟩ := hν₀ (π u)
  have hx : ‖j (i x)‖ ≤ 1 ∧ res (j (i x)) = q (res₀ (j₀ x)) := align 1
  have he := hu (i x) hx.1
  rw [hax,(align a).2,hx.2,hπ,← hd,← act] at he
  have hh := (sep a (φ d)).mp (q.injective he)
  rw [← ha,hh,hφ,hd,hθ]
  group

end WL

end WLActAgree
