import Mathlib

namespace U05Chart
open MvPolynomial TensorProduct
noncomputable section

variable {k A B K I : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Field K] [Algebra k K]

abbrev Loc {A : Type} [CommRing A] (f : A) := Localization.Away f

variable {f : A} {t : B}

def extend (p : A →ₐ[k] K) (h : p f ≠ 0) : Loc f →ₐ[k] K :=
  IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.mpr h)

lemma extVal (p : A →ₐ[k] K) (h : p f ≠ 0) (a : A) :
    extend p h (algebraMap A (Loc f) a) = p a := by
  rw [extend, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

lemma frac [IsDomain A] [IsDomain B] (hf : f ≠ 0) (ht : t ≠ 0)
    (e : Loc f ≃ₐ[k] Loc t) :
    ∃ E : FractionRing A ≃ₐ[k] FractionRing B, ∀ a b d,
      e (algebraMap A (Loc f) a) * (algebraMap B (Loc t) t) ^ (d : ℕ) =
        algebraMap B (Loc t) b →
      E (algebraMap A (FractionRing A) a) * (algebraMap B (FractionRing B) t) ^ d =
        algebraMap B (FractionRing B) b := by
  let u := IsScalarTower.toAlgHom k A (FractionRing A)
  let v := IsScalarTower.toAlgHom k B (FractionRing B)
  have ha : u f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hf
  have hb : v t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr ht
  let _ := (extend u ha).toAlgebra
  let _ := (extend v hb).toAlgebra
  have ea (a : A) : algebraMap (Loc f) (FractionRing A) (algebraMap A (Loc f) a) =
      algebraMap A (FractionRing A) a := extVal _ ha _
  have eb (b : B) : algebraMap (Loc t) (FractionRing B) (algebraMap B (Loc t) b) =
      algebraMap B (FractionRing B) b := extVal _ hb _
  have _ : IsScalarTower A (Loc f) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq fun x => (ea x).symm
  have _ : IsScalarTower B (Loc t) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun x => (eb x).symm
  have _ : IsScalarTower k (Loc f) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq fun x => ((extend u ha).commutes x).symm
  have _ : IsScalarTower k (Loc t) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun x => ((extend v hb).commutes x).symm
  have _ := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers f)
    (Loc f) (FractionRing A)
  have _ := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers t)
    (Loc t) (FractionRing B)
  refine ⟨IsFractionRing.algEquivOfAlgEquiv e,?_⟩
  intro a b d h
  rw [← ea,← eb,← eb,IsFractionRing.algEquivOfAlgEquiv_algebraMap, ← map_pow,← map_mul,h]

def Pair (e : Loc f ≃ₐ[k] Loc t) (p : A →ₐ[k] k) (q : B →ₐ[k] k) :=
  q t ≠ 0 ∧ p f ≠ 0 ∧ ∀ (a : A) (b : B) (d : ℕ),
    e (algebraMap A (Loc f) a) * (algebraMap B (Loc t) t) ^ d =
      algebraMap B (Loc t) b → p a * (q t)^d = q b

lemma paired (e : Loc f ≃ₐ[k] Loc t) (p : A →ₐ[k] k) (q : B →ₐ[k] k) :
    Pair e p q ↔ ∃ H : Loc t →ₐ[k] k,
    (∀ a, H (e (algebraMap A (Loc f) a)) = p a) ∧
    (∀ b, H (algebraMap B (Loc t) b) = q b) := by
  constructor
  · rintro ⟨ht,hf,ep⟩
    refine ⟨extend q ht,?_,extVal q ht⟩
    intro a
    obtain ⟨d,b,he⟩ := IsLocalization.Away.surj t (e (algebraMap A (Loc f) a))
    apply mul_right_cancel₀ (pow_ne_zero d ht)
    rw [ep _ _ _ he,← extVal q ht t,← map_pow,← map_mul,he,extVal]
  · rintro ⟨H,ha,hb⟩
    refine ⟨?_,?_,?_⟩
    · rw [← hb]
      exact ((IsLocalization.Away.algebraMap_isUnit t).map H).ne_zero
    · rw [← ha]
      exact (((IsLocalization.Away.algebraMap_isUnit f).map e).map H).ne_zero
    intro a b d h
    rw [← ha,← hb,← hb,← map_pow,← map_mul,h]

lemma onX (e : Loc f ≃ₐ[k] Loc t) (q : B →ₐ[k] k) (h : q t ≠ 0) :
    ∃! p : A →ₐ[k] k, Pair e p q := by
  let H := extend q h
  let p := (H.comp e.toAlgHom).comp (IsScalarTower.toAlgHom k A (Loc f))
  refine ⟨p,(paired ..).mpr ⟨H,fun a => rfl,extVal q h⟩,?_⟩
  intro p' hp
  obtain ⟨H',ha,hb⟩ := (paired ..).mp hp
  have eq : H' = H := by
    apply IsLocalization.algHom_ext (Submonoid.powers t)
    exact AlgHom.ext (fun b => (hb b).trans (extVal q h b).symm)
  subst H'
  exact AlgHom.ext (fun a => (ha a).symm)

lemma onY (e : Loc f ≃ₐ[k] Loc t) (p : A →ₐ[k] k) (h : p f ≠ 0) :
    ∃! q : B →ₐ[k] k, Pair e p q := by
  let H := (extend p h).comp e.symm.toAlgHom
  let q := H.comp (IsScalarTower.toAlgHom k B (Loc t))
  have he (a : A) : H (e (algebraMap A (Loc f) a)) = p a := by
    simp [H,extVal]
  refine ⟨q,(paired ..).mpr ⟨H,he,fun _ => rfl⟩,?_⟩
  intro q' hq
  obtain ⟨H',ha,hb⟩ := (paired ..).mp hq
  have eq : H'.comp e.toAlgHom = H.comp e.toAlgHom := by
    apply IsLocalization.algHom_ext (Submonoid.powers f)
    exact AlgHom.ext (fun a => (ha a).trans (he a).symm)
  have hh : H' = H := by
    apply AlgHom.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact DFunLike.congr_fun eq x
  subst H'
  exact AlgHom.ext (fun b => (hb b).symm)

variable {s : MvPolynomial I k}

lemma invX (e : Loc f ≃ₐ[k] Loc s) (p : A →ₐ[k] k) (h : p f ≠ 0) :
    ∃! x : I → k, Pair e p (aeval x) := by
  obtain ⟨q,hq,hu⟩ := onY e p h
  let x := fun i => q (X i)
  have he : aeval x = q := MvPolynomial.algHom_ext (fun i => by simp [x])
  refine ⟨x,by simpa only [he] using hq,?_⟩
  intro y hy
  have eq := hu (aeval y) hy
  funext i
  simpa [x] using DFunLike.congr_fun eq (X i)

lemma dense [Infinite k] [IsDomain A] (hf : f ≠ 0) (hs : s ≠ 0)
    (e : Loc f ≃ₐ[k] Loc s) (a : A) (ha : a ≠ 0) :
    ∃ p : A →ₐ[k] k, p f ≠ 0 ∧ p a ≠ 0 := by
  obtain ⟨d,b,eb⟩ := IsLocalization.Away.surj s (e (algebraMap A (Loc f) a))
  have hb : b ≠ 0 := by
    have hu := IsLocalization.Away.algebraMap_pow_isUnit (S := Loc s) s d
    intro h
    rw [h,map_zero] at eb
    have he := hu.mul_left_inj.mp (eb.trans (zero_mul _).symm)
    have hh : algebraMap A (Loc f) a = 0 := (map_eq_zero_iff e e.injective).mp he
    exact ha ((map_eq_zero_iff _ (IsLocalization.injective (Loc f)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf))).mp hh)
  obtain ⟨x,hx⟩ : ∃ x : I → k, eval x (s*b) ≠ 0 := by
    by_contra! hall
    exact mul_ne_zero hs hb (MvPolynomial.funext (fun x => by rw [hall, map_zero]))
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨p,hp,_⟩ := onX e (aeval x) (by rw [aeval_eq_eval]; exact hx.1)
  refine ⟨p,hp.2.1,?_⟩
  have v := hp.2.2 _ _ _ eb
  rw [aeval_eq_eval] at v
  exact (mul_ne_zero_iff.mp (v.symm ▸ hx.2)).1

def value (K : Type) [Field K] [Algebra k K] (p : A →ₐ[k] k) :
    K ⊗[k] A →ₐ[k] K :=
  Algebra.TensorProduct.lift (AlgHom.id k K) ((Algebra.ofId k K).comp p)
    (fun _ _ => Commute.all _ _)

lemma tmulVal (p : A →ₐ[k] k) (c : K) (a : A) :
    value K p (c ⊗ₜ[k] a) = p a • c := by
  rw [value,Algebra.TensorProduct.lift_tmul,Algebra.smul_def,mul_comm]
  rfl

lemma scaleVal (p : A →ₐ[k] k) (c : K) (a : K ⊗[k] A) :
    value K p (c • a) = c * value K p a := by
  induction a using TensorProduct.inductionOn with
  | tmul u a =>
    rw [TensorProduct.smul_tmul', tmulVal, tmulVal, smul_eq_mul, mul_smul_comm]
  | add u v hu hv => rw [smul_add,map_add,hu,hv,map_add,mul_add]

lemma extract (w : K ⊗[k] A) (hw : w ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ p : A →ₐ[k] k, p a ≠ 0 → value K p w ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis k K
  let c := Module.Free.chooseBasis k A
  obtain ⟨S,rfl⟩ := TensorProduct.exists_finset w
  let y := ∑ z ∈ S, z.1 ⊗ₜ[k] z.2
  obtain ⟨⟨i,j⟩,hij⟩ : ∃ ij, (b.tensorProduct c).repr y ij ≠ 0 := by
    by_contra! e
    exact hw ((b.tensorProduct c).repr.injective (by
      rw [map_zero]
      exact Finsupp.ext e))
  let a : A := ∑ z ∈ S, b.coord i z.1 • z.2
  refine ⟨a,?_,?_⟩
  · intro ha
    apply hij
    have he := congrArg (c.coord j) ha
    simp [a,Module.Basis.coord_apply] at he
    change (b.tensorProduct c).coord (i,j) y = 0
    simp only [y,map_sum,Module.Basis.coord_apply,Module.Basis.tensorProduct_repr_tmul_apply]
    simpa [mul_comm] using he
  intro p hp h
  apply hp
  have he := congrArg (b.coord i) h
  simp only [map_sum, tmulVal, map_smul, map_zero, smul_eq_mul] at he
  simpa [a,map_smul,mul_comm] using he


lemma joint [Infinite k] [IsDomain A] (hf : f ≠ 0) (hs : s ≠ 0)
    (e : Loc f ≃ₐ[k] Loc s) (w v : K ⊗[k] A) (hw : w ≠ 0) (hv : v ≠ 0) :
    ∃ p : A →ₐ[k] k, p f ≠ 0 ∧ value K p w ≠ 0 ∧ value K p v ≠ 0 := by
  obtain ⟨a,ha,ea⟩ := extract w hw
  obtain ⟨b,hb,eb⟩ := extract v hv
  obtain ⟨p,hp,h⟩ := dense hf hs e (a*b) (mul_ne_zero ha hb)
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨p,hp,ea p h.1,eb p h.2⟩

lemma chooseRows {m : ℕ} {Y : Type} (F : Y → Fin m → K)
    (h : ∀ c : Fin m → K, (∀ y, ∑ i, c i * F y i = 0) → ∀ i, c i = 0) :
    ∃ y : Fin m → Y, (Matrix.of fun a b => F (y a) b).det ≠ 0 := by
  classical
  have span : Submodule.span K (Set.range F) = ⊤ := by
    by_contra ne
    obtain ⟨p,hp,hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
    let b := Pi.basisFun K (Fin m)
    have he (x : Fin m → K) : ∑ i, p (b i) * x i = p x := by
      have e := congrArg p (b.sum_repr x)
      simpa only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,mul_comm,b] using e
    have eq : ∀ i, p (b i) = 0 := by
      apply h
      intro y
      rw [he]
      exact hle (Submodule.subset_span (Set.mem_range_self y))
    apply hp
    apply LinearMap.ext
    intro x
    rw [← he]
    simp [eq]
  obtain ⟨Z,hz,hsp,hli⟩ := exists_linearIndependent K (Set.range F)
  let _ := hli.finite
  let _ := Fintype.ofFinite Z
  have b := Module.Basis.mk hli (by simp [hsp,span])
  have card : Fintype.card Z = m := by
    rw [← Module.finrank_eq_card_basis b,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let i := (Fintype.equivFinOfCardEq card).symm
  have mem (j : Fin m) : (i j).val ∈ Set.range F := hz (i j).property
  choose y hy using mem
  refine ⟨y,?_⟩
  have row : (Matrix.of fun a b => F (y a) b).row = fun j => (i j).val := by
    funext j
    exact hy j
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit,
    row]
  exact hli.comp i i.injective

lemma interp [Infinite k] [IsDomain A] (hf : f ≠ 0) (hs : s ≠ 0)
    (e : Loc f ≃ₐ[k] Loc s) {m : ℕ} (v : Fin m → K ⊗[k] A) (w : K ⊗[k] A)
    (hv : LinearIndependent K v) (hw : w ≠ 0) :
    ∃ (x : Fin m → I → k) (p : Fin m → A →ₐ[k] k),
      (∀ a, Pair e (p a) (aeval (x a)) ∧ value K (p a) w ≠ 0) ∧
        (Matrix.of (fun a b => value K (p a) (v b))).det ≠ 0 := by
  let Y := {p : A →ₐ[k] k // p f ≠ 0 ∧ value K p w ≠ 0}
  let F := fun y : Y => fun j => value K y.val (v j)
  have h (c : Fin m → K) (hc : ∀ y, ∑ i, c i * F y i = 0) : ∀ i, c i = 0 := by
    apply Fintype.linearIndependent_iff.mp hv
    by_contra ne
    obtain ⟨p,hp,hpw,hne⟩ := joint hf hs e _ _ hw ne
    apply hne
    simp only [map_sum,scaleVal]
    exact hc ⟨p,hp,hpw⟩
  obtain ⟨y,hy⟩ := chooseRows F h
  choose x hx using fun a => (invX e (y a).val (y a).property.1).exists
  exact ⟨x,fun a => (y a).val,fun a => ⟨hx a,(y a).property.2⟩,hy⟩

end
end U05Chart

open U05Chart

theorem Conjectures.Liuxiv.BruhatChartInterpolation : (∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    (l r u : ℕ) (f : A), f ≠ 0 →
  let I := Fin l ⊕ Fin r ⊕ Fin u
  let P := MvPolynomial I k
  let t : P := ∏ i : Fin r, MvPolynomial.X (Sum.inr (Sum.inl i))
  ∀ e : Localization.Away f ≃ₐ[k] Localization.Away t,
    let i := algebraMap A (Localization.Away f)
    let j := algebraMap P (Localization.Away t)
    let param := fun (x : I → k) (p : A →ₐ[k] k) =>
      MvPolynomial.eval x t ≠ 0 ∧ p f ≠ 0 ∧
      ∀ (a : A) (b : P) (d : ℕ), e (i a) * j t ^ d = j b →
        p a * MvPolynomial.eval x t ^ d = MvPolynomial.eval x b
    (∃ E : FractionRing A ≃ₐ[k] FractionRing P,
      ∀ (a : A) (b : P) (d : ℕ), e (i a) * j t ^ d = j b →
        E (algebraMap A (FractionRing A) a) * algebraMap P (FractionRing P) t ^ d =
          algebraMap P (FractionRing P) b) ∧
    (∀ x, MvPolynomial.eval x t ≠ 0 → ∃! p, param x p) ∧
    (∀ p : A →ₐ[k] k, p f ≠ 0 → ∃! x, param x p) ∧
    ∀ (K : Type) [Field K] [Algebra k K],
      let T := TensorProduct k K A
      let ev := fun p : A →ₐ[k] k =>
        Algebra.TensorProduct.lift (AlgHom.id k K)
          ((Algebra.ofId k K).comp p)
          (fun _ _ => Commute.all _ _)
      ∀ (m : ℕ) (v : Fin m → T) (w : T), LinearIndependent K v → w ≠ 0 →
        ∃ (x : Fin m → I → k) (p : Fin m → A →ₐ[k] k),
          (∀ a, param (x a) (p a) ∧ ev (p a) w ≠ 0) ∧
          (Matrix.of (fun a b => ev (p a) (v b))).det ≠ 0) := by
  intro k A _ _ _ _ _ l r u f hf I P t e i j param
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => MvPolynomial.X_ne_zero _
  have eq (x : I → k) (p : A →ₐ[k] k) : param x p ↔ Pair e p (MvPolynomial.aeval x) := by
    have ee (b : P) : MvPolynomial.aeval x b = MvPolynomial.eval x b :=
      congrFun (MvPolynomial.aeval_eq_eval x) b
    simp only [param,Pair,ee,i,j]
  refine ⟨frac hf ht e,?_,?_,?_⟩
  · intro x hx
    simp only [eq]
    exact onX e (MvPolynomial.aeval x) (by rw [MvPolynomial.aeval_eq_eval]; exact hx)
  · intro p hp
    simp only [eq]
    exact invX e p hp
  intro K _ _ T ev m v w hv hw
  obtain ⟨x,p,h,d⟩ := interp hf ht e v w hv hw
  exact ⟨x,p,fun a => ⟨(eq _ _).mpr (h a).1,(h a).2⟩,d⟩
