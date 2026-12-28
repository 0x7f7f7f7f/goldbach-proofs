import Mathlib

namespace OptDesc
open Polynomial
variable {F L : Type} [Field F] [Infinite F] [Field L] [Algebra F L]

private theorem dc_units (F : Type) [Field F] [Infinite F] : Infinite Fˣ := by
  have h : (Set.range (Units.val : Fˣ → F)).Infinite := by
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : F))).mono
    exact fun t ht => ⟨Units.mk0 t ht.2, rfl⟩
  exact ⟨fun _ => h (Set.finite_range _)⟩

private theorem pow_sep {i j : ℤ}
    (h : ∀ t : Fˣ, (t : F)^i = (t : F)^j) : i = j := by
  let _ := dc_units F
  let k := i.natAbs + j.natAbs
  let m := (i + k).toNat
  let n := (j + k).toNat
  have hm : (m : ℤ) = i + k := by unfold m k; omega
  have hn : (n : ℤ) = j + k := by unfold n k; omega
  have e : (X : Polynomial F)^m = X^n := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Units.val_injective (α := F))).mono
    rintro _ ⟨t,rfl⟩
    change eval _ _ = eval _ _
    rw [eval_pow, eval_X, eval_pow, eval_X, ← zpow_natCast, ← zpow_natCast,
      hm, hn, zpow_add₀ t.ne_zero, zpow_add₀ t.ne_zero, h]
  have hh : m = n := by simpa using congrArg Polynomial.natDegree e
  omega

private theorem laurent_fixed (S : Finset ℤ) (a : ℤ → L) (τ : L ≃ₐ[F] L)
    (h : ∀ t : Fˣ, τ (∑ j ∈ S, (algebraMap F L (t : F))^j * a j) =
        ∑ j ∈ S, (algebraMap F L (t : F))^j * a j) :
    ∀ j ∈ S, τ (a j) = a j := by
  let v : ℤ → (Fˣ →* L) := fun j =>
    { toFun := fun t => (algebraMap F L (t : F))^j
      map_one' := by simp
      map_mul' := by intros; simp [mul_zpow] }
  have vi : Function.Injective v := by
    intro i j hij
    apply pow_sep (F := F)
    intro t
    apply (algebraMap F L).injective
    rw [map_zpow₀, map_zpow₀]
    exact DFunLike.congr_fun hij t
  have li := (linearIndependent_monoidHom Fˣ L).comp v vi
  have z := (linearIndependent_iff'.mp li) S (fun j => τ (a j) - a j)
  have hz : ∀ j ∈ S, τ (a j) - a j = 0 := by
    apply z
    funext t
    specialize h t
    simp only [map_sum, map_mul, map_zpow₀, AlgEquiv.commutes] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, v,
      MonoidHom.coe_mk, OneHom.coe_mk, Pi.zero_apply]
    simp_rw [mul_comm (_ - _), mul_sub, Finset.sum_sub_distrib, h, sub_self]
  exact fun j hj => sub_eq_zero.mp (hz j hj)

variable [FiniteDimensional F L] [IsGalois F L]

private theorem poly_lift (p : Polynomial L)
    (h : ∀ (τ : L ≃ₐ[F] L) (t : Fˣ),
      τ (p.eval (algebraMap F L (t : F))) = p.eval (algebraMap F L (t : F))) :
    ∃ q : Polynomial F, q.map (algebraMap F L) = p := by
  let _ := dc_units F
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro n
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro τ
  have eq : p.map τ.toRingEquiv.toRingHom = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective
        ((algebraMap F L).injective.comp (Units.val_injective (α := F)))).mono
    rintro _ ⟨t,rfl⟩
    have z := Polynomial.eval_map_apply (p := p) τ.toRingEquiv.toRingHom
      (algebraMap F L (t : F))
    change eval (τ _) _ = τ _ at z
    rw [τ.commutes, h] at z
    exact z
  have hc := congrArg (fun f : Polynomial L => f.coeff n) eq
  rw [coeff_map] at hc
  exact hc

private abbrev DMat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

private theorem get_coeffs {n : ℕ} (S : Finset ℤ) (a : ℤ → DMat n L)
    (h : ∀ (τ : L ≃ₐ[F] L) (t : Fˣ),
      (∑ j ∈ S, algebraMap F L (t : F) ^ j • a j).map τ =
       ∑ j ∈ S, algebraMap F L (t : F) ^ j • a j) :
    ∃ c : ℤ → DMat n F, ∀ j ∈ S, (c j).map (algebraMap F L) = a j := by
  classical
  have l : ∀ j : ℤ, ∃ m : DMat n F, j ∈ S → m.map (algebraMap F L) = a j := by
    intro j
    by_cases hj : j ∈ S
    · have r : ∀ x y, a j x y ∈ Set.range (algebraMap F L) := by
        intro x y
        apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
        intro τ
        apply laurent_fixed S (fun i => a i x y) τ _ j hj
        intro t
        simpa only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          using congrArg (fun m : DMat n L => m x y) (h τ t)
      choose f hf using r
      exact ⟨Matrix.of f, fun _ => Matrix.ext hf⟩
    · exact ⟨0, fun h' => (hj h').elim⟩
  choose c hc using l
  exact ⟨c, hc⟩

namespace DescCoeffsCommon

theorem descend (n : ℕ) (G : Subgroup (DMat n F)ˣ) (U : Subgroup (DMat n L)ˣ)
    (co : Lˣ →* (DMat n L)ˣ) (X : DMat n F) (P : DMat n (Polynomial L))
    (S : Finset ℤ) (a : ℤ → DMat n L) :
    let incl := Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap F L)
    let unit : Fˣ →* Lˣ := Units.map (algebraMap F L).toMonoidHom
    (∀ (τ : L ≃ₐ[F] L) t, (co (unit t) : DMat n L).map τ = (co (unit t) : DMat n L)) →
    (∀ g, incl g ∈ U ↔ g ∈ G) → (∀ t, co t ∈ U) →
    (∀ t : Lˣ, (co t : DMat n L) = ∑ j ∈ S, (t : L)^j • a j) →
    P.map (Polynomial.eval 0) = 0 →
    (∀ t : Lˣ, (co t : DMat n L) * X.map (algebraMap F L) *
      (↑(co t)⁻¹ : DMat n L) = P.map (Polynomial.eval (t : L))) →
 ∃ (μ:Fˣ →* G)
 (Q:DMat n (Polynomial F))
 (c:ℤ → DMat n F),
 (∀ j∈S,(c j).map (algebraMap F L)=a j) ∧
 (∀ t:Fˣ,incl (μ t).val=co (unit t)) ∧
 (∀ t:Fˣ,((μ t).val:DMat n F)=∑ j∈S,(t:F)^j • c j) ∧
 Q.map (fun p => p.map (algebraMap F L))=P ∧ Q.map (Polynomial.eval 0)=0 ∧
 ∀ t:Fˣ,((μ t).val:DMat n F)*X*
   (↑((μ t).val)⁻¹:DMat n F)=Q.map (Polynomial.eval (t:F)) := by
  classical
  intro incl unit hfix hg hu hex hp0 hp
  obtain ⟨c,hc⟩ := get_coeffs (F := F) S a (by
    intro τ t
    have eq := hfix τ t
    rw [hex] at eq
    exact eq)
  let b : Fˣ → DMat n F := fun t => ∑ j ∈ S, (t : F)^j • c j
  have hb (t : Fˣ) : (b t).map (algebraMap F L) = (co (unit t) : DMat n L) := by
    rw [hex]
    ext i k
    simp only [b, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, map_zpow₀]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hc j hj]
    rfl
  have mi : Function.Injective (fun x : DMat n F => x.map (algebraMap F L)) :=
    Matrix.map_injective (algebraMap F L).injective
  let f : Fˣ →* DMat n F :=
    { toFun := b
      map_one' := by
        apply mi
        change (b 1).map _ = (1 : DMat n F).map _
        rw [hb, map_one, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
        rfl
      map_mul' := by
        intro x y
        apply mi
        change (b (x*y)).map _ = (b x * b y).map _
        rw [Matrix.map_mul, hb, hb, hb, map_mul, map_mul]
        rfl }
  let e := f.toHomUnits
  have he (t : Fˣ) : incl (e t) = co (unit t) := Units.ext (hb t)
  let μ : Fˣ →* G := e.codRestrict G (fun t => (hg _).mp (by rw [he]; exact hu _))
  have hcj (t : Fˣ) : (b t * X * b t⁻¹).map (algebraMap F L) =
      P.map (eval (algebraMap F L (t : F))) := by
    rw [Matrix.map_mul, Matrix.map_mul, hb, hb, map_inv, map_inv]
    exact hp (unit t)
  have pl : ∀ i j, ∃ q : Polynomial F, q.map (algebraMap F L) = P i j := by
    intro i j
    apply poly_lift
    intro τ t
    have hval := congrArg (fun m : DMat n L => m i j) (hcj t)
    simp only [Matrix.map_apply] at hval
    rw [← hval, τ.commutes]
  choose q hq using pl
  let Q : DMat n (Polynomial F) := Matrix.of q
  have qe (x : F) : (Q.map (eval x)).map (algebraMap F L) =
      P.map (eval (algebraMap F L x)) := by
    ext i j
    simp only [Matrix.map_apply, Q, Matrix.of_apply]
    rw [← hq, eval_map_apply]
  refine ⟨μ, Q, c, hc, he, fun _ => rfl, Matrix.ext hq, ?_, ?_⟩
  · apply mi
    change (Q.map (eval 0)).map _ = (0 : DMat n F).map _
    rw [qe, map_zero, hp0, Matrix.map_zero _ (map_zero _)]
  · intro t
    apply mi
    change (b t * X * b t⁻¹).map _ = (Q.map (eval (t : F))).map _
    rw [hcj, qe]

end DescCoeffsCommon

private theorem weight_le {n : ℕ} (b : Module.Basis (Fin n) L (Fin n → L))
    (w : Fin n → ℤ) (t : ℤ) (i : Fin n)
    (h : b i ∈ Submodule.span L {x | ∃ j, t ≤ w j ∧ x = b j}) : t ≤ w i := by
  by_contra h'
  have z : b.repr (b i) i = 0 := by
    apply Submodule.span_induction (p := fun x _ => b.repr x i = 0) _ _ _ _ h
    · rintro x ⟨j, hj, rfl⟩
      rw [b.repr_self_apply, ite_eq_right (show j ≠ i from fun e => h' (e ▸ hj))]
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ hx
      simp [hx]
  simp at z

theorem desccoeffs : let Mat:=fun (n:ℕ) (R:Type) => Matrix (Fin n) (Fin n) R
(∀ (F L:Type) [Field F] [Infinite F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] (n r:ℕ)
 (G:Subgroup (Mat n F)ˣ)
 (U:Subgroup (Mat n L)ˣ)
 (b:Module.Basis (Fin n) L (Fin n → L))
 (χ:Fin n → (Fin r → ℤ) →ₗ[ℤ] ℤ)
 (σ:(L ≃ₐ[F] L) →* (Module.End ℤ (Fin r → ℤ))ˣ)
 (η:Fin r → ℤ)
 (co:(Fin r → ℤ) → Lˣ →* (Mat n L)ˣ)
 (X:Mat n F)
 (P:Mat n (Polynomial L))
 (S:Finset ℤ) (a:ℤ → Mat n L),
 let incl:=Matrix.GeneralLinearGroup.map (algebraMap F L)
 let unit:Fˣ →* Lˣ:=Units.map (algebraMap F L).toMonoidHom
 let fil:=fun (d:Fin r → ℤ) (t:ℤ) =>
   Submodule.span L {x | ∃ i,t≤χ i d ∧ x=b i}
 Function.Injective (fun d:Fin r → ℤ => fun i => χ i d) →
 (∀ d t i,(co d t:Mat n L).mulVec (b i)=
   (t:L)^(χ i d) • b i) →
 (∀ τ t,fil ((σ τ:Module.End ℤ (Fin r → ℤ)) η) t=fil η t) →
 (∀ (τ:L ≃ₐ[F] L) d t,((co d (unit t):Mat n L).map τ)=
   (co ((σ τ:Module.End ℤ (Fin r → ℤ)) d) (unit t):Mat n L)) →
 (∀ g,(incl g∈U ↔ g∈G)) → (∀ t,co η t∈U) →
 (∀ t:Lˣ,(co η t:Mat n L)=∑ j∈S,(t:L)^j • a j) →
 P.map (Polynomial.eval 0)=0 →
 (∀ t:Lˣ,(co η t:Mat n L)*X.map (algebraMap F L)*
   (↑(co η t)⁻¹:Mat n L)=P.map (Polynomial.eval (t:L))) →
 (∀ τ,(σ τ:Module.End ℤ (Fin r → ℤ)) η=η) ∧
 ∃ (μ:Fˣ →* G)
 (Q:Mat n (Polynomial F))
 (c:ℤ → Mat n F),
 (∀ j∈S,(c j).map (algebraMap F L)=a j) ∧
 (∀ t:Fˣ,incl (μ t).val=co η (unit t)) ∧
 (∀ t:Fˣ,((μ t).val:Mat n F)=∑ j∈S,(t:F)^j • c j) ∧
 Q.map (fun p => p.map (algebraMap F L))=P ∧ Q.map (Polynomial.eval 0)=0 ∧
 ∀ t:Fˣ,((μ t).val:Mat n F)*X*
   (↑((μ t).val)⁻¹:Mat n F)=Q.map (Polynomial.eval (t:F))) := by
  intro Mat F L _ _ _ _ _ _ n r G U b χ σ η co X P S a incl unit fil
    hinj _hdiag hfil hgal hg hu hex hp0 hp
  have hη : ∀ τ, (σ τ : Module.End ℤ (Fin r → ℤ)) η = η := by
    intro τ
    let d := (σ τ : Module.End ℤ (Fin r → ℤ)) η
    apply hinj
    funext i
    apply le_antisymm
    · apply weight_le b (fun j => χ j η)
      change b i ∈ fil η (χ i d)
      rw [← hfil τ]
      exact Submodule.subset_span ⟨i, le_rfl, rfl⟩
    · apply weight_le b (fun j => χ j d)
      change b i ∈ fil d (χ i η)
      unfold d
      rw [hfil τ]
      exact Submodule.subset_span ⟨i, le_rfl, rfl⟩
  refine ⟨hη, DescCoeffsCommon.descend n G U (co η) X P S a ?_ hg hu hex hp0 hp⟩
  intro τ t
  rw [hgal, hη]

end OptDesc
