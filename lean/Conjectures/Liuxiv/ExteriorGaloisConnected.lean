import Mathlib

noncomputable section
namespace GaloisX
open scoped Classical TensorProduct
open Algebra.TensorProduct
def Conn (S : Type) [CommRing S] := ∀ e : S, e * e = e → e = 0 ∨ e = 1
def GPoint {R T J : Type} [CommRing R] [CommRing T] [Algebra R T] (act : J → T →ₐ[R] T) :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] (u v : T →ₐ[R] Ω),
    ∃! c, ∀ z, v z = u (act c z)

theorem pointNonzero {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (e : A) (he : e * e = e) (hn : e ≠ 0) :
    ∃ f : A →ₐ[k] AlgebraicClosure k, f e ≠ 0 := by
  have hp : Ideal.span {1 - e} ≠ (⊤ : Ideal A) := by
    intro h
    have h1 : (1 : A) ∈ Ideal.span {1 - e} := by simp [h]
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp h1
    apply hn
    calc
      e = e * 1 := (mul_one _).symm
      _ = e * ((1 - e) * a) := by rw [← ha]
      _ = 0 := by rw [← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]
  obtain ⟨M,hM,hl⟩ := Ideal.exists_le_maximal _ hp
  let := Ideal.Quotient.field M
  have : Module.Finite k (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  let g : (A ⧸ M) →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have hh : Ideal.Quotient.mk M (1 - e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hl (Ideal.subset_span (Set.mem_singleton _)))
  rw [map_sub, map_one, sub_eq_zero] at hh
  refine ⟨g.comp (Ideal.Quotient.mkₐ k M), ?_⟩
  change g (Ideal.Quotient.mk M e) ≠ 0
  rw [← hh, map_one]
  exact one_ne_zero

open Algebra.FormallyUnramified in
theorem extend {R T J : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Module.Finite R T] [Algebra.Etale R T] (act : J → T →ₐ[R] T) (h : GPoint act)
    (S : Type) [CommRing S] [Nontrivial S] [Algebra R S] (hs : Conn S)
    (u v : T →ₐ[R] S) : ∃! c, ∀ z, v z = u (act c z) := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field M
  let Ω := AlgebraicClosure (S ⧸ M)
  let q := (algebraMap (S ⧸ M) Ω).comp (Ideal.Quotient.mk M)
  let : Algebra R Ω := (q.comp (algebraMap R S)).toAlgebra
  let φ : S →ₐ[R] Ω := ⟨q,fun _ => rfl⟩
  obtain ⟨c,hc,uniq⟩ := h Ω (φ.comp u) (φ.comp v)
  refine ⟨c,?_,?_⟩
  · let w := u.comp (act c)
    have he : φ.comp v = φ.comp w := AlgHom.ext hc
    have hp : φ (equalizerIdempotent v w) = 1 := by
      rw [map_equalizerIdempotent, he, equalizerIdempotent_self]
    rcases hs _ (isIdempotentElem_equalizerIdempotent v w).eq with hz|ho
    · rw [hz,map_zero] at hp
      exact (zero_ne_one hp).elim
    exact DFunLike.congr_fun (equalizerIdempotent_eq_one_iff.mp ho)
  · intro d hd
    exact uniq d (fun z => congrArg φ (hd z))

theorem bridge {k R T J : Type} [Field k] [CommRing R] [CommRing T] [Algebra k R]
    [Algebra k T] [Finite J] [Nonempty J] (f : R →ₐ[k] T) (a : J → T →ₐ[k] T)
    (hf : ∀ c z, a c (f z) = f z)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (u v : T →ₐ[k] Ω),
      u.comp f = v.comp f → ∃! c, ∀ z, v z = u (a c z))
    (ht : ∀ {P Q J : Type} [CommRing P] [CommRing Q] [Algebra P Q] [Module.Finite P Q]
      [Algebra.Etale P Q] [Finite J] [Nonempty J] (b : J → Q →ₐ[P] Q), GPoint b →
      ∃ e : TensorProduct P Q Q ≃ₐ[Q] (J → Q), ∀ x y c, e (x ⊗ₜ[P] y) c = x * b c y) :
    letI : Algebra R T := f.toAlgebra
    Module.Finite R T → Algebra.Etale R T →
    (∃ e : TensorProduct R T T ≃ₐ[T] (J → T), ∀ x y c, e (x ⊗ₜ[R] y) c = x * a c y) ∧
    ∀ (S : Type) [CommRing S] [Nontrivial S] [Algebra k S], Conn S →
      ∀ u v : T →ₐ[k] S, u.comp f = v.comp f → ∃! c, ∀ z, v z = u (a c z) := by
  let _ : Algebra R T := f.toAlgebra
  intro hfin het
  let b : J → T →ₐ[R] T := fun c => ⟨(a c).toRingHom, hf c⟩
  have hp : GPoint b := by
    intro Ω _ _ _ u v
    let _ : Algebra k Ω := ((algebraMap R Ω).comp (algebraMap k R)).toAlgebra
    have res (g : T →ₐ[R] Ω) (z : k) : g (algebraMap k T z) = algebraMap k Ω z := by
      rw [← f.commutes]
      exact g.commutes _
    let u' : T →ₐ[k] Ω := ⟨u.toRingHom,res u⟩
    let v' : T →ₐ[k] Ω := ⟨v.toRingHom,res v⟩
    exact h Ω u' v' (AlgHom.ext fun z => (u.commutes z).trans (v.commutes z).symm)
  refine ⟨ht b hp,?_⟩
  intro S _ _ _ hs u v he
  let _ : Algebra R S := (u.comp f).toAlgebra
  let u' : T →ₐ[R] S := ⟨u.toRingHom,fun _ => rfl⟩
  let v' : T →ₐ[R] S := ⟨v.toRingHom,DFunLike.congr_fun he.symm⟩
  exact extend b hp S hs u' v'

section
variable {k A B X Y G H : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [CommRing X] [CommRing Y] [Algebra k X] [Algebra k Y]
    (i : A →ₐ[k] X) (j : B →ₐ[k] Y)
    (σ : G → X →ₐ[k] X) (τ : H → Y →ₐ[k] Y)
theorem fixed (hs : ∀ g a, σ g (i a) = i a) (ht : ∀ h b, τ h (j b) = j b)
    (c : G × H) (z : A ⊗[k] B) :
    Algebra.TensorProduct.map (σ c.1) (τ c.2) (Algebra.TensorProduct.map i j z) =
      Algebra.TensorProduct.map i j z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul a b => simp only [map_tmul,hs,ht]

theorem points (Ω : Type) [Field Ω] [Algebra k Ω]
    (hx : ∀ u v : X →ₐ[k] Ω, u.comp i = v.comp i → ∃! g, ∀ x, v x = u (σ g x))
    (hy : ∀ u v : Y →ₐ[k] Ω, u.comp j = v.comp j → ∃! h, ∀ y, v y = u (τ h y))
    (u v : X ⊗[k] Y →ₐ[k] Ω)
    (he : u.comp (Algebra.TensorProduct.map i j) = v.comp (Algebra.TensorProduct.map i j)) :
    ∃! c : G × H, ∀ z, v z = u (Algebra.TensorProduct.map (σ c.1) (τ c.2) z) := by
  let l : X →ₐ[k] X ⊗[k] Y := includeLeft
  let r : Y →ₐ[k] X ⊗[k] Y := includeRight
  have h1 : (u.comp l).comp i = (v.comp l).comp i := by
    ext a
    have h := DFunLike.congr_fun he (a ⊗ₜ[k] (1 : B))
    simp only [AlgHom.comp_apply, map_tmul, map_one] at h
    exact h
  have h2 : (u.comp r).comp j = (v.comp r).comp j := by
    ext b
    have h := DFunLike.congr_fun he ((1 : A) ⊗ₜ[k] b)
    simp only [AlgHom.comp_apply, map_tmul, map_one] at h
    exact h
  obtain ⟨g,hg,hg'⟩ := hx _ _ h1
  obtain ⟨h,hh,hh'⟩ := hy _ _ h2
  refine ⟨(g,h),?_,?_⟩
  · have eq : v = u.comp (Algebra.TensorProduct.map (σ g) (τ h)) := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro x
        change v (x ⊗ₜ[k] 1) = u (Algebra.TensorProduct.map (σ g) (τ h) (x ⊗ₜ[k] 1))
        rw [map_tmul,map_one]
        exact hg x
      · apply AlgHom.ext
        intro y
        change v (1 ⊗ₜ[k] y) = u (Algebra.TensorProduct.map (σ g) (τ h) (1 ⊗ₜ[k] y))
        rw [map_tmul,map_one]
        exact hh y
    exact DFunLike.congr_fun eq
  · intro c hc
    refine Prod.ext (hg' _ ?_) (hh' _ ?_)
    · intro x
      have h := hc (x ⊗ₜ[k] 1)
      rw [map_tmul,map_one] at h
      exact h
    · intro y
      have h := hc (1 ⊗ₜ[k] y)
      rw [map_tmul,map_one] at h
      exact h
end

theorem moveFg {k K T : Type} [Field k] [Field K] [CommRing T] [Algebra k K] [Algebra k T]
    (e : K ⊗[k] T) (he : e*e=e) :
    ∃ D : Subalgebra k K, Algebra.FiniteType k ↥D ∧
      ∃ e' : ↥D ⊗[k] T, e'*e'=e' ∧ Algebra.TensorProduct.map D.val (AlgHom.id k T) e' = e := by
  obtain ⟨D,hD,x,hx⟩ := TensorProduct.Algebra.exists_of_fg e
  refine ⟨D,D.fg_iff_finiteType.mp hD,x,?_,hx⟩
  have hi : Function.Injective (Algebra.TensorProduct.map D.val (AlgHom.id k T)) :=
    Module.Flat.rTensor_preserves_injective_linearMap D.val.toLinearMap Subtype.val_injective
  change Algebra.TensorProduct.map D.val (AlgHom.id k T) x = e at hx
  apply hi
  rw [map_mul,hx,he]

section

theorem ocLeft (k A B Y : Type) [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [CommRing Y] [Algebra k Y] [Algebra B Y] [IsScalarTower k B Y]
    [Module.Finite B Y] [Algebra.Etale B Y] :
    let u := (Algebra.TensorProduct.lTensor (S := k) A
      (IsScalarTower.toAlgHom k B Y)).toRingHom
    u.Finite ∧ u.Etale := by
  let : Algebra B (TensorProduct k A B) := Algebra.TensorProduct.rightAlgebra
  let e := Algebra.IsPushout.cancelBaseChangeAlg k A B (TensorProduct k A B) Y
  let u := (Algebra.TensorProduct.lTensor (S := k) A
      (IsScalarTower.toAlgHom k B Y)).toRingHom
  let v := algebraMap (TensorProduct k A B) (TensorProduct B (TensorProduct k A B) Y)
  have he : u = e.toRingEquiv.toRingHom.comp v := by
    apply RingHom.ext
    intro t
    apply e.symm.injective
    change e.symm (u t) = e.symm (e (v t))
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun (Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor k B Y A) t
  change u.Finite ∧ u.Etale
  rw [he]
  apply (RingHom.finite_respectsIso.and RingHom.Etale.respectsIso).1
  exact (RingHom.finite_isStableUnderBaseChange.and RingHom.Etale.isStableUnderBaseChange).tensorProduct
    (TensorProduct k A B) (R := B) (S := Y)
    ⟨RingHom.finite_algebraMap.mpr inferInstance, RingHom.etale_algebraMap.mpr inferInstance⟩

theorem ocProduct : ∀ (k A B X Y : Type) [Field k] [Finite k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [CommRing X] [CommRing Y] [Nontrivial X] [Nontrivial Y]
    [Algebra k X] [Algebra k Y] [Algebra A X] [Algebra B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y]
    [Module.Finite A X] [Module.Finite B Y] [Algebra.Etale A X] [Algebra.Etale B Y],
    let i := IsScalarTower.toAlgHom k A X
    let j := IsScalarTower.toAlgHom k B Y
    let R := TensorProduct k A B
    let T := TensorProduct k X Y
    let f : R →ₐ[k] T := Algebra.TensorProduct.map i j
    letI : Algebra R T := f.toAlgebra
    Module.Finite R T ∧ Algebra.Etale R T := by
  intro k A B X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i j R T f
  let v := Algebra.TensorProduct.lTensor (S := k) A j
  let w := Algebra.TensorProduct.lTensor (S := k) Y i
  let s := Algebra.TensorProduct.comm k A Y
  let t := Algebra.TensorProduct.comm k Y X
  have he : f = (t.toAlgHom.comp (w.comp s.toAlgHom)).comp v := by
    dsimp only [f, R, T]
    ext <;> simp [v, w, s, t]
  change f.toRingHom.Finite ∧ f.toRingHom.Etale
  rw [he]
  have hiso := RingHom.finite_respectsIso.and RingHom.Etale.respectsIso
  exact (RingHom.finite_stableUnderComposition.and RingHom.Etale.stableUnderComposition)
    v.toRingHom (t.toRingEquiv.toRingHom.comp (w.toRingHom.comp s.toRingEquiv.toRingHom))
    (ocLeft k A B Y)
    (hiso.1 _ t.toRingEquiv (hiso.2 w.toRingHom s.toRingEquiv (ocLeft k Y A X)))

end

section avIso
open Algebra.FormallyUnramified Finset

lemma avUnit {R D : Type} [CommRing R] [CommRing D] [Algebra R D] (x : D)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω],
      ∀ f : D →ₐ[R] Ω, f x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (mt Ideal.span_singleton_eq_top.mp hn)
  let : Field (D ⧸ M) := Ideal.Quotient.field M
  let Ω := AlgebraicClosure (D ⧸ M)
  let u : D →+* Ω := (algebraMap (D ⧸ M) Ω).comp (Ideal.Quotient.mk M)
  let : Algebra R Ω := (u.comp (algebraMap R D)).toAlgebra
  let f : D →ₐ[R] Ω := { u with commutes' := fun _ => rfl }
  apply h Ω f
  change algebraMap (D ⧸ M) Ω (Ideal.Quotient.mk M x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hm (Ideal.subset_span (Set.mem_singleton x))),map_zero]

lemma avVanishing {R D : Type} [CommRing R] [CommRing D] [Algebra R D] (x : D)
    (hx : IsIdempotentElem x)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra R Ω],
      ∀ f : D →ₐ[R] Ω, f x ≠ 1) : x = 0 := by
  have hu : IsUnit (1-x) := by
    apply avUnit (R := R)
    intro Ω _ _ _ f
    rw [map_sub,map_one]
    exact sub_ne_zero.mpr (h Ω f).symm
  apply hu.mul_left_cancel
  rw [sub_mul,one_mul,hx.eq,sub_self,mul_zero]

theorem avTorsor {R T J : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Module.Finite R T] [Algebra.Etale R T] [Finite J] [Nonempty J]
    (act : J → T →ₐ[R] T) (h : GPoint act) :
    ∃ e : TensorProduct R T T ≃ₐ[T] (J → T),
      ∀ x y c, e (TensorProduct.tmul R x y) c = x * act c y := by
  let : Fintype J := Fintype.ofFinite J
  let L : T →ₐ[R] T ⊗[R] T := includeLeft
  let N : T →ₐ[R] T ⊗[R] T := includeRight
  let Z := fun j => equalizerIdempotent N (L.comp (act j))
  let ρ : J → T ⊗[R] T →ₐ[T] T := fun j =>
    Algebra.TensorProduct.lift (AlgHom.id T T) (act j) (fun _ _ => Commute.all _ _)
  let φ : T ⊗[R] T →ₐ[T] (J → T) := AlgHom.pi ρ
  have hρ (j : J) (x y : T) : ρ j (x ⊗ₜ[R] y) = x * act j y := by
    exact lift_tmul _ _ _ _ _
  have hL (j : J) (x : T) : ρ j (L x) = x := by
    change ρ j (x ⊗ₜ[R] 1) = x
    rw [hρ,map_one,mul_one]
  have hN (j : J) (x : T) : ρ j (N x) = act j x := by
    change ρ j (1 ⊗ₜ[R] x) = act j x
    rw [hρ,one_mul]
  have hz (j : J) : IsIdempotentElem (Z j) := isIdempotentElem_equalizerIdempotent _ _
  have heq {D : Type} [CommRing D] [Algebra R D] (f : T ⊗[R] T →ₐ[R] D) (j : J) :
      f (Z j) = 1 ↔ ∀ t, f (N t) = f (L (act j t)) := by
    dsimp only [Z]
    rw [map_equalizerIdempotent, equalizerIdempotent_eq_one_iff, AlgHom.ext_iff]
    rfl
  have hsum : IsUnit (∑ j, Z j) := by
    apply avUnit (R := R)
    intro Ω _ _ _ f
    obtain ⟨j,hj,hu⟩ := h Ω (f.comp L) (f.comp N)
    rw [map_sum,sum_eq_single j,(heq f j).mpr hj]
    · exact one_ne_zero
    · intro i _ hij
      exact ((hz i).map f).eq_zero_or_one.resolve_right
        (fun hh => hij (hu i ((heq f i).mp hh)))
    simp
  have hact (j i : J) : ρ j (Z i) = if i = j then 1 else 0 := by
    split
    · subst i
      apply (heq ((ρ j).restrictScalars R) j).mpr
      intro t
      change ρ j (N t) = ρ j (L (act j t))
      rw [hN,hL]
    next hij =>
      apply avVanishing (R := R) _ ((hz i).map (ρ j))
      intro Ω _ _ _ f hh
      let g := f.comp ((ρ j).restrictScalars R)
      have hi := (heq g i).mp hh
      have hj : ∀ t, g (N t) = g (L (act j t)) := by
        intro t
        change f (ρ j (N t)) = f (ρ j (L (act j t)))
        rw [hN,hL]
      exact hij ((h Ω (g.comp L) (g.comp N)).unique hi hj)
  have hproj (j : J) (z : T ⊗[R] T) : z * Z j = L (ρ j z) * Z j := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have hxy : x ⊗ₜ[R] y = L x * N y := by
        change x ⊗ₜ[R] y = (x ⊗ₜ[R] (1:T)) * ((1:T) ⊗ₜ[R] y)
        rw [tmul_mul_tmul,mul_one,one_mul]
      have he : N y * Z j = L (act j y) * Z j :=
        apply_mul_equalizerIdempotent N (L.comp (act j)) y
      rw [hρ,hxy,map_mul,mul_assoc,he,mul_assoc]
    | add x y hx hy =>
      rw [map_add,map_add,add_mul,add_mul,hx,hy]
  have hi : Function.Injective φ := by
    intro x y hxy
    apply hsum.mul_right_cancel
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hh : ρ j x = ρ j y := congrFun hxy j
    rw [hproj j x,hproj j y,hh]
  have hs : Function.Surjective φ := by
    intro f
    refine ⟨∑ i, L (f i) * Z i,?_⟩
    funext j
    change ρ j (∑ i, L (f i) * Z i) = f j
    simp [map_sum,hL,hact]
  exact ⟨AlgEquiv.ofBijective φ ⟨hi,hs⟩, fun x y j => hρ j x y⟩

end avIso

section

variable {k D X Y L : Type} [Field k] [CommRing D] [CommRing X] [CommRing Y] [CommRing L]
  [Algebra k D] [Algebra k X] [Algebra k Y] [Algebra k L]

def wsPair (f : X →ₐ[k] L) (g : Y →ₐ[k] L) : X ⊗[k] Y →ₐ[k] L :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

theorem wsPairApply (f : X →ₐ[k] L) (g : Y →ₐ[k] L) (x : X) (y : Y) :
    wsPair f g (x ⊗ₜ[k] y) = f x * g y :=
  lift_tmul _ _ _ _ _

theorem wsExt {f g : D ⊗[k] (X ⊗[k] Y) →ₐ[k] L}
    (h : ∀ (d : D) (x : X) (y : Y), f (d ⊗ₜ[k] (x ⊗ₜ[k] y)) = g (d ⊗ₜ[k] (x ⊗ₜ[k] y))) :
    f = g := by
  apply Algebra.TensorProduct.ext'
  intro d z
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h d x y
  | add x y hx hy => rw [TensorProduct.tmul_add,map_add,map_add,hx,hy]

theorem wsCompare (hx : Conn (L ⊗[k] X)) (hy : Conn (L ⊗[k] Y))
    (d : D →ₐ[k] L) (x x' : X →ₐ[k] L) (y y' : Y →ₐ[k] L)
    (e : D ⊗[k] (X ⊗[k] Y)) (he : e*e=e) :
    wsPair d (wsPair x y) e = wsPair d (wsPair x' y') e := by
  trans wsPair d (wsPair x' y) e
  · let i : L →ₐ[k] L ⊗[k] X := includeLeft
    let j : X →ₐ[k] L ⊗[k] X := includeRight
    let p := wsPair (i.comp d) (wsPair j (i.comp y))
    have h (a : X →ₐ[k] L) : wsPair d (wsPair a y) = (wsPair (AlgHom.id k L) a).comp p := by
      apply wsExt
      intro c u v
      simp only [AlgHom.comp_apply,p,wsPairApply,map_mul,i,j,includeLeft_apply,includeRight_apply,
        AlgHom.id_apply,map_one,one_mul,mul_one]
    rw [h x,h x',AlgHom.comp_apply,AlgHom.comp_apply]
    rcases hx (p e) (by rw [← map_mul,he]) with hz|hz <;> rw [hz] <;> simp
  · let i : L →ₐ[k] L ⊗[k] Y := includeLeft
    let j : Y →ₐ[k] L ⊗[k] Y := includeRight
    let p := wsPair (i.comp d) (wsPair (i.comp x') j)
    have h (a : Y →ₐ[k] L) : wsPair d (wsPair x' a) = (wsPair (AlgHom.id k L) a).comp p := by
      apply wsExt
      intro c u v
      simp only [AlgHom.comp_apply,p,wsPairApply,map_mul,i,j,includeLeft_apply,includeRight_apply,
        AlgHom.id_apply,map_one,one_mul,mul_one]
    rw [h y,h y',AlgHom.comp_apply,AlgHom.comp_apply]
    rcases hy (p e) (by rw [← map_mul,he]) with hz|hz <;> rw [hz] <;> simp

theorem wsFactors (u : D ⊗[k] (X ⊗[k] Y) →ₐ[k] L) :
    ∃ (x : X →ₐ[k] L) (y : Y →ₐ[k] L), u = wsPair (u.comp includeLeft) (wsPair x y) := by
  let f : X ⊗[k] Y →ₐ[k] L := u.comp includeRight
  refine ⟨f.comp includeLeft, f.comp includeRight, ?_⟩
  apply wsExt
  intro c a b
  simp only [wsPairApply,AlgHom.comp_apply,includeLeft_apply,includeRight_apply,f,
    ← map_mul,tmul_mul_tmul,one_mul,mul_one]

theorem wsEqual (hx : Conn (L ⊗[k] X)) (hy : Conn (L ⊗[k] Y))
    (e : D ⊗[k] (X ⊗[k] Y)) (he : e*e=e)
    (u v : D ⊗[k] (X ⊗[k] Y) →ₐ[k] L)
    (h : ∀ d : D, u (d ⊗ₜ[k] 1) = v (d ⊗ₜ[k] 1)) : u e = v e := by
  obtain ⟨x,y,h1⟩ := wsFactors u
  obtain ⟨x',y',h2⟩ := wsFactors v
  have hd : u.comp (includeLeft : D →ₐ[k] D ⊗[k] (X ⊗[k] Y)) = v.comp includeLeft := by
    ext d
    exact h d
  rw [h1,h2,hd]
  exact wsCompare hx hy _ x x' y y' e he

end

section
theorem wsDifferent (pointNonzero : ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
      (e : A), e*e=e → e ≠ 0 → ∃ f : A →ₐ[k] AlgebraicClosure k, f e ≠ 0)
    {K E : Type} [Field K] [CommRing E] [Algebra K E] [Algebra.FiniteType K E]
    (e : E) (he : e * e = e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ∃ u v : E →ₐ[K] AlgebraicClosure K, u e = 1 ∧ v e = 0 := by
  have chooseOne (x : E) (hx : x*x=x) (hn : x ≠ 0) :
      ∃ u : E →ₐ[K] AlgebraicClosure K, u x = 1 := by
    obtain ⟨u,hu⟩ := pointNonzero (k:=K) x hx hn
    refine ⟨u,mul_left_cancel₀ hu ?_⟩
    rw [← map_mul,hx,mul_one]
  obtain ⟨u,hu⟩ := chooseOne e he h0
  obtain ⟨v,hv⟩ := chooseOne (1-e) (by linear_combination he) (sub_ne_zero.mpr h1.symm)
  rw [map_sub,map_one,sub_eq_self] at hv
  exact ⟨u,v,hu,hv⟩

theorem wsSp (pointNonzero : ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
      (e : A), e*e=e → e ≠ 0 → ∃ f : A →ₐ[k] AlgebraicClosure k, f e ≠ 0)
    {k E L : Type} [Field k] [CommRing E] [Field L] [Algebra k E] [Algebra k L]
    [Algebra.FiniteType k E] (u v : E →ₐ[k] L) (e : E) (hu : u e = 1) (hv : v e = 0) :
    ∃ u' v' : E →ₐ[k] AlgebraicClosure k, u' e=1 ∧ v' e=0 ∧ ∀ x, u x=v x → u' x=v' x := by
  let F := u.range ⊔ v.range
  have hfin (f : E →ₐ[k] L) : f.range.FG :=
    f.range.fg_iff_finiteType.mpr
      (Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  let : Algebra.FiniteType k ↥F := F.fg_iff_finiteType.mp ((hfin u).sup (hfin v))
  obtain ⟨p,_⟩ := pointNonzero (k:=k) (A:=↥F) 1 (one_mul _) one_ne_zero
  let a := u.codRestrict F (fun z => (show u.range ≤ F from le_sup_left) ⟨z,rfl⟩)
  let b := v.codRestrict F (fun z => (show v.range ≤ F from le_sup_right) ⟨z,rfl⟩)
  refine ⟨p.comp a,p.comp b,?_,?_,?_⟩
  · have ha : a e = 1 := Subtype.ext hu
    rw [AlgHom.comp_apply,ha,map_one]
  · have hb : b e = 0 := Subtype.ext hv
    rw [AlgHom.comp_apply,hb,map_zero]
  · exact fun z h => congrArg p (show a z = b z from Subtype.ext h)

theorem wsReduce (pointNonzero : ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
      (e : A), e*e=e → e ≠ 0 → ∃ f : A →ₐ[k] AlgebraicClosure k, f e ≠ 0)
    (moveFg : ∀ {k K T : Type} [Field k] [Field K] [CommRing T] [Algebra k K] [Algebra k T]
      (e : K ⊗[k] T), e*e=e → ∃ D : Subalgebra k K, Algebra.FiniteType k ↥D ∧
      ∃ e' : ↥D ⊗[k] T, e'*e'=e' ∧ Algebra.TensorProduct.map D.val (AlgHom.id k T) e' = e)
    {k K T : Type} [Field k] [Field K] [CommRing T] [Algebra k K] [Algebra k T]
    [Algebra.FiniteType k T] (e : K ⊗[k] T) (he : e * e = e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ∃ (D : Subalgebra k K) (e' : ↥D ⊗[k] T) (u v : ↥D ⊗[k] T →ₐ[k] AlgebraicClosure k),
      e'*e' = e' ∧ u e' = 1 ∧ v e' = 0 ∧ ∀ d : D, u (d ⊗ₜ[k] 1) = v (d ⊗ₜ[k] 1) := by
  obtain ⟨u,v,hu,hv⟩ := wsDifferent pointNonzero (K:=K) e he h0 h1
  obtain ⟨D,hD,e',he',hj⟩ := moveFg e he
  let j := Algebra.TensorProduct.map D.val (AlgHom.id k T)
  let u₀ := (u.restrictScalars k).comp j
  let v₀ := (v.restrictScalars k).comp j
  have hu₀ : u₀ e' = 1 := by
    simp only [u₀, AlgHom.comp_apply,AlgHom.restrictScalars_apply,j,hj,hu]
  have hv₀ : v₀ e' = 0 := by
    simp only [v₀, AlgHom.comp_apply,AlgHom.restrictScalars_apply,j,hj,hv]
  have : Algebra.FiniteType k (↥D ⊗[k] T) := Algebra.FiniteType.trans (S:=↥D) hD inferInstance
  obtain ⟨u',v',hu',hv',h⟩ := wsSp pointNonzero u₀ v₀ e' hu₀ hv₀
  refine ⟨D,e',u',v',he',hu',hv',fun d => h _ ?_⟩
  simp only [u₀,v₀,AlgHom.comp_apply,AlgHom.restrictScalars_apply,j,map_tmul,AlgHom.id_apply]
  change u (algebraMap K (K ⊗[k] T) d.val) = v (algebraMap K (K ⊗[k] T) d.val)
  rw [u.commutes,v.commutes]

theorem wsConn (pointNonzero : ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
      (e : A), e*e=e → e ≠ 0 → ∃ f : A →ₐ[k] AlgebraicClosure k, f e ≠ 0)
    (moveFg : ∀ {k K T : Type} [Field k] [Field K] [CommRing T] [Algebra k K] [Algebra k T]
      (e : K ⊗[k] T), e*e=e → ∃ D : Subalgebra k K, Algebra.FiniteType k ↥D ∧
      ∃ e' : ↥D ⊗[k] T, e'*e'=e' ∧ Algebra.TensorProduct.map D.val (AlgHom.id k T) e' = e)
    {k X Y : Type} [Field k] [Finite k] [CommRing X] [Nontrivial X] [CommRing Y] [Nontrivial Y]
    [Algebra k X] [Algebra k Y] [Algebra.FiniteType k X] [Algebra.FiniteType k Y]
    (hx : Conn (TensorProduct k (AlgebraicClosure k) X))
    (hy : Conn (TensorProduct k (AlgebraicClosure k) Y))
    (K : Type) [Field K] [Algebra k K] : Conn (TensorProduct k K (TensorProduct k X Y)) := by
  intro e he
  by_contra! hf
  have : Algebra.FiniteType k (X ⊗[k] Y) := Algebra.FiniteType.trans (S:=X) inferInstance inferInstance
  obtain ⟨D,e',u,v,he',hu,hv,h⟩ := wsReduce pointNonzero moveFg e he hf.1 hf.2
  have hh := wsEqual hx hy e' he' u v h
  rw [hu,hv] at hh
  exact one_ne_zero hh

end

end GaloisX
end

theorem Conjectures.Liuxiv.ExteriorGaloisConnected : (∀ (k A B X Y G H : Type) [Field k] [Finite k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [CommRing X] [CommRing Y] [Nontrivial X] [Nontrivial Y]
    [Algebra k X] [Algebra k Y] [Algebra A X] [Algebra B Y]
    [IsScalarTower k A X] [IsScalarTower k B Y]
    [Module.Finite A X] [Module.Finite B Y] [Algebra.Etale A X] [Algebra.Etale B Y]
    [Group G] [Finite G] [Group H] [Finite H]
    (σ : G →* (X ≃ₐ[k] X)) (τ : H →* (Y ≃ₐ[k] Y)),
    let i := IsScalarTower.toAlgHom k A X
    let j := IsScalarTower.toAlgHom k B Y
    let conn := fun (S : Type) [CommRing S] =>
      ∀ e : S, e * e = e → e = 0 ∨ e = 1
    conn (TensorProduct k (AlgebraicClosure k) X) →
    conn (TensorProduct k (AlgebraicClosure k) Y) →
    (∀ g a, σ g (i a) = i a) → (∀ h b, τ h (j b) = j b) →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω],
      (∀ p : A →ₐ[k] Ω, ∃ u : X →ₐ[k] Ω, u.comp i = p) ∧
      (∀ p : B →ₐ[k] Ω, ∃ u : Y →ₐ[k] Ω, u.comp j = p) ∧
      (∀ u v : X →ₐ[k] Ω, u.comp i = v.comp i → ∃! g, ∀ x, v x = u (σ g x)) ∧
      (∀ u v : Y →ₐ[k] Ω, u.comp j = v.comp j → ∃! h, ∀ y, v y = u (τ h y))) →
    let R := TensorProduct k A B
    let T := TensorProduct k X Y
    let f : R →ₐ[k] T := Algebra.TensorProduct.map i j
    let act := fun c : G × H =>
      Algebra.TensorProduct.map (σ c.1).toAlgHom (τ c.2).toAlgHom
    letI : Algebra R T := f.toAlgebra
    Module.Finite R T ∧ Algebra.Etale R T ∧
    (∀ (K : Type) [Field K] [Algebra k K], conn (TensorProduct k K T)) ∧
    (∃ e : TensorProduct R T T ≃ₐ[T] (G × H → T),
      ∀ x y c, e (TensorProduct.tmul R x y) c = x * act c y) ∧
    ∀ (S : Type) [CommRing S] [Nontrivial S] [Algebra k S], conn S →
      ∀ u v : T →ₐ[k] S, u.comp f = v.comp f → ∃! c, ∀ z, v z = u (act c z)) := by
  intro k A B X Y G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    σ τ i j conn hx hy hσ hτ hp R T f act
  let _ : Algebra R T := f.toAlgebra
  have hftX : Algebra.FiniteType k X :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A X)
  have hftY : Algebra.FiniteType k Y :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k B) (inferInstance : Algebra.FiniteType B Y)
  have hfix : ∀ c z, act c (f z) = f z :=
    GaloisX.fixed i j (fun g => (σ g).toAlgHom) (fun h => (τ h).toAlgHom) hσ hτ
  have hpt : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (u v : T →ₐ[k] Ω),
      u.comp f = v.comp f → ∃! c, ∀ z, v z = u (act c z) := by
    intro Ω _ _ _ u v he
    obtain ⟨_,_,px,py⟩ := hp Ω
    exact GaloisX.points i j (fun g => (σ g).toAlgHom) (fun h => (τ h).toAlgHom)
      Ω px py u v he
  obtain ⟨hf,het⟩ := GaloisX.ocProduct k A B X Y
  refine ⟨hf,het,?_,GaloisX.bridge f act hfix hpt (@GaloisX.avTorsor) hf het⟩
  exact GaloisX.wsConn (@GaloisX.pointNonzero) (@GaloisX.moveFg) hx hy
