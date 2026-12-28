import Mathlib

section
namespace C31
noncomputable section
abbrev M (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A
variable {F A R : Type} [Field F] [CommRing A] [HopfAlgebra F A] [CommRing R] [Algebra F R] {n : ℕ}
abbrev eps (F A : Type) [Field F] [CommRing A] [HopfAlgebra F A] := Bialgebra.counitAlgHom F A
scoped instance alg (F A : Type) [Field F] [CommRing A] [HopfAlgebra F A] : Algebra A F :=
  (eps F A).toAlgebra
scoped instance tower (F A : Type) [Field F] [CommRing A] [HopfAlgebra F A] : IsScalarTower F A F :=
  IsScalarTower.of_algebraMap_eq fun x => ((eps F A).commutes x).symm
abbrev Lie (F A : Type) [Field F] [CommRing A] [HopfAlgebra F A] := Derivation F A F
def tangent (L : A →ₗ[F] R) : Prop :=
  ∀ x y, L (x*y) = eps F A x • L y + eps F A y • L x
def perp (F : Type) [Field F] [HopfAlgebra F A] [Algebra F R] (r : M n A) (X : M n R) : Prop :=
  ∀ D : Lie F A, Matrix.trace ((r.map D).map (algebraMap F R) * X) = 0
structure Rep (F : Type) [Field F] [HopfAlgebra F A] (r : M n A) : Prop where
  com : ∀ i j, Coalgebra.comul (r i j) = ∑ k, TensorProduct.tmul F (r i k) (r k j)
  one : r.map (eps F A) = 1
  nd : ∀ D : Lie F A, (∀ D' : Lie F A, Matrix.trace (r.map D * r.map D') = 0) → D = 0
def adj (D : Lie F A) :=
      (LinearMap.mul' F A).comp
        ((TensorProduct.map (LinearMap.id : A →ₗ[F] A)
          ((LinearMap.mul' F A).comp
            (TensorProduct.map ((Algebra.linearMap F A).comp D.toLinearMap)
              (HopfAlgebra.antipode F)))).comp
          ((TensorProduct.map (LinearMap.id : A →ₗ[F] A)
            (Coalgebra.comul : A →ₗ[F] TensorProduct F A A)).comp Coalgebra.comul))
def invPt (g : A →ₐ[F] R) (a : A) := g (HopfAlgebra.antipode F a)
end
end C31
end

section
namespace C31
noncomputable section
open WithConv Coalgebra
variable {F A R S : Type} [Field F] [CommRing A] [HopfAlgebra F A]
  [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] {n : ℕ} {r : M n A}

def pointOne (F A R : Type) [Field F] [CommRing A] [HopfAlgebra F A]
    [CommRing R] [Algebra F R] : A →ₐ[F] R := (Algebra.ofId F R).comp (eps F A)
def pointMul (g k : A →ₐ[F] R) : A →ₐ[F] R := (toConv g * toConv k).ofConv
def pointInv (g : A →ₐ[F] R) : A →ₐ[F] R := g.comp (HopfAlgebra.antipodeAlgHom F A)

theorem pointInv_apply (g : A →ₐ[F] R) (x : A) : pointInv g x = invPt g x := rfl
theorem pointOne_apply (x : A) : pointOne F A R x = algebraMap F R (eps F A x) := rfl

theorem mulInv (g : A →ₐ[F] R) : pointMul g (pointInv g) = pointOne F A R :=
  by
    have he := AlgHom.comp_convMul_distrib g (toConv (AlgHom.id F A))
      (toConv (HopfAlgebra.antipodeAlgHom F A))
    rw [AlgHom.id_antipode_cancel] at he
    refine he.symm.trans ?_
    ext x
    exact g.commutes _

theorem invMul (g : A →ₐ[F] R) : pointMul (pointInv g) g = pointOne F A R :=
  by
    have he := AlgHom.comp_convMul_distrib g (toConv (HopfAlgebra.antipodeAlgHom F A))
      (toConv (AlgHom.id F A))
    rw [AlgHom.antipode_id_cancel] at he
    refine he.symm.trans ?_
    ext x
    exact g.commutes _

theorem mulAssoc (g k l : A →ₐ[F] R) :
    pointMul (pointMul g k) l = pointMul g (pointMul k l) :=
  congrArg ofConv (mul_assoc (toConv g) (toConv k) (toConv l))

theorem mulOne (g : A →ₐ[F] R) : pointMul g (pointOne F A R) = g :=
  congrArg ofConv (mul_one (toConv g))

theorem oneMul (g : A →ₐ[F] R) : pointMul (pointOne F A R) g = g :=
  congrArg ofConv (one_mul (toConv g))

theorem compMul (π : R →ₐ[F] S) (g k : A →ₐ[F] R) :
    π.comp (pointMul g k) = pointMul (π.comp g) (π.comp k) :=
  AlgHom.comp_convMul_distrib π (toConv g) (toConv k)

theorem compInv (π : R →ₐ[F] S) (g : A →ₐ[F] R) :
    π.comp (pointInv g) = pointInv (π.comp g) := rfl

theorem compOne (π : R →ₐ[F] S) (A : Type) [CommRing A] [HopfAlgebra F A] :
    π.comp (pointOne F A R) = pointOne F A S := by
  ext x
  exact π.commutes _

def cnv (D E : A →ₗ[F] R) : A →ₗ[F] R := (toConv D * toConv E).ofConv

theorem cnvMap (h : Rep F r) (D E : A →ₗ[F] R) :
    r.map (cnv D E) = r.map D * r.map E := by
  ext i j
  change (LinearMap.mul' F R) ((TensorProduct.map D E) (comul (r i j))) = _
  rw [h.com,Matrix.mul_apply,map_sum,map_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

theorem mulMap (h : Rep F r) (g k : A →ₐ[F] R) :
    r.map (pointMul g k) = r.map g * r.map k :=
  cnvMap h g.toLinearMap k.toLinearMap

theorem oneMap (h : Rep F r) (R : Type) [CommRing R] [Algebra F R] :
    r.map (pointOne F A R) = 1 := by
  change (r.map (eps F A)).map (algebraMap F R) = 1
  rw [h.one]
  simp

theorem invMap (h : Rep F r) (g : A →ₐ[F] R) :
    r.map g * r.map (pointInv g) = 1 ∧ r.map (pointInv g) * r.map g = 1 := by
  rw [← mulMap h,← mulMap h,mulInv,invMul,oneMap h]
  exact ⟨rfl,rfl⟩


theorem cnvApply (D E : A →ₗ[F] R) {x : A} {ι : Type} (t : Coalgebra.Repr F x ι) :
    cnv D E x = ∑ i ∈ t.index, D (t.left i) * E (t.right i) :=
  t.convMul_apply (toConv D) (toConv E)

private theorem cnvRule (d e a b c i j k l m : A →ₗ[F] R)
    (hd : ∀ x y, d (x*y) = a x*b y + c x*i y)
    (he : ∀ x y, e (x*y) = j x*k y + l x*m y) (x y : A) :
    cnv d e (x*y) = cnv a j x * cnv b k y + cnv a l x * cnv b m y +
      cnv c j x * cnv i k y + cnv c l x * cnv i m y := by
  rw [cnvApply d e ((ℛ F x).mul (ℛ F y))]
  simp only [Repr.mul_index, Repr.mul_left, Repr.mul_right, Finset.sum_product,
    cnvApply _ _ (ℛ F x),cnvApply _ _ (ℛ F y),Finset.sum_mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hd,he]
  ring

theorem cnvOne (d : A →ₗ[F] R) : cnv d (pointOne F A R).toLinearMap = d :=
  congrArg ofConv (mul_one (toConv d))
theorem oneCnv (d : A →ₗ[F] R) : cnv (pointOne F A R).toLinearMap d = d :=
  congrArg ofConv (one_mul (toConv d))

private theorem dvRule (D : Lie F A) (x y : A) :
    D.toLinearMap (x*y) = (pointOne F A F).toLinearMap x * D.toLinearMap y +
      D.toLinearMap x * (pointOne F A F).toLinearMap y := by
  rw [mul_comm (D.toLinearMap x)]
  exact D.leibniz x y

private theorem doubleRule (D E : Lie F A) (x y : A) :
    cnv D.toLinearMap E.toLinearMap (x*y) =
      eps F A x * cnv D.toLinearMap E.toLinearMap y +
      E x * D y + D x * E y + cnv D.toLinearMap E.toLinearMap x * eps F A y := by
  rw [cnvRule _ _ _ _ _ _ _ _ _ _ (dvRule D) (dvRule E)]
  simp only [oneCnv,cnvOne]
  rfl

theorem bracket (h : Rep F r) (D E : Lie F A) :
    ∃ G : Lie F A, r.map G = r.map D * r.map E - r.map E * r.map D := by
  let L := cnv D.toLinearMap E.toLinearMap - cnv E.toLinearMap D.toLinearMap
  have hl (x y : A) : L (x*y) = x • L y + y • L x := by
    change L (x*y) = eps F A x * L y + eps F A y * L x
    simp only [L,LinearMap.sub_apply,doubleRule]
    ring
  have hz : L 1 = 0 := by
    have hh := hl 1 1
    rw [one_mul,one_smul] at hh
    exact (add_eq_left.mp hh.symm)
  refine ⟨⟨L,hz,hl⟩,?_⟩
  change r.map L = _
  have hh : r.map L = r.map (cnv D.toLinearMap E.toLinearMap) -
      r.map (cnv E.toLinearMap D.toLinearMap) := rfl
  rw [hh,cnvMap h,cnvMap h]
  rfl


private def atPoint (g : A →ₐ[F] R) (d : A →ₗ[F] R) : Prop :=
  ∀ x y, d (x*y) = g.toLinearMap x * d y + d x * g.toLinearMap y

private theorem zeroCnv (d : A →ₗ[F] R) : cnv 0 d = 0 :=
  congrArg ofConv (zero_mul (toConv d))
private theorem cnvZero (d : A →ₗ[F] R) : cnv d 0 = 0 :=
  congrArg ofConv (mul_zero (toConv d))

private theorem mapRule (g : A →ₐ[F] R) (x y : A) :
    g.toLinearMap (x*y) = g.toLinearMap x*g.toLinearMap y +
      (0 : A →ₗ[F] R) x * (0 : A →ₗ[F] R) y := by simp

private theorem atLeft (g k : A →ₐ[F] R) (d : A →ₗ[F] R) (hd : atPoint k d) :
    atPoint (pointMul g k) (cnv g.toLinearMap d) := by
  intro x y
  rw [cnvRule _ _ _ _ _ _ _ _ _ _ (mapRule g) hd]
  simp only [zeroCnv,LinearMap.zero_apply,zero_mul,add_zero]
  rfl

private theorem atRight (g k : A →ₐ[F] R) (d : A →ₗ[F] R) (hd : atPoint g d) :
    atPoint (pointMul g k) (cnv d k.toLinearMap) := by
  intro x y
  rw [cnvRule _ _ _ _ _ _ _ _ _ _ hd (mapRule k)]
  simp only [cnvZero,LinearMap.zero_apply,zero_mul,add_zero]
  rfl

def extendD (R : Type) [CommRing R] [Algebra F R] (D : Lie F A) : A →ₗ[F] R :=
  (Algebra.linearMap F R).comp D.toLinearMap

private theorem baseD (R : Type) [CommRing R] [Algebra F R] (D : Lie F A) :
    atPoint (pointOne F A R) (extendD R D) := by
  intro x y
  change algebraMap F R (D.toLinearMap (x*y)) =
    algebraMap F R ((pointOne F A F).toLinearMap x) * algebraMap F R (D.toLinearMap y) +
    algebraMap F R (D.toLinearMap x) * algebraMap F R ((pointOne F A F).toLinearMap y)
  rw [dvRule, map_add,map_mul,map_mul]

theorem adjCnv (D : Lie F A) :
    adj D = cnv LinearMap.id (cnv (extendD A D) (HopfAlgebra.antipode F)) := by
  ext x
  simp only [adj,cnv,extendD,LinearMap.convMul_def,ofConv_toConv,LinearMap.comp_apply,
    TensorProduct.map_map]
  rfl

theorem cnvComp (g : A →ₐ[F] R) (d e : A →ₗ[F] A) :
    g.toLinearMap.comp (cnv d e) = cnv (g.toLinearMap.comp d) (g.toLinearMap.comp e) :=
  LinearMap.algHom_comp_convMul_distrib g (toConv d) (toConv e)

theorem adjRule (g : A →ₐ[F] R) (D : Lie F A) :
    g.toLinearMap.comp (adj D) =
      cnv g.toLinearMap (cnv (extendD R D) (pointInv g).toLinearMap) := by
  have hh : g.toLinearMap.comp (extendD A D) = extendD R D := by
    ext x
    exact g.commutes (D x)
  rw [adjCnv,cnvComp,cnvComp,hh]
  rfl

theorem tangentAdj (g : A →ₐ[F] R) (D : Lie F A) :
    tangent (g.toLinearMap.comp (adj D)) := by
  rw [adjRule]
  have h := atLeft g _ _ (atRight _ (pointInv g) _ (baseD R D))
  rw [oneMul,mulInv] at h
  intro x y
  rw [h x y,Algebra.smul_def,Algebra.smul_def,mul_comm (algebraMap F R (eps F A y))]
  rfl

theorem adMap (h : Rep F r) (g : A →ₐ[F] R) (D : Lie F A) :
    r.map (g.toLinearMap.comp (adj D)) =
      r.map g * (r.map D).map (algebraMap F R) * r.map (pointInv g) := by
  rw [adjRule,cnvMap h,cnvMap h,mul_assoc]
  rfl
end
end C31
end

section
namespace C31
noncomputable section
variable {F A R : Type} [Field F] [CommRing A] [HopfAlgebra F A] [CommRing R]
  [Algebra F R] {n : ℕ} {r : M n A}

private def dmat (r : M n A) : Lie F A →ₗ[F] M n F where
  toFun D := r.map D
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem d_inj (h : Rep F r) : Function.Injective (fun D : Lie F A => r.map D) := by
  change Function.Injective (dmat (F := F) r)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro D hd
  change r.map D = 0 at hd
  exact h.nd D fun E => by rw [hd,zero_mul,Matrix.trace_zero]

private def tform (r : M n A) : M n F →ₗ[F] Module.Dual F (Lie F A) where
  toFun X :=
    { toFun := fun D => Matrix.trace (dmat r D * X)
      map_add' := by intro D E; rw [map_add,add_mul,Matrix.trace_add]
      map_smul' := by intro c D; rw [map_smul,Matrix.smul_mul,Matrix.trace_smul]; rfl }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro D
    change Matrix.trace (dmat r D * (X+Y)) = _ + _
    rw [mul_add,Matrix.trace_add]
    rfl
  map_smul' := by
    intro c X
    apply LinearMap.ext
    intro D
    change Matrix.trace (dmat r D * (c • X)) = c • Matrix.trace (dmat r D * X)
    rw [Matrix.mul_smul,Matrix.trace_smul]

set_option maxHeartbeats 600000 in
private lemma projD (h : Rep F r) (X : M n F) :
    ∃ D : Lie F A, ∀ E : Lie F A, Matrix.trace (r.map E * (X - r.map D)) = 0 := by
  let : FiniteDimensional F (Lie F A) := FiniteDimensional.of_injective
    (dmat r) (d_inj h)
  let B : Lie F A →ₗ[F] Module.Dual F (Lie F A) := (tform r).comp (dmat r)
  have hb : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro D hd
    apply h.nd D
    intro E
    rw [Matrix.trace_mul_comm]
    change B D E = 0
    rw [hd,LinearMap.zero_apply]
  have hf : Module.finrank F (Lie F A) = Module.finrank F (Module.Dual F (Lie F A)) :=
    Subspace.dual_finrank_eq.symm
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) hf).mp hb
  obtain ⟨D,hD⟩ := hs (tform r X)
  refine ⟨D,fun E => ?_⟩
  rw [mul_sub,Matrix.trace_sub,sub_eq_zero]
  change (tform r X) E = B D E
  rw [hD]

private lemma projTr (Y : M n F) (X : M n R) (u : R →ₗ[F] F) :
    u (Matrix.trace (Y.map (algebraMap F R) * X)) =
      Matrix.trace (Y * X.map u) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.map_apply,map_sum,
    ← Algebra.smul_def,map_smul,smul_eq_mul]

theorem separate (h : Rep F r) {L : A →ₗ[F] R} (hL : tangent L)
    (hp : perp F r (r.map L)) : L = 0 := by
  apply LinearMap.ext
  intro a
  apply (Module.forall_dual_apply_eq_zero_iff F (L a)).mp
  intro u
  let D : Lie F A := Derivation.mk' (u.comp L) (by
    intro x y
    change u (L (x*y)) = eps F A x * u (L y) + eps F A y * u (L x)
    rw [hL,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])
  have hd : D = 0 := by
    apply h.nd
    intro E
    rw [Matrix.trace_mul_comm]
    change Matrix.trace (r.map E * (r.map L).map u) = 0
    rw [← projTr,hp,map_zero]
  exact DFunLike.congr_fun hd a

private lemma liftT (h : Rep F r) (X : M n R) :
    ∃ L : A →ₗ[F] R, tangent L ∧ perp F r (X - r.map L) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    refine ⟨0,fun a b => by simp,fun D => ?_⟩
    have hz : r.map (0 : A →ₗ[F] R) = 0 := rfl
    rw [hz,sub_zero,mul_zero,Matrix.trace_zero]
  | h_add X Y ih jh =>
    obtain ⟨L,hL,hp⟩ := ih
    obtain ⟨N,hN,hq⟩ := jh
    refine ⟨L+N,?_,fun D => ?_⟩
    · intro a b
      simp only [LinearMap.add_apply,hL a b,hN a b,smul_add]
      abel
    · have he : r.map (L+N) = r.map L + r.map N := rfl
      rw [he,add_sub_add_comm,mul_add,Matrix.trace_add,hp,hq,add_zero]
  | h_std_basis i j c =>
    obtain ⟨D,hD⟩ := projD h (Matrix.single i j 1)
    let L := D.toLinearMap.smulRight c
    refine ⟨L,?_,fun E => ?_⟩
    · intro x y
      change D (x*y) • c = eps F A x • (D y • c) + eps F A y • (D x • c)
      rw [D.leibniz,add_smul,smul_smul,smul_smul]
      rfl
    · apply (Module.forall_dual_apply_eq_zero_iff F _).mp
      intro u
      have he : (Matrix.single i j c - r.map L).map u =
          u c • (Matrix.single i j (1:F) - r.map D) := by
        ext x y
        change u (Matrix.single i j c x y - D (r x y) • c) =
          u c * (Matrix.single i j (1:F) x y - D (r x y))
        simp only [map_sub,map_smul,smul_eq_mul,Matrix.single_apply]
        split
        · ring
        · rw [map_zero]; ring
      rw [projTr,he,Matrix.mul_smul,Matrix.trace_smul,hD,smul_zero]

theorem split (h : Rep F r) (X : M n R) :
    ∃! L : A →ₗ[F] R, tangent L ∧ perp F r (X - r.map L) := by
  obtain ⟨L,hL,hp⟩ := liftT h X
  refine ⟨L,⟨hL,hp⟩,?_⟩
  rintro N ⟨hN,hq⟩
  apply sub_eq_zero.mp
  apply separate h
  · intro a b
    simp only [LinearMap.sub_apply,hN a b,hL a b,smul_sub]
    abel
  · intro D
    have he : r.map (N-L) = (X-r.map L) - (X-r.map N) := by
      change r.map N - r.map L = _
      abel
    rw [he,mul_sub,Matrix.trace_sub,hp,hq,sub_self]
end
end C31
end

section
namespace C31
variable {F A : Type} [Field F] [CommRing A] [HopfAlgebra F A] {n : ℕ} {r : M n A}

theorem decomp (h : Rep F r) (X : M n F) :
    ∃! Z : {Z : M n F // ∀ D : Lie F A, Matrix.trace (r.map D * Z) = 0},
      ∃ D : Lie F A, X = r.map D + Z.val := by
  obtain ⟨L,⟨hL,hP⟩,hu⟩ := C31.split h X
  let D : Lie F A := Derivation.mk' L hL
  refine ⟨⟨X-r.map L,fun E => hP E⟩,⟨D,?_⟩,?_⟩
  · change X = r.map L + (X - r.map L)
    abel
  · rintro Z ⟨E,hE⟩
    have he : X - r.map E.toLinearMap = Z.val := by
      change X - r.map E = _
      rw [hE]
      abel
    have hl : E.toLinearMap = L := hu E.toLinearMap ⟨E.leibniz, by
      rw [he]
      exact fun Q => Z.property Q⟩
    rw [hl] at he
    exact Subtype.ext he.symm

private lemma charDot {m : ℕ} (F : Type) [Field F] (u v : Fin m → ℤ)
    (h : ∑ i, u i * v i = 2) (hu : ∀ i, (u i : F) = 0) (hv : ∀ i, (v i : F) = 0) : False := by
  have hd : (ringChar F : ℤ) * (ringChar F : ℤ) ∣ (2:ℤ) := by
    rw [← h]
    exact Finset.dvd_sum fun i _ => mul_dvd_mul
      ((CharP.intCast_eq_zero_iff F (ringChar F) _).mp (hu i))
      ((CharP.intCast_eq_zero_iff F (ringChar F) _).mp (hv i))
  have hn : ringChar F * ringChar F ∣ 2 := by exact_mod_cast hd
  have hn1 : ringChar F ∣ 2 := (dvd_mul_right _ _).trans hn
  have he := ((Nat.dvd_prime Nat.prime_two).mp hn1).resolve_left CharP.ringChar_ne_one
  rw [he] at hn
  exact absurd hn (by decide)

theorem root (hr : Rep F r) :
    let E := Lie F A
    let d := fun D : E => r.map D
    (∀ (h s : ℕ) (α γ : Fin s → Fin h → ℤ)
      (neg : Fin s → Fin s) (ω : Fin n → Fin h → ℤ)
      (b : Module.Basis (Fin h ⊕ Fin s) F E),
      (∀ a, α a ≠ 0 ∧ α (neg a) = -α a ∧
        ∑ j, α a j * γ a j = 2) →
      let H := fun x : Fin h → F => ∑ j, x j • b (Sum.inl j)
      (∀ x i j, d (H x) i j = if i = j then ∑ k, (ω i k : F)*x k else 0) →
      (∀ a i j, (d (b (Sum.inr a))) i j ≠ 0 →
        (fun k => ω i k - ω j k) = α a) →
      (∀ a, d (b (Sum.inr a)) * d (b (Sum.inr (neg a))) -
        d (b (Sum.inr (neg a))) * d (b (Sum.inr a)) =
        d (H (fun j => (γ a j : F)))) →
      ∀ a, (fun j => (α a j : F)) ≠ 0) := by
  intro E d h s α γ neg ω b ha H hH hw hc a h0
  let G := H (fun j => (γ a j : F))
  let Y := d (b (Sum.inr a))
  let Z := d (b (Sum.inr (neg a)))
  let u := fun (x : Fin h → F) (i : Fin n) => ∑ k, (ω i k : F)*x k
  have hdiag (x : Fin h → F) : d (H x) = Matrix.diagonal (u x) := by
    ext i j
    rw [hH,Matrix.diagonal_apply]
  have hcom (x : Fin h → F) : d (H x)*Y = Y*d (H x) := by
    rw [hdiag]
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hy : Y i j = 0
    · rw [hy,mul_zero,zero_mul]
    have he (k : Fin h) : (ω i k : F) = ω j k := by
      apply sub_eq_zero.mp
      rw [← Int.cast_sub]
      have hk : ω i k - ω j k = α a k := congrFun (hw a i j hy) k
      rw [hk]
      exact congrFun h0 k
    have hu : u x i = u x j := Finset.sum_congr rfl fun k _ => by rw [he]
    rw [hu,mul_comm]
  have ht (x : Fin h → F) : Matrix.trace (d G * d (H x)) = 0 := by
    have hg : d G = Y * Z - Z * Y := (hc a).symm
    rw [hg,sub_mul,Matrix.trace_sub,Matrix.trace_mul_cycle Y Z,hcom,
      Matrix.trace_mul_cycle Y (d (H x)),sub_self]
  have hz (a' : Fin s) (i : Fin n) : d (b (Sum.inr a')) i i = 0 := by
    by_contra he
    have hα := hw a' i i he
    exact (ha a').1 (by rw [← hα]; ext k; simp)
  let T : E →ₗ[F] F :=
    { toFun := fun D => Matrix.trace (d G * d D)
      map_add' := by
        intro D E'
        have hadd : d (D+E') = d D + d E' := rfl
        rw [hadd,mul_add,Matrix.trace_add]
      map_smul' := by
        intro c D
        have hsm : d (c • D) = c • d D := rfl
        rw [hsm,Matrix.mul_smul,Matrix.trace_smul]
        rfl }
  have hT : T = 0 := by
    apply b.ext
    intro i
    change Matrix.trace (d G * d (b i)) = 0
    cases i with
    | inl j =>
      have he : H (Pi.single j 1) = b (Sum.inl j) := by
        simp [H]
      rw [← he]
      exact ht _
    | inr a' =>
      unfold G
      rw [hdiag]
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,hz,mul_zero,
        Finset.sum_const_zero]
  have hg0 : G = 0 := hr.nd G fun D => DFunLike.congr_fun hT D
  have hl : LinearIndependent F (fun i : Fin h => b (Sum.inl i)) :=
    b.linearIndependent.comp _ Sum.inl_injective
  have hγ := Fintype.linearIndependent_iff.mp hl (fun i => (γ a i : F)) hg0
  exact charDot F (α a) (γ a) (ha a).2.2 (fun i => congrFun h0 i) hγ
end C31
end

section
namespace C31
variable {F A : Type} [Field F] [CommRing A] [HopfAlgebra F A] {n : ℕ} {r : M n A}

private lemma tracePair {R : Type} [CommRing R] (C C' Y W : M n R) (hc : C'*C = 1) :
    Matrix.trace ((C*Y*C')*(C*W*C')) = Matrix.trace (Y*W) := by
  rw [← mul_assoc,← mul_assoc,mul_assoc (C*Y) C' C,hc,mul_one,
    Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,hc,one_mul]

theorem first (h : Rep F r) :
    let E := Derivation F A F
    let d := fun D : E => r.map D
    let B := fun D D' : E => Matrix.trace (d D * d D')
    (Function.Injective d ∧ (∀ D D', B D D' = B D' D) ∧
      (∀ (R : Type) [CommRing R] [Algebra F R] (g : A →ₐ[F] R),
        let C := r.map g
        let C' := r.map (fun a => g (HopfAlgebra.antipode F a))
        C*C' = 1 ∧ C'*C = 1 ∧
        (∀ D i j, g (adj D (r i j)) =
          (C * (d D).map (algebraMap F R) * C') i j) ∧
        ∀ D D', Matrix.trace
          ((C * (d D).map (algebraMap F R) * C') *
           (C * (d D').map (algebraMap F R) * C')) = algebraMap F R (B D D')) ∧
      (∀ (h s : ℕ) (α γ : Fin s → Fin h → ℤ)
        (neg : Fin s → Fin s) (ω : Fin n → Fin h → ℤ)
        (b : Module.Basis (Fin h ⊕ Fin s) F E),
        (∀ a, α a ≠ 0 ∧ α (neg a) = -α a ∧
          ∑ j, α a j * γ a j = 2) →
        let H := fun x : Fin h → F => ∑ j, x j • b (Sum.inl j)
        (∀ x i j, d (H x) i j = if i = j then ∑ k, (ω i k : F)*x k else 0) →
        (∀ a i j, (d (b (Sum.inr a))) i j ≠ 0 →
          (fun k => ω i k - ω j k) = α a) →
        (∀ a, d (b (Sum.inr a)) * d (b (Sum.inr (neg a))) -
          d (b (Sum.inr (neg a))) * d (b (Sum.inr a)) =
          d (H (fun j => (γ a j : F)))) →
        ∀ a, (fun j => (α a j : F)) ≠ 0)) := by
  intro E d B
  refine ⟨d_inj h,fun D D' => Matrix.trace_mul_comm _ _,?_,root h⟩
  intro R _ _ g C C'
  have hcc : C*C' = 1 ∧ C'*C = 1 := invMap h g
  refine ⟨hcc.1,hcc.2,?_,?_⟩
  · intro D i j
    exact congrFun (congrFun (adMap h g D) i) j
  · intro D D'
    rw [tracePair _ _ _ _ hcc.2]
    unfold B d
    rw [AddMonoidHom.map_trace,Matrix.map_mul]
end C31
end

section
namespace C31
variable {F A R : Type} [Field F] [CommRing A] [HopfAlgebra F A] [CommRing R]
  [Algebra F R] {n : ℕ} {r : M n A}

theorem perpComm (h : Rep F r) (D : Lie F A) {X : M n R} (hp : perp F r X) :
    let M := (r.map D).map (algebraMap F R)
    perp F r (X*M-M*X) := by
  intro M E
  obtain ⟨G,hG⟩ := bracket h D E
  have h0 := hp G
  rw [hG,Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,sub_mul,Matrix.trace_sub] at h0
  rw [mul_sub,Matrix.trace_sub,← Matrix.mul_assoc,Matrix.trace_mul_cycle,← Matrix.mul_assoc]
  exact h0
  exact map_sub _
end C31
end

section
namespace C31
noncomputable section
variable {F A R S : Type} [Field F] [CommRing A] [HopfAlgebra F A]
  [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] {n : ℕ} {r : M n A}

theorem tangentSub {L T : A →ₗ[F] R} (hl:tangent L) (ht:tangent T) : tangent (L - T) := by
  intro a b
  simp only [LinearMap.sub_apply,hl a b,ht a b,smul_sub]
  abel

theorem tangentComp (π : R →ₐ[F] S) {L : A →ₗ[F] R} (hl : tangent L) :
    tangent (π.toLinearMap.comp L) := by
  intro a b
  simp only [LinearMap.comp_apply,hl a b,map_add,map_smul]

theorem perpMap (π : R →ₐ[F] S) {X : M n R} (hp : perp F r X) :
    perp F r (X.map π) := by
  intro D
  have hh := congrArg π (hp D)
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.map_apply,
    map_sum,map_mul,π.commutes,map_zero] using hh

theorem splitKer (h:Rep F r) (π:R →ₐ[F] S) (X:M n R) (hx:X.map π = 0) :
    ∃ L:A →ₗ[F] R, tangent L ∧ (∀ a,π (L a)=0) ∧ perp F r (X-r.map L) := by
  obtain ⟨L,⟨ht,hp⟩,_⟩ := split h X
  refine ⟨L,ht,?_,hp⟩
  have he : π.toLinearMap.comp L = 0 := by
    apply separate h (tangentComp π ht)
    intro D
    have hm : (X-r.map L).map π = X.map π - r.map (π.toLinearMap.comp L) := by
      ext i j
      exact map_sub π _ _
    have hh := perpMap π hp D
    rwa [hm,hx,zero_sub,mul_neg,Matrix.trace_neg,neg_eq_zero] at hh
  intro a
  exact LinearMap.congr_fun he a

theorem nearPoint (h:Rep F r) (L:A →ₗ[F] R) (ht:tangent L) (hz:∀ x y,L x*L y=0) :
    ∃ g:A →ₐ[F] R,(∀ a,g a = pointOne F A R a + L a) ∧ r.map g = 1+r.map L := by
  have h1 : L 1 = 0 := by
    have hh := ht 1 1
    rw [one_mul,map_one (eps F A),one_smul] at hh
    exact add_eq_left.mp hh.symm
  let e := pointOne F A R
  let g : A →ₐ[F] R :=
    { toFun := fun a => e a + L a
      map_zero' := by simp
      map_one' := by simp [h1]
      map_add' := by intros; rw [map_add,map_add]; abel
      map_mul' := by
        intro a b
        rw [map_mul,ht,Algebra.smul_def,Algebra.smul_def,add_mul,mul_add,mul_add,hz]
        simp only [e,pointOne_apply]
        ring
      commutes' := by
        intro a
        have hh : L (algebraMap F A a) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,smul_zero]
        rw [hh,add_zero,e.commutes] }
  refine ⟨g,fun a => rfl,?_⟩
  change r.map (pointOne F A R) + r.map L = _
  rw [oneMap h]

theorem tanDiff (g:A →ₐ[F] R) (D:Lie F A) :
    tangent (g.toLinearMap.comp (adj D) - (Algebra.linearMap F R).comp D.toLinearMap) := by
  apply tangentSub (tangentAdj g D)
  intro a b
  simp only [LinearMap.comp_apply, Derivation.coeFn_coe, D.leibniz]
  change algebraMap F R (eps F A a • D b + eps F A b • D a) = _
  exact (map_add (Algebra.linearMap F R) _ _).trans
    (congrArg₂ (· + ·) ((Algebra.linearMap F R).map_smul _ _)
      ((Algebra.linearMap F R).map_smul _ _))

theorem selfAdj (h:Rep F r) (g:A →ₐ[F] R) (D:Lie F A) :
    ∃ L:A →ₗ[F] R, tangent L ∧ r.map L = r.map g * (r.map D).map (algebraMap F R) *
      r.map (pointInv g) - (r.map D).map (algebraMap F R) := by
  refine ⟨_,tanDiff g D,?_⟩
  rw [← adMap h]
  rfl

theorem adjIff (h:Rep F r) (g:A →ₐ[F] R) (D:Lie F A) :
    (r.map g * (r.map D).map (algebraMap F R) = (r.map D).map (algebraMap F R)*r.map g) ↔
    ∀ a, g (adj D a)=algebraMap F R (D a) := by
  constructor
  · intro he a
    apply sub_eq_zero.mp
    refine LinearMap.congr_fun (separate h (tanDiff g D) ?_) a
    change perp F r (r.map (g.toLinearMap.comp (adj D)) - (r.map D).map (algebraMap F R))
    rw [adMap h,he,mul_assoc,(invMap h g).1,mul_one,sub_self]
    intro E
    rw [mul_zero,Matrix.trace_zero]
  · intro he
    have hm := adMap h g D
    have hh : r.map (g.toLinearMap.comp (adj D)) = (r.map D).map (algebraMap F R) := by
      ext i j
      exact he _
    rw [hh] at hm
    have hk := congrArg (· * r.map g) hm.symm
    rwa [mul_assoc _ (r.map (pointInv g)),(invMap h g).2,mul_one] at hk
end
end C31
end

section
namespace C31
noncomputable section
variable {F A R S : Type} [Field F] [CommRing A] [HopfAlgebra F A]
  [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] {n : ℕ} {r : M n A}

theorem nilKer [IsLocalRing R] [IsArtinianRing R] (π:R →ₐ[F] F) :
    IsNilpotent (RingHom.ker π) := by
  obtain ⟨k,hk⟩ := IsArtinianRing.isNilpotent_jacobson R
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.zero_eq_bot] at hk
  exact ⟨k,eq_bot_mono (pow_le_pow_left' (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π)) k) hk⟩

theorem cross (π:R →ₐ[F] F) (k:ℕ) {X Y:M n R}
    (hx:∀ i j,X i j ∈ (RingHom.ker π)^k) (hy:Y.map π = 0) :
    (X*Y).map (Ideal.Quotient.mkₐ F ((RingHom.ker π)^(k+1))) = 0 := by
  ext i j
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Matrix.mul_apply,pow_succ]
  refine Ideal.sum_mem _ fun t _ => Ideal.mul_mem_mul (hx i t) ?_
  exact RingHom.mem_ker.mpr (congrArg (fun Z : M n F => Z t j) hy)

theorem tanZero (h:Rep F r) (I:Ideal R) {L:A →ₗ[F] R} (ht:tangent L)
    (hp:perp F r ((r.map L).map (Ideal.Quotient.mkₐ F I))) :
    ∀ a, L a ∈ I := by
  intro a
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact LinearMap.congr_fun (separate h (tangentComp (Ideal.Quotient.mkₐ F I) ht) hp) a

theorem perpTwistZero (h:Rep F r) [IsLocalRing R] [IsArtinianRing R] (π:R →ₐ[F] F)
    {l:M n R} (hz:l.map π=0) {L:A→ₗ[F] R} (ht:tangent L)
    (hp:perp F r (r.map L*(1+l))) : L=0 := by
  have aux (k:ℕ) : ∀ a, L a ∈ (RingHom.ker π)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply tanZero h _ ht
      have hh := perpMap (Ideal.Quotient.mkₐ F ((RingHom.ker π)^(k+1))) hp
      rw [mul_add,mul_one,Matrix.map_add _ (map_add _),cross π k
        (X:=r.map L) (fun i j => ih _) hz,add_zero] at hh
      exact hh
  obtain ⟨k,hk⟩ := nilKer π
  ext a
  simpa only [hk,Ideal.zero_eq_bot,Ideal.mem_bot,LinearMap.zero_apply] using aux k a
end
end C31
end

section
namespace C31

variable {F A R S : Type} [Field F] [CommRing A] [HopfAlgebra F A]
  [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] {n : ℕ}

private def centIdeal (r : M n A) (T : M n F) : Ideal A :=
  Ideal.span (Set.range fun ij : Fin n × Fin n =>
    ∑ k : Fin n, (r ij.1 k * algebraMap F A (T k ij.2) -
      algebraMap F A (T ij.1 k) * r k ij.2))

private theorem centIff (r : M n A) (T : M n F) (g : A →ₐ[F] R) :
    (∀ x ∈ centIdeal r T, g x = 0) ↔
    r.map g * T.map (algebraMap F R) = T.map (algebraMap F R) * r.map g := by
  let u := fun ij : Fin n × Fin n => ∑ k : Fin n,
    (r ij.1 k * algebraMap F A (T k ij.2) - algebraMap F A (T ij.1 k) * r k ij.2)
  have he (i j : Fin n) : g (u (i,j)) =
      (r.map g * T.map (algebraMap F R)) i j - (T.map (algebraMap F R) * r.map g) i j := by
    simp only [u,map_sum,map_sub,map_mul,g.commutes,Finset.sum_sub_distrib,
      Matrix.mul_apply,Matrix.map_apply]
  change Ideal.span (Set.range u) ≤ RingHom.ker g ↔ _
  rw [Ideal.span_le]
  constructor
  · intro h
    ext i j
    exact sub_eq_zero.mp ((he i j).symm.trans (h (Set.mem_range_self (i,j))))
  · rintro hm _ ⟨⟨i,j⟩,rfl⟩
    change g (u (i,j)) = 0
    rw [he,hm,sub_self]

private theorem secMat (π : R →ₐ[F] S) (hπ : Function.Surjective π)
    (C : M n R) (T : M n F)
    (h : π.mapMatrix C * T.map (algebraMap F S) = T.map (algebraMap F S) * π.mapMatrix C) :
    ∃ Y : M n R, π.mapMatrix Y = π.mapMatrix C ∧
      Y * T.map (algebraMap F R) = T.map (algebraMap F R) * Y := by
  obtain ⟨σ,hσ⟩ := LinearMap.exists_rightInverse_of_surjective π.toLinearMap
    (LinearMap.range_eq_top.mpr hπ)
  have h1 (a : F) (x : S) :
      σ (algebraMap F S a * x) = algebraMap F R a * σ x := by
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  have h2 (x : S) (a : F) :
      σ (x * algebraMap F S a) = σ x * algebraMap F R a := by
    rw [mul_comm,h1,mul_comm]
  refine ⟨(π.mapMatrix C).map σ,?_,?_⟩
  · ext i j
    exact DFunLike.congr_fun hσ ((π.mapMatrix C) i j)
  · ext i j
    have he := congrArg σ (congrFun (congrFun h i) j)
    simpa only [Matrix.mul_apply,Matrix.map_apply,map_sum,h1,h2] using he

private theorem sqMat (π : R →ₐ[F] S)
    (hz : ∀ x y, π x = 0 → π y = 0 → x*y = 0) {X Y : M n R}
    (hx : π.mapMatrix X = 0) (hy : π.mapMatrix Y = 0) : X*Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => hz _ _ (congrFun (congrFun hx i) k)
    (congrFun (congrFun hy k) j)

private theorem sqCom (π : R →ₐ[F] S)
    (hz : ∀ x y, π x = 0 → π y = 0 → x*y = 0) {X Z T : M n R}
    (hx : π.mapMatrix X = 0) (h : Z*(1+X) = (1+X)*T) : Z-T = X*T-T*X := by
  have he := congrArg π.mapMatrix h
  rw [map_mul,map_mul,map_add,map_one,hx,add_zero,mul_one,one_mul] at he
  have h0 : π.mapMatrix (Z-T) = 0 := by rw [map_sub,he,sub_self]
  have h1 := sqMat π hz h0 hx
  rw [sub_mul,sub_eq_zero] at h1
  rw [mul_add,mul_one,add_mul,one_mul,h1] at h
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h,add_comm T])

private theorem mkSmooth [Algebra.Smooth F A] (r : M n A) (T : M n F)
    (h : ∀ {R S : Type} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
      (π : R →ₐ[F] S), Function.Surjective π →
      (∀ x y, π x = 0 → π y = 0 → x*y = 0) →
      ∀ g : A →ₐ[F] R,
        r.map (π.comp g) * T.map (algebraMap F S) = T.map (algebraMap F S) * r.map (π.comp g) →
        ∃ g' : A →ₐ[F] R, π.comp g' = π.comp g ∧
          r.map g' * T.map (algebraMap F R) = T.map (algebraMap F R) * r.map g') :
    Algebra.Smooth F (A ⧸ centIdeal r T) := by
  let J := centIdeal r T
  let q := Ideal.Quotient.mkₐ F J
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp
      (Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective F J))⟩
  intro B _ _ I hi f
  let π := Ideal.Quotient.mkₐ F I
  have hz (x y : B) (hx : π x = 0) (hy : π y = 0) : x*y = 0 := by
    have hs : x*y ∈ I*I := Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    rwa [← pow_two,hi,Ideal.mem_bot] at hs
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.comp_surjective F A I hi (f.comp q)
  obtain ⟨g',hg',ht⟩ := h π (Ideal.Quotient.mkₐ_surjective F I) hz g (by
    apply (centIff r T _).mp
    intro x hx
    change (Ideal.Quotient.mkₐ F I).comp g x = 0
    rw [hg, AlgHom.comp_apply,show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])
  refine ⟨Ideal.Quotient.liftₐ J g' ((centIff r T _).mpr ht), ?_⟩
  apply Ideal.Quotient.algHom_ext F
  rw [AlgHom.comp_assoc,Ideal.Quotient.liftₐ_comp]
  exact hg'.trans hg

variable {r : M n A}

private theorem centLift (h : Rep F r) (D : Lie F A) (π : R →ₐ[F] S)
    (hπ : Function.Surjective π) (hz : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (g : A →ₐ[F] R)
    (hmod : r.map (π.comp g) * (r.map D).map (algebraMap F S) =
      (r.map D).map (algebraMap F S) * r.map (π.comp g)) :
    ∃ g' : A →ₐ[F] R, π.comp g' = π.comp g ∧
      r.map g' * (r.map D).map (algebraMap F R) = (r.map D).map (algebraMap F R) * r.map g' := by
  let C := r.map g
  let B := r.map (pointInv g)
  let T := (r.map D).map (algebraMap F R)
  have hCB : C*B = 1 := (invMap h g).1
  have hBC : B*C = 1 := (invMap h g).2
  obtain ⟨Y,hY,hy⟩ := secMat π hπ C (r.map D) hmod
  let X := B*Y-1
  have hx : π.mapMatrix X = 0 := by
    unfold X
    rw [map_sub,map_mul,map_one,hY,← map_mul,hBC,map_one,sub_self]
  obtain ⟨L,hL,hl,hp⟩ := splitKer h π X hx
  obtain ⟨e,he,hem⟩ := nearPoint h L hL (fun x y => hz _ _ (hl x) (hl y))
  have heπ : π.comp e = pointOne F A S := by
    rw [← compOne π A]
    ext a
    rw [AlgHom.comp_apply,he,map_add,hl,add_zero]
    rfl
  refine ⟨pointMul g e,by rw [compMul,heπ,mulOne],?_⟩
  let U := r.map L
  have hu : π.mapMatrix U = 0 := by
    ext i j
    exact hl (r i j)
  have hV : B*T*C*(1+X) = (1+X)*T := by
    have heq : 1+X = B*Y := by unfold X; abel
    rw [heq,mul_assoc _ C,← mul_assoc C,hCB,one_mul,mul_assoc B T,← hy,mul_assoc]
  have hW : r.map e*T*r.map (pointInv e)*(1+U) = (1+U)*T := by
    change r.map e*T*r.map (pointInv e)*(1+r.map L) = (1+r.map L)*T
    rw [← hem,mul_assoc _ (r.map (pointInv e)),(invMap h e).2,mul_one]
  obtain ⟨V,hv,hvm⟩ := selfAdj h (pointInv g) D
  obtain ⟨W,hw,hwm⟩ := selfAdj h e D
  have hbi : r.map (pointInv (pointInv g)) = C :=
    left_inv_eq_right_inv (invMap h (pointInv g)).2 hBC
  rw [hbi] at hvm
  have ev : r.map V = X*T - T*X := hvm.trans (sqCom π hz hx hV)
  have ew : r.map W = U*T - T*U := hwm.trans (sqCom π hz hu hW)
  have hsep : V-W = 0 := by
    apply separate h
    · exact tangentSub hv hw
    · have heq : r.map (V-W) = (X-U)*T - T*(X-U) := by
        change r.map V - r.map W = _
        rw [ev,ew,sub_mul X U T,mul_sub T X U]
        abel
      rw [heq]
      exact perpComm h D hp
  have heq : B*T*C = r.map e*T*r.map (pointInv e) := by
    apply sub_left_injective (b:=T)
    exact hvm.symm.trans ((congrArg (fun k : A →ₗ[F] R => r.map k)
      (sub_eq_zero.mp hsep)).trans hwm)
  have hec : B*T*C*r.map e = r.map e*T := by
    rw [heq,mul_assoc _ (r.map (pointInv e)),(invMap h e).2,mul_one]
  rw [mulMap h]
  change C*r.map e*T = T*(C*r.map e)
  rw [mul_assoc C,← hec,← mul_assoc C,← mul_assoc C,← mul_assoc C,hCB,one_mul,mul_assoc]

theorem smooth [Algebra.Smooth F A] (h : Rep F r) (D : Lie F A) :
    let J : Ideal A := Ideal.span (Set.range fun ij : Fin n × Fin n =>
      ∑ k : Fin n, (r ij.1 k * algebraMap F A (D (r k ij.2)) -
        algebraMap F A (D (r ij.1 k)) * r k ij.2))
    Algebra.Smooth F (A ⧸ J) ∧
    ∀ (R : Type) [CommRing R] [Algebra F R] (g : A →ₐ[F] R),
      (∀ x ∈ J, g x = 0) ↔ ∀ x, g (adj D x) = algebraMap F R (D x) := by
  constructor
  · exact mkSmooth r (r.map D) (fun π hπ hz g hm => centLift h D π hπ hz g hm)
  · intro R _ _ g
    exact (centIff r (r.map D) g).trans (adjIff h g D)

end C31
end

section
namespace C31
variable {F A R : Type} [Field F] [CommRing A] [HopfAlgebra F A]
  [CommRing R] [Algebra F R] {n : ℕ} {r : M n A}

theorem unique (h : Rep F r) [IsLocalRing R] [IsArtinianRing R] (π : R →ₐ[F] F)
    (u : A →ₐ[F] R) (hu : ∀ a, π (u a) = eps F A a)
    (l l' : M n R) (hz : l.map π = 0) (hp : perp F r l) (hp' : perp F r l')
    (he : r.map u * (1+l) = 1+l') : u = pointOne F A R := by
  let I := RingHom.ker π
  let v := pointOne F A R
  let T := u.toLinearMap - v.toLinearMap
  have hT (a : A) : T a ∈ I := by
    change π (u a - algebraMap F R (eps F A a)) = 0
    rw [map_sub,hu,π.commutes]
    exact sub_self _
  have ht (a b : A) : T (a*b) = T a * T b + v a * T b + v b * T a := by
    simp only [T,LinearMap.sub_apply,AlgHom.toLinearMap_apply,map_mul]
    ring
  have hm : r.map T + r.map T * l = l' - l := by
    have h1 : r.map T = r.map u - 1 := by
      change r.map u - r.map (pointOne F A R) = _
      rw [oneMap h]
    rw [h1,sub_mul,one_mul]
    rw [mul_add,mul_one] at he
    rw [show r.map u - 1 + (r.map u * l - l) =
      r.map u + r.map u * l - 1 - l by abel,he]
    abel
  have hperp : perp F r (l'-l) := by
    intro D
    rw [mul_sub,Matrix.trace_sub,hp',hp,sub_self]
  have hall (k : ℕ) : ∀ a : A, T a ∈ I^k := by
    induction k with
    | zero => simp
    | succ k hk =>
      let q := Ideal.Quotient.mkₐ F (I^(k+1))
      let W := q.toLinearMap.comp T
      have hw : tangent W := by
        intro a b
        have h0 : q (T a*T b) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          rw [pow_succ]
          exact Ideal.mul_mem_mul (hk a) (hT b)
        change q (T (a*b)) = eps F A a • q (T b) + eps F A b • q (T a)
        rw [ht,map_add,map_add,h0,zero_add,map_mul,map_mul]
        simp only [v,pointOne_apply,q.commutes,Algebra.smul_def]
      have hr : r.map W = (l'-l).map q := by
        have hc : (r.map T * l).map q = 0 :=
          cross π k (fun i j => hk (r i j)) hz
        rw [← hm,Matrix.map_add _ (map_add q),hc,add_zero]
        rfl
      have hh : W = 0 := by
        apply separate h hw
        rw [hr]
        exact perpMap q hperp
      intro a
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact DFunLike.congr_fun hh a
  obtain ⟨k,hk⟩ := nilKer π
  ext a
  have ha := hall k a
  change I^k = ⊥ at hk
  rw [hk,Ideal.mem_bot] at ha
  exact sub_eq_zero.mp ha

end C31
end

section
namespace C31
variable {F A R : Type} [Field F] [CommRing A] [HopfAlgebra F A]
  [CommRing R] [Algebra F R] {n : ℕ} {r : M n A}

theorem commFinal (h:Rep F r) [IsLocalRing R] [IsArtinianRing R]
    (π:R →ₐ[F] F) (g:A →ₐ[F] R) (l:M n R) (hz:l.map π = 0) (hp:perp F r l)
    (D:Lie F A) :
    let C := r.map g
    let C' := r.map (pointInv g)
    let M := (r.map D).map (algebraMap F R)
    let φ := C * (1+l)
    C' * (φ * M - M * φ) =
      (M - C' * M * C) * (1+l) + (l * M - M * l) ∧
    (φ * M = M * φ ↔
      (∀ a, g (adj D a) = algebraMap F R (D a)) ∧ l * M = M * l) := by
  intro C C' M φ
  obtain ⟨h1,h2⟩ : C * C' = 1 ∧ C' * C = 1 := invMap h g
  have hid : C' * (φ * M - M * φ) = (M - C' * M * C) * (1+l) + (l * M - M * l) := by
    unfold φ
    rw [mul_sub,← mul_assoc,← mul_assoc,h2,one_mul]
    noncomm_ring
  refine ⟨hid,?_⟩
  rw [← adjIff h g D]
  constructor
  · intro he
    have hs : (C' * M * C - M) * (1+l) = l * M - M * l := by
      rw [he,sub_self,mul_zero] at hid
      rw [← neg_sub M,neg_mul]
      exact (neg_eq_of_add_eq_zero_right hid.symm)
    have hi : r.map (pointInv (pointInv g)) = C := by
      have hinv : C' * r.map (pointInv (pointInv g)) = 1 := (invMap h (pointInv g)).1
      calc
        _ = C * (C' * r.map (pointInv (pointInv g))) := by rw [← mul_assoc,h1,one_mul]
        _ = C := by rw [hinv,mul_one]
    obtain ⟨L,ht,hl⟩ := selfAdj h (pointInv g) D
    rw [hi] at hl
    have hr : r.map L * (1+l) = l * M - M * l := by rw [hl]; exact hs
    have hperp : perp F r (r.map L * (1+l)) := by
      rw [hr]
      exact perpComm h D hp
    have hz' := perpTwistZero h π hz ht hperp
    have hzero : r.map L = 0 := by rw [hz'];rfl
    have hcm : C' * M * C = M := sub_eq_zero.mp (hl.symm.trans hzero)
    have hcm' : C * M = M * C := by
      have hh := congrArg (fun Y => C * Y) hcm
      change C * (C' * M * C) = C * M at hh
      rw [← mul_assoc,← mul_assoc,h1,one_mul] at hh
      exact hh.symm
    rw [hzero,zero_mul] at hr
    exact ⟨hcm',sub_eq_zero.mp hr.symm⟩
  rintro ⟨hcm,hl⟩
  change C * M = M * C at hcm
  have hl' : (1+l)*M = M*(1+l) := by rw [add_mul,mul_add,one_mul,mul_one,hl]
  unfold φ
  rw [mul_assoc,hl',← mul_assoc,hcm,mul_assoc]
end C31
end

section
namespace C31
variable {F A : Type} [Field F] [CommRing A] [HopfAlgebra F A]
  {n : ℕ} {r : M n A}

theorem third (h : Rep F r)
    (existence : ∀ (R : Type) [CommRing R] [Algebra F R] [IsLocalRing R] [IsArtinianRing R]
      (π : R →ₐ[F] F) (X : M n R), X.map π = 1 →
      ∃ (g : A →ₐ[F] R) (l : M n R), (∀ a, π (g a) = eps F A a) ∧
        l.map π = 0 ∧ perp F r l ∧ X = r.map g * (1+l)) :
    ∀ (R : Type) [CommRing R] [Algebra F R] [IsLocalRing R]
      [IsArtinianRing R] [FiniteDimensional F R] (π : R →ₐ[F] F),
      let G₁ := {g : A →ₐ[F] R // ∀ a, π (g a) = eps F A a}
      let L₁ := {l : M n R // l.map π = 0 ∧ perp F r l}
      let φ := fun x : G₁ × L₁ => r.map x.1.val * (1+x.2.val)
      (∀ x, (φ x).map π = 1) ∧
      (∀ X : M n R, X.map π = 1 → ∃! x, φ x = X) ∧
      ∀ (x : G₁ × L₁) (D : Lie F A),
        let C := r.map x.1.val
        let C' := r.map (fun a => x.1.val (HopfAlgebra.antipode F a))
        let M := (r.map D).map (algebraMap F R)
        C' * (φ x * M - M * φ x) =
          (M-C'*M*C)*(1+x.2.val) + (x.2.val*M-M*x.2.val) ∧
        (φ x*M = M*φ x ↔
          (∀ a, x.1.val (adj D a) = algebraMap F R (D a)) ∧
          x.2.val*M = M*x.2.val) := by
  intro R _ _ _ _ _ π G₁ L₁ φ
  refine ⟨?_,?_,fun x D => commFinal h π x.1.val x.2.val x.2.property.1 x.2.property.2 D⟩
  · intro x
    have hg : (r.map x.1.val).map π = r.map (eps F A) := by
      ext i j
      exact x.1.property _
    unfold φ
    rw [Matrix.map_mul, hg, h.one, one_mul, Matrix.map_add _ (map_add π), x.2.property.1, add_zero]
    simp
  intro X hx
  obtain ⟨g,l,hg,hz,hp,he⟩ := existence R π X hx
  refine ⟨(⟨g,hg⟩,⟨l,hz,hp⟩),he.symm,?_⟩
  intro y hy
  let u := pointMul (pointInv g) y.1.val
  have hred : π.comp u = pointOne F A F := by
    have h1 : π.comp g = eps F A := AlgHom.ext hg
    have h2 : π.comp y.1.val = eps F A := AlgHom.ext y.1.property
    unfold u
    rw [compMul,compInv,h1,h2,invMul]
  have hm : r.map u * (1 + y.2.val) = 1+l := by
    have hh : r.map y.1.val * (1 + y.2.val) = r.map g * (1+l) := hy.trans he
    unfold u
    rw [mulMap h,mul_assoc,hh,← mul_assoc,(invMap h g).2,one_mul]
  have hu : u = pointOne F A R := unique h π u (fun a => DFunLike.congr_fun hred a)
    _ _ y.2.property.1 y.2.property.2 hp hm
  apply Prod.ext
  · apply Subtype.ext
    change y.1.val = g
    calc
      _ = pointMul g u := by unfold u; rw [← mulAssoc,mulInv,oneMul]
      _ = g := by rw [hu,mulOne]
  apply Subtype.ext
  change y.2.val = l
  rw [hu,oneMap h,one_mul] at hm
  exact add_left_cancel hm

end C31
end

section
namespace C31
noncomputable section
variable {F A R : Type} [Field F] [CommRing A] [HopfAlgebra F A]
  [CommRing R] [Algebra F R] {n : ℕ} {r : M n A}

theorem nearLift (h:Rep F r) [Algebra.Smooth F A] [IsLocalRing R] [IsArtinianRing R]
    (π:R →ₐ[F] F) {k:ℕ} (hk:k≠0) {L:A →ₗ[F] R} (ht:tangent L)
    (hl:∀ a,L a∈(RingHom.ker π)^k) :
    ∃ u:A →ₐ[F] R, (∀ a,π (u a)=eps F A a) ∧
      (r.map u).map (Ideal.Quotient.mkₐ F ((RingHom.ker π)^(k+1))) =
      (1+r.map L).map (Ideal.Quotient.mkₐ F ((RingHom.ker π)^(k+1))) := by
  let J := RingHom.ker π
  let I := J^(k+1)
  let q := Ideal.Quotient.mkₐ F I
  have hs : I ≤ J := Ideal.pow_le_self (Nat.succ_ne_zero _)
  have hn : IsNilpotent I := by
    obtain ⟨m,hm⟩ := nilKer π
    exact ⟨m,eq_bot_mono (pow_le_pow_left' hs m) hm⟩
  have h0 (a b:A) : q (L a) * q (L b) = 0 := by
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    unfold I
    rw [pow_succ]
    exact Ideal.mul_mem_mul (hl a) (Ideal.pow_le_self hk (hl b))
  obtain ⟨v,hv,hM⟩ := nearPoint h _ (tangentComp q ht) h0
  let u := Algebra.FormallySmooth.lift I hn v
  have hu : q.comp u = v := Algebra.FormallySmooth.comp_lift I hn v
  refine ⟨u,?_,?_⟩
  · intro a
    have he : u a - (pointOne F A R a + L a) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (_ - _) = 0
      rw [map_sub,map_add,pointOne_apply,q.commutes]
      exact sub_eq_zero.mpr ((DFunLike.congr_fun hu a).trans (hv a))
    have hp : π (u a - (pointOne F A R a + L a)) = 0 := hs he
    have hl0 : π (L a) = 0 := Ideal.pow_le_self hk (hl a)
    rw [map_sub,map_add,pointOne_apply,π.commutes,hl0,add_zero,sub_eq_zero] at hp
    exact hp
  · change r.map (q.comp u) = (1+r.map L).map q
    rw [hu,hM,Matrix.map_add _ (map_add q),Matrix.map_one q (map_zero _) (map_one _)]
    rfl

theorem reduceOne (h:Rep F r) (π:R →ₐ[F] F) {u:A →ₐ[F] R} (hu:∀ a,π (u a)=eps F A a) :
    (r.map u).map π = 1 := by
  have he : π.comp u = eps F A := AlgHom.ext hu
  change r.map (π.comp u) = _
  rw [he,h.one]

theorem splitApprox (h:Rep F r) (I:Ideal R) (X:M n R)
    (hp:perp F r (X.map (Ideal.Quotient.mkₐ F I))) :
    ∃ L:A →ₗ[F] R, tangent L ∧ (∀ a,L a∈I) ∧ perp F r (X-r.map L) := by
  obtain ⟨L,⟨ht,hl⟩,_⟩ := split h X
  refine ⟨L,ht,tanZero h I ht ?_,hl⟩
  intro D
  have hh := perpMap (Ideal.Quotient.mkₐ F I) hl D
  rwa [Matrix.map_sub _ (map_sub _),mul_sub,Matrix.trace_sub,hp,zero_sub,neg_eq_zero] at hh

theorem advance (h:Rep F r) [Algebra.Smooth F A] [IsLocalRing R] [IsArtinianRing R]
    (π:R →ₐ[F] F) {k:ℕ} (hk:k≠0) (W:M n R) (hw:W.map π=0)
    (hp:perp F r (W.map (Ideal.Quotient.mkₐ F ((RingHom.ker π)^k)))) :
    ∃ (u:A →ₐ[F] R) (Y:M n R), (∀ a,π (u a)=eps F A a) ∧ Y.map π=0 ∧
      perp F r (Y.map (Ideal.Quotient.mkₐ F ((RingHom.ker π)^(k+1)))) ∧
      1+W = r.map u*(1+Y) := by
  obtain ⟨L,ht,hl,hperp⟩ := splitApprox h _ W hp
  obtain ⟨u,hu,hm⟩ := nearLift h π hk ht hl
  let q := Ideal.Quotient.mkₐ F ((RingHom.ker π)^(k+1))
  let Y := r.map (pointInv u) * (1+W) - 1
  have he : 1+W = r.map u * (1+Y) := by
    rw [show 1+Y=r.map (pointInv u)*(1+W) by unfold Y;abel,
      ← mul_assoc,(invMap h u).1,one_mul]
  have hy : Y.map π = 0 := by
    have e := congrArg (fun Z : M n R => Z.map π) he
    simp only [Matrix.map_mul,Matrix.map_add _ (map_add π),
      Matrix.map_one _ (map_zero π) (map_one π),reduceOne h π hu,one_mul,hw,add_right_inj] at e
    exact e.symm
  refine ⟨u,Y,hu,hy,?_,he⟩
  have hc : (r.map L * Y).map q = 0 :=
    cross π k (fun i j => hl (r i j)) hy
  have e := congrArg (fun Z : M n R => Z.map q) he
  change (1+W).map q = (r.map u * (1+Y)).map q at e
  rw [Matrix.map_mul,hm,← Matrix.map_mul] at e
  rw [add_mul,one_mul,mul_add,mul_one,Matrix.map_add _ (map_add q),
    Matrix.map_add _ (map_add q) _ (r.map L+r.map L * Y),
    Matrix.map_add _ (map_add q) (1:M n R) Y,
    Matrix.map_add _ (map_add q) (r.map L) _,hc,add_zero,add_assoc,add_right_inj] at e
  have heq : Y.map q = (W-r.map L).map q := by
    rw [Matrix.map_sub _ (map_sub q) W (r.map L),e,add_sub_cancel_right]
  rw [heq]
  exact perpMap q hperp

theorem existence (h:Rep F r) [Algebra.Smooth F A] (R:Type) [CommRing R] [Algebra F R]
    [IsLocalRing R] [IsArtinianRing R] (π:R →ₐ[F] F) (X:M n R) (hx:X.map π = 1) :
    ∃ (g:A →ₐ[F] R) (l:M n R), (∀ a,π (g a)=eps F A a) ∧ l.map π = 0 ∧
      perp F r l ∧ X = r.map g*(1+l) := by
  let I := RingHom.ker π
  have aux (k:ℕ) :
      ∃ (g:A →ₐ[F] R) (W:M n R), (∀ a,π (g a)=eps F A a) ∧ W.map π=0 ∧
        perp F r (W.map (Ideal.Quotient.mkₐ F (I^(k+1)))) ∧ X=r.map g*(1+W) := by
    induction k with
    | zero =>
      let W := X-1
      have hz : W.map π = 0 := by
        rw [show W=X-1 from rfl,Matrix.map_sub _ (map_sub _),
          Matrix.map_one π (map_zero _) (map_one _),hx,sub_self]
      refine ⟨pointOne F A R,W,fun a => π.commutes _,hz,?_,?_⟩
      · have he : W.map (Ideal.Quotient.mkₐ F (I^(0+1))) = 0 := by
          ext i j
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          rw [pow_one]
          exact RingHom.mem_ker.mpr (congrArg (fun Z:M n F => Z i j) hz)
        rw [he]
        intro D
        rw [mul_zero,Matrix.trace_zero]
      · rw [oneMap h,one_mul]
        unfold W
        abel
    | succ k ih =>
      obtain ⟨g,W,hg,hw,hp,he⟩ := ih
      obtain ⟨u,Y,hu,hy,ht,ho⟩ := advance h π (Nat.succ_ne_zero k) W hw hp
      refine ⟨pointMul g u,Y,?_,hy,ht,?_⟩
      · have h1 : π.comp g = pointOne F A F := AlgHom.ext hg
        have h2 : π.comp u = pointOne F A F := AlgHom.ext hu
        have heq := compMul π g u
        rw [h1,h2,oneMul] at heq
        exact DFunLike.congr_fun heq
      · rw [he,ho,mulMap h,mul_assoc]
  obtain ⟨k,hk⟩ := nilKer π
  obtain ⟨g,W,hg,hw,hp,he⟩ := aux k
  obtain ⟨L,_,hl,hperp⟩ := splitApprox h _ W hp
  have hzero : r.map L = 0 := by
    ext i j
    have hj := hl (r i j)
    change I^k = 0 at hk
    rw [pow_succ,hk,zero_mul,Ideal.zero_eq_bot,Ideal.mem_bot] at hj
    exact hj
  rw [hzero,sub_zero] at hperp
  exact ⟨g,W,hg,hw,hperp,he⟩
end
end C31
end

theorem Conjectures.EdgePublic.HcTraceFormalSliceAndSmoothCentralizers : (by
  classical
  exact (∀ (F A : Type) [Field F] [CommRing A] [HopfAlgebra F A]
      [Algebra.Smooth F A] (n : ℕ) (r : Matrix (Fin n) (Fin n) A),
    let ε := Bialgebra.counitAlgHom F A
    letI : Algebra A F := ε.toAlgebra
    letI : IsScalarTower F A F := IsScalarTower.of_algebraMap_eq (fun x => (ε.commutes x).symm)
    let E := Derivation F A F
    let d := fun D : E => r.map D
    let B := fun D D' : E => Matrix.trace (d D * d D')
    let adj := fun (D : E) =>
      (LinearMap.mul' F A).comp
        ((TensorProduct.map (LinearMap.id : A →ₗ[F] A)
          ((LinearMap.mul' F A).comp
            (TensorProduct.map ((Algebra.linearMap F A).comp D.toLinearMap)
              (HopfAlgebra.antipode F)))).comp
          ((TensorProduct.map (LinearMap.id : A →ₗ[F] A)
            (Coalgebra.comul : A →ₗ[F] TensorProduct F A A)).comp Coalgebra.comul))
    (∀ i j, Coalgebra.comul (r i j) = ∑ k, TensorProduct.tmul F (r i k) (r k j)) →
    r.map ε = 1 →
    (∀ D : E, (∀ D', B D D' = 0) → D = 0) →
    (Function.Injective d ∧ (∀ D D', B D D' = B D' D) ∧
      (∀ (R : Type) [CommRing R] [Algebra F R] (g : A →ₐ[F] R),
        let C := r.map g
        let C' := r.map (fun a => g (HopfAlgebra.antipode F a))
        C*C' = 1 ∧ C'*C = 1 ∧
        (∀ D i j, g (adj D (r i j)) =
          (C * (d D).map (algebraMap F R) * C') i j) ∧
        ∀ D D', Matrix.trace
          ((C * (d D).map (algebraMap F R) * C') *
           (C * (d D').map (algebraMap F R) * C')) = algebraMap F R (B D D')) ∧
      (∀ (h s : ℕ) (α γ : Fin s → Fin h → ℤ)
        (neg : Fin s → Fin s) (ω : Fin n → Fin h → ℤ)
        (b : Module.Basis (Fin h ⊕ Fin s) F E),
        (∀ a, α a ≠ 0 ∧ α (neg a) = -α a ∧
          ∑ j, α a j * γ a j = 2) →
        let H := fun x : Fin h → F => ∑ j, x j • b (Sum.inl j)
        (∀ x i j, d (H x) i j = if i = j then ∑ k, (ω i k : F)*x k else 0) →
        (∀ a i j, (d (b (Sum.inr a))) i j ≠ 0 →
          (fun k => ω i k - ω j k) = α a) →
        (∀ a, d (b (Sum.inr a)) * d (b (Sum.inr (neg a))) -
          d (b (Sum.inr (neg a))) * d (b (Sum.inr a)) =
          d (H (fun j => (γ a j : F)))) →
        ∀ a, (fun j => (α a j : F)) ≠ 0)) ∧
    (∀ X : Matrix (Fin n) (Fin n) F,
      ∃! Z : {Z : Matrix (Fin n) (Fin n) F // ∀ D : E, Matrix.trace (d D * Z) = 0},
        ∃ D : E, X = d D + Z.val) ∧
    (∀ (R : Type) [CommRing R] [Algebra F R] [IsLocalRing R]
      [IsArtinianRing R] [FiniteDimensional F R] (π : R →ₐ[F] F),
      let G₁ := {g : A →ₐ[F] R // ∀ a, π (g a) = ε a}
      let L₁ := {l : Matrix (Fin n) (Fin n) R // l.map π = 0 ∧
        ∀ D : E, Matrix.trace ((d D).map (algebraMap F R) * l) = 0}
      let φ := fun x : G₁ × L₁ => r.map x.1.val * (1+x.2.val)
      (∀ x, (φ x).map π = 1) ∧
      (∀ X : Matrix (Fin n) (Fin n) R, X.map π = 1 → ∃! x, φ x = X) ∧
      ∀ (x : G₁ × L₁) (D : E),
        let C := r.map x.1.val
        let C' := r.map (fun a => x.1.val (HopfAlgebra.antipode F a))
        let M := (d D).map (algebraMap F R)
        C' * (φ x * M - M * φ x) =
          (M-C'*M*C)*(1+x.2.val) + (x.2.val*M-M*x.2.val) ∧
        (φ x*M = M*φ x ↔
          (∀ a, x.1.val (adj D a) = algebraMap F R (D a)) ∧
          x.2.val*M = M*x.2.val)) ∧
    (∀ D : E,
      let J : Ideal A := Ideal.span (Set.range fun ij : Fin n × Fin n =>
        ∑ k : Fin n, (r ij.1 k * algebraMap F A (D (r k ij.2)) -
          algebraMap F A (D (r ij.1 k)) * r k ij.2))
      Algebra.Smooth F (A ⧸ J) ∧
      ∀ (R : Type) [CommRing R] [Algebra F R] (g : A →ₐ[F] R),
        (∀ a ∈ J, g a = 0) ↔
        ∀ a, g (adj D a) = algebraMap F R (D a)))) := by
  classical
  intro F A _ _ _ _ n r
  dsimp only
  intro hcom hone hnd
  have h : C31.Rep F r := ⟨hcom,hone,hnd⟩
  exact ⟨C31.first h,C31.decomp h,C31.third h (C31.existence h),C31.smooth h⟩
