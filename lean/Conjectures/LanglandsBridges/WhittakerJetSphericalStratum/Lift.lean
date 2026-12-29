import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Origin
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Lift to the local ring of the integral polynomial algebra at the given point. -/
noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {k : Type} [Field k]

lemma origin (law : D.Jacobi) (l : D.H → ℤ) (hl : ∀ i, 0 ≤ D.deg l (D.e i))
    (f : D.J → k) (hf : ∀ j, f j ≠ 0 ↔ D.ht (D.root j) = 1)
    (z : D.I → k) (hz : ∀ i, ¬0 < D.deg l (D.a i) → z i = 0)
    (h : ∀ i, 0 < D.deg l (D.a i) →
      Matrix.vecMul f (D.word z (List.finRange D.n)) (.inr (false,i)) = 0) : z = 0 := by
  let A := MvPolynomial k ℤ
  let ev : A →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) id
  let P := RingHom.ker ev
  let : P.IsPrime := RingHom.ker_isPrime ev
  let R := Localization.AtPrime P
  let : CharZero R := by
    constructor
    intro m n he
    have he' : (m : A) = n :=
      IsLocalization.injective R P.primeCompl_le_nonZeroDivisors (by simpa using he)
    have hc := congrArg (MvPolynomial.eval (0 : k → ℤ)) he'
    simpa using hc
  have hunit : ∀ y : P.primeCompl, IsUnit (ev y.val) :=
    fun y => isUnit_iff_ne_zero.mpr (show ev y.val ≠ 0 from y.prop)
  let φ : R →+* k := IsLocalization.lift hunit
  have hinv : HasInverses φ := by
    intro w hw
    obtain ⟨⟨x,y⟩,rfl⟩ := IsLocalization.mk'_surjective P.primeCompl w
    apply isUnit_iff_exists_inv.mp
    apply (IsLocalization.AtPrime.isUnit_mk'_iff R P x y).mpr
    change ev x ≠ 0
    intro he
    apply hw
    change IsLocalization.lift hunit (IsLocalization.mk' R x y) = 0
    rw [IsLocalization.lift_mk',he,zero_mul]
  let F := fun i => algebraMap A R (MvPolynomial.X (z i))
  have hev : ∀ i, φ (F i) = z i := by
    intro i
    dsimp only [φ,F]
    rw [IsLocalization.lift_eq]
    exact MvPolynomial.eval₂_X _ _ _
  apply D.origin_of_split l hl f hf z hz h φ
  simpa only [hev,word] using D.split_list φ law hinv F (List.finRange D.n)

end WJS.Data
