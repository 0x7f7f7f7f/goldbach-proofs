import Mathlib.RingTheory.KrullDimension.Field
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Polynomial

noncomputable section
open scoped Classical
open MvPolynomial
namespace WJS
variable {U V k : Type} [Field k]

def ClosedSet (S : Set (U → k)) := zeroLocus k (vanishingIdeal k S) = S

def dimension (S : Set (U → k)) := ringKrullDim (MvPolynomial U k ⧸ vanishingIdeal k S)

lemma Poly.vanish {f : (U → k) → k} (hf : Poly f) {S : Set (U → k)}
    (h : ∀ x ∈ S, f x = 0) {z : U → k} (hz : z ∈ zeroLocus k (vanishingIdeal k S)) :
    f z = 0 := by
  obtain ⟨p,hp⟩ := hf
  rw [← hp]
  exact hz p (show p ∈ vanishingIdeal k S from fun x hx => (hp x).trans (h x hx))

lemma Regular.closed {f : (U → k) → V → k} (hf : Regular f) {S : Set (U → k)}
    {T : Set (V → k)} (hT : ClosedSet T) (h : ∀ x ∈ S, f x ∈ T)
    {z : U → k} (hz : z ∈ zeroLocus k (vanishingIdeal k S)) : f z ∈ T := by
  rw [← show zeroLocus k (vanishingIdeal k T) = T from hT]
  intro p hp
  exact ((poly_eval p).comp hf).vanish (fun x hx => hp _ (h x hx)) hz

lemma dim_retract {S : Set (U → k)} {T : Set (V → k)}
    {f : (U → k) → V → k} {g : (V → k) → U → k}
    (hf : Regular f) (hg : Regular g) (he : ∀ x ∈ S, f x ∈ T)
    (hl : ∀ x ∈ S, g (f x) = x) : dimension S ≤ dimension T := by
  unfold Regular Poly at hf hg
  choose P hP using hf
  choose Q hQ using hg
  let I := vanishingIdeal k S
  let J := vanishingIdeal k T
  let φ := (Ideal.Quotient.mk I).comp (aeval (R := k) P).toRingHom
  have hφ : J ≤ RingHom.ker φ := by
    intro p hp
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk I (aeval P p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    intro x hx
    change eval x (aeval P p) = 0
    rw [eval_subst]
    simp only [hP]
    exact hp _ (he x hx)
  let F := Ideal.Quotient.lift J φ hφ
  apply ringKrullDim_le_of_surjective F
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Ideal.Quotient.mk J (aeval Q p),?_⟩
  change Ideal.Quotient.mk I (aeval P (aeval Q p)) = Ideal.Quotient.mk I p
  rw [Ideal.Quotient.eq]
  intro x hx
  change eval x (aeval P (aeval Q p) - p) = 0
  rw [map_sub,eval_subst,eval_subst]
  simp only [hP,hQ,hl x hx,sub_self]

lemma dim_space (U k : Type) [Field k] [Infinite k] [Fintype U] :
    dimension (Set.univ : Set (U → k)) = (↑(Fintype.card U : ENat) : WithBot ENat) := by
  have he : vanishingIdeal k (Set.univ : Set (U → k)) = ⊥ := by
    apply le_bot_iff.mp
    intro p hp
    apply Ideal.mem_bot.mpr
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hp x (Set.mem_univ _)
  rw [dimension,he,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)]
  simp [Nat.card_eq_fintype_card,ringKrullDim_eq_zero_of_field]

end WJS
