import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.ClassOne

noncomputable section
open NumberField Polynomial
namespace Qrt2

def evenVec (v : Triple) : Prop := Even v.1

theorem hit_zero : Hit 0 :=
  ⟨(0,1,0,0),(0,-1,0,0),by unfold good;decide,by unfold good;decide,by decide⟩

namespace Field

def present : AdjoinRoot f →+* O :=
  AdjoinRoot.lift (algebraMap ℤ O) root (by rw [←aeval_def]; simp [f,root_fourth,map_ofNat])

lemma present_inj : Function.Injective present := by
  apply (injective_iff_map_eq_zero present).mpr
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [present,AdjoinRoot.lift_mk,← aeval_def,AdjoinRoot.mk_eq_zero]
  intro hp
  rw [← minZ]
  apply minpoly.isIntegrallyClosed_dvd gen_int
  let i := IsScalarTower.toAlgHom ℤ O K
  change aeval (i root) p = 0
  rw [aeval_algHom,AlgHom.comp_apply,hp,map_zero]

def put (a b c d : ℤ) : AdjoinRoot f :=
  AdjoinRoot.mk f (C a + C b * X + C c * X^2 + C d * X^3)

lemma present_apply (a b c d : ℤ) : present (put a b c d) = ofTriple (a,b,c,d) := by
  rw [put,present,AdjoinRoot.lift_mk,← aeval_def]
  simp [ofTriple_def]

lemma present_onto : Function.Surjective present := by
  intro x
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := ofTriple_onto x
  exact ⟨_,present_apply a b c d⟩

def identify : AdjoinRoot f ≃+* O :=
  RingEquiv.ofBijective present ⟨present_inj,present_onto⟩

lemma prime_of_good {x : Triple} (hx : good x) : Prime (ofTriple x) := by
  have hi : Irreducible (Ideal.absNorm (Ideal.span {ofTriple x})) := by
    rw [Ideal.absNorm_span_singleton,norm_eq]
    exact (Nat.irreducible_iff_nat_prime _).mpr hx
  have hn : ofTriple x ≠ 0 := by
    intro he
    rw [he,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.absNorm_bot] at hi
    exact hi.ne_zero rfl
  exact (Ideal.span_singleton_prime hn).mp (Ideal.isPrime_of_irreducible_absNorm hi)

lemma quotient_hit {a b c d : ℤ} (h : Hit (a,b,c,d)) :
    ∃ p q : AdjoinRoot f, Prime p ∧ Prime q ∧ p + q = put a b c d := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  refine ⟨identify.symm (ofTriple x),identify.symm (ofTriple y),
    (MulEquiv.prime_iff identify.symm).mpr (prime_of_good hx),
    (MulEquiv.prime_iff identify.symm).mpr (prime_of_good hy),?_⟩
  rw [←map_add,←map_add,hxy]
  exact identify.symm_apply_eq.mpr (present_apply a b c d).symm

end Field
end Qrt2
end
