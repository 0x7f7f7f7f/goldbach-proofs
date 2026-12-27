import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.PureRing

/-! Integral closure in the first pure field. The discriminant confines
the possible failure of the power basis to one prime. At that prime
the Eisenstein polynomial removes arbitrarily deep denominators. -/

noncomputable section
open Polynomial NumberField Module
open scoped Classical
namespace Qrt2.Field

lemma pb_gen : pb.gen = t := rfl
lemma minQ : minpoly ℚ pb.gen = fq := by
  refine (AdjoinRoot.minpoly_powerBasis_gen fq_monic.ne_zero).trans ?_
  rw [fq_monic.leadingCoeff,inv_one,map_one,mul_one]

lemma gen_int : IsIntegral ℤ pb.gen := root.property

lemma minZ : minpoly ℤ pb.gen = f := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ gen_int).symm.trans minQ

lemma gen_norm : Algebra.norm ℚ pb.gen = -2 := by
  refine (Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb).trans ?_
  erw [minQ,
    show pb.dim = 4 by rw [← pb.finrank,rank],
    fq_eq]
  norm_num [coeff_X_pow,coeff_C]

lemma discr_Q : Algebra.discr ℚ pb.basis = -256 * 2^3 := by
  refine (Algebra.discr_powerBasis_eq_norm ℚ pb).trans ?_
  erw [rank,minQ]
  have hd : aeval pb.gen fq.derivative = algebraMap ℚ K 4 * pb.gen ^ 3 := by
    have hdq : fq.derivative = C (4 : ℚ)*X^3 := by
      rw [fq_eq,derivative_sub,derivative_X_pow,derivative_C,sub_zero]
      norm_num
    rw [hdq,map_mul,map_pow,aeval_X,aeval_C]
  erw [hd,map_mul,map_pow,gen_norm,Algebra.norm_algebraMap,rank]
  norm_num

lemma entire (x : O) : algebraMap O K x ∈ Algebra.adjoin ℤ ({pb.gen} : Set K) := by
  have hx := RingOfIntegers.isIntegral_coe x
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ gen_int hx
  erw [discr_Q] at h
  apply mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (n:=11) d_prime gen_int hx _ (by rw [minZ];exact f_eisen)
  have e : ((2:ℤ)^11) • algebraMap O K x = -((-256 * 2^3 : ℚ) • algebraMap O K x) := by
    rw [Algebra.smul_def,Algebra.smul_def]
    norm_num
  rw [e]
  exact Subalgebra.neg_mem _ h

lemma ofTriple_onto : Function.Surjective ofTriple := by
  intro x
  have he : ∃ v : Triple, algebraMap O K (ofTriple v) = algebraMap O K x := by
    refine Algebra.adjoin_induction (p:=fun y _ => ∃ v : Triple, algebraMap O K (ofTriple v) = y)
      ?_ ?_ ?_ ?_ (entire x)
    · rintro y (rfl : y = pb.gen)
      exact ⟨(0,1,0,0),by simp [ofTriple_def,show algebraMap O K root = t from rfl,t]⟩
    · intro r
      exact ⟨(r,0,0,0),by simp [ofTriple_def]⟩
    · rintro y z _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
      exact ⟨v+w,by rw [map_add,map_add]⟩
    · rintro y z _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
      exact ⟨prod v w,by rw [ofTriple_mul,map_mul]⟩
  obtain ⟨v,hv⟩ := he
  exact ⟨v,FaithfulSMul.algebraMap_injective O K hv⟩

def coords : Triple ≃+ O := AddEquiv.ofBijective ofTriple ⟨ofTriple_inj, ofTriple_onto⟩

end Qrt2.Field
end
