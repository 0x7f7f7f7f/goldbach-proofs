import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Ampl
open Polynomial

-- The quotient degree argument adapts allezgavin's prim220 Hopf proof.
private theorem nonsmooth {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (f w : F[X]) (hd : 0 < f.natDegree) (hw : w ^ p = f)
    (I : Ideal F[X]) (hi : I = Ideal.span {f})
    (hz : (Ideal.Quotient.mk I w) ^ p = 0) :
    ¬ Algebra.Smooth F (F[X] ⧸ I) := by
  intro hs
  let q := Ideal.Quotient.mkₐ F I
  obtain ⟨g, hg⟩ := (Algebra.FormallySmooth.iff_split_surjection q
    (Ideal.Quotient.mkₐ_surjective F I)).mp (inferInstance : Algebra.FormallySmooth F (F[X] ⧸ I))
  let z := Ideal.Quotient.mk I w
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g z)
  have he := DFunLike.congr_fun hg z
  change q.kerSquareLift (g z) = z at he
  rw [← hy] at he
  change Ideal.Quotient.mk I y = Ideal.Quotient.mk I w at he
  have hdiv : f ∣ y - w := Ideal.mem_span_singleton.mp (hi ▸ Ideal.Quotient.eq.mp he)
  have hd2 : f ^ 2 ∣ y ^ p := by
    have h : y ^ p ∈ RingHom.ker q.toRingHom ^ 2 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_pow, hy, ← map_pow, show z ^ p = 0 from hz, map_zero]
    have hk : RingHom.ker q.toRingHom = I := Ideal.Quotient.mkₐ_ker F I
    rw [hk, hi, Ideal.span_singleton_pow] at h
    exact Ideal.mem_span_singleton.mp h
  have hsub : f ^ 2 ∣ (y - w) ^ p :=
    dvd_trans (pow_dvd_pow f hp.out.two_le) (pow_dvd_pow_of_dvd hdiv p)
  rw [sub_pow_char, hw] at hsub
  have hff := dvd_sub hd2 hsub
  rw [sub_sub_cancel] at hff
  have hle := natDegree_le_of_dvd hff (show f ≠ 0 by
    intro h
    simp [h] at hd)
  rw [natDegree_pow] at hle
  omega

theorem poly : ∀ (F:Type*) [Field F] (p a:ℕ) [Fact p.Prime] [CharP F p],3≤a→p∣a→
let I:=Ideal.span ({Polynomial.X^a-1}:Set (Polynomial F))
let R:=(Polynomial F)⧸I
let z: R:=Ideal.Quotient.mk I (Polynomial.X^(a/p)-1)
z≠0∧z^p=0∧¬Algebra.Smooth F R∧
Polynomial.derivative (Polynomial.X^a-1:Polynomial F)=0∧
∀ i j:Fin a,i≠j→∃ d:Fin a→F,(∑ k,d k)=0∧d i-d j≠0 := by
  intro F _ p a hp _ ha hpa I R z
  have ha0 : 0 < a := by omega
  have hapos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha0 hpa) hp.out.pos
  have hw : (X ^ (a / p) - 1 : F[X]) ^ p = X ^ a - 1 := by
    rw [sub_pow_char, one_pow, ← pow_mul, Nat.div_mul_cancel hpa]
  have hz : z ^ p = 0 := by
    change (Ideal.Quotient.mk I (X ^ (a / p) - 1)) ^ p = 0
    rw [← map_pow, hw]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hd (n : ℕ) : (X ^ n - 1 : F[X]).natDegree = n := by
    simpa using (natDegree_X_pow_sub_C (n := n) (1 : F))
  refine ⟨?_, hz, nonsmooth p _ _ (by rw [hd]; exact ha0) hw I rfl hz, ?_, ?_⟩
  · intro he
    have hdiv : (X ^ a - 1 : F[X]) ∣ X ^ (a / p) - 1 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
    have hne : (X ^ (a / p) - 1 : F[X]) ≠ 0 := by
      simpa only [map_one] using (monic_X_pow_sub_C (1 : F) hapos.ne').ne_zero
    have hle := natDegree_le_of_dvd hdiv hne
    rw [hd, hd] at hle
    exact (Nat.div_lt_self ha0 hp.out.one_lt).not_ge hle
  · have hcast : (a : F) = 0 := (CharP.cast_eq_zero_iff F p a).mpr hpa
    simp [derivative_X_pow, hcast]
  · intro i j hij
    have hcard : ({i,j} : Finset (Fin a)).card < (univ : Finset (Fin a)).card := by
      simp [hij]
      omega
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_insert, mem_singleton, not_or] at hk
    refine ⟨fun t => (if t = i then 1 else 0) - (if t = k then 1 else 0), ?_, ?_⟩
    · simp [sum_sub_distrib]
    · simp [hij.symm, Ne.symm hk.1, Ne.symm hk.2]

end Ampl
