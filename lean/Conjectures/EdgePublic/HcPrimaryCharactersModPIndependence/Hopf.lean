import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Pim

private theorem pre {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (ε : R →ₐ[F] F) (n : ℕ) (hn : ∀ x, ε x = 0 → x ^ n = 0) :
    IsPreconnected (Set.univ : Set (PrimeSpectrum R)) := by
  have h (P : PrimeSpectrum R) (x : R) : x ∈ P.asIdeal ↔ ε x = 0 := by
    have back (y : R) (hy : ε y = 0) : y ∈ P.asIdeal :=
      P.isPrime.mem_of_pow_mem n (by rw [hn y hy]; exact P.asIdeal.zero_mem)
    refine ⟨fun hx => ?_, back x⟩
    by_contra he
    have ht := back (x - algebraMap F R (ε x)) (by simp)
    have ha := P.asIdeal.sub_mem hx ht
    rw [sub_sub_cancel] at ha
    exact P.isPrime.ne_top (P.asIdeal.eq_top_of_isUnit_mem ha
      ((isUnit_iff_ne_zero.mpr he).map (algebraMap F R)))
  apply Set.Subsingleton.isPreconnected
  intro P _ Q _
  exact PrimeSpectrum.ext (Ideal.ext fun x => (h P x).trans (h Q x).symm)

open Polynomial in
theorem localPoly : ∀ (F:Type) [Field F] (p v:ℕ) [Fact p.Prime] [CharP F p], 0<v →
 let n:=p^v
 let I:=Ideal.span ({Polynomial.X^n-1}:Set (Polynomial F))
 let R:=(Polynomial F)⧸I
 let z:R:=Ideal.Quotient.mk I Polynomial.X
 Module.Finite F R ∧ z^n=1 ∧ z≠1 ∧ (z-1)^n=0 ∧
 IsPreconnected (Set.univ:Set (PrimeSpectrum R)) ∧
 (∀ (K:Type) [Field K] [Algebra F K] (x:R →ₐ[F] K),x z=1) ∧
 ∃ ε:R →ₐ[F] F, ε z=1 ∧
 ∀ (B:Type) [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
 [Algebra.Smooth F B] (φ:B →ₐ[F] R),
 (∀ b,ε (φ b)=Bialgebra.counitAlgHom F B b) →
 ∀ e:B,e*e=e → Bialgebra.counitAlgHom F B e=1 →
 φ e=1 ∧ ∃ h:(B⧸Ideal.span ({1-e}:Set B)) →ₐ[F] R,
 ∀ b,h (Ideal.Quotient.mk _ b)=φ b := by
  intro F _ p v hp _ hv n I R z
  have hn : 1 < n := Nat.one_lt_pow hv.ne' hp.out.one_lt
  have hn0 : n ≠ 0 := by omega
  have hf : (X ^ n - 1 : F[X]) ≠ 0 := by
    simpa only [map_one] using (monic_X_pow_sub_C (1 : F) hn0).ne_zero
  have hz : z ^ n = 1 := by
    apply sub_eq_zero.mp
    change (Ideal.Quotient.mk I X) ^ n - 1 = 0
    rw [← map_pow, ← map_one (Ideal.Quotient.mk I), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hnil : (z - 1) ^ n = 0 := by
    have h : (X - 1 : F[X]) ^ n = X ^ n - 1 := by
      rw [sub_pow_char_pow X 1 v (p := p), one_pow]
    have hm := congrArg (Ideal.Quotient.mk I) h
    rw [map_pow, map_sub, map_one, map_sub, map_pow, map_one] at hm
    change (z - 1) ^ n = z ^ n - 1 at hm
    rw [hm, hz, sub_self]
  have heval (x : F[X]) (hx : x ∈ I) : aeval (1 : F) x = 0 := by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    simp
  let ε : R →ₐ[F] F := Ideal.Quotient.liftₐ I (aeval (1 : F)) heval
  have hker (x : R) (hx : ε x = 0) : x ^ n = 0 := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change aeval (1 : F) f = 0 at hx
    have hr : f.IsRoot 1 := by
      change eval₂ (RingHom.id F) 1 f = 0 at hx
      rwa [eval₂_id] at hx
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr hr
    rw [map_one, map_mul, map_sub, map_one, mul_pow, hnil, zero_mul]
  refine ⟨(AdjoinRoot.powerBasis hf).finite, hz, ?_, hnil, pre ε n hker, ?_,
    ε, ?_, ?_⟩
  · intro he
    have hdiv : (X ^ n - 1 : F[X]) ∣ X - 1 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
        (show Ideal.Quotient.mk I X = Ideal.Quotient.mk I 1 by rw [map_one]; exact he))
    have hle := natDegree_le_of_dvd hdiv (by simpa using (X_sub_C_ne_zero (1 : F)))
    have hd : (X ^ n - 1 : F[X]).natDegree = n := by
      simpa using (natDegree_X_pow_sub_C (n := n) (1 : F))
    have hd' : (X - 1 : F[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : F)
    rw [hd, hd'] at hle
    exact hn.not_ge hle
  · intro K _ _ x
    have h := (show IsNilpotent (z - 1) from ⟨n, hnil⟩).map x
    simpa only [map_sub, map_one, sub_eq_zero] using h.eq_zero
  · change aeval (1 : F) X = 1
    exact aeval_X _
  · intro B _ _ _ _ φ hφ e he hc
    have hi : IsIdempotentElem (1 - φ e) := ((show IsIdempotentElem e from he).map φ).one_sub
    have ht := hker (1 - φ e) (by rw [map_sub, map_one, hφ, hc, sub_self])
    rw [hi.pow_eq hn0] at ht
    have he' := (sub_eq_zero.mp ht).symm
    have hl (x : B) (hx : x ∈ Ideal.span ({1 - e} : Set B)) : φ x = 0 := by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, map_sub, map_one, he', sub_self, zero_mul]
    exact ⟨he', Ideal.Quotient.liftₐ _ φ hl, fun _ => rfl⟩

end Pim
