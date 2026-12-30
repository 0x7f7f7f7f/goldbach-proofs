import Mathlib
-- Danus, Langlands_function_fields_fact_graph, facts/5793fbcfcd32034f.md L105. Free basis of the vertical square quotient.
-- Related manuscript https://jihaoliu.org/abs/2612.0205v1/.

namespace Vert
open MvPolynomial

theorem spanning {R I : Type} [CommRing R] [Fintype I] (a : I → R)
    (J : Ideal (MvPolynomial I R)) (hJ : ∀ i : I, X i ^ 2 - C (a i) ∈ J) :
    ⊤ ≤ Submodule.span R (Set.range fun s : Finset I =>
      Ideal.Quotient.mk J (∏ i ∈ s, X i)) := by
  classical
  let q := Ideal.Quotient.mk J
  let U := Submodule.span R (Set.range fun s : Finset I => q (∏ i ∈ s, X i))
  have basis_mem (s : Finset I) : q (∏ i ∈ s, X i) ∈ U :=
    Submodule.subset_span ⟨s, rfl⟩
  have qC (r : R) : q (C r) = algebraMap R (MvPolynomial I R ⧸ J) r :=
    Ideal.Quotient.mk_algebraMap R J r
  have closed (i : I) (x : MvPolynomial I R ⧸ J) (hx : x ∈ U) : x * q (X i) ∈ U := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      change q (∏ j ∈ s, X j) * q (X i) ∈ U
      by_cases hi : i ∈ s
      · have hsq : q (X i ^ 2) = q (C (a i)) := Ideal.Quotient.eq.mpr (hJ i)
        rw [← Finset.prod_erase_mul s (fun j => (X j : MvPolynomial I R)) hi,
          map_mul, mul_assoc, ← sq, ← map_pow, hsq, qC, mul_comm, ← Algebra.smul_def]
        exact U.smul_mem (a i) (basis_mem (s.erase i))
      · rw [mul_comm, ← map_mul, ← Finset.prod_insert hi]
        exact basis_mem (insert i s)
    | zero => rw [zero_mul]; exact U.zero_mem
    | add x y _ _ ihx ihy =>
      rw [add_mul]
      exact U.add_mem ihx ihy
    | smul r x _ ih =>
      rw [smul_mul_assoc]
      exact U.smul_mem r ih
  intro x htop
  clear htop
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change q p ∈ U
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h1 : (1 : MvPolynomial I R ⧸ J) ∈ U := by simpa using basis_mem ∅
    rw [qC, ← mul_one (algebraMap R (MvPolynomial I R ⧸ J) r), ← Algebra.smul_def]
    exact U.smul_mem r h1
  | add p t hp ht =>
    rw [map_add]
    exact U.add_mem hp ht
  | mul_X p i hp =>
    rw [map_mul]
    exact closed i _ hp

end Vert

namespace Vert
open MvPolynomial
variable {R I : Type} [CommRing R]

noncomputable def reduce (w : (I →₀ ℕ) → Finset I → R) :
    MvPolynomial I R →ₗ[R] (Finset I → R) :=
  (basisMonomials I R).constr R w

theorem reduceMono (w : (I →₀ ℕ) → Finset I → R) (d : I →₀ ℕ) (c : R) :
    reduce w (monomial d c) = c • w d := by
  have hb : monomial d c = c • (basisMonomials I R) d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, reduce, Module.Basis.constr_basis]

theorem vanish (a : I → R) (w : (I →₀ ℕ) → Finset I → R)
    (h : ∀ d i, w (d + Finsupp.single i 2) = a i • w d)
    (p : MvPolynomial I R)
    (hp : p ∈ Ideal.span (Set.range fun i => (X i : MvPolynomial I R)^2 - C (a i))) :
    reduce w p = 0 := by
  have hh : ∀ q : MvPolynomial I R, reduce w (q*p) = 0 := by
    change p ∈ Submodule.span (MvPolynomial I R)
      (Set.range fun i => (X i : MvPolynomial I R)^2 - C (a i)) at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      intro q
      induction q using MvPolynomial.induction_on' with
      | monomial d c =>
        rw [mul_sub, ← monomial_add_single, mul_comm _ (C _), C_mul_monomial, map_sub,
          reduceMono, reduceMono, h, smul_smul, mul_comm c (a i), sub_self]
      | add u v hu hv => rw [add_mul, map_add, hu, hv, add_zero]
    | zero => intro q; rw [mul_zero, map_zero]
    | add u v _ _ hu hv => intro q; rw [mul_add, map_add, hu, hv, add_zero]
    | smul c x _ hx => intro q; rw [smul_eq_mul, ← mul_assoc]; exact hx (q*c)
  simpa only [one_mul] using hh 1

end Vert


namespace Vert
open MvPolynomial
open scoped Classical
variable {R I : Type} [CommRing R] [Fintype I]

noncomputable def wt (a : I → R) (d : I →₀ ℕ) : Finset I → R :=
  fun s => if (Finset.univ.filter fun i => d i % 2 = 1) = s then ∏ i, a i ^ (d i / 2) else 0

theorem wtstep (a : I → R) (d : I →₀ ℕ) (i : I) :
    wt a (d + Finsupp.single i 2) = a i • wt a d := by
  have hf : (Finset.univ.filter fun j => (d + Finsupp.single i 2 : I →₀ ℕ) j % 2 = 1) =
      (Finset.univ.filter fun j => d j % 2 = 1) := by
    ext j
    by_cases h : i = j
    · subst j
      rw [Finset.mem_filter,Finset.mem_filter,Finsupp.add_apply,Finsupp.single_eq_same]
      simp only [Finset.mem_univ,true_and]
      omega
    · simp [Finsupp.single_apply,h]
  have hp (j : I) : a j ^ ((d + Finsupp.single i 2 : I →₀ ℕ) j / 2) =
      (if i = j then a i else 1) * a j ^ (d j / 2) := by
    by_cases h : i = j
    · subst j
      rw [Finsupp.add_apply,Finsupp.single_eq_same,show (d i+2)/2 = d i/2+1 by omega,pow_succ']
      simp
    · simp [h]
  funext s
  rw [Pi.smul_apply,smul_eq_mul,wt,wt,hf]
  split
  · simp only [hp,Finset.prod_mul_distrib]
    simp
  · rw [mul_zero]

theorem wtval (a : I → R) (s : Finset I) :
    wt a (∑ i ∈ s, Finsupp.single i 1) = Pi.single s 1 := by
  have hv (j : I) : (∑ i ∈ s, Finsupp.single i (1 : ℕ)) j = if j ∈ s then 1 else 0 := by
    simp [Finsupp.single_apply]
  have hf : (Finset.univ.filter fun j => (∑ i ∈ s, Finsupp.single i (1 : ℕ)) j % 2 = 1) = s := by
    ext j
    by_cases hj : j ∈ s <;> simp [hv,hj]
  have he (j : I) : (∑ i ∈ s, Finsupp.single i (1 : ℕ)) j / 2 = 0 := by
    rw [hv]
    split <;> decide
  funext t
  rw [wt,hf]
  by_cases h : t = s
  · subst t
    simp only [he, pow_zero, Finset.prod_const_one]
    simp
  · simp [Ne.symm h]

end Vert


open scoped Classical
namespace Vert
open MvPolynomial

theorem assemble {R I : Type} [CommRing R] [Fintype I]
    (J : Ideal (MvPolynomial I R))
    (w : (I →₀ ℕ) → Finset I → R)
    (L : MvPolynomial I R →ₗ[R] (Finset I → R))
    (hm : ∀ d c, L (monomial d c) = c • w d)
    (hv : ∀ s : Finset I, w (∑ i ∈ s, Finsupp.single i 1) = Pi.single s 1)
    (hz : ∀ p ∈ J, L p = 0)
    (hs : ⊤ ≤ Submodule.span R (Set.range fun s : Finset I =>
      Ideal.Quotient.mk J (∏ i ∈ s, X i))) :
    ∃ B : Module.Basis (Finset I) R (MvPolynomial I R ⧸ J),
        ∀ s, B s = Ideal.Quotient.mk J (∏ i ∈ s, X i) := by
  let v (s : Finset I) : MvPolynomial I R := ∏ i ∈ s, X i
  have delta (s : Finset I) : L (v s) = Pi.single s 1 := by
    have h : v s = monomial (∑ i ∈ s, Finsupp.single i 1) 1 := by
      rw [monomial_sum_one]
      rfl
    rw [h, hm, hv, one_smul]
  have hi : LinearIndependent R (fun s : Finset I => Ideal.Quotient.mk J (v s)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have h : ∑ t, c t • v t ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ R J (∑ t, c t • v t) = 0
      rw [map_sum]
      simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk]
      exact hc
    have h0 := hz _ h
    rw [map_sum] at h0
    have hh := congrFun h0 s
    simpa only [map_smul, delta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Pi.zero_apply] using hh
  exact ⟨Module.Basis.mk hi hs, fun s => Module.Basis.mk_apply hi hs s⟩
end Vert


theorem Conjectures.LanglandsBridges.DanusVerticalSquarefreeBasis : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] (a : I → R),
      let J := Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial I R)^2 -
        MvPolynomial.C (a i))
      let q := Ideal.Quotient.mk J
      ∃ B : Module.Basis (Finset I) R (MvPolynomial I R ⧸ J),
        ∀ s, B s = q (∏ i ∈ s, MvPolynomial.X i)) := by
  classical
  intro R I _ _ a J q
  exact Vert.assemble J (Vert.wt a) (Vert.reduce (Vert.wt a))
    (Vert.reduceMono _) (Vert.wtval a) (Vert.vanish a _ (Vert.wtstep a))
    (Vert.spanning a J (fun i => Ideal.subset_span ⟨i, rfl⟩))
