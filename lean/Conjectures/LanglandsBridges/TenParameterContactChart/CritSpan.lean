import Conjectures.LanglandsBridges.TenParameterContactChart.CritReduce

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Crit

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T] {m : ℕ}

-- Lift the reduction to independent pairs by freeing one index at a time.
private theorem product_reduce (W : Submodule S T) (r s : S) (q : Fin m → Fin 10 → S)
    (x y : Fin m → T) (h5 : IsUnit (5 : S)) (hr : IsUnit r) (hs : IsUnit s)
    (hx : ∀ i, Dx (algebraMap S T r) (fun j => algebraMap S T (q i j)) (x i) (y i) = 0)
    (hy : ∀ i, poly (algebraMap S T r) (algebraMap S T s)
      (fun j => algebraMap S T (q i j)) (x i) (y i) = 0)
    (hb : ∀ d : Fin m → Fin 4 × Fin 3, (∏ i, x i ^ (d i).1.val * y i ^ (d i).2.val) ∈ W)
    (u v : Fin m → ℕ) : (∏ i, x i ^ u i * y i ^ v i) ∈ W := by
  suffices H : ∀ (t : Finset (Fin m)) (u v : Fin m → ℕ), (∀ i ∉ t, u i < 4 ∧ v i < 3) →
      (∏ i, x i ^ u i * y i ^ v i) ∈ W from H Finset.univ u v (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro u v h
    exact hb (fun i => (⟨u i,(h i (Finset.notMem_empty _)).1⟩,
      ⟨v i,(h i (Finset.notMem_empty _)).2⟩))
  | @insert k t hk ih =>
    intro u v h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    apply pair_reduce W r s (q k) (x k) (y k) _ h5 hr hs (hx k) (hy k)
    intro a b ha hb
    have he : ∀ i ∉ t, Function.update u k a i < 4 ∧ Function.update v k b i < 3 := by
      intro i hi
      by_cases e : i = k
      · simp [e,ha,hb]
      rw [Function.update_of_ne e,Function.update_of_ne e]
      exact h i (by simp [e,hi])
    have hh := ih _ _ he
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),Function.update_self,
      Function.update_self] at hh
    convert hh using 2
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
      Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem quotient_span (r s : S) (q : Fin m → Fin 10 → S) (h5 : IsUnit (5 : S))
    (hr : IsUnit r) (hs : IsUnit s) (K : Ideal (Ring m S))
    (hp : ∀ i, family r s q i ∈ K)
    (hx : ∀ i, pderiv (Sum.inl i) (family r s q i) ∈ K) :
    Submodule.span S (Set.range (fun d : Fin m → Fin 4 × Fin 3 =>
      Ideal.Quotient.mk K (∏ i, (X (Sum.inl i)) ^ (d i).1.val *
        (X (Sum.inr i)) ^ (d i).2.val))) = ⊤ := by
  let x := fun i => Ideal.Quotient.mk K (X (Sum.inl i))
  let y := fun i => Ideal.Quotient.mk K (X (Sum.inr i))
  have hdx (i : Fin m) :
      Dx (algebraMap S (Ring m S ⧸ K) r) (fun j => algebraMap S _ (q i j)) (x i) (y i) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hx i)
    rw [family_dx,map_Dx] at h
    exact h
  have hpoly (i : Fin m) :
      poly (algebraMap S (Ring m S ⧸ K) r) (algebraMap S _ s)
        (fun j => algebraMap S _ (q i j)) (x i) (y i) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hp i)
    rw [family,map_poly] at h
    exact h
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on' with
  | add p q hi hj =>
    rw [map_add]
    exact Submodule.add_mem _ hi hj
  | monomial n c =>
    rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_sum_type,
      ← Finset.prod_mul_distrib,map_mul]
    simp only [map_prod,map_mul,map_pow]
    rw [show Ideal.Quotient.mk K (C c) = algebraMap S (Ring m S ⧸ K) c from rfl,
      ← Algebra.smul_def]
    apply Submodule.smul_mem
    apply product_reduce _ r s q x y h5 hr hs hdx hpoly
    intro d
    apply Submodule.subset_span
    refine ⟨d,?_⟩
    rfl

end TC.Crit
