import Mathlib
open Finset

private theorem avoidDual {k V I : Type} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [Finite I] (L : I → Module.Dual k V) (h : ∀ i, L i ≠ 0) :
    ∃ x, ∀ i, L i x ≠ 0 := by
  classical
  letI := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ x, ∀ i ∈ s, L i x ≠ 0 by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ : ∃ y, L i y ≠ 0 := by
      by_contra! he
      exact h i (LinearMap.ext he)
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert i s).image fun j => -L j x / L j y)
    refine ⟨x + t • y,?_⟩
    intro j hj
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hz : L j y = 0
    · have hji : j ≠ i := by rintro rfl; contradiction
      rw [hz,mul_zero,add_zero]
      exact hx j ((mem_insert.mp hj).resolve_left hji)
    intro he
    apply ht
    exact mem_image.mpr ⟨j,hj,((eq_div_iff hz).mpr (eq_neg_of_add_eq_zero_right he)).symm⟩


namespace SesameJoint
open scoped Classical
open MvPolynomial
variable {n : ℕ}
def spec (x : Fin n → ℂ) := univ.val.map x
lemma newton (x y : Fin n → ℂ) (h : ∀ r, 1 ≤ r → r ≤ n → (∑ i, x i ^ r) = ∑ i, y i ^ r) :
    ∀ r, r ≤ n → (spec x).esymm r = (spec y).esymm r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro le
    by_cases z : r = 0
    · simp [z]
    have f (v : Fin n → ℂ) := congrArg (aeval v) (mul_esymm_eq_sum (Fin n) ℂ r)
    simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,
      aeval_esymm_eq_multiset_esymm,psum,aeval_X] at f
    apply mul_left_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast z)
    unfold spec
    rw [f x,f y]
    congr 1
    apply sum_congr rfl
    intro a ha
    obtain ⟨s,t⟩ := mem_filter.mp ha
    have e := mem_antidiagonal.mp s
    rw [h a.2 (by omega) (by omega)]
    rw [show (univ.val.map x).esymm a.1 = _ from ih a.1 t (by omega)]
    rfl

lemma roots (x : Fin n → ℂ) :
    (Matrix.diagonal x).charpoly.roots = spec x := by
  rw [Matrix.charpoly_diagonal,Finset.prod_eq_multiset_prod]
  simpa only [spec,Multiset.map_map,Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C (univ.val.map x)

lemma coeff (x y : Fin n → ℂ)
    (h : ∀ r, 1 ≤ r → r ≤ n → (∑ i, x i ^ r) = ∑ i, y i ^ r) :
    (Matrix.diagonal x).charpoly = (Matrix.diagonal y).charpoly := by
  ext j
  have d (v : Fin n → ℂ) : (Matrix.diagonal v).charpoly.natDegree = n := by simp
  by_cases jn : j ≤ n
  · have c (v : Fin n → ℂ) := Polynomial.coeff_eq_esymm_roots_of_splits
      (IsAlgClosed.splits (Matrix.diagonal v).charpoly) (k:=j) (by rw [d]; exact jn)
    rw [c x,c y,d,d,roots,roots,newton x y h _ (by omega),
      (Matrix.charpoly_monic _).leadingCoeff,(Matrix.charpoly_monic _).leadingCoeff]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [d]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [d]; omega)]

lemma perm (x y : Fin n → ℂ) (h : spec x = spec y) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, x j = y (e j) := by
  have eq (z : ℂ) : Fintype.card {j // x j = z} = Fintype.card {j // y j = z} := by
    have u := congrArg (Multiset.count z) h
    simp only [spec,Multiset.count_map] at u
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [Finset.card,Finset.filter_val,eq_comm] using u
  let e := fun z => Fintype.equivOfCardEq (eq z)
  exact ⟨Equiv.ofFiberEquiv e,fun j => (Equiv.ofFiberEquiv_map e j).symm⟩

variable {I : Type} [Fintype I]
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def combine (A : I → Mat n) (c : I → ℂ) := ∑ i, c i • A i
def eigen (x : Fin n → I → ℂ) (c : I → ℂ) := fun j => ∑ i, c i * x j i

lemma sep (x y : Fin n → I → ℂ) :
    ∃ c, ∀ j k, eigen x c j = eigen y c k → x j = y k := by
  let J := {p : Fin n × Fin n // x p.1 ≠ y p.2}
  let L : J → Module.Dual ℂ (I → ℂ) := fun p =>
    ∑ i, (x p.val.1 i - y p.val.2 i) • LinearMap.proj i
  have g (p : J) (c : I → ℂ) : L p c = eigen x c p.val.1 - eigen y c p.val.2 := by
    simp [L,eigen,LinearMap.sum_apply,mul_sub,sum_sub_distrib,mul_comm]
  have h (p : J) : L p ≠ 0 := by
    intro he
    apply p.property
    funext i
    have u := g p (Pi.single i 1)
    simpa [he,eigen,Pi.single_apply,ite_mul,Finset.sum_ite_eq'] using (sub_eq_zero.mp
      (show eigen x (Pi.single i 1) p.val.1 - eigen y (Pi.single i 1) p.val.2 = 0 by rw [←u,he];rfl))
  obtain ⟨c,hc⟩ := avoidDual L h
  refine ⟨c,fun j k e => ?_⟩
  by_contra hne
  exact hc ⟨(j,k),hne⟩ ((g _ _).trans (sub_eq_zero.mpr e))

lemma eqdiag {A : I → Mat n} {x : Fin n → I → ℂ} {P : (Mat n)ˣ}
    (h : ∀ i, P.val * A i * (P⁻¹).val = Matrix.diagonal (fun j => x j i)) (c : I → ℂ) :
    P.val * combine A c * (P⁻¹).val = Matrix.diagonal (eigen x c) := by
  simp only [combine,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,h]
  ext a b
  by_cases e : a = b
  · subst b; simp [Matrix.sum_apply,eigen]
  · simp [Matrix.sum_apply,e]

lemma cpol {A : I → Mat n} {x : Fin n → I → ℂ} {P : (Mat n)ˣ}
    (h : ∀ i, P.val * A i * (P⁻¹).val = Matrix.diagonal (fun j => x j i)) (c : I → ℂ) :
    (combine A c).charpoly = (Matrix.diagonal (eigen x c)).charpoly := by
  rw [←eqdiag h,Matrix.charpoly_mul_comm,←mul_assoc,Units.inv_mul,one_mul]

lemma tr {A : I → Mat n} {x : Fin n → I → ℂ} {P : (Mat n)ˣ}
    (h : ∀ i, P.val * A i * (P⁻¹).val = Matrix.diagonal (fun j => x j i)) (c : I → ℂ) (r : ℕ) :
    (combine A c ^ r).trace = ∑ j, eigen x c j ^ r := by
  rw [←Matrix.trace_units_conj P,←Units.conj_pow,eqdiag h,Matrix.diagonal_pow,Matrix.trace_diagonal]
  rfl

def unit (e : Equiv.Perm (Fin n)) : (Mat n)ˣ :=
  ⟨e.permMatrix ℂ,(e⁻¹).permMatrix ℂ,by rw [← Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]⟩

lemma turn {e : Equiv.Perm (Fin n)} {a b : Fin n → ℂ} (h : ∀ j, a j = b (e j)) :
    (unit e).val * Matrix.diagonal b = Matrix.diagonal a * (unit e).val := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases t : e i = j
  · rw [h,t,mul_comm]
  · simp [unit,Equiv.Perm.permMatrix,PEquiv.toMatrix,t]
end SesameJoint
open SesameJoint
set_option maxHeartbeats 1800000 in

theorem Conjectures.Liuxiv.NewtonSpectrumRigidity : (∀ (I : Type) [Fintype I] (n : ℕ)
    (A B : I → Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → I → ℂ) (P Q : Matrix.GeneralLinearGroup (Fin n) ℂ),
    (∀ i, P.val * A i * (P⁻¹).val = Matrix.diagonal (fun j => x j i)) →
    (∀ i, Q.val * B i * (Q⁻¹).val = Matrix.diagonal (fun j => y j i)) →
  let moments := ∀ (c : I → ℂ) (r : ℕ), 1 ≤ r → r ≤ n →
    Matrix.trace ((∑ i, c i • A i) ^ r) = Matrix.trace ((∑ i, c i • B i) ^ r)
  (moments ↔ ∀ c : I → ℂ,
    (∑ i, c i • A i).charpoly = (∑ i, c i • B i).charpoly) ∧
  (moments ↔ ∃ σ : Equiv.Perm (Fin n), ∀ j, x j = y (σ j)) ∧
  (moments ↔ ∃ U : Matrix.GeneralLinearGroup (Fin n) ℂ,
    ∀ i, U.val * A i * (U⁻¹).val = B i)) := by
  classical
  intro I _ n A B x y P Q hA hB mom
  let CP := ∀ c : I → ℂ, (combine A c).charpoly = (combine B c).charpoly
  let Match := ∃ e : Equiv.Perm (Fin n), ∀ j, x j = y (e j)
  let Sim := ∃ U : (Mat n)ˣ, ∀ i, U.val * A i * (U⁻¹).val = B i
  have a : mom → CP := by
    intro h c
    rw [cpol hA,cpol hB]
    apply coeff
    intro r hr le
    rw [←tr hA,←tr hB]
    exact h c r hr le
  have b : CP → Match := by
    intro h
    obtain ⟨c,hc⟩ := sep x y
    have he := h c
    rw [cpol hA,cpol hB] at he
    obtain ⟨e,u⟩ := perm (eigen x c) (eigen y c)
      (by rw [←roots,←roots,he])
    exact ⟨e,fun j => hc j _ (u j)⟩
  have d : Match → Sim := by
    rintro ⟨e,he⟩
    let R := unit e
    refine ⟨Q⁻¹ * R⁻¹ * P,fun i => ?_⟩
    have u : R.val * (Q.val * B i * (Q⁻¹).val) =
        (P.val * A i * (P⁻¹).val) * R.val := by
      rw [hA,hB]
      exact turn (e:=e) (fun j => congrFun (he j) i)
    have m := congrArg (fun z : Mat n => (Q⁻¹).val * ((R⁻¹).val * z) * Q.val) u.symm
    simpa only [mul_inv_rev,inv_inv,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left,
      Units.inv_mul,Units.mul_inv,mul_one] using m
  have t : Sim → mom := by
    rintro ⟨U,h⟩ c r _ _
    have eq : U.val * combine A c * (U⁻¹).val = combine B c := by
      simp only [combine,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,h]
    change (combine A c ^ r).trace = (combine B c ^ r).trace
    rw [←eq,Units.conj_pow,Matrix.trace_units_conj]
  exact ⟨⟨a,fun h => t (d (b h))⟩,⟨fun h => b (a h),fun h => t (d h)⟩,⟨fun h => d (b (a h)),t⟩⟩
