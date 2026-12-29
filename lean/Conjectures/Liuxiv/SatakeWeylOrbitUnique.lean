import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Choose

theorem Conjectures.Liuxiv.SatakeWeylOrbitUnique : (∀ (W X k : Type) [Group W] [Finite W] [CommGroup X] [MulDistribMulAction W X]
  [Field k],
  let ev := fun (p : X →₀ k) (t : X →* kˣ) => p.sum (fun x c => c * (t x : k))
  let inv := fun p : X →₀ k => ∀ w : W, ∀ x, p (w • x) = p x
  let rel := fun s t : X →* kˣ => ∃ w : W, ∀ x, t x = s (w • x)
  (∀ s t, (∀ p, inv p → ev p s = ev p t) → rel s t) ∧
  ∀ (I : Type) [Finite I] (u : I → X →* kˣ) (a : I → k),
    (∀ i j, rel (u i) (u j) → a i = a j) →
    ∃ p, inv p ∧ ∀ i, ev p (u i) = a i) := by
  classical
  intro W X k _ _ _ _ _ ev inv rel
  letI : Fintype W := Fintype.ofFinite _
  let E := fun t : X →* kˣ => MonoidAlgebra.lift k k X ((Units.coeHom k).comp t)
  let C := algebraMap k (MonoidAlgebra k X)
  let Z := MonoidAlgebra.of k X
  let σ := fun g : W => MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv X g)
  have eC (s : X →* kˣ) (c : k) : E s (C c) = c := (E s).commutes c
  have sC (g : W) (c : k) : σ g (C c) = C c := (σ g).commutes c
  have eZ (s : X →* kˣ) (x : X) : E s (Z x) = (s x : k) :=
    MonoidAlgebra.lift_of ((Units.coeHom k).comp s) x
  have sZ (g : W) (x : X) : σ g (Z x) = Z (g • x) :=
    MonoidAlgebra.domCongr_single (MulDistribMulAction.toMulEquiv X g) x (1 : k)
  have coeff (P : MonoidAlgebra k X) (hP : ∀ g, σ g P = P) : inv P.coeff := by
    intro g x
    let e := MulDistribMulAction.toMulEquiv X g
    calc
      P.coeff (g • x) = (σ g P).coeff (e x) := by rw [hP]; rfl
      _ = P.coeff x := by
        change (MonoidAlgebra.domCongr k k e P).coeff (e x) = P.coeff x
        rw [MonoidAlgebra.coeff_domCongr, e.symm_apply_apply]
  -- First distinguish a finite set of characters from one further orbit.
  -- Multiplication over all translates works even when the group order
  -- vanishes in the coefficient field.
  have sep (S : Finset (X →* kˣ)) (t : X →* kˣ) (hne : ∀ s ∈ S, ¬ rel s t) :
      ∃ P : MonoidAlgebra k X, (∀ g, σ g P = P) ∧ (∀ s ∈ S, E s P = 1) ∧ E t P = 0 := by
    have sel (s : X →* kˣ) (w : W) : ∃ x, s ∈ S → (s (w • x) : k) ≠ (t x : k) := by
      by_cases hs : s ∈ S
      · have h : ¬ ∀ x, t x = s (w • x) := fun h => hne s hs ⟨w,h⟩
        obtain ⟨x,hx⟩ := not_forall.mp h
        exact ⟨x, fun _ h => hx (Units.ext h.symm)⟩
      · exact ⟨1, fun h => (hs h).elim⟩
    choose x hx using sel
    let fac (v : W) (s : X →* kˣ) (w : W) :=
      1 - (Z (v • x s w) - C (t (x s w) : k)) *
        C (((s (w • x s w) : k) - (t (x s w) : k))⁻¹)
    let q (v : W) := 1 - ∏ s ∈ S, ∏ w : W, fac v s w
    refine ⟨∏ v : W, q v, ?_, ?_, ?_⟩
    · intro g
      rw [map_prod]
      apply Fintype.prod_equiv (Equiv.mulLeft g)
      intro v
      change σ g (q v) = q (g * v)
      simp only [q, fac, map_prod, map_sub, map_one, map_mul, sC, sZ, mul_smul]
    · intro s hs
      rw [map_prod]
      apply Finset.prod_eq_one
      intro v _
      simp only [q, map_sub, map_one, map_prod]
      have z : (∏ r ∈ S, ∏ w : W, E s (fac v r w)) = 0 := by
        apply Finset.prod_eq_zero hs
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        simp only [fac, map_sub, map_one, map_mul, eZ, eC,
          mul_inv_cancel₀ (sub_ne_zero.mpr (hx s v hs)), sub_self]
      rw [z,sub_zero]
    · rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (1 : W))
      simp [q, fac, eZ, eC]
  constructor
  · intro s t same
    by_contra h
    obtain ⟨P,hP,hs,ht⟩ := sep {s} t (by simpa using h)
    have a : E s P = E t P := same P.coeff (coeff P hP)
    rw [hs s (Finset.mem_singleton_self _),ht] at a
    exact one_ne_zero a
  · intro I _ u a ha
    letI : Fintype I := Fintype.ofFinite _
    have make (b : k) : ∃ P : MonoidAlgebra k X, (∀ g, σ g P = P) ∧
        ∀ i, E (u i) P = if a i = b then 1 else 0 := by
      have cut (j : I) : ∃ Q : MonoidAlgebra k X, (∀ g, σ g Q = Q) ∧
          (∀ i, a i = b → E (u i) Q = 1) ∧ (a j ≠ b → E (u j) Q = 0) := by
        by_cases hj : a j = b
        · exact ⟨1,fun _ => map_one _,fun _ _ => map_one _,fun h => (h hj).elim⟩
        let S := (Finset.univ.filter (fun i => a i = b)).image u
        have hS : ∀ s ∈ S, ¬ rel s (u j) := by
          intro s hs h
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
          exact hj ((ha i j h).symm.trans (Finset.mem_filter.mp hi).2)
        obtain ⟨Q,hQ,h1,h0⟩ := sep S (u j) hS
        exact ⟨Q,hQ,fun i hi => h1 (u i) (Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩),fun _ => h0⟩
      choose Q hQ h1 h0 using cut
      refine ⟨∏ j, Q j, fun g => ?_, fun i => ?_⟩
      · rw [map_prod]
        exact Finset.prod_congr rfl fun j _ => hQ j g
      · rw [map_prod]
        split
        next h => exact Finset.prod_eq_one fun j _ => h1 j i h
        next h => exact Finset.prod_eq_zero (Finset.mem_univ i) (h0 i h)
    choose P hP evalP using make
    let R := ∑ b ∈ Finset.univ.image a, C b * P b
    refine ⟨R.coeff,coeff R (fun g => ?_),fun i => ?_⟩
    · unfold R
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul,sC,hP]
    · change E (u i) R = a i
      simp only [R,map_sum,map_mul,eC,evalP,mul_ite,mul_one,mul_zero]
      exact Finset.sum_ite_eq_of_mem _ _ (fun b : k => b) (Finset.mem_image_of_mem a (Finset.mem_univ i))
