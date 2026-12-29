import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases

private theorem fh_hecke :
    ∀ (k : Type) [Field k] [CharZero k] [Algebra ℚ k],
      let I := Fin 6
      let V := I → ℚ
      let B := V →ₗ[ℚ] V →ₗ[ℚ] ℚ
      let hit := fun (leg : k) (Z : Type) (o : Z) (active : Z → Prop) =>
        ∃ (away atO out : ℤ → ℕ) (j : ℤ) (n : ℕ) (r m : Fin n → ℕ),
          (leg ≠ 0 → ∀ t, out t = 0) ∧
          (∀ t, atO t ≤ out t + away (t+1)) ∧
          (∀ t, (0 < away t → ∃ z, z ≠ o ∧ active z)) ∧
          (∃ i, 0 < r i ∧ 0 < m i) ∧
          ((∀ z, (active z → z = o)) → atO j = ∑ i, r i * m i)
      ∀ (c : k) (h₀ : I → k) (A : B) (a : I → V),
        (∀ x y, A x y = A y x) →
        (∀ x, (x ≠ 0 → 0 < A x x)) →
        (∀ i, 0 < a i i ∧ (∀ j, 0 ≤ a i j) ∧
          ∀ x : V, (x i = 0 → A (a i) x = 0)) →
        hit c Unit () (fun _ => True) →
        (∀ l : k →ₗ[ℚ] ℚ, ∃ h : I → k,
          (∀ i, 0 ≤ l (h i)) ∧
          (∀ j, ∃ w : V, h₀ j = ∑ i, w i • h i) ∧
          ∀ i : I, (0 < l (h i) →
            let leg := ∑ j, a i j • h j
            ∃ (Z : Type) (o : Z),
              hit leg Z o (fun z =>
                ∃ ν : V, A ν ν ≤ A (a i) (a i) ∧ (∀ j, ν j ≤ a i j) ∧
                  leg = (∑ j, ν j • h j) ∧ (ν = a i → z = o)))) →
        c = 0 ∧ (∀ i, h₀ i = 0) := by
  intro k _ _ _ I V B hit c h₀ A a hsym hpos ha hc hh
  have kill (leg : k) (Z : Type) (o : Z) (active : Z → Prop)
      (hhit : hit leg Z o active) (ho : ∀ z, active z → z = o) : leg = 0 := by
    by_contra hn
    obtain ⟨away, atO, out, j, n, r, m, hout, hle, haw, ⟨i, hr, hm⟩, he⟩ := hhit
    have hp : 0 < ∑ t, r t * m t := by
      apply lt_of_lt_of_le (Nat.mul_pos hr hm)
      exact Finset.single_le_sum (f := fun t => r t * m t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hb := hle j
    rw [he ho, hout hn, zero_add] at hb
    obtain ⟨z, hne, hz⟩ := haw (j+1) (lt_of_lt_of_le hp hb)
    exact hne (ho z hz)
  refine ⟨kill c Unit () (fun _ => True) hc (fun _ _ => Subsingleton.elim _ _), ?_⟩
  intro j
  by_contra hj
  let f : ℚ →ₗ[ℚ] k := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (h₀ j)
  have hf : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    change t • h₀ j = 0 at ht
    exact (smul_eq_zero.mp ht).resolve_right hj
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective hf
  have hl1 : l (h₀ j) = 1 := by
    have he : l ((1 : ℚ) • h₀ j) = 1 := DFunLike.congr_fun hl (1 : ℚ)
    simpa only [one_smul] using he
  obtain ⟨h, hnon, hspan, hhit⟩ := hh l
  have hzero (i : I) : l (h i) = 0 := by
    by_contra hne
    have hi := lt_of_le_of_ne (hnon i) (Ne.symm hne)
    let leg := ∑ t, a i t • h t
    have hlpos : 0 < l leg := by
      dsimp only [leg]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      exact Finset.sum_pos' (fun t _ => mul_nonneg ((ha i).2.1 t) (hnon t))
        ⟨i, Finset.mem_univ i, mul_pos (ha i).1 hi⟩
    obtain ⟨Z, o, hz⟩ := hhit i hi
    apply (ne_of_gt hlpos)
    suffices hleg : leg = 0 by rw [hleg, map_zero]
    refine kill leg Z o _ hz ?_
    intro z hact
    obtain ⟨ν, hnorm, hle, he, ho⟩ := hact
    apply ho
    have heq : ν i = a i i := by
      by_contra hni
      have hlt : (∑ t, ν t * l (h t)) < ∑ t, a i t * l (h t) :=
        Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_right (hle t) (hnon t))
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle i) hni) hi⟩
      change (∑ t, a i t • h t) = ∑ t, ν t • h t at he
      have hev := congrArg l he
      simp only [map_sum, map_smul, smul_eq_mul] at hev
      exact hlt.ne hev.symm
    have horth : A (a i) (ν - a i) = 0 :=
      (ha i).2.2 (ν - a i) (by rw [Pi.sub_apply, heq, sub_self])
    have hcross : A ν (a i) = A (a i) (a i) := by
      rw [hsym ν (a i)]
      rw [map_sub] at horth
      exact sub_eq_zero.mp horth
    by_contra hn
    have hp := hpos (ν - a i) (sub_ne_zero.mpr hn)
    rw [map_sub A, LinearMap.sub_apply, horth, sub_zero, map_sub, hcross] at hp
    exact (not_lt_of_ge hnorm) (sub_pos.mp hp)
  obtain ⟨w, hw⟩ := hspan j
  have hl0 : l (h₀ j) = 0 := by
    rw [hw, map_sum]
    simp [map_smul, hzero]
  exact one_ne_zero (hl1.symm.trans hl0)

private theorem fh_matrix :
    ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (M : Matrix (Fin n) (Fin n) k),
      M.charpoly = Polynomial.X ^ n →
      M ^ n = 0 ∧ IsNilpotent M ∧
      ∀ (L : Matrix (Fin n) (Fin n) k) (F : Fin 4 → Submodule k (Fin n → k))
        (d : Fin 3 → k),
        F 0 = ⊥ → F 3 = ⊤ →
        (∀ i : Fin 3, F i.castSucc ≤ F i.succ) →
        (∀ (i : Fin 3) (x : Fin n → k), (x ∈ F i.succ →
          M.mulVec x ∈ F i.succ ∧
          L.mulVec x - d i • x ∈ F i.castSucc)) →
        (L * M) ^ (3*n) = 0 ∧ Matrix.trace (L * M) = 0 := by
  classical
  intro k _ _ n M hchar
  have hM : M ^ n = 0 := by
    have h := Matrix.aeval_self_charpoly M
    rw [hchar, map_pow, Polynomial.aeval_X] at h
    exact h
  refine ⟨hM, ⟨n, hM⟩, ?_⟩
  intro L F d hbot htop hle hstep
  let V := Fin n → k
  let Mat := Matrix (Fin n) (Fin n) k
  have hext {A B : Mat} (h : ∀ x : V, A.mulVec x = B.mulVec x) : A = B := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    exact h
  have hpres (i : Fin 3) (x : V) (hx : x ∈ F i.castSucc) :
      M.mulVec x ∈ F i.castSucc := by
    fin_cases i
    · change x ∈ F 0 at hx
      rw [hbot, Submodule.mem_bot] at hx
      rw [hx, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
    · exact (hstep 0 x hx).1
    · exact (hstep 1 x hx).1
  have hlower (i : Fin 3) (x : V) (hx : x ∈ F i.succ) :
      ((L * M) ^ n).mulVec x ∈ F i.castSucc := by
    have hiter (t : ℕ) :
        ((L * M) ^ t).mulVec x ∈ F i.succ ∧
        ((L * M) ^ t).mulVec x - d i ^ t • (M ^ t).mulVec x ∈ F i.castSucc := by
      induction t with
      | zero =>
        simp only [pow_zero, Matrix.one_mulVec, one_smul, sub_self]
        exact ⟨hx, (F i.castSucc).zero_mem⟩
      | succ t ih =>
        let u := ((L * M) ^ t).mulVec x
        let v := (M ^ t).mulVec x
        have hm : M.mulVec u ∈ F i.succ := (hstep i u ih.1).1
        have hl := (hstep i (M.mulVec u) hm).2
        have hu : L.mulVec (M.mulVec u) ∈ F i.succ := by
          have hh := (F i.succ).add_mem (hle i hl) ((F i.succ).smul_mem (d i) hm)
          rwa [sub_add_cancel] at hh
        have hv := hpres i (u - d i ^ t • v) ih.2
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at hv
        have hw := (F i.castSucc).add_mem hl ((F i.castSucc).smul_mem (d i) hv)
        rw [smul_sub, sub_add_sub_cancel] at hw
        simp only [pow_succ' (L * M) t, pow_succ' M t, pow_succ' (d i) t,
          ← Matrix.mulVec_mulVec, mul_smul]
        exact ⟨hu, hw⟩
    have hh := (hiter n).2
    rw [hM, Matrix.zero_mulVec, smul_zero, sub_zero] at hh
    exact hh
  have hpow : (L * M) ^ (3 * n) = 0 := by
    apply hext
    intro x
    let B := (L * M) ^ n
    have hx : x ∈ F 3 := by rw [htop]; trivial
    have h₂ : B.mulVec x ∈ F 2 := hlower 2 x hx
    have h₁ : B.mulVec (B.mulVec x) ∈ F 1 := hlower 1 _ h₂
    have h₀ : B.mulVec (B.mulVec (B.mulVec x)) ∈ F 0 := hlower 0 _ h₁
    rw [hbot, Submodule.mem_bot] at h₀
    rw [Nat.mul_comm 3 n, pow_mul, Matrix.zero_mulVec]
    change (B ^ 3).mulVec x = 0
    rw [show B ^ 3 = B * (B * B) by rw [pow_succ' B 2, pow_two],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h₀
  refine ⟨hpow, ?_⟩
  have htrace : ∀ m : ℕ, ∀ A : Mat, A ^ (m + 1) = 0 → Matrix.trace A = 0 := by
    intro m
    induction m with
    | zero =>
      intro A hA
      rw [pow_one] at hA
      rw [hA, Matrix.trace_zero]
    | succ m ih =>
      intro A hA
      let U := LinearMap.ker (Matrix.toLin' A)
      obtain ⟨W, hW⟩ := U.exists_isCompl
      let p := U.projection W hW
      let P : Mat := Matrix.toLin'.symm p
      have hp (x : V) : P.mulVec x = p x :=
        congrArg (fun f : Module.End k V => f x) (Matrix.toLin'.apply_symm_apply p)
      have hap : A * P = 0 := by
        apply hext
        intro x
        rw [← Matrix.mulVec_mulVec, hp, Matrix.zero_mulVec]
        have hx : p x ∈ U := Submodule.projection_apply_mem hW x
        exact LinearMap.mem_ker.mp hx
      have hpa : P * A ^ (m + 1) = A ^ (m + 1) := by
        apply hext
        intro x
        rw [← Matrix.mulVec_mulVec, hp]
        apply Submodule.projection_apply_of_mem_left hW
        apply LinearMap.mem_ker.mpr
        change A.mulVec ((A ^ (m + 1)).mulVec x) = 0
        rw [Matrix.mulVec_mulVec, ← pow_succ', hA, Matrix.zero_mulVec]
      let Q := (1 : Mat) - P
      have haq : A * Q = A := by
        unfold Q
        rw [mul_sub, mul_one, hap, sub_zero]
      have hiter (j : ℕ) : (Q * A) ^ (j + 1) = Q * A ^ (j + 1) := by
        induction j with
        | zero => simp
        | succ j hj =>
          rw [pow_succ' (Q * A) (j + 1), hj, pow_succ' A (j + 1),
            ← mul_assoc (Q * A) Q, mul_assoc Q A Q, haq, mul_assoc]
      have hQA : (Q * A) ^ (m + 1) = 0 := by
        rw [hiter]
        unfold Q
        rw [sub_mul, one_mul, hpa, sub_self]
      calc
        Matrix.trace A = Matrix.trace (A * Q) := by rw [haq]
        _ = Matrix.trace (Q * A) := Matrix.trace_mul_comm _ _
        _ = 0 := ih _ hQA
  exact htrace (3 * n) (L * M) (by rw [pow_succ, hpow, zero_mul])
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.FundamentalOffLevelHeckeLegsAndPicardCovectors : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] [Algebra ℚ k],
      let I := Fin 6
      let V := I → ℚ
      let B := V →ₗ[ℚ] V →ₗ[ℚ] ℚ
      let hit := fun (leg : k) (Z : Type) (o : Z) (active : Z → Prop) =>
        ∃ (away atO out : ℤ → ℕ) (j : ℤ) (n : ℕ) (r m : Fin n → ℕ),
          (leg ≠ 0 → ∀ t, out t = 0) ∧
          (∀ t, atO t ≤ out t + away (t+1)) ∧
          (∀ t, (0 < away t → ∃ z, z ≠ o ∧ active z)) ∧
          (∃ i, 0 < r i ∧ 0 < m i) ∧
          ((∀ z, (active z → z = o)) → atO j = ∑ i, r i * m i)
      ∀ (c : k) (h₀ : I → k) (A : B) (a : I → V),
        (∀ x y, A x y = A y x) →
        (∀ x, (x ≠ 0 → 0 < A x x)) →
        (∀ i, 0 < a i i ∧ (∀ j, 0 ≤ a i j) ∧
          ∀ x : V, (x i = 0 → A (a i) x = 0)) →
        hit c Unit () (fun _ => True) →
        (∀ l : k →ₗ[ℚ] ℚ, ∃ h : I → k,
          (∀ i, 0 ≤ l (h i)) ∧
          (∀ j, ∃ w : V, h₀ j = ∑ i, w i • h i) ∧
          ∀ i : I, (0 < l (h i) →
            let leg := ∑ j, a i j • h j
            ∃ (Z : Type) (o : Z),
              hit leg Z o (fun z =>
                ∃ ν : V, A ν ν ≤ A (a i) (a i) ∧ (∀ j, ν j ≤ a i j) ∧
                  leg = (∑ j, ν j • h j) ∧ (ν = a i → z = o)))) →
        c = 0 ∧ (∀ i, h₀ i = 0) ∧
        ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) k),
          (c = 0 → (∀ i, h₀ i = 0) → M.charpoly = Polynomial.X ^ n) →
          M ^ n = 0 ∧ IsNilpotent M ∧
          ∀ (L : Matrix (Fin n) (Fin n) k) (F : Fin 4 → Submodule k (Fin n → k))
            (d : Fin 3 → k),
            F 0 = ⊥ → F 3 = ⊤ →
            (∀ i : Fin 3, F i.castSucc ≤ F i.succ) →
            (∀ (i : Fin 3) (x : Fin n → k), (x ∈ F i.succ →
              M.mulVec x ∈ F i.succ ∧
              L.mulVec x - d i • x ∈ F i.castSucc)) →
            (L * M) ^ (3*n) = 0 ∧ Matrix.trace (L * M) = 0) := by
  intro k _ _ _ I V B hit c h₀ A a hsym hpos ha hc hh
  obtain ⟨hc0,hh0⟩ := fh_hecke k c h₀ A a hsym hpos ha hc hh
  refine ⟨hc0,hh0,?_⟩
  intro n M hp
  exact fh_matrix k n M (hp hc0 hh0)
