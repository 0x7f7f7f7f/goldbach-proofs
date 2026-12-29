import Mathlib

theorem Conjectures.LanglandsBridges.PrimitiveAdjointKernelCommutatorByTorusWeights : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (g : ℕ), 1 < g →
      let I := Fin 8
      let A := MvPolynomial I E
      let H := I → E
      let W := Fin (2*g) → E
      ∀ (U : Type) [AddCommGroup U] [Module A U]
        (lift : U) (v : H) (flag : U →+ H) (h : H →ₗ[E] (Fin 7 → E))
        (complement : (Fin 7 → E) →ₗ[E] H)
        (ct : U →ₗ[A] (I → A)) (coeff : I → I → E),
        v ≠ 0 → h v = 0 →
        flag lift = v - complement (h v) →
        (∀ (a : A) (x : U), (a ≠ 0 → a • x = 0 → x = 0)) →
        (∀ x, (ct x = 0 → ∃ a : A, a ≠ 0 ∧ a • x = 0)) →
        (∀ j, ct lift j = ∑ i : I, MvPolynomial.C (coeff i j) * MvPolynomial.X i) →
        ∀ (K O D P B : Type)
          [AddCommGroup K] [Module E K]
          [AddCommGroup O] [Module E O]
          [AddCommGroup D] [Module E D]
          [AddCommGroup P] [Module E P]
          [AddCommGroup B] [Module E B]
          (res : K →ₗ[E] O) (gysin : D →ₗ[E] K) (bd : P →ₗ[E] D)
          (lead : D →ₗ[E] H) (br : D)
          (inside outside : K)
          (delta : B) (mix : B →ₗ[E] Module.End E W)
          (before after : I → I → B),
          LinearMap.range gysin = LinearMap.ker res →
          LinearMap.ker gysin = LinearMap.range bd →
          (∀ p : P, p = 0) →
          res inside = res outside →
          Function.Injective lead →
          (∀ (d : D) (i : I), (i ≠ 7 → lead d i = 0)) →
          br ≠ 0 →
          mix delta = 1 →
          (∀ i j, after i j = before i j + (if i = j then delta else 0)) →
          ∀ (L R : Type) (restriction : L → R)
            (front back : I → L) (read : L → K →ₗ[E] (I → B)),
            Function.Injective restriction →
            (∀ i, restriction (front i) = restriction (back i)) →
            (∀ i j, read (front i) inside j = ∑ a : I, coeff a j • after i a) →
            (∀ i j, read (back i) outside j = ∑ a : I, coeff a j • before i a) →
            (∃ i j, read (front i) (inside - outside) j ≠ 0) ∧
            (∃! c : E, c ≠ 0 ∧ inside - outside = gysin (c • br) ∧
              ∀ d, (gysin d = inside - outside → d = c • br))) := by
  classical
  intro E _ _ g hg I A H W U _ _ lift v flag h complement ct coeff
    hv hh hf ht ha hc K O D P B _ _ _ _ _ _ _ _ _ _
    res gy bd lead br x y delta mix before after hr hk hp he hi hs hb hm hadd
    L R rest front back read hin hj hu hw
  have nz : ∃ i j, coeff i j ≠ 0 := by
    by_contra! hn
    obtain ⟨a,ne,z⟩ := ha lift (by ext j; simp [hc,hn])
    rw [ht a lift ne z,map_zero,hh,map_zero,sub_zero] at hf
    exact hv hf.symm
  have dn : delta ≠ 0 := by
    intro ed
    rw [ed,map_zero] at hm
    let t : W := fun _ => 1
    have ht : t = 0 := by simpa using (DFunLike.congr_fun hm t).symm
    exact one_ne_zero (congrFun ht (⟨0,by omega⟩ : Fin (2*g)) : (1:E) = 0)
  obtain ⟨i,j,hij⟩ := nz
  have nr : read (front i) (x-y) j ≠ 0 := by
    rw [map_sub,Pi.sub_apply,hu,hin (hj i),hw]
    simp only [hadd,smul_add,Finset.sum_add_distrib,add_sub_cancel_left]
    rw [Finset.sum_eq_single i]
    · simpa using smul_ne_zero hij dn
    · intro a _ hn
      simp [Ne.symm hn]
    · simp
  have neq : x-y ≠ 0 := by intro e; apply nr; rw [e,map_zero]; rfl
  have gi : Function.Injective gy := by
    apply (injective_iff_map_eq_zero gy).mpr
    intro d hd
    have hd' : d ∈ LinearMap.range bd := hk ▸ (show d ∈ LinearMap.ker gy from hd)
    obtain ⟨p,rfl⟩ := hd'
    rw [hp p,map_zero]
  obtain ⟨d,hd⟩ : x-y ∈ LinearMap.range gy := by
    rw [hr,LinearMap.mem_ker,map_sub,he,sub_self]
  have bn : lead br 7 ≠ 0 := by
    intro e
    apply hb
    apply hi
    rw [map_zero]
    funext a
    by_cases ha : a = 7
    · subst a; exact e
    · exact hs _ _ ha
  let c := lead d 7 / lead br 7
  have ec : d = c • br := by
    apply hi
    rw [map_smul]
    funext a
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases h : a = 7
    · subst a; exact (div_mul_cancel₀ _ bn).symm
    · rw [hs d _ h,hs br _ h,mul_zero]
  rw [ec] at hd
  have cn : c ≠ 0 := by
    intro e
    rw [e,zero_smul,map_zero] at hd
    exact neq hd.symm
  refine ⟨⟨i,j,nr⟩,c,⟨cn,hd.symm,fun d' hd' => gi (hd'.trans hd.symm)⟩,?_⟩
  intro z hz
  exact smul_left_injective E hb (gi (hz.2.1.symm.trans hd.symm))
