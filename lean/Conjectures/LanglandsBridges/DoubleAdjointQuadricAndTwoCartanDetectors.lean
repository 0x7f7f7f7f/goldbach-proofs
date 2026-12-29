import Mathlib

-- Each column can be moved to the given copy of T. A kernel stable under
-- all the operators is therefore detected on that single copy.
private theorem cartan_recover {E X H T G : Type} [Field E] [Ring X] [Algebra E X]
    [AddCommGroup H] [Module E H] [AddCommGroup T] [Module E T]
    [AddCommGroup G] [Module E G] (push : X →ₐ[E] Module.End E H)
    (R : Submodule E H) (unit : T →ₗ[E] H)
    {I : Type} [Fintype I] [DecidableEq I] (col : I → T →ₗ[E] H)
    (hcol : ∀ x ∈ R, ∃ v : I → T, x = ∑ j, col j (v j))
    (hiso : ∀ i, ∃ f : X, ∀ j t, push f (col j t) = if i = j then unit t else 0)
    (det : H →ₗ[E] G) (hstable : ∀ f : X, ∀ x, det x = 0 → det (push f x) = 0)
    (hu : ∀ t, det (unit t) = 0 → t = 0) : Set.InjOn det R := by
  have hzero : ∀ x ∈ R, det x = 0 → x = 0 := by
    intro x hx hz
    obtain ⟨v, rfl⟩ := hcol x hx
    have hv (i : I) : v i = 0 := by
      obtain ⟨f, hf⟩ := hiso i
      apply hu
      have he := hstable f _ hz
      rw [map_sum] at he
      simpa [hf] using he
    simp [hv]
  intro x hx y hy he
  exact sub_eq_zero.mp (hzero _ (R.sub_mem hx hy) (by rw [map_sub, he, sub_self]))

theorem Conjectures.LanglandsBridges.DoubleAdjointQuadricAndTwoCartanDetectors : (by
  classical
  exact
    (∀ (k : Type) [Field k] [CharP k 2],
      let root := fun x : Fin 6 → ℤ =>
        ![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3,
          2*x 3-x 2, 2*x 4-x 0-x 5, 2*x 5-x 4]
      let top : Fin 6 → ℤ := ![6,4,4,2,4,2]
      let face : Fin 6 → ℤ := ![6,3,4,2,4,2]
      let pair : Fin 6 → ℤ := ![4,2,3,2,3,2]
      let cut := fun w : Fin 8 → k => ![w 1,w 2,w 3 + w 4,w 5,w 5,w 6,w 7,(0 : k)]
      ∀ (x : Fin 6 → ℤ) (w : Fin 8 → k)
        (U V : Type) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
        (inc : Matrix (Fin 2) (Fin 2) k →ₗ[k] U)
        (p : U →ₗ[k] V) (df : Module.Dual k U)
        (L : Matrix (Fin 2) (Fin 2) k →ₗ[k] k) (s : k),
        (∀ i, 0 ≤ x i ∧ x i ≤ top i ∧ 0 ≤ root x i) →
        (∑ i : Fin 6, if i = 3 ∨ i = 5 then 0 else root x i) ≤ 1 →
        s ≠ 0 → L !![0,1;0,0] = s →
        (x = face → ∀ M, p (inc M) = 0 ∧ df (inc M) = L M) →
        (∀ v, p v = 0 → df v = 0) →
        (x = pair → cut w = 0) →
        (∀ i, x i ≤ pair i) ∧
        (x = pair → ∃ u y : k, w = ![y,0,0,u,u,0,0,0])) ∧
    ∀ (E X Y H T S U Z P D : Type) [Field E] [CharZero E]
      [Ring X] [Algebra E X] [Ring Y] [Algebra E Y]
      [AddCommGroup H] [Module E H] [AddCommGroup T] [Module E T]
      [AddCommGroup S] [Module E S] [AddCommGroup U] [Module E U]
      [AddCommGroup Z] [Module E Z] [AddCommGroup P] [Module E P]
      [AddCommGroup D] [Module E D]
      (push : X →ₐ[E] Module.End E H) (off : X →ₐ[E] Y)
      (b : Fin 78 → X) (c : Fin 78 → X)
      (A B R : Submodule E H)
      (W : Type) (lift : W → X)
      (atE : H →ₗ[E] S) (atZ : H →ₗ[E] Z)
      (res : H →ₗ[E] U) (sec : H →ₗ[E] D)
      (sp : D →ₗ[E] P) (gen : Z →ₗ[E] P)
      (unit : T →ₗ[E] H) (proj : H →ₗ[E] T)
      (onOpen : T →ₗ[E] U) (onPure : T →ₗ[E] P),
      let cas := ∑ i, b i * c i
      (∀ i, off (b i) = 0) →
      (∀ x ∈ A, push cas x = 0) →
      (∀ x ∈ B, push cas x = (36 : E) • x) →
      (∀ x ∈ R, push cas x = (52 : E) • x) →
      (∀ x : H, ∃ a ∈ A, ∃ b ∈ B, ∃ r ∈ R, x = a + b + r) →
      (∀ f, off f = 0 ↔ ∃ w, lift w = f) →
      (∀ w, ∃ a : S →ₗ[E] U, ∀ x, res (push (lift w) x) = a (atE x)) →
      (∀ f : X, ∀ x, (atE x = 0 → atE (push f x) = 0)) →
      (∀ f : X, ∀ x, (atZ x = 0 → atZ (push f x) = 0)) →
      (∀ t, unit t ∈ R) → (∀ t, proj (unit t) = t) →
      (∀ t, res (unit t) = onOpen t) →
      (∀ t, sp (sec (unit t)) = onPure t) →
      (∀ x, sp (sec x) = gen (atZ x)) →
      Function.Injective onOpen → Function.Injective onPure →
      ∀ (I : Type) [Fintype I] [DecidableEq I]
        (col : I → T →ₗ[E] H),
        (∀ x ∈ R, ∃ v : I → T, x = ∑ j, col j (v j)) →
        (∀ i, ∃ f : X, ∀ j t, push f (col j t) = if i = j then unit t else 0) →
        (∃ f : X, off f = 0 ∧
          (∀ x ∈ A, push f x = 0) ∧ (∀ x ∈ B, push f x = 0) ∧
          (∀ x ∈ R, push f x = x)) ∧
        Set.InjOn atE R ∧ Set.InjOn atZ R) := by
  constructor
  · intro k _ _ root top face pair cut x w U V _ _ _ _ inc p df L s hx hsum hs hL hf hdf hcut
    have hf' : x ≠ face := by
      intro he
      obtain ⟨hp, hd⟩ := hf he !![0,1;0,0]
      exact hs (hL.symm.trans (hd.symm.trans (hdf _ hp)))
    constructor
    · have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      have h3 := hx 3
      have h4 := hx 4
      have h5 := hx 5
      norm_num [top, root, Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5 hsum
      have hu : x 0 ≤ 4 := by
        by_contra! h
        have h6 : x 0 = 6 := by omega
        apply hf'
        funext i
        fin_cases i <;> norm_num [face] <;> omega
      intro i
      fin_cases i <;> norm_num [pair] <;> omega
    · intro hp
      have h := hcut hp
      have h1 := congrFun h 0
      have h2 := congrFun h 1
      have h3 := congrFun h 2
      have h5 := congrFun h 3
      have h6 := congrFun h 5
      have h7 := congrFun h 6
      norm_num [cut] at h1 h2 h3 h5 h6 h7
      rw [CharTwo.add_eq_zero] at h3
      refine ⟨w 4, w 0, ?_⟩
      funext i
      fin_cases i <;> norm_num [h1,h2,h3,h5,h6,h7]
  · intro E X Y H T S U Z P D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      push off b c A B R W lift atE atZ res sec sp gen unit proj onOpen onPure cas
      hoff hA hB hR _ hLift hres hE hZ hunit _ hOpen hPure hgen hiOpen hiPure
      I _ _ col hcol hiso
    -- The projector has value one at 52 and vanishes at 0 and 36.
    let f : X := (832 : E)⁻¹ • (cas * (cas - (36:E) • (1:X)))
    have ho : off cas = 0 := by simp [cas, hoff]
    have hf : off f = 0 := by simp [f, ho]
    have hp (x : H) : push f x =
        (832 : E)⁻¹ • push cas (push cas x - (36:E) • x) := by
      simp only [f, map_smul, map_mul, map_sub, map_one, LinearMap.smul_apply,
        mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
    have hproj (x : H) (hx : x ∈ R) : push f x = x := by
      rw [hp, hR x hx, ← sub_smul, map_smul, hR x hx, smul_smul, smul_smul]
      norm_num
    refine ⟨⟨f, hf, ?_, ?_, hproj⟩, ?_, ?_⟩
    · intro x hx
      rw [hp, hA x hx, zero_sub, map_neg, map_smul, hA x hx, smul_zero, neg_zero, smul_zero]
    · intro x hx
      rw [hp, hB x hx, sub_self, map_zero, smul_zero]
    · apply cartan_recover push R unit col hcol hiso atE hE
      intro t ht
      obtain ⟨w, hw⟩ := (hLift f).mp hf
      obtain ⟨a, ha⟩ := hres w
      have he := ha (unit t)
      rw [hw, hproj _ (hunit t), hOpen, ht, map_zero] at he
      apply hiOpen
      rw [he, map_zero]
    · apply cartan_recover push R unit col hcol hiso atZ hZ
      intro t ht
      apply hiPure
      rw [← hPure, hgen, ht, map_zero, map_zero]
