import Mathlib

private theorem pcPow {k : Type} [Field k] [IsAlgClosed k] {n N : ℕ}
    (hN : 0 < N) (x : Fin n → kˣ) : ∃ t : Fin n → kˣ, t^N = x := by
  have step (j : Fin n) : ∃ y : kˣ, y^N = x j := by
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x j : k) hN
    have hn : y ≠ 0 := by
      intro h
      exact (x j).ne_zero (hy.symm.trans (by rw [h, zero_pow hN.ne']))
    refine ⟨Units.mk0 y hn, Units.ext ?_⟩
    simpa using hy
  choose t ht using step
  exact ⟨t,funext fun j => (Pi.pow_apply _ _ _).trans (ht j)⟩

open Polynomial in
private theorem pcFin {k : Type} [Field k] {m N : ℕ}
    (hN : 0 < N) (x : Fin m → kˣ) : Set.Finite {y : Fin m → kˣ | y^N = x} := by
  have step (j : Fin m) : Set.Finite {y : kˣ | y^N = x j} := by
    have hf := finite_setOfPred_isRoot (X_pow_sub_C_ne_zero hN (x j : k))
    apply (hf.preimage (f := ((↑) : kˣ → k)) Units.val_injective.injOn).subset
    intro y hy
    change y^N = x j at hy
    change IsRoot _ (y : k)
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    simpa using congrArg Units.val hy
  apply (Set.Finite.pi' (t := fun j => {y : kˣ | y^N = x j}) step).subset
  intro y hy j
  exact (Pi.pow_apply y N j).symm.trans (congrFun hy j)

theorem Conjectures.LanglandsBridges.PinnedCentralTorusReductiveSupplement : (by
  classical
  exact
    ∀ (k D Δ : Type) [Field k] [IsAlgClosed k] [CharZero k]
      [Group D] [Group Δ] [Fintype Δ] (m n : ℕ),
      let A := Fin m → kˣ
      let Z := Fin n → kˣ
      ∀ (i : A →* Z) (p : Z →* A) (z : Z →* D)
        (E : Subgroup D) (d : Δ →* MulAut D)
        (c : Δ →* MulAut Z) (a : Δ →* MulAut A),
        (∀ x, p (i x) = x) → Function.Injective z →
        (∀ x y, Commute (z x) y) →
        (∀ y : D, ∃ h ∈ E, ∃ t, y = h * z t) →
        Set.Finite {t : Z | z t ∈ E} →
        (∀ g, ∀ h ∈ E, d g h ∈ E) →
        (∀ g t, d g (z t) = z (c g t)) →
        (∀ g x, c g (i x) = i (a g x)) →
        let N := Fintype.card Δ
        let u := fun x : Z => ∏ g : Δ, a g (p (c g⁻¹ x))
        let h := fun x : Z => x ^ N / i (u x)
        ∃ (f : Z →* Z) (D₀ : Subgroup D),
          (∀ x, f x = h x) ∧
          (∀ g x, f (c g x) = c g (f x)) ∧
          (∀ x, u (i x) = x^N) ∧ (∀ x, u (f x) = 1) ∧
          (∀ x, ∃ b t, x = i b * f t) ∧
          (∀ y : D, (y ∈ D₀ ↔ ∃ v ∈ E, ∃ t : Z, y = v * z (f t))) ∧
          E ≤ D₀ ∧
          (∀ g : Δ, D₀.map (d g).toMonoidHom = D₀) ∧
          (∀ y : D, ∃ b : A, ∃ v ∈ D₀, y = z (i b) * v) ∧
          Set.Finite {b : A | z (i b) ∈ D₀}) := by

  classical
  intro k D Δ _ _ _ _ _ _ m n A Z i p z E d c a hpi _ hc hDec hFin hEd hdc hca N u h
  have hN : 0 < N := Fintype.card_pos
  have hu : ∀ x y, u (x*y) = u x * u y := by
    intro x y
    simp only [u, map_mul, Finset.prod_mul_distrib]
  let U : Z →* A := { toFun := u, map_one' := by simp [u], map_mul' := hu }
  have hui (x : A) : u (i x) = x^N := by
    unfold u
    have h (g : Δ) : (a g) (p ((c g⁻¹) (i x))) = x := by
      rw [hca,hpi,map_inv,MulAut.apply_inv_self]
    simp only [h, Finset.prod_const, Finset.card_univ]
    rfl
  have heq (g : Δ) (x : Z) : u (c g x) = a g (u x) := by
    unfold u
    rw [map_prod]
    symm
    apply Fintype.prod_equiv (Equiv.mulLeft g)
    intro j
    change _ = a (g*j) (p (c ((g*j)⁻¹) (c g x)))
    rw [map_mul, mul_inv_rev, map_mul, MulAut.mul_apply, MulAut.mul_apply, map_inv c g,
      MulAut.inv_apply_self]
  let f : Z →* Z := {
    toFun := h
    map_one' := by simp [h,u]
    map_mul' := fun x y => by
      change (x*y)^N / i (u (x*y)) = x^N / i (u x) * (y^N / i (u y))
      rw [hu, map_mul, mul_pow, div_mul_div_comm] }
  have hf (g : Δ) (x : Z) : f (c g x) = c g (f x) := by
    change (c g x)^N / i (u (c g x)) = c g (x^N / i (u x))
    rw [map_div, map_pow, heq, hca]
  have huf (x : Z) : u (f x) = 1 := by
    change U (x^N / i (u x)) = 1
    rw [map_div, map_pow]
    exact div_eq_one.mpr (hui (u x)).symm
  have hsplit (x : Z) : ∃ b t, x = i b * f t := by
    obtain ⟨t,ht⟩ := pcPow hN x
    exact ⟨u t,t,ht.symm.trans (mul_div_cancel _ _).symm⟩
  let D₀ : Subgroup D := {
    carrier := { y | ∃ v ∈ E, ∃ t : Z, y = v * z (f t) }
    one_mem' := ⟨1,E.one_mem,1,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨v,hv,t,rfl⟩ ⟨w,hw,s,rfl⟩
      refine ⟨v*w,E.mul_mem hv hw,t*s,?_⟩
      rw [map_mul, map_mul, mul_assoc, ← mul_assoc (z (f t)), (hc _ w).eq, mul_assoc,
        mul_assoc]
    inv_mem' := by
      rintro _ ⟨v,hv,t,rfl⟩
      refine ⟨v⁻¹,E.inv_mem hv,t⁻¹,?_⟩
      rw [mul_inv_rev,map_inv,map_inv]
      exact (hc _ _).inv_left.eq }
  have hd₀ (g : Δ) (x : D) (hx : x ∈ D₀) : d g x ∈ D₀ := by
    obtain ⟨v,hv,t,rfl⟩ := hx
    refine ⟨d g v, hEd g _ hv, c g t,?_⟩
    rw [map_mul, hdc, hf]
  refine ⟨f,D₀,fun _ => rfl,hf,hui,huf,hsplit,fun _ => Iff.rfl,?_,?_,?_,?_⟩
  · exact fun x hx => ⟨x,hx,1,by simp⟩
  · intro g
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hd₀ g _ hv
    · intro hx
      exact ⟨d g⁻¹ x,hd₀ _ _ hx,by change d g (d g⁻¹ x) = x; rw [map_inv, MulAut.apply_inv_self]⟩
  · intro y
    obtain ⟨v,hv,x,rfl⟩ := hDec y
    obtain ⟨b,t,rfl⟩ := hsplit x
    refine ⟨b,v * z (f t),⟨v,hv,t,rfl⟩,?_⟩
    rw [map_mul, ← mul_assoc, (hc (i b) v).symm.eq, mul_assoc]
  · apply ((hFin.image u).biUnion (t := fun a => {b : A | b^N = a})
      (fun a _ => pcFin hN a)).subset
    rintro b ⟨v,hv,t,he⟩
    have hte : z (i b / f t) ∈ E := by
      rw [map_div, he, mul_div_cancel_right]
      exact hv
    refine Set.mem_iUnion.mpr ⟨u (i b / f t), Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact ⟨i b / f t, hte, rfl⟩
    change b^N = U (i b / f t)
    rw [map_div, show U (i b) = b^N from hui b, show U (f t) = 1 from huf t, div_one]
