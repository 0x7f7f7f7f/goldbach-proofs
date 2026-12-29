import Mathlib

namespace Thick135

theorem first : (by
  classical
  exact
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
      (F : V ≃ₗ[ZMod 2] V) (q : V → ZMod 2)
      (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ x y, q (x+y) = q x + q y + B x y) →
      (∀ x y, B (F x) (F y) = B x y) →
      ∃ l : Module.Dual (ZMod 2) V,
        (∀ x, q (F x) + l (F x) = q x + l x) ∧
        ∀ (I : Type) [Fintype I] [Nonempty I] (d bound : I → ℕ)
      (g : ℕ) (R k : Type) [CommRing R] [IsDomain R] [Field k]
      (sp : R →+* k) (p : R) (L M : Type)
      [AddCommGroup L] [AddCommGroup M] (red : L →+ M)
      (can : L) (a : I → M) (P : I → ℕ → L),
      (∀ v, 0 < d v) → p ≠ 0 → sp p = 0 →
      (∀ v i, red (P v i) = a v) →
      ∀ θ : Module.Dual (ZMod 2) V → M,
      (∀ j : Module.Dual (ZMod 2) V, (∀ x, q (F x) + j (F x) = q x + j x) → θ j + θ j = red can) →
      Function.Surjective red →
      (∀ z : L, red z = 0 → ∃ x : L, red x = 0 ∧ x+x = z) →
      ∃ m : I → ℕ, (∀ v, bound v < m v ∧ Even (m v)) ∧
        let n := (∑ v, d v * m v)
        let w := (2:ℤ)*g-2+n
        let D := ∑ v, ∑ i ∈ Finset.range (m v), P v i
        0 < w ∧ (2:ℤ)*g-2 < 2*w ∧
        (∃ b : L, b+b = can + D))) := by
  classical
  intro V _ _ F q B hq hB
  let f : V →ₗ[ZMod 2] V := F.toLinearMap - LinearMap.id
  let u : Module.Dual (ZMod 2) V :=
    { toFun := fun x => q x - q (F x)
      map_add' := by
        intro x y
        rw [map_add, hq, hq, hB]
        abel
      map_smul' := by
        intro c x
        have hc : c = 0 ∨ c = 1 := by revert c; decide
        rcases hc with rfl | rfl <;> simp }
  have hu : u ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    have heq : F x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    change q x - q (F x) = 0
    rw [heq, sub_self]
  obtain ⟨l, hl⟩ := hu
  have hfix : ∀ x, q (F x) + l (F x) = q x + l x := by
    intro x
    have heq : l (F x - x) = q x - q (F x) := LinearMap.congr_fun hl x
    rw [map_sub] at heq
    rw [← sub_add_cancel (l (F x)) (l x), heq]
    abel
  refine ⟨l, hfix, ?_⟩
  intro I _ _ d bound g R k _ _ _ sp p L M _ _ red can a P hd _ _ hP θ hθ hr hhalf
  let t : I → ℕ := fun v => bound v + 2
  let m : I → ℕ := fun v => t v + t v
  refine ⟨m, fun v => ⟨by dsimp [m, t]; omega, t v, rfl⟩, ?_⟩
  intro n w D
  have hn : 4 ≤ n := by
    obtain ⟨v⟩ := ‹Nonempty I›
    calc
      4 ≤ m v := by dsimp [m, t]; omega
      _ ≤ d v * m v := Nat.le_mul_of_pos_left _ (hd v)
      _ ≤ n := Finset.single_le_sum (f := fun i => d i * m i)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
  refine ⟨by dsimp [w]; omega, by dsimp [w]; omega, ?_⟩
  let c := ∑ v, t v • a v
  have hc : red D = c + c := by
    simp only [D, map_sum, hP, Finset.sum_const, Finset.card_range, m, add_smul,
      Finset.sum_add_distrib, c]
  obtain ⟨y, hy⟩ := hr (θ l + c)
  have hz : red ((can + D) - (y + y)) = 0 := by
    rw [map_sub, map_add, map_add, hc, hy, ← hθ l hfix]
    abel
  obtain ⟨x, _, hx⟩ := hhalf _ hz
  refine ⟨x + y, ?_⟩
  calc
    x + y + (x + y) = (x + x) + (y + y) := by abel
    _ = can + D := by rw [hx, sub_add_cancel]

end Thick135

namespace Poly135

theorem poly (R k : Type) [CommRing R] [IsDomain R] [Field k] (sp : R →+* k)
    (p : R) (hp : p ≠ 0) (hs : sp p = 0) (m : ℕ) :
    let f := ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (p^(i+1)))
    f.Monic ∧ f.natDegree = m ∧
      f.map sp = Polynomial.X ^ m ∧
      Function.Injective (fun i : Fin m => p^(i.val+1)) ∧
      ∀ i : Fin m, f.eval (p^(i.val+1)) = 0 := by
  intro f
  refine ⟨Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _),
    ?_, ?_, ?_, ?_⟩
  · unfold f
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · unfold f
    rw [Polynomial.map_prod]
    simp [hs]
  · have hlt {i j : ℕ} (hij : i < j) : p^i ≠ p^j := by
      intro h
      have ht : p^(j-i) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero i hp)
        rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, h]
      have hu := congrArg sp ht
      rw [map_pow, hs, zero_pow (by omega), map_one] at hu
      exact zero_ne_one hu
    intro i j h
    change p^(i.val+1) = p^(j.val+1) at h
    rcases lt_trichotomy (i.val+1) (j.val+1) with h₁|h₂|h₃
    · exact False.elim (hlt h₁ h)
    · exact Fin.ext (by omega)
    · exact False.elim (hlt h₃ h.symm)
  · intro i
    unfold f
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt)
    simp

end Poly135

namespace Norm135

theorem first : (by
  classical
  exact
    ∀ (I U : Type) [Fintype I] [CommGroup U]
      (i₀ : I) (π : Equiv.Perm I) (n a : ℕ),
      0 < n → 0 < a → π ^ n = 1 →
      let q := 3 ^ a
      let d := q ^ n - 1
      let Y := I → Fin 7 → U
      let norm := fun y : Y => fun i j => y i j / y i₀ j
      let L := fun y : Y => norm (fun i j => y (π i) j ^ q / y i j)
      let inv := fun y : Y => norm (fun i j =>
        ∏ h ∈ Finset.range n, y ((π^h) i) j ^ (q^h))
      let T := {y : Y | norm y = y}
      let _K := {y : Y | y ∈ T ∧ L y = 1}
      0 < d ∧ Nat.Coprime d 3 ∧
      (∀ y, norm y ∈ T ∧ L y ∈ T ∧ inv y ∈ T ∧
        L (inv y) = norm y ^ d ∧ inv (L y) = norm y ^ d) ∧
      (∀ x y, L (x*y) = L x * L y)) := by
  classical
  intro I U _ _ i₀ π n a hn ha hπ q d Y norm L inv T _K
  have hq : 1 < q := one_lt_pow₀ (by decide : 1 < (3:ℕ)) ha.ne'
  have hqn : 1 < q^n := one_lt_pow₀ hq hn.ne'
  have hd : 0 < d := Nat.sub_pos_of_lt hqn
  have hc : Nat.Coprime d 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have h3q : 3 ∣ q := dvd_pow_self 3 ha.ne'
    have h3n : 3 ∣ q^n := dvd_pow h3q hn.ne'
    have he : 3 ∣ 1 := by
      have hsub := Nat.dvd_sub h3n h
      unfold d at hsub
      rwa [Nat.sub_sub_self hqn.le] at hsub
    exact (by decide : ¬ (3:ℕ) ∣ 1) he
  let A := fun y : Y => fun i j => y (π i) j ^ q / y i j
  let B := fun y : Y => fun i j =>
    ∏ h ∈ Finset.range n, y ((π^h) i) j ^ (q^h)
  have hconst (y : Y) (c : Fin 7 → U) : norm (fun i j => y i j / c j) = norm y := by
    funext i j
    exact div_div_div_cancel_right _ _ _
  have hnn (y : Y) : norm y ∈ T := hconst y (y i₀)
  have hL (y : Y) : L (norm y) = L y := by
    change norm (A (norm y)) = norm (A y)
    rw [← hconst (A y) (fun j => y i₀ j ^ q / y i₀ j)]
    apply congrArg norm
    funext i j
    unfold A norm
    rw [div_pow, div_div_div_comm]
  have hi (y : Y) : inv (norm y) = inv y := by
    change norm (B (norm y)) = norm (B y)
    rw [← hconst (B y) (fun j => ∏ h ∈ Finset.range n, y i₀ j ^ (q^h))]
    apply congrArg norm
    funext i j
    simp only [B, norm, div_pow, Finset.prod_div_distrib]
  have hBA (y : Y) : B (A y) = y ^ d := by
    funext i j
    let f := fun h : ℕ => y ((π^h) i) j ^ (q^h)
    calc
      B (A y) i j = ∏ h ∈ Finset.range n, f (h+1) / f h := by
        apply Finset.prod_congr rfl
        intro h _
        simp only [A, f, div_pow, ← pow_mul, pow_succ', Equiv.Perm.mul_apply]
      _ = f n / f 0 := Finset.prod_range_div f n
      _ = (y ^ d) i j := by
        change f n / f 0 = y i j ^ d
        simp only [f, hπ, Equiv.Perm.one_apply, pow_zero, pow_one, d,
          pow_sub _ hqn.le, div_eq_mul_inv]
  have hAB (y : Y) : A (B y) = B (A y) := by
    funext i j
    simp only [A, B, div_pow, Finset.prod_div_distrib, ← Finset.prod_pow, ← pow_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro h _
    rw [mul_comm (q^h) q, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ π h,
      ← pow_succ' π h]
  have hpow (y : Y) : norm (y ^ d) = norm y ^ d := by
    funext i j
    exact (div_pow (y i j) (y i₀ j) d).symm
  refine ⟨hd, hc, ?_, ?_⟩
  · intro y
    refine ⟨hnn y, hnn (A y), hnn (B y), ?_, ?_⟩
    · change L (norm (B y)) = _
      rw [hL]
      change norm (A (B y)) = _
      rw [hAB, hBA, hpow]
    · change inv (norm (A y)) = _
      rw [hi]
      change norm (B (A y)) = _
      rw [hBA, hpow]
  · intro x y
    funext i j
    have hxy (b : I) (k : Fin 7) : (x * y) b k = x b k * y b k := rfl
    simp only [L, norm, Pi.mul_apply, hxy, mul_pow, mul_div_mul_comm]

end Norm135

theorem Conjectures.LanglandsBridges.WildE7ThickTraitAndLangGerbe : (by
  classical
  exact
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
      (F : V ≃ₗ[ZMod 2] V) (q : V → ZMod 2)
      (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ x y, q (x+y) = q x + q y + B x y) →
      (∀ x y, B (F x) (F y) = B x y) →
      ∃ l : Module.Dual (ZMod 2) V,
        (∀ x, q (F x) + l (F x) = q x + l x) ∧
        ∀ (I : Type) [Fintype I] [Nonempty I] (d bound : I → ℕ)
      (g : ℕ) (R k : Type) [CommRing R] [IsDomain R] [Field k]
      (sp : R →+* k) (p : R) (L M : Type)
      [AddCommGroup L] [AddCommGroup M] (red : L →+ M)
      (can : L) (a : I → M) (P : I → ℕ → L),
      (∀ v, 0 < d v) → p ≠ 0 → sp p = 0 →
      (∀ v i, red (P v i) = a v) →
      ∀ θ : Module.Dual (ZMod 2) V → M,
      (∀ j : Module.Dual (ZMod 2) V, (∀ x, q (F x) + j (F x) = q x + j x) → θ j + θ j = red can) →
      Function.Surjective red →
      (∀ z : L, red z = 0 → ∃ x : L, red x = 0 ∧ x+x = z) →
      ∃ m : I → ℕ, (∀ v, bound v < m v ∧ Even (m v)) ∧
        let n := (∑ v, d v * m v)
        let w := (2:ℤ)*g-2+n
        let D := ∑ v, ∑ i ∈ Finset.range (m v), P v i
        0 < w ∧ (2:ℤ)*g-2 < 2*w ∧
        (∃ b : L, b+b = can + D) ∧
        ∀ v,
          let f := ∏ i ∈ Finset.range (m v),
            (Polynomial.X - Polynomial.C (p^(i+1)))
          f.Monic ∧ f.natDegree = m v ∧
          f.map sp = Polynomial.X ^ m v ∧
          Function.Injective (fun i : Fin (m v) => p^(i.val+1)) ∧
          ∀ i : Fin (m v), f.eval (p^(i.val+1)) = 0) ∧
    ∀ (I U : Type) [Fintype I] [CommGroup U]
      (i₀ : I) (π : Equiv.Perm I) (n a : ℕ),
      0 < n → 0 < a → π ^ n = 1 →
      let q := 3 ^ a
      let d := q ^ n - 1
      let Y := I → Fin 7 → U
      let norm := fun y : Y => fun i j => y i j / y i₀ j
      let L := fun y : Y => norm (fun i j => y (π i) j ^ q / y i j)
      let inv := fun y : Y => norm (fun i j =>
        ∏ h ∈ Finset.range n, y ((π^h) i) j ^ (q^h))
      let T := {y : Y | norm y = y}
      let K := {y : Y | y ∈ T ∧ L y = 1}
      0 < d ∧ Nat.Coprime d 3 ∧
      (∀ y, norm y ∈ T ∧ L y ∈ T ∧ inv y ∈ T ∧
        L (inv y) = norm y ^ d ∧ inv (L y) = norm y ^ d) ∧
      (∀ x y, L (x*y) = L x * L y) ∧
      (∀ y ∈ K, y^d = 1) ∧
      (Set.Finite {x : U | x^d = 1} → K.Finite) ∧
      (Function.Surjective (fun x : U => x ^ d) →
        (∀ t ∈ T, ∃ y ∈ T, L y = t) ∧
        ∀ (J : Type) [Group J] (e : J →* Y)
          (X : Type) (act : J →* Equiv.Perm X),
          let lift := fun g : J => {y : Y | y ∈ T ∧ L y = norm (e g)}
          (∀ g, (lift g).Nonempty) ∧
          (∀ g h x y, x ∈ lift g → y ∈ lift h → x*y ∈ lift (g*h)) ∧
          (∀ g x, x ∈ lift g → x⁻¹ ∈ lift (g⁻¹)) ∧
          (∀ g x z, x ∈ lift g → z ∈ K →
            ((1:J),z) * (g,x) = (g,x) * ((1:J),z)) ∧
          (∀ g x y, x ∈ lift g → y ∈ lift g →
            ∃! z : ↥K, z.val * x = y) ∧
          (∀ x y : X, ((∃ g : J, act g x = y) ↔
            ∃ g : J, ∃ t ∈ lift g, act g x = y)) ∧
          (∀ x : X, ∀ g : J, act g x = x → (lift g).Nonempty) ∧
          lift 1 = K)) := by
  classical
  constructor
  · intro V _ _ F q B hq hB
    obtain ⟨l,hfix,h⟩ := Thick135.first V F q B hq hB
    refine ⟨l,hfix,?_⟩
    intro I _ _ d bound g R k _ _ _ sp p L M _ _ red can a P hd hp hs hP θ hθ hr hhalf
    obtain ⟨m, hm, hw, hw', hb⟩ := h I d bound g R k sp p L M red can a P hd hp hs hP θ hθ hr hhalf
    exact ⟨m,hm,hw,hw',hb,fun v => Poly135.poly R k sp p hp hs (m v)⟩
  · intro I U _ _ i₀ π n a hn ha hπ q d Y norm L inv T K
    obtain ⟨hd,hco,hops,hmul⟩ := Norm135.first I U i₀ π n a hn ha hπ
    change ∀ x y : Y, L (x*y) = L x * L y at hmul
    have yy (i : I) (j : Fin 7) : (1:Y) i j = 1 := rfl
    have hunit : L 1 = 1 := by
      funext i j
      simp [L,norm,yy]
    have hI : inv 1 = 1 := by
      funext i j
      simp [inv,norm,yy]
    have nn (y : Y) : norm y ∈ T := (hops y).1
    have n1 : norm 1 = 1 := by funext i j; simp [norm,yy]
    have nm (x y : Y) : norm (x*y) = norm x * norm y := by
      funext i j
      simp only [norm, Pi.mul_apply]
      exact mul_div_mul_comm _ _ _ _
    have ni (x : Y) : norm x⁻¹ = (norm x)⁻¹ := by
      funext i j
      change (x i j)⁻¹ / (x i₀ j)⁻¹ = (x i j / x i₀ j)⁻¹
      simp [div_eq_mul_inv, mul_comm]
    have np (x : Y) : norm (x^d) = norm x ^ d := by
      funext i j
      exact (div_pow (x i j) (x i₀ j) d).symm
    have li (x : Y) : L x⁻¹ = (L x)⁻¹ := by
      apply mul_left_cancel (a:=L x)
      rw [← hmul, mul_inv_cancel, hunit, mul_inv_cancel]
    have tors (y : Y) (hy : y ∈ K) : y^d = 1 := by
      have h : inv (L y) = norm y ^ d := (hops y).2.2.2.2
      rw [hy.2, hI, show norm y = y from hy.1] at h
      exact h.symm
    refine ⟨hd,hco,hops,hmul,tors,?_,?_⟩
    · intro hfin
      have h7 : {v : Fin 7 → U | ∀ j, (v j)^d = 1}.Finite :=
        Set.Finite.pi' (t:=fun _ : Fin 7 => {x : U | x^d = 1}) fun _ => hfin
      have hY : {w : Y | ∀ i j, (w i j)^d = 1}.Finite :=
        Set.Finite.pi' (t:=fun _ : I => {v : Fin 7 → U | ∀ j, (v j)^d = 1}) fun _ => h7
      apply hY.subset
      intro y hy i j
      exact congrFun (congrFun (tors y hy) i) j
    intro hp
    have sur (t : Y) (ht : t ∈ T) : ∃ y ∈ T, L y = t := by
      choose v hv using hp
      let x : Y := fun i j => v (t i j)
      have hx : x ^ d = t := by funext i j; exact hv _
      refine ⟨inv x,(hops x).2.2.1,?_⟩
      have e : L (inv x) = norm x ^ d := (hops x).2.2.2.1
      rw [e, ← np, hx]
      exact ht
    refine ⟨sur, ?_⟩
    intro J _ e X act lift
    have nonemp (g : J) : (lift g).Nonempty := by
      obtain ⟨y,ht,he⟩ := sur _ (nn (e g))
      exact ⟨y,ht,he⟩
    refine ⟨nonemp,?_,?_,?_,?_,?_,fun _ g _ => nonemp g,?_⟩
    · rintro g h x y ⟨hx,hlx⟩ ⟨hy,hly⟩
      change norm x = x at hx
      change norm y = y at hy
      exact ⟨show norm (x*y) = x*y by rw [nm,hx,hy],
        by rw [hmul,hlx,hly,map_mul,nm]⟩
    · rintro g x ⟨hx,hlx⟩
      change norm x = x at hx
      exact ⟨show norm x⁻¹ = x⁻¹ by rw [ni,hx], by rw [li,hlx,map_inv,ni]⟩
    · intro g x z _ _
      exact Prod.ext (by simp) (mul_comm z x)
    · rintro g x y ⟨hx,hlx⟩ ⟨hy,hly⟩
      change norm x = x at hx
      change norm y = y at hy
      have hK : y*x⁻¹ ∈ K := ⟨show norm (y*x⁻¹) = y*x⁻¹ by rw [nm,ni,hx,hy],
        by rw [hmul,li,hly,hlx,mul_inv_cancel]⟩
      refine ⟨⟨_,hK⟩,inv_mul_cancel_right _ _,?_⟩
      intro z hz
      apply Subtype.ext
      change z.val = y*x⁻¹
      rw [← hz,mul_inv_cancel_right]
    · intro x y
      constructor
      · rintro ⟨g,hg⟩
        obtain ⟨t,ht⟩ := nonemp g
        exact ⟨g,t,ht,hg⟩
      · rintro ⟨g,_,_,hg⟩
        exact ⟨g,hg⟩
    · unfold lift K
      rw [map_one,n1]
