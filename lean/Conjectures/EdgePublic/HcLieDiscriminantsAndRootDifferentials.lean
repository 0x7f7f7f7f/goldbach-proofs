import Mathlib

section
open scoped Classical in
private theorem hcb17p0 : ((∀ (F : Type) [Field F] (d : ℕ)
      (α : (Fin d → F) →ₗ[F] F) (h : Fin d → F),
      ((2:F)≠0 → α h=2 → α≠0) ∧
      (∀ i j : Fin d, i≠j → ∃ y : Fin d → F, y i-y j≠0))) := by
  classical
  intro F _ d α h
  refine ⟨?_,?_⟩
  · intro h2 he h0
    exact h2 (he.symm.trans (by rw [h0]; rfl))
  · intro i j h
    exact ⟨fun k => if i=k then 1 else 0,by simp [h]⟩
end

section
open scoped Classical in
private theorem hcb17p1 : ((∀ (F : Type) [Field F] [CharP F 2],
      let sl := fun a b c : F => (!![a,b;c,-a] : Matrix (Fin 2) (Fin 2) F)
      let rep := fun a b c : F => (!![0,c,-b;0,2*a,0;0,0,-2*a] : Matrix (Fin 3) (Fin 3) F)
      (∀ a:F, a-(-a)=0) ∧
      (∀ a b c x y z:F,
        let Y := sl a b c
        let X := sl x y z
        Y*(Y*X-X*Y)-(Y*X-X*Y)*Y=0 ∧
          (rep a b c)^2=0 ∧ (rep a b c).charpoly.coeff 1=0) ∧
      ∃ Y : Matrix (Fin 2) (Fin 2) F,
        let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F := fun ij kl =>
          Y ij.1 kl.1*(if kl.2=ij.2 then 1 else 0)-(if ij.1=kl.1 then 1 else 0)*Y kl.2 ij.2
        A.charpoly.coeff 2≠0)) := by
  classical
  intro F _ _ sl rep
  refine ⟨fun a => by rw [CharTwo.neg_eq,sub_self],?_,?_⟩
  · intro a b c x y z Y X
    have eq : Y*X-X*Y = (b*z-y*c) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X,Y,sl,CharTwo.neg_eq]
      all_goals first | ring1 | rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add];ring_nf;simp [CharTwo.two_eq_zero]
    refine ⟨?_,?_,?_⟩
    · rw [eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,sub_self]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rep,pow_two,Matrix.mul_apply,Fin.sum_univ_three,CharTwo.two_eq_zero]
    have upper : (rep a b c).IsUpperTriangular := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all only [id_eq,rep] <;> first | rfl | contradiction
    rw [Matrix.charpoly_of_isUpperTriangular _ upper,Fin.prod_univ_three]
    simp [rep,CharTwo.two_eq_zero,Polynomial.coeff_mul_X]
  let d : Fin 2 → F := ![0,1]
  refine ⟨Matrix.diagonal d,?_⟩
  intro A
  have eq : A = Matrix.diagonal (fun ij : Fin 2 × Fin 2 => d ij.1 - d ij.2) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i = k <;> by_cases h' : j = l <;>
      simp [A,Matrix.diagonal_apply,h,h',Ne.symm,eq_comm]
  rw [eq,Matrix.charpoly_diagonal,Fintype.prod_prod_type]
  have hpoly (x : Polynomial F) : x * (x+1) * ((x-1)*x) = x^4 - x^2 := by ring
  simp [Fin.prod_univ_two,d,hpoly,Polynomial.coeff_X_pow]
end

section
open scoped Classical in
private theorem hcb17p2 : ((∀ (F : Type) [Field F] [Infinite F] (m r n : ℕ)
      (d : Fin m → (Fin r → F) →ₗ[F] F)
      (A : (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F)
      (t : (Fin r → F) →ₗ[F] (Fin n → F))
      (e : Fin n ≃ Fin r ⊕ Fin m),
      let D := fun x => (A x).charpoly.coeff r
      (∀ i, d i≠0) →
      (∀ x i, A (t x) i i=Sum.elim (fun _ => 0) (fun j => d j x) (e i)) →
      (∀ x i j, j < i → A (t x) i j=0) →
      (∀ c:F, ∀ x, D (c • x)=c^m*D x) ∧
      (∃ x, D (t x)≠0) ∧
      (∀ x y, (∀ i j, j < i → A y i j=0) →
        (∀ i, A y i i=A (t x) i i) → D y=∏ j, -d j x) ∧
      (∀ x, (D (t x)≠0 ↔ ∀ i, d i x≠0)) ∧
      (m=0 → ∀ x, D x=1) ∧
      (∀ x, (Function.Surjective (fun y : (Fin r → F) × (Fin m → F) =>
        (y.1,fun j => d j x*y.2 j)) ↔ ∀ j, d j x≠0)))) := by
  classical
  intro F _ _ m r n d A t e D hd hdiag hup
  have hcard : Fintype.card (Fin n) = r+m := by
    rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hpoly (x : Fin r → F) (y : Fin n → F)
      (h : ∀ i j, j < i → A y i j=0) (he : ∀ i, A y i i=A (t x) i i) :
      D y = ∏ j, -d j x := by
    let b : Fin r ⊕ Fin m → F := Sum.elim (fun _ => 0) (fun j => d j x)
    have hp : (A y).charpoly =
        (Polynomial.X : Polynomial F)^r *
        ∏ j, (Polynomial.X - Polynomial.C (d j x)) := by
      rw [Matrix.charpoly_of_isUpperTriangular _ (fun i j hij => h i j hij)]
      calc
        _ = ∏ i, (Polynomial.X - Polynomial.C (b i)) :=
          Fintype.prod_equiv e _ _ (fun i => by rw [he,hdiag])
        _ = _ := by rw [Fintype.prod_sum_type]; simp [b]
    unfold D
    rw [hp,Polynomial.coeff_X_pow_mul']
    simp [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod]
  have hi (x : Fin r → F) : D (t x) ≠ 0 ↔ ∀ i, d i x ≠ 0 := by
    rw [hpoly x (t x) (hup x) (fun _ => rfl)]
    simp [Finset.prod_ne_zero_iff]
  refine ⟨?_,?_,hpoly,hi,?_,?_⟩
  · intro c x
    have hm : m ≤ Fintype.card (Fin n) := by omega
    have hco (M : Matrix (Fin n) (Fin n) F) :=
      Matrix.charpoly_coeff_eq_sum_minors M m hm
    rw [show Fintype.card (Fin n) - m = r by omega] at hco
    unfold D
    rw [map_smul,hco,hco,mul_left_comm (c^m),Finset.mul_sum (a := c^m)]
    refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
    intro s hs
    rw [Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,Matrix.det_smul,Fintype.card_coe,
      (Finset.mem_powersetCard.mp hs).2]
  · have hx (i) : ∃ x, d i x ≠ 0 := by
      by_contra! h
      exact hd i (LinearMap.ext h)
    obtain ⟨x,h⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists d hx
    exact ⟨x,(hi x).mpr h⟩
  · intro hm x
    simpa [Polynomial.leadingCoeff,hcard,hm,D] using (A x).charpoly_monic.leadingCoeff
  · intro x
    constructor
    · intro h j hj
      obtain ⟨y,hy⟩ := h (0,fun _ => 1)
      have he := congrFun (congrArg Prod.snd hy) j
      change d j x*y.2 j = 1 at he
      simp [hj] at he
    · intro h y
      refine ⟨(y.1,fun j => y.2 j / d j x),?_⟩
      exact Prod.ext rfl (funext fun j => mul_div_cancel₀ _ (h j))
end

section
open scoped Classical in
private theorem hcb17p3 : ((∀ (G F L T Y : Type) [Group G] [Field F] [MulAction G L]
      [TopologicalSpace L] [TopologicalSpace Y] (m r : ℕ)
      (π:Y → L) (Z:Set Y) (denseSet:Set L) (D:L → F)
      (d:Fin m → T → F) (b:T → (Fin r → F) → L)
      (step:Fin r → F → G) (pos:Fin r → Fin m),
      IsClosedMap π → IsClosed Z → Dense denseSet → denseSet ⊆ π '' Z →
      (∀ z∈Z, ∃ g:G, ∃ t x, π z=g • b t x) →
      (∀ g:G, ∀ y, D (g • y)=D y) → (∀ t x, D (b t x)=∏ i, -d i t) →
      (∀ t (x : Fin r → F) (i : Fin r), (∀ j, j < i → x j=0) → ∀ c:F, ∃ y:Fin r → F,
        step i c • b t x=b t y ∧ (∀ j, j < i → y j=0) ∧ y i=x i-c*d (pos i) t) →
      (∀ y, ∃ g:G, ∃ t x, y=g • b t x) ∧
      ∀ y, (D y≠0 ↔ ∃ g:G, ∃ t, y=g • b t 0 ∧ ∀ i, d i t≠0))) := by
  classical
  intro G F L T Y _ _ _ _ _ m r π Z denseSet D d b step pos hπ hZ hd hsub hrep hinv hD hstep
  have cover (y : L) : ∃ g : G, ∃ t x, y = g • b t x := by
    obtain ⟨z,hz,rfl⟩ := closure_minimal hsub (hπ Z hZ) (hd y)
    exact hrep z hz
  refine ⟨cover,?_⟩
  intro y
  constructor
  · intro hreg
    obtain ⟨g,t,x,hy⟩ := cover y
    rw [hy,hinv,hD] at hreg
    have hne (i : Fin m) : d i t ≠ 0 := by
      intro hz
      exact hreg (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz]))
    have aux (n : ℕ) (hn : n ≤ r) :
        ∃ k : G, ∃ u, y = k • b t u ∧ ∀ j : Fin r, j.val < n → u j = 0 := by
      induction n with
      | zero => exact ⟨g,x,hy,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
      | succ n ih =>
        obtain ⟨k,u,hk,hu⟩ := ih (by omega)
        let i : Fin r := ⟨n,hn⟩
        let c := u i / d (pos i) t
        obtain ⟨v,hv,hlt,hval⟩ := hstep t u i (fun j hj => hu j hj) c
        refine ⟨k * (step i c)⁻¹,v,?_,?_⟩
        · rw [← hv,mul_smul,inv_smul_smul,hk]
        · intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
          · exact hlt j h
          · have he : j = i := Fin.ext h
            rw [he,hval,show c * d (pos i) t = u i from div_mul_cancel₀ _ (hne _),sub_self]
    obtain ⟨k,u,hk,hu⟩ := aux r le_rfl
    have hu0 : u = 0 := funext fun j => hu j j.isLt
    exact ⟨k,t,by rwa [hu0] at hk,hne⟩
  · rintro ⟨g,t,hy,hne⟩
    rw [hy,hinv,hD]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (hne i))
end

section
open scoped Classical in
private theorem hcb17p4 : (∀ (G F A : Type) [Group G] [Field F] [CommRing A] [Algebra F A]
      [Algebra A F] [IsScalarTower F A F] [Algebra.FinitePresentation F A]
      (T Z : Subgroup G) (dim : Set G → ℕ) (r : ℕ),
      let tangent := Module.finrank F (Derivation F A F)
      T ≤ Z → dim T = r → r ≤ dim Z → dim Z ≤ tangent →
      (Algebra.Smooth F A ↔ dim Z = tangent) → (T < Z → dim T < dim Z) →
      (Derivation F A F ≃ₗ[F] (Fin r → F)) →
      tangent = r ∧ Algebra.Smooth F A ∧ Z = T) := by
  classical
  intro G F A _ _ _ _ _ _ _ T Z dim r tangent hT ht hr hd hs hlt e
  have h : tangent = r := e.finrank_eq.trans (by simp)
  have hz := le_antisymm hd (h.le.trans hr)
  refine ⟨h, hs.mpr hz, ?_⟩
  by_contra hne
  have hl := hlt (lt_of_le_of_ne hT (Ne.symm hne))
  omega
end

theorem Conjectures.EdgePublic.HcLieDiscriminantsAndRootDifferentials : (by
  classical
  exact ((∀ (F : Type) [Field F] (d : ℕ)
      (α : (Fin d → F) →ₗ[F] F) (h : Fin d → F),
      ((2:F)≠0 → α h=2 → α≠0) ∧
      (∀ i j : Fin d, i≠j → ∃ y : Fin d → F, y i-y j≠0)) ∧
    (∀ (F : Type) [Field F] [CharP F 2],
      let sl := fun a b c : F => (!![a,b;c,-a] : Matrix (Fin 2) (Fin 2) F)
      let rep := fun a b c : F => (!![0,c,-b;0,2*a,0;0,0,-2*a] : Matrix (Fin 3) (Fin 3) F)
      (∀ a:F, a-(-a)=0) ∧
      (∀ a b c x y z:F,
        let Y := sl a b c
        let X := sl x y z
        Y*(Y*X-X*Y)-(Y*X-X*Y)*Y=0 ∧
          (rep a b c)^2=0 ∧ (rep a b c).charpoly.coeff 1=0) ∧
      ∃ Y : Matrix (Fin 2) (Fin 2) F,
        let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F := fun ij kl =>
          Y ij.1 kl.1*(if kl.2=ij.2 then 1 else 0)-(if ij.1=kl.1 then 1 else 0)*Y kl.2 ij.2
        A.charpoly.coeff 2≠0) ∧
    (∀ (F : Type) [Field F] [Infinite F] (m r n : ℕ)
      (d : Fin m → (Fin r → F) →ₗ[F] F)
      (A : (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F)
      (t : (Fin r → F) →ₗ[F] (Fin n → F))
      (e : Fin n ≃ Fin r ⊕ Fin m),
      let D := fun x => (A x).charpoly.coeff r
      (∀ i, d i≠0) →
      (∀ x i, A (t x) i i=Sum.elim (fun _ => 0) (fun j => d j x) (e i)) →
      (∀ x i j, j < i → A (t x) i j=0) →
      (∀ c:F, ∀ x, D (c • x)=c^m*D x) ∧
      (∃ x, D (t x)≠0) ∧
      (∀ x y, (∀ i j, j < i → A y i j=0) →
        (∀ i, A y i i=A (t x) i i) → D y=∏ j, -d j x) ∧
      (∀ x, (D (t x)≠0 ↔ ∀ i, d i x≠0)) ∧
      (m=0 → ∀ x, D x=1) ∧
      (∀ x, (Function.Surjective (fun y : (Fin r → F) × (Fin m → F) =>
        (y.1,fun j => d j x*y.2 j)) ↔ ∀ j, d j x≠0))) ∧
    (∀ (G F L T Y : Type) [Group G] [Field F] [MulAction G L]
      [TopologicalSpace L] [TopologicalSpace Y] (m r : ℕ)
      (π:Y → L) (Z:Set Y) (denseSet:Set L) (D:L → F)
      (d:Fin m → T → F) (b:T → (Fin r → F) → L)
      (step:Fin r → F → G) (pos:Fin r → Fin m),
      IsClosedMap π → IsClosed Z → Dense denseSet → denseSet ⊆ π '' Z →
      (∀ z∈Z, ∃ g:G, ∃ t x, π z=g • b t x) →
      (∀ g:G, ∀ y, D (g • y)=D y) → (∀ t x, D (b t x)=∏ i, -d i t) →
      (∀ t (x : Fin r → F) (i : Fin r), (∀ j, j < i → x j=0) → ∀ c:F, ∃ y:Fin r → F,
        step i c • b t x=b t y ∧ (∀ j, j < i → y j=0) ∧ y i=x i-c*d (pos i) t) →
      (∀ y, ∃ g:G, ∃ t x, y=g • b t x) ∧
      ∀ y, (D y≠0 ↔ ∃ g:G, ∃ t, y=g • b t 0 ∧ ∀ i, d i t≠0)) ∧
    ∀ (G F A : Type) [Group G] [Field F] [CommRing A] [Algebra F A]
      [Algebra A F] [IsScalarTower F A F] [Algebra.FinitePresentation F A]
      (T Z : Subgroup G) (dim : Set G → ℕ) (r : ℕ),
      let tangent := Module.finrank F (Derivation F A F)
      T ≤ Z → dim T = r → r ≤ dim Z → dim Z ≤ tangent →
      (Algebra.Smooth F A ↔ dim Z = tangent) → (T < Z → dim T < dim Z) →
      (Derivation F A F ≃ₗ[F] (Fin r → F)) →
      tangent = r ∧ Algebra.Smooth F A ∧ Z = T)) := by
  exact ⟨hcb17p0, hcb17p1, hcb17p2, hcb17p3, hcb17p4⟩
