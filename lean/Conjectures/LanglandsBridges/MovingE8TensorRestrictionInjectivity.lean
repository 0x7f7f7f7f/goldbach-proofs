import Mathlib

namespace TensorElevation

variable {K X : Type} [Field K] [Fintype X]

lemma minCoord (h : X → ℤ) (x : X → K) (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, x j ≠ 0 → h i ≤ h j := by
  classical
  let s := Finset.univ.filter fun i => x i ≠ 0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj,hm⟩ := s.exists_min_image h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact ⟨j,(Finset.mem_filter.mp hj).2,fun k hk =>
    hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩

lemma below (h : X → ℤ) (x : X → K) (A : Matrix X X K)
    (ha : ∀ i j, A i j ≠ 0 → h j < h i) (i : X)
    (hi : ∀ j, x j ≠ 0 → h i ≤ h j) : A.mulVec x i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : x j = 0
  · exact mul_eq_zero_of_right _ hj
  · exact mul_eq_zero_of_left (by_contra fun hn => (hi j hj).not_gt (ha i j hn)) _

/-- Choose an eigenvector maximizing the lowest occupied height. Every
strictly raising operator commuting with Ω must kill such a vector. -/
lemma eigZero [DecidableEq X] [CharZero K] (Ω : Matrix X X K)
    (structureΩ : ∃ (h l d : X → ℤ) (R : Matrix X X K) (E F : Fin 120 → Matrix X X K),
      (∀ i j, R i j ≠ 0 → l j < l i) ∧
      (∀ a i j, E a i j ≠ 0 → h j < h i) ∧
      (∀ a, E a * Ω = Ω * E a) ∧
      Ω = Matrix.diagonal (fun i => (d i : K)) + R + ∑ a, F a * E a)
    (m : ℕ) (hm : ¬ 3 ∣ m) (x : X → K)
    (hx : Ω.mulVec x = ((2 : K)/3 * (m : K)) • x) : x = 0 := by
  classical
  by_contra xn
  obtain ⟨h,l,d,R,E,F,hr,he,hc,eq⟩ := structureΩ
  let α : K := 2/3 * (m : K)
  let s := Finset.univ.filter fun i => ∃ y : X → K,
    Ω.mulVec y = α • y ∧ y i ≠ 0 ∧ ∀ j, y j ≠ 0 → h i ≤ h j
  obtain ⟨i,xi,im⟩ := minCoord h x xn
  obtain ⟨t,ht,top⟩ := s.exists_max_image h
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,xi,im⟩⟩
  obtain ⟨y,hy,yt,ty⟩ := (Finset.mem_filter.mp ht).2
  have kill (a : Fin 120) : (E a).mulVec y = 0 := by
    by_contra nz
    have raised : Ω.mulVec ((E a).mulVec y) = α • (E a).mulVec y := by
      rw [Matrix.mulVec_mulVec,←hc,←Matrix.mulVec_mulVec,hy,Matrix.mulVec_smul]
    obtain ⟨j,nj,mj⟩ := minCoord h _ nz
    have jt := top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,raised,nj,mj⟩)
    exact nj (below h y _ (he a) j (fun u hu => jt.trans (ty u hu)))
  obtain ⟨j,nj,mj⟩ := minCoord l y (fun e => yt (by rw [e];rfl))
  have lower := below l y R hr j mj
  have vanish : (∑ a, F a * E a).mulVec y = 0 := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun a _ => by rw [←Matrix.mulVec_mulVec,kill,Matrix.mulVec_zero]
  rw [eq,Matrix.add_mulVec,vanish,add_zero,Matrix.add_mulVec] at hy
  have e := congrFun hy j
  rw [Pi.add_apply,lower,add_zero,Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at e
  have val : (d j : K) = α := mul_right_cancel₀ nj e
  have hv : (3 : K) * (d j : K) = 2 * (m : K) := by
    rw [val]
    unfold α
    ring
  have hℤ : (3 : ℤ) * d j = 2 * (m : ℤ) := by exact_mod_cast hv
  omega

end TensorElevation

theorem Conjectures.LanglandsBridges.MovingE8TensorRestrictionInjectivity : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K]
      (I : ℕ → Type) (J : Type)
      [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)] [Fintype J] [DecidableEq J]
      (split : ∀ m : ℕ, (I m × J) ≃ I (m + 1)),
      let X := fun m : ℕ => I m × J
      let Mat := fun m : ℕ => Matrix (X m) (X m) K
      ∀ Ω : ∀ m, Mat m,
        (∀ m : ℕ, 1 ≤ m →
          ∃ (h l d : X m → ℤ) (R : Mat m) (E F : Fin 120 → Mat m),
            (∀ i j, R i j ≠ 0 → l j < l i) ∧
            (∀ a i j, E a i j ≠ 0 → h j < h i) ∧
            (∀ a, E a * Ω m = Ω m * E a) ∧
            Ω m = Matrix.diagonal (fun i => (d i : K)) + R + ∑ a, F a * E a) →
        ∀ (T : Type) [AddCommGroup T] [Module K T]
          (Y Z : ℕ → Type)
          [∀ m, AddCommGroup (Y m)] [∀ m, Module K (Y m)]
          [∀ m, AddCommGroup (Z m)] [∀ m, Module K (Z m)]
          (a : ∀ m, (I m → K) →ₗ[K] Y m)
          (b : ∀ l, T →ₗ[K] Z l)
          (v : T →ₗ[K] (I 2 → K)),
          Function.Injective (a 1) → Function.Injective v →
          (∀ m : ℕ, 1 ≤ m → ∀ x : I (m + 1) → K, a (m + 1) x = 0 →
            ∀ j : J, a m (fun i =>
              (Ω m).mulVec (fun z => x (split m z)) (i,j) -
                ((2 : K) / 3 * (3 * (m : K) + 1)) * x (split m (i,j))) = 0) →
          (∀ t : T, b 0 t = 0 → a 2 (v t) = 0) →
          (∀ l : ℕ, ∀ t : T, b (l + 1) t = 0 →
            b l (((8 + 6 * (l : K)) - (7 + 5 * (l : K))) • t) = 0) →
          (∀ m : ℕ, 1 ≤ m → Function.Injective (a m)) ∧
          (∀ l : ℕ, Function.Injective (b l))) := by
  classical
  intro K _ _ I J _ _ _ _ split X Mat Ω data T _ _ Y Z _ _ _ _ a b v ha hv step base down
  have inj (m : ℕ) (hm : 1 ≤ m) : Function.Injective (a m) := by
    induction m,hm using Nat.le_induction with
    | base => exact ha
    | succ m hm ih =>
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      let y := fun u : X m => x (split m u)
      have eig : (Ω m).mulVec y = ((2 : K) / 3 * ((3*m+1 : ℕ) : K)) • y := by
        funext u
        obtain ⟨i,j⟩ := u
        have h := ih ((step m hm x hx j).trans (map_zero (a m)).symm)
        have he := sub_eq_zero.mp (congrFun h i)
        simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
        exact he
      have yz := TensorElevation.eigZero _ (data m hm) _ (by omega) y eig
      funext i
      obtain ⟨u,rfl⟩ := (split m).surjective i
      exact congrFun yz u
  refine ⟨inj,?_⟩
  intro l
  induction l with
  | zero =>
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    exact hv ((inj 2 (by decide) ((base t ht).trans (map_zero _).symm)).trans (map_zero _).symm)
  | succ l ih =>
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro t ht
    have h := ih ((down l t ht).trans (map_zero _).symm)
    have ne : ((8 + 6 * (l : K)) - (7 + 5 * (l : K))) ≠ 0 := by
      rw [show (8 + 6 * (l : K)) - (7 + 5 * (l : K)) = (l : K)+1 by ring,
        ←Nat.cast_add_one]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (smul_eq_zero_iff_right ne).mp h
