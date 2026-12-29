import Mathlib

namespace CompactElevation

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

end CompactElevation

theorem Conjectures.LanglandsBridges.MovingE8CompactImagesAndDeletion : (by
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
        ∀ (k₀ : ℕ), 1 ≤ k₀ →
          let M := fun r : ℕ => 4 * k₀ + 3 * r
          let V := fun r : ℕ => I (k₀ + r) → K
          let cut := fun (r : ℕ) (x : V (r + 1)) =>
            fun u : X (k₀ + r) => x (split (k₀ + r) u)
          ∀ (C : Bool → ∀ r, Submodule K (V r))
            (Cart : ∀ r, Submodule K (V r)),
            (∀ p, C p 0 = ⊤) →
            (∀ (p : Bool) (r : ℕ) (x y : V (r + 1)),
              (∀ j : J, (fun i => cut r x (i,j)) ∈ C p r) →
              cut r y = (Ω (k₀ + r)).mulVec (cut r x) -
                ((2 : K) / 3 * (M r : K)) • cut r x →
              y ∈ C p (r + 1)) →
            (∀ (r : ℕ) (x : V (r + 1)), x ∈ Cart (r + 1) →
              (∀ j : J, (fun i => cut r x (i,j)) ∈ Cart r) ∧
              (Ω (k₀ + r)).mulVec (cut r x) =
                (4 * ((k₀ + r : ℕ) : K)) • cut r x) →
            ∀ s : ℕ,
              (∀ p : Bool, Cart s ≤ C p s ∧ (¬ (3 ∣ k₀) → C p s = ⊤)) ∧
              ∀ (c : ℕ), s + 1 ≤ c →
                ∀ (W Z U D : Type)
                  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
                  [AddCommGroup U] [Module K U] [AddCommGroup D] [Module K D]
                  (P : W →ₗ[K] V s) (rest : Z →ₗ[K] U)
                  (comp : Module.Dual K (V s) →ₗ[K] Z)
                  (test : Z →ₗ[K] Module.Dual K W) (inc : D →ₗ[K] K),
                  LinearMap.range P = C true s →
                  (2 * s < 2 * c → Subsingleton D) →
                  (∀ q : Module.Dual K (V s), test (comp q) = q.comp P) →
                  (∀ z ∈ LinearMap.ker rest, ∃ h : W →ₗ[K] D, test z = inc.comp h) →
                  ∀ q : Module.Dual K (V s),
                    ((¬ (3 ∣ k₀) ∧ q ≠ 0) ∨ ∃ v ∈ Cart s, q v ≠ 0) →
                    rest (comp q) ≠ 0) := by
  classical
  intro K _ _ I J _ _ _ _ split X Mat Ω data k₀ hk M V cut C Cart base step cart
  have result (s : ℕ) (p : Bool) : Cart s ≤ C p s ∧ (¬ 3 ∣ k₀ → C p s = ⊤) := by
    induction s with
    | zero => simp [base]
    | succ s ih =>
      let α : K := 2 / 3 * (M s : K)
      constructor
      · intro x hx
        obtain ⟨hc,eig⟩ := cart s x hx
        let β : K := 4 * ((k₀ + s : ℕ) : K) - α
        have nz : β ≠ 0 := by
          have h : β = ((4*k₀ + 6*s : ℕ) : K) / 3 := by
            unfold β α M
            push_cast
            ring
          rw [h]
          exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)
        apply (Submodule.smul_mem_iff _ nz).mp
        apply step p s x (β • x) (fun j => ih.1 (hc j))
        rw [eig,←sub_smul]
        rfl
      · intro nd
        let L : Module.End K (X (k₀+s) → K) :=
          Matrix.toLin' (Ω (k₀+s)) - α • LinearMap.id
        have hi : Function.Injective L := by
          apply LinearMap.ker_eq_bot.mp
          apply LinearMap.ker_eq_bot'.mpr
          intro w hw
          change (Ω (k₀+s)).mulVec w - α • w = 0 at hw
          exact CompactElevation.eigZero _ (data _ (by omega)) (M s)
            (by unfold M;omega) w (sub_eq_zero.mp hw)
        apply top_unique
        intro y _
        obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hi (cut s y)
        let x : V (s+1) := fun i => w ((split (k₀+s)).symm i)
        have cx : cut s x = w := by
          funext u
          exact congrArg w ((split (k₀+s)).symm_apply_apply u)
        apply step p s x y
        · intro j
          rw [ih.2 nd]
          exact Submodule.mem_top
        · rw [cx]
          exact hw.symm
  intro s
  refine ⟨result s,?_⟩
  intro c hc W Z U D _ _ _ _ _ _ _ _ P rest comp test inc ran ss agree factor q hq hzero
  have : Subsingleton D := ss (by omega)
  obtain ⟨h,hh⟩ := factor (comp q) (LinearMap.mem_ker.mpr hzero)
  rw [agree] at hh
  have kill (x : V s) (hx : x ∈ C true s) : q x = 0 := by
    rw [←ran] at hx
    obtain ⟨w,rfl⟩ := hx
    change q.comp P w = 0
    rw [hh,LinearMap.comp_apply,show h w = 0 from Subsingleton.elim _ _,map_zero]
  rcases hq with ⟨nd,ne⟩ | ⟨x,hx,ne⟩
  · exact ne (LinearMap.ext fun x => kill x (by rw [(result s true).2 nd];exact Submodule.mem_top))
  · exact ne (kill x ((result s true).1 hx))
