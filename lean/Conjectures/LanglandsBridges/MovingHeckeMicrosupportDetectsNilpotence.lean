import Mathlib

private theorem permExtreme {I : Type} [Fintype I] [DecidableEq I]
    (a m : I → ℤ) (w : Equiv.Perm I → ℚ) (wn : ∀ g, 0 ≤ w g)
    (ws : ∑ g, w g = 1) (wm : ∀ i, (m i : ℚ) = ∑ g, w g * (a (g i) : ℚ))
    (e : ∑ i, (a i : ℚ) * a i = ∑ i, (m i : ℚ) * a i) : m = a := by
  let b := fun i => (a i : ℚ)
  let loss := fun g : Equiv.Perm I => ∑ i, (b (g i)-b i)^2
  have nn (g) : 0 ≤ loss g := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ee (g : Equiv.Perm I) : loss g =
      2 * (∑ i, b i*b i) - 2 * (∑ i, b (g i)*b i) := by
    have t := Equiv.sum_comp g (fun i => b i*b i)
    dsimp only [loss]
    simp_rw [show ∀ x y : ℚ, (x-y)^2 = x*x + y*y - 2*(x*y) from fun x y => by ring]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,t,← Finset.mul_sum]
    ring
  have h : (∑ g, w g * (∑ i, b (g i)*b i)) = ∑ i, b i*b i := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,b,← wm]
    exact e.symm
  have z : (∑ g, w g * loss g) = 0 := by
    simp only [ee,mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,ws,one_mul]
    simp_rw [mul_left_comm (w _) 2]
    rw [← Finset.mul_sum,h,sub_self]
  have ez := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => mul_nonneg (wn g) (nn g))).mp z
  funext i
  suffices (m i : ℚ) = (a i : ℚ) by exact_mod_cast this
  rw [wm]
  calc
    _ = ∑ g, w g * (a i : ℚ) := by
      apply Finset.sum_congr rfl
      intro g hg
      rcases mul_eq_zero.mp (ez g hg) with hw|hl
      · rw [hw,zero_mul,zero_mul]
      · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b (g j)-b j))).mp hl i (Finset.mem_univ _)
        exact congrArg (w g * ·) (sub_eq_zero.mp (sq_eq_zero_iff.mp h1))
    _ = _ := by rw [← Finset.sum_mul,ws,one_mul]

private theorem rationalLeg {I : Type} [Fintype I] (h : I → ℂ) (d : ℕ)
    (hd : 0 < d) (i : I) (hi : h i ≠ 0) :
    ∃ (l : ℂ →ₗ[ℚ] ℚ) (a : I → ℤ),
      (∀ j, l (h j) = (a j : ℚ) ∧ (d : ℤ) ∣ a j) ∧ a ≠ 0 := by
  classical
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hi
  let N := ∏ j, (f (h j)).den
  have np : 0 < N := Finset.prod_pos fun j _ => Rat.den_pos _
  have dv (j : I) : (f (h j)).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose b hb using dv
  let l := ((d : ℚ) * N) • f
  let a := fun j => (d:ℤ) * (b j : ℤ) * (f (h j)).num
  have eq (j : I) : l (h j) = (a j : ℚ) := by
    dsimp only [l,a,LinearMap.smul_apply,smul_eq_mul]
    rw [hb j]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  refine ⟨l,a,fun j => ⟨eq j, dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩,?_⟩
  intro hz
  have nz : l (h i) ≠ 0 := mul_ne_zero (by positivity) hf
  exact nz (by rw [eq,hz]; simp)

set_option maxHeartbeats 1380000 in
theorem Conjectures.LanglandsBridges.MovingHeckeMicrosupportDetectsNilpotence : (by
  classical
  exact
    ∀ (n d : ℕ) (Y : Type) [TopologicalSpace Y] (U : Set Y),
      0 < n → 0 < d → Dense U →
      let I := Fin n
      let R := Matrix I I ℂ
      let D := fun m : I → ℤ => Matrix.diagonal (fun i => (m i : ℂ))
      let F := LaurentSeries ℂ
      let W := I → F
      let integral : Set W := {v | ∀ i (j : ℤ), (j < 0 → (v i).coeff j = 0)}
      let scale := fun (m : I → ℤ) (v : W) (i : I) =>
        (HahnSeries.single (m i) (1 : ℂ) : F) * v i
      let lattice := fun m : I → ℤ => (scale m) '' integral
      let bounded := fun (m a : I → ℤ) =>
        ∃ w : Equiv.Perm I → ℚ, (∀ g, 0 ≤ w g) ∧ (∑ g, w g) = 1 ∧
          ∀ i, (m i : ℚ) = ∑ g, w g * (a (g i) : ℚ)
      ∀ (A : Y → R) (h : Y → I → ℂ),
        Continuous (fun y => (A y)^n) →
        (∀ y ∈ U, (A y).charpoly =
          ∏ i, (Polynomial.X - Polynomial.C (h y i))) →
        (∀ y ∈ U, ∀ (l : ℂ →ₗ[ℚ] ℚ) (a : I → ℤ),
          ((∀ i, l (h y i) = (a i : ℚ) ∧ (d : ℤ) ∣ a i) → a ≠ 0 →
            let leg := ∑ i, (a i : ℂ) * h y i
            ∃ (Z : Type) (o : Z) (L : Z → Set W)
              (P : Type) (p : P) (out : WithTop ℕ)
              (beta atPoint away : P → ℤ → ℕ)
              (k : ℕ) (rank mult : Fin k → ℕ),
              let stationary := fun z : Z =>
                ∃ (m : I → ℤ) (u : W ≃ₗ[F] W) (N : R),
                  bounded m a ∧ N^n = 0 ∧ Commute (D m) N ∧
                  leg = Matrix.trace (D m * (Matrix.diagonal (h y) + N)) ∧
                  (∀ v, (u v ∈ integral ↔ v ∈ integral)) ∧
                  (∀ b : I → ℤ, ((∀ i j, (h y i = h y j → b i = b j)) →
                    ∀ v, u (scale b v) = scale b (u v))) ∧
                  L z = u '' lattice m
              let vec := fun b : ℕ => Fin b → ℂ
              Function.Injective L ∧ L o = lattice a ∧
              (leg ≠ 0 → out = 0) ∧
              (∀ t j, (0 < away t j → ∃ z, z ≠ o ∧ stationary z)) ∧
              (∃ i, 0 < rank i ∧ 0 < mult i) ∧
              ((∀ z, (stationary z → z = o)) →
                (∀ t j, (j ≠ 0 → atPoint t j = 0)) ∧
                atPoint p 0 = ∑ i, rank i * mult i) ∧
              (∀ t j,
                ∃ (a₁ : vec (away t j) →ₗ[ℂ] vec (beta t j))
                  (a₂ : vec (beta t j) →ₗ[ℂ] vec (atPoint t j))
                  (a₃ : vec (atPoint t j) →ₗ[ℂ] vec (away t (j+1))),
                  LinearMap.range a₁ = LinearMap.ker a₂ ∧
                  LinearMap.range a₂ = LinearMap.ker a₃) ∧
              ∃ (b : ℕ) (lo hi : ℕ → WithTop ℕ) (u v : WithTop ℕ),
                lo 0 = 0 ∧ hi 0 = 0 ∧
                (∀ r : ℕ,
                  lo (r+1) ≤ lo r + (⨆ t : P, (beta t ((r : ℤ)+2) : WithTop ℕ))) ∧
                (∀ r : ℕ,
                  hi (r+1) ≤ hi r + (⨆ t : P, (beta t (-(r : ℤ)-2) : WithTop ℕ))) ∧
                (beta p 0 : WithTop ℕ) ≤ u + (⨆ t : P, (beta t (-1) : WithTop ℕ)) ∧
                u ≤ v + lo b ∧ v ≤ out + hi b)) →
        ∀ y : Y, (A y)^n = 0 ∧ IsNilpotent (A y)) := by
  classical
  intro n d Y _ U hn hd hu I R D F W integral scale lattice bounded A h cont char test
  suffices eq : Set.EqOn (fun y => (A y)^n) (fun _ => 0) U by
    intro y
    have e := eq.closure cont continuous_const (hu y)
    exact ⟨e,n,e⟩
  intro y hy
  have hz (i : I) : h y i = 0 := by
    by_contra hnz
    obtain ⟨l,a,ha,na⟩ := rationalLeg (h y) d hd i hnz
    let leg := ∑ i, (a i : ℂ) * h y i
    have proj (m : I → ℤ) :
        l (∑ j, (m j : ℂ)*h y j) = ∑ j, (m j : ℚ)*a j := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,(ha j).1]
    have nz : leg ≠ 0 := by
      intro he
      have pos : 0 < ∑ j, (a j : ℚ)*a j := by
        obtain ⟨j,hj⟩ := Function.ne_iff.mp na
        exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨j,Finset.mem_univ _,
          mul_self_pos.mpr (by exact_mod_cast (show a j ≠ 0 from hj))⟩
      exact pos.ne' ((proj a).symm.trans (by change l leg = 0;rw [he,map_zero]))
    obtain ⟨Z,o,L,P,p,out,β,pt,away,k,rank,mult,inj,L0,out0,aw,rm,pts,ex,rest⟩ :=
      test y hy l a ha na
    have uniq : ∀ z, (∃ (m : I → ℤ) (u : W ≃ₗ[F] W) (N : R),
        bounded m a ∧ N^n = 0 ∧ Commute (D m) N ∧
        leg = Matrix.trace (D m * (Matrix.diagonal (h y) + N)) ∧
        (∀ v, (u v ∈ integral ↔ v ∈ integral)) ∧
        (∀ b : I → ℤ, ((∀ i j, (h y i = h y j → b i = b j)) →
          ∀ v, u (scale b v) = scale b (u v))) ∧ L z = u '' lattice m) → z = o := by
      rintro z ⟨m,u,N,⟨w,wn,ws,wm⟩,nn,comm,trace,ui,us,lz⟩
      have tn : Matrix.trace (D m * N) = 0 := by
        simpa using Matrix.isNilpotent_trace_of_isNilpotent (comm.isNilpotent_mul_left ⟨n,nn⟩)
      rw [mul_add,Matrix.trace_add,tn,add_zero] at trace
      dsimp only [D] at trace
      rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal] at trace
      have em := permExtreme a m w wn ws wm
        ((proj a).symm.trans ((congrArg l trace).trans (proj m)))
      subst m
      have aa (i j : I) (eq : h y i = h y j) : a i = a j := by
        apply Int.cast_injective (α:=ℚ)
        rw [← (ha i).1,← (ha j).1,eq]
      apply inj
      rw [L0,lz]
      dsimp only [lattice]
      rw [Set.image_image]
      have image : u '' integral = integral := by
        ext v
        constructor
        · rintro ⟨w,hw,rfl⟩;exact (ui w).mpr hw
        · intro hv
          exact ⟨u.symm v,(ui _).mp (by simpa using hv),u.apply_symm_apply v⟩
      simp_rw [us a aa]
      rw [← Set.image_image,image]
    have away0 (t j) : away t j = 0 := by
      by_contra n0
      obtain ⟨z,ne,st⟩ := aw t j (Nat.pos_of_ne_zero n0)
      exact ne (uniq z st)
    obtain ⟨pt0,pte⟩ := pts uniq
    have beq (t j) : β t j = pt t j := by
      have seq := ex t j
      rw [away0,away0] at seq
      obtain ⟨a₁,a₂,a₃,h₁,h₂⟩ := seq
      have f2 : Function.Bijective a₂ := by
        constructor
        · rw [← LinearMap.ker_eq_bot,← h₁]
          apply eq_bot_iff.mpr
          rintro _ ⟨x,rfl⟩
          rw [Subsingleton.elim x 0,map_zero]
          exact Submodule.zero_mem _
        · rw [← LinearMap.range_eq_top,h₂]
          exact top_unique (fun x _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _))
      simpa using (LinearEquiv.ofBijective a₂ f2).finrank_eq
    have zero (j : ℤ) (hj : j ≠ 0) : (⨆ t : P, (β t j : WithTop ℕ)) = 0 := by
      let : Nonempty P := ⟨p⟩
      simp [beq,fun t => pt0 t j hj]
    obtain ⟨b,lo,hi,u,v,l0,h0,ls,hsi,pl,ul,vl⟩ := rest
    have lb (r) : lo r ≤ 0 := by
      induction r with
      | zero => exact l0.le
      | succ r ih =>
        exact (ls r).trans (by rw [zero _ (by omega),add_zero];exact ih)
    have hb (r) : hi r ≤ 0 := by
      induction r with
      | zero => exact h0.le
      | succ r ih =>
        exact (hsi r).trans (by rw [zero _ (by omega),add_zero];exact ih)
    rw [zero _ (by decide),add_zero] at pl
    rw [out0 nz,zero_add] at vl
    have z : β p 0 ≤ 0 := WithTop.coe_le_coe.mp
      (pl.trans (ul.trans ((add_le_add (vl.trans (hb b)) (lb b)).trans (by simp))))
    rw [beq,pte] at z
    obtain ⟨j,pj,qj⟩ := rm
    exact (Nat.mul_pos pj qj).not_ge
      ((Finset.single_le_sum (f := fun i => rank i*mult i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans z)
  have cp := char y hy
  simp [hz,I] at cp
  have ae := Matrix.aeval_self_charpoly (A y)
  rwa [cp,map_pow,Polynomial.aeval_X] at ae
