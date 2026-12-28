import Mathlib

theorem Conjectures.Liuxiv.Oai157FrobeniusJordanChain : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (n : ℕ) (q : Kˣ) (A : V ≃ₗ[K] V) (N : Module.End K V),
  Module.finrank K V = n →
  N ^ n = 0 → (∀ m : ℕ, m < n → N ^ m ≠ 0) →
  Function.Injective (fun i : Fin n => (q : K) ^ i.val) →
  (∀ x, A (N x) = (q : K) • N (A x)) →
  ∃ (a : K) (v : V) (b : Module.Basis (Fin n) K V),
    a ≠ 0 ∧ A v = a • v ∧
    ∀ i : Fin n, b i = (N ^ i.val) v ∧
      A (b i) = (a * (q : K) ^ i.val) • b i) := by
  intro K V _ _ _ _ n q A N hdim hnil hmin hq hA
  have comm (i : ℕ) (x : V) : A ((N ^ i) x) = (q : K)^i • (N ^ i) (A x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' N, Module.End.mul_apply, Module.End.mul_apply, hA, ih, map_smul,
        smul_smul, pow_succ']
  have hpow (i j : ℕ) (x : V) : (N ^ i) ((N ^ j) x) = (N ^ (i+j)) x := by
    rw [pow_add,Module.End.mul_apply]
  suffices ∃ (a : K) (v : V), a ≠ 0 ∧ A v = a • v ∧
      ∀ i : Fin n, (N ^ i.val) v ≠ 0 by
    obtain ⟨a,v,ha,hv,hb⟩ := this
    let w := fun i : Fin n => (N ^ i.val) v
    have he (i : Fin n) : A (w i) = (a * (q : K)^i.val) • w i := by
      unfold w
      rw [comm,hv,map_smul,smul_smul,mul_comm]
    have hi : LinearIndependent K w :=
      Module.End.eigenvectors_linearIndependent' (A.toLinearMap : Module.End K V)
        (fun i : Fin n => a * (q : K)^i.val)
        (fun i j h => hq (mul_left_cancel₀ ha h)) w
        (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (he i),hb i⟩)
    let b := basisOfLinearIndependentOfCardEqFinrank' w hi (by simpa using hdim.symm)
    refine ⟨a,v,b,ha,hv,?_⟩
    intro i
    have hbi : b i = w i := by simp [b]
    rw [hbi]
    exact ⟨rfl,he i⟩
  cases n with
  | zero => exact ⟨1,0,one_ne_zero,by simp,fun i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨x,hx⟩ : ∃ x : V, (N ^ n) x ≠ 0 := by
      by_contra! h
      apply hmin n (Nat.lt_succ_self _)
      exact LinearMap.ext h
    let z := (N ^ n) x
    have hz : z ≠ 0 := hx
    have hz0 : N z = 0 := by
      unfold z
      rw [← Module.End.mul_apply,← pow_succ',hnil,LinearMap.zero_apply]
    have hdimK (j : ℕ) (hj : j ≤ n) :
        Module.finrank K (LinearMap.ker N) + j ≤ Module.finrank K (LinearMap.ker (N ^ (j+1))) := by
      induction j with
      | zero => rw [Nat.add_zero,zero_add,pow_one]
      | succ j ih =>
        have hlt : LinearMap.ker (N ^ (j+1)) < LinearMap.ker (N ^ (j+1+1)) := by
          apply lt_of_le_not_ge
          · intro y hy
            rw [LinearMap.mem_ker] at hy ⊢
            rw [pow_succ' N (j+1),Module.End.mul_apply,hy,map_zero]
          · intro h
            have hm : (N ^ (n-(j+1))) x ∈ LinearMap.ker (N ^ (j+1+1)) := by
              rw [LinearMap.mem_ker,hpow,show (j+1+1)+(n-(j+1)) = n+1 by omega,hnil]
              rfl
            have hzero := LinearMap.mem_ker.mp (h hm)
            rw [hpow,show (j+1)+(n-(j+1)) = n by omega] at hzero
            exact hx hzero
        have := Submodule.finrank_lt_finrank_of_lt hlt
        specialize ih (by omega)
        omega
    have hker : Submodule.span K {z} = LinearMap.ker N := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [Submodule.span_le,Set.singleton_subset_iff]
        exact hz0
      · rw [finrank_span_singleton hz]
        have ht := hdimK n le_rfl
        rw [hnil,LinearMap.ker_zero,finrank_top,hdim] at ht
        omega
    have hm (y : V) (hy : N y = 0) : ∃ c : K, c • z = y := by
      rw [← Submodule.mem_span_singleton,hker,LinearMap.mem_ker]
      exact hy
    have q0 : (q : K) ≠ 0 := q.ne_zero
    have haz : N (A z) = 0 := by
      have h := hA z
      rw [hz0,map_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_left q0
    obtain ⟨c,hc⟩ := hm _ haz
    have hc0 : c ≠ 0 := by
      intro e
      rw [e,zero_smul] at hc
      apply hz
      apply A.injective
      rw [map_zero,hc]
    let a := c / (q : K)^n
    have ha : a ≠ 0 := div_ne_zero hc0 (pow_ne_zero _ q0)
    have hca : a * (q : K)^n = c := div_mul_cancel₀ _ (pow_ne_zero _ q0)
    have hzz (i : ℕ) (hi : n < i) : (N ^ i) x = 0 := by
      rw [pow_eq_zero_of_le (show n + 1 ≤ i by omega) hnil]
      rfl
    have lift (i : ℕ) (hi : i ≤ n) (v : V) (hv : (N ^ n) v = z)
        (he : A ((N ^ i) v) = (a * (q : K)^i) • (N ^ i) v) :
        ∃ w : V, (N ^ n) w = z ∧ A w = a • w := by
      induction i generalizing v with
      | zero => exact ⟨v,hv,by simpa using he⟩
      | succ i ih =>
        let b := a * (q : K)^i
        have hbc : b ≠ c := by
          intro h
          have hij : (⟨i,by omega⟩ : Fin (n+1)) = ⟨n,by omega⟩ :=
            hq (mul_left_cancel₀ ha (h.trans hca.symm))
          have : i = n := congrArg Fin.val hij
          omega
        have hdiff : N (A ((N ^ i) v) - b • (N ^ i) v) = 0 := by
          rw [map_sub,map_smul,sub_eq_zero]
          rw [pow_succ' N,Module.End.mul_apply,hA] at he
          apply (smul_right_injective V q0)
          change (q : K) • N (A ((N ^ i) v)) = (q : K) • (b • N ((N ^ i) v))
          rw [he,smul_smul]
          unfold b
          rw [pow_succ]
          congr 1
          ring
        obtain ⟨d,hd⟩ := hm _ hdiff
        let t := d / (b - c)
        have ht : d + t * c = t * b := by
          have h : t * (b - c) = d := div_mul_cancel₀ _ (sub_ne_zero.mpr hbc)
          rw [mul_sub] at h
          exact (sub_eq_iff_eq_add.mp h).symm
        apply ih (by omega) (v + t • (N ^ (n-i)) x)
        · rw [map_add,map_smul,hpow,hzz _ (by omega),smul_zero,add_zero,hv]
        · rw [map_add,map_smul,hpow,show i+(n-i) = n by omega]
          change A ((N ^ i) v + t • z) = b • ((N ^ i) v + t • z)
          rw [map_add,map_smul,← hc,smul_add,smul_smul,smul_smul,mul_comm b t,
            ← ht,add_smul,hd]
          abel
    obtain ⟨v,hv,he⟩ := lift n le_rfl x rfl (by rw [hca]; exact hc.symm)
    refine ⟨a,v,ha,he,?_⟩
    intro i hi
    apply hz
    rw [← hv,← Nat.sub_add_cancel (show i.val ≤ n by omega),← hpow,hi,map_zero]
