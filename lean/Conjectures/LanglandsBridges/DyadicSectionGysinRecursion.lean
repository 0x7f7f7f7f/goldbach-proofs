import Mathlib

theorem Conjectures.LanglandsBridges.DyadicSectionGysinRecursion : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [CharZero K] (v : ℕ)
      (h : ℕ → Bool) (b : ℕ → ℕ), 1 ≤ b 0 →
      (∀ j : ℕ, (j < v →
        h (j+1) = !(h j) ∧ b (j+1) = 2*b j + (if h j then 2 else 0))) →
      let n := fun j : ℕ => (2 : ℕ) ^ (v-j)
      let m := fun j : ℕ => (if h j then 8 else 4) + 6*b j
      let C := (2 / 15 : K)
      (∀ j : ℕ, (j ≤ v → 1 ≤ b j ∧ n j * m j = n 0 * m 0)) ∧
      ∀ (X Y : ℕ → Type*)
        [∀ j, AddCommGroup (X j)] [∀ j, Module K (X j)]
        [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)]
        (γ : ∀ j, X j →ₗ[K] Y j)
        (R : ∀ j, X j →ₗ[K] X (j+1))
        (G : ∀ j, Y (j+1) →ₗ[K] Y j)
        (swap : ∀ j, Fin (n (j+1)) → (X j →ₗ[K] X j)),
        (∀ j : ℕ, (j < v →
          (∀ i l x, swap j i (swap j l x) = swap j l (swap j i x)) ∧
          (∀ i x, swap j i (swap j i x) = x) ∧
          (∀ i x, (swap j i x = -x → γ j x = 0)) ∧
          (∀ i x, R j (swap j i x) = R j x) ∧
          (∀ x, ((∀ i, swap j i x = x) →
            G j (γ (j+1) (R j x)) = C ^ (n (j+1)) • γ j x)))) →
        ∃ (r : ∀ j, X 0 →ₗ[K] X j) (g : ∀ j, Y j →ₗ[K] Y 0),
          r 0 = LinearMap.id ∧ g 0 = LinearMap.id ∧
          (∀ j : ℕ, (j < v →
            r (j+1) = (R j).comp (r j) ∧ g (j+1) = (g j).comp (G j))) ∧
          (∀ j : ℕ, (j ≤ v →
            (g j).comp ((γ j).comp (r j)) = C ^ (n 0 - n j) • γ 0)) ∧
          (g v).comp ((γ v).comp (r v)) = C ^ (2 ^ v - 1) • γ 0 ∧
          γ 0 = ((C ^ (2 ^ v - 1))⁻¹ • g v).comp ((γ v).comp (r v))) := by

  classical
  intro K _ _ v h b hb recB n m C
  have halve (j : ℕ) (hj : j < v) : n j = n (j+1) * 2 := by
    unfold n
    rw [← pow_succ, show v - (j+1) + 1 = v-j by omega]
  constructor
  · intro j hj
    induction j with
    | zero => exact ⟨hb,rfl⟩
    | succ j ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      obtain ⟨hs,ht⟩ := recB j hj
      have hm : m (j+1) = 2 * m j := by
        unfold m
        rw [hs,ht]
        cases h j <;> simp <;> omega
      refine ⟨by rw [ht]; omega, ?_⟩
      rw [hm, ← mul_assoc, ← halve j hj, h2]
  intro X Y _ _ _ _ γ R G swap data
  have step (j : ℕ) (hj : j < v) (x : X j) :
      G j (γ (j+1) (R j x)) = C ^ (n (j+1)) • γ j x := by
    obtain ⟨comm, inv, anti, keep, fixed⟩ := data j hj
    have avg (U : Finset (Fin (n (j+1)))) :
        ∃ y, R j y = R j x ∧ γ j y = γ j x ∧ ∀ i ∈ U, swap j i y = y := by
      induction U using Finset.induction_on with
      | empty => exact ⟨x,rfl,rfl,by simp⟩
      | @insert i U _ ih =>
        obtain ⟨y,hr,hg,hy⟩ := ih
        have eq : γ j (swap j i y) = γ j y := by
          apply sub_eq_zero.mp
          rw [← map_sub]
          apply anti i
          rw [map_sub, inv, neg_sub]
        refine ⟨(2:K)⁻¹ • (y + swap j i y), ?_, ?_, ?_⟩
        · rw [map_smul, map_add, keep, ← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0), hr]
        · rw [map_smul, map_add, eq, ← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0), hg]
        · intro l hl
          rw [map_smul, map_add]
          rcases Finset.mem_insert.mp hl with rfl | hl
          · rw [inv, add_comm]
          · rw [comm, hy l hl]
    obtain ⟨y,hr,hg,hy⟩ := avg Finset.univ
    rw [← hr, ← hg]
    exact fixed y (fun i => hy i (Finset.mem_univ i))
  let r : ∀ j, X 0 →ₗ[K] X j :=
    Nat.rec (motive := fun j => X 0 →ₗ[K] X j) LinearMap.id (fun j r => (R j).comp r)
  let g : ∀ j, Y j →ₗ[K] Y 0 :=
    Nat.rec (motive := fun j => Y j →ₗ[K] Y 0) LinearMap.id (fun j g => g.comp (G j))
  have main (j : ℕ) (hj : j ≤ v) :
      (g j).comp ((γ j).comp (r j)) = C ^ (n 0 - n j) • γ 0 := by
    induction j with
    | zero => rw [Nat.sub_self, pow_zero, one_smul]; rfl
    | succ j ih =>
      have prev := ih (by omega)
      have le : n j ≤ n 0 := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.zero_le j) v)
      have eq := halve j hj
      apply LinearMap.ext
      intro x
      change g j (G j (γ (j+1) (R j (r j x)))) = C ^ (n 0 - n (j+1)) • γ 0 x
      have px : g j (γ j (r j x)) = C ^ (n 0 - n j) • γ 0 x := DFunLike.congr_fun prev x
      rw [step j hj, map_smul, px, smul_smul, ← pow_add,
        show n (j+1) + (n 0 - n j) = n 0 - n (j+1) by omega]
  have last : (g v).comp ((γ v).comp (r v)) = C ^ (2^v - 1) • γ 0 := by
    simpa only [n, Nat.sub_zero, Nat.sub_self, pow_zero] using main v le_rfl
  refine ⟨r,g,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,main,last,?_⟩
  have nz : C ^ (2 ^ v - 1) ≠ 0 := pow_ne_zero _ (by unfold C; norm_num)
  rw [LinearMap.smul_comp, last, inv_smul_smul₀ nz]
