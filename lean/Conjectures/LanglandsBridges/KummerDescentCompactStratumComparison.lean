import Mathlib

theorem Conjectures.LanglandsBridges.KummerDescentCompactStratumComparison : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (g p m : ℕ) (e : Bool),
      1 < g →
      let N := 81 * (g-1)
      let B := ℤ →₀ ℕ
      let V := fun n : ℕ => Fin n → E
      let sum := fun b : B => b.sum fun _ r => r
      ∀ (actual : B),
        (N + 2 ≤ m →
          ∀ (r : ℕ) (j : Fin r → ℤ) (F : ℕ → B)
            (A : Bool → Fin r → B) (model : Bool → B),
            let endSign := if Even (m - (N+2)) then e else !e
            F 0 = 0 → F r = actual →
            (∀ b i, model b i = ∑ z : Fin r, A b z (i - j z)) →
            (∀ (z : Fin r) (i : ℤ),
              ∃ (u : V (F z.val i) →ₗ[E] V (F (z.val+1) i))
                (v : V (F (z.val+1) i) →ₗ[E] V (A endSign z (i - j z + (m : ℤ)))),
                LinearMap.range u = LinearMap.ker v) →
            (∀ i : ℤ, actual i ≤ model endSign (i + (m : ℤ))) ∧
            sum actual ≤ sum (model endSign)) ∧
        (N ≤ p → 1 ≤ m → e = false →
          ∀ (X : Type) (compact : X → B)
            (r : X → ℤ → ℕ) (J : X → ℤ → Finset ℤ),
            (∀ x i, ∃ f : ((j : ↥(J x i)) → V (r x j.val) × V (r x j.val)) →ₗ[E]
                  V (compact x i),
              (∀ y : (j : ↥(J x i)) → V (r x j.val), f (fun j => (0, -y j - y j)) = 0) ∧
              ∀ z, ∃ y : (j : ↥(J x i)) → V (r x j.val) × V (r x j.val), (∀ j, -(y j).1 = (y j).1) ∧ f y = z) →
            ((∀ x, compact x = 0) → actual = 0) →
            actual = 0)) := by
  classical
  intro E _ _ g p m e hg N B V sum actual
  constructor
  · intro hm r j F A model b h0 hr hmod hseq
    have hi : ∀ i : ℤ, actual i ≤ model b (i + (m : ℤ)) := by
      intro i
      rw [hmod]
      have aux (z : Fin r) : F (z.val+1) i ≤ F z.val i + A b z (i + (m : ℤ) - j z) := by
        obtain ⟨u,v,h⟩ := hseq z i
        rw [show i + (m : ℤ) - j z = i - j z + (m : ℤ) by ring]
        have eq := v.finrank_range_add_finrank_ker
        rw [← h, add_comm] at eq
        have a := u.finrank_range_le
        have c := v.range.finrank_le
        simp only [V, Module.finrank_pi, Fintype.card_fin] at eq a c
        exact eq ▸ Nat.add_le_add a c
      have d := Finset.sum_le_sum (s := Finset.univ) (fun z _ => aux z)
      rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => F (k+1) i),
        Fin.sum_univ_eq_sum_range (fun k => F k i)] at d
      have h := (Finset.sum_range_succ' (fun k => F k i) r).symm.trans
        (Finset.sum_range_succ (fun k => F k i) r)
      rw [h0, hr, Finsupp.zero_apply, add_zero] at h
      rw [h] at d
      exact Nat.le_of_add_le_add_left d
    refine ⟨hi, ?_⟩
    let s := actual.support.image (fun i => i + (m : ℤ))
    change (∑ i ∈ actual.support, actual i) ≤ ∑ i ∈ (model b).support, model b i
    calc
      _ ≤ ∑ i ∈ actual.support, model b (i + (m : ℤ)) := Finset.sum_le_sum fun i _ => hi i
      _ = ∑ i ∈ s, model b i := (Finset.sum_image (f := fun i => model b i)
        (g := fun i : ℤ => i + (m : ℤ)) (fun _ _ _ _ h => add_right_cancel h)).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
        intro k hk
        obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hk
        exact Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi')) (hi i)))
  · intro _ _ _ X compact r J H h
    apply h
    intro x
    ext i
    change compact x i = 0
    obtain ⟨f, hf, hs⟩ := H x i
    have hz (z : V (compact x i)) : z = 0 := by
      obtain ⟨y, hy, rfl⟩ := hs z
      have eq : y = fun j => (0, -((- (2 : E)⁻¹) • (y j).2) - ((- (2 : E)⁻¹) • (y j).2)) := by
        funext j
        apply Prod.ext
        · funext a
          have he := congrFun (hy j) a
          change -(y j).1 a = (y j).1 a at he
          change (y j).1 a = 0
          apply (mul_eq_zero.mp (show (2 : E) * (y j).1 a = 0 by linear_combination -he)).resolve_left
          norm_num
        · funext a
          change (y j).2 a = -((-(2 : E)⁻¹) * (y j).2 a) - ((-(2 : E)⁻¹) * (y j).2 a)
          ring
      rw [eq]
      exact hf (fun j => (- (2 : E)⁻¹) • (y j).2)
    by_contra hn
    have h' := congrFun (hz (fun _ => 1)) ⟨0, Nat.pos_of_ne_zero hn⟩
    exact one_ne_zero h'
