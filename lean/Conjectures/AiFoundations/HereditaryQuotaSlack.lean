import Mathlib

theorem Conjectures.AiFoundations.HereditaryQuotaSlack : (by
  classical
  exact ∀ (I J : Type) [Fintype I] (A : J → I → ℤ) (g : J → ℤ),
    (∀ j i, 0 ≤ A j i) → (∀ j, 0 ≤ g j) →
    let L := fun (v : I → ℤ) (j : J) => ∑ i, A j i * v i
    let ok := fun (v x : I → ℤ) => ∀ i, 0 ≤ x i ∧ x i ≤ v i
    (∀ q : I → ℤ, (∀ i, 0 ≤ q i) → ∀ b : J → ℤ, (∀ j, 0 ≤ b j) →
      (∀ j, L q j + g j ≤ 2*b j) →
      ∃ x, ok q x ∧ ∀ j, L x j ≤ b j ∧ L q j - L x j ≤ b j) ↔
    (∀ r : I → ℤ, (∀ i, r i = 0 ∨ r i = 1) →
      ∃ y, ok r y ∧ ∀ j, |2*L y j - L r j| ≤ g j + 1)) := by
  classical
  intro I J _ A g hA hg L ok
  constructor
  · intro h r hr
    let b := fun j => (L r j + g j + 1) / 2
    have hpos (i : I) : 0 ≤ r i := by rcases hr i with h | h <;> omega
    have hb (j : J) : 0 ≤ b j := by
      have hL : 0 ≤ L r j := Finset.sum_nonneg fun i _ => mul_nonneg (hA j i) (hpos i)
      unfold b
      have := hg j
      omega
    obtain ⟨x,hx,hb'⟩ := h r hpos b hb (fun j => by unfold b; omega)
    refine ⟨x,hx,?_⟩
    intro j
    obtain ⟨h1,h2⟩ := hb' j
    unfold b at h1 h2
    rw [abs_le]
    omega
  · intro h q hq b hb hc
    let u := fun i => q i / 2
    let r := fun i => q i % 2
    obtain ⟨y,hy,hg'⟩ := h r (fun i => by unfold r; omega)
    refine ⟨fun i => u i + y i, ?_, ?_⟩
    · intro i
      have ⟨h0,h1⟩ := hy i
      have := hq i
      unfold r at h1
      change 0 ≤ u i + y i ∧ u i + y i ≤ q i
      unfold u
      omega
    intro j
    have hq' : L q j = 2 * L u j + L r j := by
      unfold L
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_left_comm, ← mul_add]
      exact congrArg (fun x => A j i * x) (show q i = 2 * u i + r i by unfold u r; omega)
    have hy' : L (fun i => u i + y i) j = L u j + L y j := by
      simp only [L, mul_add, Finset.sum_add_distrib]
    have he := abs_le.mp (hg' j)
    have := hc j
    rw [hy']
    omega
