import Mathlib

set_option maxHeartbeats 1800000 in
theorem Conjectures.Liuxiv.KottwitzKappaOrbitalDiscrepancy : (∀ (K S C X Γ : Type) [AddCommGroup K] [Fintype K] [DecidableEq (AddChar K ℂ)]
    [Fintype S] [Fintype C] [Fintype X] [Fintype Γ] [DecidableEq C]
    [DecidableEq S] [DecidableEq X]
    (x : C → S → X → AddChar K ℂ) (π : Γ → C × (S → X))
    (vol : Γ → ℂ) (w : C → ℂ),
  let avg := fun y : S → AddChar K ℂ =>
    (∑ k : K, ∏ v, y v k) / (Fintype.card K : ℂ)
  let mass := fun c a => ∑ γ : Γ, if π γ = (c,a) then vol γ else 0
  let target := fun c (a : S → X) => w c * (if ∑ v, x c v (a v) = 0 then 1 else 0)
  let O := fun (f : C → S → X → ℂ) (γ : Γ) =>
    vol γ * ∏ v, f (π γ).1 v ((π γ).2 v)
  let stable := fun (f : C → S → X → ℂ) =>
    ∑ c, w c * ((∑ k : K, ∏ v, ∑ a : X, x c v a k * f c v a) / (Fintype.card K : ℂ))
  (∀ y, avg y = if ∑ v, y v = 0 then 1 else 0) ∧
  (∀ f, (∑ γ, O f γ) - stable f =
    ∑ c, ∑ a : S → X, (mass c a - target c a) * ∏ v, f c v (a v)) ∧
  (Nonempty S →
    ((∀ f, ∑ γ, O f γ = stable f) ↔ ∀ c a, mass c a = target c a))) := by
  classical
  intro K S C X Γ _ _ _ _ _ _ _ _ _ _ x π vol w avg mass target O stable
  have hav (y : S → AddChar K ℂ) : avg y = if ∑ v, y v = 0 then 1 else 0 := by
    unfold avg
    simp only [← AddChar.sum_apply, AddChar.sum_eq_ite]
    split <;> simp [Fintype.card_ne_zero]
  have diff (f : C → S → X → ℂ) : (∑ γ, O f γ) - stable f =
      ∑ c, ∑ a : S → X, (mass c a - target c a) * ∏ v, f c v (a v) := by
    simp only [sub_mul,Finset.sum_sub_distrib]
    congr 1
    · let F (t : C × (S → X)) := (∑ γ, if π γ = t then vol γ else 0) *
        ∏ v, f t.1 v (t.2 v)
      change _ = ∑ c, ∑ a, F (c,a)
      rw [← Fintype.sum_prod_type F]
      unfold F
      simp only [Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simp [O]
    · unfold stable
      refine Finset.sum_congr rfl ?_
      intro c _
      simp only [Fintype.prod_sum (κ := fun _ : S => X),Finset.prod_mul_distrib]
      rw [Finset.sum_comm,Finset.sum_div,Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      unfold target
      rw [← hav (fun v => x c v (a v))]
      unfold avg
      rw [← Finset.sum_mul]
      ring
  refine ⟨hav,diff,?_⟩
  intro hS
  constructor
  · intro h c a
    let f (b : C) (v : S) (y : X) : ℂ := if c = b ∧ a v = y then 1 else 0
    have test (b : C) (u : S → X) : (∏ v, f b v (u v)) =
        if c = b ∧ a = u then 1 else 0 := by
      simp only [f, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ,
        forall_const, forall_and, funext_iff]
    have he := diff f
    simp only [h f,sub_self,test,mul_ite,mul_one,mul_zero] at he
    apply sub_eq_zero.mp
    simpa [ite_and] using he.symm
  · intro h f
    exact sub_eq_zero.mp (by rw [diff]; simp [h])
