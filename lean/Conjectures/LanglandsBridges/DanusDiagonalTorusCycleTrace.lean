import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusDiagonalTorusCycleTrace : (by
  classical
  exact
    ∀ (C : Type) [Fintype C] (n : C → ℕ) (q u : ℕ),
      1 < q → (∀ i, 0 < n i) →
      let I := Σ i, Fin (n i)
      let next := fun x : I => (⟨x.1, ⟨(x.2.val + 1) % n x.1,
        Nat.mod_lt _ (Nat.zero_lt_of_lt x.2.isLt)⟩⟩ : I)
      let w := fun f : I → Bool => ∏ i : C,
        if ∃ j : Fin (n i), f ⟨i,j⟩ = true then
          (-1 : ℤ) ^ (n i) * (-1 : ℤ) ^ (n i - 1) else (q : ℤ) ^ n i
      let t := (q : ℤ)^u * ∑ f : I → Bool, if ∀ x, f (next x) = f x then w f else 0
      t = (q : ℤ)^u * ∏ i, ((q : ℤ)^n i - 1) ∧ 0 < t) := by
  classical
  intro C _ n q u hq hn I next w t
  let z := fun i => (⟨0,hn i⟩ : Fin (n i))
  let d := fun (i : C) (b : Bool) => if b then (-1:ℤ) else (q:ℤ)^n i
  have he : t = (q:ℤ)^u * ∏ i, ((q:ℤ)^n i - 1) := by
    change (q:ℤ)^u * _ = _
    congr 1
    have hh (i) : (q:ℤ)^n i - 1 = ∑ b : Bool, d i b := by
      simp [d,Fintype.sum_bool];ring
    simp_rw [hh]
    rw [Fintype.prod_sum, ← sum_filter]
    symm
    refine sum_bij' (fun f _ x => f x.1) (fun g _ i => g ⟨i,z i⟩) ?_ ?_ ?_ ?_ ?_
    · intro f _; exact mem_filter.mpr ⟨mem_univ _,fun x => rfl⟩
    · intro; intro; exact mem_univ _
    · intro; intro; rfl
    · intro g hg
      have h := (mem_filter.mp hg).2
      funext x
      obtain ⟨i,j⟩ := x
      change g ⟨i,z i⟩ = g ⟨i,j⟩
      obtain ⟨j,hj⟩ := j
      induction j with
      | zero => rfl
      | succ j ih =>
        have e := h ⟨i,⟨j,by omega⟩⟩
        simp only [next,Nat.mod_eq_of_lt hj] at e
        exact (ih (by omega)).trans e.symm
    · intro f _
      unfold w
      apply prod_congr rfl
      intro i _
      by_cases h : f i = true
      · have he : (∃ j : Fin (n i), f i = true) := ⟨z i,h⟩
        change d i (f i) = if ∃ _j : Fin (n i), f i = true then _ else _
        rw [if_pos he, ← pow_add,show n i + (n i - 1) = 2*(n i-1)+1 by have := hn i;omega,pow_succ,pow_mul]
        simp [d,h]
      · simp [d,h]
  refine ⟨he,?_⟩
  rw [he]
  apply mul_pos (by positivity)
  apply prod_pos
  intro i _
  exact sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hq) (hn i).ne')
