import Mathlib

theorem Conjectures.MatmulRank.DirectSumBilinearCertificate : (∀ (R : Type) [CommRing R] (ι ι' κ κ' μ μ' ρ ρ' : Type) [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] [DecidableEq μ'] [Fintype ρ] [Fintype ρ'] (U : ρ → ι → κ → R) (V : ρ → κ → μ → R) (W : ρ → ι → μ → R) (U' : ρ' → ι' → κ' → R) (V' : ρ' → κ' → μ' → R) (W' : ρ' → ι' → μ' → R), (∀ (i i' : ι) (j j' : κ) (k k' : μ), (∑ q : ρ, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → (∀ (i i' : ι') (j j' : κ') (k k' : μ'), (∑ q : ρ', U' q i j * V' q j' k * W' q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → ∃ (U'' : ρ ⊕ ρ' → ι ⊕ ι' → κ ⊕ κ' → R) (V'' : ρ ⊕ ρ' → κ ⊕ κ' → μ ⊕ μ' → R) (W'' : ρ ⊕ ρ' → ι ⊕ ι' → μ ⊕ μ' → R), ∀ (i i' : ι ⊕ ι') (j j' : κ ⊕ κ') (k k' : μ ⊕ μ'), (∑ q : ρ ⊕ ρ', U'' q i j * V'' q j' k * W'' q i' k') = match i, i', j, j', k, k' with | Sum.inl a, Sum.inl a', Sum.inl b, Sum.inl b', Sum.inl c, Sum.inl c' => if a = a' ∧ b = b' ∧ c = c' then 1 else 0 | Sum.inr a, Sum.inr a', Sum.inr b, Sum.inr b', Sum.inr c, Sum.inr c' => if a = a' ∧ b = b' ∧ c = c' then 1 else 0 | _, _, _, _, _, _ => 0) := by
  intro R _ ι ι' κ κ' μ μ' ρ ρ' _ _ _ _ _ _ _ _ U V W U' V' W' h h'
  let join {A B C D : Type} (f : ρ → A → B → R) (g : ρ' → C → D → R) :
      ρ ⊕ ρ' → A ⊕ C → B ⊕ D → R
    | .inl q, .inl a, .inl b => f q a b
    | .inr q, .inr c, .inr d => g q c d
    | _, _, _ => 0
  refine ⟨join U U', join V V', join W W', ?_⟩
  intro i i' j j' k k'
  rw [Fintype.sum_sum_type]
  cases i <;> cases i' <;> cases j <;> cases j' <;> cases k <;> cases k' <;>
    simp [join, h, h']
