import Mathlib

theorem Conjectures.MatmulRank.TransposeBilinearCertificate : (∀ (R : Type) [CommRing R] (ι κ μ ρ : Type) [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ρ] (U : ρ → ι → κ → R) (V : ρ → κ → μ → R) (W : ρ → ι → μ → R), (∀ (i i' : ι) (j j' : κ) (k k' : μ), (∑ q : ρ, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → ∃ (U' : ρ → μ → κ → R) (V' : ρ → κ → ι → R) (W' : ρ → μ → ι → R), ∀ (a a' : μ) (b b' : κ) (c c' : ι), (∑ q : ρ, U' q a b * V' q b' c * W' q a' c') = if a = a' ∧ b = b' ∧ c = c' then 1 else 0) := by
  intro R _ I J K P _ _ _ _ U V W h
  refine ⟨fun q a b => V q b a,fun q b c => U q c b,fun q a c => W q c a,?_⟩
  intro a x b y c z
  simpa only [mul_comm, and_assoc,and_comm,and_left_comm,eq_comm] using h c z y b a x
