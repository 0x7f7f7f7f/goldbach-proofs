import Mathlib

theorem Conjectures.Bsd.LocalFactorCardApi : (∀ (G : Type) [AddGroup G] (U : Set G), (Finite ↥(Set.range fun P : G => (P + ·) '' U) → 1 ≤ Nat.card ↥(Set.range fun P : G => (P + ·) '' U) ∧ 0 < ((Nat.card ↥(Set.range fun P : G => (P + ·) '' U) : ℕ) : ℝ) ∧ ((Nat.card ↥(Set.range fun P : G => (P + ·) '' U) : ℕ) : ℝ) ≠ 0) ∧ ((∀ P : G, (P + ·) '' U = U) → Nat.card ↥(Set.range fun P : G => (P + ·) '' U) = 1)) := by
  intro G _ U
  constructor
  · intro hfin
    haveI := hfin
    haveI : Nonempty ↥(Set.range fun P : G => (P + ·) '' U) :=
      ⟨⟨(0 + ·) '' U, 0, rfl⟩⟩
    have hpos : 0 < Nat.card ↥(Set.range fun P : G => (P + ·) '' U) :=
      Nat.card_pos
    refine ⟨hpos, by exact_mod_cast hpos, ?_⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  · intro hinv
    have hrange : (Set.range fun P : G => (P + ·) '' U) = {U} := by
      ext S
      constructor
      · rintro ⟨P, rfl⟩
        simp [hinv P]
      · intro hS
        have hSU : S = U := Set.mem_singleton_iff.mp hS
        refine ⟨0, ?_⟩
        show (0 + ·) '' U = S
        rw [hinv 0, hSU]
    rw [hrange]
    simp
