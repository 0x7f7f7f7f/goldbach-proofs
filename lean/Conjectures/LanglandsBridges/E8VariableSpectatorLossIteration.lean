import Mathlib

theorem Conjectures.LanglandsBridges.E8VariableSpectatorLossIteration : (by
  classical
  exact
    ∀ (K T : Type) [Field K] [CharZero K] [AddCommGroup T] [Module K T]
      (Y : List ℕ → ℤ → Type) [∀ p m, AddCommGroup (Y p m)]
      [∀ p m, Module K (Y p m)] (ev : ∀ p m, T →ₗ[K] Y p m)
      (d : List ℕ → ℕ) (r : Fin 8 → ℤ) (M : ℤ),
      let a : Fin 8 → ℤ := ![10,5,7,4,8,6,4,2]
      let b : Fin 8 → ℤ := ![12,6,8,4,10,8,6,3]
      let wt := fun (p : List ℕ) (i : Fin 8) =>
        r i + (p.length : ℤ) * a i + (p.sum : ℤ) * b i
      let bound := fun p : List ℕ => M + 3 * (p.length : ℤ) + 6 * (p.sum : ℤ)
      let valid := fun p : List ℕ =>
        ∀ (u v : List ℕ) (l : ℕ), p = u ++ (l :: v) → 4 * d v < l
      ev [] M ≠ 0 →
      2 * M < 3 * r 3 →
      (∀ (p : List ℕ) (m : ℤ) (l : ℕ),
        ev p m ≠ 0 → 2 * m < 3 * wt p 3 → 4 * d p < l →
        ev (l :: p) (m + 4 + 6 * (l : ℤ) - 1) ≠ 0) →
      (∀ n : ℕ, ∃ p : List ℕ, valid p ∧ p.length = n) ∧
      (∀ p : List ℕ, valid p →
        ev p (bound p) ≠ 0 ∧
        wt p 6 - bound p = r 6 - M + (p.length : ℤ) ∧
        3 * wt p 3 - 2 * bound p = 3 * r 3 - 2 * M + 6 * (p.length : ℤ) ∧
        2 * bound p < 3 * wt p 3)) := by
  classical
  intro K T _ _ _ _ Y _ _ ev d r M a b wt bound valid h0 hm hs
  have step (p : List ℕ) (l : ℕ) :
      valid (l :: p) ↔ 4 * d p < l ∧ valid p := by
    constructor
    · intro hh
      exact ⟨hh [] p l rfl, fun u v k e => hh (l :: u) v k (by rw [e]; rfl)⟩
    · rintro ⟨hl,hp⟩ u v k e
      cases u with
      | nil =>
        change l :: p = k :: v at e
        cases e
        exact hl
      | cons j u => exact hp u v k (List.cons.inj e).2
  have pos (p : List ℕ) : 2 * bound p < 3 * wt p 3 := by
    norm_num [bound, wt, a, b]
    omega
  constructor
  · intro n
    induction n with
    | zero => exact ⟨[], by intro u v k h; simp at h, rfl⟩
    | succ n ih =>
      obtain ⟨p,hp,he⟩ := ih
      exact ⟨(4*d p+1)::p,(step _ _).mpr ⟨by omega,hp⟩,by simp [he]⟩
  intro p hp
  refine ⟨?_, ?_, ?_, pos p⟩
  · induction p with
    | nil =>
      rw [show bound [] = M by simp [bound]]
      exact h0
    | cons l p ih =>
      obtain ⟨hl,hp'⟩ := (step _ _).mp hp
      have he : bound (l :: p) = bound p + 4 + 6*(l : ℤ) - 1 := by
        simp [bound]
        <;> omega
      rw [he]
      exact hs p _ l (ih hp') (pos p) hl
  · norm_num [wt,a,b,bound] <;> ring
  · norm_num [wt,a,b,bound] <;> ring
