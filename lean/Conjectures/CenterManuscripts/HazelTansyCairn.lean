import Mathlib

theorem Conjectures.CenterManuscripts.HazelTansyCairn : (let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (c : ℤ × ℤ × ℤ × ℤ × ℤ) (v : List (ℚ × ℚ)), (∀ u : ℚ × ℚ, u ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) ↔ u ∈ v ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2) ∧ (v.Nodup → (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))).Nodup ∧ (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))).length ≤ v.length ∧ List.Sublist (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))) v) ∧ ((∀ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y → (x, y) ∈ v) → v.Nodup → (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))).Nodup ∧ ∀ u : ℚ × ℚ, u ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) ↔ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2) ∧ ((∀ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y → (x, y) ∈ v) → ((∃ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ↔ (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))).length ≠ 0)) ∧ ((∀ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y → (x, y) ∈ v) → (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) = [] ↔ ∀ x y : ℚ, ¬ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y)) ∧ ((∀ u : ℚ × ℚ, u ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) → MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2) ∧ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) ⊆ v)) := by
  intro poly W c v
  have hpoly : ∀ l : List (ℤ × ℕ × ℕ), poly l = (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum := fun l => rfl
  have heval : ∀ x y : ℚ, MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y - x ^ 3 - (c.2.1 : ℚ) * x ^ 2 - (c.2.2.2.1 : ℚ) * x - (c.2.2.2.2 : ℚ) := by
    intro x y
    simp [hpoly] <;> push_cast <;> ring
  have heq : ∀ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y ↔ y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y = x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ) := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
  have hzero : ∀ u : ℚ × ℚ, MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 ↔ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2 := by
    intro u
    rw [heval u.1 u.2, heq u.1 u.2]
    constructor <;> intro h <;> linarith
  have hmem : ∀ u : ℚ × ℚ, u ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) ↔ u ∈ v ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2 := by
    intro u
    simp only [List.mem_filter, decide_eq_true_eq]
    exact and_congr_right fun _ => hzero u
  have hbasic : v.Nodup → (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))).Nodup ∧ (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))).length ≤ v.length ∧ List.Sublist (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))) v := by
    intro hv
    refine ⟨hv.filter _, List.length_filter_le _ _, List.filter_sublist⟩
  have hexact : (∀ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y → (x, y) ∈ v) → v.Nodup → (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))).Nodup ∧ ∀ u : ℚ × ℚ, u ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) ↔ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2 := by
    intro hcov hv
    refine ⟨hv.filter _, fun u => ?_⟩
    rw [hmem u]
    constructor
    · intro h
      exact h.2
    · intro h
      have hu : (u.1, u.2) ∈ v := hcov u.1 u.2 h
      rw [Prod.mk.eta] at hu
      exact ⟨hu, h⟩
  have hlen : (∀ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y → (x, y) ∈ v) → ((∃ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ↔ (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0))).length ≠ 0) := by
    intro hcov
    constructor
    · rintro ⟨x, y, h⟩
      have hmemxy : (x, y) ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) := by
        rw [hmem (x, y)]
        exact ⟨hcov x y h, h⟩
      intro hlen0
      rw [List.length_eq_zero_iff] at hlen0
      rw [hlen0] at hmemxy
      exact List.not_mem_nil hmemxy
    · intro hlen0
      cases hF : v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) with
      | nil =>
        rw [hF] at hlen0
        simp at hlen0
      | cons u rest =>
        have hu : u ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) := by
          rw [hF]
          exact List.mem_cons_self
        exact ⟨u.1, u.2, ((hmem u).mp hu).2⟩
  have hempty : (∀ x y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y → (x, y) ∈ v) → (v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) = [] ↔ ∀ x y : ℚ, ¬ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) := by
    intro hcov
    constructor
    · intro hF x y h
      have hmemxy : (x, y) ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) := by
        rw [hmem (x, y)]
        exact ⟨hcov x y h, h⟩
      rw [hF] at hmemxy
      exact List.not_mem_nil hmemxy
    · intro hnone
      cases hF : v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) with
      | nil => rfl
      | cons u rest =>
        have hu : u ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) := by
          rw [hF]
          exact List.mem_cons_self
        exact absurd ((hmem u).mp hu).2 (hnone u.1 u.2)
  have hsub : (∀ u : ℚ × ℚ, u ∈ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) → MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2) ∧ v.filter (fun u => decide (MvPolynomial.aeval ![u.1, u.2] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0)) ⊆ v := by
    constructor
    · intro u hu
      have h2 : (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation u.1 u.2 := ((hmem u).mp hu).2
      exact ⟨(hzero u).mpr h2, h2⟩
    · intro u hu
      exact ((hmem u).mp hu).1
  exact ⟨hmem, hbasic, hexact, hlen, hempty, hsub⟩
