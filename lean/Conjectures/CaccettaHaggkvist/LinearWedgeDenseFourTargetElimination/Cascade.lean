import Conjectures.CaccettaHaggkvist.LinearWedgeDenseFourTargetElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace FourD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r T H K : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

theorem monoS (D : V → V → Prop) (F : Finset V) {a b : ℕ} (h : a ≤ b) : S D F a ⊆ S D F b := by
  intro x hx
  obtain ⟨_, t, ht, hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, t, lt_of_lt_of_le ht h, hw⟩

private theorem stepS {F : Finset V} {i : ℕ} {y : V} :
    y ∈ S D F (i+1) ↔ y ∈ extOut D F ∨ ∃ x ∈ S D F i, D x y := by
  constructor
  · intro hy
    obtain ⟨_, t, ht, z, hz, f, h0, he, hw⟩ := mem_filter.mp hy
    cases t with
    | zero => exact Or.inl ((h0.symm.trans he) ▸ hz)
    | succ t =>
      refine Or.inr ⟨f t, mem_filter.mpr ⟨mem_univ _, t, Nat.lt_of_succ_lt_succ ht,
        z, hz, f, h0, rfl, fun j hj => hw j (Nat.lt_succ_of_lt hj)⟩, ?_⟩
      rw [← he]
      exact hw t (Nat.lt_succ_self t)
  · rintro (hy | ⟨x, hx, hxy⟩)
    · exact mem_filter.mpr ⟨mem_univ _, 0, Nat.zero_lt_succ _, y, hy,
        fun _ => y, rfl, rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    · obtain ⟨_, t, ht, z, hz, f, h0, he, hw⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, t+1, Nat.succ_lt_succ ht, z, hz,
        fun j => if j ≤ t then f j else y, by simp [h0], by simp, ?_⟩
      intro j hj
      by_cases h : j = t
      · subst j
        simpa [he] using hxy
      · have hlt : j < t := by omega
        simpa [hlt.le, show j+1 ≤ t by omega] using hw j hlt

private theorem nextLayer (hv : validWit D M w) {F E : Finset V} {a : ℕ}
    (h : presc D w T F E a) : extOut D E = S D F (a+1) \ S D F a := by
  have ha := h.1
  exact (hv.1 _ _ _ (by omega) h.2.2).2.2

theorem outgoing (hv : validWit D M w) {F E : Finset V} {a : ℕ}
    (h : presc D w T F E a) :
    ∀ x ∈ S D F a, row D x ⊆ S D F a ∪ extOut D E := by
  intro x hx y hy
  rw [nextLayer hv h, mem_union, mem_sdiff]
  exact or_iff_not_imp_left.mpr fun hn =>
    ⟨stepS.mpr (.inr ⟨x, hx, (mem_filter.mp hy).2⟩), hn⟩

theorem cascade (hv : validWit D M w) {F E : Finset V} {a : ℕ}
    (h : presc D w T F E a) (d : ℕ) :
    S D F (a+d) = S D F a ∪ S D E d := by
  induction d with
  | zero => simp [S, J]
  | succ d ih =>
    rw [← Nat.add_assoc]
    ext y
    rw [stepS, ih, mem_union, stepS]
    constructor
    · rintro (hy | ⟨x, hx, hxy⟩)
      · exact .inl (monoS D F h.1 (stepS.mpr (.inl hy)))
      rcases mem_union.mp hx with hx | hx
      · exact (mem_union.mp (outgoing hv h x hx (mem_filter.mpr ⟨mem_univ _, hxy⟩))).imp_right
          Or.inl
      · exact .inr (.inr ⟨x, hx, hxy⟩)
    · rintro (hy | hy | ⟨x, hx, hxy⟩)
      · rw [← ih, ← stepS]
        exact monoS D F (by omega) hy
      · rw [nextLayer hv h] at hy
        rw [← ih, ← stepS]
        exact monoS D F (show a+1 ≤ a+d+1 by omega) (mem_sdiff.mp hy).1
      · exact .inr ⟨x, mem_union.mpr (.inr hx), hxy⟩

end FourD
