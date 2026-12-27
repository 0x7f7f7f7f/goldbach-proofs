import Mathlib

open scoped Topology
open Filter

theorem smoLine (f : Polynomial ℂ) (hf₀ : f.eval 0 ≠ 0) (hf₁ : f.eval 1 ≠ 0)
    (P : ℂ → Prop) (hP : P 0) (hop : ∀ t, f.eval t ≠ 0 → ∀ᶠ s in 𝓝 t, P s ↔ P t) :
    P 1 := by
  have hf : f ≠ 0 := by
    intro h
    exact hf₀ (by simp [h])
  let S := {t | f.IsRoot t}ᶜ
  have hc : IsConnected S :=
    ((Polynomial.finite_setOfPred_isRoot hf).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hc
  have hl (t : S) : ∀ᶠ s in 𝓝 t, P s.val ↔ P t.val :=
    continuous_subtype_val.continuousAt.eventually (hop t.val t.property)
  have h : IsClopen {x : S | P x.val} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun x hx =>
        (hl x).mono fun _ h e => hx (h.mp e)
    · exact isOpen_iff_mem_nhds.mpr fun x hx =>
        (hl x).mono fun _ h => h.mpr hx
  exact Set.eq_univ_iff_forall.mp (h.eq_univ ⟨⟨0,hf₀⟩,hP⟩) ⟨1,hf₁⟩
