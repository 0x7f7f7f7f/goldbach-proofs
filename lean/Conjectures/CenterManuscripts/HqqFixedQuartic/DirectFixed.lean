import Conjectures.CenterManuscripts.HqqDenominatorGuard.IntegerWitnesses
import Conjectures.CenterManuscripts.CuspDegreeBoundary.DprmCore.BrFinal
import Conjectures.CenterManuscripts.HqqFixedQuartic.Coefficients
import Conjectures.CenterManuscripts.HqqFixedQuartic.Flatten

namespace HqqDirectFixed

open MvPolynomial HqqWitness HqqSpecialization

/-- Take a complete set with one parameter, which can absorb arbitrary computable reductions. -/
theorem complete_polynomial (hZ : IntegerTest) :
    ∃ k : ℕ, ∃ P : MvPolynomial (Fin (k+1)) ℤ, P.totalDegree ≤ 4 ∧
      ∀ V : ℕ → Prop, REPred V → ManyOneReducible V
        (fun e : ℕ => ∃ x : Fin k → ℚ,
          aeval (Fin.cons (e : ℚ) x : Fin (k+1) → ℚ) P = 0) := by
  classical
  obtain ⟨n, qs, _, hk⟩ := DprmCore.dprm_complete_quad
  let F : MvPolynomial (Fin 1 ⊕ Fin (n+1)) ℤ :=
    (X (Sum.inr 0) - X (Sum.inl 0)) ^ 2 + ∑ q ∈ qs.toFinset, (rename Sum.inr q) ^ 2
  have correct (e : ℕ) (z : Fin (n+1) → ℤ) :
      aeval (Sum.elim (fun _ : Fin 1 => (e : ℚ)) (fun i => (z i : ℚ))) F = 0 ↔
        z 0 = (e : ℤ) ∧ ∀ q ∈ qs, eval z q = 0 := by
    let y := Sum.elim (fun _ : Fin 1 => (e : ℚ)) (fun i => (z i : ℚ))
    have ev (q : MvPolynomial (Fin (n+1)) ℤ) :
        aeval y (rename Sum.inr q) = (eval z q : ℚ) := by
      rw [aeval_rename]
      exact eval_cast z q
    change aeval y F = 0 ↔ _
    simp only [F, map_add, map_pow, map_sub, aeval_X, map_sum, ev]
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      sq_eq_zero_iff, sub_eq_zero, Finset.sum_sq_eq_zero_iff]
    simp only [y, Sum.elim_inl, Sum.elim_inr, List.mem_toFinset, Int.cast_eq_zero]
    norm_cast
  obtain ⟨B, hB, R, hr⟩ := restrict hZ F
  obtain ⟨m, Q, hq⟩ := first R
  obtain ⟨k, P, hd, hp⟩ := HqqFixedReduction.project Q
  refine ⟨k, P, hd, fun V hV => ?_⟩
  obtain ⟨g, hg, h⟩ := hk.2 V hV
  refine ⟨g, hg, fun e => ?_⟩
  change V e ↔ ∃ x : Fin k → ℚ, aeval (Fin.cons (g e : ℚ) x : Fin (k+1) → ℚ) P = 0
  rw [hp, hq, hr]
  exact (h e).trans (exists_congr fun z => (correct (g e) z).symm)

theorem fixed (hz : IntegerTest) :
    ∃ n : ℕ, ∀ V : ℕ → Prop, REPred V → ∃ f : ℕ → Code, Computable f ∧
      ∀ e : ℕ, (∀ t ∈ f e, t.2.length ≤ 4 ∧ ∀ j ∈ t.2, j < n) ∧
        (V e ↔ ∃ x : Fin n → ℚ, aeval x (decode n (f e)) = 0) := by
  obtain ⟨n, P, hd, hp⟩ := complete_polynomial hz
  let move : Fin (n+1) → Fin 1 ⊕ Fin n := Fin.cases (Sum.inl 0) Sum.inr
  let Q := rename move P
  let a := fun e : ℕ => fun _ : Fin 1 => (e : ℤ)
  have hc := specialize_primrec Q a (fun _ => hqqE_prim_cast)
  refine ⟨n, fun V hV => ?_⟩
  obtain ⟨g, hg, he⟩ := hp V hV
  refine ⟨fun e => specialize Q (a (g e)), hc.to_comp.comp hg, fun e => ⟨?_, ?_⟩⟩
  · intro t ht
    obtain ⟨h, h'⟩ := valid Q (a (g e)) t ht
    exact ⟨h.trans ((totalDegree_rename_le _ _).trans hd), h'⟩
  · refine (he e).trans (exists_congr fun x => ?_)
    have heval : (Sum.elim (fun j => (a (g e) j : ℚ)) x) ∘ move =
        (Fin.cons (g e : ℚ) x : Fin (n+1) → ℚ) := by
      funext j
      cases j using Fin.cases <;> simp [a, move]
    rw [eval_specialize, show Q = rename move P from rfl, aeval_rename, heval]

end HqqDirectFixed
