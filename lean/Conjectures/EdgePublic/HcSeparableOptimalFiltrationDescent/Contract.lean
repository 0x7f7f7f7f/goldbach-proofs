import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.DescCoeffs

namespace OptDesc

open Polynomial

private theorem nil_of_contraction {F : Type} [Field F] [Infinite F] {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) F)
    (P : Matrix (Fin n) (Fin n) (Polynomial F)) (hP : P.map (eval 0) = 0)
    (h : ∀ t : Fˣ, ∃ u : (Matrix (Fin n) (Fin n) F)ˣ,
      (u : Matrix (Fin n) (Fin n) F) * Y * (↑u⁻¹ : Matrix (Fin n) (Fin n) F) =
        P.map (eval (t : F))) : IsNilpotent Y := by
  have hcoeff (x : F) (j : ℕ) : eval x (P.charpoly.coeff j) =
      (P.map (eval x)).charpoly.coeff j := by
    change (evalRingHom x) _ = (P.map (evalRingHom x)).charpoly.coeff j
    rw [Matrix.charpoly_map, coeff_map]
  have const (j : ℕ) : P.charpoly.coeff j = C (Y.charpoly.coeff j) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : F))).mono
    intro x hx
    obtain ⟨u,hu⟩ := h (Units.mk0 x hx.2)
    change eval x _ = eval x _
    rw [eval_C, hcoeff, ← show _ = P.map (eval x) from hu,
      Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  have hc : Y.charpoly = X ^ Fintype.card (Fin n) := by
    ext j
    have h0 := hcoeff 0 j
    rw [const, eval_C, hP, Matrix.charpoly_zero] at h0
    exact h0
  refine ⟨Fintype.card (Fin n), ?_⟩
  have ch := Matrix.aeval_self_charpoly Y
  rw [hc, map_pow, aeval_X] at ch
  exact ch

theorem contract : let Mat:=fun (n:ℕ) (R:Type) => Matrix (Fin n) (Fin n) R
∀ (F L:Type) [Field F] [Infinite F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] (n:ℕ)
 (G M:Subgroup (Mat n F)ˣ)
 (U V:Subgroup (Mat n L)ˣ)
 (g m:Submodule F (Mat n F)),
 let incl:=Matrix.GeneralLinearGroup.map (algebraMap F L)
 let unit:Fˣ →* Lˣ:=Units.map (algebraMap F L).toMonoidHom
 let geo:=fun (H:Subgroup (Mat n L)ˣ) (X:Mat n F) =>
   ∃ co:Lˣ →* (Mat n L)ˣ,
    (∀ t,co t∈H) ∧
    (∀ (τ:L ≃ₐ[F] L) (t:Fˣ),((co (unit t):Mat n L).map τ)=
      (co (unit t):Mat n L)) ∧
    ∃ (S:Finset ℤ) (a:ℤ → Mat n L),
    (∀ t:Lˣ,(co t:Mat n L)=∑ j∈S,(t:L)^j • a j) ∧
    ∃ P:Mat n (Polynomial L),P.map (Polynomial.eval 0)=0 ∧
    ∀ t:Lˣ,(co t:Mat n L)*X.map (algebraMap F L)*
      (↑(co t)⁻¹:Mat n L)=P.map (Polynomial.eval (t:L))
 let contract:=fun H:Subgroup (Mat n F)ˣ =>
   {X:Mat n F | ∃ co:Fˣ →* H,
    ∃ (S:Finset ℤ) (a:ℤ → Mat n F),
    (∀ t:Fˣ,((co t).val:Mat n F)=∑ j∈S,(t:F)^j • a j) ∧
    ∃ P:Mat n (Polynomial F),P.map (Polynomial.eval 0)=0 ∧
    ∀ t:Fˣ,((co t).val:Mat n F)*X*
      (↑((co t).val)⁻¹:Mat n F)=P.map (Polynomial.eval (t:F))}
 (∀ x,incl x∈U ↔ x∈G) → (∀ x,incl x∈V ↔ x∈M) → m≤g →
 (∀ X∈g,IsNilpotent X → geo U X) →
 (∀ X∈m,IsNilpotent X → geo V X) →
 (∀ X,geo U X → X∈contract G) ∧ (∀ X,geo V X → X∈contract M) ∧
 (∀ X∈g,(IsNilpotent X ↔ X∈contract G)) ∧
 (∀ X∈m,(IsNilpotent X ↔ X∈contract M)) ∧
 (m:Set (Mat n F))∩contract G=
   (m:Set (Mat n F))∩contract M := by
  intro Mat F L _ _ _ _ _ _ n G M U V g m incl unit geo contract hu hv hmg hg hm
  have de (H : Subgroup (Mat n F)ˣ) (W : Subgroup (Mat n L)ˣ)
      (hw : ∀ x, incl x ∈ W ↔ x ∈ H) (X : Mat n F) (hx : geo W X) :
      X ∈ contract H := by
    obtain ⟨co, ho, hfix, S, a, ha, P, hp, hp'⟩ := hx
    obtain ⟨μ, Q, c, _, _, hc, _, hq, hq'⟩ :=
      DescCoeffsCommon.descend n H W co X P S a hfix hw ho ha hp hp'
    exact ⟨μ, S, c, hc, Q, hq, hq'⟩
  have ni (H : Subgroup (Mat n F)ˣ) (X : Mat n F) (hx : X ∈ contract H) :
      IsNilpotent X := by
    obtain ⟨co, _, _, _, P, hp, hp'⟩ := hx
    exact nil_of_contraction X P hp (fun t => ⟨(co t).val, hp' t⟩)
  have ng : ∀ X ∈ g, IsNilpotent X ↔ X ∈ contract G :=
    fun X hx => ⟨fun hn => de G U hu X (hg X hx hn), ni G X⟩
  have nm : ∀ X ∈ m, IsNilpotent X ↔ X ∈ contract M :=
    fun X hx => ⟨fun hn => de M V hv X (hm X hx hn), ni M X⟩
  refine ⟨de G U hu, de M V hv, ng, nm, ?_⟩
  apply Set.ext
  intro X
  exact ⟨fun hx => ⟨hx.1, (nm X hx.1).mp (ni G X hx.2)⟩,
    fun hx => ⟨hx.1, (ng X (hmg hx.1)).mp (ni M X hx.2)⟩⟩

end OptDesc
