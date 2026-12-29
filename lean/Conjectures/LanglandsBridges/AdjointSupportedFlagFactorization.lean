import Mathlib

theorem Conjectures.LanglandsBridges.AdjointSupportedFlagFactorization : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      let E := AlgebraicClosure (Padic p)
      let C := Σ n : ℕ, Submodule E (Fin n → E)
      let V := fun x : C => Fin x.1 → E
      let H := fun x : C => (V x) ⧸ x.2
      let q := fun x : C => x.2.mkQ
      ∀ (T A U Z Y W P : ℤ → C) (ε : E), (ε = 1 ∨ ε = -1) →
        ∀ a : ℤ,
          let b := a + 2
          ∀ (pull : V (T a) →ₗ[E] V (A a))
            (res : V (A a) →ₗ[E] V (U a))
            (cup : V (A a) →ₗ[E] V (Z b))
            (openCup : V (U a) →ₗ[E] V (Y b))
            (exc : V (Z b) →ₗ[E] V (Y b))
            (ext : V (Y b) →ₗ[E] V (W b))
            (forget : V (Z b) →ₗ[E] V (P b))
            (costalk : V (W b) →ₗ[E] V (P b))
            (pur : V (P b) →ₗ[E] V (T a)),
            (∀ x ∈ (T a).2, pull x ∈ (A a).2) →
            (∀ x ∈ (A a).2, res x ∈ (U a).2) →
            (∀ x ∈ (A a).2, cup x ∈ (Z b).2) →
            (∀ x ∈ (U a).2, openCup x ∈ (Y b).2) →
            (∀ x ∈ (Z b).2, exc x ∈ (Y b).2) →
            (∀ x ∈ (Y b).2, ext x ∈ (W b).2) →
            (∀ x ∈ (Z b).2, forget x ∈ (P b).2) →
            (∀ x ∈ (W b).2, costalk x ∈ (P b).2) →
            (∀ x ∈ (P b).2, pur x ∈ (T a).2) →
            (∀ x, exc (cup x) - openCup (res x) ∈ (Y b).2) →
            (∀ x, costalk (ext (exc x)) - forget x ∈ (P b).2) →
            (∀ x, pur (forget (cup (pull x))) - (2*ε) • x ∈ (T a).2) →
            ∃ (r : H (T a) →ₗ[E] H (U a))
              (l : H (U a) →ₗ[E] H (W b))
              (s : H (W b) →ₗ[E] H (T a)),
              (∀ x, r (q (T a) x) = q (U a) (res (pull x))) ∧
              (∀ x, l (q (U a) x) = q (W b) (ext (openCup x))) ∧
              (∀ x, s (q (W b) x) = q (T a) (pur (costalk x))) ∧
              Function.Injective r ∧ Function.Surjective s ∧
              (∀ x, s (l (r x)) = (2*ε) • x)) := by
  classical
  intro p _ _ E C V H q T A U Z Y W P ε hε a b pull res cup openCup exc ext forget costalk pur
    hp hr _ ho _ he _ hc hu h₁ h₂ h₃
  let r : H (T a) →ₗ[E] H (U a) :=
    (T a).2.mapQ (U a).2 (res.comp pull) (fun _ hx => hr _ (hp _ hx))
  let l : H (U a) →ₗ[E] H (W b) :=
    (U a).2.mapQ (W b).2 (ext.comp openCup) (fun _ hx => he _ (ho _ hx))
  let s : H (W b) →ₗ[E] H (T a) :=
    (W b).2.mapQ (T a).2 (pur.comp costalk) (fun _ hx => hu _ (hc _ hx))
  have hn : 2 * ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hcomp (u : H (T a)) : s (l (r u)) = (2 * ε) • u := by
    obtain ⟨x,rfl⟩ := (T a).2.mkQ_surjective u
    rw [← map_smul]
    apply (Submodule.Quotient.eq (T a).2).mpr
    have h := hu _ (hc _ (he _ (h₁ (pull x))))
    have h' := hu _ (h₂ (cup (pull x)))
    simp only [map_sub] at h h'
    have hz := (T a).2.add_mem ((T a).2.sub_mem h' h) (h₃ x)
    rw [sub_sub_sub_cancel_left,sub_add_sub_cancel] at hz
    exact hz
  refine ⟨r,l,s,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_,hcomp⟩
  · intro x y h
    apply smul_right_injective (H (T a)) hn
    change (2*ε) • x = (2*ε) • y
    rw [← hcomp,← hcomp,h]
  · intro x
    exact ⟨l (r ((2*ε)⁻¹ • x)), by rw [hcomp, smul_inv_smul₀ hn]⟩
