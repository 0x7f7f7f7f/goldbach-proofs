import Mathlib

theorem Conjectures.LanglandsBridges.DanusAdjointDualCoordinateAbsorption : (by
  classical
  exact
    ∀ (k U X : Type) [Field k] [AddCommGroup U] [Module k U]
      [AddCommGroup X] [Module k X] (M : U ≃ₗ[k] U) (N : X →ₗ[k] U)
      (a : Module.Dual k U) (b : Module.Dual k X),
      ∃! e : Equiv.Perm (Module.Dual k U × Module.Dual k X),
        ∀ p u x, (e p).1 (M u + N x) + (e p).2 x =
          p.1 u + p.2 x + a u + b x) := by
  intro k U X _ _ _ _ _ M N a b
  let F : Module.Dual k U × Module.Dual k X → Module.Dual k U × Module.Dual k X :=
    fun p =>
      ( (p.1 + a).comp (M.symm : U →ₗ[k] U),
        p.2 + b - ((p.1 + a).comp (M.symm : U →ₗ[k] U)).comp N )
  let G : Module.Dual k U × Module.Dual k X → Module.Dual k U × Module.Dual k X :=
    fun q =>
      ( q.1.comp (M : U →ₗ[k] U) - a,
        q.2 - b + q.1.comp N )
  have hGF : ∀ p, G (F p) = p := by
    intro p
    cases p with
    | mk p1 p2 =>
      simp [F, G, LinearMap.comp_assoc, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  have hFG : ∀ q, F (G q) = q := by
    intro q
    cases q with
    | mk q1 q2 =>
      simp [F, G, LinearMap.comp_assoc, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  let e : Equiv.Perm (Module.Dual k U × Module.Dual k X) :=
    Equiv.mk F G hGF hFG
  have he : ∀ p u x, (e p).1 (M u + N x) + (e p).2 x =
      p.1 u + p.2 x + a u + b x := by
    intro p u x
    cases p with
    | mk p1 p2 =>
      simp [e, F, LinearMap.comp_apply, LinearEquiv.symm_apply_apply]
      ring
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply Equiv.ext
  intro p
  cases p with
  | mk p1 p2 =>
    set f : Module.Dual k U := (e' (p1, p2)).1
    set g : Module.Dual k X := (e' (p1, p2)).2
    have hf : f = (p1 + a).comp (M.symm : U →ₗ[k] U) := by
      ext v
      have hv := he' (p1, p2) (M.symm v) 0
      simpa [f, g] using hv
    have hg : g = p2 + b - f.comp N := by
      ext x
      have hx : f (N x) + g x = p2 x + b x := by
        have h0 := he' (p1, p2) 0 x
        simpa [f, g] using h0
      rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, eq_sub_iff_add_eq, add_comm]
      exact hx
    show (e' (p1, p2)) = e (p1, p2)
    rw [show e' (p1, p2) = (f, g) from rfl]
    show (f, g) = F (p1, p2)
    rw [hf, hg, hf]
