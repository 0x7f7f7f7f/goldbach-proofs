import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD

/- EDGE-Public IV C3 line 336 and II V1. Compare both independent completions
and compute the differential used to test openness. -/
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.Integration

theorem Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison :
  (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (G J : Subgroup (Module.End ℂ V)ˣ) [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    let P := MvPolynomial (Module.End ℂ V →ₗ[ℂ] ℂ) ℂ
    let ev := fun (p : P) (x : Module.End ℂ V) => MvPolynomial.eval (fun l => l x) p
    let van := fun p : P => ∀ u ∈ J, ev p u.val = 0
    let T := fun X : Module.End ℂ V => ∀ p : P, van p → HasDerivAt (fun t : ℂ => ev p (1 + t • X)) 0 0
    let C := fun g : G => LinearMap.mulLeftRight ℂ (g.val.val, (g.val⁻¹).val)
    J ≤ G → (∀ u ∈ G, ∀ g ∈ J, u*g*u⁻¹ ∈ J) →
    (∀ u : (Module.End ℂ V)ˣ, (∀ p : P, van p → ev p u.val = 0) → u ∈ J) →
    (∀ (x : Module.End ℂ V) (l : Module.End ℂ V →ₗ[ℂ] ℂ), Continuous (fun g : G => l (C g x))) →
    ∀ (W : Type) [Group W] (r : W →* G) (z : W →* ℂˣ) (w : W), ‖(z w : ℂ)‖ < 1 →
    let D := fun x => T x ∧ ∀ a, C (r a) x = (z a : ℂ)^2 • x
    let O := fun x => ∃ p : P, ev p x ≠ 0 ∧ ∀ y, D y → ev p y ≠ 0 →
      ∃ g ∈ J, (∀ a, Commute g (r a).val) ∧ g.val*x = y*g.val
    let S := Matrix.SpecialLinearGroup (Fin 2) ℂ
    let R := fun (x : Module.End ℂ V) (φ : W × S →* G) =>
      (∀ a, φ (a,Matrix.SpecialLinearGroup.diag2 (z a : ℂ) (z a).ne_zero) = r a) ∧
      ∃ n : ℕ, 2 ≤ n ∧ x^n = 0 ∧ ∀ t : ℂ,
        (φ (1,Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t)).val.val =
        ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • x^k
    ∀ N, D N → ∀ φ, R N φ → IsCompact (closure (Set.range fun a : W => φ (a,1))) →
    (∀ B, D B → ∃ Y, T Y ∧ (∀ a, Commute (r a).val.val Y) ∧ Y*N-N*Y = B) ∧
    (O N → ∀ M, D M → O M → ∀ ψ, R M ψ →
      (∃ u : G, u.val ∈ J ∧ (∀ a, u*r a*u⁻¹ = r a) ∧ C u N = M ∧
        ∀ a, u * φ a * u⁻¹ = ψ a) ∧ IsCompact (closure (Set.range fun a : W => ψ (a,1))))) := by
  intro V _ _ _ G J _ _ _ P ev van T C hj hn hc hcont W _ r z w hw D O S R N hN φ hp hk
  refine ⟨fun B hB => compactDifferential J hn r z w hw φ N hp hN.1 hN.2 hcont hk B hB.1 hB.2,?_⟩
  intro oN M hM oM ψ hq
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  let A := monodromySpace L (G.subtype.comp r) (z^2)
  have op (x : A) (hx : O x.val) : OpenMonodromy J L (G.subtype.comp r) (z^2) x := by
    obtain ⟨p,hp,ho⟩ := hx
    exact ⟨p,hp,fun b hb => ho b.val ⟨(hL _).mp b.property.1,b.property.2⟩ hb⟩
  let X : A := ⟨N,(hL _).mpr hN.1,hN.2⟩
  let Y : A := ⟨M,(hL _).mpr hM.1,hM.2⟩
  obtain ⟨u,hj',hr,he,hu⟩ := openParameterMatch J hj hc hn L (fun x => (hL x).mp)
    r z X Y (op X oN) (op Y oM) φ ψ hp hq
  exact ⟨⟨u,hj',hr,he,hu⟩,(transferWeilCompact (MonoidHom.id G) φ ψ u hu hk).1⟩
