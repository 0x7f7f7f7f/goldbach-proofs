import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.WeilGenerators
import Conjectures.GeneralizedRamanujan.InertiaCompatibleTriple.CompatibleTriple
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section

theorem weilDeligneLift
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (S : LieSubalgebra ℂ L) [LieAlgebra.IsKilling ℂ S]
    (π : L →ₗ[ℂ] Module.End ℂ V) (htan : ∀ a, Tangent G (π a))
    (hπ : ∀ a b, π ⁅a,b⁆ = π a * π b - π b * π a)
    (W : Type) [Group W] (U : Subgroup W) (w : W)
    (hw : Subgroup.closure (insert w (U : Set W)) = ⊤)
    (r : W →* G) (z : W →* ℂˣ) (hu : ∀ u : U, z u = 1)
    (I : Type) [Group I] [Fintype I] (q : U →* I)
    (ι : I → L ≃ₗ⁅ℂ⁆ L) (σ : L ≃ₗ⁅ℂ⁆ L) (τ : Equiv.Perm I)
    (hi : ∀ i j v, ι i (ι j v) = ι (i*j) v)
    (ht : ∀ i v, σ (ι i v) = ι (τ i) (σ v))
    (hs : Module.End.IsSemisimple σ.toLinearEquiv.toLinearMap)
    (hr : ∀ a, (r w).val.val * π a = π (σ a) * (r w).val.val)
    (hri : ∀ (u : U) a, (r u).val.val * π a = π (ι (q u) a) * (r u).val.val)
    (e : L) (hz : σ e = (z w ^ 2 : ℂˣ).val • e) (hie : ∀ i, ι i e = e)
    (he : e ∈ S) (hn : IsNilpotent (LieAlgebra.ad ℂ L e)) :
    ∃ (n : ℕ) (ψ : W × SL →* G), 2 ≤ n ∧ (π e) ^ n = 0 ∧
      (∀ a, ψ (a,diagonal (z a)) = r a) ∧ (∀ u : U, ψ (u.val,1) = r u) ∧
      (∀ t, (ψ (1,upper t)).val.val = truncated n (π e) t) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ g,
        l ((ψ (1,g)).val.val v) = MvPolynomial.eval (entries g) p := by
  obtain ⟨h,f,tri,_,sf,ifx⟩ :=
    tripleInAmbient L S I ι σ τ (z w ^ 2) e hi ht hs hz hie he hn
  have relations : ⁅e,f⁆ = h ∧ ⁅h,e⁆ = (2 : ℂ) • e ∧ ⁅h,f⁆ = -((2 : ℂ) • f) := by
    rcases tri with htr | ⟨rfl,rfl,rfl⟩
    · exact ⟨htr.lie_e_f,htr.lie_h_e_smul ℂ,htr.lie_lie_smul_f ℂ⟩
    · simp
  have ef (v : V) : π e (π f v) = π f (π e v) + π h v := by
    rw [← relations.1,hπ,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    abel
  have eh (v : V) : π e (π h v) = π h (π e v) - (2 : ℂ) • π e v := by
    have hh := congrArg (fun x => π x v) relations.2.1
    simp only [hπ,LinearMap.sub_apply,mul_apply_eq_comp,map_smul,LinearMap.smul_apply] at hh
    rw [← hh]
    abel
  have hf (v : V) : π h (π f v) = π f (π h v) - (2 : ℂ) • π f v := by
    have hh := congrArg (fun x => π x v) relations.2.2
    simp only [hπ,LinearMap.sub_apply,mul_apply_eq_comp,map_neg,LinearMap.neg_apply,
      map_smul,LinearMap.smul_apply] at hh
    simpa only [sub_eq_add_neg] using sub_eq_iff_eq_add'.mp hh
  have scale (a : L) (χ : W →* ℂˣ) (hχ : ∀ u : U, χ u = 1)
      (ha : σ a = (χ w : ℂ)^2 • a) (ia : ∀ i, ι i a = a) (g : W) :
      (r g).val.val * π a = ((χ g : ℂ)^2 • π a) * (r g).val.val := by
    apply extendScaling (G.subtype.comp r) χ (π a) _ hw _ g
    rintro b (rfl | hb)
    · simpa [ha] using hr a
    · simpa [ia,hχ ⟨b,hb⟩] using hri ⟨b,hb⟩ a
  have se := scale e z hu (by simpa using hz) hie
  have sl := scale f z⁻¹ (by simp [hu]) (by simpa using sf) (fun i => (ifx i).2)
  obtain ⟨n,ψ,h2,hnil,_,hd,hrU,_,hp⟩ :=
    parameterInGroup V G hc W r z (π e) (π h) (π f) ef eh hf (htan e) (htan f) se sl
  exact ⟨n,ψ,h2,hnil,hd,fun u => by simpa [hu] using hd u,hrU,hp⟩

end
end ResearchSupport.Defs.Ramanujan.Integration
