import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.MatrixAdjoint
import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.WeilDeligneLift
import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromySpace
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem inKillingPart {L : Type} [LieRing L] [LieAlgebra ℂ L] (S : LieSubalgebra ℂ L)
    (T : Module.End ℂ L) (k : ℕ) (hk : k ≠ 0) (hS : ∀ a, (T ^ k) a - a ∈ S)
    (x : L) (c : ℂ) (hc : ‖c‖ < 1) (hx : T x = c • x) : x ∈ S := by
  have hp (m : ℕ) : (T ^ m) x = c^m • x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,mul_apply_eq_comp,hx,map_smul,ih,smul_smul,pow_succ' c]
  have hn : c^k - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h := pow_lt_one₀ (norm_nonneg c) hc hk
    rw [← norm_pow,he,norm_one] at h
    exact (lt_irrefl _) h
  have h := hS x
  rw [hp,show c^k • x - x = (c^k - 1) • x by rw [sub_smul,one_smul]] at h
  simpa only [inv_smul_smul₀ hn] using S.smul_mem (c^k - 1)⁻¹ h

theorem matrixLift
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (L : LieSubalgebra ℂ (Module.End ℂ V)) (htan : ∀ a : L, Tangent G a.val)
    (closed : ∀ u ∈ G, ∀ x ∈ L, conjMap u x ∈ L)
    (S : LieSubalgebra ℂ L) [LieAlgebra.IsKilling ℂ S]
    (W : Type) [Group W] (U : Subgroup W) [U.Normal] (w : W)
    (hw : Subgroup.closure (insert w (U : Set W)) = ⊤)
    (r : W →* G) [Finite (inertiaImage r U)] (z : W →* ℂˣ)
    (hu : ∀ u : U, z u = 1) (hz : ‖(z w : ℂ)^2‖ < 1)
    (hs : (conjMap (r w).val).IsSemisimple)
    (hk : ∃ k : ℕ, k ≠ 0 ∧ ∀ x : L,
      ((inducedAdjoint L G closed (r w)).toLinearEquiv.toLinearMap ^ k) x - x ∈ S)
    (e : L) (he : conjMap (r w).val e.val = (z w : ℂ)^2 • e.val)
    (hi : ∀ u : U, conjMap (r u).val e.val = e.val) :
    ∃ (n : ℕ) (ψ : W × SL →* G), 2 ≤ n ∧ e.val ^ n = 0 ∧
      (∀ a, ψ (a,diagonal (z a)) = r a) ∧ (∀ u : U, ψ (u.val,1) = r u) ∧
      (∀ t, (ψ (1,upper t)).val.val = truncated n e.val t) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ g,
        l ((ψ (1,g)).val.val v) = MvPolynomial.eval (entries g) p := by
  let I := inertiaImage r U
  let : Fintype I := Fintype.ofFinite I
  let σ := inducedAdjoint L G closed (r w)
  let ι := fun i : I => inducedAdjoint L G closed i.val
  let q : U →* I := (r.comp U.subtype).rangeRestrict
  have se : σ e = (z w : ℂ)^2 • e := Subtype.ext he
  obtain ⟨k,hk,hS⟩ := hk
  have mem := inKillingPart S σ.toLinearEquiv.toLinearMap k hk hS e _ hz se
  have nil : IsNilpotent e.val := scaledNilpotent (r w).val e.val _
    (norm_pos_iff.mpr (pow_ne_zero 2 (Units.ne_zero _))) hz he
  have law (g : G) (a : L) :
      g.val.val * a.val = (inducedAdjoint L G closed g a).val * g.val.val := by
    change _ = (g.val.val * a.val * (g.val⁻¹).val) * g.val.val
    simp [mul_assoc]
  refine weilDeligneLift V G hc L S L.toSubmodule.subtype htan (fun _ _ => rfl)
    W U w hw r z hu I q ι σ (inertiaPerm r U w)
    (fun i j a => adjMultiplication L G closed i.val j.val a) ?_
    (adjSemisimple L G closed (r w) hs) (law (r w)) (fun u => law (r u))
    e ?_ ?_ mem (LieAlgebra.isNilpotent_ad_of_isNilpotent nil)
  · intro i a
    unfold ι σ
    rw [adjMultiplication,adjMultiplication,inertiaLaw]
  · simpa using se
  · intro i
    obtain ⟨u,h⟩ := i.property
    apply Subtype.ext
    change conjMap i.val.val e.val = _
    rw [← h]
    exact hi u

end
end ResearchSupport.Defs.Ramanujan.Integration
