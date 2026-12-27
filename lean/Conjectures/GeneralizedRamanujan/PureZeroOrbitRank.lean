import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD

theorem Conjectures.GeneralizedRamanujan.PureZeroOrbitRank : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B), ResearchSupport.Defs.Ramanujan.C3.PureZero P → ∀ X : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X → (∀ a, ResearchSupport.Defs.Ramanujan.Integration.conjMap (P.r a).val X = (D.half a : ℂ)^2 • X) → ∃ Y, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J Y ∧ (∀ a, Commute (P.r a).val.val Y) ∧ Y*P.N-P.N*Y = X) := by
  -- EDGE-Public IV, C3, line 336. Use the bounded completion of II V1.
  classical
  intro W V _ _ _ _ _ D B P hp X ht hx
  obtain ⟨φ, ⟨⟨hd,n,hn,he,hu⟩,_,_⟩, hweil⟩ := hp
  obtain ⟨p⟩ := ResearchSupport.Defs.Ramanujan.Integration.recoverTriple B.J B.normal P.r D.half φ hd P.N P.tangent n hn he hu
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ B.J
  have hl : ∀ a ∈ L, ∀ b ∈ L, ResearchSupport.Defs.Ramanujan.Integration.weightOp a b ∈ L := fun a ha b h =>
    (hL _).mpr (Conjectures.GeneralizedRamanujan.TangentCommutator _ B.J a b
      ((hL _).mp ha) ((hL _).mp h))
  have hg : ∀ g ∈ B.G, ∀ a ∈ L, ResearchSupport.Defs.Ramanujan.Integration.conjMap g a ∈ L := fun g h a ha =>
    (hL _).mpr (Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J g (B.normal g h)
      a ((hL _).mp ha))
  have hw : ‖(D.half D.frob : ℂ)‖ < 1 := by
    have hs : ‖(D.half D.frob : ℂ)^2‖ < 1 :=
      ResearchSupport.Defs.Ramanujan.Integration.halfNorm_contracts D.degree D.q (by exact_mod_cast D.q_gt) D.frob D.degree_frob
    rw [norm_pow] at hs
    by_contra! h
    nlinarith
  let u := ResearchSupport.Defs.Ramanujan.Integration.weilUnits φ
  have hb : ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ c : ℝ, ∀ a : W, ‖l ((u a).val v)‖ ≤ c := hweil
  have hbd : ResearchSupport.Defs.Ramanujan.Integration.BoundedAdjoint u := by
    intro x l
    let b := Module.finBasis ℂ V
    let I := Fin (Module.finrank ℂ V)
    let R (i : I) : V →ₗ[ℂ] Module.End ℂ V := LinearMap.smulRightₗ (b.coord i)
    have ex (T : Module.End ℂ V) : T = ∑ i : I, R i (T (b i)) := by
      apply LinearMap.ext
      intro v
      rw [LinearMap.sum_apply]
      change T v = ∑ i : I, (b.repr v) i • T (b i)
      simpa only [map_sum, map_smul] using congrArg T (b.sum_repr v).symm
    have bd (v : V) (f : V →ₗ[ℂ] ℂ) : ∃ c : ℝ, ∀ a : W,
        ‖f ((u a).val (x (((u a)⁻¹).val v)))‖ ≤ c := by
      choose A hA using fun i : I => hb v ((b.coord i).comp x)
      choose C hC using fun i : I => hb (b i) f
      refine ⟨∑ i : I, A i * C i, fun a => ?_⟩
      let y := x (((u a)⁻¹).val v)
      have hy : f ((u a).val y) = ∑ i : I, (b.repr y) i * f ((u a).val (b i)) := by
        simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun v => f ((u a).val v)) (b.sum_repr y).symm
      change ‖f ((u a).val y)‖ ≤ _
      rw [hy]
      apply norm_sum_le_of_le
      intro i _
      have hi := hA i a⁻¹
      rw [map_inv] at hi
      have hx : ‖(b.repr y) i‖ ≤ A i := hi
      rw [norm_mul]
      exact mul_le_mul hx (hC i a) (norm_nonneg _) ((norm_nonneg _).trans hx)
    choose M hM using fun i : I => bd (b i) (l.comp (R i))
    refine ⟨∑ i : I, M i, fun a => ?_⟩
    change ‖l ((u a).val * x * ((u a)⁻¹).val)‖ ≤ _
    rw [ex ((u a).val * x * ((u a)⁻¹).val), map_sum]
    exact norm_sum_le_of_le _ fun i _ => hM i a
  obtain ⟨Y,hY,hy⟩ := ResearchSupport.Defs.Ramanujan.Integration.boundedDifferential (r := P.r) (z := D.half) L hl hg
    ⟨P.N,(hL _).mpr P.tangent,P.covariance⟩ p hbd D.frob hw ⟨X,(hL _).mpr ht,hx⟩
  exact ⟨Y,(hL _).mp hY,hy⟩
