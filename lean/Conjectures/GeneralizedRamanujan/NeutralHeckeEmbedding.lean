import Conjectures.GeneralizedRamanujan.NeutralHeckeEmbedding.HeckeEmbedding
import Conjectures.GeneralizedRamanujan.AdelicGroupTopology
open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.C3.GroupModel

theorem Conjectures.GeneralizedRamanujan.NeutralHeckeEmbedding :
  (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V) (e : V →ₗ[ℂ] ℂ) (K Z : Subgroup G.group.adelic) (I : Type) [Finite I] (o : I), ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π → e ≠ 0 → ResearchSupport.Defs.Ramanujan.C3.GroupModel.RationalEval k π e → ResearchSupport.Defs.Ramanujan.C3.CompactModuloCenter G k π e → IsOpen (K : Set G.group.adelic) → Z ≤ π.ker → (∃ C : Set G.group.adelic, IsCompact C ∧ ∀ z : Subgroup.center G.group.adelic, ∃ a ∈ (G.group.diagonal k).range, ∃ b ∈ Z, ∃ c ∈ C, z.val = a * b * c) → ∃ j : ResearchSupport.Defs.Ramanujan.C3.GroupModel.fixedSpace π K →ₗ[ℂ] (I → G.group.adelic → ℂ), Function.Injective j ∧ (∀ x g, j x o g = e (π g x.val)) ∧ (∀ x i, i ≠ o → j x i = 0) ∧ (∀ x i, ∀ a ∈ (G.group.diagonal k).range, ∀ b ∈ Z, ∀ g, ∀ u ∈ K, j x i (a*b*g*u) = j x i g) ∧ (∀ x, ∃ s : Set G.group.adelic, s.Finite ∧ ∀ i g, j x i g ≠ 0 → ∃ a ∈ (G.group.diagonal k).range, ∃ b ∈ Z, ∃ t ∈ s, ∃ u ∈ K, g = a * b * t * u) ∧ ∀ (d : ℕ) (t : Fin d → G.group.adelic), (∀ a ∈ K, ∃ p : Equiv.Perm (Fin d), ∀ i, ∃ u ∈ K, a * t i = t (p i) * u) → ∃ T : Module.End ℂ (ResearchSupport.Defs.Ramanujan.C3.GroupModel.fixedSpace π K), (∀ x, (T x).val = ∑ i, π (t i) x.val) ∧ ∀ x i g, j (T x) i g = ∑ b, j x i (g * t b)) := by
  classical
  intro F k _ _ _ _ _ n G V _ _ π e K Z I _ o hπ he hr hc ho hz hZ
  let _ : IsTopologicalGroup G.group.adelic :=
    Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n G.group
  let j : fixedSpace π K →ₗ[ℂ] (I → G.group.adelic → ℂ) :=
    (LinearMap.single ℂ (fun _ : I => G.group.adelic → ℂ) o).comp (evaluationMap π e K)
  have base (x : fixedSpace π K) (g) : j x o g = e (π g x.val) := by
    simp [j,evaluationMap]
  have off (x : fixedSpace π K) (i) (hi : i ≠ o) : j x i = 0 := by
    simp [j,hi]
  refine ⟨j,?_,base,off,?_,?_,?_⟩
  · let T : V →ₗ[ℂ] (G.group.adelic → ℂ) :=
      { toFun := fun x g => e (π g x)
        map_add' := by intro x y; funext g; simp
        map_smul' := by intro a x; funext g; simp }
    have hk : LinearMap.ker T = ⊥ := by
      apply (hπ.1.2 (LinearMap.ker T) ?_).resolve_right
      · intro ht
        apply he
        ext x
        have hx : T x = 0 := LinearMap.mem_ker.mp (by rw [ht]; exact Submodule.mem_top)
        simpa [T] using congrFun hx 1
      · intro a x hx
        apply LinearMap.mem_ker.mpr
        funext g
        simpa [T,mul_apply_eq_comp] using congrFun (LinearMap.mem_ker.mp hx) (g*a)
    intro x y h
    apply Subtype.ext
    apply LinearMap.ker_eq_bot.mp hk
    funext g
    change e (π g x.val) = e (π g y.val)
    rw [← base,← base,h]
  · intro x i a ha b hb g u hu
    by_cases hi : i = o
    · subst i
      have hb' : π b = 1 := hz hb
      rw [base,base,map_mul,mul_apply_eq_comp,x.property u hu,map_mul,mul_apply_eq_comp,
          map_mul,mul_apply_eq_comp,hr a ha,hb']
      rfl
    · simp [off x i hi]
  · intro x
    obtain ⟨s,hs,hh⟩ := (evaluation_with_cover k Z hZ hr hc hz ho x).2
    refine ⟨s,hs,fun i g hg => ?_⟩
    by_cases hi : i = o
    · subst i
      rw [base] at hg
      exact hh g hg
    · exact (hg (by rw [off x i hi]; rfl)).elim
  · intro d t ht
    refine ⟨heckeFixed π ht,fun _ => rfl,fun x i g => ?_⟩
    by_cases hi : i = o
    · subst i
      simp only [base]
      change e (π g (∑ j, π (t j) x.val)) = ∑ j, e (π (g * t j) x.val)
      simp only [map_sum,map_mul,mul_apply_eq_comp]
    · simp [off _ i hi]
