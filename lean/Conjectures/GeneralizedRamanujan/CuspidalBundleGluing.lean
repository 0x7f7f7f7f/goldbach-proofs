import Mathlib
import Conjectures.GeneralizedRamanujan.BundleLevelTest

set_option maxHeartbeats 900000 in
theorem Conjectures.GeneralizedRamanujan.CuspidalBundleGluing : (by
  classical
  exact ∀ (F : Type) [Field F] (n m : ℕ)
 (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m)
 (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
 (I : ResearchSupport.Defs.Ramanujan.C3.PureInnerIndex G.group)
 (J : ∀ i : I.I, i ≠ I.neutral → ResearchSupport.Defs.Ramanujan.C3.InnerPresentation (I.rep i))
 (Λ : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
 (_K : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic),
 ∃ (X : Submodule ℂ (I.I → G.group.adelic → ℂ))
   (j : ∀ K : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic, ResearchSupport.Defs.Ramanujan.C3.CuspidalBundle k I J Λ K.group →ₗ[ℂ] X),
 (∀ K x i, (j K x).val i = (x i).val) ∧
 (∀ x : X, ∃ K y, j K y = x) ∧
 ∀ T : ResearchSupport.Defs.Ramanujan.C3.BundleOperators k I J Λ B, ResearchSupport.Defs.Ramanujan.C3.BundleCompatible k I J Λ T →
 ∃! A : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J → Module.End ℂ X,
 ∀ w K y, A w (j K y) = j K (T K w y)) := by
  classical
  intro F hF n m G B k hk hfin alg ff I J Λ top K₀
  let D := ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic
  let V := fun K : D => ResearchSupport.Defs.Ramanujan.C3.CuspidalBundle k I J Λ K.group
  let r := fun (K L : D) (h : L.group ≤ K.group) =>
    ResearchSupport.Defs.Ramanujan.C3.refineBundle k I J Λ h K.compact L.op
  let X : Submodule ℂ (I.I → G.group.adelic → ℂ) :=
    { carrier := {f | ∃ (K : D) (x : V K), (fun i => (x i).val) = f}
      zero_mem' := ⟨K₀,0,rfl⟩, add_mem' := by
        rintro _ _ ⟨K,x,rfl⟩ ⟨L,y,rfl⟩
        exact ⟨K.common L,r K (K.common L) inf_le_left x + r L (K.common L) inf_le_right y,rfl⟩
      smul_mem' := by
        rintro a _ ⟨K,x,rfl⟩
        exact ⟨K,a • x,rfl⟩ }
  let j : ∀ K : D, V K →ₗ[ℂ] X := fun K =>
    { toFun := fun x => ⟨fun i => (x i).val,K,x,rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have full : ∀ x : X, ∃ K y, j K y = x := by
    intro x
    obtain ⟨K,y,h⟩ := x.property
    exact ⟨K,y,Subtype.ext h⟩
  refine ⟨X,j,fun _ _ _ => rfl,full,?_⟩
  intro T ht
  have hfull := full
  choose K y hy using hfull
  let W := ResearchSupport.Defs.Ramanujan.C3.ExcursionWord (Field.absoluteGaloisGroup F) B.G B.J
  let f : W → X → X := fun w x => j (K x) (T (K x) w (y x))
  have act (w : W) (L : D) (z : V L) : f w (j L z) = j L (T L w z) := by
    let x := j L z
    let M := (K x).common L
    have a : M.group ≤ (K x).group := inf_le_left
    have b : M.group ≤ L.group := inf_le_right
    have e : r (K x) M a (y x) = r L M b z := by
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val (hy x)) i)
    change j M (r (K x) M a (T (K x) w (y x))) = j M (r L M b (T L w z))
    dsimp only [r] at e ⊢
    rw [ht _ _ a,ht _ _ b,e]
  let A : W → Module.End ℂ X := fun w =>
    { toFun := f w
      map_add' := by
        intro u v
        obtain ⟨R,x,rfl⟩ := full u
        obtain ⟨S,z,rfl⟩ := full v
        let M := R.common S
        let a := r R M inf_le_left x
        let b := r S M inf_le_right z
        change f w (j M a + j M b) = f w (j M a) + f w (j M b)
        rw [← map_add,act,act,act,map_add,map_add]
      map_smul' := by
        intro c u
        obtain ⟨R,x,rfl⟩ := full u
        change f w (c • j R x) = c • f w (j R x)
        rw [← map_smul,act,act,map_smul,map_smul] }
  refine ⟨A,act,?_⟩
  intro C hc
  funext w
  apply LinearMap.ext
  intro u
  obtain ⟨R,x,rfl⟩ := full u
  exact (hc w R x).trans (act w R x).symm
