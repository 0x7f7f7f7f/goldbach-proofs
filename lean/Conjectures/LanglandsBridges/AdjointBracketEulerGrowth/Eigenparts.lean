import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Projection

/-! Generalized weights of the infinitesimal symmetry add under multiplication.
    Thus its zero kernel lies in the fixed space of the projected torus,
    with no finite-dimensionality assumption on the full tensor quotient. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG.Monodromy

variable {K : Type} [Field K] {H : GroupSet K} {Y : EndV K} {D : EndQ K}

theorem gen_mul (h : Infinitesimal H Y D) {a b : K} {x y : Alg K}
    (hx : x ∈ D.maxGenEigenspace a) (hy : y ∈ D.maxGenEigenspace b) :
    x*y ∈ D.maxGenEigenspace (a+b) := by
  obtain ⟨m,hm⟩ := (D.mem_maxGenEigenspace a x).mp hx
  obtain ⟨n,hn⟩ := (D.mem_maxGenEigenspace b y).mp hy
  clear hx hy
  induction m generalizing x n y with
  | zero =>
    simp only [pow_zero,one_apply_eq_self] at hm
    rw [hm,zero_mul]
    exact Submodule.zero_mem _
  | succ m ih =>
    induction n generalizing y with
    | zero =>
      simp only [pow_zero,one_apply_eq_self] at hn
      rw [hn,mul_zero]
      exact Submodule.zero_mem _
    | succ n ih' =>
      have he : (D - (a+b) • 1) (x*y) =
          (D - a • 1) x * y + x * (D - b • 1) y := by
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,h.leibniz,
          sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,add_smul,LinearMap.add_apply]
        abel
      have hu : (D - (a+b) • 1) (x*y) ∈ D.maxGenEigenspace (a+b) := by
        rw [he]
        apply Submodule.add_mem
        · exact ih (x := (D - a • 1) x) (by rw [pow_succ,mul_apply_eq_comp] at hm; exact hm) _ hn
        · exact ih' (y := (D - b • 1) y) (by rw [pow_succ,mul_apply_eq_comp] at hn; exact hn)
      obtain ⟨k,hk⟩ := (D.mem_maxGenEigenspace _ _).mp hu
      exact (D.mem_maxGenEigenspace _ _).mpr ⟨k+1,by rw [pow_succ,mul_apply_eq_comp]; exact hk⟩

variable [CharZero K] {f : V8 K →ₗ[K] Space K} {δ : Direction} {g : Auto K}
  {v : EIC.I → K} {S : Alg K →ₐ[K] Alg K}

def eigenset (D : EndQ K) (v : EIC.I → K) (δ : Direction) (g : Auto K)
    (S : Alg K →ₐ[K] Alg K) : Set (Alg K) :=
  {z | ∃ a : EIC.L, z ∈ D.maxGenEigenspace (charge a v) ∧
    S (auto g z) = scale δ K a • auto g z}

theorem closed_mul (h : Infinitesimal H Y D)
    {x y : Alg K} (hx : x ∈ eigenset D v δ g S) (hy : y ∈ eigenset D v δ g S) :
    x*y ∈ eigenset D v δ g S := by
  obtain ⟨a,hx,he⟩ := hx
  obtain ⟨b,hy,hf⟩ := hy
  refine ⟨a+b,by rw [charge_add_left]; exact gen_mul h hx hy,?_⟩
  rw [map_mul,map_mul,he,hf,smul_mul_assoc,mul_smul_comm,smul_smul,scale_mul]

theorem closed_span (h : Infinitesimal H Y D)
    {x y : Alg K} (hx : x ∈ Submodule.span K (eigenset D v δ g S))
    (hy : y ∈ Submodule.span K (eigenset D v δ g S)) :
    x*y ∈ Submodule.span K (eigenset D v δ g S) := by
  let P := Submodule.span K (eigenset D v δ g S)
  refine (show P ≤ P.comap ((LinearMap.mul K (Alg K)).flip y) from ?_) hx
  apply Submodule.span_le.mpr
  intro u hu
  refine (show P ≤ P.comap (LinearMap.mul K (Alg K) u) from ?_) hy
  exact Submodule.span_le.mpr fun _ hw => Submodule.subset_span (closed_mul h hu hw)

theorem spans (h : Infinitesimal H Y D)
    (h1 : ∀ x : V8 K, letter K x ∈ Submodule.span K (eigenset D v δ g S))
    (z : Alg K) : z ∈ Submodule.span K (eigenset D v δ g S) := by
  obtain ⟨w,rfl⟩ := quot_surjective K z
  induction w using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨0,?_,by simp [scale_zero]⟩
    have h0 := h.leibniz 1 1
    rw [one_mul,mul_one,one_mul] at h0
    have hz : D 1 = 0 := add_left_cancel ((add_zero (D 1)).trans h0).symm
    apply Module.End.eigenspace_le_maxGenEigenspace
    exact Module.End.mem_eigenspace_iff.mpr (by simp [hz,charge,ip_zero_left])
  | ι x => exact h1 x
  | mul a b ha hb => rw [map_mul]; exact closed_span h ha hb
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem torus_fixed (h : Infinitesimal H Y D)
    (h1 : ∀ x : V8 K, letter K x ∈ Submodule.span K (eigenset D v δ g S))
    (hδ : ∀ a : EIC.L, charge a v = 0 → δ.wt a = 0) {z : Alg K} (hz : fixed H z) :
    S (auto g z) = auto g z := by
  let P := LinearMap.ker ((S.toLinearMap - LinearMap.id).comp (auto g).toLinearMap)
  let Z := D.maxGenEigenspace 0
  let U := ⨆ c, ⨆ _ : c ≠ 0, D.maxGenEigenspace c
  have hle : Submodule.span K (eigenset D v δ g S) ≤ (Z ⊓ P) ⊔ U := by
    apply Submodule.span_le.mpr
    rintro y ⟨a,ha,he⟩
    by_cases hc : charge a v = 0
    · refine (le_sup_left : Z ⊓ P ≤ (Z ⊓ P) ⊔ U) ⟨by rwa [hc] at ha,?_⟩
      change S (auto g y) - auto g y = 0
      have hs : scale δ K a = 1 := by simp [scale,hδ a hc]
      rw [he,hs,one_smul,sub_self]
    · exact (le_sup_right : U ≤ (Z ⊓ P) ⊔ U)
        ((show D.maxGenEigenspace (charge a v) ≤ U from le_iSup_of_le (charge a v) (le_iSup_of_le hc le_rfl)) ha)
  obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp (hle (spans h h1 z))
  have h0 : z ∈ Z := Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (by rw [h.zero _ hz,zero_smul]))
  have hw' : w ∈ Z := by
    rw [← he] at h0
    exact (Z.add_mem_iff_right hu.1).mp h0
  have hd : Disjoint Z U := iSupIndep_def.mp D.independent_maxGenEigenspace 0
  rw [Submodule.disjoint_def.mp hd _ hw' hw,add_zero] at he
  subst z
  exact sub_eq_zero.mp (show S (auto g u) - auto g u = 0 from hu.2)

end ABEG.Monodromy
