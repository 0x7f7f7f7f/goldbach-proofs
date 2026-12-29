import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Reductivity
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Scaling

/-! Project the additive group of weights to the integers. The resulting
    torus has a nontrivial simple-root weight. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG.Monodromy

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}

theorem integral_projection (v : EIC.I → K) (hv : v ≠ 0) :
    ∃ δ : Direction, ∀ a : EIC.L, charge a v = 0 → δ.wt a = 0 := by
  let χ : EIC.L →+ K :=
    { toFun := fun a => charge a v
      map_zero' := by simp [charge,ip_zero_left]
      map_add' := fun a b => charge_add_left a b v }
  obtain ⟨i,hi⟩ := not_forall.mp (mt (charge_separates v) hv)
  let p := χ.toIntLinearMap
  have h : p.rangeRestrict (e i) ≠ 0 := fun he => hi (congrArg Subtype.val he)
  obtain ⟨L,hL⟩ := not_forall.mp (mt
    (Module.forall_dual_apply_eq_zero_iff ℤ (p.rangeRestrict (e i))).mp h)
  refine ⟨⟨(L.comp p.rangeRestrict).toAddMonoidHom,i,hL⟩,fun a ha => ?_⟩
  have hz : p.rangeRestrict a = 0 := Subtype.ext ha
  exact (congrArg L hz).trans (map_zero _)

theorem put_in_cartan [IsAlgClosed K] [FiniteDimensional K (V8 K)]
    (hf : Model K f) (y : V8 K) (hy : y ≠ 0)
    (hs : (LieAlgebra.ad K (V8 K) y).IsSemisimple) :
    ∃ (g : Auto K) (v : EIC.I → K), v ≠ 0 ∧ f (g y) = cart v := by
  let C := Submodule.span K {y}
  have hc : ∀ x ∈ C, ∀ z ∈ C, ⁅x,z⁆ = 0 := by
    intro x hx z hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [smul_lie,lie_smul,lie_self,smul_zero,smul_zero]
  have hd : ∀ x ∈ C, Submodule.span K {z : V8 K | ∃ c : K, ⁅x,z⁆ = c • z} = ⊤ := by
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply top_unique
    rw [← hs.iSup_eigenspace_eq_top]
    apply iSup_le
    intro c z hz
    apply Submodule.subset_span
    exact ⟨a*c,by rw [smul_lie,← LieAlgebra.ad_apply K,
      Module.End.mem_eigenspace_iff.mp hz,smul_smul]⟩
  obtain ⟨g,hg⟩ := Geometry.cartan hf C hc hd
  have he := Geometry.toral_eq (hg y (Submodule.mem_span_singleton_self _))
  refine ⟨g,_,?_,he⟩
  intro hz
  apply hy
  apply g.injective
  simp only [LieEquiv.coe_toLieHom]
  apply (model_bijective hf).1
  rw [map_zero,map_zero,he,hz]
  rfl

theorem pulled_root (hf : Model K f) {y : V8 K} {g : Auto K}
    {v : EIC.I → K} (h : f (g y) = cart v) (a : Letter) :
    ⁅y,g.symm (rootVec hf a)⁆ = charge (wtL a) v • g.symm (rootVec hf a) := by
  apply g.injective
  simp only [LieEquiv.coe_toLieHom]
  apply (model_bijective hf).1
  rw [g.map_lie,map_smul,g.apply_symm_apply,hf.2.2.2,h,ad_cart,
    model_rootVec,map_smul,model_rootVec]
  cases a with
  | inl a => exact torOp_rv v a.val
  | inr i =>
    rw [basisV,cor,torOp_cart]
    simp [wtL,charge,ip_zero_left]

omit [CharZero K] in
theorem gen_letter {H : GroupSet K} {Y : EndV K} {D : EndQ K}
    (h : Infinitesimal H Y D) {S : EndV K}
    (hn : IsNilpotent (Y-S)) (hc : Commute Y S)
    {z : V8 K} {c : K} (hz : S z = c • z) :
    letter K z ∈ D.maxGenEigenspace c := by
  have hm : Commute (Y-S) S := hc.sub_left (Commute.refl _)
  have he (n : ℕ) : S (((Y-S)^n) z) = c • (((Y-S)^n) z) := by
    rw [← mul_apply_eq_comp S, (hm.pow_left n).symm.eq,mul_apply_eq_comp,hz,map_smul]
  have hp (n : ℕ) : ((D - c • 1)^n) (letter K z) = letter K (((Y-S)^n) z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,
        LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,h.letter,
        LinearMap.sub_apply,he,map_sub,map_smul]
  obtain ⟨n,hn⟩ := hn
  apply (D.mem_maxGenEigenspace c _).mpr
  exact ⟨n,by rw [hp,hn,LinearMap.zero_apply,map_zero]⟩

end ABEG.Monodromy
