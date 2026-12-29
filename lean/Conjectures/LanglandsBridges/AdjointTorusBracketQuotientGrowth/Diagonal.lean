import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Orbit

noncomputable section
open scoped Classical
open Module
namespace ATQ.Geometry

variable {K V : Type} [Field K]

section Linear
variable [AddCommGroup V] [Module K V]

def EigenSpans (T : Module.End K V) :=
  Submodule.span K {v : V | ∃ c : K, T v = c • v} = ⊤

theorem eig_of_gen {T : Module.End K V} (h : EigenSpans T)
    {a : K} {v : V} (hv : v ∈ T.maxGenEigenspace a) :
    T v = a • v := by
  let S := {v : V | ∃ c : K, T v = c • v}
  have hs : ⊤ ≤ Submodule.span K S := le_of_eq h.symm
  let B := Basis.ofSpan hs
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace T a v).mp hv
  apply B.ext_elem
  intro i
  obtain ⟨c,hc⟩ := Basis.ofSpan_subset hs ⟨i,rfl⟩
  change T (B i) = c • B i at hc
  let p := B.coord i
  have hp (x : V) : p (T x) = c * p x := by
    have e : p.comp T = c • p := by
      apply B.ext
      intro j
      rw [LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul]
      by_cases hj : j = i
      · subst j; rw [hc,map_smul,smul_eq_mul]
      obtain ⟨d,hd⟩ := Basis.ofSpan_subset hs ⟨j,rfl⟩
      change T (B j) = d • B j at hd
      rw [hd,map_smul]
      simp [p,Basis.coord_apply,hj]
    exact DFunLike.congr_fun e x
  have hpow (n : ℕ) : p (((T-a • 1)^n) v) = (c-a)^n * p v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.smul_apply,
        one_apply_eq_self,map_sub,hp,map_smul,smul_eq_mul,ih,pow_succ']
      ring
  have hzero := hpow k
  rw [hk,map_zero] at hzero
  change p (T v) = p (a • v)
  rw [hp,map_smul,smul_eq_mul]
  rcases mul_eq_zero.mp hzero.symm with e | e
  · exact congrArg (· * p v) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero e))
  · rw [e,mul_zero,mul_zero]

theorem simultaneous [FiniteDimensional K V] {ι : Type} (T : ι → Module.End K V)
    (h : ∀ i, EigenSpans (T i)) (hc : Pairwise fun i j => Commute (T i) (T j)) :
    ⊤ ≤ Submodule.span K {v : V | ∀ i, ∃ c : K, T i v = c • v} := by
  have hh : ∀ i, ⨆ c, (T i).maxGenEigenspace c = ⊤ := by
    intro i
    apply top_unique
    have hi := h i
    unfold EigenSpans at hi
    rw [← hi]
    apply Submodule.span_le.mpr
    rintro y ⟨c,hc⟩
    exact (le_iSup (fun c => (T i).maxGenEigenspace c) c)
      (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hc))
  rw [← Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute T hc hh]
  refine iSup_le fun χ => ?_
  intro y hy
  apply Submodule.subset_span
  exact fun i => ⟨χ i,eig_of_gen (h i) ((iInf_le (fun j => (T j).maxGenEigenspace (χ j)) i) hy)⟩

end Linear

variable [LieRing V] [LieAlgebra K V]

def central (C : Submodule K V) : Submodule K V :=
  ⨅ x : C, LinearMap.ker (LieAlgebra.ad K V x.val)

theorem mem_central {C : Submodule K V} {v : V} :
    v ∈ central C ↔ ∀ x ∈ C, ⁅x,v⁆ = 0 := by
  simp only [central,Submodule.mem_iInf,LinearMap.mem_ker,LieAlgebra.ad_apply,Subtype.forall]

theorem full_central [FiniteDimensional K V] [Infinite K] (C : Submodule K V)
    (hc : ∀ x ∈ C, ∀ y ∈ C, ⁅x,y⁆ = 0)
    (hd : ∀ x ∈ C, Submodule.span K {y : V | ∃ c : K, ⁅x,y⁆ = c • y} = ⊤) :
    ∃ x ∈ central C, Full (central C) x := by
  let T : C → Module.End K V := fun x => LieAlgebra.ad K V x.val
  have ht : Pairwise fun i j => Commute (T i) (T j) := by
    intro i j _
    change T i * T j = T j * T i
    ext v
    change ⁅i.val,⁅j.val,v⁆⁆ = ⁅j.val,⁅i.val,v⁆⁆
    rw [leibniz_lie,hc i.val i.property j.val j.property,zero_lie,zero_add]
  have hs := simultaneous T (fun i => hd i.val i.property) ht
  let B := Module.Basis.ofSpan hs
  let _ := FiniteDimensional.fintypeBasisIndex B
  let J := {i // B i ∉ central C}
  let P : J → Submodule K C := fun i =>
    LinearMap.ker ((LieDerivation.inner K V V (B i.val)).toLinearMap.comp C.subtype)
  have hp (i : J) : P i ≠ ⊤ := by
    intro he
    apply i.property
    refine mem_central.mpr fun x hx => ?_
    have hh : (⟨x,hx⟩ : C) ∈ P i := he.symm ▸ Submodule.mem_top
    exact hh
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  refine ⟨x.val,mem_central.mpr (fun y hy => hc _ hy _ x.property),?_⟩
  have hle : ⊤ ≤ central C ⊔ LinearMap.range (T x) := by
    rw [← B.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    by_cases hi : B i ∈ central C
    · exact (le_sup_left : central C ≤ central C ⊔ LinearMap.range (T x)) hi
    obtain ⟨c,hc'⟩ := Module.Basis.ofSpan_subset hs ⟨i,rfl⟩ x
    change T x (B i) = c • B i at hc'
    have hcn : c ≠ 0 := by
      intro e
      apply hx ⟨i,hi⟩
      change T x (B i) = 0
      rw [hc',e,zero_smul]
    exact (le_sup_right : LinearMap.range (T x) ≤ central C ⊔ LinearMap.range (T x))
      ⟨c⁻¹ • B i,by rw [map_smul,hc',inv_smul_smul₀ hcn]⟩
  intro y
  obtain ⟨z,hz,_,⟨w,rfl⟩,he⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top (x := y)))
  exact ⟨z,hz,w,he.symm⟩

end ATQ.Geometry
