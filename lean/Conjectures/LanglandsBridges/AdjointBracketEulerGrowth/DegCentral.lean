import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegParts

/-! The Killing pairing on the common centralizer in the sign space is
nondegenerate. A nilpotent element of this centralizer is orthogonal to
the toral space. Its orthogonal complement inside the centralizer is
totally isotropic, so double orthogonality places the nilpotent element
in the toral space itself. This avoids choosing an embedding into ℂ. -/

noncomputable section
open scoped Classical
open ACG Module LieAlgebra ABEG.Geometry
namespace ABEG.Degree

variable {K : Type} [Field K] {H : GroupSet K} {A : Submodule K (V8 K)}

def joint (H : GroupSet K) (A : Submodule K (V8 K)) : Submodule K (V8 K) :=
  sign H ⊓ central A

theorem Toral.le_joint (ha : Toral H A) : A ≤ joint H A := by
  intro x hx
  exact ⟨ha.le hx,mem_central.mpr fun y hy => ha.ab _ hy _ hx⟩

theorem Toral.sign_proj (ha : Toral H A) {t : V8 K} (ht : t ∈ A)
    {z w : V8 K} (hz : z ∈ central A) (hv : z + ⁅t,w⁆ ∈ sign H) : z ∈ sign H := by
  intro a h
  have hat := ha.le ht a h
  have htz := mem_central.mp hz _ ht
  have he := congrArg a.1 htz
  rw [LieEquiv.map_lie,hat,smul_lie,map_zero] at he
  have hker : ⁅t,a.1 z - (a.2 : K) • z⁆ = 0 := by
    rw [lie_sub,lie_smul,htz,smul_zero,sub_zero]
    exact (smul_eq_zero.mp he).resolve_left a.2.ne_zero
  have hdiff : a.1 z - (a.2 : K) • z = ⁅t,(a.2 : K) • (w - a.1 w)⁆ := by
    have h0 := hv a h
    rw [map_add,LieEquiv.map_lie,hat,smul_lie,smul_add] at h0
    rw [lie_smul,lie_sub,smul_sub,sub_eq_sub_iff_add_eq_add]
    rwa [add_comm ((a.2 : K) • ⁅t,w⁆)]
  apply sub_eq_zero.mp
  rw [hdiff] at hker ⊢
  exact ker_square (ha.ss _ ht) hker

theorem kill_nil {x y : V8 K} (hxy : ⁅x,y⁆ = 0) (hy : IsNilpotent (ad K (V8 K) y)) :
    killingForm K (V8 K) x y = 0 := by
  rw [killingForm_apply_apply,← Module.End.mul_eq_comp]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent
    ((commute_ad (K := K) hxy).isNilpotent_mul_left hy)).eq_zero

variable [CharZero K] [IsAlgClosed K]

theorem Toral.joint_nondegenerate (ha : Toral H A) (hr : Red H) (hq : Quad H) :
    ((killingForm K (V8 K)).restrict (joint H A)).Nondegenerate := by
  obtain ⟨t,ht,hfull⟩ := ha.generic
  let J := joint H A
  let B := killingForm K (V8 K)
  have hs : LinearMap.IsSymm (B.restrict J) :=
    ⟨fun x y => LieModule.traceForm_comm K (V8 K) (V8 K) x.val y.val⟩
  apply hs.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  have hz : (⟨x.val,x.property.1⟩ : sign H) = 0 := by
    apply (sign_nondegenerate hr hq).1
    intro y
    obtain ⟨z,hz,w,he⟩ := hfull y.val
    have hv : z + ⁅t,w⁆ ∈ sign H := he ▸ y.property
    have hmem : z ∈ J := ⟨ha.sign_proj ht hz hv,hz⟩
    have hzt : B x.val z = 0 := hx ⟨z,hmem⟩
    have hxt : ⁅x.val,t⁆ = 0 := by rw [← lie_skew,mem_central.mp x.property.2 _ ht,neg_zero]
    have hw : B x.val ⁅t,w⁆ = 0 := by
      change LieModule.traceForm K (V8 K) (V8 K) x.val ⁅t,w⁆ = 0
      rw [← LieModule.traceForm_apply_lie_apply,hxt,map_zero,LinearMap.zero_apply]
    change B x.val y.val = 0
    rw [he,map_add,hzt,hw,add_zero]
  exact Subtype.ext (congrArg (fun u : sign H => u.val) hz)

theorem Toral.orthogonal_square (ha : Toral H A) (hm : MaximalTorus H A)
    {y : V8 K} (hy : y ∈ joint H A) (ho : ∀ z ∈ A, killingForm K (V8 K) z y = 0) :
    killingForm K (V8 K) y y = 0 := by
  obtain ⟨z,hz,hn⟩ := ha.nil_part hm hy.1 hy.2
  have hc : ⁅y,y-z⁆ = 0 := by
    rw [lie_sub,lie_self,← lie_skew y,mem_central.mp hy.2 _ hz,neg_zero,sub_zero]
  have he := kill_nil hc hn
  have hh : killingForm K (V8 K) y z = 0 :=
    (LieModule.traceForm_comm K (V8 K) (V8 K) y z).trans (ho z hz)
  rwa [map_sub,hh,sub_zero] at he

omit [IsAlgClosed K] in
private theorem isotropic {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hs : B.IsSymm)
    (hn : B.Nondegenerate) (W : Submodule K V)
    (h : ∀ y ∈ B.orthogonal W, B y y = 0) : B.orthogonal W ≤ W := by
  have he : B.orthogonal W ≤ B.orthogonal (B.orthogonal W) := by
    intro x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    have hadd := h (y+x) ((B.orthogonal W).add_mem hy hx)
    rw [LinearMap.BilinForm.add_left,map_add,map_add,h _ hy,h _ hx,
      zero_add,add_zero,hs.eq x y,← two_mul] at hadd
    exact (mul_eq_zero.mp hadd).resolve_left two_ne_zero
  rwa [LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl] at he

theorem Toral.joint_le (ha : Toral H A) (hm : MaximalTorus H A)
    (hr : Red H) (hq : Quad H) : joint H A ≤ A := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  let J := joint H A
  let B := (killingForm K (V8 K)).restrict J
  let W := A.comap J.subtype
  have hs : B.IsSymm := ⟨fun x y => LieModule.traceForm_comm K (V8 K) (V8 K) x.val y.val⟩
  have hi : B.orthogonal W ≤ W := by
    apply isotropic hs (ha.joint_nondegenerate hr hq) W
    intro y hy
    apply ha.orthogonal_square hm y.property
    intro z hz
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hy ⟨z,ha.le_joint hz⟩ hz
  intro y hy
  obtain ⟨z,hz,hn⟩ := ha.nil_part hm hy.1 hy.2
  have hmem : y-z ∈ J := J.sub_mem hy (ha.le_joint hz)
  have hw : (⟨y-z,hmem⟩ : J) ∈ W := by
    apply hi
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    exact kill_nil (mem_central.mp hmem.2 u.val hu) hn
  have hp : y-z ∈ A := hw
  have he := Module.End.eq_zero_of_isNilpotent_isSemisimple hn (ha.ss _ hp)
  have he' : y-z = 0 := ad_inj K (he.trans (map_zero _).symm)
  rwa [sub_eq_zero.mp he']

end ABEG.Degree
