import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegSign

/-! Maximal commuting, adjoint-semisimple subspaces of the character space.
The generic-element argument refines Geometry.full_central by retaining
membership of the chosen element in the original subspace. The rank bound
uses the E₈ model from @blhqqqqq, AdjointCyclicCartanGrowth (Apache 2.0). -/

noncomputable section
open scoped Classical
open ACG Module LieAlgebra
open ABEG.Geometry
namespace ABEG.Degree

variable {K : Type} [Field K] {H : GroupSet K} {A : Submodule K (V8 K)}

structure Toral (H : GroupSet K) (A : Submodule K (V8 K)) : Prop where
  le : A ≤ sign H
  ab : ∀ x ∈ A, ∀ y ∈ A, ⁅x,y⁆ = 0
  ss : ∀ x ∈ A, (ad K (V8 K) x).IsSemisimple

def MaximalTorus (H : GroupSet K) (A : Submodule K (V8 K)) : Prop :=
  ∀ B : Submodule K (V8 K), Toral H B → A ≤ B → B = A

theorem commute_ad {x y : V8 K} (h : ⁅x,y⁆ = 0) :
    Commute (ad K (V8 K) x) (ad K (V8 K) y) := by
  change ad K (V8 K) x * ad K (V8 K) y = ad K (V8 K) y * ad K (V8 K) x
  apply LinearMap.ext
  intro v
  change ⁅x,⁅y,v⁆⁆ = ⁅y,⁅x,v⁆⁆
  rw [leibniz_lie,h,zero_lie,zero_add]

theorem ker_square {t y : V8 K} (hs : (ad K (V8 K) t).IsSemisimple)
    (hy : ⁅t,⁅t,y⁆⁆ = 0) : ⁅t,y⁆ = 0 := by
  let T := ad K (V8 K) t
  have hm : y ∈ T.maxGenEigenspace 0 := by
    rw [T.mem_maxGenEigenspace]
    refine ⟨2,?_⟩
    rw [zero_smul,sub_zero,sq]
    exact hy
  rw [hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.mem_eigenspace_iff,zero_smul] at hm
  exact hm

variable [CharZero K]

theorem exists_torus (H : GroupSet K) :
    ∃ A : Submodule K (V8 K), Toral H A ∧ MaximalTorus H A := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  let p (d : ℕ) := ∃ A : Submodule K (V8 K), Toral H A ∧ finrank K A = d
  have hz : p 0 := by
    refine ⟨⊥,⟨bot_le,?_,?_⟩,finrank_bot _ _⟩
    · intro x hx y _
      rw [show x = 0 from hx,zero_lie]
    · intro x hx
      rw [show x = 0 from hx,map_zero]
      exact Module.End.isSemisimple_zero
  obtain ⟨A,ha,he⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank K (V8 K))) hz
  refine ⟨A,ha,fun B hb hab => (Submodule.eq_of_le_of_finrank_le hab ?_).symm⟩
  rw [he]
  exact Nat.le_findGreatest B.finrank_le ⟨B,hb,rfl⟩

theorem Toral.maximal_mem (ha : Toral H A) (hm : MaximalTorus H A)
    {z : V8 K} (hz : z ∈ sign H) (hc : z ∈ central A)
    (hs : (ad K (V8 K) z).IsSemisimple) : z ∈ A := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  let B := A ⊔ Submodule.span K {z}
  have hb : Toral H B := by
    refine ⟨sup_le ha.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)),?_,?_⟩
    · intro x hx y hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r,hr,s,hs',rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hs'
      have hzr : ⁅z,r⁆ = 0 := by rw [← lie_skew,mem_central.mp hc _ hr,neg_zero]
      simp only [add_lie,lie_add,smul_lie,lie_smul,ha.ab _ hu _ hr,
        mem_central.mp hc _ hu,hzr,lie_self,smul_zero,zero_add]
    · intro x hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_add,map_smul]
      exact Module.End.IsSemisimple.add_of_commute
        ((commute_ad (K := K) (mem_central.mp hc _ hu)).smul_right a) (ha.ss _ hu)
          (Module.End.IsSemisimple_smul a hs)
  exact hm B hb le_sup_left ▸ (show z ∈ B from
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

variable [IsAlgClosed K]

theorem Toral.diagonal (ha : Toral H A) (x : V8 K) (hx : x ∈ A) :
    EigenSpans (ad K (V8 K) x) := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  apply top_unique
  rw [← (ha.ss _ hx).iSup_eigenspace_eq_top]
  refine iSup_le fun c y hy => ?_
  exact Submodule.subset_span ⟨c,Module.End.mem_eigenspace_iff.mp hy⟩

theorem Toral.rank (ha : Toral H A) : finrank K A ≤ 8 := by
  obtain ⟨f,hf⟩ := exists_model K
  obtain ⟨g,hg⟩ := cartan hf A ha.ab ha.diagonal
  let D : A →ₗ[K] EIC.I → K :=
    (LinearMap.fst K _ _).comp (f.comp (g.toLinearEquiv.toLinearMap.comp A.subtype))
  have hi : Function.Injective D := by
    intro x y he
    apply Subtype.ext
    apply g.injective
    apply (model_bijective hf).1
    change f (g x.val) = f (g y.val)
    rw [toral_eq (hg _ x.property),toral_eq (hg _ y.property)]
    exact congrArg EIC.cart he
  have he := LinearMap.finrank_le_finrank_of_injective (f := D) hi
  rw [finrank_pi] at he
  exact he

theorem Toral.generic (ha : Toral H A) : ∃ x ∈ A, Full (central A) x := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  let T : A → Module.End K (V8 K) := fun x => ad K (V8 K) x.val
  have ht : Pairwise fun i j => Commute (T i) (T j) :=
    fun i j _ => commute_ad (ha.ab _ i.property _ j.property)
  have hs := simultaneous T (fun i => ha.diagonal _ i.property) ht
  let B := Basis.ofSpan hs
  let _ := FiniteDimensional.fintypeBasisIndex B
  let J := {i // B i ∉ central A}
  let P : J → Submodule K A := fun i =>
    LinearMap.ker ((LieDerivation.inner K (V8 K) (V8 K) (B i.val)).toLinearMap.comp A.subtype)
  have hp (i : J) : P i ≠ ⊤ := by
    intro he
    apply i.property
    refine mem_central.mpr fun x hx => ?_
    have hh : (⟨x,hx⟩ : A) ∈ P i := he.symm ▸ Submodule.mem_top
    exact hh
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  refine ⟨x.val,x.property,?_⟩
  have hle : ⊤ ≤ central A ⊔ LinearMap.range (T x) := by
    rw [← B.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    by_cases hi : B i ∈ central A
    · exact Submodule.mem_sup_left hi
    obtain ⟨c,hc⟩ := Basis.ofSpan_subset hs ⟨i,rfl⟩ x
    change T x (B i) = c • B i at hc
    have hn : c ≠ 0 := by
      intro e
      apply hx ⟨i,hi⟩
      change T x (B i) = 0
      rw [hc,e,zero_smul]
    exact Submodule.mem_sup_right ⟨c⁻¹ • B i,by rw [map_smul,hc,inv_smul_smul₀ hn]⟩
  intro y
  obtain ⟨z,hz,_,⟨w,rfl⟩,he⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top (x := y)))
  exact ⟨z,hz,w,he.symm⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Toral.kernel (ha : Toral H A) {t : V8 K} (ht : t ∈ A)
    (hfull : Full (central A) t) {y : V8 K} (hy : ⁅t,y⁆ = 0) : y ∈ central A := by
  obtain ⟨z,hz,w,rfl⟩ := hfull y
  rw [lie_add,mem_central.mp hz _ ht,zero_add] at hy
  rwa [ker_square (ha.ss _ ht) hy,add_zero]

end ABEG.Degree
