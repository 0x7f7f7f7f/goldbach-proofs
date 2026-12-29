import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Motion
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Killing
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegJordan

/-! The common kernel of the stabilizer is H-stable. If every infinitesimal
    symmetry were nilpotent, Engel applied on a stable complement would give
    a nonzero vector in both summands. -/
noncomputable section
open scoped Classical
open ACG
namespace ABEG.Monodromy
local instance endLieReductivity {k : Type} [Field k] : LieRing (EndV k) :=
  LieRing.ofAssociativeRing

variable {K : Type} [Field K] [FiniteDimensional K (V8 K)] {H : GroupSet K}

theorem not_all_nilpotent
    (hr : ∀ P : Submodule K (V8 K), Stable H P → ∃ U, Stable H U ∧ IsCompl P U)
    (hinf : H.Infinite) (ht : ∃ n : ℕ, 0 < n ∧ ∀ a ∈ H, a.2 ^ n = 1) :
    ∃ (Y : EndV K) (D : EndQ K), ¬ IsNilpotent Y ∧ Infinitesimal H Y D := by
  let L := stabilizer H
  let P := (LieModule.maxTrivSubmodule K L (V8 K)).toSubmodule
  have hp (v : V8 K) : v ∈ P ↔ ∀ T : L, T.val v = 0 :=
    LieModule.mem_maxTrivSubmodule K L (V8 K) v
  have hs : Stable H P := by
    intro v hv a ha
    apply (hp _).mpr
    rintro ⟨T,D,h⟩
    apply a.1.symm.injective
    rw [map_zero]
    exact (hp v).mp hv ⟨_,conjugate h ha⟩
  obtain ⟨U,hu,hc⟩ := hr P hs
  let M : LieSubmodule K L (V8 K) := ⟨U,by
    rintro ⟨T,D,h⟩ v hv
    exact h.invariant U hu v hv⟩
  have hne : Nontrivial M := by
    obtain ⟨T,D,hT,h⟩ := nonzero hinf ht
    by_contra! hn
    apply hT
    ext x
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ P ⊔ U by rw [hc.sup_eq_top]; exact Submodule.mem_top)
    have hz' : z = 0 := congrArg Subtype.val (Subsingleton.elim (⟨z,hz⟩ : M) 0)
    rw [hz',add_zero]
    exact (hp y).mp hy ⟨T,D,h⟩
  by_contra! hn
  have hnil : LieModule.IsNilpotent L M := by
    apply (LieModule.isNilpotent_iff_forall' (R := K)).mpr
    rintro ⟨T,D,h⟩
    obtain ⟨n,hn'⟩ := of_not_not (mt (hn T D) (not_not.mpr h))
    refine ⟨n,?_⟩
    ext v
    rw [LieSubmodule.coe_toEnd_pow]
    change (T ^ n) v.val = 0
    rw [hn']
    rfl
  let _ := LieModule.nontrivial_max_triv_of_isNilpotent K L M
  obtain ⟨w,hw⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K L M)
  apply hw
  apply Subtype.ext
  apply Subtype.ext
  apply Submodule.disjoint_def.mp hc.disjoint w.val.val _ w.val.property
  exact (hp _).mpr fun T =>
    congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule K L M w.val).mp w.property T)

theorem internal [CharZero K] [IsAlgClosed K] (T : EndV K)
    (h : ∀ x y, T ⁅x,y⁆ = ⁅T x,y⁆ + ⁅x,T y⁆) (h0 : ¬ IsNilpotent T) :
    ∃ y : V8 K, y ≠ 0 ∧ (LieAlgebra.ad K (V8 K) y).IsSemisimple ∧
      IsNilpotent (T - LieAlgebra.ad K (V8 K) y) ∧ Commute T (LieAlgebra.ad K (V8 K) y) := by
  obtain ⟨N,hn,S,hs,hN,hS,he⟩ := T.exists_isNilpotent_isSemisimple
  have hc : Commute T S := Algebra.commute_of_mem_adjoin_self hs
  have hc' : Commute N S := Algebra.commute_of_mem_adjoin_singleton_of_commute hs
    (Algebra.commute_of_mem_adjoin_self hn).symm
  have hder := semisimple_derivation T S N h he hS hN hc'
  let d : LieDerivation K (V8 K) (V8 K) := ⟨S,fun x y => by
    rw [hder,← lie_skew (S x) y,sub_eq_add_neg,add_comm]⟩
  let _ := isKilling K
  obtain ⟨y,hy⟩ := LieDerivation.IsKilling.exists_eq_ad d
  have hy' : LieAlgebra.ad K (V8 K) y = S := by
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply y,hy]
  refine ⟨y,?_,by rwa [hy'],by rw [hy',he,add_sub_cancel_right]; exact hN,by rwa [hy']⟩
  intro hz
  rw [hz,map_zero] at hy'
  rw [← hy',add_zero] at he
  exact h0 (he.symm ▸ hN)

end ABEG.Monodromy
