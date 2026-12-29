import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWLinear
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormRad

noncomputable section
namespace PW.Joint

open Module Module.End

variable {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [Group H]

def weights (A : End k V) : Set k := {a | A.HasEigenvalue a}

def pairs (A B : End k V) : Set (k × k) :=
  {p | ∃ v : V, v ≠ 0 ∧ A v = p.1 • v ∧ B v = p.2 • v}

variable [FiniteDimensional k V]

theorem pairs_finite (A B : End k V) : (pairs A B).Finite := by
  apply (A.finite_hasEigenvalue.prod B.finite_hasEigenvalue).subset
  rintro p ⟨v, hn, ha, hb⟩
  exact ⟨hasEigenvalue_of_hasEigenvector (x := v) ⟨mem_eigenspace_iff.mpr ha, hn⟩,
    hasEigenvalue_of_hasEigenvector (x := v) ⟨mem_eigenspace_iff.mpr hb, hn⟩⟩

theorem count_le (A : End k V) : (weights A).ncard ≤ Module.finrank k V := by
  classical
  let : Fintype (weights A) := A.finite_hasEigenvalue.fintype
  have hex (a : weights A) : ∃ v, A.HasEigenvector a.val v :=
    HasEigenvalue.exists_hasEigenvector a.property
  choose v hv using hex
  rw [← Set.fintypeCard_eq_ncard]
  exact (A.eigenvectors_linearIndependent (weights A) v hv).fintype_card_le_finrank

variable [CharZero k]

-- For a finite set of pairs there are only finitely many slopes producing
-- a collision. An integral slope already suffices to separate the pairs.
theorem separate {s : Set (k × k)} (hs : s.Finite) :
    ∃ n : ℕ, Set.InjOn (fun p : k × k => p.1 + (n:k) * p.2) s := by
  let bad : (k × k) × (k × k) → k :=
    fun p => (p.2.1 - p.1.1) / (p.1.2 - p.2.2)
  have hf : ((fun n : ℕ => (n:k)) ⁻¹' (bad '' (s ×ˢ s))).Finite :=
    ((hs.prod hs).image bad).preimage (Nat.cast_injective (R := k)).injOn
  obtain ⟨m, hm⟩ := hf.exists_notMem
  refine ⟨m, ?_⟩
  intro p hp q hq he
  dsimp only at he
  by_cases h : p.2 = q.2
  · rw [h] at he
    exact Prod.ext (add_right_cancel he) h
  · exfalso
    apply hm
    refine ⟨(p,q), ⟨hp,hq⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linear_combination -he)

def RationalSplit (A : End k V) : Prop := (⨆ a : ℚ, A.eigenspace (a:k)) = ⊤

def Refines (A B : End k V) : Prop :=
  ∀ a : k, A.eigenspace a ≤ ⨆ b : ℚ, A.eigenspace a ⊓ B.eigenspace (b:k)

omit [FiniteDimensional k V] [CharZero k] in
theorem split_zero : RationalSplit (0 : End k V) := by
  apply top_unique
  intro v _
  refine Submodule.mem_iSup_of_mem (0 : ℚ) ?_
  rw [mem_eigenspace_iff, Rat.cast_zero, zero_smul]
  rfl

theorem semisimple {A : End k V} (ha : RationalSplit A) : A.IsSemisimple := by
  apply semisimple_of_eigen
  exact top_unique ((show ⊤ ≤ ⨆ a : ℚ, A.eigenspace (a:k) from ha.ge).trans
    (iSup_le fun a => le_iSup A.eigenspace (a:k)))

omit [FiniteDimensional k V] in
theorem split_add {A B : End k V} (ha : RationalSplit A) (h : Refines A B) (n : ℕ) :
    RationalSplit (A + (n:k) • B) := by
  apply top_unique
  refine ha.ge.trans (iSup_le fun a => (h (a:k)).trans (iSup_le fun b => ?_))
  intro v hv
  refine Submodule.mem_iSup_of_mem (a + (n:ℚ)*b) ?_
  rw [mem_eigenspace_iff, LinearMap.add_apply, LinearMap.smul_apply,
    mem_eigenspace_iff.mp hv.1, mem_eigenspace_iff.mp hv.2, smul_smul,
    Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, add_smul]

omit [FiniteDimensional k V] [CharZero k] in
theorem fst_pairs {A B : End k V} (h : Refines A B) : Prod.fst '' pairs A B = weights A := by
  ext a
  constructor
  · rintro ⟨⟨a,b⟩, ⟨v, hv, hx, _⟩, rfl⟩
    exact hasEigenvalue_of_hasEigenvector (x := v) ⟨mem_eigenspace_iff.mpr hx, hv⟩
  · intro ha
    by_contra hn
    apply (hasEigenvalue_iff.mp ha)
    apply eq_bot_iff.mpr
    refine (h a).trans (iSup_le fun b => ?_)
    intro v hv
    rw [Submodule.mem_bot]
    by_contra he
    exact hn ⟨(a,(b:k)), ⟨v, he, mem_eigenspace_iff.mp hv.1, mem_eigenspace_iff.mp hv.2⟩, rfl⟩

theorem scalar_of_max {A B : End k V} (h : Refines A B)
    (hmax : ∀ n : ℕ, (weights (A + (n:k) • B)).ncard ≤ (weights A).ncard)
    (a : k) : ∃ b : k, ∀ v : V, A v = a • v → B v = b • v := by
  have hf := pairs_finite A B
  obtain ⟨n, hn⟩ := separate hf
  have hc : (pairs A B).ncard ≤ (weights (A + (n:k) • B)).ncard := by
    refine Set.ncard_le_ncard_of_injOn _ ?_ hn (finite_hasEigenvalue _)
    rintro p ⟨v, hv, hx, hy⟩
    apply hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨mem_eigenspace_iff.mpr ?_, hv⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, hx, hy, smul_smul, add_smul]
  have hi : Set.InjOn Prod.fst (pairs A B) := by
    apply Set.injOn_of_ncard_image_eq _ hf
    exact le_antisymm (Set.ncard_image_le hf) ((hc.trans (hmax n)).trans_eq
      (congrArg Set.ncard (fst_pairs h).symm))
  by_cases ha : a ∈ weights A
  · rw [← fst_pairs h] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    refine ⟨p.2, fun v hv => mem_eigenspace_iff.mp ?_⟩
    refine ((h p.1).trans (iSup_le fun b => ?_)) (mem_eigenspace_iff.mpr hv)
    intro w hw
    by_cases he : w = 0
    · exact he ▸ Submodule.zero_mem _
    have hq : (p.1,(b:k)) ∈ pairs A B :=
      ⟨w, he, mem_eigenspace_iff.mp hw.1, mem_eigenspace_iff.mp hw.2⟩
    have heq : (b:k) = p.2 := congrArg Prod.snd (hi hq hp rfl)
    rw [← heq]
    exact hw.2
  · refine ⟨0, ?_⟩
    intro v hv
    have he : v = 0 := by
      by_contra hn
      exact ha (hasEigenvalue_of_hasEigenvector (x := v) ⟨mem_eigenspace_iff.mpr hv, hn⟩)
    rw [he, map_zero, smul_zero]

variable [IsAlgClosed k]

theorem replica_refines (A : End k V) (π : Representation k H V) (Z : UPEC.Tangent k H)
    (hc : Commute A (Z.act π)) (f : k →ₗ[ℚ] ℚ) : Refines A ((Z.replica f).act π) := by
  intro a
  let W := A.eigenspace a
  have hW (v : V) (hv : v ∈ W) : Z.act π v ∈ W := by
    apply mem_eigenspace_iff.mpr
    rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, mem_eigenspace_iff.mp hv, map_smul]
  let T : End k W := (Z.act π).restrict (fun v hv => hW v hv)
  have he : (Z.act π).comp W.subtype = W.subtype.comp T := rfl
  intro v hv
  let D := ⨆ b : ℚ, W ⊓ ((Z.replica f).act π).eigenspace (b:k)
  refine Submodule.iSup_induction T.maxGenEigenspace
    (motive := fun u => W.subtype u ∈ D) (x := ⟨v,hv⟩)
    (by rw [T.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top) ?_ ?_ ?_
  · intro b u hu
    have h := Module.End.mapsTo_genEigenspace_of_comp W.subtype he b ⊤ hu
    exact Submodule.mem_iSup_of_mem (f b) ⟨u.property, mem_eigenspace_iff.mpr
      (Z.replica_apply f π h)⟩
  · exact D.zero_mem
  · intro u w h₁ h₂
    exact D.add_mem h₁ h₂

end PW.Joint
