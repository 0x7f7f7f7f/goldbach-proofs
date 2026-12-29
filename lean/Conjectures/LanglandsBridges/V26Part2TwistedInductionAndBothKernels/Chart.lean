import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Line
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Restrict

/-! Complete the specified maximal isotropic subspace to a hyperbolic
basis. Only the first half is prescribed, so the dual basis can be chosen
by the polar pairing in any characteristic. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

open IW
open LiuSplit (Idx Mat)

def BasisData (x : P k n) (A : (Idx n → k) →ₗ[k] P k n) : Prop :=
  (∀ y, y ∈ Z D.L ↔ ∃ v, A v = y) ∧ Function.Injective A ∧
  (∀ v, Q (A v) = LiuSplit.Q v) ∧
  ∀ v, (∀ i, v (LiuSplit.f i) = 0) → A v = D.initial x (v ∘ LiuSplit.e)

variable {D} {x : P k n}

theorem Line.complete (hx : D.Line x) :
    ∃ A : (Idx n → k) →ₗ[k] P k n, D.BasisData x A := by
  let E := (D.initial x).codRestrict (space D.L) hx.initial_mem
  have hi : Function.Injective E := fun _ _ h =>
    hx.initial_injective (congrArg Subtype.val h)
  have he (u) : form D.L (E u) (E u) = 0 := (form_diag _).trans (hx.initial_iso u)
  obtain ⟨F,hf,hp⟩ := dual_isotropic (form D.L) (form_onto D.hZ) E hi he
  let J := E.comp (LinearMap.funLeft k k (LiuSplit.e (n:=n))) +
    F.comp (LinearMap.funLeft k k (LiuSplit.f (n:=n)))
  let A := (space D.L).subtype.comp J
  have hj (u : Idx n → k) : J u = E (u ∘ LiuSplit.e) + F (u ∘ LiuSplit.f) := rfl
  have hq (u) : Q (A u) = LiuSplit.Q u := by
    change Q (J u).val = _
    rw [← form_diag,hj,diag_add,he,hf,hp,zero_add,zero_add]
    rfl
  have hinj : Function.Injective A := Function.LeftInverse.injective (Restrict.proj_left A hq)
  have hs : Function.Surjective J := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    · exact fun _ _ h => hinj (congrArg Subtype.val h)
    rw [space_dim D.L D.hL]
    simp [Idx,two_mul]
  refine ⟨A,?_,hinj,hq,?_⟩
  · intro y
    change y ∈ Z D.L ↔ y ∈ Set.range A
    rw [show Set.range A = Z D.L from onto_space J hs]
  intro v hv
  change (J v).val = _
  rw [hj,show v ∘ LiuSplit.f = 0 from funext hv,map_zero,add_zero]
  rfl

variable (D)

theorem initial_single_early (x : P k n) (i : Fin (n-1)) :
    D.initial x (Pi.single (early i) 1) = std (e (Inert.tail i)) := by
  have h : (fun j : Fin (n-1) => (Pi.single (early i) 1 : Fin n → k) (early j)) = Pi.single i 1 := by
    have h' : Function.Injective (early (n:=n)) :=
      fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
    funext j
    simp only [Pi.single_apply,h'.eq_iff]
  rw [initial_apply,h,Pi.single_eq_of_ne (early_ne D.hn i).symm,zero_smul,add_zero,front,
    Fintype.linearCombination_apply_single,one_smul]
  rfl

theorem initial_single_last (x : P k n) :
    D.initial x (Pi.single (endIx D.hn) 1) = x := by
  have h : (fun j : Fin (n-1) => (Pi.single (endIx D.hn) 1 : Fin n → k) (early j)) = 0 :=
    funext fun j => Pi.single_eq_of_ne (early_ne D.hn j) _
  rw [initial_apply,h,map_zero,zero_add,Pi.single_eq_same,one_smul]

variable {D} {A : (Idx n → k) →ₗ[k] P k n}

theorem BasisData.single (hA : D.BasisData x A) (i : Fin n) :
    A (Pi.single (LiuSplit.e i) 1) = D.initial x (Pi.single i 1) := by
  rw [hA.2.2.2 _ (fun j => by simp [LiuSplit.e,LiuSplit.f])]
  congr 1
  funext j
  simp [LiuSplit.e,Pi.single_apply]

end Setup
end TJ
