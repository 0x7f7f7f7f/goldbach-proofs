import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.ARPortSize

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   ShaAV/SF/Dummy, Layout and Activation/Endgame. -/
noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
namespace Dummy
variable {u : ParamV} {M : Type} (l : LayoutV u M)

theorem read_gate {α : Type} (r : Reg α) (g : Equiv.Perm α) (x : TapeBits) :
    r (r.gate g x) = g (r x) := r.put_apply .. 

lemma shift_read (f : M → pΓ u) (x : TapeBits) :
    (l.y (l.shift f x), l.mark (l.shift f x)) = (l.y x - f (l.mark x), l.mark x) := by
  unfold LayoutV.shift
  exact read_gate (l.y.prod l.mark l.disj) _ x

lemma shift_out (f : M → pΓ u) (x : TapeBits) {i : ℕ} (hi : i ∉ l.y.bits) :
    l.shift f x i = x i := by
  by_cases j : i ∈ l.mark.bits
  · exact l.mark.eq_iff.mp (congrArg Prod.snd (shift_read l f x)) i j
  exact (l.y.prod l.mark l.disj).put_out _ _ (Finset.notMem_union.mpr ⟨hi,j⟩)

lemma shift_neg (f : M → pΓ u) : l.shift (fun i => -f i) = (l.shift f)⁻¹ := by
  unfold LayoutV.shift
  rw [← map_inv]
  congr 1
  ext ⟨a,b⟩
  · change (a - -f b) _ = (a + f b) _
    rw [sub_neg_eq_add]
  · rfl

lemma shift_based (f : M → pΓ u) : Based (l.shift f) l.bits := by
  unfold LayoutV.shift
  exact (l.y.prod l.mark l.disj).based _

lemma mark_disjoint : Disjoint l.dummy.bits l.mark.bits :=
  l.dummy_disjoint.mono_right Finset.subset_union_right

def spare : LayoutV u M := ⟨l.dummy, l.mark, mark_disjoint l⟩

lemma spare_disjoint : Disjoint l.y.bits (spare l).bits :=
  Finset.disjoint_union_right.mpr ⟨l.dummy_disjoint_y.symm, l.disj⟩

lemma inverse : l.dummyGate⁻¹ = l.dummyGate := by
  apply Gate.ext
  intro x
  rfl

lemma dummy_read (x : TapeBits) :
    (l.dummy (l.dummyGate x), l.y (l.dummyGate x)) = (l.y x, l.dummy x) :=
  read_gate (l.dummy.prod l.y l.dummy_disjoint_y) (Equiv.prodComm _ _) x

lemma dummy_out (x : TapeBits) {i : ℕ} (hd : i ∉ l.dummy.bits) (hy : i ∉ l.y.bits) :
    l.dummyGate x i = x i :=
  (l.dummy.prod l.y l.dummy_disjoint_y).put_out x _ (Finset.notMem_union.mpr ⟨hd,hy⟩)

lemma mark (x : TapeBits) : l.mark (l.dummyGate x) = l.mark x :=
  l.mark.dep fun i hi => dummy_out l x (Finset.disjoint_right.mp (mark_disjoint l) hi)
    (Finset.disjoint_right.mp l.disj hi)

lemma conjugate (f : M → pΓ u) :
    l.shift f * l.dummyGate = l.dummyGate * (spare l).shift f := by
  refine Gate.ext fun x => (l.dummy.prod l.y l.dummy_disjoint_y).eq_of_eq_and_out ?_ ?_
  · have hd (w) : l.dummy (l.dummyGate w) = l.y w := congrArg Prod.fst (dummy_read l w)
    have hy (w) : l.y (l.dummyGate w) = l.dummy w := congrArg Prod.snd (dummy_read l w)
    have ed : l.dummy (l.shift f (l.dummyGate x)) = l.dummy (l.dummyGate x) :=
      l.dummy.dep fun i hi => shift_out l f _ (Finset.disjoint_left.mp l.dummy_disjoint_y hi)
    have ey : l.y ((spare l).shift f x) = l.y x :=
      l.y.dep fun i hi => shift_out (spare l) f _ (Finset.disjoint_right.mp l.dummy_disjoint_y hi)
    have ea : l.y (l.shift f (l.dummyGate x)) = l.y (l.dummyGate x) - f (l.mark (l.dummyGate x)) :=
      congrArg Prod.fst (shift_read l f _)
    have eb : l.dummy ((spare l).shift f x) = l.dummy x - f (l.mark x) :=
      congrArg Prod.fst (shift_read (spare l) f x)
    rw [Gate.mul_apply, Gate.mul_apply]
    change (l.dummy (l.shift f (l.dummyGate x)), l.y (l.shift f (l.dummyGate x))) =
      (l.dummy (l.dummyGate ((spare l).shift f x)), l.y (l.dummyGate ((spare l).shift f x)))
    rw [ed, ea, hd, hy, hd, hy, mark, ey, eb]
  · intro i hi
    change i ∉ l.dummy.bits ∪ l.y.bits at hi
    obtain ⟨hd,hy⟩ := Finset.notMem_union.mp hi
    rw [Gate.mul_apply, Gate.mul_apply, shift_out l f _ hy, dummy_out l _ hd hy,
      dummy_out l _ hd hy, shift_out (spare l) f _ hd]

end Dummy
end Conjectures.Bsd.ShaAvActivationPrimer.Arch
