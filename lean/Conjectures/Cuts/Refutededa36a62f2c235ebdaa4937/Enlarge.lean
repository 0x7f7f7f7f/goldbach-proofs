import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Group

/-
SPDX-License-Identifier: Apache-2.0
Separate each triple successively in a normal space, and intersect the
finitely many open neighborhoods assigned to each index.
-/

namespace SepDims359
open Set

variable {X I : Type} [TopologicalSpace X] [NormalSpace X]

private theorem protect {A B : Set X} (ac : IsClosed A) (bc : IsClosed B)
    {P : Prop} (h : ∀ x ∈ A, x ∈ B → P) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ ∀ x ∈ closure U, x ∈ B → P := by
  by_cases p : P
  · exact ⟨univ,isOpen_univ,subset_univ _,fun _ _ _ => p⟩
  obtain ⟨U,V,uo,vo,au,bv,d⟩ := normal_separation ac bc
    (disjoint_left.mpr fun x xa xb => p (h x xa xb))
  have s : closure U ⊆ Vᶜ := closure_minimal (disjoint_left.mp d) vo.isClosed_compl
  exact ⟨U,uo,au,fun _ xu xb => (s xu (bv xb)).elim⟩

private theorem triple {A B C : Set X} (ac : IsClosed A) (bc : IsClosed B) (cc : IsClosed C)
    {P : Prop} (h : ∀ x ∈ A, x ∈ B → x ∈ C → P) :
    ∃ U V W, IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ A ⊆ U ∧ B ⊆ V ∧ C ⊆ W ∧
      ∀ x ∈ U, x ∈ V → x ∈ W → P := by
  obtain ⟨U,ou,su,hu⟩ := protect ac (bc.inter cc) (fun x xa h' => h x xa h'.1 h'.2)
  obtain ⟨V,ov,sv,hv⟩ := protect bc (isClosed_closure.inter cc)
    (fun x xb h' => hu x h'.1 ⟨xb,h'.2⟩)
  obtain ⟨W,ow,sw,hw⟩ := protect cc (isClosed_closure.inter isClosed_closure)
    (fun x xc h' => hv x h'.1 ⟨h'.2,xc⟩)
  exact ⟨U,V,W,ou,ov,ow,su,sv,sw,fun x xu xv xw =>
    hw x (subset_closure xw) ⟨subset_closure xv,subset_closure xu⟩⟩

theorem enlarge [Finite I] (U H : I → Set X) (op : ∀ i, IsOpen (U i))
    (cl : ∀ i, IsClosed (H i)) (fit : ∀ i, H i ⊆ U i) (order : OrderTwo H) :
    ∃ V : I → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, H i ⊆ V i) ∧
      (∀ i, V i ⊆ U i) ∧ OrderTwo V := by
  choose A B C oa ob oc sa sb sc small using fun i j k =>
    triple (cl i) (cl j) (cl k) (order i j k)
  let V i := U i ∩
    ⋂ j, ⋂ k, (A i j k ∩ B j i k ∩ C j k i)
  refine ⟨V,?_,?_,fun i => inter_subset_left,?_⟩
  · exact fun i => (op i).inter (isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun k => ((oa i j k).inter (ob j i k)).inter (oc j k i))
  · exact fun i _ hx => ⟨fit i hx,mem_iInter₂.mpr fun j k =>
      ⟨⟨sa i j k hx,sb j i k hx⟩,sc j k i hx⟩⟩
  · intro i j k x hi hj hk
    exact small i j k x (mem_iInter₂.mp hi.2 j k).1.1 (mem_iInter₂.mp hj.2 i k).1.2
      (mem_iInter₂.mp hk.2 i j).2

end SepDims359
