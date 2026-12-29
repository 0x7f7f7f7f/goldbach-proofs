import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.BandBasis
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Edges
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Enlarge

/-
SPDX-License-Identifier: Apache-2.0
A finite refinement of order at most two.
-/

namespace SepDims359
open Set TopologicalSpace
open Ishiki.M1M3.CountableTopologyNetworks

private theorem atMostTwo {X I : Type} (V : I → Set X)
    (cov : ∀ x, ∃ i, x ∈ V i) (ord : OrderTwo V) (x : X) :
    {W ∈ range V | x ∈ W}.encard ≤ ((1 + 1 : ℕ) : ENat) := by
  obtain ⟨i,hi⟩ := cov x
  let A := {W ∈ range V | x ∈ W ∧ W ≠ V i}
  have hs : A.Subsingleton := by
    rintro _ ⟨⟨j,rfl⟩,hj,nj⟩ _ ⟨⟨k,rfl⟩,hk,nk⟩
    rcases ord j k i x hj hk hi with e|e|e
    · exact congrArg V e
    · exact (nj (congrArg V e)).elim
    · exact (nk (congrArg V e)).elim
  have sub : {W ∈ range V | x ∈ W} ⊆ insert (V i) A := by
    intro W hw
    by_cases eq : W = V i
    · exact Or.inl eq
    · exact Or.inr ⟨hw.1,hw.2,eq⟩
  refine (encard_mono sub).trans ((encard_insert_le _ _).trans ?_)
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add (encard_le_one_iff_subsingleton.mpr hs) le_rfl

theorem Coloring.dim (D : Coloring) : DimBound D.space 1 := by
  classical
  intro F fin op cov
  have : Finite F := fin.to_subtype
  have : NormalSpace D.space := D.normal
  let U : F → Set D.space := Subtype.val
  have pick (x : D.space) : ∃ u : F, x ∈ U u := by
    obtain ⟨u,uf,xu⟩ := mem_sUnion.mp (show x ∈ ⋃₀ F by rw [cov]; trivial)
    exact ⟨⟨u,uf⟩,xu⟩
  choose label belongs using pick
  choose J core hull using fun x =>
    Band.basis x (op _ (label x).property) (belongs x)
  obtain ⟨N⟩ := D.network
  obtain ⟨S,cs,sc⟩ := subcover N univ (fun x => Band.core (J x.val))
    (fun _ => Band.core_open _) (fun x => core x.val)
  have : Countable S := cs.to_subtype
  let p : S → D.space := fun i => i.val.val
  obtain ⟨R,C,ro,cc,cr,rc,ch,edge⟩ := cuts (fun i : S => J (p i))
  have rcov (x) : ∃ i, x ∈ R i := by
    obtain ⟨a,as_,xa⟩ := sc ⟨x,trivial⟩
    exact ⟨⟨a,as_⟩,cr _ xa⟩
  obtain ⟨H,hc,hcov,hu,hh⟩ := regroup U (fun i : S => label (p i)) R C ro cc rcov rc
    (fun i => (ch i).trans (hull (p i))) edge
  obtain ⟨V,vo,hv,vu,ord⟩ := enlarge U H (fun i => op _ i.property) hc hu hh
  have vcov (x) : ∃ i, x ∈ V i := by
    obtain ⟨i,h⟩ := hcov x
    exact ⟨i,hv _ h⟩
  refine ⟨range V,finite_range _,?_,?_,?_,atMostTwo V vcov ord⟩
  · rintro _ ⟨i,rfl⟩
    exact vo i
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,hi⟩ := vcov x
    exact mem_sUnion.mpr ⟨V i,mem_range_self _,hi⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.val,i.property,vu i⟩

end SepDims359
