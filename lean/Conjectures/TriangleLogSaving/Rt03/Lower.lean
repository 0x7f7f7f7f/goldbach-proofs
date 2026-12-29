import Conjectures.TriangleLogSaving.Rt03.GraphBase
import Conjectures.TriangleLogSaving.Rq10.Exam

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach-Proofs Rq10/Pages.lean at revision
   0b3fb913953ef7b011928fd4d7e8e32cea2a0465. A single permutation g
   determines the rank map. Each short row may come from a different
   witness for that same g. -/
open Finset JR11Code JG11 RQTenData RQTenRefine

noncomputable section
namespace RTThreeNo

def Admissible (σ : ℕ → ℕ) (m : ℕ) :=
  Legal σ ∧ Cover σ xlist ∧ Law σ ∧
    ∀ i ∈ RQTenPub.bSet ∪ pick m, i < 175 →
      RQTenNeed.price (rotate false ∘ σ) i ≤ 73

def Impossible (m : ℕ) : Prop := ∀ σ, Admissible σ m → False

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma from_hits (m : ℕ) (ne : (pick m).Nonempty) (g : ℕ → ℕ)
    (fits : ∀ i ∈ pick m, ∃ J, RTThree.Hit g J ∧ i ∈ J) :
    ∃ σ, Admissible σ m := by
  obtain ⟨i0,hi0⟩ := ne
  obtain ⟨J0,⟨ht,hs⟩,_⟩ := fits i0 hi0
  have piecewise : ∀ i ∈ RQTenPub.bSet ∪ pick m, ∃ J, RTThree.Hit g J ∧ i ∈ RQTenPub.bSet ∪ J := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ⟨J0,⟨ht,hs⟩,mem_union.mpr (Or.inl h)⟩
    obtain ⟨J,hg,hm⟩ := fits i h
    exact ⟨J,hg,mem_union.mpr (Or.inr hm)⟩
  obtain ⟨v,⟨⟨im,inj⟩,valid,_⟩,_⟩ := hs
  have ex (x) : ∃ y, x ∈ D → y ∈ D ∧ q y = g x := by
    by_cases hx : x ∈ D
    · have hg : g x ∈ D.image q := by rw [imageQ,← im]; exact mem_image_of_mem _ hx
      obtain ⟨y,hy,e⟩ := mem_image.mp hg
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose σ hq using ex
  have hd (x) (hx : x ∈ D) : σ x ∈ D := (hq x hx).1
  have hi : Set.InjOn (q ∘ σ) (↑D : Set ℕ) := by
    intro x hx y hy he
    exact inj hx hy ((hq x hx).2.symm.trans (he.trans (hq y hy).2))
  have hp : Legal σ := by
    intro x hx y hy he
    exact hi (mem_range.mpr hx) (mem_range.mpr hy) (congrArg q he)
  have lift {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : g x = sourceF false y) :
      σ x = baseline.get y :=
    distinct (hd _ hx) (base_ok _ hy).1
      ((hq _ hx).2.trans (he.trans (base_ok y hy).2.1.symm))
  have ht' : twist baseline.get σ := by
    intro c hc
    obtain ⟨_,_,_,hc',hl,hr⟩ := centers_ok c hc
    obtain ⟨ha,hb⟩ := (turn_iff _ _).mp ht c hc
    refine ⟨lift hc' hc' ha,?_⟩
    rcases hb with h|h
    · exact Or.inl ⟨lift hl hl h.1,lift hr hr h.2⟩
    exact Or.inr ⟨lift hl hr h.1,lift hr hl h.2⟩
  have hrow (i) : (row i).image (q ∘ σ) = (row i).image g := image_congr fun x hx =>
      (hq x (mem_filter.mp hx).1).2
  have hm : RGTwo.atRow (q ∘ σ) v := by
    intro i h
    rw [hrow]
    exact ⟨mem_powerset.mp (valid i h).1,(valid i h).2⟩
  have colors := RQTenNeed.forces_color hd hi hm fun x hx he =>
    (frozen ht' x ((base_ok x hx).2.2.2 he)).1
  refine ⟨σ,hp,coverX ht' hp hd colors,readLaw ht',?_⟩
  intro i hJ hi'
  obtain ⟨J,⟨_,⟨u,⟨_,hu,_⟩,small⟩⟩,hmem⟩ := piecewise i hJ
  have hm' : RGTwo.atRow (q ∘ σ) u := by
    intro k hk
    rw [hrow]
    exact ⟨mem_powerset.mp (hu k hk).1,(hu k hk).2⟩
  have hv := hm' i (mem_range.mpr hi')
  exact (RQTenNeed.value σ hd hi i hv.1 hv.2).trans (small i hmem)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma weaker {m n : ℕ} (h : m &&& n = m) (bad : Impossible m) : Impossible n := by
  rintro σ ⟨p,c,l,cost⟩
  exact bad σ ⟨p,c,l,fun i hi => cost i (union_subset_union (Subset.refl _) (pick_mono h) hi)⟩

end RTThreeNo
end
