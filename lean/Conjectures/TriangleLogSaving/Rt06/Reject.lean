import Conjectures.TriangleLogSaving.Rt06.Shape
import Conjectures.TriangleLogSaving.Rt06.Local

/- SPDX-License-Identifier: Apache-2.0
   The passage from a prime permutation to path choices generalizes the
   rank transport of congge114's Rq10.Pages to all aligned exchanges. -/
noncomputable section
namespace RT6
open Finset JG11 JR11Code RQTenData RQTenRefine

variable {e : Exchange} {p : Patch}
lemma undo (hm : mapped p e) (v : ℕ) : move p (move p v) = v := by
  by_cases hv : v < 171
  · exact (hm v (mem_range.mpr hv)).2.2.1
  simp [move,hv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma extract (hmv : mapped p e) {g : ℕ → ℕ} {J : Finset ℕ} (ht : turn (sourceF6 e) g) (hs : RQTenPub.short g J) :
    ∃ σ : ℕ → ℕ, Legal σ ∧ Cover σ xlist ∧ Law σ ∧
      ∀ i ∈ J, i < 175 → RQTenNeed.price (move p ∘ σ) i ≤ 73 := by
  obtain ⟨m,⟨⟨im,inj⟩,valid,_⟩,small⟩ := hs
  have ex (x) : ∃ y, x ∈ D → y ∈ D ∧ q y = g x := by
    by_cases hx : x ∈ D
    · have hg : g x ∈ D.image q := by rw [imageQ,← im]; exact mem_image_of_mem _ hx
      obtain ⟨y,hy,e⟩ := mem_image.mp hg
      exact ⟨y,fun _ => ⟨hy,e⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose raw hq using ex
  have hd (x) (hx : x ∈ D) : raw x ∈ D := (hq x hx).1
  have hi : Set.InjOn (q ∘ raw) (↑D : Set ℕ) := by
    intro x hx y hy he
    exact inj hx hy ((hq x hx).2.symm.trans (he.trans (hq y hy).2))

  let σ := move p ∘ raw
  have hd' (x) (hx : x ∈ D) : σ x ∈ D := (hmv _ (hd _ hx)).1
  have er : move p ∘ σ = raw := funext (fun x => undo hmv (raw x))
  have hp : Legal σ := by
    intro x hx y hy he
    have hx' : raw x = raw y := by
      have hh : (move p ∘ σ) x = (move p ∘ σ) y := congrArg (move p) he
      rwa [er] at hh
    exact hi (mem_range.mpr hx) (mem_range.mpr hy) (congrArg q hx')
  have lift {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : g x = sourceF6 e y) :
      σ x = baseline.get y := by
    have h := distinct (hd _ hx) (hmv _ (base_ok _ hy).1).1
      ((hq _ hx).2.trans (he.trans ((hmv y hy).2.2.2).symm))
    change move p (raw x) = baseline.get y
    rw [h,undo hmv]
  have ht' : twist baseline.get σ := by
    intro c hc
    obtain ⟨_,_,_,hc',hl,hr⟩ := centers_ok c hc
    obtain ⟨ha,hb⟩ := (turn_iff _ _).mp ht c hc
    refine ⟨lift hc' hc' ha,?_⟩
    rcases hb with h|h
    · exact Or.inl ⟨lift hl hl h.1,lift hr hr h.2⟩
    exact Or.inr ⟨lift hl hr h.1,lift hr hl h.2⟩
  have hm : RGTwo.atRow (q ∘ raw) m := by
    intro i h
    have hrow : (row i).image (q ∘ raw) = (row i).image g := image_congr fun x hx =>
      (hq x (mem_filter.mp hx).1).2
    rw [hrow]
    exact ⟨mem_powerset.mp (valid i h).1,(valid i h).2⟩

  have col := RQTenNeed.forces_color hd hi hm fun x hx he =>
    (hmv _ (hd _ hx)).2.1.symm.trans (frozen ht' x ((base_ok x hx).2.2.2 he)).1
  have colors (x) (hx : x ∈ D) : RGTwo.code (σ x) = RGTwo.code x :=
    (hmv _ (hd _ hx)).2.1.trans (col _ hx)
  refine ⟨σ,hp,coverX ht' hp hd' colors,readLaw ht',?_⟩
  intro i hJ hi'
  have hv := hm i (mem_range.mpr hi')
  rw [er]
  exact (RQTenNeed.value raw hd hi i hv.1 hv.2).trans (small i hJ)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem reject {b : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 3) (h : Sealed e b) : ¬attempt e (rowsOf b) := by
  obtain ⟨p,hm,⟨hp,hi⟩,hs⟩ := h
  rintro ⟨g,ht,hl⟩
  obtain ⟨σ,legal,cov,law,low⟩ := extract hm ht hl
  refine RQTenRefine.root hs (coherent legal cov hp ?_)
  intro j hj hr
  have chk := hi j hj
  simp only [inspect,ite_eq_left hr,Bool.and_eq_true] at chk
  obtain ⟨side0,safe⟩ := need b hb _ (mem_range.mpr hr) chk.1
  have fees := fun i hit => low i (safe i hit).1 (safe i hit).2
  have check := chk.2
  unfold Present
  split
  · rename_i hnew
    rw [ite_eq_left hnew,Bool.and_eq_true] at check
    obtain ⟨su,ex⟩ := check
    exact ⟨su,found_of p legal cov law hr ex fees⟩
  · rename_i hold
    rw [ite_eq_right hold] at check
    apply woven_of false legal cov law hr (RQTenData.complete false _ hr side0)
    intro i hit
    rw [← unchanged cov law hr check i hit]
    exact fees i hit

end RT6
end
