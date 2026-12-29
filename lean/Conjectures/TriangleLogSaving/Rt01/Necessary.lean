import Conjectures.TriangleLogSaving.Rt01.Exchange
import Conjectures.TriangleLogSaving.Rt01.Common

/- SPDX-License-Identifier: Apache-2.0
   Adapted for RT01 from congge114's Rq10 in goldbach-proofs,
   revision c6624f7bc668728ce800d2a1e6837c8083b12056.
   Modified for the exchange of paths centered at 49 and 116 and a
   single obstruction involving five rows. The case split and the
   incidence of local solutions used here were computed anew. -/

noncomputable section
open Finset JG11 JR11Code RQTenRefine RQTenData
namespace RTTrace

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shift_ok : ∀ v ∈ D,
    shiftRank v ∈ D ∧ RGTwo.code (shiftRank v) = RGTwo.code v ∧
    shiftRank (shiftRank v) = v := by decide +kernel

theorem undo (v : ℕ) : shiftRank (shiftRank v) = v := by
  by_cases hv : v < 171
  · exact (shift_ok v (mem_range.mpr hv)).2.2
  simp [shiftRank,hv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem on_baseline : ∀ x ∈ D,
    q (shiftRank (baseline.get x)) = RtGrid.h x := by decide +kernel

-- A cheap table yields a legal assignment before the path exchange.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem necessary {g : ℕ → ℕ} {J : Finset ℕ} (ht : turn (RtGrid.h) g) (hs : RQTenPub.short g J) :
    ∃ σ : ℕ → ℕ, Legal σ ∧ Cover σ xlist ∧ Law σ ∧
      ∀ i ∈ J, i < 175 → RQTenNeed.price (shiftRank ∘ σ) i ≤ 73 := by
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

  let σ := shiftRank ∘ raw
  have hd' (x) (hx : x ∈ D) : σ x ∈ D := (shift_ok _ (hd _ hx)).1
  have er : shiftRank ∘ σ = raw := funext (fun x => undo (raw x))
  have hp : Legal σ := by
    intro x hx y hy he
    have hx' : raw x = raw y := by
      have hh : (shiftRank ∘ σ) x = (shiftRank ∘ σ) y := congrArg (shiftRank) he
      rwa [er] at hh
    exact hi (mem_range.mpr hx) (mem_range.mpr hy) (congrArg q hx')
  have lift {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (he : g x = RtGrid.h y) :
      σ x = baseline.get y := by
    have h := distinct (hd _ hx) (shift_ok _ (base_ok _ hy).1).1
      ((hq _ hx).2.trans (he.trans (on_baseline y hy).symm))
    change shiftRank (raw x) = baseline.get y
    rw [h,undo]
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
    (shift_ok _ (hd _ hx)).2.1.symm.trans (frozen ht' x ((base_ok x hx).2.2.2 he)).1
  have colors (x) (hx : x ∈ D) : RGTwo.code (σ x) = RGTwo.code x :=
    (shift_ok _ (hd _ hx)).2.1.trans (col _ hx)
  refine ⟨σ,hp,coverX ht' hp hd' colors,readLaw ht',?_⟩
  intro i hJ hi'
  have hv := hm i (mem_range.mpr hi')
  rw [er]
  exact (RQTenNeed.value raw hd hi i hv.1 hv.2).trans (small i hJ)

end RTTrace
end
