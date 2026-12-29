import Conjectures.TriangleLogSaving.Rt05.FixedTrial
import Conjectures.TriangleLogSaving.Rq10.Pages

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach-Proofs Rq10/Pages.lean
   (revision 0b3fb913953ef7b011928fd4d7e8e32cea2a0465).
   Here the 120 fixed vertices contribute a constant to each row. -/

open Finset JR11Code JG11
open RQTenData (baseline inverseRank Legal Cover Law xlist twist base_ok included
  path_ok frozen coverX readLaw)
noncomputable section
namespace RTFiveFixed


set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem fixed_list : uList.toFinset = RQTenPub.uSet := by decide +kernel

/- The fixed assignment preserves colours and uses exactly the old pool
    of labels. Thus we may restore the old paths while indexing free choices. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem fixed_facts : ∀ x ∈ RQTenPub.uSet,
    pinned x ∈ D ∧ RGTwo.code (pinned x) = RGTwo.code x ∧
    inverseRank.get (baseline.get x) = x ∧
    ∃ y ∈ RQTenPub.uSet, pinned y = baseline.get x := by decide +kernel

private def restore (raw : ℕ → ℕ) (x : ℕ) :=
  if x ∈ RQTenPub.uSet then baseline.get x else raw x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem restore_legal {raw : ℕ → ℕ} (hp : Legal raw)
    (fixedRaw : ∀ x ∈ RQTenPub.uSet, raw x = pinned x) :
    Legal (restore raw) := by
  have cross (x y : ℕ) (hx : x ∈ RQTenPub.uSet) (hy : y < 171)
      (hy' : y ∉ RQTenPub.uSet) : restore raw x ≠ restore raw y := by
    intro h
    obtain ⟨z,hz,e⟩ := (fixed_facts x hx).2.2.2
    have eq : baseline.get x = raw y := by simpa only [restore,ite_eq_left hx,ite_eq_right hy'] using h
    have hyz := hp z (mem_range.mp (included hz)) y hy ((fixedRaw _ hz).trans (e.trans eq))
    exact hy' (hyz ▸ hz)
  intro x hx y hy h
  by_cases h1 : x ∈ RQTenPub.uSet
  · by_cases h2 : y ∈ RQTenPub.uSet
    · have e : baseline.get x = baseline.get y := by simpa only [restore,ite_eq_left h1,ite_eq_left h2] using h
      exact (fixed_facts x h1).2.2.1.symm.trans
        ((congrArg inverseRank.get e).trans (fixed_facts y h2).2.2.1)
    exact (cross x y h1 hy h2 h).elim
  by_cases h2 : y ∈ RQTenPub.uSet
  · exact (cross y x h2 hx h1 h.symm).elim
  exact hp x hx y hy (by simpa only [restore,ite_eq_right h1,ite_eq_right h2] using h)

/- Keep both maps. The normalised map supplies the standard choice atoms,
    while the actual map supplies the row prices. They agree on free points. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem lower {g : ℕ → ℕ} {J : Finset ℕ}
    (ht : ∀ x ∈ RQTenPub.uSet, g x = (q ∘ RQTenPub.unpack v) x)
    (hs : RQTenPub.short g J) :
    ∃ raw σ : ℕ → ℕ, Legal σ ∧ Cover σ xlist ∧ Law σ ∧
      (∀ x ∈ RQTenPub.uSet, raw x = pinned x) ∧
      (∀ x, x ∉ RQTenPub.uSet → raw x = σ x) ∧
      ∀ i ∈ J, i < 175 → RQTenNeed.price raw i ≤ 73 := by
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


  have fixedRaw (x : ℕ) (hx : x ∈ RQTenPub.uSet) : raw x = pinned x :=
    distinct (hd x (included hx)) (fixed_facts x hx).1 ((hq x (included hx)).2.trans (ht x hx))
  let σ := restore raw
  have hp : Legal σ := restore_legal (fun x hx y hy eq =>
    hi (mem_range.mpr hx) (mem_range.mpr hy) (congrArg q eq)) fixedRaw
  have same (x : ℕ) (hx : x ∉ RQTenPub.uSet) : raw x = σ x := by
    simp only [σ,restore,ite_eq_right hx]
  have hd' (x : ℕ) (hx : x ∈ D) : σ x ∈ D := by
    by_cases h : x ∈ RQTenPub.uSet
    · simpa only [σ,restore,ite_eq_left h] using (base_ok x hx).1
    rw [← same x h]
    exact hd x hx
  have ht' : twist baseline.get σ := by
    intro c hc
    obtain ⟨hc',hl,hr,_⟩ := path_ok c hc
    exact ⟨ite_eq_left hc',Or.inl ⟨ite_eq_left hl,ite_eq_left hr⟩⟩
  have hm : RGTwo.atRow (q ∘ raw) m := by
    intro i h
    have hrow : (row i).image (q ∘ raw) = (row i).image g := image_congr fun x hx =>
      (hq x (mem_filter.mp hx).1).2
    rw [hrow]
    exact ⟨mem_powerset.mp (valid i h).1,(valid i h).2⟩


  have col := RQTenNeed.forces_color hd hi hm fun x hx he => by
    have hu := (base_ok x hx).2.2.2 he
    rw [fixedRaw x hu]
    exact (fixed_facts x hu).2.1
  have colors (x) (hx : x ∈ D) : RGTwo.code (σ x) = RGTwo.code x := by
    by_cases h : x ∈ RQTenPub.uSet
    · exact (frozen ht' x h).1
    rw [← same x h]
    exact col _ hx
  refine ⟨raw,σ,hp,coverX ht' hp hd' colors,readLaw ht',fixedRaw,same,?_⟩
  intro i hJ hi'
  have hv := hm i (mem_range.mpr hi')
  exact (RQTenNeed.value raw hd hi i hv.1 hv.2).trans (small i hJ)

end RTFiveFixed
end
