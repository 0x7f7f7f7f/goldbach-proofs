import Conjectures.TriangleLogSaving.Rq01.All
import Conjectures.TriangleLogSaving.Rq01.Label
import Conjectures.TriangleLogSaving.Rq01.Shapes
import Conjectures.TriangleLogSaving.Rq01.Swap
noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace Mend

private lemma row_sub (i : ℕ) : row i ⊆ D := filter_subset _ _

private lemma carry {σ κ : ℕ → ℕ} (hp : D.image κ = D)
    (he : edges κ = RQ.E.image row) (hl : low σ) : low (σ ∘ κ) := by
  intro i hi
  have u : (row i).image κ ∈ edges κ := mem_image_of_mem _ hi
  rw [he] at u
  obtain ⟨j,hj,eq⟩ := mem_image.mp u
  have e : RQ.raw (σ ∘ κ) i = RQ.raw σ j := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hd : dig (RQ.raw (σ ∘ κ) i) k = dig (RQ.raw σ j) k := by
      have inj : Set.InjOn κ (↑(row i) : Set ℕ) :=
        (RQ.perm_inj hp).mono (show (↑(row i) : Set ℕ) ⊆ ↑D from row_sub i)
      rw [RQ.raw_digits, RQ.raw_digits, eq, Finset.sum_image inj]
      rfl
    cases ha : (RQ.raw (σ ∘ κ) i).testBit k <;>
      cases hb : (RQ.raw σ j).testBit k <;> simp [dig,ha,hb] at hd ⊢
  rw [RQ.price,e]
  exact hl j hj

private lemma lift0 (r : ℕ → Finset ℕ) (E : Finset ℕ) (f κ : ℕ → ℕ)
    (he : (E.image fun i => (r i).image κ) = E.image r) :
    (E.image fun i => (r i).image (f ∘ κ)) = E.image fun i => (r i).image f := by
  have h := congrArg (Finset.image (fun s : Finset ℕ => s.image f)) he
  simp only [image_image, Function.comp_def] at h ⊢
  exact h

private lemma lift_edges (f κ : ℕ → ℕ) (he : edges κ = RQ.E.image row) :
    edges (f ∘ κ) = edges f := lift0 row RQ.E f κ he

private lemma row_cost (σ : ℕ → ℕ)
    (h : inexpensive (σ 114) (σ 40) (σ 27)) : RQ.price σ 132 ≤ 73 := by
  have u : row 132 = {114,40,27} := by rw [RQ.full]; decide +kernel
  have e : RQ.raw σ 132 = tag (σ 114) ^^^ tag (σ 40) ^^^ tag (σ 27) := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hd : dig (RQ.raw σ 132) k =
        dig (tag (σ 114) ^^^ tag (σ 40) ^^^ tag (σ 27)) k := by
      rw [RQ.raw_digits, u, sum_insert (by decide), sum_insert (by decide),sum_singleton,
        digit_xor, digit_xor, add_assoc]
    cases ha : (RQ.raw σ 132).testBit k <;>
      cases hb : (tag (σ 114) ^^^ tag (σ 40) ^^^ tag (σ 27)).testBit k <;>
      simp [dig,ha,hb] at hd ⊢
  rw [RQ.price,e,min_le_iff]
  exact h

private lemma outside (D U : Finset ℕ) (F κ f : ℕ → ℕ)
    (fixK : ∀ x ∈ D \ U, κ x = x)
    (hf : ∀ x ∈ D, f x = F x) :
    ∀ x ∈ D \ U, (F ∘ κ) x = f x := by
  intro x hx
  have h := fixK x hx
  rw [Function.comp_apply,h, hf x (mem_sdiff.mp hx).1]

private lemma differences (D U : Finset ℕ) (F κ f : ℕ → ℕ)
    (su : U ⊆ D) (hf : ∀ x ∈ D, f x = F x)
    (lim : (U.filter fun x => κ x ≠ x).card ≤ 12) :
    (U.filter fun x => (F ∘ κ) x ≠ f x).card ≤ 12 := by
  have sub : (U.filter fun x => (F ∘ κ) x ≠ f x) ⊆ (U.filter fun x => κ x ≠ x) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1,fun eq => hx.2 ?_⟩
    exact (congrArg F eq).trans (hf x (su hx.1)).symm
  exact (card_le_card sub).trans lim

private lemma bound_covered (S : Finset ℕ) : S.biUnion row ⊆ D := by
  intro x hx
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
  exact row_sub k hk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem solve (f : ℕ → ℕ) (h : RQ.short f RQ.E) :
    ∃ g : ℕ → ℕ, RQ.short g (insert 132 RQ.E) ∧ edges g = edges f ∧
      (∀ x ∈ D \ RQ.U, g x = f x) ∧ (RQ.U.filter fun x => g x ≠ f x).card ≤ 12 := by
  obtain ⟨σ,s,hp,ht,hl,hf⟩ := label h
  obtain ⟨hc,hy⟩ := stars hp ht (fun _ he _ _ hxy hn => pairCheap hl he hxy hn)
  obtain ⟨a,ha,b,hb,hh⟩ := expansion hc hy
  have ha' : a ∈ first.image σ := by
    rcases mem_sdiff.mp ha with ⟨h1,h2⟩
    by_contra h3
    exact h2 (mem_sdiff.mpr ⟨h1,h3⟩)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨κ,hκ,ck,ek,fixK,lim,ka,kb,kx⟩ := repairSwap hi hj
  refine ⟨(q ∘ σ) ∘ κ, ?_, ?_, ?_, ?_⟩
  · have p : D.image (σ ∘ κ) = D := by rw [← image_image,hκ,hp]
    have ct : tones (σ ∘ κ) s := by
      intro x hx
      rw [Function.comp_apply,ht _ (RQ.moved hκ hx)]
      simp only [RQ.flip,ck x hx]
    apply RQ.by_rows p (RQ.transfer ct)
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · apply row_cost
      simp only [Function.comp_apply,kx,ka,kb]
      exact hh
    · exact carry hκ ek hl _ hk
  · refine (lift_edges (q ∘ σ) κ ek).trans ?_
    unfold edges
    apply Finset.image_congr
    intro k _
    apply Finset.image_congr
    intro x hx
    exact (hf x (row_sub k hx)).symm
  · exact outside D RQ.U (q ∘ σ) κ f fixK hf
  · exact differences D RQ.U (q ∘ σ) κ f (bound_covered RQ.E) hf lim
end Mend
