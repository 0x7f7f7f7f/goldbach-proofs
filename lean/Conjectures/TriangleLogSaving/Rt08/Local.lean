import Conjectures.TriangleLogSaving.Rt08.Geometry
import Conjectures.TriangleLogSaving.Rq10.Pages
import Conjectures.TriangleLogSaving.Rq10.Exam

/- SPDX-License-Identifier: Apache-2.0
   Trial soundness adapted from congge114's Rq10.Pages for a variable
   permutation and a supplementary incidence matrix. Unaffected rows
   use the published baseline certificates without enumerating again. -/
noncomputable section
namespace RT8
open Finset RQTenData RQTenRefine
variable {σ : ℕ → ℕ}
set_option maxHeartbeats 2600000 in
lemma advanceTag (p : Patch) (hl : Law σ) (i x : ℕ) (xs : List ℕ) (t : ℕ) (a : ℕ) (ha : a < 971)
    (hc : chosen σ a) (he : xindex.get a = x) :
    t ^^^ Tail (move p ∘ σ) i (x::xs) =
    (t ^^^ RQTenNeed.valTag (move p ∘ readChoice a) (part i x)) ^^^ Tail (move p ∘ σ) i xs := by
  have hm : RQTenNeed.valTag (move p ∘ σ) (part i x) = RQTenNeed.valTag (move p ∘ readChoice a) (part i x) := by
    apply tag_congr
    intro y hy
    exact congrArg (move p) (hl.image a ha hc y (he.symm ▸ (List.mem_filter.mp hy).1))
  simp only [Tail,List.flatMap_cons,tag_append,hm,Nat.xor_assoc]

set_option maxHeartbeats 5000000 in
lemma local_ok (p : Patch) (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    (i j k : ℕ) (xs : List ℕ) (nd : xs.Nodup) (bd : ∀ x ∈ xs, x < 91)
    (t u v mask seen : ℕ) (hs : Clear σ seen xs)
    (h : trial p i j k xs (lots p i j k xs) t u v mask seen = true)
    (ht : dose (t ^^^ Tail (move p ∘ σ) i xs) = true) (hu : dose (u ^^^ Tail (move p ∘ σ) j xs) = true)
    (hv : dose (v ^^^ Tail (move p ∘ σ) k xs) = true) :
    Found p σ mask xs := by
  induction xs generalizing t u v mask seen with
  | nil =>
    simp only [Tail,List.flatMap_nil,RQTenNeed.valTag,List.foldr_nil,Nat.xor_zero] at ht hu hv
    have hmask : mask ≠ 0 := by
      simpa only [lots,List.map_nil,trial,ht,hu,hv,Bool.not_true,Bool.and_false,
        Bool.or_false,bne_iff_ne] using h
    have live : ∃ k, mask.testBit k = true := by
      by_contra hn
      apply hmask
      apply Nat.eq_of_testBit_eq
      intro k
      have h0 : mask.testBit k = false := Bool.eq_false_iff.mpr fun hh => hn ⟨k,hh⟩
      simp [h0]
    obtain ⟨k,hk⟩ := live
    exact ⟨k,hk,by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hnd⟩ := List.nodup_cons.mp nd
    have hb := bd x List.mem_cons_self
    obtain ⟨a,ha,ca⟩ := hc x hb
    obtain ⟨hb',he,_⟩ := (gro testX hb).2 a ha
    obtain ⟨hz,hs'⟩ := keep hp hs hx hb' ca he
    have ok1 := retained hu
    have ok2 := retained hv
    rw [advanceTag p hl k x xs v a hb' ca he] at hv
    rw [advanceTag p hl i x xs t a hb' ca he] at ht
    rw [advanceTag p hl j x xs u a hb' ca he] at hu
    rw [lots,List.map_cons,trial] at h
    simp only [ok1,ok2,Bool.and_false,Bool.or_false,Bool.false_or] at h
    have h' := List.all_eq_true.mp h (cardAt p i j k x a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    simp only [cardAt,hz,show ((0 : ℕ) != 0) = false from rfl,Bool.false_or] at h'
    obtain ⟨k,hk,hpick⟩ := ih hnd (fun y hy => bd y (List.mem_cons_of_mem _ hy))
      _ _ _ _ _ hs' h' ht hu hv
    rw [Nat.testBit_and,Bool.and_eq_true] at hk
    refine ⟨k,hk.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with hxy|hy
    · subst y; exact ⟨a,ha,ca,hk.2⟩
    exact hpick y hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma local_dose (p : Patch) (hl : Law σ) (r : ℕ) (hr : r < 73) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r,third.get r]) (hp : RQTenNeed.price (move p ∘ σ) i ≤ 73) :
    dose (RQTenNeed.valTag (move p ∘ baseline.get) (fixed i) ^^^ Tail (move p ∘ σ) i (scope r)) = true := by
  have h : RQTenNeed.valTag (move p ∘ σ) (fixed i) = RQTenNeed.valTag (move p ∘ baseline.get) (fixed i) :=
    tag_congr fun x hx => congrArg (move p) (hl.fixed x (List.mem_filter.mp hx).1)
  have he := deck_cost (move p ∘ σ) r hr i hi
  change RQTenNeed.valTag (move p ∘ σ) (fixed i ++ (scope r).flatMap (part i)) = _ at he
  rw [tag_append,h] at he
  rw [RQTenData.Tail,he]
  have hw : RQTenLite.weight = RQTenPub.weight := rfl
  have hk : RQTenLite.ker = JG11.ker := rfl
  simpa only [dose,hw,hk,Bool.or_eq_true,decide_eq_true_eq,RQTenNeed.price,RQTenPub.weight_eq,min_le_iff] using hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
lemma found_of (p : Patch) (hp : Legal σ) (hc : Cover σ xlist) (hl : Law σ)
    {u : ℕ} (hr : index u < 73) (h : exam p u = true)
    (cost : ∀ i ∈ [number.get (index u),nested.get (index u),third.get (index u)], RQTenNeed.price (move p ∘ σ) i ≤ 73) : Found p σ (zone u) (scope (index u)) := by
  let r := index u
  obtain ⟨nd,bd,_⟩ := arranged r (mem_range.mpr hr)
  have zero : Clear σ 0 (scope r) := by intro k hk; simp at hk
  exact local_ok p hp hc hl (number.get (index u)) (nested.get (index u)) (third.get (index u)) (scope r) nd bd
    (RQTenNeed.valTag (move p ∘ baseline.get) (fixed (number.get (index u))))
    (RQTenNeed.valTag (move p ∘ baseline.get) (fixed (nested.get (index u))))
    (RQTenNeed.valTag (move p ∘ baseline.get) (fixed (third.get (index u)))) (zone u) 0 zero h
    (local_dose p hl r hr _ (by simp [r]) (cost _ (by simp)))
    (local_dose p hl r hr _ (by simp [r]) (cost _ (by simp)))
    (local_dose p hl r hr _ (by simp [r]) (cost _ (by simp)))

lemma unchanged {p : Patch} (hc : Cover σ xlist) (hl : Law σ)
    {r : ℕ} (hr : r < 73) (h : quiet p r = true) (i : ℕ)
    (hi : i ∈ [number.get r,nested.get r,third.get r]) :
    RQTenNeed.price (move p ∘ σ) i = RQTenNeed.price (rotate false ∘ σ) i := by
  have eq : RQTenNeed.valTag (move p ∘ σ) (deck r i) =
      RQTenNeed.valTag (rotate false ∘ σ) (deck r i) := by
    apply tag_congr
    intro y hy
    change move p (σ y) = σ y
    rw [quiet,Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h
    rcases List.mem_append.mp hy with hf | hm
    · rw [hl.fixed y (List.mem_filter.mp hf).1]
      exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h₂ i hi) y hf)
    obtain ⟨x,hx,hy'⟩ := List.mem_flatMap.mp hm
    have hb := (arranged _ (mem_range.mpr hr)).2.1 _ hx
    obtain ⟨a,ha,ca⟩ := hc _ hb
    obtain ⟨hba,he,_⟩ := (gro testX hb).2 a ha
    have pp := (List.mem_filter.mp hy').1
    rw [hl.image a hba ca y (he.symm ▸ pp)]
    have qx := List.all_eq_true.mp h₁ x hx
    exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp qx a ha) y pp)
  rw [deck_cost _ r hr i hi,deck_cost _ r hr i hi] at eq
  unfold RQTenNeed.price
  rw [eq]

end RT8
end
