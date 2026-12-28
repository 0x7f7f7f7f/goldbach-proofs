import Conjectures.TriangleLogSaving.Rq01.Base

/- Uses congge114's Rq09 row table and bit-set representation. -/
noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace Mend

-- Orient a star by a chosen leaf. The two rows of each star are consecutive.
private def indexOfLeaf : ℕ → ℕ := RQ.unpack
  0x670000660000000000000000000000650000640000005d0000000000005c005b0000005a000000005900580000530000005200000000510050000000004d00004c0000006300000000624b005f00614a00605e000047005746556b6a0043560042695400004f684e003d0000493b3a00393f48003e003c37003336454438000000324140350034003100252f2724300000262e00001f2b1e232a2d002c1d1c0029222800000000212000

private def other (x : ℕ) := indexOfLeaf x ^^^ 1
private def rootOf (x : ℕ) := (RQ.quick (indexOfLeaf x)).getD 0 0
private def mateOf (x : ℕ) := (RQ.quick (other x)).getD 1 0

private def patch (x y : ℕ) : Finset ℕ :=
  {x, y, rootOf x, rootOf y, mateOf x, mateOf y}

-- The first two tests also handle reversing the leaves of one star.
private def turn (x y z : ℕ) : ℕ :=
  if z = x then y else if z = y then x else
  if z = rootOf x then rootOf y else if z = rootOf y then rootOf x else
  if z = mateOf x then mateOf y else if z = mateOf y then mateOf x else z

private def turnRow (x y i : ℕ) : ℕ :=
  if i = indexOfLeaf x then indexOfLeaf y else if i = indexOfLeaf y then indexOfLeaf x else
  if i = other x then other y else if i = other y then other x else i

private abbrev checkTurn (x y : ℕ) : Prop :=
  turn x y x = y ∧ turn x y 114 = 114 ∧ (patch x y).card ≤ 6 ∧
  (∀ z ∈ patch x y, z < 171 ∧ z ∈ RQ.uSet ∧ turn x y z ∈ patch x y ∧
    turn x y (turn x y z) = z ∧ RGTwo.code (turn x y z) = RGTwo.code z) ∧
  (∀ i ∈ RQ.eSet, 28 ≤ turnRow x y i ∧ turnRow x y i < 108 ∧
    turnRow x y (turnRow x y i) = i ∧
    RQ.marked (turn x y) (RQ.quick i) = RQ.marked id (RQ.quick (turnRow x y i)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem leftCheck :
    ∀ a ∈ first, checkTurn 40 a ∧ ∀ b ∈ last, turn 40 a b = b := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem rightCheck :
    ∀ b ∈ last, checkTurn 27 b ∧ turn 27 b 40 = 40 := by
  decide +kernel

private theorem away {x y z : ℕ} (hz : z ∉ patch x y) : turn x y z = z := by
  simp only [patch, mem_insert, mem_singleton, not_or] at hz
  simp only [turn, ite_eq_right hz.1, ite_eq_right hz.2.1, ite_eq_right hz.2.2.1, ite_eq_right hz.2.2.2.1,
    ite_eq_right hz.2.2.2.2.1, ite_eq_right hz.2.2.2.2.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem turnSpec {x y : ℕ} (h : checkTurn x y) :
    D.image (turn x y) = D ∧
    (∀ z ∈ D, RGTwo.code (turn x y z) = RGTwo.code z) ∧
    edges (turn x y) = RQ.E.image row ∧
    (∀ z ∈ D \ RQ.uSet, turn x y z = z) := by
  obtain ⟨_, _, _, hs, he⟩ := h
  have hz : ∀ z ∈ D, turn x y z ∈ D ∧ turn x y (turn x y z) = z ∧
      RGTwo.code (turn x y z) = RGTwo.code z := by
    intro z hD
    by_cases hm : z ∈ patch x y
    · obtain ⟨_, _, hp, hi, hc⟩ := hs z hm
      exact ⟨mem_range.mpr (hs _ hp).1, hi, hc⟩
    · rw [away hm, away hm]
      exact ⟨hD, rfl, rfl⟩
  refine ⟨?_, fun z hz' => (hz z hz').2.2, ?_, ?_⟩
  · apply Finset.Subset.antisymm
    · intro z hmem
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hmem
      exact (hz _ hw).1
    · exact fun z hd => mem_image.mpr ⟨_, (hz z hd).1, (hz z hd).2.1⟩
  · have hr : ∀ i ∈ RQ.eSet, turnRow x y i ∈ RQ.eSet ∧
        turnRow x y (turnRow x y i) = i ∧
        (row i).image (turn x y) = row (turnRow x y i) := by
      intro i hi
      obtain ⟨hl, hu, hinv, hc⟩ := he i hi
      refine ⟨mem_Ico.mpr ⟨hl, hu⟩, hinv, ?_⟩
      rw [RQ.full]
      ext z
      unfold RQ.tab
      rw [← RQ.marked_iff, hc, RQ.marked_iff, image_id]
    rw [edges, RQ.edge_eq]
    apply Finset.Subset.antisymm
    · intro s hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨_, (hr i hi).1, (hr i hi).2.2.symm⟩
    · intro s hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      obtain ⟨hj, hinv, _⟩ := hr i hi
      exact mem_image.mpr ⟨_, hj, (hr _ hj).2.2.trans (congrArg row hinv)⟩
  · intro z hm
    refine away (fun hp => (mem_sdiff.mp hm).2 ?_)
    exact (hs z hp).2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem repairSwap {a b : ℕ} (ha : a ∈ first) (hb : b ∈ last) :
    ∃ κ : ℕ → ℕ, D.image κ = D ∧
      (∀ x ∈ D, RGTwo.code (κ x) = RGTwo.code x) ∧
      edges κ = RQ.E.image row ∧
      (∀ x ∈ D \ RQ.U, κ x = x) ∧ (RQ.U.filter fun x => κ x ≠ x).card ≤ 12 ∧
      κ 40 = a ∧ κ 27 = b ∧ κ 114 = 114 := by
  rw [RQ.fixed_eq]
  obtain ⟨hl, hlb⟩ := leftCheck a ha
  obtain ⟨hr, hr40⟩ := rightCheck b hb
  obtain ⟨pl, cl, el, fl⟩ := turnSpec hl
  obtain ⟨pr, cr, er, fr⟩ := turnSpec hr
  refine ⟨turn 40 a ∘ turn 27 b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← image_image, pr, pl]
  · exact fun x hx => (cl _ (RQ.moved pr hx)).trans (cr _ hx)
  · have h := congrArg (fun s : Finset (Finset ℕ) => s.image (fun r => r.image (turn 40 a))) er
    simp only [edges, image_image, Function.comp_def] at h el ⊢
    exact h.trans el
  · intro x hx
    rw [Function.comp_apply, fr x hx, fl x hx]
  · have sub : (RQ.uSet.filter fun x => (turn 40 a ∘ turn 27 b) x ≠ x) ⊆
        patch 40 a ∪ patch 27 b := by
      intro x hx
      by_contra hn
      obtain ⟨h1, h2⟩ := not_or.mp (mt mem_union.mpr hn)
      exact (mem_filter.mp hx).2 (by rw [Function.comp_apply, away h2, away h1])
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add hl.2.2.1 hr.2.2.1))
  · rw [Function.comp_apply, hr40, hl.1]
  · rw [Function.comp_apply, hr.1, hlb b hb]
  · rw [Function.comp_apply, hr.2.1, hl.2.1]

end Mend
