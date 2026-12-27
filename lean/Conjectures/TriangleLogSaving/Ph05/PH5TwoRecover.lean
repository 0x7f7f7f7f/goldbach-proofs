import Conjectures.TriangleLogSaving.Ph05.PH5Recovery
import Conjectures.TriangleLogSaving.Ph05.PH5TwoBackup
import Conjectures.TriangleLogSaving.Ph05.PH5TwoPair01

/- PH5TwoPair23 -/
section
namespace F.PH5Support.Two.Rescue

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_0 : Covers 2 0 768 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_768 : Covers 2 768 1536 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_1536 : Covers 2 1536 2304 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_2304 : Covers 2 2304 3072 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_3072 : Covers 2 3072 3840 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_3840 : Covers 2 3840 4608 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_4608 : Covers 2 4608 5376 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_5376 : Covers 2 5376 6144 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_6144 : Covers 2 6144 6912 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_6912 : Covers 2 6912 7680 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk2_7680 : Covers 2 7680 7928 := by
  apply chunk
  decide +kernel

theorem checked2 : Covers 2 0 7928 :=
  join (join (join (join (join (join (join (join (join (join (chunk2_0) chunk2_768) chunk2_1536) chunk2_2304) chunk2_3072) chunk2_3840) chunk2_4608) chunk2_5376) chunk2_6144) chunk2_6912) chunk2_7680

end F.PH5Support.Two.Rescue

namespace F.PH5Support.Two.Rescue

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_0 : Covers 3 0 768 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_768 : Covers 3 768 1536 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_1536 : Covers 3 1536 2304 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_2304 : Covers 3 2304 3072 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_3072 : Covers 3 3072 3840 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_3840 : Covers 3 3840 4608 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_4608 : Covers 3 4608 5376 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_5376 : Covers 3 5376 6144 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_6144 : Covers 3 6144 6912 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_6912 : Covers 3 6912 7680 := by
  apply chunk
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem chunk3_7680 : Covers 3 7680 7826 := by
  apply chunk
  decide +kernel

theorem checked3 : Covers 3 0 7826 :=
  join (join (join (join (join (join (join (join (join (join (chunk3_0) chunk3_768) chunk3_1536) chunk3_2304) chunk3_3072) chunk3_3840) chunk3_4608) chunk3_5376) chunk3_6144) chunk3_6912) chunk3_7680

end F.PH5Support.Two.Rescue
end

/- PH5TwoRecover -/
section
namespace F.PH5Support.Two.Rescue
open Finset

variable {p : Fin 5} {q t : Finset ℕ} {g i j x y z w r : ℕ} {b : ℕ → ℝ}

theorem edge_ok (h : OneEdge p g i j) : edge p g i j = true := by
  simpa only [edge,link,Bool.or_eq_true,or_assoc,OneEdge,EdgeAt] using h

theorem triangle_ok (h : OneTriangle p g i j x) : anyTriangle p g i j x = true := by
  simpa only [anyTriangle,triangle,link,Bool.or_eq_true,Bool.and_eq_true,
    or_assoc,and_assoc,OneTriangle,TriangleAt,EdgeAt] using h

theorem outside_edge (out : Outside3 p q t g i j) : edge p g i j = true := by
  cases out with
  | none _ e => exact edge_ok e
  | single _ _ h => exact edge_ok h.edge

theorem lost (out : Outside3 p q t g i j) (e : x ∈ t) :
    t = {x} ∧ anyTriangle p g i j (175+x) = true := by
  cases out with
  | none ht _ => simp [ht] at e
  | @single u _ ht h =>
    rw [ht,mem_singleton] at e
    subst u
    exact ⟨ht,triangle_ok h⟩

theorem rank_minor (hx : rowGood b (coef p x)) (hy : rowGood b (coef p y))
    (h : rank p x y g i j = true) : Minor b (columns g i j) :=
  .two (a := (i,175,g)) (b := (j,175,if j < 26 then g else 175))
    Subset.rfl hx hy (bne_iff_ne.mp h)

theorem augment_minor (hx : rowGood b (coef p x)) (hy : rowGood b (coef p y))
    (hz : rowGood b (coef p z)) (h : augment p x y z g i j = true) :
    Minor b (columns g i j) := by
  rcases Bool.or_eq_true_iff.mp h with a | a
  · exact rank_minor hx hz a
  exact rank_minor hy hz a

theorem preferred_minor (out : Outside3 p q t g i j)
    (hx : rowGood b (coef p x)) (hy : rowGood b (coef p y))
    (hz : z ∉ t → rowGood b (coef p z)) (hw : w ∉ t → rowGood b (coef p w))
    (ne : z ≠ w) (h : preferred p x y z w g i j = true) :
    Minor b (columns g i j) := by
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
  by_cases e : z ∈ t
  · obtain ⟨ht,cross⟩ := lost out e
    have ew : w ∉ t := by rw [ht,mem_singleton]; exact ne.symm
    exact augment_minor hx hy (hw ew)
      ((Bool.or_eq_true_iff.mp c).resolve_right (by simp only [cross,Bool.not_true,
        Bool.false_eq_true,not_false_eq_true]))
  exact augment_minor hx hy (hz e) a

theorem decode (h : Valid g i j) (ok : solve p x y z w (tr g i j) = true) :
    success p x y z w g i j = true := by
  have hg := mem_range.mp (mem_sdiff.mp h.1).1
  have hi := mem_range.mp (mem_sdiff.mp h.2.1).1
  have a : tr g i j % 256 = g := by unfold tr; omega
  have b : tr g i j / 256 % 256 = i := by unfold tr; omega
  have c : tr g i j / 65536 = j := by unfold tr; omega
  rwa [solve,a,b,c] at ok

theorem run_side (prim : Primary) (valid : Valid g i j) (out : Outside3 p q t g i j)
    (total : ∑ a ∈ range 26, b a = 0)
    (hx : rowGood b (coef p x)) (hy : rowGood b (coef p y))
    (hz : z ∉ t → rowGood b (coef p z)) (hw : w ∉ t → rowGood b (coef p w))
    (ne : z ≠ w) (h : side p r x y z w = true) : Minor b (columns g i j) := by
  obtain ⟨ok,details⟩ := Bool.and_eq_true_iff.mp h
  rcases prim valid ok total hx hy with done | err
  · exact done
  have hs := decode valid (List.all_eq_true.mp details _ err)
  simp only [success,outside_edge out,Bool.not_true,Bool.false_or,Bool.or_eq_true] at hs
  rcases hs with (a | c) | d
  · exact rank_minor hx hy a
  · exact preferred_minor out hx hy hz hw ne c
  exact preferred_minor out hx hy hw hz ne.symm d

theorem chosen (p : Fin 5) (n k u : ℕ) : chooseAt (entry p n) k u ∈ keySet p n := by
  unfold chooseAt
  have h := Nat.mod_lt (k >>> (16 + 2*u)) (by decide : 0 < 4)
  generalize ((k >>> (16+2*u)) % 4) = j at h ⊢
  interval_cases j <;> simp [keySet]

theorem run (prim : Primary) {n : ℕ} (valid : Valid g i j)
    (out : Outside3 p (keySet p n) t g i j) (total : ∑ a ∈ range 26, b a = 0)
    (rows : ∀ x ∈ keySet p n, x ∉ t → rowGood b (coef p x)) (ok : check p n = true) :
    Minor b (columns g i j) := by
  let k := ticket p n
  let a := entry p n
  let x := chooseAt a k 0
  let y := chooseAt a k 1
  let z := chooseAt a k 2
  let w := chooseAt a k 3
  change (distinct x y z w && side p (firstSlot k) x y z w &&
    side p (lastSlot k) z w x y) = true at ok
  obtain ⟨both,second⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hd,fst⟩ := Bool.and_eq_true_iff.mp both
  unfold distinct at hd
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := of_decide_eq_true hd
  have hx := rows x (chosen p n k 0)
  have hy := rows y (chosen p n k 1)
  have hz := rows z (chosen p n k 2)
  have hw := rows w (chosen p n k 3)
  by_cases bad : x ∈ t ∨ y ∈ t
  · have clear : z ∉ t ∧ w ∉ t := by
      rcases bad with e | e
      · rw [(lost out e).1,mem_singleton,mem_singleton]
        exact ⟨xz.symm,xw.symm⟩
      rw [(lost out e).1,mem_singleton,mem_singleton]
      exact ⟨yz.symm,yw.symm⟩
    exact run_side prim valid out total (hz clear.1) (hw clear.2) hx hy xy second
  exact run_side prim valid out total (hx (not_or.mp bad).1) (hy (not_or.mp bad).2) hz hw zw fst

end F.PH5Support.Two.Rescue

namespace F.PH5Support.Two
open Finset

theorem Rescue.complete (p : Fin 5) : Rescue.Covers p 0 (keyCount p) := by
  fin_cases p
  · exact Rescue.checked0
  · exact Rescue.checked1
  · exact Rescue.checked2
  · exact Rescue.checked3
  · exact Rescue.checked4

/-- On each allowed four-row extension, after at most one erasure an
    intact pair or a surviving alternate gives a nonsingular minor. -/
theorem recover (prim : Primary) {p : Fin 5} {n : ℕ} {t : Finset ℕ} {g i j : ℕ} {b : ℕ → ℝ}
    (hn : n < keyCount p) (valid : Valid g i j) (out : Outside3 p (keySet p n) t g i j)
    (total : ∑ a ∈ range 26, b a = 0)
    (rows : ∀ x ∈ keySet p n, x ∉ t → rowGood b (coef p x)) : Minor b (columns g i j) := by
  exact Rescue.run prim valid out total rows (Rescue.complete p n (Nat.zero_le n) hn)

end F.PH5Support.Two
end
