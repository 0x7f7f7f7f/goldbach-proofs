import Mathlib

namespace SpinLift
open Finset
abbrev V := Finset (Fin 5)
def lower (A : V) (i : Fin 5) :=
  if i.val = 0 then A.erase i else insert (i - 1) (A.erase i)
def count (B A : V) := (A.filter fun i => (i.val = 0 ∨ i-1 ∉ A) ∧ lower A i = B).card
def pred (B : V) := univ.filter (fun A : V => count B A = 1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cap : ∀ B A : V, count B A ≤ 1 := by decide +kernel
def op (S : V → ZMod 2) (B : V) :=
  ∑ A : V, ∑ i ∈ A, if (i.val = 0 ∨ i-1 ∉ A) ∧ lower A i = B then S A else 0
theorem row (S : V → ZMod 2) (B : V) : op S B = ∑ A ∈ pred B, S A := by
  unfold pred op
  rw [sum_filter]
  apply sum_congr rfl
  intro A _
  rw [←sum_filter,sum_const]
  change count B A • S A = _
  rcases (show count B A = 0 ∨ count B A = 1 by have := cap B A;omega) with a|a <;> simp [a]
end SpinLift

namespace SpinLift
open Finset
noncomputable section
set_option maxRecDepth 16384 in
theorem enum : ∀ t : V, t = ∅ ∨ t = {0} ∨ t = {1} ∨ t = {0,1} ∨ t = {2} ∨ t = {0,2} ∨ t = {1,2} ∨ t = {0,1,2} ∨ t = {3} ∨ t = {0,3} ∨ t = {1,3} ∨ t = {0,1,3} ∨ t = {2,3} ∨ t = {0,2,3} ∨ t = {1,2,3} ∨ t = {0,1,2,3} ∨ t = {4} ∨ t = {0,4} ∨ t = {1,4} ∨ t = {0,1,4} ∨ t = {2,4} ∨ t = {0,2,4} ∨ t = {1,2,4} ∨ t = {0,1,2,4} ∨ t = {3,4} ∨ t = {0,3,4} ∨ t = {1,3,4} ∨ t = {0,1,3,4} ∨ t = {2,3,4} ∨ t = {0,2,3,4} ∨ t = {1,2,3,4} ∨ t = {0,1,2,3,4} := by decide +kernel
def proj (S : V → ZMod 2) (a : Finset (Fin 5)) := if a = ∅ then S ∅
        else if a ∈ ({ {2}, {0,1} } : Finset (Finset (Fin 5))) then S {2}
        else if a ∈ ({ {4}, {0,3}, {1,2} } : Finset (Finset (Fin 5))) then S {4}
        else if a ∈ ({ {2,4}, {0,1,4}, {0,2,3} } : Finset (Finset (Fin 5))) then S {2,4}
        else 0
variable (S : V → ZMod 2)
set_option maxRecDepth 16384 in
theorem r0 : op S ∅ = S {0} := by
  rw [row,show pred ∅ = {{0}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r1 : op S {0} = S {1} := by
  rw [row,show pred {0} = {{1}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r2 : op S {1} = S {0,1} + S {2} := by
  rw [row,show pred {1} = {{0,1},{2}} by decide +kernel]
  rw [sum_insert (by decide : {0,1} ∉ ({{2}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r3 : op S {0,1} = S {0,2} := by
  rw [row,show pred {0,1} = {{0,2}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r4 : op S {2} = S {0,2} + S {3} := by
  rw [row,show pred {2} = {{0,2},{3}} by decide +kernel]
  rw [sum_insert (by decide : {0,2} ∉ ({{3}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r5 : op S {0,2} = S {1,2} + S {0,3} := by
  rw [row,show pred {0,2} = {{1,2},{0,3}} by decide +kernel]
  rw [sum_insert (by decide : {1,2} ∉ ({{0,3}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r6 : op S {1,2} = S {0,1,2} + S {1,3} := by
  rw [row,show pred {1,2} = {{0,1,2},{1,3}} by decide +kernel]
  rw [sum_insert (by decide : {0,1,2} ∉ ({{1,3}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r7 : op S {0,1,2} = S {0,1,3} := by
  rw [row,show pred {0,1,2} = {{0,1,3}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r8 : op S {3} = S {0,3} + S {4} := by
  rw [row,show pred {3} = {{0,3},{4}} by decide +kernel]
  rw [sum_insert (by decide : {0,3} ∉ ({{4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r9 : op S {0,3} = S {1,3} + S {0,4} := by
  rw [row,show pred {0,3} = {{1,3},{0,4}} by decide +kernel]
  rw [sum_insert (by decide : {1,3} ∉ ({{0,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r10 : op S {1,3} = S {0,1,3} + S {2,3} + S {1,4} := by
  rw [row,show pred {1,3} = {{0,1,3},{2,3},{1,4}} by decide +kernel]
  rw [sum_insert (by decide : {0,1,3} ∉ ({{2,3},{1,4}} : Finset V)), sum_insert (by decide : {2,3} ∉ ({{1,4}} : Finset V)), sum_singleton, ←add_assoc]
set_option maxRecDepth 16384 in
theorem r11 : op S {0,1,3} = S {0,2,3} + S {0,1,4} := by
  rw [row,show pred {0,1,3} = {{0,2,3},{0,1,4}} by decide +kernel]
  rw [sum_insert (by decide : {0,2,3} ∉ ({{0,1,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r12 : op S {2,3} = S {0,2,3} + S {2,4} := by
  rw [row,show pred {2,3} = {{0,2,3},{2,4}} by decide +kernel]
  rw [sum_insert (by decide : {0,2,3} ∉ ({{2,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r13 : op S {0,2,3} = S {1,2,3} + S {0,2,4} := by
  rw [row,show pred {0,2,3} = {{1,2,3},{0,2,4}} by decide +kernel]
  rw [sum_insert (by decide : {1,2,3} ∉ ({{0,2,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r14 : op S {1,2,3} = S {0,1,2,3} + S {1,2,4} := by
  rw [row,show pred {1,2,3} = {{0,1,2,3},{1,2,4}} by decide +kernel]
  rw [sum_insert (by decide : {0,1,2,3} ∉ ({{1,2,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r15 : op S {0,1,2,3} = S {0,1,2,4} := by
  rw [row,show pred {0,1,2,3} = {{0,1,2,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r16 : op S {4} = S {0,4} := by
  rw [row,show pred {4} = {{0,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r17 : op S {0,4} = S {1,4} := by
  rw [row,show pred {0,4} = {{1,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r18 : op S {1,4} = S {0,1,4} + S {2,4} := by
  rw [row,show pred {1,4} = {{0,1,4},{2,4}} by decide +kernel]
  rw [sum_insert (by decide : {0,1,4} ∉ ({{2,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r19 : op S {0,1,4} = S {0,2,4} := by
  rw [row,show pred {0,1,4} = {{0,2,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r20 : op S {2,4} = S {0,2,4} + S {3,4} := by
  rw [row,show pred {2,4} = {{0,2,4},{3,4}} by decide +kernel]
  rw [sum_insert (by decide : {0,2,4} ∉ ({{3,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r21 : op S {0,2,4} = S {1,2,4} + S {0,3,4} := by
  rw [row,show pred {0,2,4} = {{1,2,4},{0,3,4}} by decide +kernel]
  rw [sum_insert (by decide : {1,2,4} ∉ ({{0,3,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r22 : op S {1,2,4} = S {0,1,2,4} + S {1,3,4} := by
  rw [row,show pred {1,2,4} = {{0,1,2,4},{1,3,4}} by decide +kernel]
  rw [sum_insert (by decide : {0,1,2,4} ∉ ({{1,3,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r23 : op S {0,1,2,4} = S {0,1,3,4} := by
  rw [row,show pred {0,1,2,4} = {{0,1,3,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r24 : op S {3,4} = S {0,3,4} := by
  rw [row,show pred {3,4} = {{0,3,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r25 : op S {0,3,4} = S {1,3,4} := by
  rw [row,show pred {0,3,4} = {{1,3,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r26 : op S {1,3,4} = S {0,1,3,4} + S {2,3,4} := by
  rw [row,show pred {1,3,4} = {{0,1,3,4},{2,3,4}} by decide +kernel]
  rw [sum_insert (by decide : {0,1,3,4} ∉ ({{2,3,4}} : Finset V)), sum_singleton]
set_option maxRecDepth 16384 in
theorem r27 : op S {0,1,3,4} = S {0,2,3,4} := by
  rw [row,show pred {0,1,3,4} = {{0,2,3,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r28 : op S {2,3,4} = S {0,2,3,4} := by
  rw [row,show pred {2,3,4} = {{0,2,3,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r29 : op S {0,2,3,4} = S {1,2,3,4} := by
  rw [row,show pred {0,2,3,4} = {{1,2,3,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r30 : op S {1,2,3,4} = S {0,1,2,3,4} := by
  rw [row,show pred {1,2,3,4} = {{0,1,2,3,4}} by decide +kernel]
  rw [sum_singleton]
set_option maxRecDepth 16384 in
theorem r31 : op S {0,1,2,3,4} = 0 := by
  rw [row,show pred {0,1,2,3,4} = ∅ by decide +kernel]
  rw [sum_empty]
theorem e0 : proj S ∅ = S ∅ := by
  unfold proj
  rw [ite_eq_left (by decide)]
theorem e1 : proj S {0} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e2 : proj S {1} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e3 : proj S {0,1} = S {2} := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
theorem e4 : proj S {2} = S {2} := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
theorem e5 : proj S {0,2} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e6 : proj S {1,2} = S {4} := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
theorem e7 : proj S {0,1,2} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e8 : proj S {3} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e9 : proj S {0,3} = S {4} := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
theorem e10 : proj S {1,3} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e11 : proj S {0,1,3} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e12 : proj S {2,3} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e13 : proj S {0,2,3} = S {2,4} := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
theorem e14 : proj S {1,2,3} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e15 : proj S {0,1,2,3} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e16 : proj S {4} = S {4} := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
theorem e17 : proj S {0,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e18 : proj S {1,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e19 : proj S {0,1,4} = S {2,4} := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
theorem e20 : proj S {2,4} = S {2,4} := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_left (by decide)]
theorem e21 : proj S {0,2,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e22 : proj S {1,2,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e23 : proj S {0,1,2,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e24 : proj S {3,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e25 : proj S {0,3,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e26 : proj S {1,3,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e27 : proj S {0,1,3,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e28 : proj S {2,3,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e29 : proj S {0,2,3,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e30 : proj S {1,2,3,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
theorem e31 : proj S {0,1,2,3,4} = 0 := by
  unfold proj
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
end
end SpinLift

open Finset
namespace SpinLift
set_option maxHeartbeats 3000000 in
theorem solve (S : V → ZMod 2) : (∀ B, op S B = 0) ↔ S = proj S := by
  constructor
  · intro H
    have h1 : S {0} = 0 := by
      have m := H ∅
      rw [r0] at m
      simpa using m
    have h2 : S {1} = 0 := by
      have m := H {0}
      rw [r1] at m
      simpa using m
    have h3 : S {0,1} = S {2} := by
      have m := H {1}
      rw [r2] at m
      simp only [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at m
      exact m
    have h5 : S {0,2} = 0 := by
      have m := H {0,1}
      rw [r3] at m
      simpa using m
    have h8 : S {3} = 0 := by
      have m := H {2}
      rw [r4,h5] at m
      simpa using m
    have h11 : S {0,1,3} = 0 := by
      have m := H {0,1,2}
      rw [r7] at m
      simpa using m
    have h9 : S {0,3} = S {4} := by
      have m := H {3}
      rw [r8] at m
      simp only [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at m
      exact m
    have h6 : S {1,2} = S {4} := by
      have m := H {0,2}
      rw [r5,h9] at m
      simp only [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at m
      exact m
    have h13 : S {0,2,3} = S {2,4} := by
      have m := H {2,3}
      rw [r12] at m
      simp only [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at m
      exact m
    have h19 : S {0,1,4} = S {2,4} := by
      have m := H {0,1,3}
      rw [r11,h13] at m
      simp only [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at m
      exact m.symm
    have h23 : S {0,1,2,4} = 0 := by
      have m := H {0,1,2,3}
      rw [r15] at m
      simpa using m
    have h17 : S {0,4} = 0 := by
      have m := H {4}
      rw [r16] at m
      simpa using m
    have h10 : S {1,3} = 0 := by
      have m := H {0,3}
      rw [r9,h17] at m
      simpa using m
    have h7 : S {0,1,2} = 0 := by
      have m := H {1,2}
      rw [r6,h10] at m
      simpa using m
    have h18 : S {1,4} = 0 := by
      have m := H {0,4}
      rw [r17] at m
      simpa using m
    have h12 : S {2,3} = 0 := by
      have m := H {1,3}
      rw [r10,h11,h18] at m
      simpa using m
    have h21 : S {0,2,4} = 0 := by
      have m := H {0,1,4}
      rw [r19] at m
      simpa using m
    have h14 : S {1,2,3} = 0 := by
      have m := H {0,2,3}
      rw [r13,h21] at m
      simpa using m
    have h24 : S {3,4} = 0 := by
      have m := H {2,4}
      rw [r20,h21] at m
      simpa using m
    have h26 : S {1,3,4} = 0 := by
      have m := H {1,2,4}
      rw [r22,h23] at m
      simpa using m
    have h27 : S {0,1,3,4} = 0 := by
      have m := H {0,1,2,4}
      rw [r23] at m
      simpa using m
    have h25 : S {0,3,4} = 0 := by
      have m := H {3,4}
      rw [r24] at m
      simpa using m
    have h22 : S {1,2,4} = 0 := by
      have m := H {0,2,4}
      rw [r21,h25] at m
      simpa using m
    have h15 : S {0,1,2,3} = 0 := by
      have m := H {1,2,3}
      rw [r14,h22] at m
      simpa using m
    have h28 : S {2,3,4} = 0 := by
      have m := H {1,3,4}
      rw [r26,h27] at m
      simpa using m
    have h29 : S {0,2,3,4} = 0 := by
      have m := H {0,1,3,4}
      rw [r27] at m
      simpa using m
    have h30 : S {1,2,3,4} = 0 := by
      have m := H {0,2,3,4}
      rw [r29] at m
      simpa using m
    have h31 : S {0,1,2,3,4} = 0 := by
      have m := H {1,2,3,4}
      rw [r30] at m
      simpa using m
    funext t
    rcases enum t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [e0]
    · rw [e1,h1]
    · rw [e2,h2]
    · rw [e3,h3]
    · rw [e4]
    · rw [e5,h5]
    · rw [e6,h6]
    · rw [e7,h7]
    · rw [e8,h8]
    · rw [e9,h9]
    · rw [e10,h10]
    · rw [e11,h11]
    · rw [e12,h12]
    · rw [e13,h13]
    · rw [e14,h14]
    · rw [e15,h15]
    · rw [e16]
    · rw [e17,h17]
    · rw [e18,h18]
    · rw [e19,h19]
    · rw [e20]
    · rw [e21,h21]
    · rw [e22,h22]
    · rw [e23,h23]
    · rw [e24,h24]
    · rw [e25,h25]
    · rw [e26,h26]
    · rw [e27,h27]
    · rw [e28,h28]
    · rw [e29,h29]
    · rw [e30,h30]
    · rw [e31,h31]
  intro equal t
  rw [equal]
  rcases enum t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [r0,e1]
  · rw [r1,e2]
  · rw [r2,e3,e4];simp [CharTwo.add_self_eq_zero]
  · rw [r3,e5]
  · rw [r4,e5,e8];simp [CharTwo.add_self_eq_zero]
  · rw [r5,e6,e9];simp [CharTwo.add_self_eq_zero]
  · rw [r6,e7,e10];simp [CharTwo.add_self_eq_zero]
  · rw [r7,e11]
  · rw [r8,e9,e16];simp [CharTwo.add_self_eq_zero]
  · rw [r9,e10,e17];simp [CharTwo.add_self_eq_zero]
  · rw [r10,e11,e12,e18];simp [CharTwo.add_self_eq_zero]
  · rw [r11,e13,e19];simp [CharTwo.add_self_eq_zero]
  · rw [r12,e13,e20];simp [CharTwo.add_self_eq_zero]
  · rw [r13,e14,e21];simp [CharTwo.add_self_eq_zero]
  · rw [r14,e15,e22];simp [CharTwo.add_self_eq_zero]
  · rw [r15,e23]
  · rw [r16,e17]
  · rw [r17,e18]
  · rw [r18,e19,e20];simp [CharTwo.add_self_eq_zero]
  · rw [r19,e21]
  · rw [r20,e21,e24];simp [CharTwo.add_self_eq_zero]
  · rw [r21,e22,e25];simp [CharTwo.add_self_eq_zero]
  · rw [r22,e23,e26];simp [CharTwo.add_self_eq_zero]
  · rw [r23,e27]
  · rw [r24,e25]
  · rw [r25,e26]
  · rw [r26,e27,e28];simp [CharTwo.add_self_eq_zero]
  · rw [r27,e29]
  · rw [r28,e29]
  · rw [r29,e30]
  · rw [r30,e31]
  · rw [r31]
end SpinLift

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusHalfSpinLowering : (by
  classical
  exact
    ∀ (S : Finset (Fin 5) → ZMod 2),
      let lower := fun (A : Finset (Fin 5)) (i : Fin 5) =>
        if i.val = 0 then A.erase i else insert (i - 1) (A.erase i)
      let T := fun B : Finset (Fin 5) =>
        ∑ A : Finset (Fin 5), ∑ i ∈ A,
          if (i.val = 0 ∨ i - 1 ∉ A) ∧ lower A i = B then S A else 0
      let X := fun (a : Finset (Fin 5)) => if a = ∅ then S ∅
        else if a ∈ ({ {2}, {0,1} } : Finset (Finset (Fin 5))) then S {2}
        else if a ∈ ({ {4}, {0,3}, {1,2} } : Finset (Finset (Fin 5))) then S {4}
        else if a ∈ ({ {2,4}, {0,1,4}, {0,2,3} } : Finset (Finset (Fin 5))) then S {2,4}
        else 0
      ((∀ B, T B = 0) ↔ S = X)) := by
  classical
  intro S lower T X
  exact SpinLift.solve S
