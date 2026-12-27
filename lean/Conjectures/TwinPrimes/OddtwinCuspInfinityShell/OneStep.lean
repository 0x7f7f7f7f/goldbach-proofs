import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Channels

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

open DSWBlock.Arr

lemma sum_up (s : ℕ) (G : Arr K[X]) :
    (∑ y : K, block π s (G * upper (C y * X^s))) =
      (rootQ K:ℂ) • block π (s+1) G := by
  let F := flag π G
  have he :
      (∑ y : K, block π s (G * upper (C y * X^s))) =
      (rootQ K:ℂ)^s • ∑ a : K, T (π (C a * X^s)) (P π s F) := by
    rw [← Equiv.sum_comp (Equiv.neg K) (fun y : K => block π s (G * upper (C y * X^s))), smul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Equiv.neg_apply, block, flag_upper,map_neg,neg_mul,neg_neg, TP, F]
  rw [he,← P_succ,block,smul_smul,smul_smul]
  have hq : (Fintype.card K:ℂ) = (q K:ℂ) := by simp [q]
  rw [hq,← rootQ_sq, pow_succ (rootQ K:ℂ) s]
  exact congrArg (fun c : ℂ => c • P π (s+1) F) (by ring)

lemma block_bottom (s : ℕ) (G : Arr K[X]) :
    block π s (G * bottom K s) = arrive s (block π s G) := by
  cases s with
  | zero =>
    have ht : (turn.adj : Arr K[X]).map π = turn.adj := by
      apply Arr.ext <;> simp [Arr.map,turn,adj]
    simp only [block,bottom,arrive,flag,Arr.map_mul,ht,ray_turn,P_zero,pow_zero,one_smul]
  | succ s => simp [bottom,arrive]

lemma digit_in (f : Frame K) {s : ℕ} {u : K} (hi : f.pos = (s,some u)) :
    ∃ g : K → Frame K, (∀ x, (g x).mat = f.mat * digit x) ∧
      (∑ x, atom π (g x)) = (rootQ K:ℂ) • advance π (atom π f) := by
  let e : K ≃ K := Equiv.subRight (offsetI f)
  have h (y : K) : e y + offsetI f = y := sub_add_cancel _ _
  choose g hg hp hh using fun y => returning f hi (e y) y (h y)
  refine ⟨fun x => g (e.symm x),fun x => by rw [hg,e.apply_symm_apply],?_⟩
  rw [e.symm.sum_comp (fun x => atom π (g x))]
  simp only [atom_pin,hp,hh,nextIn_depth,block_bottom]
  rw [← map_sum,← map_sum,sum_up,map_smul,map_smul,hi,depth,advance_in_pin]

def reverseDigit (a : K) : K ≃ K where
  toFun x := -x⁻¹-a
  invFun x := -(x+a)⁻¹
  left_inv x := by simp
  right_inv x := by simp

lemma digit_out (f : Frame K) {s : ℕ} (hi : f.pos = (s,none)) :
    ∃ g : K → Frame K, (∀ x, (g x).mat = f.mat * digit x) ∧
      (∑ x, atom π (g x)) = (rootQ K:ℂ) • advance π (atom π f) := by
  let e := reverseDigit (offsetO f)
  obtain ⟨g0,h0,hp0,hh0⟩ := straight f hi (x := e 0) (by simp [e,reverseDigit])
  choose g hg hp hh using fun u : Kˣ =>
    turning f hi u (x := e u) (by simp [e, reverseDigit])
  let G := fun x : K => if h : x = 0 then g0 else g (Units.mk0 x h)
  have hz : G 0 = g0 := by simp [G]
  have hu (u : Kˣ) : G u = g u := by simp [G]
  have hm (x : K) : (G x).mat = f.mat * digit (e x) := by
    by_cases h : x = 0
    · rw [h,hz,h0]
    · exact (congrArg Frame.mat (hu (Units.mk0 x h))).trans (hg _)
  refine ⟨fun x => G (e.symm x),fun x => by rw [hm,e.apply_symm_apply],?_⟩
  rw [e.symm.sum_comp (fun x => atom π (G x)),sum_units_zero]
  simp only [hz,hu,atom_pin,hp0,hh0,hp,hh,hi,depth,turn_block]
  rw [out_block,advance_out_pin,smul_add,smul_sum,map_smul]
  simp only [map_smul]

theorem digit_step (f : Frame K) :
    ∃ g : K → Frame K, (∀ x, (g x).mat = f.mat * digit x) ∧
      (∑ x, atom π (g x)) = (rootQ K:ℂ) • advance π (atom π f) := by
  rcases hi : f.pos with ⟨s,_|u⟩
  · exact digit_out π f hi
  · exact digit_in π f hi

end Shell
