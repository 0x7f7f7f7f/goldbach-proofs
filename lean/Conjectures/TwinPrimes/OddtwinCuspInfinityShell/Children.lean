import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Digit

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

open DSWBlock.Arr

def offsetO (f : Frame K) := rim f.v 0 (f.red.d*X)
def offsetI (f : Frame K) := rim f.u 0 (f.red.b*X)

lemma straight (f : Frame K) {s : ℕ} (hi : f.pos = (s,none)) {x : K} (hx : x+offsetO f=0) :
    ∃ g : Frame K, g.mat = f.mat * digit x ∧ g.pos = (s+1,none) ∧ g.gamma = f.gamma := by
  obtain ⟨hs,he⟩ := outgoing_digit f hi x
  rw [show x+rim f.v 0 (f.red.d*X) = 0 from hx,upper_zero,mul_one] at he
  obtain ⟨g,hm,hp,hg⟩ := make_frame (s+1,none) f.v f.unimod hs
    (H := 1) (Or.inr rfl) det_one (by rw [one_mul]; exact he)
  rw [liftTop_one,mul_one] at hg
  exact ⟨g,by rw [hm,Frame.mat,mul_assoc],hp,hg⟩

lemma turning (f : Frame K) {s : ℕ} (hi : f.pos = (s,none)) (u : Kˣ)
    {x : K} (hx : x+offsetO f = -(↑u⁻¹:K)) :
    ∃ g : Frame K, g.mat = f.mat * digit x ∧ g.pos = (s,some (u:K)) ∧
      g.gamma = f.gamma * upper (kc u*X^(s+1)) * (diagNeg u).map C := by
  obtain ⟨hs,he⟩ := outgoing_digit f hi x
  change _ = turn * upper (x+offsetO f) at he
  rw [hx,face_out s] at he
  have hd : (upper (u:K) * diagNeg u).det = 1 := by
    rw [det_mul,det_upper,one_mul]; simp [Arr.det,diagNeg]
  obtain ⟨g,hm,hp,hg⟩ := make_frame (s,some (u:K)) f.v f.unimod hs
    (Or.inr (by simp [upper,diagNeg])) hd he
  rw [depth,liftTop_diag,← mul_assoc] at hg
  exact ⟨g,by rw [hm,Frame.mat,mul_assoc],hp,hg⟩

def bottom (K : Type) [Field K] : ℕ → Arr K[X]
  | 0 => turn.adj
  | _+1 => 1

lemma returning (f : Frame K) {s : ℕ} {u : K} (hi : f.pos = (s,some u)) (x y : K)
    (hx : x+offsetI f = y) :
    ∃ g : Frame K, g.mat = f.mat * digit x ∧ g.pos = nextIn K s ∧
      g.gamma = f.gamma * upper (C y * X^s) * bottom K s := by
  obtain ⟨hs,he⟩ := incoming_digit f hi x
  change _ = upper (x+offsetI f) at he
  rw [hx] at he
  cases s with
  | zero =>
    have hd : (upper y * turn.adj).det = 1 := by simp
    obtain ⟨g,hm,hp,hg⟩ := make_frame (0,none) (f.v+1) f.unimod hs (Or.inl rfl) hd (by
      rw [face,mul_assoc,adj_mul,det_turn,scalar_one,mul_one]; exact he)
    refine ⟨g,by rw [hm,Frame.mat,mul_assoc],hp,?_⟩
    rw [hg,depth,liftTop_zero,Arr.map_mul,bottom,pow_zero,mul_one,← mul_assoc]
    have hup : (upper y).map C = upper (C y) := by apply Arr.ext <;> simp [Arr.map,upper]
    have ht : (turn.adj : Arr K).map C = turn.adj := by
      apply Arr.ext <;> simp [Arr.map,turn,adj]
    rw [hup,ht]
  | succ n =>
    obtain ⟨g,hm,hp,hg⟩ := make_frame (n,some (0:K)) (f.v+1) f.unimod hs
      (Or.inr rfl) (det_upper y) (by
        rw [show face (n,some (0:K)) = 1 by apply Arr.ext <;> simp [face],mul_one]
        exact he)
    refine ⟨g,by rw [hm,Frame.mat,mul_assoc],hp,?_⟩
    rw [hg,depth,liftTop_upper,bottom,mul_one]

end Shell
