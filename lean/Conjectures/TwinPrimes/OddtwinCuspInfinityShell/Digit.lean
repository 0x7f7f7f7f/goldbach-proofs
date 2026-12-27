import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Initial

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

open DSWBlock.Arr hiding map_mul map_one

def digit (x : K) : Arr K[X] := ⟨1,C x,0,X⟩

@[simp] lemma digit_det (x : K) : (digit x).det = X := by simp [digit,Arr.det]

lemma row_up {u : ℕ} {p r : K[X]} (hp : Slot u 0 p) (hr : Slot u 0 r) (x : K) :
    Slot (u+1) 0 p ∧ Slot (u+1) 0 (p*C x+r*X) ∧
    rim (u+1) 0 p = 0 ∧ rim (u+1) 0 (p*C x+r*X) = rim u 0 r := by
  have hX : Slot 1 0 (X:K[X]) := .inr (by simp)
  have hc : Slot 0 0 (C x) := .inr (by simp)
  have hq := hp.mul hc
  have hz {z : K[X]} (hs : Slot u 0 z) : rim (u+1) 0 z = 0 := by
    rcases hs with h|h
    · simp [h]
    · exact rim_lt (by omega)
  refine ⟨hp.mono (by omega), (hq.mono (by omega)).add (hr.times hX),
    hz hp, ?_⟩
  rw [rim_add,hz hq,zero_add,rim_times hr hX]
  simp [rim]

lemma row_level {u : ℕ} {p r : K[X]} (hp : Slot u 0 p) (hr : Slot u 0 r)
    (hz : rim u 0 r = 0) (x : K) :
    Slot u 0 (p*C x+r*X) ∧
    rim u 0 (p*C x+r*X) = rim u 0 p * x + rim u 0 (r*X) := by
  have hc : Slot 0 0 (C x) := .inr (by simp)
  have hq : Slot u 0 (r*X) := by
    rcases hr.low hz with h|h
    · simp [h]
    · have hn : (r*X).natDegree ≤ r.natDegree + (X:K[X]).natDegree := natDegree_mul_le
      rw [natDegree_X] at hn
      exact .inr (by omega)
  refine ⟨(hp.mul hc).add hq,?_⟩
  rw [rim_add,rim_mul hp hc,show rim 0 0 (C x) = x by simp [rim]]

lemma outgoing_digit (f : Frame K) {s : ℕ} (hi : f.pos = (s, none)) (x : K) :
    Fits (f.v+(s+1)) f.v (f.red * digit x) (turn * upper (x+rim f.v 0 (f.red.d*X))) := by
  have hs := f.shape
  have he := f.front
  rw [hi,depth] at hs he
  have hb : rim (f.v+s) 0 f.red.b = -1 := congrArg Arr.b he
  have hc : rim f.v 0 f.red.c = 1 := congrArg Arr.c he
  have hd : rim f.v 0 f.red.d = 0 := congrArg Arr.d he
  obtain ⟨h1,h2,e1,e2⟩ := row_up hs.a hs.b x
  obtain ⟨h4,e4⟩ := row_level hs.c hs.d hd x
  rw [← Nat.add_assoc]
  refine ⟨?_,?_⟩
  · constructor <;> simp only [digit,mul_a,mul_b,mul_c,mul_d,mul_zero,mul_one,add_zero]
    · exact h1
    · exact h2
    · exact hs.c
    · exact h4
  · apply Arr.ext <;> simp [edge,digit,turn,upper,e1,e2,hb,hc,e4]

lemma incoming_digit (f : Frame K) {s : ℕ} {u : K} (hi : f.pos = (s,some u)) (x : K) :
    Fits (f.v+1+s) (f.v+1) (f.red * digit x) (upper (x+rim f.u 0 (f.red.b*X))) := by
  have hs := f.shape
  have he := f.front
  change Shape f.u f.v 0 0 f.red at hs
  change edge f.u f.v 0 0 f.red = _ at he
  rw [hi] at he
  have ha : rim f.u 0 f.red.a = 1 := congrArg Arr.a he
  have hb : rim f.u 0 f.red.b = 0 := congrArg Arr.b he
  have hd : rim f.v 0 f.red.d = 1 := congrArg Arr.d he
  obtain ⟨h2,e2⟩ := row_level hs.a hs.b hb x
  obtain ⟨h3,h4,e3,e4⟩ := row_up hs.c hs.d x
  rw [show f.v+1+s=f.u by rw [Frame.u,hi,depth]; omega]
  refine ⟨?_,?_⟩
  · constructor <;> simp only [digit,mul_a,mul_b,mul_c,mul_d,mul_zero,mul_one,add_zero]
    · exact hs.a
    · exact h2
    · exact h3
    · exact h4
  · apply Arr.ext <;> simp [edge,digit,upper,e3,e4,ha,hd,e2]

lemma liftTop_one (s : ℕ) : liftTop s (1:Arr K) = 1 := by
  apply Arr.ext <;> simp [liftTop]

lemma liftTop_zero (A : Arr K) : liftTop 0 A = A.map C := by
  apply Arr.ext <;> simp [liftTop,Arr.map]

lemma liftTop_upper (s : ℕ) (x : K) : liftTop s (upper x) = upper (C x*X^s) := by
  apply Arr.ext <;> simp [liftTop,upper]

lemma liftTop_diag (s : ℕ) (u : Kˣ) :
    liftTop s (upper (u:K) * diagNeg u) =
      upper (kc u * X^s) * (diagNeg u).map C := by
  apply Arr.ext <;> simp [liftTop,upper,diagNeg,Arr.map,kc] <;> ring
  rw [← map_mul, mul_inv_cancel₀ u.ne_zero, map_one]

lemma face_out (s : ℕ) (u : Kˣ) :
    turn * upper (-(↑u⁻¹:K)) = upper (u:K) * diagNeg u * face (s,some (u:K)) := by
  apply Arr.ext <;> simp [face,upper,diagNeg,turn] <;> ring

def nextIn (K : Type) [Field K] : ℕ → Address K
  | 0 => (0,none)
  | n+1 => (n,some 0)

lemma nextIn_depth (s : ℕ) : depth (nextIn K s) = s := by cases s <;> rfl

end Shell
