import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Spectral

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

open DSWBlock.Arr

def face : Address K → Arr K
  | (_, none) => turn
  | (_, some h) => ⟨1,0,-h,1⟩

@[simp] lemma face_det (i : Address K) : (face i).det = 1 := by
  rcases i with ⟨n,_ | u⟩
  · exact det_turn
  · simp [face, Arr.det]

/-- A polynomial matrix modulo right multiplication by the first congruence
subgroup at infinity. The representative is kept for computing the count. -/
structure Frame (K : Type) [Field K] where
  pos : Address K
  v : ℕ
  gamma : Arr K[X]
  red : Arr K[X]
  unimod : gamma.det = 1
  shape : Shape (v + depth pos) v 0 0 red
  front : edge (v + depth pos) v 0 0 red = face pos

namespace Frame
variable (f : Frame K)

abbrev u := f.v + depth f.pos
def mat := f.gamma * f.red
@[simp] lemma det_mat : f.mat.det = f.red.det := by simp [mat, f.unimod]
lemma ordered : f.v ≤ f.u := Nat.le_add_right _ _
lemma tight : Tight f.u f.v 0 0 f.red :=
  ⟨f.shape, by rw [f.front, face_det]; exact one_ne_zero⟩
lemma degree : f.mat.det.natDegree = f.u + f.v := by
  simpa only [Nat.zero_add, Nat.add_zero, f.det_mat] using
    (show f.mat.det.natDegree + (0+0) = f.u+f.v by rw [f.det_mat]; exact f.tight.deg.2)
lemma monic : f.mat.det.Monic := by
  have h := edge_det f.shape
  rw [f.front, face_det, rim_eq f.tight.deg.2] at h
  rw [f.det_mat]
  exact h.symm
lemma depth_le : depth f.pos ≤ f.mat.det.natDegree := by
  rw [f.degree, u]
  omega
end Frame

def liftTop (s : ℕ) (H : Arr K) : Arr K[X] :=
  ⟨C H.a,C H.b * X^s,C H.c,C H.d⟩

lemma liftTop_prop (v s : ℕ) {H : Arr K} (h : s = 0 ∨ H.c = 0) (hd : H.det = 1) :
    (liftTop s H).det = 1 ∧ Shape (v+s) v (v+s) v (liftTop s H) ∧
      edge (v+s) v (v+s) v (liftTop s H) = H := by
  have hb := slot_monomial (Nat.le_add_right v s) H.b
  rw [Nat.add_sub_cancel_left] at hb
  have hc : Slot v (v+s) (C H.c) ∧ rim v (v+s) (C H.c) = H.c := by
    rcases h with h|h
    · simp [h, Slot, rim]
    · simp [h]
  refine ⟨?_, ⟨.inr (by simp [liftTop]), hb.1, hc.1, .inr (by simp [liftTop])⟩, ?_⟩
  · have e := congrArg (C : K →+* K[X]) hd
    rcases h with h|h <;> simpa [liftTop, Arr.det, h] using e
  · exact Arr.ext (by simp [edge, liftTop, rim]) hb.2 hc.2 (by simp [edge, liftTop, rim])

lemma make_frame (i : Address K) (v : ℕ) {G B : Arr K[X]} {H : Arr K}
    (hG : G.det = 1) (hB : Shape (v+depth i) v 0 0 B)
    (hh : depth i = 0 ∨ H.c = 0) (hd : H.det = 1)
    (he : edge (v+depth i) v 0 0 B = H * face i) :
    ∃ f : Frame K, f.mat = G*B ∧ f.pos = i ∧ f.gamma = G*liftTop (depth i) H := by
  let J := liftTop (depth i) H
  obtain ⟨hj,hs,ht⟩ := liftTop_prop v (depth i) hh hd
  have hj' : J.det = 1 := hj
  have hja : Shape (v+depth i) v (v+depth i) v J.adj :=
    (mem_autos.mp (adj_auto (mem_autos.mpr ⟨hj',hs⟩))).2
  have hjb : J.adj * J = 1 := by rw [adj_mul, hj', scalar_one]
  have he' : edge (v+depth i) v 0 0 (J.adj * B) = face i := by
    rw [edge_mul hja hB, he, ← mul_assoc, ← ht, ← edge_mul hja hs]
    rw [show J.adj * liftTop (depth i) H = 1 from hjb]
    have h1 : edge (v+depth i) v (v+depth i) v (1 : Arr K[X]) = 1 := by
      apply Arr.ext <;> simp [edge, rim]
    rw [h1, one_mul]
  let f : Frame K := ⟨i,v,G*J,J.adj*B,by simp [hG, hj'],hja.mul hB,he'⟩
  refine ⟨f, ?_, rfl, rfl⟩
  change G*J*(J.adj*B) = _
  rw [mul_assoc, ← mul_assoc J, mul_adj, hj', scalar_one, one_mul]

lemma find_face (s : ℕ) (M : Arr K) :
    ∃ i : Address K, depth i = s ∧ (depth i = 0 ∨ (M*(face i).adj).c = 0) := by
  cases s with
  | zero => exact ⟨(0,none),rfl,Or.inl rfl⟩
  | succ s =>
    by_cases h : M.d = 0
    · exact ⟨(s+1,none),rfl,Or.inr (by simp [face, turn, adj, h])⟩
    · refine ⟨(s,some (-M.c/M.d)),rfl,Or.inr ?_⟩
      simp [face, adj]
      field_simp
      ring

theorem frame_exists {A : Arr K[X]} (ha : A.det.Monic) : ∃ f : Frame K, f.mat = A := by
  obtain ⟨u,v,hv,B,hb,hT,G,hG,he⟩ := DSWBlock.reduce ha.ne_zero 0 0
  let M := edge u v 0 0 B
  have hm : M.det = 1 := by
    rw [show M = edge u v 0 0 B from rfl, edge_det hT.toShape, rim_eq hT.deg.2, hb]
    exact ha
  obtain ⟨i,hi,hh⟩ := find_face (u-v) M
  have hu : v+depth i = u := by omega
  have hd : (M*(face i).adj).det = 1 := by simp [hm]
  have hs : Shape (v+depth i) v 0 0 B := by rw [hu]; exact hT.toShape
  obtain ⟨f,hf,_⟩ := make_frame i v hG hs hh hd (by
    rw [hu,mul_assoc, adj_mul, face_det, scalar_one, mul_one])
  exact ⟨f,hf.trans he⟩

end Shell
