import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Frames

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

open DSWBlock.Arr

def Fits (u v : ℕ) (A : Arr K[X]) (B : Arr K) :=
  Shape u v 0 0 A ∧ edge u v 0 0 A = B

variable {u v n : ℕ} {A B : Arr K[X]}

lemma shift_shape (h : Shape u v 0 0 A) (n : ℕ) : Shape (u+n) (v+n) n n A :=
  ⟨h.a.mono (by omega),h.b.mono (by omega),h.c.mono (by omega),h.d.mono (by omega)⟩

lemma unshift_shape (h : Shape (u+n) (v+n) n n A) : Shape u v 0 0 A :=
  ⟨h.a.mono (by omega),h.b.mono (by omega),h.c.mono (by omega),h.d.mono (by omega)⟩

lemma shift_edge (u v n : ℕ) (A : Arr K[X]) :
    edge (u+n) (v+n) n n A = edge u v 0 0 A := by
  apply Arr.ext <;> simp only [edge] <;> exact rim_shift _ (by omega)

lemma adj_shape (h : Shape u v 0 0 A) : Shape (u+v) (u+v) u v A.adj :=
  ⟨h.d.mono (by omega),h.b.neg.mono (by omega),h.c.neg.mono (by omega),h.a.mono (by omega)⟩

lemma adj_edge (u v : ℕ) (A : Arr K[X]) :
    edge (u+v) (u+v) u v A.adj = (edge u v 0 0 A).adj := by
  apply Arr.ext <;> simp only [edge, adj, rim_neg] <;> try exact rim_shift _ (by omega)
  all_goals exact congrArg Neg.neg (rim_shift _ (by omega))

lemma scalar_tight {b : K[X]} (hb : b.Monic) (hd : b.natDegree = n) :
    Tight n n 0 0 (Arr.scalar b) ∧ edge n n 0 0 (Arr.scalar b) = 1 := by
  have he : edge n n 0 0 (Arr.scalar b) = 1 := by
    apply Arr.ext <;> simp [edge, Arr.scalar, rim_eq (show b.natDegree+0=n by omega),
      hb.leadingCoeff]
  have hs : Slot n 0 b := .inr (by omega)
  exact ⟨⟨⟨hs,slot_zero _ _,slot_zero _ _,hs⟩, by rw [he,det_one]; exact one_ne_zero⟩,he⟩

lemma frame_iff (f : Frame K) (Y : Arr K[X]) :
    Fits (f.u+f.v) (f.u+f.v) (f.red.adj * Y) 1 ↔ Fits f.u f.v Y (face f.pos) := by
  let n := f.u+f.v
  have hm := f.monic
  have hd := f.degree
  rw [f.det_mat] at hm hd
  have he : edge f.u f.v 0 0 f.red = face f.pos := f.front
  constructor
  · rintro ⟨hs,ht⟩
    have hs' := shift_shape f.shape n
    have h := hs'.mul hs
    have ht' := edge_mul hs' hs
    rw [shift_edge, he, ht, mul_one] at ht'
    rw [← mul_assoc, mul_adj, scalar_comm] at h ht'
    obtain ⟨hsc,hse⟩ := scalar_tight hm hd
    have hY := h.reflect hsc
    rw [edge_mul hY hsc.toShape, hse, mul_one, shift_edge] at ht'
    exact ⟨unshift_shape hY,ht'⟩
  · rintro ⟨hs,ht⟩
    refine ⟨(adj_shape f.shape).mul hs, ?_⟩
    rw [edge_mul (adj_shape f.shape) hs, adj_edge, he, ht, adj_mul, face_det, scalar_one]

lemma low_diag {p : K[X]} (h : Slot u u p) (hr : rim u u p = 1) : p = 1 := by
  have he : rim u u (1:K[X]) = 1 := by simp [rim]
  have h1 : Slot u u (1:K[X]) := .inr (by simp)
  have hh := (h.sub h1).low (by rw [rim_sub,hr,he,sub_self])
  exact sub_eq_zero.mp (hh.resolve_right (by omega))

lemma upper_iff (hv : v ≤ u) :
    (Shape u v u v A ∧ edge u v u v A = 1) ↔
      ∃ t ∈ V K (u-v), A = upper t := by
  constructor
  · rintro ⟨h,he⟩
    rw [Arr.ext_iff] at he
    have hc : A.c = 0 := (h.c.low he.2.2.1).resolve_right (by omega)
    have hb := h.b.low he.2.1
    refine ⟨A.b, CuspWindow.mem_iff.mpr (hb.imp_right fun _ => by omega), ?_⟩
    exact Arr.ext (low_diag h.a he.1) rfl hc (low_diag h.d he.2.2.2)
  · rintro ⟨t,ht,rfl⟩
    have hb := CuspWindow.mem_iff.mp ht
    have he : rim u v t = 0 := by
      rcases hb with h|h
      · rw [h,rim_zero]
      · exact rim_lt (by omega)
    refine ⟨⟨.inr (by simp [upper]), hb.imp_right fun _ => by change t.natDegree+v ≤ u; omega,
      slot_zero _ _, .inr (by simp [upper])⟩, ?_⟩
    apply Arr.ext <;> simp only [edge, upper, he, rim_zero, one_a, one_b, one_c, one_d] <;> simp [rim]

lemma face_unique (i j : Address K) (hd : depth i = depth j)
    (h : 0 < depth i → (face i * (face j).adj).c = 0) : i = j := by
  rcases i with ⟨s,_|b⟩ <;> rcases j with ⟨t,_|c⟩ <;> simp only [depth] at hd h
  · rw [hd]
  · specialize h (by omega)
    simp [face,turn,adj] at h
  · specialize h (by omega)
    simp [face,turn,adj] at h
  · specialize h (by omega)
    simp only [face,adj,mul_c,neg_neg,mul_one,one_mul] at h
    rw [show s=t by omega, show b=c by linear_combination -h]

theorem frame_match (f g : Frame K) {H : Arr K[X]} (hh : H.det = 1)
    (hdet : f.mat.det = g.mat.det) :
    Fits f.u f.v (H*g.red) (face f.pos) ↔
      f.pos=g.pos ∧ ∃ t ∈ V K (depth f.pos), H = upper t := by
  constructor
  · rintro ⟨hs,he⟩
    have ht : Tight f.u f.v 0 0 (H*g.red) :=
      ⟨hs,by rw [he,face_det]; exact one_ne_zero⟩
    obtain ⟨hu,hv,hH⟩ := Tight.unique rfl hh g.tight ht g.ordered f.ordered
    have he' : edge g.u g.v g.u g.v H = face f.pos * (face g.pos).adj := by
      rw [hu,hv,edge_mul hH g.shape,g.front] at he
      rw [← he,mul_assoc,mul_adj,face_det,scalar_one,mul_one]
    have hd : depth f.pos = depth g.pos := by unfold Frame.u at hu; omega
    have hi : f.pos = g.pos := by
      refine face_unique _ _ hd fun hpos => ?_
      rw [← he']
      exact show rim g.v g.u H.c = 0 by
        unfold Frame.u
        rw [rim, ite_eq_right (by omega)]
    rw [hi, mul_adj, face_det, scalar_one] at he'
    have hh' := (upper_iff g.ordered).mp ⟨hH,he'⟩
    rw [Frame.u, Nat.add_sub_cancel_left, ← hd] at hh'
    exact ⟨hi,hh'⟩
  · rintro ⟨hi,h⟩
    have hd := congrArg Polynomial.natDegree hdet
    rw [f.degree,g.degree] at hd
    have hv : f.v = g.v := by unfold Frame.u at hd; rw [hi] at hd; omega
    have hu : f.u = g.u := by omega
    rw [hi, ← Nat.add_sub_cancel_left g.v (depth g.pos)] at h
    obtain ⟨hs,he⟩ := (upper_iff g.ordered).mpr h
    rw [hu,hv,hi]
    exact ⟨hs.mul g.shape, by rw [edge_mul hs g.shape, he, one_mul, g.front]⟩

end Shell
