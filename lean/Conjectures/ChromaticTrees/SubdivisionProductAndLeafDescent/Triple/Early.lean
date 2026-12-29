import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Triple.Window

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Triple
open Polynomial RTree

/-- Keep only linear and quadratic differences. 'packed' places the
closed contribution of a leaf alongside the open one. -/
def far (e a c d : R[X]) : R[X] :=
  packed e * packed e * c + e * packed e * packed (a+d) +
    packed e * (c * packed (a+d)) + (e+c) * (packed a * packed d)

def near (e a c d : R[X]) : R[X] := e * ((a+d)+(c+c)) + c * (a+d)

theorem far_eq (A M D B : RTree) :
    far B.L (A.L-B.L) (M.L-B.L) (D.L-B.L) = main A M D B := by
  rw [far,packed_add,packed_sub,packed_sub,packed_L,packed_L,packed_L,
    main,branch,branch]
  ring

theorem near_eq (A M D B : RTree) :
    near B.L (A.L-B.L) (M.L-B.L) (D.L-B.L) = side A M D B := by
  unfold near side opened
  ring

structure Trial (b : ℕ) (e a c d : R[X]) : Prop where
  base : part e 0 = X^b
  za : a.coeff 0 = 0
  zc : c.coeff 0 = 0
  zd : d.coeff 0 = 0
  far_bound : (far e a c d).natDegree ≤ b
  near_bound : (near e a c d).natDegree ≤ b
  mark : closeP (c+(a+d)) + (near e a c d).coeff b = 0

variable {A M D B : RTree} {b h k : ℕ} {e a c d f : R[X]}

theorem trial_data (ha : A.order = B.order) (hm : M.order = B.order)
    (hd : D.order = B.order)
    (he : (graftR (graftR M A) D).U = (graftR (graftR B B) B).U) :
    Trial B.order B.L (A.L-B.L) (M.L-B.L) (D.L-B.L) := by
  have hf := main_closed he
  have hm' := main_bound ha hm hd hf
  exact ⟨base_L _,by simp,by simp,by simp,by rw [far_eq]; exact hm',
    by rw [near_eq]; exact side_bound ha hm hd hm',by rw [near_eq]; exact square_marker ha hm hd hf⟩

theorem strip (h : (X^b * f).natDegree ≤ b) (hc : f.coeff 0 = 0) : f = 0 := by
  by_contra hn
  rw [natDegree_X_pow_mul _ hn] at h
  have e := eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)
  rw [hc,map_zero] at e
  exact hn e

/-- The two independent high-marker bounds, read at ordinary degree k.
Only the leaf-leaf product can survive as a nonlinear term. -/
theorem laws (ht : Trial b e a c d) (hc : AtLeast c 1)
    (hck : AtLeast c k) (hmk : AtLeast (a+d) k)
    (hq : AtLeast (packed a * packed d) k)
    (hqz : (part (packed a * packed d) k).coeff 0 = 0) :
    part (a+d) k + (part c k + part c k) = 0 ∧
    X^b * (part c k + part (a+d) k) + part (packed a * packed d) k = 0 := by
  have h0 : part c 0 = 0 := hc _ (by omega)
  have hpack : part (packed e) 0 = X^b := (part_packed_zero _).trans ht.base
  have hcc : (part c k).coeff 0 = 0 := part_coeff_zero ht.zc k
  have hcm : (part (a+d) k).coeff 0 = 0 :=
    part_coeff_zero (by rw [coeff_add,ht.za,ht.zd,zero_add]) k
  constructor
  · have h := (part_degree _ k).trans ht.near_bound
    have hcm' := hmk.add (hck.add hck)
    rw [near,part_add,hcm'.first_left,(hc.mul hmk) k (by omega : k < 1+k),add_zero,
      ht.base,part_add,part_add c c] at h
    exact strip h (by rw [coeff_add,coeff_add,hcc,hcm,zero_add,zero_add])
  have h := (part_degree _ k).trans ht.far_bound
  have hz := ((hc.mul hmk.pack).left (packed e)) k (by omega : k < 1+k)
  rw [far,part_add,part_add,part_add,hck.first_left,hmk.pack.first_left,
    hmk.packed_part,hz,add_zero,hq.first_left,base_mul,base_mul,part_add e c,h0,add_zero,
    ht.base,hpack,show (X^b : R[X]) * X^b * part c k + X^b * X^b * part (a+d) k +
      X^b * part (packed a * packed d) k =
      X^b * (X^b * (part c k + part (a+d) k) + part (packed a * packed d) k) by ring] at h
  apply strip h
  rw [coeff_add,coeff_X_pow_mul',hqz,add_zero]
  split
  · rw [Nat.zero_sub,coeff_add,hcc,hcm,zero_add]
  rfl

theorem cancel_pair {x y : R[X]} (hl : y+(x+x) = 0) (hx : x+y = 0) : x=0 ∧ y=0 := by
  have h : x=0 := by
    rw [show x = (y+(x+x)) - (x+y) by abel,hl,hx,sub_zero]
  rw [h,zero_add] at hx
  exact ⟨h,hx⟩

theorem until_double (ht : Trial b e a c d) (hp : 0 < h)
    (ha : AtLeast a h) (hc : AtLeast c h) (hd : AtLeast d h) :
    AtLeast c (h+h) ∧ AtLeast (a+d) (h+h) := by
  have hq := ha.pack.mul hd.pack
  suffices ∀ k ≤ h+h, AtLeast c k ∧ AtLeast (a+d) k from this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨AtLeast.zero _,AtLeast.zero _⟩
  | succ k ih =>
    intro hk
    obtain ⟨hck,hmk⟩ := ih (by omega)
    have hz := hq k hk
    obtain ⟨hl,hx⟩ := laws ht (hc.mono hp) hck hmk (hq.mono (by omega))
      (by rw [hz,coeff_zero])
    rw [hz,add_zero] at hx
    have hy := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero b X_ne_zero)
    obtain ⟨h1,h2⟩ := cancel_pair hl hy
    exact ⟨hck.next h1,hmk.next h2⟩

theorem marked_zero (ht : Trial b e a c d) (hp : 0 < h)
    (hc : AtLeast c (h+h)) (hm : AtLeast (a+d) (h+h))
    (hl : part (a+d) (h+h) + (part c (h+h) + part c (h+h)) = 0) :
    closeP (part (c+(a+d)) (h+h)) = 0 := by
  have ht' : AtLeast ((a+d)+(c+c)) (h+h+1) :=
    (hm.add (hc.add hc)).next (by rw [part_add,part_add c c,hl])
  have hz : (part (near e a c d) (h+h+1)).coeff b = 0 := by
    rw [near,part_add,(hc.mul hm) (h+h+1) (by omega),add_zero,ht'.first_left,ht.base,
      coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
    apply part_coeff_zero
    simp [ht.za,ht.zc,ht.zd]
  have hx := congrArg (fun z : R => (scale z).coeff (h+h+1)) ht.mark
  change (scale (_+_)).coeff _ = (scale 0).coeff _ at hx
  rwa [map_add scale,coeff_add,grade_close,← part_coeff,hz,add_zero,map_zero,coeff_zero] at hx

/-- The first nonzero leaf layer would be a square with zero closure
after the shift by b. -/
theorem forced_square (ht : Trial b e a c d) (hp : 0 < h)
    (ha : AtLeast a h) (hc : AtLeast c h) (hd : AtLeast d h) :
    ∃ f : R[X], X^b * f = part a h * part a h ∧ closeP f = 0 := by
  obtain ⟨hc',hm⟩ := until_double ht hp ha hc hd
  have he : part (packed a * packed d) (h+h) = part a h * part d h := by
    rw [ha.pack.mul_part hd.pack,ha.packed_part,hd.packed_part]
  have hz : (part (packed a * packed d) (h+h)).coeff 0 = 0 := by
    rw [he]
    simp [coeff_mul,part_coeff_zero ht.za,part_coeff_zero ht.zd]
  obtain ⟨hl,hx⟩ := laws ht (hc.mono hp) hc' hm (ha.pack.mul hd.pack) hz
  have hs := hm h (by omega)
  rw [part_add,add_comm] at hs
  rw [he,eq_neg_of_add_eq_zero_left hs,show part a h * -part a h = -(part a h * part a h) by ring,← sub_eq_add_neg] at hx
  exact ⟨part (c+(a+d)) (h+h),by rw [part_add]; exact sub_eq_zero.mp hx,marked_zero ht hp hc' hm hl⟩

end StanleyRed.Triple
