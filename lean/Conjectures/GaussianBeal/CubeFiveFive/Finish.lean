import Conjectures.GaussianBeal.CubeFiveFive.Cover
import Conjectures.GaussianBeal.CubeFiveFive.Height

namespace G355
open GaussianBealOdd
open G355F (div5 fifthFactor)

variable {a b c w z : G} {j : ℕ}

set_option maxHeartbeats 2000000 in
theorem canonical (s : Solution a b c 3 5 5) (hj : j < 4) (hu : 0 < w.re)
    (hv : 0 ≤ w.im) (hl : w.im ≤ w.re)
    (h : c-b = div5 j ^ 2 * w ^ 3) (e : fifthFactor c (-b) = div5 j * z^3)
    (hb : N b ≤ 6210^2) (hc : N c ≤ 14264^2) : False := by
  have hd : N (c-b) ≤ 484051592 := by
    have p := G355F.estimate_sum c (-b)
    rw [← sub_eq_add_neg,N_neg] at p
    omega
  have hw : (⟨w.re.toNat,w.im.toNat⟩:G) = w := by ext <;> simp <;> omega
  have wn : N w = w.re.toNat^2+w.im.toNat^2 := by
    apply Int.ofNat_inj.mp
    rw [N_cast,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Int.toNat_of_nonneg hu.le,
      Int.toNat_of_nonneg hv]
  rw [h,N_mul,N_pow,N_pow,wn] at hd
  obtain ⟨hu',hv'⟩ := count_bound hj (by omega) (by omega) hd
  have p : b + delta j w.re.toNat w.im.toNat = c := by
    rw [delta,hw,← h]
    ring
  exact allCases j w.re.toNat hj hu' w.im.toNat hv' a b c z s p e hb

set_option maxHeartbeats 2000000 in
theorem spin (s : Solution a b c 3 5 5) (hj : j < 4) (f : G) (hf : f^4=1) (hn : N f = 1)
    (hu : 0 < (f*w).re) (hv : 0 ≤ (f*w).im) (hl : (f*w).im ≤ (f*w).re)
    (h : c-b = div5 j ^ 2 * w ^ 3) (e : fifthFactor c (-b) = div5 j * z^3)
    (hb : N b ≤ 6210^2) (hc : N c ≤ 14264^2) : False := by
  let u := f^3
  have un : N u = 1 := by rw [show u = f^3 by rfl, N_pow, hn, one_pow]
  have u4 : u^4 = 1 := by rw [show u = f^3 by rfl, ←pow_mul, Nat.mul_comm,pow_mul,hf,one_pow]
  have u5 : u^5 = u := by rw [pow_succ,u4,one_mul]
  have t := Dual.rotatePair (by decide) s u un u4
  rw [u5,u5] at t
  apply canonical (w:=f*w) (z:=z) t hj hu hv hl
  · rw [← mul_sub,h]
    dsimp [u]
    ring
  · rw [← mul_neg,G355F.rot_factor u u4,e]
  · rwa [N_mul,un,one_mul]
  · rwa [N_mul,un,one_mul]

set_option maxHeartbeats 2000000 in
theorem sorted (s : Solution a b c 3 5 5) (le : N b^5 ≤ N c^5) : False := by
  obtain ⟨hb5,hc5⟩ := G355H.bound s le
  have hb : N b ≤ 6210^2 := by
    by_contra! bad
    exact (not_le.mpr hb5) (le_trans (by decide : (2:ℕ)^126 ≤ (6210^2)^5) (Nat.pow_le_pow_left bad.le 5))
  have hc : N c ≤ 14264^2 := by
    by_contra! bad
    exact (not_le.mpr hc5) (le_trans (by decide : (2:ℕ)^138 ≤ (14264^2)^5) (Nat.pow_le_pow_left bad.le 5))
  have h : c^5+(-b)^5=a^3 := by rw [←s.eqn];ring
  obtain ⟨j,hj,w,z,hw,hz⟩ := G355F.split (by decide : Odd 3) s.bc.symm.neg_right h
  change c + -b = div5 j ^ 2 * w ^ 3 at hw
  rw [← sub_eq_add_neg] at hw
  have nz : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 3 ≠ (0:ℕ)),mul_zero] at hw
    have hh := sub_eq_zero.mp hw
    exact ((nontrivial_iff _).mp s.hb).2 (s.bc.isUnit_of_dvd' (dvd_refl _) (by rw [hh]))
  obtain ⟨f,hf,hu,hv⟩ := G355F.rotate w nz
  obtain ⟨hf4,hfn⟩ := G355F.rotation_four f hf
  by_cases hl : (f*w).im ≤ (f*w).re
  · exact spin s hj f hf4 hfn hu hv hl hw hz hb hc
  let I : G := ⟨0,1⟩
  let t := I * star f
  have t4 : t^4 = 1 := by
    rw [show t = I * star f by rfl,mul_pow,←star_pow,hf4,star_one,mul_one]
    show (⟨0,1⟩:G)^4=1; decide
  have ns (d : G) : N (star d) = N d := by
    apply Int.ofNat_inj.mp
    rw [N_cast,N_cast,Zsqrtd.re_star,Zsqrtd.im_star,neg_sq]
  have tn : N t = 1 := by rw [show t = I * star f by rfl,N_mul,ns,hfn,mul_one];show N (⟨0,1⟩:G)=1; decide
  have flip : t * star w = I * star (f*w) := by dsimp [t]; rw [star_mul]; ring
  have fre : (t * star w).re = (f*w).im := by rw [flip];simp [I] <;> exact add_comm _ _
  have fim : (t * star w).im = (f*w).re := by rw [flip];simp [I]
  have hs : ∃ j' < 4, star (div5 j) = div5 j' := by
    interval_cases j
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩
  obtain ⟨k,hk,ek⟩ := hs
  apply spin (w:=star w) (z:=star z) (Dual.conjugatePair s) hk t t4 tn
  · omega
  · omega
  · omega
  · rw [← star_sub,hw,star_mul,star_pow,star_pow,ek,mul_comm]
  · calc
      _ = star (fifthFactor c (-b)) := by simp [fifthFactor] <;> ring
      _ = _ := by rw [hz,star_mul,star_pow,ek,mul_comm]
  · rwa [ns]
  · rwa [ns]

theorem solve (s : Solution a b c 3 5 5) : False := by
  rcases le_total (N b^5) (N c^5) with le|le
  · exact sorted s le
  exact sorted (Dual.swapPair s) le

end G355
