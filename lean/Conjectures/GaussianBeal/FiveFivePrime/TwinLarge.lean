import Conjectures.GaussianBeal.FiveFivePrime.TwinBounds
import Conjectures.GaussianBeal.FiveFivePrime.TwinCover
namespace Twin
open GaussianBealOdd

variable {a b c w y : G} {r j : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem upper_coord {m n : ℕ} (h : (m^2+n^2)^r < 2^33) (hr : 7 ≤ r) : m ≤ 5 := by
  by_contra! hn
  have hm : 36 ≤ m^2+n^2 := le_trans (Nat.pow_le_pow_left (show 6 ≤ m by omega) 2) (by omega)
  have e := (Nat.pow_le_pow_right (show 0<36 by decide) hr).trans (Nat.pow_le_pow_left hm r)
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem positive_coords {z : G} (hx : 0 < z.re) (hy : 0 ≤ z.im) :
    (⟨z.re.toNat,z.im.toNat⟩:G)=z ∧
    N z=z.re.toNat^2+z.im.toNat^2 ∧ 1 ≤ z.re.toNat := by
  refine ⟨?_,?_,by omega⟩
  · ext <;> simp <;> omega
  · apply Int.ofNat_inj.mp
    rw [N_cast,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Int.toNat_of_nonneg hx.le,
      Int.toNat_of_nonneg hy]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem large (hp : r.Prime) (hr : 7 ≤ r) (s : Solution a b c 5 5 r)
    (ha : N a^5 < 2^152) (hb : N b^5 < 2^152) (hc : N c^r < 2^152) : False := by
  have hr' : r < 152 := by
    by_contra! h
    exact (Nat.not_le_of_lt hc) ((Nat.pow_le_pow_right (by decide) h).trans
      (Nat.pow_le_pow_left s.hc r))
  obtain ⟨sl,fl⟩ := fifth_bounds ha hb
  obtain ⟨j,hj,w,y,hs,hf⟩ := split (hp.odd_of_ne_two (by omega)) s.ab s.eqn
  have nw : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : r ≠ 0),mul_zero] at hs
    exact sum_ne s hs
  obtain ⟨e,he,hx,hy⟩ := rotate w nw
  obtain ⟨he4,hen⟩ := rotation_four e he
  obtain ⟨hw,hwn,hx'⟩ := positive_coords hx hy
  have en : (e^r)^4=1 := by rw [←pow_mul,mul_comm r 4,pow_mul,he4,one_pow]
  have rw1 : e^r*a+e^r*b=div5 j^(r-1)*(e*w)^r := by
    rw [←mul_add,hs,mul_pow];ring
  have rw2 := rot_factor (a:=a) (b:=b) _ en
  have su : N (div5 j)^(r-1)*((e*w).re.toNat^2+(e*w).im.toNat^2)^r < 2^33 := by
    rw [←hwn,N_mul,hen,one_mul]
    rwa [hs,N_mul,N_pow,N_pow] at sl
  have eq : ((e*w).re.toNat^2+(e*w).im.toNat^2)^r < 2^33 := by
    apply lt_of_le_of_lt _ su
    exact Nat.le_mul_of_pos_left _ (pow_pos (div5_pos hj) _)
  have u := upper_coord eq hr
  rw [add_comm] at eq
  have v := upper_coord eq hr
  obtain ⟨k,hk,bd⟩ := covered hp hr hr' hj hx' u v su
  have yn : N y ≤ k^2 := by
    rw [hf,N_mul,N_pow] at fl
    by_contra! h
    exact (Nat.not_le_of_lt fl) (bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le r)))
  have eq1 : e^r*a+e^r*b=base ⟨r,j,(e*w).re.toNat,(e*w).im.toNat,k⟩ := by
    simp only [base,hw,rw1]
  have eq2 := hk _ _ _ eq1 (rw2.trans hf) yn
  rw [←eq1,←mul_add,mul_pow,en,one_mul] at eq2
  exact uncommon s.ab s.ha s.hb (hf.trans eq2)

end Twin
