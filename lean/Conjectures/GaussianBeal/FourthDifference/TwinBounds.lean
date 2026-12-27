import Conjectures.GaussianBeal.FourthDifference.TwinTable
namespace Twin
open GaussianBealOdd

variable {a b c d w : G} {r : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem estimate_sum (s t : G) : N (s+t) ≤ 2*(N s + N t) := by
  have h : (N (s+t) : ℤ) + N (s-t) = 2*((N s:ℤ)+N t) := by
    rw [N_cast,N_cast,N_cast,N_cast,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub]
    ring
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem fifth_bounds (ha : N a ^ 5 < 2^152) (hb : N b ^ 5 < 2^152) :
    N (a+b) < 2^33 ∧ N (fifthFactor a b) < 2^129 := by
  constructor
  · have := norm_bound (l:=31) ha (by decide) (by decide)
    have := norm_bound (l:=31) hb (by decide) (by decide)
    have := estimate_sum a b
    omega
  let m := max (N a) (N b)
  have ma : N a ≤ m := le_max_left _ _
  have mb : N b ≤ m := le_max_right _ _
  have m5 : m^5 < 2^152 := by unfold m; rcases max_choice (N a) (N b) with h|h <;> rw [h] <;> assumption
  have m4 : m^4 < 2^122 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (5:ℕ) ≠ 0)).mp
    rw [← pow_mul,show (4:ℕ)*5=5*4 by decide,pow_mul]
    exact (Nat.pow_lt_pow_left m5 (by decide : (4:ℕ) ≠ 0)).trans_le (by decide)
  have h1 : N (a^4) ≤ m^4 := by rw [N_pow]; exact Nat.pow_le_pow_left ma _
  have h2 : N (b^4) ≤ m^4 := by rw [N_pow]; exact Nat.pow_le_pow_left mb _
  have hm {i j : ℕ} (h : i+j=4) : N (a^i*b^j) ≤ m^4 := by
    rw [N_mul,N_pow,N_pow,← h,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ma _) (Nat.pow_le_pow_left mb _)
  have h3 := hm (i:=3) (j:=1) (by decide)
  have h4 := hm (i:=1) (j:=3) (by decide)
  have h5 := hm (i:=2) (j:=2) (by decide)
  have h6 := estimate_sum (a^4) (b^4)
  have h7 := estimate_sum (a^3*b^1) (a^1*b^3)
  have h8 := estimate_sum (a^4+b^4) (-(a^3*b^1+a^1*b^3))
  rw [N_neg] at h8
  have h9 := estimate_sum (a^4+b^4+ -(a^3*b^1+a^1*b^3)) (a^2*b^2)
  rw [show fifthFactor a b = a^4+b^4+ -(a^3*b^1+a^1*b^3)+a^2*b^2 by unfold fifthFactor; ring]
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def rotations : List G := [1,-1,⟨0,1⟩,⟨0,-1⟩]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem rotation_four : ∀ e ∈ rotations, e^4 = 1 ∧ N e = 1 := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem divisor_list (hd : d ∣ (5:G)) : ∃ j ∈ [0,1,2,3], ∃ e ∈ rotations, d=e*div5 j := by
  have hn : N d ∣ 25 := by
    obtain ⟨w,e⟩ := hd
    exact ⟨N w,by rw [← N_mul,← e]; decide⟩
  have hi := Nat.le_of_dvd (by decide : 0 < 25) hn
  have hn0 := Nat.pos_of_dvd_of_pos hn (by decide : 0 < 25)
  have h : (N d : ℤ) ∣ 5*d.re := by
    obtain ⟨w,ew⟩ := hd
    have er := congrArg Zsqrtd.re ew
    have ei := congrArg Zsqrtd.im ew
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,show (5:G).re=5 by decide,
      show (5:G).im=0 by decide] at er ei
    refine ⟨w.re,?_⟩
    rw [N_cast]
    linear_combination d.re * er + d.im * ei
  obtain ⟨⟨hr,hr'⟩,⟨hi,hi'⟩⟩ := coord_bound d 5 (by omega) (by decide)
  rcases d with ⟨x,y⟩
  change -5 ≤ x at hr
  change x ≤ 5 at hr'
  change -5 ≤ y at hi
  change y ≤ 5 at hi'
  clear hd
  revert hn h hn0
  interval_cases x <;> interval_cases y <;> decide

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem rotate (w : G) (hw : w ≠ 0) :
    ∃ e ∈ rotations, 0 < (e*w).re ∧ 0 ≤ (e*w).im := by
  have hn : w.re ≠ 0 ∨ w.im ≠ 0 := by
    by_contra! h
    exact hw (by ext <;> simp [h.1,h.2])
  by_cases ha : 0 < w.re
  · by_cases hb : 0 ≤ w.im
    · exact ⟨1,by decide,by simpa using And.intro ha hb⟩
    · exact ⟨⟨0,1⟩,by decide,by simp <;> omega⟩
  by_cases hb : 0 < w.im
  · exact ⟨⟨0,-1⟩,by decide,by simp <;> omega⟩
  by_cases hc : w.re < 0
  · exact ⟨-1,by decide,by simp <;> omega⟩
  exact ⟨⟨0,1⟩,by decide,by simp <;> omega⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem div5_pos {j : ℕ} (hj : j < 4) : 0 < N (div5 j) := by
  interval_cases j <;> decide

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem split (hr : Odd r) (cp : IsCoprime a b) (h : a^5+b^5=c^r) :
    ∃ j < 4, ∃ w y : G, a+b = div5 j^(r-1)*w^r ∧ fifthFactor a b = div5 j*y^r := by
  obtain ⟨d,x,y,hd,dx,hx,hf,hcp⟩ := fifth_pow hr cp h
  have sf : Squarefree d := five_squarefree.squarefree_of_dvd hd
  have dvd : d ∣ x^r := hx ▸ dvd_mul_right _ _
  obtain ⟨w,hw⟩ := sf.isRadical r x dvd
  have hn : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (5:G) ≠ 0) hd

  have hs : a+b=d^(r-1)*w^r := by
    apply mul_left_cancel₀ hn
    rw [hx,hw,mul_pow,←mul_assoc,←pow_succ',Nat.sub_add_cancel (show 1≤r by
      obtain ⟨k,hk⟩ := hr
      omega)]
  obtain ⟨j,hj,e,he,eq⟩ := divisor_list hd
  have p : (e^r)^r = e := by
    obtain ⟨k,hk⟩ := hr
    rw [←pow_mul,hk,show (2*k+1)*(2*k+1)=4*(k*k+k)+1 by ring,
        pow_add,pow_mul,(rotation_four e he).1,one_pow,one_mul,pow_one]
  refine ⟨j,by simp at hj; omega,(e^r)^(r-1)*w,e^r*y,?_,?_⟩
  · rw [hs,eq,mul_pow,mul_pow,←pow_mul,mul_comm (r-1) r,pow_mul,p]
    ring
  · rw [hf,eq,mul_pow,p]
    ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem uncommon (cp : IsCoprime a b) (ha : 2 ≤ N a) (hb : 2 ≤ N b) :
    fifthFactor a b ≠ (a+b)^4 := by
  intro h
  have e : 5*(a*b)*(a*b-(a+b)^2)=0 := by unfold fifthFactor at h;linear_combination h
  have ha' := (nontrivial_iff _).mp ha
  have hb' := (nontrivial_iff _).mp hb
  have eq := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by decide) (mul_ne_zero ha'.1 hb'.1))
  have dv : a ∣ b^2 := ⟨-(a+b),by linear_combination -eq⟩
  exact ha'.2 ((cp.pow_right (n:=2)).isUnit_of_dvd' (dvd_refl a) dv)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sum_ne (s : Solution a b c 5 5 r) : a+b ≠ 0 := by
  intro h
  have e : (a+b)*fifthFactor a b=c^r := by rw [←s.eqn];unfold fifthFactor;ring
  rw [h,zero_mul] at e
  exact pow_ne_zero r ((nontrivial_iff _).mp s.hc).1 e.symm

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem rot_factor (e : G) (he : e^4=1) :
    fifthFactor (e*a) (e*b)=fifthFactor a b := by
  calc
    _ = e^4*fifthFactor a b := by unfold fifthFactor;ring
    _ = _ := by rw [he,one_mul]

end Twin
