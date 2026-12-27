import Conjectures.GaussianBeal.FourFiveFive.QuartTable
namespace QuartPair
open GaussianBealOdd
open Twin (div5)

variable {a b c z : G}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem spin_unit (h : N z = 1) : ∃ n < 4, z=spin n := by
  have it : ∃ n ∈ [0,1,2,3], z=spin n := by
    obtain ⟨⟨hr,hr'⟩,⟨hi,hi'⟩⟩ := Twin.coord_bound z 1 (by omega) (by decide)
    rcases z with ⟨x,y⟩
    change -1 ≤ x at hr
    change x ≤ 1 at hr'
    change -1 ≤ y at hi
    change y ≤ 1 at hi'
    revert h
    interval_cases x <;> interval_cases y <;> decide
  obtain ⟨n,hn,eq⟩ := it
  exact ⟨n,by simp at hn;omega,eq⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem factor (s : Solution a b c 4 5 5) :
    ∃ j < 4, ∃ n < 4, ∃ w : G, 0 < w.re ∧ 0 ≤ w.im ∧
      c-b=spin n * div5 j^3 * w^4 := by
  have h : c^5+(-b)^5=a^4 := by rw [←s.eqn];ring
  obtain ⟨d,v,h5,_,hf,cp⟩ := Twin.fifth_transfer s.bc.symm.neg_right
  have he : d*(c+ -b)*v = a^4 := by
    rw [mul_comm d, mul_assoc,←hf,←h]
    unfold Twin.fifthFactor
    ring
  obtain ⟨x,e,hx⟩ := exists_associated_pow_of_mul_eq_pow' cp he
  have sf : Squarefree d := Twin.five_squarefree.squarefree_of_dvd h5
  have dv : d ∣ x^4 := by
    refine ⟨(c+ -b)*(↑(e⁻¹):G),?_⟩
    rw [←mul_assoc,←hx,mul_assoc,Units.mul_inv, mul_one]
  obtain ⟨w,hw⟩ := sf.isRadical 4 x dv
  have dn : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (5:G) ≠ 0) h5
  have eq : c-b=d^3*(e:G)*w^4 := by
    apply mul_left_cancel₀ dn
    rw [sub_eq_add_neg,←hx,hw]
    ring
  have nz : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 4 ≠ (0:ℕ)),mul_zero] at eq
    have hh := sub_eq_zero.mp eq
    exact ((nontrivial_iff _).mp s.hb).2 (s.bc.isUnit_of_dvd' (dvd_refl _) (by rw [hh]))
  obtain ⟨u,hu,hr,hi⟩ := Twin.rotate w nz
  obtain ⟨j,hj,t,ht,dt⟩ := Twin.divisor_list h5
  have et : N (t^3*(e:G)) = 1 := by
    rw [N_mul,N_pow,(Twin.rotation_four t ht).2,one_pow,one_mul]
    exact Zsqrtd.norm_eq_one_iff.mpr e.isUnit
  obtain ⟨n,hn,es⟩ := spin_unit et
  refine ⟨j,by simp at hj;omega,n,hn,u*w,hr,hi,?_⟩
  rw [eq,dt,←es,mul_pow u w,(Twin.rotation_four u hu).1]
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem coord_upper {m n : ℕ} (h : (m^2+n^2)^4 ≤ 4*1261^2) : m ≤ 7 := by
  by_contra! hn
  have hm : 64 ≤ m^2+n^2 := le_trans (Nat.pow_le_pow_left (show 8 ≤ m by omega) 2) (by omega)
  have e := Nat.pow_le_pow_left hm 4
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem small {n : ℕ} (h : n^5 < 2^103) : n ≤ 1261^2 := by
  by_contra! hn
  exact (not_le.mpr h) (le_trans (by decide : 2^103 ≤ (1261^2+1)^5) (Nat.pow_le_pow_left hn 5))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem normalized (s : Solution a b c 4 5 5)
    (hb : N b ^5 < 2^103) (hc : N c ^5 < 2^103) :
    ∃ j < 4, ∃ n < 4, ∃ u v : ℕ, 1 ≤ u ∧ u ≤ 7 ∧ v ≤ 7 ∧
    N (div5 j)^3*(u^2+v^2)^4 ≤ 4*1261^2 ∧ c-b = delta ⟨j,n,u,v⟩ := by
  obtain ⟨j,hj,n,hn,w,hr,hi,eq⟩ := factor s
  have hd : N (c-b) ≤ 4*1261^2 := by
    have ht := Twin.estimate_sum c (-b)
    rw [←sub_eq_add_neg,N_neg] at ht
    have hb' := small hb
    have hc' := small hc
    omega
  have sp : N (spin n) = 1 := by interval_cases n <;> decide
  have hw : (⟨w.re.toNat,w.im.toNat⟩:G)=w := by ext <;> simp <;> omega
  have wn : N w = w.re.toNat^2+w.im.toNat^2 := by
    apply Int.ofNat_inj.mp
    rw [N_cast,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Int.toNat_of_nonneg hr.le,
      Int.toNat_of_nonneg hi]
  rw [eq,N_mul,N_mul,sp,one_mul,N_pow,N_pow,wn] at hd
  have h : (w.re.toNat^2+w.im.toNat^2)^4 ≤ 4*1261^2 :=
    le_trans (Nat.le_mul_of_pos_left _ (pow_pos (Twin.div5_pos hj) _)) hd
  exact ⟨j,hj,n,hn,w.re.toNat,w.im.toNat,by omega,coord_upper h,coord_upper (by rwa [add_comm]),
    hd,by simp only [delta,hw,eq]⟩

end QuartPair
