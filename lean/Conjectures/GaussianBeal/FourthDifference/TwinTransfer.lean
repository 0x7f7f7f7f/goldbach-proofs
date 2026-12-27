import Conjectures.GaussianBeal.FourthDifference.TwinFactor
import Mathlib.Algebra.Squarefree.Basic
namespace Twin
open GaussianBealOdd

variable {a b c s t u v w d : G} {z r : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem norm_bound {n k l : ℕ} (h : N a ^ n < 2^k) (hp : 0 < n)
    (hk : k ≤ l*n) : N a < 2^l := by
  apply (Nat.pow_lt_pow_iff_left hp.ne').mp
  rw [← pow_mul]
  exact h.trans_le (Nat.pow_le_pow_right (by decide) hk)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem prime5 (hp : N s = 5) : Prime s := by
  apply Irreducible.prime
  refine ⟨((nontrivial_iff _).mp (by omega : 2 ≤ N s)).2,?_⟩
  intro a b h
  have h5 : N a * N b = 5 := by rw [← N_mul,← h,hp]
  have hd : N a ∣ 5 := ⟨N b,h5.symm⟩
  rcases (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ hd with e|e
  · exact .inl (Zsqrtd.norm_eq_one_iff.mp e)
  · rw [e] at h5
    exact .inr (Zsqrtd.norm_eq_one_iff.mp (show N b = 1 by omega))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem five_squarefree : Squarefree (5:G) := by
  let p : G := ⟨2,1⟩
  let q : G := ⟨2,-1⟩
  have cp : IsCoprime p q := ⟨⟨-1,0⟩,⟨1,1⟩,by decide⟩
  rw [show (5:G) = p*q by decide]
  exact squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr cp,
    (prime5 (s:=p) (by decide)).squarefree,(prime5 (s:=q) (by decide)).squarefree⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def fifthFactor (a b : G) : G :=
  (a+b)^4-5*(a*b)*(a+b)^2+5*(a*b)^2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem fifth_transfer (cp : IsCoprime a b) :
    ∃ d v : G, d ∣ 5 ∧ d ∣ a+b ∧ fifthFactor a b = d*v ∧ IsCoprime (d*(a+b)) v := by
  let x := a+b
  let y := fifthFactor a b
  let d := EuclideanDomain.gcd x y
  have dx : d ∣ x := EuclideanDomain.gcd_dvd_left _ _
  have dy : d ∣ y := EuclideanDomain.gcd_dvd_right _ _
  have cx : IsCoprime x ((a*b)^2) := by
    apply IsCoprime.pow_right
    apply IsCoprime.mul_right
    · simpa only [mul_one,add_comm,x] using cp.symm.add_mul_left_left 1
    · simpa only [mul_one,x] using cp.add_mul_left_left 1
  have rem : x^2 ∣ y - 5*(a*b)^2 :=
    ⟨x^2-5*(a*b),by unfold y fifthFactor x; ring⟩
  have common (e : G) (ex : e ∣ x) (ey : e ∣ y) : e ∣ 5 := by
    apply (cx.of_isCoprime_of_dvd_left ex).dvd_of_dvd_mul_right
    exact (dvd_sub_right ey).mp ((ex.trans (dvd_pow_self x (by decide : 2 ≠ 0))).trans rem)
  obtain ⟨v,hv⟩ := dy
  have rel : IsCoprime x v := by
    apply isRelPrime_iff_isCoprime.mp
    intro e ex ev
    have ed : e ∣ d := EuclideanDomain.dvd_gcd ex (by rw [hv]; exact dvd_mul_of_dvd_right ev d)
    have ey : e^2 ∣ y := by rw [hv,sq]; exact mul_dvd_mul ed ev
    have aux : e^2 ∣ 5*(a*b)^2 :=
      (dvd_sub_right ey).mp ((pow_dvd_pow_of_dvd ex 2).trans rem)
    apply five_squarefree e
    rw [← sq]
    exact ((cx.of_isCoprime_of_dvd_left ex).pow_left).dvd_of_dvd_mul_right aux
  exact ⟨d,v,common d dx (by rw [hv]; exact dvd_mul_right _ _),dx,hv,
    (rel.of_isCoprime_of_dvd_left dx).mul_left rel⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem unit_four (a : G) (ha : N a = 1) : a^4 = 1 := by
  obtain ⟨⟨r,s⟩,⟨t,u⟩⟩ := coord_bound a 1 (by omega) (by decide)
  rcases a with ⟨a,b⟩
  change -1 ≤ a at r
  change a ≤ 1 at s
  change -1 ≤ b at t
  change b ≤ 1 at u
  revert ha
  interval_cases a <;> interval_cases b <;> decide

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem extract (hr : Odd r) (cf : IsCoprime u v) (eq : u*v=c^r) : ∃ x : G, u=x^r := by
  obtain ⟨x,e,hx⟩ := exists_associated_pow_of_mul_eq_pow' cf eq
  have ue : N (e:G) = 1 := Zsqrtd.norm_eq_one_iff.mpr e.isUnit
  refine ⟨x*(e:G)^r,?_⟩
  have p : ((e:G)^r)^r = (e:G) := by
    obtain ⟨j,hj⟩ := hr
    rw [←pow_mul,hj,show (2*j+1)*(2*j+1)=4*(j*j+j)+1 by ring,
        pow_add,pow_mul,unit_four _ ue,one_pow,one_mul,pow_one]
  rw [mul_pow,p,hx]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem fifth_pow (hr : Odd r) (cp : IsCoprime a b) (h : a^5+b^5=c^r) :
    ∃ d x y : G, d ∣ 5 ∧ d ∣ a+b ∧ d*(a+b)=x^r ∧ fifthFactor a b=d*y^r ∧
      IsCoprime (x^r) (y^r) := by
  obtain ⟨d,v,hd,dx,hf,hcp⟩ := fifth_transfer cp
  have he : d*(a+b)*v=c^r := by
    rw [mul_comm d, mul_assoc,←hf,←h]
    unfold fifthFactor
    ring
  obtain ⟨x,hx⟩ := extract hr hcp he
  obtain ⟨y,hy⟩ := extract hr hcp.symm ((mul_comm _ _).trans he)
  rw [hy] at hf
  exact ⟨d,x,y,hd,dx,hx,hf,by rwa [←hx,←hy]⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem fifth_sum (hr : Odd r) (cp : IsCoprime a b) (h : a^5+b^5=c^r) :
    ∃ d w : G, d ∣ 5 ∧ a+b=d^(r-1)*w^r := by
  obtain ⟨d,x,y,hd,dx,hx,hf,hcp⟩ := fifth_pow hr cp h
  have sf : Squarefree d := five_squarefree.squarefree_of_dvd hd
  have dvd : d ∣ x^r := hx ▸ dvd_mul_right _ _
  obtain ⟨w,hw⟩ := sf.isRadical r x dvd
  have hn : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (5:G) ≠ 0) hd
  refine ⟨d,w,hd,mul_left_cancel₀ hn ?_⟩
  rw [hx,hw,mul_pow,←mul_assoc,←pow_succ',Nat.sub_add_cancel (show 1≤r by
    obtain ⟨k,hk⟩ := hr
    omega)]

end Twin
