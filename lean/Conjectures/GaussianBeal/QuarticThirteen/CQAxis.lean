import Conjectures.GaussianBeal.QuarticThirteen.CQStrip
namespace QuarticOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem divisibility {x d : G} (hd : d≠0) (e : d∣x) : divides d x = true := by
  obtain ⟨u,h⟩ := e
  have hn : d.norm ≠ 0 := mt GaussianInt.norm_eq_zero.mp hd
  have he : x * star d = u * (d.norm : G) := by
    rw [h,mul_comm d u,mul_assoc,Zsqrtd.norm_eq_mul_conj]
  unfold divides
  dsimp only
  rw [he]
  have eq : (⟨(u*(d.norm:G)).re/d.norm,(u*(d.norm:G)).im/d.norm⟩:G) = u := by
    apply Zsqrtd.ext <;>
      simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
        mul_zero,add_zero,zero_add,Int.mul_ediv_cancel _ hn]
  rw [eq];exact decide_eq_true h

namespace Axis
variable {k i j l : ℕ} {c p q b r s n : G} {f : Form}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bounds (h : Tight 6 c f p q) (ha : f.a=0) (hb : f.b=b)
    (hm : N c≤31066) : N b^4≤4*N c ∧ N b≤18 ∧ b^2 ∣ 4*c := by
  have a := h.ma
  rw [M,ha,hb,zero_mul,sub_zero,normPow,←pow_mul] at a
  change N b^4 ≤ 4*N c at a
  refine ⟨a,?_,?_⟩
  · by_contra! e
    have l := Nat.pow_le_pow_left (show 19≤N b from e) 4
    omega
  · rw [←h.dc]
    unfold Disc
    rw [ha,hb]
    exact ⟨4*b*f.e-3*f.d^2,by ring⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem rootEq (ha : f.a=0) (hb : f.b=b) :
    V f 1 0=0 ∧ H f 1 0=b^2 ∧ J f 1 0=b^3 := by
  simp [V,H,J,ha,hb]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem smallNorm (h : Tight 6 c f p q) (ha : f.a=0) (hb : f.b=b)
    (cz : c≠0) (d : Base b r s c n i j l) : N n ≤ 54 := by
  obtain ⟨hv,hh,_⟩ := rootEq ha hb
  have dn : n ∣ c := ⟨r^i*s^j*3^l,by rw [d.eq];ring⟩
  have hn : IsCoprime (3*H f 1 0) n := by rw [hh];exact d.co3.mul_left d.cob.pow_left
  have dv := Root.tLower h.toHit hv rfl dn hn
  have du := (Root.tDvd h.toHit (isCoprime_one_left) hv rfl).1
  have w := normDvd (ne_zero_of_dvd_ne_zero (pow_ne_zero 6 cz) du) dv
  rw [normPow,mul_zero,mul_one,zero_sub,normNeg] at w
  by_contra! ht
  have e := Nat.pow_le_pow_left (show 55 ≤ N n from ht) 6
  have v := h.small
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def exp3 (b : G) (l : ℕ) : ℕ := if divides 3 b then 0 else l

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem support (v : Valid b r s) (d : Base b r s c n i j l) :
    let m := n * 3^(exp3 b l)
    m ∣ c ∧ IsCoprime (b^2) m ∧ c ∣ m*(b^2)^16 := by
  have hr := pow_dvd_pow_of_dvd v.2.2.1 i
  have hs := pow_dvd_pow_of_dvd v.2.2.2.1 j
  have hi := d.ir
  have hj := d.js
  have hl := d.ll
  dsimp only [exp3]
  split
  · rename_i t
    rw [pow_zero,mul_one]
    refine ⟨⟨r^i*s^j*3^l,by rw [d.eq];ring⟩,d.cob.pow_left,?_⟩
    have e := mul_dvd_mul (mul_dvd_mul hr hs) (pow_dvd_pow_of_dvd (divides_ok t) l)
    rw [←pow_add,←pow_add] at e
    rw [d.eq,←pow_mul,mul_assoc n, mul_assoc n]
    exact mul_dvd_mul_left _ (e.trans (pow_dvd_pow _ (by omega)))
  · rename_i t
    have ca : IsCoprime b 3 := (three.coprime_iff_not_dvd.mpr
      (fun w => t (divisibility (by decide) w))).symm
    refine ⟨⟨r^i*s^j,by rw [d.eq];ring⟩,(d.cob.mul_right ca.pow_right).pow_left,?_⟩
    have e := mul_dvd_mul hr hs
    rw [←pow_add] at e
    rw [show c=n*3^l*(r^i*s^j) by rw [d.eq];ring,←pow_mul]
    exact mul_dvd_mul_left _ (e.trans (pow_dvd_pow _ (by omega)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def inspect (b n c : G) (l : ℕ) : Bool :=
  (Root.allT 6 n (n*3^(exp3 b l)) (exp3 b l)).all fun t =>
    decide (160000^2 < N t) || Root.row 6 c (b^2) (b^3) t

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem inspect_no (h : Tight 6 c f p q) (ha : f.a=0) (hb : f.b=b)
    (cz : c≠0) (hc : N c^13<2^194) (v : Valid b r s) (d : Base b r s c n i j l)
    (test : inspect b n c l = true) : False := by
  obtain ⟨hv,hh,hj⟩ := rootEq ha hb
  have dn : n ∣ c := ⟨r^i*s^j*3^l,by rw [d.eq];ring⟩
  have hn : IsCoprime (3*H f 1 0) n := by rw [hh];exact d.co3.mul_left d.cob.pow_left
  obtain ⟨hm,cm,dc⟩ := support v d
  rw [←hh] at cm dc
  have ql := Root.allT_cover (l:=exp3 b l) cz h.toHit isCoprime_one_left hv rfl dn hn hm cm rfl dc
  obtain far|near := Bool.or_eq_true_iff.mp (List.all_eq_true.mp test _ ql)
  · have con := of_decide_eq_true far
    rw [mul_zero,mul_one,zero_sub,normNeg] at con
    exact con.not_ge h.small
  · rw [←hh,←hj] at near
    exact Root.row_ok h hc hv rfl near
end Axis
end QuarticOdd
