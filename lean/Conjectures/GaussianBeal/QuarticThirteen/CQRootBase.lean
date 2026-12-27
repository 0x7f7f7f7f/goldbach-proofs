import Conjectures.GaussianBeal.QuarticThirteen.CQSingle
namespace QuarticOdd.Root

variable {k : ℕ} {c p q r s t : G} {f : Form}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def pair (f : Form) (p q r s : G) : G :=
  2*(f.b^2-f.a*f.d)*p*r+(f.b*f.d-f.a*f.e)*(p*s+q*r)+2*(f.d^2-f.b*f.e)*q*s

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem pair_square (f : Form) (p q r s : G) :
    pair f p q r s ^ 2 = 4*(H f p q*H f r s) + Disc f * (p*s-q*r)^2 := by
  unfold pair H Disc
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem vdiff (f : Form) (r s a b x t : G) :
    t ∣ V f (r*x+b*t) (s*x-a*t) - x^3*V f r s := by
  refine ⟨3*x^2*(f.a*r^2*b+f.b*(2*r*b*s-a*r^2)+f.d*(b*s^2-2*r*s*a)-f.e*a*s^2)
       + 3*x*t*(f.a*r*b^2+f.b*(b^2*s-2*r*b*a)+f.d*(r*a^2-2*a*s*b)+f.e*s*a^2)
       + t^2*V f b (-a),?_⟩
  unfold V
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem hdiff (f : Form) (r s a b x t : G) :
    t ∣ H f (r*x+b*t) (s*x-a*t) - x^2*H f r s := by
  refine ⟨x*pair f r s b (-a)+t*H f b (-a),?_⟩
  unfold H pair
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem tDvd (h : Hit k c f p q) (hw : IsCoprime r s) (hv : V f r s = 0)
    (ht : t=p*s-q*r) : t ∣ c^k ∧ IsCoprime (H f r s) t := by
  obtain ⟨a,b,hab⟩ := hw
  let x := a*p+b*q
  have e : r*x+b*t=p := by
    dsimp [x]
    rw [ht]
    linear_combination p * hab
  have g : s*x-a*t=q := by
    dsimp [x]
    rw [ht]
    linear_combination q * hab
  have v := vdiff f r s a b x t
  rw [e,g,h.value,hv,mul_zero,sub_zero,dvd_neg] at v
  refine ⟨v,?_⟩
  obtain ⟨u,w,eq⟩ := (h.cop.pow_right (n:=k)).of_isCoprime_of_dvd_right v
  have d := hdiff f r s a b x t
  rw [e,g] at d
  obtain ⟨j,hj⟩ := d
  refine ⟨u*x^2,w+u*j,?_⟩
  linear_combination eq - u * hj

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem root_cross (h : Hit k c f p q) (hv : V f r s = 0)
    (ht : t=p*s-q*r) :
    t*(4*c*t^2+3*H f p q*H f r s) = J f r s*c^k := by
  have u := cross f p q r s
  rw [h.dc,hv,h.value,mul_zero,mul_neg,sub_neg_eq_add,zero_add,←ht] at u
  exact u

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem tLower {n : G} (h : Hit k c f p q) (hv : V f r s = 0) (ht : t=p*s-q*r)
    (hn : n ∣ c) (hc : IsCoprime (3*H f r s) n) : n^k ∣ t := by
  have a := root_cross h hv ht
  have cop := ((hc.mul_left (h.cop.of_isCoprime_of_dvd_right hn))).symm
  obtain ⟨u,hu⟩ := hn
  have hp : IsCoprime n (4*c*t^2+3*H f p q*H f r s) := by
    rw [hu,show (4:G)*(n*u)*t^2+3*H f p q*H f r s =
        n*(4*u*t^2)+3*H f r s * H f p q by ring]
    exact (cop.symm.mul_add_left_left _).symm
  apply hp.pow_left.dvd_of_dvd_mul_right
  rw [a]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (show n ∣ c from ⟨u,hu⟩) k) _

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem tUpper {m : G} (h : Hit k c f p q) (hv : V f r s = 0) (ht : t=p*s-q*r)
    (hm : m ∣ c) (hc : IsCoprime (H f r s) m) (d : (3:G) ∣ t) :
    m^k ∣ 3*t := by
  have u := root_cross h hv ht
  have cop := (h.cop.of_isCoprime_of_dvd_right hm).mul_left hc
  have dd : (3:G) ∣ t^2 := d.trans (dvd_pow_self _ (by decide : 2≠0))
  obtain ⟨v,hv⟩ := dd
  rw [hv,show t*(4*c*(3*v)+3*H f p q*H f r s) =
        3*t*(c*(4*v)+H f p q*H f r s) by ring] at u
  obtain ⟨b,hb⟩ := hm
  have hp : IsCoprime (c*(4*v)+H f p q*H f r s) m := by
    rw [hb,mul_assoc]
    exact cop.mul_add_left_left _
  apply hp.symm.pow_left.dvd_of_dvd_mul_right
  rw [u]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (show m ∣ c from ⟨b,hb⟩) k) _
end QuarticOdd.Root
