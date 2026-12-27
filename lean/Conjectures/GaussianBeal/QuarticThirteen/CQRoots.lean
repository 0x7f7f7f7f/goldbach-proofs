import Conjectures.GaussianBeal.QuarticThirteen.CQRootRow
import Conjectures.GaussianBeal.QuarticThirteen.CQRootCases
namespace QuarticOdd.Root

variable {k : ℕ} {c p q r s t n m : G} {f : Form}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def check (k : ℕ) (c : G) (f : Form) (r s i n u v : G) (l : ℕ) : Bool :=
  let h := H f r s
  let m := n*3^l
  let y := N n^k
  decide (V f r s = 0) && divides s (1-i*r) && divides n c && divides n (1-u*(3*h)) &&
    (decide (CostA k c f r s + CostB f r s * y < 64*N c*y^3) ||
      (divides m c && divides m (1-v*h) && divides c (m*h^16) &&
        (allT k n m l).all (row k c h (J f r s))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sound {i u v : G} {l : ℕ} (h : Tight k c f p q) (hc : N c^(k*2+1)<2^194)
    (hc0 : 2 ≤ N c) (ok : check k c f r s i n u v l = true) : False := by
  have cz : c≠0 := by
    intro h0
    rw [h0] at hc0
    exact (by decide : ¬2 ≤ N 0) hc0
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hv,hi⟩,hn⟩,hu⟩,test⟩ := ok
  have dn := divides_ok hn
  have cn := cop hu
  have hw := cop hi
  rcases test with big|⟨⟨⟨hm,hm'⟩,hd⟩,hrow⟩
  · have d0 := (tDvd h.toHit hw hv rfl).1
    have d1 := tLower h.toHit hv rfl dn cn
    have nt : p*s-q*r≠0 := ne_zero_of_dvd_ne_zero (pow_ne_zero k cz) d0
    have zl := normDvd nt d1
    rw [normPow] at zl
    exact (det_lt h hc (r:=r) (s:=s) (y:=N n^k) big).not_ge zl
  · have tr := allT_cover (l:=l) cz h.toHit hw hv rfl dn cn
      (divides_ok hm) (cop hm') rfl (divides_ok hd)
    exact row_ok h hc hv rfl (List.all_eq_true.mp hrow _ tr)

end QuarticOdd.Root
