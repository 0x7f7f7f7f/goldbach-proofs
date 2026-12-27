import Conjectures.GaussianBeal.QuarticThirteen.CQAxes0
import Conjectures.GaussianBeal.QuarticThirteen.CQAxes1
import Conjectures.GaussianBeal.QuarticThirteen.CQAxes2
import Conjectures.GaussianBeal.QuarticThirteen.CQAxes3
import Conjectures.GaussianBeal.QuarticThirteen.CQAxes4
import Conjectures.GaussianBeal.QuarticThirteen.CQWrap
namespace QuarticOdd.Axis

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem tableComplete : ∀ w ∈ catalog, group w.1 w.2.1 w.2.2 = true := by
  simp only [catalog,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨axis0,axis1,axis2,axis3,axis4,axis5,axis6,axis7,axis8,axis9,axis10,axis11,axis12,axis13,axis14⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem noAxis {c p q : G} {f : Form} (ha : f.a=0) (rb : Reg f.b)
    (h : Tight 6 c f p q) (r0 : 0≤c.re) (s0 : 0≤c.im)
    (cm : 2≤N c) (hc : N c^13<2^194) : False := by
  have cz : c≠0 := by
    intro he
    rw [he] at cm
    exact (by decide : ¬ 2≤N 0) cm
  have hm : N c≤31066 := by
    by_contra! e
    have l := Nat.pow_le_pow_left (show 31067≤N c from e) 13
    omega
  exact sufficesTable ha rb h r0 s0 cm hc cz hm tableComplete

end QuarticOdd.Axis
