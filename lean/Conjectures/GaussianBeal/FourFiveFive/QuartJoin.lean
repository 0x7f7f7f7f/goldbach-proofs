import Conjectures.GaussianBeal.FourFiveFive.QuartFactor
import Conjectures.GaussianBeal.FourFiveFive.QuartCover
import Conjectures.GaussianBeal.FourFiveLarge.Height

namespace QuartPair
open GaussianBealOdd

variable {a b c : G}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem bound (s : Solution a b c 4 5 5) :
    N b^5 < 2^103 ∧ N c^5 < 2^103 := by
  have h : (-b)^5+c^5=a^4 := by rw [←s.eqn];ring
  have hb : 2 ≤ N (-b) := by simpa using s.hb
  rw [←N_neg b]
  rcases le_total (N c^5) (N (-b)^5) with le|le
  · have q : N (-b)^5 < 2^103 :=
      G45Large.heavy (a:=-b) (b:=c) (c:=a) (l:=5) (m:=5) (.inl rfl) le_rfl
        hb s.hc s.ha s.bc.neg_left s.ab.symm.neg_left s.ac.symm h le
    exact ⟨q,le.trans_lt q⟩
  · have q : N c^5 < 2^103 :=
      G45Large.heavy (a:=c) (b:=-b) (c:=a) (l:=5) (m:=5) (.inl rfl) le_rfl
        s.hc hb s.ha s.bc.symm.neg_right s.ac.symm s.ab.symm.neg_left
        ((add_comm _ _).trans h) le
    exact ⟨le.trans_lt q,q⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem solve (s : Solution a b c 4 5 5) : False := by
  obtain ⟨hb,hc⟩ := bound s
  obtain ⟨j,hj,n,hn,u,v,hl,hu,hv,h,eq⟩ := normalized s hb hc
  exact covered hj hn hl hu hv h a b c s eq (small hb)

end QuartPair
