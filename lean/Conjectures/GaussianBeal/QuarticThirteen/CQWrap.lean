import Conjectures.GaussianBeal.QuarticThirteen.CQCatalog
namespace QuarticOdd.Axis

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem selectCell {b r s n : G} {a : ℕ × ℕ × ℕ} (h : group b r s=true)
    (ha : a∈series r s) (hn : n∈disk r s) : cell b r s a n = true := by
  unfold group at h
  rw [List.all_eq_true] at h
  exact List.all_eq_true.mp (h a ha) n hn

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cellTest {b c n r s : G} {i j l : ℕ} (ne : b≠0) (hr : 0≤c.re) (hi : 0≤c.im)
    (hc : 2≤N c) (hm : N c≤31066) (h4 : N b^4≤4*N c) (hd : b^2 ∣ 4*c)
    (e : c=n*r^i*s^j*3^l) (test : cell b r s (i,j,l) n=true) : inspect b n c l=true := by
  unfold cell at test
  dsimp only at test
  rw [←e,if_pos ⟨hr,hi,hc,hm,h4⟩,divisibility (pow_ne_zero 2 ne) hd] at test
  exact test

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem dataTest {b : G} (rb : Reg b)
    (h : N b ≤ 18) (test : ∀ w ∈ catalog, group w.1 w.2.1 w.2.2 = true) :
    ∃ r s : G, Valid b r s ∧ group b r s = true := by
  obtain ⟨u,v,m⟩ := covers rb h
  refine ⟨u,v,valid_of ?_,test (b,u,v) m⟩
  exact List.all_eq_true.mp correctFactors (b,u,v) m

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem inspectStep {c p q n r s : G} {i j l : ℕ} {f : Form}
    (ha : f.a=0) (rb : Reg f.b) (h : Tight 6 c f p q)
    (r0 : 0≤c.re) (s0 : 0≤c.im) (cm : 2≤N c) (cz : c≠0) (hm : N c≤31066)
    (v : Valid f.b r s) (cg : group f.b r s=true) (dd : Base f.b r s c n i j l) :
    inspect f.b n c l=true := by
  obtain ⟨h4,_,dc⟩ := bounds h ha rfl hm
  have e := smallNorm h ha rfl cz dd
  have h2 := selectCell cg (inSeries dd cz hm) (inDisk v dd cz e)
  have ne : f.b≠0 := by
    intro h0
    have pr := rb.1
    rw [h0] at pr
    exact (lt_irrefl (0:ℤ)) pr
  exact cellTest ne r0 s0 cm hm h4 dc dd.eq h2

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sufficesTable {c p q : G} {f : Form} (ha : f.a=0) (rb : Reg f.b)
    (h : Tight 6 c f p q) (r0 : 0≤c.re) (s0 : 0≤c.im)
    (cm : 2≤N c) (hc : N c^13<2^194) (cz : c≠0) (hm : N c≤31066)
    (test : ∀ w ∈ catalog, group w.1 w.2.1 w.2.2 = true) : False := by
  have hb := (bounds h ha rfl hm).2.1
  obtain ⟨r,s,v,cg⟩ := dataTest rb hb test
  obtain ⟨n,i,j,l,dd⟩ := base v cz hm
  exact inspect_no h ha rfl cz hc v dd (inspectStep ha rb h r0 s0 cm cz hm v cg dd)
end QuarticOdd.Axis
