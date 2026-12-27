import Conjectures.GaussianBeal.QuarticThirteen.CQBaseGrid
namespace QuarticOdd.Lines

variable {c p q : G} {f : Form}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def sm (n : ℕ) (x : G) : Bool :=
  decide ((n : ℤ) ∣ x.re ∧ (n : ℤ) ∣ x.im)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem sm_ok (n : ℕ) (x : G) : sm n x = true ↔ (n : G) ∣ x := by
  rw [sm, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨⟨u,v⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [hu,hv]
  · rintro ⟨z,rfl⟩
    constructor
    · exact ⟨z.re, by simp⟩
    · exact ⟨z.im, by simp⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def residues : List G :=
  [⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨1,0⟩,⟨1,1⟩,⟨1,2⟩,⟨2,0⟩,⟨2,1⟩,⟨2,2⟩]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem reduce (p : G) : ∃ x ∈ residues, ∃ u : G, p = x + 3*u := by
  refine ⟨⟨p.re % 3, p.im % 3⟩, ?_, ⟨p.re / 3, p.im / 3⟩, ?_⟩
  · have hr : p.re % 3 = 0 ∨ p.re % 3 = 1 ∨ p.re % 3 = 2 := by omega
    have hi : p.im % 3 = 0 ∨ p.im % 3 = 1 ∨ p.im % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> rcases hi with hi | hi | hi <;>
      rw [hr, hi] <;> decide
  · apply Zsqrtd.ext <;> simp <;> omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem cubic_step (f : Form) (x y u v : G) :
    (9:G) ∣ V f (x+3*u) (y+3*v) - V f x y := by
  refine ⟨f.a*(u*x^2 + 3*u^2*x + 3*u^3) +
    f.b*(x^2*v + 2*x*u*y + 6*x*u*v + 3*u^2*y + 9*u^2*v) +
    f.d*(y^2*u + 2*y*v*x + 6*y*v*u + 3*v^2*x + 9*v^2*u) +
    f.e*(v*y^2 + 3*v^2*y + 3*v^3), ?_⟩
  unfold V
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem hessian_step (f : Form) (x y u v : G) :
    (3:G) ∣ H f (x+3*u) (y+3*v) - H f x y := by
  refine ⟨(f.b^2-f.a*f.d)*(2*x*u+3*u^2) +
    (f.b*f.d-f.a*f.e)*(x*v+y*u+3*u*v) +
    (f.d^2-f.b*f.e)*(2*y*v+3*v^2), ?_⟩
  unfold H
  ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def dirs : List Ray := ⟨1,0⟩::residues.map fun z => ⟨z,1⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem normal (h : IsCoprime p q) :
    ∃ w ∈ dirs, ∃ u m n : G, IsCoprime u 3 ∧ p=u*w.r+3*m ∧ q=u*w.s+3*n := by
  by_cases e : (3:G) ∣ q
  · obtain ⟨y,hy⟩ := e
    exact ⟨⟨1,0⟩,List.mem_cons_self,p,0,y,h.of_isCoprime_of_dvd_right ⟨y,hy⟩,by simp,by simpa⟩
  have hq := (Axis.three.coprime_iff_not_dvd.mpr e).symm
  obtain ⟨a,b,hb⟩ := hq
  obtain ⟨z,hz,v,hv⟩ := reduce (p*a)
  refine ⟨⟨z,1⟩,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩),
    q,p*b+q*v,0,⟨a,b,hb⟩,?_,by simp⟩
  change p=q*z+3*(p*b+q*v)
  linear_combination q*hv - p*hb

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def covers (f : Form) (ws : List Ray) (x : Ray) : Bool :=
  !sm 9 (V f x.r x.s) || sm 3 (H f x.r x.s) ||
    ws.any (fun w => sm 3 (x.r*w.s-x.s*w.r))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def covered (c : G) (f : Form) (ws : List Ray) : Bool :=
  sm 3 c && dirs.all (covers f ws)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem choose {k : ℕ} (hk : 2≤k) (h : Hit k c f p q) (ws : List Ray)
    (test : covered c f ws = true) : ∃ w ∈ ws, (3:G) ∣ p*w.s-q*w.r := by
  obtain ⟨h3,hd⟩ := Bool.and_eq_true_iff.mp test
  have hc : (3:G)∣c := (sm_ok _ _).mp h3
  obtain ⟨x,hx,u,m,n,hu,ep,eq⟩ := normal h.prim
  have ht := List.all_eq_true.mp hd x hx
  have h9 : (9:G) ∣ V f p q := by
    rw [h.value]
    apply dvd_neg.mpr
    rw [show (9:G) = 3^2 by norm_num]
    exact (pow_dvd_pow_of_dvd hc 2).trans (pow_dvd_pow _ hk)
  have hv : sm 9 (V f x.r x.s) = true := by
    apply (sm_ok _ _).mpr
    rw [ep,eq] at h9
    have r := dvd_sub h9 (cubic_step f (u*x.r) (u*x.s) m n)
    rw [sub_sub_cancel] at r
    rw [show V f (u*x.r) (u*x.s)=u^3*V f x.r x.s by unfold V;ring] at r
    have cop : IsCoprime (9:G) (u^3) := by
      rw [show (9:G)=3^2 by norm_num]
      exact hu.symm.pow_left.pow_right
    exact cop.dvd_of_dvd_mul_left r
  have hn : sm 3 (H f x.r x.s) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have t : (3:G) ∣ H f (u*x.r) (u*x.s) := by
      rw [show H f (u*x.r) (u*x.s)=u^2*H f x.r x.s by unfold H;ring]
      exact dvd_mul_of_dvd_right ((sm_ok _ _).mp e) _
    have d := dvd_add (hessian_step f (u*x.r) (u*x.s) m n) t
    rw [sub_add_cancel,←ep,←eq] at d
    exact Axis.three.not_unit (h.cop.isUnit_of_dvd' d hc)
  unfold covers at ht
  rw [hv,hn] at ht
  change (ws.any fun w => sm 3 (x.r*w.s-x.s*w.r))=true at ht
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp ht
  refine ⟨w,hw,?_⟩
  rw [ep,eq,show (u*x.r+3*m)*w.s-(u*x.s+3*n)*w.r =
      u*(x.r*w.s-x.s*w.r)+3*(m*w.s-n*w.r) by ring]
  exact dvd_add (dvd_mul_of_dvd_right ((sm_ok _ _).mp he) _) (dvd_mul_right _ _)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem zero {k : ℕ} (hk : 2≤k) (h : Hit k c f p q) (test : covered c f [] = true) : False := by
  obtain ⟨w,hw,_⟩ := choose hk h [] test
  exact List.not_mem_nil hw
end QuarticOdd.Lines
