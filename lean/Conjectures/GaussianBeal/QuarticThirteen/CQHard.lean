import Conjectures.GaussianBeal.QuarticThirteen.CQGrid
import Conjectures.GaussianBeal.QuarticThirteen.CQSpan
import Conjectures.GaussianBeal.QuarticThirteen.CQWindows
namespace QuarticOdd.Hard
open Code

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Action where
  w : Ray
  i : G
  data : (Ray × ℕ) ⊕ (Windows.Cert × List Grid.Cert)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def grids (c m : G) (f : Form) (w : Ray) :
    List Box → List Grid.Cert → Bool
  | [],[] => true
  | b::bs,z::zs => Grid.check c m f w b z && grids c m f w bs zs
  | _,_ => false

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem grids_mem {c m : G} {f : Form} {w : Ray} (bs : List Box)
    (zs : List Grid.Cert) (h : grids c m f w bs zs=true) :
    ∀ b∈bs, ∃ z, Grid.check c m f w b z=true := by
  induction bs generalizing zs with
  | nil => simp
  | cons b bs ih =>
    cases zs with
    | nil => simp [grids] at h
    | cons z zs =>
      rw [grids,Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|e
      · exact ⟨z,h.1⟩
      · exact ih zs h.2 x e

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def answer (c m : G) (f : Form) (a : Action) : Bool :=
  match a.data with
  | .inl (v,t) => divides m (v.r*a.w.s-v.s*a.w.r) && shut 6 c f v (N m) t
  | .inr (win,gs) => decide (f.a ≠ 0) && Windows.check c f win &&
    grids c m f a.w (Windows.boxes win) gs

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem answer_sound {c m g p q : G} {f : Form} {a : Action}
    (h : Tight 6 c f p q) (hc : N c^13<2^194) (hg : g ≠ 0)
    (e : g*m=c^6) (hl : Lane m f p q a.w)
    (ok : answer c m f a = true) : False := by
  unfold answer at ok
  split at ok
  · rename_i v t he
    obtain ⟨hh,tst⟩ := Bool.and_eq_true_iff.mp ok
    have l := hl.transfer _ _ hh
    have r : m ∣ p*v.s-q*v.r := by
      rw [show p*v.s-q*v.r = -(v.r*q-v.s*p) by ring]
      exact dvd_neg.mpr l
    have z : N g*N m = N c^6 := by rw [←normMul,e,normPow]
    apply shut_ok h hc hg _ z.le tst
    rw [←e]
    exact mul_dvd_mul_left g r
  · rename_i win gs he
    obtain ⟨a0,hg⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hf,hw⟩ := Bool.and_eq_true_iff.mp a0
    obtain ⟨b,hm,hi⟩ := Windows.sound c f p q h.toHit (of_decide_eq_true hf) win hw
    obtain ⟨z,hz⟩ := grids_mem _ _ hg b hm
    exact Grid.sound c m f p q h a.w hl b hi z hz

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def single (c : G) (f : Form) (a : Action) : Bool :=
  divides (c^6) (V f a.w.r a.w.s) &&
    divides c (1-a.i*(3*H f a.w.r a.w.s)) &&
    answer c (c^6) f a

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem single_sound {c p q : G} {f : Form} {a : Action}
    (h : Tight 6 c f p q) (hc : N c^13<2^194) (cz : c≠0)
    (ok : single c f a = true) : False := by
  unfold single at ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨w,t⟩ := Bool.and_eq_true_iff.mp u
  have l := single_ok h.toHit w t
  have h1 := (cop t).of_isCoprime_of_dvd_left (dvd_mul_left _ (3:G))
  have hl : Lane (c^6) f p q a.w := ⟨pow_ne_zero 6 cz,h1.symm.pow_left,l⟩
  exact answer_sound h hc one_ne_zero (one_mul _) hl v

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def triple (c m : G) (f : Form) (as : List Action) : Bool :=
  decide (3*m=c^6) && Lines.covered c f (as.map Action.w) &&
  as.all (fun a => divides (c^6) (V f a.w.r a.w.s) &&
    divides c (1-a.i*H f a.w.r a.w.s) && answer c m f a)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem triple_sound {c m p q : G} {f : Form} (as : List Action)
    (h : Tight 6 c f p q) (hc : N c^13<2^194) (cz : c≠0)
    (ok : triple c m f as = true) : False := by
  unfold triple at ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨w,t⟩ := Bool.and_eq_true_iff.mp u
  have e := of_decide_eq_true w
  obtain ⟨s,hs,hd⟩ := Lines.choose (by decide) h.toHit _ t
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  obtain ⟨dv,uv⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp v a ha)
  obtain ⟨vv,tt⟩ := Bool.and_eq_true_iff.mp dv
  have l := triple_ok h.toHit vv tt hd
  have dm : m ∣ c^6 := by rw [←e];exact dvd_mul_left _ _
  have co := (cop tt).symm.pow_left.of_isCoprime_of_dvd_left dm
  have nz := ne_zero_of_dvd_ne_zero (pow_ne_zero 6 cz) dm
  have hl : Lane m f p q a.w := by
    refine ⟨nz,co,?_⟩
    change c^6 ∣ p*(3*a.w.s)-q*(3*a.w.r) at l
    rw [←e,show p*(3*a.w.s)-q*(3*a.w.r) = 3*(p*a.w.s-q*a.w.r) by ring] at l
    exact (mul_dvd_mul_iff_left (show (3:G)≠0 by decide)).mp l
  exact answer_sound h hc (by decide : (3:G)≠0) e hl uv
end QuarticOdd.Hard
