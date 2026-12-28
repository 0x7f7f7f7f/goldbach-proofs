import Conjectures.GaussianBeal.KleinFull.Metric

/- The degenerate binary cubic gives a product U²V = W⁵.  We split off only
   four fixed primes, grouping all other factors into fifth powers. -/
namespace GKlein.Cub.AtZero
open GKlein.Cub.Metric

def exceptional : List G := [dy, 3, rt, lf]

private lemma primeN {p : G} (h : (N p).Prime) : Prime p := by
  apply irreducible_iff_prime.mp
  refine ⟨fun e => h.ne_one (Zsqrtd.norm_eq_one_iff.mpr e), ?_⟩
  intro a b hab
  have he : N p = N a * N b := hab ▸ nm _ _
  by_cases ha : N a = 1
  · exact .inl (Zsqrtd.norm_eq_one_iff.mp ha)
  right
  have hh := (h.eq_one_or_self_of_dvd _ (show N a ∣ N p from ⟨_, he⟩)).resolve_left ha
  rw [hh] at he
  exact Zsqrtd.norm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left h.pos
    (show N p*N b=N p*1 by rw [mul_one]; exact he.symm))

private lemma prime3 : Prime (3:G) := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply irreducible_iff_prime.mp
  by_contra h
  obtain ⟨i,j,ij⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible 3 (by simpa using h)
  have hi : i ≤ 1 := by nlinarith [Nat.zero_le (j^2)]
  have hj : j ≤ 1 := by nlinarith [Nat.zero_le (i^2)]
  interval_cases i <;> interval_cases j <;> norm_num at ij

private lemma primes : ∀ p ∈ exceptional, Prime p := by
  intro p hp
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact primeN (show Nat.Prime 2 by decide)
  · exact prime3
  · exact primeN (show Nat.Prime 5 by decide)
  · exact primeN (show Nat.Prime 5 by decide)

def Supported (l : List G) (u v : G) : Prop :=
  ∀ p : G, Prime p → p ∣ u → p ∣ v → ∃ d ∈ l, p ∣ d

private lemma support {u v c x : G} (b : Bound c x)
    (e : u^2*v=(2*c)^5) (d : u-v=6*x) : Supported exceptional u v := by
  intro p hp hu hv
  by_cases p2 : p ∣ 2
  · refine ⟨dy,by simp [exceptional],hp.dvd_of_dvd_pow (n:=2) ?_⟩
    rw [show dy^2=2*(⟨0,1⟩:G) by decide]
    exact dvd_mul_of_dvd_left p2 _
  by_cases p3 : p ∣ 3
  · exact ⟨3,by simp [exceptional],p3⟩
  have pc := (hp.dvd_or_dvd (hp.dvd_of_dvd_pow (show p ∣ (2*c)^5 by
    rw [← e]; exact dvd_mul_of_dvd_right hv _))).resolve_left p2
  have px := (hp.dvd_or_dvd (show p ∣ 6*x by rw [← d]; exact dvd_sub hu hv)).resolve_left
    (show ¬p ∣ 6 by rw [show (6:G)=2*3 by decide]; exact hp.not_dvd_mul p2 p3)
  by_contra hn
  have no : ∀ z ∈ exceptional, ¬z ∣ p :=
    fun z hz he => hn ⟨z,hz,((primes z hz).associated_of_dvd hp he).symm.dvd⟩
  exact hp.not_isUnit ((b.clean p ⟨pc,hp.coprime_iff_not_dvd.mpr p3,
    .inl (no dy (by simp [exceptional])), .inl (no rt (by simp [exceptional])),
    .inl (no lf (by simp [exceptional]))⟩).symm.isUnit_of_dvd px)

structure Base where
  a : G
  b : G
  c : G

def step (p : G) (i : ℕ) (t : Base) : Base :=
  ⟨p^i*t.a,p^((10-2*i) % 5)*t.b,p^((2*i+4)/5)*t.c⟩

def bases : List G → List Base
  | [] => [⟨1,1,1⟩]
  | p::l => (List.range 5).flatMap fun i => (bases l).map (step p i)

private lemma unit5 (u : Gˣ) : (u:G)^5=(u:G) := by
  have h := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  rw [GaussianInt.natAbs_norm_eq] at h
  generalize (u:G) = z at *
  have hr : z.re.natAbs ≤ 1 := by nlinarith [Nat.zero_le (z.im.natAbs*z.im.natAbs)]
  have hi : z.im.natAbs ≤ 1 := by nlinarith [Nat.zero_le (z.re.natAbs*z.re.natAbs)]
  obtain ⟨a,b⟩ := z
  change a.natAbs ≤ 1 at hr
  change b.natAbs ≤ 1 at hi
  have : -1 ≤ a := by omega
  have : a ≤ 1 := by omega
  have : -1 ≤ b := by omega
  have : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> first | decide | contradiction

private lemma pow5_inj {x y : G} (h : x^5=y^5) : x=y := by
  by_cases hx : x=0
  · rw [hx,zero_pow (by decide)] at h
    rw [hx,show y=0 from by_contra fun hy => pow_ne_zero 5 hy h.symm]
  have hxy : Associated x y := dvd_dvd_iff_associated.mp
    ⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 5≠0)).mp (dvd_of_eq h),
     (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 5≠0)).mp (dvd_of_eq h.symm)⟩
  obtain ⟨u,rfl⟩ := hxy
  rw [mul_pow,unit5] at h
  have hu : (u:G)=1 := mul_left_cancel₀ (pow_ne_zero 5 hx) (h.symm.trans (mul_one _).symm)
  rw [hu,mul_one]

private lemma fifth {u v c : G} (h : u*v=c^5) (cop : IsCoprime u v) :
    ∃ r : G, u=r^5 := by
  obtain ⟨r,t,ht⟩ := exists_associated_pow_of_mul_eq_pow' cop h
  exact ⟨r*t,by rw [mul_pow,unit5,ht]⟩

private lemma primitive {u v c : G} (hc : c ≠ 0) (h : u^2*v=c^5)
    (cop : IsCoprime u v) : ∃ r s : G, u=r^5 ∧ v=s^5 ∧ c=r^2*s := by
  obtain ⟨t,ht⟩ := fifth h cop.pow_left
  obtain ⟨s,hs⟩ := fifth ((mul_comm v _).trans h) cop.pow_left.symm
  have hu : u ≠ 0 := by intro he; rw [he] at h; exact pow_ne_zero 5 hc (by simpa using h.symm)
  have hw : u ∣ t^3 := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [ht,←pow_mul]
    exact pow_dvd_pow _ (by decide)
  obtain ⟨r,hr⟩ := hw
  have he : u=r^5 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    rw [←mul_pow,←hr,←pow_succ,←pow_mul,show 5+1=2*3 by decide,pow_mul,ht]
    ring
  refine ⟨r,s,he,hs,pow5_inj ?_⟩
  rw [←h,he,hs];ring

set_option maxHeartbeats 1500000 in
private lemma factors (l : List G) (hl : ∀ p ∈ l, Prime p) {u v c : G}
    (hc : c ≠ 0) (h : u^2*v=c^5) (f : Supported l u v) :
    ∃ t ∈ bases l, ∃ r s : G, u=t.a*r^5 ∧ v=t.b*s^5 ∧ c=t.c*r^2*s := by
  induction l generalizing u v c with
  | nil =>
    have hn : u^2*v ≠ 0 := h.symm ▸ pow_ne_zero 5 hc
    have cop : IsCoprime u v := by
      apply isCoprime_of_prime_dvd (fun he => right_ne_zero_of_mul hn he.2)
      intro p hp hu hv
      obtain ⟨d,hd,_⟩ := f p hp hu hv
      contradiction
    obtain ⟨r,s,hr,hs,hc'⟩ := primitive hc h cop
    exact ⟨⟨1,1,1⟩,by simp [bases],r,s,by simpa using hr,by simpa using hs,by simpa using hc'⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    have hn : u^2*v ≠ 0 := h.symm ▸ pow_ne_zero 5 hc
    have hu : u ≠ 0 := by intro he; simp [he] at hn
    have hv := right_ne_zero_of_mul hn
    have he := congrArg (multiplicity p) h
    rw [multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp hn),
      multiplicity_pow hp,multiplicity_pow hp] at he
    let m := multiplicity p u
    let n := multiplicity p v
    let k := multiplicity p c
    change 2*m+n=5*k at he
    obtain ⟨a,ha,hpa⟩ := (FiniteMultiplicity.of_prime_left hp hu).exists_eq_pow_mul_and_not_dvd
    obtain ⟨b,hb,_⟩ := (FiniteMultiplicity.of_prime_left hp hv).exists_eq_pow_mul_and_not_dvd
    obtain ⟨w,hw,_⟩ := (FiniteMultiplicity.of_prime_left hp hc).exists_eq_pow_mul_and_not_dvd
    change u=p^m*a at ha
    change v=p^n*b at hb
    change c=p^k*w at hw
    have hw0 : w≠0 := right_ne_zero_of_mul (hw ▸ hc : p^k*w ≠ 0)
    have h' : a^2*b=w^5 := by
      apply mul_left_cancel₀ (pow_ne_zero (5*k) hp.ne_zero)
      calc
        _ = (p^m*a)^2*(p^n*b) := by
          rw [←he,pow_add,show 2*m=m*2 from Nat.mul_comm _ _,pow_mul]; ring
        _ = (p^k*w)^5 := by rw [←ha,←hb,←hw,h]
        _ = _ := by rw [mul_pow,←pow_mul,show k*5=5*k from Nat.mul_comm _ _]
    have f' : Supported l a b := by
      intro z hz za zb
      obtain ⟨d,hd,zd⟩ := f z hz (ha.symm ▸ dvd_mul_of_dvd_right za (p^m))
        (hb.symm ▸ dvd_mul_of_dvd_right zb (p^n))
      rcases List.mem_cons.mp hd with rfl|hl'
      · exact (hpa ((hz.associated_of_dvd hp zd).symm.dvd.trans za)).elim
      exact ⟨d,hl',zd⟩
    obtain ⟨t,ht,r,s,hr,hs,hw'⟩ := ih (fun z hz => hl z (by simp [hz])) hw0 h' f'
    let i := m % 5
    have hi : i < 5 := Nat.mod_lt m (by decide)
    have hm : m=i+m/5*5 := by dsimp [i];omega
    have hn : n=(10-2*i) % 5+n/5*5 := by dsimp [i];omega
    have hk : k=(2*i+4)/5 + (m/5)*2 + n/5 := by dsimp [i];omega
    refine ⟨step p i t,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,
      p^(m/5)*r,p^(n/5)*s,?_,?_,?_⟩
    · rw [ha,hr,show p^m = p^i*(p^(m/5))^5 by rw [←pow_mul,←pow_add,←hm]]
      dsimp only [step];ring
    · rw [hb,hs,show p^n = p^((10-2*i) % 5)*(p^(n/5))^5 by rw [←pow_mul,←pow_add,←hn]]
      dsimp only [step];ring
    · rw [hw,hw',hk,pow_add,pow_add,pow_mul]
      dsimp only [step];ring

private theorem height {u v c x : G} (b : Bound c x) (h : u^2*v=(2*c)^5)
    (e : u-v=6*x) : N u ≤ 504000^2 ∧ N v ≤ 504000^2 := by
  have hc : ‖(c:ℂ)‖ ≤ 570 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [←Least.castN]; exact_mod_cast b.cc
  have hx : ‖(x:ℂ)‖ ≤ 63000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [←Least.castN]; exact_mod_cast b.xx
  have vv := congrArg (fun z : G => ‖(z:ℂ)‖) h
  simp only [map_mul,map_pow,map_ofNat,norm_pow,norm_mul] at vv
  have hv : ‖(u:ℂ)‖ ≤ 126000 ∨ ‖(v:ℂ)‖ ≤ 126000 := by
    by_contra! hh
    have hh₁ : (126000:ℝ)^2*126000 ≤ ‖(u:ℂ)‖^2*‖(v:ℂ)‖ := by
      have := hh.1.le;have := hh.2.le;gcongr
    rw [vv,show ‖(2:ℂ)‖=2 by norm_num] at hh₁
    have hh₂ : (2*‖(c:ℂ)‖)^5 ≤ (2*570:ℝ)^5 := by gcongr
    linarith
  have hq := abs_norm_sub_norm_le (u:ℂ) (v:ℂ)
  rw [←GaussianInt.toComplex_sub,e,GaussianInt.toComplex_mul,norm_mul,
    show ‖((6:G):ℂ)‖=6 by rw [map_ofNat]; norm_num] at hq
  have hu : ‖(u:ℂ)‖ ≤ 504000 := by rcases hv with a|a <;> linarith [le_abs_self (‖(u:ℂ)‖-‖(v:ℂ)‖)]
  have hw : ‖(v:ℂ)‖ ≤ 504000 := by rcases hv with a|a <;> linarith [neg_le_abs (‖(u:ℂ)‖-‖(v:ℂ)‖)]
  constructor
  · apply (Nat.cast_le (α:=ℝ)).mp
    rw [Least.castN,Nat.cast_pow,Nat.cast_ofNat];gcongr
  · apply (Nat.cast_le (α:=ℝ)).mp
    rw [Least.castN,Nat.cast_pow,Nat.cast_ofNat];gcongr

structure Row (t : Base) (r s c x : G) : Prop where
  rn : r ≠ 0
  sn : s ≠ 0
  an : t.a ≠ 0
  bn : t.b ≠ 0
  ur : N (t.a*r^5) ≤ 504000^2
  vs : N (t.b*s^5) ≤ 504000^2
  xdiff : t.a*r^5 - t.b*s^5 = 6*x
  reconst : t.c*r^2*s = 2*c
  even : ∃ u : G, t.a*r^5 = 2*u
  sq : ∃ z : G, 4*(t.a*r^5) - t.b*s^5 = 6*z^2

set_option maxHeartbeats 1200000 in
theorem classify {c x : G} {f : Form} {p q : G} (b : Bound c x)
    (hit : Hit c x f p q) (hz : f.a=0) :
    ∃ t ∈ bases exceptional, ∃ r s : G, Row t r s c x := by
  let v := (4*f.b*f.e-3*f.d^2)*q^2
  let u := 3*x+v
  have hv : u^2*v=4*c^5 := by
    calc
      u^2*v = Disc f*(V f p q)^2 := by
        dsimp only [u,v,V,Disc]
        rw [←hit.hess,H,hz];ring
      _ = _ := by rw [hit.dc,hit.value];ring
  have hh : (2*u)^2*(2*v)=(2*c)^5 := by linear_combination 8*hv
  have hd : 2*u-2*v=6*x := by dsimp [u];ring
  have hn : 2*c ≠ 0 := mul_ne_zero (by decide) ((nz c).mp b.hc)
  have hn' : (2*u)^2*(2*v) ≠ 0 := hh.symm ▸ pow_ne_zero 5 hn
  have hu : 2*u ≠ 0 := by intro he; simp [he] at hn'
  have hw : 2*v ≠ 0 := right_ne_zero_of_mul hn'
  obtain ⟨t,ht,r,s,hr,hs,hc⟩ := factors exceptional primes hn hh (support b hh hd)
  rw [hr] at hu
  rw [hs] at hw
  obtain ⟨bu,bv⟩ := height b hh hd
  refine ⟨t,ht,r,s,⟨?_,?_,left_ne_zero_of_mul hu,left_ne_zero_of_mul hw,?_,?_,?_,
    hc.symm,⟨u,hr.symm⟩,⟨2*f.b*p+f.d*q,?_⟩⟩⟩
  · intro he; simp [he] at hu
  · intro he; simp [he] at hw
  · rwa [←hr]
  · rwa [←hs]
  · rwa [←hr,←hs]
  · rw [←hr,←hs]
    dsimp only [u,v]
    rw [←hit.hess,H,hz];ring

end GKlein.Cub.AtZero
