import Conjectures.GaussianBeal.KleinFull.Cubics
import Conjectures.GaussianBeal.KleinFull.Seeds

namespace GKlein.Cub

private lemma pair_root (u v w : ℂ) (h : u*v=w^3) :
    ∃ j k : ℂ, j^3=u ∧ k^3=v ∧ j*k=w := by
  obtain ⟨j,hj⟩ := IsAlgClosed.exists_pow_nat_eq u (n:=3) (by decide)
  by_cases hj0 : j=0
  · obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq v (n:=3) (by decide)
    have hw : w = 0 := by
      by_contra hn
      exact pow_ne_zero 3 hn (h.symm.trans (by rw [←hj,hj0];norm_num))
    exact ⟨j,k,hj,hk,by rw [hj0,zero_mul,hw]⟩
  · refine ⟨j,w/j,hj,?_,by rw [mul_div_cancel₀ _ hj0]⟩
    rw [div_pow,div_eq_iff (pow_ne_zero 3 hj0),hj,mul_comm,h]

lemma diagonal (a b d e δ : ℂ) (ha : a ≠ 0)
    (hd : (a*e)^2-6*a*b*d*e+4*a*d^3+4*b^3*e-3*(b*d)^2=4*δ^2) :
    ∃ j k l n : ℂ, j*n-k*l = -2*δ ∧
      2*δ*a=j^3-k^3 ∧ 2*δ*b=j^2*l-k^2*n ∧
      2*δ*d=j*l^2-k*n^2 ∧ 2*δ*e=l^3-n^3 := by
  let U := (2*b^3-3*a*b*d+a^2*e)/2
  obtain ⟨j,k,hj,hk,hm⟩ := pair_root (U+δ*a) (U-δ*a) (b^2-a*d)
    (by unfold U;linear_combination a^2/4*hd)
  have h₁ : j^3-k^3=2*δ*a := by linear_combination hj-hk
  have h₂ : j^3+k^3=2*b^3-3*a*b*d+a^2*e := by
    unfold U at hj hk
    linear_combination hj+hk
  refine ⟨j,k,(j*b-k^2)/a,(k*b-j^2)/a,?_,h₁.symm,?_,?_,?_⟩
  · field_simp
    <;> linear_combination -h₁
  · calc
      _ = (j^3-k^3)*b/a := by rw [h₁];field_simp
      _ = _ := by ring
  · calc
      _ = (j^3-k^3)*(b^2-j*k)/a^2 := by rw [h₁,hm];field_simp <;> ring
      _ = _ := by ring
  · calc
      _ = (j^3-k^3)*(b^3-3*b*(j*k)+(j^3+k^3))/a^3 := by
        rw [h₁,hm,h₂]
        field_simp <;> ring
      _ = _ := by ring

private def pol (f : Form) (r s t u : G) : G :=
  f.a*r^2*t+f.b*(r^2*u+2*r*s*t)+f.d*(s^2*t+2*s*r*u)+f.e*s^2*u

private def change (f : Form) (r s t u : G) : Form :=
  ⟨V f r s,pol f r s t u,pol f t u r s,V f t u⟩

private lemma transformed (f : Form) (δ j k l n : ℂ)
    (ha : 2*δ*(f.a:ℂ)=j^3-k^3)
    (hb : 2*δ*(f.b:ℂ)=j^2*l-k^2*n)
    (hd : 2*δ*(f.d:ℂ)=j*l^2-k*n^2)
    (he : 2*δ*(f.e:ℂ)=l^3-n^3) (r s t u : G) :
    2*δ*(pol f r s t u:ℂ) =
      (j*(r:ℂ)+l*(s:ℂ))^2*(j*(t:ℂ)+l*(u:ℂ))-
      (k*(r:ℂ)+n*(s:ℂ))^2*(k*(t:ℂ)+n*(u:ℂ)) := by
  change 2*δ*GaussianInt.toComplex (pol f r s t u) = _
  simp only [pol,map_add,map_mul,map_pow,map_ofNat]
  linear_combination (r:ℂ)^2*t*ha + ((r:ℂ)^2*u+2*(r:ℂ)*s*t)*hb +
    ((s:ℂ)^2*t+2*(s:ℂ)*r*u)*hd + (s:ℂ)^2*u*he

set_option maxHeartbeats 1600000 in
private lemma basis (c : G) (hc : c ≠ 0) (f : Form) (hf : f.a ≠ 0)
    (hdisc : Disc f=4*c) :
    ∃ g : Form, Disc g = 4*c ∧ N (M g)^2 ≤ 4*N c ∧ N g.a^4 ≤ 1024*N c ∧
      Minimal c g ∧ ∀ x y : G, ∃ p q : G, V g p q=V f x y ∧ H g p q=H f x y := by
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq (c:ℂ) (n:=2) (by decide)
  have hn : δ ≠ 0 := by
    intro h
    apply hc
    exact GaussianInt.toComplex_eq_zero.mp (by rw [← hδ,h];norm_num)
  have hdisc' := congrArg GaussianInt.toComplex hdisc
  simp only [Disc,map_add,map_sub,map_mul,map_pow,map_ofNat,←hδ] at hdisc'
  obtain ⟨j,k,l,n,det,ha,hb,hd,he⟩ := diagonal (f.a:ℂ) (f.b:ℂ) (f.d:ℂ) (f.e:ℂ) δ
    (mt GaussianInt.toComplex_eq_zero.mp hf) hdisc'
  have ff := (cubicFacts c δ j k l n hδ hn det f ha hb hd he).2.2
  have ne : j*n-l*k ≠ 0 := by
    rw [mul_comm l k,det]
    exact mul_ne_zero (by norm_num) hn
  obtain ⟨r,s,t,u,hr,hl,hmin⟩ := hermite j l k n ne
  rw [mul_comm l k,det] at hl
  let a := j*(r:ℂ)+l*(s:ℂ)
  let b := k*(r:ℂ)+n*(s:ℂ)
  let v := j*(t:ℂ)+l*(u:ℂ)
  let w := k*(t:ℂ)+n*(u:ℂ)
  let g := change f r s t u
  have det' : a*w-b*v = -2*δ := by
    have hr' := congrArg GaussianInt.toComplex hr
    simp only [map_mul,map_sub,map_one] at hr'
    calc
      _ = (j*n-k*l)*((r:ℂ)*u-(t:ℂ)*s) := by unfold a b v w;ring
      _ = _ := by rw [hr',det,mul_one]
  have ha' : 2*δ*(g.a:ℂ)=a^3-b^3 := (ff r s).2
  have hb' : 2*δ*(g.b:ℂ)=a^2*v-b^2*w := transformed f δ j k l n ha hb hd he r s t u
  have hd' : 2*δ*(g.d:ℂ)=a*v^2-b*w^2 := by
    rw [mul_comm a,mul_comm b]
    exact transformed f δ j k l n ha hb hd he t u r s
  have he' : 2*δ*(g.e:ℂ)=v^3-w^3 := (ff t u).2
  obtain ⟨dg,mg,fg⟩ := cubicFacts c δ a b v w hδ hn det' g ha' hb' hd' he'
  obtain ⟨hma,haa⟩ := estimates c g.a (M g) δ a b hn hδ hl mg ha'.symm
  refine ⟨g,dg,hma,haa,Least.make c g dg δ a b v w hδ hl hmin fg,?_⟩
  intro x y
  let p := u*x-t*y
  let q := r*y-s*x
  have hrx : r*p+t*q=x := by unfold p q;linear_combination x*hr
  have hsy : s*p+u*q=y := by unfold p q;linear_combination y*hr
  have e₁ : a*(p:ℂ)+v*(q:ℂ)=j*(x:ℂ)+l*(y:ℂ) := by
    have h1 := congrArg GaussianInt.toComplex hrx
    have h2 := congrArg GaussianInt.toComplex hsy
    simp only [map_add,map_mul] at h1 h2
    unfold a v
    linear_combination j*h1+l*h2
  have e₂ : b*(p:ℂ)+w*(q:ℂ)=k*(x:ℂ)+n*(y:ℂ) := by
    have h1 := congrArg GaussianInt.toComplex hrx
    have h2 := congrArg GaussianInt.toComplex hsy
    simp only [map_add,map_mul] at h1 h2
    unfold b w
    linear_combination k*h1+n*h2
  refine ⟨p,q,GaussianInt.toComplex_injective ?_,GaussianInt.toComplex_injective ?_⟩
  · apply mul_left_cancel₀ (show 2*δ ≠ 0 by exact mul_ne_zero (by norm_num) hn)
    rw [(fg p q).2,(ff x y).2,e₁,e₂]
  · rw [(fg p q).1,(ff x y).1,e₁,e₂]

theorem classify {c x y : G} (hc : c ≠ 0) (he : y^2=x^3+c^5) :
    ∃ g : Form, ∃ p q : G, Canon g ∧ Hit c x g p q := by
  obtain ⟨k,b,l,e,t,hk,ht,hx,_,hd,hmul⟩ := Seeds.seed hc he
  let f : Form := ⟨k,b,l,e⟩
  obtain ⟨g,dg,hm,ha,hmin,H⟩ := basis c hc f hk hd
  obtain ⟨p,q,hpv,hph⟩ := H 1 0
  have hv : V g (t*p) (t*q) = c^2 := by
    rw [show V g (t*p) (t*q) = t^3*V g p q by unfold V;ring,hpv,←ht]
    simp [V,f]
  have hh : GKlein.Cub.H g (t*p) (t*q) = x := by
    rw [show GKlein.Cub.H g (t*p) (t*q) = t^2*GKlein.Cub.H g p q by
        unfold GKlein.Cub.H;ring,hph,←hx]
    simp [GKlein.Cub.H,f,M]
  refine normalize (x:=x) c g (t*p) (t*q) (Int.natAbs_pos.mpr (mt GaussianInt.norm_eq_zero.mp hc))
    ⟨dg,hm,ha,hv,hh,hmin,?_⟩
  intro l i hl h₁ h₂
  have h := hmul l i hl h₁ h₂
  exact ⟨dvd_mul_of_dvd_left h _,dvd_mul_of_dvd_left h _⟩

end GKlein.Cub
