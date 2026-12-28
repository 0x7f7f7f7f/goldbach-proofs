import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/- The elliptic point used here comes from a short column of a binary
   dodecic. It may be imprimitive. Extract the largest common scaling
   available for the cubic, then construct its second coefficient locally. -/
namespace GKlein.Seeds

abbrev G := GaussianInt

def N (z : G) : ℕ := z.norm.natAbs

private lemma nz {z : G} (h : z ≠ 0) : 0 < N z :=
  Int.natAbs_pos.mpr (mt GaussianInt.norm_eq_zero.mp h)

private lemma small {z p : G} (h : z ≠ 0) (hp : Prime p) : N z < N (p*z) := by
  have h1 : N p ≠ 1 := mt Zsqrtd.norm_eq_one_iff.mp hp.not_isUnit
  have h2 : 1 < N p := by have := nz hp.ne_zero; omega
  have hw : N (p*z) = N p*N z := by rw [N,Zsqrtd.norm_mul,Int.natAbs_mul]; rfl
  rw [hw]
  exact (by simpa using Nat.mul_lt_mul_of_pos_right h2 (nz h))

structure Reduced (c k d x y : G) : Prop where
  kn : k ≠ 0
  scaling : d^3*k = c^2
  equation : y^2 = x^3+c*k^2
  minimal : ∀ p : G, Prime p → p^3 ∣ k → p^2 ∣ x → p^3 ∣ y → False

private lemma reduce (c : G) (hc : c ≠ 0) (k d x y : G)
    (hs : d^3*k = c^2) (he : y^2 = x^3+c*k^2) :
    ∃ t k' d' x' y' : G, Reduced c k' d' x' y' ∧
      t^3*k' = k ∧ t^2*x' = x ∧ t^3*y' = y := by
  induction hw : N k using Nat.strong_induction_on generalizing k d x y with
  | ind m ih =>
    have h0 : k ≠ 0 := right_ne_zero_of_mul (show d^3*k ≠ 0 by rw [hs]; exact pow_ne_zero 2 hc)
    by_cases hmin : ∀ p : G, Prime p → p^3 ∣ k → p^2 ∣ x → p^3 ∣ y → False
    · exact ⟨1,k,d,x,y,⟨h0,hs,he,hmin⟩,by simp,by simp,by simp⟩
    push Not at hmin
    obtain ⟨p,hp,⟨k',hk⟩,⟨x',hx⟩,⟨y',hy⟩,_⟩ := hmin
    subst k x y
    have hk0 := right_ne_zero_of_mul h0
    have lt : N k' < m := by
      rw [← hw,show p^3*k'=p*(p*(p*k')) by ring]
      exact (small hk0 hp).trans ((small (mul_ne_zero hp.ne_zero hk0) hp).trans
        (small (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hk0)) hp))
    have hs' : (d*p)^3*k' = c^2 := by linear_combination hs
    have he' : y'^2 = x'^3+c*k'^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 6 hp.ne_zero)
      linear_combination he
    obtain ⟨t,j,a,b,e,h,hj,hb,he⟩ := ih _ lt k' (d*p) x' y' hs' he' rfl
    exact ⟨p*t,j,a,b,e,h,by rw [mul_pow,mul_assoc,hj],
      by rw [mul_pow,mul_assoc,hb],by rw [mul_pow,mul_assoc,he]⟩

private lemma raise {p z : G} {a n : ℕ} (hp : Prime p) (hz : p^a ∣ z)
    (hh : p^(a*n+1) ∣ z^n) : p^(a+1) ∣ z := by
  obtain ⟨t,rfl⟩ := hz
  rw [mul_pow, ← pow_mul, pow_succ] at hh
  have ht := hp.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hh)
  rw [pow_succ]
  exact mul_dvd_mul_left _ ht

private lemma basic {c k d x y p : G} (h : Reduced c k d x y)
    (hp : Prime p) (hk : p ∣ k) (hx : p ∣ x) : p^2 ∣ x ∧ p^2 ∣ y := by
  have hc := hp.dvd_of_dvd_pow (show p ∣ c^2 by
    rw [← h.scaling]; exact dvd_mul_of_dvd_right hk _)
  have hc4 : p^4 ∣ c*k^2 := by
    by_cases hd : p ∣ d
    · have hc2 : p^2 ∣ c := by
        apply raise (a:=1) (n:=2) hp (by simpa)
        rw [← h.scaling]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 3) _
      rw [show 4=2+2 by decide,pow_add]
      exact mul_dvd_mul hc2 (pow_dvd_pow_of_dvd hk 2)
    · have hk2 := ((hp.coprime_iff_not_dvd.mpr hd).pow (m:=2) (n:=3)).dvd_of_dvd_mul_left
          (show p^2 ∣ d^3*k by rw [h.scaling]; exact pow_dvd_pow_of_dvd hc 2)
      rw [show p^4=(p^2)^2 by ring]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hk2 2) _
  have hy2 : p^2 ∣ y^2 := by
    rw [h.equation]
    exact dvd_add ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hx 3))
      ((pow_dvd_pow p (by decide : 2 ≤ 4)).trans hc4)
  have hy : p ∣ y := hp.dvd_of_dvd_pow ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hy2)
  have hyy : p^2 ∣ y := by
    apply raise (a:=1) (n:=2) hp (by simpa)
    rw [h.equation]
    exact dvd_add (pow_dvd_pow_of_dvd hx 3) ((pow_dvd_pow p (by decide : 3 ≤ 4)).trans hc4)
  refine ⟨?_,hyy⟩
  apply raise (a:=1) (n:=3) hp (by simpa)
  rw [show x^3=y^2-c*k^2 by linear_combination -h.equation]
  exact dvd_sub (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hyy 2) hc4

private lemma deeper {c k d x y p : G} (h : Reduced c k d x y)
    (hp : Prime p) (hk : p^2 ∣ k) (hx : p ∣ x) :
    ¬p^3 ∣ k ∧ p^2 ∣ x ∧ p^3 ∣ y ∧ p^7 ∣ c*k^2 := by
  have hk' := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hk
  obtain ⟨hx2,hy2⟩ := basic h hp hk' hx
  have hc := hp.dvd_of_dvd_pow (show p ∣ c^2 by
    rw [← h.scaling]; exact dvd_mul_of_dvd_right hk' _)
  have hk4 : p^4 ∣ k^2 := by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hk 2
  have hx6 : p^6 ∣ x^3 := by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hx2 3
  have hy3 : p^3 ∣ y := by
    apply raise (a:=2) (n:=2) hp hy2
    rw [h.equation]
    exact dvd_add ((pow_dvd_pow p (by decide : 5 ≤ 6)).trans hx6)
      (by rw [show 2*2+1=1+4 by decide,pow_add,pow_one];exact mul_dvd_mul hc hk4)
  have h3 : ¬p^3 ∣ k := fun hh => h.minimal p hp hh hx2 hy3
  refine ⟨h3,hx2,hy3,?_⟩
  have hc6 : p^6 ∣ c*k^2 := by
    rw [show c*k^2=y^2-x^3 by linear_combination -h.equation]
    exact dvd_sub (by simpa only [← pow_mul] using pow_dvd_pow_of_dvd hy3 2) hx6
  obtain ⟨t,ht⟩ := hk
  have ht0 : ¬p ∣ t := fun ht' => h3 (by rw [ht,pow_succ];exact mul_dvd_mul_left _ ht')
  have hc2 : p^2 ∣ c := by
    rw [ht,mul_pow,← pow_mul,show c*(p^(2*2)*t^2) = p^4*(c*t^2) by ring,
      show 6=4+2 by decide,pow_add] at hc6
    exact ((hp.coprime_iff_not_dvd.mpr ht0).pow (m:=2) (n:=2)).dvd_of_dvd_mul_right
      ((mul_dvd_mul_iff_left (pow_ne_zero 4 hp.ne_zero)).mp hc6)
  have hd : p ∣ d := by
    have h4 := pow_dvd_pow_of_dvd hc2 2
    rw [←pow_mul,←h.scaling,ht,show d^3*(p^2*t)=p^2*(d^3*t) by ring,
      show 2*2=2+2 by decide,pow_add] at h4
    have hd' := (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp h4
    exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd ((dvd_pow_self p
      (by decide : 2 ≠ 0)).trans hd')).resolve_right ht0)
  have hc3 : p^3 ∣ c := by
    apply raise (a:=2) (n:=2) hp hc2
    rw [←h.scaling,show 2*2+1=3+2 by decide,pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hd 3) ⟨t,ht⟩
  rw [show 7=3+4 by decide,pow_add]
  exact mul_dvd_mul hc3 hk4

private def Good (x y t b : G) : Prop :=
  t ∣ b^2 - x ∧ t^2 ∣ b^3 - 3*b*x + 2*y

private lemma first {t x y : G} (h : IsCoprime t x) (he : t^2 ∣ y^2 - x^3) :
    ∃ b, Good x y t b := by
  obtain ⟨c,hc⟩ := he
  obtain ⟨u,v,huv⟩ := (id h)
  let b := v*y
  have hb : x*b - y = t*(-u*y) := by
    unfold b
    linear_combination y*huv
  refine ⟨b, (h.pow_right (n:=2)).dvd_of_dvd_mul_left ?_,
    (h.pow (m:=2) (n:=3)).dvd_of_dvd_mul_left ?_⟩
  · refine ⟨(-u*y)*(x*b+y) + t*c,?_⟩
    linear_combination (x*b+y)*hb + hc
  · refine ⟨(-u*y)^2*(x*b+2*y)+(3*x*b-2*y)*c,?_⟩
    linear_combination (x*b+2*y)*(x*b-y+t*(-u*y))*hb + (3*x*b-2*y)*hc

private lemma second {p x y : G} (hp : Prime p) (hx : p^2 ∣ x) (hy : p^3 ∣ y)
    (he : p^7 ∣ y^2 - x^3) : ∃ b, Good x y (p^2) b := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  have hd : p ∣ s^2-r^3 := by
    rw [show 7=6+1 by decide,pow_succ,
      show (p^3*s)^2-(p^2*r)^3=p^6*(s^2-r^3) by ring] at he
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp he
  obtain ⟨a,ta⟩ : ∃ a : G, p ∣ a^3-3*a*r+2*s := by
    by_cases hr : p ∣ r
    · have hs := hp.dvd_of_dvd_pow (show p ∣ s^2 by
        rw [← sub_add_cancel (s^2) (r^3)]
        exact dvd_add hd (dvd_pow hr (by decide)))
      exact ⟨0,by simpa using dvd_mul_of_dvd_right hs 2⟩
    have h := hp.coprime_iff_not_dvd.mpr hr
    obtain ⟨u,v,huv⟩ := (id h)
    let a := v*s
    have ha : r*a - s = p*(-u*s) := by
      unfold a
      linear_combination s*huv
    refine ⟨a,(h.pow_right (n:=3)).dvd_of_dvd_mul_left ?_⟩
    obtain ⟨c,hc⟩ := hd
    refine ⟨p*(-u*s)^2*(r*a+2*s)+(3*r*a-2*s)*c,?_⟩
    linear_combination (r*a+2*s)*(r*a-s+p*(-u*s))*ha + (3*r*a-2*s)*hc
  obtain ⟨q,hq⟩ := ta
  exact ⟨p*a,⟨a^2-r,by ring⟩,⟨q,by linear_combination p^3*hq⟩⟩

private lemma lift {a b t x y : G} (h : Good x y t a) (hb : t^2 ∣ b-a) :
    Good x y t b := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  obtain ⟨k,hk⟩ := hb
  exact ⟨⟨i+t*k*(b+a),by linear_combination hi + (b+a)*hk⟩,
    ⟨j+k*(b^2+b*a+a^2-3*x),by linear_combination hj + (b^2+b*a+a^2-3*x)*hk⟩⟩

private lemma combine {a b t w x y : G} (h : Good x y t a) (g : Good x y w b)
    (hc : IsCoprime t w) : ∃ z, Good x y (t*w) z := by
  obtain ⟨u,v,huv⟩ := hc.pow (m:=2) (n:=2)
  let z := u*t^2*b+v*w^2*a
  have h1 := lift h (show t^2 ∣ z-a from ⟨u*(b-a),by
    unfold z; linear_combination a*huv⟩)
  have h2 := lift g (show w^2 ∣ z-b from ⟨v*(a-b),by
    unfold z; linear_combination b*huv⟩)
  exact ⟨z,hc.mul_dvd h1.1 h2.1,by rw [mul_pow];exact hc.pow.mul_dvd h1.2 h2.2⟩

private lemma glue {c k d x y : G} (h : Reduced c k d x y)
    (t : G) (ht : t ∣ k) : ∃ b, Good x y t b := by
  induction hw : N t using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    have ht0 := ne_zero_of_dvd_ne_zero h.kn ht
    by_cases hc : IsCoprime t x
    · apply first hc
      rw [show y^2-x^3=c*k^2 by linear_combination h.equation]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht 2) _
    obtain ⟨p,hp,hpt,hpx⟩ : ∃ p : G, Prime p ∧ p ∣ t ∧ p ∣ x := by
      by_contra! H
      exact hc (isCoprime_of_prime_dvd (fun h => ht0 h.1) H)
    have hpk := hpt.trans ht
    by_cases h2 : p^2 ∣ t
    · obtain ⟨h3,hx,hy,he⟩ := deeper h hp (h2.trans ht) hpx
      obtain ⟨a,ha⟩ := second hp hx hy
        (by rw [show y^2-x^3=c*k^2 by linear_combination h.equation]; exact he)
      obtain ⟨w,hw'⟩ := h2
      subst t
      have hw0 := right_ne_zero_of_mul ht0
      have hc : IsCoprime (p^2) w := by
        apply IsCoprime.pow_left
        apply hp.coprime_iff_not_dvd.mpr
        exact fun h => h3 ((show p^3 ∣ p^2*w by rw [pow_succ];exact mul_dvd_mul_left _ h).trans ht)
      have lt : N w < m := by
        rw [←hw,sq,mul_assoc]
        exact (small hw0 hp).trans (small (mul_ne_zero hp.ne_zero hw0) hp)
      obtain ⟨b,hb⟩ := ih _ lt w ((dvd_mul_left w (p^2)).trans ht) rfl
      exact combine ha hb hc
    · obtain ⟨_,hy⟩ := basic h hp hpk hpx
      have ha : Good x y p 0 := by
        constructor
        · simpa using hpx
        · simpa using dvd_mul_of_dvd_right hy 2
      obtain ⟨w,hw'⟩ := hpt
      subst t
      have hc : IsCoprime p w := hp.coprime_iff_not_dvd.mpr fun h =>
        h2 (by rw [sq];exact mul_dvd_mul_left _ h)
      have lt : N w < m := by
        rw [←hw]
        exact small (right_ne_zero_of_mul ht0) hp
      obtain ⟨b,hb⟩ := ih _ lt w ((dvd_mul_left w p).trans ht) rfl
      exact combine ha hb hc

/-- The scale removed from the binary cubic seed carries every prime
power admissible in the value and its Hessian. -/
private lemma primitive_scale {c k d r s : G} (h : Reduced c k d r s)
    (p t : G) (n : ℕ) (hp : Prime p) (hk : p^(3*n) ∣ t^3*k)
    (hr : p^(2*n) ∣ t^2*r) : p^n ∣ t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hpt : p ∣ t := by
      by_contra hn
      have cop := hp.coprime_iff_not_dvd.mpr hn
      have hk' : p^3 ∣ k := (cop.pow (m:=3) (n:=3)).dvd_of_dvd_mul_left
        ((pow_dvd_pow _ (by omega : 3 ≤ 3*(n+1))).trans hk)
      have hr' : p^2 ∣ r := (cop.pow (m:=2) (n:=2)).dvd_of_dvd_mul_left
        ((pow_dvd_pow _ (by omega : 2 ≤ 2*(n+1))).trans hr)
      have hs : p^6 ∣ s^2 := by
        rw [h.equation]
        apply dvd_add
        · simpa only [←pow_mul] using pow_dvd_pow_of_dvd hr' 3
        · exact dvd_mul_of_dvd_right (by simpa only [←pow_mul] using pow_dvd_pow_of_dvd hk' 2) _
      have hs' := (basic h hp ((dvd_pow_self p (by decide : 3≠0)).trans hk')
        ((dvd_pow_self p (by decide : 2≠0)).trans hr')).2
      exact h.minimal p hp hk' hr' (raise (a:=2) (n:=2) hp hs'
        ((pow_dvd_pow p (by decide : 2*2+1 ≤ 6)).trans hs))
    obtain ⟨u,rfl⟩ := hpt
    rw [Nat.mul_succ,add_comm (3*n),pow_add,mul_pow,mul_assoc] at hk
    rw [Nat.mul_succ,add_comm (2*n),pow_add,mul_pow,mul_assoc] at hr
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u
      ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hk)
      ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hr))

theorem seed {c x y : G} (hc : c ≠ 0) (he : y^2=x^3+c^5) :
    ∃ k b l e t : G, k ≠ 0 ∧ t^3*k=c^2 ∧ t^2*(b^2-k*l)=x ∧
      t^3*(2*b^3-3*k*b*l+k^2*e)=2*y ∧
      (k*e)^2-6*k*b*l*e+4*k*l^3+4*b^3*e-3*(b*l)^2=4*c ∧
      ∀ (p : G) (n : ℕ), Prime p → p^(3*n) ∣ c^2 → p^(2*n) ∣ x → p^n ∣ t := by
  obtain ⟨t,k,d,r,s,h,ht,hx,hy⟩ := reduce c hc (c^2) 1 x y (by ring)
    (by linear_combination he)
  obtain ⟨b,⟨l,hl⟩,⟨e,he'⟩⟩ := glue h k dvd_rfl
  have hu : 2*b^3-3*k*b*l+k^2*e=2*s := by
    linear_combination 3*b*hl - he'
  have hm : b^2-k*l=r := by linear_combination hl
  refine ⟨k,b,l,e,t,h.kn,ht,by rw [hm,hx],by rw [hu,mul_left_comm,hy],?_,?_⟩
  case refine_2 =>
    intro p n hp h1 h2
    rw [← ht] at h1
    rw [← hx] at h2
    exact primitive_scale h p t n hp h1 h2
  apply mul_left_cancel₀ (pow_ne_zero 2 h.kn)
  calc
    _ = (2*b^3-3*k*b*l+k^2*e)^2-4*(b^2-k*l)^3 := by ring
    _ = _ := by rw [hu,hm];linear_combination 4*h.equation

end GKlein.Seeds
