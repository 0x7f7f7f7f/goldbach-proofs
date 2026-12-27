import Conjectures.GaussianBeal.CubesFive.Gain

/-
SPDX-License-Identifier: Apache-2.0
We use the local jets of OAI.NumberTheory.Beal and the charts of
Goldbach.FctBalanced. The shifted jet computation from DyadMark is
used with a variable order of two. The two fourth-root directions
have complementary coefficients in the square profile.
-/
noncomputable section
namespace CubesFive
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open SquareProfile Real

namespace Fourth
section
variable {p : ℕ} [Fact p.Prime] {s b : PadicAlgCl p} {w t k m : ℝ}

private lemma orders (h2 : VExact p (2:PadicAlgCl p) w)
    (hv : VExact p (s^2-1) t) (he : 2*w < t) :
    (VExact p (s-1) (t-w) ∧ VExact p (s+1) w) ∨
    (VExact p (s+1) (t-w) ∧ VExact p (s-1) w) := by
  rw [show s^2-1=(s-1)*(s+1) by ring] at hv
  obtain ⟨a,ha⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul hv.ne)
  obtain ⟨c,hc⟩ := VExact.exists (p:=p) (right_ne_zero_of_mul hv.ne)
  have hv' := (ha.mul hc).unique hv
  have h : VExact p ((s+1)-(s-1)) w := by rw [show s+1-(s-1)=2 by ring]; exact h2
  have ne : c ≠ a := by
    intro eq
    have := h.bound_iff.mp (hc.bound.sub (show VBound p (s-1) c by rw [eq]; exact ha.bound))
    linarith
  have hs := h.unique (hc.sub_of_ne ha ne)
  rcases min_choice c a with g|g
  · exact Or.inl ⟨by rwa [show t-w = a by linarith],by rwa [show w=c by linarith]⟩
  · exact Or.inr ⟨by rwa [show t-w = c by linarith],by rwa [show w=a by linarith]⟩

private lemma longJet (h2 : VExact p (2 : PadicAlgCl p) w) (hk : 1 ≤ k) (hm : w ≤ m)
    (hb : JExact b (w+k) (w+k-m)) (hs : VBound p s k)
    (he : s^2+2*s=b*(s+1)) : JBound s k (k-m) := by
  have ht : VExact p (s+1) 0 := by
    rw [add_comm]
    exact VExact.one.add_of_lt hs (by linarith)
  have hv := (h2.mul ht).sub_of_lt hb.val.bound (by linarith)
  refine ⟨hs,fun j => ?_⟩
  have h₁ := (j.proxy hs).pow 2
  have h₂ : j.Proxy (2:PadicAlgCl p) 0 0 := by simpa using constant (p:=p) j 2
  have h₃ := (h₁.mono (show k ≤ (2:ℕ)*k by norm_num; linarith)).add
    ((h₂.mul (j.proxy hs)).mono (show k ≤ 0+k by linarith))
  have h₄ := (j.proxy hb.val.bound).mul
    ((j.proxy (hs.mono (show 0 ≤ k by linarith))).add Jet.Proxy.one)
  have hu := h₃.err.mono (show w+k-m ≤ k by linarith)
  rw [he] at hu
  have hz := h₄.err.mono (show w+k-m ≤ w+k+0 by linarith [show 0 ≤ w by rw [h2.unique VExact.two]; split <;> norm_num])
  have hl := (ht.coe.bound.mul (hb.der j)).mono (show w+k-m ≤ 0+(w+k-m) by linarith)
  refine cancel hv.coe (((hz.sub hu).add hl).congr ?_) (by linarith)
  simp only [PadicComplex.coe_eq,map_mul,map_add,map_sub,map_one,map_ofNat]
  norm_num
  ring

end

variable {p : Nat.Primes} {x y z r i : PadicAlgCl p.val} {w t k m u v L : ℝ}

private lemma longChart (ht : x ≠ 0) (h2 : VExact p.val (2 : PadicAlgCl p.val) w)
    (hk : 1 ≤ k) (hk' : w < k) (hm : w ≤ m) (hb : JExact y (w+k) (w+k-m))
    (he : x^2-1=y*x) :
    Chart (p:=p) x (log 2/2) k (k-m) ∧ VExact p.val x 0 := by
  have hv := unit_mark ht hb.val he (by linarith [show 0 ≤ w by rw [h2.unique VExact.two]; split <;> norm_num])
  have hx : VExact p.val (x^2-1) (w+k) := by rw [he]; simpa using hb.val.mul hv
  refine ⟨?_,hv⟩
  rcases orders h2 hx (by linarith) with g|g
  · apply Chart.right
    have gs := g.1.bound.mono (show k ≤ w+k-w by linarith)
    exact longJet h2 hk hm hb gs (by linear_combination he)
  have gs := g.1.bound.mono (show k ≤ w+k-w by linarith)
  have hh := longJet h2 hk hm hb.neg gs.neg (by linear_combination he)
  exact Chart.left (by simpa using hh.neg)

private lemma nearJet (h2 : VExact p.val (2:PadicAlgCl p.val) w)
    (hw : 0 ≤ w) (h : JExact (x^2-1) t (t-L))
    (hx : VExact p.val (x-1) (t-w)) (hl : 1 ≤ L) (ht : L+w < t) :
    JExact (x-1) (t-w) (t-w-L) ∧ JExact (x+1) w (w-L) := by
  have h0 := h.bound.mono (show t-L+1 ≤ t by linarith) (show t-L+1-1 ≤ t-L by linarith)
  have h1 := h0.peel_one (w:=w) (by simpa using h2) h2.two_le
    (hx.bound.mono (by linarith)) (by linarith)
  rw [show t-L+1-w-1=t-w-L by ring] at h1
  have h2j := JExact.two_of h2
  have e : JExact (x-1) (t-w) (t-w-L) := ⟨hx,h1.der⟩
  refine ⟨e,?_⟩
  rw [show x+1=2+(x-1) by ring]
  exact (h2j.add_of_lt e.bound (by linarith [h2.two_le])).mono
    (le_min (by linarith) (by linarith [h2.two_le]))

private def Pair (p : Nat.Primes) (x y : PadicAlgCl p.val) (g : ℝ) :=
  ∃ f h, Q4.Net p x f ∧ Q4.Net p y h ∧ 2*g ≤ f+h

private lemma Pair.flip {g : ℝ} (h : Pair p x y g) : Pair p y x g := by
  obtain ⟨f,h,hf,hh,e⟩ := h
  exact ⟨h,f,hh,hf,by linarith⟩

private lemma combine {a b g c : ℝ} (hx : |padVal x| = c) (hy : VExact p.val y 0)
    (ha : Q4.Gain p x a) (hb : Q4.Gain p y b) (le : 2*g+c/2 ≤ a+b) :
    Pair p x y g := by
  refine ⟨a-c/2,b,?_,hb.net hy,by linarith⟩
  rw [Q4.Net,hx,sub_add_cancel]
  exact ha

private def cost4 (q : ℕ) (t : ℝ) :=
  0.02866*t - (if q=2 then 0.579 else 0) - (if q=3 then 0.110 else 0)

set_option maxHeartbeats 1100000 in
private lemma gain (hw : w = if p.val=2 then 1 else 0)
    (hL : L = if p.val=2 then 3/2 else 1)
    (ht : (if p.val=3 then 3.5 else 5) ≤ t)
    (hx : Chart (p:=p) x 0 (t-3*w) (t-3*w-L)) (vx : |padVal x|=t-3*w)
    (hy : Chart (p:=p) y (log 2/2) (t-2*w) (t-2*w-L)) (vy : VExact p.val y 0) :
    Pair p x y (cost4 p.val t) := by
  by_cases hp : p.val = 2
  · norm_num [hp] at hw hL ht
    simp only [hw,hL] at hx hy vx
    unfold cost4
    norm_num [hp]
    by_cases hu : 10.5 ≤ t
    · exact combine vx vy (Q4.short80 hx (by linarith) (by linarith))
        (Q4.long80 hy (by linarith) (by linarith)) (by linarith)
    by_cases hm : 8 ≤ t
    · exact combine vx vy (Q4.short70 hx (by linarith) (by linarith))
        (Q4.long70 hy (by linarith) (by linarith)) (by linarith)
    by_cases hs : 6 ≤ t
    · exact combine vx vy (Q4.short50 hx (by linarith) (by linarith))
        (Q4.long50 hy (by linarith) (by linarith)) (by linarith)
    exact combine vx vy (Q4.short25 hx (by linarith) (by linarith))
      (Q4.long50 hy (by linarith) (by linarith)) (by linarith)
  rw [ite_eq_right hp] at hw hL
  simp only [hw,hL] at hx hy vx
  unfold cost4
  rw [ite_eq_right hp]
  by_cases hu : 5 ≤ t
  · exact combine vx vy (Q4.short80 hx (by linarith) (by linarith))
      (Q4.long80 hy (by linarith) (by linarith)) (by split <;> linarith)
  have hp3 : p.val = 3 := by split at ht <;> first | assumption | contradiction
  rw [ite_eq_left hp3] at ht ⊢
  by_cases hm : 4 ≤ t
  · exact combine vx vy (Q4.short75 hx (by linarith) (by linarith))
      (Q4.long70 hy (by linarith) (by linarith)) (by linarith)
  exact combine vx vy (Q4.short70 hx (by linarith) (by linarith))
    (Q4.long70 hy (by linarith) (by linarith)) (by linarith)

private lemma basic (hi : i^2 = -1) (hr : r^2-1 ≠ 0) :
    i*mark r ≠ 0 ∧ (i*mark r)^2-1 = (-(2*i)*((r^2+1)/(r^2-1)))*(i*mark r) := by
  have he : (1-r)*(1+r) ≠ 0 := by
    rw [show (1-r)*(1+r) = -(r^2-1) by ring]
    exact neg_ne_zero.mpr hr
  have hd := left_ne_zero_of_mul he
  have hn := right_ne_zero_of_mul he
  refine ⟨mul_ne_zero (i_unit hi).ne (div_ne_zero hn hd),?_⟩
  unfold mark
  field_simp [hd,hr]
  simp only [hi]
  ring

private lemma deep (hi : i^2 = -1) (h2 : VExact p.val (2:PadicAlgCl p.val) w)
    (hw : w = if p.val=2 then 1 else 0) (hL : L = if p.val=2 then 3/2 else 1)
    (ht : (if p.val=3 then 3.5 else 5) ≤ t)
    (a : JExact x (t-w) (t-w-L)) (b : JExact y w (w-L))
    {s z : PadicAlgCl p.val} (hs : s ≠ 0) (hz : z ≠ 0)
    (es : s^2-1=(-(2*i)*(y/x))*s) (ez : z^2-1=(-(2*i)*(x/y))*z) :
    Pair p s z (cost4 p.val t) := by
  have ht3 : 3*w < t := by split at ht <;> linarith [h2.two_le]
  have hl : 1 ≤ L := by split at hL <;> linarith
  have h2j := (JExact.two_of h2).mono (show w-L ≤ w-1 by linarith)
  have hj := (i_jet hi h2).mono (show 0-L ≤ -w by linarith [h2.two_le])
  have h := (h2j.mul_loss hj).neg
  rw [add_zero] at h
  have hs' := h.mul_loss (b.div_loss a)
  have hz' := h.mul_loss (a.div_loss b)
  rw [show w+(w-(t-w)) = -(t-3*w) by ring] at hs'
  rw [show w+(t-w-w) = w+(t-2*w) by ring] at hz'
  obtain ⟨c1,v1⟩ := short_chart (p:=p) hs hs' es (by linarith) (by linarith)
  obtain ⟨c2,v2⟩ := longChart (p:=p) hz h2 (by split at ht <;> linarith [h2.two_le])
    (by linarith) (by linarith [h2.two_le]) hz' ez
  exact gain hw hL ht c1 v1 c2 v2

private lemma near (hi : i^2 = -1) (ht : (if p.val=3 then 3.5 else 5) ≤ t)
    (h : JExact (r^4-1) t (t-(if p.val=2 then 3/2 else 1))) :
    Pair p (i*mark r) (i*mark (i*r)) (cost4 p.val t) := by
  let w : ℝ := if p.val=2 then 1 else 0
  let L : ℝ := if p.val=2 then 3/2 else 1
  have h2 : VExact p.val (2:PadicAlgCl p.val) w := VExact.two
  have hw : 0 ≤ w := by unfold w; split <;> norm_num
  have hl : 1 ≤ L := by unfold L; split <;> norm_num
  have ht' : L+w < t := by
    have : L ≤ 3/2 := by unfold L; split <;> norm_num
    split at ht <;> linarith [h2.two_le]
  have h1 : JExact ((r^2)^2-1) t (t-L) := by rw [← pow_mul]; exact h
  have hn : r^2-1 ≠ 0 ∧ r^2+1 ≠ 0 := by
    rw [← mul_ne_zero_iff,show (r^2-1)*(r^2+1) = r^4-1 by ring]
    exact h.val.ne
  obtain ⟨hs,es⟩ := basic hi hn.1
  obtain ⟨hz,ez⟩ := basic hi (r:=i*r) (by
    rw [mul_pow,hi,show -1*r^2-1=-(r^2+1) by ring]
    exact neg_ne_zero.mpr hn.2)
  rw [show (i*r)^2=-1*r^2 by rw [mul_pow,hi],show -1*r^2-1=-(r^2+1) by ring,
    show -1*r^2+1=-(r^2-1) by ring,neg_div_neg_eq] at ez
  rcases orders h2 h1.val (by linarith [h2.two_le]) with e|e
  · obtain ⟨a,b⟩ := nearJet h2 hw h1 e.1 hl ht'
    exact deep hi h2 rfl rfl ht a b hs hz es ez
  have hj : JExact ((-(r^2))^2-1) t (t-L) := by rwa [neg_sq]
  obtain ⟨a,b⟩ := nearJet h2 hw hj (by rw [show -(r^2)-1=-(r^2+1) by ring]; exact e.1.neg) hl ht'
  rw [show -(r^2)-1=-(r^2+1) by ring] at a
  rw [show -(r^2)+1=-(r^2-1) by ring] at b
  have a' := a.neg
  have b' := b.neg
  rw [neg_neg] at a' b'
  exact (deep hi h2 rfl rfl ht a' b' hz hs ez es).flip

private lemma unitMinus (hr : VBound p.val r 0) (h : VExact p.val (r^4-1) 0) :
    VExact p.val (1-r) 0 ∧ VExact p.val (1+r) 0 := by
  have ha := VExact.one.bound.sub hr
  have hb := VExact.one.bound.add hr
  have hc : VBound p.val (-(r^2+1)) 0 := by
    have h' := hr.pow 2
    rw [mul_zero] at h'
    exact (h'.add VExact.one.bound).neg
  rw [show r^4-1=(1-r)*(1+r)*(-(r^2+1)) by ring] at h
  have hs := left_ne_zero_of_mul h.ne
  obtain ⟨a,va⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hs)
  obtain ⟨b,vb⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul hs)
  have h0 := h.bound_iff.mp ((va.bound.mul vb.bound).mul hc)
  have ha' := va.bound_iff.mp ha
  have hb' := vb.bound_iff.mp hb
  rw [show a=0 by linarith] at va
  rw [show b=0 by linarith] at vb
  exact ⟨va,vb⟩

private lemma fourth (h2 : VExact p.val (2:PadicAlgCl p.val) w)
    (j : JExact (r^4) u (u-L)) : JExact r (u/4) (u/4-L-2*w) := by
  have h4 : VExact p.val ((4:ℕ) : PadicAlgCl p.val) (2*w) := by
    norm_num
    rw [show (4:PadicAlgCl p.val) = 2^2 by norm_num]
    simpa using h2.pow 2
  simpa using j.of_pow h4

private lemma oddBase (hi : i^2 = -1) (hp : p.val ≠ 2) {d : ℝ}
    (h : VExact p.val (r^4-1) 0) (hr : JBound r 0 d) (hd : d ≤ 0) :
    JExact (i*mark r) 0 d := by
  obtain ⟨hm,hp'⟩ := unitMinus hr.val h
  have h1 := (JExact.one (p:=p.val)).bound.mono le_rfl hd
  have hq := ((h1.add hr).exact hp').div ((h1.sub hr).exact hm)
  have hj := i_jet hi (show VExact p.val (2:PadicAlgCl p.val) 0 by simpa [hp] using (VExact.two (p:=p.val)))
  simpa [mark,hd] using (hj.mono (show d ≤ -(0:ℝ) by linarith)).mul hq

private lemma oddOff (hi : i^2 = -1) (hp : p.val ≠ 2)
    (h : VExact p.val (x-y) 0)
    (a : Side p x u) (b : Side p y v) (cop : min u v=0) (eq : r^4=x/y) :
    Q4.Net p (i*mark r)
      (-(if p.val=3 then if u+v+0=0 then 0.1843 else 0.110 else 0)) := by
  have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
    simpa [hp] using (VExact.two (p:=p.val))
  let d : ℝ := if p.val=3 then if u+v+0=0 then -1/2 else -1/8 else 0
  have hd : d ≤ 0 := by unfold d; split_ifs <;> norm_num
  have ha := a.nn
  have hb := b.nn
  have hy0 (hv : v=0) : VExact p.val (r^4-1) 0 := by
    have hq := h.div b.jet.val
    rw [sub_div,div_self b.jet.val.ne,← eq,hv,sub_zero] at hq
    exact hq
  have hj : JExact (i*mark r) 0 d := by
    by_cases h0 : u+v+0=0
    · have hu : u=0 := by linarith
      have hv : v=0 := by linarith
      have j1 := a.unit hu
      have j2 := b.unit hv
      rw [← zero_sub] at j1 j2
      have h3 := j1.div_loss j2
      rw [sub_zero,← eq] at h3
      apply oddBase hi hp (hy0 hv) _ hd
      apply (fourth h2 h3).bound.mono (by norm_num)
      by_cases h3 : p.val=3 <;> norm_num [d,hp,h3,h0,tax,Shape.vd,Shape.wild,Shape.n]
    have e (z : ℝ) (hz : (if p.val=3 then 3.5 else 5) ≤ z) :
        d ≤ z/4 - 1 - 2*0 := by
      unfold d
      rw [ite_eq_right h0]
      by_cases hh : p.val=3 <;> norm_num [hh] at hz ⊢ <;> linarith
    have hj := a.jet.div_loss b.jet
    rw [ite_eq_right hp,← eq] at hj
    rcases min_choice u v with he|he
    · have hu := he.symm.trans cop
      have hv := b.deep.resolve_left (fun he => h0 (by linarith))
      rw [ite_eq_right hp] at hv
      have hr := fourth h2 hj
      have non := hr.val.ne
      have hunit : VExact p.val ((r⁻¹)^4-1) 0 := by
        have hq := h.neg.div a.jet.val
        rw [neg_sub,sub_div,div_self a.jet.val.ne,hu,sub_zero] at hq
        rw [inv_pow,eq,inv_div]
        exact hq
      have hr' := hr.inv
      rw [hu] at hr'
      have ho := oddBase (r:=r⁻¹) hi hp hunit
        (hr'.bound.mono (by linarith) (by linarith [e v hv])) hd
      have hm : mark r = -(mark r⁻¹) := by
        unfold mark
        have h1 : 1-r ≠ 0 := by
          intro g
          have j := eq
          rw [← sub_eq_zero.mp g,one_pow] at j
          exact h.ne (sub_eq_zero.mpr ((div_eq_one_iff_eq b.jet.val.ne).mp j.symm))
        have h2' : 1-r⁻¹ ≠ 0 := by
          intro g
          have gg := congrArg Inv.inv (sub_eq_zero.mp g)
          rw [inv_one,inv_inv] at gg
          exact h1 (sub_eq_zero.mpr gg)
        rw [← neg_div,div_eq_div_iff h1 h2']
        field_simp [non]
        ring
      rw [hm,mul_neg]
      exact ho.neg
    · have hv := he.symm.trans cop
      have hu := a.deep.resolve_left (fun he => h0 (by linarith))
      rw [ite_eq_right hp] at hu
      apply oddBase hi hp (hy0 hv) _ hd
      exact (fourth h2 hj).bound.mono (by linarith) (by linarith [e u hu])
  apply Q4.Gain.net _ hj.val
  apply (Q4.loss (Chart.direct (p:=p) hj.bound) le_rfl hd).mono
  unfold d
  split_ifs <;> norm_num

private lemma dyadBound (hp : p.val=2) (hi : i^2 = -1)
    {a d e : ℝ} (hr : JBound r 0 d) (hd : d ≤ 0) (hm : VExact p.val (1-r) a)
    (he : e ≤ -1) (ha : a ≤ 3/4) (he' : e ≤ 1+d-2*a) :
    Q4.Net p (i*mark r) (7/19*e+3/19) := by
  have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
    simpa [hp] using (VExact.two (p:=p.val))
  have hi' := i_jet hi h2
  have hi2 : VExact p.val ((i+1)^2) 1 := by
    rw [show (i+1)^2=2*i by linear_combination hi]
    simpa using h2.mul hi'.val
  have hiv : VBound p.val (i+1) (1/4) :=
    (hi2.of_pow (by decide)).bound.mono (by norm_num)
  have hden : JExact (1-r) a d :=
    ⟨hm,((JExact.one.bound.mono le_rfl hd).sub hr).der⟩
  have h2j := JExact.two_of h2
  have ju := hi'.mul (h2j.div hden)
  have heq : i*mark r-1 = i*(2/(1-r))-(i+1) := by
    unfold mark
    field_simp [hm.ne]
    ring
  have h1 : JBound (i+1) (1/4) e :=
    ⟨hiv,((hi'.bound.add_min JExact.one.bound).mono le_rfl
      (show e ≤ min (-1) 0 by exact le_min he (by linarith))).der⟩
  have hch : JBound (i*mark r-1) (1/4) e := by
    rw [heq]
    refine (ju.bound.mono (by linarith) ?_).sub h1
    simp only [zero_add,le_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  have hval := VExact.one.add_of_lt hch.val (by norm_num)
  rw [add_sub_cancel] at hval
  exact (Q4.dyadic hp (Chart.right (p:=p) hch) le_rfl he).net hval

private lemma dyadOff (hp : p.val=2) (hi : i^2 = -1)
    (a : Side p x u) (b : Side p y 0) (h : VExact p.val (x-y) 0)
    (eq : r^4=x/y) : Q4.Net p (i*mark r) (-0.579) := by
  have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
    simpa [hp] using (VExact.two (p:=p.val))
  have jr : JBound r 0 (-3) := by
    rcases a.big with hu|hu
    · have j1 := a.unit hu
      have j2 := b.unit rfl
      have e : tax p.val = 1 := by norm_num [tax,Shape.vd,Shape.wild,Shape.n,hp]
      rw [e,← zero_sub] at j1 j2
      have hj := j1.div_loss j2
      rw [sub_zero,← eq] at hj
      exact (fourth h2 hj).bound.mono (by norm_num) (by norm_num)
    · have hj := a.jet.div_loss b.jet
      rw [ite_eq_left hp,← eq,sub_zero] at hj
      exact (fourth h2 hj).bound.mono (by linarith) (by linarith)
  have hq := h.div b.jet.val
  rw [sub_div,div_self b.jet.val.ne,← eq,sub_zero] at hq
  have hd := (unitMinus jr.val hq).1
  apply Q4.Net.mono (dyadBound hp hi jr (by norm_num) hd
    (e:=-2) (by norm_num) (by norm_num) (by norm_num))
  norm_num

private lemma dyadMiddle (hp : p.val=2) (hi : i^2 = -1)
    (h : JExact (r^4-1) 2.5 (2.5-3/2)) :
    Q4.Net p (i*mark r) (0.02866*2.5-0.579) := by
  have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
    simpa [hp] using (VExact.two (p:=p.val))
  have h1 : JExact ((r^2)^2-1) 2.5 (2.5-3/2) := by rw [← pow_mul]; exact h
  have hsq : VBound p.val (r^2-1) 1 ∧ r^2-1 ≠ 0 ∧
      ∀ d, VBound p.val (r^2-1) d → d ≤ 1.5 := by
    rcases orders h2 h1.val (by norm_num) with e|e
    · exact ⟨e.1.bound.mono (by norm_num),e.1.ne,fun d hd => by linarith [e.1.bound_iff.mp hd]⟩
    · exact ⟨e.2.bound,e.2.ne,fun d hd => by linarith [e.2.bound_iff.mp hd]⟩
  have j1 := h1.bound.mono (show (2:ℝ) ≤ 2.5 by norm_num)
    (show (2:ℝ)-1 ≤ 2.5-3/2 by norm_num)
  have j2 := j1.peel_one (w:=1) (by simpa using h2) le_rfl
    (hsq.1.mono (by norm_num)) (by norm_num)
  have j3 := JExact.one.add_of_lt j2 (by norm_num)
  rw [add_sub_cancel] at j3
  have j4 : JExact (r^2) 0 (0-0) := j3.mono (by norm_num)
  have jr : JBound r 0 (-1) := by
    simpa using (j4.of_pow (b:=1) (by simpa using h2)).bound
  have hn : 1-r ≠ 0 := by
    intro e
    apply hsq.2.1
    rw [← sub_eq_zero.mp e]
    norm_num
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) hn
  have low : VBound p.val (1+r) (min 1 a) := by
    rw [show 1+r=2-(1-r) by ring]
    exact h2.bound.sub_min ha.bound
  have hle : a ≤ 3/4 := by
    have h0 := (ha.bound.mul low).neg
    rw [show -((1-r)*(1+r))=r^2-1 by ring] at h0
    have hle := hsq.2.2 _ h0
    rcases min_choice 1 a with e|e <;> linarith
  apply Q4.Net.mono (dyadBound hp hi jr (by norm_num) ha
    (e:=-1.5) (by norm_num) hle (by linarith))
  norm_num

end Fourth
open Fourth
theorem at_four {p : Nat.Primes} {x y r i : PadicAlgCl p.val} {u v t : ℝ}
    (hi : i^2 = -1) (a : Side p x u) (b : Side p y v) (cop : min u v=0)
    (c : Side p (x-y) t) (eq : r^4=x/y)
    (hu : p.val=2 → u=0 ∨ u=2.5 ∨ 5 ≤ u) (hv : p.val=2 → v=0)
    (ht : p.val=2 → t=0 ∨ t=2.5 ∨ 5 ≤ t) :
    ∃ f g, Q4.Net p (i * mark r) f ∧ Q4.Net p (i * mark (i*r)) g ∧
      2*(0.02866*t - (if p.val=2 then 0.579 else 0) -
        (if p.val=3 then if u+v+t=0 then 0.1843 else 0.110 else 0)) ≤ f+g := by
  have eq' : (i*r)^4=x/y := by
    rw [mul_pow,show i^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,hi]; norm_num,one_mul,eq]
  rcases c.deep with h0|hdeep
  · subst t
    by_cases hp : p.val=2
    · have ve := hv hp
      subst v
      refine ⟨_,_,dyadOff hp hi a b c.jet.val eq,dyadOff hp hi a b c.jet.val eq',?_⟩
      norm_num [hp]
    · refine ⟨_,_,oddOff hi hp c.jet.val a b cop eq,oddOff hi hp c.jet.val a b cop eq',?_⟩
      rw [ite_eq_right hp]
      linarith
  have ht0 : 0 < t := by split_ifs at hdeep <;> linarith
  have hv0 : v=0 := by
    by_cases he : u=v
    · rwa [he,min_self] at cop
    have h := a.jet.val.sub_of_ne b.jet.val he
    rw [cop] at h
    linarith [c.jet.val.unique h]
  have hpos : u+v+t ≠ 0 := by linarith [a.nn,b.nn]
  rw [ite_eq_right hpos]
  have close := c.jet.div_loss b.jet
  rw [sub_div,div_self b.jet.val.ne,hv0,sub_zero] at close
  by_cases hp : p.val=2
  · rcases ht hp with he|he|he
    · linarith
    · rw [he,ite_eq_left hp] at close
      refine ⟨_,_,dyadMiddle hp hi (r:=r) (by rwa [eq]),
        dyadMiddle hp hi (r:=i*r) (by rwa [eq']),?_⟩
      norm_num [hp,he]
    · rw [← eq] at close
      exact near hi (by simpa [hp] using he) close
  rw [ite_eq_right hp] at hdeep
  rw [← eq] at close
  exact near hi hdeep close

end CubesFive
