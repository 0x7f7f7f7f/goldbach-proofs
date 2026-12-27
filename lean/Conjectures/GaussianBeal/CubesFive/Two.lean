import Conjectures.GaussianBeal.CubesFive.Gain

/- The square parameter has two coincident long directions at two.
   Separate the negative valuation of the coefficient from its unit
   and positive valuation cases before applying the square profile. -/
noncomputable section
namespace CubesFive
namespace Second
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open SquareProfile Real

variable {p : Nat.Primes} {r z : PadicAlgCl p.val} {u t w L : ℝ}

private lemma longChart (hv : VExact p.val (2 : PadicAlgCl p.val) w)
    (hw : 0 ≤ w) (h : VExact p.val (r^2-1) 0) (hl : w ≤ L) (hu : 0 ≤ u)
    (j : JExact (r^2) u (u-(L-w))) (hz : z = mark r ∨ z = -mark r) :
    Chart (p:=p) z (log 2/2) (w+u/2) (w+u/2-L) ∧ VExact p.val z 0 := by
  have jr := j.of_pow (b:=w) (by simpa using hv)
  rw [Nat.cast_ofNat,show u/2-(L-w)-w = u/2-L by ring] at jr
  have b := jr.bound.mono (show 0 ≤ u/2 by linarith) (show 0-L ≤ u/2-L by linarith)
  have hprod : VExact p.val ((1-r)*(1+r)) 0 := by
    rw [show (1-r)*(1+r) = -(r^2-1) by ring]
    exact h.neg
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hprod.ne)
  obtain ⟨c,hc⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul hprod.ne)
  have hs := (ha.mul hc).unique hprod
  have ha0 := ha.bound_iff.mp (VExact.one.bound.sub b.val)
  have hc0 := hc.bound_iff.mp (VExact.one.bound.add b.val)
  rw [show a = 0 by linarith] at ha
  rw [show c = 0 by linarith] at hc
  have den : JExact (1-r) 0 (0-L) :=
    ((JExact.one.bound.mono le_rfl (by linarith)).sub b).exact ha
  have two : JExact (2 : PadicAlgCl p.val) w 0 :=
    ⟨hv,by simpa using (JBound.natCast (p:=p.val) 2).der⟩
  have num : JExact (2*r) (w+u/2) (w+u/2-L) :=
    (two.mono (show w-L ≤ 0 by linarith)).mul_loss jr
  have ht := num.div_loss den
  rw [sub_zero,← show mark r - 1 = 2*r/(1-r) by unfold mark; field_simp [ha.ne]; ring] at ht
  have hm : VExact p.val (mark r) 0 := by simpa [mark] using hc.div ha
  rcases hz with hz|hz
  · rw [hz]
    exact ⟨Chart.right ht.bound,hm⟩
  · rw [hz]
    exact ⟨Chart.left (by rw [show -mark r+1=-(mark r-1) by ring]; exact ht.bound.neg), hm.neg⟩

private lemma longTwo (hp : p.val=2) (hu : u=2.5 ∨ 5 ≤ u)
    (h : Chart (p:=p) z (log 2/2) (1+u/2) (1+u/2-2.5)) :
    Q2.Gain p z (0.08335*u-0.241) := by
  rcases hu with hu|hu
  · exact (Q2.dyadic hp h (by linarith) (by linarith)).mono (by linarith)
  by_cases hh : 10.5 ≤ u
  · exact (Q2.long60 h (by linarith) (by linarith)).mono (by linarith)
  by_cases hm : 6.5 ≤ u
  · exact (Q2.long40 h (by linarith) (by linarith)).mono (by linarith)
  exact (Q2.long25 h (by linarith) (by linarith)).mono (by linarith)

private lemma longOdd (hu : (if p.val=3 then 3.5 else 5) ≤ u)
    (h : Chart (p:=p) z (log 2/2) (0+u/2) (0+u/2-1)) :
    Q2.Gain p z (0.08335*u - (if p.val=3 then 0.105 else 0)) := by
  by_cases hh : 5 ≤ u
  · exact (Q2.long60 h (by linarith) (by linarith)).mono (by split <;> linarith)
  have hp : p.val=3 := by split at hu <;> first | assumption | contradiction
  rw [ite_eq_left hp] at hu ⊢
  by_cases hm : 4 ≤ u
  · exact (Q2.long50 h (by linarith) (by linarith)).mono (by linarith)
  exact (Q2.long40 h (by linarith) (by linarith)).mono (by linarith)

private lemma shortTwo (hp : p.val=2) (ht : t=2.5 ∨ 5 ≤ t)
    (h : Chart (p:=p) z 0 (t-2) (t-2-3/2)) (hz : |padVal z|=t-2) :
    Q2.Net p z (-0.13752*t-0.241) := by
  rw [Q2.Net,hz]
  rcases ht with ht|ht
  · exact (Q2.dyadicLow hp h (by linarith) (by linarith)).mono (by linarith)
  by_cases hh : 9.5 ≤ t
  · exact (Q2.short80 h (by linarith) (by linarith)).mono (by linarith)
  by_cases hm : 7 ≤ t
  · exact (Q2.short70 h (by linarith) (by linarith)).mono (by linarith)
  exact (Q2.short50 h (by linarith) (by linarith)).mono (by linarith)

private lemma shortOdd (ht : (if p.val=3 then 3.5 else 5) ≤ t)
    (h : Chart (p:=p) z 0 t (t-1)) (hz : |padVal z|=t) :
    Q2.Net p z (-0.13752*t - (if p.val=3 then 0.105 else 0)) := by
  rw [Q2.Net,hz]
  by_cases hh : 5 ≤ t
  · exact (Q2.short80 h (by linarith) (by linarith)).mono (by split <;> linarith)
  have hp : p.val=3 := by split at ht <;> first | assumption | contradiction
  rw [ite_eq_left hp] at ht ⊢
  by_cases hm : 4 ≤ t
  · exact (Q2.short75 h (by linarith) (by linarith)).mono (by linarith)
  by_cases hg : 3.6 ≤ t
  · exact (Q2.short72 h (by linarith) (by linarith)).mono (by linarith)
  exact (Q2.short70 h (by linarith) (by linarith)).mono (by linarith)

private lemma closeMark (hv : VExact p.val (2:PadicAlgCl p.val) w)
    (ht : 2 < t) (lo : 1 ≤ L) (hi : L ≤ 2) (h : JExact (r^2-1) t (t-L)) :
    Chart (p:=p) (mark r) 0 (t-2*w) (t-2*w-L) ∧ |padVal (mark r)| = t-2*w := by
  have hw := hv.two_le
  have j : JExact (r^2) 0 (0-0) := by
    have j := JExact.one.add_of_lt h.bound (by linarith)
    rw [add_sub_cancel,min_eq_left (by linarith : (0:ℝ) ≤ t-L)] at j
    simpa using j
  have jr := j.of_pow (b:=w) (by simpa using hv)
  have r' : JExact r 0 (0-L) := by
    rw [zero_div] at jr
    exact jr.mono (by linarith)
  have j2 := (JExact.two_of hv).mono (show w-L ≤ w-1 by linarith)
  have he := (((j2.mul_loss j2).mul_loss r').div_loss h.neg)
  rw [show w+w+0-t = -(t-2*w) by ring] at he
  have den : (1-r)*(1+r) ≠ 0 := by
    rw [show (1-r)*(1+r) = -(r^2-1) by ring]
    exact neg_ne_zero.mpr h.val.ne
  have hd := left_ne_zero_of_mul den
  have hn := right_ne_zero_of_mul den
  have eq : (mark r)^2 - 1 = (2*2*r/ -(r^2-1)) * mark r := by
    unfold mark
    field_simp [h.val.ne,hd]
    ring
  exact short_chart (p:=p) (t:=mark r) (div_ne_zero hn hd) he eq (by linarith) (by linarith)

variable {x y : PadicAlgCl p.val} {v : ℝ}

private lemma away (a : Side p x u) (b : Side p y 0)
    (h : VExact p.val (x-y) 0) (eq : r^2=x/y) (hz : z=mark r ∨ z= -mark r)
    (hu : p.val=2 → u=0 ∨ u=2.5 ∨ 5 ≤ u) :
    Q2.Net p z (0.08335*u - (if p.val=2 then 0.241 else 0) -
      (if p.val=3 then if u=0 then 0.1963 else 0.105 else 0)) := by
  have he := h.div b.jet.val
  rw [sub_div,div_self b.jet.val.ne,← eq,sub_zero] at he
  by_cases h0 : u=0
  · subst u
    have j1 := a.unit rfl
    have j2 := b.unit rfl
    rw [← zero_sub] at j1 j2
    have j := j1.div_loss j2
    rw [sub_zero,← eq] at j
    by_cases hp : p.val=2
    · have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
        simpa [hp] using (VExact.two (p:=p.val))
      rw [show tax p.val = 2-1 by norm_num [tax,Shape.vd,Shape.wild,Shape.n,hp]] at j
      obtain ⟨ch,hv⟩ := longChart h2 (by norm_num) he (L:=2) (by norm_num) le_rfl j hz
      exact ((Q2.dyadic hp ch (by norm_num) (by norm_num)).mono (by norm_num [hp])).net hv
    · have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
        simpa [hp] using (VExact.two (p:=p.val))
      obtain ⟨ch,hv⟩ := longChart h2 le_rfl he (tax_nn p.val) le_rfl
        (by simpa only [sub_zero] using j) hz
      apply Q2.Gain.net _ hv
      apply (Q2.loss ch (by norm_num) (by simpa using tax_nn p.val)).mono
      by_cases hp3 : p.val=3 <;> norm_num [tax,Shape.vd,Shape.wild,Shape.n,hp,hp3]
  rw [ite_eq_right h0]
  have j := a.jet.div_loss b.jet
  rw [← eq,sub_zero] at j
  by_cases hp : p.val=2
  · have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
      simpa [hp] using (VExact.two (p:=p.val))
    rw [ite_eq_left hp,show (3:ℝ)/2=2.5-1 by norm_num] at j
    obtain ⟨ch,hv⟩ := longChart h2 (by norm_num) he (L:=2.5) (by norm_num) a.nn j hz
    simpa [hp] using (longTwo hp ((hu hp).resolve_left h0) ch).net hv
  · have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
      simpa [hp] using (VExact.two (p:=p.val))
    rw [ite_eq_right hp] at j
    obtain ⟨ch,hv⟩ := longChart h2 le_rfl he (L:=1) (by norm_num) a.nn
      (by simpa only [sub_zero] using j) hz
    have hd := a.deep.resolve_left h0
    rw [ite_eq_right hp] at hd
    simpa [hp] using (longOdd hd ch).net hv

private lemma reverseMark (hr : r ≠ 0) (h1 : r^2 ≠ 1) :
    mark r = -mark r⁻¹ := by
  have ha : 1-r ≠ 0 := by
    intro e
    apply h1
    rw [← sub_eq_zero.mp e,one_pow]
  have hb : 1-r⁻¹ ≠ 0 := by
    intro e
    have g := congrArg Inv.inv (sub_eq_zero.mp e)
    rw [inv_one,inv_inv] at g
    exact ha (sub_eq_zero.mpr g)
  unfold mark
  rw [← neg_div,div_eq_div_iff ha hb]
  field_simp [hr]
  ring

end Second
open Second
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem at_two {p : Nat.Primes} {x y r : PadicAlgCl p.val} {u v t : ℝ}
    (a : Side p x u) (b : Side p y v) (cop : min u v=0)
    (c : Side p (x-y) t) (eq : r^2=x/y)
    (hu : p.val=2 → u=0 ∨ u=2.5 ∨ 5 ≤ u) (hv : p.val=2 → v=0)
    (ht : p.val=2 → t=0 ∨ t=2.5 ∨ 5 ≤ t) :
    Q2.Net p (mark r) (0.08335*(u+v) - 0.13752*t - (if p.val=2 then 0.241 else 0) -
        (if p.val=3 then if u+v+t=0 then 0.1963 else 0.105 else 0)) := by
  rcases c.deep with h0|hd
  · subst t
    rw [mul_zero,sub_zero,add_zero]
    by_cases he : v=0
    · subst v
      rw [add_zero]
      exact away a b c.jet.val eq (Or.inl rfl) hu
    have hu0 : u=0 := by
      rcases min_choice u v with h|h
      · exact h.symm.trans cop
      · exact (he (h.symm.trans cop)).elim
    subst u
    rw [zero_add]
    have h1 : r^2 ≠ 1 := fun e => c.jet.val.ne
      (sub_eq_zero.mpr ((div_eq_one_iff_eq b.jet.val.ne).mp (eq.symm.trans e)))
    have hr : r ≠ 0 := by
      intro hr
      apply div_ne_zero a.jet.val.ne b.jet.val.ne
      rw [← eq,hr]
      norm_num
    exact away b a (by rw [← neg_sub]; exact c.jet.val.neg)
      (r:=r⁻¹) (by rw [inv_pow,eq,inv_div]) (Or.inr (reverseMark hr h1))
      (fun hp => Or.inl (hv hp))
  have ht0 : 2 < t := by split_ifs at hd <;> linarith
  have he : u=v := by
    by_contra hn
    have h := a.jet.val.sub_of_ne b.jet.val hn
    rw [cop] at h
    linarith [c.jet.val.unique h]
  have hv0 : v=0 := by rwa [he,min_self] at cop
  have hu0 := he.trans hv0
  subst u
  subst v
  have close := c.jet.div_loss b.jet
  rw [sub_div,div_self b.jet.val.ne,← eq,sub_zero] at close
  rw [add_zero,zero_add,mul_zero,zero_sub,← neg_mul,ite_eq_right (show t≠0 by linarith)]
  by_cases hp : p.val=2
  · have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
      simpa [hp] using (VExact.two (p:=p.val))
    rw [ite_eq_left hp] at close
    obtain ⟨ch,hh⟩ := closeMark h2 ht0 (by norm_num) (by norm_num) close
    rw [mul_one] at ch hh
    simpa [hp] using shortTwo hp ((ht hp).resolve_left (by linarith)) ch hh
  · have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
      simpa [hp] using (VExact.two (p:=p.val))
    rw [ite_eq_right hp] at close hd
    obtain ⟨ch,hh⟩ := closeMark h2 ht0 (by norm_num) (by norm_num) close
    rw [mul_zero,sub_zero] at ch hh
    simpa [hp] using shortOdd hd ch hh

end CubesFive
