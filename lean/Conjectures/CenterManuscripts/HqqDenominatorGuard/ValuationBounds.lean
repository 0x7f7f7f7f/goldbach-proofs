import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.OddPrimes
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Projection

section
namespace HqqTwin
noncomputable section
open HqqGate

variable {p : ℕ} [Fact p.Prime] {r k x y u w : ℚ} {i j : ℤ}

/-- A lower bound allowing a zero summand. In Mathlib the value at zero
is zero rather than infinity. -/
def Deep (p : ℕ) (i : ℤ) (x : ℚ) : Prop := x = 0 ∨ i ≤ padicValRat p x

omit [Fact p.Prime] in
lemma Deep.weaken (h : Deep p j x) (hij : i ≤ j) : Deep p i x :=
  h.imp_right (hij.trans ·)

omit [Fact p.Prime] in
lemma Deep.neg (h : Deep p i x) : Deep p i (-x) := by
  simpa [Deep, padicValRat.neg] using h

lemma Deep.add (h : Deep p i x) (h' : Deep p i y) : Deep p i (x+y) := by
  by_cases hv : x+y = 0
  · exact Or.inl hv
  rcases h with rfl|h
  · simpa using h'
  rcases h' with rfl|h'
  · exact Or.inr (by simpa using h)
  exact Or.inr ((le_min h h').trans (padicValRat.min_le_padicValRat_add hv))

lemma Deep.sub (h : Deep p i x) (h' : Deep p i y) : Deep p i (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma Deep.mul (h : Deep p i x) (h' : Deep p j y) : Deep p (i+j) (x*y) := by
  by_cases hx : x = 0
  · exact Or.inl (by rw [hx, zero_mul])
  by_cases hy : y = 0
  · exact Or.inl (by rw [hy, mul_zero])
  exact Or.inr (by rw [padicValRat.mul hx hy]; exact add_le_add (h.resolve_left hx) (h'.resolve_left hy))

omit [Fact p.Prime] in
private lemma two_unit (hp : 25 < p) : padicValRat p 2 = 0 := by
  simpa using val_nat_unit (p := p) (n := 2)
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

/-- At the odd support of r the first equation puts t² close to -1.
There the second equation forces the entire square class of k to be a unit. -/
lemma Joint.even (h : Joint r k) (hr : r ≠ 0) (hk : k ≠ 0)
    (hp : 25 < p) (hi : padicValRat p r = 1-2*i) : Even (padicValRat p k) := by
  obtain ⟨t,z,b,hb,ht,ht'⟩ := h
  have hpos : 0 < t^2+1 := by positivity
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, mul_zero] at ht
    exact hpos.ne' ht
  have hv : padicValRat p (t^2+1) = 1-2*i+2*padicValRat p z := by
    rw [ht, padicValRat.mul hr (pow_ne_zero _ hz), val_sq, hi]
  have hl : 0 < padicValRat p (t^2+1) := by
    by_contra! hn
    have hx : t ≠ 0 := by
      rintro rfl
      norm_num [padicValRat.one] at hv
      omega
    by_cases hlt : padicValRat p (t^2) < 0
    · have he := padicValRat.add_eq_min hpos.ne' (pow_ne_zero _ hx) one_ne_zero
        (p := p) (by rw [padicValRat.one]; omega)
      rw [padicValRat.one, min_eq_left hlt.le, val_sq] at he
      omega
    · have hmin := padicValRat.min_le_padicValRat_add (p := p) hpos.ne'
      rw [padicValRat.one] at hmin
      omega
  have htwo : padicValRat p (-(2 : ℚ)) = 0 := by rw [padicValRat.neg, two_unit hp]
  have hne : t^2+1 + -(2 : ℚ) ≠ 0 := by
    rw [show t^2+1 + -(2 : ℚ) = t^2-1 by ring, ht']
    exact mul_ne_zero hk (pow_ne_zero _ hb)
  have hd := padicValRat.add_eq_min hne hpos.ne' (by norm_num : -(2 : ℚ) ≠ 0)
    (p := p) (by omega)
  rw [htwo, min_eq_right hl.le, show t^2+1 + -(2 : ℚ) = t^2-1 by ring,
    ht', padicValRat.mul hk (pow_ne_zero _ hb), val_sq] at hd
  exact ⟨-padicValRat p b, by omega⟩

lemma Slopes.deep (h : Slopes r x) (hr : r ≠ 0) (hp : 25 < p)
    (hi : padicValRat p r = 1-2*i) : Deep p i x := by
  obtain ⟨hn,hj⟩ := h
  obtain ⟨e,he⟩ := hj.even hr (div_ne_zero hn two_ne_zero) hp hi
  rw [padicValRat.div hn two_ne_zero, two_unit hp, sub_zero] at he
  by_cases hx : x = 0
  · exact Or.inl hx
  have ht : padicValRat p (r*x^2) = 1-2*i+2*padicValRat p x := by
    rw [padicValRat.mul hr (pow_ne_zero _ hx), val_sq, hi]
  have hs := padicValRat.add_eq_min hn one_ne_zero (mul_ne_zero hr (pow_ne_zero _ hx))
    (p := p) (by rw [padicValRat.one]; omega)
  rw [padicValRat.one] at hs
  exact Or.inr (by omega)

private lemma denominator (hr : r ≠ 0) (hu : u ≠ 0) (hn : 1-r*u^2 ≠ 0)
    (hi : padicValRat p r = 1-2*i) :
    padicValRat p (1-r*u^2) = min 0 (1-2*i+2*padicValRat p u) := by
  rw [sub_eq_add_neg] at hn ⊢
  have ht : padicValRat p (-(r*u^2)) = 1-2*i+2*padicValRat p u := by
    rw [padicValRat.neg, padicValRat.mul hr (pow_ne_zero _ hu), val_sq, hi]
  rw [padicValRat.add_eq_min hn one_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero hr (pow_ne_zero _ hu)))
    (by rw [padicValRat.one, ht]; omega), padicValRat.one, ht]

lemma Lambda.deep (h : Lambda r x) (hr : r ≠ 0)
    (hi : padicValRat p r = 1-2*i) : Deep p 0 x := by
  obtain ⟨u,hn,rfl⟩ := h
  right
  by_cases hu : u = 0
  · simp [hu, padicValRat.one]
  rw [padicValRat.div one_ne_zero hn, denominator hr hu hn hi, padicValRat.one]
  omega

lemma Simple.deep (h : Simple r x) (hr : r ≠ 0)
    (hi : padicValRat p r = 1-2*i) : Deep p i x := by
  obtain ⟨u,hn,rfl⟩ := h
  by_cases hu : u = 0
  · exact Or.inl (by simp [hu])
  right
  rw [padicValRat.div hu hn, denominator hr hu hn hi]
  omega

lemma Delta.deep (h : Delta r x) (hr : r ≠ 0) (hp : 25 < p)
    (hi : padicValRat p r = 1-2*i) : Deep p i x := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := h
  exact ((ha.deep hr hp hi).sub (hb.deep hr hp hi)).sub
    ((hc.deep hr hp hi).sub (hd.deep hr hp hi))

lemma Scale.deep (h : Scale r x) (hr : r ≠ 0) (hp : 25 < p)
    (hi : padicValRat p r = 1-2*i) : Deep p 1 x := by
  obtain ⟨l,t,u,hl,ht,hu,rfl⟩ := h
  have hv : Deep p (1-2*i) r := Or.inr hi.ge
  exact ((((hv.mul (hl.deep hr hi)).mul (ht.deep hr hp hi)).mul
    (hu.deep hr hp hi))).weaken (by omega)

lemma Spread.deep (h : Spread r x) (hr : r ≠ 0) (hp : 25 < p)
    (hi : padicValRat p r = 1-2*i) : Deep p (min 1 i) x := by
  obtain ⟨a,b,u,v,l,ha,hb,hu,hv,hl,rfl⟩ := h
  have h₁ := ((ha.deep hr hi).add (hb.deep hr hi)).weaken (min_le_right 1 i)
  have h₂ := (hu.deep hr hp hi).weaken (min_le_left 1 i)
  have h₃ := (hl.deep hr hi).mul (hv.deep hr hp hi)
  exact (h₁.add h₂).add (h₃.weaken (by omega))

theorem separate (hr : r ≠ 0) (hp : 25 < p) (hodd : Odd (padicValRat p r))
    (hn : x ≠ 0) (h : Spread r (8*(1-1/x))) : padicValRat p x ≠ padicValRat p r := by
  intro he
  obtain ⟨m,hm⟩ := hodd
  have hi : padicValRat p r = 1-2*(-m) := by omega
  have hv : padicValRat p (-(1/x)) = -padicValRat p r := by
    rw [padicValRat.neg, padicValRat.div one_ne_zero hn, padicValRat.one, he, zero_sub]
  have hne : 1 + -(1/x) ≠ 0 := by
    intro h0
    have h1 := congrArg (padicValRat p) (neg_eq_of_add_eq_zero_left h0)
    rw [padicValRat.neg, padicValRat.one] at h1
    omega
  have hl := h.deep hr hp hi
  rw [sub_eq_add_neg] at hl
  have hz := hl.resolve_left (mul_ne_zero (by norm_num) hne)
  have h8 : padicValRat p 8 = 0 := by
    simpa using val_nat_unit (p := p) (n := 8) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [padicValRat.mul (by norm_num : (8:ℚ) ≠ 0) hne, h8, padicValRat.add_eq_min hne
    one_ne_zero (neg_ne_zero.mpr (div_ne_zero one_ne_zero hn))
    (by rw [padicValRat.one]; omega), padicValRat.one, hv] at hz
  omega

end
end HqqTwin
end

section
namespace HqqTwin
noncomputable section
open HqqDSL HqqSyntax

variable {X : Type} [Chart X] {r x : X → ℚ}

lemma joint_desc (hr : DF r) (hx : DF x) : DP (fun a => Joint (r a) (x a)) := by
  unfold Joint
  apply DP.ex
  apply ex_two
  have w := DF.id (X := (X × ℚ) × (ℚ × ℚ))
  have t := w.fst.snd.pow 2
  have left := (hr.comp w.fst.fst).mul (w.snd.fst.pow 2)
  have right := (hx.comp w.fst.fst).mul (w.snd.snd.pow 2)
  exact (w.snd.snd.ne (DF.const 0)).and
    (((t.add (DF.const 1)).eq left).and ((t.sub (DF.const 1)).eq right))

lemma slopes_desc (hr : DF r) (hx : DF x) : DP (fun a => Slopes (r a) (x a)) := by
  have h := (DF.const 1).add (hr.mul (hx.pow 2))
  exact (h.ne (DF.const 0)).and (joint_desc hr (h.div (DF.const 2)))

lemma lambda_desc (hr : DF r) (hx : DF x) : DP (fun a => Lambda (r a) (x a)) := by
  unfold Lambda
  apply DP.ex
  have w := DF.id (X := X × ℚ)
  have h := (DF.const 1).sub ((hr.comp w.fst).mul (w.snd.pow 2))
  exact (h.ne (DF.const 0)).and ((hx.comp w.fst).eq ((DF.const 1).div h))

lemma simple_desc (hr : DF r) (hx : DF x) : DP (fun a => Simple (r a) (x a)) := by
  unfold Simple
  apply DP.ex
  have w := DF.id (X := X × ℚ)
  have h := (DF.const 1).sub ((hr.comp w.fst).mul (w.snd.pow 2))
  exact (h.ne (DF.const 0)).and ((hx.comp w.fst).eq (w.snd.div h))

lemma delta_desc (hr : DF r) (hx : DF x) : DP (fun a => Delta (r a) (x a)) := by
  unfold Delta
  apply ex_two
  apply ex_two
  have w := DF.id (X := (X × (ℚ × ℚ)) × (ℚ × ℚ))
  have f := hr.comp w.fst.fst
  have d := (w.fst.snd.fst.sub w.fst.snd.snd).sub (w.snd.fst.sub w.snd.snd)
  exact (slopes_desc f w.fst.snd.fst).and ((slopes_desc f w.fst.snd.snd).and
    ((slopes_desc f w.snd.fst).and ((slopes_desc f w.snd.snd).and ((hx.comp w.fst.fst).eq d))))

lemma scale_desc (hr : DF r) (hx : DF x) : DP (fun a => Scale (r a) (x a)) := by
  unfold Scale
  apply DP.ex
  apply ex_two
  have w := DF.id (X := (X × ℚ) × (ℚ × ℚ))
  have f := hr.comp w.fst.fst
  have d := ((f.mul w.fst.snd).mul w.snd.fst).mul w.snd.snd
  exact (lambda_desc f w.fst.snd).and ((delta_desc f w.snd.fst).and
    ((delta_desc f w.snd.snd).and ((hx.comp w.fst.fst).eq d)))

lemma spread_desc (hr : DF r) (hx : DF x) : DP (fun a => Spread (r a) (x a)) := by
  unfold Spread
  apply ex_two
  apply ex_two
  apply DP.ex
  have w := DF.id (X := ((X × (ℚ × ℚ)) × (ℚ × ℚ)) × ℚ)
  have f := hr.comp w.fst.fst.fst
  have h₁ := w.fst.fst.snd.fst.add w.fst.fst.snd.snd
  have h₂ := (h₁.add w.fst.snd.fst).add (w.snd.mul w.fst.snd.snd)
  exact (simple_desc f w.fst.fst.snd.fst).and ((simple_desc f w.fst.fst.snd.snd).and
    ((scale_desc f w.fst.snd.fst).and ((scale_desc f w.fst.snd.snd).and
    ((lambda_desc f w.snd).and ((hx.comp w.fst.fst.fst).eq h₂)))))

theorem described : Described Test := by
  have w := DF.id (X := ℚ × ℚ)
  have d := (w.snd.pow 2).sub w.fst
  have e := (DF.const 8).mul ((DF.const 1).sub ((DF.const 1).div d))
  exact (d.ne (DF.const 0)).and (spread_desc w.fst e)

theorem safe : HqqFilter.Safe Test := by
  rintro r w hr ⟨hd,h⟩ p hp h25 ho hw
  let _ : Fact p.Prime := ⟨hp⟩
  have hn := separate hr h25 ho hd h
  have hw' : w ≠ 0 := by
    rintro rfl
    apply hn
    rw [zero_pow two_ne_zero, zero_sub, padicValRat.neg]
  refine ⟨hw', ?_⟩
  by_contra! hge
  obtain ⟨u,hu⟩ := ho
  have hlt : padicValRat p (-r) < padicValRat p (w^2) := by
    rw [padicValRat.neg, HqqGate.val_sq]
    omega
  apply hn
  rw [sub_eq_add_neg] at hd ⊢
  rw [padicValRat.add_eq_min hd (pow_ne_zero _ hw') (neg_ne_zero.mpr hr)
    hlt.ne', min_eq_right hlt.le, padicValRat.neg]

end
end HqqTwin
end
