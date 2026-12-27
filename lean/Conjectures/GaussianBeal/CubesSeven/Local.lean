import Conjectures.GaussianBeal.SeventeenThreeHigh.Core
import Conjectures.Erdos.Oai14Beal.CyclicPart01

/-
The loss at a ramified dyadic place can be 3/2 instead of 1.
The half-unit shift in the contact below keeps the same slope.
Adapted from the FiberLocal argument of OpenAI/math and its port
Conjectures.Erdos.Oai14Beal.CyclicPart01.
SPDX-License-Identifier: Apache-2.0
-/
noncomputable section
namespace CubesSeven
open Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

def tax (p : ℕ) : ℝ := (if p = 2 then 1 else 0) + hex.vd p

lemma tax_nn (p : ℕ) : 0 ≤ tax p := by
  unfold tax
  split <;> linarith [hex.vd_nonneg p]

lemma tax_le (p : ℕ) : tax p ≤ 1 := by
  by_cases h : p = 2
  · norm_num [tax,h,vd,wild,n]
  · simpa [tax,h] using hex.vd_le p

section
variable {p : Nat.Primes} {x y z : PadicAlgCl p.val} {t u v g : ℝ}

structure Side (p : Nat.Primes) (x : PadicAlgCl p.val) (t : ℝ) : Prop where
  deep : t = 0 ∨ (if p.val = 2 then 3.5 else if p.val = 3 then 5.5 else 7) ≤ t
  jet : JExact x t (t - (if p.val = 2 then 3/2 else 1))
  unit : t = 0 → JExact x 0 (-tax p.val)

lemma Side.neg (h : Side p x t) : Side p (-x) t :=
  ⟨h.deep,h.jet.neg,fun e => (h.unit e).neg⟩

lemma Side.big (h : Side p x t) : t = 0 ∨ 3.5 ≤ t :=
  h.deep.imp_right fun e => by split_ifs at e <;> linarith

lemma Side.nn (h : Side p x t) : 0 ≤ t := by
  rcases h.big with h|h <;> linarith

private lemma dyad_peel (hp : p.val = 2) {r : PadicAlgCl p.val}
    (h : JBound (r^2 - 1) (t-1/2) (t-1/2-1)) (ht : 3.5 ≤ t)
    (hl : ‖r-1‖ ≤ ‖r+1‖) : JBound (r-1) (t-1/2-1) (t-1/2-1-1) := by
  have hv : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa [hp] using (VExact.two (p:=p.val))
  have hle : ‖(2:PadicAlgCl p.val)‖ ≤ ‖r+1‖ := by
    rw [show (2:PadicAlgCl p.val) = r+1-(r-1) by ring, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg,max_eq_left hl]
  refine h.peel_one (by simpa using hv) le_rfl ?_ (by linarith)
  apply hv.cancel_left
  rw [add_sub_cancel]
  apply h.val.of_norm_le
  rw [show r^2-1=(r+1)*(r-1) by ring, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)


open SeventeenThreeHighMaster

def taxPN (p : ℕ) : ℝ :=
  (if p = 2 then 38/55 else 0) + (if p = 3 then 19/55 else 0)

variable {w r : PadicAlgCl p.val}

def Paid (p : Nat.Primes) (w r : PadicAlgCl p.val) (g : ℝ) :=
  ∀ z : PadicAlgCl p.val, z^3 = r → Neighbours.Net (Neighbours.Bid p) w z g

private lemma away_unit (h : VExact p.val r 0) (e : VExact p.val (r^2 - 1) 0) :
    VExact p.val (r - 1) 0 := by
  have hb := h.bound.sub VExact.one.bound
  have hc := h.bound.add VExact.one.bound
  rw [show r^2 - 1 = (r-1)*(r+1) by ring] at e
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul e.ne)
  obtain ⟨b,hb'⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul e.ne)
  have h0 := (ha.mul hb').unique e
  have hz : a = 0 := by linarith [ha.bound_iff.mp hb,hb'.bound_iff.mp hc]
  exact hz ▸ ha

private lemma off (hw : hex.Root w) (a : Side p x u) (b : Side p y v)
    (cop : min u v = 0) (c : Side p (x-y) 0)
    (eq : r^2 = x/y) : Paid p w r (-taxPN p.val) := by
  let D := if u = v then tax p.val else if p.val = 2 then (3:ℝ)/2 else 1
  let d := if p.val = 2 then (-2:ℝ) else if p.val = 3 then -1 else 0
  have hx : JExact (r^2) (u-v) (u-v-D) := by
    rw [eq]
    unfold D
    by_cases he : u = v
    · have hv : v = 0 := by rwa [he,min_self] at cop
      have hu := he.trans hv
      rw [if_pos he,hu,hv]
      have ja := a.unit hu
      have jb := b.unit hv
      rw [← zero_sub] at ja jb
      exact ja.div_loss jb
    · rw [if_neg he]
      exact a.jet.div_loss b.jet
  have h2 : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (if p.val = 2 then 1 else 0) := by
    simpa using (VExact.two (p:=p.val))
  have jr := hx.of_pow h2
  rw [Nat.cast_ofNat,sub_sub] at jr
  have ht : -taxPN p.val = 19/55 * d := by
    by_cases hp : p.val = 2
    · norm_num [taxPN,d,hp]
    · unfold d taxPN; rw [if_neg hp,if_neg hp]; split <;> norm_num
  rw [ht]
  intro z hz
  refine net_off_pn hw (by rw [hz]; exact jr) ?_ ?_ ?_
  · intro _ he
    have uv : u = v := by linarith
    have hv : v = 0 := by rwa [uv,min_self] at cop
    rw [hz]
    apply away_unit (he ▸ jr.val)
    have h := c.jet.val.div b.jet.val
    rw [sub_div,div_self b.jet.val.ne,← eq,hv,sub_zero] at h
    exact h
  · unfold d
    by_cases hp : p.val = 2
    · norm_num [hp,vd,wild,n]
    · by_cases hp3 : p.val = 3 <;> norm_num [hp,hp3,vd,wild,n]
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    by_cases he : u = v
    · by_cases hp : p.val = 2
      · norm_num [d,D,tax,he,hp,vd,wild,n]
      · by_cases h3 : p.val = 3 <;> norm_num [d,D,tax,he,hp,h3,vd,wild,n]
    have gap : (if p.val = 2 then 3.5 else if p.val = 3 then 5.5 else 7) ≤ |u-v| := by
      rcases min_choice u v with h|h
      · have hu := h.symm.trans cop
        have hv := b.deep.resolve_left (fun e => he (hu.trans e.symm))
        linarith [neg_le_abs (u-v)]
      · have hv := h.symm.trans cop
        have hu := a.deep.resolve_left (fun e => he (e.trans hv.symm))
        linarith [le_abs_self (u-v)]
    by_cases hp : p.val = 2
    · norm_num [D,d,hp,he,vd,wild,n] at gap ⊢; linarith
    · by_cases h3 : p.val = 3 <;> norm_num [D,d,hp,h3,he,vd,wild,n] at gap ⊢ <;> linarith

open Neighbours

private lemma activeOrd {m : ℝ} (hw : hex.Root w) (hp : p.val ≠ 3) (hm : 0 < m)
    (hr : Lease (Bid p) m g) (hj : JBound (r-1) m (m-1)) :
    ∃ a b, Paid p w r a ∧ Paid p w (-r) b ∧ g ≤ a+b := by
  obtain ⟨a,b,ha,hb,h⟩ := hr
  refine ⟨a,b,?_,?_,h⟩
  · intro z hz
    have ht := chart_ordinary hw hp (b:=true) (u:=z) (by rw [hz]; exact hj) hm
    exact ht.net hm.le (by linarith) ha (by linarith)
  · intro z hz
    have hf := chart_ordinary hw hp (b:=false) (u:=z) (by
      rw [hz,show -r - ε false = -(r-1) by simp [ε]; ring]
      exact hj.neg) hm
    exact hf.net hm.le (by linarith) hb (by linarith)

private lemma activeThree {m : ℝ} (hw : hex.Root w) (hp : p.val = 3) (hm : 3 ≤ m)
    (hr : Lease3 (Bid p) m g) (hj : JBound (r-1) m (m-1)) :
    ∃ a b, Paid p w r a ∧ Paid p w (-r) b ∧ g ≤ a+b := by
  obtain ⟨a,b,ha,hb,h⟩ := hr
  refine ⟨a+1/2,b,?_,?_,by linarith⟩
  · intro z hz
    have ht := chart_three hw hp (b:=true) (u:=z) (by rw [hz]; exact hj) hm
    rw [show OrderTriple.contact3 true m = m-3/2 by
          norm_num [OrderTriple.contact3,OrderTriple.extra]; ring,
        show OrderTriple.extra true = 1/2 by rfl] at ht
    exact ht.net (by linarith) (by linarith) ha le_rfl
  · intro z hz
    have hf := chart_three hw hp (b:=false) (u:=z) (by
      rw [hz,show -r - ε false = -(r-1) by simp [ε]; ring]
      exact hj.neg) hm
    rw [show OrderTriple.contact3 false m = m-1/2 by simp [OrderTriple.contact3,OrderTriple.extra],
        show OrderTriple.extra false = 0 by rfl] at hf
    exact hf.net (by linarith) (by linarith) hb (by linarith)

private lemma dyadLease (ht : 3.5 ≤ t) :
    Lease (Bid p) (t-1/2-1) (2*(0.2168*t-38/55)) := by
  let m := t-1/2-1
  have hm : 2 ≤ m := by unfold m; linarith
  have z : 11/9*(0:ℝ) ≤ income (hex.weightLog false) 0 1 0 := by
    unfold income
    rw [OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num)]
    norm_num
  have hs := bid_increment (p:=p) (by norm_num) (by norm_num) baseS3 baseS2 (m-3/2) (by linarith)
  have hl := bid_increment (p:=p) (by norm_num) (by norm_num) z baseL2 (m-1) (by linarith)
  rw [show 3/2+(m-3/2)=m by ring,show 1/2+(m-3/2)=m-1 by ring] at hs
  rw [show 1+(m-1)=m by ring,zero_add] at hl
  exact ⟨_,_,hs,hl,by dsimp [m]; linarith⟩

private lemma threeLease (ht : 5.5 ≤ t) :
    Lease3 (Bid p) t (2*(0.2168*t-19/55)) := by
  have hs := bid_increment (p:=p) (by norm_num) (by norm_num) baseS8 baseS2 (t-3/2-4) (by linarith)
  have hl := bid_long9_rate (p:=p) (c:=t-1/2) (by linarith)
  rw [show 4+(t-3/2-4)=t-3/2 by ring,show 3+(t-3/2-4)=t-3/2-1 by ring] at hs
  exact ⟨_,_,hs,hl,by linarith⟩

private lemma active (hw : hex.Root w)
    (h : JExact (r^2-1) t (t-(if p.val = 2 then 3/2 else 1)))
    (ht : (if p.val = 2 then 3.5 else if p.val = 3 then 5.5 else 7) ≤ t) :
    ∃ a b, Paid p w r a ∧ Paid p w (-r) b ∧ 2*(0.2168*t-taxPN p.val) ≤ a+b := by
  by_cases hp : p.val = 2
  · rw [if_pos hp] at ht h
    rw [show taxPN p.val = 38/55 by norm_num [taxPN,hp]]
    have hk : JBound (r^2-1) (t-1/2) (t-1/2-1) := h.bound.mono (by linarith) (by linarith)
    have hlease := dyadLease (p:=p) ht
    have hp3 : p.val ≠ 3 := by omega
    rcases le_total ‖r-1‖ ‖r+1‖ with e|e
    · exact activeOrd hw hp3 (by linarith) hlease (dyad_peel hp hk ht e)
    have hk' := dyad_peel (r:=-r) (t:=t) hp (by rwa [neg_sq]) ht (by
      rw [show -r-1 = -(r+1) by ring,show -r+1 = -(r-1) by ring,norm_neg,norm_neg]
      exact e)
    obtain ⟨a,b,ha,hb,he⟩ := activeOrd hw hp3 (by linarith) hlease hk'
    rw [neg_neg] at hb
    exact ⟨b,a,hb,ha,by linarith⟩
  rw [if_neg hp] at ht h
  have ht0 : 0 < t := by split at ht <;> linarith
  have hv : VExact p.val (2:PadicAlgCl p.val) 0 := by simpa [hp] using (VExact.two (p:=p.val))
  have take {x : PadicAlgCl p.val} (hj : JBound (x-1) t (t-1)) :
      ∃ a b, Paid p w x a ∧ Paid p w (-x) b ∧ 2*(0.2168*t-taxPN p.val) ≤ a+b := by
    by_cases hp3 : p.val = 3
    · rw [if_pos hp3] at ht
      rw [show taxPN p.val = 19/55 by norm_num [taxPN,hp3]]
      exact activeThree hw hp3 (by linarith) (threeLease ht) hj
    · rw [if_neg hp3] at ht
      rw [show taxPN p.val = 0 by simp [taxPN,hp,hp3]]
      exact activeOrd hw hp3 ht0 (lease_five (by linarith) (by linarith)) hj
  have jp := h.peel_sq_one hv ht0 (by linarith)
  rw [sub_zero] at jp
  rcases jp with e|e
  · exact take e.1.bound
  obtain ⟨a,b,ha,hb,he⟩ := take (x:=-r) (by rw [show -r-1 = -(r+1) by ring]; exact e.1.bound.neg)
  rw [neg_neg] at hb
  exact ⟨b,a,hb,ha,by linarith⟩

lemma paired (hw : hex.Root w) (a : Side p x u) (b : Side p y v)
    (cop : min u v = 0) (c : Side p (x-y) t)
    {A B : PadicAlgCl p.val} (e : A^2=x) (f : B^2=y) :
    ∃ g h, LocalPN p w A B g ∧ LocalPN p w (-A) B h ∧
      2*(0.2168*t-taxPN p.val) ≤ g+h := by
  have lift (hr : ∃ g h, Paid p w (A/B) g ∧ Paid p w (-(A/B)) h ∧
      2*(0.2168*t-taxPN p.val) ≤ g+h) :
      ∃ g h, LocalPN p w A B g ∧ LocalPN p w (-A) B h ∧
      2*(0.2168*t-taxPN p.val) ≤ g+h := by
    have hA : VExact p.val (A^2) u := e.symm ▸ a.jet.val
    have hB : VExact p.val (B^2) v := f.symm ▸ b.jet.val
    obtain ⟨g,h,hg,hh,gh⟩ := hr
    refine ⟨g,h,?_,?_,gh⟩
    · unfold LocalPN
      rw [(hA.of_pow (by decide)).padVal,(hB.of_pow (by decide)).padVal,
        min_div_div_right (Nat.cast_nonneg _),cop,zero_div,zero_div,sub_zero]
      exact hg
    · unfold LocalPN
      rw [(hA.of_pow (by decide)).neg.padVal,(hB.of_pow (by decide)).padVal,
        min_div_div_right (Nat.cast_nonneg _),cop,zero_div,zero_div,sub_zero,neg_div]
      exact hh
  apply lift
  have eq : (A/B)^2 = x/y := by rw [div_pow,e,f]
  rcases c.deep with ht|ht
  · subst t
    exact ⟨_,_,off hw a b cop c eq,off hw a b cop c ((neg_sq _).trans eq),by linarith⟩
  have vy : v = 0 := by
    by_cases he : u = v
    · rwa [he,min_self] at cop
    have he' := a.jet.val.sub_of_ne b.jet.val he
    rw [cop] at he'
    have ht0 := c.jet.val.unique he'
    split_ifs at ht <;> linarith
  have close := c.jet.div_loss b.jet
  rw [sub_div,div_self b.jet.val.ne,vy,sub_zero,← eq] at close
  exact active hw close ht

end
end CubesSeven
