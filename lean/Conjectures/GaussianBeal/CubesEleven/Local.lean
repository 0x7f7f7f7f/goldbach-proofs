import Conjectures.Erdos.Oai14Beal.CyclicPart01

/-
The loss at a ramified dyadic place can be 3/2 instead of 1.
The half-unit shift in the contact below keeps the same slope.
Adapted from the FiberLocal argument of OpenAI/math and its port
Conjectures.Erdos.Oai14Beal.CyclicPart01.
SPDX-License-Identifier: Apache-2.0
-/
noncomputable section
namespace CubesEleven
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
  deep : t = 0 ∨ (if p.val = 2 then 5.5 else if p.val = 3 then 9 else 11) ≤ t
  jet : JExact x t (t - (if p.val = 2 then 3/2 else 1))
  unit : t = 0 → JExact x 0 (-tax p.val)

lemma Side.neg (h : Side p x t) : Side p (-x) t :=
  ⟨h.deep,h.jet.neg,fun e => (h.unit e).neg⟩

lemma Side.big (h : Side p x t) : t = 0 ∨ 5.5 ≤ t :=
  h.deep.imp_right fun e => by split_ifs at e <;> linarith

lemma Side.nn (h : Side p x t) : 0 ≤ t := by
  rcases h.big with h|h <;> linarith

lemma Side.ordinary (h : Side p x t) (hp : p.val ≠ 2) :
    six.Pays x t (tax p.val) := by
  have j := h.jet
  simp only [hp, ↓reduceIte] at j
  refine ⟨h.nn,j,?_⟩
  rcases h.deep with e|e
  · simpa [e] using h.unit e
  · rw [if_neg hp] at e
    apply j.mono
    norm_num [d,k,Fiber.s,n]
    split at e <;> linarith [tax_nn p.val]

structure Ticket (p : Nat.Primes) (x y : PadicAlgCl p.val) (g : ℝ) : Prop where
  pad : ∀ a b : PadicAlgCl p.val, a^six.k = x → b^six.k = y → six.s.padMin a b = 0
  gain : ∀ r : PadicAlgCl p.val, r^six.k = x/y →
    ∃ a b, six.s.Local p six.q r a ∧ six.s.Local p six.q (six.mate r) b ∧
      2 * (g - six.loss p.val) ≤ a+b

private lemma dyad_off (hp : p.val = 2) (a : Side p x u) (b : Side p y v)
    (cop : min u v = 0) {r : PadicAlgCl p.val} (eq : r^six.k = x/y) :
    six.s.Local p six.q r (-2) := by
  change r^2 = x/y at eq
  have inactive (D : ℝ) (h : JExact (r^2) (u-v) (u-v-D)) (hd : 0 ≤ D)
      (le : D ≤ 1 + |u-v| / 6) : six.s.Local p six.q r (-2) := by
    have hv : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 := by
      simpa [hp] using (VExact.two (p:=p.val))
    have j := h.of_pow hv
    rw [sub_sub] at j
    refine .inactive j (by linarith) ?_
    norm_num [Fiber.s,n,vd,wild,hp,abs_div]
    linarith
  have htax : tax p.val = 1 := by norm_num [tax,vd,wild,n,hp]
  rcases a.big with ha|ha
  · rcases b.big with hb|hb
    · apply inactive 1 _ (by norm_num) (by linarith [abs_nonneg (u-v)])
      rw [eq,ha,hb]
      have ja := a.unit ha
      have jb := b.unit hb
      rw [htax, ← zero_sub] at ja jb
      exact ja.div_loss jb
    · apply inactive (3/2) _ (by norm_num) (by linarith [neg_le_abs (u-v)])
      rw [eq]
      simpa only [hp,↓reduceIte] using (a.jet.div_loss b.jet)
  · have hv : v = 0 := by rcases min_choice u v with h|h <;> linarith
    apply inactive (3/2) _ (by norm_num) (by linarith [le_abs_self (u-v)])
    rw [eq]
    simpa only [hp,↓reduceIte] using (a.jet.div_loss b.jet)

private lemma dyad_peel (hp : p.val = 2) {r : PadicAlgCl p.val}
    (h : JBound (r^2 - 1) (t-1/2) (t-1/2-1)) (ht : 5.5 ≤ t)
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

private lemma dyad_active (hp : p.val = 2) (hc : six.Valid 11 0.4619)
    {r : PadicAlgCl p.val} (h : JBound (r^2-1) (t-1/2) (t-1/2-1))
    (ht : 5.5 ≤ t) :
    ∃ a b, six.s.Local p six.q r a ∧ six.s.Local p six.q (-r) b ∧
      2 * (0.4619*t - 2) ≤ a+b := by
  let G (b : Bool) := (t-9/4) * six.unitGain 11 b
  have good (b : Bool) (r : PadicAlgCl p.val)
      (j : JBound (r-ε b) (t-1/2-1) (t-1/2-1-1)) :
      six.s.Local p six.q r (G b) := by
    have vf0 : six.s.vf p.val b = 0 := by
      cases b <;> norm_num [vf,Fiber.s,n,vd,wild,hp]
    refine Local.scaled b (t-9/4) ((11-1)/11) (six.unitGain 11 b) j ?_
      (by linarith) (by norm_num) (by norm_num) ?_ ?_ le_rfl ?_
    · norm_num [Fiber.s,n,vd,wild,hp]
      linarith
    · rw [depth,vf0]
      norm_num [Fiber.s,n,vd,wild,hp]
      linarith
    · rw [depth,vf0]
      norm_num [Fiber.s,n,vd,wild,hp]
      linarith
    · simp [G,vf0]
  have total : 2 * (0.4619*t - 2) ≤ G true + G false := by
    have gain : 2*0.4619 ≤ six.unitGain 11 true + six.unitGain 11 false := hc.tame
    unfold G
    linarith only [mul_le_mul_of_nonneg_left gain (show 0 ≤ t-9/4 by linarith)]
  rcases le_total ‖r-1‖ ‖r+1‖ with hl|hl
  · have e := dyad_peel hp h ht hl
    exact ⟨_, _, good true r e,
      good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), total⟩
  · have e := dyad_peel hp (r := -r) (by rwa [neg_sq]) ht (by
      rw [show -r-1=-(r+1) by ring, show -r+1=-(r-1) by ring, norm_neg,norm_neg]
      exact hl)
    rw [add_comm (G true)] at total
    exact ⟨_, _, good false r (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg),
      good true (-r) e, total⟩


def cost3 (k : ℕ) : ℝ := if k = 1 then 0.04 else 1 / 2

def fee (k p : ℕ) := (if p = 2 then (1:ℝ) else 0) +
  (if p = 3 then cost3 k else 0)

private lemma three_far (hp : p.val = 3) (a : Side p x u) (b : Side p y v)
    (far : 9 ≤ |u-v|) {r : PadicAlgCl p.val} (eq : r^six.k = x/y) :
    six.s.Local p six.q r (-1/2) := by
  have hp2 : p.val ≠ 2 := by omega
  change r^2 = x/y at eq
  have j := (a.ordinary hp2).one.div_loss (b.ordinary hp2).one
  rw [← eq] at j
  have hv : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 := by
    simpa [hp] using (VExact.two (p:=p.val))
  have h := j.of_pow hv
  rw [sub_zero] at h
  refine .inactive h (by norm_num) ?_
  norm_num [Fiber.s,n,vd,wild,hp,abs_div]
  linarith

private lemma three_near (hp : p.val = 3) (hc : six.Valid 11 0.4619)
    (hn : six.Valid 9 0.459) (a : Side p x u) (b : Side p y v)
    (cop : min u v = 0) (c : Side p (x-y) t) (ht : 9 ≤ t) (k : ℕ)
    {r : PadicAlgCl p.val} (hr : r^six.k = x/y) :
    ∃ g h, six.s.Local p six.q r g ∧ six.s.Local p six.q (six.mate r) h ∧
      2 * (0.4619*t-fee k p.val-six.loss p.val) ≤ g+h := by
  have hp2 : p.val ≠ 2 := by omega
  have vz : v = 0 := by
    by_cases eq : u = v
    · rwa [eq,min_self] at cop
    have he := a.jet.val.sub_of_ne b.jet.val eq
    rw [cop] at he
    linarith [c.jet.val.unique he]
  have close := (c.ordinary hp2).one.div_loss (b.ordinary hp2).one
  rw [sub_div,div_self b.jet.val.ne,vz,sub_zero] at close
  have unit : JExact (x/y) 0 0 := by
    have h := JExact.one.add_of_lt close.bound (by linarith)
    rw [add_sub_cancel,min_eq_left (by linarith : (0:ℝ) ≤ t-1)] at h
    exact h
  have pays {q : PadicAlgCl p.val} (h : JExact q 0 0) : six.Pays q 0 0 :=
    ⟨le_rfl,h.mono (by norm_num),by simpa using h⟩
  have le : 0.04 ≤ fee k p.val := by norm_num [fee,cost3,hp]; split <;> norm_num
  have hr' : r^six.k = x/y/1 := by rw [div_one,hr]
  by_cases h : 11 ≤ t
  · have inp : six.Input 11 0.4619 (x/y) 1 (0.4619*t-fee k p.val) :=
      .mk (pays unit) (pays JExact.one) (min_self _) close (.inr h) le_rfl (by linarith)
    exact inp.gain hc hr'
  · have inp : six.Input 9 0.459 (x/y) 1 (0.4619*t-fee k p.val) :=
      .mk (pays unit) (pays JExact.one) (min_self _) close (.inr ht) le_rfl (by linarith)
    exact inp.gain hn hr'

lemma ticket (k : ℕ) (hc : six.Valid 11 0.4619) (hn : six.Valid 9 0.459)
    (a : Side p x u) (b : Side p y v) (cop : min u v = 0) (c : Side p (x-y) t)
    (special : p.val = 3 → k = 1 → 9 ≤ t ∨ 9 ≤ u ∨ 9 ≤ v) :
    Ticket p x y (0.4619*t-fee k p.val) := by
  constructor
  · rintro A B e f
    have hA : VExact p.val (A^six.k) u := e.symm ▸ a.jet.val
    have hB : VExact p.val (B^six.k) v := f.symm ▸ b.jet.val
    rw [Shape.padMin,(hA.of_pow six.k_pos.ne').padVal,(hB.of_pow six.k_pos.ne').padVal,
      min_div_div_right (Nat.cast_nonneg _),cop,zero_div,mul_zero]
  intro r hr
  by_cases hp : p.val = 2
  · have el : six.loss p.val = 1 := by norm_num [loss,Fiber.s,vd,wild,n,hp]
    have et : fee k p.val = 1 := by norm_num [fee,hp]
    rw [el,et,sub_sub,show (1:ℝ)+1=2 by norm_num]
    rcases c.big with h0|ht
    · refine ⟨_,_,dyad_off hp a b cop hr,
        dyad_off hp a b cop ((six.mate_pow r).trans hr), ?_⟩
      norm_num [h0]
    have vy : v = 0 := by
      by_cases eq : u = v
      · rwa [eq,min_self] at cop
      have he := a.jet.val.sub_of_ne b.jet.val eq
      rw [cop] at he
      linarith [c.jet.val.unique he]
    have close := c.jet.div_loss b.jet
    rw [sub_div,div_self b.jet.val.ne,vy,sub_zero,if_pos hp,← hr] at close
    apply dyad_active hp hc _ ht
    exact close.bound.mono (by linarith) (by linarith)

  by_cases hp3 : p.val = 3
  · have gap : t = 0 ∨ 9 ≤ t := by simpa [hp3] using c.deep
    rcases gap with h|h
    · by_cases hk : k = 1
      · have far : 9 ≤ |u-v| := by
          rcases special hp3 hk with e|e|e
          · linarith
          · rcases min_choice u v with he|he <;> linarith [le_abs_self (u-v)]
          · rcases min_choice u v with he|he <;> linarith [neg_le_abs (u-v)]
        refine ⟨_,_,three_far hp3 a b far hr,
          three_far hp3 a b far ((six.mate_pow r).trans hr),?_⟩
        norm_num [h,fee,cost3,hp3,loss,Fiber.s,vd,wild,n,hk]
      · have inp : six.Input 11 0.4619 x y (0.4619*t-fee k p.val) := by
          refine .mk (a.ordinary hp) (b.ordinary hp) cop (c.ordinary hp).one
            (.inl h) (tax_nn _) ?_
          norm_num [tax,fee,cost3,hp3,vd,wild,n,hk]
        exact inp.gain hc hr
    · exact three_near hp3 hc hn a b cop c h k hr
  have inp : six.Input 11 0.4619 x y (0.4619*t-fee k p.val) := by
    refine .mk (a.ordinary hp) (b.ordinary hp) cop (c.ordinary hp).one ?_ (tax_nn _) ?_
    · simpa [hp,hp3] using c.deep
    · norm_num [tax,fee,hp,hp3,vd,wild,n]
  exact inp.gain hc hr

end
end CubesEleven
