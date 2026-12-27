import Conjectures.Erdos.Oai14Beal.CyclicPart01

/-
The loss at a ramified dyadic place can be 3/2 instead of 1.
The half-unit shift in the contact below keeps the same slope.
Adapted from the FiberLocal argument of OpenAI/math and its port
Conjectures.Erdos.Oai14Beal.CyclicPart01.
SPDX-License-Identifier: Apache-2.0
-/
noncomputable section
namespace CubesThirteen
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
  deep : t = 0 ∨ (if p.val = 2 then 6.5 else 11) ≤ t
  jet : JExact x t (t - (if p.val = 2 then 3/2 else 1))
  unit : t = 0 → JExact x 0 (-tax p.val)

lemma Side.neg (h : Side p x t) : Side p (-x) t :=
  ⟨h.deep,h.jet.neg,fun e => (h.unit e).neg⟩

lemma Side.big (h : Side p x t) : t = 0 ∨ 6.5 ≤ t :=
  h.deep.imp_right fun e => by split at e <;> linarith

lemma Side.nn (h : Side p x t) : 0 ≤ t := by
  rcases h.big with h|h <;> linarith

lemma Side.ordinary (h : Side p x t) (hp : p.val ≠ 2) :
    six.Pays x t (tax p.val) := by
  have j := h.jet
  simp only [hp, ↓reduceIte] at j
  refine ⟨h.nn,j,?_⟩
  rcases h.big with e|e
  · simpa [e] using h.unit e
  · apply j.mono
    norm_num [d,k,Fiber.s,n]
    linarith [tax_nn p.val]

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
    (h : JBound (r^2 - 1) (t-1/2) (t-1/2-1)) (ht : 6.5 ≤ t)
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
    (ht : 6.5 ≤ t) :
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

lemma ticket (hc : six.Valid 11 0.4619) (a : Side p x u) (b : Side p y v)
    (cop : min u v = 0) (c : Side p (x-y) t) :
    Ticket p x y (0.4619*t-tax p.val) := by
  by_cases hp : p.val = 2
  · constructor
    · rintro A B e f
      have hA : VExact p.val (A^six.k) u := e.symm ▸ a.jet.val
      have hB : VExact p.val (B^six.k) v := f.symm ▸ b.jet.val
      rw [Shape.padMin,(hA.of_pow six.k_pos.ne').padVal,(hB.of_pow six.k_pos.ne').padVal,
        min_div_div_right (Nat.cast_nonneg _),cop,zero_div,mul_zero]
    intro r hr
    have el : six.loss p.val = 1 := by norm_num [loss,Fiber.s,vd,wild,n,hp]
    have et : tax p.val = 1 := by norm_num [tax,vd,wild,n,hp]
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
  · have inp : six.Input 11 0.4619 x y (0.4619*t-tax p.val) := by
      refine .mk (a.ordinary hp) (b.ordinary hp) cop (c.ordinary hp).one ?_ (tax_nn _) le_rfl
      simpa only [hp,↓reduceIte] using c.deep
    exact ⟨fun _ _ => inp.padMin,fun _ => inp.gain hc⟩

end
end CubesThirteen
