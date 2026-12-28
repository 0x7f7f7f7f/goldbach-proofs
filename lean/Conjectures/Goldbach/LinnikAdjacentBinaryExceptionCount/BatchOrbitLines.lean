import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitBillingScale
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.OrbitQuiet
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.OrbitFrontWeight
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkBeams

section FileOrbitLines

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}
variable {g : Rule} {i : TripleKey} {B ε : ℝ} {z : ℂ} {D : ℕ} {N : Node} {v : Rack} {f : Signal}

structure Lines (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (X A ρ Z Y B ε : ℝ) (k : ℕ) :
    Prop where
  ht : t.Valid X A ρ Z k
  r : u.Ready X Y
  ha : 1 ≤ A
  ha' : A ≤ Y
  hr : 1 ≤ ρ
  hw : t.wide
  hz : u.W ≤ Z
  hg : KernelRule g A B ε k
  hi : i ∈ g.triples
  hb : B ≤ Y
  hrA : A ≤ u.R+1
  hrB : B ≤ u.R+1
  hk : u.k ≤ k

def allowance (t : Stage) (Y : ℝ) :=
  (1+quietFee Y)*t.mass*(t.U+t.U*t.B) / t.Q

lemma Valid.allowance (ht : t.Valid X A ρ Z k) (r : u.Ready X Y) :
    0 ≤ t.allowance Y := by
  have := fee_quiet.one r.toll
  have := ht.up
  have := ht.bp
  have := ht.qp
  have hm : 0 ≤ t.mass := sum_nonneg (fun _ _ => norm_nonneg _)
  unfold Stage.allowance
  positivity

lemma Lines.woven (l : Lines t u g i X A ρ Z Y B ε k) (q : Duo) (hq : q ∈ t.pairs) :
    Woven u.k (u.R+1) (t.field g i q) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := l.ht.smooth q hq
  obtain ⟨j₁,j₂⟩ := mem_product.mp l.hi
  obtain ⟨j₂,j₃⟩ := mem_product.mp j₂
  exact ⟨_,_,_,_,_,_,_,_,_,(l.ht.pair q hq).box l.ht l.hw.1,
    ⟨fun y => ((h₁.jet y).lower l.hk).raise l.hrA,h₁.off⟩,
    ⟨fun y => ((h₂.jet y).lower l.hk).raise l.hrA,h₂.off⟩,
    fun y => ((h₃ y).lower l.hk).raise l.hrA,(l.hg.loc _ j₁).trans l.hrB,
    (l.hg.loc _ j₂).trans l.hrB,(l.hg.loc _ j₃).trans l.hrB,rfl⟩

lemma Lines.seed (l : Lines t u g i X A ρ Z Y B ε k) (q : Duo) : Seed (t.head g i q) :=
  (head_packet l.ht l.hg l.hi q).seed

lemma Lines.tiny (l : Lines t u g i X A ρ Z Y B ε k) (q : Duo) (p : t.Aligned q a b) :
    X^1200 * t.mass * (1/X^(1700:ℕ)) ≤ t.mass*t.U / tier q a b := by
  have hx := l.r.large_one
  have hS := p.pos l.ht
  have hs := p.tier_bound l.ht l.r
  have hu := l.ht.up
  have hm : 0 ≤ t.mass := sum_nonneg (fun _ _ => norm_nonneg _)
  rw [le_div_iff₀ (by positivity),← mul_div_assoc,mul_one,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hs (show 0 ≤ X^1200*t.mass by positivity)).trans
  have h₁ : 1 ≤ t.U*X^400 := by
    have hx' : 2 ≤ X^400 := (show 2 ≤ X by linarith [l.r.large]).trans
      (le_self_pow₀ hx (by decide))
    exact (show (1:ℝ) = (1/2)*2 by norm_num).trans_le
      (mul_le_mul l.ht.length hx' (by norm_num) hu.le)
  calc
    _ = t.mass*(X^1200*X^100) := by rw [mul_comm _ t.mass,mul_assoc]
    _ ≤ (t.mass*(X^1200*X^100))*(t.U*X^400) :=
      le_mul_of_one_le_right (by positivity) h₁
    _ = t.mass*t.U*(X^1200*X^100*X^400) := mul_mul_mul_comm _ _ _ _
    _ = _ := by rw [← pow_add,← pow_add]

lemma Lines.overhead (l : Lines t u g i X A ρ Z Y B ε k) (p : t.Aligned q a b) :
    rel (tier q a b) (a*b) *
      (t.mass*t.U / tier q a b + quietFee Y * t.mass*(t.U*t.B) / tier q a b) ≤
      t.allowance Y := by
  have h₁ := p.ap l.ht
  have h₂ := p.bp l.ht
  have hp := p.pos l.ht
  have hu := l.ht.up
  have hB := l.ht.bp
  have hQ := l.ht.qp
  have hm : 0 ≤ t.mass := sum_nonneg (fun _ _ => norm_nonneg _)
  have hh := fee_quiet.one l.r.toll
  have he : ((tier q a b):ℝ)*(↑(a*b):ℝ) = (q.1:ℝ)*q.2 := by
    rw [← Nat.cast_mul,p.product,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right ((rel_ratio (tier q a b)).le (a*b))
    (by positivity)).trans
  rw [← add_div]
  calc
    _ = (t.mass*t.U + quietFee Y*t.mass*(t.U*t.B)) /
        ((tier q a b:ℝ)*(↑(a*b):ℝ)) := by
      unfold invN
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by
      unfold Stage.allowance
      rw [he]
      apply div_le_div₀ (by positivity) _ hQ ((l.ht.pair _ p.mem).scale l.ht).1
      linarith [show 0 ≤ t.mass*(t.U*t.B) by positivity,
        show 0 ≤ quietFee Y*t.mass*t.U by positivity]


theorem Lines.pane_bound (l : Lines t u g i X A ρ Z Y B ε k)
    (p : t.Aligned q a b) (e : v.Access X u.W u.cut Y Y) (d : v.Cusp (tier q a b) D)
    (hu : v.U = t.U) (hv : v.B = t.B) (hh : v.H ≤ t.H)
    (hj : |j| = 1) (hw : Pivot D (tier q a b) N)
    (hc : AtCusp (tier q a b) N (t.head g i q) f) (hs : Seed f) (hZ : ‖z‖ ≤ t.factor) :
    rel (tier q a b) (a*b) *
      |form (tag (tier q a b)) (sloped j f) (z • pane j (v.exitSum (t.field g i q) u.W D))| ≤
    t.allowance Y + rel (tier q a b) (a*b) *
      |form (tag (tier q a b)) (sloped j f) (z • u.waveAt v j (t.field g i q) D)| := by
  have hf := l.woven _ p.mem
  have ha := l.r.approx e d hf hj (hZ.trans (l.ht.factor_lt l.r.large))
  obtain ⟨h₁,h₂,h₃⟩ := l.r.radius_bound e d
  have he := ha.compare (S := tier q a b) (hs.sloped j) (fun g' hg hgn =>
    head_cusp_tag l.ht l.r.large l.hg l.hi (l.hb.trans l.r.slow) hc (p.pos l.ht).ne'
      hw d.level hs hg hgn h₁ h₂ h₃ j)
  have h₀ := quiet_bound l.ht l.r l.hg l.hi l.hb p e d hu hv hh hf hj hw hc hs hZ
  have h₄ := (quiet_support l.r e d hf hj z).1
  have h₅ := (l.r.seed e j (t.field g i q) D).smul z
  rw [smul_add,form_add_right h₄ h₅ (hs.sloped j)] at he
  have bound {x y w a₁ b₁ : ℝ} (h₁ : |x-(y+w)| ≤ a₁) (h₂ : |y| ≤ b₁) :
      |x| ≤ a₁+b₁+|w| := by
    have hh := abs_sub_abs_le_abs_sub x (y+w)
    linarith [abs_add_le y w]
  apply (mul_le_mul_of_nonneg_left (bound (he.trans (l.tiny q p)) h₀)
    ((rel_ratio _).nn _)).trans
  rw [mul_add]
  exact add_le_add (l.overhead p) le_rfl

end Stage

end
end AdjacentPair.Projective

end FileOrbitLines

section FileOrbitDue

/-! Summation of the two contributions using the common divisor ranges. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open Long

def blockSum (t : Stage) (P : Duo → ℕ → ℕ → ℕ → ℕ → ℝ)
    (R : Duo → ℕ → ℕ → ℕ → ℝ) :=
  ∑ q ∈ t.pairs, ∑ a ∈ q.1.divisors, ∑ b ∈ q.2.divisors with b ≤ a,
    ((∑ c ∈ (q.2/b).divisors, ∑ h ∈ (foot q.2 b c).divisors, P q a b c h) +
      ∑ c ∈ (tier q a b).divisors, R q a b c)

def duePrice (Y : ℝ) := 6*Y^4*portionPrice Y

lemma fee_due : Fee duePrice :=
  ((fee_const (show (1:ℝ) ≤ 6 by norm_num)).mul (fee_id.pow 4)).mul fee_portion

variable {t : Stage} {X A ρ Z Y B ε J j : ℝ} {k : ℕ} {u : Rig} {g : Rule} {i : TripleKey}
  {q : Duo} {C : ℝ}

lemma due_count {I : Finset ℕ} {F : ℕ → ℝ} (hi : (I.card:ℝ) ≤ Y)
    (hc : 0 ≤ C) (hf : ∀ d ∈ I, F d ≤ C) :
    ∑ d ∈ I, F d ≤ Y*C := by
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi hc

lemma Lines.due_outer (l : Lines t u g i X A ρ Z Y B ε k) (hq : q ∈ t.pairs)
    (P : ℕ → ℕ → ℝ) (hc : 0 ≤ C) (hp : ∀ a b, t.Aligned q a b → P a b ≤ C) :
    (∑ a ∈ q.1.divisors, ∑ b ∈ q.2.divisors with b ≤ a, P a b) ≤ Y*(Y*C) := by
  obtain ⟨hu,hv⟩ := (l.ht.pair q hq).qmax l.ht
  have h₁ := l.r.divs q.1 (hu.trans (harmonic_size l.r))
  have h₂ := l.r.divs q.2 (hv.trans (harmonic_size l.r))
  have hy := l.r.toll
  refine due_count h₁ (by positivity) (fun a ha => ?_)
  have h₃ : ((q.2.divisors.filter (fun b => b ≤ a)).card:ℝ) ≤ Y :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans h₂
  refine due_count h₃ hc (fun b hb => ?_)
  obtain ⟨hb,hba⟩ := mem_filter.mp hb
  exact hp a b ⟨hq,Nat.dvd_of_mem_divisors ha,Nat.dvd_of_mem_divisors hb,hba⟩

lemma Lines.due_inner (l : Lines t u g i X A ρ Z Y B ε k) (hq : q ∈ t.pairs)
    (R : ℕ → ℕ → ℕ → ℝ) (hc : 0 ≤ C)
    (hr : ∀ a b, t.Aligned q a b → ∀ c, c ∣ tier q a b → R a b c ≤ C) :
    (∑ a ∈ q.1.divisors, ∑ b ∈ q.2.divisors with b ≤ a,
      ∑ c ∈ (tier q a b).divisors, R a b c) ≤ Y^3*C := by
  have hy := l.r.toll
  rw [show Y^3*C = Y*(Y*(Y*C)) by ring]
  refine l.due_outer hq (fun a b => ∑ c ∈ (tier q a b).divisors, R a b c)
    (by positivity) ?_
  intro a b p
  refine due_count (l.r.divs _ (p.tier_bound l.ht l.r)) hc ?_
  exact fun c hc => hr a b p c (Nat.dvd_of_mem_divisors hc)

lemma Lines.repeat_active (l : Lines t u g i X A ρ Z Y B ε k) (hq : q ∈ t.pairs)
    (hc : 0 ≤ C) :
    (∑ a ∈ q.1.divisors, ∑ b ∈ q.2.divisors with b ≤ a,
      ∑ c ∈ (q.2/b).divisors, ∑ _h ∈ (foot q.2 b c).divisors, C) ≤ Y^4*C := by
  have hy := l.r.toll
  have hv := ((l.ht.pair q hq).qmax l.ht).2.trans (harmonic_size l.r)
  have hm (m : ℕ) (hd : m ≤ q.2) : (m.divisors.card:ℝ) ≤ Y :=
    l.r.divs m ((Nat.cast_le.mpr hd).trans hv)
  rw [show Y^4*C = Y*(Y*(Y*(Y*C))) by ring]
  refine l.due_outer hq (fun _ b =>
    ∑ c ∈ (q.2/b).divisors, ∑ _h ∈ (foot q.2 b c).divisors, C) (by positivity) ?_
  intro a b _
  refine due_count (hm _ (Nat.div_le_self q.2 b)) (by positivity) ?_
  intro c _
  exact due_count (hm (foot q.2 b c) ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))
    hc (fun _ _ => le_rfl)

theorem Lines.repeat_bound (l : Lines t u g i X A ρ Z Y B ε k)
    (H : Duo → ℝ) (hH : ∀ q ∈ t.pairs, 0 ≤ H q) :
    t.blockSum (fun q _ _ _ _ => H q) (fun q _ _ _ => H q) ≤ 2*Y^4 * ∑ q ∈ t.pairs, H q := by
  rw [blockSum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  simp only [sum_add_distrib]
  have hr := l.due_inner hq (fun _ _ _ => H q) (hH q hq) (fun _ _ _ _ _ => le_rfl)
  have hy : Y^3 ≤ Y^4 := pow_le_pow_right₀ l.r.toll (by decide)
  exact (add_le_add (l.repeat_active hq (hH q hq))
    (hr.trans (mul_le_mul_of_nonneg_right hy (hH q hq)))).trans_eq (by ring)

theorem Lines.due_sum (l : Lines t u g i X A ρ Z Y B ε k)
    (hj : 1 ≤ J ∧ J ≤ 2*t.U) (hj' : |j| = 1) (o : Bool) :
    t.blockSum (t.activeDue u J j (t.field g i) o) (t.restDue u J j (t.field g i) o) ≤
      duePrice Y * t.Q * (t.N*t.due ρ o) := by
  let C := portionPrice Y*t.N*t.due ρ o
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (zero_le_one.trans (fee_portion.one l.r.toll)) l.ht.np.le) (l.ht.due l.hr o)
  have hQ := l.ht.qp
  have hy := l.r.toll
  have h₁ := harmonic_sum (f := t.activeDue u J j (t.field g i) o) l.ht l.r hC
    (active_due_sum l.ht l.r l.ha l.ha' l.hr l.hw l.hz hj hj' l.woven o)
  have h₂ : (∑ q ∈ t.pairs, ∑ a ∈ q.1.divisors, ∑ b ∈ q.2.divisors with b ≤ a,
      ∑ c ∈ (tier q a b).divisors, t.restDue u J j (t.field g i) o q a b c) ≤
      4*t.Q*(Y^4*C) := by
    calc
      _ ≤ ∑ _q ∈ t.pairs, Y^3*C := by
        refine sum_le_sum fun q hq => l.due_inner hq (t.restDue u J j (t.field g i) o q) hC ?_
        intro a b p c hc
        exact p.rest_due_le l.ht l.r l.ha l.ha' l.hr hc hj hj' (l.woven q hq) o
      _ ≤ 4*t.Q*(Y^4*C) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul l.ht.pair_count
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (by decide)) hC)
          (by positivity) (by positivity)
  simp only [blockSum,sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by unfold duePrice C; ring)


end
end AdjacentPair.Projective.Stage

end FileOrbitDue

section FileOrbitTarget

/-! Split the relative index equally between the two quadratic forms.
At the original level the front component itself replaces the full class
bound, eliminating the second term when all three complementary factors
are one. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical
noncomputable section

variable {t : Stage} {u : Rig} {X Y A B ρ Z ε : ℝ} {k : ℕ} {g : Rule} {i : TripleKey}
  {q : Duo} {a b c h D : ℕ} {W : Node} {f v : Signal} {z : ℂ}

def pay (t : Stage) (g : Rule) (i : TripleKey) (q : Duo) (Y E : ℝ) (a b h : ℕ) :=
  Real.sqrt (t.entryMain g i q Y) * Real.sqrt (t.receipt false a b h E) +
    Real.sqrt (t.entryOther Y) * Real.sqrt (t.receipt true a b h E)

lemma pay_nn (t : Stage) (g : Rule) (i : TripleKey) (q : Duo) (Y E : ℝ) (a b h : ℕ) :
    0 ≤ t.pay g i q Y E a b h := by
  unfold pay
  positivity

lemma head_modes (ht : t.Valid X A ρ Z k) (hg : KernelRule g A B ε k)
    (hi : i ∈ g.triples) (q : Duo) : Modes (q.1*q.2) (t.head g i q) :=
  (head_packet ht hg hi q).modes (head_admissible ht q)

private def frontTarget (t : Stage) (g : Rule) (i : TripleKey) (q : Duo) (a b c h : ℕ) :=
  if Cross a b h then
    gain h * form (tag (level q a b c h)) (t.head g i q) (t.head g i q)
  else
    form (component 1 (q.1*q.2)) (t.head g i q) (t.head g i q)

private lemma Part.target_bound (p : t.Part q a b c h) (ht : t.Valid X A ρ Z k)
    (r : u.Ready X Y) (ha : 1 ≤ A) (ha' : A ≤ Y)
    (hg : KernelRule g A B ε k) (hi : i ∈ g.triples) (hb : B ≤ Y) :
    rel (tier q a b) (a*b) * rel (level q a b c h) h * t.frontTarget g i q a b c h ≤
      t.entryMain g i q Y * Stage.ticket false a b h + t.entryOther Y * Stage.ticket true a b h := by
  by_cases hC : Cross a b h
  · simpa only [frontTarget,Stage.ticket,Bool.false_eq_true,ite_false,ite_true,ite_eq_left hC,
      div_eq_mul_inv,one_mul] using p.entry ht r ha ha' hg hi hb
  · rw [frontTarget,ite_eq_right hC]
    obtain ⟨rfl,rfl,rfl⟩ := not_not.mp (show ¬¬(a = 1 ∧ b = 1 ∧ h = 1) from hC)
    have he : form (component 1 (q.1*q.2)) (t.head g i q) (t.head g i q) ≤
        t.entryMain g i q Y :=
      le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (fee_entry.one r.toll)) t.energy_nn)
    simpa [Stage.ticket,Cross] using he

private lemma pay_sqrt_add {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    Real.sqrt (m+n) ≤ Real.sqrt m + Real.sqrt n := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt hm,Real.sq_sqrt hn]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_refl _)

private lemma pay_sqrt_mul {m l R E : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) :
    Real.sqrt (m*l) * Real.sqrt (R*E) = Real.sqrt m * Real.sqrt (l*R*E) := by
  rw [Real.sqrt_mul hm,mul_assoc l,Real.sqrt_mul hl,mul_assoc]

private lemma Part.pay_of (p : t.Part q a b c h) (ht : t.Valid X A ρ Z k)
    (r : u.Ready X Y) (ha : 1 ≤ A) (ha' : A ≤ Y)
    (hg : KernelRule g A B ε k) (hi : i ∈ g.triples) (hb : B ≤ Y)
    (hz : ‖z‖ ≤ t.factor) {w : ℕ → ℝ} {K : ℝ} (he : 0 ≤ form w f f)
    (hc : |K| ≤ Real.sqrt (t.frontTarget g i q a b c h) * Real.sqrt (form w (z • f) (z • f))) :
    rel (tier q a b) (a*b) * rel (level q a b c h) h * |K| ≤
      t.pay g i q Y (form w f f) a b h := by
  let R := rel (tier q a b) (a*b) * rel (level q a b c h) h
  let E := form w f f
  let P := t.frontTarget g i q a b c h
  let L := t.factor^2 / ((a:ℝ)*b*h)
  have hR : 0 ≤ R := mul_nonneg ((rel_ratio _).nn _) ((rel_ratio _).nn _)
  have h₁ := entryMain_nn ht r hg hi q
  have h₂ := entryOther_nn ht r
  have h₃ : R * (‖z‖^2 * E) ≤ L*E := by
    apply (mul_le_mul p.entry_rel
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) he)
      (mul_nonneg (sq_nonneg _) he) (by positivity)).trans
    exact le_of_eq (by unfold L; rw [one_div,← mul_assoc,inv_mul_eq_div])
  have h₄ : Real.sqrt (R*P) ≤ Real.sqrt (t.entryMain g i q Y * Stage.ticket false a b h) +
      Real.sqrt (t.entryOther Y * Stage.ticket true a b h) :=
    (Real.sqrt_le_sqrt (p.target_bound ht r ha ha' hg hi hb)).trans
      (pay_sqrt_add (mul_nonneg h₁ (ticket_nonneg false a b h))
        (mul_nonneg h₂ (ticket_nonneg true a b h)))
  rw [form_complex] at hc
  calc
    _ ≤ R*(Real.sqrt P * Real.sqrt (‖z‖^2 * E)) := mul_le_mul_of_nonneg_left hc hR
    _ = Real.sqrt (R*P) * Real.sqrt (R*(‖z‖^2 * E)) := by
      rw [Real.sqrt_mul hR,Real.sqrt_mul hR,
        mul_mul_mul_comm (Real.sqrt R) (Real.sqrt P) (Real.sqrt R),
        ← sq (Real.sqrt R),Real.sq_sqrt hR]
    _ ≤ (Real.sqrt (t.entryMain g i q Y * Stage.ticket false a b h) +
      Real.sqrt (t.entryOther Y * Stage.ticket true a b h))*Real.sqrt (L*E) :=
      mul_le_mul h₄ (Real.sqrt_le_sqrt h₃) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [add_mul,pay_sqrt_mul h₁ (ticket_nonneg false a b h),
        pay_sqrt_mul h₂ (ticket_nonneg true a b h)] <;> rfl

theorem Part.pay (p : t.Part q a b c h) (ht : t.Valid X A ρ Z k)
    (r : u.Ready X Y) (ha : 1 ≤ A) (ha' : A ≤ Y)
    (hg : KernelRule g A B ε k) (hi : i ∈ g.triples) (hb : B ≤ Y)
    (hw : Pivot (foot q.2 b c) (tier q a b) W)
    (hc : AtCusp (tier q a b) W (t.head g i q) v)
    (hv : Seed v) (j : ℝ) (hf : Seed f) (hz : ‖z‖ ≤ t.factor) :
    rel (tier q a b) (a*b) * rel (level q a b c h) h *
      |form (component 1 (level q a b c h)) (sloped j v) (z • f)| ≤
        t.pay g i q Y (form (component 1 (level q a b c h)) f f) a b h := by
  have hd : foot q.2 b c ∣ tier q a b := ⟨pillar q.1 a c,by rw [mul_comm,p.factor]⟩
  have hs := p.square ht
  have hu : Seed (t.head g i q) := (head_packet ht hg hi q).seed
  apply p.pay_of ht r ha ha' hg hi hb hz (form_layer_nn hf one_ne_zero _)
  by_cases hC : Cross a b h
  · have hm := (head_modes ht hg hi q).mono
      (show tier q a b ∣ q.1*q.2 from ⟨a*b,p.product.symm⟩)
    have hl := Nat.pos_of_dvd_of_pos p.divides (p.pos ht)
    have he : tier q a b / level q a b c h = h := by
      rw [← p.factor_step,Nat.mul_div_cancel_left _ hl]
    have hh := hc.single_bound hs hw hd hm hv (hf.smul z) p.divides j
    rw [he,ite_eq_left p.step] at hh
    rw [frontTarget,ite_eq_left hC]
    exact hh
  · rw [frontTarget,ite_eq_right hC]
    obtain ⟨rfl,rfl,rfl⟩ := not_not.mp (show ¬¬(a = 1 ∧ b = 1 ∧ h = 1) from hC)
    have hl : level q 1 1 c 1 = tier q 1 1 := by simpa only [mul_one] using p.factor_step
    rw [hl]
    simpa only [tier,Nat.div_one] using hc.top_bound hs.ne_zero hw hd hu hv (hf.smul z) j

theorem Aligned.rest_pay (p : t.Aligned q a b) (ht : t.Valid X A ρ Z k)
    (r : u.Ready X Y) (ha : 1 ≤ A) (ha' : A ≤ Y)
    (hg : KernelRule g A B ε k) (hi : i ∈ g.triples) (hb : B ≤ Y)
    (hd : D ∣ tier q a b) (hw : Pivot D (tier q a b) W)
    (hc : AtCusp (tier q a b) W (t.head g i q) v)
    (hv : Seed v) (j : ℝ) (hf : Seed f) (hz : ‖z‖ ≤ t.factor) :
    rel (tier q a b) (a*b) * |form (tag (tier q a b)) (sloped j v) (z • f)| ≤
      t.pay g i q Y (form (tag (tier q a b)) f f) a b 1 := by
  have p' : t.Part q a b 1 1 := ⟨⟨p,one_dvd _⟩,one_dvd _⟩
  have hs := (p.pos ht).ne'
  have hu : Seed (t.head g i q) := (head_packet ht hg hi q).seed
  have h₁ := hc.all_bound hs hw hd hu hv (hf.smul z) j
  have h₂ : form (component 1 (tier q a b)) (t.head g i q) (t.head g i q) ≤
      t.frontTarget g i q a b 1 1 := by
    by_cases hC : Cross a b 1
    · have hl : level q a b 1 1 = tier q a b := by simpa only [mul_one] using p'.factor_step
      rw [frontTarget,ite_eq_left hC,gain_one,one_mul,hl]
      exact layer_le_form hs hu
    · rw [frontTarget,ite_eq_right hC]
      obtain ⟨rfl,rfl,_⟩ := not_not.mp (show ¬¬(a = 1 ∧ b = 1 ∧ (1:ℕ) = 1) from hC)
      simp [tier]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _))
  simpa only [rel_one,mul_one] using
    p'.pay_of ht r ha ha' hg hi hb hz (form_class_nn hf hs) h₃

end
end AdjacentPair.Projective.Stage

end FileOrbitTarget

section FileOrbitPaneBill

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}
variable {g : Rule} {i : TripleKey} {B ε : ℝ} {z : ℂ} {D : ℕ} {N : Node} {v : Rack} {f : Signal}

def payRun (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (Y J j : ℝ)
    (q : Duo) (a b c h : ℕ) :=
  Real.sqrt (t.entryMain g i q Y) * Real.sqrt (t.activeDue u J j (t.field g i) false q a b c h) +
    Real.sqrt (t.entryOther Y) * Real.sqrt (t.activeDue u J j (t.field g i) true q a b c h)

def payRest (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (Y J j : ℝ)
    (q : Duo) (a b c : ℕ) :=
  Real.sqrt (t.entryMain g i q Y) * Real.sqrt (t.restDue u J j (t.field g i) false q a b c) +
    Real.sqrt (t.entryOther Y) * Real.sqrt (t.restDue u J j (t.field g i) true q a b c)

def runBill (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (Y J j : ℝ)
    (q : Duo) (a b c : ℕ) := t.allowance Y +
  ∑ h ∈ (foot q.2 b c).divisors, t.payRun u g i Y J j q a b c h

def restBill (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (Y J j : ℝ)
    (q : Duo) (a b c : ℕ) := t.allowance Y + t.payRest u g i Y J j q a b c

lemma Part.level_eq (p : t.Part q a b c h) (ht : t.Valid X A ρ Z k) :
    tier q a b/h = level q a b c h := by
  rw [← p.factor_step,Nat.mul_div_cancel _ (p.hp ht)]

lemma Lines.run_wave (l : Lines t u g i X A ρ Z Y B ε k) (p : t.Slice q a b c)
    (hj : 1 ≤ J ∧ J ≤ 2*t.U) (hw : Pivot (foot q.2 b c) (tier q a b) N)
    (hc : AtCusp (tier q a b) N (t.head g i q) f) (hs : Seed f) (hZ : ‖z‖ ≤ t.factor) (j : ℝ) :
    rel (tier q a b) (a*b) * |form (tag (tier q a b)) (sloped j f)
      (z • t.work u q a b c J j (t.field g i))| ≤
      ∑ h ∈ (foot q.2 b c).divisors, t.payRun u g i Y J j q a b c h := by
  have e := p.access l.ht l.r l.hz hj
  have hf : Seed (t.work u q a b c J j (t.field g i)) :=
    l.r.seed e _ _ _
  have hm := (head_modes l.ht l.hg l.hi q).mono
    (show tier q a b ∣ q.1*q.2 from ⟨a*b,p.product.symm⟩)
  have hd := (p.cusp l.ht J u.W).level
  rw [hc.restrict_form (p.square l.ht) hw hd hm hs (hf.smul z) j]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ((rel_ratio _).nn _)).trans
  rw [mul_sum]
  refine sum_le_sum fun h hh => ?_
  have ph : t.Part q a b c h := ⟨p,Nat.dvd_of_mem_divisors hh⟩
  rw [ph.level_eq l.ht,abs_mul,abs_of_nonneg ((rel_ratio _).nn _),← mul_assoc]
  exact ph.pay l.ht l.r l.ha l.ha' l.hg l.hi l.hb hw hc hs j hf hZ

lemma Lines.run_pane (l : Lines t u g i X A ρ Z Y B ε k) (p : t.Slice q a b c)
    (hj : 1 ≤ J ∧ J ≤ 2*t.U) (hw : Pivot (foot q.2 b c) (tier q a b) N)
    (hc : AtCusp (tier q a b) N (t.head g i q) f) (hs : Seed f) (hZ : ‖z‖ ≤ t.factor)
    (hj' : |j| = 1) :
    rel (tier q a b) (a*b) * |form (tag (tier q a b)) (sloped j f)
      (z • pane j ((t.run q.1 b c J u.W).exitSum (t.field g i q) u.W (foot q.2 b c)))| ≤
      t.runBill u g i Y J j q a b c :=
  (l.pane_bound p.toAligned (p.access l.ht l.r l.hz hj) (p.cusp l.ht J u.W)
    rfl rfl le_rfl hj' hw hc hs hZ).trans
      (add_le_add le_rfl (l.run_wave p hj hw hc hs hZ j))

lemma Lines.rest_pane (l : Lines t u g i X A ρ Z Y B ε k) (p : t.Aligned q a b)
    (hd : c ∣ tier q a b) (hj : 1 ≤ J ∧ J ≤ 2*t.U)
    (hw : Pivot (tier q a b/c) (tier q a b) N)
    (hc : AtCusp (tier q a b) N (t.head g i q) f) (hs : Seed f) (hZ : ‖z‖ ≤ t.factor)
    (hj' : |j| = 1) :
    rel (tier q a b) (a*b) * |form (tag (tier q a b)) (sloped j f)
      (z • pane j ((t.rest c (tier q a b/c) J).exitSum (t.field g i q) u.W (tier q a b/c)))| ≤
      t.restBill u g i Y J j q a b c := by
  have e := p.idle_access l.ht l.r hd hj
  have hd' := p.idle_cusp l.ht hd J
  have hH : (t.rest c (tier q a b/c) J).H ≤ t.H := by change 1 ≤ t.H;linarith [l.ht.height]
  apply (l.pane_bound p e hd' rfl rfl hH hj' hw hc hs hZ).trans
  exact add_le_add le_rfl (p.rest_pay l.ht l.r l.ha l.ha' l.hg l.hi l.hb hd'.level
    hw hc hs j (l.r.seed e j (t.field g i q) (tier q a b/c)) hZ)


def runInput (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (J : ℝ)
    (q : Duo) (b c : ℕ) :=
  (t.run q.1 b c J u.W).entrySum (t.field g i q) u.W (foot q.2 b c)

def restInput (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (J : ℝ)
    (q : Duo) (a b c : ℕ) :=
  (t.rest c (tier q a b/c) J).entrySum (t.field g i q) u.W (tier q a b/c)

lemma Lines.run_input (l : Lines t u g i X A ρ Z Y B ε k) (p : t.Slice q a b c)
    (hj : 1 ≤ J ∧ J ≤ 2*t.U) (hZ : ‖z‖ ≤ t.factor) :
    rel (tier q a b) (a*b) * |form (component 1 (tier q a b)) (t.head g i q)
      (z • t.runInput u g i J q b c)| ≤
      t.runBill u g i Y J 1 q a b c + t.runBill u g i Y J (-1) q a b c := by
  have e := p.access l.ht l.r l.hz hj
  obtain ⟨N,f,hw,hs,hc,he⟩ := (p.cusp l.ht J u.W).at_panes (p.square l.ht)
    (l.seed q) e.good (l.woven _ p.mem).compact z
  rw [runInput,he]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) ((rel_ratio _).nn _)).trans
  rw [mul_add]
  exact add_le_add (l.run_pane p hj hw hc hs hZ (by norm_num : |(1:ℝ)| = 1))
    (l.run_pane p hj hw hc hs hZ (by norm_num : |(-1:ℝ)| = 1))

lemma Lines.rest_input (l : Lines t u g i X A ρ Z Y B ε k) (p : t.Aligned q a b) (hd : c ∣ tier q a b)
    (hj : 1 ≤ J ∧ J ≤ 2*t.U) (hZ : ‖z‖ ≤ t.factor) :
    rel (tier q a b) (a*b) * |form (component 1 (tier q a b)) (t.head g i q)
      (z • t.restInput u g i J q a b c)| ≤
      t.restBill u g i Y J 1 q a b c + t.restBill u g i Y J (-1) q a b c := by
  have e := p.idle_access l.ht l.r hd hj
  obtain ⟨N,f,hw,hs,hc,he⟩ := (p.idle_cusp l.ht hd J).at_panes (p.square l.ht)
    (l.seed q) e.good (l.woven _ p.mem).compact z
  rw [restInput,he]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) ((rel_ratio _).nn _)).trans
  rw [mul_add]
  exact add_le_add (l.rest_pane p hd hj hw hc hs hZ (by norm_num : |(1:ℝ)| = 1))
    (l.rest_pane p hd hj hw hc hs hZ (by norm_num : |(-1:ℝ)| = 1))

end Stage

end
end AdjacentPair.Projective

end FileOrbitPaneBill

section FileOrbitBlockCS

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}
variable {g : Rule} {i : TripleKey} {B ε : ℝ} {z : ℂ} {D : ℕ} {N : Node} {v : Rack} {f : Signal}

structure CauchySum (m x y : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  le : m ≤ Real.sqrt x * Real.sqrt y

lemma CauchySum.pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    CauchySum (Real.sqrt x * Real.sqrt y) x y := ⟨hx,hy,le_rfl⟩

lemma CauchySum.add {m x y n a b : ℝ} (s : CauchySum m x y) (t : CauchySum n a b) :
    CauchySum (m+n) (x+a) (y+b) := by
  have hx := add_nonneg s.left t.left
  have hy := add_nonneg s.right t.right
  refine ⟨hx,hy,(add_le_add s.le t.le).trans ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
  have h₁ := Real.sq_sqrt s.left
  have h₂ := Real.sq_sqrt s.right
  have h₃ := Real.sq_sqrt t.left
  have h₄ := Real.sq_sqrt t.right
  calc
    _ ≤ (Real.sqrt x*Real.sqrt y + Real.sqrt a*Real.sqrt b)^2 +
          (Real.sqrt x*Real.sqrt b - Real.sqrt a*Real.sqrt y)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = ((Real.sqrt x)^2+(Real.sqrt a)^2)*((Real.sqrt y)^2+(Real.sqrt b)^2) := by ring
    _ = _ := by rw [h₁,h₂,h₃,h₄]

lemma cauchy_sum {α : Type*} {T : Finset α} {m x y : α → ℝ}
    (h : ∀ i ∈ T, CauchySum (m i) (x i) (y i)) :
    CauchySum (∑ i ∈ T, m i) (∑ i ∈ T, x i) (∑ i ∈ T, y i) := by
  induction T using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨le_rfl,le_rfl,by simp⟩
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add
      (ih fun j hj => h _ (mem_insert_of_mem hj))

abbrev OnRun := Duo → ℕ → ℕ → ℕ → ℕ → ℝ
abbrev OnRest := Duo → ℕ → ℕ → ℕ → ℝ

lemma cauchy_block {P P₁ P₂ : OnRun} {R R₁ R₂ : OnRest}
    (hp : ∀ q a b c h, t.Part q a b c h → CauchySum (P q a b c h)
      (P₁ q a b c h) (P₂ q a b c h))
    (hr : ∀ q a b c, t.Aligned q a b → c ∣ tier q a b → CauchySum (R q a b c)
      (R₁ q a b c) (R₂ q a b c)) :
    CauchySum (t.blockSum P R) (t.blockSum P₁ R₁) (t.blockSum P₂ R₂) := by
  unfold blockSum
  apply cauchy_sum
  intro q hq
  apply cauchy_sum
  intro a ha
  apply cauchy_sum
  intro b hb
  obtain ⟨hb',hab⟩ := mem_filter.mp hb
  have p : t.Aligned q a b :=
    ⟨hq,Nat.dvd_of_mem_divisors ha,Nat.dvd_of_mem_divisors hb',hab⟩
  apply CauchySum.add
  · exact cauchy_sum fun _ hc => cauchy_sum fun _ hh =>
      hp _ _ _ _ _ ⟨⟨p,Nat.dvd_of_mem_divisors hc⟩,Nat.dvd_of_mem_divisors hh⟩
  exact cauchy_sum fun _ hc => hr _ _ _ _ p (Nat.dvd_of_mem_divisors hc)

lemma blockSum_add (t : Stage) (P P' : OnRun) (R R' : OnRest) :
    t.blockSum (fun q a b c h => P q a b c h + P' q a b c h)
      (fun q a b c => R q a b c + R' q a b c) =
      t.blockSum P R + t.blockSum P' R' := by
  unfold blockSum
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun q hq => sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  simp only [sum_add_distrib]
  ring

lemma CauchySum.cost {m x y X Y : ℝ} (s : CauchySum m x y) (hx : x ≤ X) (hy : y ≤ Y) :
    m ≤ Real.sqrt (X*Y) := by
  rw [Real.sqrt_mul (s.left.trans hx)]
  exact s.le.trans (mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Stage

end
end AdjacentPair.Projective

end FileOrbitBlockCS

section FileOrbitBlockPrice

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}
variable {g : Rule} {i : TripleKey} {B ε : ℝ} {z : ℂ} {D : ℕ} {N : Node} {v : Rack} {f : Signal}

def frontCharge (t : Stage) (g : Rule) (i : TripleKey) (Y : ℝ) (o : Bool) (q : Duo) :=
  if o then t.entryOther Y else t.entryMain g i q Y

def frontBase (t : Stage) (o : Bool) :=
  if o then t.mass^2 * Real.sqrt t.Y/t.Q else t.energy*(1+t.Y/t.Q^2)

def frontPrice (Y : ℝ) := 16*Y^4*entryFee Y
def pairPrice (Y : ℝ) := frontPrice Y * duePrice Y

lemma fee_frontPrice : Fee frontPrice :=
  ((fee_const (show (1:ℝ) ≤ 16 by norm_num)).mul (fee_id.pow 4)).mul fee_entry
lemma fee_pairPrice : Fee pairPrice := fee_frontPrice.mul fee_due

def pairedRun (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (Y J j : ℝ)
    (o : Bool) (q : Duo) (a b c h : ℕ) :=
  Real.sqrt (t.frontCharge g i Y o q) *
    Real.sqrt (t.activeDue u J j (t.field g i) o q a b c h)
def pairedRest (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (Y J j : ℝ)
    (o : Bool) (q : Duo) (a b c : ℕ) :=
  Real.sqrt (t.frontCharge g i Y o q) *
    Real.sqrt (t.restDue u J j (t.field g i) o q a b c)

def paired (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (Y J j : ℝ) (o : Bool) :=
  t.blockSum (t.pairedRun u g i Y J j o) (t.pairedRest u g i Y J j o)

lemma Lines.front_nn (l : Lines t u g i X A ρ Z Y B ε k) (o : Bool) (q : Duo) :
    0 ≤ t.frontCharge g i Y o q := by
  cases o
  · exact entryMain_nn l.ht l.r l.hg l.hi _
  exact entryOther_nn l.ht l.r

lemma Valid.frontBase_nn (ht : t.Valid X A ρ Z k) (o : Bool) : 0 ≤ t.frontBase o := by
  have h₁ := ht.qp
  have h₂ := ht.yp
  have he := t.energy_nn
  unfold frontBase
  split <;> positivity

lemma Lines.front_sum (l : Lines t u g i X A ρ Z Y B ε k) (o : Bool) :
    (∑ q ∈ t.pairs, t.frontCharge g i Y o q) ≤ 8*entryFee Y*t.Q*t.frontBase o := by
  cases o
  · exact entry_sum l.ht l.r l.ha l.ha' l.hg l.hi l.hb
  change (∑ _q ∈ t.pairs, t.entryOther Y) ≤ _
  rw [sum_const,nsmul_eq_mul]
  have h₁ := l.ht.qp
  have h₂ := fee_entry.one l.r.toll
  have h₃ := l.ht.frontBase_nn true
  apply (mul_le_mul_of_nonneg_right l.ht.pair_count (entryOther_nn l.ht l.r)).trans
  change 4*t.Q*(entryFee Y*t.frontBase true) ≤ _
  rw [show 4*t.Q*(entryFee Y*t.frontBase true) =
      4*entryFee Y*t.Q*t.frontBase true by ring]
  gcongr
  norm_num

lemma Lines.repeated (l : Lines t u g i X A ρ Z Y B ε k) (o : Bool) :
    t.blockSum (fun q _ _ _ _ => t.frontCharge g i Y o q)
      (fun q _ _ _ => t.frontCharge g i Y o q) ≤ frontPrice Y * t.Q * t.frontBase o := by
  apply (l.repeat_bound _ (fun q _ => l.front_nn o q)).trans
  exact (mul_le_mul_of_nonneg_left (l.front_sum o) (by positivity : 0 ≤ 2*Y^4)).trans_eq
    (by unfold frontPrice;ring)

lemma Lines.paired_cs (l : Lines t u g i X A ρ Z Y B ε k) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (o : Bool) (j : ℝ) :
    CauchySum (t.paired u g i Y J j o)
      (t.blockSum (fun q _ _ _ _ => t.frontCharge g i Y o q)
        (fun q _ _ _ => t.frontCharge g i Y o q))
      (t.blockSum (t.activeDue u J j (t.field g i) o) (t.restDue u J j (t.field g i) o)) := by
  apply cauchy_block
  · intro q a b c h p
    exact CauchySum.pair (l.front_nn o q) (p.active_nn l.ht l.r l.hz hj j (t.field g i) o)
  intro q a b c p hc
  exact CauchySum.pair (l.front_nn o q) (p.rest_nn l.ht l.r hc hj j (t.field g i) o)

lemma Lines.paired_bound (l : Lines t u g i X A ρ Z Y B ε k) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (hj' : |j| = 1)
    (o : Bool) : t.paired u g i Y J j o ≤
      pairPrice Y * t.Q * Real.sqrt t.N * Real.sqrt (t.frontBase o * t.due ρ o) := by
  have h₀ := fee_pairPrice.one l.r.toll
  have h₁ := l.ht.qp
  have h₂ := l.ht.np
  have h₃ := l.ht.frontBase_nn o
  have h₄ := l.ht.due l.hr o
  apply ((l.paired_cs hj o j).cost (l.repeated o) (l.due_sum hj hj' o)).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt h₂.le,Real.sq_sqrt (mul_nonneg h₃ h₄)]
  calc
    _ = pairPrice Y * t.Q^2 * t.N * (t.frontBase o * t.due ρ o) := by unfold pairPrice;ring
    _ ≤ _ := by
      have : pairPrice Y ≤ pairPrice Y^2 := by nlinarith
      gcongr

end Stage

end
end AdjacentPair.Projective

end FileOrbitBlockPrice
