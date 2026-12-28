import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy

section FileOrbitBillingScale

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

lemma Ready_high {x : ℝ} (r : u.Ready X Y) (h : x ≤ 4*X^2) : x ≤ X^100 := by
  have hx := r.large_one
  calc
    _ ≤ 4*X^2 := h
    _ ≤ X*X^2 := mul_le_mul_of_nonneg_right (by linarith [r.large]) (sq_nonneg _)
    _ = X^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by decide)

lemma Aligned.tier_bound (p : t.Aligned q a b) (ht : t.Valid X A ρ Z k) (r : u.Ready X Y) :
    (tier q a b:ℝ) ≤ X^100 := Ready_high r (p.ceiling ht)

lemma Slice.foot_bound (p : t.Slice q a b c) (ht : t.Valid X A ρ Z k) :
    (foot q.2 b c:ℝ) ≤ 4*X^2 := by
  have he : foot q.2 b c ∣ tier q a b := ⟨pillar q.1 a c,by rw [mul_comm,p.factor]⟩
  exact (Nat.cast_le.mpr (Nat.le_of_dvd (p.pos ht) he)).trans (p.ceiling ht)

lemma Slice.access (p : t.Slice q a b c) (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (hz : u.W ≤ Z) (hj : 1 ≤ J ∧ J ≤ 2*t.U) :
    (t.run q.1 b c J u.W).Access X u.W u.cut Y Y :=
  r.access (p.good ht (by linarith [r.large]) r.early (r.W.trans r.slow) hz hj)
    (p.cusp ht _ _) (p.foot_bound ht)

lemma Aligned.idle_access (p : t.Aligned q a b) (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (hc : c ∣ tier q a b) (hj : 1 ≤ J ∧ J ≤ 2*t.U) :
    (t.rest c (tier q a b/c) J).Access X u.W u.cut Y Y :=
  r.access (ht.idle_good (by linarith [r.large]) r.early (r.W.trans r.slow)
    (Nat.pos_of_dvd_of_pos hc (p.pos ht)) hj) (p.idle_cusp ht hc _)
      ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (p.ceiling ht))

lemma Part.active_nn (p : t.Part q a b c h) (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (hz : u.W ≤ Z) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (j : ℝ) (F : Duo → Spread) (o : Bool) :
    0 ≤ t.activeDue u J j F o q a b c h :=
  receipt_nn (form_layer_nn (r.seed (p.access ht r hz hj) j (F q) _) one_ne_zero _)

lemma Aligned.rest_nn (p : t.Aligned q a b) (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (hc : c ∣ tier q a b) (hj : 1 ≤ J ∧ J ≤ 2*t.U) (j : ℝ) (F : Duo → Spread) (o : Bool) :
    0 ≤ t.restDue u J j F o q a b c :=
  receipt_nn (form_class_nn (r.seed (p.idle_access ht r hc hj) j (F q) _) (p.pos ht).ne')

def portionPrice (Y : ℝ) := Rig.rackPrice Y * (12*Y)

lemma fee_portion : Fee portionPrice :=
  Rig.fee_rack.mul ((fee_const (show (1:ℝ) ≤ 12 by norm_num)).mul fee_id)

lemma Aligned.rest_due_le (p : t.Aligned q a b) (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (ha : 1 ≤ A) (ha' : A ≤ Y) (hr : 1 ≤ ρ)
    (hc : c ∣ tier q a b) (hj : 1 ≤ J ∧ J ≤ 2*t.U)
    (hj' : |j| = 1) (hf : Woven u.k (u.R+1) (F q)) (o : Bool) :
    t.restDue u J j F o q a b c ≤ portionPrice Y * t.N * t.due ρ o := by
  let D := tier q a b/c
  let v := t.rest c D J
  have hg := p.idle_access ht r hc hj
  have hz := p.idle_cusp ht hc J
  have hd : 0 < D ∧ (D:ℝ) ≤ X^100 :=
    ⟨hz.positive,(Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (p.tier_bound ht r)⟩
  have h := r.single hg (p.pos ht).ne' hd (r.fabric hg.good hz hj' hf)
  have hp : 0 ≤ Rig.rackPrice Y := (zero_le_one.trans (Rig.fee_rack.one r.toll))
  have hN := ht.np
  have hH := ht.hp
  have he := ht.factor_sq
  apply (receipt_mono h).trans
  calc
    _ = Rig.rackPrice Y * t.N * (ticket o a b 1 * t.restingCharge q a b c J) := by
      unfold receipt restingCharge
      change ticket o a b 1 * (t.factor^2 / ((a:ℝ)*b*((1:ℕ):ℝ))) *
        (Rig.rackPrice Y * (t.U^2*1*v.discount) * (1+v.K/tier q a b)) =
        Rig.rackPrice Y*t.N*(ticket o a b 1*
          (1/t.H*(v.discount/((a:ℝ)*b))*(1+v.K/tier q a b)))
      rw [← he,Nat.cast_one]
      field_simp
      <;> ring
    _ ≤ Rig.rackPrice Y * t.N * (12*A*t.due ρ o) :=
      mul_le_mul_of_nonneg_left (p.rest_ticket ht ha hr hc hj.1 o) (by positivity)
    _ = Rig.rackPrice Y * (12*A) * t.N * t.due ρ o := by ring
    _ ≤ _ := by unfold portionPrice;have := ht.due hr o;gcongr

end Stage

end
end AdjacentPair.Projective

end FileOrbitBillingScale

section FileOrbitHarmonic

/-! Exact interchange of the divisor sums and the average over the second coordinate. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical Topology
noncomputable section

open Long

variable {t : Stage} {X A ρ Z Y C : ℝ} {k : ℕ} {u : Rig} {q : Duo}
  {a b c h : ℕ} {f : Duo → ℕ → ℕ → ℕ → ℕ → ℝ}

def harmonicBox (X : ℝ) := Icc 1 ⌊X^100⌋₊
def harmonicFirst (t : Stage) := Icc 1 ⌊2*t.V/t.E₁⌋₊

lemma harmonic_extend {I J : Finset ℕ} (h : I ⊆ J) (F : ℕ → ℝ) :
    (∑ i ∈ I, F i) = ∑ i ∈ J, if i ∈ I then F i else 0 := by
  have hi : J.filter (fun i => i ∈ I) = I := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
  rw [← sum_filter,hi]

lemma harmonic_first (ht : t.Valid X A ρ Z k) (hq : q ∈ t.pairs) :
    q.1 ∈ t.harmonicFirst := by
  have hp := ht.pair q hq
  exact mem_Icc.mpr ⟨hp.left_pos ht.vp,Nat.le_floor ((le_div_iff₀ ht.left_pos).mpr hp.left.2)⟩

lemma harmonic_size (r : u.Ready X Y) : 2*X ≤ X^100 :=
  Ready_high r (by nlinarith [r.large_one])

lemma harmonic_subset (ht : t.Valid X A ρ Z k) (r : u.Ready X Y) (hq : q ∈ t.pairs)
    {m : ℕ} (hm : m ≤ q.2) : m.divisors ⊆ harmonicBox X := by
  intro n hn
  have hmn := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hn).2)
    (Nat.dvd_of_mem_divisors hn)
  have hq₂ := ((ht.pair q hq).qmax ht).2
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn,
    Nat.le_floor ((Nat.cast_le.mpr (hmn.trans hm)).trans (hq₂.trans (harmonic_size r)))⟩

lemma harmonic_iff (ht : t.Valid X A ρ Z k) (hq : q ∈ t.pairs)
    (ha : a ∈ q.1.divisors) :
    t.Part q a b c h ↔ b ∈ q.2.divisors.filter (fun b => b ≤ a) ∧
      c ∈ (q.2/b).divisors ∧ h ∈ (foot q.2 b c).divisors := by
  constructor
  · intro p
    exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨p.right,((ht.pair q hq).right_pos ht.vp).ne'⟩,p.order⟩,
      Nat.mem_divisors.mpr ⟨p.common,(p.rp ht).ne'⟩,
      Nat.mem_divisors.mpr ⟨p.step,(p.dp ht).ne'⟩⟩
  rintro ⟨hb,hc,hh⟩
  obtain ⟨hb,hba⟩ := mem_filter.mp hb
  exact ⟨⟨⟨hq,Nat.dvd_of_mem_divisors ha,Nat.dvd_of_mem_divisors hb,hba⟩,
    Nat.dvd_of_mem_divisors hc⟩,Nat.dvd_of_mem_divisors hh⟩

lemma harmonic_expand (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (hq : q ∈ t.pairs) (ha : a ∈ q.1.divisors)
    (f : Duo → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ b ∈ q.2.divisors with b ≤ a, ∑ c ∈ (q.2/b).divisors,
      ∑ h ∈ (foot q.2 b c).divisors, f q a b c h) =
      ∑ b ∈ harmonicBox X, ∑ c ∈ harmonicBox X, ∑ h ∈ harmonicBox X,
        if t.Part q a b c h then f q a b c h else 0 := by
  have h₁ : q.2.divisors.filter (fun b => b ≤ a) ⊆ harmonicBox X :=
    (filter_subset _ _).trans (harmonic_subset ht r hq le_rfl)
  rw [harmonic_extend h₁]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ q.2.divisors.filter (fun b => b ≤ a)
  · have h₂ := harmonic_subset ht r hq (Nat.div_le_self q.2 b)
    rw [if_pos hb,harmonic_extend h₂]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ (q.2/b).divisors
    · have h₃ := harmonic_subset ht r hq (show foot q.2 b c ≤ q.2 from
        (Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
      rw [if_pos hc,harmonic_extend h₃]
      refine sum_congr rfl fun h _ => ?_
      simp only [harmonic_iff ht hq ha,hb,hc,true_and]
    · rw [if_neg hc]
      exact (sum_eq_zero fun h _ => if_neg fun p =>
        hc ((harmonic_iff ht hq ha).mp p).2.1).symm
  · rw [if_neg hb]
    exact (sum_eq_zero fun c _ => sum_eq_zero fun h _ => if_neg fun p =>
      hb ((harmonic_iff ht hq ha).mp p).1).symm

lemma harmonic_rows (ht : t.Valid X A ρ Z k) (r : u.Ready X Y) (hq : q ∈ t.pairs)
    (f : Duo → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ q.1.divisors, ∑ b ∈ q.2.divisors with b ≤ a, ∑ c ∈ (q.2/b).divisors,
      ∑ h ∈ (foot q.2 b c).divisors, f q a b c h) =
    ∑ x ∈ t.harmonicFirst, ∑ a ∈ x.divisors, ∑ b ∈ harmonicBox X,
      ∑ c ∈ harmonicBox X, ∑ h ∈ harmonicBox X,
        if q.1 = x ∧ t.Part q a b c h then f q a b c h else 0 := by
  rw [sum_eq_single_of_mem q.1 (harmonic_first ht hq)]
  · simp only [true_and,eq_self_iff_true]
    exact sum_congr rfl fun _ ha => harmonic_expand ht r hq ha f
  · intro x _ hx
    simp [Ne.symm hx]

lemma harmonic_intervals (ht : t.Valid X A ρ Z k) (r : u.Ready X Y) (hC : 0 ≤ C) :
    (∑ b ∈ harmonicBox X, ∑ c ∈ harmonicBox X, ∑ h ∈ harmonicBox X,
      C*t.interval b c h) ≤ C*(t.V/t.E₂)*Y^3 := by
  have hx := r.large_one
  have hv := ht.vp
  have he := ht.right_pos
  let H := ∑ n ∈ harmonicBox X, (n:ℝ)⁻¹
  have h₀ : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have h₁ : H ≤ Y := harmonic_cap (by positivity : 0 ≤ X^100) r.log
  calc
    _ = ∑ b ∈ harmonicBox X, ∑ c ∈ harmonicBox X, ∑ h ∈ harmonicBox X,
        C*(t.V/t.E₂)*(b:ℝ)⁻¹*(c:ℝ)⁻¹*(h:ℝ)⁻¹ := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun h _ => ?_
      simp only [interval,div_eq_mul_inv,mul_inv_rev]
      ring
    _ = C*(t.V/t.E₂)*H^3 := by
      simp only [← mul_sum,← sum_mul]
      unfold H
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 3) (by positivity)

lemma harmonic_swap (ht : t.Valid X A ρ Z k) (r : u.Ready X Y) (hC : 0 ≤ C)
    (he : ∀ x a b c h : ℕ, (∑ q ∈ t.pairs with q.1 = x ∧ t.Part q a b c h, f q a b c h)
      ≤ C*t.interval b c h) (x a : ℕ) :
    (∑ q ∈ t.pairs, ∑ b ∈ harmonicBox X, ∑ c ∈ harmonicBox X, ∑ h ∈ harmonicBox X,
        if q.1 = x ∧ t.Part q a b c h then f q a b c h else 0) ≤
      C*(t.V/t.E₂)*Y^3 := by
  refine le_trans ?_ (harmonic_intervals ht r hC)
  rw [sum_comm (s := t.pairs)]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm (s := t.pairs)]
  refine sum_le_sum fun c _ => ?_
  rw [sum_comm (s := t.pairs)]
  refine sum_le_sum fun h _ => ?_
  rw [← sum_filter]
  exact he x a b c h

lemma harmonic_first_divisors (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    {x : ℕ} (hx : x ∈ t.harmonicFirst) : (x.divisors.card:ℝ) ≤ Y := by
  have hv := ht.vp
  have hl := ht.left_pos
  apply r.divs
  have hx' : (x:ℝ) ≤ 2*t.V/t.E₁ :=
    (Nat.cast_le.mpr (mem_Icc.mp hx).2).trans (Nat.floor_le (by positivity))
  exact hx'.trans ((div_le_self (by positivity) ht.ve.1).trans
    ((mul_le_mul_of_nonneg_left ht.V.2 zero_le_two).trans (harmonic_size r)))

lemma harmonic_count (ht : t.Valid X A ρ Z k) :
    (t.harmonicFirst.card:ℝ) ≤ 2*t.V/t.E₁ := by
  have hv := ht.vp
  have hl := ht.left_pos
  rw [harmonicFirst,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

theorem harmonic_sum (ht : t.Valid X A ρ Z k) (r : u.Ready X Y) (hC : 0 ≤ C)
    (he : ∀ x a b c h : ℕ, (∑ q ∈ t.pairs with q.1 = x ∧ t.Part q a b c h, f q a b c h)
      ≤ C*t.interval b c h) :
    (∑ q ∈ t.pairs, ∑ a ∈ q.1.divisors, ∑ b ∈ q.2.divisors with b ≤ a,
      ∑ c ∈ (q.2/b).divisors, ∑ h ∈ (foot q.2 b c).divisors, f q a b c h)
      ≤ 2*Y^4*t.Q*C := by
  have hv := ht.vp
  have hl := ht.left_pos
  have hr := ht.right_pos
  have hy := r.toll
  rw [sum_congr rfl (fun q hq => harmonic_rows ht r hq f),sum_comm (s := t.pairs)]
  calc
    _ ≤ ∑ _x ∈ t.harmonicFirst, Y*(C*(t.V/t.E₂)*Y^3) := by
      refine sum_le_sum fun x hx => ?_
      rw [sum_comm (s := t.pairs)]
      refine (sum_le_sum (fun a (_ : a ∈ x.divisors) => harmonic_swap ht r hC he x a)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (harmonic_first_divisors ht r hx) (by positivity)
    _ ≤ (2*t.V/t.E₁) * (Y*(C*(t.V/t.E₂)*Y^3)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (harmonic_count ht) (by positivity)
    _ = 2*Y^4*t.Q*C := by
      rw [Q,E,Nat.cast_mul]
      field_simp <;> ring


end
end AdjacentPair.Projective.Stage

end FileOrbitHarmonic

section FileOrbitFiber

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

def stack (t : Stage) (x a b c h : ℕ) :=
  t.pairs.filter fun q => q.1 = x ∧ t.Part q a b c h

def modulusFiber (t : Stage) (x a b c h : ℕ) :=
  (t.stack x a b c h).image fun q => foot q.2 b c/h

def point (x b c h s : ℕ) : Duo := (x,s*(b*c*h))

variable {x s : ℕ}

lemma stack_part (hq : q ∈ t.stack x a b c h) :
    q.1 = x ∧ t.Part q a b c h := (mem_filter.mp hq).2

lemma recover_point (hq : q ∈ t.stack x a b c h) :
    point x b c h (foot q.2 b c/h) = q :=
  Prod.ext (stack_part hq).1.symm (stack_part hq).2.recover

lemma point_part (hs : s ∈ t.modulusFiber x a b c h) :
    t.Part (point x b c h s) a b c h ∧ foot (point x b c h s).2 b c/h = s := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
  rw [recover_point hq]
  exact ⟨(stack_part hq).2,rfl⟩

lemma stack_sum (t : Stage) (x a b c h : ℕ) (f : Duo → ℝ) :
    ∑ q ∈ t.stack x a b c h, f q = ∑ s ∈ t.modulusFiber x a b c h, f (point x b c h s) := by
  unfold modulusFiber
  rw [sum_image]
  · exact sum_congr rfl fun q hq => by rw [recover_point hq]
  intro q hq q' hq' he
  exact (recover_point hq).symm.trans ((congrArg (point x b c h) he).trans (recover_point hq'))

lemma fiber_range (ht : t.Valid X A ρ Z k) (hs : s ∈ t.modulusFiber x a b c h) :
    t.interval b c h ≤ s ∧ (s:ℝ) ≤ 2*t.interval b c h ∧ (pillar x a c).Coprime s := by
  obtain ⟨p,he⟩ := point_part hs
  have hi := p.range ht
  have hu := (p.unit ht).of_dvd_right (Nat.div_dvd_of_dvd p.step)
  rw [he] at hi hu
  exact ⟨hi.1,hi.2,hu⟩

lemma fiber_sum_eq (t : Stage) (u : Rig) (J j : ℝ) (F : Duo → Spread) (o : Bool) (x a b c h : ℕ) :
    ∑ q ∈ t.stack x a b c h, t.activeDue u J j F o q a b c h =
    t.receipt o a b h
      (∑ s ∈ t.modulusFiber x a b c h, form (component 1 (pillar x a c*s))
        (t.work u (point x b c h s) a b c J j F)
        (t.work u (point x b c h s) a b c J j F)) := by
  rw [stack_sum,receipt,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [activeDue,receipt,level,(point_part hs).2]
  rfl

theorem fiber_form (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (hz : u.W ≤ Z) (hj : 1 ≤ J ∧ J ≤ 2*t.U)
    (hj' : |j| = 1) (hf : ∀ q ∈ t.pairs, Woven u.k (u.R+1) (F q))
    (p : t.Part (x,s) a b c h) :
    ∑ w ∈ t.modulusFiber x a b c h, form (component 1 (pillar x a c*w))
      (t.work u (point x b c h w) a b c J j F)
      (t.work u (point x b c h w) a b c J j F) ≤
      Rig.rackPrice Y * (t.U^2*t.H*(t.run x b c J u.W).discount) *
        (t.interval b c h * rate (t.run x b c J u.W).K (pillar x a c) (t.interval b c h)) := by
  let P := point x b c h
  let d := fun w => foot (P w).2 b c
  let F' := fun w => F (P w)
  have g := p.access ht r hz hj
  obtain ⟨hi,hi'⟩ := p.short ht
  apply r.average (T := t.modulusFiber x a b c h) (D := d) (F := F')
    g hj' (p.pillar_pos ht).ne' hi hi' (fun _ hs => fiber_range ht hs)
  · intro w hw
    have pw := (point_part hw).1
    exact ⟨pw.dp ht,Ready_high r (pw.foot_bound ht)⟩
  · intro w hw
    have pw := (point_part hw).1
    intro x₀ u₀ μ η H U V z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact r.fabric g.good (pw.cusp ht J u.W) hj' (hf _ pw.mem)
      h₁ h₂ h₃ h₄ h₅ h₆ h₇


lemma active_due_sum (ht : t.Valid X A ρ Z k) (r : u.Ready X Y)
    (ha : 1 ≤ A) (ha' : A ≤ Y) (hr : 1 ≤ ρ) (hw : t.wide)
    (hz : u.W ≤ Z) (hj : 1 ≤ J ∧ J ≤ 2*t.U)
    (hj' : |j| = 1) (hf : ∀ q ∈ t.pairs, Woven u.k (u.R+1) (F q))
    (o : Bool) (x a b c h : ℕ) :
    ∑ q ∈ t.stack x a b c h, t.activeDue u J j F o q a b c h ≤
      (portionPrice Y*t.N*t.due ρ o)*t.interval b c h := by
  have hp := Rig.fee_rack.one r.toll
  have hp' := fee_portion.one r.toll
  have hn := ht.np
  have hd := ht.due hr o
  have hv := ht.vp
  by_cases hs : (t.stack x a b c h).Nonempty
  · obtain ⟨⟨l,s⟩,hq⟩ := hs
    obtain ⟨he,p⟩ := stack_part hq
    change l = x at he
    subst l
    rw [fiber_sum_eq]
    have hm := fiber_form ht r hz hj hj' hf p
    have hi := p.interval_pos ht
    have ht' := p.ticket ht ha hr hw hj u.W o
    apply (receipt_mono hm).trans
    calc
      _ = Rig.rackPrice Y*t.N*(ticket o a b h * t.charge x a b c h J u.W) *
          t.interval b c h := by
        rw [← ht.factor_sq,receipt,charge]
        ring
      _ ≤ Rig.rackPrice Y*t.N*(12*A*t.due ρ o)*t.interval b c h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by positivity)) hi.le
      _ = Rig.rackPrice Y*(12*A)*t.N*t.due ρ o*t.interval b c h := by ring
      _ ≤ _ := by unfold portionPrice;gcongr
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  unfold interval
  positivity

end Stage

end
end AdjacentPair.Projective

end FileOrbitFiber

section FileOrbitSublevel

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

variable {S D d : ℕ} {f g v : Signal} {W : Node}

lemma dual_divisor (hs : S ≠ 0) (hd : d ∣ S) : S/(S/d) = d := by
  have hp : 0 < S/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs) hd)
    (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hs))
  calc
    _ = (S/d*d)/(S/d) := congrArg (fun x : ℕ => x / (S/d)) (Nat.div_mul_cancel hd).symm
    _ = _ := Nat.mul_div_cancel_left _ hp

lemma divisor_swap (hs : S ≠ 0) (hd : D ∣ S) (F : ℕ → ℕ → ℝ) :
    (∑ t ∈ S.divisors with S/t ∣ D, F t (S/t)) =
      ∑ h ∈ D.divisors, F (S/h) h := by
  have hp := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hs)).ne'
  refine sum_bij (fun t _ => S/t) ?_ ?_ ?_ ?_
  · intro t ht
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hp⟩
  · intro t ht t' ht' he
    have ha := dual_divisor hs (Nat.dvd_of_mem_divisors (mem_filter.mp ht).1)
    have hb := dual_divisor hs (Nat.dvd_of_mem_divisors (mem_filter.mp ht').1)
    exact ha.symm.trans ((congrArg (fun x => S/x) he).trans hb)
  · intro h hh
    have h₁ := Nat.dvd_of_mem_divisors hh
    have h₂ := dvd_trans h₁ hd
    exact ⟨S/h,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h₂,hs⟩,
      by rwa [dual_divisor hs h₂]⟩,dual_divisor hs h₂⟩
  · intro t ht
    rw [dual_divisor hs (Nat.dvd_of_mem_divisors (mem_filter.mp ht).1)]

theorem AtCusp.restrict_form (hc : AtCusp S W f v)
    (hs : Squarefree S) (hw : Pivot D S W) (hd : D ∣ S)
    (hf : Modes S f) (hv : Seed v) (hg : Seed g) (j : ℝ) :
    form (tag S) (Projective.sloped j v) g =
      ∑ h ∈ D.divisors, rel (S/h) h * form (component 1 (S/h)) (Projective.sloped j v) g := by
  have he := form_reconstruct (D := 1) hs.ne_zero (hv.sloped j) hg
  simp only [one_mul] at he
  rw [he,← divisor_swap hs.ne_zero hd (fun t h => rel t h *
    form (component 1 t) (Projective.sloped j v) g)]
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht hn
  have hne : ¬ S/t ∣ D := fun hj => hn (mem_filter.mpr ⟨ht,hj⟩)
  have hh := hc.single_bound hs hw hd hf hv hg (Nat.dvd_of_mem_divisors ht) j
  rw [if_neg hne,Real.sqrt_zero,zero_mul] at hh
  rw [abs_nonpos_iff.mp hh,mul_zero]

theorem Rack.Cusp.at_panes {y : Rack} {X Z : ℝ} {F : Spread} (hz : y.Cusp S D)
    (hs : Squarefree S) (hf : Seed f) (hy : y.Good X Z) (hF : CompactSpread F)
    (z : ℂ) :
    ∃ W v, Pivot D S W ∧ Seed v ∧ AtCusp S W f v ∧
      form (component 1 S) f (z • y.entrySum F Z D) =
        form (tag S) (sloped 1 v) (z • pane 1 (y.exitSum F Z D)) +
        form (tag S) (sloped (-1) v) (z • pane (-1) (y.exitSum F Z D)) := by
  obtain ⟨W,hw⟩ := pivot_exists hz.positive.ne' hz.unit
  have hw' := hw.weaken hz.hits
  obtain ⟨v,hv,hc,he⟩ := hw'.aim hs hz.level hf
  refine ⟨W,v,hw',hv,hc,?_⟩
  have hu := (hy.exit_seed hF D).smul z
  have hm : fold S (pull W (z • y.entrySum F Z D)) = fold S (z • y.exitSum F Z D) := by
    rw [pull_smul,fold_smul,fold_smul,hz.rebase_sum hy hF hw']
  rw [he _ ((hy.entry_seed hF D).smul z) _ hm,form_panes S hv hu,pane_smul,pane_smul]

end
end AdjacentPair.Projective

end FileOrbitSublevel
