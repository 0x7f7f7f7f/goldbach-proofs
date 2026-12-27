import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V020

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.EC.Quadratic

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {G : Type*} [AddCommGroup G]

def Quadratic (f : G → ℝ) : Prop :=
  ∀ x y, f (x+y) + f (x-y) = 2*(f x + f y)

namespace Quadratic

variable {f : G → ℝ}

lemma zero (h : Quadratic f) : f 0 = 0 := by
  have := h 0 0
  simp only [add_zero,sub_zero] at this
  linarith

lemma dbl (h : Quadratic f) (x) : f (x+x) = 4*f x := by
  have := h x x; rw [sub_self,h.zero] at this; linarith

lemma neg (h : Quadratic f) (x) : f (-x) = f x := by
  have := h 0 x; rw [zero_add,zero_sub,h.zero] at this; linarith

lemma nsmul (h : Quadratic f) (n : ℕ) (x) : f (n • x) = n^2 * f x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.zero]
  | one => simp
  | more n ih ih' =>
    have := h ((n+1) • x) x
    rw [ih', show (n+1) • x - x = n • x by simp [add_smul], ih,←succ_nsmul] at this
    push_cast at *
    linarith

lemma zsmul (h : Quadratic f) (n : ℤ) (x) : f (n • x) = n^2 * f x := by
  cases n with
  | ofNat => simpa using h.nsmul _ x
  | negSucc => simp [negSucc_zsmul,h.neg,h.nsmul]; left; ring

lemma tors (h : Quadratic f) {x} (hx : IsOfFinAddOrder x) : f x = 0 := by
  have eq := h.nsmul (addOrderOf x) x
  rw [addOrderOf_nsmul_eq_zero,h.zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hx.addOrderOf_pos.ne'))

lemma triple (h : Quadratic f) (x y z) :
    f (x+y+z) = f (x+y) + f (y+z) + f (x+z) - f x - f y - f z := by
  have a := h (x+y) z
  have b := h (y+z) x
  have c := h y (x-z)
  rw [show y+z+x = x+y+z by abel] at b
  rw [show y+(x-z) = x+y-z by abel, show y-(x-z) = y+z-x by abel] at c
  linarith [h x z]

def diff (h : Quadratic f) (x : G) : G →+ ℝ where
  toFun y := f (x+y) - f x - f y
  map_zero' := by simp [h.zero]
  map_add' y z := by rw [← add_assoc,h.triple]; ring

lemma diff_apply (h : Quadratic f) (x y) : h.diff x y = f (x+y) - f x - f y := rfl

lemma symm (h : Quadratic f) (x y) : h.diff x y = h.diff y x := by
  rw [diff_apply,diff_apply,add_comm]; ring

lemma add_tors (h : Quadratic f) (x) {y} (hy : IsOfFinAddOrder y) : f (x+y) = f x := by
  have eq : h.diff x y = 0 := by
    have e : addOrderOf y • h.diff x y = 0 := by rw [←map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
    exact (smul_eq_zero.mp e).resolve_left hy.addOrderOf_pos.ne'
  rw [diff_apply,h.tors hy,sub_zero] at eq
  exact sub_eq_zero.mp eq

open Filter Topology

lemma exists_of_upper (fz : f 0 = 0)
    (upper : ∀ x y, f (x+y) + f (x-y) ≤ 2*(f x + f y))
    (safe : G → Prop) (stable : ∀ x, safe x → safe (x+x))
    (sharp : ∀ x, safe x → f (x+x) = 4*f x)
    (B : ℝ) (lower : ∀ x, 4*f x - B ≤ f (x+x)) :
    ∃ q, Quadratic q ∧ (∀ x, f x - B ≤ q x ∧ q x ≤ f x) ∧
        ∀ x, safe x → q x = f x := by
  have b : 0 ≤ B := by have := lower 0; rw [add_zero,fz] at this; linarith
  let s (x) (n : ℕ) := f ((2^n : ℕ) • x) / 4^n
  have z (x) : s x 0 = f x := by simp [s]
  have step (x) (n) : s x (n+1) = s (x+x) n / 4 := by
    simp [s,pow_succ,mul_smul,two_smul]; ring

  have mono (x) : Antitone (s x) := by
    apply antitone_nat_of_succ_le
    intro n
    induction n generalizing x with
    | zero =>
      rw [step,z,z]
      have := upper x x; rw [sub_self,fz] at this; linarith
    | succ n ih =>
      rw [step x _,step x n]
      gcongr; exact ih _
  have low (x n) : f x - B ≤ s x n := by
    induction n generalizing x with
    | zero => rw [z]; linarith
    | succ n ih => rw [step]; linarith [lower x, ih (x+x)]
  let q x := ⨅ n, s x n
  have lim (x) : Tendsto (s x) atTop (𝓝 (q x)) :=
    tendsto_atTop_ciInf (mono x) ⟨_, by rintro _ ⟨n,rfl⟩; exact low x n⟩

  refine ⟨q,?_,?_,?_⟩
  · have dbl (x) : q x = q (x+x) / 4 := by
      exact tendsto_nhds_unique_of_eventuallyEq ((lim x).comp (tendsto_add_atTop_nat 1))
        ((lim (x+x)).div_const 4) (.of_forall (step x))
    have upper' (x y) : q (x+y) + q (x-y) ≤ 2*(q x + q y) := by
      apply le_of_tendsto_of_tendsto' ((lim _).add (lim _)) (((lim x).add (lim y)).const_mul 2)
      intro n
      simp only [s,smul_add,smul_sub,←add_div,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (upper ..) (by positivity)
    intro x y
    have := upper' (x+y) (x-y)
    rw [show x+y+(x-y)=x+x by abel, show x+y-(x-y)=y+y by abel] at this
    linarith [upper' x y,dbl x,dbl y]
  · intro x
    exact ⟨ge_of_tendsto' (lim x) (low x), le_of_tendsto' (lim x)
      (fun n ↦ (mono x (Nat.zero_le n)).trans (z x).le)⟩
  · intro x hx
    refine tendsto_nhds_unique_of_eventuallyEq (lim x) tendsto_const_nhds (.of_forall ?_)
    intro n
    change s x n = f x
    induction n generalizing x with
    | zero => exact z x
    | succ n ih => rw [step,ih _ (stable _ hx),sharp x hx]; ring

end Quadratic

end OAI.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.EC.MetricAt

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

lemma World.v_eps (w : World) {l} (hl : pr l = 0) : w.v (eps l) = 1 :=
  w.v_of_pow (by decide) (eps_sq hl)

namespace Model

variable (E : Model) (w : World)

lemma v_sigma_congr {z z'} (h : pr z = pr z') : w.v (E.T.sigma z) = w.v (E.T.sigma z') := by
  have h' : pr (z-z') = 0 := by rw [map_sub,h,sub_self]
  nth_rw 1 [←sub_add_cancel z z']
  rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.Theta.sigma_period E.T h',map_mul,mult,map_mul,w.v_eps h',OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_phase w,one_mul,one_mul]

def ExactAt : World → Pt → Prop
  | .inf _, _ => False
  | @World.fin p e, P => E.Good p ∨ E.rho (.fin e) P < 1

structure MetricAt (C : ℝ) (q d : Pt → ℝ) : Prop where
  scale : 1 ≤ C
  quadratic : Quadratic q
  metric : ∀ z, w.v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z))
  lower : ∀ P, E.rho w P ≤ C * d P
  upper : ∀ P, d P ≤ C * E.rho w P
  x : ∀ P, P ≠ 0 → d P ^ 2 * max 1 (w.v (E.T.x P)) ∈ Set.Icc (1/C) C
  exact : ∀ P, E.ExactAt w P → d P = E.rho w P

lemma MetricAt.mono {E : Model} {w} {C C'} {q d}
    (m : E.MetricAt w C q d) (h : C ≤ C') :
    E.MetricAt w C' q d := by
  have dn (P : Pt) : 0 ≤ d P := by
    obtain ⟨z,rfl⟩ := pr_surjective P
    have v := w.v.nonneg (E.T.sigma z)
    rw [m.metric z] at v
    by_contra! hn
    exact (not_lt_of_ge v) (mul_neg_of_neg_of_pos hn (Real.exp_pos _))
  refine { m with scale := m.scale.trans h, lower := ?_, upper := ?_, x := ?_ }
  · intro P
    exact (m.lower P).trans (mul_le_mul_of_nonneg_right h (dn P))
  · intro P
    exact (m.upper P).trans (mul_le_mul_of_nonneg_right h (E.rho_nonneg w P))
  · intro P n
    obtain ⟨l,u⟩ := m.x P n
    exact ⟨(one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one m.scale) h).trans l,u.trans h⟩

end Model

end OAI.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.EC.Metric

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

lemma quad : Quadratic (E.logN w) := E.quadratic w

@[simp] lemma logN_zero : E.logN w 0 = 0 := (E.quad w).zero

@[simp] lemma logN_neg (P) : E.logN w (-P) = E.logN w P := (E.quad w).neg P

lemma logN_nsmul (n : ℕ) (P) : E.logN w (n • P) = n^2 * E.logN w P := (E.quad w).nsmul ..

lemma logN_tors {P} (hp : IsOfFinAddOrder P) : E.logN w P = 0 := (E.quad w).tors hp

lemma logN_add_tors (P) {Q} (hq : IsOfFinAddOrder Q) : E.logN w (P+Q) = E.logN w P :=
  (E.quad w).add_tors P hq

lemma delta_nonneg (P) : 0 ≤ E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have h := w.v.nonneg (E.T.sigma z)
  rw [E.metric w z] at h
  by_contra! hn
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hn (Real.exp_pos _))

@[simp] lemma delta_eq_zero (P) : E.delta w P = 0 ↔ P = 0 := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have h : w.v (E.T.sigma z) = 0 ↔ pr z = 0 :=
    w.v.eq_zero.trans (E.T.sigma_eq_zero z)
  rw [E.metric w z,mul_eq_zero] at h
  simpa only [Real.exp_ne_zero,or_false] using h

lemma delta_pos {P} (hp : P ≠ 0) : 0 < E.delta w P :=
  lt_of_le_of_ne (E.delta_nonneg ..) (Ne.symm ((E.delta_eq_zero ..).not.mpr hp))

@[simp] lemma delta_zero : E.delta w 0 = 0 := (E.delta_eq_zero ..).mpr rfl

@[simp] lemma delta_neg (P) : E.delta w (-P) = E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have a := E.metric w (-z)
  rw [map_neg,logN_neg,Theta.sigma_neg,w.v.map_neg,E.metric w z] at a
  exact (mul_right_cancel₀ (Real.exp_ne_zero _) a).symm

def StandardAt : World → Prop
  | .inf _ => False
  | @World.fin p _ => E.Good p

open Classical in
def slack : ℝ :=
  if E.StandardAt w then 1 else max 2 (E.Cgeo : ℝ)

open Classical in
lemma slack_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.slack (.fin e) = if E.Good p then 1 else max 2 (E.Cgeo : ℝ) := rfl

lemma slack_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) :
    E.slack (.fin e) = 1 := ite_eq_left h

@[simp] lemma slack_inf (g) : E.slack (.inf g) = max 2 (E.Cgeo : ℝ) :=
  ite_eq_right (fun h ↦ h)

lemma slack_basic :
    1 ≤ E.slack w ∧ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w 2 ≤ E.slack w := by
  cases w with
  | inf g =>
    rw [slack_inf,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_inf]
    exact ⟨(by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _),le_max_left _ _⟩
  | fin e =>
    rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_fin_pin,slack_fin]
    split
    · exact ⟨le_rfl,le_rfl⟩
    · have h : (1:ℝ) ≤ max 2 (E.Cgeo : ℝ) :=
        (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
      exact ⟨h,h⟩

lemma one_le_slack : 1 ≤ E.slack w := (E.slack_basic w).1

lemma slack_max : E.slack w ≤ max 2 (E.Cgeo : ℝ) := by
  unfold slack
  split
  · exact (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  · exact le_rfl

lemma Cgeo_ge : (1:ℝ) ≤ E.Cgeo := by exact_mod_cast E.Cgeo_pos

lemma delta_x {P} (hp : P ≠ 0) :
    let z := E.delta w P ^ 2 * max 1 (w.v (E.T.x P))
    z ≤ E.slack w ∧ 1 ≤ E.slack w * z := by
  dsimp only
  by_cases h : E.StandardAt w
  · cases w with
    | inf => exact h.elim
    | fin e =>
      rw [World.v_fin,E.x_exact e P hp (.inl h),E.slack_good e h]
      norm_num
  · obtain ⟨l,r⟩ := E.x_metric w P hp
    rw [slack,ite_eq_right h]
    have c0 : (0:ℝ) < E.Cgeo := zero_lt_one.trans_le E.Cgeo_ge
    have z0 : 0 ≤ E.delta w P ^ 2 * max 1 (w.v (E.T.x P)) :=
      mul_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
    have h1 : 1 ≤ (E.Cgeo:ℝ) * (E.delta w P ^ 2 * max 1 (w.v (E.T.x P))) := by
      simpa only [mul_comm] using (div_le_iff₀ c0).mp l
    exact ⟨r.trans (le_max_right _ _),h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) z0)⟩

private lemma metric_compare_squares {d r s X : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 1 ≤ s) (hX : 0 < X)
    (hu : d^2*X ≤ s) (hl : 1 ≤ s*(d^2*X)) (he : r^2*X = 1) :
    d ≤ s*r ∧ r ≤ s*d := by
  have s0 : 0 ≤ s := zero_le_one.trans hs
  have s2 : s ≤ s^2 := by
    nlinarith only [mul_nonneg s0 (sub_nonneg.mpr hs)]
  have h1 : d^2*X ≤ (s*r)^2*X := calc
    _ ≤ s := hu
    _ ≤ s^2 := s2
    _ = _ := by rw [mul_pow,mul_assoc,he,mul_one]
  have h2 : r^2*X ≤ (s*d)^2*X := calc
    _ = 1 := he
    _ ≤ s*(d^2*X) := hl
    _ ≤ s^2*(d^2*X) :=
      mul_le_mul_of_nonneg_right s2 (mul_nonneg (sq_nonneg _) hX.le)
    _ = _ := by ring
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg s0 hr)
      (le_of_mul_le_mul_right h1 hX),
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg s0 hd)
      (le_of_mul_le_mul_right h2 hX)⟩

lemma delta_compare (P) :
    E.delta w P ≤ E.slack w * E.rho w P ∧
    E.rho w P ≤ E.slack w * E.delta w P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  cases w with
  | fin e =>
    exact metric_compare_squares (E.delta_nonneg (.fin e) P) (E.rho_nonneg (.fin e) P)
      (E.one_le_slack (.fin e)) (zero_lt_one.trans_le (le_max_left _ _))
      (E.delta_x (.fin e) hp).1 (E.delta_x (.fin e) hp).2 (E.rho_x (.fin e) hp)
  | inf g =>
    rw [Model.rho_inf,slack_inf]
    exact ⟨(E.arch_upper g P).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
      (E.arch_lower g P).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (E.delta_nonneg (.inf g) P))⟩

lemma delta_le (P) : E.delta w P ≤ E.slack w := by
  exact (E.delta_compare w P).1.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (E.rho_le_one w P) (zero_le_one.trans (E.one_le_slack w)))

lemma delta_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) (P) :
    E.delta (.fin e) P = E.rho (.fin e) P := by
  have a := E.delta_compare (.fin e) P
  simp only [E.slack_good e h,one_mul] at a
  exact le_antisymm a.1 a.2

lemma delta_small [Mist.Ultra w.v] {P} (h : E.rho w P < 1) :
    E.delta w P = E.rho w P := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | fin e =>
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have x := E.rho_x (.fin e) hp
    have lt : 1 < (World.fin e).v (E.T.x P) := by
      by_contra! hh
      rw [max_eq_left hh,mul_one] at x
      have rr := E.rho_nonneg (.fin e) P
      nlinarith only [x,h,mul_nonneg rr (sub_nonneg.mpr h.le)]
    have y := E.x_exact e P hp (.inr (by simpa only [World.v_fin] using lt))
    rw [←World.v_fin] at y
    have mpos : 0 < max 1 ((World.fin e).v (E.T.x P)) :=
      zero_lt_one.trans_le (le_max_left _ _)
    have sq := mul_right_cancel₀ mpos.ne' (y.trans x.symm)
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (E.rho_nonneg (.fin e) P) sq.le)
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (E.delta_nonneg (.fin e) P) sq.symm.le)

lemma chordal {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.delta w P ^ 2 * E.delta w Q ^ 2 * w.v (E.T.x P - E.T.x Q) =
    E.delta w (P+Q) * E.delta w (P-Q) := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  obtain ⟨u,rfl⟩ := pr_surjective Q
  have e := congrArg w.v (E.T.add_sigma' hp hq)
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,metric,metric,metric,metric,map_add,map_sub,
    ←neg_sub (E.T.x (pr z)),w.v.map_neg] at e
  have he : Real.exp (E.logN w (pr z+pr u)) * Real.exp (E.logN w (pr z-pr u)) =
      Real.exp (E.logN w (pr z))^2 * Real.exp (E.logN w (pr u))^2 := by
    rw [←Real.exp_add,E.quadratic w (pr z) (pr u),two_mul,Real.exp_add,Real.exp_add]
    ring
  apply mul_right_cancel₀ (show Real.exp (E.logN w (pr z))^2 *
      Real.exp (E.logN w (pr u))^2 ≠ 0 by positivity)
  calc
    _ = (E.delta w (pr z) * Real.exp (E.logN w (pr z)))^2 *
        (E.delta w (pr u) * Real.exp (E.logN w (pr u)))^2 *
        w.v (E.T.x (pr z) - E.T.x (pr u)) := by ring
    _ = (E.delta w (pr z+pr u) * Real.exp (E.logN w (pr z+pr u))) *
        (E.delta w (pr z-pr u) * Real.exp (E.logN w (pr z-pr u))) := e.symm
    _ = E.delta w (pr z+pr u) * E.delta w (pr z-pr u) *
        (Real.exp (E.logN w (pr z+pr u)) * Real.exp (E.logN w (pr z-pr u))) := by ring
    _ = _ := by rw [he]

lemma v_psi (z u) : w.v (E.T.psi z u) =
    E.delta w (pr u + pr z) * Real.exp (E.logN w (pr u + pr z)) := by
  rw [Theta.psi,map_mul,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_phase,mul_one,metric,map_add]

lemma v_coeff :
    w.v (E.a:ℂ) ≤ E.slack w ∧ w.v (E.b:ℂ) ≤ E.slack w := by
  cases w with
  | fin e =>
    simp only [World.v_int_fin]
    exact ⟨(IsUltrametricDist.norm_intCast_le_one _ E.a).trans (E.one_le_slack (.fin e)),
      (IsUltrametricDist.norm_intCast_le_one _ E.b).trans (E.one_le_slack (.fin e))⟩
  | inf g =>
    rw [slack_inf,World.inf_int,World.inf_int]
    have h : |(E.a:ℝ)|+|(E.b:ℝ)| ≤ E.Cgeo := by
      simpa using Nat.cast_le (α := ℝ) |>.mpr E.coeff
    exact ⟨(show |(E.a:ℝ)| ≤ E.Cgeo by linarith [abs_nonneg (E.b:ℝ)]).trans
      (le_max_right _ _),
      (show |(E.b:ℝ)| ≤ E.Cgeo by linarith [abs_nonneg (E.a:ℝ)]).trans
      (le_max_right _ _)⟩

private lemma v_add_three (x y z : ℂ) :
    w.v (x+y+z) ≤ E.slack w ^ 2 * max (max (w.v x) (w.v y)) (w.v z) := by
  let s := E.slack w
  let M := max (max (w.v x) (w.v y)) (w.v z)
  have hs : 1 ≤ s := E.one_le_slack w
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have m0 : 0 ≤ M :=
    (w.v.nonneg x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hl : w.loss 2 ≤ s := (E.slack_basic w).2
  have hab : w.v (x+y) ≤ s*M :=
    (w.v_add x y).trans (mul_le_mul hl (le_max_left _ _)
      ((w.v.nonneg x).trans (le_max_left _ _)) hs0)
  have hc : w.v z ≤ s*M :=
    (show w.v z ≤ M from le_max_right _ _).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) m0])
  calc
    _ ≤ w.loss 2 * max (w.v (x+y)) (w.v z) := w.v_add (x+y) z
    _ ≤ s*(s*M) := mul_le_mul hl (max_le hab hc)
      ((w.v.nonneg (x+y)).trans (le_max_left _ _)) hs0
    _ = _ := by dsimp [s,M]; ring

lemma delta_xy (P) :
    E.delta w P ^ 2 * w.v (E.T.x P) ≤ E.slack w ∧
    E.delta w P ^ 3 * w.v (E.T.y P) ≤ E.slack w ^ 5 := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp only [E.delta_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_mul]
    exact ⟨zero_le_one.trans (E.one_le_slack w),pow_nonneg (zero_le_one.trans (E.one_le_slack w)) _⟩
  let d := E.delta w P
  let s := E.slack w
  let x := w.v (E.T.x P)
  let y := w.v (E.T.y P)
  let a := w.v (E.a:ℂ)
  let b := w.v (E.b:ℂ)
  have hd0 : 0 ≤ d := E.delta_nonneg w P
  have hdpos : 0 < d := E.delta_pos w hp
  have hs : 1 ≤ s := E.one_le_slack w
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hx0 : 0 ≤ x := w.v.nonneg _
  have hy0 : 0 ≤ y := w.v.nonneg _
  have ha0 : 0 ≤ a := w.v.nonneg _
  have hd : d ≤ s := E.delta_le w P
  have hdx : d^2*x ≤ s :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 x) (sq_nonneg d)).trans (E.delta_x w hp).1
  have hva : a ≤ s := (E.v_coeff w).1
  have hvb : b ≤ s := (E.v_coeff w).2
  let M := max (max (x^3) (a*x)) b
  have he : y^2 = w.v (E.T.x P ^ 3 + (E.a:ℂ)*E.T.x P + (E.b:ℂ)) := by
    change w.v (E.T.y P)^2 = _
    rw [←map_pow]
    exact congrArg w.v (show _ = _ from E.on hp)
  have hy : y^2 ≤ s^2*M := he.le.trans (by
    have h3 := v_add_three E w (E.T.x P ^ 3) ((E.a:ℂ)*E.T.x P) (E.b:ℂ)
    rw [map_pow, map_mul] at h3
    exact h3)
  have hM : d^6*M ≤ s^7 := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos hdpos 6)).mp
    refine max_le (max_le ?_ ?_) ?_
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      calc
        x^3*d^6 = (d^2*x)^3 := by ring
        _ ≤ s^3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hx0) hdx _
        _ ≤ s^7 := pow_le_pow_right₀ hs (by decide)
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      have h1 : d^4*a ≤ s^4*s :=
        mul_le_mul (pow_le_pow_left₀ hd0 hd _) hva ha0 (pow_nonneg hs0 _)
      calc
        (a*x)*d^6 = (d^4*a)*(d^2*x) := by ring
        _ ≤ (s^4*s)*s := mul_le_mul h1 hdx
          (mul_nonneg (sq_nonneg _) hx0) (mul_nonneg (pow_nonneg hs0 _) hs0)
        _ = s^6 := by ring
        _ ≤ s^7 := pow_le_pow_right₀ hs (by decide)
    · apply (le_div_iff₀ (pow_pos hdpos 6)).mpr
      calc
        b*d^6 ≤ s*s^6 :=
          mul_le_mul hvb (pow_le_pow_left₀ hd0 hd _) (pow_nonneg hd0 _) hs0
        _ = s^7 := by ring
  have hsq : (d^3*y)^2 ≤ (s^5)^2 := calc
    _ = d^6*y^2 := by ring
    _ ≤ d^6*(s^2*M) := mul_le_mul_of_nonneg_left hy (pow_nonneg hd0 _)
    _ = s^2*(d^6*M) := by ring
    _ ≤ s^2*s^7 := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = s^9 := by ring
    _ ≤ s^10 := pow_le_pow_right₀ hs (by decide)
    _ = _ := by ring
  exact ⟨hdx,le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (pow_nonneg hs0 5) hsq⟩

lemma slope_three {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0)
    {r} (p : 0 ≤ r) (a : r ≤ E.delta w P) (b : r ≤ E.delta w Q)
    (c : r ≤ E.delta w (P+Q)) :
    w.v (E.T.slope P Q) * r ≤ E.slack w ^ 2 := by
  let s := E.slack w
  have hs : 1 ≤ s := E.one_le_slack w
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  rcases eq_or_ne r 0 with rfl|hr
  · rw [mul_zero]
    exact pow_nonneg hs0 _
  have rpos : 0 < r := lt_of_le_of_ne p (Ne.symm hr)
  have e : E.T.slope P Q ^ 2 = E.T.x (P+Q) + E.T.x P + E.T.x Q := by
    rw [(E.chord hp hq hne).sum]; ring
  let m := w.v (E.T.slope P Q)
  let x := w.v (E.T.x (P+Q))
  let y := w.v (E.T.x P)
  let z := w.v (E.T.x Q)
  let M := max (max x y) z
  have hV : m^2 ≤ s^2*M := by
    change w.v (E.T.slope P Q)^2 ≤ _
    rw [←map_pow,e]
    exact v_add_three E w _ _ _
  have hU (U : Pt) (h : r ≤ E.delta w U) : r^2 * w.v (E.T.x U) ≤ s :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h 2) (w.v.nonneg _)).trans (E.delta_xy w U).1
  have hM : r^2*M ≤ s := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos rpos 2)).mp
    refine max_le (max_le ?_ ?_) ?_
    · exact (le_div_iff₀ (pow_pos rpos 2)).mpr (by simpa only [mul_comm] using hU (P+Q) c)
    · exact (le_div_iff₀ (pow_pos rpos 2)).mpr (by simpa only [mul_comm] using hU P a)
    · exact (le_div_iff₀ (pow_pos rpos 2)).mpr (by simpa only [mul_comm] using hU Q b)
  have hsq : (m*r)^2 ≤ (s^2)^2 := calc
    _ = r^2*m^2 := by ring
    _ ≤ r^2*(s^2*M) := mul_le_mul_of_nonneg_left hV (sq_nonneg _)
    _ = s^2*(r^2*M) := by ring
    _ ≤ s^2*s := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = s^3 := by ring
    _ ≤ s^4 := pow_le_pow_right₀ hs (by decide)
    _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sq_nonneg s) hsq

lemma X_bounds (z) :
    let H := Real.exp (2 * E.logN w (pr z))
    let F := max (w.v (E.T.sigma z) ^ 2) (w.v (E.T.X z))
    H ≤ E.slack w * F ∧ F ≤ E.slack w * H := by
  dsimp only
  rw [metric]
  rcases eq_or_ne (pr z) 0 with h|h
  · simp [E.T.X_period h,h,E.one_le_slack w]
  rw [E.T.X_of_ne h,map_mul,map_pow,metric]
  let d := E.delta w (pr z)
  let x := w.v (E.T.x (pr z))
  let q := E.logN w (pr z)
  let H := Real.exp (2*q)
  have he : max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x) =
      (d^2*max 1 x)*H := by
    dsimp only [H]
    rcases le_total x 1 with hx|hx
    · have hh : (d*Real.exp q)^2*x ≤ (d*Real.exp q)^2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (d*Real.exp q))
      rw [max_eq_left hh,max_eq_left hx,two_mul,Real.exp_add]
      ring
    · have hh : (d*Real.exp q)^2 ≤ (d*Real.exp q)^2*x := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (d*Real.exp q))
      rw [max_eq_right hh,max_eq_right hx,two_mul,Real.exp_add]
      ring
  change H ≤ E.slack w * max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x) ∧
    max ((d*Real.exp q)^2) ((d*Real.exp q)^2*x) ≤ E.slack w*H
  rw [he]
  have hH : 0 ≤ H := (Real.exp_pos _).le
  have hx := E.delta_x w h
  exact ⟨by
    calc
      H = 1*H := by ring
      _ ≤ (E.slack w*(d^2*max 1 x))*H := mul_le_mul_of_nonneg_right hx.2 hH
      _ = _ := by ring,
    mul_le_mul_of_nonneg_right hx.1 hH⟩

lemma Y_bound (z) : w.v (E.T.Y z) ≤ E.slack w ^ 5 * Real.exp (3 * E.logN w (pr z)) := by
  rcases eq_or_ne (pr z) 0 with h|h
  · rw [E.T.Y_period h,w.v.map_neg,w.v_eps h,h,logN_zero,mul_zero,Real.exp_zero,mul_one]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (E.one_le_slack w) 5
  rw [E.T.Y_of_ne h,map_mul,map_pow,metric]
  have he : Real.exp (3*E.logN w (pr z)) = Real.exp (E.logN w (pr z))^3 := by
    rw [show 3*E.logN w (pr z) =
      E.logN w (pr z)+E.logN w (pr z)+E.logN w (pr z) by ring,Real.exp_add,Real.exp_add]
    ring
  calc
    _ = (E.delta w (pr z)^3*w.v (E.T.y (pr z)))*
        Real.exp (3*E.logN w (pr z)) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (E.delta_xy w (pr z)).2 (Real.exp_pos _).le

end OAI.NumberTheory.RankCircuits.EC.Geo

end
end
-- OAI.NumberTheory.RankCircuits.EC.Parameter

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

private lemma param_key {a b : ℤ} {x y u v X Y m t : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y) (ht : t = y-m*x) :
    -(x*v*Y + u*y*Y - X*y*v) = 2*a*m*t - 3*b*m^2 := by
  have dy : y = m*x + t := by rw [ht]; ring
  have dv : v = m*u + t := by linear_combination h.slope - ht
  have dY : Y = -(m*X + t) := by linear_combination h.last + ht
  have prod := h.prod hxy
  have pair := h.pair
  rw [←ht] at prod pair
  rw [dy,dv,dY]
  linear_combination 3*m^2*prod + 2*m*t*pair + t^2*h.sum

private lemma small_power {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (k : ℕ) :
    r^(k+1) < 1 := by
  calc
    _ = r * r^k := by rw [pow_succ,mul_comm]
    _ ≤ r*1 := mul_le_mul_of_nonneg_left
      (by simpa only [one_pow] using pow_le_pow_left₀ hr0 hr.le k) hr0
    _ < 1 := by simpa only [mul_one] using hr

private lemma close_norm_eq (V : AbsoluteValue ℂ ℝ) [Mist.Ultra V]
    {a b : ℂ} (hd : V (a-b) < V a) : V a = V b := by
  rcases (Mist.Ultra.sub V a b).2.1 with hb|he
  · have h : V (a-b+b) ≤ max (V (a-b)) (V b) := Mist.Ultra.na _ _
    rw [sub_add_cancel,max_eq_left hb] at h
    exact ((not_lt_of_ge h) hd).elim
  · exact he

private lemma param_bound {a b : ℤ} {x y u v X Y m : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y)
    (V : AbsoluteValue ℂ ℝ) [Mist.Ultra V] (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1)
    (hx : 1 ≤ r^2 * V x) (hu : 1 ≤ r^2 * V u) (hX : 1 ≤ r^2 * V X)
    (hy : V y ^2 = V x^3) (hv : V v ^2 = V u^3) (hY : V Y ^2 = V X^3) :
    V (x/y + u/v - X/Y) ≤ r^5 := by
  have r2lt : r^2 < 1 := small_power hr0 hr 1
  have large {z : ℂ} (hz : 1 ≤ r^2*V z) : 1 < V z := by
    by_contra! h
    have hle := mul_le_mul_of_nonneg_left h (sq_nonneg r)
    rw [mul_one] at hle
    exact (not_lt_of_ge (hz.trans hle)) r2lt
  have nonzero_y {z t : ℂ} (hz : 1 ≤ r^2*V z)
      (ht : V t^2 = V z^3) : t ≠ 0 := by
    intro he
    have ht' : (0:ℝ) = V z^3 := by simpa [he] using ht
    exact (ne_of_gt (pow_pos (zero_lt_one.trans (large hz)) 3)) ht'.symm
  obtain ⟨ny,nv,nY⟩ : y ≠ 0 ∧ v ≠ 0 ∧ Y ≠ 0 :=
    ⟨nonzero_y hx hy,nonzero_y hu hv,nonzero_y hX hY⟩
  obtain ⟨t,ht⟩ : ∃ t, t = y-m*x := ⟨_,rfl⟩
  rw [show x/y + u/v - X/Y = -(2*a*m*t - 3*b*m^2)/(y*v*Y) by
    rw [←param_key h hxy ht]
    field_simp]
  have prod := h.prod hxy
  rw [←ht] at prod
  have largeProd : 1 < V (x*u*X) := by
    rw [map_mul,map_mul]
    calc
      1 < V x := large hx
      _ = V x*1 := by rw [mul_one]
      _ ≤ V x*V u := mul_le_mul_of_nonneg_left (large hu).le (V.nonneg _)
      _ = V x*V u*1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (large hX).le (mul_nonneg (V.nonneg _) (V.nonneg _))
  have tt : t^2 = x*u*X + (b:ℂ) := by linear_combination -prod
  have q0 := (Mist.Ultra.add V (x*u*X) (b:ℂ)).2.2.resolve_left
    (not_le_of_gt ((Mist.Ultra.int V b).trans_lt largeProd))
  rw [←tt,map_pow,map_mul,map_mul] at q0
  have q : V t^2 = V x*V u*V X := q0
  have p : V (y*v*Y) = V t^3 := by
    apply (pow_left_inj₀ (V.nonneg _) (pow_nonneg (V.nonneg _) 3) (by decide : 2 ≠ 0)).mp
    calc
      _ = V y^2 * V v^2 * V Y^2 := by rw [map_mul,map_mul]; ring
      _ = (V x*V u*V X)^3 := by rw [hy,hv,hY]; ring
      _ = _ := by rw [←q]; ring
  have pairBound {z z' : ℂ} (hz : 1 ≤ r^2*V z) (hz' : 1 ≤ r^2*V z') :
      1 ≤ r^4*V z*V z' := by
    calc
      _ ≤ (r^2*V z)*(r^2*V z') := by
        simpa only [one_mul] using mul_le_mul hz hz' zero_le_one (zero_le_one.trans hz)
      _ = _ := by ring
  have bx : V x ≤ (r^2*V t)^2 := by
    calc
      V x = V x*1 := by rw [mul_one]
      _ ≤ V x*(r^4*V u*V X) := mul_le_mul_of_nonneg_left (pairBound hu hX) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have bu : V u ≤ (r^2*V t)^2 := by
    calc
      V u = V u*1 := by rw [mul_one]
      _ ≤ V u*(r^4*V x*V X) := mul_le_mul_of_nonneg_left (pairBound hx hX) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have bX : V X ≤ (r^2*V t)^2 := by
    calc
      V X = V X*1 := by rw [mul_one]
      _ ≤ V X*(r^4*V x*V u) := mul_le_mul_of_nonneg_left (pairBound hx hu) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have sm : m^2 = X+x+u := by linear_combination -h.sum
  have hm : V m^2 ≤ max (max (V X) (V x)) (V u) := by
    rw [←map_pow,sm]
    have hinner : V (X+x) ≤ max (V X) (V x) := Mist.Ultra.na _ _
    have hout : V (X+x+u) ≤ max (V (X+x)) (V u) := Mist.Ultra.na _ _
    exact hout.trans (max_le_max hinner le_rfl)
  have b1 : V m ≤ r^2*V t :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (sq_nonneg r) (V.nonneg t)) (hm.trans (max_le (max_le bX bx) bu))
  have triple : 1 ≤ (r^2*V x)*(r^2*V u)*(r^2*V X) := by
    have hxu : 1 ≤ (r^2*V x)*(r^2*V u) := by
      simpa only [one_mul] using mul_le_mul hx hu zero_le_one (zero_le_one.trans hx)
    simpa only [one_mul] using mul_le_mul hxu hX zero_le_one (zero_le_one.trans hxu)
  have hs : (1:ℝ)^2 ≤ (r^3*V t)^2 := by
    rw [one_pow,mul_pow,q]
    convert triple using 1
    ring
  have b2 : 1 ≤ r^3*V t := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (pow_nonneg hr0 3) (V.nonneg t)) hs
  have tpos : 0 < V t := by
    apply lt_of_le_of_ne (V.nonneg _)
    intro he
    rw [←he,mul_zero] at b2
    norm_num at b2
  have hAc : V ((2:ℂ)*a) ≤ 1 := by
    rw [map_mul]
    simpa using mul_le_mul (Mist.Ultra.num V 2) (Mist.Ultra.int V a) (V.nonneg _) zero_le_one
  have hBc : V ((3:ℂ)*b) ≤ 1 := by
    rw [map_mul]
    simpa using mul_le_mul (Mist.Ultra.num V 3) (Mist.Ultra.int V b) (V.nonneg _) zero_le_one
  have hmT : V m ≤ V t := b1.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right r2lt.le (V.nonneg t))
  have hm1 : V m*V t ≤ r^2*(V t)^2 := by
    calc
      _ ≤ (r^2*V t)*V t := mul_le_mul_of_nonneg_right b1 (V.nonneg _)
      _ = _ := by ring
  have hm2 : V m^2 ≤ r^2*(V t)^2 := by
    calc
      _ = V m*V m := sq _
      _ ≤ V m*V t := mul_le_mul_of_nonneg_left hmT (V.nonneg _)
      _ ≤ _ := hm1
  have hA : V (2*a*m*t) ≤ r^2*(V t)^2 := by
    rw [map_mul,map_mul]
    calc
      _ ≤ (1*V m)*V t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAc (V.nonneg m)) (V.nonneg t)
      _ ≤ _ := by simpa only [one_mul] using hm1
  have hB : V (3*b*m^2) ≤ r^2*(V t)^2 := by
    rw [map_mul,map_pow]
    calc
      _ ≤ 1*V m^2 := mul_le_mul_of_nonneg_right hBc (sq_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hm2
  have hnum : V (2*a*m*t - 3*b*m^2) ≤ max (V (2*a*m*t)) (V (3*b*m^2)) := by
    simpa only [sub_eq_add_neg,V.map_neg] using
      (show V (2*a*m*t + -(3*b*m^2)) ≤
        max (V (2*a*m*t)) (V (-(3*b*m^2))) from Mist.Ultra.na _ _)
  rw [map_div₀,V.map_neg,p]
  apply (div_le_iff₀ (pow_pos tpos 3)).mpr
  calc
    _ ≤ _ := hnum
    _ ≤ r^2*(V t)^2 := max_le hA hB
    _ = r^2*(V t)^2 * 1 := by rw [mul_one]
    _ ≤ r^2*(V t)^2 * (r^3*V t) :=
      mul_le_mul_of_nonneg_left b2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

variable (E : Model) (w : World)

def param (P) := E.T.x P / E.T.y P

@[simp] lemma param_zero : E.param 0 = 0 := by simp [param]

@[simp] lemma param_neg (P) : E.param (-P) = -E.param P := by simp [param,div_neg]

section

variable [Mist.Ultra w.v]

private lemma small_coords {P : Pt} (ne : P ≠ 0) (hp : E.rho w P < 1) :
    E.rho w P^2 * w.v (E.T.x P) = 1 ∧ E.rho w P^3 * w.v (E.T.y P) = 1 := by
  have hx := E.rho_x w ne
  have hy := E.rho_y w ne
  have h2 : E.rho w P^2 < 1 := small_power (E.rho_nonneg w P) hp 1
  have h3 : E.rho w P^3 < 1 := small_power (E.rho_nonneg w P) hp 2
  have xgt : 1 < w.v (E.T.x P) := by
    by_contra! h
    rw [max_eq_left h,mul_one] at hx
    exact h2.ne hx
  have ygt : 1 < w.v (E.T.y P) := by
    by_contra! h
    rw [max_eq_left h,mul_one] at hy
    exact h3.ne hy
  exact ⟨by simpa only [max_eq_right xgt.le] using hx,
    by simpa only [max_eq_right ygt.le] using hy⟩

lemma v_param {P} (hp : E.rho w P < 1) : w.v (E.param P) = E.rho w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  obtain ⟨hx,hy⟩ := small_coords E w ne hp
  have hy0 : w.v (E.T.y P) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hy
    norm_num at hy
  rw [param,map_div₀]
  apply (div_eq_iff hy0).mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 (E.rho_pos w ne).ne')
  calc
    _ = 1 := hx
    _ = _ := by rw [←hy]; ring

lemma param_add {P Q} {r : ℝ} (hp : E.rho w P ≤ r) (hq : E.rho w Q ≤ r) (hr : r < 1) :
    w.v (E.param P + E.param Q - E.param (P+Q)) ≤ r^5 := by
  have hr0 := (E.rho_nonneg w P).trans hp
  rcases eq_or_ne P 0 with rfl|np
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne Q 0 with rfl|nq
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne (P+Q) 0 with e|ne
  · rw [e,eq_neg_of_add_eq_zero_left e]
    simpa using pow_nonneg hr0 5
  have bounds {S} (h : E.rho w S ≤ r) (n : S ≠ 0) :
      1 ≤ r^2 * w.v (E.T.x S) ∧ w.v (E.T.y S)^2 = w.v (E.T.x S)^3 := by
    obtain ⟨hx,hy⟩ := small_coords E w n (h.trans_lt hr)
    have hs := pow_le_pow_left₀ (E.rho_nonneg w S) h 2
    refine ⟨hx.symm.trans_le (mul_le_mul_of_nonneg_right hs (w.v.nonneg _)),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 6 (E.rho_pos w n).ne')
    calc
      _ = (E.rho w S^3 * w.v (E.T.y S))^2 := by ring
      _ = 1 := by rw [hy,one_pow]
      _ = (E.rho w S^2 * w.v (E.T.x S))^3 := by rw [hx,one_pow]
      _ = _ := by ring
  obtain ⟨x,y⟩ := bounds hp np
  obtain ⟨u,v⟩ := bounds hq nq
  obtain ⟨X,Y⟩ := bounds ((E.rho_ultra w P Q).trans (max_le hp hq)) ne
  exact param_bound (E.chord np nq ne) (E.on np) _ _ hr0 hr x u X y v Y

lemma param_nsmul {P} (hp : E.rho w P < 1) (n : ℕ) :
    w.v (n * E.param P - E.param (n • P)) ≤ E.rho w P ^ 5 := by
  induction n with
  | zero => simpa using pow_nonneg (E.rho_nonneg w P) 5
  | succ n ih =>
    have b := E.param_add w (E.rho_nsmul_le w n P) le_rfl hp
    rw [Nat.cast_succ,succ_nsmul]
    rw [show (n+1)*E.param P - E.param (n • P+P) =
      (n * E.param P - E.param (n • P)) +
        (E.param (n • P) + E.param P - E.param (n • P+P)) by ring]
    exact (Mist.Ultra.na _ _).trans (max_le ih b)

lemma rho_exact {P} (n : ℕ) (h : E.rho w P ^ 4 < w.v (n:ℂ)) :
    E.rho w (n • P) = w.v (n:ℂ) * E.rho w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  have hp : E.rho w P < 1 := by
    by_contra! hp
    have h4 : 1 ≤ E.rho w P ^ 4 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hp 4
    exact (not_lt_of_ge ((Mist.Ultra.nat w.v n).trans h4)) h
  have herr := E.param_nsmul w hp n
  have hv : E.rho w P ^ 5 < w.v ((n:ℂ)*E.param P) := by
    rw [map_mul,E.v_param w hp]
    calc
      _ = E.rho w P^4 * E.rho w P := by ring
      _ < _ := mul_lt_mul_of_pos_right h (E.rho_pos w ne)
  have he := close_norm_eq w.v (herr.trans_lt hv)
  rw [map_mul,E.v_param w hp,E.v_param w ((E.rho_nsmul_le w n P).trans_lt hp)] at he
  exact he.symm

lemma rho_unit {P} (hp : E.rho w P < 1) {n : ℕ} (hn : w.v (n:ℂ) = 1) :
    E.rho w (n • P) = E.rho w P := by
  have h4 : E.rho w P ^ 4 < w.v (n:ℂ) := by
    rw [hn]
    exact small_power (E.rho_nonneg w P) hp 3
  rw [E.rho_exact w n h4,hn,one_mul]

lemma rho_grid_unit {P} {n : ℕ} (hn : w.v (n:ℂ) = 1) (h : P ∈ grid n) (ne : P ≠ 0) :
    E.rho w P = 1 := by
  by_contra b
  have hp := (E.rho_le_one w P).lt_of_ne b
  have he := E.rho_unit w hp hn
  rw [mem_grid.mp h,rho_zero] at he
  exact (E.rho_pos w ne).ne' he.symm

end

lemma rho_grid {P} {n : ℕ} (hn : 0 < n) (h : P ∈ grid n) (ne : P ≠ 0) :
    1 ≤ n * E.rho w P := by
  cases w with
  | inf g =>
    have : NeZero n := ⟨hn.ne'⟩
    rw [rho_inf]
    exact norm_grid (mem_grid.mpr (by rw [← map_nsmul,mem_grid.mp h,map_zero])) (by simpa)
  | fin e =>
    by_contra b
    have unit := (World.fin e).v_nat_both n hn.ne'
    have npos : 0 < (n:ℝ) := by exact_mod_cast hn
    have hr : E.rho (.fin e) P < (n:ℝ)⁻¹ := by
      rw [←one_div]
      apply (lt_div_iff₀ npos).mpr
      simpa only [mul_comm] using lt_of_not_ge b
    have hpow : E.rho (.fin e) P ^ 4 ≤ E.rho (.fin e) P := by
      have h3 : E.rho (.fin e) P ^ 3 ≤ 1 := by
        simpa only [one_pow] using
          pow_le_pow_left₀ (E.rho_nonneg (.fin e) P) (E.rho_le_one (.fin e) P) 3
      calc
        _ = E.rho (.fin e) P * E.rho (.fin e) P^3 := by ring
        _ ≤ E.rho (.fin e) P * 1 := mul_le_mul_of_nonneg_left h3 (E.rho_nonneg (.fin e) P)
        _ = _ := mul_one _
    have hstrict := hpow.trans_lt (hr.trans_le unit.2.1)
    have he := E.rho_exact (.fin e) n hstrict
    rw [mem_grid.mp h,rho_zero] at he
    have hvpos := (inv_pos.mpr npos).trans_le unit.2.1
    exact (mul_ne_zero hvpos.ne' (E.rho_pos (.fin e) ne).ne') he.symm

variable {p : Nat.Primes} (e : ℂ ≃+* Cp p)

lemma rho_exact_deep {P} (hp : E.rho (.fin e) P ^ 4 < (p.val:ℝ)⁻¹) (n : ℕ) :
    E.rho (.fin e) (n • P) = (World.fin e).v (n:ℂ) * E.rho (.fin e) P := by
  have pp := p.prop.one_lt
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    by_cases d : p.val ∣ n
    · obtain ⟨m,rfl⟩ := d
      have lt : m < p.val*m := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn) pp
      have hdeepm : E.rho (.fin e) (m • P)^4 < (World.fin e).v (p.val:ℂ) := by
        rw [World.v_p]
        exact (pow_le_pow_left₀ (E.rho_nonneg (.fin e) (m • P))
          (E.rho_nsmul_le (.fin e) m P) 4).trans_lt hp
      rw [mul_smul,E.rho_exact (.fin e) p.val hdeepm,ih m lt,Nat.cast_mul,map_mul,mul_assoc]
    · apply E.rho_exact
      rw [(World.v_nat_unit e n).mpr d]
      have pp' : 1 < (p.val:ℝ) := by exact_mod_cast pp
      exact hp.trans_le (by
        rw [←one_div]
        exact (div_le_one (zero_lt_one.trans pp')).mpr pp'.le)

lemma rho_tors {P} (ne : P ≠ 0) (ht : IsOfFinAddOrder P) :
    (p.val:ℝ)⁻¹ ≤ E.rho (.fin e) P ^ 4 := by
  by_contra! lt
  have h := E.rho_exact_deep e lt (addOrderOf P)
  rw [addOrderOf_nsmul_eq_zero,rho_zero] at h
  have unit := (World.fin e).v_nat_both _ ht.addOrderOf_pos.ne'
  have npos : 0 < (addOrderOf P:ℝ) := by exact_mod_cast ht.addOrderOf_pos
  have hvpos := (inv_pos.mpr npos).trans_le unit.2.1
  exact (mul_ne_zero hvpos.ne' (E.rho_pos (.fin e) ne).ne') h.symm

end OAI.NumberTheory.RankCircuits.EC.Model

end
end

-- OAI.NumberTheory.RankCircuits.EC.Relief

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable (E : Base) (w : World)

def relief : World → ℝ
  | .inf _ => 1
  | @World.fin p _ => if p ∈ E.bad then 1 else 0

def allow (t : ℝ) : ℝ := Real.exp (E.relief w * t)

def Clear (t : ℝ) (x : ℂ) : Prop := ∀ w : World, w.v x ≤ E.allow w t

structure TwoWay (t : ℝ) (x : ℂ) : Prop where
  ne : x ≠ 0
  clear : E.Clear t x
  inv_clear : E.Clear t x⁻¹

@[simp] lemma relief_inf (g) : E.relief (.inf g) = 1 := rfl

lemma relief_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.relief (.fin e) = if p ∈ E.bad then 1 else 0 := rfl

lemma relief_fin_cases {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    (E.relief (.fin e) = 1 ∧ p ∈ E.bad) ∨
    (E.relief (.fin e) = 0 ∧ p ∉ E.bad) := by rw [relief_fin]; split <;> simp_all

lemma relief_cases :
    E.relief w = 1 ∨ (E.relief w = 0 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf => exact .inl rfl
  | fin =>
    rw [relief_fin]; split
    · exact .inl rfl
    · exact .inr ⟨rfl,inferInstance⟩

lemma allow_cases (t) :
    (E.allow w t = Real.exp t ∧ E.relief w = 1) ∨
    (E.allow w t = 1 ∧ E.relief w = 0) := by
  rcases E.relief_cases w with h|⟨h,-⟩ <;> simp [allow,h]

@[simp] lemma allow_inf (g) (t) : E.allow (.inf g) t = Real.exp t := by simp [allow]

lemma allow_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (t) :
    E.allow (.fin e) t = if p ∈ E.bad then Real.exp t else 1 := by
  simp only [allow,relief_fin]; split <;> simp

lemma allow_pos (t) : 0 < E.allow w t := Real.exp_pos _

@[simp] lemma allow_zero : E.allow w 0 = 1 := by simp [allow]

lemma allow_add (s t) : E.allow w (s+t) = E.allow w s * E.allow w t := by
  simp only [allow,mul_add,Real.exp_add]

lemma allow_mono {s t} (h : s ≤ t) : E.allow w s ≤ E.allow w t := by
  have nn : 0 ≤ E.relief w := by
    rcases E.relief_cases w with h₁|⟨h₀,_⟩
    · rw [h₁]; exact zero_le_one
    · rw [h₀]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h nn)

lemma one_le_allow {t} (h : 0 ≤ t) : 1 ≤ E.allow w t := by
  simpa only [E.allow_zero w] using E.allow_mono w h

lemma loss_le_allow {r t} (ht : 0 ≤ t) (h : r ≤ Real.exp t) : OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w r ≤ E.allow w t := by
  cases w with
  | inf g => simpa only [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_inf,allow_inf] using h
  | fin e => rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_fin_pin]; exact E.one_le_allow (.fin e) ht

end OAI.NumberTheory.RankCircuits.EC.Base

end
end

-- OAI.NumberTheory.RankCircuits.EC.Coin

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E) (w : World)

lemma d_exp : (J.d:ℝ) ≤ Real.exp ((J.k:ℝ)^2) := by
  rw [d,Nat.cast_pow,sq,Real.exp_nat_mul]
  gcongr
  exact (show (E.ℓ:ℝ) ≤ (J.k:ℝ) by exact_mod_cast J.ell_le_k).trans
    (by linarith [Real.add_one_le_exp (J.k:ℝ)])

lemma full_exp : (J.fullN:ℝ) ≤ Real.exp ((J.k:ℝ)^3) := by
  rw [fullN]
  push_cast
  norm_num
  have hd : (32:ℝ) ≤ J.d := by
    exact_mod_cast (show 32 ≤ J.d from (by decide : 32 ≤ 100).trans J.d_large)
  have hk : (33:ℝ) ≤ J.k := by
    exact_mod_cast (show 33 ≤ J.k from (by decide : 33 ≤ 100).trans J.k_large)
  calc
    32 * (J.d:ℝ)^32 ≤ (J.d:ℝ) * (J.d:ℝ)^32 :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (J.d:ℝ)^33 := by ring
    _ ≤ (Real.exp ((J.k:ℝ)^2))^33 :=
      pow_le_pow_left₀ (by positivity) J.d_exp 33
    _ = Real.exp (33 * (J.k:ℝ)^2) := by rw [←Real.exp_nat_mul] <;> norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith only [mul_nonneg (sq_nonneg (J.k:ℝ)) (sub_nonneg.mpr hk)])

lemma clean_unit {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : p ∉ E.bad) :
    (World.fin e).v (J.fullN:ℂ) = 1 :=
  (World.v_nat_unit ..).mpr (p.prop.coprime_iff_not_dvd.mp (J.full_coprime hp))

def coin : ℝ := E.allow w ((J.k:ℝ)^3)

lemma coin_pow : J.coin w ^ 100 ≤ E.allow w ((J.k:ℝ)^4) := by
  have hk : (100:ℝ) ≤ J.k := by exact_mod_cast J.k_large
  have h3 : 0 ≤ (J.k:ℝ)^3 := by positivity
  have he : 100*(J.k:ℝ)^3 ≤ (J.k:ℝ)^4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) h3]
  have hr : 0 ≤ E.relief w := by
    rcases E.relief_cases w with h | ⟨h,_⟩ <;> simp [h]
  unfold coin Base.allow
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  calc
    _ = E.relief w * (100 * (J.k:ℝ)^3) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he hr

lemma one_le_coin : 1 ≤ J.coin w :=
  E.one_le_allow w (by positivity)

lemma coin_big (h : E.relief w = 1) : (J.fullN:ℝ) ≤ J.coin w := by
  simpa [coin,Base.allow,h] using J.full_exp

lemma d_le_full : J.d ≤ J.fullN :=
  Nat.le_of_dvd (NeZero.pos _) (J.d_dvd.trans J.main_dvd)

lemma slack_le : E.slack w ≤ J.coin w := by
  by_cases h : E.relief w = 1
  · have h2 : 2 ≤ J.fullN :=
      ((by decide : 2 ≤ 100).trans J.d_large).trans J.d_le_full
    have hC : E.Cgeo ≤ J.fullN :=
      E.Cgeo_le_C.trans (J.large.trans (J.k_lt_d.le.trans J.d_le_full))
    have h2R : (2:ℝ) ≤ J.fullN := by exact_mod_cast h2
    have hCR : (E.Cgeo:ℝ) ≤ J.fullN := by exact_mod_cast hC
    exact (E.slack_max w).trans ((max_le h2R hCR).trans (J.coin_big w h))
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      rw [E.relief_fin] at h
      have clean : p ∉ E.bad := mt (fun hb ↦ ite_eq_left hb) h
      rw [E.slack_good _ (E.clean_good p clean)]
      exact J.one_le_coin _

lemma loss_full : OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w J.fullN ≤ J.coin w :=
  E.loss_le_allow w (by positivity) J.full_exp

lemma loss_d : OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w J.d ≤ J.coin w := by
  cases w with
  | inf g =>
    rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_inf]
    have h := J.loss_full (.inf g)
    rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_inf] at h
    exact (show (J.d:ℝ) ≤ J.fullN by exact_mod_cast J.d_le_full).trans h
  | fin e =>
    rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_fin_pin]
    exact J.one_le_coin _

lemma coin_slack :
    E.slack w ≤ J.coin w ∧ 1 ≤ J.coin w :=
  ⟨J.slack_le w, J.one_le_coin w⟩

lemma two_v_full :
    w.v (J.fullN:ℂ) ≤ J.coin w ∧ 1 ≤ w.v (J.fullN:ℂ) * J.coin w := by
  by_cases h : E.relief w = 1
  · obtain ⟨hn1,hlo,hhi⟩ := w.v_nat_both J.fullN (NeZero.ne J.fullN)
    have hp : 0 < (J.fullN:ℝ) := zero_lt_one.trans_le hn1
    have hl : 1 ≤ w.v (J.fullN:ℂ) * (J.fullN:ℝ) :=
      (div_le_iff₀ hp).mp (by simpa only [one_div] using hlo)
    exact ⟨hhi.trans (J.coin_big w h),hl.trans
      (mul_le_mul_of_nonneg_left (J.coin_big w h) (w.v.nonneg _))⟩
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      have clean : p ∉ E.bad := fun hb => h (by rw [E.relief_fin,ite_eq_left hb])
      rw [J.clean_unit _ clean,one_mul]
      exact ⟨J.one_le_coin _,J.one_le_coin _⟩

variable {P Q : Pt}

lemma rho_grid (hp : P ∈ grid J.fullN) (hne : P ≠ 0) : 1 ≤ E.rho w P * J.coin w := by
  by_cases h : E.relief w = 1
  · simpa only [mul_comm] using
      (E.rho_grid w (NeZero.pos _) hp hne).trans
        (mul_le_mul_of_nonneg_right (J.coin_big w h) (E.rho_nonneg w P))
  · cases w with
    | inf => exact (h rfl).elim
    | @fin p e =>
      have clean : p ∉ E.bad := fun hb => h (by rw [E.relief_fin,ite_eq_left hb])
      rw [E.rho_grid_unit _ (J.clean_unit _ clean) hp hne,one_mul]
      exact J.one_le_coin _

lemma delta_grid (hp : P ∈ grid J.fullN) (hne : P ≠ 0) :
    1 ≤ E.delta w P * J.coin w ^ 2 := by
  have hc0 : 0 ≤ J.coin w := zero_le_one.trans (J.one_le_coin w)
  calc
    1 ≤ E.rho w P * J.coin w := J.rho_grid w hp hne
    _ ≤ (E.slack w * E.delta w P) * J.coin w :=
      mul_le_mul_of_nonneg_right (E.delta_compare w P).2 hc0
    _ ≤ (J.coin w * E.delta w P) * J.coin w :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (J.slack_le w) (E.delta_nonneg w P)) hc0
    _ = _ := by ring

lemma slope_grid (hp : P ∈ grid J.fullN) (hq : Q ∈ grid J.fullN) :
    w.v (E.T.slope P Q) ≤ J.coin w ^ 4 := by
  have hc0 : 0 ≤ J.coin w := zero_le_one.trans (J.one_le_coin w)
  rcases eq_or_ne P 0 with rfl|np
  · rw [Theta.slope_zero_left,map_zero]
    exact pow_nonneg hc0 _
  rcases eq_or_ne Q 0 with rfl|nq
  · rw [Theta.slope_zero,map_zero]
    exact pow_nonneg hc0 _
  rcases eq_or_ne (P+Q) 0 with e|ne
  · rw [E.T.slope_of_sum e,map_zero]
    exact pow_nonneg hc0 _
  have hcpos := zero_lt_one.trans_le (J.one_le_coin w)
  have hc2 := pow_pos hcpos 2
  have low {R} (hr : R ∈ grid J.fullN) (nr : R ≠ 0) :
      (J.coin w ^ 2)⁻¹ ≤ E.delta w R := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hc2).mpr (J.delta_grid w hr nr)
  have h := E.slope_three w np nq ne (inv_nonneg.mpr hc2.le)
      (low hp np) (low hq nq) (low ((grid _).add_mem hp hq) ne)
  rw [←div_eq_mul_inv] at h
  calc
    _ ≤ E.slack w^2 * J.coin w^2 := (div_le_iff₀ hc2).mp h
    _ ≤ J.coin w^2 * J.coin w^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack w)) (J.slack_le w) 2)
      (sq_nonneg _)
    _ = _ := by ring

lemma zeta_grid (hp : P ∈ grid J.fullN) : w.v (E.T.zeta P) ≤ J.coin w ^ 6 := by
  have e (n : ℕ) :
      ∑ i ∈ Finset.range n, E.T.slope (i • P) P = E.T.zeta (n • P) - n*E.T.zeta P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ,succ_nsmul,Theta.slope]; ring
  have bound := w.v_sum (Finset.range J.fullN) (fun i ↦ E.T.slope (i • P) P)
    (by positivity) (fun i _ ↦ J.slope_grid w ((grid _).nsmul_mem hp i) hp)
  rw [e,mem_grid.mp hp,Theta.zeta_zero,Finset.card_range,zero_sub,w.v.map_neg,map_mul] at bound
  have hc0 : 0 ≤ J.coin w := zero_le_one.trans (J.one_le_coin w)
  calc
    _ = 1 * w.v (E.T.zeta P) := by rw [one_mul]
    _ ≤ (w.v (J.fullN:ℂ) * J.coin w) * w.v (E.T.zeta P) :=
      mul_le_mul_of_nonneg_right (J.two_v_full w).2 (w.v.nonneg _)
    _ = J.coin w * (w.v (J.fullN:ℂ) * w.v (E.T.zeta P)) := by ring
    _ ≤ J.coin w * (w.loss J.fullN * J.coin w^4) :=
      mul_le_mul_of_nonneg_left bound hc0
    _ ≤ J.coin w * (J.coin w * J.coin w^4) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (J.loss_full w) (pow_nonneg hc0 _)) hc0
    _ = _ := by ring

lemma xy_grid (hp : P ∈ grid J.fullN) :
    w.v (E.T.x P) ≤ J.coin w ^ 5 ∧ w.v (E.T.y P) ≤ J.coin w ^ 11 := by
  have hc0 : 0 ≤ J.coin w := zero_le_one.trans (J.one_le_coin w)
  rcases eq_or_ne P 0 with rfl|ne
  · rw [Theta.x_zero,Theta.y_zero,map_zero]
    exact ⟨pow_nonneg hc0 _,pow_nonneg hc0 _⟩
  let d := E.delta w P
  let c := J.coin w
  let s := E.slack w
  let x := w.v (E.T.x P)
  let y := w.v (E.T.y P)
  have hd : 1 ≤ d*c^2 := J.delta_grid w hp ne
  have h2 : 1 ≤ (d*c^2)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hd 2
  have h3 : 1 ≤ (d*c^2)^3 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hd 3
  have hs0 : 0 ≤ s := zero_le_one.trans (E.one_le_slack w)
  have hcs : s ≤ c := J.slack_le w
  have hxy : d^2*x ≤ s ∧ d^3*y ≤ s^5 := E.delta_xy w P
  change x ≤ c^5 ∧ y ≤ c^11
  constructor
  · calc
      x = 1*x := by rw [one_mul]
      _ ≤ (d*c^2)^2*x := mul_le_mul_of_nonneg_right h2 (w.v.nonneg _)
      _ = c^4*(d^2*x) := by ring
      _ ≤ c^4*s := mul_le_mul_of_nonneg_left hxy.1 (pow_nonneg hc0 _)
      _ ≤ c^4*c := mul_le_mul_of_nonneg_left hcs (pow_nonneg hc0 _)
      _ = c^5 := by ring
  · calc
      y = 1*y := by rw [one_mul]
      _ ≤ (d*c^2)^3*y := mul_le_mul_of_nonneg_right h3 (w.v.nonneg _)
      _ = c^6*(d^3*y) := by ring
      _ ≤ c^6*s^5 := mul_le_mul_of_nonneg_left hxy.2 (pow_nonneg hc0 _)
      _ ≤ c^6*c^5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs0 hcs 5) (pow_nonneg hc0 _)
      _ = c^11 := by ring

lemma psi_grid {z u} (hp : pr u + pr z ∈ grid J.fullN) :
    w.v (E.T.psi z u) ≤ J.coin w := by
  rw [E.v_psi,E.logN_tors w (torsion_of_grid hp),Real.exp_zero,mul_one]
  exact (E.delta_le w _).trans (J.slack_le w)

lemma psi_lower {z u} (hp : pr u + pr z ∈ grid J.fullN) (ne : pr u + pr z ≠ 0) :
    1 ≤ w.v (E.T.psi z u) * J.coin w ^ 2 := by
  rw [E.v_psi,E.logN_tors w (torsion_of_grid hp)]
  simpa using J.delta_grid w hp ne

lemma zeta_clear (hp : P ∈ grid J.fullN) :
    E.Clear ((J.k:ℝ)^4) (E.T.zeta P) := by
  intro w
  exact (J.zeta_grid w hp).trans ((pow_le_pow_right₀
    (J.one_le_coin w) (by decide : 6 ≤ 100)).trans (J.coin_pow w))

lemma psi_clear {z u} (hp : pr u + pr z ∈ grid J.fullN) :
    E.Clear ((J.k:ℝ)^4) (E.T.psi z u) := by
  intro w
  have h : J.coin w ≤ J.coin w^100 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (J.one_le_coin w) (by decide : 1 ≤ 100)
  exact (J.psi_grid w hp).trans (h.trans (J.coin_pow w))

lemma psi_twoWay {z u} (hp : pr u + pr z ∈ grid J.fullN) (ne : pr u + pr z ≠ 0) :
    E.TwoWay ((J.k:ℝ)^4) (E.T.psi z u) := by
  have hne : E.T.psi z u ≠ 0 := (E.T.psi_eq_zero ..).not.mpr ne
  refine ⟨hne,J.psi_clear hp,?_⟩
  intro w
  rw [map_inv₀]
  have hv := w.v.pos hne
  have hlow : (w.v (E.T.psi z u))⁻¹ ≤ J.coin w^2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hv).mpr
    simpa only [mul_comm] using J.psi_lower w hp ne
  exact hlow.trans ((pow_le_pow_right₀
    (J.one_le_coin w) (by decide : 2 ≤ 100)).trans (J.coin_pow w))

lemma sigma_twoWay {z} (hp : pr z ∈ grid J.fullN) (ne : pr z ≠ 0) :
    E.TwoWay ((J.k:ℝ)^4) (E.T.sigma z) := by
  simpa using J.psi_twoWay (u := z) (z := 0) (by simpa) (by simpa)

end OAI.NumberTheory.RankCircuits.EC.Job

end
end

-- OAI.NumberTheory.RankCircuits.EC.Height

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable (E : Base)

lemma height_nonneg (P) : 0 ≤ E.height P := sq_nonneg _

lemma height_quad : Quadratic E.height := by
  intro P Q
  simp only [height,map_add,map_sub]
  exact parallelogram_law_with_norm ℝ (E.vec P) (E.vec Q)

@[simp] lemma height_zero : E.height 0 = 0 := E.height_quad.zero

@[simp] lemma height_neg (P) : E.height (-P) = E.height P := E.height_quad.neg _

lemma height_nsmul (n : ℕ) (P) : E.height (n • P) = n^2 * E.height P := E.height_quad.nsmul ..

lemma height_zsmul (n : ℤ) (P) : E.height (n • P) = n^2 * E.height P := E.height_quad.zsmul ..

lemma height_tors {P} (hp : IsOfFinAddOrder P) : E.height P = 0 := E.height_quad.tors hp

lemma height_add_tors (P) {Q} (hq : IsOfFinAddOrder Q) : E.height (P+Q) = E.height P :=
  E.height_quad.add_tors _ hq

lemma height_add_le (P Q) : E.height (P+Q) ≤ 2 * (E.height P + E.height Q) := by
  linarith only [E.height_quad P Q,E.height_nonneg (P-Q)]

lemma height_sub_le (P Q) : E.height (P-Q) ≤ 2 * (E.height P + E.height Q) := by
  linarith only [E.height_quad P Q,E.height_nonneg (P+Q)]

variable {n : ℕ} [NeZero n] {P : Pt}

lemma height_auto (g) (hp : P ∈ E.level n) :
    E.height (E.auto g P) = E.height P := by rw [height,height,E.vec_auto g hp]

lemma logN_inf (g) (hp : P ∈ E.level n) :
    E.logN (.inf g) P = E.height P := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero (R:=ℝ).mpr (NeZero.ne n)))
  rw [←E.logN_nsmul, ←E.height_nsmul]
  exact E.arch_seed _ _ hp

lemma logN_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : P ∈ E.level n) :
    E.logN (.fin e) P = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero (R:=ℝ).mpr (NeZero.ne n)))
  rw [←E.logN_nsmul, mul_zero]
  exact E.fin_seed _ _ hp

lemma logN_level (w : World) (hp : P ∈ E.level n) :
    Real.exp (E.logN w P) = OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w (Real.exp (E.height P)) := by
  cases w with
  | inf => rw [E.logN_inf _ hp,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_inf]
  | fin => rw [E.logN_fin _ hp,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_fin_pin,Real.exp_zero]

end OAI.NumberTheory.RankCircuits.EC.Base

end
end

-- OAI.NumberTheory.RankCircuits.EC.Clear

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable {E : Base} {r s : ℝ} {x y : ℂ}

lemma Clear.mono (h : E.Clear r x) (e : r ≤ s) : E.Clear s x :=
  fun w => (h w).trans (E.allow_mono w e)

lemma TwoWay.mono (h : E.TwoWay r x) (e : r ≤ s) : E.TwoWay s x :=
  ⟨h.ne, h.clear.mono e, h.inv_clear.mono e⟩

lemma twoWay_iff :
    E.TwoWay r x ↔ ∀ w : World, (E.allow w r)⁻¹ ≤ w.v x ∧ w.v x ≤ E.allow w r := by
  constructor
  · intro h w
    refine ⟨?_, h.clear w⟩
    rw [inv_le_comm₀ (E.allow_pos _ _) (w.v.pos h.ne), ← map_inv₀]
    exact h.inv_clear w
  · intro h
    have pos (w : World) : 0 < w.v x :=
      (inv_pos.mpr (E.allow_pos _ _)).trans_le (h w).1
    refine ⟨?_, fun w => (h w).2, fun w => ?_⟩
    · intro hz
      specialize pos (.inf 1)
      simp [hz] at pos
    · rw [map_inv₀, inv_le_comm₀ (pos w) (E.allow_pos _ _)]
      exact (h w).1

lemma TwoWay.unit (h : E.TwoWay r x) {p : Nat.Primes} (hp : p ∉ E.bad)
    (e : ℂ ≃+* Cp p) : ‖e x‖ = 1 := by
  have a := twoWay_iff.mp h (.fin e)
  rw [allow_fin, ite_eq_right hp, inv_one] at a
  exact le_antisymm a.2 a.1

lemma Clear.neg (h : E.Clear r x) : E.Clear r (-x) := by
  intro w; simpa using h w

lemma TwoWay.neg (h : E.TwoWay r x) : E.TwoWay r (-x) := by
  simpa [twoWay_iff] using h

lemma Clear.one (E : Base) : E.Clear 0 1 := by intro w; simp

lemma TwoWay.one (E : Base) : E.TwoWay 0 1 := by simp [twoWay_iff]

lemma Clear.mul (h : E.Clear r x) (g : E.Clear s y) : E.Clear (r+s) (x*y) := by
  intro w
  rw [map_mul, allow_add]
  exact mul_le_mul (h w) (g w) (w.v.nonneg _) (E.allow_pos _ _).le

lemma TwoWay.mul (h : E.TwoWay r x) (g : E.TwoWay s y) : E.TwoWay (r+s) (x*y) :=
  ⟨mul_ne_zero h.ne g.ne, h.clear.mul g.clear, by rw [mul_inv]; exact h.inv_clear.mul g.inv_clear⟩

lemma TwoWay.inv (h : E.TwoWay r x) : E.TwoWay r x⁻¹ :=
  ⟨inv_ne_zero h.ne, h.inv_clear, by simpa using h.clear⟩

lemma TwoWay.div (h : E.TwoWay r x) (g : E.TwoWay s y) : E.TwoWay (r+s) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

lemma Clear.add (h : E.Clear r x) (g : E.Clear r y) : E.Clear (1+r) (x+y) := by
  intro w
  rw [allow_add]
  refine (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_add w _ _).trans (mul_le_mul ?_ (max_le (h w) (g w))
    ((w.v.nonneg _).trans (le_max_left _ _)) (E.allow_pos _ _).le)
  exact E.loss_le_allow w zero_le_one (by linarith [Real.add_one_le_exp 1])

lemma Clear.pow (h : E.Clear r x) (n : ℕ) : E.Clear (n * r) (x ^ n) := by
  induction n with
  | zero => simpa using Clear.one E
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

lemma TwoWay.pow (h : E.TwoWay r x) (n : ℕ) : E.TwoWay (n * r) (x ^ n) :=
  ⟨pow_ne_zero _ h.ne, h.clear.pow _, by rw [← inv_pow]; exact h.inv_clear.pow _⟩

lemma twoWay_zero_iff : E.TwoWay 0 x ↔ ∀ w : World, w.v x = 1 := by
  simp [twoWay_iff, le_antisymm_iff, and_comm]

lemma twoWay_roots (E : Base) {x : ℂ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    E.TwoWay 0 x := by
  rw [twoWay_zero_iff]
  intro w
  apply (pow_left_inj₀ (w.v.nonneg x) zero_le_one hn).mp
  rw [← map_pow, h, map_one, one_pow]

lemma twoWay_phase (E : Base) (x y) : E.TwoWay 0 (phase x y) := by
  simp [twoWay_zero_iff]

end OAI.NumberTheory.RankCircuits.EC.Base

end
end

-- OAI.NumberTheory.RankCircuits.Place.Basic

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  simpa using norm_algebraMap (Cp p) (x : Padic p.val)

lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_p (p : Nat.Primes) : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ :=
  (cp_norm_nat ..).trans Padic.norm_p

lemma cp_norm_nat_lt {x : ℕ} : ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

lemma cp_norm_nat_unit {x : ℕ} : ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

lemma cp_norm_int_unit {x : ℤ} : ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]

def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) := {
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp, add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by
    show ‖_‖ ≤ 1
    rw [norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  neg_mem' {x} hx := by simpa using hx
  mem_or_inv_mem' x := by
    show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀
}

omit [NumberField K] in
lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by

  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

lemma rat_integer {x : ℚ} (hx : ∀ p : Nat.Primes, ‖(x : Cp p)‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = x := by
  suffices x.den = 1 from ⟨_, by simpa [this] using (Rat.den_mul_eq_num x).symm⟩
  by_contra ne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  let p : Nat.Primes := ⟨q,hq⟩
  have hn : ¬ q ∣ x.num.natAbs := hq.coprime_iff_not_dvd.mp
    (x.reduced.symm.of_dvd_left hd)
  have eq := congrArg (fun z : ℚ => ‖(z : Cp p)‖) (Rat.den_mul_eq_num x)
  push_cast at eq
  have : ‖(x.num : Cp p)‖ = 1 := cp_norm_int_unit.mpr (by rw [← Int.dvd_natAbs]; exact_mod_cast hn)
  rw [norm_mul, this] at eq
  exact ne_of_lt (OAI.OrderedMultiplication.mul_lt_one_of_left_lt (norm_nonneg _) (cp_norm_nat_lt.mpr hd) (hx p)) eq

open Polynomial

lemma integral_of_fin {x : K} (hx : ∀ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ ≤ 1) :
    IsIntegral ℤ x := by
  classical
  have hm := minpoly.monic (IsIntegral.of_finite ℚ x)
  suffices minpoly ℚ x ∈ lifts (algebraMap ℤ ℚ) by
    obtain ⟨P,hP⟩ := (mem_lifts _).mp this
    refine ⟨P, monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP.symm ▸ hm), ?_⟩
    show aeval x P = 0
    rw [← aeval_map_algebraMap ℚ, hP, minpoly.aeval]
  rw [lifts_iff_coeff_lifts]
  intro n
  apply rat_integer
  intro p
  let R := cpInt p
  suffices h : (minpoly ℚ x).map (algebraMap ℚ (Cp p)) ∈ lifts (algebraMap R (Cp p)) by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp h n
    rw [coeff_map, eq_ratCast] at hc
    rw [← hc]
    exact c.2
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
  apply Multiset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _)
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
  have : z ∈ (minpoly ℚ x).rootSet (Cp p) := by simpa [rootSet_def] using hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
  obtain ⟨v,rfl⟩ := this
  exact ⟨X - C (⟨_,hx p v⟩ : R), by simp⟩

open Filter

def finPlaces (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma fun _ => Finset.univ

@[simp] lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ finPlaces K s ↔ v.1 ∈ s := by simp [finPlaces]

lemma cofinite_finPlace (P : FinPlace K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v, P ⟨p,v⟩ := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    apply (h.image Sigma.fst).subset
    intro p hp
    obtain ⟨v,hv⟩ := not_forall.mp hp
    exact ⟨⟨p,v⟩,hv,rfl⟩
  · intro h
    apply (finPlaces K h.toFinset).finite_toSet.subset
    rintro ⟨p,v⟩ hp
    simp
    exact ⟨v,hp⟩

lemma cofinite_place (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Place.fin.inj) |>.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  apply ((Set.finite_range Place.arch).union (h.image Place.fin)).subset
  rintro (σ|v) hv
  · exact .inl ⟨σ,rfl⟩
  · exact .inr ⟨v,hv,rfl⟩

lemma integral_multiple (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple

lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p in cofinite, ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ p in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨p.prop,h,hn⟩)

lemma cofinite_abs_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n*x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  simpa [hu, norm_mul] using h

lemma cofinite_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abs x = 1 := by
  filter_upwards [cofinite_abs_le_one x, cofinite_abs_le_one x⁻¹] with v h hi
  exact h.antisymm (by rwa [map_inv₀, inv_le_one₀ (v.abs.pos hx)] at hi)

lemma cofinite_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abs x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  filter_upwards [cofinite_abs_eq_one h] with v hv
  simp [hv]

variable {f g : Place K → ℝ}

lemma psum_add (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0) :
    psum (fun v => f v + g v) = psum f + psum g := by
  rw [psum, finsum_add_distrib hf hg, add_div]; rfl

lemma psum_nonneg (hf : ∀ v, 0 ≤ f v) : 0 ≤ psum f :=
  div_nonneg (finsum_nonneg hf) (by positivity)

lemma psum_mono (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (h : ∀ v, f v ≤ g v) : psum f ≤ psum g := by
  rw [psum, psum, ← sub_nonneg, ← sub_div, ← finsum_sub_distrib hg hf]
  exact psum_nonneg (f := fun v => g v - f v) fun v => sub_nonneg.mpr (h v)

lemma psum_finite_basic (s : Finset (FinPlace K))
    (hf : ∀ v, v ∉ s → f (.fin v) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v)) / finrank ℚ K := by
  let a : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩
  have hd : Disjoint (Finset.univ.map a) (s.map b) := by
    simp [Finset.disjoint_left, a, b]
  rw [psum, finsum_eq_sum_of_support_subset f
      (s := Finset.disjUnion _ _ hd),
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  · rfl
  · rintro (σ|v) h
    · exact Finset.mem_disjUnion.mpr (.inl (Finset.mem_map.mpr ⟨σ,Finset.mem_univ _,rfl⟩))
    · have hv : v ∈ s := by_contradiction fun h' => h (hf v h')
      exact Finset.mem_disjUnion.mpr (.inr (Finset.mem_map.mpr ⟨v,hv,rfl⟩))

lemma psum_finite (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [psum_finite_basic (finPlaces K s), Finset.sum_sigma']
  · rfl
  · intro v hv; exact hf _ (by simpa using hv) _

end OAI.NumberTheory.RankCircuits

end
end

-- OAI.NumberTheory.RankCircuits.Place.Product

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

lemma prod_embeddings (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∏ v : K →+* F, v x = (Algebra.norm ℚ x : F) := by
  rw [← eq_ratCast (algebraMap ℚ F), Algebra.norm_eq_prod_embeddings]
  exact (RingHom.equivRatAlgHom K F).prod_comp fun v => v x

lemma sum_log_norm_embeddings (F : Type*) [NormedField F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∑ v : K →+* F, log ‖v x‖ = log ‖(Algebra.norm ℚ x : F)‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← prod_embeddings, norm_prod, log_prod]
  exact fun v _ => norm_ne_zero_iff.mpr ((map_ne_zero v).mpr hx)

private def adel (x : ℚ) : ℝ := log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖

lemma cofinite_rat_log (x : ℚ) : ∀ᶠ p in cofinite, log ‖(x : Cp p)‖ = 0 := by
  filter_upwards [(cofinite_finPlace _).mp ((cofinite_place _).mp (cofinite_log x))]
    with p hp
  simpa [Algebra.algebraMap_eq_smul_one] using hp (Rat.castHom _)

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x*y) = adel x + adel y := by
  have h p : log ‖((x*y:ℚ):Cp p)‖ = log ‖(x:Cp p)‖ + log ‖(y:Cp p)‖ := by
    rw [Rat.cast_mul, norm_mul, log_mul] <;> simp [hx,hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, log_mul] <;> try simp [hx,hy]
  ring

private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero | one => simp [adel]
  | prime q hq =>
    simp only [adel, Rat.cast_natCast]
    rw [finsum_eq_single _ ⟨q,hq⟩]
    · rw [cp_norm_p (p:=⟨q,hq⟩)]
      simp
    · intro p hp
      rw [cp_norm_nat_unit.mpr, log_one]
      exact fun h => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop hq).mp h))
  | mul a b ha hb =>
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all [adel_mul]

private lemma adel_int (n : ℤ) : adel n = 0 := by
  cases n with
  | ofNat k => simpa using adel_nat k
  | negSucc k =>
    have h (x : ℚ) : adel (-x) = adel x := by simp [adel]
    change adel (↑(- (k+1 : ℕ) : ℤ)) = 0
    rw [Int.cast_neg, h, Int.cast_natCast, adel_nat]

lemma rat_product_formula (x : ℚ) : log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := adel_mul (by exact_mod_cast x.den_ne_zero) hx (x := x.den)
  rw [x.den_mul_eq_num, adel_nat, adel_int, zero_add] at h
  exact h.symm

lemma psum_split {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ᶠ p, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [cofinite_place, cofinite_finPlace, eventually_cofinite] at hf
  have h p (hp : p ∉ hf.toFinset) : ∀ v, f (.fin ⟨p,v⟩) = 0 := by simpa using hp
  rw [psum_finite hf.toFinset h, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  intro p hp
  exact by_contradiction fun hn => hp (Finset.sum_eq_zero fun v _ => h p hn v)

lemma psum_log (x : K) : psum (fun v => log (v.abs x)) = 0 := by
  rw [psum_split (cofinite_log x)]

  simp -implicitDefEqProofs only [Place.arch_abs, Place.fin_abs, sum_log_norm_embeddings]
  rw [Complex.norm_ratCast, rat_product_formula, zero_div]

lemma finsum_log (x : K) : ∑ᶠ v : Place K, log (v.abs x) = 0 := by
  simpa [psum, Module.finrank_pos.ne'] using psum_log x

end OAI.NumberTheory.RankCircuits

end
end
-- OAI.NumberTheory.RankCircuits.Place.Divisor

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w : Place K}, v.abs = w.abs → val v = val w
  realized : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = exp (val (.fin v))

namespace Divisor

section

omit [NumberField K]

instance : CoeFun (Divisor K) fun _ => Place K → ℝ := ⟨val⟩

lemma injective : Function.Injective (α := Divisor K) val := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

lemma ext {a b : Divisor K} (h : ∀ v, a v = b v) : a = b :=
  injective (funext h)

instance : Zero (Divisor K) := ⟨{
  val := fun _ => 0
  cofinite := by simp
  consistent := by simp
  realized := fun _ => ⟨1, by simp⟩
}⟩

instance : Add (Divisor K) := ⟨fun a b => {
  val := fun v => a v + b v
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    obtain ⟨y,hy⟩ := b.realized v
    exact ⟨x*y, by rw [map_mul, norm_mul, hx, hy, exp_add]⟩
}⟩

instance : Neg (Divisor K) := ⟨fun a => {
  val := fun v => -a v
  cofinite := by simpa using a.cofinite
  consistent := by intro _ _ h; rw [a.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    exact ⟨x⁻¹, by rw [map_inv₀, norm_inv, hx, exp_neg]⟩
}⟩

variable (a b : Divisor K) (v : Place K)

@[simp] lemma zero_apply : (0 : Divisor K) v = 0 := rfl

@[simp] lemma add_apply : (a+b) v = a v + b v := rfl

@[simp] lemma neg_apply : (-a) v = -a v := rfl

instance : AddCommGroup (Divisor K) := {
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add := by intros; apply Divisor.ext; intro; simp, add_zero := by intros; apply Divisor.ext; intro; simp, add_assoc := by intros; apply Divisor.ext; intro; simp [add_assoc], add_comm := by intros; apply Divisor.ext; intro; simp [add_comm]
  neg_add_cancel := by intros; apply Divisor.ext; intro; simp
}

def eval (v : Place K) : Divisor K →+ ℝ where
  toFun a := a v
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma eval_apply : eval v a = a v := rfl

@[simp] lemma sub_apply : (a-b) v = a v - b v := map_sub (eval v) a b

@[simp] lemma nsmul_apply (n : ℕ) : (n • a) v = n • a v := map_nsmul (eval v) n a

@[simp] lemma zsmul_apply (n : ℤ) : (n • a) v = n • a v := map_zsmul (eval v) n a

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := map_sum (eval v) f s

instance : LE (Divisor K) := ⟨fun a b => a.val ≤ b.val⟩

instance : LT (Divisor K) := ⟨fun a b => a.val < b.val⟩

instance : Max (Divisor K) := ⟨fun a b => {
  val := fun v => max (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases max_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Min (Divisor K) := ⟨fun a b => {
  val := fun v => min (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases min_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Lattice (Divisor K) :=
  injective.lattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid (Divisor K) :=
  Function.Injective.isOrderedAddMonoid val (fun _ _ => rfl) .rfl

lemma le_iff : a ≤ b ↔ ∀ v, a v ≤ b v := .rfl

@[simp] lemma sup_apply : (a ⊔ b) v = max (a v) (b v) := rfl

@[simp] lemma inf_apply : (a ⊓ b) v = min (a v) (b v) := rfl

lemma arch_fin_ne (σ : Arch K) (w : FinPlace K) :
    (Place.arch σ).abs ≠ (Place.fin w).abs := by
  intro h
  have : (w.1.val : ℝ) = (w.1.val : ℝ)⁻¹ := by
    simpa [cp_norm_p] using congr($h (w.1.val : K))
  have hgt : (1:ℝ) < w.1.val := by exact_mod_cast w.1.prop.one_lt
  exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' this

def Cost (a : Divisor K) (x : K) := ∀ v : Place K, v.abs x ≤ exp (a v)

@[simp] lemma cost_zero : a.Cost 0 := fun v => by rw [map_zero]; positivity

@[simp] lemma cost_neg {x : K} : a.Cost (-x) ↔ a.Cost x := by simp [Cost]

lemma Cost.mono {a b : Divisor K} {x : K} (h : a.Cost x) (hle : a ≤ b) :
    b.Cost x := fun v => (h v).trans (exp_le_exp.mpr (hle v))

lemma Cost.mul {a b : Divisor K} {x y : K} (hx : a.Cost x) (hy : b.Cost y) :
    (a+b).Cost (x*y) := by
  intro v
  rw [map_mul, add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) (v.abs.nonneg _) (exp_pos _).le

end

def degree : Divisor K →+ ℝ where
  toFun a := psum a
  map_zero' := by simp [psum]
  map_add' a b := psum_add a.cofinite b.cofinite

def deg (a : Divisor K) : ℝ := degree a

lemma deg_def (a : Divisor K) : a.deg = psum a := rfl

@[simp] lemma degree_apply (a : Divisor K) : degree a = a.deg := rfl

@[simp] lemma deg_zero : (0 : Divisor K).deg = 0 := map_zero degree

@[simp] lemma deg_add (a b : Divisor K) : (a+b).deg = a.deg + b.deg := map_add degree a b

@[simp] lemma deg_neg (a : Divisor K) : (-a).deg = -a.deg := map_neg degree a

@[simp] lemma deg_sub (a b : Divisor K) : (a-b).deg = a.deg - b.deg := map_sub degree a b

@[simp] lemma deg_sum {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := map_sum degree f s

lemma deg_mono : Monotone (deg (K := K)) :=
  fun a b h => psum_mono a.cofinite b.cofinite h

def prin (x : K) : Divisor K where
  val v := log (v.abs x)
  cofinite := cofinite_log x
  consistent := by intro _ _ h; rw [h]
  realized v := by
    by_cases h : x = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨x, (exp_log ((Place.fin v).abs.pos h)).symm⟩

lemma prin_apply (x : K) (v : Place K) : prin x v = log (v.abs x) := rfl

@[simp] lemma prin_zero : prin (0:K) = 0 := by apply Divisor.ext; intro; simp [prin_apply]

@[simp] lemma prin_one : prin (1:K) = 0 := by apply Divisor.ext; intro; simp [prin_apply]

@[simp] lemma prin_neg (x : K) : prin (-x) = prin x := by apply Divisor.ext; intro; simp [prin_apply]

@[simp] lemma prin_inv (x : K) : prin (x⁻¹) = -prin x := by apply Divisor.ext; intro; simp [prin_apply]

@[simp] lemma prin_pow (x : K) (n : ℕ) : prin (x^n) = n • prin x := by
  apply Divisor.ext; intro; simp [prin_apply, log_pow]

lemma prin_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : prin (x*y) = prin x + prin y := by
  apply Divisor.ext; intro v
  rw [prin_apply, map_mul, log_mul (v.abs.pos hx).ne' (v.abs.pos hy).ne']
  rfl

lemma cost_iff {a : Divisor K} {x : K} (hx : x ≠ 0) : a.Cost x ↔ prin x ≤ a :=
  forall_congr' fun v => (log_le_iff_le_exp (v.abs.pos hx)).symm

lemma cost_prin (x : K) : (prin x).Cost x := by
  classical
  exact if hx : x = 0 then by simp [hx] else (cost_iff hx).mpr le_rfl

@[simp] lemma deg_prin (x : K) : (prin x).deg = 0 := psum_log x

lemma Cost.deg_nonneg {a : Divisor K} {x : K} (h : a.Cost x) (hx : x ≠ 0) : 0 ≤ a.deg := by
  simpa using deg_mono ((cost_iff hx).mp h)

def arch' (r : ℝ) : Divisor K where
  val
    | .arch _ => r
    | .fin _ => 0
  cofinite := (cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  consistent := by
    rintro (σ|v) (τ|w) h
    · rfl
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · rfl
  realized _ := ⟨1, by simp⟩

def arch : ℝ →+ Divisor K where
  toFun := arch'
  map_zero' := by apply Divisor.ext; intro v; cases v <;> rfl
  map_add' x y := by apply Divisor.ext; intro v; cases v <;> simp [arch']

@[simp] lemma arch_arch (r : ℝ) (σ : Arch K) : arch r (.arch σ) = r := rfl

@[simp] lemma arch_fin (r : ℝ) (v : FinPlace K) : arch r (.fin v) = 0 := rfl

lemma arch_mono : Monotone (arch (K := K)) := by
  intro x y h v
  cases v <;> simp [h]

@[simp] lemma deg_arch (r : ℝ) : (arch (K := K) r).deg = r := by
  rw [deg_def, psum_finite ∅ (by simp)]
  simp [Arch, Embeddings.card, Module.finrank_pos.ne']

lemma cost_arch {r : ℝ} {x : K} :
    (arch r).Cost x ↔ IsIntegral ℤ x ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r := by
  constructor
  · intro h
    exact ⟨integral_of_fin fun p v => by simpa using h (.fin ⟨p,v⟩), fun σ => h (.arch σ)⟩
  · rintro ⟨hx,h⟩ (σ|v)
    · exact h σ
    · simpa using! finEmb_norm_le_one v.2 ⟨x,hx⟩

lemma cost_sum {a : Divisor K} {ι : Type*} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, a.Cost (x i)) :
    (a + arch (log s.card)).Cost (∑ i ∈ s, x i) := by
  rcases Finset.eq_empty_or_nonempty s with rfl|hne
  · simp
  rintro (σ|v)
  · rw [add_apply, arch_arch, Place.arch_abs, map_sum, exp_add, exp_log (by exact_mod_cast hne.card_pos)]
    refine (norm_sum_le ..).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => hx i hi (.arch σ)
  · rw [add_apply, arch_fin, add_zero, Place.fin_abs, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun i hi =>
      (Place.fin_abs v _).ge.trans (hx i hi (.fin v))

lemma Cost.add {a : Divisor K} {x y : K} (hx : a.Cost x) (hy : a.Cost y) :
    (a + arch (log 2)).Cost (x+y) := by
  simpa using cost_sum Finset.univ ![x,y] (by intro i _; fin_cases i <;> assumption)

def bill (x : K) : Divisor K := prin x ⊔ 0

lemma bill_nonneg (x : K) : 0 ≤ bill x := le_sup_right

lemma cost_bill (x : K) : (bill x).Cost x := (cost_prin x).mono le_sup_left

lemma Cost.bill_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    bill x ≤ a := by
  refine sup_le ?_ ha
  by_cases hx : x = 0
  · simpa [hx] using ha
  exact (cost_iff hx).mp h

@[simp] lemma bill_zero : bill (0:K) = 0 := by simp [bill]

@[simp] lemma bill_one : bill (1:K) = 0 := by simp [bill]

@[simp] lemma bill_neg (x : K) : bill (-x) = bill x := by simp [bill]

lemma bill_inv (x : K) : bill x⁻¹ = bill x - prin x := by
  apply Divisor.ext; intro v
  simp [bill]
  rcases le_total (prin x v) 0 with h|h <;> simp [h]

@[simp] lemma bill_pow (x : K) (n : ℕ) : bill (x^n) = n • bill x := by
  apply Divisor.ext; intro v
  simp [bill, nsmul_eq_mul, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

lemma bill_mul_le (x y : K) : bill (x*y) ≤ bill x + bill y :=
  ((cost_bill x).mul (cost_bill y)).bill_le (add_nonneg (bill_nonneg x) (bill_nonneg y))

lemma bill_apply (x : K) (v : Place K) : bill x v = posLog (v.abs x) := by
  simp [bill, prin_apply, posLog, max_comm]

lemma ht_eq (x : K) : ht x = (bill x).deg := by simp only [ht, ← bill_apply, deg_def]

lemma Cost.ht_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    ht x ≤ a.deg := by
  rw [ht_eq]; exact deg_mono (h.bill_le ha)

end Divisor

open Divisor

lemma ht_nonneg (x : K) : 0 ≤ ht x :=
  psum_nonneg fun _ => posLog_nonneg

@[simp] lemma ht_zero : ht (0:K) = 0 := by simp [ht_eq]

@[simp] lemma ht_one : ht (1:K) = 0 := by simp [ht_eq]

@[simp] lemma ht_neg (x : K) : ht (-x) = ht x := by simp [ht_eq]

@[simp] lemma ht_inv (x : K) : ht x⁻¹ = ht x := by simp [ht_eq, bill_inv]

@[simp] lemma ht_pow (x : K) (n : ℕ) : ht (x^n) = n * ht x := by
  rw [ht_eq, ht_eq, bill_pow, ← nsmul_eq_mul]
  exact map_nsmul degree _ _

lemma ht_mul_le (x y : K) : ht (x*y) ≤ ht x + ht y := by
  simpa [ht_eq] using deg_mono (bill_mul_le x y)

lemma ht_div_le (x y : K) : ht (x/y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using ht_mul_le x y⁻¹

lemma Divisor.log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n with _|n
  · simp
  · exact log_nonneg (by exact_mod_cast Nat.succ_pos n)

lemma ht_sum_le {ι : Type*} (s : Finset ι) (x : ι → K) :
    ht (∑ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) + log s.card := by
  have h i (hi : i ∈ s) : (∑ j ∈ s, bill (x j)).Cost (x i) :=
    (cost_bill _).mono (Finset.single_le_sum (fun j _ => bill_nonneg (x j)) hi)
  have h' := (cost_sum s x h).ht_le (add_nonneg (Finset.sum_nonneg fun _ _ => bill_nonneg _)
    (by simpa using arch_mono (K:=K) (log_nat_nonneg s.card)))
  simpa [ht_eq] using h'

lemma ht_add_le (x y : K) : ht (x+y) ≤ ht x + ht y + log 2 := by
  simpa using ht_sum_le Finset.univ ![x,y]

lemma ht_sub_le (x y : K) : ht (x-y) ≤ ht x + ht y + log 2 := by
  simpa [sub_eq_add_neg] using ht_add_le x (-y)

lemma Divisor.bill_natCast (n : ℕ) : bill (n:K) = arch (log n) := by
  apply Divisor.ext; intro v
  cases v with
  | arch σ => simp [bill, prin_apply, log_nat_nonneg]
  | fin v =>
    rw [bill_apply, Place.fin_abs, arch_fin]
    apply max_eq_left
    exact log_nonpos (norm_nonneg _)
      (by simpa using finEmb_norm_le_one v.2 n)

lemma ht_natCast (n : ℕ) : ht (n:K) = log n := by simp [ht_eq, bill_natCast]

lemma ht_intCast (n : ℤ) : ht (n:K) = log n := by
  cases n with
  | ofNat => simpa using ht_natCast _
  | negSucc n =>
    rw [Int.negSucc_eq, Int.cast_neg, ht_neg, Int.cast_neg, log_neg_eq_log]
    exact_mod_cast ht_natCast (K:=K) (n+1)

end OAI.NumberTheory.RankCircuits

end
end

-- OAI.NumberTheory.RankCircuits.EC.Reserve

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Divisor Real

variable {E : Env} (J : Job E)

def reserve : Divisor J.K :=
  Divisor.arch 1 + ∑ p ∈ E.bad, bill ((p.val : J.K)⁻¹ ^ 2)

lemma reserve_nonneg : 0 ≤ J.reserve := by
  unfold reserve
  exact add_nonneg
    (by simpa using arch_mono (K:=J.K) (zero_le_one' ℝ))
    (Finset.sum_nonneg fun _ _ => bill_nonneg _)

lemma reserve_deg : J.reserve.deg ≤ 1 + 2 * (E.C : ℝ)^2 := by
  simp only [reserve, deg_add, deg_arch, deg_sum, ← ht_eq, ht_pow, ht_inv, ht_natCast,
    Nat.cast_ofNat]
  gcongr 1 + ?_
  calc
    _ ≤ ∑ _ ∈ E.bad, 2 * (E.C : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      gcongr
      exact (log_le_self (by positivity)).trans (by exact_mod_cast E.bad_le p hp)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, sq, mul_left_comm (2:ℝ)]
      gcongr
      have := E.C_dom
      exact_mod_cast show E.bad.card ≤ E.C from by omega

lemma reserve_arch (σ : Arch J.K) : J.reserve (.arch σ) = 1 := by
  simp only [reserve, Divisor.add_apply, arch_arch, Divisor.sum_apply]
  rw [Finset.sum_eq_zero, add_zero]
  intro p _
  rw [bill_pow]
  simp [bill_inv, bill_natCast, prin_apply]

lemma reserve_fin (p : Nat.Primes) (e : FinEmb J.K p) :
    J.reserve (.fin ⟨p,e⟩) = if p ∈ E.bad then 2 * log p.val else 0 := by
  simp only [reserve, Divisor.add_apply, arch_fin, Divisor.sum_apply, zero_add]
  classical
  conv_rhs =>
    rw [← Finset.sum_ite_eq' E.bad p (fun q => 2 * log q.val)]
  apply Finset.sum_congr rfl
  intro q _
  split
  · rename_i eq; subst q
    rw [bill_pow]
    simp [bill_inv, bill_natCast, prin_apply, cp_norm_p]
  · rename_i ne
    have h : ¬p.val ∣ q.val := by
      rw [Nat.prime_dvd_prime_iff_eq p.prop q.prop]
      exact fun he => ne (Subtype.ext he.symm)
    rw [bill_pow]
    simp [bill_inv, bill_natCast, prin_apply, cp_norm_nat_unit.mpr h]

def world : Place J.K → World
  | .arch σ => .inf (J.arch σ)
  | .fin ⟨_,e⟩ => .fin (J.fin e)

lemma world_v (v : Place J.K) (x : J.K) :
    (J.world v).v (J.incl x) = v.abs x := by
  rcases v with σ | ⟨p,e⟩
  · exact congrArg (fun y : ℂ => ‖y‖) (J.arch_incl σ x)
  · exact congrArg _ (J.fin_incl e x)

lemma reserve_cover (v : Place J.K) : E.relief (J.world v) ≤ J.reserve v := by
  rcases v with σ|⟨p,e⟩
  · rw [reserve_arch]; exact le_rfl
  · rw [world, Base.relief_fin, reserve_fin]
    split
    · have : Real.log 2 ≤ Real.log p.val :=
        Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
      linarith [Real.log_two_gt_d9]
    · exact le_rfl

lemma reserve_allow (v : Place J.K) (n : ℕ) :
    E.allow (J.world v) n ≤ Real.exp ((n • J.reserve) v) := by
  rw [Base.allow, Divisor.nsmul_apply, nsmul_eq_mul, mul_comm _ (n:ℝ)]
  gcongr; apply J.reserve_cover

lemma reserve_cost {n : ℕ} {x : J.K} (h : E.Clear n (J.incl x)) :
    (n • J.reserve).Cost x := by
  intro v
  rw [← world_v]
  exact (h _).trans (J.reserve_allow _ _)

end OAI.NumberTheory.RankCircuits.EC.Job

end
end

-- OAI.NumberTheory.RankCircuits.EC.Postage

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Real

variable {E : Env} (J : Job E)

def postage (t : ℝ) : Divisor J.K :=
  Divisor.arch t + (J.k^4) • J.reserve

structure Stamp (t : ℝ) (x : J.K) : Prop where
  cost : (J.postage t).Cost x
  ne : x ≠ 0
  unit : ∀ {p}, J.Test p → ∀ e : FinEmb J.K p, ‖e x‖ = 1

lemma arch_le_postage (t) : Divisor.arch t ≤ J.postage t :=
  le_add_of_nonneg_right (nsmul_nonneg J.reserve_nonneg _)

lemma postage_nonneg {t} (ht : 0 ≤ t) : 0 ≤ J.postage t := by
  rw [← map_zero Divisor.arch]
  exact (Divisor.arch_mono ht).trans (J.arch_le_postage t)

lemma postage_mono : Monotone J.postage :=
  fun _ _ h ↦ add_le_add (Divisor.arch_mono h) le_rfl

lemma postage_deg (t) : (J.postage t).deg ≤ t + (J.k:ℝ)^7 := by
  have e := map_nsmul Divisor.degree (J.k^4) J.reserve
  simp only [Divisor.degree_apply,nsmul_eq_mul,Nat.cast_pow] at e
  rw [postage,Divisor.deg_add,Divisor.deg_arch,e]
  rw [add_le_add_iff_left]
  have e : J.reserve.deg ≤ 3 * (E.C:ℝ)^2 := by
    nlinarith [show (1:ℝ) ≤ E.C by exact_mod_cast E.C_pos, J.reserve_deg]
  have hc : (E.C : ℝ) ≤ J.k := by exact_mod_cast J.large
  have hk : (3 : ℝ) ≤ J.k := by exact_mod_cast (le_trans (by decide : 3 ≤ 100) J.k_large)
  calc
    _ ≤ (J.k:ℝ)^4 * (3 * (E.C:ℝ)^2) := mul_le_mul_of_nonneg_left e (by positivity)
    _ ≤ (J.k:ℝ)^4 * ((J.k:ℝ) * (J.k:ℝ)^2) := by gcongr
    _ = _ := by ring

lemma postage_arch (t) (e : Arch J.K) :
    (J.postage t) (.arch e) = t + (J.k:ℝ)^4 := by simp [postage,J.reserve_arch,nsmul_eq_mul]

lemma postage_fin (t) {p} (e : FinEmb J.K p) :
    (J.postage t) (.fin ⟨p,e⟩) = if p ∈ E.bad then (J.k:ℝ)^4 * (2 * log p.val) else 0 := by
  simp [postage,J.reserve_fin,nsmul_eq_mul]

lemma loss_arch (t) (v : Place J.K) :
    OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss (J.world v) (exp t) = exp ((Divisor.arch t) v) := by
  rcases v with e | ⟨p,e⟩ <;> simp [world]

lemma postage_coin (t) (v : Place J.K) :
    OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss (J.world v) (exp t) * J.coin (J.world v) ^ 100 ≤ exp ((J.postage t) v) := by
  rw [postage,J.loss_arch,Divisor.add_apply,exp_add]
  gcongr
  exact (J.coin_pow _).trans (by rw [←Nat.cast_pow]; exact J.reserve_allow v _)

lemma postage_cost {t} {x : J.K}
    (h : ∀ w : World, w.v (J.incl x) ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w (exp t) * J.coin w ^ 100) :
    (J.postage t).Cost x := by
  intro v
  rw [← J.world_v]
  exact (h _).trans (J.postage_coin t v)

lemma stamp {t} {x : J.K} (ne : J.incl x ≠ 0)
    (h : ∀ w : World, w.v (J.incl x) ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w (exp t) * J.coin w ^ 100)
    (u : ∀ {p}, J.Test p → ∀ e : ℂ ≃+* Cp p, (World.fin e).v (J.incl x) = 1) :
    J.Stamp t x where
  cost := J.postage_cost h
  ne := (map_ne_zero J.incl).mp ne
  unit hp e := by rw [← J.fin_incl e]; exact u hp (J.fin e)

variable {J} {t} {x : J.K}

lemma Stamp.mono (h : J.Stamp t x) {s} (e : t ≤ s) : J.Stamp s x :=
  ⟨h.cost.mono (J.postage_mono e), h.ne, h.unit⟩

lemma Stamp.ht_le (h : J.Stamp t x) (e : 0 ≤ t) : ht x ≤ t + (J.k:ℝ)^7 :=
  (h.cost.ht_le (J.postage_nonneg e)).trans (J.postage_deg t)

lemma Stamp.gal (h : J.Stamp t x) (g : J.Gal) : J.Stamp t (g x) := by
  refine ⟨?_,(map_ne_zero g).mpr h.ne,fun hp e ↦ h.unit hp (e.comp g.toRingHom)⟩
  rintro (e|⟨p,e⟩)
  · rw [J.postage_arch, ← J.postage_arch t (e.comp g.toRingHom)]
    exact h.cost (.arch (e.comp g.toRingHom))
  · rw [J.postage_fin, ← J.postage_fin t (e.comp g.toRingHom)]
    exact h.cost (.fin ⟨_,e.comp g.toRingHom⟩)

end OAI.NumberTheory.RankCircuits.EC.Job

end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Purge

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Real

namespace Base

variable (E : Base)

def purge (n : ℕ) : ℕ := (∏ p ∈ E.bad, p.val ^ 2)^n

theorem purge_pos (n) : 0 < E.purge n :=
  pow_pos (Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)) _

def apron (n : ℕ) : ℝ := log (E.purge n) + n

theorem purge_log_nonneg (n) : 0 ≤ log (E.purge n) :=
  log_nonneg (by exact_mod_cast E.purge_pos n)

theorem apron_nonneg (n) : 0 ≤ E.apron n := add_nonneg (E.purge_log_nonneg _) (Nat.cast_nonneg _)

theorem purge_log (n) : log (E.purge n) = n * log (E.purge 1) := by
  rw [purge,purge,pow_one,Nat.cast_pow,log_pow]

theorem apron_eq (n) : E.apron n = n * E.apron 1 := by
  rw [apron,purge_log,apron,Nat.cast_one]; ring

theorem norm_purge (n : ℕ) (p : Nat.Primes) :
    ‖(E.purge n : Cp p)‖ =
      exp (-(n * if p ∈ E.bad then 2*log p.val else 0)) := by
  classical
  rw [purge,Nat.cast_pow,norm_pow,← mul_neg,exp_nat_mul]
  congr 1
  have e (q : Nat.Primes) : ‖(q.val : Cp p)^2‖ =
      if q = p then exp (-(2*log q.val)) else 1 := by
    rw [norm_pow]; split
    · subst q
      rw [cp_norm_p,exp_neg,two_mul,exp_add,exp_log (by exact_mod_cast p.prop.pos),← sq,inv_pow]
    · rename_i h
      rw [cp_norm_nat_unit.mpr (by
        rw [Nat.prime_dvd_prime_iff_eq p.prop q.prop]
        exact fun he => h (Subtype.ext he.symm)),one_pow]
  simp only [Nat.cast_prod,Nat.cast_pow,norm_prod,e,Finset.prod_ite_eq']
  split <;> simp

theorem purge_coprime (n) {p : Nat.Primes} (hp : p ∉ E.bad) :
    p.val.Coprime (E.purge n) := by
  rw [p.prop.coprime_iff_not_dvd, ← cp_norm_nat_unit,norm_purge,ite_eq_right hp]
  simp

end Base

namespace Job

variable {E : Env} (J : Job E)

def floatCost (n : ℕ) (t : ℝ) : Divisor J.K := Divisor.arch t + n • J.reserve

theorem floatCost_mono {n m} {t s} (h : n ≤ m) (g : t ≤ s) :
    J.floatCost n t ≤ J.floatCost m s := add_le_add (Divisor.arch_mono g) (nsmul_le_nsmul_left J.reserve_nonneg h)

theorem floatCost_arch (n) (t) (σ : Arch J.K) :
    J.floatCost n t (.arch σ) = t+n := by simp [floatCost, reserve_arch, nsmul_eq_mul]

theorem floatCost_fin (n) (t) {p} (σ : FinEmb J.K p) :
    J.floatCost n t (.fin ⟨p,σ⟩) = n * if p ∈ E.bad then 2*log p.val else 0 := by
  simp [floatCost,reserve_fin,nsmul_eq_mul]

@[simp] theorem floatCost_zero : J.floatCost 0 0 = 0 := by simp [floatCost]

theorem floatCost_add (n t m s) :
    J.floatCost (n+m) (t+s) = J.floatCost n t + J.floatCost m s := by
  unfold floatCost
  rw [map_add, add_smul, add_add_add_comm]

theorem floatCost_purge {n t x} (h : (J.floatCost n t).Cost x) :
    IsIntegral ℤ ((E.purge n : J.K) * x) := by
  refine integral_of_fin fun p σ => ?_
  have w := h (.fin ⟨p,σ⟩)
  rw [map_mul,norm_mul,map_natCast,E.norm_purge,← J.floatCost_fin n t σ]
  apply (mul_le_mul_of_nonneg_left (show ‖σ x‖ ≤ _ from w) (exp_pos _).le).trans
  rw [← exp_add, neg_add_cancel, exp_zero]

end Job

end OAI.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Ward

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Real

namespace Job

variable {E : Env} (J : Job E)

structure Ward (n : ℕ) (t : ℝ) (x : J.K) : Prop where
  cost : (J.floatCost n t).Cost x
  ne : x ≠ 0
  unit : ∀ {p}, J.Test p → ∀ σ : FinEmb J.K p, ‖σ x‖ = 1

theorem ward_of_clear {n : ℕ} {x : J.K}
    (h : E.Clear n (J.incl x)) (ne : x ≠ 0)
    (u : ∀ {p}, J.Test p → ∀ σ : FinEmb J.K p, ‖σ x‖ = 1) :
    J.Ward n 0 x :=
  ⟨by rw [floatCost,map_zero,zero_add]; exact J.reserve_cost h, ne, u⟩

theorem ward_of_twoWay {n : ℕ} {x : J.K}
    (h : E.TwoWay n (J.incl x)) : J.Ward n 0 x :=
  J.ward_of_clear h.clear ((map_ne_zero J.incl).mp h.ne)
    (fun hp σ => by rw [← J.fin_incl]; exact h.unit hp.1 _)

theorem ward_one : J.Ward 0 0 1 := J.ward_of_twoWay (by simp; exact Base.TwoWay.one _)

variable {J} {n m : ℕ} {t s : ℝ} {x y : J.K}

theorem Stamp.ward (h : J.Stamp t x) : J.Ward (J.k^4) t x := ⟨h.cost,h.ne,h.unit⟩

theorem Ward.mono (h : J.Ward n t x) (a : n ≤ m) (b : t ≤ s) :
    J.Ward m s x := ⟨h.cost.mono (J.floatCost_mono a b), h.ne, h.unit⟩

theorem Ward.mul (h : J.Ward n t x) (g : J.Ward m s y) :
    J.Ward (n+m) (t+s) (x*y) :=
  ⟨by rw [floatCost_add]; exact h.cost.mul g.cost, mul_ne_zero h.ne g.ne,
   fun hp σ => by rw [map_mul,norm_mul,h.unit hp,g.unit hp,mul_one]⟩

theorem Ward.pow (h : J.Ward n t x) (k : ℕ) : J.Ward (k*n) (k*t) (x^k) := by
  induction k with
  | zero => simpa using J.ward_one
  | succ k ih => simpa [add_mul,pow_succ] using ih.mul h

theorem ward_prod {ι : Type*} {f : ι → J.K} {n : ι → ℕ} {t : ι → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, J.Ward (n i) (t i) (f i)) :
    J.Ward (∑ i ∈ s, n i) (∑ i ∈ s, t i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using J.ward_one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

theorem Ward.arch (h : J.Ward n t x) (σ : Arch J.K) :
    ‖σ x‖ ≤ exp (t+n) := by
  rw [← J.floatCost_arch n t σ]; exact h.cost (.arch σ)

theorem Ward.whole (h : J.Ward n t x) : IsIntegral ℤ ((E.purge n : J.K) * x) :=
  J.floatCost_purge h.cost

end Job

end OAI.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.Freeze.SpectrumWard

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Spectrum

open Real Square

variable {K : Type*} [Field K] [NumberField K]

variable {L Ω : Type*} [Fintype L] [DecidableEq L]

section

variable (s : Spectrum K L Ω)

theorem rowHt_spec {u : Ω → K} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ (q : Ω) (σ : Arch K), ‖σ (u q)‖ ≤ exp t) :
    rowHt (s.mat u) ≤ log s.den + t := by
  refine rowHt_le.mpr ⟨add_nonneg (log_nonneg (by exact_mod_cast s.den_pos)) ht,
    fun σ i => ?_⟩
  rw [exp_add,exp_log (by exact_mod_cast s.den_pos)]
  exact (s.arch (Place.arch σ).abs (by intro n; simp) (fun q => h q σ) i).1

theorem den_finEmb {p : Nat.Primes} (σ : FinEmb K p) {u : Ω → K} {t : ℝ}
    (h : ∀ q, ‖σ (u q)‖ ≤ t) (i j : L) :
    ‖σ ((s.den:K) * s.mat u i j)‖ ≤ t := by
  refine s.fin (Place.fin ⟨p,σ⟩).abs ?_ h i j
  intro x y
  change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..

theorem den_int {u : Ω → K} (h : ∀ q, IsIntegral ℤ (u q)) :
    Integral ((s.den:K) • s.mat u) :=
  fun i j => integral_of_fin fun _ σ =>
    s.den_finEmb σ (fun q => finEmb_norm_le_one σ ⟨_,h q⟩) i j

theorem den_smul_int {a : K} {u : Ω → K} (h : ∀ q, IsIntegral ℤ (a * u q)) :
    Integral (((s.den:K)*a) • s.mat u) := by
  rw [mul_smul,← map_smul]
  exact s.den_int h

theorem finEmb_of_relPrime {p : Nat.Primes} (σ : FinEmb K p)
    (hd : p.val.Coprime s.den) {u : Ω → K} {t : ℝ}
    (h : ∀ q, ‖σ (u q)‖ ≤ t) (i j : L) :
    ‖σ (s.mat u i j)‖ ≤ t := by
  have e := s.den_finEmb σ h i j
  rwa [map_mul,norm_mul,map_natCast,
    cp_norm_nat_unit.mpr (p.prop.coprime_iff_not_dvd.mp hd),one_mul] at e

end

variable {E : EC.Env} {J : EC.Job E}

theorem float_clear (s : Spectrum J.K L Ω) {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {u : Ω → J.K} (h : ∀ q, (J.floatCost n t).Cost (u q)) :
    Clear (s.mat u) (↑(s.den * E.purge n))
      (2*log s.den + E.apron n + t) := by
  have hd := s.den_pos
  have hp := E.purge_pos n
  have hp' : 0 < ((s.den * E.purge n : ℕ):ℝ) := by positivity
  have ha : 0 ≤ log s.den := log_nonneg (by exact_mod_cast hd)
  have hs : house ((s.den * E.purge n : ℕ):J.K) ≤ log s.den + log (E.purge n) := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul]
    exact house_le.mpr ⟨log_nonneg (by exact_mod_cast Nat.mul_pos hd hp), by
      intro; rw [map_natCast, Complex.norm_natCast, exp_log hp']⟩
  refine ⟨Nat.cast_ne_zero.mpr (Nat.mul_pos hd hp).ne', isIntegral_natCast _, ?_, hs.trans ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact s.den_smul_int fun q => J.floatCost_purge (h q)
  · unfold EC.Base.apron; linarith [Nat.cast_nonneg (α := ℝ) n]
  · refine (rowHt_smul ..).trans ((add_le_add hs
      (s.rowHt_spec (t := t+n) (by positivity) (fun q σ => by
        rw [← J.floatCost_arch n t σ]; exact h q (.arch σ)))).trans_eq ?_)
    unfold EC.Base.apron; ring

theorem ward_clear (s : Spectrum J.K L Ω) {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {u : Ω → J.K} (h : ∀ q, J.Ward n t (u q)) :
    Clear (s.mat u) (↑(s.den * E.purge n))
      (2*log s.den + E.apron n + t) :=
  s.float_clear ht fun q => (h q).cost

end OAI.NumberTheory.RankCircuits.Spectral.Spectrum

end
end

-- OAI.NumberTheory.RankCircuits.EC.Good
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.EC.Residue

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

open Polynomial IsLocalRing

def residueBall (p : Nat.Primes) : ValuationSubring (Cp p) := {
  carrier := {z | ‖z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp, add_mem' hx hy := (PadicComplex.isNonarchimedean _ _ _).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by
    change ‖x*y‖ ≤ 1
    rw [norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀
}

variable {p : Nat.Primes}

namespace Red
open OAI.NumberTheory.RankCircuits.EC.Red

variable (e : ℂ ≃+* Cp p)

variable {e} {x y : ℂ} {r s : RF p}

lemma unit (hx : Red e x r) : r ≠ 0 ↔ (World.fin e).v x = 1 :=
  OAI.NumberTheory.RankCircuits.EC.Red.unit hx

lemma zero_iff (hx : Red e x r) : r = 0 ↔ (World.fin e).v x < 1 :=
  OAI.NumberTheory.RankCircuits.EC.Red.zero_iff hx

lemma close (hx : Red e x r) (h : (World.fin e).v (y-x) < 1) : Red e y r :=
  OAI.NumberTheory.RankCircuits.EC.Red.close hx h

end Red

end OAI_S2Pin.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.EC.Standard
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.EC.Reduction

section

noncomputable section

namespace OAI_S2Pin.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {p : Nat.Primes} {e : ℂ ≃+* Cp p}

namespace Model
open OAI.NumberTheory.RankCircuits.EC.Model

namespace Good
open OAI.NumberTheory.RankCircuits.EC.Model.Good

variable {E : Model} (h : E.Good p) (e : ℂ ≃+* Cp p)

lemma exists_reduce :
    ∃ f : Pt →+ E.Fiber p,
      (∀ P, f P ≠ 0 ↔ (Model.rho E (World.fin e)) P = 1) ∧
      (∀ P, (Model.rho E (World.fin e)) P = 1 →
        Red e (E.T.x P) (h.fiber.x (f P)) ∧ Red e (E.T.y P) (h.fiber.y (f P))) :=
  OAI.NumberTheory.RankCircuits.EC.Model.Good.exists_reduce h e

lemma reduce_ne (P) : h.reduce e P ≠ 0 ↔ (Model.rho E (World.fin e)) P = 1 :=
  (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.exists_reduce h e).choose_spec.1 P

lemma reduce_zero (P) : h.reduce e P = 0 ↔ (Model.rho E (World.fin e)) P < 1 :=
  OAI.NumberTheory.RankCircuits.EC.Model.Good.reduce_zero h e P

lemma reduce_eq (P Q) : h.reduce e P = h.reduce e Q ↔ (Model.rho E (World.fin e)) (P-Q) < 1 := by
  rw [←OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_zero h, map_sub, sub_eq_zero]

lemma red_x {P} (hp : (Model.rho E (World.fin e)) P = 1) :
    Red e (E.T.x P) (h.fiber.x (h.reduce e P)) := ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.exists_reduce h e).choose_spec.2 P hp).1

lemma red_y {P} (hp : (Model.rho E (World.fin e)) P = 1) :
    Red e (E.T.y P) (h.fiber.y (h.reduce e P)) := ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.exists_reduce h e).choose_spec.2 P hp).2

end Good

end Model

end OAI_S2Pin.NumberTheory.RankCircuits.EC

end
end

-- OAI.NumberTheory.RankCircuits.HGridArray

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open NSA NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter

variable {n : fixed ℕ}

private def gridPointScale {α : Type} (f : ∀ m, α → Grid m → Grid m) (c : fixed α) (y : (HGrid n)) : (HGrid n) :=
  Prog.read ((ρ : ((_ : ((_ : PUnit.{1}) × (ℕ))) × (α))) × (Grid ρ.1.2)) (fun ρ => Grid ρ.1.1.2) (fun ρ => f ρ.1.1.2 ρ.1.2 ρ.2)
    (push ((_ : ((_ : PUnit.{1}) × (ℕ))) × (α)) (fun ρ => Grid ρ.1.2) (HGrid n) (push ((_ : PUnit.{1}) × (ℕ)) (fun _ => α) (fixed α) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) c) y) (HGrid n) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    obtain ⟨r1, a1, h1⟩ := (rep_std j (α)).exists_rep c
    obtain ⟨r2, a2, h2⟩ := (rep_hgrid (h0.reidx r1)).exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((_ : ((_ : PUnit.{1}) × (ℕ))) × (α)) (fun ρ => Grid ρ.1.2) (HGrid n) _ y _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun _ => α) (fixed α) _ c _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r2.stage)) ((h0.reidx r1).reidx r2)) (h1.reidx r2)) h2) (rep_hgrid ((h0.reidx r1).reidx r2)))

instance : SMul (fixed ℤ) (HGrid n) := ⟨gridPointScale (fun _ x y => x • y)⟩

instance : SMul (fixed ℕ) (HGrid n) := ⟨gridPointScale (fun _ x y => x • y)⟩

universe u
variable {I : Obj.{u}}

instance : Zero (Arr I (HGrid n)) := ⟨
  Prog.read ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u)) (fun ρ => ρ.2 → Grid ρ.1.2) (fun ρ => 0)
    (push ((_ : PUnit.{1}) × (ℕ)) (fun _ => Type u) (fixed (Type u)) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) I) (Arr I (HGrid n)) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    obtain ⟨r1, a1, h1⟩ := (rep_std j (Type u)).exists_rep I
    exact fits _ _ _ _ _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r1.stage)) (h0.reidx r1)) h1) (rep_arr h1 (rep_hgrid (h0.reidx r1))))⟩

private def gridArrayOp (f : ∀ m, Grid m → Grid m → Grid m) (x y : (Arr I (HGrid n))) : (Arr I (HGrid n)) :=
  Prog.read ((ρ : ((ρ : ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u))) × (ρ.2 → Grid ρ.1.2))) × (ρ.1.2 → Grid ρ.1.1.2)) (fun ρ => ρ.1.1.2 → Grid ρ.1.1.1.2) (fun ρ => fun i => f ρ.1.1.1.2 (ρ.1.2 i) (ρ.2 i))
    (push ((ρ : ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u))) × (ρ.2 → Grid ρ.1.2)) (fun ρ => ρ.1.2 → Grid ρ.1.1.2) (Arr I (HGrid n)) (push ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u)) (fun ρ => ρ.2 → Grid ρ.1.2) (Arr I (HGrid n)) (push ((_ : PUnit.{1}) × (ℕ)) (fun _ => Type u) (fixed (Type u)) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) I) x) y) (Arr I (HGrid n)) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    obtain ⟨r1, a1, h1⟩ := (rep_std j (Type u)).exists_rep I
    obtain ⟨r2, a2, h2⟩ := (rep_arr h1 (rep_hgrid (h0.reidx r1))).exists_rep x
    obtain ⟨r3, a3, h3⟩ := (rep_arr (h1.reidx r2) (rep_hgrid ((h0.reidx r1).reidx r2))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((ρ : ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u))) × (ρ.2 → Grid ρ.1.2)) (fun ρ => ρ.1.2 → Grid ρ.1.1.2) (Arr I (HGrid n)) _ y _ _ (models_push ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u)) (fun ρ => ρ.2 → Grid ρ.1.2) (Arr I (HGrid n)) _ x _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r3.stage)) (((h0.reidx r1).reidx r2).reidx r3)) ((h1.reidx r2).reidx r3)) (h2.reidx r3)) h3) (rep_arr ((h1.reidx r2).reidx r3) (rep_hgrid (((h0.reidx r1).reidx r2).reidx r3))))

instance : Add (Arr I (HGrid n)) := ⟨gridArrayOp (fun _ x y => x + y)⟩

instance : Sub (Arr I (HGrid n)) := ⟨gridArrayOp (fun _ x y => x - y)⟩

instance : Neg (Arr I (HGrid n)) := ⟨fun x =>
  Prog.read ((ρ : ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u))) × (ρ.2 → Grid ρ.1.2)) (fun ρ => ρ.1.2 → Grid ρ.1.1.2) (fun ρ => -ρ.2)
    (push ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u)) (fun ρ => ρ.2 → Grid ρ.1.2) (Arr I (HGrid n)) (push ((_ : PUnit.{1}) × (ℕ)) (fun _ => Type u) (fixed (Type u)) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) I) x) (Arr I (HGrid n)) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    obtain ⟨r1, a1, h1⟩ := (rep_std j (Type u)).exists_rep I
    obtain ⟨r2, a2, h2⟩ := (rep_arr h1 (rep_hgrid (h0.reidx r1))).exists_rep x
    exact fits _ _ _ _ _ _ (models_push ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u)) (fun ρ => ρ.2 → Grid ρ.1.2) (Arr I (HGrid n)) _ x _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r2.stage)) ((h0.reidx r1).reidx r2)) (h1.reidx r2)) h2) (rep_arr (h1.reidx r2) (rep_hgrid ((h0.reidx r1).reidx r2))))⟩

instance : Nonempty (Arr I (HGrid n)) := ⟨0⟩

private def gridArrayScale {α : Type} (f : ∀ m, α → Grid m → Grid m) (c : fixed α) (y : (Arr I (HGrid n))) : (Arr I (HGrid n)) :=
  Prog.read ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u))) × (α))) × (ρ.1.2 → Grid ρ.1.1.2)) (fun ρ => ρ.1.1.2 → Grid ρ.1.1.1.2) (fun ρ => fun i => f ρ.1.1.1.2 ρ.1.2 (ρ.2 i))
    (push ((_ : ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u))) × (α)) (fun ρ => ρ.1.2 → Grid ρ.1.1.2) (Arr I (HGrid n)) (push ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u)) (fun _ => α) (fixed α) (push ((_ : PUnit.{1}) × (ℕ)) (fun _ => Type u) (fixed (Type u)) (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty n) I) c) y) (Arr I (HGrid n)) (by
    obtain ⟨j, a0, h0⟩ := exists_rep_hy n
    obtain ⟨r1, a1, h1⟩ := (rep_std j (Type u)).exists_rep I
    obtain ⟨r2, a2, h2⟩ := (rep_std r1.stage (α)).exists_rep c
    obtain ⟨r3, a3, h3⟩ := (rep_arr (h1.reidx r2) (rep_hgrid ((h0.reidx r1).reidx r2))).exists_rep y
    exact fits _ _ _ _ _ _ (models_push ((_ : ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u))) × (α)) (fun ρ => ρ.1.2 → Grid ρ.1.1.2) (Arr I (HGrid n)) _ y _ _ (models_push ((_ : ((_ : PUnit.{1}) × (ℕ))) × (Type u)) (fun _ => α) (fixed α) _ c _ _ (models_push ((_ : PUnit.{1}) × (ℕ)) (fun _ => Type u) (fixed (Type u)) _ I _ _ (models_push PUnit.{1} (fun _ => ℕ) (fixed ℕ) _ n _ _ (models_empty (j := r3.stage)) (((h0.reidx r1).reidx r2).reidx r3)) ((h1.reidx r2).reidx r3)) (h2.reidx r3)) h3) (rep_arr ((h1.reidx r2).reidx r3) (rep_hgrid (((h0.reidx r1).reidx r2).reidx r3))))

instance : SMul (fixed ℤ) (Arr I (HGrid n)) := ⟨gridArrayScale (fun _ x y => x • y)⟩

instance : SMul (fixed ℕ) (Arr I (HGrid n)) := ⟨gridArrayScale (fun _ x y => x • y)⟩

end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.EC.Fiber
-- provider reuse.

-- OAI.NumberTheory.RankCircuits.EC.Guard
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
variable {p:Nat.Primes}
lemma Red.rat_fixed {e:ℂ ≃+* Cp p} {q:ℚ} {x}
    (h:Red e q x):x ^ p.val=x:=by
  have eq:=(h.mul (Red.nat e q.den)).transfer (Red.int e q.num)
    (by rw [Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)])
  have cop:IsCoprime (q.num:RF p) (q.den:RF p):=by
    simpa using q.isCoprime_num_den.map (Int.castRingHom (RF p))
  have u:(q.den:RF p) ≠ 0:=by
    intro hz
    rw [←eq,hz] at cop
    simp at cop
  exact mul_right_cancel₀ u (by
    rw [eq,← frobenius_def]
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (frobenius (RF p) p.val) eq)
namespace Base
variable (E:Base) {P:Pt}
lemma seed_x (hp:P ∈ E.seed):∃ x:ℚ,(x:ℂ)=E.T.x P:=
  exists_of_fixed (algebraMap ℚ ℂ) fun g _ ↦ by rw [←E.auto_x,E.seed_fixed g P hp]
lemma seed_y (hp:P ∈ E.seed):∃ y:ℚ,(y:ℂ)=E.T.y P:=
  exists_of_fixed (algebraMap ℚ ℂ) fun g _ ↦ by rw [←E.auto_y,E.seed_fixed g P hp]
lemma seed_frob (h:E.Good p) (e) (hp:P ∈ E.seed):
    h.frob (h.reduce e P)=h.reduce e P:=by
  rcases eq_or_ne (h.reduce e P) 0 with he|ne
  · rw [he,map_zero]
  rw [h.frob_fixed]
  obtain ⟨x,hx⟩:=E.seed_x hp
  obtain ⟨y,hy⟩:=E.seed_y hp
  have he:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_ne h e P).mp ne
  have sx:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.red_x h e he
  have sy:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.red_y h e he
  rw [←hx] at sx
  rw [←hy] at sy
  exact ⟨sx.rat_fixed,sy.rat_fixed⟩
lemma reduce_level (h:E.Good p) (e) {n} (hp:P ∈ E.level n):
    (n*E.count p) • h.reduce e P=0:=by
  rw [mul_comm,mul_smul,←map_nsmul]
  exact h.count_fixed (E.seed_frob h e hp)
end Base
namespace Job
variable {E:Env} {J:Job E} {P Q:Pt}
lemma Test.good (hp:J.Test p):E.Good p:=E.clean_good p hp.1
lemma reduce_grid_ne (J:Job E) (clean:p ∉ E.bad)
    (h:E.Good p) (e) (hq:Q ∈ grid J.fullN):
    h.reduce e Q=0 ↔ Q=0:=by
  refine ⟨fun hz ↦ ?_,fun hz ↦ by rw [hz,map_zero]⟩
  by_contra ne
  exact (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_ne h e Q).mpr
    (E.rho_grid_unit _ (J.clean_unit _ clean) hq ne) hz
lemma reduce_grid_inj (J:Job E) (clean:p ∉ E.bad)
    (h:E.Good p) (e) (hp:P ∈ grid J.fullN) (hq:Q ∈ grid J.fullN):
    h.reduce e P=h.reduce e Q ↔ P=Q:=by
  rw [←sub_eq_zero,← map_sub,J.reduce_grid_ne clean h e ((grid _).sub_mem hp hq),sub_eq_zero]
def Buoy (J:Job E) (P:Pt):Prop:=
  ∃ T ∈ grid J.fullN,P-T ∈ J.main ∧
    ∀ c:ℕ,0 < c → c ≤ 2*J.d^2 → (J.mainN*c) • T ≠ 0
namespace Buoy
lemma full (h:J.Buoy P):P ∈ J.full:=by
  obtain ⟨T,m,f,_⟩:=h
  rw [← sub_add_cancel P T]
  exact J.full.add_mem (J.main_full f) (E.grid_level _ m)
lemma off (h:J.Buoy P):P ∉ J.main:=by
  obtain ⟨T,m,f,q⟩:=h
  intro hp
  have t:T ∈ J.main:=by simpa using J.main.sub_mem hp f
  apply q 1 (by decide) (Nat.succ_le_iff.mpr (by have:=J.d_pos;positivity))
  rw [mul_one]
  exact E.grid_of_level t (torsion_of_grid m)
lemma ne (h:J.Buoy P):P ≠ 0:=fun e ↦ h.off (e.symm ▸ J.main.zero_mem)
lemma neg (h:J.Buoy P):J.Buoy (-P):=by
  obtain ⟨T,m,f,q⟩:=h
  exact ⟨-T,(grid _).neg_mem m,by convert J.main.neg_mem f using 1;abel_nf,
    fun c a b ↦ by rw [smul_neg,neg_ne_zero];exact q c a b⟩
lemma auto (h:J.Buoy P) (g):J.Buoy (E.auto g P):=by
  obtain ⟨T,m,f,q⟩:=h
  exact ⟨E.auto g T,(E.auto_grid g).mpr m,by rwa [←map_sub,J.auto_main],
    fun c a b ↦ by simpa [←map_nsmul] using q c a b⟩
lemma add (h:J.Buoy P) (m:Q ∈ J.main):J.Buoy (P+Q):=by
  obtain ⟨T,u,f,q⟩:=h
  exact ⟨T,u,by rw [add_sub_right_comm];exact J.main.add_mem f m,q⟩
lemma add_left (h:J.Buoy P) (m:Q ∈ J.main):J.Buoy (Q+P):=add_comm P Q ▸ h.add m
lemma sub (h:J.Buoy P) (m:Q ∈ J.main):J.Buoy (P-Q):=by
  rw [sub_eq_add_neg]
  exact h.add (J.main.neg_mem m)
lemma sub_left (h:J.Buoy P) (m:Q ∈ J.main):J.Buoy (Q-P):=by
  rw [sub_eq_add_neg]
  exact h.neg.add_left m
lemma rho (h:J.Buoy P) (hp:J.Test p) (e:ℂ ≃+* Cp p):
    E.rho (.fin e) P=1:=by
  rw [←OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_ne hp.good]
  obtain ⟨T,m,f,q⟩:=h
  intro hz
  apply q _ hp.good.count_pos (hp.good.count_bound.trans (by gcongr;exact hp.2))
  rw [← J.reduce_grid_ne hp.1 hp.good e ((grid _).nsmul_mem m _)]
  have z:=E.reduce_level hp.good e f
  rw [map_sub,hz,zero_sub,smul_neg,neg_eq_zero,←map_nsmul] at z
  exact z
lemma delta (h:J.Buoy P) (hp:J.Test p) (e:ℂ ≃+* Cp p):
    E.delta (.fin e) P=1:=(E.delta_good e hp.good P).trans (h.rho hp e)
end Buoy
lemma nsmul_buoy (J:Job E) (n:ℕ) (hn:0 < n) (hn':2*n ≤ J.d):
    J.Buoy (n • J.b):=by
  refine ⟨_,(grid _).nsmul_mem J.b_full_grid n,by simp,?_⟩
  intro c a b
  rw [←mul_smul,mul_assoc,Ne,←addOrderOf_dvd_iff_nsmul_eq_zero]
  exact J.b_not_divides (mul_pos a hn) (calc
    c*n ≤ (2*J.d^2)*n:=Nat.mul_le_mul_right _ b
    _=J.d^2*(2*n):=by ring
    _ ≤ J.d^2*J.d:=Nat.mul_le_mul_left _ hn'
    _=J.d^3:=by ring)
lemma b_buoy (J:Job E):J.Buoy J.b:=by
  simpa using J.nsmul_buoy 1 (by decide) ((by decide:2*1 ≤ 100).trans J.d_large)
end Job
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.EC.Quote
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job
open Real
variable {E:Env}
structure Quote (J:Job E) (n:ℕ) (t:ℝ) (x:ℂ):Prop where
  mem:x ∈ J.S
  ne:x ≠ 0
  unit:∀ {p},J.Test p → ∀ e:ℂ ≃+* Cp p,(World.fin e).v x=1
  bound:∀ w:World,w.v x ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w (exp t)*J.coin w ^ n
variable {J:Job E} {n m:ℕ} {s t:ℝ} {x y:ℂ}
lemma Quote.mono (h:J.Quote n s x) (a:n ≤ m) (b:s ≤ t):
    J.Quote m t x:=by
  refine { h with bound:=fun w ↦ (h.bound w).trans ?_ }
  refine mul_le_mul ?_ (pow_le_pow_right₀ (J.one_le_coin w) a)
    (pow_nonneg ((J.one_le_coin w).trans' zero_le_one) _) ?_
  · cases w <;> simp [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss,b]
  · cases w <;> simp [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss,(Real.exp_pos t).le]
lemma Quote.mul (h:J.Quote n s x) (g:J.Quote m t y):
    J.Quote (n+m) (s+t) (x*y) where
  mem:=J.S.mul_mem h.mem g.mem
  ne:=mul_ne_zero h.ne g.ne
  unit hp e:=by rw [map_mul,h.unit hp,g.unit hp,one_mul]
  bound w:=by
    rw [pow_add]
    rw [map_mul,exp_add]
    have c:0 ≤ J.coin w:=le_trans zero_le_one (J.one_le_coin w)
    have l:0 ≤ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w (exp s):=by
      cases w <;> simp [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss,(exp_pos s).le]
    refine (mul_le_mul (h.bound w) (g.bound w) (AbsoluteValue.nonneg _ _)
      (mul_nonneg l (pow_nonneg c _))).trans_eq ?_
    cases w <;> simp [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss] <;> ring
lemma Quote.div (h:J.Quote n s x) (g:J.Quote m 0 y⁻¹):
    J.Quote (n+m) s (x/y):=by simpa [div_eq_mul_inv] using h.mul g
lemma Quote.mul_left (h:J.Quote n s x) (g:J.Quote 0 0 y):
    J.Quote n s (y*x):=by simpa using g.mul h
lemma Quote.mul_right (h:J.Quote n s x) (g:J.Quote 0 0 y):
    J.Quote n s (x*y):=by simpa using h.mul g
lemma Quote.stamp {x:J.K} (h:J.Quote n s (J.incl x)) (a:n ≤ 100:=by decide):
    J.Stamp s x:=J.stamp h.ne (h.mono a le_rfl).bound h.unit
lemma Quote.read (h:J.Quote n s x) (a:n ≤ 100:=by decide):
    J.Stamp s (J.read x):=Quote.stamp (by rwa [J.incl_read h.mem]) a
lemma quote_unit (J:Job E) (m:x ∈ J.S) (u:∀ w:World,w.v x=1):
    J.Quote 0 0 x:=
  ⟨m,by intro e;simpa [e] using u (.inf 1),
   fun _ _ ↦ u _,fun w ↦ by cases w <;> simp [u,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss]⟩
lemma Test.coin {p:Nat.Primes} (h:J.Test p) (e:ℂ ≃+* Cp p):J.coin (.fin e)=1:=by
  rw [Job.coin,E.allow_fin,ite_eq_right h.1]
variable {z u:Z}
lemma quote_phase (hz:pr z ∈ J.full) (hu:pr u ∈ J.full):J.Quote 0 0 (phase z u):=
  J.quote_unit (J.phase_mem hz hu) (fun w ↦ OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_phase w ..)
lemma Buoy.quote_sigma (h:J.Buoy (pr z)):
    J.Quote 1 (E.height (pr z)) (E.T.sigma z) where
  mem:=J.sigma_mem h.full
  ne:=(E.T.sigma_eq_zero _).not.mpr h.ne
  unit hp e:=by rw [E.metric,h.delta hp,E.logN_fin e h.full,exp_zero,mul_one]
  bound w:=by
    rw [E.metric,E.logN_level w h.full]
    rw [pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left ((E.delta_le w _).trans (J.slack_le w))
      (by rw [← E.logN_level w h.full];exact (exp_pos _).le)
lemma Buoy.quote_psi (h:J.Buoy (pr u + pr z)) (hu:pr u ∈ J.full):
    J.Quote 1 (E.height (pr u + pr z)) (E.T.psi z u):=by
  have hz:pr z ∈ J.full:=by simpa using J.full.sub_mem h.full hu
  rw [Theta.psi,←map_add]
  exact (Buoy.quote_sigma (by rwa [map_add])).mul_right (quote_phase hz hu)
lemma Buoy.quote_inv (h:J.Buoy (pr z)) (t:IsOfFinAddOrder (pr z)):
    J.Quote 2 0 (E.T.sigma z)⁻¹ where
  mem:=J.S.inv_mem h.quote_sigma.mem
  ne:=inv_ne_zero h.quote_sigma.ne
  unit hp e:=by rw [map_inv₀,h.quote_sigma.unit hp,inv_one]
  bound w:=by
    rw [map_inv₀,E.metric,E.logN_tors w t]
    have d:=J.delta_grid w (E.grid_of_level h.full t) h.ne
    have b:OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss w (exp 0)=1:=by
      cases w <;> simp [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss]
    rw [b,one_mul,exp_zero,mul_one]
    exact (inv_le_iff_one_le_mul₀ (E.delta_pos w h.ne)).mpr (by rw [mul_comm]; exact d)
lemma Buoy.quote_psi_inv (h:J.Buoy (pr u + pr z)) (hu:pr u ∈ J.full)
    (t:IsOfFinAddOrder (pr u + pr z)):
    J.Quote 2 0 (E.T.psi z u)⁻¹:=by
  have hz:pr z ∈ J.full:=by simpa using J.full.sub_mem h.full hu
  rw [Theta.psi,mul_inv,←phase.neg_left]
  rw [←map_add] at h t
  exact (h.quote_inv t).mul_right
    (quote_phase (by rw [map_neg];exact J.full.neg_mem hz) hu)
lemma main_of_grid {P} (h:P ∈ grid J.mainN):P ∈ J.main:=E.grid_level _ h
lemma Buoy.quote_at (h:J.Buoy (pr z)) (hu:pr u ∈ grid J.mainN):
    J.Quote 1 (E.height (pr z)) (E.T.psi z u):=by
  have m:=main_of_grid hu
  have s:=(h.add_left m).quote_psi (J.main_full m)
  rwa [add_comm (pr u),E.height_add_tors _ (torsion_of_grid hu)] at s
lemma Buoy.inv_at (h:J.Buoy (pr z)) (t:IsOfFinAddOrder (pr z))
    (hu:pr u ∈ grid J.mainN):
    J.Quote 2 0 (E.T.psi z u)⁻¹:=
  (h.add_left (main_of_grid hu)).quote_psi_inv (J.main_full (main_of_grid hu))
    ((torsion_of_grid hu).add t)
end OAI.NumberTheory.RankCircuits.EC.Job
end
end
-- OAI.NumberTheory.RankCircuits.Freeze.Bow

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

theorem grid_full (x : Grid J.d) : x.val ∈ J.full :=
  J.main_full (E.level_mono J.d_dvd (E.grid_level _ x.prop))

def strain (σ : J.Gal) : AddAut (Grid J.d) where
  toEquiv := (E.auto (J.act σ)).toEquiv.subtypeEquiv (fun _ => (E.auto_grid _).symm)
  map_add' x y := Subtype.ext (map_add (E.auto (J.act σ)) x.val y.val)

theorem coe_strain (σ : J.Gal) (x : Grid J.d) :
    (J.strain σ x).val = E.auto (J.act σ) x := rfl

@[simp] theorem strain_one : J.strain 1 = 0 := by
  ext x
  exact J.auto_act_one (J.grid_full x)

theorem strain_mul (σ τ : J.Gal) : J.strain (σ*τ) = J.strain σ + J.strain τ := by
  ext x
  exact J.auto_act_mul σ τ (J.grid_full x)

@[simp] theorem strain_inv (σ : J.Gal) : J.strain σ⁻¹ = -J.strain σ :=
  eq_neg_of_add_eq_zero_left (by rw [← strain_mul]; simp)

def bow : Bichar (Grid J.d) J.K where
  toFun x y := ⟨_, J.chi_mem (J.d_dvd.trans J.main_dvd) x y⟩
  nz x y h := (Grid.chi J.d).nz x y (congrArg J.incl h)
  left x y z := J.incl.injective ((Grid.chi J.d).left x y z)
  right x y z := J.incl.injective ((Grid.chi J.d).right x y z)

theorem incl_bow (x y : Grid J.d) : J.incl (J.bow x y) = Grid.chi J.d x y := rfl

theorem bow_perfect : J.bow.Perfect where
  self x := J.incl.injective ((Grid.perfect _).self x)
  detect x h := (Grid.perfect _).detect x (fun y => congrArg J.incl (h y))

def strut : Fin 2 → Grid J.d :=
  ![Grid.ofPair (1,0), Grid.ofPair (0,1)]

theorem strut_span (x : Grid J.d) :
    ∃ i j : ℤ, x = i • J.strut 0 + j • J.strut 1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Grid.ofPair.surjective x
  refine ⟨a.val,b.val,?_⟩
  change _ = _ • Grid.ofPair (1,0) + _ • Grid.ofPair (0,1)
  rw [← map_zsmul, ← map_zsmul, ← map_add]
  congr 1; ext <;> simp

theorem exists_on_strut (v : Fin 2 → Grid J.d) :
    ∃ f : Grid J.d →+ Grid J.d, ∀ i, f (J.strut i) = v i := by
  let g := Grid.ofPair (n := J.d)
  let f : ZMod J.d × ZMod J.d →+ ZMod J.d × ZMod J.d :=
    { toFun := fun x => x.1 • g.symm (v 0) + x.2 • g.symm (v 1)
      map_zero' := by simp
      map_add' := by intros; simp [add_smul]; abel }
  refine ⟨g.toAddMonoidHom.comp (f.comp g.symm.toAddMonoidHom), ?_⟩
  intro i; fin_cases i <;> simp [f, g, strut]

def doStrut : (Grid J.d →+ Grid J.d) ≃+ (Fin 2 → Grid J.d) where
  toFun f i := f (J.strut i)
  invFun v := (J.exists_on_strut v).choose
  right_inv v := funext ((J.exists_on_strut v).choose_spec)
  left_inv f := by
    apply AddMonoidHom.ext; intro x
    obtain ⟨i,j,rfl⟩ := J.strut_span x
    simp only [map_add,map_zsmul,(J.exists_on_strut _).choose_spec]
  map_add' _ _ := rfl

theorem doStrut_apply (f : Grid J.d →+ Grid J.d) (i : Fin 2) :
    J.doStrut f i = f (J.strut i) := rfl

theorem on_strut (v : Fin 2 → Grid J.d) (i : Fin 2) :
    J.doStrut.symm v (J.strut i) = v i :=
  congrFun (J.doStrut.apply_symm_apply v) i

open Classical in
def drift (σ : J.Gal) (P : Pt) : Grid J.d :=
  if h : P ∈ E.level J.d then ⟨_, E.drift_grid (J.act σ) h⟩ else 0

theorem drift_val (σ : J.Gal) {P : Pt} (h : P ∈ E.level J.d) :
    (J.drift σ P).val = E.auto (J.act σ) P - P := by
  rw [drift,dite_eq_left h]

theorem drift_mul (σ τ : J.Gal) {P : Pt} (h : P ∈ E.level J.d) :
    J.drift (σ*τ) P = J.strain σ (J.drift τ P) + J.drift σ P := by
  apply Subtype.ext
  rw [drift_val _ _ h, J.auto_act_mul _ _ (J.main_full (E.level_mono J.d_dvd h))]
  rw [AddSubgroup.coe_add,coe_strain,drift_val _ _ h,drift_val _ _ h,map_sub]
  abel

end OAI.NumberTheory.RankCircuits.EC.Job

end
end

-- OAI.NumberTheory.RankCircuits.Freeze.Candle

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

def candle (z x : Z) : J.K :=
  J.read (E.T.psi (z-J.b.up) x / E.T.psi (-J.b.up) x)

def lamp (z : Z) (p : Pt) : J.K := J.candle z p.up

def gate (c : ℕ) (y : Z) (x : Grid J.d) : J.K :=
  J.lamp ((J.d/c) • y) (c • x.val)

theorem incl_candle {z x : Z} (hz : pr z ∈ J.full) (hx : pr x ∈ J.full) :
    J.incl (J.candle z x) = E.T.psi (z-J.b.up) x / E.T.psi (-J.b.up) x :=
  J.incl_read (J.S.div_mem
    (J.psi_mem (by rw [map_sub,pr_up]; exact J.full.sub_mem hz J.b_full) hx)
    (J.psi_mem (by rw [map_neg,pr_up]; exact J.full.neg_mem J.b_full) hx))

theorem lamp_pr (z x : Z) : J.lamp z (pr x) = J.candle z x := by
  unfold lamp candle
  let l := (pr x).up-x
  have hl : pr l = 0 := by simp [l]
  rw [show (pr x).up = l+x by simp [l], E.T.psi_period hl,E.T.psi_period hl,
    mul_div_mul_left _ _ (mult_ne _ _)]

theorem psi_guard {z x : Z} (hz : pr z ∈ J.main) (hx : pr x ∈ J.main) :
    E.T.psi (z-J.b.up) x ≠ 0 := by
  intro he
  rw [Theta.psi_eq_zero,map_sub,pr_up, ← add_sub_assoc,sub_eq_zero] at he
  exact J.b_not_main (he ▸ J.main.add_mem hx hz)

theorem psi_guard_zero {x : Z} (hx : pr x ∈ J.main) :
    E.T.psi (-J.b.up) x ≠ 0 := by
  simpa using J.psi_guard (z := 0) (by simp) hx

theorem candle_ne {z x : Z} (hz : pr z ∈ J.main) (hx : pr x ∈ J.main) :
    J.candle z x ≠ 0 := by
  apply (map_ne_zero J.incl).mp
  rw [J.incl_candle (J.main_full hz) (J.main_full hx)]
  exact div_ne_zero (J.psi_guard hz hx) (J.psi_guard_zero hx)

theorem candle_zero {x : Z} (hx : pr x ∈ J.main) :
    J.candle 0 x = 1 := by
  apply J.incl.injective
  rw [J.incl_candle (by simp) (J.main_full hx),zero_sub,div_self (J.psi_guard_zero hx),map_one]

theorem lamp_ne {z : Z} {p : Pt} (hz : pr z ∈ J.main) (hp : p ∈ J.main) :
    J.lamp z p ≠ 0 := J.candle_ne hz (by simpa)

theorem lamp_zero {p : Pt} (hp : p ∈ J.main) : J.lamp 0 p = 1 :=
  J.candle_zero (by simpa)

theorem grid_main (x : Grid J.d) : x.val ∈ J.main :=
  E.level_mono J.d_dvd (E.grid_level _ x.prop)

theorem gate_ne (c : ℕ) {y : Z} (hy : pr y ∈ J.main) (x : Grid J.d) :
    J.gate c y x ≠ 0 :=
  J.lamp_ne (by rw [map_nsmul]; exact J.main.nsmul_mem hy _)
    (J.main.nsmul_mem (J.grid_main x) _)

@[simp] theorem gate_zero (c : ℕ) (x : Grid J.d) : J.gate c 0 x = 1 := by
  rw [gate,smul_zero,J.lamp_zero (J.main.nsmul_mem (J.grid_main x) _)]

theorem gate_torsion {y : Z} (hy : pr y ∈ J.main)
    (t : Grid J.d) (w : Z) (hw : pr w = t.val) :
    ∃ a : J.K,
      J.incl a = mult (J.d • w) (J.d • y - J.b.up) ∧
      ∀ x, J.gate 1 (y+w) x = a * J.gate 1 y x * J.bow x t := by
  let l := J.d • w
  have hl : pr l = 0 := by unfold l; rw [map_nsmul,hw]; exact t.prop
  let z := J.d • y
  have hz : pr z ∈ J.full := by
    unfold z; rw [map_nsmul]; exact J.full.nsmul_mem (J.main_full hy) _
  have e (x : Grid J.d) :
      J.incl (J.gate 1 (y+w) x) =
        mult l (z-J.b.up) * J.incl (J.gate 1 y x) * J.incl (J.bow x t) := by
    rw [gate,gate,Nat.div_one,one_smul,
      show J.d • (y+w) = l+z by rw [smul_add]; exact add_comm ..]
    have hx : pr x.val.up ∈ J.full := by rw [pr_up]; exact J.grid_full _
    unfold lamp
    rw [J.incl_candle (by rw [map_add,hl,zero_add]; exact hz) hx,J.incl_candle hz hx, add_sub_assoc,E.T.psi_period_left hl, incl_bow,Grid.chi_eq (pr_up x.val) hw]
    unfold l
    rw [phase.nsmul_left, pow_mul]
    ring
  let a := J.gate 1 (y+w) 0 / J.gate 1 y 0
  have val : J.incl a = mult l (z-J.b.up) := by
    unfold a
    rw [map_div₀,e,J.bow.zero_left,map_one,mul_one,
      mul_div_cancel_right₀ _ ((map_ne_zero J.incl).mpr (J.gate_ne _ hy _))]
  exact ⟨a,val,fun x => J.incl.injective (by rw [e,map_mul,map_mul,val])⟩

end OAI.NumberTheory.RankCircuits.EC.Job

end
end

-- OAI.NumberTheory.RankCircuits.EC.Flame

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E) {z u : Z}

lemma candle_quote (hz : pr z ∈ J.main) (hu : pr u ∈ grid J.mainN) :
    J.Quote 3 (E.height (pr z)) (J.incl (J.candle z u)) := by
  rw [J.incl_candle (J.main_full hz) (J.main_full (main_of_grid hu))]
  have h : J.Buoy (pr (-J.b.up)) := by rw [map_neg,pr_up]; exact J.b_buoy.neg
  have t : IsOfFinAddOrder (pr (-J.b.up)) := by rw [map_neg,pr_up]; exact J.b_tors.neg
  have g : J.Buoy (pr (z-J.b.up)) := by
    rw [sub_eq_add_neg,map_add]
    exact h.add_left hz
  have ht : E.height (pr (z-J.b.up)) = E.height (pr z) := by
    rw [sub_eq_add_neg,map_add,E.height_add_tors _ t]
  rw [←ht]
  exact (g.quote_at hu).div (h.inv_at t hu)

lemma candle_stamp (hz : pr z ∈ J.main) (hu : pr u ∈ grid J.mainN) :
    J.Stamp (E.height (pr z)) (J.candle z u) :=
  (J.candle_quote hz hu).stamp

lemma lamp_quote (hz : pr z ∈ J.main) {P} (hp : P ∈ grid J.mainN) :
    J.Quote 3 (E.height (pr z)) (J.incl (J.lamp z P)) :=
  J.candle_quote hz (by rwa [pr_up])

lemma lamp_stamp (hz : pr z ∈ J.main) {P} (hp : P ∈ grid J.mainN) :
    J.Stamp (E.height (pr z)) (J.lamp z P) :=
  (J.lamp_quote hz hp).stamp

lemma gate_stamp (c) {y} (hy : pr y ∈ J.main) (x) :
    J.Stamp (E.height (pr ((J.d/c) • y))) (J.gate c y x) :=
  J.lamp_stamp (by rw [map_nsmul]; exact J.main.nsmul_mem hy _)
    ((grid _).nsmul_mem (grid_mono J.d_dvd x.prop) _)

end OAI.NumberTheory.RankCircuits.EC.Job

end
end
