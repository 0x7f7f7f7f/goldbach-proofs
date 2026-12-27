import Conjectures.SampleCompression.QuadraticBound.Prices

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section

namespace SampleCompression.Drift

open Real Finset SampleCompression.Potential SampleCompression.Prices

def term (a b : ℝ) := a * (log a - log b)

def bernKL (a b : ℝ) := term a b + term (1-a) (1-b)

def bias (x : ℝ) := (1+x)/2

lemma coin_range {x : ℝ} (hx : |x| ≤ 1/2) :
    1/4 ≤ bias x ∧ bias x ≤ 3/4 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  unfold bias
  constructor <;> linarith

lemma coin_complement (x : ℝ) : 1 - bias x = bias (-x) := by unfold bias; ring

lemma mul_pos_of_bound {x : ℝ} (hx : |x| ≤ 1/2) : 0 < 1+x := by
  linarith only [(abs_le.mp hx).1]

lemma tilted_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {x z : ℝ}
    (hx : |x| ≤ 1/2) (hz : |z| ≤ 1/2) :
    term (a*(1+x)) (b*(1+z)) =
      (1+x) * term a b + 2*a*term (bias x) (bias z) := by
  rcases ha.eq_or_lt with he | hp
  · simp [← he, term]
  have px := mul_pos_of_bound hx
  have pz := mul_pos_of_bound hz
  unfold term bias
  rw [log_mul hp.ne' px.ne', log_mul hb.ne' pz.ne',
    log_div px.ne' (by norm_num : (2:ℝ) ≠ 0), log_div pz.ne' (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem atom_drift {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {x z : ℝ}
    (hx : |x| ≤ 1/2) (hz : |z| ≤ 1/2) :
    (term (a*(1+x)) (b*(1+z)) + term (a*(1+ -x)) (b*(1+ -z)))/2 =
      term a b + a * bernKL (bias x) (bias z) := by
  have nx : |-x| ≤ 1/2 := by rwa [abs_neg]
  have nz : |-z| ≤ 1/2 := by rwa [abs_neg]
  rw [tilted_term ha hb hx hz, tilted_term ha hb nx nz, bernKL, coin_complement,
    coin_complement]
  ring

lemma term_upper {a b : ℝ} (ha : 0 < a) (hb : 1/4 ≤ b) :
    term a b ≤ (a-b) + 4*(a-b)^2 := by
  have hp : 0 < b := by linarith
  have h := log_le_sub_one_of_pos (div_pos ha hp)
  rw [log_div ha.ne' hp.ne'] at h
  have hsq : (a-b)^2/b ≤ 4*(a-b)^2 := by
    rw [div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (a-b))]
  calc
    _ ≤ a*(a/b-1) := mul_le_mul_of_nonneg_left h ha.le
    _ = (a-b) + (a-b)^2/b := by field_simp; ring
    _ ≤ _ := by linarith

theorem coin_bounds {x z : ℝ} (hx : |x| ≤ 1/2) (hz : |z| ≤ 1/2) :
    0 ≤ bernKL (bias x) (bias z) ∧ bernKL (bias x) (bias z) ≤ 2*(x-z)^2 := by
  obtain ⟨hx1,hx2⟩ := coin_range hx
  obtain ⟨hz1,hz2⟩ := coin_range hz
  have hx3 : 0 < bias x := by linarith
  have hx4 : 0 < 1-bias x := by linarith
  have hz3 : 0 < bias z := by linarith
  have hz4 : 1/4 ≤ 1-bias z := by linarith
  have hz5 : 0 < 1-bias z := by linarith
  constructor
  · have hl := term_ge hx3.le hz3.le (fun _ => hz3)
    have hr := term_ge hx4.le hz5.le (fun _ => hz5)
    unfold bernKL term
    linarith only [hl,hr]
  · unfold bernKL
    have hl := term_upper hx3 hz1
    have hr := term_upper hx4 hz4
    have he : 2*(x-z)^2 = 8*(bias x - bias z)^2 := by unfold bias; ring
    linarith only [hl,hr,he]

variable {H D I Y : Type*} [Fintype H] [Fintype D] [Fintype I]

def bump (P x : D → H → ℝ) (d : D) (h : H) := P d h * (1 + x d h)

def bill (P x z : D → H → ℝ) :=
  ∑ d, ∑ h, P d h * bernKL (bias (x d h)) (bias (z d h))

def energy (P x z : D → H → ℝ) :=
  ∑ d, ∑ h, P d h * (x d h - z d h)^2

theorem one_step {P R x z : D → H → ℝ}
    (hP : ∀ d h, 0 ≤ P d h) (hR : ∀ d h, 0 < R d h)
    (hx : ∀ d h, |x d h| ≤ 1/2) (hz : ∀ d h, |z d h| ≤ 1/2) :
    (jointKL (bump P x) (bump R z) + jointKL (bump P (-x)) (bump R (-z)))/2 =
      jointKL P R + bill P x z := by
  simp only [jointKL, kl, bill, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun d _ => sum_congr rfl fun h _ => ?_
  simpa only [term, bump, Pi.neg_apply, div_eq_mul_inv] using
    atom_drift (hP d h) (hR d h) (hx d h) (hz d h)

theorem bill_bounds {P x z : D → H → ℝ} (hP : ∀ d h, 0 ≤ P d h)
    (hx : ∀ d h, |x d h| ≤ 1/2) (hz : ∀ d h, |z d h| ≤ 1/2) :
    0 ≤ bill P x z ∧ bill P x z ≤ 2 * energy P x z := by
  constructor
  · exact sum_nonneg fun d _ => sum_nonneg fun h _ => mul_nonneg (hP d h)
      (coin_bounds (hx d h) (hz d h)).1
  · simp only [bill, energy, mul_sum, mul_left_comm (2 : ℝ)]
    exact sum_le_sum fun d _ => sum_le_sum fun h _ =>
      mul_le_mul_of_nonneg_left (coin_bounds (hx d h) (hz d h)).2 (hP d h)

structure State (H D : Type*) [Fintype H] [Fintype D] where
  q : Law H
  μ : Law D
  μpos : ∀ d, 0 < μ.prob d
  K : Kernel H D

namespace State

def P (s : State H D) := joint s.q.prob s.K

lemma P_nonneg (s : State H D) (d : D) (h : H) : 0 ≤ s.P d h :=
  joint_nonneg s.q.nonneg s.K d h

lemma row_sum (s : State H D) (h : H) : ∑ d, s.P d h = s.q.prob h :=
  sum_joint s.q.prob s.K h

lemma total (s : State H D) : (∑ d, ∑ h, s.P d h) = 1 := by
  rw [sum_comm]
  simp only [row_sum, s.q.total]

end State

structure Move (s : State H D) where
  x : D → H → ℝ
  z : D → ℝ
  xsmall : ∀ d h, |x d h| ≤ 1/2
  zsmall : ∀ d, |z d| ≤ 1/2
  center : (∑ d, ∑ h, s.P d h * x d h) = 0
  maskCenter : (∑ d, s.μ.prob d * z d) = 0

namespace Move

variable {s : State H D} (m : Move s)

def flip : Move s where
  x := -m.x
  z := -m.z
  xsmall := by simpa only [Pi.neg_apply,abs_neg] using m.xsmall
  zsmall := by simpa only [Pi.neg_apply,abs_neg] using m.zsmall
  center := by simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, m.center, neg_zero]
  maskCenter := by simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, m.maskCenter, neg_zero]

def mask : Law D where
  prob d := s.μ.prob d * (1 + m.z d)
  nonneg d := mul_nonneg (s.μ.nonneg d) (mul_pos_of_bound (m.zsmall d)).le
  total := by simp only [mul_add, mul_one, sum_add_distrib, s.μ.total, m.maskCenter, add_zero]

lemma bump_nonneg (d : D) (h : H) : 0 ≤ bump s.P m.x d h :=
  mul_nonneg (s.P_nonneg d h) (mul_pos_of_bound (m.xsmall d h)).le

def row : Law H where
  prob h := ∑ d, bump s.P m.x d h
  nonneg h := sum_nonneg fun d _ => m.bump_nonneg d h
  total := by
    rw [sum_comm]
    simp only [bump, mul_add, mul_one, sum_add_distrib, s.total, m.center, add_zero]

def next : State H D where
  q := m.row
  μ := m.mask
  μpos d := mul_pos (s.μpos d) (mul_pos_of_bound (m.zsmall d))
  K := (represent_joint m.row m.mask _ m.bump_nonneg (fun _ => rfl)).choose

theorem next_P : m.next.P = bump s.P m.x :=
  (represent_joint m.row m.mask _ m.bump_nonneg (fun _ => rfl)).choose_spec

theorem fair_atom (d : D) (h : H) :
    (m.next.P d h + m.flip.next.P d h) / 2 = s.P d h := by
  rw [next_P, next_P]
  simp only [bump, flip, Pi.neg_apply]
  ring

theorem fair_row (h : H) :
    (m.next.q.prob h + m.flip.next.q.prob h) / 2 = s.q.prob h := by
  rw [← State.row_sum, ← State.row_sum, ← State.row_sum, ← sum_add_distrib,
    div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  simpa only [div_eq_mul_inv] using m.fair_atom d h

theorem fair_mask (d : D) :
    (m.next.μ.prob d + m.flip.next.μ.prob d) / 2 = s.μ.prob d := by
  simp only [next, mask, flip, Pi.neg_apply]
  ring

def maskScore (d : D) (_ : H) := m.z d

def charge := bill s.P m.x m.maskScore

def square := energy s.P m.x m.maskScore

lemma charge_bounds : 0 ≤ m.charge ∧ m.charge ≤ 2 * m.square :=
  bill_bounds s.P_nonneg m.xsmall (fun d _ => m.zsmall d)

variable [DecidableEq Y]

lemma next_Gibbs (r : Law H) (y : D → H → Y) (p : H → ℝ) (Z : ℝ) :
    Gibbs r m.next.μ y p Z = bump (Gibbs r s.μ y p Z) m.maskScore := by
  ext d h
  simp only [next, mask, Gibbs, bump, maskScore]
  ring

theorem fair_KL {r : Law H} (hr : ∀ h, 0 < r.prob h) (y : D → H → Y) (p : H → ℝ)
    {Z : ℝ} (hZ : 0 < Z) :
    (jointKL m.next.P (Gibbs r m.next.μ y p Z) +
     jointKL m.flip.next.P (Gibbs r m.flip.next.μ y p Z))/2 =
    jointKL s.P (Gibbs r s.μ y p Z) + m.charge := by
  rw [next_P, next_P, next_Gibbs, next_Gibbs]
  exact one_step s.P_nonneg (Gibbs_pos hr s.μpos y p hZ) m.xsmall
    (z := m.maskScore) (fun d _ => m.zsmall d)

end Move

inductive Tree (I H D : Type*) [Fintype I] [Fintype H] [Fintype D] :
    State H D → Type _ where
  | leaf {s : State H D} : Tree I H D s
  | node {s : State H D} (α : Law I) (step : I → Move s)
      (plus : ∀ i, Tree I H D (step i).next)
      (minus : ∀ i, Tree I H D (step i).flip.next) : Tree I H D s

namespace Tree

def finish (f : State H D → ℝ) : {s : State H D} → Tree I H D s → ℝ
  | s, .leaf => f s
  | _, .node α _ l r =>
    ∑ i, α.prob i * ((finish f (l i) + finish f (r i))/2)

def spend (g : {s : State H D} → Move s → ℝ) : {s : State H D} → Tree I H D s → ℝ
  | _, .leaf => 0
  | _, .node α t l r =>
    ∑ i, α.prob i * (g (t i) + (spend g (l i) + spend g (r i))/2)

variable {s : State H D}

theorem telescope (T : Tree I H D s) (f : State H D → ℝ) (g : {s : State H D} → Move s → ℝ)
    (step : ∀ {s : State H D} (m : Move s),
      (f m.next + f m.flip.next)/2 = f s + g m) :
    finish f T = f s + spend g T := by
  induction T with
  | leaf => simp [finish,spend]
  | @node s α t l r ihl ihr =>
    rw [finish,spend]
    have hc : f s = ∑ i, α.prob i * f s := by rw [← sum_mul, α.total, one_mul]
    conv_rhs => lhs; rw [hc]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ihl i, ihr i, ← mul_add]
    apply congrArg (fun x => α.prob i * x)
    linarith only [step (t i)]

lemma spend_zero (T : Tree I H D s) : spend (fun _ => 0) T = 0 := by
  induction T with
  | leaf => rfl
  | node _ _ _ _ ihl ihr => simp [spend,ihl,ihr]

theorem finish_linear (T : Tree I H D s) (f g : State H D → ℝ) (a b : ℝ) :
    finish (fun s => a * f s + b * g s) T = a * finish f T + b * finish g T := by
  induction T with
  | leaf => rfl
  | node α t l r ihl ihr =>
    rw [finish, finish, finish, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ihl i,ihr i]
    ring

theorem finish_const (T : Tree I H D s) (a : ℝ) : finish (fun _ => a) T = a := by
  induction T with
  | leaf => rfl
  | node α t l r ihl ihr =>
    rw [finish]
    simp only [ihl,ihr,← sum_mul,α.total]
    ring

theorem finish_mono (T : Tree I H D s) {f g : State H D → ℝ}
    (h : ∀ s, f s ≤ g s) : finish f T ≤ finish g T := by
  induction T with
  | leaf => exact h _
  | node α t l r ihl ihr =>
    rw [finish,finish]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (α.nonneg i)
    linarith only [ihl i,ihr i]

theorem finish_atom (T : Tree I H D s) (d : D) (h : H) :
    finish (fun u => u.P d h) T = s.P d h := by
  rw [telescope T _ (fun _ => 0), spend_zero, add_zero]
  intro s m
  simpa using m.fair_atom d h

theorem finish_row (T : Tree I H D s) (h : H) :
    finish (fun u => u.q.prob h) T = s.q.prob h := by
  rw [telescope T _ (fun _ => 0), spend_zero, add_zero]
  intro s m
  simpa using m.fair_row h

theorem finish_cost (T : Tree I H D s) (p : H → ℝ) :
    finish (fun u => cost u.q p) T = cost s.q p := by
  rw [telescope T _ (fun _ => 0), spend_zero, add_zero]
  intro s m
  simp only [cost, add_zero, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun h _ => ?_
  linear_combination p h * m.fair_row h

theorem spend_charge (T : Tree I H D s) :
    0 ≤ spend Move.charge T ∧ spend Move.charge T ≤ 2 * spend Move.square T := by
  induction T with
  | leaf => simp [spend]
  | node α t l r ihl ihr =>
    rw [spend, spend, mul_sum]
    constructor
    · refine sum_nonneg fun i _ => mul_nonneg (α.nonneg i) ?_
      linarith only [(t i).charge_bounds.1,(ihl i).1,(ihr i).1]
    · refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm (2:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (α.nonneg i)
      linarith only [(t i).charge_bounds.2,(ihl i).2,(ihr i).2]

variable [Fintype Y] [DecidableEq Y] {r : Law H}

omit [Fintype Y] in

theorem finish_KL (T : Tree I H D s) (hr : ∀ h, 0 < r.prob h)
    (y : D → H → Y) (p : H → ℝ) {Z : ℝ} (hZ : 0 < Z) :
    finish (fun u => jointKL u.P (Gibbs r u.μ y p Z)) T =
      jointKL s.P (Gibbs r s.μ y p Z) + spend Move.charge T := by
  apply telescope
  exact fun m => m.fair_KL hr y p hZ

def value (r : Law H) (y : D → H → Y) (u : State H D) :=
  cellPotential u.q.prob r.prob u.μ y

theorem potential_charge (T : Tree I H D s) (hr : ∀ h, 0 < r.prob h)
    (y : D → H → Y) (p : H → ℝ)
    (hp : ∀ w, dual s.q r s.μ y p ≤ dual s.q r s.μ y w)
    (hstart : s.P = Gibbs r s.μ y p (partition r s.μ y p)) :
    value r y s - 2 * spend Move.charge T ≤ finish (value r y) T := by
  let Z := partition r s.μ y p
  let left (u : State H D) :=
    1 * (1 * cost u.q p + 1 * (2 * log Z)) + (-2) * jointKL u.P (Gibbs r u.μ y p Z)
  have hs (u : State H D) : left u ≤ value r y u := by
    have hc := comparison u.q hr u.μpos y p (partition_pos r s.μ y p) u.K
    simpa only [left,value,Z,State.P,one_mul,neg_mul,sub_eq_add_neg] using hc
  have hf : finish left T ≤ finish (value r y) T := finish_mono T hs
  unfold left at hf
  rw [finish_linear,finish_linear,finish_cost,finish_const,
    finish_KL T hr y p (partition_pos r s.μ y p)] at hf
  obtain ⟨_,_,_,hdual⟩ := Gibbs_attains s.q hr s.μpos y hp
  have hzero : jointKL s.P (Gibbs r s.μ y p Z) = 0 := by
    rw [hstart]
    simp [Z,jointKL,kl]
  rw [hzero] at hf
  change cellPotential _ _ _ _ - _ ≤ _
  rw [hdual, dual]
  change cost s.q p + 2 * log Z - _ ≤ _
  linarith only [hf]

theorem potential_loss (T : Tree I H D s) (hr : ∀ h, 0 < r.prob h)
    (y : D → H → Y) (p : H → ℝ)
    (hp : ∀ w, dual s.q r s.μ y p ≤ dual s.q r s.μ y w)
    (hstart : s.P = Gibbs r s.μ y p (partition r s.μ y p)) :
    value r y s - 4 * spend Move.square T ≤ finish (value r y) T := by
  linarith only [T.potential_charge hr y p hp hstart,T.spend_charge.2]

theorem exists_start {q : Law H} (hq : ∀ h, 0 < q.prob h)
    (hr : ∀ h, 0 < r.prob h) {μ : Law D} (hm : ∀ d, 0 < μ.prob d)
    (y : D → H → Y) :
    ∃ K : Kernel H D, ∀ T : Tree I H D ⟨q,μ,hm,K⟩,
      cellPotential q.prob r.prob μ y - 4 * spend Move.square T ≤ finish (value r y) T := by
  obtain ⟨p,K,hp,hK,_⟩ := strong_duality hq hr hm y
  exact ⟨K,fun T => T.potential_loss hr y p hp hK⟩

end Tree

theorem uniform_energy {s : State H D} (α : Law I)
    (hu : ∀ i, α.prob i = (Fintype.card I : ℝ)⁻¹)
    (m : I → Move s) (ε : ℝ) (v : I → D → H → ℝ) (c : I → D → ℝ)
    (hv : ∀ i d h, (m i).x d h = ε * v i d h)
    (hc : ∀ i d, (m i).z d = ε * c i d) :
    ∑ i, α.prob i * (m i).square =
      (ε^2 / Fintype.card I) * ∑ d, ∑ h, s.P d h * ∑ i, (v i d h - c i d)^2 := by
  simp only [Move.square,energy,Move.maskScore,hu,hv,hc,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun i _ => ?_
  ring

end SampleCompression.Drift
