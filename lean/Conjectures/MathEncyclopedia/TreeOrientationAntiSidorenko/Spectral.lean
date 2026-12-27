import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Tree
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Base

section
section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W]

def bias (A : W → W → Prop) : W → ℝ := act (skew A) (fun _ => 1)

def response (A : W → W → Prop) (b : Bool) (L : W → ℝ) (x : W) : ℝ :=
  if b then bias A x + act (skew A) L x else -(bias A x + act (skew A) L x)

def Bound (A : W → W → Prop) (f : W → ℝ) (m : ℝ) (L : W → ℝ) (l : ℝ) : Prop :=
  ∀ (b : Bool) (x : W),
    step (skew A) b f x ≤ Real.exp m * (1 + response A b L x - l)

omit [Fintype W] in
theorem kernel_range (A : W → W → Prop) (b : Bool) (x y : W) :
    0 ≤ (1 + if b then skew A x y else skew A y x) ∧
    (1 + if b then skew A x y else skew A y x) ≤ 2 := by
  have ha := abs_le.mp (skew_abs_le A x y)
  have hb := abs_le.mp (skew_abs_le A y x)
  split_ifs <;> constructor <;> linarith

theorem step_positive (A : W → W → Prop) (b : Bool) {f : W → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : W) : 0 ≤ step (skew A) b f x :=
  spe_avg_nn fun y => mul_nonneg (kernel_range A b x y).1 (hf y)

theorem step_order (A : W → W → Prop) (b : Bool) {f g : W → ℝ}
    (h : ∀ y, f y ≤ g y) (x : W) : step (skew A) b f x ≤ step (skew A) b g x :=
  spe_avg_mono fun y => mul_le_mul_of_nonneg_left (h y) (kernel_range A b x y).1

theorem msg_positive (A : W → W → Prop) (s : Signed) (x : W) : 0 ≤ msg (skew A) s x := by
  induction s generalizing x with
  | node n d c ih =>
    rw [msg]
    exact Finset.prod_nonneg (fun i _ => step_positive A (d i) (ih i) x)

theorem bound_range {A : W → W → Prop} {f L : W → ℝ} {m l : ℝ}
    (hf : ∀ x, 0 ≤ f x) (h : Bound A f m L l) (b : Bool) (x : W) :
    |response A b L x| ≤ 1 - l := by
  have hx (a : Bool) : 0 ≤ 1 + response A a L x - l :=
    nonneg_of_mul_nonneg_right ((step_positive A a hf x).trans (h a x)) (Real.exp_pos m)
  have hu := hx true
  have hv := hx false
  simp only [response, Bool.false_eq_true, ↓reduceIte] at hu hv
  cases b <;> rw [abs_le] <;> simp only [response, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

theorem bound_mean [Nonempty W] {A : W → W → Prop} {f L : W → ℝ} {m l : ℝ}
    (h : Bound A f m L l) : avg f ≤ Real.exp (m-l) := by
  obtain ⟨x⟩ := ‹Nonempty W›
  have hp := h true x
  have hn := h false x
  rw [step_true] at hp
  rw [step_false_skew] at hn
  simp only [response, Bool.false_eq_true, ↓reduceIte] at hp hn
  refine le_trans (b := Real.exp m * (1-l)) (by linarith only [hp, hn]) ?_
  rw [sub_eq_add_neg m, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-l)]) (Real.exp_pos _).le

theorem response_linear [Nonempty W] (A : W → W → Prop) (b : Bool) (L : W → ℝ)
    (x : W) :
    step (skew A) b (fun y => 1+L y) x = 1 + response A b L x + avg L := by
  cases b
  · rw [step_false_skew, spe_avg_add, spe_avg_const, act_add (skew A) (fun _ => 1) L x]
    simp only [response, bias, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [step_true, spe_avg_add, spe_avg_const, act_add (skew A) (fun _ => 1) L x]
    simp only [response, bias, ↓reduceIte]
    ring

theorem affine_bound [Nonempty W] {A : W → W → Prop} {f L E : W → ℝ} {m : ℝ}
    (he : ∀ y, 0 ≤ E y) (h : ∀ y, f y ≤ Real.exp m * (1 + L y + E y)) :
    Bound A f m L (-avg L - 2 * avg E) := by
  intro b x
  refine (step_order A b h x).trans ?_
  have hx := response_linear A b L x
  unfold step at hx ⊢
  let g := fun y => 1 + if b then skew A x y else skew A y x
  have hm (y : W) :
      g y * (Real.exp m * (1 + L y + E y)) ≤
      Real.exp m * (g y * (1+L y) + 2*E y) := by
    rw [mul_left_comm, mul_add (g y)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right (kernel_range A b x y).2 (he y)) _)
      (Real.exp_pos _).le
  refine (spe_avg_mono hm).trans ?_
  rw [spe_avg_smul, spe_avg_add, spe_avg_smul]
  have hl : avg (fun y => g y * (1 + L y)) = 1 + response A b L x + avg L := hx
  rw [hl]
  exact le_of_eq (by ring)

end Arbor
end
end

section
noncomputable section
namespace Arbor

def Signed.flip : Signed → Signed
  | .node n d c => .node n (fun i => !(d i)) (fun i => (c i).flip)

theorem Signed.shape_flip (s : Signed) : s.flip.shape = s.shape := by
  induction s with
  | node n d c ih =>
    rw [flip, shape, shape]
    exact congrArg (Shape.node n) (funext ih)

theorem Signed.flip_flip (s : Signed) : s.flip.flip = s := by
  induction s with
  | node n d c ih =>
    rw [flip, flip]
    simp only [Bool.not_not, ih]

def oprel {W : Type*} (A : W → W → Prop) : W → W → Prop := fun x y => A y x

theorem oprel_oprel {W : Type*} (A : W → W → Prop) : oprel (oprel A) = A := rfl

variable {W : Type*} [Fintype W]

omit [Fintype W] in
theorem skew_oprel (A : W → W → Prop) (x y : W) : skew (oprel A) x y = skew A y x := by
  classical
  rfl

theorem step_oprel (A : W → W → Prop) (d : Bool) (f : W → ℝ) :
    step (skew (oprel A)) d f = step (skew A) (!d) f := by
  funext x
  cases d <;> simp [step, skew_oprel]

theorem msg_flip (A : W → W → Prop) (s : Signed) :
    msg (skew A) s.flip = msg (skew (oprel A)) s := by
  induction s with
  | node n d c ih =>
    rw [Signed.flip, msg, msg]
    simp only [ih, step_oprel]

theorem act_oprel (A : W → W → Prop) (f : W → ℝ) (x : W) :
    act (skew (oprel A)) f x = -act (skew A) f x := by
  rw [act, act, ← spe_avg_neg]
  exact spe_avg_congr fun y => by rw [skew_oprel, skew_swap A y x, neg_mul]

theorem response_oprel (A : W → W → Prop) (d : Bool) (L : W → ℝ) (x : W) :
    response (oprel A) (!d) L x = response A d L x := by
  cases d <;> simp [response, bias, act_oprel] <;> ring

theorem bound_flip {A : W → W → Prop} {m l : ℝ} {L : W → ℝ} {s : Signed}
    (h : Bound (oprel A) (msg (skew (oprel A)) s) m L l) :
    Bound A (msg (skew A) s.flip) m L l := by
  intro b x
  have h' := h (!b) x
  rwa [step_oprel, Bool.not_not, response_oprel, ← msg_flip] at h'

def turn (s : Signed) (b : Bool) := if b then s else s.flip

theorem shape_turn (s : Signed) (b : Bool) : (turn s b).shape = s.shape := by
  cases b <;> simp [turn, Signed.shape_flip]

end Arbor
end
end

section
noncomputable section
namespace Arbor

open Jet

structure Entry where
  a : ℝ → ℝ
  b : ℝ → ℝ
  g : ℝ
  j : ℝ

inductive Chart : Type
  | node (n : ℕ) (d e : Fin n → Bool) (kid : Fin n → Chart) (val : Entry)

namespace Chart

def entry : Chart → Entry
  | .node _ _ _ _ x => x

def shape : Chart → Shape
  | .node n _ _ c _ => .node n (fun i => (c i).shape)

def signed : Chart → Signed
  | .node n d e c _ => .node n d (fun i => turn (c i).signed (d i == e i))

theorem signed_shape (p : Chart) : p.signed.shape = p.shape := by
  induction p with
  | node n d e c v ih =>
    rw [signed, Signed.shape, shape]
    exact congrArg (Shape.node n) (funext fun i => (shape_turn _ _).trans (ih i))

def sum (w : Entry → ℝ) : Chart → ℝ
  | .node n _ _ c v => w v + ∑ i : Fin n, sum w (c i)

def Inside (f : ℝ → ℝ) (r v : ℝ) : Prop :=
  f 0 = r ∧ (r = 0 ∨ r = 1) ∧ 0 ≤ f q ∧ f q ≤ 1 ∧
    0 ≤ f q - r + 2*q*r ∧ f q - r ≤ q*(1-r) ∧ Valid f v

def cond (v : Entry) : Prop := Inside v.a (v.a 0) v.g ∧ Inside v.b (v.b 0) v.j

def row {n : ℕ} (c : Fin n → Chart) (d : Fin n → Bool) (z : ℝ) : ℝ :=
  ∑ i, bandSign (d i) * (1-z*(c i).entry.b z)

def col {n : ℕ} (c : Fin n → Chart) (e : Fin n → Bool) (z : ℝ) : ℝ :=
  ∑ i, bandSign (e i) * (c i).entry.a z

def ValidTree : Chart → Prop
  | .node _ d e c v => (∀ i, ValidTree (c i)) ∧ cond v ∧
      v.a = row c d ∧ v.b = col c e

def rate (η : ℝ) := 4*(1+η)/(1-4*q^2)

def localCost (η : ℝ) (v : Entry) :=
  v.j + η*v.g - rate η * (Jet.slope v.b)^2

def net (η : ℝ) (p : Chart) := p.sum (localCost η)

def demand (p : Chart) := cap p.entry.b p.entry.j

structure Stage where
  n : ℕ
  e : Fin n → Bool
  kid : Fin n → Chart
  b : ℝ → ℝ
  j : ℝ

namespace Stage

def shape (x : Stage) : Shape := .node x.n (fun i => (x.kid i).shape)
def total (η : ℝ) (x : Stage) :=
  ∑ i, (net η (x.kid i) + rate η * demand (x.kid i))

def Ready (η : ℝ) (x : Stage) : Prop :=
  (∀ i, (x.kid i).ValidTree) ∧
  Inside x.b (x.b 0) x.j ∧
  x.b = col x.kid x.e ∧
  (1 + rate η*q^2) * x.j + x.total η ≤ 0

def close (x : Stage) (d : Fin x.n → Bool) (g : ℝ) : Chart :=
  Chart.node x.n d x.e x.kid ⟨row x.kid d,x.b,g,x.j⟩

theorem close_valid {η : ℝ} {x : Stage} (h : x.Ready η) {d : Fin x.n → Bool} {g : ℝ}
    (ha : Inside (row x.kid d) (grandBit x.n) g) : (x.close d g).ValidTree := by
  have ha' := ha
  rw [← ha.1] at ha'
  exact ⟨h.1,⟨ha',h.2.1⟩,rfl,h.2.2.1⟩

theorem close_cost {η : ℝ} {x : Stage} (h : x.Ready η) (d : Fin x.n → Bool) (g : ℝ) :
    net η (x.close d g) + rate η * demand (x.close d g) ≤
      η*g-rate η*(∑ i, demand (x.kid i)) := by
  have h0 := h.2.2.2
  simp only [total,Finset.sum_add_distrib,← Finset.mul_sum] at h0
  simp only [net, close, Chart.sum,localCost,demand,entry,cap] at *
  linarith only [h0]

end Stage
end Chart
end Arbor
end
end

section
noncomputable section
namespace Arbor.Jet

open Finset Filter

theorem value_weighted {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → Vec n) (s : ι → Bool) (z : ℝ) :
    value (∑ i, bandSign (s i) • w i) z = ∑ i, bandSign (s i) * value (w i) z := by
  simp only [value, Energy.coord_sum, PiLp.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]

theorem Fit.weighted {n : ℕ} {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {w : ι → Vec n}
    (h : ∀ i, Fit (f i) (w i)) (s : ι → Bool) :
    Fit (fun z => ∑ i, bandSign (s i) * f i z) (∑ i, bandSign (s i) • w i) := by
  intro z
  dsimp only
  rw [value_weighted, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h i z]
  ring

private def padOne {n : ℕ} (v : Vec n) : Vec (n+1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => v i) 0)

private theorem padOne_value {n : ℕ} (v : Vec n) (z : ℝ) :
    value (padOne v) z = value v z := by
  rw [value, Fin.sum_univ_castSucc]
  simp only [padOne, PiLp.toLp_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
    zero_mul, add_zero, value]

private theorem padOne_norm {n : ℕ} (v : Vec n) : ‖padOne v‖^2 = ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc, PiLp.norm_sq_eq_of_L2]
  simp [padOne]

theorem Fit.pad {n : ℕ} {f : ℝ → ℝ} {v : Vec n} (h : Fit f v)
    {m : ℕ} (hm : n ≤ m) : ∃ w : Vec m, Fit f w ∧ ‖w‖^2 = ‖v‖^2 := by
  induction hm with
  | refl => exact ⟨v,h,rfl⟩
  | @step m hm ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨padOne w, ?_, (padOne_norm w).trans he⟩
    intro z
    rw [padOne_value]
    exact hw z

def stepVec {n : ℕ} (c : ℝ) (v : Vec n) : Vec (n+1) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (-c) (fun i => -q*v i))

theorem stepVec_value {n : ℕ} (c : ℝ) (v : Vec n) (z : ℝ) :
    value (stepVec c v) z = -c - z * value v z := by
  rw [value, Fin.sum_univ_succ, value]
  simp only [stepVec, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, pow_zero, mul_one, pow_succ, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg (-c + ·)
  refine sum_congr rfl fun i _ => ?_
  have hq := q_pos.ne'
  field_simp

theorem stepVec_norm {n : ℕ} (c : ℝ) (v : Vec n) :
    ‖stepVec c v‖^2 = c^2 + q^2*‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
  simp only [stepVec, PiLp.toLp_apply,Fin.cons_zero,Fin.cons_succ,Real.norm_eq_abs,
    sq_abs, mul_pow, neg_sq, mul_sum]

theorem Fit.stepVec_fit {n : ℕ} {f : ℝ → ℝ} {v : Vec n} (h : Fit f v) (a : ℝ) :
    Fit (fun z => a - z*f z) (stepVec (f q) v) := by
  intro z
  dsimp only
  rw [stepVec_value,h z]
  ring

theorem slope_step (f : ℝ → ℝ) (a : ℝ) :
    slope (fun z => a - z*f z) = -f q := by
  rw [slope]
  have hq := q_pos.ne'
  field_simp
  ring

theorem Fit.step {n : ℕ} {f : ℝ → ℝ} {v : Vec n} (h : Fit f v) (a : ℝ) :
    Valid (fun z => a - z*f z) (‖v‖^2) := by
  refine ⟨sq_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  obtain ⟨u,hu,he⟩ := (h.stepVec_fit a).pad hm
  refine ⟨u,hu,?_⟩
  rw [he, stepVec_norm,cap,slope_step,neg_sq]

theorem valid_const (a : ℝ) : Valid (fun _ => a) 0 := by
  refine ⟨le_rfl,Eventually.of_forall fun n => ⟨0,?_,?_⟩⟩
  · intro z
    simp [value]
  · simp [cap,slope]

end Arbor.Jet
end
end

section
noncomputable section
namespace Arbor
open Jet

namespace Chart

theorem rate_pos {η : ℝ} (hη : 0 ≤ η) : 0 ≤ rate η := by
  unfold rate
  exact div_nonneg (by positivity) (by norm_num [q])

theorem rate_identity (η : ℝ) :
    4 * ((1+rate η*q^2)+η) = rate η := by
  norm_num [rate,q]
  ring

theorem inside_step {n : ℕ} {f : ℝ → ℝ} {w : Vec n} (hw : Fit f w)
    (j : ℕ) (hf : f q ∈ Set.Icc (grandBit j - 1) (2 * grandBit j)) :
    Inside (fun z => grandBit j - z*f z) (grandBit j) (‖w‖^2) := by
  obtain ⟨hl,hu⟩ := hf
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, hw.step _⟩ <;>
    unfold grandBit at * <;> split_ifs at * <;> norm_num [q] at * <;> linarith

theorem ValidTree.cond_at {t : Chart} (h : t.ValidTree) : cond t.entry := by
  cases t with
  | node n d e c v => exact h.2.1

theorem demand_nonneg {t : Chart} (h : t.ValidTree) : 0 ≤ demand t := by
  have hj := h.cond_at.2.2.2.2.2.2.2.1
  unfold demand cap
  positivity

namespace Stage

variable {n k : ℕ} {η : ℝ}

def raw (x : Stage) (d : Fin x.n → Bool) (z : ℝ) :=
  ∑ j, bandSign (d j) * (x.kid j).entry.b z

theorem row_raw (x : Stage) (d : Fin x.n → Bool)
    (hs : (∑ j, bandSign (d j)) = grandBit (Fintype.card (Fin x.n))) :
    row x.kid d = fun z => grandBit x.n - z * x.raw d z := by
  funext z
  rw [Fintype.card_fin] at hs
  unfold row raw
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hs, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem row_input (x : Stage) (d : Fin x.n → Bool) (u : Fin x.n → Vec k)
    (hw : ∀ j, Fit (x.kid j).entry.b (u j))
    (hs : (∑ j, bandSign (d j)) = grandBit (Fintype.card (Fin x.n)))
    (hg : x.raw d q ∈ Set.Icc (grandBit (Fintype.card (Fin x.n))-1)
        (2*grandBit (Fintype.card (Fin x.n)))) :
    Inside (row x.kid d) (grandBit x.n) (‖∑ j, bandSign (d j) • u j‖^2) := by
  rw [x.row_raw d hs]
  rw [Fintype.card_fin] at hg
  exact inside_step (Fit.weighted hw d) _ hg

def sums (x : Fin n → Stage) (s : ∀ i, Fin (x i).n → Bool) (t : Fin n → Bool)
    (z : ℝ) := ∑ i, bandSign (t i) * (x i).raw (s i) z

theorem col_raw (x : Fin n → Stage) (s : ∀ i, Fin (x i).n → Bool) (t : Fin n → Bool)
    (g : Fin n → ℝ)
    (hs : ∀ i, (∑ j, bandSign (s i j)) = grandBit (Fintype.card (Fin (x i).n)))
    (ht : (∑ i, bandSign (t i) * grandBit (Fintype.card (Fin (x i).n))) =
        grandBit (∑ i, Fintype.card (Fin (x i).n))) :
    col (fun i => (x i).close (s i) (g i)) t =
      fun z => grandBit (∑ i, Fintype.card (Fin (x i).n)) - z * sums x s t z := by
  funext z
  rw [← ht]
  simp only [col,close,entry,sums]
  have he (i : Fin n) : row (x i).kid (s i) z =
      grandBit (Fintype.card (Fin (x i).n)) - z * (x i).raw (s i) z := by
    rw [(x i).row_raw (s i) (hs i), Fintype.card_fin]
  simp only [he,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem all_inputs (x : Fin n → Stage) (hx : ∀ i, (x i).Ready η) :
    ∃ (k : ℕ) (w : ∀ i, Fin (x i).n → Vec k), ∀ i j,
      Fit ((x i).kid j).entry.b (w i j) ∧ ‖w i j‖^2 ≤ demand ((x i).kid j) := by
  classical
  have h : ∀ᶠ k : ℕ in Filter.atTop, ∀ i j, ∃ u : Vec k,
      Fit ((x i).kid j).entry.b u ∧ ‖u‖^2 ≤ demand ((x i).kid j) := by
    apply Filter.eventually_all.2
    intro i
    apply Filter.eventually_all.2
    intro j
    exact ((hx i).1 j).cond_at.2.2.2.2.2.2.2.2
  obtain ⟨k,hk⟩ := h.exists
  choose w h0 using hk
  exact ⟨k,w,h0⟩

end Stage
end Chart
end Arbor
end
end

section
noncomputable section
namespace Arbor
open Jet

namespace Chart.Stage

variable {n k : ℕ} {η : ℝ}

theorem combine_cost (x : Fin n → Stage) (hx : ∀ i, (x i).Ready η)
    (s : ∀ i, Fin (x i).n → Bool) (g : Fin n → ℝ) (j : ℝ)
    (he : (1+rate η*q^2)*j + η * ∑ i, g i ≤
      rate η * ∑ i, ∑ k, demand ((x i).kid k)) :
    (1+rate η*q^2)*j +
        ∑ i, (net η ((x i).close (s i) (g i)) + rate η * demand ((x i).close (s i) (g i))) ≤ 0 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => close_cost (hx i) (s i) (g i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  linarith only [he,h]

theorem select (x : Fin n → Stage) (hx : ∀ i, (x i).Ready η) (hη : 0 ≤ η) :
    ∃ y : Stage, y.Ready η ∧ y.shape = .node n (fun i => (x i).shape) := by
  obtain ⟨k,w,hw⟩ := all_inputs x hx
  let B (i : Fin n) (j : Fin (x i).n) := ((x i).kid j).entry.b q
  have hb (i : Fin n) (j : Fin (x i).n) : 0 ≤ B i j ∧ B i j ≤ 1 :=
    let h := ((hx i).1 j).cond_at.2
    ⟨h.2.2.1,h.2.2.2.1⟩
  have hr := rate_pos hη
  have h1 : 0 ≤ 1 + rate η*q^2 := by positivity
  obtain ⟨s,t,hs,ht,hsg,htg,hen⟩ := grand_order_energy B hb w (1+rate η*q^2) η h1 hη
  let v (i : Fin n) := ∑ j, bandSign (s i j) • w i j
  let V := ∑ i, bandSign (t i) • v i
  let g (i : Fin n) := ‖v i‖^2
  let j := ‖V‖^2
  let c (i : Fin n) := (x i).close (s i) (g i)
  have hv (i : Fin n) : Fit ((x i).raw (s i)) (v i) :=
    Fit.weighted (fun a => (hw i a).1) (s i)
  have hV : Fit (sums x s t) V := Fit.weighted hv t
  have hcol : Inside (col c t) (grandBit (∑ i, Fintype.card (Fin (x i).n))) j := by
    unfold c
    rw [col_raw x s t g hs ht]
    exact inside_step hV _ htg
  have hc (i : Fin n) : (c i).ValidTree :=
    close_valid (hx i) (row_input (x i) (s i) (w i) (fun a => (hw i a).1) (hs i) (hsg i))
  have hen' : (1+rate η*q^2)*j + η * ∑ i, g i ≤
      rate η * ∑ i, ∑ a, demand ((x i).kid a) := by
    rw [rate_identity] at hen
    exact hen.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => (hw i a).2) hr)
  let y : Stage := ⟨n,t,c,col c t,j⟩
  have hc0 := hcol
  rw [← hcol.1] at hc0
  exact ⟨y,⟨hc,hc0,rfl,combine_cost x hx s g j hen'⟩,rfl⟩

theorem choose_shape (hη : 0 ≤ η) (a : Shape) :
    ∃ x : Stage, x.Ready η ∧ x.shape = a := by
  induction a with
  | node n c ih =>
    choose x hx hs using ih
    obtain ⟨y,hy,he⟩ := select x hx hη
    exact ⟨y,hy,he.trans (congrArg (Shape.node n) (funext hs))⟩

end Chart.Stage

theorem choose_chart {η : ℝ} (hη : 0 ≤ η) (a : Shape) :
    ∃ p : Chart, p.ValidTree ∧ p.shape = a ∧ Chart.net η p ≤ 0 := by
  obtain ⟨x,hx,he⟩ := Chart.Stage.choose_shape hη a
  obtain ⟨y,hy,hshape⟩ := Chart.Stage.select (n := 1) (fun _ => x) (fun _ => hx) hη
  cases y with
  | mk n e c b j =>
    simp only [Chart.Stage.shape] at hshape
    obtain ⟨hn, hc⟩ := Shape.node.inj hshape
    subst n
    have heq := congrFun (eq_of_heq hc) (0 : Fin 1)
    have hr := Chart.rate_pos hη
    have ht := hy.2.2.2
    have hj : 0 ≤ j := hy.2.1.2.2.2.2.2.2.1
    have hm : 0 ≤ (1 + Chart.rate η * q^2)*j := by positivity
    have hb : (c 0).ValidTree := hy.1 0
    have hc : 0 ≤ Chart.rate η * Chart.demand (c 0) :=
      mul_nonneg hr (Chart.demand_nonneg hb)
    refine ⟨c 0,hb,?_,?_⟩
    · exact heq.trans he
    · simp only [Chart.Stage.total, Fin.sum_univ_one] at ht
      linarith only [hm,hc,ht]

end Arbor
end
end

section
noncomputable section
namespace Arbor.Chart
open Jet

theorem sum_le_child (f g : Entry → ℝ)
    (h : ∀ (n : ℕ) (d e : Fin n → Bool) (c : Fin n → Chart) (v : Entry),
      ValidTree (.node n d e c v) → f v ≤ ∑ i, g (c i).entry)
    {t : Chart} (ht : t.ValidTree) :
    t.sum f + g t.entry ≤ t.sum g := by
  induction t with
  | node n d e c v ih =>
    have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ih i (ht.1 i))
    rw [Finset.sum_add_distrib] at hb
    rw [sum, sum, entry]
    linarith only [h n d e c v ht, hb]

private theorem linear_b_nn {t : Chart} (ht : t.ValidTree) : 0 ≤ t.entry.b q := by
  cases t with
  | node n d e c v => exact ht.2.1.2.2.2.1

theorem slope_row {n : ℕ} (c : Fin n → Chart) (d : Fin n → Bool) :
    Jet.slope (row c d) = -(∑ i, bandSign (d i) * (c i).entry.b q) := by
  have h0 : row c d 0 = ∑ i, bandSign (d i) := by simp [row]
  have he : row c d q = (∑ i, bandSign (d i)) -
      q * ∑ i, bandSign (d i) * (c i).entry.b q := by
    rw [row, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Jet.slope,h0,he]
  have hq := q_pos.ne'
  field_simp
  ring

theorem slope_col {n : ℕ} (c : Fin n → Chart) (e : Fin n → Bool) :
    Jet.slope (col c e) = ∑ i, bandSign (e i) * Jet.slope (c i).entry.a := by
  rw [Jet.slope,col,col,← Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [Jet.slope]; ring

theorem slope_row_abs {n : ℕ} (c : Fin n → Chart) (d : Fin n → Bool)
    (hc : ∀ i, (c i).ValidTree) :
    |Jet.slope (row c d)| ≤ ∑ i, (c i).entry.b q := by
  rw [slope_row,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_bandSign,one_mul,abs_of_nonneg (linear_b_nn (hc i))]

theorem slope_col_abs {n : ℕ} (c : Fin n → Chart) (e : Fin n → Bool) :
    |Jet.slope (col c e)| ≤ ∑ i, |Jet.slope (c i).entry.a| := by
  rw [slope_col]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp only [abs_mul,abs_bandSign,one_mul,le_refl])

theorem slope_sum_abs {t : Chart} (ht : t.ValidTree) :
    t.sum (fun v => |Jet.slope v.b|) ≤ t.sum (fun v => v.b q) := by
  have hb := sum_le_child (fun v => |Jet.slope v.b|) (fun v => |Jet.slope v.a|)
    (fun n d e c v h => by rw [h.2.2.2]; exact slope_col_abs c e) ht
  have ha := sum_le_child (fun v => |Jet.slope v.a|) (fun v => v.b q)
    (fun n d e c v h => by rw [h.2.2.1]; exact slope_row_abs c d h.1) ht
  exact (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hb).trans
    (le_trans (le_add_of_nonneg_right (linear_b_nn ht)) ha)

theorem remainder_col {n : ℕ} (c : Fin n → Chart) (e : Fin n → Bool) (z : ℝ) :
    col c e z - line (col c e) z =
      ∑ i, bandSign (e i) * ((c i).entry.a z - line (c i).entry.a z) := by
  rw [line,slope_col,col,col,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [line]; ring

theorem remainder_row {n : ℕ} (c : Fin n → Chart) (d : Fin n → Bool) (z : ℝ) :
    row c d z - line (row c d) z =
      ∑ i, -(bandSign (d i) * z) * ((c i).entry.b z - (c i).entry.b q) := by
  rw [line,slope_row,row,row,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem remainder_col_abs {n : ℕ} (c : Fin n → Chart) (e : Fin n → Bool) (z : ℝ) :
    |col c e z - line (col c e) z| ≤
      ∑ i, |(c i).entry.a z - line (c i).entry.a z| := by
  rw [remainder_col]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (by simp only [abs_mul,abs_bandSign,one_mul,le_refl])

theorem remainder_row_abs {n : ℕ} (c : Fin n → Chart) (d : Fin n → Bool)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    |row c d z - line (row c d) z| ≤ ∑ i, z * |(c i).entry.b z - (c i).entry.b q| := by
  rw [remainder_row]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (by simp only [abs_mul,abs_neg,abs_bandSign,one_mul,abs_of_nonneg hz.1,le_refl])

theorem linear_shift (f : ℝ → ℝ) {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    |f z - f q| ≤ |f z - line f z| + (q-z)*|Jet.slope f| := by
  have h : line f q = f q := by
    rw [line,Jet.slope,mul_div_cancel₀ _ q_pos.ne']
    ring
  have he : f z - f q = (f z - line f z) - (q-z)*Jet.slope f := by
    rw [← h, line, line]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2)]

end Arbor.Chart
end
end

section
noncomputable section
namespace Arbor.Chart

def upMass (t : Chart) := t.sum (fun v => max (Jet.slope v.b) 0)
def downMass (t : Chart) := t.sum (fun v => max (-(Jet.slope v.b)) 0)
def countB (t : Chart) := t.sum (fun v => v.b 0)

theorem sum_zero (t : Chart) : t.sum (fun _ => 0) = 0 := by
  induction t with
  | node n d e c v ih => simp [sum, ih]

theorem sum_add (t : Chart) (f g : Entry → ℝ) :
    t.sum (fun v => f v + g v) = t.sum f + t.sum g := by
  induction t with
  | node n d e c v ih =>
    simp only [sum, ih, Finset.sum_add_distrib]
    ring

theorem sum_sub (t : Chart) (f g : Entry → ℝ) :
    t.sum (fun v => f v - g v) = t.sum f - t.sum g := by
  induction t with
  | node n d e c v ih =>
    simp only [sum, ih, Finset.sum_sub_distrib]
    ring

theorem sum_neg (t : Chart) (f : Entry → ℝ) :
    t.sum (fun v => -f v) = -t.sum f := by
  simpa only [zero_sub, sum_zero] using t.sum_sub (fun _ => 0) f

theorem mul_sum (t : Chart) (a : ℝ) (f : Entry → ℝ) :
    t.sum (fun v => a * f v) = a * t.sum f := by
  induction t with
  | node n d e c v ih =>
    simp only [sum, ih, ← Finset.mul_sum, mul_add]

theorem sum_mul (t : Chart) (f : Entry → ℝ) (a : ℝ) :
    t.sum (fun v => f v * a) = t.sum f * a := by
  simpa only [mul_comm a] using t.mul_sum a f

theorem sum_finset (t : Chart) {ι : Type*} (s : Finset ι) (f : ι → Entry → ℝ) :
    t.sum (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, t.sum (f i) := by
  induction t with
  | node n d e c v ih =>
    simp only [sum, ih, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := s)]

theorem sum_congr (t : Chart) {f g : Entry → ℝ} (h : ∀ v, f v = g v) :
    t.sum f = t.sum g := by rw [funext h]

theorem sum_le_sum (t : Chart) {f g : Entry → ℝ} (h : ∀ v, f v ≤ g v) :
    t.sum f ≤ t.sum g := by
  induction t with
  | node n d e c v ih =>
    rw [sum,sum]
    exact add_le_add (h v) (Finset.sum_le_sum fun i _ => ih i)

theorem sum_mono (t : Chart) {f g : Entry → ℝ} (h : f ≤ g) :
    t.sum f ≤ t.sum g :=
  t.sum_le_sum h

theorem sum_nonneg (t : Chart) {f : Entry → ℝ} (h : ∀ v, 0 ≤ f v) :
    0 ≤ t.sum f := by
  rw [← t.sum_zero]
  exact t.sum_le_sum h

theorem ValidTree.sum_le_sum {t : Chart} (ht : t.ValidTree)
    {f g : Entry → ℝ} (h : ∀ v, cond v → f v ≤ g v) :
    t.sum f ≤ t.sum g := by
  induction t with
  | node n d e c v ih =>
    rw [sum,sum]
    exact add_le_add (h v ht.2.1) (Finset.sum_le_sum fun i _ => ih i (ht.1 i))

theorem ValidTree.sum_mono {t : Chart} (ht : t.ValidTree)
    {f g : Entry → ℝ} (h : ∀ v, cond v → f v ≤ g v) :
    t.sum f ≤ t.sum g :=
  ht.sum_le_sum h

theorem ValidTree.sum_nonneg {t : Chart} (ht : t.ValidTree)
    {f : Entry → ℝ} (h : ∀ v, cond v → 0 ≤ f v) :
    0 ≤ t.sum f := by
  rw [← t.sum_zero]
  exact ht.sum_le_sum h

theorem ValidTree.sum_congr {t : Chart} (ht : t.ValidTree)
    {f g : Entry → ℝ} (h : ∀ v, cond v → f v = g v) :
    t.sum f = t.sum g :=
  le_antisymm (ht.sum_le_sum fun v hv => (h v hv).le)
    (ht.sum_le_sum fun v hv => (h v hv).ge)

theorem upMass_nonneg (t : Chart) : 0 ≤ t.upMass :=
  t.sum_nonneg fun _ => le_max_right _ _

theorem downMass_nonneg (t : Chart) : 0 ≤ t.downMass :=
  t.sum_nonneg fun _ => le_max_right _ _

end Arbor.Chart
end
end

section
noncomputable section
namespace Arbor

def Jet.xi (z : ℝ) : ℝ := z * (Jet.q - z) / (1-z)

namespace Chart
open Jet

def errSumA (t : Chart) (z : ℝ) := t.sum (fun v => |v.a z - line v.a z|)
def errSumB (t : Chart) (z : ℝ) := t.sum (fun v => |v.b z - line v.b z|)

theorem slope_abs_mass (t : Chart) :
    t.sum (fun v => |Jet.slope v.b|) = t.upMass + t.downMass := by
  rw [upMass,downMass,← sum_add]
  refine t.sum_congr fun v => ?_
  rcases le_total 0 (Jet.slope v.b) with h|h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h),add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h),zero_add]

theorem slope_signed_mass (t : Chart) :
    t.sum (fun v => Jet.slope v.b) = t.upMass - t.downMass := by
  rw [upMass,downMass,← sum_sub]
  refine t.sum_congr fun v => ?_
  rcases le_total 0 (Jet.slope v.b) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h),zero_sub, neg_neg]

theorem bq_mass (t : Chart) :
    t.sum (fun v => v.b q) = t.countB + q * (t.upMass - t.downMass) := by
  rw [countB, ← slope_signed_mass, ← mul_sum, ← sum_add]
  refine t.sum_congr fun v => ?_
  rw [Jet.slope,mul_div_cancel₀ _ q_pos.ne']
  ring

theorem ValidTree.mass_le {t : Chart} (ht : t.ValidTree) :
    (1-q)*t.upMass + (1+q)*t.downMass ≤ t.countB := by
  have h := slope_sum_abs ht
  rw [slope_abs_mass,bq_mass] at h
  linarith only [h]

theorem ValidTree.errSumB_le {t : Chart} (ht : t.ValidTree) (z : ℝ) :
    t.errSumB z ≤ t.errSumA z := by
  have h := sum_le_child (fun v => |v.b z - line v.b z|) (fun v => |v.a z - line v.a z|)
    (fun n d e c v h => by rw [h.2.2.2]; exact remainder_col_abs c e z) ht
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans h

theorem ValidTree.errSumA_step {t : Chart} (ht : t.ValidTree)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    t.errSumA z ≤ z * (t.errSumB z + (q-z) * (t.upMass + t.downMass)) := by
  have h := sum_le_child (fun v => |v.a z - line v.a z|)
    (fun v => z * |v.b z - v.b q|)
    (fun n d e c v h => by rw [h.2.2.1]; exact remainder_row_abs c d hz) ht
  have hl : t.errSumA z ≤ t.sum (fun v => z * |v.b z - v.b q|) :=
    (le_add_of_nonneg_right (mul_nonneg hz.1 (abs_nonneg _))).trans h
  apply hl.trans
  rw [errSumB, ← slope_abs_mass, ← mul_sum, ← sum_add, ← mul_sum]
  exact t.sum_le_sum fun v => mul_le_mul_of_nonneg_left (linear_shift v.b hz) hz.1

theorem ValidTree.linear_errors {t : Chart} (ht : t.ValidTree)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    t.errSumB z ≤ xi z * (t.upMass + t.downMass) ∧
    t.errSumA z ≤ xi z * (t.upMass + t.downMass) := by
  have he := ht.errSumB_le z
  have hb : t.errSumA z ≤ xi z * (t.upMass+t.downMass) := by
    rw [xi, div_mul_eq_mul_div]
    apply (le_div_iff₀ (sub_pos.mpr (hz.2.trans_lt q_lt))).mpr
    linarith only [ht.errSumA_step hz,mul_le_mul_of_nonneg_left he hz.1]
  exact ⟨he.trans hb,hb⟩

theorem ValidTree.linear_errors_max {t : Chart} (ht : t.ValidTree)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    max (t.sum (fun v => |v.b z - line v.b z|)) (t.sum (fun v => |v.a z - line v.a z|))
      ≤ xi z * (t.upMass + t.downMass) :=
  max_le (ht.linear_errors hz).1 (ht.linear_errors hz).2

end Chart
end Arbor
end
end

section
noncomputable section
namespace Arbor.Jet
open Finset

private def tailEval {n : ℕ} (v : Vec (n+1)) (r : ℝ) : ℝ :=
  ∑ i : Fin n, v i.succ * r ^ i.val

private theorem value_split {n : ℕ} (v : Vec (n+1)) (z : ℝ) :
    value v z = v 0 + z / q * tailEval v (z / q) := by
  rw [value, Fin.sum_univ_succ, tailEval, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  exact congrArg (v 0 + ·) (sum_congr rfl fun _ _ => by ring)

private theorem first_coeff {f : ℝ → ℝ} {n : ℕ} {v : Vec (n+1)}
    (hf : Fit f v) : slope f = v 0 := by
  have h := hf 0
  rw [value_split, zero_div, zero_mul, add_zero] at h
  rw [slope, div_eq_iff q_pos.ne']
  linarith only [h]

private theorem tail_cap {f : ℝ → ℝ} {u : ℝ} {n : ℕ} {v : Vec (n+1)}
    (hf : Fit f v) (hv : ‖v‖^2 ≤ cap f u) :
    (∑ i : Fin n, (v i.succ)^2) ≤ q^2 * u := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, cap, first_coeff hf] at hv
  exact le_of_add_le_add_left hv

private theorem finite_geo (r : ℝ) (n : ℕ) :
    (1-r^2) * (∑ i : Fin n, (r ^ i.val)^2) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have term (i : Fin n) : (r ^ i.succ.val)^2 = (r ^ i.val)^2 * r^2 := by
      rw [Fin.val_succ, pow_succ r i.val, mul_pow]
    simp only [Fin.val_zero, pow_zero, one_pow, term, ← sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right ih (sq_nonneg r)]

private theorem tail_control {n : ℕ} (v : Vec (n+1)) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (1-r^2) * (tailEval v r)^2 ≤ ∑ i : Fin n, (v i.succ)^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n => v i.succ)
      (fun i : Fin n => r ^ i.val)
  have hp : 0 ≤ 1-r^2 := by nlinarith only [hr.1,hr.2]
  unfold tailEval
  refine (mul_le_mul_of_nonneg_left hc hp).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) (finite_geo r n)

private theorem remainder {f : ℝ → ℝ} {n : ℕ} {v : Vec (n+1)} (hf : Fit f v) (z : ℝ) :
    f z - line f z = (z - q) * (z / q) * tailEval v (z / q) := by
  have h := hf 0
  rw [value_split, zero_div, zero_mul, add_zero] at h
  rw [line, first_coeff hf, hf z, value_split, h]
  ring

theorem Valid.bound {f : ℝ → ℝ} {u : ℝ} (h : Valid f u) {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    (f z - line f z)^2 ≤ err z * u := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp h.2
  obtain ⟨v, hf, hv⟩ := hn (n+1) (Nat.le_succ n)
  have hr : z / q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hz.1 q_pos.le, (div_le_one q_pos).mpr hz.2⟩
  have hc := (tail_control v hr).trans (tail_cap hf hv)
  have hq := q_pos
  have hp := add_pos_of_pos_of_nonneg hq hz.1
  have hnz : 0 ≤ z^2 * (q-z)/(q+z) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.2)) hp.le
  rw [remainder hf]
  calc
    _ = z^2 * (q-z)/(q+z) * ((1-(z/q)^2) * (tailEval v (z/q))^2) := by
      field_simp
      ring
    _ ≤ z^2 * (q-z)/(q+z) * (q^2 * u) := mul_le_mul_of_nonneg_left hc hnz
    _ = err z * u := by unfold err; ring

end Arbor.Jet
end
end
end

section
section
noncomputable section
namespace Arbor

theorem Jet.err_nonneg {z : ℝ} (hz : z ∈ Set.Icc 0 Jet.q) : 0 ≤ Jet.err z :=
  div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (sub_nonneg.mpr hz.2)) (add_nonneg Jet.q_pos.le hz.1)

namespace Chart
open Jet

theorem rate_nonneg {η : ℝ} (hη : 0 ≤ η) : 0 ≤ rate η := by
  have hd : 0 < 1-4*q^2 := by norm_num [q]
  unfold rate
  positivity

theorem Inside.toValidJet {f : ℝ → ℝ} {r u : ℝ} (h : Inside f r u) : Valid f u :=
  h.2.2.2.2.2.2

theorem Inside.slope_lower {f : ℝ → ℝ} {r u : ℝ} (h : Inside f r u) :
    -2*r ≤ Jet.slope f := by
  rw [Jet.slope, h.1, le_div_iff₀ q_pos]
  linarith only [h.2.2.2.2.1]

theorem Inside.slope_upper {f : ℝ → ℝ} {r u : ℝ} (h : Inside f r u) :
    Jet.slope f ≤ 1-r := by
  rw [Jet.slope, h.1, div_le_iff₀ q_pos, mul_comm]
  exact h.2.2.2.2.2.1

theorem Inside.slope_square {f : ℝ → ℝ} {r u : ℝ} (h : Inside f r u) :
    (Jet.slope f)^2 ≤ max (Jet.slope f) 0 + 2 * max (-Jet.slope f) 0 := by
  have hl := h.slope_lower
  have hu := h.slope_upper
  rcases h.2.1 with rfl|rfl
  · have h₀ : 0 ≤ Jet.slope f := by linarith only [hl]
    rw [max_eq_left h₀, max_eq_right (neg_nonpos.mpr h₀)]
    nlinarith only [h₀,hu]
  · have h₀ : Jet.slope f ≤ 0 := by linarith only [hu]
    rw [max_eq_right h₀,max_eq_left (neg_nonneg.mpr h₀)]
    nlinarith only [hl,h₀]

theorem ValidTree.slope_square_sum {t : Chart} (ht : t.ValidTree) :
    t.sum (fun v => (Jet.slope v.b)^2) ≤ t.upMass + 2*t.downMass := by
  unfold upMass downMass
  rw [← t.mul_sum, ← t.sum_add]
  exact ht.sum_le_sum fun _ hv => hv.2.slope_square

theorem jet_budget {t : Chart} {η : ℝ} (he : net η t ≤ 0) :
    t.sum (fun v => v.j + η*v.g) ≤ rate η * t.sum (fun v => (Jet.slope v.b)^2) := by
  unfold net localCost at he
  rw [t.sum_sub, t.mul_sum, sub_nonpos] at he
  exact he

theorem ValidTree.jet_bound_pair {t : Chart} (ht : t.ValidTree) {η : ℝ}
    (hη : 0 ≤ η) (he : net η t ≤ 0) {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    t.sum (fun v => (v.b z - line v.b z)^2 + η*(v.a z - line v.a z)^2) ≤
      err z * rate η * t.sum (fun v => (Jet.slope v.b)^2) := by
  calc
    _ ≤ t.sum (fun v => err z * (v.j + η*v.g)) := by
      refine ht.sum_le_sum fun v hv => ?_
      exact (add_le_add (hv.2.toValidJet.bound hz)
        (mul_le_mul_of_nonneg_left (hv.1.toValidJet.bound hz) hη)).trans_eq (by ring)
    _ = err z * t.sum (fun v => v.j + η*v.g) := t.mul_sum _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (jet_budget he) (err_nonneg hz)

theorem ValidTree.jet_bound {t : Chart} (ht : t.ValidTree) {η : ℝ}
    (hη : 0 ≤ η) (he : net η t ≤ 0) {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    t.sum (fun v => (v.b z - line v.b z)^2) +
        η * t.sum (fun v => (v.a z - line v.a z)^2) ≤
      err z * rate η * t.sum (fun v => (Jet.slope v.b)^2) := by
  rw [← t.mul_sum, ← t.sum_add]
  exact ht.jet_bound_pair hη he hz

theorem ValidTree.jet_bound_mass {t : Chart} (ht : t.ValidTree) {η : ℝ}
    (hη : 0 ≤ η) (he : net η t ≤ 0) {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    t.sum (fun v => (v.b z - line v.b z)^2) +
        η * t.sum (fun v => (v.a z - line v.a z)^2) ≤
      err z * rate η * (t.upMass + 2*t.downMass) :=
  (ht.jet_bound hη he hz).trans <| mul_le_mul_of_nonneg_left ht.slope_square_sum
    (mul_nonneg (err_nonneg hz) (rate_nonneg hη))

theorem ValidTree.grand_squared {t : Chart} (ht : t.ValidTree) {η : ℝ}
    (hη : 0 ≤ η) (he : net η t ≤ 0) {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    t.sum (fun v => (v.b z - line v.b z)^2) +
        η * t.sum (fun v => (v.a z - line v.a z)^2) ≤
      (1+η) * (4*q^2/(1-4*q^2) * (z^2*(q-z)/(q+z))) * (t.upMass + 2*t.downMass) := by
  refine (ht.jet_bound_mass hη he hz).trans_eq ?_
  unfold err rate
  ring

end Chart
end Arbor
end
end

section
noncomputable section
namespace Arbor

def Shape.Simple : Shape → Prop
  | .node n c => (Even n ∨ n = 1) ∧ ∀ i, (c i).Simple

namespace Budget

open Jet

def gamma : ℝ := 3/10
def eta : ℝ := 5/2

def ca (z : ℝ) := 1/6 + 2*z/3
def cb (z : ℝ) := 1/6 + z/3
def cc (z : ℝ) := 1/6 + 4*z/3

def rho (z : ℝ) := min (3/10-z/5) ((1-z)/3)
def beta (z : ℝ) := if z = q then 1 else min 1 (1/(2*(1-z/q)))
def zeta (z : ℝ) := z*(1-z/q)
def eps (z : ℝ) := (1-z/q) * max (4*q*cc z*z-gamma) 0
def cut (b : ℝ) := if b = 0 then (1:ℝ)/2 else 18/25

def excess (b x B : ℝ) : ℝ := max (cut b*x-B) 0

def base (z b x B : ℝ) : ℝ :=
  -rho z*x + 1/2*|B-x| + 3/2*excess b x B + cc z*(B-x)^2

def toll (z : ℝ) (v : Entry) : ℝ :=
  base z (v.b 0) (line v.b z) (v.b z) + cc z/z*(v.a z-line v.a z)^2

def link (z : ℝ) (v : Entry) : ℝ :=
  2*cc z*z*|v.b z-line v.b z| + eps z*v.b 0 + 2*z^2*(v.b z-line v.b z)^2

def deficit (t : Chart) : ℝ :=
  (t.countB-(1-q)*t.upMass-(1+q)*t.downMass)/2

def theta (u : Bool) (x : ℝ) : ℝ :=
  if u then max (-(1/2:ℝ)*x) (-2*x) else -x

def loss (u : Bool) (x : ℝ) : ℝ := if u then (3:ℝ)/20*x else 0

def potential (u : Bool) (m l x : ℝ) : ℝ := m + theta u (l-gamma*x) - loss u x

def psi (z : ℝ) := err z * Chart.rate 0

def coef (z : ℝ) := (7:ℝ)/2 * max (cc z+2*z^2) (2*cc z/(5*z))

def pBound (z : ℝ) := (2+2*cc z*z)*xi z - 3/2*beta z*z*(q-z) +
  coef z*psi z - rho z*(1-q+z) + eps z*(1-q)

def nBound (z : ℝ) := (2+2*cc z*z)*xi z - 234/1000*z*(q-z) +
  2*coef z*psi z - rho z*(1+q-z) + eps z*(1+q)

def dBound (z : ℝ) := 3/2*zeta z*(beta z+49/11*(156/1000))-2*rho z+2*eps z

end Budget
end Arbor
end
end

section
noncomputable section
namespace Arbor.Budget
open Jet

def book (t : Chart) (z : ℝ) : ℝ :=
  t.sum (fun v => toll z v + link z v) - link z t.entry

theorem book_node {n : ℕ} (d e : Fin n → Bool) (c : Fin n → Chart) (v : Entry)
    (z : ℝ) :
    book (.node n d e c v) z =
      toll z v + ∑ i, (book (c i) z + link z (c i).entry) := by
  simp only [book,Chart.sum,Chart.entry,sub_add_cancel]
  ring

theorem cc_nonneg {z : ℝ} (h : 0 ≤ z) : 0 ≤ cc z := by unfold cc; positivity

theorem link_nonneg {z : ℝ} (hz : z ∈ Set.Icc 0 q) {v : Entry} (h : Chart.cond v) :
    0 ≤ link z v := by
  have hz0 := hz.1
  have hv : 0 ≤ v.b 0 := by rcases h.2.2.1 with h|h <;> norm_num [h]
  have hq : z/q ≤ 1 := (div_le_one q_pos).mpr hz.2
  have he : 0 ≤ eps z := mul_nonneg (sub_nonneg.mpr hq) (le_max_right _ _)
  have hc := cc_nonneg hz0
  unfold link
  positivity

theorem line_range {f : ℝ → ℝ} {u : ℝ} (h : Chart.Inside f (f 0) u)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q) : line f z ∈ Set.Icc (0:ℝ) 1 := by
  have hu := h.slope_upper
  have hl := h.slope_lower
  have hz' : z ≤ 1/2 := hz.2.trans (by norm_num [q])
  have hu' := mul_le_mul_of_nonneg_left hu hz.1
  have hl' := mul_le_mul_of_nonneg_left hl hz.1
  rw [line]
  rcases h.2.1 with h|h <;> rw [h] at hu' hl' ⊢ <;>
    constructor <;> linarith only [hz',hu',hl']

theorem line_low {f : ℝ → ℝ} {u : ℝ} (h : Chart.Inside f (f 0) u)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q) (h0 : f 0 = 0) : line f z ≤ z := by
  have hu := mul_le_mul_of_nonneg_left h.slope_upper hz.1
  rw [line,h0]
  rw [h0] at hu
  linarith

theorem line_sum (t : Chart) (z : ℝ) :
    t.sum (fun v => line v.b z) = t.countB + z * (t.upMass - t.downMass) := by
  unfold line
  rw [t.sum_add,t.mul_sum,t.slope_signed_mass]
  rfl

theorem deficit_nonneg {t : Chart} (h : t.ValidTree) : 0 ≤ deficit t := by
  unfold deficit
  linarith only [h.mass_le]

def variance (t : Chart) (z : ℝ) : ℝ :=
  (cc z+2*z^2)*t.sum (fun v => (v.b z - line v.b z)^2) +
    cc z/z*t.sum (fun v => (v.a z - line v.a z)^2)

theorem variance_bound {t : Chart} (h : t.ValidTree) (hn : Chart.net eta t ≤ 0)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q) :
    variance t z ≤ coef z * psi z * (t.upMass + 2*t.downMass) := by
  let M := max (cc z+2*z^2) (2*cc z/(5*z))
  have hm : cc z+2*z^2 ≤ M := le_max_left _ _
  have hm' : cc z/z ≤ M * eta := by
    have h' := le_max_right (cc z+2*z^2) (2*cc z/(5*z))
    calc
      cc z / z = 2*cc z/(5*z)*eta := by unfold eta; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h' (by norm_num [eta])
  have hm0 : 0 ≤ M := (add_nonneg (cc_nonneg hz.1) (by positivity)).trans hm
  have hq := h.jet_bound_mass (by norm_num [eta] : 0 ≤ eta) hn hz
  refine (add_le_add (mul_le_mul_of_nonneg_right hm (t.sum_nonneg (fun v => sq_nonneg (v.b z - line v.b z))))
    (mul_le_mul_of_nonneg_right hm' (t.sum_nonneg (fun v => sq_nonneg (v.a z - line v.a z))))).trans ?_
  rw [mul_assoc M eta, ← mul_add]
  refine (mul_le_mul_of_nonneg_left hq hm0).trans_eq ?_
  unfold M coef psi Chart.rate eta
  ring

def shortage (t : Chart) (z : ℝ) :=
  t.sum (fun v => excess (v.b 0) (line v.b z) (v.b z))

theorem book_eq (t : Chart) (z : ℝ) :
    book t z = -rho z * (t.countB + z*(t.upMass - t.downMass)) +
       (1/2 + 2*cc z*z) * t.errSumB z + 3/2 * shortage t z +
       variance t z + eps z * t.countB - link z t.entry := by
  rw [← line_sum]
  unfold book variance shortage Chart.errSumB Chart.countB toll link base
  simp only [Chart.sum_add,Chart.mul_sum]
  ring

def credit (z p n d : ℝ) : ℝ :=
  xi z*(p+n)-zeta z*(beta z*q*p+156/1000*q*n-(beta z+49/11*(156/1000))*d)

private theorem collect (p n d N z : ℝ) (h : N = (1-q)*p+(1+q)*n+2*d) :
    -rho z*(N+z*(p-n)) + (1/2+2*cc z*z)*(xi z*(p+n)) +
      3/2*credit z p n d + coef z*psi z*(p+2*n) + eps z*N =
      pBound z*p + nBound z*n + dBound z*d := by
  rw [h]
  have hq : zeta z*q = z*(q-z) := by unfold zeta q; ring
  unfold credit pBound nBound dBound
  linear_combination -((3/2:ℝ)*beta z*p+234/1000*n) * hq

theorem book_bound {t : Chart} (h : t.ValidTree) (hn : Chart.net eta t ≤ 0)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q)
    (hc : shortage t z ≤ credit z t.upMass t.downMass (deficit t)) :
    book t z ≤ pBound z*t.upMass + nBound z*t.downMass + dBound z*deficit t := by
  rw [book_eq,← collect _ _ _ t.countB z (by unfold deficit; ring)]
  have hz0 := hz.1
  have hu := cc_nonneg hz0
  have ha := mul_le_mul_of_nonneg_left (h.linear_errors hz).1
    (by positivity : (0:ℝ) ≤ 1/2+2*cc z*z)
  have hx := link_nonneg hz h.cond_at
  linarith only [ha,hx,hc,variance_bound h hn hz]

theorem book_nonpos_if {t : Chart} (h : t.ValidTree) (hn : Chart.net eta t ≤ 0)
    {z : ℝ} (hz : z ∈ Set.Icc 0 q)
    (hc : shortage t z ≤ credit z t.upMass t.downMass (deficit t))
    (hp : pBound z ≤ 0) (hm : nBound z ≤ 0) (hd : dBound z ≤ 0) : book t z ≤ 0 := by
  refine (book_bound h hn hz hc).trans ?_
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hp t.upMass_nonneg)
    (mul_nonpos_of_nonpos_of_nonneg hm t.downMass_nonneg))
    (mul_nonpos_of_nonpos_of_nonneg hd (deficit_nonneg h))

end Arbor.Budget
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W]

def negSq (K : W → W → ℝ) (f : W → ℝ) (x : W) : ℝ :=
  -(act K (act K f) x)

structure SpeSplit (A : W → W → Prop) (f : W → ℝ) where
  m : ℕ
  z : Fin m → ℝ
  v : Fin m → W → ℝ
  inj : Function.Injective z
  bound : ∀ i, z i ∈ Set.Icc 0 (49/120 : ℝ)
  total : (∑ i, v i) = f
  eig : ∀ i, negSq (skew A) (v i) = z i • v i
  orth : ∀ i j, i ≠ j → dot (v i) (v j) = 0
  cross : ∀ i j, dot (v i) (act (skew A) (v j)) = 0

namespace SpeSplit

variable {A : W → W → Prop} {f : W → ℝ} (s : SpeSplit A f)

def mix (R : ℝ → ℝ) : W → ℝ := ∑ i, R (s.z i) • s.v i

def wt (i : Fin s.m) : ℝ := dot (s.v i) (s.v i)

def moment (R : ℝ → ℝ) : ℝ := ∑ i, R (s.z i) * s.wt i

theorem mix_apply (R : ℝ → ℝ) (x : W) :
    s.mix R x = ∑ i, R (s.z i) * s.v i x := by
  simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem wt_nonneg (i : Fin s.m) : 0 ≤ s.wt i := dot_nn _

theorem moment_mono {R S : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc 0 (49/120 : ℝ), R x ≤ S x) : s.moment R ≤ s.moment S :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h _ (s.bound i)) (s.wt_nonneg i)

theorem mix_one : s.mix (fun _ => 1) = f := by
  simpa only [mix, one_smul] using s.total

theorem mix_zero : s.mix (fun _ => 0) = 0 := by
  simp [mix]

theorem mix_const (a : ℝ) : s.mix (fun _ => a) = a • f := by
  rw [mix, ← Finset.smul_sum, s.total]

theorem mix_add (R S : ℝ → ℝ) : s.mix (fun z => R z + S z) = s.mix R + s.mix S := by
  simp only [mix, add_smul, Finset.sum_add_distrib]

theorem mix_sub (R S : ℝ → ℝ) : s.mix (fun z => R z - S z) = s.mix R - s.mix S := by
  simp only [mix, sub_smul, Finset.sum_sub_distrib]

theorem mix_smul (a : ℝ) (R : ℝ → ℝ) : s.mix (fun z => a * R z) = a • s.mix R := by
  simp only [mix, mul_smul, Finset.smul_sum]

theorem mix_neg (R : ℝ → ℝ) : s.mix (fun z => - R z) = - s.mix R := by
  simp only [mix, neg_smul, Finset.sum_neg_distrib]

end SpeSplit
end Arbor
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W]

theorem dot_pos_of_ne {f : W → ℝ} (hf : f ≠ 0) : 0 < dot f f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  change f x ≠ 0 at hx
  let _ : Nonempty W := ⟨x⟩
  rw [dot_self,avg]
  exact div_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x,Finset.mem_univ x,sq_pos_of_ne_zero hx⟩) (by positivity)

theorem dot_negSq (A : W → W → Prop) (f g : W → ℝ) :
    dot (negSq (skew A) f) g = dot (act (skew A) f) (act (skew A) g) := by
  rw [show negSq (skew A) f = (fun x => (-1:ℝ)*act (skew A) (act (skew A) f) x) by
    funext x; simp [negSq]]
  rw [dot_smul,dot_act_skew]
  ring

theorem dot_negSq_comm (A : W → W → Prop) (f g : W → ℝ) :
    dot (negSq (skew A) f) g = dot f (negSq (skew A) g) := by
  rw [dot_negSq,dot_comm _ (negSq _ _),dot_negSq,dot_comm (act _ g) (act _ f)]

theorem negSq_act (K : W → W → ℝ) (f : W → ℝ) :
    negSq K (act K f) = act K (negSq K f) := by
  funext x
  change -act K (act K (act K f)) x = act K (fun y => -act K (act K f) y) x
  simp only [act,mul_neg,spe_avg_neg]

theorem negSq_eig_bound [Nonempty W] {A : W → W → Prop} {f : W → ℝ} {z : ℝ}
    (hn : f ≠ 0) (he : negSq (skew A) f = z • f) : z ∈ Set.Icc 0 (49/120 : ℝ) := by
  have ha := dot_pos_of_ne hn
  have h : z * dot f f = dot (act (skew A) f) (act (skew A) f) := by
    rw [← dot_negSq, he]
    exact (dot_smul z f f).symm
  constructor
  · exact nonneg_of_mul_nonneg_left ((dot_nn _).trans_eq h.symm) ha
  · exact (mul_le_mul_iff_left₀ ha).mp (h.trans_le (act_skew_dot_le A f))

theorem negSq_eig_orth {A : W → W → Prop} {f g : W → ℝ} {a b : ℝ}
    (hf : negSq (skew A) f = a • f) (hg : negSq (skew A) g = b • g)
    (hab : a ≠ b) : dot f g = 0 := by
  have h := dot_negSq_comm A f g
  rw [hf,hg] at h
  have h1 : a * dot f g = b * dot f g := by
    rw [← dot_smul, ← dot_smul_right]
    exact h
  exact (mul_eq_zero.mp (by rw [sub_mul,h1,sub_self] : (a-b)*dot f g = 0)).resolve_left
    (sub_ne_zero.mpr hab)

private def sqMap (K : W → W → ℝ) : Module.End ℝ (EuclideanSpace ℝ W) where
  toFun v := WithLp.toLp 2 (negSq K v.ofLp)
  map_add' v w := by
    apply WithLp.ofLp_injective 2
    change negSq K (v.ofLp + w.ofLp) = negSq K v.ofLp + negSq K w.ofLp
    funext x
    have ha : act K (v.ofLp + w.ofLp) = act K v.ofLp + act K w.ofLp := funext (act_add K v.ofLp w.ofLp)
    rw [negSq,ha]
    change -act K (fun y => act K v.ofLp y + act K w.ofLp y) x = -act K (act K v.ofLp) x + -act K (act K w.ofLp) x
    rw [act_add,neg_add]
  map_smul' a v := by
    apply WithLp.ofLp_injective 2
    change negSq K (a • v.ofLp) = a • negSq K v.ofLp
    funext x
    have hs : act K (a • v.ofLp) = a • act K v.ofLp := funext (act_smul K a v.ofLp)
    rw [negSq,hs]
    change -act K (fun y => a * act K v.ofLp y) x = a * -act K (act K v.ofLp) x
    rw [act_smul,mul_neg]

private theorem inner_as_dot [Nonempty W] (v w : EuclideanSpace ℝ W) :
    inner ℝ v w = (Fintype.card W:ℝ) * dot v.ofLp w.ofLp := by
  have hc : (Fintype.card W:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [dot,avg,mul_div_cancel₀ _ hc, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [RCLike.inner_apply,mul_comm]

private theorem sqMap_symmetric [Nonempty W] (A : W → W → Prop) :
    (sqMap (skew A)).IsSymmetric := by
  intro v w
  rw [inner_as_dot,inner_as_dot]
  exact congrArg (fun t : ℝ => (Fintype.card W:ℝ)*t) (dot_negSq_comm A v.ofLp w.ofLp)

private theorem sqMap_eig_bound [Nonempty W] (A : W → W → Prop)
    (z : (sqMap (skew A)).Eigenvalues) : (z : ℝ) ∈ Set.Icc 0 (49/120 : ℝ) := by
  have hh : Module.End.HasEigenvalue (sqMap (skew A)) (z:ℝ) := z.property
  obtain ⟨v,hv,hvn⟩ := hh.exists_hasEigenvector
  have hm := Module.End.mem_eigenspace_iff.mp hv
  have hn : v.ofLp ≠ 0 := fun h => hvn (WithLp.ofLp_injective 2 h)
  exact negSq_eig_bound (A := A) hn (congrArg WithLp.ofLp hm)

private theorem act_eig {K : W → W → ℝ} {g : W → ℝ} {b : ℝ}
    (he : negSq K g = b • g) : negSq K (act K g) = b • act K g := by
  rw [negSq_act, he]
  exact funext (act_smul K b g)

def speSplit [Nonempty W] (A : W → W → Prop) (f : W → ℝ) : SpeSplit A f := by
  let T := sqMap (skew A)
  have hT : T.IsSymmetric := sqMap_symmetric A
  let U := hT.diagonalization (WithLp.toLp 2 f)
  let E := T.Eigenvalues
  let N := Fintype.card E
  let e : Fin N ≃ E := (Fintype.equivFin E).symm
  let z : Fin N → ℝ := fun i => (e i:ℝ)
  let w : E → EuclideanSpace ℝ W := fun μ => (U μ).val
  let v : Fin N → W → ℝ := fun i => (w (e i)).ofLp
  have hin : Function.Injective z := fun _ _ h => e.injective (Subtype.ext h)
  have he (i : Fin N) : negSq (skew A) (v i) = z i • v i := by
    have h : T (w (e i)) = z i • w (e i) :=
      Module.End.mem_eigenspace_iff.mp (U (e i)).property
    exact congrArg WithLp.ofLp h
  refine ⟨N,z,v,hin,fun i => sqMap_eig_bound A (e i),?_,he,?_,?_⟩
  · have hsum : (∑ μ : E, w μ) = WithLp.toLp 2 f := by
      rw [show (∑ μ : E, w μ) = hT.diagonalization.symm U from
        (hT.diagonalization_symm_apply U).symm]
      exact hT.diagonalization.symm_apply_apply _
    calc
      _ = ∑ μ : E, (w μ).ofLp := Fintype.sum_equiv e _ _ fun _ => rfl
      _ = _ := by rw [← WithLp.ofLp_sum,hsum]
  · exact fun i j hij => negSq_eig_orth (he i) (he j) (hin.ne hij)
  · intro i j
    rcases eq_or_ne i j with h|h
    · subst j
      exact dot_act_self_zero A (v i)
    exact negSq_eig_orth (he i) (act_eig (he j)) (hin.ne h)

end Arbor
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W] {ι : Type*} [Fintype ι]

theorem spe_avg_sum (f : ι → W → ℝ) : avg (∑ i, f i) = ∑ i, avg (f i) := by
  simp only [avg, Finset.sum_apply, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem dot_sum (f : ι → W → ℝ) (g : W → ℝ) :
    dot (∑ i, f i) g = ∑ i, dot (f i) g := by
  simp only [dot, avg, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem dot_sum_right (f : W → ℝ) (g : ι → W → ℝ) :
    dot f (∑ i, g i) = ∑ i, dot f (g i) := by
  rw [dot_comm, dot_sum]
  exact Finset.sum_congr rfl fun _ _ => dot_comm _ _

theorem act_sum (K : W → W → ℝ) (f : ι → W → ℝ) :
    act K (∑ i, f i) = ∑ i, act K (f i) := by
  funext x
  rw [Finset.sum_apply]
  exact dot_sum_right (K x) f

theorem act_scale (K : W → W → ℝ) (a : ℝ) (f : W → ℝ) :
    act K (a • f) = a • act K f := funext (act_smul K a f)

namespace SpeSplit

variable {A : W → W → Prop} {f : W → ℝ} (s : SpeSplit A f)

theorem dot_mix_vec (R : ℝ → ℝ) (i : Fin s.m) :
    dot (s.mix R) (s.v i) = R (s.z i) * s.wt i := by
  rw [mix,dot_sum,Finset.sum_eq_single i]
  · exact dot_smul _ _ _
  · intro j _ hji
    rw [show dot (R (s.z j) • s.v j) (s.v i) = R (s.z j) * dot (s.v j) (s.v i)
      from dot_smul _ _ _, s.orth j i hji, mul_zero]
  · simp

theorem dot_mix (R S : ℝ → ℝ) :
    dot (s.mix R) (s.mix S) = s.moment (fun z => R z * S z) := by
  rw [dot_comm,mix,dot_sum,moment]
  apply Finset.sum_congr rfl
  intro i _
  rw [show dot (S (s.z i) • s.v i) (s.mix R) = S (s.z i) * dot (s.v i) (s.mix R)
    from dot_smul _ _ _, dot_comm, s.dot_mix_vec]
  ring

theorem dot_mix_act (R S : ℝ → ℝ) :
    dot (s.mix R) (act (skew A) (s.mix S)) = 0 := by
  rw [mix,mix,act_sum,dot_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [dot_sum_right]
  apply Finset.sum_eq_zero
  intro j _
  rw [act_scale]
  change dot (fun x => R (s.z i) * s.v i x)
    (fun x => S (s.z j) * act (skew A) (s.v j) x) = 0
  rw [dot_smul,dot_smul_right,s.cross,mul_zero,mul_zero]

theorem negSq_mix (R : ℝ → ℝ) :
    negSq (skew A) (s.mix R) = s.mix (fun z => z * R z) := by
  change -act (skew A) (act (skew A) (s.mix R)) = _
  rw [mix,act_sum,act_sum,← Finset.sum_neg_distrib,mix]
  apply Finset.sum_congr rfl
  intro i _
  rw [act_scale,act_scale,← smul_neg]
  change R (s.z i) • negSq (skew A) (s.v i) = _
  rw [s.eig, smul_smul,mul_comm]

theorem dot_act_mix_act (R S : ℝ → ℝ) :
    dot (act (skew A) (s.mix R)) (act (skew A) (s.mix S)) =
      s.moment (fun z => z * R z * S z) := by
  have hm : act (skew A) (act (skew A) (s.mix S)) = s.mix (fun z => -(z*S z)) := by
    rw [s.mix_neg (fun z => z*S z),← s.negSq_mix]
    change _ = -(-act (skew A) (act (skew A) (s.mix S)))
    exact neg_neg _ |>.symm
  rw [dot_act_skew,hm,s.dot_mix,moment,moment,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem moment_one : s.moment (fun _ => 1) = dot f f := by
  simpa only [one_mul, s.mix_one] using (s.dot_mix (fun _ => 1) (fun _ => 1)).symm

end SpeSplit
end Arbor
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W] {A : W → W → Prop} {f : W → ℝ}

theorem dot_one (f : W → ℝ) : dot f (fun _ => 1) = avg f := by simp [dot]

theorem avg_act_skew (A : W → W → Prop) (f : W → ℝ) :
    avg (act (skew A) f) = - dot f (bias A) := by
  rw [← dot_one,dot_act_skew]
  rfl

namespace SpeSplit

variable (s : SpeSplit A f)

def pair (R S : ℝ → ℝ) : W → ℝ :=
  s.mix R + act (skew A) (s.mix S)

theorem pair_add (R S T U : ℝ → ℝ) :
    s.pair (fun z => R z + T z) (fun z => S z + U z) = s.pair R S + s.pair T U := by
  unfold pair
  rw [s.mix_add,s.mix_add]
  funext x
  simp only [Pi.add_apply]
  rw [show act (skew A) (s.mix S + s.mix U) x = _
    from act_add (skew A) (s.mix S) (s.mix U) x]
  ring

theorem pair_smul (a : ℝ) (R S : ℝ → ℝ) :
    s.pair (fun z => a * R z) (fun z => a * S z) = a • s.pair R S := by
  rw [pair,s.mix_smul,s.mix_smul,act_scale,pair,smul_add]

theorem pair_neg (R S : ℝ → ℝ) :
    s.pair (fun z => -R z) (fun z => -S z) = - s.pair R S := by
  simpa only [neg_one_mul,neg_one_smul] using s.pair_smul (-1) R S

theorem pair_one_zero : s.pair (fun _ => 1) (fun _ => 0) = f := by
  rw [pair,s.mix_one,s.mix_zero]
  funext x
  simp [act, avg]

theorem act_pair (R S : ℝ → ℝ) :
    act (skew A) (s.pair R S) = s.pair (fun z => -z*S z) R := by
  have h : s.mix (fun z => -z*S z) = -negSq (skew A) (s.mix S) := by
    simp only [neg_mul,s.mix_neg, s.negSq_mix]
  rw [pair,pair,h]
  funext x
  rw [show act (skew A) (s.mix R + act (skew A) (s.mix S)) x = _
    from act_add (skew A) (s.mix R) (act (skew A) (s.mix S)) x]
  simp only [Pi.add_apply, Pi.neg_apply, negSq, neg_neg]
  exact add_comm _ _

theorem dot_pair (R S T U : ℝ → ℝ) :
    dot (s.pair R S) (s.pair T U) =
      s.moment (fun z => R z * T z + z * S z * U z) := by
  change dot (fun x => s.mix R x + act (skew A) (s.mix S) x)
      (fun x => s.mix T x + act (skew A) (s.mix U) x) = _
  rw [dot_add, dot_add_right, dot_add_right, dot_comm (act _ _) (s.mix T),
    s.dot_mix_act, s.dot_mix_act, s.dot_mix, s.dot_act_mix_act, add_zero, zero_add]
  simp only [moment, add_mul, Finset.sum_add_distrib]

theorem sq_pair (R S : ℝ → ℝ) :
    avg (fun x => (s.pair R S x)^2) = s.moment (fun z => (R z)^2 + z * (S z)^2) := by
  rw [← dot_self, s.dot_pair]
  simp only [sq, mul_assoc]

theorem point_sq_pair [Nonempty W] (R S : ℝ → ℝ) (hR : R 0 = 0) (x : W) :
    (s.pair R S x)^2 ≤ s.moment (fun z => (R z)^2 / z + (S z)^2) := by
  let T := fun z => -(R z / z)
  have he : (fun z => -z*T z) = R := by
    funext z
    rcases eq_or_ne z 0 with hz|hz
    · simp [hz,hR]
    unfold T
    rw [neg_mul_neg, mul_div_cancel₀ _ hz]
  have ht := act_point_sq_le A (s.pair S T) x
  rw [s.act_pair, he, s.dot_pair] at ht
  refine ht.trans_eq ?_
  apply congrArg s.moment
  funext z
  by_cases hz : z = 0
  · simp [hz,T,sq]
  unfold T
  field_simp
  ring

end SpeSplit

namespace SpeSplit
variable (s : SpeSplit A (bias A))

theorem bias_dot_vec (i : Fin s.m) :
    dot (bias A) (s.v i) = s.wt i := by
  simpa only [s.mix_one,one_mul] using s.dot_mix_vec (fun _ => 1) i

theorem bias_dot_cross (i : Fin s.m) : dot (bias A) (act (skew A) (s.v i)) = 0 := by
  calc
    _ = dot (∑ j, s.v j) (act (skew A) (s.v i)) := by rw [s.total]
    _ = _ := by rw [dot_sum]; exact Finset.sum_eq_zero fun j _ => s.cross j i

theorem vec_eq_zero_of_eig_zero (i : Fin s.m) (h : s.z i = 0) : s.v i = 0 := by
  have he := s.eig i
  rw [h,zero_smul] at he
  have hz : act (skew A) (s.v i) = 0 := by
    by_contra hn
    have hp := dot_pos_of_ne hn
    rw [← dot_negSq,he] at hp
    simp [dot,avg] at hp
  by_contra hn
  have hp := dot_pos_of_ne hn
  change 0 < s.wt i at hp
  have aux := avg_act_skew A (s.v i)
  rw [hz, dot_comm _ (bias A), s.bias_dot_vec] at aux
  simp [avg] at aux
  exact hp.ne' aux

theorem avg_vec_zero (i : Fin s.m) : avg (s.v i) = 0 := by
  by_cases h : s.z i = 0
  · rw [s.vec_eq_zero_of_eig_zero i h]
    simp [avg]
  have hdot := dot_negSq A (s.v i) (fun _ => 1)
  rw [s.eig,dot_comm (act _ _) (act _ _), show act (skew A) (fun _ => 1) = bias A from rfl,
    s.bias_dot_cross] at hdot
  have hz : s.z i * dot (s.v i) (fun _ => 1) = 0 := (dot_smul _ _ _).symm.trans hdot
  rw [dot_one] at hz
  exact (mul_eq_zero.mp hz).resolve_left h

theorem avg_mix (R : ℝ → ℝ) : avg (s.mix R) = 0 := by
  rw [mix,spe_avg_sum]
  apply Finset.sum_eq_zero
  intro i _
  change avg (fun x => R (s.z i) * s.v i x) = 0
  rw [spe_avg_smul,s.avg_vec_zero,mul_zero]

theorem avg_pair (R S : ℝ → ℝ) : avg (s.pair R S) = -s.moment S := by
  change avg (fun x => s.mix R x + act (skew A) (s.mix S) x) = _
  rw [spe_avg_add,s.avg_mix,zero_add,avg_act_skew]
  have h := s.dot_mix S (fun _ => 1)
  simpa only [mul_one,s.mix_one] using congrArg Neg.neg h

theorem response_pair_true (R S : ℝ → ℝ) :
    response A true (s.pair R S) = s.pair (fun z => 1 - z*S z) R := by
  funext x
  simp only [response,↓reduceIte]
  rw [s.act_pair, pair, pair]
  rw [s.mix_sub,s.mix_one, show s.mix (fun z => -z*S z) = -s.mix (fun z => z*S z) by
    simp only [neg_mul,s.mix_neg]]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  ring

theorem response_pair_false (R S : ℝ → ℝ) :
    response A false (s.pair R S) = s.pair (fun z => -(1 - z*S z)) (fun z => -R z) := by
  rw [s.pair_neg,← s.response_pair_true]
  rfl

end SpeSplit
end Arbor
end
end

section
noncomputable section
namespace Arbor

private def cushion (y : ℝ) := Real.exp (y^2/6-y) * (1+y+y^2/3)

private theorem cushion_deriv (y : ℝ) :
    HasDerivAt cushion (Real.exp (y^2/6-y) * y^3 / 9) y := by
  have hy := hasDerivAt_id' y
  have hsq := hy.pow 2
  have he := ((hsq.div_const 6).sub hy).exp
  have hp := (hy.const_add 1).add (hsq.div_const 3)
  have h := he.mul hp
  unfold cushion
  convert h using 1
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
  ring

private theorem cushion_min (y : ℝ) : 1 ≤ cushion y := by
  have hc : Differentiable ℝ cushion := fun x => (cushion_deriv x).differentiableAt
  have ho : cushion 0 = 1 := by norm_num [cushion]
  rw [← ho]
  rcases le_total 0 y with hy | hy
  · have h : MonotoneOn cushion (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuous.continuousOn
        hc.differentiableOn ?_
      intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(cushion_deriv x).deriv]
      positivity
    exact h (show (0:ℝ) ≤ 0 from le_rfl) hy hy
  · have h : AntitoneOn cushion (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hc.continuous.continuousOn
        hc.differentiableOn ?_
      intro x hx
      have hx' : x ≤ 0 := interior_subset hx
      have h3 : x^3 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx'
      rw [(cushion_deriv x).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h3) (by norm_num)
    exact h hy (show (0:ℝ) ≤ 0 from le_rfl) hy

theorem exp_quadratic (y : ℝ) : Real.exp (y-y^2/6) ≤ 1+y+y^2/3 := by
  have h := mul_le_mul_of_nonneg_left (cushion_min y) (Real.exp_pos (y-y^2/6)).le
  unfold cushion at h
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, show y-y^2/6+(y^2/6-y) = 0 by ring,
    Real.exp_zero, one_mul] at h

theorem exp_reserve {t y c : ℝ} (ht : |t| ≤ 1) (hc : 0 < c) :
    (1+t) * Real.exp (y-y^2/6) ≤
    1+t+y+(t+(c+2/3)*y)^2/(4*c) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hs : t*y + 2/3*y^2 ≤ (t+(c+2/3)*y)^2/(4*c) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*c)).2
    nlinarith only [sq_nonneg (t+(2/3-c)*y)]
  refine (mul_le_mul_of_nonneg_left (exp_quadratic y) (by linarith : 0 ≤ 1+t)).trans ?_
  linarith only [hs, mul_le_mul_of_nonneg_right hu (sq_nonneg y)]

theorem linear_reserve {t l : ℝ} (ht : |t| ≤ 1-l) (hl : 0 ≤ l) :
    1+t-l ≤ Real.exp (-l/2) * (1+t) := by
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-l/2))
    (by linarith : 0 ≤ 1+t))
  nlinarith

end Arbor
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W] [Nonempty W]

omit [Nonempty W] in
theorem bound_weaken {A : W → W → Prop} {f L : W → ℝ} {m l l' : ℝ}
    (h : Bound A f m L l) (hl : l' ≤ l) : Bound A f m L l' := by
  intro b x
  exact (h b x).trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos m).le)

theorem leaf_bound (A : W → W → Prop) :
    Bound A (fun _ => 1) 0 (fun _ => 0) 0 := by
  have h := affine_bound (A := A) (f := fun _ => (1:ℝ)) (L := fun _ => 0) (m := 0)
    (E := fun _ => 0) (fun _ => le_rfl) (fun _ => by simp)
  simpa only [spe_avg_const, neg_zero, mul_zero, sub_zero] using h

theorem transfer_even {A : W → W → Prop} {f L : W → ℝ} {m u : ℝ}
    (hh : ∀ x, f x ≤ Real.exp (m + L x)) (hs : ∀ x, (L x)^2 ≤ u) :
    Bound A f (m+u/6) L (-avg L - (2/3) * avg (fun x => (L x)^2)) := by
  have h (x : W) : f x ≤ Real.exp (m+u/6) * (1+L x+(L x)^2/3) := by
    refine (hh x).trans ?_
    calc
      _ ≤ Real.exp ((m+u/6)+(L x-(L x)^2/6)) := Real.exp_le_exp.mpr (by linarith [hs x])
      _ = Real.exp (m+u/6) * Real.exp (L x-(L x)^2/6) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_quadratic _) (Real.exp_pos _).le
  refine bound_weaken (affine_bound (E := fun x => (L x)^2/3)
    (fun x => by positivity) h) ?_
  simp only [avg, ← Finset.sum_div]
  exact le_of_eq (by ring)

theorem transfer_remainder {A : W → W → Prop} {f t y : W → ℝ} {m u c : ℝ}
    (hh : ∀ x, f x ≤ Real.exp m * ((1+t x)*Real.exp (y x)))
    (ht : ∀ x, |t x| ≤ 1) (hy : ∀ x, y x ^ 2 ≤ u) (hc : 0 < c) :
    Bound A f (m+u/6) (fun x => t x+y x)
      (-avg (fun x => t x+y x) - avg (fun x => (t x+(c+2/3)*y x)^2)/(2*c)) := by
  let E := fun x => (t x+(c+2/3)*y x)^2/(4*c)
  have h (x : W) : f x ≤ Real.exp (m+u/6) * (1+(t x+y x)+E x) := by
    have h1 : 0 ≤ 1+t x := by linarith [(abs_le.mp (ht x)).1]
    refine (hh x).trans ?_
    calc
      _ = Real.exp (m+y x) * (1+t x) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp ((m+u/6)+(y x-y x^2/6)) * (1+t x) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hy x])) h1
      _ = Real.exp (m+u/6) * ((1+t x)*Real.exp (y x-y x^2/6)) := by
          rw [Real.exp_add (m+u/6)]; ring
      _ ≤ _ := by
          rw [← add_assoc 1 (t x) (y x)]
          exact mul_le_mul_of_nonneg_left (exp_reserve (ht x) hc) (Real.exp_pos _).le
  refine bound_weaken (affine_bound (E := E) (fun x => by unfold E; positivity) h) ?_
  simp only [E, avg, ← Finset.sum_div]
  exact le_of_eq (by ring)

omit [Nonempty W] in
theorem cost_prod {n : ℕ} (A : W → W → Prop) (d : Fin n → Bool)
    (s : Fin n → Signed) (m l : Fin n → ℝ) (L : Fin n → W → ℝ)
    (h : ∀ i, Bound A (msg (skew A) (s i)) (m i) (L i) (l i)) (x : W) :
    msg (skew A) (.node n d s) x ≤
      Real.exp ((∑ i, (m i-l i)) + ∑ i, response A (d i) (L i) x) := by
  rw [msg]
  have he : (∑ i, (m i-l i)) + ∑ i, response A (d i) (L i) x =
      ∑ i, (m i + (response A (d i) (L i) x - l i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => step_positive A _ (msg_positive A (s i)) x) ?_
  intro i _
  refine (h i (d i) x).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [Real.add_one_le_exp (response A (d i) (L i) x - l i)]) (Real.exp_pos _).le

end Arbor
end
end
end

section
section
noncomputable section
namespace Arbor.SpeSplit

variable {W : Type*} [Fintype W] {A : W → W → Prop} {f : W → ℝ}
  {ι : Type*} [Fintype ι] (s : SpeSplit A f)

theorem mix_sum (R : ι → ℝ → ℝ) :
    s.mix (fun z => ∑ i, R i z) = ∑ i, s.mix (R i) := by
  funext x
  simp only [mix_apply, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pair_sum (R S : ι → ℝ → ℝ) :
    s.pair (fun z => ∑ i, R i z) (fun z => ∑ i, S i z) =
      ∑ i, s.pair (R i) (S i) := by
  simp only [pair, mix_sum, act_sum, Finset.sum_add_distrib]

theorem pair_sub (R S U V : ℝ → ℝ) :
    s.pair (fun z => R z - U z) (fun z => S z - V z) = s.pair R S - s.pair U V := by
  simp only [sub_eq_add_neg, s.pair_add, s.pair_neg]

theorem pair_zero_zero : s.pair (fun _ => 0) (fun _ => 0) = 0 := by
  rw [pair, s.mix_zero]
  funext x
  simp [act,avg]

theorem moment_add (R S : ℝ → ℝ) :
    s.moment (fun z => R z + S z) = s.moment R + s.moment S := by
  simp only [moment, add_mul, Finset.sum_add_distrib]

theorem moment_sub (R S : ℝ → ℝ) :
    s.moment (fun z => R z - S z) = s.moment R - s.moment S := by
  simp only [moment, sub_mul, Finset.sum_sub_distrib]

theorem moment_smul (a : ℝ) (R : ℝ → ℝ) :
    s.moment (fun z => a * R z) = a * s.moment R := by
  simp only [moment, mul_assoc, Finset.mul_sum]

theorem moment_const (a : ℝ) : s.moment (fun _ => a) = a * dot f f := by
  simpa only [mul_one, s.moment_one] using s.moment_smul a (fun _ => 1)

theorem moment_sum (R : ι → ℝ → ℝ) :
    s.moment (fun z => ∑ i, R i z) = ∑ i, s.moment (R i) := by
  simp only [moment, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem moment_nonneg {R : ℝ → ℝ} (h : ∀ z ∈ Set.Icc 0 (49/120 : ℝ), 0 ≤ R z) :
    0 ≤ s.moment R :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h _ (s.bound i)) (s.wt_nonneg i)

theorem moment_le_const {R : ℝ → ℝ} {c : ℝ}
    (h : ∀ z ∈ Set.Icc 0 (49/120 : ℝ), R z ≤ c) :
    s.moment R ≤ c * dot f f := by
  rw [← s.moment_const]
  exact s.moment_mono h

section Propagation

variable [Nonempty W] (sp : SpeSplit A (bias A))

theorem transfer_even (R S : ℝ → ℝ) (hR : R 0 = 0) {m : ℝ}
    (hh : ∀ x, f x ≤ Real.exp (m + sp.pair R S x)) :
    Bound A f (m + sp.moment (fun z => (R z)^2 / z + (S z)^2) / 6)
      (sp.pair R S)
      (sp.moment S - (2/3) * sp.moment (fun z => (R z)^2 + z * (S z)^2)) := by
  have h := Arbor.transfer_even (A := A) hh (sp.point_sq_pair R S hR)
  rw [sp.avg_pair, neg_neg, sp.sq_pair] at h
  exact h

theorem transfer_remainder (R S U V : ℝ → ℝ) (hU : U 0 = 0) {m c : ℝ}
    (hh : ∀ x, f x ≤ Real.exp m * ((1 + sp.pair R S x)*Real.exp (sp.pair U V x)))
    (ht : ∀ x, |sp.pair R S x| ≤ 1) (hc : 0 < c) :
    Bound A f (m + sp.moment (fun z => (U z)^2 / z + (V z)^2) / 6)
      (sp.pair (fun z => R z + U z) (fun z => S z + V z))
      (sp.moment (fun z => S z + V z) -
        sp.moment (fun z => (R z + (c+2/3)*U z)^2 + z * (S z + (c+2/3)*V z)^2) / (2*c)) := by
  have h := Arbor.transfer_remainder (A := A) hh ht (sp.point_sq_pair U V hU) hc
  have h1 := sp.avg_pair (fun z => R z + U z) (fun z => S z + V z)
  rw [sp.pair_add] at h1
  change avg (fun x => sp.pair R S x + sp.pair U V x) = _ at h1
  have h2 := sp.sq_pair (fun z => R z + (c+2/3)*U z) (fun z => S z + (c+2/3)*V z)
  rw [sp.pair_add, sp.pair_smul] at h2
  change avg (fun x => (sp.pair R S x + (c+2/3)*sp.pair U V x)^2) = _ at h2
  rw [h1,neg_neg,h2] at h
  rw [sp.pair_add]
  exact h

end Propagation
end Arbor.SpeSplit
end
end

section
noncomputable section
namespace Arbor

universe v

structure Profile where
  a : ℝ → ℝ
  b : ℝ → ℝ
  cost : ℝ → ℝ
  rebate : ℝ → ℝ

def Certified (s : Signed) (p : Profile) : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] (A : W → W → Prop)
    (sp : SpeSplit A (bias A)),
    Bound A (msg (skew A) s) (sp.moment p.cost) (sp.pair p.a p.b) (sp.moment p.rebate)

theorem Certified.good {s : Signed} {p : Profile} (h : Certified.{v} s p)
    (hp : ∀ z ∈ Set.Icc (0:ℝ) (49/120), p.cost z ≤ p.rebate z) :
    Good.{v} s := by
  intro W _ _ _ A _ _
  let sp := speSplit A (bias A)
  exact (bound_mean (h A sp)).trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (sp.moment_mono hp)))

def Profile.zero : Profile := ⟨0,0,0,0⟩

theorem certified_leaf (d : Fin 0 → Bool) (c : Fin 0 → Signed) :
    Certified.{v} (.node 0 d c) Profile.zero := by
  intro W _ _ A sp
  have h0 : sp.moment 0 = 0 := by simp [SpeSplit.moment]
  have h1 : sp.pair 0 0 = 0 := sp.pair_zero_zero
  rw [show msg (skew A) (.node 0 d c) = fun _ => 1 by funext; simp [msg]]
  simp only [Profile.zero, h0, h1]
  exact leaf_bound A

namespace SpeSplit

variable {W : Type*} [Fintype W] {A : W → W → Prop} (sp : SpeSplit A (bias A))

theorem neg_dot_neg (f g : W → ℝ) : dot (-f) (-g) = dot f g := by
  simp [dot]

theorem negate_act (A : W → W → Prop) (f : W → ℝ) :
    act (skew (oprel A)) (-f) = act (skew A) f := by
  funext x
  rw [act_oprel]
  simp only [act,Pi.neg_apply,mul_neg,spe_avg_neg,neg_neg]

def opposite : SpeSplit (oprel A) (bias (oprel A)) where
  m := sp.m
  z := sp.z
  v := fun i => -(sp.v i)
  inj := sp.inj
  bound := sp.bound
  total := by
    rw [Finset.sum_neg_distrib,sp.total]
    funext x
    exact (act_oprel A (fun _ => 1) x).symm
  eig := by
    intro i
    funext x
    simp only [negSq,negate_act,act_oprel,neg_neg,Pi.smul_apply,Pi.neg_apply,smul_neg]
    have h := congrFun (sp.eig i) x
    simp only [negSq,Pi.smul_apply] at h
    linarith only [h]
  orth := fun i j hij => by rw [neg_dot_neg, sp.orth i j hij]
  cross := by
    intro i j
    rw [negate_act]
    have h := sp.cross i j
    simp only [dot,Pi.neg_apply,neg_mul,spe_avg_neg] at h ⊢
    exact neg_eq_zero.mpr h

theorem opposite_moment (R : ℝ → ℝ) : sp.opposite.moment R = sp.moment R := by
  simp only [moment, wt, opposite, neg_dot_neg]
  rfl

theorem opposite_mix (R : ℝ → ℝ) : sp.opposite.mix R = -sp.mix R := by
  simp only [mix,opposite,smul_neg,Finset.sum_neg_distrib]
  rfl

theorem opposite_pair (R S : ℝ → ℝ) :
    sp.opposite.pair R S = sp.pair (fun z => -R z) S := by
  rw [pair,pair,sp.opposite_mix,sp.opposite_mix,negate_act,sp.mix_neg]

end SpeSplit

def Profile.flip (p : Profile) : Profile := ⟨fun z => -p.a z,p.b,p.cost,p.rebate⟩

theorem Certified.flip {s : Signed} {p : Profile} (h : Certified.{v} s p) :
    Certified.{v} s.flip p.flip := by
  intro W _ _ A sp
  have hx := h (oprel A) sp.opposite
  rw [sp.opposite_moment,sp.opposite_moment,sp.opposite_pair] at hx
  exact bound_flip hx

end Arbor
end
end

section
noncomputable section
namespace Arbor

universe v

namespace Profile

def first (p : Profile) (d : Bool) (z : ℝ) : ℝ :=
  if d then 1-z*p.b z else -(1-z*p.b z)

def second (p : Profile) (d : Bool) (z : ℝ) : ℝ :=
  if d then p.a z else -p.a z

variable {n : ℕ} (d : Fin n → Bool) (p : Fin n → Profile)

def row (z : ℝ) : ℝ := ∑ i, (p i).first (d i) z
def col (z : ℝ) : ℝ := ∑ i, (p i).second (d i) z
def net (z : ℝ) : ℝ := ∑ i, ((p i).cost z - (p i).rebate z)

def balanced : Profile where
  a := row d p
  b := col d p
  cost := fun z => net p z + ((row d p z)^2/z + (col d p z)^2)/6
  rebate := fun z => col d p z - 2/3*((row d p z)^2 + z*(col d p z)^2)

end Profile

namespace SpeSplit
variable {W : Type v} [Fintype W] {A : W → W → Prop} (sp : SpeSplit A (bias A))

theorem moment_div (R : ℝ → ℝ) (a : ℝ) :
    sp.moment (fun z => R z / a) = sp.moment R / a := by
  simp only [moment,Finset.sum_div,div_mul_eq_mul_div]

theorem two_part_response (p : Profile) (d : Bool) :
    response A d (sp.pair p.a p.b) = sp.pair (p.first d) (p.second d) := by
  cases d
  · exact sp.response_pair_false _ _
  · exact sp.response_pair_true _ _

theorem sum_responses {n : ℕ} (d : Fin n → Bool) (p : Fin n → Profile) (x : W) :
    (∑ i, response A (d i) (sp.pair (p i).a (p i).b) x) =
       sp.pair (Profile.row d p) (Profile.col d p) x := by
  unfold Profile.row Profile.col
  rw [sp.pair_sum (fun i => (p i).first (d i)) (fun i => (p i).second (d i))]
  simp only [Finset.sum_apply,sp.two_part_response]

theorem moment_net {n : ℕ} (p : Fin n → Profile) :
    sp.moment (Profile.net p) = ∑ i, (sp.moment (p i).cost - sp.moment (p i).rebate) := by
  unfold Profile.net
  rw [sp.moment_sum (fun i z => (p i).cost z - (p i).rebate z)]
  simp only [sp.moment_sub]

end SpeSplit

open Profile

theorem certified_balanced {n : ℕ} (d : Fin n → Bool)
    (s : Fin n → Signed) (p : Fin n → Profile)
    (hp : ∀ i, Certified.{v} (s i) (p i)) (hz : row d p 0 = 0) :
    Certified.{v} (.node n d s) (balanced d p) := by
  intro W _ _ A sp
  have hh (x : W) : msg (skew A) (.node n d s) x ≤
      Real.exp (sp.moment (net p) + sp.pair (row d p) (col d p) x) := by
    rw [sp.moment_net, ← sp.sum_responses]
    exact cost_prod A d s _ _ _ (fun i => hp i A sp) x
  have h := sp.transfer_even (row d p) (col d p) hz hh
  simp only [balanced, sp.moment_add, sp.moment_div, sp.moment_sub, sp.moment_smul] at h ⊢
  exact h

end Arbor
end
end

section
noncomputable section
open Finset
namespace Arbor

variable {ι : Type*}

private theorem retain_log_avg (s : Finset ι) (p ω : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hω : ∀ i ∈ s, 0 ≤ ω i) (hs : ∑ i ∈ s, ω i = 1) :
    0 < ∑ i ∈ s, ω i * p i ∧
    ∑ i ∈ s, ω i * Real.log (p i) ≤ Real.log (∑ i ∈ s, ω i * p i) := by
  let x := ∑ i ∈ s, ω i * p i
  have hw : ∃ i ∈ s, 0 < ω i := by
    by_contra! h
    have he := sum_nonpos h
    linarith
  obtain ⟨i,hi,hwi⟩ := hw
  have hx : 0 < x := sum_pos' (fun j hj => mul_nonneg (hω j hj) (hp j hj).le)
    ⟨i,hi,mul_pos hwi (hp i hi)⟩
  have h (j : ι) (hj : j ∈ s) :
      ω j * Real.log (p j) - ω j * Real.log x ≤ ω j * p j / x - ω j := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hp j hj) hx)
    rw [Real.log_div (hp j hj).ne' hx.ne'] at hlog
    rw [← mul_sub, mul_div_assoc]
    simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left hlog (hω j hj)
  have he := sum_le_sum h
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, hs, one_mul,
    show (∑ i ∈ s, ω i * p i) = x from rfl, div_self hx.ne', sub_self] at he
  exact ⟨hx, sub_nonpos.mp he⟩

theorem retain_prod_on (s : Finset ι) (m : ℕ) (p ω : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hω : ∀ i ∈ s, 0 ≤ ω i)
    (hs : ∑ i ∈ s, ω i = 1) (hcap : ∀ i ∈ s, (m:ℝ)*ω i ≤ 1) :
    ∏ i ∈ s, p i ≤ (∑ i ∈ s, ω i*p i)^m *
      Real.exp (∑ i ∈ s, (1 - (m:ℝ)*ω i)*(p i-1)) := by
  by_cases hz : ∃ i ∈ s, p i = 0
  · obtain ⟨i,hi,hzero⟩ := hz
    rw [prod_eq_zero hi hzero]
    exact mul_nonneg (pow_nonneg (sum_nonneg fun j hj => mul_nonneg (hω j hj) (hp j hj)) _)
      (Real.exp_pos _).le
  have hpp : ∀ i ∈ s, 0 < p i :=
    fun i hi => lt_of_le_of_ne (hp i hi) (fun h => hz ⟨i,hi,h.symm⟩)
  obtain ⟨hx,hlog⟩ := retain_log_avg s p ω hpp hω hs
  have hterm (i : ι) (hi : i ∈ s) :
      Real.log (p i) ≤ (m:ℝ)*(ω i*Real.log (p i)) + (1-(m:ℝ)*ω i)*(p i-1) := by
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hpp i hi))
      (sub_nonneg.mpr (hcap i hi))]
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum] at hsum
  have h := Real.exp_le_exp.mpr (hsum.trans
    (add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)) le_rfl))
  rw [Real.exp_sum, Real.exp_add, Real.exp_nat_mul, Real.exp_log hx] at h
  exact (prod_congr rfl (fun i hi => (Real.exp_log (hpp i hi)).symm)).le.trans h

variable [Fintype ι]

theorem retain_prod (m : ℕ) (p ω : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hω : ∀ i, 0 ≤ ω i)
    (hs : ∑ i, ω i = 1) (hcap : ∀ i, (m:ℝ)*ω i ≤ 1) :
    ∏ i, p i ≤ (∑ i, ω i*p i)^m * Real.exp (∑ i, (1-(m:ℝ)*ω i)*(p i-1)) :=
  retain_prod_on univ m p ω (fun i _ => hp i) (fun i _ => hω i) hs (fun i _ => hcap i)

theorem retain_prod_of_cap (m : ℕ) (hm : 0 < m) (p ω : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hω : ∀ i, 0 ≤ ω i) (hs : ∑ i, ω i = 1)
    (hcap : ∀ i, ω i ≤ 1/(m:ℝ)) :
    ∏ i, p i ≤ (∑ i, ω i*p i)^m * Real.exp (∑ i, (1-(m:ℝ)*ω i)*(p i-1)) := by
  apply retain_prod m p ω hp hω hs
  intro i
  rw [mul_comm]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp (hcap i)

theorem retain_prod_one (p ω : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hω : ∀ i, 0 ≤ ω i)
    (hs : ∑ i, ω i = 1) (hcap : ∀ i, ω i ≤ 1) :
    ∏ i, p i ≤ (∑ i, ω i*p i) * Real.exp (∑ i, (1-ω i)*(p i-1)) := by
  simpa using retain_prod 1 p ω hp hω hs (fun i => by simpa using hcap i)

theorem retain_prod_two (p ω : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hω : ∀ i, 0 ≤ ω i)
    (hs : ∑ i, ω i = 1) (hcap : ∀ i, ω i ≤ 1/2) :
    ∏ i, p i ≤ (∑ i, ω i*p i)^2 * Real.exp (∑ i, (1-2*ω i)*(p i-1)) := by
  simpa using retain_prod_of_cap 2 (by decide) p ω hp hω hs
    (fun i => by simpa using hcap i)

theorem retain_prod_three (p ω : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hω : ∀ i, 0 ≤ ω i)
    (hs : ∑ i, ω i = 1) (hcap : ∀ i, ω i ≤ 1/3) :
    ∏ i, p i ≤ (∑ i, ω i*p i)^3 * Real.exp (∑ i, (1-3*ω i)*(p i-1)) := by
  simpa using retain_prod_of_cap 3 (by decide) p ω hp hω hs
    (fun i => by simpa using hcap i)

theorem retain_exp_prod (m : ℕ) (D L M ω : ι → ℝ)
    (hp : ∀ i, 0 ≤ 1+D i-L i) (hω : ∀ i, 0 ≤ ω i)
    (hs : ∑ i, ω i = 1) (hcap : ∀ i, (m:ℝ)*ω i ≤ 1) :
    ∏ i, Real.exp (M i)*(1+D i-L i) ≤
      (1+(∑ i, ω i*D i)-(∑ i, ω i*L i))^m *
      Real.exp ((∑ i, (M i-L i)) + (∑ i, D i) -
        (m:ℝ)*((∑ i, ω i*D i)-(∑ i, ω i*L i))) := by
  have hw : ∑ i, ω i * (1+D i-L i) = 1+(∑ i, ω i*D i)-(∑ i, ω i*L i) := by
    simp only [mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib, hs]
  have he : (∑ i, M i) + (∑ i, (1-(m:ℝ)*ω i)*((1+D i-L i)-1)) =
      (∑ i, (M i-L i)) + (∑ i, D i) - (m:ℝ)*((∑ i, ω i*D i)-(∑ i, ω i*L i)) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h := retain_prod m (fun i => 1+D i-L i) ω hp hω hs hcap
  rw [hw] at h
  rw [prod_mul_distrib, ← Real.exp_sum]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, he]

theorem retain_exp_one (D L M ω : ι → ℝ)
    (hp : ∀ i, 0 ≤ 1+D i-L i) (hω : ∀ i, 0 ≤ ω i) (hs : ∑ i, ω i = 1) :
    ∏ i, Real.exp (M i)*(1+D i-L i) ≤
      Real.exp (∑ i, (M i-(1-ω i)*L i)) *
      (1+(∑ i, ω i*D i)-(∑ i, ω i*L i)) * Real.exp (∑ i, (1-ω i)*D i) := by
  have hcap (i : ι) : ((1:ℕ):ℝ)*ω i ≤ 1 := by
    rw [Nat.cast_one, one_mul]
    exact (single_le_sum (fun j _ => hω j) (mem_univ i)).trans_eq hs
  refine (retain_exp_prod 1 D L M ω hp hω hs hcap).trans_eq ?_
  rw [pow_one, Nat.cast_one, one_mul, mul_comm (Real.exp _), mul_assoc,
    ← Real.exp_add]
  have he : (∑ i, (M i-L i)) + (∑ i, D i) - ((∑ i, ω i*D i)-(∑ i, ω i*L i)) =
      (∑ i, (M i-(1-ω i)*L i)) + ∑ i, (1-ω i)*D i := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]

end Arbor
end
end

section
noncomputable section
namespace Arbor

def shrink (l : ℝ) := (1+max (-l) 0)⁻¹

theorem shrink_le (l : ℝ) : 0 < shrink l ∧ shrink l ≤ 1 := by
  unfold shrink
  have h : 1 ≤ 1+max (-l) 0 := by linarith [le_max_right (-l) (0:ℝ)]
  exact ⟨by positivity, inv_le_one_of_one_le₀ h⟩

theorem shrink_abs {l t : ℝ} (h : |t| ≤ 1-l) :
    |shrink l * t| ≤ 1 := by
  rw [abs_mul, abs_of_pos (shrink_le l).1,shrink,inv_mul_le_iff₀ (by positivity)]
  linarith [le_max_left (-l) (0:ℝ)]

theorem shrink_error {l t : ℝ} (h : |t| ≤ 1-l) :
    shrink l * t ≤ t+max (-l) 0 := by
  have he : 1-shrink l = max (-l) 0 * shrink l := by
    have hp : 0 < 1+max (-l) 0 := by positivity
    have hx : (1+max (-l) 0) * shrink l = 1 := mul_inv_cancel₀ hp.ne'
    linarith only [hx]
  have hu := (abs_le.mp (shrink_abs h)).1
  have hz := mul_le_mul_of_nonneg_left hu (le_max_right (-l) (0:ℝ))
  rw [← mul_assoc, ← he] at hz
  linarith

theorem shrink_gain {l t : ℝ} (ht : |t| ≤ 1-l) (m : ℝ) :
    Real.exp (m+l) * (1+t-l) ≤
      Real.exp (m+max l 0/2) * (1+shrink l*t) := by
  rcases le_total 0 l with hl|hl
  · have hr : shrink l = 1 := by simp [shrink, max_eq_right (neg_nonpos.mpr hl)]
    rw [hr,one_mul,max_eq_left hl]
    refine (mul_le_mul_of_nonneg_left (linear_reserve ht hl) (Real.exp_pos (m+l)).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
  · have hr : 1+t-l = (1-l)*(1+shrink l*t) := by
      have e : (1-l)*shrink l = 1 := by
        unfold shrink
        rw [max_eq_left (neg_nonneg.mpr hl),← sub_eq_add_neg]
        exact mul_inv_cancel₀ (by linarith)
      rw [mul_add,mul_one,← mul_assoc,e]
      ring
    rw [max_eq_right hl,zero_div,add_zero,hr,← mul_assoc]
    have hh : 0 ≤ 1+shrink l*t := by linarith only [(abs_le.mp (shrink_abs ht)).1]
    apply mul_le_mul_of_nonneg_right _ hh
    refine (mul_le_mul_of_nonneg_left (show 1-l ≤ Real.exp (-l) by
      linarith only [Real.add_one_le_exp (-l)]) (Real.exp_pos (m+l)).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf

variable {W : Type*} [Fintype W]

theorem weighted_abs {n : ℕ} (t l ω : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1-l i)
    (hw : ∀ i, 0 ≤ ω i) (hs : ∑ i, ω i = 1) :
    |∑ i, ω i * t i| ≤ 1-∑ i, ω i * l i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∑ i, ω i * (1-l i) = 1-∑ i, ω i*l i := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hs]
  rw [← h]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (ht i) (hw i)

theorem cost_retain {n : ℕ} (A : W → W → Prop) (d : Fin n → Bool)
    (s : Fin n → Signed) (m l : Fin n → ℝ) (L : Fin n → W → ℝ)
    (h : ∀ i, Bound A (msg (skew A) (s i)) (m i) (L i) (l i))
    (ω : Fin n → ℝ) (hw : ∀ i, 0 ≤ ω i) (hs : ∑ i, ω i = 1) (x : W) :
    let D := fun i => response A (d i) (L i) x
    let t := ∑ i, ω i * D i
    let y := ∑ i, (1-ω i) * D i
    let g := ∑ i, ω i * l i
    let a := ∑ i, (m i - l i)
    |t| ≤ 1-g ∧
    msg (skew A) (.node n d s) x ≤ Real.exp (a+g)*(1+t-g)*Real.exp y := by
  intro D t y g a
  have hb : ∀ i, |D i| ≤ 1-l i :=
    fun i => bound_range (msg_positive A (s i)) (h i) (d i) x
  have hp (i : Fin n) : 0 ≤ 1+D i-l i := by
    linarith only [(abs_le.mp (hb i)).1]
  refine ⟨weighted_abs D l ω hb hw hs, ?_⟩
  rw [msg]
  refine (Finset.prod_le_prod₀ (fun i _ => step_positive A _ (msg_positive A (s i)) x)
    (fun i _ => h i (d i) x)).trans ?_
  have he : ∑ i, (m i - (1-ω i)*l i) = a+g := by
    unfold a g
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hh := retain_exp_one D l m ω hp hw hs
  rw [he] at hh
  exact hh

theorem retain_bound [Nonempty W] {A : W → W → Prop} {f t y : W → ℝ} {m g u c : ℝ}
    (hh : ∀ x, |t x| ≤ 1-g ∧
      f x ≤ Real.exp (m+g)*(1+t x-g)*Real.exp (y x))
    (hy : ∀ x, (y x)^2 ≤ u) (hc : 0 < c) :
    Bound A f (m+max g 0/2+u/6) (fun x => t x+y x)
      (-avg (fun x => t x+y x) - 2*max (-g) 0 -
        avg (fun x => (shrink g*t x+(c+2/3)*y x)^2)/(2*c)) := by
  let E := fun x => max (-g) 0 + (shrink g*t x+(c+2/3)*y x)^2/(4*c)
  have h (x : W) : f x ≤ Real.exp (m+max g 0/2+u/6) * (1+(t x+y x)+E x) := by
    obtain ⟨ht,hx⟩ := hh x
    have hg := shrink_gain ht m
    have ha : 0 ≤ 1+shrink g*t x := by linarith only [(abs_le.mp (shrink_abs ht)).1]
    refine (hx.trans (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le)).trans ?_
    let M := m+max g 0/2
    calc
      _ = Real.exp (M+y x) * (1+shrink g*t x) := by rw [Real.exp_add M]; unfold M; ring
      _ ≤ Real.exp ((M+u/6)+(y x-y x^2/6)) * (1+shrink g*t x) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hy x])) ha
      _ = Real.exp (M+u/6) * ((1+shrink g*t x)*Real.exp (y x-y x^2/6)) := by
          rw [Real.exp_add (M+u/6)]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          refine (exp_reserve (t := shrink g*t x) (y := y x) (shrink_abs ht) hc).trans ?_
          unfold E
          linarith only [shrink_error ht]
  refine bound_weaken (affine_bound (E := E) (fun x => by unfold E; positivity) h) ?_
  simp only [E, spe_avg_add, spe_avg_const]
  simp only [avg, ← Finset.sum_div]
  exact le_of_eq (by ring)

end Arbor
end
end

section
noncomputable section
namespace Arbor

universe v

namespace Profile

def envelope (z r x y u v : ℝ) : ℝ :=
  (r*x + u)^2 + z*(r*y + v)^2

def worse (z x y u v : ℝ) : ℝ :=
  max (envelope z 0 x y u v) (envelope z 1 x y u v)

theorem envelope_le (z r x y u v : ℝ) (hz : 0 ≤ z) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    envelope z r x y u v ≤ worse z x y u v := by
  have hq : 0 ≤ r*(1-r)*(x^2+z*y^2) := by
    have : 0 ≤ 1-r := by linarith
    positivity
  have e : envelope z r x y u v =
      (1-r)*envelope z 0 x y u v + r*envelope z 1 x y u v -
      r*(1-r)*(x^2+z*y^2) := by unfold envelope; ring
  rw [e]
  refine le_trans (sub_le_self _ hq) ?_
  have h0 : envelope z 0 x y u v ≤ worse z x y u v := le_max_left _ _
  have h1 : envelope z 1 x y u v ≤ worse z x y u v := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left h1 hr]

variable {n : ℕ} (d : Fin n → Bool) (p : Fin n → Profile) (w : Fin n → ℝ)

def wrow (z : ℝ) : ℝ := ∑ i, w i * (p i).first (d i) z
def wcol (z : ℝ) : ℝ := ∑ i, w i * (p i).second (d i) z
def wcredit (z : ℝ) : ℝ := ∑ i, w i * (p i).rebate z

def store (R S U V G M : ℝ → ℝ) (c : ℝ) : Profile where
  a z := R z + U z
  b z := S z + V z
  cost z := M z + max (G z) 0 / 2 + ((U z)^2 / z + (V z)^2)/6
  rebate z := S z + V z - 2*max (-(G z)) 0 -
    worse z (R z) (S z) ((c+2/3)*U z) ((c+2/3)*V z) / (2*c)

def reserve (c : ℝ) : Profile :=
  store (wrow d p w) (wcol d p w) (wrow d p (fun i => 1-w i))
    (wcol d p (fun i => 1-w i)) (wcredit p w) (net p) c

end Profile

open Profile

namespace SpeSplit

variable {W : Type*} [Fintype W] {A : W → W → Prop} (sp : SpeSplit A (bias A))

theorem weighted_response {n : ℕ} (d : Fin n → Bool) (p : Fin n → Profile)
    (w : Fin n → ℝ) (x : W) :
    (∑ i, w i * response A (d i) (sp.pair (p i).a (p i).b) x) =
       sp.pair (wrow d p w) (wcol d p w) x := by
  unfold wrow wcol
  rw [sp.pair_sum (fun i z => w i * (p i).first (d i) z)
    (fun i z => w i * (p i).second (d i) z)]
  simp only [sp.pair_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sp.two_part_response]

theorem moment_wcredit {n : ℕ} (p : Fin n → Profile) (w : Fin n → ℝ) :
    sp.moment (wcredit p w) = ∑ i, w i * sp.moment (p i).rebate := by
  unfold wcredit
  rw [sp.moment_sum (fun i z => w i * (p i).rebate z)]
  simp only [sp.moment_smul]

theorem pos_moment (G : ℝ → ℝ) :
    max (sp.moment G) 0 ≤ sp.moment (fun z => max (G z) 0) := by
  exact max_le (sp.moment_mono fun _ _ => le_max_left _ _)
    (sp.moment_nonneg fun _ _ => le_max_right _ _)

theorem neg_moment (G : ℝ → ℝ) :
    max (-(sp.moment G)) 0 ≤ sp.moment (fun z => max (-(G z)) 0) := by
  have ht := sp.pos_moment (fun z => -G z)
  have hn : sp.moment (fun z => -G z) = -(sp.moment G) := by
    simp only [moment, neg_mul,Finset.sum_neg_distrib]
  rwa [hn] at ht

theorem reserve_error (R S U V : ℝ → ℝ) (g c : ℝ) :
    avg (fun x => (shrink g * sp.pair R S x + (c+2/3)*sp.pair U V x)^2) ≤
      sp.moment (fun z => worse z (R z) (S z) ((c+2/3)*U z) ((c+2/3)*V z)) := by
  have h := sp.sq_pair (fun z => shrink g*R z + (c+2/3)*U z)
    (fun z => shrink g*S z + (c+2/3)*V z)
  rw [sp.pair_add, sp.pair_smul, sp.pair_smul] at h
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul] at h
  rw [h]
  exact sp.moment_mono fun z hz =>
    envelope_le _ _ _ _ _ _ hz.1 (shrink_le g).1.le (shrink_le g).2

end SpeSplit
end Arbor
end
end

section
noncomputable section
namespace Arbor

open Profile

universe v

section

variable {W : Type*} [Fintype W] {A : W → W → Prop} {f L : W → ℝ}

theorem bound_cost {m a m' a' : ℝ} (hh : Bound A f m L a) (hf : ∀ x, 0 ≤ f x)
    (hm : m ≤ m') (ha : a' ≤ a) :
    Bound A f m' L a' := by
  intro b x
  have hn : 0 ≤ 1 + response A b L x - a :=
    nonneg_of_mul_nonneg_right ((step_positive A b hf x).trans (hh b x)) (Real.exp_pos _)
  exact (hh b x).trans (mul_le_mul (Real.exp_le_exp.mpr hm)
    (sub_le_sub_left ha _) hn (Real.exp_pos _).le)

variable (sp : SpeSplit A (bias A))

theorem SpeSplit.store_bound [Nonempty W] (R S U V G M : ℝ → ℝ) (c : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hu : U 0 = 0) (hc : 0 < c)
    (hh : ∀ x, |sp.pair R S x| ≤ 1-sp.moment G ∧
      f x ≤ Real.exp (sp.moment M + sp.moment G) *
      (1 + sp.pair R S x - sp.moment G) * Real.exp (sp.pair U V x)) :
    let p := store R S U V G M c
    Bound A f (sp.moment p.cost) (sp.pair p.a p.b) (sp.moment p.rebate) := by
  intro p
  have h := retain_bound (A := A) hh (sp.point_sq_pair U V hu) hc
  have hl : (fun x => sp.pair R S x + sp.pair U V x) = sp.pair p.a p.b :=
    (sp.pair_add R S U V).symm
  rw [hl, sp.avg_pair, neg_neg] at h
  refine bound_cost h hf ?_ ?_
  · simp only [p,store,sp.moment_add,sp.moment_div]
    linarith only [sp.pos_moment G]
  · have he := div_le_div_of_nonneg_right (sp.reserve_error R S U V (sp.moment G) c)
      (by positivity : 0 ≤ 2*c)
    simp only [p,store,sp.moment_sub,sp.moment_add,sp.moment_smul,sp.moment_div] at he ⊢
    linarith only [he, sp.neg_moment G]

end

theorem certified_reserve {n : ℕ} (d : Fin n → Bool)
    (s : Fin n → Signed) (p : Fin n → Profile)
    (hp : ∀ i, Certified.{v} (s i) (p i))
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hz : wrow d p (fun i => 1-w i) 0 = 0) {c : ℝ} (hc : 0 < c) :
    Certified.{v} (.node n d s) (reserve d p w c) := by
  intro W _ _ A sp
  apply sp.store_bound (wrow d p w) (wcol d p w) (wrow d p (fun i => 1-w i))
    (wcol d p (fun i => 1-w i)) (wcredit p w) (net p) c (msg_positive A _) hz hc
  intro x
  rw [← sp.weighted_response,← sp.weighted_response, sp.moment_net, sp.moment_wcredit]
  exact cost_retain A d s _ _ _ (fun i => hp i A sp) w hw hs x

end Arbor
end
end

section
noncomputable section
namespace Arbor.Budget
open Jet

universe v

def Paid (m l x cash : ℝ) : Prop :=
  m - l + 3/10*x ≤ cash ∧ m-l/2 ≤ cash ∧ m-2*l+9/20*x ≤ cash

def Solves (t : Chart) : Prop :=
  ∀ {W : Type v} [Fintype W] [Nonempty W] (A : W → W → Prop)
    (sp : SpeSplit A (bias A)), ∃ m l : ℝ,
    Bound A (msg (skew A) t.signed) m (sp.pair t.entry.a t.entry.b) l ∧
    Paid m l (sp.moment (line t.entry.b)) (sp.moment (book t))

theorem Solves.good {t : Chart} (hs : Solves.{v} t) (ht : t.ValidTree)
    (hb : ∀ z ∈ Set.Icc 0 q, book t z ≤ 0) : Good.{v} t.signed := by
  intro W _ _ _ A _ _
  let sp := speSplit A (bias A)
  obtain ⟨m,l,hm,hl⟩ := hs A sp
  have hx : 0 ≤ sp.moment (line t.entry.b) :=
    sp.moment_nonneg (fun z hz => (line_range ht.cond_at.2 hz).1)
  have hc : sp.moment (book t) ≤ 0 := by
    simpa only [zero_mul] using sp.moment_le_const hb
  exact (bound_mean hm).trans (Real.exp_le_one_iff.mpr (by linarith only [hl.1,hx,hc]))

def xPart (d : Bool) (v : Entry) (z : ℝ) : ℝ := bandSign d * (1-z*v.b z)
def yPart (e : Bool) (v : Entry) (z : ℝ) : ℝ := bandSign e * v.a z
def arm (d e : Bool) (t : Chart) := turn t.signed (d == e)

variable {W : Type v} [Fintype W] [Nonempty W] {A : W → W → Prop}
    (sp : SpeSplit A (bias A))

def ArmBound (d e : Bool) (t : Chart) (m l : ℝ) : Prop :=
  ∀ x, step (skew A) d (msg (skew A) (arm d e t)) x ≤
    Real.exp m * (1 + sp.pair (xPart d t.entry) (yPart e t.entry) x - l)

theorem Solves.arm {t : Chart} (hs : Solves.{v} t) (d e : Bool) :
    ∃ m l : ℝ, ArmBound sp d e t m l ∧
      Paid m l (sp.moment (line t.entry.b)) (sp.moment (book t)) := by
  by_cases h : d = e
  · subst e
    obtain ⟨m,l,hb,hp⟩ := hs A sp
    refine ⟨m,l,?_,hp⟩
    intro x
    have he := hb d x
    cases d
    · rw [sp.response_pair_false] at he
      unfold xPart yPart Budget.arm
      simpa [turn] using he
    · rw [sp.response_pair_true] at he
      unfold xPart yPart Budget.arm
      simpa [turn] using he
  · obtain ⟨m,l,hb,hp⟩ := hs (oprel A) sp.opposite
    rw [sp.opposite_pair] at hb
    rw [sp.opposite_moment,sp.opposite_moment] at hp
    refine ⟨m,l,?_,hp⟩
    intro x
    have he := bound_flip hb d x
    cases d <;> cases e
    · exact (h rfl).elim
    · rw [sp.response_pair_false] at he
      unfold xPart yPart Budget.arm
      simpa [turn] using he
    · rw [sp.response_pair_true] at he
      unfold xPart yPart Budget.arm
      simpa [turn] using he
    · exact (h rfl).elim

omit [Nonempty W] in
theorem moment_book {n : ℕ} (d e : Fin n → Bool) (c : Fin n → Chart)
    (v : Entry) :
    sp.moment (book (.node n d e c v)) = sp.moment (fun z => toll z v) +
      ∑ i, (sp.moment (book (c i)) + sp.moment (fun z => link z (c i).entry)) := by
  rw [show book (.node n d e c v) = fun z =>
      toll z v + ∑ i, (book (c i) z + link z (c i).entry) from funext (book_node d e c v)]
  rw [sp.moment_add,sp.moment_sum (fun i z => book (c i) z + link z (c i).entry)]
  simp only [sp.moment_add]

end Arbor.Budget
end
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W] {A : W → W → Prop}

def Entry.first (v : Entry) (s : Bool) (z : ℝ) := bandSign s * (1-z*v.b z)
def Entry.second (v : Entry) (t : Bool) (z : ℝ) := bandSign t * v.a z

def Duo (sp : SpeSplit A (bias A)) (p : Chart) (m l : ℝ) : Prop :=
  Bound A (msg (skew A) p.signed) m (sp.pair p.entry.a p.entry.b) l ∧
  Bound (oprel A) (msg (skew (oprel A)) p.signed) m
    (sp.opposite.pair p.entry.a p.entry.b) l

def Chart.input (p : Chart) (s t : Bool) (x : W) (A : W → W → Prop) :=
  step (skew A) s (msg (skew A) (turn p.signed (s == t))) x

def Chart.outFun (p : Chart) (sp : SpeSplit A (bias A)) (s t : Bool) :=
  sp.pair (p.entry.first s) (p.entry.second t)

variable {sp : SpeSplit A (bias A)} {p : Chart} {m l : ℝ}

theorem Duo.swap (h : Duo sp p m l) : Duo sp.opposite p m l := by
  refine ⟨h.2, ?_⟩
  rw [sp.opposite.opposite_pair, sp.opposite_pair]
  simp only [neg_neg]
  exact h.1

theorem Duo.out (h : Duo sp p m l) (s t : Bool) (x : W) :
    0 ≤ p.input s t x A ∧
    p.input s t x A ≤ Real.exp m * (1 + p.outFun sp s t x - l) ∧
    |p.outFun sp s t x| ≤ 1 - l := by
  let R := fun z => bandSign (s == t) * p.entry.a z
  let u := turn p.signed (s == t)
  have ht : Bound A (msg (skew A) u) m (sp.pair R p.entry.b) l := by
    by_cases he : (s == t) = true
    · simpa only [u, R, he, turn, bandSign, ↓reduceIte, one_mul] using h.1
    · have hf := h.2
      rw [sp.opposite_pair] at hf
      simpa only [u, R, turn, bandSign, ite_eq_right he, neg_one_mul] using bound_flip hf
  have hr : response A s (sp.pair R p.entry.b) = p.outFun sp s t := by
    unfold Chart.outFun Entry.first Entry.second
    cases s <;> cases t <;>
      simp [R, bandSign, sp.response_pair_true,
        sp.response_pair_false]
  refine ⟨step_positive A s (msg_positive A u) x, ?_, ?_⟩
  · rw [← hr]
    exact ht s x
  · rw [← hr]
    exact bound_range (msg_positive A u) ht s x

theorem Chart.input_prod {n : ℕ} (s t : Fin n → Bool) (c : Fin n → Chart)
    (v : Entry) (x : W) :
    msg (skew A) (Chart.node n s t c v).signed x =
      ∏ i, (c i).input (s i) (t i) x A := by
  rw [signed, msg]
  rfl

theorem Chart.outFun_sum {n : ℕ} (s t : Fin n → Bool) (c : Fin n → Chart)
    (x : W) :
    ∑ i, (c i).outFun sp (s i) (t i) x = sp.pair (Chart.row c s) (Chart.col c t) x := by
  change _ = sp.pair (fun z => ∑ i, (c i).entry.first (s i) z) (fun z => ∑ i, (c i).entry.second (t i) z) x
  rw [sp.pair_sum (fun i => (c i).entry.first (s i)) (fun i => (c i).entry.second (t i))]
  exact (Finset.sum_apply ..).symm

theorem Duo.mean [Nonempty W] (h : Duo sp p m l) (hle : m ≤ l) :
    avg (msg (skew A) p.signed) ≤ 1 :=
  (bound_mean h.1).trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hle))

end Arbor
end
end

section
noncomputable section
namespace Arbor
open Finset

universe u v

def Shape.tip : Shape := .node 0 Fin.elim0
def Shape.single (c : Shape) : Shape := .node 1 (fun _ => c)

def Shape.arity : Shape → ℕ
  | .node n _ => n

@[simp] theorem Shape.arity_node {n : ℕ} {c : Fin n → Shape} :
    (Shape.node n c).arity = n := rfl

def Shape.Active : Shape → Prop
  | .node _ c => Odd (∑ i, (c i).arity) ∨ ∃ i, (c i).Active

@[simp] theorem Shape.active_node {n : ℕ} {c : Fin n → Shape} :
    (Shape.node n c).Active ↔ Odd (∑ i, (c i).arity) ∨ ∃ i, (c i).Active :=
  Iff.rfl

def Shape.Trims (a b : Shape) : Prop :=
  ∀ s : Signed, s.shape = b → ∃ p : Signed, p.shape = a ∧
    ∀ (W : Type v) [Fintype W] [Nonempty W] (A : W → W → Prop) (x : W),
      msg (skew A) p x ≤ msg (skew A) s x

private theorem trim_unpack {n : ℕ} {c : Fin n → Shape} {p : Signed}
    (hp : p.shape = .node n c) :
    ∃ (d : Fin n → Bool) (s : Fin n → Signed),
      p = .node n d s ∧ ∀ i, (s i).shape = c i := by
  cases p with
  | node m d s =>
    rw [Signed.shape] at hp
    obtain ⟨hm,hc⟩ := Shape.node.inj hp
    subst m
    exact ⟨d,s,rfl,fun i => congrFun (eq_of_heq hc) i⟩

theorem Shape.Trims.node {n : ℕ} {c r : Fin n → Shape}
    (h : ∀ i, Shape.Trims.{v} (c i) (r i)) :
    Shape.Trims.{v} (.node n c) (.node n r) := by
  intro p hp
  obtain ⟨d,s,rfl,hs⟩ := trim_unpack hp
  choose u hu hh using fun i => h i (s i) (hs i)
  refine ⟨.node n d u, ?_, ?_⟩
  · rw [Signed.shape,funext hu]
  intro W _ _ A x
  rw [msg,msg]
  apply prod_le_prod₀
  · exact fun i _ => step_positive A _ (msg_positive A (u i)) x
  exact fun i _ => step_order A _ (hh i W A) x

theorem Shape.Trims.refl (t : Shape) : Shape.Trims.{v} t t :=
  fun s hs => ⟨s,hs,fun _ _ _ _ _ => le_rfl⟩

theorem Shape.Trims.trans {a b c : Shape} (hab : Shape.Trims.{v} a b)
    (hbc : Shape.Trims.{v} b c) : Shape.Trims.{v} a c := by
  intro s hs
  obtain ⟨u,hu,hu'⟩ := hbc s hs
  obtain ⟨p,hp,hp'⟩ := hab u hu
  exact ⟨p,hp,fun W _ _ A x => (hp' W A x).trans (hu' W A x)⟩

def Shape.Cancel {n : ℕ} (c : Fin n → Shape) (S : Finset (Fin n)) : Prop :=
  ∃ (d : Fin n → Bool) (s : Fin n → Signed), (∀ i ∈ S, (s i).shape = c i) ∧
    ∀ (W : Type v) [Fintype W] [Nonempty W] (A : W → W → Prop) (x : W),
      (∏ i ∈ S, step (skew A) (d i) (msg (skew A) (s i)) x) ≤ 1

theorem Shape.Cancel.empty {n : ℕ} (c : Fin n → Shape) : Shape.Cancel.{v} c ∅ :=
  ⟨fun _ => true,fun i => (c i).bareSign,fun i _ => (c i).bareSign_shape,
    fun _ _ _ _ _ => by simp⟩

theorem Shape.Trims.select {n m : ℕ} {c : Fin n → Shape} {r : Fin m → Shape}
    (j : Fin m ↪ Fin n) (hs : Shape.Cancel.{v} c (univ.map j)ᶜ)
    (hj : ∀ k, Shape.Trims.{v} (c (j k)) (r k)) :
    Shape.Trims.{v} (.node n c) (.node m r) := by
  intro p hp
  cases p with
  | node l b t =>
    rw [Signed.shape] at hp
    obtain ⟨hl,ht⟩ := Shape.node.inj hp
    subst l
    choose s hshape hle using fun k => hj k (t k) (congrFun (eq_of_heq ht) k)
    obtain ⟨d,a,ha,hprod⟩ := hs
    let dir := Function.extend j b d
    let child := Function.extend j s a
    have hm (i : Fin n) : i ∈ (univ.map j)ᶜ ↔ ¬∃ k, j k = i := by simp [Finset.mem_map]
    refine ⟨.node n dir child, ?_, ?_⟩
    · rw [Signed.shape]
      refine congrArg (Shape.node n) (funext fun i => ?_)
      by_cases h : ∃ k, j k = i
      · obtain ⟨k,rfl⟩ := h
        rw [show child (j k) = s k from j.injective.extend_apply _ _ _, hshape]
      rw [show child i = a i from Function.extend_apply' _ _ _ h, ha i ((hm i).mpr h)]
    intro W _ _ A x
    let f := fun i => step (skew A) (dir i) (msg (skew A) (child i)) x
    have hn (i : Fin n) : 0 ≤ f i := step_positive A _ (msg_positive A (child i)) x
    have hside : (∏ i ∈ (univ.map j)ᶜ, f i) ≤ 1 := by
      refine le_trans (le_of_eq (prod_congr rfl ?_)) (hprod W A x)
      intro i hi
      have h := (hm i).mp hi
      simp only [f,dir,child,Function.extend_apply' _ _ _ h]
    rw [msg,msg]
    change (∏ i, f i) ≤ _
    rw [← prod_mul_prod_compl (univ.map j) f, prod_map]
    refine (mul_le_of_le_one_right (prod_nonneg (fun k _ => hn (j k))) hside).trans ?_
    refine prod_le_prod₀ (fun k _ => hn (j k)) (fun k _ => ?_)
    simp only [f,dir,child,j.injective.extend_apply]
    exact step_order A _ (hle k W A) x

open Classical in

def EvenGroups {n : ℕ} {κ : Type u} (r : Fin n → κ) (S : Finset (Fin n)) : Prop :=
  ∀ k : κ, Even (S.filter (fun i => r i = k)).card

theorem Shape.Cancel.by_bound {n : ℕ} {κ : Type u} {c : Fin n → Shape}
    {S : Finset (Fin n)} (r : Fin n → κ) (he : EvenGroups r S)
    (s : Fin n → Signed) (hs : ∀ i ∈ S, (s i).shape = c i)
    (hb : ∀ (W : Type v) [Fintype W] [Nonempty W] (A : W → W → Prop) (k : κ),
      ∃ F : W → ℝ, (∀ x, 0 ≤ F x) ∧ avg F ≤ 1 ∧
        ∀ i ∈ S, r i = k → ∀ x, msg (skew A) (s i) x ≤ F x) :
    Shape.Cancel.{v} c S := by
  classical
  choose dir hdir using fun k => bare_balance (S.filter fun i => r i = k)
  let d := fun i => dir (r i) i
  refine ⟨d,s,hs,?_⟩
  intro W _ _ A x
  let f := fun i => step (skew A) (d i) (msg (skew A) (s i)) x
  have hn (i : Fin n) : 0 ≤ f i := step_positive A _ (msg_positive A _) x
  change (∏ i ∈ S, f i) ≤ 1
  rw [← prod_fiberwise_of_maps_to (s:=S) (t:=S.image r)
    (g:=r) (fun i hi => mem_image_of_mem r hi) f]
  refine prod_le_one₀ (fun _ _ => prod_nonneg (fun i _ => hn i)) (fun k _ => ?_)
  obtain ⟨F,hF,hm,hcover⟩ := hb W A k
  let B := fun b => step (skew A) b F x
  have hpair : B true * B false ≤ 1 := by
    unfold B
    rw [step_true,step_false_skew]
    nlinarith only [mul_self_le_mul_self (spe_avg_nn hF) hm, sq_nonneg (act (skew A) F x)]
  have h := hdir k B (fun b => step_positive A b hF x) hpair
  rw [ite_eq_left (he k)] at h
  refine le_trans (prod_le_prod₀ (fun i _ => hn i) ?_) h
  intro i hi
  obtain ⟨hi,hik⟩ := mem_filter.mp hi
  simp only [f,d,hik,B]
  exact step_order A _ (hcover i hi hik) x

namespace Prune
open Finset

variable {n : ℕ} {S : Finset (Fin n)}

theorem paired (f : Fin n → ℕ) (hc : Even S.card) (hs : Even (∑ i ∈ S, f i)) :
    EvenGroups (fun i => decide (Odd (f i))) S := by
  have ht := (even_sum_iff_even_card_odd f).mp hs
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => Odd (f i)), Nat.even_add] at hc
  intro k
  cases k with
  | false => simpa only [decide_eq_false_iff_not] using hc.mp ht
  | true => simpa only [decide_eq_true_eq] using ht

end Prune

def Shape.Pruned : Shape → Prop
  | .node _ c => (∀ i, (c i).Pruned) ∧
    (∀ i j, c i = Shape.tip → c j = Shape.tip → i = j) ∧
    (∀ i j, c i = Shape.tip.single → c j = Shape.tip.single → i = j)

@[simp] theorem Shape.pruned_node {n : ℕ} {c : Fin n → Shape} :
    (Shape.node n c).Pruned ↔ (∀ i, (c i).Pruned) ∧
      (∀ i j, c i = Shape.tip → c j = Shape.tip → i = j) ∧
      (∀ i j, c i = Shape.tip.single → c j = Shape.tip.single → i = j) := Iff.rfl

@[simp] theorem Shape.tip_not_active : ¬Shape.tip.Active := by
  simp [Shape.tip]

@[simp] theorem Shape.single_tip_not_active : ¬Shape.tip.single.Active := by
  simp [Shape.single, show Shape.tip.arity = 0 from rfl]

@[simp] theorem Shape.pruned_tip : Shape.tip.Pruned := by
  simp [Shape.tip]

@[simp] theorem Shape.pruned_single_tip : Shape.tip.single.Pruned := by
  rw [Shape.single, Shape.pruned_node]
  exact ⟨fun _ => Shape.pruned_tip,fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem Shape.Pruned.inactive {t : Shape} (ht : t.Pruned) (ha : ¬t.Active) :
    t = Shape.tip ∨ t = Shape.tip.single := by
  induction t with
  | node n c ih =>
    obtain ⟨hc,hl,ho⟩ := Shape.pruned_node.mp ht
    rw [Shape.active_node] at ha
    have he : Even (∑ i, (c i).arity) :=
      Nat.not_odd_iff_even.mp fun h => ha (.inl h)
    have hi (i : Fin n) := ih i (hc i) fun h => ha (.inr ⟨i,h⟩)
    have hs (i : Fin n) (h : Odd (c i).arity) : c i = Shape.tip.single := by
      rcases hi i with hh|hh
      · rw [hh,Shape.tip,Shape.arity_node] at h
        simp at h
      exact hh
    have hall (i : Fin n) : c i = Shape.tip := by
      rcases hi i with hh|hh
      · exact hh
      have hcard := (even_sum_iff_even_card_odd (fun i => (c i).arity)).mp he
      have ht : univ.filter (fun j => Odd (c j).arity) = {i} := by
        ext j
        simp only [mem_filter,mem_univ,true_and,mem_singleton]
        exact ⟨fun h => ho j i (hs j h) hh,fun h => by rw [h,hh]; exact odd_one⟩
      rw [ht,card_singleton] at hcard
      simp at hcard
    cases n with
    | zero =>
      exact Or.inl (congrArg (Shape.node 0) (funext fun i => Fin.elim0 i))
    | succ n =>
      have hn : n = 0 := by
        by_contra h
        let j : Fin (n+1) := ⟨1, by omega⟩
        have hj := congrArg Fin.val (hl 0 j (hall 0) (hall j))
        exact Nat.zero_ne_one hj
      subst n
      exact Or.inr (congrArg (Shape.node 1) (funext hall))

theorem Shape.Pruned.inactive_iff {t : Shape} (ht : t.Pruned) :
    ¬t.Active ↔ t = Shape.tip ∨ t = Shape.tip.single :=
  ⟨ht.inactive,fun h => by rcases h with rfl|rfl <;> simp⟩

end Arbor
end
end

section
noncomputable section
namespace Arbor
open Finset

universe u v

namespace Prune

variable {n : ℕ} {c : Fin n → Shape} {S : Finset (Fin n)}

def simple (b : Bool) : Shape := if b then Shape.tip.single else Shape.tip

theorem simple_mean (b : Bool) {W : Type*} [Fintype W] [Nonempty W] (A : W → W → Prop) :
    avg (msg (skew A) (simple b).bareSign) = 1 := by
  have hl : msg (skew A) Shape.tip.bareSign = (fun _ => 1) := by
    funext x
    simp [Shape.tip,Shape.bareSign,msg]
  cases b with
  | false =>
    change avg (msg (skew A) Shape.tip.bareSign) = 1
    rw [hl,spe_avg_const]
  | true =>
    have h := dot_act_self_zero A (fun _ => 1)
    simp only [dot,one_mul] at h
    have hm : msg (skew A) Shape.tip.single.bareSign =
        fun x => 1 + act (skew A) (fun _ => 1) x := by
      funext x
      simp only [Shape.single,Shape.bareSign,msg,Fin.prod_univ_one,Fin.val_zero,hl]
      simp [step_true,spe_avg_const]
    change avg (msg (skew A) Shape.tip.single.bareSign) = 1
    rw [hm,spe_avg_add,h,spe_avg_const,add_zero]

theorem shape_eq {t : Shape} (ht : t.Pruned) (ha : ¬t.Active) :
    t = simple (decide (Odd t.arity)) := by
  rcases ht.inactive ha with rfl | rfl
  · simp [simple, Shape.tip]
  simp [simple, Shape.single]

structure Removable (c : Fin n → Shape) (S : Finset (Fin n)) : Prop where
  inactive : ∀ i ∈ S, ¬(c i).Active
  even : Even S.card
  evenSum : Even (∑ i ∈ S, (c i).arity)

theorem Removable.cancel (h : Removable c S) (hp : ∀ i, (c i).Pruned) :
    Shape.Cancel.{v} c S := by
  refine Shape.Cancel.by_bound _ (paired (fun i => (c i).arity) h.even h.evenSum)
    (fun i => (c i).bareSign) (fun i _ => (c i).bareSign_shape) ?_
  intro W _ _ A b
  refine ⟨msg (skew A) (simple b).bareSign, msg_positive A _, (simple_mean b A).le, ?_⟩
  intro i hi he x
  rw [← he, ← shape_eq (hp i) (h.inactive i hi)]

theorem Removable.insert_two (h : Removable c S) {i j : Fin n}
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) (ha : ¬(c i).Active) (he : c i = c j) :
    Removable c (insert i (insert j S)) := by
  have hi' : i ∉ insert j S := by simp [hi,hne]
  constructor
  · intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact ha
    rcases mem_insert.mp hk with rfl|hk
    · rwa [← he]
    exact h.inactive k hk
  · rw [card_insert_of_notMem hi',card_insert_of_notMem hj,Nat.even_add_one,Nat.even_add_one]
    exact not_not.mpr h.even
  · rw [sum_insert hi',sum_insert hj,he,← add_assoc]
    exact (Even.add_self _).add h.evenSum

theorem find_removable (c : Fin n → Shape) :
    ∃ S, Removable c S ∧ ∀ i j, i ∉ S → j ∉ S → ¬(c i).Active → c i = c j → i = j := by
  classical
  let R := univ.filter (Removable c)
  have hR : R.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    constructor <;> simp
  obtain ⟨S,hs,hmax⟩ := exists_max_image R card hR
  have h := (mem_filter.mp hs).2
  refine ⟨S,h,?_⟩
  intro i j hi hj ha he
  by_contra hne
  have hh := hmax _ (mem_filter.mpr ⟨mem_univ _,h.insert_two hi hj hne ha he⟩)
  rw [card_insert_of_notMem (by simp [hi,hne] : i ∉ insert j S),card_insert_of_notMem hj] at hh
  omega

theorem embedding (S : Finset (Fin n)) :
    ∃ j : Fin S.card ↪ Fin n, univ.map j = S := by
  let j : Fin S.card ↪ Fin n :=
    S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine ⟨j,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    exact (S.equivFin.symm k).property
  · intro hi
    refine mem_map.mpr ⟨S.equivFin ⟨i,hi⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨i,hi⟩)

theorem sum_parity {f g : Fin n → ℕ} (p : ∀ i, Odd (f i) ↔ Odd (g i)) :
    Odd (∑ i, f i) ↔ Odd (∑ i, g i) := by
  rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd,
    even_sum_iff_even_card_odd,even_sum_iff_even_card_odd]
  simp_rw [p]

theorem node {r : Fin n → Shape} (h : ∀ i, (r i).Pruned) :
    ∃ t : Shape, t.Pruned ∧ Shape.Trims.{v} (.node n r) t ∧
      (Odd n ↔ Odd t.arity) ∧ ((Shape.node n r).Active ↔ t.Active) := by
  obtain ⟨S,hs,hu⟩ := find_removable r
  obtain ⟨j,hj⟩ := embedding Sᶜ
  have hj' : (univ.map j)ᶜ = S := by rw [hj,compl_compl]
  have hn (i : Fin Sᶜ.card) : j i ∉ S := by
    have hm : j i ∈ univ.map j := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    rw [hj] at hm
    exact mem_compl.mp hm
  let t := Shape.node Sᶜ.card (fun i => r (j i))
  have ht : t.Pruned := by
    refine Shape.pruned_node.mpr ⟨fun i => h (j i),?_,?_⟩
    · intro i k hi hk
      exact j.injective (hu _ _ (hn i) (hn k) (by rw [hi]; simp) (hi.trans hk.symm))
    intro i k hi hk
    exact j.injective (hu _ _ (hn i) (hn k) (by rw [hi]; simp) (hi.trans hk.symm))
  have htr : Shape.Trims.{v} (.node n r) t :=
    Shape.Trims.select j (by rw [hj'];exact hs.cancel h) fun _ => .refl _
  refine ⟨t,ht,htr,?_,?_⟩
  · have he : S.card + Sᶜ.card = n := by simp
    change Odd n ↔ Odd Sᶜ.card
    exact (iff_of_eq (congrArg Odd he.symm)).trans
      (Nat.odd_add'.trans (by rw [iff_true_intro hs.even,iff_true]))
  have hsum : Odd (∑ i, (r i).arity) ↔ Odd (∑ k, (r (j k)).arity) := by
    have hm := sum_map univ j (fun i => (r i).arity)
    rw [hj] at hm
    rw [← sum_add_sum_compl S (fun i => (r i).arity),
      Nat.odd_add',iff_true_intro hs.evenSum,iff_true,hm]
  have hk : (∃ i, (r i).Active) ↔ (∃ k, (r (j k)).Active) := by
    refine ⟨?_,fun ⟨k,hk⟩ => ⟨j k,hk⟩⟩
    rintro ⟨i,hi⟩
    have hi' : i ∈ univ.map j := by
      rw [hj,mem_compl]
      exact fun h => hs.inactive i h hi
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi'
    exact ⟨k,hi⟩
  exact or_congr hsum hk

end Prune

theorem Shape.prune_strong (t : Shape) :
    ∃ r : Shape, r.Pruned ∧ Shape.Trims.{v} t r ∧
      (Odd t.arity ↔ Odd r.arity) ∧ (t.Active ↔ r.Active) := by
  induction t with
  | node n c ih =>
    choose r hr htr ho ha using ih
    obtain ⟨t,ht,ht',ho',ha'⟩ := Prune.node.{v} hr
    exact ⟨t,ht,(Shape.Trims.node htr).trans ht',ho',
      (or_congr (Prune.sum_parity ho) (exists_congr ha)).trans ha'⟩

theorem Shape.prune (t : Shape) :
    ∃ r : Shape, r.Pruned ∧ Shape.Trims.{v} t r := by
  obtain ⟨r,hr,htr,_⟩ := t.prune_strong.{v}
  exact ⟨r,hr,htr⟩

theorem Shape.Trims.lift_good {t r : Shape} (h : Shape.Trims.{v} t r)
    (hg : ∃ p : Signed, p.shape = r ∧ Good.{v} p) :
    ∃ s : Signed, s.shape = t ∧ Good.{v} s := by
  obtain ⟨p,hp,hpg⟩ := hg
  obtain ⟨s,hs,hle⟩ := h p hp
  refine ⟨s,hs,?_⟩
  intro W _ _ _ A ha hb
  exact (spe_avg_mono (hle W A)).trans (hpg W A ha hb)

theorem Shape.Pruned.inactive_good {t : Shape} (h : t.Pruned) (ha : ¬t.Active) :
    Good.{v} t.bareSign := by
  intro W _ _ _ A _ _
  rw [Prune.shape_eq h ha]
  exact (Prune.simple_mean _ A).le

theorem good_of_pruned
    (hp : ∀ r : Shape, r.Pruned → r.Active → ∃ p : Signed, p.shape = r ∧ Good.{v} p)
    (t : Shape) : ∃ s : Signed, s.shape = t ∧ Good.{v} s := by
  obtain ⟨r,hr,htr⟩ := t.prune.{v}
  apply htr.lift_good
  by_cases ha : r.Active
  · exact hp r hr ha
  exact ⟨r.bareSign, r.bareSign_shape, hr.inactive_good ha⟩

theorem goal_of_pruned {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    (hp : ∀ r : Shape, r.Pruned → r.Active → ∃ p : Signed, p.shape = r ∧ Good.{v} p) :
    Goal.{u,v} T :=
  goal_of_shapes T ht (good_of_pruned hp)

end Arbor
end
end

section
noncomputable section
namespace Arbor.Shape
open Finset Classical

variable {n : ℕ} {c : Fin n → Shape}

def live (c : Fin n → Shape) : Finset (Fin n) := univ.filter fun i => (c i).Active
def tips (c : Fin n → Shape) : Finset (Fin n) := univ.filter fun i => c i = tip
def ones (c : Fin n → Shape) : Finset (Fin n) := univ.filter fun i => c i = tip.single
def high (c : Fin n → Shape) : Finset (Fin n) := univ.filter fun i => Odd (c i).arity

@[simp] theorem mem_live {i : Fin n} : i ∈ live c ↔ (c i).Active := by simp [live]
@[simp] theorem mem_tips {i : Fin n} : i ∈ tips c ↔ c i = tip := by simp [tips]
@[simp] theorem mem_ones {i : Fin n} : i ∈ ones c ↔ c i = tip.single := by simp [ones]
@[simp] theorem mem_high {i : Fin n} : i ∈ high c ↔ Odd (c i).arity := by simp [high]

theorem sum_active (c : Fin n → Shape) :
    (∑ i, if (c i).Active then (1:ℝ) else 0) = ((live c).card : ℝ) := by
  rw [live,← sum_filter]
  simp

theorem sum_high (c : Fin n → Shape) :
    (∑ i, if Odd (c i).arity then (1:ℝ) else 0) = ((high c).card : ℝ) := by
  rw [high,← sum_filter]
  simp

theorem live_le (c : Fin n → Shape) : (live c).card ≤ n := by
  simpa only [card_univ,Fintype.card_fin] using card_le_univ (live c)

theorem high_le (c : Fin n → Shape) : (high c).card ≤ n := by
  simpa only [card_univ,Fintype.card_fin] using card_le_univ (high c)

theorem active_iff : (node n c).Active ↔ Odd (high c).card ∨ 0 < (live c).card := by
  rw [active_node,high,← odd_sum_iff_odd_card_odd,card_pos]
  exact or_congr Iff.rfl (exists_congr fun _ => mem_live.symm)

theorem tip_ne_one : tip ≠ tip.single := by
  intro h
  have := congrArg arity h
  exact Nat.zero_ne_one this

theorem Pruned.child (p : (node n c).Pruned) (i : Fin n) : (c i).Pruned :=
  (pruned_node.mp p).1 i

theorem Pruned.cases_child (p : (node n c).Pruned) (i : Fin n) :
    (c i).Active ∨ c i = tip ∨ c i = tip.single :=
  or_iff_not_imp_left.mpr (p.child i).inactive

theorem Pruned.tips_le (p : (node n c).Pruned) : (tips c).card ≤ 1 :=
  card_le_one.mpr fun i hi j hj => (pruned_node.mp p).2.1 i j (mem_tips.mp hi) (mem_tips.mp hj)

theorem Pruned.ones_le (p : (node n c).Pruned) : (ones c).card ≤ 1 :=
  card_le_one.mpr fun i hi j hj => (pruned_node.mp p).2.2 i j (mem_ones.mp hi) (mem_ones.mp hj)

theorem Pruned.inactive_kids (p : (node n c).Pruned) :
    (live c)ᶜ = tips c ∪ ones c := by
  ext i
  rw [mem_compl,mem_live,mem_union,mem_tips,mem_ones,(p.child i).inactive_iff]

theorem disjoint_tips_ones (c : Fin n → Shape) : Disjoint (tips c) (ones c) :=
  disjoint_left.mpr fun _ h k => tip_ne_one ((mem_tips.mp h).symm.trans (mem_ones.mp k))

theorem Pruned.count (p : (node n c).Pruned) :
    (live c).card + (tips c).card + (ones c).card = n := by
  rw [add_assoc,← card_union_of_disjoint (disjoint_tips_ones c),← p.inactive_kids,
    card_add_card_compl,Fintype.card_fin]

theorem Pruned.bound (p : (node n c).Pruned) : n ≤ (live c).card + 2 := by
  have := p.count
  have := p.tips_le
  have := p.ones_le
  omega

theorem Pruned.high_split (p : (node n c).Pruned) :
    high c = (high c ∩ live c) ∪ ones c := by
  ext i
  simp only [mem_union,mem_inter,mem_high,mem_live,mem_ones]
  rcases p.cases_child i with ha|h|h
  · have hne : c i ≠ tip.single := fun he => single_tip_not_active (he ▸ ha)
    simp [ha,hne]
  · simp [h,tip,single]
  simp [h,single,tip]

theorem Pruned.high_count (p : (node n c).Pruned) :
    (high c).card = (high c ∩ live c).card + (ones c).card := by
  have hd : Disjoint (high c ∩ live c) (ones c) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have ha := mem_live.mp (mem_inter.mp hi).2
    rw [mem_ones.mp hj] at ha
    exact single_tip_not_active ha
  exact (congrArg card p.high_split).trans (card_union_of_disjoint hd)

theorem Pruned.active_leaf (p : (node n c).Pruned) (ha : (node n c).Active)
    (hm : (live c).card = 0) :
    (ones c).card = 1 ∧ ((n = 1 ∧ (tips c).card = 0) ∨ (n = 2 ∧ (tips c).card = 1)) ∧
    ∃ j, c j = tip.single ∧ ∀ i, i ≠ j → c i = tip := by
  have h0 := card_eq_zero.mp hm
  have h : Odd (high c).card := (active_iff.mp ha).resolve_right (by omega)
  rw [p.high_count,h0,inter_empty,card_empty,zero_add] at h
  have hp := h.pos
  have h1 := p.ones_le
  have h2 := p.tips_le
  have h3 := p.count
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨j,hj⟩ := card_pos.mp hp
  refine ⟨j,mem_ones.mp hj,?_⟩
  intro i hne
  rcases p.cases_child i with h|h|h
  · have hi := mem_live.mpr h
    rw [h0] at hi
    exact (notMem_empty _ hi).elim
  · exact h
  exact (hne (card_le_one.mp h1 _ (mem_ones.mpr h) _ hj)).elim

theorem Pruned.reflect (p : (node n c).Pruned) (hn : n = 3)
    (hm : (live c).card = 1) :
    (ones c).card = 1 ∧ (tips c).card = 1 ∧
    ∃ i j k, (c i).Active ∧ c j = tip.single ∧ c k = tip ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
  have h1 := p.ones_le
  have h2 := p.tips_le
  have h3 := p.count
  have ho : (ones c).card = 1 := by omega
  have hl : (tips c).card = 1 := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (live c).card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (ones c).card by omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (tips c).card by omega)
  have ha := mem_live.mp hi
  have hb := mem_ones.mp hj
  have hc := mem_tips.mp hk
  refine ⟨ho,hl,i,j,k,ha,hb,hc,?_,?_,?_,?_⟩
  · rintro rfl; rw [hb] at ha; exact single_tip_not_active ha
  · rintro rfl; rw [hc] at ha; exact tip_not_active ha
  · rintro rfl; exact tip_ne_one (hc.symm.trans hb)
  intro l
  rcases p.cases_child l with h|h|h
  · exact .inl (card_le_one.mp hm.le _ (mem_live.mpr h) _ hi)
  · exact .inr (.inr (card_le_one.mp h2 _ (mem_tips.mpr h) _ hk))
  exact .inr (.inl (card_le_one.mp h1 _ (mem_ones.mpr h) _ hj))

theorem Pruned.classify (p : (node n c).Pruned) :
    n = 1 ∨ (n = 3 ∧ (live c).card = 1) ∨ (Odd n ∧ 2 ≤ (live c).card) ∨ Even n := by
  have := p.bound
  rw [Nat.odd_iff,Nat.even_iff]
  omega

inductive Kind
  | U | R | G | E

def Matches (c : Fin n → Shape) : Kind → Prop
  | .U => n = 1
  | .R => n = 3 ∧ (live c).card = 1
  | .G => Odd n ∧ 2 ≤ (live c).card
  | .E => Even n

theorem Pruned.unique_kind (p : (node n c).Pruned) : ∃! k, Matches c k := by
  have h : ∃ k, Matches c k := by
    rcases p.classify with h|h|h|h
    · exact ⟨.U,h⟩
    · exact ⟨.R,h⟩
    · exact ⟨.G,h⟩
    exact ⟨.E,h⟩
  obtain ⟨k,hk⟩ := h
  have hle := live_le c
  refine ⟨k,hk,fun j hj => ?_⟩
  cases k <;> cases j <;> simp only [Matches,Nat.odd_iff,Nat.even_iff] at hk hj ⊢ <;> omega

end Arbor.Shape
end
end
