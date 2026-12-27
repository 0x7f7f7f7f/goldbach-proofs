import Conjectures.SampleCompression.QuadraticBound.TransferTail
import Conjectures.SampleCompression.QuadraticBound.WalkTail

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.TransferLaw

open Finset Real SampleCompression.Potential SampleCompression.Coupling
open SampleCompression.TransferTail SampleCompression.FirstWindow
open SampleCompression.Cross SampleCompression.Permanent
open scoped Classical

variable {W A I T U E Z Y : Type} [Fintype W]

theorem scale (p : Law W) (f : W → ℝ) (c : ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem avg_mono_pos (p : Law W) {f g : W → ℝ}
    (h : ∀ x, 0 < p.prob x → f x ≤ g x) : avg p f ≤ avg p g := by
  refine sum_le_sum fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with hx|hx
  · simp [← hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

structure Update (p : Law W) (S x : W → ℝ) (r : ℝ) where
  H : Type
  [finite : Fintype H]
  history : W → H
  past : H → ℝ
  adapted : ∀ w, S w = past (history w)
  centered : ∀ h, 0 < (observed p history).prob h → avg (given p history h) x = 0
  size : ∀ w, |x w| ≤ r

instance {p : Law W} {S x : W → ℝ} {r : ℝ} (a : Update p S x r) : Fintype a.H := a.finite

variable {p : Law W} {S x q : W → ℝ} {t r V v a : ℝ}

def Update.Variance (u : Update p S x r) (v : ℝ) : Prop :=
  ∀ h, 0 < (observed p u.history).prob h →
    avg (given p u.history h) (fun w => x w ^ 2) ≤ v

theorem Update.trivialVariance (u : Update p S x r) : u.Variance (r^2) := by
  intro h _
  refine avg_le _ fun w _ => ?_
  exact (sq_le_sq.mpr ((u.size w).trans (le_abs_self _)))

theorem Update.mgf (u : Update p S x r) (hv : u.Variance v) (ht : |t| * r ≤ 1) :
    avg p (fun w => exp (t * (S w + x w))) ≤
      exp (t^2 * v) * avg p (fun w => exp (t * S w)) := by
  let D := observed p u.history
  have one : ∀ h, 0 < D.prob h →
      avg (given p u.history h) (fun w => exp (t * x w)) ≤ exp (t^2 * v) := by
    intro h hh
    let m := given p u.history h
    have step : WalkTail.Step m.prob x r := ⟨m.nonneg, m.total, u.centered h hh, u.size⟩
    exact (step.mgf ht).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hv h hh) (sq_nonneg t)))
  have pref : avg p (fun w => exp (t * S w)) =
      avg D (fun h => exp (t * u.past h)) := by
    simp only [avg, D, observed, push_sum, u.adapted]
  rw [pref, ← scale, ← disintegrate p u.history (fun _ w => exp (t * (S w + x w)))]
  refine avg_mono_pos D fun h hh => ?_
  have eq : avg (given p u.history h) (fun w => exp (t * (S w + x w))) =
      exp (t * u.past h) * avg (given p u.history h) (fun w => exp (t * x w)) := by
    rw [← scale]
    refine avg_congr _ fun w hw => ?_
    rw [u.adapted, (raw_support hh hw).2, mul_add, exp_add]
  rw [eq, mul_comm (exp (t^2 * v))]
  exact mul_le_mul_of_nonneg_left (one h hh) (exp_pos _).le

inductive Walk (p : Law W) (r : ℝ) : (W → ℝ) → ℝ → Prop
  | zero : Walk p r (fun _ => 0) 0
  | add {S x : W → ℝ} {V v : ℝ} (old : Walk p r S V) (u : Update p S x r)
      (hv : u.Variance v) : Walk p r (fun w => S w + x w) (V + v)
  | pad {S : W → ℝ} {V V' : ℝ} (old : Walk p r S V) (le : V ≤ V') : Walk p r S V'

theorem Walk.mgf (h : Walk p r S V) (ht : |t| * r ≤ 1) :
    avg p (fun w => exp (t * S w)) ≤ exp (t^2 * V) := by
  induction h with
  | zero => simp
  | @add S x V v old u hv ih =>
    refine (u.mgf hv ht).trans ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_)
    rw [← exp_add, add_comm (t^2 * v), mul_add]
  | pad _ le ih => exact ih.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (sq_nonneg _)))

def tail (r V d : ℝ) := 2 * exp (-(d^2) / (4 * (V+r*d)))

theorem Walk.tail_bound (h : Walk p r S V) (hr : 0 < r) (hV : 0 ≤ V)
    {d : ℝ} (hd : 0 < d) :
    avg p (fun w => if d < |S w| then 1 else 0) ≤ tail r V d := by
  let t := d / (2 * (V + r*d))
  have hD : 0 < V + r*d := by positivity
  have ht : 0 < t := by unfold t; positivity
  have htr : t*r ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have he : -(t*d) + t^2*V ≤ -(d^2) / (4 * (V+r*d)) := by
    have htD : t * (2 * (V+r*d)) = d := div_mul_cancel₀ _ (by positivity)
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (-(t*d) + t^2*(V+r*d)) * (4 * (V+r*d)) :=
        mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (mul_pos hr hd).le) (sq_nonneg t))) (by positivity)
      _ = (t * (2 * (V+r*d)))^2 - 2*d*(t * (2 * (V+r*d))) := by ring
      _ = _ := by rw [htD]; ring
  calc
    _ ≤ avg p (fun w => exp (-(t*d)) * (exp (t * S w) + exp ((-t) * S w))) := by
      refine avg_mono _ fun w => ?_
      split
      · rename_i hw
        have ha := WalkTail.envelope_large ht.le (le_refl 0) hw.le
        simp only [WalkTail.envelope, mul_zero, add_zero] at ha
        rw [mul_add, ← exp_add, ← exp_add]
        exact ha.trans_eq (by congr 2 <;> ring)
      · positivity
    _ ≤ exp (-(t*d)) * (exp (t^2 * V) + exp (t^2 * V)) := by
      rw [scale, avg_add]
      refine mul_le_mul_of_nonneg_left (add_le_add (h.mgf ?_) ?_) (exp_pos _).le
      · rwa [abs_of_pos ht]
      · simpa only [neg_sq] using h.mgf (t := -t) (by rwa [abs_neg, abs_of_pos ht])
    _ ≤ tail r V d := by
      rw [← two_mul, mul_left_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num)

inductive Capital (p : Law W) (r a : ℝ) : (W → ℝ) → (W → ℝ) → ℝ → Prop
  | initial : Capital p r a (fun _ => a) (fun _ => 0) 0
  | multiply {q S x : W → ℝ} {V : ℝ} (old : Capital p r a q S V)
      (u : Update p S x r) :
      Capital p r a (fun w => q w * (1 + x w)) (fun w => S w + x w) (V + r^2)
  | pad {q S : W → ℝ} {V V' : ℝ} (old : Capital p r a q S V) (le : V ≤ V') :
      Capital p r a q S V'

theorem Capital.walk (h : Capital p r a q S V) : Walk p r S V := by
  induction h with
  | initial => exact .zero
  | multiply _ u ih => exact .add ih u u.trivialVariance
  | pad _ le ih => exact .pad ih le

private theorem inverse (hr : r ≤ 1 / 2) {d : ℝ} (hd : |d| ≤ r) :
    1 ≤ (1+d) * exp (-d + 2*r^2) := by
  have hl := (abs_le.mp hd).1
  have hp : 0 ≤ 1+d := by linarith
  have sq : d ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (hd.trans (le_abs_self _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp)
  nlinarith only [sq, mul_nonneg (sq_nonneg r) (show 0 ≤ 1 + 2*d by linarith)]

theorem Capital.compare (h : Capital p r a q S V) (ha : 0 < a) (hr : r ≤ 1/2) (w : W) :
    0 < q w ∧ q w ≤ a * exp (S w) ∧ a ≤ q w * exp (-S w + 2*V) := by
  induction h with
  | initial => simp [ha]
  | @multiply q S x V old u ih =>
    have hx : 0 < 1 + x w := by linarith only [(abs_le.mp (u.size w)).1, hr]
    refine ⟨mul_pos ih.1 hx, ?_, ?_⟩
    · rw [exp_add, ← mul_assoc]
      exact mul_le_mul ih.2.1 (by simpa only [add_comm] using add_one_le_exp (x w))
        hx.le (mul_pos ha (exp_pos _)).le
    · have hi := mul_le_mul_of_nonneg_left (inverse hr (u.size w))
        (mul_pos ih.1 (exp_pos (-S w + 2*V))).le
      rw [mul_one] at hi
      refine (ih.2.2.trans hi).trans_eq ?_
      rw [show -(S w + x w) + 2*(V+r^2) = (-S w + 2*V) + (-x w + 2*r^2) by ring,
        exp_add (-S w + 2*V) (-x w + 2*r^2)]
      ring
  | @pad q S V V' old le ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [le])) ih.1.le)⟩

theorem Capital.moment (h : Capital p r a q S V) (ha : 0 < a) (hr : r ≤ 1/2) :
    avg p (fun w => q w ^ 2) ≤ a^2 * exp (4*V) := by
  have hm : avg p (fun w => exp (2 * S w)) ≤ exp (4 * V) := by
    have hm := h.walk.mgf (t := 2) (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
    norm_num at hm
    exact hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg a))
  rw [← scale]
  refine avg_mono _ fun w => ?_
  have hb := h.compare ha hr w
  rw [two_mul, exp_add, ← pow_two, ← mul_pow]
  exact pow_le_pow_left₀ hb.1.le hb.2.1 _

theorem Capital.forward (h : Capital p r a q S V) (ha : 0 < a) (hr : r ≤ 1/2) :
    avg p (fun w => q w ^ 2 / a) ≤ a * exp (4*V) := by
  rw [avg_div]
  exact (div_le_div_of_nonneg_right (h.moment ha hr) ha.le).trans_eq (by field_simp)

theorem Capital.reverse (h : Capital p r a q S V) (ha : 0 < a) (hr : r ≤ 1/2)
    (hV : 0 ≤ V) : avg p (fun w => a ^ 2 / q w) ≤ a * exp (4*V) := by
  have hm : avg p (fun w => exp (-S w)) ≤ exp V := by
    have hm := h.walk.mgf (t := -1) (by simp; linarith)
    simpa using hm
  calc
    _ ≤ avg p (fun w => a * (exp (2*V) * exp (-S w))) := by
      refine avg_mono _ fun w => ?_
      have hc := h.compare ha hr w
      rw [div_le_iff₀ hc.1, ← exp_add, add_comm (2*V)]
      have hi := mul_le_mul_of_nonneg_left hc.2.2 ha.le
      exact (show a^2 ≤ _ from (pow_two a).le).trans (hi.trans_eq (by ring))
    _ ≤ a * (exp (2*V) * exp V) := by
      rw [scale, scale]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (exp_pos _).le) ha.le
    _ ≤ a * exp (4*V) := by
      rw [← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) ha.le

theorem Capital.marked (h : Capital p r a q S V) (ha : 0 < a)
    (hr : 0 < r) (hr' : r ≤ 1 / 2) (hV : 0 ≤ V) (hv : 0 < log 2 - 2*V) :
    avg p (fun w => if 2*a < q w ∨ 2*q w < a then 1 else 0) ≤
      tail r V (log 2 - 2*V) := by
  refine le_trans (avg_mono _ ?_) (h.walk.tail_bound hr hV hv)
  intro w
  split
  · rename_i mark
    rw [ite_eq_left]
    by_contra! hn
    have hb := h.compare ha hr' w
    rcases mark with mark|mark
    · have h1 : exp (S w) ≤ 2 :=
        (exp_le_exp.mpr (show S w ≤ log 2 by
          linarith only [(abs_le.mp hn).2, hV])).trans_eq (exp_log (by norm_num))
      linarith only [mark, hb.2.1, mul_le_mul_of_nonneg_left h1 ha.le]
    · have h1 : exp (-S w + 2*V) ≤ 2 :=
        (exp_le_exp.mpr (show -S w + 2*V ≤ log 2 by
          linarith only [(abs_le.mp hn).1])).trans_eq (exp_log (by norm_num))
      linarith only [mark, hb.2.2, mul_le_mul_of_nonneg_left h1 hb.1.le]
  · split <;> norm_num

section Transfer

variable [Fintype A] {P : W → Path I A} {p₀ : Law A}

structure Window (p : Law W) (P : W → Path I A) (i : I) (r V : ℝ) where
  b : Boundary p (fun _ => ())
  prior : b.H → Law A
  fixed : ∀ h g, (P (b.join h g)).before i = prior h
  pos : ∀ h, 0 < b.first.prob h → positive (prior h)
  capital : ∀ h, 0 < b.first.prob h → ∀ a, ∃ S,
    Capital b.last r ((prior h).prob a)
      (fun g => ((P (b.join h g)).after i).prob a) S V

def Window.within {i : I} (w : Window p P i r V)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hV : 0 ≤ V) (hv : 0 < log 2 - 2*V) :
    Within p P i (tail r V (log 2 - 2*V)) (exp (4*V)) where
  b := w.b
  prior := w.prior
  fixed := w.fixed
  probability h hh a := by
    obtain ⟨S, hs⟩ := w.capital h hh a
    simpa only [Path.mark, decide_eq_true_eq, w.fixed] using
      hs.marked (w.pos h hh a) hr hr' hV hv
  moment h hh a := by
    obtain ⟨S, hs⟩ := w.capital h hh a
    exact hs.moment (w.pos h hh a) hr'

def Segment (p : Law W) (P : W → Path I A) (p₀ : Law A) (r V : ℝ) : Prop :=
  ∀ a, ∃ S, Capital p r (p₀.prob a) (fun x => (P x).final.prob a) S V

theorem Segment.forward (h : Segment p P p₀ r V) (hp : positive p₀) (hr : r ≤ 1/2) :
    avg p (fun w => second (P w).final p₀) ≤ exp (4*V) := by
  simp only [second, avg_sum]
  calc
    _ ≤ ∑ a, p₀.prob a * exp (4*V) := by
      refine sum_le_sum fun a _ => ?_
      obtain ⟨S, hs⟩ := h a
      exact hs.forward (hp a) hr
    _ = exp (4*V) := by rw [← sum_mul, Law.total, one_mul]

theorem Segment.reverse (h : Segment p P p₀ r V) (hp : positive p₀)
    (hr : r ≤ 1/2) (hV : 0 ≤ V) :
    avg p (fun w => second p₀ (P w).final) ≤ exp (4*V) := by
  simp only [second, avg_sum]
  calc
    _ ≤ ∑ a, p₀.prob a * exp (4*V) := by
      refine sum_le_sum fun a _ => ?_
      obtain ⟨S, hs⟩ := h a
      exact hs.reverse (hp a) hr hV
    _ = exp (4*V) := by rw [← sum_mul, Law.total, one_mul]

variable [LinearOrder I] {s : W → U}

structure Suffix (p : Law W) (s : W → U) (P : W → Path I A) (i : I) (r V : ℝ) where
  b : Boundary p s
  known : Known b P i
  walk : ∀ h, 0 < b.first.prob h → ∀ D : Finset A,
    Walk b.last r (fun g => onSet (P (b.join h g)).final D -
      onSet ((P (b.join h g)).after i) D) V

def Suffix.after {i : I} (w : Suffix p s P i r V) (hr : 0 < r)
    (hV : 0 ≤ V) {δ : ℝ} (hd : 0 < δ) :
    After p s P i δ (tail r V δ) where
  b := w.b
  known := w.known
  test h hh D := (w.walk h hh D).tail_bound hr hV hd

variable [Fintype I] [Fintype U] [Fintype Z] [Fintype T] [Fintype Y]
variable [DecidableEq Z] [DecidableEq T] [DecidableEq Y]
variable {run : W → Run I A T E} {mark : W → Option I} {z : A → Z} {read : E → A → Y}
variable {B : Budget I} {R Vw Vs Vf : ℝ}

def allowance (B : Budget I) (r R Vw Vs Vf : ℝ) :=
  2 * √((Fintype.card I : ℝ) * loss B (tail r Vw (log 2 - 2*Vw))
    (exp (4*Vw)) (exp (4*Vs)) (tail R Vf B.δ))

theorem transfer (ref : U → I → A → ℝ) (hp : positive p₀) (hη : 0 < B.η) (hd : 0 < B.δ)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hR : 0 < R)
    (hw : 0 ≤ Vw) (hm : 0 < log 2 - 2*Vw) (hs : 0 ≤ Vs) (hf : 0 ≤ Vf)
    (stops : ∀ x, 0 < p.prob x → ∀ k, mark x = some k →
      Stopped B p₀ (ref (s x)) z read k (run x))
    (window : ∀ j, Window p (fun x => (run x).path) j r Vw)
    (segment : Segment p (fun x => (run x).path) p₀ r Vs)
    (suffix : ∀ j, Suffix p s (fun x => (run x).path) j R Vf) :
    Selection B p₀ z read (observed p s) (raw p s mark run)
      (allowance B r R Vw Vs Vf) :=
  transferred ref hp hη stops (fun j => (window j).within hr hr' hw hm)
    (fun j => (suffix j).after hR hf hd) (segment.forward hp hr') (segment.reverse hp hr' hs)

end Transfer

end SampleCompression.TransferLaw
end
