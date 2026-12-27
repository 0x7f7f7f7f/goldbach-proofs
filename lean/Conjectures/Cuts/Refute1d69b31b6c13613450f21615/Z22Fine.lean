import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z21Predict
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z14Noise
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z15Multiplicity

section PartFine
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}

variable (R)
lemma finer (n : ℤ) (hn : n ≤ 30000) :
    b.w n * R.M * R.q ≤ R.m := by
  rw [R.step,R.bound,R.floor,b.prod,b.prod]
  exact b.le (by omega)
lemma fine {V : ℝ} (hV : V ≤ 10^80) :
    V*R.M*R.q ≤ R.m :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (R.rich.num hV)
    R.Mp.le) R.qp.le).trans (R.finer _ (by decide))
lemma small_to {V : ℝ} (hV : V ≤ 10^80) : V*R.q ≤ R.d := by
  rw [R.step,R.radius]
  exact b.mul_le (R.rich.num hV) le_rfl (b.nn _) (by decide)
lemma scale_to {V : ℝ} (hV : V ≤ 10^80) : V*R.d ≤ 1 := by
  rw [R.radius]
  exact (b.mul_le (R.rich.num hV) le_rfl (b.nn _) (k := 0) (by decide)).trans_eq b.w0
lemma step_to {V : ℝ} (hV : V ≤ 10^80) : V*R.q ≤ 1 := (R.small_to hV).trans R.d1
lemma q_half : R.q ≤ 1/2 := by linarith [R.step_to (by norm_num : (2:ℝ) ≤ 10^80)]

def near (c x : ℂ) := ‖x-c‖ ≤ 100*R.q

def alert (f : ℂ → ℂ) (c : ℂ) := Cluster f c (10*R.d)

variable {R}
lemma lost (ha : Approx f c R.q R.M u) (ht : R.alert f c) :
    u ∈ parcel (b.w (-116790)) (b.w (-77790)) (b.w (-38790)) := by
  have hu := R.scale_to (by norm_num : (20:ℝ) ≤ 10^80)
  obtain ⟨hx,hy,hz⟩ := ha.cluster_box ht (by linarith [R.qd,R.dp]) (by linarith)
  apply parcel_mem.mpr
  rw [R.radius,R.bound,mul_pow,b.pow] at hx
  rw [R.radius,R.bound,mul_pow,b.pow] at hy
  rw [R.radius,R.bound] at hz
  refine ⟨hx.trans ?_,hy.trans ?_,hz.trans ?_⟩
  all_goals
    rw [mul_mul_mul_comm,b.prod]
    exact b.mul_le (R.rich.num (by norm_num)) le_rfl (b.nn _) (by decide)
end Twist.Ruler
end
end PartFine

section PartQuadSize
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

variable {u : Trio}
lemma jetP_side (c z : ℂ) (u : Trio) :
    |u.2.2| * ‖z-c‖^2/2 ≤ ‖jetP u c z‖ + (|u.1|+|u.2.1| * ‖z-c‖) ∧
    ‖jetP u c z‖ ≤ (|u.1|+|u.2.1| * ‖z-c‖)+|u.2.2| * ‖z-c‖^2/2 := by
  let a : ℂ := u.1 + (u.2.1:ℂ)*(z-c)
  let v : ℂ := (u.2.2:ℂ)*(z-c)^2/2
  have ha : ‖a‖ ≤ |u.1|+|u.2.1| * ‖z-c‖ := by
    refine (norm_add_le ..).trans_eq ?_
    rw [norm_mul,norm_real,norm_real];rfl
  have hv : ‖v‖ = |u.2.2| * ‖z-c‖^2/2 := by
    unfold v;rw [norm_div,norm_mul,norm_pow,Complex.norm_ofNat,norm_real];rfl
  rw [← hv]
  change ‖v‖ ≤ ‖a+v‖ + _ ∧ ‖a+v‖ ≤ _
  constructor
  · have he := norm_sub_le (a+v) a
    rw [add_sub_cancel_left] at he
    exact he.trans (add_le_add_right ha _)
  exact (norm_add_le ..).trans (add_le_add_left ha _)
end Twist
end
end PartQuadSize

section PartEscape
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

lemma disc_escape (hr : 0 < r) (h : AnalyticOnNhd ℂ f (closedBall c r)) (hD : 0 < D)
    (hb : ∀ y, ‖y-c‖ = r → D ≤ ‖f y‖)
    {z : ℂ} (hz : ‖z-c‖ ≤ r) (hs : ‖f z‖ < D) :
    ∃ x, ‖x-c‖ ≤ r ∧ f x = 0 := by
  by_contra! hn
  have hi : AnalyticOnNhd ℂ (fun y => (f y)⁻¹) (closedBall c r) :=
    on_closed.mpr fun y hy => (on_closed.mp h y hy).inv (hn y hy)
  have he := disc_max hr hi (M := D⁻¹) (fun y hy => by
    rw [norm_inv];exact (inv_le_inv₀ (hD.trans_le (hb y hy)) hD).mpr (hb y hy)) hz
  rw [norm_inv] at he
  exact hs.not_ge ((inv_le_inv₀ (norm_pos_iff.mpr (hn z hz)) hD).mp he)

lemma either_near (c x : ℂ) (hq : 0 < q) :
    q ≤ ‖c+q-x‖ ∨ q ≤ ‖c-q-x‖ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (c-q) x (c+q)
  rw [pair_diff c q hq,norm_sub_rev x] at ht
  by_contra! he
  linarith [he.1,he.2]

structure Pinned (f : ℂ → ℂ) (c : ℂ) (q N : ℝ) : Prop where
  qp : 0 < q
  np : 0 < N
  an : AnalyticOnNhd ℂ f (closedBall c (100*q))
  large : ∀ z, ‖z-c‖ = 100*q → 2000*N*q^2 ≤ ‖f z‖
  small : ∀ z, ‖z-c‖ ≤ q → ‖f z‖ ≤ 4*N*q^2
end Twist
end
end PartEscape

section PartPinPair
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

variable {N : ℝ}
lemma Pinned.next (h : Pinned f c q N) (hx : ‖x-c‖ ≤ 100*q) (hf : f x = 0)
    (hz : ‖z-c‖ ≤ q) (hy : q ≤ ‖z-x‖) :
    ∃ y, ‖y-c‖ ≤ 100*q ∧ dslope f x y = 0 := by
  have hp := h.qp
  have hn := h.np
  refine disc_escape (by positivity) (h.an.dslope x)
    (show 0 < 10*N*q by positivity) (fun w hw => ?_) (hz.trans (by linarith)) ?_
  · have he := h.large w hw
    rw [← drop_zero hf w,norm_mul] at he
    have hs := mul_le_mul_of_nonneg_right (nearby hx hw.le) (norm_nonneg (dslope f x w))
    apply (mul_le_mul_iff_right₀ (show 0 < 200*q by positivity)).mp
    linarith
  have he := h.small z hz
  rw [← drop_zero hf z,norm_mul] at he
  have hs := mul_le_mul_of_nonneg_right hy (norm_nonneg (dslope f x z))
  apply (mul_lt_mul_iff_right₀ hp).mp
  linarith [mul_pos hn (pow_pos hp 2)]

lemma Pinned.pair (h : Pinned f c q N) :
    ∃ x y, Double f x y ∧ ‖x-c‖ ≤ 100*q ∧ ‖y-c‖ ≤ 100*q := by
  have hp := h.qp
  have hn := h.np
  have hc : ‖c-c‖ ≤ q := by simpa using hp.le
  obtain ⟨x,hx,hf⟩ := disc_escape (by positivity) h.an
    (show 0 < 2000*N*q^2 by positivity) h.large (hc.trans (by linarith))
      ((h.small c hc).trans_lt (by linarith [mul_pos hn (pow_pos hp 2)]))
  have hu : ∃ y, ‖y-c‖ ≤ 100*q ∧ dslope f x y = 0 := by
    rcases either_near c x hp with he|he
    · exact h.next hx hf (pair_plus _ _ hp).le he
    exact h.next hx hf (pair_minus _ _ hp).le he
  obtain ⟨y,hy,he⟩ := hu
  exact ⟨x,y,⟨hf,he⟩,hx,hy⟩
end Twist
end
end PartPinPair

section PartForce
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

variable {u : Trio}
lemma Approx.pin (h : Approx f c q M u) (hs : 100*q ≤ 1)
    (h₀ : 0 < |u.2.2|) (hc : 1300000000*M*q ≤ |u.2.2|)
    (ha : |u.1| ≤ q^2*|u.2.2|) (hb : |u.2.1| ≤ q*|u.2.2|) :
    Pinned f c q |u.2.2| := by
  have hp := h.fit.pos
  have he (z : ℂ) (hz : ‖z-c‖ ≤ 100*q) :
      ‖f z-jetP u c z‖ ≤ |u.2.2| * q^2 := by
    refine (h.err (by linarith : q ≤ 100*q) hs hz).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hc (sq_nonneg q))
  refine ⟨hp,h₀,h.dom.an.mono (closedBall_subset_closedBall hs),fun z hz => ?_,fun z hz => ?_⟩
  · have hu := (jetP_side c z u).1
    rw [hz] at hu
    have hh := norm_le_norm_sub_add (jetP u c z) (f z)
    rw [norm_sub_rev] at hh
    linarith [mul_le_mul_of_nonneg_right hb hp.le,he z hz.le,
      mul_pos h₀ (sq_pos_of_pos hp)]
  have hh := norm_le_norm_sub_add (f z) (jetP u c z)
  have ht := mul_le_mul hb hz (norm_nonneg _) (mul_nonneg hp.le h₀.le)
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) h₀.le
  linarith [he z (by linarith), (jetP_side c z u).2,mul_pos h₀ (sq_pos_of_pos hp)]
end Twist
end
end PartForce

section PartOccurrences
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

variable {a d e : Occ}
lemma HasOcc.an (h : HasOcc f a) : AnalyticAt ℂ f a.1 := by
  by_contra hn
  have he := analyticOrderAt_eq_zero.mpr (Or.inl hn)
  have hh := h.pos
  simp [analyticOrderNatAt,he] at hh

lemma HasOcc.dropped (ha : HasOcc f a) (hd : HasOcc f d) (hne : a ≠ d) :
    0 < analyticOrderNatAt (dslope f a.1) d.1 := by
  have ho := drop_order ha.zero hd.an hd.finite
  change a.2 < analyticOrderNatAt f a.1 at ha
  change d.2 < analyticOrderNatAt f d.1 at hd
  by_cases ht : a.1 = d.1
  · have hh : a.2 ≠ d.2 := fun h => hne (Prod.ext ht h)
    rw [ht] at ha
    rw [ite_eq_left ht] at ho
    omega
  rw [ite_eq_right ht] at ho
  omega
lemma HasOcc.double (ha : HasOcc f a) (hd : HasOcc f d) (hne : a ≠ d) :
    Double f a.1 d.1 :=
  ⟨ha.zero,apply_eq_zero_of_analyticOrderNatAt_ne_zero (ha.dropped hd hne).ne'⟩

lemma HasOcc.triple (ha : HasOcc f a) (hd : HasOcc f d) (he : HasOcc f e)
    (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) :
    ThirdRoot f a.1 d.1 e.1 := by
  have hp := ha.double hd had
  have ht := drop_order hp.right (he.an.dslope a.1) (order_finite (ha.dropped he hae))
  have hu := ha.dropped he hae
  have hv := hd.dropped he hde
  have hu' := drop_order ha.zero he.an he.finite
  have hv' := drop_order hd.zero he.an he.finite
  refine ⟨hp,apply_eq_zero_of_analyticOrderNatAt_ne_zero ?_⟩
  by_cases h₁ : d.1=e.1
  · rw [ite_eq_left h₁] at ht hv'
    by_cases h₂ : a.1=e.1
    · have ha' : a.2 ≠ e.2 := fun h => hae (Prod.ext h₂ h)
      have hd' : d.2 ≠ e.2 := fun h => hde (Prod.ext h₁ h)
      have hh : a.2 ≠ d.2 := fun h => had (Prod.ext (h₂.trans h₁.symm) h)
      rw [ite_eq_left h₂] at hu'
      unfold HasOcc at ha hd he
      rw [h₁] at hd
      rw [h₂] at ha
      omega
    rw [ite_eq_right h₂] at hu'
    omega
  rw [ite_eq_right h₁] at ht
  omega
end Twist
end
end PartOccurrences

section PartForecast
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}

lemma Active.force (h : Active R u) (ha : Approx f c R.q R.M u) (hc : R.m ≤ |u.2.2|) :
    ∃ x y, Double f x y ∧ R.near c x ∧ R.near c y :=
  (ha.pin (R.step_to (by norm_num)) (R.mp.trans_le hc)
    ((R.fine (by norm_num)).trans hc) h.A_le h.B_le).pair

lemma near_alert (h : R.near c x) : ‖x-c‖ ≤ 10*R.d :=
  le_trans h ((R.small_to (by norm_num : (100:ℝ) ≤ 10^80)).trans (by linarith [R.dp]))

lemma only_two (hn : ¬R.alert f c) {i k l : Occ} (hi : HasOcc f i) (hk : HasOcc f k)
    (hl : HasOcc f l) (hij : i ≠ k) (hx : ‖i.1-c‖ ≤ 10*R.d) (hy : ‖k.1-c‖ ≤ 10*R.d)
    (hz : ‖l.1-c‖ ≤ 10*R.d) : l = i ∨ l = k := by
  by_contra! he
  exact hn ⟨i.1,k.1,l.1,hi.triple hk hl hij (Ne.symm he.1) (Ne.symm he.2),hx,hy,hz⟩
end Twist.Ruler
end
end PartForecast

section PartSeen
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}

def Seen (R : Ruler b) (u : Trio) : Prop :=
  |u.1| ≤ R.q^2 * b.w 1 * max R.m |u.2.2| ∧
  |u.2.1| ≤ R.q * b.w 1 * max R.m |u.2.2| ∧ |u.2.2| ≤ R.M

lemma Active.seen (h : Active R u) : R.Seen u := by
  have hp := R.qp
  have hl := b.ge (by decide : (0:ℤ) ≤ 1)
  refine ⟨h.A_le.trans ?_,h.B_le.trans ?_,h.cap⟩
  · exact mul_le_mul (le_mul_of_one_le_right (sq_nonneg _) hl) (le_max_right ..)
      (abs_nonneg _) (by have := b.p 1;positivity)
  exact mul_le_mul (le_mul_of_one_le_right hp.le hl) (le_max_right ..)
    (abs_nonneg _) (mul_nonneg hp.le (b.nn _))

lemma combine_fee (R : Ruler b) (t : ℝ) (ht : 0 ≤ t)
    {A B : ℝ} (ha : A ≤ 10^79) (hb : B ≤ 10^79) :
    A*R.M*R.q+B*t ≤ b.w 1 * max R.m t := by
  apply (add_le_add (R.fine (le_trans ha (by norm_num)))
    (mul_le_mul_of_nonneg_left (le_max_right R.m t) (by norm_num : (0:ℝ)≤10^79) |>.trans'
      (mul_le_mul_of_nonneg_right hb ht))).trans
  have he : 1+10^79 ≤ b.w 1 := R.rich.num (by norm_num)
  have hu := mul_le_mul_of_nonneg_right he (ht.trans (le_max_right R.m t))
  rw [add_mul,one_mul] at hu
  exact (add_le_add_left (le_max_left ..) _).trans hu
end Twist.Ruler
end
end PartSeen

section PartMatchBox
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}

lemma near_small (h : R.near c x) : ‖x-c‖ ≤ 100*R.q := h
lemma sep_q (R : Ruler b) : 2*(100*R.q) ≤ 1 := by
  linarith [R.step_to (by norm_num : (200:ℝ) ≤ 10^80)]
lemma base_q (R : Ruler b) : R.q ≤ 100*R.q := by linarith [R.qp]

structure Known (R : Ruler b) (c x y : ℂ) (u : Trio) : Prop where
  X : R.near c x
  Y : R.near c y
  cap : |u.2.2| ≤ R.M
  shift : ‖(u.2.1:ℂ) + u.2.2*((x-c+(y-c))/2)‖ ≤ 20800*R.M*(100*R.q)^2
  value : ‖(u.1:ℂ) - u.2.2*((x-c)*(y-c))/2‖ ≤ 22100*R.M*(100*R.q)^3

lemma known (ha : Approx f c R.q R.M u) (p : Double f x y) (hx : R.near c x) (hy : R.near c y) :
    Known R c x y u :=
  ⟨hx,hy,(trio_parts u).2.2.trans ha.small,ha.double_B p R.base_q R.sep_q hx hy,
    ha.double_A p R.base_q R.sep_q hx hy⟩

lemma Known.seen (h : Known R c x y u) : R.Seen u := by
  have hx := near_small h.X
  have hy := near_small h.Y
  have hp := R.qp
  refine ⟨?_,?_,h.cap⟩
  · have ht := h.value
    have he := (norm_le_norm_sub_add ..).trans (add_le_add_left ht _)
    rw [norm_real,Real.norm_eq_abs,norm_div,norm_mul,norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs] at he
    have hu := mul_le_mul_of_nonneg_left
      (mul_le_mul hx hy (norm_nonneg _) (by positivity)) (abs_nonneg u.2.2)
    have hl := mul_le_mul_of_nonneg_left (R.combine_fee _ (abs_nonneg u.2.2)
      (show (22100000000:ℝ) ≤ 10^79 by norm_num) (show (5000:ℝ) ≤ 10^79 by norm_num))
      (sq_nonneg R.q)
    linarith
  have ht := h.shift
  rw [← sub_neg_eq_add] at ht
  have he := (norm_le_norm_sub_add ..).trans (add_le_add_left ht _)
  rw [norm_real,Real.norm_eq_abs,norm_neg,norm_mul,norm_div,Complex.norm_ofNat,norm_real,Real.norm_eq_abs] at he
  have hu := mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add hx hy)) (abs_nonneg u.2.2)
  have hl := mul_le_mul_of_nonneg_left (R.combine_fee _ (abs_nonneg u.2.2)
    (show (208000000:ℝ) ≤ 10^79 by norm_num) (show (100:ℝ) ≤ 10^79 by norm_num))
    hp.le
  linarith
end Twist.Ruler
end
end PartMatchBox

section PartMidpoint
noncomputable section
namespace Twist.Ruler
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}
variable {u : Trio} {b : Base} {R : Ruler b}

def mid (x y : ℂ) := (x.re+y.re)/2
def loc (w : ℝ) (x y : ℂ) := mid x y-w
variable {w : ℝ}

lemma mid_rev (x y : ℂ) : mid x y=mid y x := by unfold mid;ring
lemma mid_near (hx : R.near w x) (hy : R.near w y) : |loc w x y| ≤ 100*R.q := by
  have ha := (abs_re_le_norm _).trans (near_small hx)
  have hb := (abs_re_le_norm _).trans (near_small hy)
  rw [sub_re,ofReal_re] at ha hb
  unfold loc mid
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1,(abs_le.mp hb).1],
    by linarith [(abs_le.mp ha).2,(abs_le.mp hb).2]⟩

lemma mid_cast (p : Matched x y) (w : ℝ) :
    (x-w+(y-w))/2 = (loc w x y : ℂ) := by
  have he := p.vertical
  apply Complex.ext <;> simp [loc,mid,div_ofNat_re,div_ofNat_im,he] <;> ring
lemma product_cast (p : Matched x y) (w : ℝ) :
    (x-w)*(y-w) = ((loc w x y^2 - splitSq x y : ℝ):ℂ) := by
  have he := p.vertical
  apply Complex.ext
  · rw [ofReal_re];simp [loc,mid,splitSq,he];ring
  rw [ofReal_im]
  rcases p.edge with h|h <;> simp [he,h] <;> ring

lemma axis_left (h : Known R w x y u) (p : Matched x y) :
    |u.2.1 + u.2.2*loc w x y| ≤ 20800*R.M*(100*R.q)^2 := by
  have ht := h.shift
  rwa [mid_cast p,← ofReal_mul,← ofReal_add,norm_real,Real.norm_eq_abs] at ht
lemma shift_left (h : Known R w x y u) (p : Matched x y) :
    |u.1-u.2.2*(loc w x y^2-splitSq x y)/2| ≤ 22100*R.M*(100*R.q)^3 := by
  have ht := h.value
  rwa [product_cast p,← ofReal_mul,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
    ← ofReal_div,← ofReal_sub,norm_real,Real.norm_eq_abs] at ht
end Twist.Ruler
end
end PartMidpoint
