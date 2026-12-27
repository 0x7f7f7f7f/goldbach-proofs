import Mathlib
import Conjectures.Erdos.P89.Plane
import Conjectures.Erdos.P89.Rich

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- StripCut -/
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
def twist (i : Bool) (x : ℂ) := if i then conj x else x

set_option maxHeartbeats 2000000 in
@[simp] theorem twist_twice (i : Bool) (x : ℂ) : twist i (twist i x) = x := by
  cases i <;> simp [twist]

set_option maxHeartbeats 2000000 in
@[simp] theorem twist_neg (i : Bool) (x : ℂ) : twist (!i) x = conj (twist i x) := by
  cases i <;> simp [twist]

set_option maxHeartbeats 2000000 in
@[simp] theorem twist_norm (i : Bool) (x : ℂ) : ‖twist i x‖ = ‖x‖ := by
  cases i <;> simp [twist]

set_option maxHeartbeats 2000000 in
theorem twist_sub (i : Bool) (x y : ℂ) : twist i (x-y) = twist i x - twist i y := by
  cases i <;> simp [twist]

set_option maxHeartbeats 2000000 in
theorem twist_iso (i : Bool) : Isometry (twist i) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,← twist_sub,twist_norm,dist_eq_norm]

set_option maxHeartbeats 2000000 in
def reflect (i : Bool) (v : Segment) : Segment := (twist i v.1,twist i v.2)
set_option maxHeartbeats 2000000 in
def orient (i : Bool) (r : Comparison) : Comparison := (reflect i r.1,r.2)
set_option maxHeartbeats 2000000 in
def move (i : Bool) (r : Comparison) : Motion := ofPair (orient i r)
set_option maxHeartbeats 2000000 in
def send (i : Bool) (g : Motion) (x : ℂ) := g.act (twist i x)
set_option maxHeartbeats 2000000 in
def pool (i : Bool) (P : Finset ℂ) := P ∪ P.image (twist i)
set_option maxHeartbeats 2000000 in
def dom (i : Bool) (P : Finset ℂ) (g : Motion) := P.filter fun z => send i g z ∈ P
set_option maxHeartbeats 2000000 in
def freq (i : Bool) (P : Finset ℂ) (g : Motion) := (dom i P g).card
set_option maxHeartbeats 2000000 in
abbrev All (P : Finset ℂ) := comparisons P.offDiag lengthOf

set_option maxHeartbeats 2000000 in
@[simp] theorem send_dist (i : Bool) {g : Motion} (h : ‖g.u‖ = 1) (x y : ℂ) :
    dist (send i g x) (send i g y) = dist x y :=
  ((Motion.isometry h).comp (twist_iso i)).dist_eq .. 

set_option maxHeartbeats 2000000 in
theorem orient_inj (i : Bool) : Function.Injective (orient i) :=
  Function.LeftInverse.injective (g := orient i) (fun r => by simp [orient,reflect])

set_option maxHeartbeats 2000000 in
theorem orient_mem (i : Bool) (hr : r ∈ All P) : orient i r ∈ All (pool i P) := by
  obtain ⟨hs,ht,he⟩ := mem_comparisons.mp hr
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
  refine mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨mem_union_right _ (mem_image_of_mem _ hx),
    mem_union_right _ (mem_image_of_mem _ hy),(twist_iso i).injective.ne hne⟩,
    offDiag_mono (subset_union_left) ht,((twist_iso i).dist_eq ..).trans he⟩

set_option maxHeartbeats 2000000 in
theorem unit_move (i : Bool) (hr : r ∈ All P) : ‖(move i r).u‖ = 1 :=
  Motion.unit (orient_mem i hr)

set_option maxHeartbeats 2000000 in
theorem send_fst (i : Bool) (r : Comparison) : send i (move i r) r.1.1 = r.2.1 :=
  Motion.first (orient i r)

set_option maxHeartbeats 2000000 in
theorem send_snd (i : Bool) (hr : r ∈ All P) : send i (move i r) r.1.2 = r.2.2 :=
  Motion.second (vec_ne_zero (mem_comparisons.mp (orient_mem i hr)).1)

set_option maxHeartbeats 2000000 in
theorem fst_mem (i : Bool) (hr : r ∈ All P) : r.1.1 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).1,by
    rw [send_fst]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1⟩

set_option maxHeartbeats 2000000 in
theorem snd_mem (i : Bool) (hr : r ∈ All P) : r.1.2 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).2.1,by
    rw [send_snd i hr]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).2.1⟩

set_option maxHeartbeats 2000000 in
theorem freq_two (i : Bool) (hr : r ∈ All P) : 2 ≤ freq i P (move i r) :=
  one_lt_card.mpr ⟨_,fst_mem i hr,_,snd_mem i hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩

set_option maxHeartbeats 2000000 in
theorem freq_le (i : Bool) (P : Finset ℂ) (g : Motion) :
    freq i P g ≤ k (pool i P) g := by
  apply card_le_card_of_injOn (twist i) _ (twist_iso i).injective.injOn
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_domain.mpr ⟨mem_union_right _ (mem_image_of_mem _ a),mem_union_left _ b⟩

set_option maxHeartbeats 2000000 in
theorem pool_size (i : Bool) (P : Finset ℂ) : (pool i P).card ≤ 2*P.card :=
  (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
def alpha (t : ℝ) : ℂ := 1 + t * Complex.I
set_option maxHeartbeats 2000000 in
@[simp] theorem alpha_re (t : ℝ) : (alpha t).re = 1 := by simp [alpha]
set_option maxHeartbeats 2000000 in
@[simp] theorem alpha_im (t : ℝ) : (alpha t).im = t := by simp [alpha]
set_option maxHeartbeats 2000000 in
def Here (s : ℂ) (g : Motion) : Prop :=
  ∃ t : ℝ, |t| ≤ 1 ∧ alpha t * g.u = s * conj (alpha t)

set_option maxHeartbeats 2000000 in
theorem here_of_pos {u : ℂ} (hu : ‖u‖ = 1) (h : 0 ≤ u.re) :
    ∃ t : ℝ, |t| ≤ 1 ∧ alpha t * u = conj (alpha t) := by
  have hp : 0 < 1+u.re := by linarith
  have he : u.re*u.re + u.im*u.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu,one_pow]
  refine ⟨-u.im/(1+u.re),?_,?_⟩
  · rw [abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith [Complex.abs_im_le_norm u]
  · apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,alpha_re,alpha_im,Complex.conj_re,Complex.conj_im] <;> field_simp <;> nlinarith only [he]

set_option maxHeartbeats 2000000 in
theorem charts (g : Motion) (hu : ‖g.u‖ = 1) : Here 1 g ∨ Here (-1) g := by
  rcases le_total 0 g.u.re with h|h
  · left
    simpa [Here] using here_of_pos hu h
  · obtain ⟨t,ht,he⟩ := here_of_pos (u := -g.u) (by simpa using hu) (by simpa)
    exact .inr ⟨t,ht,by linear_combination -he⟩

set_option maxHeartbeats 2000000 in
def par (s : ℂ) (g : Motion) : ℝ := if h : Here s g then h.choose else 0

set_option maxHeartbeats 2000000 in
theorem par_spec (h : Here s g) :
    |par s g| ≤ 1 ∧ alpha (par s g) * g.u = s * conj (alpha (par s g)) := by
  rw [par,dif_pos h]
  exact h.choose_spec

set_option maxHeartbeats 2000000 in
def pack (t : ℝ) (x : ℂ) : V := ![t,x.re,x.im]
set_option maxHeartbeats 2000000 in
def read (p : V) : ℂ := ⟨p 1,p 2⟩
set_option maxHeartbeats 2000000 in
def loc (s : ℂ) (g : Motion) := pack (par s g) (alpha (par s g)*g.v)
set_option maxHeartbeats 2000000 in
@[simp] theorem read_pack (t : ℝ) (x : ℂ) : read (pack t x) = x := rfl
set_option maxHeartbeats 2000000 in
@[simp] theorem head_pack (t : ℝ) (x : ℂ) : pack t x 0 = t := rfl

set_option maxHeartbeats 2000000 in
theorem unpack (p : V) : pack (p 0) (read p) = p := by
  ext j
  fin_cases j <;> rfl

set_option maxHeartbeats 2000000 in
theorem alpha_one (t : ℝ) : 1 ≤ ‖alpha t‖ :=
  le_trans (by simp [alpha]) (Complex.abs_re_le_norm (alpha t))

set_option maxHeartbeats 2000000 in
theorem alpha_ne (t : ℝ) : alpha t ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_one.trans_le (alpha_one _)).ne'

set_option maxHeartbeats 2000000 in
theorem loc_inj (hg : Here s g) (hh : Here s h) (he : loc s g = loc s h) : g = h := by
  have et : par s g = par s h := congrFun he 0
  have ev := congrArg read he
  rw [loc,loc,read_pack,read_pack,et] at ev
  have eu := (par_spec hg).2
  rw [et,← (par_spec hh).2] at eu
  have hu := mul_left_cancel₀ (alpha_ne _) eu
  have hv := mul_left_cancel₀ (alpha_ne _) ev
  cases g; cases h; congr

set_option maxHeartbeats 2000000 in
theorem alpha_send (hg : Here s g) (x : ℂ) :
    alpha (par s g)*g.act x = alpha (par s g)*g.v + s*conj (alpha (par s g))*x := by
  rw [act,mul_add,← mul_assoc,(par_spec hg).2,add_comm]

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
theorem loc_le (hg : Here s g) (hv : ‖g.v‖ ≤ 2) : ‖loc s g‖ ≤ 10 := by
  have ht := (par_spec hg).1
  have hc : ‖alpha (par s g)‖ ≤ 2 := by
    linarith [show ‖alpha (par s g)‖ ≤ 1 + |par s g| by
      simpa using Complex.norm_le_abs_re_add_abs_im (alpha (par s g))]
  have hw : ‖alpha (par s g)*g.v‖ ≤ 4 := by
    rw [norm_mul]
    exact (mul_le_mul hc hv (norm_nonneg _) (by norm_num)).trans (by norm_num)
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact ht.trans (by norm_num)
  · exact (Complex.abs_re_le_norm _).trans (hw.trans (by norm_num))
  · exact (Complex.abs_im_le_norm _).trans (hw.trans (by norm_num))

set_option maxHeartbeats 2000000 in
theorem shift_le (i : Bool) (hr : r ∈ All P)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1) : ‖(move i r).v‖ ≤ 2 := by
  change ‖r.2.1 - (move i r).u * twist i r.1.1‖ ≤ 2
  apply (norm_sub_le ..).trans
  rw [norm_mul,unit_move i hr,one_mul,twist_norm]
  linarith [hp _ (mem_offDiag.mp (mem_comparisons.mp hr).1).1,
    hp _ (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1]

set_option maxHeartbeats 2000000 in
theorem norm_read (z : V) : ‖read z‖ ≤ 2*‖z‖ := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  exact add_le_add (norm_le_pi_norm z 1) (norm_le_pi_norm z 2)

set_option maxHeartbeats 2000000 in
theorem near {a : ℝ} (hg : Here s g) (hh : Here s h)
    (hs : ‖s‖ = 1) (hu : ‖h.u‖ = 1) (hv : ‖h.v‖ ≤ 2)
    (he : ‖loc s g - loc s h‖ ≤ a) (hx : ‖x‖ ≤ 1) :
    ‖g.act x - h.act x‖ ≤ 6*a := by
  have ht : ‖alpha (par s g) - alpha (par s h)‖ ≤ a := by
    rw [alpha,alpha,add_sub_add_left_eq_sub,← sub_mul,norm_mul,Complex.norm_I,mul_one,
      ← Complex.ofReal_sub,Complex.norm_real]
    exact (norm_le_pi_norm (loc s g - loc s h) 0).trans he
  have hr : ‖alpha (par s g)*g.v - alpha (par s h)*h.v‖ ≤ 2*a := by
    have hw := (norm_read _).trans (mul_le_mul_of_nonneg_left he (by norm_num))
    exact hw
  have hy : ‖h.act x‖ ≤ 3 := by
    apply (norm_add_le ..).trans
    rw [norm_mul,hu,one_mul]
    linarith
  have ha := (norm_nonneg _).trans he
  apply (le_mul_of_one_le_left (norm_nonneg _) (alpha_one (par s g))).trans
  rw [← norm_mul,show alpha (par s g) * (g.act x - h.act x) =
      (alpha (par s g)*g.v - alpha (par s h)*h.v) +
      s * conj (alpha (par s g)-alpha (par s h)) * x -
      (alpha (par s g)-alpha (par s h))*h.act x by
    rw [map_sub]
    linear_combination alpha_send hg x - alpha_send hh x]
  apply (norm_sub_le ..).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  simp only [norm_mul,hs,Complex.norm_conj,one_mul]
  nlinarith [norm_nonneg (alpha (par s g) - alpha (par s h))]

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
def ray (i : Bool) (s : ℂ) (p : Segment) : Ray where
  b := pack 0 (p.2 - s*twist i p.1)
  v := pack 1 (Complex.I * (p.2 + s*twist i p.1))
  zero := rfl
  one := rfl

set_option maxHeartbeats 2000000 in
theorem ray_inj (i : Bool) (hs : ‖s‖ = 1) : Function.Injective (ray i s) := by
  intro p q he
  have h₁ : p.2 - s*twist i p.1 = q.2 - s*twist i q.1 :=
    congrArg (fun r : Ray => read r.b) he
  have h₂ := mul_left_cancel₀ Complex.I_ne_zero
    (show Complex.I * (p.2 + s*twist i p.1) = Complex.I * (q.2 + s*twist i q.1) from
      congrArg (fun r : Ray => read r.v) he)
  refine Prod.ext ((twist_iso i).injective (mul_left_cancel₀
    (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)) ?_)) ?_
  · linear_combination h₂ / 2 - h₁ / 2
  · linear_combination h₂ / 2 + h₁ / 2

set_option maxHeartbeats 2000000 in
theorem ray_at (i : Bool) (s : ℂ) (p : Segment) (t : ℝ) :
    read ((ray i s p).atT t) = alpha t * p.2 - s * conj (alpha t) * twist i p.1 := by
  have eq : read ((ray i s p).atT t) = p.2 - s*twist i p.1 +
      t*(Complex.I*(p.2 + s*twist i p.1)) := by
    apply Complex.ext <;>
      simp [Wall.Ray.atT,ray,read,pack,Complex.mul_re,Complex.mul_im]
  rw [eq]
  simp only [alpha,map_add,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

set_option maxHeartbeats 2000000 in
theorem ray_on {p : Segment} (hg : Here s g) :
    (ray i s p).On (loc s g) ↔ send i g p.1 = p.2 := by
  have h :
      read ((ray i s p).atT (loc s g 0)) = read (loc s g) ↔ send i g p.1 = p.2 := by
    rw [ray_at,loc,head_pack,read_pack,send]
    constructor
    · intro he
      apply mul_left_cancel₀ (alpha_ne (par s g))
      rw [alpha_send hg]
      linear_combination -he
    · intro he
      rw [← he,alpha_send hg]
      ring
  refine ⟨fun e => h.mp (congrArg read e),fun he => ?_⟩
  unfold Ray.On
  conv_lhs => rw [← unpack ((ray i s p).atT (loc s g 0)),Ray.height,h.mpr he]
  exact unpack _

set_option maxHeartbeats 2000000 in
def src (r : Comparison) := (r.1.1,r.2.1)
set_option maxHeartbeats 2000000 in
def dst (r : Comparison) := (r.1.2,r.2.2)

set_option maxHeartbeats 2000000 in
def flags (i : Bool) (s : ℂ) : Flags Comparison Motion where
  a r := ray i s (src r)
  b r := ray i s (dst r)
  x r := loc s (move i r)
  key r := move (!i) r

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
def chord (l m : Ray) : ℂ := read m.v - read l.v

set_option maxHeartbeats 2000000 in
theorem read_linear (u v : V) (a b : ℝ) :
    read (a • u + b • v) = a*read u + b*read v := by
  apply Complex.ext <;> simp [read,Complex.mul_re,Complex.mul_im]

set_option maxHeartbeats 2000000 in
theorem span_iff (l m w : Ray) :
    Span l m w ↔ ∃ t : ℝ, chord l w = t*chord l m := by
  constructor
  · rintro ⟨a,b,e⟩
    have he := congrFun e 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,l.one,m.one,w.one,mul_one] at he
    have hr : (a:ℂ)+b = 1 := by exact_mod_cast he
    refine ⟨b,?_⟩
    rw [chord,chord,← e,read_linear]
    linear_combination read l.v * hr
  · rintro ⟨t,h⟩
    refine ⟨1-t,t,?_⟩
    have he : (1-t) • l.v + t • m.v = w.v := by
      let A := (1-t) • l.v + t • m.v
      have h₀ : A 0 = w.v 0 := by simp [A,l.one,m.one,w.one]
      have h₁ : read A = read w.v := by
        dsimp only [A]
        rw [read_linear,Complex.ofReal_sub,Complex.ofReal_one]
        unfold chord at h
        linear_combination -h
      exact (unpack A).symm.trans (by rw [h₀,h₁,unpack])
    exact he

set_option maxHeartbeats 2000000 in
theorem chord_ne {l m : Ray} {p : V} (hl : l.On p) (hm : m.On p)
    (h : l ≠ m) : chord l m ≠ 0 := by
  intro e
  have he := (sub_eq_zero.mp e).symm
  apply h
  apply Ray.eq_of_v hl hm
  exact (unpack l.v).symm.trans (by rw [l.one,← m.one,he,unpack])

set_option maxHeartbeats 2000000 in
theorem real_ratio {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a = c * conj a) (hd : b = d * conj b) :
    c = d ↔ ∃ t : ℝ, b = t*a := by
  constructor
  · rintro rfl
    have hx : conj (b/a) = b/a := by
      rw [map_div₀,div_eq_div_iff (show conj a ≠ 0 by simpa using ha) ha]
      linear_combination conj b * hc - conj a * hd
    obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hx
    exact ⟨t,(div_eq_iff ha).mp ht⟩
  · rintro ⟨t,ht⟩
    apply mul_right_cancel₀ (show conj b ≠ 0 by simpa using hb)
    rw [← hd,ht,map_mul,Complex.conj_ofReal]
    linear_combination -(t:ℂ) * hc

set_option maxHeartbeats 2000000 in
theorem unit_eq (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]

set_option maxHeartbeats 2000000 in
theorem send_vec (i : Bool) (hr : r ∈ All P) :
    vec r.2 = (move i r).u * twist i (vec r.1) := by
  simp only [vec,twist_sub,mul_sub]
  have h := send_snd i hr
  have h' := send_fst i r
  unfold send Motion.act at h h'
  linear_combination h' - h

set_option maxHeartbeats 2000000 in
theorem paired (i : Bool) (hs : ‖s‖ = 1) (hr : r ∈ All P) :
    chord ((flags i s).a r) ((flags i s).b r) =
      -(s*(move (!i) r).u) * conj (chord ((flags i s).a r) ((flags i s).b r)) := by
  let v := twist i (vec r.1)
  let w := (move (!i) r).u
  have h : vec r.2 = w * conj v := by
    rw [send_vec (!i) hr,twist_neg]
  have he : chord ((flags i s).a r) ((flags i s).b r) =
      Complex.I * (w * conj v + s*v) := by
    rw [← h]
    change Complex.I * (r.2.2+s*twist i r.1.2)-Complex.I*(r.2.1+s*twist i r.1.1) = _
    dsimp only [v,vec]
    rw [twist_sub]
    ring
  rw [he,map_mul,Complex.conj_I,map_add,map_mul,map_mul,starRingEnd_self_apply]
  have hw : ‖w‖ = 1 := unit_move _ hr
  change Complex.I*(w*conj v+s*v) = -(s*w)*(-Complex.I*(conj w*v+conj s*conj v))
  linear_combination -Complex.I*w*conj v * unit_eq hs - Complex.I*s*v * unit_eq hw

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
def HereSet (i : Bool) (s : ℂ) (A : Finset Comparison) :=
  ∀ r ∈ A, Here s (move i r)

set_option maxHeartbeats 2000000 in
theorem flags_left (h : Here s (move i r)) :
    ((flags i s).a r).On ((flags i s).x r) :=
  (ray_on h).mpr (send_fst i r)

set_option maxHeartbeats 2000000 in
theorem flags_right (hr : r ∈ All P) (h : Here s (move i r)) :
    ((flags i s).b r).On ((flags i s).x r) :=
  (ray_on h).mpr (send_snd i hr)

set_option maxHeartbeats 2000000 in
theorem flags_ne (i : Bool) (hs : ‖s‖ = 1) (hr : r ∈ All P) :
    (flags i s).a r ≠ (flags i s).b r := fun e =>
  (mem_offDiag.mp (mem_comparisons.mp hr).1).2.2
    (congrArg Prod.fst (ray_inj i hs e))

set_option maxHeartbeats 2000000 in
theorem flags_plane (hs : ‖s‖ = 1) (hr : r ∈ All P) (hz : z ∈ All P)
    (hu : Here s (move i r)) (hv : Here s (move i z))
    (he : (flags i s).a r = (flags i s).a z) :
    (flags i s).key r = (flags i s).key z ↔
      Span ((flags i s).a r) ((flags i s).b r) ((flags i s).b z) := by
  have h₁ := chord_ne (flags_left hu) (flags_right hr hu) (flags_ne _ hs hr)
  have h₂ := chord_ne (flags_left hv) (flags_right hz hv) (flags_ne _ hs hz)
  rw [span_iff]
  have h := real_ratio h₁ h₂ (paired i hs hr) (paired i hs hz)
  conv_rhs => arg 1; ext; lhs; rw [he]
  rw [← h,neg_inj,mul_right_inj' (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero))]
  change move (!i) r = move (!i) z ↔ _
  constructor
  · exact fun e => congrArg Motion.u e
  intro e
  have hx := ray_inj i hs he
  have ha : r.1.1 = z.1.1 := (Prod.mk.inj hx).1
  have hb : r.2.1 = z.2.1 := (Prod.mk.inj hx).2
  have hm := send_fst (!i) r
  unfold send act at hm
  rw [e,ha,hb,← send_fst (!i) z] at hm
  have f := add_left_cancel hm
  exact (show ∀ g h : Motion, g.u = h.u → g.v = h.v → g = h by
    rintro ⟨a,b⟩ ⟨c,d⟩ h₁ h₂; exact Motion.mk.injEq .. |>.mpr ⟨h₁,h₂⟩) _ _ e f

set_option maxHeartbeats 2000000 in
def Joined (p : Segment) (x : ℂ) : Prop := ∃ t : ℝ, x - p.1 = t*vec p

set_option maxHeartbeats 2000000 in
def LineCap (P : Finset ℂ) (B : ℕ) (p : Segment) : Prop :=
  (P.filter (Joined p)).card ≤ B

set_option maxHeartbeats 2000000 in
theorem simultaneous (hr : r ∈ All P) {x : ℂ}
    (he : send i (move i r) x = send (!i) (move (!i) r) x) :
    Joined r.1 x := by
  let a := twist i (vec r.1)
  let b := twist i (x - r.1.1)
  let u := (move i r).u
  let v := (move (!i) r).u
  have h₁ : u*a = v*conj a := by
    rw [show u*a = vec r.2 from (send_vec i hr).symm,send_vec (!i) hr,twist_neg]
  have h₂ : u*b = v*conj b := by
    have h := (send_fst i r).trans (send_fst (!i) r).symm
    simp only [send,act,twist_neg] at he h
    dsimp only [b,u,v]
    rw [twist_sub,map_sub]
    linear_combination he - h
  have hu : u ≠ 0 := norm_ne_zero_iff.mp ((unit_move i hr).trans_ne one_ne_zero)
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (by
    dsimp only [a]; rw [twist_norm]
    exact norm_ne_zero_iff.mpr (vec_ne_zero (mem_comparisons.mp hr).1))
  have hc : conj (b/a) = b/a := by
    rw [map_div₀,div_eq_div_iff (show conj a ≠ 0 by simpa using ha) ha]
    apply mul_left_cancel₀ hu
    linear_combination conj b*h₁ - conj a*h₂
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hc
  refine ⟨t,(twist_iso i).injective ?_⟩
  rw [show twist i (x-r.1.1) = t*twist i (vec r.1) from (div_eq_iff ha).mp ht]
  cases i <;> simp [twist]

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
theorem move_ext (i : Bool) (hr : r ∈ All P) (hz : z ∈ All P)
    (hm : move i r = move i z) (hx : r.1.1 = z.1.1) (hy : r.1.2 = z.1.2) : r = z := by
  exact Prod.ext (Prod.ext hx hy) (Prod.ext
    (by rw [← send_fst i r,← send_fst i z,hm,hx])
    (by rw [← send_snd i hr,← send_snd i hz,hm,hy]))

set_option maxHeartbeats 2000000 in
theorem move_tag (hs : ‖s‖ = 1) (hr : Here s (move i r)) (hz : Here s (move i z))
    (he : (flags i s).first r = (flags i s).first z) :
    move i r = move i z ∧ r.1.1 = z.1.1 :=
  ⟨loc_inj hr hz (Prod.mk.inj he).1,(Prod.mk.inj (ray_inj i hs (Prod.mk.inj he).2)).1⟩

set_option maxHeartbeats 2000000 in
theorem flags_cap (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hl : ∀ r ∈ A, LineCap P B r.1) : AtMost A (flags i s).flag B := by
  intro T ht e
  rcases T.eq_empty_or_nonempty with h|⟨r,hr⟩
  · simp [h]
  have hm (z) (hz : z ∈ T) : move i z = move i r ∧ z.1.1 = r.1.1 := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (e z hz r hr)
    exact move_tag hs (hu _ (ht hz)) (hu _ (ht hr)) (Prod.ext h₁ (Prod.mk.inj h₂).2)
  apply le_trans _ (hl _ (ht hr))
  apply card_le_card_of_injOn (fun z => z.1.2)
  · intro z hz
    have hj := ha (ht hz)
    have eq : move (!i) z = move (!i) r := (Prod.mk.inj (Prod.mk.inj (e z hz r hr)).2).1
    refine mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hj).1).2.1,
      simultaneous (i := i) (ha (ht hr)) ?_⟩
    rw [← (hm z hz).1,← eq,send_snd i hj,send_snd (!i) hj]
  · exact fun z hz w hw h => move_ext i (ha (ht hz)) (ha (ht hw))
      ((hm z hz).1.trans (hm w hw).1.symm) ((hm z hz).2.trans (hm w hw).2.symm) h

set_option maxHeartbeats 2000000 in
def rays (i : Bool) (s : ℂ) (P : Finset ℂ) := (P ×ˢ P).image (ray i s)

set_option maxHeartbeats 2000000 in
theorem rays_le (i : Bool) (s : ℂ) (P : Finset ℂ) : (rays i s P).card ≤ P.card^2 :=
  card_image_le.trans (by rw [card_product,sq])

set_option maxHeartbeats 2000000 in
theorem flags_valid (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hl : ∀ r ∈ A, LineCap P B r.1) : (flags i s).Valid A (rays i s P) B where
  left r hr := mem_image_of_mem (ray i s) (mem_product.mpr
    ⟨(mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).1,
      (mem_offDiag.mp (mem_comparisons.mp (ha hr)).2.1).1⟩)
  right r hr := mem_image_of_mem (ray i s) (mem_product.mpr
    ⟨(mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).2.1,
      (mem_offDiag.mp (mem_comparisons.mp (ha hr)).2.1).2.1⟩)
  hit r hr := flags_left (hu _ hr)
  hit' r hr := flags_right (ha hr) (hu _ hr)
  ne r hr := flags_ne i hs (ha hr)
  inj r _ z _ h₁ h₂ := by
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (ray_inj i hs h₁)
    obtain ⟨e₃,e₄⟩ := Prod.mk.inj (ray_inj i hs h₂)
    exact Prod.ext (Prod.ext e₁ e₃) (Prod.ext e₂ e₄)
  plane r hr z hz := flags_plane hs (ha hr) (ha hz) (hu _ hr) (hu _ hz)
  cap := flags_cap ha hs hu hl

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
def End (t : Bool) (r : Comparison) : ℂ := if t then r.1.2 else r.1.1

set_option maxHeartbeats 2000000 in
def tag (i t : Bool) (r : Comparison) := (move i r,End t r)

set_option maxHeartbeats 2000000 in
theorem tag_cost (i t : Bool) (ha : A ⊆ All P) (hk : ∀ r ∈ A, freq i P (move i r) ≤ k') :
    AtMost A (tag i t) k' := by
  apply AtMost.mk
  intro r hr
  apply le_trans _ (hk r hr)
  apply card_le_card_of_injOn (End (!t))
  · intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    rw [← (Prod.mk.inj he).1]
    cases t
    · exact snd_mem _ (ha hz')
    · exact fst_mem _ (ha hz')
  · intro z hz w hw he
    obtain ⟨hu,hv⟩ := Prod.mk.inj ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    apply move_ext i (ha (mem_filter.mp hz).1) (ha (mem_filter.mp hw).1) hu
    · cases t; exact hv; exact he
    · cases t; exact he; exact hv

set_option maxHeartbeats 2000000 in
theorem tag_first (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (r : Comparison) (hr : r ∈ A) (z : Comparison) (hz : z ∈ A)
    (he : (flags i s).first r = (flags i s).first z) : tag i false r = tag i false z :=
  let e := move_tag hs (hu r hr) (hu z hz) he
  Prod.ext e.1 e.2

set_option maxHeartbeats 2000000 in
theorem tag_second (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (r : Comparison) (hr : r ∈ A) (z : Comparison) (hz : z ∈ A)
    (he : (flags i s).second r = (flags i s).second z) : tag i true r = tag i true z :=
  Prod.ext (loc_inj (hu r hr) (hu z hz) (Prod.mk.inj he).1)
    (Prod.mk.inj (ray_inj i hs (Prod.mk.inj he).2)).1

set_option maxHeartbeats 2000000 in
theorem tag_rent (i : Bool) (hs : ‖s‖ = 1) (r z : Comparison)
    (he : (flags (!i) s).rent r = (flags (!i) s).rent z) : tag i false r = tag i false z := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext (by simpa only [flags,Bool.not_not,tag] using h₁)
    (Prod.mk.inj (ray_inj (!i) hs h₂)).1

set_option maxHeartbeats 2000000 in
theorem cost_image {γ : Type*} [DecidableEq γ] {f : Comparison → γ} (i : Bool)
    (h : ∀ r ∈ A, ∀ z ∈ A, tag i false r = tag i false z → f r = f z) :
    (A.image f).card ≤ (A.image (tag i false)).card := by
  classical
  rw [← card_attach]
  choose r hr using (fun x : A.image f => mem_image.mp x.2)
  apply card_le_card_of_injOn (fun x => tag i false (r x))
  · exact fun x _ => mem_image_of_mem _ (hr x).1
  · intro x _ y _ he
    exact Subtype.ext ((hr x).2.symm.trans ((h _ (hr x).1 _ (hr y).1 he).trans (hr y).2))

set_option maxHeartbeats 2000000 in
theorem both_cost (i : Bool) (s t : ℂ) (A : Finset Comparison) :
    (A.image (flags i s).first).card ≤ (A.image (tag i false)).card ∧
    (A.image (flags (!i) t).rent).card ≤ (A.image (tag i false)).card := by
  have h (r z : Comparison) (he : tag i false r = tag i false z) :
      move i r = move i z ∧ src r = src z := by
    have hx : r.1.1 = z.1.1 := (Prod.mk.inj he).2
    have hm := (Prod.mk.inj he).1
    exact ⟨hm,Prod.ext hx (by change r.2.1 = z.2.1; rw [← send_fst i r,← send_fst i z,hm,hx])⟩
  constructor <;> apply cost_image <;> intro r _ z _ he <;>
    obtain ⟨hm,hx⟩ := h _ _ he <;>
    simp only [Flags.first,Flags.rent,flags,Bool.not_not,hm,hx]

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
def strip (i : Bool) (P : Finset ℂ) (r : Comparison) (d : ℕ) : Finset ℂ :=
  (dom (!i) P (move (!i) r)).filter fun y =>
    ‖send i (move i r) y - send (!i) (move (!i) r) y‖ ≤ 6/(d:ℝ)

set_option maxHeartbeats 2000000 in
def Within (i : Bool) (s : ℂ) (E : Finset Comparison) (d : ℕ) : Prop :=
  ∀ r ∈ E, ∀ z ∈ E, ‖loc s (move i r) - loc s (move i z)‖ ≤ 1/(d:ℝ)

set_option maxHeartbeats 2000000 in
theorem turn_rays (ha : A ⊆ All P) {t : ℂ} {l : Ray}
    (hf : l ∈ (flags (!i) t).lines A) :
    ∃ z ∈ A, ∃ y ∈ P, send i (move i z) y ∈ P ∧
      l = ray (!i) t (y,send i (move i z) y) := by
  rcases mem_union.mp hf with h|h
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp (fst_mem i (ha hz))
    exact ⟨z,hz,_,hy,hy',by rw [send_fst]; rfl⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp (snd_mem i (ha hz))
    exact ⟨z,hz,_,hy,hy',by rw [send_snd i (ha hz)]; rfl⟩

set_option maxHeartbeats 2000000 in
theorem strip_bound (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (ha : A ⊆ All P) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hw : Within i s A d) {t : ℂ} (hv : HereSet (!i) t A) (hr : r ∈ A) :
    (Flags.family ((flags (!i) t).lines A) ((flags (!i) t).x r)).card ≤
      (strip i P r d).card := by
  let h := move (!i) r
  let f (x : ℂ) := ray (!i) t (x,send (!i) h x)
  apply le_trans _ (card_image_le (s := strip i P r d) (f := f))
  apply card_le_card
  intro l hl
  obtain ⟨hl,ho⟩ := mem_filter.mp hl
  obtain ⟨z,hz,y,hy,he,rfl⟩ := turn_rays ha hl
  have hit : send (!i) h y = send i (move i z) y := (ray_on (hv _ hr)).mp ho
  apply mem_image.mpr
  refine ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hit.symm ▸ he⟩,?_⟩,by dsimp [f]; rw [hit]⟩
  change ‖send i (move i r) y - send (!i) h y‖ ≤ _
  rw [hit]
  apply (near (hu _ hr) (hu _ hz) hs (unit_move _ (ha hz)) (shift_le _ (ha hz) hp)
    (hw _ hr _ hz) (show ‖twist i y‖ ≤ 1 by rw [twist_norm]; exact hp y hy)).trans
  exact le_of_eq (by ring)

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

structure CutSet (A : Finset Comparison) (P : Finset ℂ) (i : Bool) (d k' B U : ℕ) :
    Prop where
  sub : A ⊆ All P
  cap : ∀ r ∈ A, LineCap P B r.1
  low : ∀ r ∈ A, freq i P (move i r) ≤ k'
  nearby : ∀ r ∈ A, (strip i P r d).card ≤ U

set_option maxHeartbeats 2000000 in
theorem CutSet.mono (h : CutSet A P i d k' B U) (he : E ⊆ A) :
    CutSet E P i d k' B U := ⟨he.trans h.sub,fun r hr => h.cap r (he hr),
    fun r hr => h.low r (he hr),fun r hr => h.nearby r (he hr)⟩

set_option maxHeartbeats 2000000 in
theorem CutSet.patches (H : CutSet A P i d k' B U)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    {t : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hu : HereSet i s A) (hv : HereSet (!i) t A) :
    (flags i s).Opposed (flags (!i) t) A (rays i s P) B d k' U where
  front := flags_valid H.sub hs hu H.cap
  back := (flags_valid H.sub ht hv H.cap).restrict Subset.rfl
    (fun _ hr => mem_union_left _ (mem_image_of_mem _ hr))
    (fun _ hr => mem_union_right _ (mem_image_of_mem _ hr))
  turn := by
    let f := ray i s
    refine ⟨fun l => ray (!i) t (Function.invFun f l),?_⟩
    intro r _
    have he : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun (ray_inj i hs)
    exact ⟨congrArg (ray (!i) t) (he (src r)),congrArg (ray (!i) t) (he (dst r))⟩
  key := by
    intro r _ z _ e
    have e : move i r = move i z := by simpa only [flags,Bool.not_not] using e
    exact congrArg (loc s) e
  bounded := fun r hr => loc_le (hu r hr) (shift_le i (H.sub hr) hp)
  size := (tag_cost i false H.sub H.low).refine (tag_first hs hu) Subset.rfl
  size' := (tag_cost i true H.sub H.low).refine (tag_second hs hu) Subset.rfl
  size'' := (tag_cost i false H.sub H.low).refine
    (fun r _ z _ => tag_rent i ht r z) Subset.rfl
  strip := fun _ he hw _ hr =>
    (strip_bound hp (he.trans H.sub) hs (fun r h => hu r (he h)) hw
      (fun r h => hv r (he h)) hr).trans (H.nearby _ (he hr))

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
theorem first_budget :
    ∃ D : ℕ, ∀ (P : Finset ℂ) (A : Finset Comparison) (i : Bool), A ⊆ All P →
      (A.image (tag i false)).card ≤ D*P.card^3 := by
  obtain ⟨C,hC,hs⟩ := sparse_count
  refine ⟨⌈16*C⌉₊,?_⟩
  intro P A i ha
  rcases A.eq_empty_or_nonempty with e|⟨r,hr⟩
  · simp [e]
  let G := A.image (move i)
  let Y := pool i P
  have hG (g : Motion) (hg : g ∈ G) : ‖g.u‖ = 1 ∧ 2 ≤ mass Y g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ⟨unit_move i (ha hz),by
      have := (freq_two i (ha hz)).trans (freq_le i P (move i z))
      change (2:ℝ) ≤ (k (pool i P) (move i z):ℝ)
      exact_mod_cast this⟩
  have hp := (hG _ (mem_image_of_mem _ hr)).2.trans (mass_le ..)
  have hb := (hs.full_band (by linarith) (fun g hg => (hG g hg).1) le_rfl hp
    (fun g hg => ⟨(hG g hg).2,mass_le ..⟩)).2
  have hc : (A.image (tag i false)).card ≤ ∑ g ∈ G, k Y g := by
    have ht : ∀ p ∈ A.image (tag i false), p.1 ∈ G := by
      intro p h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem (move i) hz
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) ht]
    apply sum_le_sum
    intro g _
    apply le_trans _ (freq_le i P g)
    apply card_le_card_of_injOn Prod.snd
    · intro p h
      obtain ⟨h,hg⟩ := mem_filter.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      rw [← hg]
      exact fst_mem i (ha hz)
    · intro p h q hq e
      exact Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp hq).2.symm) e
  apply hc.trans
  have he : (Y.card:ℝ) ≤ 2*P.card := by exact_mod_cast pool_size i P
  have hc' : (∑ g ∈ G, mass Y g) ≤ (⌈16*C⌉₊:ℝ)*(P.card:ℝ)^3 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
      (show 0 ≤ C by linarith)
    nlinarith only [hb,hm,mul_le_mul_of_nonneg_right (Nat.le_ceil (16*C))
      (show 0 ≤ (P.card:ℝ)^3 by positivity)]
  unfold mass at hc'
  exact_mod_cast hc'

end Erdos89.Spin

end

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}

set_option maxHeartbeats 2000000 in
theorem by_charts (i : Bool) (ha : A ⊆ All P)
    (h : ∀ E ⊆ A, ∀ s : ℂ, ‖s‖ = 1 → HereSet i s E → E.card ≤ B) :
    A.card ≤ 2*B := by
  let T (s : ℂ) := A.filter fun r => Here s (move i r)
  have hb (s : ℂ) (hs : ‖s‖ = 1) : (T s).card ≤ B :=
    h _ (filter_subset ..) s hs (fun _ hr => (mem_filter.mp hr).2)
  have he : A ⊆ T 1 ∪ T (-1) := by
    intro r hr
    simp only [mem_union,T,mem_filter,hr,true_and]
    exact charts _ (unit_move i (ha hr))
  exact (card_le_card he).trans ((card_union_le ..).trans
    ((Nat.add_le_add (hb _ (by simp)) (hb _ (by simp))).trans_eq (two_mul _).symm))

set_option maxHeartbeats 2000000 in
theorem strip_cut : ∃ C : ℕ, ∀ {P : Finset ℂ} {A : Finset Comparison}
    {i : Bool} {d k' B U n : ℕ}, P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) →
    0 < d → k'*d ≤ n → U ≤ k' → CutSet A P i d k' B U →
    A.card ≤ C*(B+1)*(Nat.log 2 U+1)*n^3 := by
  obtain ⟨C,hC,st⟩ := Flags.projected
  obtain ⟨D,hD⟩ := first_budget
  let K := 6000 + (50000000*C+400)*3000000 + 6*D
  refine ⟨4*K,?_⟩
  intro P A i d k' B U n hn hp hd hk hu H
  rw [show 4*K*(B+1)*(Nat.log 2 U+1)*n^3 =
    2*(2*(K*(B+1)*(Nat.log 2 U+1)*n^3)) by ring]
  apply by_charts i H.sub
  intro E hE s hs he
  apply by_charts (!i) (hE.trans H.sub)
  intro T hT t ht hv
  have hj := hT.trans hE
  have hf := (H.mono hj).patches hp hs ht (fun r hr => he r (hT hr)) hv
  have ha := (hD P T i (hj.trans H.sub)).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hn 3))
  have hb := both_cost i s t T
  refine hf.count st hd hk hu ((rays_le ..).trans (Nat.pow_le_pow_left hn 2))
    (hb.1.trans ha) ?_
  convert hb.2.trans ha using 1 <;> try rfl
  apply congrArg Finset.card
  ext z
  simp only [mem_image]

end Erdos89.Spin

end
end


/- Crowded -/
section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

set_option maxHeartbeats 2000000 in
def bump (t : ℝ) := max (1 - |t|) 0
set_option maxHeartbeats 2000000 in
def hat (r t : ℝ) := bump (r⁻¹*t) / r
set_option maxHeartbeats 2000000 in
def c := ∫ t, bump t

set_option maxHeartbeats 2000000 in
theorem cont_bump : Continuous bump := by unfold bump; fun_prop
set_option maxHeartbeats 2000000 in
theorem cont_hat (u : ℝ) : Continuous (hat u) := by unfold hat bump; fun_prop

set_option maxHeartbeats 2000000 in
theorem bump_pos (t : ℝ) : 0 ≤ bump t := le_max_right .. 
set_option maxHeartbeats 2000000 in
theorem hat_pos (hr : 0 < r) (t : ℝ) : 0 ≤ hat r t := div_nonneg (bump_pos _) hr.le

set_option maxHeartbeats 2000000 in
theorem bump_sup : HasCompactSupport bump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro t ht
  change bump t ≠ 0 at ht
  have h : |t| ≤ 1 := by
    by_contra! h
    exact ht (max_eq_right (by linarith))
  exact abs_le.mp h

set_option maxHeartbeats 2000000 in
theorem c_pos : 0 < c :=
  cont_bump.integral_pos_of_hasCompactSupport_nonneg_nonzero bump_sup
    bump_pos (x := 0) (by norm_num [bump])

set_option maxHeartbeats 2000000 in
theorem hat_integral (hr : 0 < r) : ∫ t, hat r t = c := by
  simp only [hat,integral_div]
  have h := Measure.integral_comp_smul volume bump r⁻¹
  simp only [Module.finrank_self,pow_one,inv_inv,abs_of_pos hr,smul_eq_mul] at h
  rw [h,mul_div_cancel_left₀ _ hr.ne']
  rfl

set_option maxHeartbeats 2000000 in
theorem hat_shift (hr : 0 < r) (x : ℝ) : ∫ t, hat r (t+x) = c :=
  (integral_add_right_eq_self (hat r) x).trans (hat_integral hr)

set_option maxHeartbeats 2000000 in
theorem hat_le (hr : 0 < r) (t : ℝ) : hat r t ≤ 1/r := by
  exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg t,abs_nonneg (r⁻¹*t)])
    zero_le_one) hr.le

set_option maxHeartbeats 2000000 in
theorem hat_ge (hr : 0 < r) {t : ℝ} (ht : |t| ≤ r/2) : 1/(2*r) ≤ hat r t := by
  have e : |r⁻¹*t| ≤ 1/2 := by
    rw [abs_mul,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr]; linarith
  calc
    _ = (1/2)/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_of_le_left (by linarith)) hr.le

set_option maxHeartbeats 2000000 in
theorem hat_support (hr : 0 < r) {t : ℝ} (ht : hat r t ≠ 0) : |t| ≤ r := by
  by_contra! h
  have he : 1 ≤ |r⁻¹*t| := by
    rw [abs_mul,abs_inv,abs_of_pos hr,le_inv_mul_iff₀ hr]
    linarith
  exact ht (by rw [hat,bump,max_eq_right (by linarith),zero_div])

set_option maxHeartbeats 2000000 in
theorem hat_lip (t s : ℝ) :
    |hat 4 t - hat 4 s| ≤ |t-s| := by
  have h := (abs_max_sub_max_le_abs (1-|(4:ℝ)⁻¹*t|) (1-|4⁻¹*s|) 0)
  rw [sub_sub_sub_cancel_left,abs_sub_comm (|4⁻¹*s|)] at h
  have he := abs_abs_sub_abs_le (4⁻¹*t) (4⁻¹*s)
  rw [← mul_sub,abs_mul] at he
  rw [hat,hat,← sub_div,abs_div]
  unfold bump
  norm_num at h he ⊢
  linarith [abs_nonneg (t-s)]

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

set_option maxHeartbeats 2000000 in
abbrev Param := ℝ × ℝ

set_option maxHeartbeats 2000000 in
def proj (x : ℂ) (z : Param) := z.2 + (x.re+z.1*x.im)

set_option maxHeartbeats 2000000 in
def ray (r : ℝ) (x : ℂ) (z : Param) := hat r (proj x z)

set_option maxHeartbeats 2000000 in
def weight (z : Param) := hat 4 z.1

set_option maxHeartbeats 2000000 in
theorem cont_proj (x : ℂ) : Continuous (proj x) := by unfold proj; fun_prop
set_option maxHeartbeats 2000000 in
theorem cont_ray (r : ℝ) (x : ℂ) : Continuous (ray r x) := by exact (cont_hat r).comp (cont_proj x)
set_option maxHeartbeats 2000000 in
theorem cont_weight : Continuous weight := by exact (cont_hat 4).comp continuous_fst

set_option maxHeartbeats 2000000 in
theorem wp (z : Param) : 0 ≤ weight z := hat_pos (by norm_num) _
set_option maxHeartbeats 2000000 in
theorem rp (hr : 0 < r) (x : ℂ) (z : Param) : 0 ≤ ray r x z := hat_pos hr _

set_option maxHeartbeats 2000000 in
theorem ws {z : Param} (h : weight z ≠ 0) : |z.1| ≤ 4 := hat_support (by norm_num) h
set_option maxHeartbeats 2000000 in
theorem rs (hr : 0 < r) {z : Param} (h : ray r x z ≠ 0) : |proj x z| ≤ r :=
  hat_support hr h

set_option maxHeartbeats 2000000 in
theorem compact_bound {f : Param → ℝ} (hf : Continuous f)
    (h : ∀ z, f z ≠ 0 → |z.1| ≤ a ∧ |z.2| ≤ b) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -a) (b := a)).prod (isCompact_Icc (a := -b) (b := b)))
  intro z hz
  exact ⟨abs_le.mp (h z hz).1, abs_le.mp (h z hz).2⟩

set_option maxHeartbeats 2000000 in
theorem abs_proj (hr : 0 < r) (hz : ray r x z ≠ 0) (ha : |z.1| ≤ a) :
    |z.2| ≤ r + (|x.re| + a*|x.im|) := by
  have ht : |x.re + z.1*x.im| ≤ |x.re| + a*|x.im| :=
    (abs_add_le ..).trans (by rw [abs_mul]; gcongr)
  have hm := rs hr hz
  unfold proj at hm
  rw [abs_le] at ht hm ⊢
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
theorem weighted (hr : 0 < r) {f : Param → ℝ} (hf : Continuous f) (x : ℂ) :
    Integrable (fun z => weight z * ray r x z * f z) := by
  apply compact_bound (a := 4) (b := r+(|x.re|+4*|x.im|)) ((cont_weight.mul (cont_ray r x)).mul hf)
  intro z hz
  have h := left_ne_zero_of_mul hz
  have h₁ := ws (left_ne_zero_of_mul h)
  exact ⟨h₁,abs_proj hr (right_ne_zero_of_mul h) h₁⟩

set_option maxHeartbeats 2000000 in
theorem weighted_one (hr : 0 < r) (x : ℂ) :
    Integrable (fun z => weight z * ray r x z) := by
  simpa using weighted hr (continuous_const (y := (1:ℝ))) x

set_option maxHeartbeats 2000000 in
theorem wr_mass (hr : 0 < r) (x : ℂ) :
    ∫ z, weight z * ray r x z = c*c := by
  rw [show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod _ (weighted_one hr x)]
  simp only [weight,ray,proj,integral_const_mul,hat_shift hr]
  rw [integral_mul_const,hat_integral (by norm_num)]

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

set_option maxHeartbeats 2000000 in
def meet (x y : ℂ) : ℝ := (x.re-y.re)/(y.im-x.im)

set_option maxHeartbeats 2000000 in
theorem project_diff (hu : 0 < u) (hv : 0 < v)
    (hz : ray u x z * ray v y z ≠ 0) :
    |y.re-x.re + z.1*(y.im-x.im)| ≤ u+v := by
  have h₁ := rs hu (left_ne_zero_of_mul hz)
  have h₂ := rs hv (right_ne_zero_of_mul hz)
  rw [show y.re-x.re + z.1*(y.im-x.im) = proj y z - proj x z by unfold proj; ring]
  exact (abs_sub _ _).trans (by linarith)

set_option maxHeartbeats 2000000 in
theorem slope_le (hu : 0 < u) (hv : 0 < v)
    (hz : ray u x z * ray v y z ≠ 0) (h : y.im-x.im ≠ 0) :
    |z.1 - meet x y| ≤ (u+v)/|y.im-x.im| := by
  rw [le_div_iff₀ (abs_pos.mpr h),← abs_mul,meet,sub_mul,div_mul_cancel₀ _ h]
  rw [show z.1 * (y.im-x.im) - (x.re-y.re) = y.re-x.re+z.1*(y.im-x.im) by ring]
  exact project_diff hu hv hz

set_option maxHeartbeats 2000000 in
theorem pair_int (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    Integrable (fun z => ray u x z * ray v y z) := by
  let M := (u+v)/|y.im-x.im| + |meet x y|
  apply compact_bound (a := M) (b := u+(|x.re|+M*|x.im|)) ((cont_ray u x).mul (cont_ray v y))
  intro z hz
  have he : |z.1| ≤ M := (abs_sub_abs_le_abs_sub _ _).trans (slope_le hu hv hz h) |>
    sub_le_iff_le_add.mp
  exact ⟨he,abs_proj hu (left_ne_zero_of_mul hz) he⟩

set_option maxHeartbeats 2000000 in
theorem at_zero (hu : 0 < u) (hv : 0 < v) (h : y.im ≠ 0) :
    ∫ z, ray u 0 z * ray v y z = c*c / |y.im| := by
  have hd : y.im-(0:ℂ).im ≠ 0 := by simpa using h
  rw [show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod_symm _ (pair_int hu hv hd)]
  have he (t : ℝ) : ∫ q, ray u 0 (q,t) * ray v y (q,t) = hat u t * (|y.im|⁻¹*c) := by
    simp only [ray,proj,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,integral_const_mul]
    have hc := Measure.integral_comp_smul volume (fun p => hat v (p+(t+y.re))) y.im
    simp only [Module.finrank_self,pow_one,smul_eq_mul,abs_inv,hat_shift hv] at hc
    congr 1
    convert hc using 1
    apply integral_congr_ae
    filter_upwards with q
    congr 1
    ring
  simp_rw [he]
  rw [integral_mul_const,hat_integral hu]
  ring

set_option maxHeartbeats 2000000 in
theorem pair_mass (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    ∫ z, ray u x z * ray v y z = c*c / |y.im-x.im| := by
  have h' : (y-x).im ≠ 0 := h
  rw [← show (y-x).im = y.im-x.im from rfl,← at_zero hu hv h',
    show (volume : Measure Param) = volume.prod volume from rfl,
    integral_prod _ (pair_int hu hv h),
    integral_prod _ (pair_int hu hv (show (y-x).im-(0:ℂ).im ≠ 0 by simpa))]
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_add_right_eq_self (fun t => ray u 0 (q,t) * ray v (y-x) (q,t))
    (x.re + q*x.im)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ray,proj,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,Complex.sub_re,
    Complex.sub_im]
  congr 2
  ring

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

set_option maxHeartbeats 2000000 in
def kernel (u v : ℝ) (x y : ℂ) := ∫ z, weight z * ray u x z * ray v y z

set_option maxHeartbeats 2000000 in
theorem kernel_pos (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    0 ≤ kernel u v x y := integral_nonneg fun _ =>
  mul_nonneg (mul_nonneg (wp _) (rp hu _ _)) (rp hv _ _)

set_option maxHeartbeats 2000000 in
theorem kernel_swap (u v : ℝ) (x y : ℂ) : kernel u v x y = kernel v u y x := by
  unfold kernel
  apply integral_congr_ae
  filter_upwards with z
  ring

set_option maxHeartbeats 2000000 in
theorem kernel_top (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * v ≤ c*c := by
  unfold kernel
  rw [← integral_mul_const,← wr_mass hu x]
  apply integral_mono ((weighted hu (cont_ray v y) x).mul_const _) (weighted_one hu x)
  intro z
  dsimp only
  rw [mul_assoc]
  apply mul_le_of_le_one_right (mul_nonneg (wp _) (rp hu _ _))
  exact (le_div_iff₀ hv).mp (hat_le hv _)

set_option maxHeartbeats 2000000 in
theorem support_geom (hu : 0 < u) (hv : 0 < v)
    (hz : weight z * ray u x z * ray v y z ≠ 0) :
    ‖y-x‖ ≤ u+v+5*|y.im-x.im| := by
  have hl := left_ne_zero_of_mul hz
  have hm := ws (left_ne_zero_of_mul hl)
  have hd := project_diff hu hv (mul_ne_zero (right_ne_zero_of_mul hl) (right_ne_zero_of_mul hz))
  have h : |z.1*(y.im-x.im)| ≤ 4*|y.im-x.im| := by rw [abs_mul]; gcongr
  have h' : |y.re-x.re| ≤ u+v+4*|y.im-x.im| := by
    rw [abs_le] at hd h ⊢
    constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im (y-x)).trans (by
    rw [Complex.sub_re,Complex.sub_im]; linarith)

set_option maxHeartbeats 2000000 in
theorem kernel_zero (hu : 0 < u) (hv : 0 < v)
    (h : u+v+5*|y.im-x.im| < ‖y-x‖) : kernel u v x y = 0 := by
  unfold kernel
  rw [integral_eq_zero_of_ae]
  filter_upwards with z
  by_contra hn
  exact h.not_ge (support_geom hu hv hn)

set_option maxHeartbeats 2000000 in
theorem kernel_chord (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * |y.im-x.im| ≤ c*c := by
  by_cases h : y.im-x.im = 0
  · rw [h,abs_zero,mul_zero]
    exact mul_self_nonneg _
  rw [← le_div_iff₀ (abs_pos.mpr h),← pair_mass hu hv h]
  apply integral_mono (weighted hu (cont_ray v y) x) (pair_int hu hv h)
  intro z
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (rp hu _ _)
    ((hat_le (by norm_num : (0:ℝ) < 4) _).trans (by norm_num))) (rp hv _ _)

set_option maxHeartbeats 2000000 in
theorem kernel_off (hu : 0 < u) (hv : 0 < v) (x y : ℂ) :
    kernel u v x y * ‖y-x‖ ≤ 7*(c*c) := by
  by_cases h : u+v+5*|y.im-x.im| < ‖y-x‖
  · rw [kernel_zero hu hv h,zero_mul]
    nlinarith
  have hx := kernel_top hv hu y x
  rw [kernel_swap] at hx
  calc
    _ ≤ kernel u v x y * (u+v+5*|y.im-x.im|) :=
      mul_le_mul_of_nonneg_left (le_of_not_gt h) (kernel_pos hu hv ..)
    _ ≤ _ := by linarith [kernel_top hu hv x y,kernel_chord hu hv x y]

set_option maxHeartbeats 2000000 in
theorem kernel_main (hu : 0 < u) (hv : 0 < v) (h : y.im-x.im ≠ 0) :
    |kernel u v x y - hat 4 (meet x y) * (c*c / |y.im-x.im|)| ≤
      (u+v)/|y.im-x.im| * (c*c / |y.im-x.im|) := by
  have hp := pair_int hu hv h
  have hq := weighted hu (cont_ray v y) x
  unfold kernel
  rw [← pair_mass hu hv h,← integral_const_mul,← integral_const_mul,
    ← integral_sub hq (hp.const_mul _)]
  apply le_trans (abs_integral_le_integral_abs ..)
  apply integral_mono (hq.sub (hp.const_mul _)).abs (hp.const_mul _)
  intro z
  simp only [Pi.sub_apply]
  rw [mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (mul_nonneg (rp hu x z) (rp hv y z))]
  by_cases hz : ray u x z * ray v y z = 0
  · rw [hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right ((hat_lip ..).trans (slope_le hu hv hz h))
    (mul_nonneg (rp hu _ _) (rp hv _ _))

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

set_option maxHeartbeats 2000000 in
def gap (r a : ℝ) (x y : ℂ) :=
  kernel r r x y - kernel r a x y - kernel a r x y + kernel a a x y

set_option maxHeartbeats 2000000 in
theorem gap_crude (hr : 0 < r) (ha : r ≤ a) (x y : ℂ) :
    gap r a x y * max r ‖y-x‖ ≤ 14*(c*c) := by
  have hp := hr.trans_le ha
  have h : gap r a x y ≤ kernel r r x y + kernel a a x y := by
    unfold gap
    linarith only [kernel_pos hr hp x y,kernel_pos hp hr x y]
  apply (mul_le_mul_of_nonneg_right h (le_max_of_le_left hr.le)).trans
  rcases max_choice r ‖y-x‖ with e|e <;> rw [e,add_mul]
  · nlinarith only [kernel_top hr hr x y,kernel_top hp hp x y,
      mul_le_mul_of_nonneg_left ha (kernel_pos hp hp x y),mul_self_nonneg c]
  · linarith only [kernel_off hr hr x y,kernel_off hp hp x y]

set_option maxHeartbeats 2000000 in
theorem gap_large (hr : 0 < r) (ha : r ≤ a) (h : 4*a < ‖y-x‖) :
    gap r a x y * ‖y-x‖^2 ≤ 800*a*(c*c) := by
  have hp := hr.trans_le ha
  have hD := norm_nonneg (y-x)
  by_cases ht : 10*|y.im-x.im| < ‖y-x‖
  · rw [gap,kernel_zero hr hr (by linarith),kernel_zero hr hp (by linarith),
      kernel_zero hp hr (by linarith),kernel_zero hp hp (by linarith)]
    simp only [sub_zero,add_zero,zero_mul]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have h₀ : 0 < |y.im-x.im| := by linarith
  have hn := abs_pos.mp h₀
  have e : gap r a x y ≤ (2*a)/|y.im-x.im| * (c*c / |y.im-x.im|) * 4 := by
    have h' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ha h₀.le) (div_nonneg (mul_self_nonneg c) h₀.le)
    unfold gap
    have h₁ := (abs_le.mp (kernel_main hr hr hn)).2
    have h₂ := (abs_le.mp (kernel_main hr hp hn)).1
    have h₃ := (abs_le.mp (kernel_main hp hr hn)).1
    have h₄ := (abs_le.mp (kernel_main hp hp hn)).2
    simp only [div_eq_mul_inv] at h' h₁ h₂ h₃ h₄ ⊢
    linarith only [h',h₁,h₂,h₃,h₄]
  calc
    _ ≤ (2*a)/|y.im-x.im| * (c*c / |y.im-x.im|)*4 * (10*|y.im-x.im|)^2 :=
      mul_le_mul e (pow_le_pow_left₀ hD (le_of_not_gt ht) 2) (sq_nonneg _)
        (by have := c_pos; positivity)
    _ = _ := by field_simp; ring

set_option maxHeartbeats 2000000 in
def toll (a t : ℝ) := min (1/t) (a/t^2)

set_option maxHeartbeats 2000000 in
theorem gap_toll (hr : 0 < r) (ha : r ≤ a) (x y : ℂ) :
    gap r a x y ≤ 800*(c*c) * toll a (max r ‖y-x‖) := by
  have ht : 0 < max r ‖y-x‖ := lt_of_lt_of_le hr (le_max_left _ _)
  have hc := gap_crude hr ha x y
  have hp := mul_self_nonneg c
  rw [toll,mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · rw [← mul_div_assoc,le_div_iff₀ ht]
    linarith only [hc,hp]
  · rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos ht)]
    rcases lt_or_ge (4*a) ‖y-x‖ with h|h
    · rw [max_eq_right (by linarith)]
      linarith only [gap_large hr ha h]
    have hm : max r ‖y-x‖ ≤ 4*a := max_le (by linarith) h
    rw [sq,← mul_assoc]
    apply (mul_le_mul hc hm ht.le (by positivity)).trans
    nlinarith only [mul_nonneg (hr.trans_le ha).le hp]

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

set_option maxHeartbeats 2000000 in
def total (E : Finset ℂ) (r : ℝ) (z : Param) := ∑ x ∈ E, ray r x z

set_option maxHeartbeats 2000000 in
def gram (r a : ℝ) (x y : ℂ) (z : Param) :=
  weight z * (ray r x z - ray a x z) * (ray r y z - ray a y z)

set_option maxHeartbeats 2000000 in
def error (E : Finset ℂ) (r a : ℝ) (z : Param) :=
  weight z * (total E r z - total E a z)^2

set_option maxHeartbeats 2000000 in
theorem gram_int (hr : 0 < r) (ha : 0 < a) (x y : ℂ) :
    Integrable (gram r a x y) ∧ (∫ z, gram r a x y z) = gap r a x y := by
  have e : gram r a x y = fun z => (weight z * ray r x z * ray r y z -
      weight z * ray r x z * ray a y z) -
      (weight z * ray a x z * ray r y z - weight z * ray a x z * ray a y z) := by
    funext z; unfold gram; ring
  rw [e]
  have h₁ := weighted hr (cont_ray r y) x
  have h₂ := weighted hr (cont_ray a y) x
  have h₃ := weighted ha (cont_ray r y) x
  have h₄ := weighted ha (cont_ray a y) x
  refine ⟨(h₁.sub h₂).sub (h₃.sub h₄),?_⟩
  apply (integral_sub' (h₁.sub h₂) (h₃.sub h₄)).trans
  rw [integral_sub' h₁ h₂,integral_sub' h₃ h₄,gap]
  unfold kernel
  ring

set_option maxHeartbeats 2000000 in
theorem error_int (E : Finset ℂ) (hr : 0 < r) (ha : r ≤ a) :
    Integrable (error E r a) ∧
    (∫ z, error E r a z) ≤ 800*(c*c) *
      ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖) := by
  have e : error E r a = fun z => ∑ x ∈ E, ∑ y ∈ E, gram r a x y z := by
    funext z
    simp only [error,gram,total,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,sq]
    ring
  have hm (x y : ℂ) := gram_int hr (hr.trans_le ha) x y
  have hx (x : ℂ) : Integrable (fun z => ∑ y ∈ E, gram r a x y z) :=
    integrable_finsetSum _ (fun y _ => (hm x y).1)
  rw [e]
  refine ⟨integrable_finsetSum _ (fun x _ => hx x),?_⟩
  rw [integral_finsetSum _ (fun x _ => hx x),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [integral_finsetSum _ (fun y _ => (hm x y).1),Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => (hm x y).2.trans_le (gap_toll hr ha x y)

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

set_option maxHeartbeats 2000000 in
def plaque (r : ℝ) (w z : Param) :=
  hat (r/16) (z.1 + -w.1) * hat (r/16) (z.2 + -w.2)

set_option maxHeartbeats 2000000 in
theorem plaque_int (hr : 0 < r) (w : Param) :
    Integrable (plaque r w) ∧ ∫ z, plaque r w z = c*c := by
  have h : 0 < r/16 := by positivity
  constructor
  · apply compact_bound (a := r/16 + |w.1|) (b := r/16 + |w.2|)
      (by unfold plaque hat bump; fun_prop)
    intro z hz
    have ht := hat_support h (left_ne_zero_of_mul hz)
    have hu := hat_support h (right_ne_zero_of_mul hz)
    rw [← sub_eq_add_neg] at ht hu
    constructor
    · linarith [abs_sub_abs_le_abs_sub z.1 w.1]
    · linarith [abs_sub_abs_le_abs_sub z.2 w.2]
  · rw [show (volume : Measure Param) = volume.prod volume from rfl,
      show plaque r w = fun z => (fun t => hat (r/16) (t + -w.1)) z.1 *
        (fun t => hat (r/16) (t + -w.2)) z.2 from rfl]
    exact (integral_prod_mul (fun t => hat (r/16) (t + -w.1))
      (fun t => hat (r/16) (t + -w.2))).trans (by rw [hat_shift h,hat_shift h])

variable {w : Param}

set_option maxHeartbeats 2000000 in
theorem plaque_support (hr : 0 < r) (h : plaque r w z ≠ 0) :
    |z.1-w.1| ≤ r/16 ∧ |z.2-w.2| ≤ r/16 := by
  simp only [sub_eq_add_neg]
  exact ⟨hat_support (by positivity) (left_ne_zero_of_mul h),
    hat_support (by positivity) (right_ne_zero_of_mul h)⟩

set_option maxHeartbeats 2000000 in
theorem ray_ge (hr : 0 < r) (h : plaque r w z ≠ 0) (hx : ‖x‖ ≤ 2)
    (hp : |proj x w| ≤ r/4) : 1/(2*r) ≤ ray r x z := by
  have hm := (Complex.abs_im_le_norm x).trans hx
  obtain ⟨h₁,h₂⟩ := plaque_support hr h
  apply hat_ge hr
  have h3 : |(z.1-w.1)*x.im| ≤ r/16*2 := by rw [abs_mul]; gcongr
  unfold proj at hp ⊢
  rw [abs_le] at hp h₂ h3 ⊢
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
def inside (E : Finset ℂ) (r : ℝ) (w : Param) :=
  E.filter fun x => |proj x w| ≤ r/4

structure Mark (E : Finset ℂ) (r a : ℝ) (x y : ℂ) (w : Param) : Prop where
  slope : |w.1| ≤ 1
  f : x ∈ inside E r w
  s : y ∈ inside E r w
  high : E.card*(4*r) ≤ a * (inside E r w).card

set_option maxHeartbeats 2000000 in
theorem total_nonneg (E : Finset ℂ) (hr : 0 < r) (z : Param) :
    0 ≤ total E r z := Finset.sum_nonneg fun _ _ => rp hr _ _

set_option maxHeartbeats 2000000 in
theorem high (hr : 0 < r) (ha : 0 < a) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    (h : plaque r w z ≠ 0) (hm : Mark E r a x y w) :
    2 * total E a z ≤ total E r z := by
  calc
    _ ≤ 2 * ∑ _x ∈ E, 1/a := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun _ _ => hat_le ha _)) zero_le_two
    _ ≤ ∑ _x ∈ inside E r w, 1/(2*r) := by
      rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
      field_simp
      linarith [hm.high]
    _ ≤ ∑ x ∈ inside E r w, ray r x z :=
      Finset.sum_le_sum fun x hx => ray_ge hr h (he x (Finset.mem_filter.mp hx).1)
        (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      fun _ _ _ => rp hr _ _

end Erdos89.Shade

end

noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate

namespace Erdos89.Shade

variable {x y : ℂ} {r u v a b : ℝ} {z : ℝ × ℝ} {E : Finset ℂ}

set_option maxHeartbeats 2000000 in
theorem marked_near (hr : 0 < r) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    {w : Param} (hm : Mark E r a x y w) (z : Param) :
    plaque r w z ≤ 1024 * (ray r x z * ray r y z) := by
  by_cases h : plaque r w z = 0
  · rw [h]
    exact mul_nonneg (by norm_num) (mul_nonneg (rp hr _ _) (rp hr _ _))
  have hp (t) : hat (r/16) t ≤ 32 * (1/(2*r)) := (hat_le (by positivity) _).trans_eq (by ring)
  have hf (p) (h' : p ∈ inside E r w) := ray_ge hr h (he _ (Finset.mem_filter.mp h').1)
    (Finset.mem_filter.mp h').2
  calc
    _ ≤ 32*ray r x z * (32*ray r y z) := mul_le_mul
      ((hp _).trans (by gcongr; exact hf _ hm.f)) ((hp _).trans (by gcongr; exact hf _ hm.s))
      (hat_pos (by positivity) _) (mul_nonneg (by norm_num) (rp hr _ _))
    _ = _ := by ring

open Finset in
set_option maxHeartbeats 2000000 in
theorem mark_sum (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a)
    (he : ∀ x ∈ E, ‖x‖ ≤ 2) {S : Finset Segment} {W : Segment → Param}
    (hM : ∀ p ∈ S, Mark E r a p.1 p.2 (W p)) (z : Param) :
    ∑ p ∈ S, plaque r (W p) z ≤ 32768 * error E r a z := by
  have hsub : S ⊆ E ×ˢ E := by
    intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp (hM p hp).f).1,(mem_filter.mp (hM p hp).s).1⟩
  by_cases h : ∀ p ∈ S, plaque r (W p) z = 0
  · rw [sum_eq_zero h]
    exact mul_nonneg (by norm_num) (mul_nonneg (wp _) (sq_nonneg _))
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  have hw : 1/8 ≤ weight z := by
    have hb : |z.1| ≤ (4:ℝ)/2 := by
      linarith [abs_sub_abs_le_abs_sub z.1 (W p).1,(plaque_support hr h).1,(hM p hp).slope]
    simpa only [weight,show (2:ℝ)*4=8 by norm_num] using hat_ge (by norm_num : (0:ℝ)<4) hb
  have ht : total E r z ≤ 2*(total E r z-total E a z) := by
    linarith [high hr (hr.trans_le ha) he h (hM p hp)]
  calc
    _ ≤ ∑ p ∈ S, 1024 * (ray r p.1 z * ray r p.2 z) :=
      sum_le_sum fun _ hp => marked_near hr he (hM _ hp) z
    _ ≤ ∑ p ∈ E ×ˢ E, 1024 * (ray r p.1 z * ray r p.2 z) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (rp hr _ _) (rp hr _ _))
    _ = 1024*(total E r z)^2 := by
      rw [← mul_sum,sum_product,total,sq,sum_mul]
      simp only [mul_sum]
    _ ≤ 1024 * (2*(total E r z-total E a z))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (total_nonneg E hr _) ht 2) (by norm_num)
    _ = 32768 * (1/8*(total E r z-total E a z)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) (by norm_num)

open Finset in
set_option maxHeartbeats 2000000 in
theorem crowded (hr : 0 < r) (hr' : r ≤ 1) (ha : r ≤ a)
    (he : ∀ x ∈ E, ‖x‖ ≤ 2) {S : Finset Segment}
    (hM : ∀ p ∈ S, ∃ w, Mark E r a p.1 p.2 w) :
    (S.card:ℝ) ≤ 30000000 * ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖) := by
  choose! W hw using hM
  have hi := error_int E hr ha
  have h := integral_mono (integrable_finsetSum S (fun p _ => (plaque_int hr (W p)).1))
    (hi.1.const_mul 32768) (mark_sum hr hr' ha he hw)
  rw [integral_finsetSum S (fun p _ => (plaque_int hr (W p)).1)] at h
  simp only [(plaque_int hr _).2,sum_const,nsmul_eq_mul] at h
  have heq := integral_const_mul (μ := (volume : Measure Param)) (32768:ℝ) (error E r a)
  apply le_trans (b := 26214400 * ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖))
  · apply le_of_mul_le_mul_right _ (show 0 < c*c by have := c_pos; positivity)
    change (S.card:ℝ)*(c*c) ≤ ∫ z, 32768*error E r a z at h
    rw [heq] at h
    linarith [hi.2]
  · apply mul_le_mul_of_nonneg_right (by norm_num)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      have := hr.trans_le ha
      unfold toll
      positivity

end Erdos89.Shade

end
end
