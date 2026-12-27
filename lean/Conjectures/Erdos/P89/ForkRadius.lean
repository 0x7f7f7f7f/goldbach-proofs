import Mathlib
import Conjectures.Erdos.P89.Mismatch

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SwapBudget -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def inverse (i : Bool) (g : Motion) (y : ℂ) := twist i (g.u⁻¹ * (y - g.v))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def compose (i : Bool) (g h : Motion) : Motion :=
  ⟨twist i (g.u⁻¹ * h.u),twist i (g.u⁻¹ * (h.v-g.v))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem undo (i : Bool) (hg : ‖g.u‖ = 1) (y : ℂ) : inverse i g (send i g y) = y := by
  have hu : g.u ≠ 0 := norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
  simp [inverse,send,act,hu]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem undo_dist (i : Bool) (hg : ‖g.u‖ = 1) (x y : ℂ) :
    ‖inverse i g x - inverse i g y‖ = ‖x-y‖ := by
  rw [inverse,inverse,← twist_sub,twist_norm,← mul_sub,sub_sub_sub_cancel_right,
    norm_mul,norm_inv,hg,inv_one,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compose_eval (i j : Bool) (g h : Motion) (y : ℂ) :
    send (i ^^ j) (compose i g h) y = inverse i g (send j h y) := by
  cases i <;> cases j <;> simp [compose,inverse,send,act,twist] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem compose_unit (i : Bool) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1) :
    ‖(compose i g h).u‖ = 1 := by simp [compose,hg,hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def alt (j : Bool) (z : Comparison) := move j (opposite z)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def switcher (i j : Bool) (g : Motion) (z : Comparison) := compose i g (alt j z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem send_sub (t : Bool) (h : Motion) (x y : ℂ) :
    send t h x - send t h y = h.u*twist t (x-y) := by
  rw [twist_sub,mul_sub]; simp [send,act]

structure SwapAt (t : Bool) (h : Motion) (p : Segment) : Prop where
  unit : ‖h.u‖ = 1
  ne : p.1 ≠ p.2
  left : send t h p.1 = p.2
  right : send t h p.2 = p.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sample.swap (H : Sample P n Z F m i j g A) (hz : z ∈ A) :
    SwapAt (i ^^ j) (switcher i j g z) z.1 := by
  have h₁ : send i g z.1.1 = z.2.1 := (H.fixed z hz) ▸ send_fst i z
  have h₂ : send i g z.1.2 = z.2.2 := (H.fixed z hz) ▸ send_snd i (H.good hz)
  have h₃ : send j (alt j z) z.1.1 = z.2.2 := send_fst j (opposite z)
  have h₄ : send j (alt j z) z.1.2 = z.2.1 := send_snd j (opposite_mem (H.good hz))
  refine ⟨compose_unit _ H.unit (unit_move _ (opposite_mem (H.good hz))),
    (mem_offDiag.mp (mem_comparisons.mp (H.good hz)).1).2.2,?_,?_⟩
  · rw [switcher,compose_eval,h₃,← h₂,undo i H.unit]
  rw [switcher,compose_eval,h₄,← h₁,undo i H.unit]

namespace SwapAt
variable (H : SwapAt t h p)
include H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reverse : h.u*twist t (vec p) = -vec p := by
  rw [vec,← send_sub,H.left,H.right,neg_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem direct (ht : t = false) : h.u = -1 := by
  have hv : vec p ≠ 0 := sub_ne_zero.mpr H.ne.symm
  have hh := H.reverse
  rw [ht] at hh
  apply mul_right_cancel₀ hv
  exact (show h.u*vec p = -vec p from hh).trans (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem involutive (x : ℂ) : send t h (send t h x) = x := by
  have hu : h.u*twist t h.u = 1 := by
    cases t
    · rw [H.direct rfl]; simp [twist]
    exact unit_eq H.unit
  have he (a b : ℂ) : twist t (a*b) = twist t a * twist t b := by
    cases t <;> simp [twist]
  have hf := send_sub t h (send t h x) (send t h p.1)
  rw [send_sub t h x p.1,he,twist_twice,← mul_assoc,hu,one_mul,H.left,H.right] at hf
  exact sub_left_inj.mp hf

end SwapAt

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def err (t : Bool) (g : Motion) (x : ℂ) := g.u * twist t x - x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem err_linear (t : Bool) (g : Motion) (x : ℂ) :
    err t g x = x.re*err t g 1 + x.im*err t g Complex.I := by
  have he : x = (x.re:ℂ)+x.im*Complex.I := (Complex.re_add_im x).symm
  cases t
  · simp [err,twist]
    linear_combination (g.u-1)*he
  simp [err,twist]
  have he' := congrArg (starRingEnd ℂ) he
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I] at he'
  linear_combination g.u*he' - he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem err_le (hg : ‖g.u‖ = 1) (x : ℂ) :
    ‖err t g x‖ ≤ 2*‖x‖ :=
  (norm_sub_le ..).trans (by rw [norm_mul,twist_norm,hg]; linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem err_large (H : SwapAt t g p) :
    1 ≤ ‖err t g 1‖ ∨ 1 ≤ ‖err t g Complex.I‖ := by
  cases t
  · left
    rw [err,H.direct rfl]
    norm_num [twist,show (-1:ℂ)-1 = -2 by ring]
  have e : err true g 1 + err true g Complex.I / Complex.I = -2 := by
    simp [err,twist]
    field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hh := norm_add_le (err true g 1) (err true g Complex.I / Complex.I)
  rw [e,norm_div,Complex.norm_I,div_one,norm_neg] at hh
  norm_num at hh
  by_cases hl : 1 ≤ ‖err true g 1‖
  · exact Or.inl hl
  exact Or.inr (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thin_axis (H : SwapAt t g p) (hu : 0 < u) :
    ∃ f : ℂ → ℝ, (∀ x : ℂ, |f x| ≤ ‖x‖) ∧
      ∀ x y, ‖send t g x-x‖ ≤ 2*u → ‖send t g y-y‖ ≤ 2*u →
        |f x-f y| ≤ u → ‖x-y‖ ≤ 7*u := by
  have h₀ (x y : ℂ) (hx : ‖send t g x-x‖ ≤ 2*u) (hy : ‖send t g y-y‖ ≤ 2*u) :
      ‖(x-y).re*err t g 1 + (x-y).im*err t g Complex.I‖ ≤ 4*u := by
    rw [← err_linear,err,← send_sub,show send t g x-send t g y-(x-y) =
      (send t g x-x)-(send t g y-y) by ring]
    exact (norm_sub_le ..).trans (by linarith)
  have h₁ : ‖err t g 1‖ ≤ 2 := by simpa using err_le (t:=t) H.unit 1
  have h₂ : ‖err t g Complex.I‖ ≤ 2 := by simpa using err_le (t:=t) H.unit Complex.I
  have help (a b z : ℂ) (ha : 1 ≤ ‖a‖) (hb : ‖b‖ ≤ 2) (s r : ℝ)
      (hs : |s| ≤ u) (hz : ‖z‖ ≤ |r|+|s|) (he : ‖r*a + s*b‖ ≤ 4*u) :
      ‖z‖ ≤ 7*u := by
    have hh := norm_sub_le (r*a+s*b) (s*b)
    rw [add_sub_cancel_right,norm_mul,norm_mul (s:ℂ),Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs] at hh
    linarith [mul_le_mul hs hb (norm_nonneg _) hu.le,
      le_mul_of_one_le_right (abs_nonneg r) ha]
  rcases err_large H with h|h
  · refine ⟨Complex.im,Complex.abs_im_le_norm,fun x y hx hy hs => ?_⟩
    exact help _ _ _ h h₂ (x-y).im (x-y).re hs
      (Complex.norm_le_abs_re_add_abs_im _) (h₀ x y hx hy)
  refine ⟨Complex.re,Complex.abs_re_le_norm,fun x y hx hy hs => ?_⟩
  apply help _ _ _ h h₁ (x-y).re (x-y).im hs
  · rw [add_comm]; exact Complex.norm_le_abs_re_add_abs_im _
  rw [add_comm]; exact h₀ x y hx hy

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def still (P : Finset ℂ) (t : Bool) (g : Motion) (u : ℝ) :=
  P.filter fun x => ‖send t g x-x‖ ≤ u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem still_count (H : SwapAt t g p) (hu : 0 < u) (hu' : u ≤ 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hd : ∀ x, ((disk P x (7*u)).card:ℝ) ≤ M) (hm : 0 ≤ M) :
    ((still P t g (2*u)).card:ℝ) ≤ 7/u*M := by
  obtain ⟨f,hf,he⟩ := thin_axis H hu
  let T := still P t g (2*u)
  let idx (x) := ⌊f x/u⌋
  have hh (x) (hx : x ∈ T) : -1/u-1 ≤ (idx x:ℝ) ∧ (idx x:ℝ) ≤ 1/u := by
    have ht := abs_le.mp ((hf x).trans (hp _ (mem_filter.mp hx).1))
    have h₁ := div_le_div_of_nonneg_right ht.1 hu.le
    have h₂ := div_le_div_of_nonneg_right ht.2 hu.le
    unfold idx
    constructor <;> linarith [Int.floor_le (f x/u),Int.lt_floor_add_one (f x/u)]
  have hn : 1 ≤ 1/u := (one_le_div hu).mpr hu'
  have ht : ((T.image idx).card:ℝ) ≤ 7/u := by
    apply le_trans (b:=2*(2/u+1)+1)
    · apply index_card (by positivity)
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      rw [Int.cast_sub,abs_le]
      have hh' : 2/u = 1/u+1/u := by ring
      have hx' := hh x hx
      have hy' := hh y hy
      rw [neg_div] at hx' hy'
      rw [hh']
      constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
    field_simp; linarith
  apply occupancy ht hm
  intro x hx
  apply le_trans _ (hd x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,hi⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1,he y x (mem_filter.mp hy).2 (mem_filter.mp hx).2 ?_⟩
  have h₁ := Int.floor_le (f y/u)
  have h₂ := Int.lt_floor_add_one (f y/u)
  unfold idx at hi
  rw [hi] at h₁ h₂
  rw [abs_le]
  have h₃ := Int.floor_le (f x/u)
  have h₄ := Int.lt_floor_add_one (f x/u)
  constructor <;> linarith [(le_div_iff₀ hu).mp h₁,(div_lt_iff₀ hu).mp h₂,
    (le_div_iff₀ hu).mp h₃,(div_lt_iff₀ hu).mp h₄]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def loose (F : ℝ) := (F^600)⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.loose_bounds (ht : Traffic P n Z F) (hz : F^400 ≤ Z) :
    4*(Z^100)⁻¹ ≤ loose F ∧ loose F ≤ 1 := by
  have hf : 1 ≤ F := by linarith [ht.wide]
  have hp := ht.Fpos
  have h₀ := ht.pos
  refine ⟨?_,inv_le_one_of_one_le₀ (one_le_pow₀ hf)⟩
  unfold loose
  field_simp
  calc
    _ ≤ F*F^600 := by
      have hx : 4 ≤ F := by linarith [ht.wide]
      gcongr
    _ ≤ (F^400)^100 := by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ hf (by decide)
    _ ≤ _ := by gcongr

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.lift_labels (ht : Cluster P n Z F m)
    {S : Finset Label} (hs : S ⊆ labels P (Z^100)⁻¹)
    (hd : ∀ x ∈ P, label (Z^100)⁻¹ x ∈ S → x ∈ E) :
    S.card*(n/(m*F^48):ℝ) ≤ E.card := by
  let v := (Z^100)⁻¹
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun a ha => (ht.bounds _ (hs ha)).1).trans
  unfold people piece
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  have hf : ∀ x ∈ P.filter (fun x => label v x ∈ S), label v x ∈ S :=
    fun _ h => (mem_filter.mp h).2
  apply le_trans _ (card_le_card (show P.filter (fun x => label v x ∈ S) ⊆ E from
    fun _ h => hd _ (mem_filter.mp h).1 (mem_filter.mp h).2))
  rw [card_eq_sum_card_fiberwise hf]
  exact sum_le_sum fun a ha => card_le_card fun x hx => mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.symm ▸ ha⟩,(mem_filter.mp hx).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.still_small (ht : Cluster P n Z F m) (hz : F^400 ≤ Z) (H : SwapAt t g p) :
    ((labels (still P t g (loose F)) (Z^100)⁻¹).card:ℝ) ≤ m/F^63 := by
  have hv := ht.tiny
  have hf := ht.Fpos
  have hn := ht.npos
  have hm := one_pos.trans_le ht.min
  have hu : 0 < loose F := by unfold loose; positivity
  obtain ⟨hle,hu'⟩ := ht.loose_bounds hz
  let T := labels (still P t g (loose F)) (Z^100)⁻¹
  have he : T ⊆ labels P (Z^100)⁻¹ := image_mono _ (filter_subset ..)
  have hd (x) (hx : x ∈ P) (hs : label (Z^100)⁻¹ x ∈ T) : x ∈ still P t g (2*loose F) := by
    obtain ⟨y,hy,e⟩ := mem_image.mp hs
    have hh := label_diam hv e
    have hw := (mem_filter.mp hy).2
    have ht' := send_dist t H.unit x y
    rw [dist_eq_norm,dist_eq_norm,norm_sub_rev x y] at ht'
    exact mem_filter.mpr ⟨hx,by
      linarith [norm_sub_le_norm_sub_add_norm_sub (send t g x) (send t g y) x,
        norm_sub_le_norm_sub_add_norm_sub (send t g y) y x]⟩
  have hs (x) : ((disk P x (7*loose F)).card:ℝ) ≤ n*F*(49*(F^1050)⁻¹) := by
    apply (ht.spread _ _ (by linarith : (Z^100)⁻¹ ≤ 7*loose F)).trans
    unfold loose at hu ⊢
    rw [mul_rpow (by norm_num) hu.le,inv_rpow (by positivity),← rpow_natCast_mul hf.le,
      show (↑(600:ℕ):ℝ)*1.75 = ↑(1050:ℕ) by norm_num,rpow_natCast]
    have h₁ : (7:ℝ)^(1.75:ℝ) ≤ 49 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
        (by norm_num)
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)/(m*F^48) by positivity)
  apply (ht.lift_labels he hd).trans
  apply (still_count H hu hu' ht.unit hs (by positivity)).trans
  unfold loose
  field_simp
  have h₂ : F^2 ≤ F^338 := pow_le_pow_right₀ (by linarith [ht.wide]) (by decide)
  nlinarith [ht.wide]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def residual (t : Bool) (a x : ℂ) := a * twist t x + x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residual_gap {a b : ℂ} (t : Bool) (x : ℂ) :
    ‖a-b‖*‖x‖ ≤ ‖residual t a x‖+‖residual t b x‖ := by
  rw [← twist_norm t x,← norm_mul,sub_mul]
  simpa only [residual,add_sub_add_right_eq_sub] using
    norm_sub_le (residual t a x) (residual t b x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residual_lip {a : ℂ} (ha : ‖a‖ = 1) (t : Bool) (x y : ℂ) :
    ‖residual t a x‖ ≤ ‖residual t a y‖ + 2*‖x-y‖ := by
  have he : residual t a x = residual t a y + (a*twist t (x-y)+(x-y)) := by
    rw [residual,residual,twist_sub]; ring
  rw [he]
  apply (norm_add_le ..).trans
  exact add_le_add le_rfl ((norm_add_le ..).trans (by rw [norm_mul,ha,twist_norm]; linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residual_add (t : Bool) (a x y : ℂ) :
    residual t a (x-y) = residual t a x - residual t a y := by
  rw [residual,residual,residual,twist_sub]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SwapAt.res (H : SwapAt t h p) : residual t h.u (vec p) = 0 := by
  rw [residual,H.reverse,neg_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SwapAt.res_any (H : SwapAt t h p) (x : ℂ) :
    residual t h.u (send t h x-x) = 0 := by
  rw [residual,← send_sub,H.involutive]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem common_arc {q : Segment} (H : SwapAt t g p) (H' : SwapAt t h q)
    (hx : ‖send t g x-x‖ ≥ loose F)
    (h₁ : ‖x-y‖ ≤ 2*v) (h₂ : ‖send t g x-send t h y‖ ≤ 2*v) (hf : 0 < F) :
    ‖g.u-h.u‖ ≤ 8*F^600*v := by
  let a := send t g x-x
  let b := send t h y-y
  have hd : ‖a-b‖ ≤ 4*v := by
    rw [show a-b = (send t g x-send t h y)-(x-y) by unfold a b; ring]
    exact (norm_sub_le ..).trans (by linarith)
  have he := residual_gap (a:=g.u) (b:=h.u) t a
  have hh := residual_lip H'.unit t a b
  have ha : residual t g.u a = 0 := H.res_any x
  have hb : residual t h.u b = 0 := H'.res_any y
  rw [ha,norm_zero] at he
  rw [hb,norm_zero] at hh
  have hw : ‖g.u-h.u‖*loose F ≤ 8*v :=
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (by change ‖g.u-h.u‖*‖a‖ ≤ _; linarith)
  unfold loose at hw
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hw
  exact hw.trans_eq (by ring)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def stamp (i j : Bool) (g : Motion) (v : ℝ) (z : Comparison) := tag v (switcher i j g z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def witness (i j : Bool) (g : Motion) (F v : ℝ) (P : Finset ℂ)
    (z : Comparison) (l : Link) : Prop :=
  ∃ x ∈ dom j P (alt j z), mark j v (alt j z) x = l ∧
    loose F ≤ ‖send (i ^^ j) (switcher i j g z) x - x‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sample.many_witness (H : Sample P n Z F m i j g A) (ht : Cluster P n Z F m)
    (hz : F^400 ≤ Z) (h : z ∈ A) :
    m/F^63 ≤ (((labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹).filter
      (witness i j g F (Z^100)⁻¹ P z)).card:ℝ) := by
  let v := (Z^100)⁻¹
  let U := labels (dom j P (alt j z)) v
  let T := labels (still P (i ^^ j) (switcher i j g z) (loose F)) v
  let B := (labels P v ×ˢ labels P v).filter (witness i j g F v P z)
  have hu : U ⊆ T ∪ B.image Prod.fst := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hm := (mem_filter.mp hx).1
    by_cases he : ‖send (i ^^ j) (switcher i j g z) x - x‖ ≤ loose F
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hm,he⟩))
    refine mem_union_right _ (mem_image.mpr ⟨mark j v (alt j z) x,?_,rfl⟩)
    exact mem_filter.mpr ⟨link_mem (mem_image_of_mem _ hx),x,hx,rfl,(not_le.mp he).le⟩
  have hh : (U.card:ℝ) ≤ (T.card:ℝ)+(B.card:ℝ) := by
    exact_mod_cast (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_left
      card_image_le _))
  have ha : m/F^62 ≤ U.card :=
    ht.sites (unit_move _ (opposite_mem (H.good h))) (H.other z h)
  have he : (T.card:ℝ) ≤ m/F^63 := ht.still_small hz (H.swap h)
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hb : 2*(m/F^63) ≤ m/F^62 := by field_simp; linarith [ht.wide]
  change _ ≤ (B.card:ℝ)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem witness_close {l : Link} (hg : ‖g.u‖ = 1) (hv : 0 < v)
    (ha : witness i j g F v P z l) (hb : witness i j g F v P z' l) :
    ∃ x ∈ P, ∃ y ∈ P, ‖x-y‖ ≤ 2*v ∧
      ‖send (i ^^ j) (switcher i j g z) x-send (i ^^ j) (switcher i j g z') y‖ ≤ 2*v ∧
      loose F ≤ ‖send (i ^^ j) (switcher i j g z) x - x‖ := by
  obtain ⟨x,hx,he,hd⟩ := ha
  obtain ⟨y,hy,hf,_⟩ := hb
  have h := he.trans hf.symm
  refine ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,
    label_diam hv (congrArg Prod.fst h),?_,hd⟩
  rw [switcher,switcher,compose_eval,compose_eval,undo_dist i hg]
  exact label_diam hv (congrArg Prod.snd h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_v (hx : ‖x‖ ≤ 1) (hh : ‖h.u‖ = 1)
    (h₁ : ‖x-y‖ ≤ 2*v) (h₂ : ‖send t g x-send t h y‖ ≤ 2*v) (hu : ‖g.u-h.u‖ ≤ v) :
    ‖g.v-h.v‖ ≤ 5*v := by
  have ha : ‖(g.u-h.u)*twist t x‖ ≤ v := by
    rw [norm_mul,twist_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hu
  have hb : ‖h.u*twist t (x-y)‖ ≤ 2*v := by
    rw [norm_mul,twist_norm,hh,one_mul]
    exact h₁
  rw [show g.v-h.v = (send t g x-send t h y)-(g.u-h.u)*twist t x-h.u*twist t (x-y) by
      rw [twist_sub]; unfold send act; ring]
  exact (norm_sub_le ..).trans (by linarith [norm_sub_le (send t g x-send t h y) ((g.u-h.u)*twist t x)])

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pay_count {α β γ : Type*} [DecidableEq γ] (A : Finset α) (I : Finset β)
    (f : α → γ) (p : α → β → Prop) (B C : ℝ)
    (hb : ∀ x ∈ A, B ≤ ((I.filter (p x)).card:ℝ))
    (hc : ∀ y ∈ I, ∀ T ⊆ A, Set.InjOn f T → (∀ x ∈ T, p x y) → (T.card:ℝ) ≤ C) :
    (A.image f).card * B ≤ I.card*C := by
  obtain ⟨D,hd,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) (A : Set α) (A.image f)
    (fun _ h => by simpa using h)
  rw [← he,card_image_iff.mpr hi,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun _ h => hb _ (hd h)).trans
  rw [swap_counts,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => hc y hy _ (fun _ h => hd (mem_filter.mp h).1)
    (hi.mono (filter_subset ..)) (fun _ h => (mem_filter.mp h).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sample.witness_count (H : Sample P n Z F m i j g A) (ht : Cluster P n Z F m)
    {l : Link} (hd : D ⊆ A) (hi : Set.InjOn (stamp i j g (Z^100)⁻¹) D)
    (ha : ∀ z ∈ D, witness i j g F (Z^100)⁻¹ P z l) :
    (D.card:ℝ) ≤ F^605 := by
  let v := (Z^100)⁻¹
  let f := switcher i j g
  let a (z) := arc v (f z).u
  let b (z) := label v (f z).v
  have hv := ht.tiny
  have hf := ht.Fpos
  have hc : ((D.image a).card:ℝ) ≤ 16*(8*F^600)+12 := by
    apply arc_size _ hv (by positivity)
    intro z hz w hw
    obtain ⟨x,_,y,_,hx,hy,hs⟩ := witness_close H.unit hv (ha _ hz) (ha _ hw)
    exact common_arc (H.swap (hd hz)) (H.swap (hd hw)) hs hx hy hf
  apply (two_images (T:=D) a b hc (by norm_num : (0:ℝ) ≤ 169) hi ?_).trans
  · have h₀ : 1 ≤ F^600 := one_le_pow₀ (by linarith [ht.wide])
    have h₁ : 100^5 ≤ F^5 := pow_le_pow_left₀ (by norm_num) ht.wide _
    rw [show (605:ℕ)=600+5 by decide,pow_add]
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ F^600 by positivity)]
  intro T hT he
  apply (cells_few (T:=T) (m:=5) (fun z => (f z).v) hv ?_).trans (by norm_num)
  intro z hz w hw
  obtain ⟨x,hx,y,hy,h₁,h₂,_⟩ := witness_close H.unit hv (ha _ (hT hz)) (ha _ (hT hw))
  have hu := (H.swap (hd (hT hz))).unit
  have hu' := (H.swap (hd (hT hw))).unit
  norm_num
  exact small_v (ht.unit _ hx) hu' h₁ h₂ (arc_diam hv hu hu' (he _ hz _ hw))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sample.stamps (H : Sample P n Z F m i j g A) (ht : Cluster P n Z F m)
    (hz : F^400 ≤ Z) :
    ((A.image (stamp i j g (Z^100)⁻¹)).card:ℝ) ≤ m*F^800 := by
  let L := labels P (Z^100)⁻¹
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hc := pay_count A (L ×ˢ L) (stamp i j g (Z^100)⁻¹)
    (witness i j g F (Z^100)⁻¹ P) (m/F^63) (F^605)
    (fun _ h => H.many_witness ht hz h) (fun _ _ _ hd hi ha => H.witness_count ht hd hi ha)
  rw [card_product,Nat.cast_mul] at hc
  apply le_of_mul_le_mul_right _ (show 0 < m/F^63 by positivity)
  apply hc.trans
  have h₁ : (L.card:ℝ) ≤ m*F^48 := ht.label_cap
  calc
    _ ≤ m*F^48*(m*F^48)*F^605 := by gcongr
    _ ≤ _ := by
      field_simp
      exact one_le_pow₀ (by linarith [ht.wide])

end Erdos89.Spatial

end
end


/- RegularStamps -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.shade (ht : Traffic P n Z F) (hr : (Z^100)⁻¹ ≤ r) :
    Shade.energy P r (F^400)⁻¹ ≤ 32*L n*n^2*F*(F^20)⁻¹ := by
  have hz := ht.pos
  have hf := ht.Fpos
  have h₀ := scale_spread ht.one (by linarith [ht.wide]) ht.card ht.spread
  have hv := inv_pos.mpr (pow_pos hz 165)
  have hh := (inv_anti₀ (by positivity) (ht.powbig (by decide : 100 ≤ 165))).trans hr
  have hF : ((F^400)⁻¹)^(0.05:ℝ) = (F^20)⁻¹ := by
    rw [inv_rpow (by positivity),← rpow_natCast_mul hf.le]; norm_num
  have hl := log_scale_nonneg n
  have hs (x : ℂ) (hx : x ∈ P) :
      ∑ y ∈ P, Shade.toll (F^400)⁻¹ (max r ‖y-x‖) ≤
        32*L n*(n*F)*(F^20)⁻¹ := by
    have hn : 1 ≤ (Z^165)⁻¹*n :=
      (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using ht.powN (j:=165) (by decide))
    refine decay_sum (f:=fun y => ‖y-x‖) (Nat.cast_pos.mp ht.npos) hv hn (by positivity)
      (by positivity) (by norm_num : (0:ℝ) ≤ 1.05) (by norm_num) ?_ ?_ ?_ (h₀ x)
    · intro y hy
      exact (norm_sub_le ..).trans (by linarith [ht.unit _ hx,ht.unit _ hy])
    · exact fun _ _ => Shade.toll_nonneg (by positivity)
        ((ht.tiny.trans_le hr).trans_le (le_max_left ..))
    intro y hy
    have h₁ := hv.trans_le (le_max_left (Z^165)⁻¹ ‖y-x‖)
    apply le_trans _ ((toll_decay (by positivity : 0 < (F^400)⁻¹) h₁).trans_eq hF)
    exact mul_le_mul_of_nonneg_right (Shade.toll_anti (by positivity) h₁
      (max_le_max hh le_rfl)) (by positivity)
  apply (sum_le_card_nsmul P _ _ hs).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.card) (by positivity)).trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def free (P : Finset ℂ) (v F : ℝ) (p : Segment) :=
  ¬ Shade.Thick P (128*v) (F^400)⁻¹ p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.unfree (ht : Traffic P n Z F) (q : Quota n b F) (hz : F^400 ≤ Z) :
    ((P.offDiag.filter fun p => ¬free P (Z^100)⁻¹ F p).card:ℝ) ≤ (n:ℝ)^2/b := by
  have hf := ht.Fpos
  have hb := q.pos
  have hn := ht.npos
  have hv := ht.tiny
  have ha : 128*(Z^100)⁻¹ ≤ (F^400)⁻¹ := by
    have := ht.pos
    field_simp
    calc
      _ ≤ Z*Z := by
        have he : 128 ≤ Z := by linarith [q.ratio,q.big,ht.large]
        gcongr
      _ ≤ _ := by rw [← sq]; exact ht.powbig (by decide)
  have ha' := ha.trans (inv_le_one_of_one_le₀ (one_le_pow₀ q.oneF))
  apply (Shade.thick_cost (S:=P.offDiag.filter fun p => ¬free P (Z^100)⁻¹ F p) (by positivity) ha' ha (fun _ h => (ht.unit _ h).trans (by norm_num))
    (fun _ h => of_not_not (mem_filter.mp h).2)).trans
  apply (mul_le_mul_of_nonneg_left (ht.shade (by linarith : (Z^100)⁻¹ ≤ 128*(Z^100)⁻¹))
    (by norm_num : (0:ℝ) ≤ 60000000)).trans
  have hl := log_scale_nonneg n
  have hh : (1920000000:ℝ) ≤ F^17 :=
    (show (1920000000:ℝ) ≤ 100^5 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) ht.wide _).trans (pow_le_pow_right₀ q.oneF (by decide)))
  apply le_trans (b:=60000000*(32*F*n^2*F*(F^20)⁻¹))
  · have := ht.logs; gcongr
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hb q.ratio)
  field_simp
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.free_sample (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 16) :
    ∃ i j g A, Sample P n Z F m i j g A ∧ ∀ z ∈ A, free P (Z^100)⁻¹ F z.1 := by
  let S := P.offDiag.filter (free P (Z^100)⁻¹ F)
  have hh : (n:ℝ)^2/b ≤ S.card := by
    have hb := q.pos
    have hn := q.npos
    have h₁ : (P.card:ℝ) ≤ (n:ℝ)^2/b := by
      apply (Nat.cast_le.mpr ht.card).trans
      field_simp
      simpa using q.powN (j:=1) (by decide)
    have h₂ : (P.card:ℝ)^2 = P.card + (S.card:ℝ) +
        ((P.offDiag.filter fun p => ¬free P (Z^100)⁻¹ F p).card:ℝ) := by
      have he := card_filter_add_card_filter_not (s:=P.offDiag) (free P (Z^100)⁻¹ F)
      have hi := congrArg card (diag_union_offDiag P)
      rw [card_union_of_disjoint (disjoint_diag_offDiag _),diag_card,card_product] at hi
      exact_mod_cast (show P.card^2 = P.card + S.card +
        (P.offDiag.filter fun p => ¬free P (Z^100)⁻¹ F p).card by rw [sq,add_assoc]; exact hi.symm.trans (congrArg (P.card+·) he.symm))
    have h₃ : 16*((n:ℝ)^2/b) ≤ (P.card:ℝ)^2 := by
      rw [← mul_div_assoc,div_le_iff₀ hb,mul_comm _ (b:ℝ)]; exact hs
    linarith [ht.unfree q hz,show 0 ≤ (n:ℝ)^2/b by positivity]
  obtain ⟨i,j,g,A,hA,h⟩ := ht.sample q hz hf ((filter_subset ..).trans
    (show P.offDiag ⊆ P ×ˢ P by rw [← product_sdiff_diag]; exact sdiff_subset)) hh
  exact ⟨i,j,g,A,hA,fun _ hz => (mem_filter.mp (h _ hz)).2⟩

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem res_change {a b : ℂ} (hi : ‖a-b‖ ≤ v) (hx : ‖x‖ ≤ 2) (hv : 0 < v) :
    ‖residual t a x‖ ≤ ‖residual t b x‖ + 2*v := by
  rw [show residual t a x = residual t b x + (a-b)*twist t x by unfold residual; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,twist_norm]
  exact add_le_add le_rfl ((mul_le_mul hi hx (norm_nonneg _) hv.le).trans_eq (mul_comm ..))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residual_tube (H : SwapAt true g p) (hv : 0 < v)
    (hr : ‖residual true g.u (x-p.1)‖ ≤ 10*v) : Shade.Tube p x (128*v/8) := by
  have hu : g.u*conj (vec p) = -vec p := H.reverse
  let z := x - p.1
  have he : residual true g.u z * conj (vec p) =
      z*conj (vec p) - conj z * vec p := by
    change (g.u * conj z + z)*_ = _
    linear_combination conj z * hu
  have hw := congrArg norm he
  rw [norm_mul,Complex.norm_conj,Shade.wedge_norm] at hw
  unfold Shade.Tube
  change |Shade.wedge (vec p) z| ≤ _
  have hl : ‖residual true g.u z‖ ≤ 10*v := hr
  linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (vec p)),
    mul_nonneg hv.le (norm_nonneg (vec p))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def endpt (e : Bool) (p : Segment) := if e then p.2 else p.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def idAt (v : ℝ) (e : Bool) (z : Comparison) := label v (endpt e z.1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def factor (v : ℝ) (t : Bool) : ℝ := if t then v else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem endpt_mem {e : Bool} (hz : z ∈ All P) : endpt e z.1 ∈ P := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_comparisons.mp hz).1
  cases e
  · exact hx
  exact hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SwapAt.other (H : SwapAt t g p) (e : Bool) :
    send t g (endpt e p) = endpt (!e) p := by
  cases e
  · exact H.left
  exact H.right

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SwapAt.end_eq (H : SwapAt t g p) (e : Bool) :
    residual t g.u (x-endpt e p) = residual t g.u (x-p.1) := by
  cases e
  · rfl
  change residual t g.u (x-p.2) = _
  rw [show x-p.2 = (x-p.1)-vec p by rw [vec]; ring,residual_add,H.res,sub_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem axis_strip {q : Segment} (H : SwapAt true g p) (H' : SwapAt true h q)
    (hv : 0 < v) (ha : arc v g.u = arc v h.u) (e : Bool)
    (hd : ‖vec q‖ ≤ 2) (h₁ : label v (endpt e p) = label v (endpt e q))
    (h₂ : label v x = label v (endpt (!e) q)) :
    Shade.Tube p x (128*v/8) := by
  let y := endpt (!e) q - endpt e q
  have hy : ‖y‖ ≤ 2 := by
    cases e
    · exact hd
    exact (norm_sub_rev q.1 q.2).le.trans hd
  have he : residual true h.u y = 0 := by
    rw [show y = send true h (endpt e q) - endpt e q by rw [H'.other]]
    exact H'.res_any _
  have ht := res_change (t:=true) (arc_diam hv H.unit H'.unit ha) hy hv
  rw [he,norm_zero] at ht
  have hb : ‖x-endpt e p-y‖ ≤ 4*v := by
    rw [show x-endpt e p-y = (x-endpt (!e) q)-(endpt e p-endpt e q) by unfold y; ring]
    exact (norm_sub_le ..).trans (by linarith [label_diam hv h₁,label_diam hv h₂])
  apply residual_tube H hv
  rw [← H.end_eq e]
  linarith [residual_lip H.unit true (x-endpt e p) y]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def hue (i j : Bool) (g : Motion) (v : ℝ) (z : Comparison) :=
  arc v (switcher i j g z).u

structure Scene (P : Finset ℂ) (n : ℕ) (Z F m : ℝ) (i j : Bool) (g : Motion)
    (A : Finset Comparison) : Prop extends Sample P n Z F m i j g A where
  cluster : Cluster P n Z F m
  scale : F^400 ≤ Z
  clear : ∀ z ∈ A, free P (Z^100)⁻¹ F z.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem factor_pos (hv : 0 < v) (i : Bool) : 0 < factor v i := by
  cases i <;> simp [factor,hv]

namespace Scene

variable (H : Scene P n Z F m i j g A)
include H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem id_mem (e : Bool) (hz : z ∈ A) : idAt (Z^100)⁻¹ e z ∈ labels P (Z^100)⁻¹ :=
  mem_image_of_mem _ (endpt_mem (H.good hz))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem id_eq (hz : z ∈ A) (hw : z' ∈ A)
    (he : idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e z')
    (he' : idAt (Z^100)⁻¹ (!e) z = idAt (Z^100)⁻¹ (!e) z') : z = z' := by
  apply H.inj hz hw
  cases e
  · exact Prod.ext he he'
  exact Prod.ext he' he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem hue_count :
    ((A.image (hue i j g (Z^100)⁻¹)).card:ℝ) ≤ 44/factor (Z^100)⁻¹ (i ^^ j) := by
  let v := (Z^100)⁻¹
  have hv : 0 < v := H.cluster.tiny
  by_cases he : (i ^^ j) = true
  · rw [factor,if_pos he]
    apply (arc_size _ hv (by positivity : 0 ≤ 2/v) ?_).trans
    · change 16*(2/v)+12 ≤ 44/v
      field_simp
      linarith [show v ≤ 1 from H.cluster.disk]
    intro z hz y hy
    rw [div_mul_cancel₀ _ hv.ne']
    exact (norm_sub_le ..).trans (by rw [(H.swap hz).unit,(H.swap hy).unit]; norm_num)
  rw [factor,if_neg he]
  have ht := Bool.eq_false_iff.mpr he
  have hs : A.image (hue i j g v) ⊆ {arc v (-1)} := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    rw [mem_singleton,hue,(H.swap hz).direct ht]
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem degree (hd : D ⊆ A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, hue i j g (Z^100)⁻¹ z = hue i j g (Z^100)⁻¹ w)
    (ha : ∀ z ∈ D, ∀ w ∈ D, idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e w) :
    (D.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450 := by
  let v := (Z^100)⁻¹
  let T := D.image (idAt v (!e))
  have ht := H.cluster
  have hf := ht.Fpos
  have hn := ht.npos
  have hm := one_pos.trans_le ht.min
  have hv : 0 < v := ht.tiny
  have hc : T.card = D.card := card_image_iff.mpr fun z hz w hw =>
    H.id_eq (hd hz) (hd hw) (ha z hz w hw)
  have he : T ⊆ labels P v := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact H.id_mem _ (hd hz)
  rw [← hc]
  by_cases hi : (i ^^ j) = true
  case neg =>
    rw [factor,if_neg hi,one_mul]
    apply (Nat.cast_le.mpr (card_le_card he)).trans
    apply ht.label_cap.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [ht.wide]) (by decide)) hm.le
  rw [factor,if_pos hi]
  obtain he'|⟨z,hz⟩ := D.eq_empty_or_nonempty
  · simp only [T,he',image_empty,card_empty,Nat.cast_zero]; positivity
  have hh (x) (hx : x ∈ P) (ha' : label v x ∈ T) :
      x ∈ P.filter fun x => Shade.Tube z.1 x (128*v/8) := by
    obtain ⟨w,hw,he⟩ := mem_image.mp ha'
    have h₁ := H.swap (hd hz)
    have h₂ := H.swap (hd hw)
    rw [hi] at h₁ h₂
    have h₃ : ‖vec w.1‖ ≤ 2 := by
      rw [norm_vec]
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_comparisons.mp (H.good (hd hw))).1
      exact seg_short ht.unit (mem_product.mpr ⟨hx,hy⟩)
    exact mem_filter.mpr ⟨hx,axis_strip h₁ h₂ hv (hs _ hz _ hw) e h₃ (ha _ hz _ hw) he.symm⟩
  have hb : (F^400)⁻¹*(Shade.massStrip P z.1 (128*v/8):ℝ) ≤ P.card*(4*(128*v)) :=
    le_of_not_ge (fun hl => H.clear _ (hd hz)
      ⟨(mem_comparisons.mp (H.good (hd hz))).1,hl⟩)
  have hu := ht.lift_labels he hh
  have h₄ : (F^400)⁻¹*(T.card*(n/(m*F^48):ℝ)) ≤ n*(4*(128*v)) :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.card) (by positivity)))
  change (T.card:ℝ) ≤ v*m*F^450
  have hp : 512 ≤ F^2 := by nlinarith [ht.wide]
  field_simp at h₄
  apply le_trans h₄
  field_simp
  linarith only [hp]

end Scene

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}

section Generic

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
  {T : Finset α} {f : α → β} {d M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def atKey (T : Finset α) (f : α → β) (a : β) := T.filter fun x => f x = a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def frequent (T : Finset α) (f : α → β) (d : ℝ) :=
  T.filter fun x => d ≤ ((atKey T f (f x)).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem frequent_sub (T : Finset α) (f : α → β) (d : ℝ) : frequent T f d ⊆ T :=
  filter_subset ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem frequent_mono {U : Finset α} (hu : U ⊆ T) : frequent U f d ⊆ frequent T f d := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu hx,he.trans (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hu)))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem frequent_card (T : Finset α) (f : α → β) (hd : 0 ≤ d) :
    (T.card:ℝ) ≤ (frequent T f d).card + (T.image f).card*d := by
  let S := frequent T f d
  let B := T \ S
  have hh : (B.card:ℝ) ≤ (T.image f).card*d := by
    have h : B ⊆ T := sdiff_subset
    apply occupancy (Nat.cast_le.mpr (card_le_card (image_mono f h))) hd
    intro x hx
    have ht : ((atKey T f (f x)).card:ℝ) ≤ d :=
      le_of_not_ge fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨h hx,he⟩)
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans ht
  have he : (T.card:ℝ) ≤ (B.card:ℝ)+S.card :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s:=T) (t:=S))
  exact he.trans ((add_le_add hh le_rfl).trans_eq (add_comm ..))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem count_popular {U : Finset β} (h : ∀ y ∈ U, d ≤ ((atKey T f y).card:ℝ)) :
    U.card*d ≤ (T.card:ℝ) := by
  let S := T.filter fun x => f x ∈ U
  have hs : ∀ x ∈ S, f x ∈ U := fun x hx => (mem_filter.mp hx).2
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum h).trans
  apply le_trans _ (Nat.cast_le.mpr (card_le_card (show S ⊆ T from filter_subset ..)))
  rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum]
  exact sum_le_sum fun a ha => Nat.cast_le.mpr (card_le_card fun x hx =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.symm ▸ ha⟩,
      (mem_filter.mp hx).2⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem count_by {I : Finset β} (h : ∀ x ∈ T, f x ∈ I) (hi : (I.card:ℝ) ≤ d)
    (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → (B.card:ℝ) ≤ M) :
    (T.card:ℝ) ≤ d*M := by
  have he : T.image f ⊆ I := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact h x hx
  exact occupancy ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
    ht _ (filter_subset ..) (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem image_by (g : α → γ) (h : ((T.image f).card:ℝ) ≤ d) (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → ((B.image g).card:ℝ) ≤ M) :
    ((T.image g).card:ℝ) ≤ d*M := by
  obtain ⟨U,hu,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=g) (T : Set α) (T.image g)
    (fun _ h => by simpa using h)
  rw [← he,card_image_iff.mpr hi]
  refine count_by (f:=f) (fun x hx => mem_image_of_mem _ (hu hx)) h hm fun B hb hs => ?_
  rw [← card_image_iff.mpr (hi.mono hb)]
  exact ht _ (fun _ h => hu (hb h)) hs

end Generic

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.single (H : Scene P n Z F m i j g A) (hd : D ⊆ A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, stamp i j g (Z^100)⁻¹ z = stamp i j g (Z^100)⁻¹ w)
    (ha : ∀ z ∈ D, ∀ w ∈ D, idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e w) :
    (D.card:ℝ) ≤ 169 := by
  let v := (Z^100)⁻¹
  have hv := H.cluster.tiny
  have hin : Set.InjOn (idAt v (!e)) D := fun _ hz _ hw =>
    H.id_eq (hd hz) (hd hw) (ha _ hz _ hw)
  rw [← card_image_iff.mpr hin]
  apply (cells_few (T:=D) (m:=5) (fun z => endpt (!e) z.1) hv ?_).trans (by norm_num)
  intro z hz w hw
  have h₁ := H.swap (hd hz)
  have h₂ := H.swap (hd hw)
  have ht := tag_near (i ^^ j) hv h₁.unit h₂.unit
    (H.cluster.unit _ (endpt_mem (e:=e) (H.good (hd hz)))) (hs _ hz _ hw)
  rw [h₁.other] at ht
  have he := send_dist (i ^^ j) h₂.unit (endpt e z.1) (endpt e w.1)
  rw [dist_eq_norm,dist_eq_norm,h₂.other] at he
  norm_num
  exact (norm_sub_le_norm_sub_add_norm_sub _ (send (i ^^ j) (switcher i j g w) (endpt e z.1))
    _).trans (by linarith [label_diam hv (ha _ hz _ hw)])

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Stamp := Arc × Label
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def live (i j : Bool) (g : Motion) (v F m : ℝ) (A : Finset Comparison) :=
  frequent A (stamp i j g v) (m/F^1000)

namespace Scene
variable (H : Scene P n Z F m i j g A)
include H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem live_size :
    m^2/F^126 ≤ ((live i j g (Z^100)⁻¹ F m A).card:ℝ) := by
  have ht := H.cluster
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have h₀ := frequent_card A (stamp i j g (Z^100)⁻¹) (by positivity : 0 ≤ m/F^1000)
  have h₁ := H.stamps ht H.scale
  have h₂ : m*F^800*(m/F^1000) ≤ m^2/F^126 := by
    field_simp
    exact one_le_pow₀ (by linarith [ht.wide])
  have h₃ : 2*(m^2/F^126) ≤ m^2/F^125 := by field_simp; linarith [ht.wide]
  unfold live
  linarith only [h₀,H.many,h₂,h₃,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ m/F^1000 by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem per_hue (hd : D ⊆ live i j g (Z^100)⁻¹ F m A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, hue i j g (Z^100)⁻¹ z = hue i j g (Z^100)⁻¹ w) :
    ((D.image (stamp i j g (Z^100)⁻¹)).card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^1500 := by
  let v := (Z^100)⁻¹
  let f := stamp i j g v
  let U := D.image f
  let T := A.filter (fun z => f z ∈ U)
  have he : T ⊆ A := filter_subset ..
  have ht := H.cluster
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hv := factor_pos ht.tiny (i ^^ j)
  have hh (z w) (hz : z ∈ T) (hw : w ∈ T) : hue i j g v z = hue i j g v w := by
    obtain ⟨z',hz',ez⟩ := mem_image.mp (mem_filter.mp hz).2
    obtain ⟨w',hw',ew⟩ := mem_image.mp (mem_filter.mp hw).2
    exact (congrArg Prod.fst ez).symm.trans ((hs _ hz' _ hw').trans (congrArg Prod.fst ew))
  have hc : (T.card:ℝ) ≤ m*F^48*(factor v (i ^^ j)*m*F^450) := by
    apply count_by (f:=idAt v false) (fun _ hz => H.id_mem _ (he hz)) ht.label_cap
      (by change 0 ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450; positivity)
    intro B hB h
    exact H.degree (hB.trans he) (fun _ hz _ hw => hh _ _ (hB hz) (hB hw)) h
  have h₁ : U.card*(m/F^1000) ≤ (T.card:ℝ) := by
    apply count_popular (f:=f)
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    apply (mem_filter.mp (hd hz)).2.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    have h₀ : f w ∈ U := mem_image.mpr ⟨z,hz,he.symm⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,h₀⟩,he⟩
  apply le_of_mul_le_mul_right _ (show 0 < m/F^1000 by positivity)
  apply (h₁.trans hc).trans
  have hv' : 0 < factor v (i ^^ j) := hv
  change _ ≤ factor v (i ^^ j)*m*F^1500*(m/F^1000)
  field_simp
  exact one_le_pow₀ (by linarith [ht.wide])

end Scene

end Erdos89.Spatial

end
end


/- ForkRadius -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Fork := Comparison × Comparison

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def baseKey (i j : Bool) (g : Motion) (v : ℝ) (z : Comparison) :=
  (idAt v false z,hue i j g v z)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def forks (i j : Bool) (g : Motion) (v F m : ℝ) (A : Finset Comparison) :=
  comparisons (live i j g v F m A) (baseKey i j g v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ends (v : ℝ) (d : Fork) := (idAt v true d.1,idAt v true d.2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def diff (v : ℝ) (d : Fork) := (ends v d).1 - (ends v d).2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def grouping (i j : Bool) (g : Motion) (v : ℝ) (d : Fork) :=
  (stamp i j g v d.1,stamp i j g v d.2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def key (i j : Bool) (g : Motion) (v : ℝ) (d : Fork) :=
  (grouping i j g v d,diff v d)

variable {T : Finset Fork} {d d' : Fork}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fork_in (h : d ∈ forks i j g v F m A) :
    d.1 ∈ A ∧ d.2 ∈ A ∧ idAt v false d.1 = idAt v false d.2 ∧
    hue i j g v d.1 = hue i j g v d.2 := by
  obtain ⟨h₁,h₂,he⟩ := mem_comparisons.mp h
  exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,Prod.mk.inj he⟩

namespace Scene
variable (H : Scene P n Z F m i j g A)
include H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fork_lower :
    factor (Z^100)⁻¹ (i ^^ j)*m^3/F^301 ≤ ((forks i j g (Z^100)⁻¹ F m A).card:ℝ) := by
  let v := (Z^100)⁻¹
  let b' := factor v (i ^^ j)
  let U := live i j g v F m A
  let L := labels P v
  let C := A.image (hue i j g v)
  let T := forks i j g v F m A
  have ht := H.cluster
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hb : 0 < b' := factor_pos ht.tiny _
  have he : (U.card:ℝ)^2 ≤ (L.card:ℝ)*C.card*T.card := by
    have hh : ∀ z ∈ U, baseKey i j g v z ∈ L ×ˢ C := fun z hz =>
      mem_product.mpr ⟨H.id_mem _ (mem_filter.mp hz).1,mem_image_of_mem _ (mem_filter.mp hz).1⟩
    have h := comparisons_cs hh
    rw [card_product] at h
    exact_mod_cast h
  have ha : (m^2/F^126)^2 ≤ m*F^48*(44/b')*T.card := by
    apply (pow_le_pow_left₀ (by positivity) H.live_size 2).trans
    apply he.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul ht.label_cap H.hue_count
      (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < m*F^48*(44/b') by positivity)
  apply le_trans _ ha
  change m*F^48*(44/b')*(b'*m^3/F^301) ≤ _
  field_simp
  linarith [ht.wide]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem group_bound (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A) :
    ((T.image (grouping i j g (Z^100)⁻¹)).card:ℝ) ≤
      factor (Z^100)⁻¹ (i ^^ j)*m^2*F^2300 := by
  let v := (Z^100)⁻¹
  let f := stamp i j g v
  let q := factor v (i ^^ j)
  have ht := H.cluster
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hq : 0 < q := factor_pos ht.tiny _
  have he : ((T.image fun d => f d.1).card:ℝ) ≤ m*F^800 := by
    apply le_trans _ (H.stamps ht H.scale)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨d,h,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (fork_in (hd h)).1
  apply (image_by (grouping i j g v) he (by positivity : 0 ≤ q*m*F^1500) ?_).trans
  · change _ ≤ q*m^2*F^2300; exact le_of_eq (by ring)
  intro D hD hh
  rw [show D.image (grouping i j g v) = D.image (fun d => (f d.1,f d.2)) from rfl]
  have hi : Set.InjOn (Prod.snd : Stamp × Stamp → Stamp) (D.image (fun d => (f d.1,f d.2))) := by
    intro p hp a ha h
    obtain ⟨d,h₁,rfl⟩ := mem_image.mp hp
    obtain ⟨d',h₂,rfl⟩ := mem_image.mp ha
    exact Prod.ext (hh d h₁ d' h₂) h
  rw [← card_image_iff.mpr hi,image_image]
  change ((D.image (f ∘ Prod.snd)).card:ℝ) ≤ _
  rw [← image_image]
  apply H.per_hue
  · intro z hz
    obtain ⟨d,h,rfl⟩ := mem_image.mp hz
    exact (mem_comparisons.mp (hd (hD h))).2.1
  intro z hz w hw
  obtain ⟨d,h,rfl⟩ := mem_image.mp hz
  obtain ⟨d',h',rfl⟩ := mem_image.mp hw
  exact (fork_in (hd (hD h))).2.2.2.symm.trans ((congrArg Prod.fst (hh d h d' h')).trans
    (fork_in (hd (hD h'))).2.2.2)

end Scene

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}

variable {T : Finset Fork} {d d' : Fork}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem delta_count {α : Type*} {T : Finset α} (x y : α → ℂ)
    (hv : 0 < v) {k : ℕ} (he : ∀ i ∈ T, ∀ j ∈ T, ‖(x i-y i)-(x j-y j)‖ ≤ k*v) :
    ((T.image fun i => label v (x i) - label v (y i)).card:ℝ) ≤ (2*((k:ℝ)+2)+1)^2 := by
  suffices hh : ((T.image fun i => label v (x i) - label v (y i)).card:ℝ)
      ≤ gridCount Bool (k+2) by simpa [gridCount] using hh
  apply grid_card
  intro a ha b hb p
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [← Pi.sub_apply,show label v (x i)-label v (y i)-(label v (x j)-label v (y j)) =
    label v (x i)+label v (y j)-(label v (x j)+label v (y i)) by abel,Pi.sub_apply]
  apply (Axes.plane.sum_gap ..).trans
  rw [← smul_add,← smul_add,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hv,
    Nat.cast_add,Nat.cast_ofNat]
  gcongr
  rw [inv_mul_le_iff₀ hv,mul_comm,show x i+y j-(x j+y i) = x i-y i-(x j-y j) by ring]
  exact he i hi j hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def spanY (d : Fork) := d.1.1.2 - d.2.1.2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def spanV (i j : Bool) (g : Motion) (d : Fork) :=
  (switcher i j g d.1).v - (switcher i j g d.2).v

namespace Scene

variable (H : Scene P n Z F m i j g A)
include H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem almost (h : d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ‖spanY d - spanV i j g d‖ ≤ 3*(Z^100)⁻¹ := by
  obtain ⟨h₁,h₂,he,h₃⟩ := fork_in h
  let v := (Z^100)⁻¹
  have ha := H.swap h₁
  have hb := H.swap h₂
  have hv := H.cluster.tiny
  have ht := arc_diam hv ha.unit hb.unit h₃
  have hx : ‖d.1.1.1-d.2.1.1‖ ≤ 2*v := label_diam hv he
  have hp : ‖d.2.1.1‖ ≤ 1 := H.cluster.unit _ (endpt_mem (e:=false) (H.good h₂))
  let a := switcher i j g d.1
  let b := switcher i j g d.2
  let t := i ^^ j
  have e : spanY d - spanV i j g d =
      a.u*twist t (d.1.1.1-d.2.1.1) + (a.u-b.u)*twist t d.2.1.1 := by
    unfold spanY spanV a b t
    rw [← ha.left,← hb.left,twist_sub]
    unfold send act; ring
  rw [e]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,twist_norm,twist_norm,show ‖a.u‖ = 1 from ha.unit]
  have he' : ‖a.u-b.u‖*‖d.2.1.1‖ ≤ v :=
    (mul_le_of_le_one_right (norm_nonneg _) hp).trans ht
  change _ ≤ 3*v
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem group_diam (hd : d ∈ forks i j g (Z^100)⁻¹ F m A)
    (hd' : d' ∈ forks i j g (Z^100)⁻¹ F m A)
    (he : grouping i j g (Z^100)⁻¹ d = grouping i j g (Z^100)⁻¹ d') :
    ‖spanY d-spanY d'‖ ≤ 10*(Z^100)⁻¹ := by
  let v := (Z^100)⁻¹
  let f := switcher i j g
  let s := spanV i j g
  have h₁ : ‖(f d.1).v-(f d'.1).v‖ ≤ 2*v :=
    label_diam H.cluster.tiny (congrArg (fun p => p.1.2) he)
  have h₂ : ‖(f d.2).v-(f d'.2).v‖ ≤ 2*v :=
    label_diam H.cluster.tiny (congrArg (fun p => p.2.2) he)
  have hh : ‖s d-s d'‖ ≤ 4*v := by
    rw [show s d-s d' = ((f d.1).v-(f d'.1).v)-((f d.2).v-(f d'.2).v) by
      unfold s spanV f; ring]
    exact (norm_sub_le ..).trans (by linarith)
  change _ ≤ 10*v
  have ha : ‖spanY d-s d‖ ≤ 3*v := H.almost hd
  have hb : ‖spanY d'-s d'‖ ≤ 3*v := H.almost hd'
  linarith [norm_sub_le_norm_sub_add_norm_sub (spanY d) (s d) (spanY d'),
    norm_sub_le_norm_sub_add_norm_sub (s d) (s d') (spanY d'),norm_sub_rev (s d') (spanY d')]

end Scene

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}

variable {T : Finset Fork} {d d' : Fork}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.key_bound (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A) :
    ((T.image (key i j g (Z^100)⁻¹)).card:ℝ) ≤
      factor (Z^100)⁻¹ (i ^^ j)*m^2*F^2302 := by
  let v := (Z^100)⁻¹
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  let c := factor v (i ^^ j)
  have hc : 0 < c := factor_pos ht.tiny _
  apply (image_by (key i j g v) (H.group_bound hd) (by norm_num : (0:ℝ) ≤ 625) ?_).trans
  · change c*m^2*F^2300*625 ≤ c*m^2*F^2302
    field_simp
    nlinarith [ht.wide]
  intro B hb hh
  have hi : Set.InjOn (Prod.snd : (Stamp × Stamp) × Label → Label)
      (B.image (key i j g v)) := by
    intro a ha l hl he
    obtain ⟨d,h,rfl⟩ := mem_image.mp ha
    obtain ⟨d',h',rfl⟩ := mem_image.mp hl
    exact Prod.ext (hh d h d' h') he
  rw [← card_image_iff.mpr hi,image_image]
  apply (delta_count (T:=B) (k:=10) (fun d => d.1.1.2) (fun d => d.2.1.2) ht.tiny ?_).trans
    (by norm_num)
  intro d h d' h'
  norm_num
  exact H.group_diam (hd (hb h)) (hd (hb h')) (hh _ h _ h')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def turnClass (i j : Bool) (g : Motion) (v : ℝ) (d : Fork) := hue i j g v d.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def targetId (v : ℝ) (d : Fork) := idAt v true d.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.fork_inj (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d') :
    Set.InjOn (Prod.fst : Fork → Comparison) T := by
  intro d h d' h' hh
  obtain ⟨_,h₂,h₃,_⟩ := fork_in (hd h)
  obtain ⟨_,h₂',h₃',_⟩ := fork_in (hd h')
  exact Prod.ext hh (H.id_eq h₂ h₂'
    (h₃.symm.trans ((congrArg (idAt (Z^100)⁻¹ false) hh).trans h₃'))
    (congrArg Prod.snd (he d h d' h')))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.pair_bound (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d')
    (hh : ∀ d ∈ T, ∀ d' ∈ T, turnClass i j g (Z^100)⁻¹ d = turnClass i j g (Z^100)⁻¹ d') :
    (T.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450 := by
  rw [← card_image_iff.mpr (H.fork_inj hd he)]
  apply H.degree (e:=true)
  · rintro z hz
    obtain ⟨d,h,rfl⟩ := mem_image.mp hz
    exact (fork_in (hd h)).1
  · intro x hx y hy
    obtain ⟨d,h,rfl⟩ := mem_image.mp hx
    obtain ⟨d',h',rfl⟩ := mem_image.mp hy
    exact hh d h d' h'
  intro x hx y hy
  obtain ⟨d,h,rfl⟩ := mem_image.mp hx
  obtain ⟨d',h',rfl⟩ := mem_image.mp hy
  exact congrArg Prod.fst (he d h d' h')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.repeat_bound (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d')
    (hh : ∀ d ∈ T, ∀ d' ∈ T, key i j g (Z^100)⁻¹ d = key i j g (Z^100)⁻¹ d') :
    (T.card:ℝ) ≤ 169 := by
  rw [← card_image_iff.mpr (H.fork_inj hd he)]
  apply H.single (e:=true)
  · rintro z hz
    obtain ⟨d,h,rfl⟩ := mem_image.mp hz
    exact (fork_in (hd h)).1
  · intro x hx y hy
    obtain ⟨d,h,rfl⟩ := mem_image.mp hx
    obtain ⟨d',h',rfl⟩ := mem_image.mp hy
    exact congrArg (fun p => p.1.1) (hh d h d' h')
  intro x hx y hy
  obtain ⟨d,h,rfl⟩ := mem_image.mp hx
  obtain ⟨d',h',rfl⟩ := mem_image.mp hy
  exact congrArg Prod.fst (he d h d' h')

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}

variable {T : Finset Fork} {d d' : Fork}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.span_error (H : Scene P n Z F m i j g A)
    (hd : d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ‖residual (i ^^ j) (switcher i j g d.1).u (spanY d)‖ ≤ 6*(Z^100)⁻¹ := by
  let v := (Z^100)⁻¹
  let f := switcher i j g
  let t := i ^^ j
  have ht := H.cluster
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fork_in hd
  have ha := H.swap h₁
  have hb := H.swap h₂
  have hp : ‖vec d.2.1‖ ≤ 2 := by
    rw [norm_vec]
    exact seg_short ht.unit (mem_product.mpr
      ⟨endpt_mem (e:=false) (H.good h₂),endpt_mem (e:=true) (H.good h₂)⟩)
  have hh : ‖residual t (f d.1).u (vec d.2.1)‖ ≤ 2*v := by
    have h := res_change (t:=i ^^ j) (arc_diam ht.tiny ha.unit hb.unit h₄) hp ht.tiny
    rwa [hb.res,norm_zero,zero_add] at h
  have hc : ‖spanY d - (vec d.1.1 - vec d.2.1)‖ ≤ 2*v := by
    rw [show spanY d - (vec d.1.1 - vec d.2.1) = d.1.1.1 - d.2.1.1 by unfold spanY vec; ring]
    exact label_diam ht.tiny h₃
  apply (residual_lip ha.unit (i ^^ j) (spanY d) (vec d.1.1 - vec d.2.1)).trans
  rw [residual_add,ha.res,zero_sub,norm_neg]
  change ‖residual t (f d.1).u (vec d.2.1)‖ + _ ≤ 6*v
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ends_near (hv : 0 < v) (he : ends v d = bothLabels v (x,y)) :
    ‖x-y-spanY d‖ ≤ 4*v := by
  have h₁ : ‖d.1.1.2-x‖ ≤ 2*v := label_diam hv (congrArg Prod.fst he)
  have h₂ : ‖d.2.1.2-y‖ ≤ 2*v := label_diam hv (congrArg Prod.snd he)
  rw [norm_sub_rev,show spanY d - (x-y) = (d.1.1.2-x)-(d.2.1.2-y) by unfold spanY; ring]
  exact (norm_sub_le ..).trans (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.fork_radius (H : Scene P n Z F m i j g A)
    (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ (x,y))
    (hxy : ‖x-y‖ ≤ 2) :
    (T.card:ℝ) ≤ (500/(max (Z^100)⁻¹ ‖x-y‖)) *
      (factor (Z^100)⁻¹ (i ^^ j)*m*F^450) := by
  let v := (Z^100)⁻¹
  let f (d : Fork) := (switcher i j g d.1).u
  let t := i ^^ j
  let r := max v ‖x-y‖
  have ht := H.cluster
  have hv : 0 < v := ht.tiny
  have hr : 0 < r := hv.trans_le (le_max_left ..)
  have hh (d) (h : d ∈ T) : ‖f d‖ = 1 := (H.swap (fork_in (hd h)).1).unit
  have hb (d) (h : d ∈ T) : ‖residual t (f d) (x-y)‖ ≤ 14*v := by
    apply (residual_lip (hh d h) t (x-y) (spanY d)).trans
    have h₁ : ‖residual t (f d) (spanY d)‖ ≤ 6*v := H.span_error (hd h)
    have h₂ : ‖x-y-spanY d‖ ≤ 4*v := ends_near hv (he d h)
    linarith
  have ha : ((T.image (turnClass i j g v)).card:ℝ) ≤ 500/r := by
    apply (arc_size (T:=T) f hv (by positivity : 0 ≤ 28/r) ?_).trans
    · have hr' : r ≤ 2 := max_le (ht.disk.trans (by norm_num)) hxy
      field_simp
      linarith
    intro d h d' h'
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    unfold r
    rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
    apply max_le
    · have hle : ‖f d-f d'‖ ≤ 2 :=
        (norm_sub_le ..).trans (by rw [hh d h,hh d' h']; norm_num)
      exact mul_le_mul_of_nonneg_right (hle.trans (by norm_num)) hv.le
    exact (residual_gap t _).trans (by linarith [hb d h,hb d' h'])
  have := factor_pos hv t
  have := ht.Fpos
  have := one_pos.trans_le ht.min
  apply count_by (f:=turnClass i j g v) (fun _ h => mem_image_of_mem _ h) ha
    (by change 0 ≤ factor v t*m*F^450; positivity)
  exact fun _ hs hh => H.pair_bound (hs.trans hd)
    (fun _ h _ h' => (he _ (hs h)).trans (he _ (hs h')).symm) hh

end Erdos89.Spatial

end
end
