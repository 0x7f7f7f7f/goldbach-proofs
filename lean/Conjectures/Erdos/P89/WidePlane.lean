import Mathlib
import Conjectures.Erdos.P89.Angles
import Conjectures.Erdos.P89.Chart

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- WidePlane -/
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Board := Bool → ℝ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pack : ℂ →ₗ[ℝ] Board where
  toFun x j := if j then x.re else x.im
  map_add' x y := by ext i; cases i <;> simp
  map_smul' r x := by ext i; cases i <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def unpack : Board →ₗ[ℝ] ℂ where
  toFun x := x true + x false * Complex.I
  map_add' x y := by simp; ring
  map_smul' r x := by simp [Complex.real_smul]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem unpack_pack (x : ℂ) : unpack (pack x) = x := by
  simp [pack,unpack]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem pack_unpack (x : Board) : pack (unpack x) = x := by
  ext i; cases i <;> simp [pack,unpack]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pack_le (x : ℂ) : ‖pack x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  cases i
  · exact Complex.abs_im_le_norm x
  · exact Complex.abs_re_le_norm x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unpack_le (x : Board) : ‖unpack x‖ ≤ 2*‖x‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  simpa [unpack] using add_le_add (norm_le_pi_norm x true) (norm_le_pi_norm x false)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem via_unpack (x : Board) : ‖x‖ ≤ ‖unpack x‖ := by
  simpa using pack_le (unpack x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def turn (c : ℂ) : Module.End ℝ Board where
  toFun x := pack (c * unpack x)
  map_add' x y := by rw [map_add,mul_add,map_add]
  map_smul' r x := by rw [map_smul,mul_smul_comm,map_smul]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem unpack_turn (c : ℂ) (x : Board) : unpack (turn c x) = c * unpack x :=
  unpack_pack _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem turn_le (c : ℂ) (x : Board) : ‖turn c x‖ ≤ 2*‖c‖*‖x‖ := by
  apply (via_unpack _).trans
  rw [unpack_turn,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left (unpack_le x) (norm_nonneg c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem turn_sub (c d : ℂ) : turn c - turn d = turn (c-d) := by
  apply LinearMap.ext
  intro x
  change pack (c*unpack x) - pack (d*unpack x) = pack ((c-d)*unpack x)
  rw [sub_mul,map_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem turn_spectrum (c d : ℂ) :
    Spectrum (turn c - turn d) (fun _ : Unit => unpack) (fun _ => c-d) where
  separates x y h := by simpa using congrArg pack (h ())
  intertwine _ x := by rw [turn_sub,unpack_turn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def point : Label →+ ℂ := unpack.toAddMonoidHom.comp (corner Bool)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem stamp_plane (T : ℝ) (x : ℂ) :
    stamps pack T x = label (exp T)⁻¹ x := by
  ext i
  cases i <;> simp [stamps,dilate,label,Axes.plane,Axes.cell,Axes.realAxes,pack,-Complex.ofReal_exp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem point_error (hv : 0 < v) (x : ℂ) :
    ‖v⁻¹ • x - point (label v x)‖ ≤ 2 := by
  have h := unpack_le (dilate pack (log v⁻¹) x -
    corner Bool (stamps pack (log v⁻¹) x))
  apply le_trans _ (h.trans (show 2 * ‖dilate pack (log v⁻¹) x -
    corner Bool (stamps pack (log v⁻¹) x)‖ ≤ 2 by
      linarith [corner_bound pack (log v⁻¹) x]))
  rw [stamp_plane,dilate,exp_log (by positivity),inv_inv,map_sub,map_smul,unpack_pack]
  exact le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem point_delta (hv : 0 < v) (x y : ℂ) :
    ‖point (label v x - label v y) - v⁻¹ • (x-y)‖ ≤ 4 := by
  rw [norm_sub_rev,map_sub,smul_sub,sub_sub_sub_comm]
  exact (norm_sub_le ..).trans (by linarith [point_error hv x,point_error hv y])

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def relative (i : Bool) (g h : Motion) := twist i (g.u/h.u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem relative_norm (i : Bool) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1) :
    ‖relative i g h‖ = 1 := by simp [relative,twist_norm,hg,hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem relative_gap (i : Bool) (g : Motion) (hh : ‖h.u‖ = 1) :
    ‖1-relative i g h‖ = ‖g.u-h.u‖ := by
  have hh' : h.u ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  rw [norm_sub_rev,relative,show (1:ℂ) = twist i 1 by cases i <;> simp [twist],
    ← twist_sub,twist_norm,div_sub_one hh',norm_div,hh,div_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem linear_error (hv : 0 < v) (hg : ‖g.u‖ = 1) (i : Bool) (x y : ℂ) :
    ‖g.u * twist i (point (label v x - label v y)) -
      point (label v (send i g x) - label v (send i g y))‖ ≤ 8 := by
  have he : v⁻¹ • (send i g x - send i g y) = g.u * twist i (v⁻¹ • (x-y)) := by
    rw [send_sub,← mul_smul_comm]
    cases i <;> simp [twist]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (v⁻¹ • (send i g x - send i g y)) _).trans
  rw [show (8:ℝ) = 4+4 by norm_num]
  apply add_le_add
  · rw [he,← mul_sub,norm_mul,hg,one_mul,← twist_sub,twist_norm]
    exact point_delta hv x y
  · rw [norm_sub_rev]; exact point_delta hv _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem aligned (hv : 0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1) {x' y' : ℂ}
    (he : label v (send i g x) - label v (send i h x') =
      label v (send i g y) - label v (send i h y')) :
    ‖turn (relative i g h) (corner Bool (label v x - label v y)) -
      corner Bool (label v x' - label v y')‖ ≤ 16 := by
  have hh' : h.u ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  apply (via_unpack _).trans
  rw [map_sub,unpack_turn]
  let A := point (label v x - label v y)
  let B := point (label v x' - label v y')
  change ‖relative i g h * A - B‖ ≤ 16
  have htw : relative i g h * A = twist i ((g.u/h.u) * twist i A) := by
    cases i <;> simp [relative,twist]
  rw [htw,← twist_twice i B,← twist_sub,twist_norm,div_mul_eq_mul_div,div_sub' hh',
    norm_div,hh,div_one]
  have he' : label v (send i g x) - label v (send i g y) =
      label v (send i h x') - label v (send i h y') := by
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm,he,sub_self]
  have h₁ := linear_error hv hg i x y
  have h₂ := linear_error hv hh i x' y'
  rw [he'] at h₁
  apply (norm_sub_le_norm_sub_add_norm_sub _ (point (label v (send i h x') -
    label v (send i h y'))) _).trans
  rw [norm_sub_rev (point _)]
  exact le_trans (add_le_add h₁ h₂) (by norm_num)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem popular_fiber {α β : Type*} [DecidableEq β] {D : Finset α}
    {J : Finset β} {f : α → β} {r d : ℝ} (hf : ∀ a ∈ D, f a ∈ J)
    (hd : 0 < d) (hj : (J.card:ℝ) ≤ d) (hr : 0 ≤ r) (hs : r*d ≤ D.card) :
    ∃ E ⊆ D, r ≤ E.card ∧ ∀ x ∈ E, ∀ y ∈ E, f x = f y := by
  obtain h|⟨j,hj'⟩ := J.eq_empty_or_nonempty
  · have he : D = ∅ := eq_empty_of_forall_notMem fun a ha => by simpa [h] using hf a ha
    refine ⟨D,Subset.rfl,?_,?_⟩
    · rw [he,card_empty,Nat.cast_zero] at hs ⊢
      exact nonpos_of_mul_nonpos_left hs hd
    · simp [he]
  have he : ∑ _ ∈ J, r ≤ ∑ j ∈ J, ((D.filter fun x => f x = j).card:ℝ) := by
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← card_eq_sum_card_fiberwise hf,mul_comm]
    exact le_trans (by gcongr) hs
  obtain ⟨j,hj,h⟩ := exists_le_of_sum_le ⟨j,hj'⟩ he
  exact ⟨_,filter_subset ..,h,fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem AnglePair.self_hit (H : AnglePair P Z F m u X Y i g h)
    (hv : 0 < (Z^100)⁻¹) (hf : 100 ≤ F) (hm : 0 < m) :
    ∃ B ⊆ X ∩ labels P (Z^100)⁻¹, m/F^250000 ≤ B.card ∧
      ∀ a ∈ B, ∀ b ∈ B, ∃ d ∈ (X ∩ labels P (Z^100)⁻¹) - (X ∩ labels P (Z^100)⁻¹),
        ‖turn (relative i g h) (corner Bool (a-b)) - corner Bool d‖ ≤ 16 := by
  let v := (Z^100)⁻¹
  let U := matched P v i g X Y
  let V := matched P v i h X Y
  choose! f hf' hf₁ hf₂ using fun a (ha : a ∈ U) => (mem_filter.mp ha).2
  choose! k hk' hk₁ hk₂ using fun a (ha : a ∈ V) => (mem_filter.mp ha).2
  let code (p : Label × Label) := label v (send i g (f p.1)) - label v (send i h (k p.2))
  have hf₀ : 0 < F := by linarith
  have ha (p) (hp : p ∈ U ×ˢ V) : code p ∈ Y-Y :=
    sub_mem_sub (hf₂ _ (mem_product.mp hp).1) (hk₂ _ (mem_product.mp hp).2)
  have hs : m/F^240000*(m*F^140000) ≤ ((U ×ˢ V).card:ℝ) := by
    rw [card_product,Nat.cast_mul]
    apply le_trans _ (mul_le_mul H.hit H.hit' (by positivity) (by positivity))
    exact le_of_eq (by field_simp)
  obtain ⟨E,he,hE,hi⟩ := popular_fiber ha (by positivity) H.right.2 (by positivity) hs
  let W := X ∩ labels P v
  have hw (p) (hp : p ∈ E) : p.1 ∈ W ∧ p.2 ∈ W := by
    obtain ⟨hu,hv⟩ := mem_product.mp (he hp)
    exact ⟨mem_inter.mpr ⟨(mem_filter.mp hu).1,mem_image.mpr ⟨_,hf' _ hu,hf₁ _ hu⟩⟩,
      mem_inter.mpr ⟨(mem_filter.mp hv).1,mem_image.mpr ⟨_,hk' _ hv,hk₁ _ hv⟩⟩⟩
  refine ⟨E.image Prod.fst, image_subset_iff.mpr (fun p hp => (hw p hp).1),?_,?_⟩
  · have hb : (E.card:ℝ) ≤ ((E.image Prod.fst).card:ℝ)*49 := by
      apply count_by (f:=Prod.fst) (fun _ h => mem_image_of_mem _ h) le_rfl (by norm_num)
      intro B hB hconst
      have h₁ (p) (hp : p ∈ B) := (mem_product.mp (he (hB hp))).2
      have hd : ((B.image (fun p => label v (k p.2))).card:ℝ) ≤ 49 := by
        have h₀ := cells_few (T:=B) (m:=2) (fun p => k p.2) hv
        apply le_trans (h₀ ?_) (by norm_num)
        intro p hp t ht
        have e := hi p (hB hp) t (hB ht)
        unfold code at e
        rw [hconst _ hp _ ht,sub_right_inj] at e
        have hl := label_diam hv e
        rwa [← dist_eq_norm,send_dist i H.second,dist_eq_norm] at hl
      have hj : Set.InjOn (fun p : Label × Label => label v (k p.2)) B := by
        intro p hp t ht ht'
        dsimp only at ht'
        rw [hk₁ _ (h₁ p hp),hk₁ _ (h₁ t ht)] at ht'
        exact Prod.ext (hconst _ hp _ ht) ht'
      rwa [card_image_iff.mpr hj] at hd
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 49 by norm_num)
    refine le_trans ?_ (hE.trans hb)
    have hF : 49 ≤ F^10000 := by
      apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ F by linarith) (show 1 ≤ 10000 by decide))
      rw [pow_one]; linarith
    apply le_trans (mul_le_mul_of_nonneg_left hF (show 0 ≤ m/F^250000 by positivity))
    exact le_of_eq (by field_simp)
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    refine ⟨p.2-t.2,sub_mem_sub (hw p hp).2 (hw t ht).2,?_⟩
    have hp' := mem_product.mp (he hp)
    have ht' := mem_product.mp (he ht)
    have hz := aligned (i:=i) (x:=f p.1) (y:=f t.1) (x':=k p.2) (y':=k t.2)
      hv H.first H.second (hi p hp t ht)
    rwa [hf₁ _ hp'.1,hf₁ _ ht'.1,hk₁ _ hp'.2,hk₁ _ ht'.2] at hz

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rect_decomp (x : ℂ) : pack x = x.re • pack 1 + x.im • pack Complex.I := by
  rw [← map_smul,← map_smul,← map_add]
  simp [Complex.real_smul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extract_axis (f : Board →L[ℝ] ℝ) (hf : ‖f‖ = 1) :
    ∃ l : ℂ → ℝ, (∀ x, |l x| ≤ ‖x‖) ∧
      ∀ x y, ‖x-y‖ ≤ 2*|f (pack x) - f (pack y)| + 3*|l x-l y| := by
  let a := f (pack 1)
  let b := f (pack Complex.I)
  have h (x : ℂ) : f (pack x) = x.re*a + x.im*b := by
    rw [rect_decomp,map_add,map_smul,map_smul]; rfl
  have hb : |b| ≤ 1 := by
    apply (f.le_opNorm _).trans
    rw [hf,one_mul]; exact (pack_le _).trans Complex.norm_I.le
  have ha : |a| ≤ 1 := by
    apply (f.le_opNorm _).trans
    rw [hf,one_mul]; exact (pack_le _).trans (norm_one ..).le
  have hn : 1 ≤ |a| + |b| := by
    rw [← hf]
    apply f.opNorm_le_bound (by positivity)
    intro x
    have he := h (unpack x)
    rw [pack_unpack] at he
    rw [Real.norm_eq_abs,he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,add_mul,mul_comm |a|,mul_comm |b|]
    have h₁ : |(unpack x).re| ≤ ‖x‖ := by simpa [unpack] using norm_le_pi_norm x true
    have h₂ : |(unpack x).im| ≤ ‖x‖ := by simpa [unpack] using norm_le_pi_norm x false
    gcongr
  by_cases h₁ : 1/2 ≤ |a|
  · refine ⟨Complex.im, Complex.abs_im_le_norm, fun x y => ?_⟩
    rw [← map_sub,← map_sub,← Complex.sub_im,h]
    set z := x-y
    have hh := abs_sub (z.re*a+z.im*b) (z.im*b)
    rw [add_sub_cancel_right,abs_mul,abs_mul] at hh
    nlinarith [Complex.norm_le_abs_re_add_abs_im z,abs_nonneg z.re,abs_nonneg z.im]
  · refine ⟨Complex.re, Complex.abs_re_le_norm, fun x y => ?_⟩
    rw [← map_sub,← map_sub,← Complex.sub_re,h]
    set z := x-y
    have hh := abs_sub (z.re*a+z.im*b) (z.re*a)
    rw [add_sub_cancel_left,abs_mul,abs_mul] at hh
    have h₂ : 1/2 ≤ |b| := by linarith
    nlinarith [Complex.norm_le_abs_re_add_abs_im z,abs_nonneg z.re,abs_nonneg z.im]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip_count (hu : 0 < u) (hu' : u ≤ 1) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hd : ∀ x, ((disk P x (20*u)).card:ℝ) ≤ M) (hm : 0 ≤ M)
    {T : Finset ℂ} (hT : T ⊆ P) {l : Board →L[ℝ] ℝ} (hl : ‖l‖ = 1)
    (hsmall : ∀ x ∈ T, ∀ y ∈ T, |l (pack x) - l (pack y)| ≤ 8*u) :
    (T.card:ℝ) ≤ 7/u*M := by
  obtain ⟨f,hf,he⟩ := extract_axis l hl
  let idx (x) := ⌊f x/u⌋
  have hh (x) (hx : x ∈ T) : -1/u-1 ≤ (idx x:ℝ) ∧ (idx x:ℝ) ≤ 1/u := by
    have ht := abs_le.mp ((hf x).trans (hp _ (hT hx)))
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
  refine mem_filter.mpr ⟨hT hy,(he y x).trans ?_⟩
  have hgap : |f y - f x| ≤ u := by
    have h₁ := Int.floor_le (f y/u)
    have h₂ := Int.lt_floor_add_one (f y/u)
    unfold idx at hi
    rw [hi] at h₁ h₂
    rw [abs_le]
    have h₃ := Int.floor_le (f x/u)
    have h₄ := Int.lt_floor_add_one (f x/u)
    constructor <;> linarith [(le_div_iff₀ hu).mp h₁,(div_lt_iff₀ hu).mp h₂,
      (le_div_iff₀ hu).mp h₃,(div_lt_iff₀ hu).mp h₄]
  linarith [hsmall y hy x hx]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem strip_gap {f : Board →L[ℝ] ℝ} (hf : ‖f‖ = 1)
    (he : exp (-T) ≤ u)
    (ha : label (exp T)⁻¹ x = a') (hb : label (exp T)⁻¹ y = b')
    (hd : |f (corner Bool a') - f (corner Bool b')| ≤ 4 * exp T * u) :
    |f (pack x) - f (pack y)| ≤ 8*u := by
  have hx := corner_bound pack T x
  have hy := corner_bound pack T y
  rw [stamp_plane,ha] at hx
  rw [stamp_plane,hb] at hy
  have h₁ := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h₂ := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  rw [hf,one_mul,Real.norm_eq_abs,dilate,map_sub,map_smul,smul_eq_mul] at h₁ h₂
  have h₃ : 1 ≤ exp T * u := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)] at he
    rwa [mul_comm]
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₁
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₂
  obtain ⟨h₈,h₉⟩ := abs_le.mp hd
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [← abs_of_pos (exp_pos T),← abs_mul,abs_of_pos (exp_pos T),abs_le]
  constructor <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.strips (ht : Cluster P n Z F m) (he : exp T = Z^100)
    (hu : exp (-T) ≤ u) (hu' : u ≤ 1)
    (hX : X ⊆ labels P (Z^100)⁻¹) {f : Board →L[ℝ] ℝ} (hf : ‖f‖ = 1)
    (hd : ∀ a ∈ X, ∀ b ∈ X, |f (corner Bool a) - f (corner Bool b)| ≤ 4 * exp T * u) :
    (X.card:ℝ) ≤ 2800 * m * F^49 * u^(0.75:ℝ) := by
  let E := P.filter fun x => label (Z^100)⁻¹ x ∈ X
  have hu₀ := (exp_pos _).trans_le hu
  have hv : (Z^100)⁻¹ ≤ u := by rwa [exp_neg,he] at hu
  have h₁ := ht.lift_labels (E:=E) hX (fun x hx hl => mem_filter.mpr ⟨hx,hl⟩)
  have h₂ (x) : ((disk P x (20*u)).card:ℝ) ≤ n*F*(400*u^(1.75:ℝ)) := by
    apply (ht.spread _ _ (by linarith : (Z^100)⁻¹ ≤ 20*u)).trans
    rw [Real.mul_rpow (by norm_num) hu₀.le]
    have hh : (20:ℝ)^(1.75:ℝ) ≤ 400 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
        (by norm_num)
    have := ht.Fpos
    gcongr
  have h₃ : E ⊆ P := filter_subset ..
  have h₄ := ht.Fpos
  have h₅ := strip_count hu₀ hu' ht.unit h₂ (by positivity) h₃ hf
    (fun x hx y hy => strip_gap hf hu (by rw [he]) (by rw [he])
      (hd _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2))
  have hn := ht.npos
  have hm := one_pos.trans_le ht.min
  apply le_of_mul_le_mul_right _ (show 0 < n/(m*F^48) by positivity)
  apply (h₁.trans h₅).trans_eq
  rw [show (1.75:ℝ) = 0.75+1 by norm_num,Real.rpow_add_one hu₀.ne']
  field_simp; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.broad (ht : Cluster P n Z F m) (he : exp T = Z^100)
    (hu : exp (-T) ≤ u) (hu' : u ≤ 1) (hX : X ⊆ labels P (Z^100)⁻¹)
    (h : w*(2800*m*F^49*u^(0.75:ℝ)) < X.card) :
    Wide X (corner Bool) w (2*(exp T*u)) := by
  intro f hf B hB
  by_contra! h₀
  choose! k hk hk' using h₀
  have hu₀ := (exp_pos _).trans_le hu
  have hm := one_pos.trans_le ht.min
  have hp := ht.Fpos
  apply h.not_ge
  apply count_by hk hB (by positivity)
  intro A ha hh
  refine ht.strips he hu hu' (ha.trans hX) hf ?_
  intro x hx y hy
  have h₁ := hk' x (ha hx)
  have h₂ := hk' y (ha hy)
  rw [hh _ hx _ hy] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end Erdos89.Spatial

end
end


/- PlaneBlocked -/
section
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical

namespace Erdos89.Scale

variable {q T C : ℝ} {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def spreadDoubling (q : ℝ) := ⌈level q 500⌉₊
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def spreadCut (q : ℝ) := ⌈exp (level q 3010)⌉₊
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def spreadRepeats (q T : ℝ) := ⌈4*T/level q 2999⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.spread_k (h : Large N q C) : Cap (spreadDoubling q) (501*q/10000) := by
  exact ((Cap.unit _).ceil (show 0 ≤ 500*q/10000 by linarith [h.size])).mono
    (by linarith [h.size])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.spread_rank (h : Large N q C) :
    Cap (rankBound (spreadDoubling q)) (2020*q/10000) := by
  have := h.spread_k
  unfold rankBound
  push_cast
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.spread_loss (h : Large N q C) :
    9*(spreadDoubling q:ℝ) + loss (spreadDoubling q) ≤ level q 4050 := by
  have := h.spread_k
  have := h.spread_rank
  unfold loss level
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.spread_side_budget (h : Large N q C) :
    exp (9*(spreadDoubling q:ℝ) + loss (spreadDoubling q)) *
    ((2*(spreadCut q:ℝ)+1)^rankBound (spreadDoubling q))^2 ≤ exp (level q 5100) := by
  have he : 2*(spreadCut q:ℝ)+1 ≤ exp (level q 3011) := by
    have hh : Cap (spreadCut q:ℝ) (level q 3010+1) := (Cap.unit _).ceil (level_pos ..).le
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.tall (show (1:ℝ) ≤ 3010 by norm_num),h.step (show (3010:ℝ)+1 ≤ 3011 by norm_num)]
  have hr : Cap ((2*(spreadCut q:ℝ)+1)^rankBound (spreadDoubling q)) (level q 5040) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp]
    have := h.spread_rank
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.spread_loss,h.level_mono (show (4050:ℝ) ≤ 5040 by norm_num),
    h.step (show (5040:ℝ)+1 ≤ 5100 by norm_num), level_pos q 5040]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.spread_side_cut (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    2*(I.card:ℝ) * (1+exp (level q 3004))^(2*I.card) ≤ spreadCut q := by
  have he : 1+exp (level q 3004) ≤ exp (level q 3005) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_right (level_pos ..).le]
    linarith [h.tall (show (1:ℝ) ≤ 3004 by norm_num),h.step (show (3004:ℝ)+1 ≤ 3005 by norm_num)]
  have hi := hs.sub I
  have hr : Cap ((1+exp (level q 3004))^(2*I.card)) (level q 3007) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  apply le_trans _ (Nat.le_ceil _)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_ge (show (1:ℝ) ≤ 3007 by norm_num),h.size,
    h.step (show (3007:ℝ)+1 ≤ 3010 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.spread_rate_half (h : Large N q C) : exp (-level q 2999) ≤ 1/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← exp_zero]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ) ≤ 2999 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.spread_final_error (hs : Size q ι) (h : Large N q C) (I : Finset ι)
    (ht : level q 7000 ≤ T) :
    exp (-level q 2999)^spreadRepeats q T *
      ((rankBound (spreadDoubling q):ℝ)*(2*I.card)*exp (3*T)) ≤ exp (level q 2) := by
  have he : 4*T ≤ (spreadRepeats q T:ℝ)*level q 2999 :=
    (div_le_iff₀ (level_pos _ _)).mp (Nat.le_ceil _)
  have := h.spread_rank
  have := hs.sub I
  rw [← Real.exp_nat_mul]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_ge (show (1:ℝ) ≤ 7000 by norm_num),h.size,level_pos q 2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.spread_resolution (h : Large N q C) (T : ℝ) :
    exp (T-level q 6001)*(5*exp (level q 2)) ≤ exp (T-level q 6000) := by
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ) ≤ 6000 by norm_num),
    h.level_mono (show (2:ℝ) ≤ 6000 by norm_num),h.step (show (6000:ℝ)+1 ≤ 6001 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.spreadRepeats_bound (h : Large N q C) (ht : level q 7000 ≤ T) :
    (spreadRepeats q T:ℝ)*level q 2999 ≤ 5*T := by
  have hp := (level_pos q 7000).trans_le ht
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 4*T/level q 2999 from
    div_nonneg (by positivity) (level_pos ..).le)
  have he := mul_lt_mul_of_pos_right hh (level_pos q 2999)
  rw [add_mul,div_mul_cancel₀ _ (level_pos q 2999).ne'] at he
  unfold spreadRepeats
  linarith [h.level_mono (show (2999:ℝ) ≤ 7000 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size.spread_deficit (hs : Size q κ) (h : Large N q C) (ht : level q 7000 ≤ T) :
    Fintype.card κ * level q 6001 + ((spreadRepeats q T:ℝ) *
      (19*spreadDoubling q + 2*level q 500) + spreadDoubling q) ≤ T / level q 60 := by
  have hc : Fintype.card κ * level q 6001 * level q 60 ≤ level q 6062 := by
    unfold Size at hs
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  have hu : (19*(spreadDoubling q:ℝ) + 2*level q 500)*level q 60 ≤ level q 570 := by
    have := h.spread_k
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  have hb : (spreadDoubling q:ℝ)*level q 60 ≤ level q 570 := by
    have := h.spread_k
    unfold level
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  have hd : 100*level q 570 ≤ level q 2999 := by
    linarith [h.step (show (570:ℝ)+1 ≤ 2999 by norm_num),level_pos q 570]
  rw [le_div_iff₀ (level_pos _ _),add_mul,add_mul,mul_assoc (spreadRepeats q T:ℝ)]
  apply le_trans (add_le_add hc (add_le_add
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hb))
  have hh := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (spreadRepeats q T) : (0:ℝ) ≤ _)
  linarith [h.spreadRepeats_bound ht,h.step (show (6062:ℝ)+1 ≤ 7000 by norm_num),
    h.level_mono (show (570:ℝ) ≤ 6062 by norm_num),level_pos q 6062]

end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def spreadF (q : ℝ) := exp (level q 450)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def arcU (q : ℝ) := exp (level q 3000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spread_room (h : Large n q C) :
    spreadF q ^ 400000 ≤ exp (level q 500) := by
  unfold spreadF
  rw [← Real.exp_nat_mul,exp_le_exp]
  norm_num
  linarith [h.step (show (450:ℝ)+1 ≤ 500 by norm_num),level_pos q 450]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spread_width (h : Large n q C) {d : ℝ} (hd : d = spreadF q ^ 250000) :
    exp (level q 5100)*(2800*(spreadF q)^49*exp (-level q 6000)^(0.75:ℝ)) <
      1 / d := by
  rw [hd]
  unfold spreadF
  rw [one_div,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_mul,
    ← exp_neg,← mul_assoc,← mul_assoc,mul_right_comm (exp (level q 5100)) (2800:ℝ),← exp_add]
  have he : (2800:ℝ) ≤ exp (level q 450) := by
    linarith [h.tall (show (1:ℝ) ≤ 450 by norm_num),Real.add_one_le_exp (level q 450)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_lt_exp]
  norm_num
  linarith [h.step (show (5100:ℝ)+1 ≤ 6000 by norm_num),
    h.level_mono (show (450:ℝ) ≤ 5100 by norm_num),level_pos q 5100]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem max_occupancy (h : Large n q C) (ht : level q 7000 ≤ T)
    (he : exp T = Z^100) (hZ : 0 < Z) (hx : (X.card:ℝ) ≤ Z^177*(spreadF q)^48)
    (hx' : 0 < (X.card:ℝ)) :
    log X.card < 2*T - T/level q 60 := by
  have h₁ : T = (100:ℝ)*log Z := by
    rw [← log_exp T,he,log_pow]; norm_num
  have h₂ := log_le_log hx' hx
  rw [log_mul (by positivity) (by unfold spreadF; positivity),log_pow,log_pow,spreadF,log_exp] at h₂
  norm_num at h₂
  have h₃ : T/level q 60 ≤ T/10 := by
    exact div_le_div_of_nonneg_left ((level_pos ..).le.trans ht) (by norm_num)
      (by linarith [h.tall (show (1:ℝ) ≤ 60 by norm_num)])
  linarith [h.step (show (450:ℝ)+1 ≤ 7000 by norm_num),level_pos q 450]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem plane_digits (h : Large n q C) (ht : level q 7000 ≤ T)
    (he : exp T = Z^100) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hX : X ⊆ labels P (Z^100)⁻¹)
    (d : Label) (hd : d ∈ 4 • X - 4 • X) : ‖corner Bool d‖ ≤ exp (3*T) := by
  have hb := h.tall (show (1:ℝ) ≤ 7000 by norm_num)
  have hw : 32 ≤ exp T := by linarith [Real.add_one_le_exp T]
  apply le_trans (b:=(↑(4:ℕ):ℝ)*(4*exp T))
  · refine diff_bound (corner Bool) ?_ 4 d hd
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hX ha)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hX hb)
    rw [← he,← stamp_plane,← stamp_plane]
    have h₁ := corner_diff pack T x y
    rw [norm_sub_rev,dilate,dilate] at h₁
    apply (norm_le_norm_sub_add _ (exp T • pack x - exp T • pack y)).trans
    apply (add_le_add h₁ (norm_sub_le ..)).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    linarith [mul_le_mul_of_nonneg_left ((pack_le x).trans (hp x hx)) (exp_pos T).le,
      mul_le_mul_of_nonneg_left ((pack_le y).trans (hp y hy)) (exp_pos T).le]
  · norm_num
    rw [show 3*T = T+(T+T) by ring,exp_add]
    have h₁ : (16:ℝ) ≤ exp (T+T) := by linarith [Real.add_one_le_exp (T+T)]
    linarith [mul_le_mul_of_nonneg_left h₁ (exp_pos T).le]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem plane_full (hn : Large n q C) (ht : level q 7000 ≤ T)
    (he : exp T = Z^100) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hX : X ⊆ labels P (Z^100)⁻¹)
    {c : ℂ} (hg : (arcU q ^ 10)⁻¹ ≤ ‖1-c‖ ∧ ‖1-c‖ ≤ (arcU q)⁻¹)
    (hB : Matched X (corner Bool) (turn c) (level q 500) (exp (level q 2)))
    (hs : Additive.Small X (spreadDoubling q))
    (hw : Wide X (corner Bool) (exp (level q 5100)) (2*exp (T-level q 6000))) :
    2*T - T / level q 60 ≤ log X.card := by
  have h₀ : Size q Unit := by
    unfold Size
    simp only [Fintype.card_unit,Nat.cast_one]
    exact ⟨by norm_num,Real.one_le_exp_iff.mpr (by linarith [hn.size])⟩
  have h₁ : Size q Bool := by
    unfold Size
    simp only [Fintype.card_bool,Nat.cast_ofNat]
    exact ⟨by norm_num,by linarith [Real.add_one_le_exp (q/10000),hn.size]⟩
  have hspec := turn_spectrum 1 c
  have hf (_ : Unit) : 1-c ≠ 0 ∧ ‖(1-c)⁻¹‖ ≤ exp (level q 3004) := by
    have hu : 0 < arcU q := exp_pos _
    have h' : 0 < ‖1-c‖ := lt_of_lt_of_le (by positivity) hg.1
    refine ⟨norm_pos_iff.mp h',?_⟩
    rw [norm_inv]
    apply le_trans (inv_anti₀ (by positivity) hg.1)
    rw [inv_inv,arcU,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith [hn.step (show (3000:ℝ)+1 ≤ 3004 by norm_num),level_pos q 3000]
  have hx (x : Board) : ‖(turn 1 - turn c) x‖ ≤ exp (-level q 2999)*‖x‖ := by
    rw [turn_sub]
    apply (turn_le _ _).trans
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hg.2
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_) (norm_nonneg _)
    rw [arcU,← Real.exp_neg]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hn.step (show (2999:ℝ)+1 ≤ 3000 by norm_num),
      hn.size,hn.level_ge (show (1:ℝ) ≤ 2999 by norm_num)]
  have hM : Matched X (corner Bool) (turn 1) (level q 500) (exp (level q 2)) := by
    refine ⟨X,Subset.rfl,le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp_iff.mpr (level_pos ..).le),?_⟩
    intro x hx y hy
    refine ⟨_,sub_mem_sub hx hy,?_⟩
    change ‖pack (1*unpack (corner Bool (x-y))) - corner Bool (x-y)‖ ≤ _
    rw [one_mul,pack_unpack,sub_self,norm_zero]
    positivity
  have hc := h₀.spread_side_cut hn univ
  have hN := h₀.spread_final_error hn univ ht
  rw [card_univ] at hc hN
  have hD := hspec.density (exp_pos _).le hf hx (exp_pos _).le hn.spread_rate_half hc
    (Additive.detects_grid _) hs hM hB hw (exp_pos _).le hn.spread_side_budget
    (plane_digits hn ht he hp hX) (exp_pos _).le (exp_pos _).le hN
    (hn.spread_resolution _) (exp_pos _)
  have hdef := h₁.spread_deficit hn ht
  rw [Fintype.card_bool,Nat.cast_ofNat] at hD hdef
  linarith only [hD,hdef]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.block_pair (hc : Cluster P n Z (spreadF q) m)
    (hn : Large n q C) (ht : level q 7000 ≤ T) (he : exp T = Z^100)
    (H : AnglePair P Z (spreadF q) m (arcU q) X Y i g h) : False := by
  let W := X ∩ labels P (Z^100)⁻¹
  have hf := hc.Fpos
  have hf' : 1 ≤ spreadF q := le_trans (by norm_num) hc.wide
  have hm := one_pos.trans_le hc.min
  obtain ⟨A,ha,hl,hd⟩ := H.self_hit hc.tiny hc.wide hm
  have hW : W ⊆ labels P (Z^100)⁻¹ := inter_subset_right
  have h₀ := (Nat.cast_le.mpr (card_le_card hW)).trans hc.label_cap
  have h₁ : m/(spreadF q)^250000 ≤ (W.card:ℝ) := hl.trans (Nat.cast_le.mpr (card_le_card ha))
  have h₂ : 0 < (W.card:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₃ := max_occupancy hn ht he hc.pos
    (h₀.trans (mul_le_mul_of_nonneg_right hc.max (by positivity))) h₂
  apply h₃.not_ge
  have hroom (j : ℕ) (hj : j ≤ 150000) :
      m*(spreadF q)^j ≤ exp (level q 500)*(m/(spreadF q)^250000) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,← pow_add,mul_comm _ m]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hf' (by omega :
      j+250000 ≤ 400000)).trans (spread_room hn)) hm.le
  have hg : (arcU q ^ 10)⁻¹ ≤ ‖1-relative i g h‖ ∧ ‖1-relative i g h‖ ≤ (arcU q)⁻¹ := by
    rw [relative_gap i g H.second]
    exact H.gaps
  apply plane_full hn ht he hc.unit hW hg
  · refine ⟨A,ha,h₀.trans ((hroom 48 (by decide)).trans
      (mul_le_mul_of_nonneg_left hl (exp_pos _).le)),?_⟩
    intro x hx y hy
    obtain ⟨d,hd,hb⟩ := hd x hx y hy
    exact ⟨d,hd,hb.trans (by linarith [Real.add_one_le_exp (level q 2),hn.tall (show (1:ℝ) ≤ 2 by norm_num)])⟩
  · refine ⟨Nat.ceil_pos.mpr (level_pos ..),card_pos.mp (Nat.cast_pos.mp h₂),?_⟩
    have hs : W-W ⊆ X-X := sub_subset_sub inter_subset_left inter_subset_left
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (H.left.2.trans
      ((hroom 140000 (by decide)).trans (mul_le_mul
        (exp_le_exp.mpr (Nat.le_ceil _)) h₁ (by positivity) (exp_pos _).le)))
  · rw [sub_eq_add_neg,exp_add]
    apply hc.broad he (exp_le_exp.mpr (by
      linarith [hn.level_mono (show (6000:ℝ) ≤ 7000 by norm_num)]))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (level_pos ..).le)) hW
    apply lt_of_lt_of_le _ h₁
    generalize hd : (spreadF q)^250000 = d
    have hr := mul_lt_mul_of_pos_right (spread_width hn hd.symm) hm
    convert hr using 1 <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ScaleOK.arc_bounds (sc : ScaleOK n Z (spreadF q)) (hn : Large n q C)
    (ht : level q 7000 ≤ T) (he : exp T = Z^100) :
    (spreadF q)^50000 ≤ arcU q ∧ arcU q ≤ Z := by
  constructor
  · unfold spreadF arcU
    rw [← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith [hn.step (show (450:ℝ)+1 ≤ 3000 by norm_num),level_pos q 450]
  · rw [arcU,← Real.le_log_iff_exp_le sc.pos]
    have h₁ : T = (100:ℝ)*log Z := by
      rw [← log_exp T,he,log_pow]; norm_num
    linarith [hn.step (show (3000:ℝ)+1 ≤ 7000 by norm_num),level_pos q 3000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.impossible (hc : Traffic P n Z (spreadF q)) (hn : Large n q C)
    (hq : Quota n b (spreadF q)) (hlog : level q 3000 ≤ b)
    (ht : level q 7000 ≤ T) (he : exp T = Z^100)
    (hf : Few P n b) (hd : Dense P n b 256) : False := by
  obtain ⟨hu,hZ⟩ := hc.arc_bounds hn ht he
  have hz := (pow_le_pow_right₀ hq.oneF (show 400 ≤ 50000 by decide)).trans (hu.trans hZ)
  obtain ⟨E,-,m,I,hI⟩ := hc.cover hq hz hf hd
  obtain ⟨X,Y,i,g,h,hp⟩ := hI.two_angles hq hu hZ (by rw [arcU,log_exp];exact hlog)
  exact hI.cluster.block_pair hn ht he hp

end Erdos89.Spatial

end
end


/- PhysicalChart -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def natural (P : Finset ℂ) : Coordinate P where
  val x := x
  inj _ _ _ _ he := he
  slope := Motion.u
  rel g p hp t ht := by
    rw [← (mem_matchesOf.mp hp).2,← (mem_matchesOf.mp ht).2]
    simp [Motion.act,mul_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def reflect (a : Coordinate P) : Coordinate P where
  val x := conj (a.val x)
  inj _ hx _ hy he := a.inj hx hy ((starRingEnd ℂ).injective he)
  slope g := conj (a.slope g)
  rel g p hp t ht := by rw [← map_sub,a.rel _ _ hp _ ht,map_mul,map_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pair (a : Coordinate P) (i : Bool) := if i then a else reflect a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unit_size (h : Large n q C) : Size q Unit := by
  refine ⟨by positivity,?_⟩
  simpa using Real.one_le_exp_iff.mpr (show 0 ≤ q/10000 by linarith [h.size])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_size (h : Large n q C) : Size q Bool := by
  refine ⟨by positivity,?_⟩
  rw [Fintype.card_bool,Nat.cast_ofNat]
  linarith [Real.add_one_le_exp (q/10000),h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem magnitude (h : Large n q C) (hx : ‖x‖ = 1) : Band q x := by
  have hp : 0 < firstLevel q := by unfold firstLevel; have := h.posq; positivity
  unfold Band
  rw [hx,one_mul]
  exact ⟨Real.one_le_exp (by positivity),Real.one_le_exp (by positivity)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple (h : Large P.card q C) (ha : Normalized a q S) (he : a.slope = Motion.u) :
    Family P q (fun _ : Unit => a) S (Middle P (middle q)) where
  sub := ha.sub
  bounded _ := ha.bounded
  disk _ := ha.disk
  slopes _ := ha.slopes
  mid _ hg := hg
  sep _ _ _ _ _ := rfl
  band g hg _ := magnitude h (by rw [he]; exact hg.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem normalized_reflect (ha : Normalized a q S) : Normalized (reflect a) q S where
  sub := ha.sub
  loss := ha.loss
  bounded x hx := by simpa [reflect] using ha.bounded x hx
  disk r hr c := by
    apply lt_of_le_of_lt _ (ha.disk r hr (conj c))
    apply Nat.cast_le.mpr
    exact card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,by
      rw [← Complex.norm_conj (a.val x - conj c),map_sub,starRingEnd_self_apply]
      exact (mem_filter.mp hx).2⟩
  slopes r hr u hu G hg := by
    refine ha.slopes r hr (conj u) (by simpa) _ (fun g h => ⟨(hg g h).1,?_⟩)
    have hh := (hg g h).2
    unfold Close at hh ⊢
    rw [← Complex.norm_conj (a.slope g / conj u - 1),map_sub,map_div₀,map_one,starRingEnd_self_apply]
    exact hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_family (h : Large P.card q C) (ha : Normalized a q S)
    (he : a.slope = Motion.u)
    (hm : ∀ g, G g → Middle P (middle q) g ∧ g.u ≠ conj g.u) :
    Family P q (pair a) S G := by
  have h₁ (i) : Normalized (pair a i) q S := by
    cases i
    · exact normalized_reflect ha
    · exact ha
  refine ⟨ha.sub,fun i => (h₁ i).bounded,fun i => (h₁ i).disk,fun i => (h₁ i).slopes,
    fun g hg => (hm g hg).1,?_,?_⟩
  · intro g hg i j h'
    have h₀ := (hm g hg).2
    cases i <;> cases j <;> simp [pair,reflect,he,h₀,h₀.symm] at *
  · intro g hg i
    apply magnitude h
    cases i <;> simp [pair,reflect,he,(hm g hg).1.1]

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sq_gap {z : ℂ} (hu : ‖z‖ = 1) : ‖z^2-1‖ = ‖z - conj z‖ := by
  have hh : z*conj z = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hu]; norm_num
  rw [sq,← hh,← mul_sub,norm_mul,hu,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem discard_real (h : Large P.card q C) (ha : Normalized a q S) (he : a.slope = Motion.u)
    {R : Finset Comparison} (hr : R ⊆ all S)
    (hg : ∀ z ∈ R, Middle P (middle q) (ofPair z) ∧
      ¬(Middle P (middle q) (ofPair z) ∧ (ofPair z).u ≠ conj (ofPair z).u)) :
    (R.card:ℝ) ≤ toll P := by
  by_contra! h₀
  have hr' : ∀ z ∈ R, Middle P (middle q) (ofPair z) ∧
      (ofPair z).u = conj (ofPair z).u := fun z hz =>
    ⟨(hg z hz).1,Classical.byContradiction fun h' => (hg z hz).2 ⟨(hg z hz).1,h'⟩⟩
  let G := fun g : Motion => Middle P (middle q) g ∧ g.u = conj g.u
  have hf := (simple h ha he).mono (G':=G) (Subset.rfl : S ⊆ S) (fun _ h => h.1)
  obtain ⟨g,hg',hgap⟩ := hf.gaps h (unit_size h)
    (h.level_range (j:=1) (by norm_num) (by norm_num)) hr hr' h₀
  have ht := hgap ()
  rw [he,sq_gap hg'.1.1,sub_eq_zero.mpr hg'.2,norm_zero] at ht
  exact (exp_pos _).not_gt ht

structure Data (P S : Finset ℂ) (a : Coordinate P) (q : ℝ) (G : Motion → Prop) : Prop where
  affine : ∃ d c : ℂ, d ≠ 0 ∧ ∀ x, a.val x = d*x+c
  slope : a.slope = Motion.u
  loss : ((P \ S).card:ℝ) ≤ exp (-q)*P.card
  state : State (pair a) univ q S G (totalCost P q (Fintype.card Bool))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem get_data (h : Regime P q C) : ∃ S a G, Data P S a q G := by
  obtain ⟨b,S,hb,he,r,hr,c,hv⟩ := h.normalize h.ratio_le h.incidences (natural P)
  change b.slope = Motion.u at he
  let G := fun g : Motion => Middle P (middle q) g ∧ g.u ≠ conj g.u
  have hG : Supply S G (expense q P) (exp (24*q)*toll P) := by
    have h₁ : 0 ≤ expense q P := by unfold expense; positivity
    have hs := (h.outside h.incidences).mono hb.sub (fun _ h => h) h₁ le_rfl
    have hs' := hs.prune (G':=G) (fun _ => discard_real h.toLarge hb he)
    apply hs'.mono Subset.rfl (fun _ h => h) le_rfl
    unfold toll
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [h.size] : 0 ≤ 10*q)]
    linarith [h.size]
  have hl := hb.loss.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith [h.size] : -6*q ≤ -5*q)) (Nat.cast_nonneg _))
  have hd := pair_size h.toLarge
  obtain ⟨U,-,hu,H,-,hH⟩ := h.flag hd (pair_family h.toLarge hb he (G:=G) fun _ t => t)
    hl hG univ
  rw [card_univ] at hH
  refine ⟨U,b,H,⟨(r:ℂ)⁻¹,-c/r,by exact inv_ne_zero (by exact_mod_cast hr.ne'),?_⟩,
    he,hu.trans (mul_le_mul_of_nonneg_right (h.point_loss hd _) (Nat.cast_nonneg _)),hH⟩
  intro x
  rw [hv]
  change (x-c)/↑r = _
  ring

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def projector (j : Bool) : Board →ₗ[ℝ] ℂ :=
  if j then unpack else Complex.conjAe.toLinearEquiv.toLinearMap.comp unpack

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def planeZ (a : Coordinate P) (x : ℂ) := pack (a.val x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def action (g : Motion) := turn g.u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def readCoef (l : Board →ₗ[ℝ] ℝ) : ℂ :=
  (l (pack 1) - l (pack Complex.I)*Complex.I)/2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def coeff (l : Board →ₗ[ℝ] ℝ) (i : Bool) : ℂ :=
  if i then readCoef l else conj (readCoef l)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem read_formula (l : Board →ₗ[ℝ] ℝ) (x : Board) :
    readRow projector (coeff l) x = l x := by
  obtain ⟨x,rfl⟩ : ∃ z, pack z = x := ⟨unpack x,pack_unpack _⟩
  unfold readRow dotProduct
  rw [Fintype.sum_bool]
  change readCoef l * unpack (pack x) + conj (readCoef l)*conj (unpack (pack x)) =
    (l (pack x) : ℂ)
  have he : l (pack x) = x.re*l (pack 1)+x.im*l (pack Complex.I) := by
    rw [rect_decomp,map_add,map_smul,map_smul]; rfl
  rw [he,unpack_pack]
  simp only [readCoef,map_div₀,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  nth_rw 1 [← Complex.re_add_im x]
  rw [show conj x = (x.re:ℂ) - x.im*Complex.I by simp [Complex.ext_iff]]
  push_cast
  ring_nf
  simp [Complex.I_sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem read_big {l : Board →L[ℝ] ℝ} (hl : ‖l‖ = 1) :
    1 ≤ 4 * ‖readCoef l.toLinearMap‖ := by
  rw [← hl]
  apply l.opNorm_le_bound (by positivity)
  intro x
  rw [← Complex.norm_real]
  change ‖((l.toLinearMap x : ℝ) : ℂ)‖ ≤ _
  rw [← read_formula]
  unfold readRow dotProduct
  rw [Fintype.sum_bool]
  change ‖readCoef l.toLinearMap * unpack x +
    conj (readCoef l.toLinearMap) * conj (unpack x)‖ ≤ _
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  linarith only [mul_le_mul_of_nonneg_left (unpack_le x) (norm_nonneg (readCoef l.toLinearMap))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem full_row (f : Bool → ℂ) : f ∈ rows univ :=
  fun i hi => False.elim (hi (mem_univ i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem encoding (a : Coordinate P) (he : a.slope = Motion.u) (G : Motion → Prop) :
    Encoding (pair a) univ (planeZ a) action projector G where
  complete l := ⟨_,full_row _,read_formula l⟩
  lifts i _ x y := by
    cases i
    · change conj (unpack (pack (a.val x) - pack (a.val y))) = conj (a.val x) - conj (a.val y)
      rw [map_sub,unpack_pack,unpack_pack,map_sub]
    · change unpack (pack (a.val x) - pack (a.val y)) = _
      rw [map_sub,unpack_pack,unpack_pack]
      rfl
  linear g _ i _ x := by
    cases i
    · change conj (unpack (turn g.u x)) = conj (a.slope g) * conj (unpack x)
      rw [he,unpack_turn,map_mul]
    · change unpack (turn g.u x) = a.slope g * unpack x
      rw [he,unpack_turn]

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.limit (_d : Data P S a q G) (h : Regime P q C) :
    Limit P q (totalCost P q (Fintype.card Bool) + 2*toll P) := by
  have h₀ := h.total_cost (pair_size h.toLarge) univ
  rw [card_univ] at h₀
  apply le_trans _ h₀
  gcongr
  · unfold toll; positivity
  · norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.retained (d : Data P S a q G) (h : Regime P q C) :
    15*P.card ≤ 16*S.card := h.retained d.state.family.sub d.loss

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.spin (d : Data P S a q G) (h : Regime P q C) :
    ∃ g, G g ∧ exp (-804*level q 1) < ‖g.u-conj g.u‖ := by
  have hs : Limit P q (totalCost P q (Fintype.card Bool)) :=
    le_trans (le_add_of_nonneg_right (by unfold toll; positivity)) (d.limit h)
  obtain ⟨R,hr,hg,hb⟩ := d.state.supply.rich h hs d.state.family.sub
    (by have := d.retained h; omega)
  obtain ⟨g,hg,ht⟩ := d.state.family.gaps h.toLarge (pair_size h.toLarge)
    (h.level_range (j:=1) (by norm_num) (by norm_num)) hr hg hb
  refine ⟨g,hg,?_⟩
  have h₁ : exp (-804*level q 1) < ‖a.slope g^2-1‖ := ht true
  rwa [d.slope,sq_gap (d.state.family.mid _ hg).1] at h₁

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.far (d : Data P S a q G) (h : Regime P q C) :
    ∃ x ∈ S, ∃ y ∈ S, 1 < exp (400*level q 1)*‖a.val x - a.val y‖ := by
  have hs := d.retained h
  have hp := h.pos
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have hx : (P.card:ℝ) ≤ 2*S.card := by exact_mod_cast (by omega : P.card ≤ 2*S.card)
  have he : 2*exp (-level q 1) ≤ 1 := by
    conv_rhs => rw [← exp_zero]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_ge (le_refl (1:ℝ)),h.size]
  have hd := d.state.family.disk true _ (h.level_range (j:=1) (by norm_num) (by norm_num))
    (a.val y)
  by_contra! h'
  simp only [pair,if_true] at hd
  rw [filter_true_of_mem (fun x hm => h' x hm y hy)] at hd
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) P.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residual_size (d : Data P S a q G) (h : Regime P q C)
    (hg : G g) (hx : x ∈ S) (hy : y ∈ S) (l : Board →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ‖g.u-conj g.u‖ * ‖a.val x-a.val y‖ ≤
      4 * (actionBound q * osc (pair a) S (coeff l.toLinearMap)) := by
  let f := coeff l.toLinearMap
  let r := Scale.residual (pair a) g false f
  have hc := (le_osc (pair a) r hx hy).trans
    (d.state.action h.toLarge g hg f (full_row f) false)
  have he (z : ℂ) : along (pair a) r z =
      readCoef l.toLinearMap * (g.u-conj g.u) * a.val z := by
    simp [along,dotProduct,r,Scale.residual,moved,pair,reflect,f,coeff,d.slope]
    ring
  rw [he,he,← mul_sub,norm_mul,norm_mul] at hc
  apply le_trans (le_mul_of_one_le_left (by positivity) (read_big hl))
  linarith only [hc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.thick (d : Data P S a q G) (h : Regime P q C)
    (l : Board →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (planeZ a x - planeZ a y)| := by
  obtain ⟨g,hg,h₁⟩ := d.spin h
  obtain ⟨x,hx,y,hy,h₂⟩ := d.far h
  have hc := residual_size d h hg hx hy l hl
  by_contra! h₀
  have ho : osc (pair a) S (coeff l.toLinearMap) ≤ exp (-level q 170) := by
    apply osc_le (exp_pos _).le
    intro x hx y hy
    rw [← (encoding _ d.slope G).along (full_row _),read_formula,Complex.norm_real,Real.norm_eq_abs]
    exact (h₀ x hx y hy).le
  have hd : exp (400*level q 1)*(4*(actionBound q*exp (-level q 170))) ≤
      exp (-804*level q 1) := by
    unfold actionBound; ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.step (show (16:ℝ)+1 ≤ 170 by norm_num),
      h.level_mono (show (1:ℝ) ≤ 16 by norm_num),h.level_ge (le_refl (1:ℝ)),h.size]
  have hh := hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ho
    (show 0 ≤ actionBound q from (exp_pos _).le)) (by norm_num))
  have h₃ := (mul_le_mul_of_nonneg_left hh (exp_pos (400*level q 1)).le).trans hd
  linarith only [h₁,h₃,mul_lt_mul_of_pos_left h₂ ((exp_pos _).trans h₁)]

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.chart (d : Data P S a q G) (h : Regime P q C)
    (ht : level q 400 ≤ T) (ht' : T ≤ level q 9000) :
    Chart (pair a) univ (planeZ a) action projector G q T S where
  toEncoding := encoding _ d.slope G
  size := pair_size h.toLarge
  index := univ_nonempty
  low := ht
  high := ht'
  bound x hx y hy := by
    have hd (z) (hz : z ∈ S) : ‖planeZ a z‖ ≤ exp (400*firstLevel q) :=
      (pack_le _).trans (d.state.family.bounded true z hz)
    apply ((norm_sub_le ..).trans (add_le_add (hd x hx) (hd y hy))).trans
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_self,le_div_iff₀ (level_pos ..)]
    have hh : 400*firstLevel q+1 ≤ level q 1 := by
      linarith [h.first_small,h.tall (le_refl (1:ℝ))]
    refine le_trans (mul_le_mul_of_nonneg_right hh (level_pos ..).le) ?_
    rw [← level_add]
    exact (h.level_mono (by norm_num)).trans ht
  thick := d.thick h
  upper g hg x := by
    apply (turn_le _ x).trans
    rw [(d.state.family.mid _ hg).1]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold distortion
    linarith [one_le_exp (level_pos q 1).le]
  lower g hg x := by
    have h₁ := unpack_le (action g x)
    rw [action,unpack_turn,norm_mul,(d.state.family.mid _ hg).1,one_mul] at h₁
    apply ((via_unpack x).trans h₁).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold distortion
    linarith [one_le_exp (level_pos q 1).le]
  close g _ k _ ht x := by
    have h₀ : ‖g.u-k.u‖ ≤ exp (-level q 90) := by
      simpa [pair,d.slope] using ht true (mem_univ _)
    rw [action,action,turn_sub]
    apply (turn_le _ x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2))
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.step (show (89:ℝ)+1 ≤ 90 by norm_num),h.level_ge (show (1:ℝ) ≤ 89 by norm_num),h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.pop (d : Data P S a q G) (h : Regime P q C)
    (ht : level q 400 ≤ T) (ht' : T ≤ level q 9000) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ ∀ t : Label,
      ((E.filter fun x => label (exp T)⁻¹ (a.val x) = t).card:ℝ) ≤ exp (-1.9*T)*P.card := by
  have c := d.chart h ht ht'
  obtain ⟨E,A,he⟩ := c.grid h d.state.family (by have := d.retained h; omega)
    d.state.supply (d.limit h)
  refine ⟨E,he.sub,he.loss,fun t => ?_⟩
  have hh := c.population he h d.state.family (pair_size h.toLarge) d.state.detect t
  have hs (x) : stamps (planeZ a) T x = label (exp T)⁻¹ (a.val x) := stamp_plane T _
  simp only [hs,Fintype.card_bool,Nat.cast_ofNat] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  have h₂ : T/level q 60 ≤ T/20 := div_le_div_of_nonneg_left ((level_pos ..).le.trans ht)
    (by norm_num) (by linarith [h.tall (show (1:ℝ) ≤ 60 by norm_num)])
  linarith

end Erdos89.Scale.Physical

end
end
