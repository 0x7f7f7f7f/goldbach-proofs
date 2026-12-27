import Mathlib
import Conjectures.Erdos.P89.ForkRadius

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- PopularDiff -/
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

variable {T : Finset Fork} {d d' : Fork}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def apart (F : ℝ) := ((F^40)^100)⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem apart_formula (F : ℝ) : apart F = (F^4000)⁻¹ := by
  rw [apart, ← pow_mul,show (40:ℕ)*100 = 4000 by decide]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cancel_mul_power {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℕ)
    (h : a * (x * y ^ k) ≤ b * (x * y ^ k)) : a ≤ b :=
  le_of_mul_le_mul_right h (mul_pos hx (pow_pos hy k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cancel_div_power {a b x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℕ)
    (h : a * (x / y ^ k) ≤ b * (x / y ^ k)) : a ≤ b :=
  le_of_mul_le_mul_right h (div_pos hx (pow_pos hy k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def rent (v F d : ℝ) := if d ≤ apart F + 4*v then 1 / max v d else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem apart_pos (hf : 0 < F) : 0 < apart F := by unfold apart; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.apart_big (ht : Traffic P n Z F) (hz : F^400 ≤ Z) :
    8*(Z^100)⁻¹ ≤ apart F := by
  have hf := ht.Fpos
  have h₀ := ht.pos
  have h₁ : 1 ≤ F := by linarith [ht.wide]
  rw [apart_formula]
  field_simp
  calc
    _ ≤ F*F^4000 := by
      have h₂ : 8 ≤ F := by linarith [ht.wide]
      gcongr
    _ ≤ (F^400)^100 := by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ h₁ (by decide)
    _ ≤ _ := by gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rent_nonneg (hv : 0 < v) (F d : ℝ) : 0 ≤ rent v F d := by
  unfold rent; split <;> positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rent_decay (hf : 0 < F) (hv : 0 < v) (h : 8*v ≤ apart F) (d : ℝ) :
    rent v F d * (max v d)^(1.75:ℝ) ≤ 2*(F^3000)⁻¹ := by
  unfold rent
  split
  case isFalse => rw [zero_mul]; positivity
  rename_i he
  have ht : 0 < max v d := by positivity
  have hm : max v d ≤ 2*apart F := max_le (by linarith) (by linarith)
  rw [show (1.75:ℝ) = 1+0.75 by norm_num,rpow_add ht,rpow_one,
    ← mul_assoc,one_div,inv_mul_cancel₀ ht.ne',one_mul]
  apply (rpow_le_rpow ht.le hm (by norm_num : (0:ℝ) ≤ 0.75)).trans
  have hap := apart_pos hf
  rw [mul_rpow (by norm_num) hap.le,apart_formula,inv_rpow (by positivity),
    ← rpow_natCast_mul hf.le,show (↑(4000:ℕ):ℝ)*0.75 = ↑(3000:ℕ) by norm_num,rpow_natCast]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num)
    (by norm_num : (0.75:ℝ) ≤ 1)).trans (rpow_one _).le) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.rent_sum (ht : Traffic P n Z F) (hz : F^400 ≤ Z) :
    ∑ p ∈ P ×ˢ P, rent (Z^100)⁻¹ F ‖p.1-p.2‖ ≤ 64*n^2*F^2*(F^3000)⁻¹ := by
  let v := (Z^100)⁻¹
  have hf := ht.Fpos
  have hv : 0 < v := ht.tiny
  have h₀ := ht.apart_big hz
  have hn := ht.npos
  have hr := ht.pos
  have hl := log_scale_nonneg n
  have hh (x : ℂ) (hx : x ∈ P) :
      ∑ y ∈ P, rent v F ‖x-y‖ ≤ 32*L n*(n*F)*(2*(F^3000)⁻¹) := by
    simp_rw [norm_sub_rev x]
    have hv' : 1 ≤ v*n :=
      (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using ht.powN (j:=100) (by decide))
    exact decay_sum (f:=fun y => ‖y-x‖) (Nat.cast_pos.mp hn) hv hv'
      (by positivity) (by positivity) (by norm_num : (0:ℝ) ≤ 1.75) (by norm_num)
      (fun y hy => (norm_sub_le ..).trans (by linarith [ht.unit _ hx,ht.unit _ hy]))
      (fun _ _ => rent_nonneg hv _ _) (fun _ _ => rent_decay hf hv h₀ _) (ht.spread x)
  rw [sum_product]
  apply (sum_le_card_nsmul P _ _ hh).trans
  rw [nsmul_eq_mul]
  calc
    _ ≤ (n:ℝ)*(32*F*(n*F)*(2*(F^3000)⁻¹)) := by
      have := ht.card
      have := ht.logs
      gcongr
    _ = _ := by ring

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

namespace Scene
variable (H : Scene P n Z F m i j g A)
include H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lift_ends (hd : d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ((n:ℝ)/(m*F^48))^2 ≤ (((P ×ˢ P).filter (fun p =>
      ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p)).card:ℝ) := by
  let v := (Z^100)⁻¹
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have he : zone P v (ends v d) ⊆ (P ×ˢ P).filter (fun p => ends v d = bothLabels v p) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,Prod.ext h₁.symm h₂.symm⟩
  apply le_trans _ (Nat.cast_le.mpr (card_le_card he))
  rw [zone_area,sq]
  exact mul_le_mul (ht.bounds _ (H.id_mem true (fork_in hd).1)).1
    (ht.bounds _ (H.id_mem true (fork_in hd).2.1)).1 (by positivity) (people_nn ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rent_fiber (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (hs : ∀ d ∈ T, ‖spanY d‖ ≤ apart F) (hp : p ∈ P ×ˢ P) :
    ((T.filter (fun d => ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p)).card:ℝ) ≤
      rent (Z^100)⁻¹ F ‖p.1-p.2‖ * (500*(factor (Z^100)⁻¹ (i ^^ j)*m*F^450)) := by
  let v := (Z^100)⁻¹
  let U := T.filter (fun d => ends v d = bothLabels v p)
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hv := factor_pos ht.tiny (i ^^ j)
  obtain he|⟨d,h⟩ := U.eq_empty_or_nonempty
  · change (U.card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (rent_nonneg ht.tiny _ _) (by positivity)
  have hh : ‖p.1-p.2‖ ≤ apart F + 4*(Z^100)⁻¹ := by
    have ha := ends_near (x:=p.1) (y:=p.2) ht.tiny (mem_filter.mp h).2
    have hb := (abs_norm_sub_norm_le ..).trans ha
    linarith [abs_le.mp hb,hs d (mem_filter.mp h).1]
  rw [rent,if_pos hh]
  have hx := seg_short ht.unit hp
  rw [lengthOf,dist_eq_norm] at hx
  apply (H.fork_radius (T:=U) ((filter_subset ..).trans hd)
    (fun _ h => (mem_filter.mp h).2) hx).trans_eq
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_sum (hd : T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (hs : ∀ d ∈ T, ‖spanY d‖ ≤ apart F) :
    (T.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m^3/F^303 := by
  let v := (Z^100)⁻¹
  let c := factor v (i ^^ j)
  have ht := H.cluster
  have hf := ht.Fpos
  have hn := ht.npos
  have hm := one_pos.trans_le ht.min
  have hc : 0 < c := factor_pos ht.tiny _
  have hh := sum_le_sum (s:=T) (fun d h => H.lift_ends (hd h))
  have heq :
      (∑ d ∈ T, (((P ×ˢ P).filter fun p => ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p).card:ℝ)) =
        ∑ p ∈ P ×ˢ P, ((T.filter fun d => ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p).card:ℝ) := by
    simp only [card_filter,Nat.cast_sum]; rw [sum_comm]
  rw [sum_const,nsmul_eq_mul,heq] at hh
  have he := hh.trans (sum_le_sum fun _ h => H.rent_fiber hd hs h)
  rw [← sum_mul] at he
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)/(m*F^48))^2 by positivity)
  apply he.trans
  change _ * (500*(c*m*F^450)) ≤ c*m^3/F^303 * _
  apply (mul_le_mul_of_nonneg_right (ht.rent_sum H.scale) (by positivity)).trans
  field_simp
  have h₁ : 100^3 ≤ F^2149 :=
    (pow_le_pow_left₀ (by norm_num) ht.wide 3).trans
      (pow_le_pow_right₀ (by linarith [ht.wide]) (by decide))
  linarith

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
def longForks (i j : Bool) (g : Motion) (v F m : ℝ) (A : Finset Comparison) :=
  (forks i j g v F m A).filter (fun d => apart F < ‖spanY d‖)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def kept (i j : Bool) (g : Motion) (v F m : ℝ) (A : Finset Comparison) :=
  frequent (longForks i j g v F m A) (key i j g v) (m/F^3000)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kept_in (h : d ∈ kept i j g v F m A) :
    d ∈ forks i j g v F m A ∧ apart F < ‖spanY d‖ :=
  mem_filter.mp (frequent_sub (longForks i j g v F m A) (key i j g v) (m/F^3000) h)

namespace Scene
variable (H : Scene P n Z F m i j g A)
include H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kept_card :
    factor (Z^100)⁻¹ (i ^^ j)*m^3/F^303 ≤ ((kept i j g (Z^100)⁻¹ F m A).card:ℝ) := by
  let v := (Z^100)⁻¹
  let c := factor v (i ^^ j)
  let U := forks i j g v F m A
  let B := longForks i j g v F m A
  let R := U.filter fun d => ¬ apart F < ‖spanY d‖
  let K := kept i j g v F m A
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hc : 0 < c := factor_pos ht.tiny _
  have he : (B.card:ℝ)+R.card = U.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=U) (fun d => apart F < ‖spanY d‖)
  have hh : c*m^3/F^301 ≤ U.card := H.fork_lower
  have h₁ : (R.card:ℝ) ≤ c*m^3/F^303 := H.near_sum (filter_subset ..)
    (fun _ hd => le_of_not_gt (mem_filter.mp hd).2)
  have hk : ((B.image (key i j g v)).card:ℝ) ≤ c*m^2*F^2302 := H.key_bound (filter_subset ..)
  have h₂ : (B.card:ℝ) ≤ K.card + c*m^3/F^303 := by
    apply (frequent_card B (key i j g v) (by positivity : 0 ≤ m/F^3000)).trans
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans
    field_simp
    exact one_le_pow₀ (by linarith [ht.wide])
  have h₃ : 3*(c*m^3/F^303) ≤ c*m^3/F^301 := by field_simp; nlinarith [ht.wide]
  change c*m^3/F^303 ≤ (K.card:ℝ)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kept_overlap (hd : d ∈ kept i j g (Z^100)⁻¹ F m A)
    (he : ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ (x,y)) :
    apart F/2 ≤ ‖x-y‖ := by
  have hh := H.cluster.apart_big H.scale
  have hs := (kept_in hd).2
  have hx := (abs_norm_sub_norm_le ..).trans (ends_near H.cluster.tiny he)
  linarith [abs_le.mp hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kept_pairs :
    m^2/F^5000 ≤ (((kept i j g (Z^100)⁻¹ F m A).image (ends (Z^100)⁻¹)).card:ℝ) := by
  let v := (Z^100)⁻¹
  let c := factor v (i ^^ j)
  let K := kept i j g v F m A
  have ht := H.cluster
  have hf := ht.Fpos
  have hm := one_pos.trans_le ht.min
  have hc : 0 < c := factor_pos ht.tiny _
  have hv : 0 < v := ht.tiny
  have hu : (K.card:ℝ) ≤ (K.image (ends v)).card*(c*m*F^4452) := by
    apply occupancy le_rfl (by positivity)
    intro d h
    let x := d.1.1.2
    let y := d.2.1.2
    let T := K.filter fun b => ends v b = ends v d
    have he : ∀ b ∈ T, ends v b = bothLabels v (x,y) := fun _ h => (mem_filter.mp h).2
    obtain ⟨h₁,h₂,-⟩ := fork_in (kept_in h).1
    have hx : ‖x‖ ≤ 1 := ht.unit _ (endpt_mem (e:=true) (H.good h₁))
    have hy : ‖y‖ ≤ 1 := ht.unit _ (endpt_mem (e:=true) (H.good h₂))
    have hh : apart F/2 ≤ max v ‖x-y‖ :=
      (H.kept_overlap (x:=x) (y:=y) h rfl).trans (le_max_right ..)
    apply (H.fork_radius (T:=T) (fun _ h => (kept_in (mem_filter.mp h).1).1) he
      ((norm_sub_le ..).trans (by linarith))).trans
    have hp := apart_pos hf
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 500) (half_pos hp) hh) (by
        change 0 ≤ c*m*F^450; positivity)).trans
    change 500/(apart F/2)*(c*m*F^450) ≤ c*m*F^4452
    rw [apart_formula]
    field_simp
    nlinarith [ht.wide]
  apply cancel_mul_power (mul_pos hc hm) hf 4452
  apply le_trans _ (H.kept_card.trans hu)
  change _ ≤ c*m^3/F^303
  field_simp
  exact one_le_pow₀ (by linarith [ht.wide])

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
def deltaOf {G : Type*} [Sub G] (p : G × G) := p.1 - p.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.end_mem (H : Scene P n Z F m i j g A)
    (hd : d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ends (Z^100)⁻¹ d ∈ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹ :=
  mem_product.mpr ⟨H.id_mem _ (fork_in hd).1,H.id_mem _ (fork_in hd).2.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.diff_pop (H : Scene P n Z F m i j g A)
    (hd : d ∈ kept i j g (Z^100)⁻¹ F m A) :
    m/F^3002 ≤ ((atKey (labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹)
      deltaOf (diff (Z^100)⁻¹ d)).card:ℝ) := by
  let v := (Z^100)⁻¹
  let f := key i j g v
  let T := atKey (longForks i j g v F m A) f (f d)
  let L := labels P v
  let B := atKey (L ×ˢ L) deltaOf (diff v d)
  have ht : T ⊆ forks i j g v F m A := (filter_subset ..).trans (filter_subset ..)
  have hk (a) (ha : a ∈ T) : f a = f d := (mem_filter.mp ha).2
  have hs : ∀ a ∈ T, ends v a ∈ B := fun a ha =>
    mem_filter.mpr ⟨H.end_mem (ht ha),congrArg Prod.snd (hk _ ha)⟩
  have he : (T.card:ℝ) ≤ B.card*(169:ℝ) := by
    apply count_by hs le_rfl (by norm_num)
    exact fun U hu hh => H.repeat_bound (hu.trans ht) hh
      (fun _ h _ h' => (hk _ (hu h)).trans (hk _ (hu h')).symm)
  have hm := one_pos.trans_le H.cluster.min
  have hf := H.cluster.Fpos
  have h₁ : m/F^3000 ≤ (T.card:ℝ) := (mem_filter.mp hd).2
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 169)
  apply le_trans _ (h₁.trans he)
  field_simp
  nlinarith [H.cluster.wide]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Scene.diff_graph (H : Scene P n Z F m i j g A) :
    ∃ R ⊆ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹,
      m^2/F^5000 ≤ (R.card:ℝ) ∧ ((R.image deltaOf).card:ℝ) ≤ m*F^3100 := by
  let v := (Z^100)⁻¹
  let R := (kept i j g v F m A).image (ends v)
  let L := labels P v
  refine ⟨R,?_,H.kept_pairs,?_⟩
  · intro a ha
    obtain ⟨d,h,rfl⟩ := mem_image.mp ha
    exact H.end_mem (kept_in h).1
  have hx : (R.image deltaOf).card*(m/F^3002) ≤ ((L ×ˢ L).card:ℝ) := by
    apply count_popular (f:=deltaOf)
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨d,h,rfl⟩ := mem_image.mp hr
    exact H.diff_pop h
  have hm := one_pos.trans_le H.cluster.min
  have hf := H.cluster.Fpos
  have hl : (L.card:ℝ) ≤ m*F^48 := H.cluster.label_cap
  apply cancel_div_power hm hf 3002
  apply hx.trans
  rw [card_product,Nat.cast_mul]
  apply le_trans (b:=m*F^48*(m*F^48)) (by gcongr)
  field_simp
  exact one_le_pow₀ (by linarith [H.cluster.wide])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.diff_graph (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 16) :
    ∃ R ⊆ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹,
      m^2/F^5000 ≤ (R.card:ℝ) ∧ ((R.image deltaOf).card:ℝ) ≤ m*F^3100 := by
  obtain ⟨i,j,g,A,h,ha⟩ := ht.free_sample q hz hf hs
  exact (Scene.mk h ht hz ha).diff_graph

end Erdos89.Spatial

end
end


/- LumpCover -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Spatial
namespace BSG

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {X : Finset α} {Y : Finset β} {R : Finset (α × β)} {K M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def left (R : Finset (α × β)) (X : Finset α) (y : β) :=
  X.filter fun x => (x,y) ∈ R
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def common (R : Finset (α × β)) (Y : Finset β) (p : α × α) :=
  Y.filter fun y => (p.1,y) ∈ R ∧ (p.2,y) ∈ R
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bad (R : Finset (α × β)) (Y : Finset β) (t : ℝ) (p : α × α) :=
  ((common R Y p).card:ℝ) < t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def faults (R : Finset (α × β)) (X : Finset α) (Y : Finset β) (t : ℝ) :=
  (X ×ˢ X).filter (bad R Y t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem left_sum (hr : R ⊆ X ×ˢ Y) :
    ∑ y ∈ Y, ((left R X y).card:ℝ) = R.card := by
  have he : (X ×ˢ Y).filter (· ∈ R) = R := by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => hr h
  conv_rhs => rw [← he]
  simp only [left,card_filter,Nat.cast_sum]
  rw [sum_product_right]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fault_sum {t : ℝ} (R : Finset (α × β)) (X : Finset α) (Y : Finset β) (ht : 0 ≤ t) :
    ∑ y ∈ Y, ((faults R (left R X y) Y t).card:ℝ) ≤ (X.card:ℝ)^2*t := by
  let S := faults R X Y t
  have he (y : β) : faults R (left R X y) Y t =
      S.filter (fun p => (p.1,y) ∈ R ∧ (p.2,y) ∈ R) := by
    ext p; simp only [faults,S,left,mem_filter,mem_product]; tauto
  have hh : (∑ y ∈ Y, ((faults R (left R X y) Y t).card:ℝ)) =
      ∑ p ∈ S, ((common R Y p).card:ℝ) := by
    simp only [he,common,card_filter,Nat.cast_sum]
    rw [sum_comm]
  rw [hh]
  apply (sum_le_card_nsmul S _ t (fun p hp => le_of_lt (mem_filter.mp hp).2)).trans
  rw [nsmul_eq_mul]
  have hs : S.card ≤ X.card^2 := (card_filter_le ..).trans_eq (by rw [card_product,sq])
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem neighborhood (hm : 0 < M) (hk : 10 ≤ K)
    (hx : (X.card:ℝ) ≤ M*K) (hy : (Y.card:ℝ) ≤ M*K) (hr : R ⊆ X ×ˢ Y)
    (he : M^2/K ≤ R.card) :
    ∃ U ⊆ X, M/K^3 ≤ U.card ∧ ((faults R U Y (M/K^10)).card:ℝ) ≤ (U.card:ℝ)^2/100 := by
  have hk' : 0 < K := by linarith
  let t := M/K^10
  let d := M/K^3
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 < t := by unfold t; positivity
  let U := left R X
  let E (y) : ℝ := (faults R (U y) Y t).card
  have hE (y) : 0 ≤ E y := Nat.cast_nonneg _
  have hh : ∑ y ∈ Y, (d + 100*E y/d) < ∑ y ∈ Y, ((U y).card:ℝ) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← mul_sum]
    apply lt_of_lt_of_le _ (he.trans_eq (left_sum hr).symm)
    calc
      _ ≤ M*K*d + 100*((M*K)^2*t)/d := by
        have hs : (∑ y ∈ Y, E y) ≤ (M*K)^2*t :=
          (fault_sum R X Y ht.le).trans (by gcongr)
        gcongr
      _ = M^2/K * (1/K+100/K^4) := by unfold d t; field_simp
      _ < M^2/K := by
        apply mul_lt_of_lt_one_right (by positivity)
        have hh₁ := div_le_div_of_nonneg_left zero_le_one (by norm_num) hk
        have hh₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 100)
          (by norm_num) (pow_le_pow_left₀ (by norm_num) hk 4)
        norm_num at hh₁ hh₂ ⊢
        linarith
  obtain ⟨y,hy',h⟩ := exists_lt_of_sum_lt hh
  have h₁ : d ≤ ((U y).card:ℝ) := le_trans
    (le_add_of_nonneg_right (by have := hE y; positivity)) h.le
  refine ⟨U y,filter_subset ..,h₁,?_⟩
  have h₂ : 100*E y/d ≤ ((U y).card:ℝ) := by linarith
  rw [le_div_iff₀ (by norm_num),mul_comm,sq]
  exact ((div_le_iff₀ hd).mp h₂).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

end BSG
end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Spatial
namespace BSG

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {X : Finset α} {Y : Finset β} {R : Finset (α × β)} {K M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def damaged (R : Finset (α × β)) (U : Finset α) (Y : Finset β) (t : ℝ) (x : α) :=
  U.filter fun z => bad R Y t (x,z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fault_rows (R : Finset (α × β)) (U : Finset α) (Y : Finset β) (t : ℝ) :
    ∑ x ∈ U, ((damaged R U Y t x).card:ℝ) = (faults R U Y t).card := by
  simp only [damaged,faults,card_filter,Nat.cast_sum,sum_product]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem core {t : ℝ} (hu : ((faults R X Y t).card:ℝ) ≤ (X.card:ℝ)^2/100)
    (hx : 0 < (X.card:ℝ)) :
    ∃ A ⊆ X, (X.card:ℝ)/2 ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A,
      ∃ Z ⊆ X, (X.card:ℝ)/2 ≤ Z.card ∧
        ∀ z ∈ Z, t ≤ ((common R Y (x,z)).card:ℝ) ∧ t ≤ ((common R Y (y,z)).card:ℝ) := by
  let D := damaged R X Y t
  let A := X.filter fun x => ((D x).card:ℝ) ≤ (X.card:ℝ)/4
  have ha (x) (h : x ∈ A) : ((D x).card:ℝ) ≤ (X.card:ℝ)/4 := (mem_filter.mp h).2
  refine ⟨A,filter_subset ..,?_,?_⟩
  · have hd : ((X\A).card:ℝ)*(X.card/4:ℝ) ≤ (X.card:ℝ)^2/100 := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ ((fault_rows R X Y t).le.trans hu)
      refine le_trans (b:= ∑ x ∈ X\A, ((D x).card:ℝ)) (sum_le_sum fun x h =>
        le_of_not_ge fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩)) ?_
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
    have hh : (X.card:ℝ) ≤ ((X\A).card:ℝ)+A.card :=
      by exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=A))
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_le_mul_of_nonneg_left hh hx.le,sq_nonneg (X.card:ℝ)]
  intro x hx y hy
  let B := D x ∪ D y
  have hh : (X.card:ℝ) ≤ ((X\B).card:ℝ)+(D x).card+(D y).card := by
    rw [add_assoc]
    exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=B)).trans
      (Nat.add_le_add_left (card_union_le ..) _)
  refine ⟨X\B,sdiff_subset,by linarith [ha x hx,ha y hy],?_⟩
  intro z hz
  obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
  exact ⟨le_of_not_gt fun h => hb (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)),
    le_of_not_gt fun h => hb (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))⟩

end BSG
end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Spatial
namespace BSG

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {X : Finset α} {Y : Finset β} {R : Finset (α × β)} {K M : ℝ}

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {D A B : Finset G}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def report (x y : G) (p : (_ : G) × G × G) : (G × G) × G × G :=
  ((x-p.2.1,p.1-p.2.1),(p.1-p.2.2,y-p.2.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def balance (p : (G × G) × G × G) : G := p.1.1 - p.1.2 + (p.2.1 - p.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def four (D : Finset G) := (D ×ˢ D) ×ˢ D ×ˢ D

omit [DecidableEq G] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem report_inj (x y : G) : Function.Injective (report x y) := by
  rintro ⟨z,a,b⟩ ⟨w,c,d⟩ h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain ⟨ha,hz⟩ := Prod.mk.inj e
  obtain ⟨_,hb⟩ := Prod.mk.inj f
  have ea : a = c := sub_right_inj.mp ha
  have eb : b = d := sub_right_inj.mp hb
  subst c d
  have ew : z = w := sub_left_inj.mp hz
  subst w; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem walk_count {R : Finset (G × G)} {x y : G} {t : ℝ} (ht : 0 ≤ t)
    (hd : R.image deltaOf ⊆ D)
    (hc : ∀ z ∈ A, t ≤ ((common R B (x,z)).card:ℝ) ∧ t ≤ ((common R B (y,z)).card:ℝ)) :
    A.card*t^2 ≤ ((atKey (four D) balance (x-y)).card:ℝ) := by
  let S := A.sigma fun z => common R B (x,z) ×ˢ common R B (y,z)
  have hs : A.card*t^2 ≤ (S.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const,show S = _ from rfl,card_sigma,Nat.cast_sum]
    refine sum_le_sum fun z hz => ?_
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (hc z hz).1 (hc z hz).2 ht (Nat.cast_nonneg _)
  apply hs.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (report x y) _ (report_inj x y).injOn
  rintro ⟨z,a,b⟩ hp
  have hh := mem_product.mp (mem_sigma.mp hp).2
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hh.1).2
  obtain ⟨h₃,h₄⟩ := (mem_filter.mp hh.2).2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨hd (mem_image_of_mem deltaOf h₁),hd (mem_image_of_mem deltaOf h₂)⟩,mem_product.mpr
    ⟨hd (mem_image_of_mem deltaOf h₄),hd (mem_image_of_mem deltaOf h₃)⟩⟩,?_⟩
  simp only [balance,report]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extract {R : Finset (G × G)} (hm : 0 < M) (hk : 10 ≤ K)
    (ha : (A.card:ℝ) ≤ M*K) (hb : (B.card:ℝ) ≤ M*K) (hr : R ⊆ A ×ˢ B)
    (he : M^2/K ≤ R.card) (hd : ((R.image deltaOf).card:ℝ) ≤ M*K) :
    ∃ S ⊆ A, M/K^4 ≤ S.card ∧ ((S-S).card:ℝ) ≤ M*K^28 := by
  have hk' : 0 < K := by linarith
  obtain ⟨U,hu,hu',hc⟩ := neighborhood hm hk ha hb hr he
  obtain ⟨S,hs,h₁,h₂⟩ := core hc (lt_of_lt_of_le (by positivity) hu')
  have hh : M/K^4 ≤ (U.card:ℝ)/2 := by
    apply le_trans _ (div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 2))
    field_simp; linarith
  refine ⟨S,hs.trans hu,hh.trans h₁,?_⟩
  let D := R.image deltaOf
  have ht : (S-S).card*(M/K^4*(M/K^10)^2) ≤ ((four D).card:ℝ) := by
    apply count_popular (f:=balance)
    intro d h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp h
    obtain ⟨Z,_,hz,hz'⟩ := h₂ x hx y hy
    exact (mul_le_mul_of_nonneg_right (hh.trans hz) (sq_nonneg _)).trans
      (walk_count (by positivity) Subset.rfl hz')
  apply le_of_mul_le_mul_right _ (show 0 < M/K^4*(M/K^10)^2 by positivity)
  apply ht.trans
  simp only [four,card_product,Nat.cast_mul]
  calc
    _ ≤ M*K*(M*K)*(M*K*(M*K)) := by unfold D; gcongr
    _ = _ := by field_simp

end BSG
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Lump (F m : ℝ) (X : Finset Label) :=
  m/F^20000 ≤ X.card ∧ ((X-X).card:ℝ) ≤ m*F^140000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.lump (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 16) :
    ∃ X ⊆ labels P (Z^100)⁻¹, Lump F m X := by
  have hm := one_pos.trans_le ht.min
  have hh : 1 ≤ F := by linarith [ht.wide]
  have hk : 10 ≤ F^5000 := (show 10 ≤ F by linarith [ht.wide]).trans
    (le_self_pow₀ hh (by decide))
  have hl := ht.label_cap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (by decide : 48 ≤ 5000)) hm.le)
  obtain ⟨R,hr,he,h⟩ := ht.diff_graph q hz hf hs
  obtain ⟨S,hs,ha,hd⟩ := BSG.extract hm hk hl hl hr he
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide)) hm.le))
  rw [← pow_mul] at ha hd
  exact ⟨S,hs,ha,hd⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Pieces (P : Finset ℂ) (v F m : ℝ) (I : Finset (Finset Label)) :=
  (∀ X ∈ I, X ⊆ labels P v ∧ Lump F m X) ∧ Set.PairwiseDisjoint (I : Set (Finset Label)) id

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem maximal_pieces (P : Finset ℂ) (v F m : ℝ) :
    ∃ I, Pieces P v F m I ∧ ∀ J, Pieces P v F m J → J.card ≤ I.card := by
  let T := ((labels P v).powerset.powerset).filter (Pieces P v F m)
  have hn : T.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨by simp,?_⟩⟩
    simp [Pieces]
  obtain ⟨I,hI,h⟩ := exists_max_image T Finset.card hn
  exact ⟨I,(mem_filter.mp hI).2,fun J hJ =>
    h J (mem_filter.mpr ⟨mem_powerset.mpr fun _ hx =>
      mem_powerset.mpr (hJ.1 _ hx).1,hJ⟩)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Pieces.small (h : Pieces P (Z^100)⁻¹ F m I) (ht : Cluster P n Z F m) :
    (I.card:ℝ) ≤ F^20048 := by
  have hm := one_pos.trans_le ht.min
  have hf := ht.Fpos
  have hs : I.biUnion id ⊆ labels P (Z^100)⁻¹ := by
    intro a ha
    obtain ⟨X,hx,ha⟩ := mem_biUnion.mp ha
    exact (h.1 X hx).1 ha
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans ht.label_cap
  rw [card_biUnion h.2,Nat.cast_sum] at he
  have hb := (sum_le_sum fun _ hx => (h.1 _ hx).2.1).trans he
  rw [sum_const,nsmul_eq_mul] at hb
  apply cancel_div_power hm hf 20000
  exact hb.trans_eq (by field_simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Pieces.insert (h : Pieces P v F m I) (hx : X ⊆ labels P v)
    (hl : Lump F m X) (hd : Disjoint X (I.biUnion id)) : Pieces P v F m (insert X I) := by
  constructor
  · intro Y hy
    rcases mem_insert.mp hy with rfl|h'
    · exact ⟨hx,hl⟩
    exact h.1 _ h'
  rw [coe_insert,Set.pairwiseDisjoint_insert]
  exact ⟨h.2,fun Y hy _ => disjoint_left.mpr fun _ hx' hy' =>
    disjoint_left.mp hd hx' (mem_biUnion.mpr ⟨Y,hy,hy'⟩)⟩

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

structure Covered (P : Finset ℂ) (n b : ℕ) (Z F m : ℝ) (I : Finset (Finset Label)) : Prop where
  cluster : Cluster P n Z F m
  few : Few P n b
  dense : Dense P n b 16
  cover : labels P (Z^100)⁻¹ ⊆ I.biUnion id
  lumps : ∀ X ∈ I, Lump F m X ∧ (X.card:ℝ) ≤ m*F^48
  number : (I.card:ℝ) ≤ F^20048

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Cluster.cover (ht : Cluster P n Z F m) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 64) :
    ∃ E ⊆ P, ∃ I, Covered E n b Z F m I := by
  let v := (Z^100)⁻¹
  obtain ⟨I,hI,hi⟩ := maximal_pieces P v F m
  let D := I.biUnion id
  let T := P.filter fun x => label v x ∉ D
  let E := P.filter fun x => label v x ∈ D
  have hT : Whole v T P := by
    convert Whole.choose P v (· ∉ D) using 1
    ext; simp [T]
  have he : Whole v E P := by
    convert Whole.choose P v (· ∈ D) using 1
    ext; simp [E]
  have hh : ¬Dense T n b 16 := by
    intro h
    obtain ⟨X,hx,hl⟩ := (ht.subset hT).lump q hz (hf.sub hT.sub) h
    have hd : Disjoint X D := by
      apply disjoint_left.mpr
      intro a ha had
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hx ha)
      exact (mem_filter.mp hx).2 had
    have h₀ : X ∉ I := by
      intro hx'
      have hm := one_pos.trans_le ht.min
      have hf := ht.Fpos
      have hp : 0 < (X.card:ℝ) := lt_of_lt_of_le (by positivity) hl.1
      obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hp)
      exact disjoint_left.mp hd ha (mem_biUnion.mpr ⟨X,hx',ha⟩)
    have h₁ := hi _ (hI.insert (hx.trans (image_mono _ hT.sub)) hl hd)
    rw [card_insert_of_notMem h₀] at h₁
    omega
  refine ⟨E,he.sub,I,ht.subset he,hf.sub he.sub,?_,?_,?_,hI.small ht⟩
  · have hc : (E.card:ℝ)+(T.card:ℝ) = P.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=P) (fun x => label v x ∈ D)
    unfold Dense at hh hs ⊢
    push Not at hh
    have he' : (T.card:ℝ) ≤ E.card := by
      by_contra! hn
      have hw : (P.card:ℝ) ≤ 2*T.card := by linarith
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) q.pos.le]
    have hw : (P.card:ℝ) ≤ 2*E.card := by linarith
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) q.pos.le]
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  · exact fun X hx => ⟨(hI.1 X hx).2,(Nat.cast_le.mpr (card_le_card
      (hI.1 X hx).1)).trans ht.label_cap⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.cover (ht : Traffic P n Z F) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hf : Few P n b) (hs : Dense P n b 256) :
    ∃ E ⊆ P, ∃ m I, Covered E n b Z F m I := by
  obtain ⟨m,E,hE,he,hd⟩ := ht.get_cluster hf q hz hs
  obtain ⟨A,ha,I,hI⟩ := he.cover q hz (hf.sub hE) hd
  exact ⟨A,ha.trans hE,m,I,hI⟩

end Erdos89.Spatial

end
end
