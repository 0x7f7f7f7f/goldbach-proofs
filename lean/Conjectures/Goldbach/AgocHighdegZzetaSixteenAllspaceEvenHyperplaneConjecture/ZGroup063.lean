import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup062

-- SPDX-License-Identifier: Apache-2.0

section
-- PortionMass
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}

lemma Footprint.boxed (h₀ : Footprint D M T h o) (hx : x ∈ cell o h) :
    x ∈ box K (D:ℤ) T := by
  rw [mem_box]
  have hs : (8:ℝ)*h ≤ T := by exact_mod_cast h₀.short
  rw [show x-center K D T = x-o+(o-center K D T) by abel]
  exact (ht_add_le _ _).trans
    (by linarith only [hs,h₀.loc,Linear.small hx,Nat.cast_nonneg (α:=ℝ) T])

lemma supported (hp : portionPrime I a T h o δ x ≠ 0) :
    x ∈ cell o h ∧ Ideal.Quotient.mk I x = a ∧ Prime x := by
  obtain ⟨hx,he,hu⟩ := hit hp
  refine ⟨?_,he,hu⟩
  rw [cell_mem,cube_mem]
  intro i
  have hh := (cube_mem _ _).mp (cell_mem.mp hx) i
  omega

lemma portion_le (I : Ideal O) (a : O ⧸ I) (T h : ℕ) (o : O) (δ : ℝ) (x : O) :
    |portionPrime I a T h o δ x| ≤ fare T := by
  have hh := Factors.range I a T (cell o (h-margin δ T)) x
  rw [portionPrime,abs_of_nonneg hh.1]
  exact hh.2

lemma portion_weight (I : Ideal O) (a : O ⧸ I) (T h : ℕ) (o : O) (δ : ℝ)
    (S : Finset O) : weight S (portionPrime I a T h o δ) ≤ (cell o h).card*fare T := by
  have hs : ∑ x ∈ S, |portionPrime I a T h o δ x| =
      ∑ x ∈ S ∩ cell o h, |portionPrime I a T h o δ x| := by
    symm
    refine sum_subset (inter_subset_left) fun x hx hno => ?_
    rw [show portionPrime I a T h o δ x = 0 from by
      by_contra hp
      exact hno (mem_inter.mpr ⟨hx,(supported hp).1⟩),abs_zero]
  rw [Arcs.weight,hs]
  exact (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁:=S))
    (by intros; exact abs_nonneg _)).trans (sum_le_card_nsmul _ _ _
      (fun x _ => portion_le _ _ _ _ _ _ x) |>.trans_eq (by rw [nsmul_eq_mul]))

open Brun
lemma gain_eq (hi : J ≤ I) (hI : I ≠ 0) (hJ : J ≠ 0) (ha : IsUnit j₁) (hb : IsUnit j₂)
    (U V : Finset O) :
    gain U V J (lifts hi j₁) (lifts hi j₂) = U.card*(V.card / (1000 * (phi I)^2)) := by
  let _ := finite_res hI
  let _ := Fintype.ofFinite (O ⧸ I)
  have hp := phi_pos hI
  have hp' := phi_pos hJ
  unfold gain
  rw [show ((lifts hi j₁).card:ℝ) = phi J / phi I by
        rw [eq_div_iff hp.ne',mul_comm,lift_count hi ha],
    show ((lifts hi j₂).card:ℝ) = phi J / phi I by
        rw [eq_div_iff hp.ne',mul_comm,lift_count hi hb]]
  field_simp


end
end Sixteen.Front.Geometry

end

section
-- ArcScale
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}

structure Envelope (I : Ideal O) (M D G Q : ℕ) (r : ℝ) : Prop where
  pos : 1 ≤ M
  large : 100000000 ≤ r
  cost : Arcs.cost ≤ r
  size : ht (1:O) ≤ r
  cube : (M:ℝ)^32 ≤ r
  bound : geoConst K * (M+1:ℝ) ≤ r
  breadth : (D:ℝ) ≤ r
  curve : (G:ℝ)*D^2 ≤ r
  norm : 10000*(phi I)^2 ≤ r
  lower : r^600 ≤ Q
  upper : (Q:ℝ) ≤ r^601

structure Span (T : ℕ) (δ r : ℝ) : Prop where
  time : r^10000 ≤ T
  small : fare T ≤ r
  cost : r^10000 ≤ exp (δ*clockT T)
  valid : 0 ≤ clockT T

variable (e : Envelope I M D G Q r)
include e

lemma Envelope.one : 1 ≤ r := by linarith only [e.large]
lemma Envelope.positive : 0 < r := lt_of_lt_of_le zero_lt_one e.one
lemma Envelope.power {i j : ℕ} (hh : i ≤ j) : r^i ≤ r^j :=
  pow_le_pow_right₀ e.one hh
lemma Envelope.base {i : ℕ} (hi : 1 ≤ i) : r ≤ r^i := by
  simpa using e.power hi

lemma Envelope.qpos : 1 ≤ Q := by exact_mod_cast e.one.trans ((e.base (by decide)).trans e.lower)
lemma Envelope.maxq : ((Q^8:ℕ):ℝ) ≤ r^5000 := by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) e.upper 8).trans
    (by rw [←pow_mul];exact e.power (by decide))

lemma Envelope.chill (T : ℕ) : chilled T Q * T ≤ r^610 := by
  have hr := e.positive
  refine le_trans (b:=(64:ℝ)*Q) ?_ ?_
  · rw [chilled,mul_assoc]
    rcases Nat.eq_zero_or_pos T with h|h
    · rw [h,Nat.cast_zero,mul_zero,mul_zero];positivity
    rw [div_mul_cancel₀ _ (by positivity)]
  · refine (mul_le_mul (by linarith only [e.large] : (64:ℝ)≤r) e.upper
      (by positivity) hr.le).trans ?_
    rw [←pow_succ']
    exact e.power (by decide)

lemma Envelope.minimum (h : Span T δ r) : 0 < T :=
  Nat.cast_pos (α:=ℝ) |>.mp ((pow_pos e.positive _).trans_le h.time)

lemma Envelope.radius_small (h : Span T δ r) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    r^2000 * margin δ T ≤ T := by
  have hx : 16*r^2000 ≤ r^10000 := by
    exact (mul_le_mul_of_nonneg_right (by linarith only [e.large] : (16:ℝ) ≤ r)
      (pow_nonneg e.positive.le 2000)).trans (by rw [←pow_succ'];exact e.power (by decide))
  have hv := (mul_le_mul_of_nonneg_left (hx.trans h.cost) (Nat.cast_nonneg _)).trans
    (margin_bound hδ hδ' (e.minimum h) h.valid)
  linarith only [hv]


end
end Sixteen.Front.Geometry

end

section
-- SweepRegion
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable (e : Envelope I M D G Q r)
include e

lemma Envelope.direct (hu : Span U δ r) : r^10000 ≤ (M*U:ℕ) :=
  hu.time.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ e.pos))

lemma Envelope.region (hu : Span U δ r) (hv : Span V δ r) (ht : T = U*V) :
    Arcs.Region T (M*U) (M*V) Q (r^4) (r^26) := by
  have hr := e.positive
  have hh := e.large
  subst T
  refine ⟨Nat.mul_pos (e.minimum hu) (e.minimum hv),one_le_pow₀ e.one,?_,?_,?_,?_,?_,?_,
    by positivity,?_⟩
  · exact le_trans (by norm_num;linarith only [hh]) (e.base (by decide))
  · rw [←pow_mul]
    exact (mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ r by linarith)
      (pow_nonneg hr.le _)).trans (by rw [←pow_succ'];exact (e.power (by decide)).trans (e.direct hu))
  · rw [←pow_mul];exact (e.power (by decide)).trans (e.direct hv)
  · rw [Nat.cast_mul U]
    exact (mul_le_mul (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ e.pos))
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ e.pos)) (by positivity)
      (by positivity)).trans (by rw [mul_assoc];exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ e.one))
  · rw [←pow_mul]
    exact (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ r by linarith)
      (pow_nonneg hr.le _)).trans (by rw [←pow_succ'];exact (e.power (by decide)).trans e.lower)
  · exact e.size.trans ((e.base (by decide)).trans (e.direct hu))
  · exact (mul_le_mul_of_nonneg_right e.cost (by positivity)).trans
      (by rw [←pow_mul,←pow_succ']; exact e.power (by decide))

lemma Envelope.slack (hu : Span U δ r) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (margin δ U:ℝ) ≤ U := by
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ e.one)).trans
    (e.radius_small hu hδ hδ')

lemma Envelope.buffer (hu : Span U δ r) (hv : Span V δ r) (ht : T = U*V)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    r^2000 * radius (M*U) (M*V) (margin δ U) (margin δ V) ≤ 2*r*T := by
  have hl := e.radius_small hu hδ hδ'
  have hh := e.radius_small hv hδ hδ'
  have hk : 0 ≤ (geoConst K) := (geoConst_pos K).le
  have hc := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (M*U)))
  have hd := mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ ((M*V:ℕ):ℝ)+margin δ V by positivity)
  have he := mul_le_mul_of_nonneg_left (e.slack hv hδ hδ') (Nat.cast_nonneg (α:=ℝ) U)
  rw [radius,ht]
  push_cast at hc hd ⊢
  have hh' := mul_le_mul_of_nonneg_right e.bound (show (0:ℝ) ≤ (U:ℝ)*V by positivity)
  have hf := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc hd) he) hk
  linarith only [hf,hh',show 0 ≤ (geoConst K)*((U:ℝ)*V) by positivity]


end
end Sixteen.Front.Geometry

end

section
-- PairError
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}
variable (e : Envelope I M D G Q r)
include e
lemma Envelope.cancel {a b : ℝ} (n : ℕ) (h : r^n*a ≤ r^n*b) : a ≤ b :=
  (mul_le_mul_iff_right₀ (pow_pos e.positive n)).mp h

set_option maxRecDepth 4096 in

lemma Envelope.lag (hu : Span U δ r) (hv : Span V δ r) (ht : T = U*V)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    r^6 * (chilled T Q * radius (M*U) (M*V) (margin δ U) (margin δ V)) ≤ 1 := by
  have hr := e.positive
  refine e.cancel 620 ?_
  have he := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (e.power (by decide : 620 ≤ 2000)) (radius_pos _ _ _ _)).trans (e.buffer hu hv ht hδ hδ'))
    (mul_nonneg (pow_nonneg hr.le 6) (chilled_pos T Q))
  have hf := mul_le_mul_of_nonneg_left (e.chill T) (show 0 ≤ 2*r^7 by positivity)
  have hg : 2*r^7*r^610 ≤ r^620 := by
    rw [mul_assoc,←pow_add]
    exact (mul_le_mul_of_nonneg_right (by linarith only [e.large] : (2:ℝ)≤r)
      (by positivity)).trans (by rw [←pow_succ'];exact e.power (by decide))
  linarith only [he,hf,hg]

lemma Envelope.box_ratio (h₁ : Footprint D M U u₁ o₁) (h₂ : Footprint D M V v₁ o₂) :
    ((((M*U:ℕ):ℝ))*((M*V:ℕ):ℝ))^8 ≤ r*((cell o₁ u₁).card*(cell o₂ v₁).card:ℝ) := by
  have hr := e.positive
  have hu := Nat.cast_le (α:=ℝ) |>.mpr h₁.wide
  have hv := Nat.cast_le (α:=ℝ) |>.mpr h₂.wide
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mul_le_mul (Nat.mul_le_mul_left M h₁.wide)
      (Nat.mul_le_mul_left M h₂.wide))) 8
  rw [Linear.size,Linear.size]
  simp only [Nat.cast_pow,Nat.cast_mul,mul_pow] at he ⊢
  exact he.trans ((le_of_eq (by ring : (M:ℝ)^8*((M:ℝ)^8*u₁^8)*
    ((M:ℝ)^8*((M:ℝ)^8*v₁^8)) = (M:ℝ)^32*(u₁^8*v₁^8:ℝ))).trans
      (mul_le_mul_of_nonneg_right e.cube (by positivity)))

lemma Envelope.tax_bill (hu : Span U δ r) (hv : Span V δ r) (ht : T = U*V)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (a b : O ⧸ I) (o₁ o₂ : O) (u₁ v₁ : ℕ) :
    r^4 * tax (M*U) (M*V) (margin δ U) (margin δ V)
      (portionPrime I a U u₁ o₁ δ) (portionPrime I b V v₁ o₂ δ)
      (chilled T Q) ≤ (cell o₁ u₁).card*(cell o₂ v₁).card := by
  have hr := e.positive
  have hl := e.lag hu hv ht hδ hδ'
  have he := (portion_weight I a U u₁ o₁ δ (CMGold.cube K (M*U))).trans
    (mul_le_mul_of_nonneg_left hu.small (Nat.cast_nonneg _))
  have hf := (portion_weight I b V v₁ o₂ δ (CMGold.cube K (M*V))).trans
    (mul_le_mul_of_nonneg_left hv.small (Nat.cast_nonneg _))
  have hg := mul_nonneg (chilled_pos T Q) (radius_pos (M*U) (M*V) (margin δ U) (margin δ V))
  unfold tax
  have hn : 0 ≤ Arcs.weight (CMGold.cube K (M*V)) (portionPrime I b V v₁ o₂ δ) :=
    sum_nonneg fun _ _ => abs_nonneg _
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul he (mul_le_mul_of_nonneg_right hf hg) (mul_nonneg hn hg) (by positivity))
    (pow_nonneg hr.le 4)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤
    ((cell o₁ u₁).card:ℝ)*(cell o₂ v₁).card by positivity)]


end
end Sixteen.Front.Geometry

end

section
-- ArcNoise
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}


def allowance (I : Ideal O) := 1/(2000*(phi I)^2)

lemma allowance_pos (hI : I ≠ 0) : 0 < allowance I := by
  have hp := phi_pos hI
  unfold allowance
  positivity

variable (e : Envelope I M D G Q r)
include e
lemma Envelope.debt {t m x : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) (hx : 0 ≤ x)
    (h₁ : r^4*t ≤ x) (h₂ : m ≤ r*x) (ha : A₀ ≤ r) :
    r * (A₀*(2*t + m/r^4)) ≤ x := by
  have hr := e.positive
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (by positivity)) hr.le).trans ?_
  refine (mul_le_mul_iff_right₀ (pow_pos hr 4)).mp ?_
  have he : 2*r^2+r^3 ≤ r^4 := by
    have hh := e.large
    nlinarith only [mul_le_mul_of_nonneg_right (show 3 ≤ r by linarith) (pow_nonneg hr.le 3),
      mul_le_mul_of_nonneg_right e.one (pow_nonneg hr.le 2)]
  have hf : r^4*(m/r^4) = m := mul_div_cancel₀ m (by positivity)
  linarith only [mul_le_mul_of_nonneg_right he hx,
    mul_le_mul_of_nonneg_left h₁ (pow_nonneg hr.le 2),
    mul_le_mul_of_nonneg_left h₂ (pow_nonneg hr.le 2),
    congrArg (fun w : ℝ => r^2*w) hf]

lemma Envelope.negligible (hu : Span U δ r) (hv : Span V δ r) (ht : T = U*V)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h₁ : Footprint D M U u₁ o₁) (h₂ : Footprint D M V v₁ o₂)
    (hI : I ≠ 0) (hJ : J ≠ 0) (ha : IsUnit j₁) (hb : IsUnit j₂)
    (hi : J ≤ I) (ho : A₀ ≤ r) :
    noise (cell o₁ u₁) (cell o₂ v₁)
      (portionPrime I j₁ U u₁ o₁ δ) (portionPrime I j₂ V v₁ o₂ δ)
      (M*U) (M*V) T Q (margin δ U) (margin δ V) (allowance I) (r^4) A₀ ≤
        gain (cell o₁ u₁) (cell o₂ v₁) J (lifts hi j₁) (lifts hi j₂) := by
  have h := e.debt (tax_nonneg _ _ _ _ _ _ (chilled_pos T Q)) (by positivity) (by positivity)
    (e.tax_bill hu hv ht hδ hδ' j₁ j₂ o₁ o₂ u₁ v₁) (e.box_ratio h₁ h₂) ho
  have hp := phi_pos hI
  have hr := e.positive
  rw [gain_eq hi hI hJ ha hb,noise,allowance]
  have h' := (le_div_iff₀ hr).mpr ((mul_comm _ r).le.trans h)
  have step : (2000:ℝ) * (phi I)^2 ≤ r := by linarith only [e.norm,sq_nonneg (phi I)]
  refine (add_le_add (h'.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) step))
    le_rfl).trans_eq ?_
  ring


end
end Sixteen.Front.Geometry

end

section
-- BoundedMotion
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}
variable (e : Envelope I M D G Q r)
include e

lemma Envelope.rate {x : ℝ} (h : r^620 * x ≤ T) :
    r * chilled T Q * x ≤ 1/10000 := by
  have hr := e.positive
  have hg := e.chill T
  have hh := (mul_le_mul_of_nonneg_left h (mul_nonneg hr.le (chilled_pos T Q))).trans_eq
    (show r * chilled T Q * (T:ℝ) = r*(chilled T Q * (T:ℝ)) by ring)
  have ht : r*(chilled T Q*T) ≤ r^619 := (mul_le_mul_of_nonneg_left hg hr.le).trans
    (by rw [←pow_succ']; exact e.power (by decide : 611 ≤ 619))
  have he := mul_le_mul_of_nonneg_right (show (10000:ℝ) ≤ r by linarith only [e.large])
    (pow_nonneg hr.le 619)
  refine e.cancel 620 ?_
  linarith only [hh,ht,he]

lemma Envelope.slope (hu : Span U δ r) (ht : T = U*(U*w)) (hp : p = D*U) :
    r * chilled T Q * (2*p*w:ℕ) ≤ 1/10000 := by
  have hr := e.positive
  have hc : r^620 * (2*D:ℝ) ≤ U := by
    have hb := mul_le_mul (by linarith only [e.large] : (2:ℝ) ≤ r) e.breadth
      (Nat.cast_nonneg _) hr.le
    refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hr.le _)).trans ?_
    rw [←sq,←pow_add]
    exact (e.power (by decide)).trans hu.time
  apply e.rate
  rw [ht,hp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ U*(w:ℝ) by positivity)]

lemma Envelope.motion (hw : r^1000 ≤ w) (ht : T = U*(U*w)) (hp : p = D*U) :
    r * chilled T Q * G * p^2 ≤ 1/20 := by
  have hr := e.positive
  have hc : r^620 * ((G:ℝ)*D^2) ≤ w :=
    (mul_le_mul_of_nonneg_left e.curve (pow_nonneg hr.le _)).trans
      (by rw [←pow_succ]; exact (e.power (by decide)).trans hw)
  rw [mul_assoc (r*chilled T Q)]
  refine (e.rate ?_).trans (by norm_num)
  rw [ht,hp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (U:ℝ))]

lemma Envelope.air_small {Γ₀ : Type} [AddCommGroup Γ₀] [Fintype Γ₀]
    {c : AddChar Γ₀ ℂ → ℂ} (hh : ampSum univ c ≤ r)
    (hs : r * chilled T Q * N ≤ 1/10000) (s : Finset (AddChar Γ₀ ℂ)) :
    air (1/1000) (chilled T Q) N s c ≤ 1/1000 := by
  have he := pow_le_pow_left₀ (mul_nonneg
    (mul_nonneg (show 0 ≤ ampSum s c from sum_nonneg fun _ _ => norm_nonneg _)
      (chilled_pos T Q)) (Nat.cast_nonneg _))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((amp_le s c).trans hh)
      (chilled_pos T Q)) (Nat.cast_nonneg _)).trans hs) 2
  rw [air,←mul_assoc (ampSum s c)]
  linarith only [he]


end
end Sixteen.Front.Geometry

end

section
-- SignalRange
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}
open Patch
variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ} {i : Vertex} {μ : Batch}

def cutoff (I : Ideal O) := allowance I ^ 2 / 100

structure Audible (φ : O →+ Ξ) (I : Ideal O) (T Q k : ℕ) (r : ℝ)
    (c : AddChar Ξ ℂ → ℂ) : Prop where
  ne : I ≠ 0
  amplitude : ampSum univ c ≤ r
  energy : Arcs.total univ c ≤ 10
  narrow : Fixed.Narrow T Q
  size : (surround I k).absNorm ≤ Q^8
  sparse : ∃ (μ : Batch) (z : O) (τ R : ℝ) (H : ℕ),
    SparseRationals μ φ z τ R H ∧ Closeout k (stamp R z) (cutoff I) ∧
    (∀ ξ, c ξ ≠ 0 → 999/1000 ≤ μ.intensity φ z ξ) ∧
    chilled T Q * H ≤ 1/4 ∧ ((Q^8:ℕ):ℝ) ≤ exp (3*τ)

variable (e : Envelope I M D G Q r)
include e

lemma Envelope.loss_cap (w : Audible φ I T Q k r c)
    (hs : r * chilled T Q * N ≤ 1/10000) :
    cutoff I * Arcs.budget (1/1000) (chilled T Q) N univ c ≤ allowance I ^ 2 := by
  have hb : Arcs.budget (1/1000) (chilled T Q) N univ c ≤ 100 := by
    rw [Arcs.budget]
    linarith only [e.air_small w.amplitude hs univ,w.energy]
  rw [cutoff]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (allowance I))]

set_option maxHeartbeats 600000 in
lemma Envelope.regular (hu : Span U δ r) (hv : Span V δ r) (ht : T = U*V)
    (hδ : δ ≤ 1/1000000)
    (h₁ : Portion I J j₁ hi U M u₁ D o₁ δ)
    (h₂ : Portion I J j₂ hi V M v₁ D o₂ δ)
    (a : Audible φ I T Q k r c)
    (hs : r * chilled T Q * N ≤ 1/10000)
    (hg : FitGrid φ (cell o₁ u₁) (cell o₂ v₁) N (1/1000)) :
    Typical φ (cell o₁ u₁) (cell o₂ v₁)
      (portionPrime I j₁ U u₁ o₁ δ) (portionPrime I j₂ V v₁ o₂ δ) c
      (M*U) (M*V) T Q (margin δ U) (margin δ V) N k (1/1000) (allowance I) (r^4) := by
  obtain ⟨μ,z,τ,R,H,hsp,hco,hsc,hq,hq'⟩ := a.sparse
  exact ⟨h₁.moves,h₂.moves,margin_pos _ _,margin_pos _ _,hg,
    fun x _ => (portion_le _ _ _ _ _ _ x).trans (hu.small.trans (e.base (by decide))),
    fun x _ => (portion_le _ _ _ _ _ _ x).trans (hv.small.trans (e.base (by decide))),
    ⟨_,e.region hu hv ht⟩,
    μ,z,τ,R,cutoff I,δ,clockT U,clockT V,H,hsp,hco,hsc,hq,
    Nat.one_le_pow _ _ e.qpos,hq',h₁.controlled,h₂.controlled,by linarith only [hδ],
    e.maxq.trans ((e.power (by decide)).trans hu.cost),
    e.maxq.trans ((e.power (by decide)).trans hv.cost),
    by unfold cutoff;positivity,(allowance_pos a.ne).le,e.loss_cap a hs⟩


end
end Sixteen.Front.Geometry

end

section
-- AttainedMean
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}
open Patch
variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ} {i : Vertex} {μ : Batch}
open Angles (Flat central)
variable {m₀ h₀ : ℕ} {S₀ : Finset ℕ} {a₀ : ℝ}
  {q₀ : Cluster m z ε η a₀ C T h S₀} {hj : J ≤ frozenLevel m} 
  {l₁ l₂ : O ⧸ frozenLevel m}
  [Fintype (Γ n)] {π₀ : Γ n →+ (O ⧸ J)}
  {α : AddChar (Γ n) ℂ → ℝ} {c₀ : AddChar (Γ n) ℂ → ℂ}
  {A₁ : Finset O}

variable (e : Envelope (frozenLevel m) M D G Q r)
include e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem Envelope.average (hu : Span U δ r) (hv : Span V δ r) (ht : T = U*V)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/1000000)
    (h₁ : Portion (frozenLevel m) J l₁ hj U M u₁ D o₁ δ)
    (h₂ : Portion (frozenLevel m) J l₂ hj V M v₁ D o₂ δ)
    (a : Audible (gridMap n) (frozenLevel m) T Q k r c₀)
    (hJ : J = surround (frozenLevel m) k)
    (htn : Tuned q₀ π₀ B Z)
    (hb : Passband (gridMap n) (frozenLevel m) α)
    (hc : c₀ = Fixed.observed (paint q₀ n i) α)
    (hcp : Fixed.Cap π₀ (targetSet q₀ hj i) c₀)
    (hs : r * chilled T Q * N ≤ 1/10000)
    (hg : FitGrid (gridMap n) (cell o₁ u₁) (cell o₂ v₁) N (1/1000))
    (hw : Curves (gridMap n) J B (r * chilled T Q) (cell o₁ u₁) (cell o₂ v₁) A₁ N)
    (hf : FitsPair (cell o₁ u₁) (cell o₂ v₁) A₁ N)
    (hl : IsUnit l₁) (hl' : IsUnit l₂)
    (hh : l₁*l₂ = Ideal.Quotient.mk (frozenLevel m) (mark q₀ i)) :
    (cell o₁ u₁).card*((cell o₂ v₁).card / (1000 * (phi (frozenLevel m))^2)) ≤
      (Arcs.listen (gridMap n) (M*U) (M*V) univ c₀
        (portionPrime (frozenLevel m) l₁ U u₁ o₁ δ)
        (portionPrime (frozenLevel m) l₂ V v₁ o₂ δ)).re := by
  have hQ : J.absNorm ≤ Q^8 := hJ.symm ▸ a.size
  have hd := e.regular hu hv ht hδ' h₁ h₂ a hs hg
  have hm := e.negligible hu hv ht hδ (by linarith) h₁.foot h₂.foot a.ne htn.nonzero hl hl' hj a.amplitude
  have hp := htn.provide hj hb hc hQ a.narrow hcp (by norm_num : (0:ℝ)<1/1000) le_rfl
    (e.air_small a.amplitude hs _) hw (mul_le_mul_of_nonneg_right
      ((amp_le _ _).trans a.amplitude) (chilled_pos T Q)) hf h₁.spread h₂.spread hl hh
  rw [← gain_eq hj a.ne htn.nonzero hl hl']
  exact mean_lower hd a.ne hJ hQ a.narrow hp hm


end
end Sixteen.Front.Geometry

end

section
-- UpperPortion
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}
open Patch
variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ} {i : Vertex} {μ : Batch}

lemma Portion.sum_le (s : Portion I J j₁ hi T M h D o δ)
    (hI : I ≠ 0) (ha : IsUnit j₁) :
    (∑ x ∈ CMGold.cube K (M*T), portionPrime I j₁ T h o δ x) ≤
      3*(cell o h).card / phi I := by
  let _ := finite_res hI
  let _ := Fintype.ofFinite (O ⧸ I)
  have hh : (I.absNorm:ℝ) ≤ exp (δ*clockT T) :=
    (Nat.cast_le.mpr (absNorm_le_of_dvd s.site.ne
      (Ideal.dvd_iff_le.mpr hi))).trans s.site.cost
  have hn : ∀ x, 0 ≤ portionPrime I j₁ T h o δ x := fun x =>
    (Factors.range _ _ _ _ x).1
  have hu := controlled_max hI hh s.site.fine s.controlled hn j₁
  have h₀ : j₁ ∈ lifts (le_refl I) j₁ := by
    rw [lifts_mem]
    refine ⟨ha,?_⟩
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective j₁
    rw [Ideal.Quotient.factor_mk]
  have he := primed_sum h₀ s.site.padding s.site.fits T o
  have he' : (∑ x ∈ cell o (h-margin δ T), crop I T j₁ x) =
      ∑ x ∈ cell o (h-margin δ T), phi I * portionPrime I j₁ T h o δ x := by
    refine sum_congr rfl fun x hx => ?_
    rw [← peak h₀ hx T]
    by_cases hx' : Ideal.Quotient.mk I x = j₁
    · simp only [hx',ite_true,portionPrime]
    simp [portionPrime,primed,hx']
  rw [he'] at he
  have hsub : ∑ x ∈ CMGold.cube K (M*T), portionPrime I j₁ T h o δ x ≤
      ∑ x ∈ cell o (h-margin δ T), portionPrime I j₁ T h o δ x := by
    rw [←sum_filter_ne_zero]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ hx => (hit (mem_filter.mp hx).2).1) (fun x _ _ => hn x)
  rw [le_div_iff₀ (phi_pos hI),mul_comm]
  refine (mul_le_mul_of_nonneg_left hsub (phi_pos hI).le).trans ?_
  rw [mul_sum,←he,mul_comm (3:ℝ)]
  exact (sum_le_card_nsmul _ _ _ fun x _ => (hu x).trans (by norm_num)).trans_eq (nsmul_eq_mul _ _)

lemma portion_nn (I : Ideal O) (j : O ⧸ I) (T h : ℕ) (o : O) (δ : ℝ) (x : O) :
    0 ≤ portionPrime I j T h o δ x := (Factors.range _ _ _ _ _).1


end
end Sixteen.Front.Geometry

end

section
-- TrialData
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}
open Patch
variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ} {i : Vertex} {μ : Batch}
open Angles (Flat central)
variable {m₀ h₀ : ℕ} {S₀ : Finset ℕ} {a₀ : ℝ}
  {q₀ : Cluster m z ε η a₀ C T h S₀} {hj : J ≤ frozenLevel m} 
  {l₁ l₂ : O ⧸ frozenLevel m}
  [Fintype (Γ n)] {π₀ : Γ n →+ (O ⧸ J)}
  {α : AddChar (Γ n) ℂ → ℝ} {c₀ : AddChar (Γ n) ℂ → ℂ}
  {A₁ : Finset O}

structure Trial where
  U : ℕ
  V : ℕ
  u : ℕ
  v : ℕ
  x : O
  y : O

namespace Trial
variable (d₀ : Trial)

def volume := ((cell d₀.x d₀.u).card:ℝ) * (cell d₀.y d₀.v).card
def front (M : ℕ) := CMGold.cube K (M*d₀.U)
def back (M : ℕ) := CMGold.cube K (M*d₀.V)
def pay (I : Ideal O) (a : (O ⧸ I)ˣ) (δ : ℝ) :=
  portionPrime I a.val d₀.U d₀.u d₀.x δ
def take (I : Ideal O) (a : (O ⧸ I)ˣ) (l : O ⧸ I) (δ : ℝ) :=
  portionPrime I ((a⁻¹).val*l) d₀.V d₀.v d₀.y δ

def good (I J : Ideal O) [Fintype (O ⧸ J)] (hi : J ≤ I)
    (T M D : ℕ) (δ : ℝ) (V₀ : Finset O) (b₀ : O) :=
  T = d₀.U * d₀.V ∧ 0 < d₀.U ∧ 0 < d₀.V ∧
  (∀ a, Portion I J a hi d₀.U M d₀.u D d₀.x δ) ∧
  (∀ a, Portion I J a hi d₀.V M d₀.v D d₀.y δ) ∧
  (∀ x ∈ cell d₀.x d₀.u, ∀ y ∈ cell d₀.y d₀.v, x*y-b₀ ∈ V₀)

def succeeds (φ : O →+ Ξ) (I : Ideal O) (M : ℕ) (δ : ℝ) (l : O ⧸ I)
    (c : AddChar Ξ ℂ → ℂ) := ∀ a : (O ⧸ I)ˣ,
  d₀.volume / (1000*(phi I)^2) ≤
    (Arcs.listen φ (M*d₀.U) (M*d₀.V) univ c (d₀.pay I a δ) (d₀.take I a l δ)).re

lemma income [Fintype (O ⧸ I)] (h : d₀.succeeds φ I M δ j₁ c) (hI : I ≠ 0) :
    d₀.volume / (1000*phi I) ≤
    ∑ a : (O ⧸ I)ˣ,
      (Arcs.listen φ (M*d₀.U) (M*d₀.V) univ c (d₀.pay I a δ) (d₀.take I a j₁ δ)).re := by
  refine le_trans ?_ (sum_le_sum (s:=univ) fun a _ => h a)
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  change d₀.volume / (1000*phi I) ≤ phi I * _
  have hp := phi_pos hI
  exact le_of_eq (by field_simp)
end Trial


end
end Sixteen.Front.Geometry

end

section
-- PairScenario
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}
open Patch
variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ} {i : Vertex} {μ : Batch}
open Angles (Flat central)
variable {m₀ h₀ : ℕ} {S₀ : Finset ℕ} {a₀ : ℝ}
  {q₀ : Cluster m z ε η a₀ C T h S₀} {hj : J ≤ frozenLevel m} 
  {l₁ l₂ : O ⧸ frozenLevel m}
  [Fintype (Γ n)] {π₀ : Γ n →+ (O ⧸ J)}
  {α : AddChar (Γ n) ℂ → ℝ} {c₀ : AddChar (Γ n) ℂ → ℂ}
  {A₁ : Finset O}
variable {qf : Flat m z ε ((D:ℤ)^2) T}

structure Scenario (S F G M D n T Q k : ℕ) (r δ : ℝ)
    (q : Flat m z ε ((D:ℤ)^2) T) (hj : J ≤ frozenLevel m) (i : Vertex)
    [Fintype (Γ n)] (c : AddChar (Γ n) ℂ → ℂ) : Prop where
  frame : Frame S F G D M
  bounds : Envelope (frozenLevel m) M D G Q r
  positive : 0 < δ
  tiny : δ ≤ 1/1000000
  center : central q
  outer : small_marks m z T
  lower : gridSide Angles.portion T < n
  upper : (n:ℝ) ≤ (1+1/100000:ℝ)*gridSide Angles.portion T
  signal : Audible (gridMap n) (frozenLevel m) T Q k r c
  level : J = surround (frozenLevel m) k
  window : ∃ (π₀ : Γ n →+ (O ⧸ J)) (η : ℝ) (α : AddChar (Γ n) ℂ → ℝ),
    (∀ B : ℕ, fraction S F*T ≤ B → (B:ℝ) ≤ (T:ℝ)/64 → Tuned q π₀ B η) ∧
    Passband (gridMap n) (frozenLevel m) α ∧ c = Fixed.observed (paint q n i) α ∧
    Fixed.Cap π₀ (targetSet q hj i) c

def doubleSite (I J : Ideal O) [Fintype (O ⧸ J)] (hi : J ≤ I)
    (T D M : ℕ) (δ r : ℝ) := Span T δ r ∧
      ∀ {h o}, Footprint D M T h o → ∀ j : O ⧸ I, Portion I J j hi T M h D o δ

def sample (p w X b U : ℕ) : Trial :=
  ⟨U,U*w,X,((999998000000:ℕ))*(p*b),(p:O),((p*w:ℕ):O)+cubeBias (((1000000:ℕ))*(p*b))⟩

variable (hsc : Scenario S F G M D n T Q k r δ qf hj i c₀)
include hsc
lemma Scenario.draw (s : Model S F G D p j w X b)
    (ht : T = U*(U*w)) (hu : U = first F D X)
    (h₁ : doubleSite (frozenLevel m) J hj U D M δ r)
    (h₂ : doubleSite (frozenLevel m) J hj (U*w) D M δ r) :
    (sample p w X b U).good (frozenLevel m) J hj T M D δ qf.cell (mark qf i) := by
  have ht' : T = 16*height p b := by rw [ht,hu,s.big_eq]
  subst U
  exact ⟨ht,hsc.bounds.minimum h₁.1,hsc.bounds.minimum h₂.1,
    h₁.2 (s.support₁ hsc.frame),h₂.2 (s.support₂ hsc.frame),
    fun _ hx _ hy => s.image qf hsc.center ht' hsc.outer i hx hy⟩

lemma Scenario.gallery (s : Model S F G D p j w X b)
    (ht : T = U*(U*w)) (hu : U = first F D X) (hw : r^1000 ≤ w)
    (h₁ : Span U δ r) :
    Gallery S F p j w X b n (j*w*X) (r*chilled T Q) := by
  have hh : gridSide Angles.portion T = height p b := by
    rw [ht,hu,←s.big_eq,exact_side]
  have hp : p = D*U := by rw [hu,s.location]
  exact s.gallery (by rw [←hh];exact hsc.lower) (by rw [←hh];exact hsc.upper) le_rfl
    (mul_nonneg hsc.bounds.positive.le (chilled_pos _ _))
    (hsc.bounds.slope h₁ ht hp) (hsc.bounds.motion hw ht hp)


end
end Sixteen.Front.Geometry

end

section
-- PrimeProducts
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Fixed Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}

variable {w : ℕ}
variable {G : ℕ}
open Factors
variable {T M R₃ U V : ℕ} {I : Ideal O} {a : O ⧸ I} {ε η τ : ℝ}
variable [Fintype (O ⧸ J)] {j₁ j₂ : O ⧸ I} {d : Frame S F G D M}
open Brun
variable {r W₁ Z₁ : ℝ} {Q H : ℕ} {hi : J ≤ I}
variable {k u₁ v₁ : ℕ} {o₁ o₂ : O} 
  {f₁ f₂ : O → ℝ} {C₁ C₂ A₀ : ℝ}
open Patch
variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ} {i : Vertex} {μ : Batch}
open Angles (Flat central)
variable {m₀ h₀ : ℕ} {S₀ : Finset ℕ} {a₀ : ℝ}
  {q₀ : Cluster m z ε η a₀ C T h S₀} {hj : J ≤ frozenLevel m} 
  {l₁ l₂ : O ⧸ frozenLevel m}
  [Fintype (Γ n)] {π₀ : Γ n →+ (O ⧸ J)}
  {α : AddChar (Γ n) ℂ → ℝ} {c₀ : AddChar (Γ n) ℂ → ℂ}
  {A₁ : Finset O}
variable {qf : Flat m z ε ((D:ℤ)^2) T}

variable (hsc : Scenario S F G M D n T Q k r δ qf hj i c₀)
include hsc

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem Scenario.success (s : Model S F G D p j w X b)
    (ht : T = U*(U*w)) (hu : U = first F D X) (hw : r^1000 ≤ w)
    (h₁ : doubleSite (frozenLevel m) J hj U D M δ r)
    (h₂ : doubleSite (frozenLevel m) J hj (U*w) D M δ r) :
    (sample p w X b U).succeeds (gridMap n) (frozenLevel m) M δ
      (Ideal.Quotient.mk (frozenLevel m) (mark qf i)) c₀ := by
  intro a
  have hg := hsc.gallery s ht hu hw h₁.1
  have he := hsc.bounds
  have ht' : T = 16*height p b := by rw [ht,hu,s.big_eq]
  obtain ⟨π₀,η,α,hw',hb,hc,hcp⟩ := hsc.window
  have htn := hw' (j*w*X) (by rw [ht',s.bias_calc]) (by rw [ht'];exact s.bias_small)
  have hn : (S-2)*j ≤ 2*p*w := by
    refine (Nat.mul_le_mul_right j (Nat.sub_le S 2)).trans ?_
    rw [←s.piece]
    exact (Nat.le_mul_of_pos_right _ s.w_pos).trans (by rw [mul_assoc]; omega)
  have hs := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn) hg.small).trans hg.slope
  let l := Ideal.Quotient.mk (frozenLevel m) (mark qf i)
  have hl : IsUnit l := qf.hw i
  have hx : Footprint D M U X (p:O) := by rw [hu];exact s.support₁ hsc.frame
  have hy : Footprint D M (U*w) (((999998000000:ℕ))*(p*b)) (((p*w:ℕ):O)+cubeBias (((1000000:ℕ))*(p*b))) :=
    by rw [hu];exact s.support₂ hsc.frame
  have hh := he.average h₁.1 h₂.1 ht hsc.positive hsc.tiny
    (h₁.2 hx a.val) (h₂.2 hy ((a⁻¹).val*l)) hsc.signal hsc.level htn hb hc hcp hs
    hg.fit (hg.windows J) s.form.pair a.isUnit ((a⁻¹).isUnit.mul hl) (a.mul_inv_cancel_left l)
  rw [Trial.volume,mul_div_assoc]
  exact hh

theorem Scenario.trial (hx : 0 < X) (hb : 0 < b)
    (ht : T = U*(U*stretch D b)) (hu : U = first F D X) (hw : r^1000 ≤ stretch D b)
    (h₁ : doubleSite (frozenLevel m) J hj U D M δ r)
    (h₂ : doubleSite (frozenLevel m) J hj (U*stretch D b) D M δ r) :
    ∃ d₀ : Trial, d₀.U = U ∧ d₀.V = U*stretch D b ∧
      d₀.good (frozenLevel m) J hj T M D δ qf.cell (mark qf i) ∧
      d₀.succeeds (gridMap n) (frozenLevel m) M δ
        (Ideal.Quotient.mk (frozenLevel m) (mark qf i)) c₀ := by
  obtain ⟨p,j,w,s⟩ := hsc.frame.model hx hb
  have hh := s.shape
  subst w
  exact ⟨_,rfl,rfl,hsc.draw s ht hu h₁ h₂,hsc.success s ht hu hw h₁ h₂⟩


end
end Sixteen.Front.Geometry

end

section
-- ProductSpacing
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}

def normBand (D U : ℕ) (x : O) : Prop :=
  Prime x ∧ (U:ℝ)^8 ≤ nrm x ∧ (nrm x:ℝ) ≤ (reach D * U)^8

def fence (D U V : ℕ) := reach D * U < V

lemma norm_factor (h : x ∣ y) : nrm x ∣ nrm y := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨nrm w,nrm_mul x w⟩

lemma same_norm (hx : Prime x) (hy : Prime y) (h : x ∣ y) : nrm x = nrm y := by
  have ha := (hx.dvd_prime_iff_associated hy).mp h
  exact Nat.dvd_antisymm (norm_factor h) (norm_factor ha.symm.dvd)

lemma normBand.separate (hx : normBand D U x) (hy : normBand D V y)
    (h : fence D U V) : ¬ x ∣ y := by
  intro hxy
  have hr := reach_pos D
  have hh := hx.2.2.trans_lt (pow_lt_pow_left₀ h (by positivity) (by decide : 8 ≠ 0))
  rw [same_norm hx.1 hy.1 hxy] at hh
  exact hh.not_ge hy.2.1

lemma first_divides (hx : normBand D U x) (hb : normBand D V b)
    (h : fence D U V) (hh : x*y = a*b) : x ∣ a :=
  (hx.1.dvd_or_dvd ((dvd_mul_right x y).trans (dvd_of_eq hh))).resolve_right (hx.separate hb h)

def supply (M : ℕ) := cube K ⌈(geoConst K)^2*M⌉₊

lemma bounded_ratio (hU : 0 < U) (hx : ∀ w, (U:ℝ) ≤ ‖emb x w‖)
    (ha : a ∈ cube K (M*U)) (hv : x ∣ a) :
    ∃ b ∈ supply M, a = x*b := by
  obtain ⟨b,rfl⟩ := hv
  have hb := (ht_mul_inverse (Nat.cast_nonneg (α:=ℝ) U) hx).trans
    (mul_le_mul_of_nonneg_left (mem_cube.mp ha) (sq_nonneg _))
  refine ⟨b,mem_cube.mpr (le_trans ?_ (Nat.le_ceil _)),rfl⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hU)
  rw [Nat.cast_mul] at hb
  linarith only [hb]

lemma supply_pos (M : ℕ) : 0 < (supply M).card :=
  card_pos.mpr ⟨0,mem_cube.mpr (by rw [ht_zero];positivity)⟩


end
end Sixteen.Front.Products

end

section
-- PairCharge
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}

def tile (d : Trial) (M : ℕ) := d.front M ×ˢ d.back M

def charge (d : Trial) (I : Ideal O) [Fintype (O ⧸ I)] (l : O ⧸ I) (δ : ℝ) (p : O × O) :=
  ∑ a : (O ⧸ I)ˣ, d.pay I a δ p.1 * d.take I a l δ p.2

lemma charge_nn (d : Trial) (l : O ⧸ I) (δ : ℝ) (p : O × O) :
    0 ≤ charge d I l δ p :=
  sum_nonneg fun _ _ => mul_nonneg (portion_nn _ _ _ _ _ _ _) (portion_nn _ _ _ _ _ _ _)

lemma charge_active (h : charge d I l δ p ≠ 0) :
    ∃ a : (O ⧸ I)ˣ, d.pay I a δ p.1 ≠ 0 ∧ d.take I a l δ p.2 ≠ 0 ∧
      charge d I l δ p = d.pay I a δ p.1 * d.take I a l δ p.2 := by
  obtain ⟨a,ha,hh⟩ := exists_ne_zero_of_sum_ne_zero h
  have hx := left_ne_zero_of_mul hh
  refine ⟨a,hx,right_ne_zero_of_mul hh,sum_eq_single_of_mem a ha ?_⟩
  intro b _ hb
  refine mul_eq_zero_of_left ?_ _
  by_contra he
  exact hb (Units.ext ((supported he).2.1.symm.trans (supported hx).2.1))

lemma charge_bound (d : Trial) (l : O ⧸ I) (δ : ℝ) (p : O × O) :
    charge d I l δ p ≤ fare d.U * fare d.V := by
  by_cases h : charge d I l δ p = 0
  · rw [h];exact mul_nonneg (fare_nn _) (fare_nn _)
  obtain ⟨a,_,_,he⟩ := charge_active h
  rw [he]
  exact mul_le_mul (Factors.range _ _ _ _ _).2 (Factors.range _ _ _ _ _).2
    (portion_nn _ _ _ _ _ _ _) (fare_nn _)

structure FactorPair (d : Trial) (D M : ℕ) (Y : Finset O) (o : O) (p : O × O) : Prop where
  small : normBand D d.U p.1
  large : normBand D d.V p.2
  lower : ∀ w, (d.U:ℝ) ≤ ‖emb p.1 w‖
  upper : p.1 ∈ cube K (M*d.U)
  landed : p.1*p.2-o ∈ Y

lemma factor_pair (hd : d.good I J hi T M D δ Y o)
    (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|)
    (hp : p ∈ tile d M) (h : charge d I l δ p ≠ 0) : FactorPair d D M Y o p := by
  obtain ⟨a,ha,hb,_⟩ := charge_active h
  obtain ⟨hx,_,hx'⟩ := supported ha
  obtain ⟨hy,_,hy'⟩ := supported hb
  obtain ⟨_,_,_,hu,hv,he⟩ := hd
  have hx₁ := (hu a.val).foot.boxed hx
  have hy₁ := (hv ((a⁻¹).val*l)).foot.boxed hy
  exact ⟨⟨hx',region_norm hc hx₁⟩,⟨hy',region_norm hc hy₁⟩,
    fun w => (region_bounds hc hx₁ w).1,(mem_product.mp hp).1,he _ hx _ hy⟩


end
end Sixteen.Front.Products

end

section
-- PairIncome
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}

lemma charge_volume (hd : d.good I J hi T M D δ Y o)
    (hI : I ≠ 0) (hl : IsUnit l) :
    ∑ p ∈ tile d M, charge d I l δ p ≤ 9*d.volume/phi I := by
  obtain ⟨_,_,_,hu,hv,_⟩ := hd
  have hv' (a : (O ⧸ I)ˣ) :
      (∑ p ∈ tile d M, d.pay I a δ p.1 * d.take I a l δ p.2) ≤
      (3*(cell d.x d.u).card / phi I) * (3*(cell d.y d.v).card / phi I) := by
    rw [tile,sum_product]
    simp only [←mul_sum,←sum_mul]
    exact mul_le_mul ((hu _).sum_le hI a.isUnit) ((hv _).sum_le hI ((a⁻¹).isUnit.mul hl))
      (sum_nonneg fun _ _ => portion_nn _ _ _ _ _ _ _)
      (div_nonneg (by positivity) (phi_pos hI).le)
  rw [show (∑ p ∈ tile d M, charge d I l δ p) =
    ∑ a : (O ⧸ I)ˣ, ∑ p ∈ tile d M, d.pay I a δ p.1 * d.take I a l δ p.2 from sum_comm]
  refine (sum_le_sum (fun a _ => hv' a)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Trial.volume]
  have hp := phi_pos hI
  change phi I * _ = _
  field_simp
  <;> ring

lemma paid_volume (hs : d.succeeds φ I M δ l c) (hI : I ≠ 0) :
    d.volume / (1000*phi I) ≤ ∑ p ∈ tile d M,
      charge d I l δ p * (sectionSum univ c (φ (p.1*p.2))).re := by
  apply le_trans (d.income hs hI)
  simp only [charge,sum_mul]
  rw [sum_comm (s:=tile d M)]
  exact le_of_eq (sum_congr rfl fun a _ => by
    rw [tile,sum_product]
    simp only [Arcs.listen,Arcs.along,Trial.front,Trial.back,Complex.re_sum,← Complex.ofReal_mul,
      Complex.re_ofReal_mul])


end
end Sixteen.Front.Products

end

section
-- Multiplicity
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}

def choices (d : Trial) (I : Ideal O) [Fintype (O ⧸ I)] (l : O ⧸ I)
    (δ : ℝ) (M : ℕ) (t : O) :=
  (tile d M).filter fun p => p.1*p.2 = t ∧ charge d I l δ p ≠ 0

lemma choice_iff : p ∈ choices d I l δ M t ↔
    p ∈ tile d M ∧ p.1*p.2 = t ∧ charge d I l δ p ≠ 0 := mem_filter

lemma choice_factor (hd : d.good I J hi T M D δ Y o)
    (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|) (hp : p ∈ choices d I l δ M t) :
    FactorPair d D M Y o p :=
  factor_pair hd hc (choice_iff.mp hp).1 (choice_iff.mp hp).2.2

lemma choice_card (hd : d.good I J hi T M D δ Y o) (hf : fence D d.U d.V)
    (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|) (l : O ⧸ I) (t : O) :
    (choices d I l δ M t).card ≤ (supply M).card := by
  rcases (choices d I l δ M t).eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,card_empty];omega
  have hw := choice_factor hd hc hp
  apply le_trans _ (card_image_le (f:=(p.1*·)) (s:=supply M))
  apply card_le_card_of_injOn Prod.fst
  · intro q hq
    have hv := choice_factor hd hc hq
    have he := (choice_iff.mp hp).2.1.trans (choice_iff.mp hq).2.1.symm
    obtain ⟨x,hx,hx'⟩ := bounded_ratio hd.2.1 hw.lower hv.upper
      (first_divides hw.small hv.large hf he)
    exact mem_image.mpr ⟨x,hx,hx'.symm⟩
  · rintro ⟨x,y⟩ hx ⟨a,b⟩ ha hxa
    change x = a at hxa
    subst a
    have he := (choice_iff.mp hx).2.1.trans (choice_iff.mp ha).2.1.symm
    exact Prod.ext rfl (mul_left_cancel₀ (choice_factor hd hc hx).small.1.ne_zero he)

def rate (d : Trial) (I : Ideal O) [Fintype (O ⧸ I)] (l : O ⧸ I)
    (δ : ℝ) (M : ℕ) (t : O) :=
  ∑ p ∈ choices d I l δ M t, charge d I l δ p

lemma rate_nn (d : Trial) (l : O ⧸ I) (δ : ℝ) (M : ℕ) (t : O) :
    0 ≤ rate d I l δ M t := sum_nonneg fun _ _ => charge_nn _ _ _ _

lemma rate_le (hd : d.good I J hi T M D δ Y o) (hf : fence D d.U d.V)
    (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|) (l : O ⧸ I) (t : O) :
    rate d I l δ M t ≤ (supply M).card * (fare d.U * fare d.V) := by
  refine (sum_le_card_nsmul _ _ _ fun p _ => charge_bound d l δ p).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choice_card hd hf hc l t))
    (mul_nonneg (fare_nn _) (fare_nn _))


end
end Sixteen.Front.Products

end

section
-- ProductWeights
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Products
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun
open Angles (region_norm region_bounds reach reach_pos)
variable {S F G D T M U V W u v h j k m n : ℕ}
  {z o x y a b t : O} {δ τ ε η r : ℝ} {I J : Ideal O} {hi : J ≤ I}
  {l : O ⧸ I} {d d₁ d₂ : Trial} {Y : Finset O}
variable [Fintype (O ⧸ I)] [Fintype (O ⧸ J)] {p : O × O}
  {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {φ : O →+ Ξ}
  {c : AddChar Ξ ℂ → ℂ}
variable {ψ : O → Ξ} {code : Ξ → O} {g : Ξ → ℝ}
  {A : Type} [Fintype A] {ds : A → Trial}

structure Indexing (Y : Finset O) (o : O) (ψ : O → Ξ) (code : Ξ → O) : Prop where
  left : ∀ t, t-o ∈ Y → code (ψ t) = t
  right : ∀ v, ψ (code v) = v

lemma rate_sum (hd : d.good I J hi T M D δ Y o) (hix : Indexing Y o ψ code)
    (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|) (l : O ⧸ I) (g : Ξ → ℝ) :
    ∑ v, rate d I l δ M (code v) * g v =
    ∑ p ∈ tile d M, charge d I l δ p * g (ψ (p.1*p.2)) := by
  simp only [rate,choices,sum_filter,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  by_cases h : charge d I l δ p = 0
  · simp [h]
  have hm := (factor_pair hd hc hp h).landed
  rw [sum_eq_single (ψ (p.1*p.2))]
  · simp [hix.left _ hm,h]
  · intro v _ hv
    have hh : p.1*p.2 ≠ code v := fun he => hv (by rw [he,hix.right])
    simp [hh]
  · simp

lemma rate_total (hd : d.good I J hi T M D δ Y o) (hix : Indexing Y o ψ code)
    (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|) (hI : I ≠ 0) (hl : IsUnit l) :
    ∑ v, rate d I l δ M (code v) ≤ 9*d.volume / phi I := by
  have he := rate_sum hd hix hc l (fun _ => 1)
  simp only [mul_one] at he
  exact he.trans_le (charge_volume hd hI hl)

lemma rate_earned (hd : d.good I J hi T M D δ Y o) (hix : Indexing Y o ψ code)
    (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|) (hI : I ≠ 0) (hs : d.succeeds φ I M δ l c)
    (hg : ∀ t, t-o ∈ Y → g (ψ t) = (sectionSum univ c (φ t)).re) :
    d.volume / (1000*phi I) ≤ ∑ v, rate d I l δ M (code v)*g v := by
  rw [rate_sum hd hix hc]
  refine (paid_volume hs hI).trans_eq (sum_congr rfl fun p hp => ?_)
  by_cases h : charge d I l δ p = 0
  · simp [h]
  rw [hg _ (factor_pair hd hc hp h).landed]

lemma rate_witness (hd : d.good I J hi T M D δ Y o) (hc : geoConst K+2 ≤ |((D:ℤ):ℝ)|)
    (hr : rate d I l δ M t ≠ 0) :
    ∃ p, p.1*p.2 = t ∧ FactorPair d D M Y o p := by
  obtain ⟨p,hp,_⟩ := exists_ne_zero_of_sum_ne_zero hr
  exact ⟨p,(choice_iff.mp hp).2.1,choice_factor hd hc hp⟩


end
end Sixteen.Front.Products

end
