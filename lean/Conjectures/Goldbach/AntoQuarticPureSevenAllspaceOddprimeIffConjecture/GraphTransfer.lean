import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.LocalWave
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.MarkTheory
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.UnitPrimes

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for the pure quartic field of radicand seven from the Goldbach mini-fleet
-- AntoQuarticPureThreeAllspaceEvenSumConjecture development.
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Affine tests for the shared root mean square and individual edges.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic7.Budget

open Cell Balance Fejer Fejer.Marked

variable {H : Type} [CommGroup H] {q : Expo →* H}

theorem larger {c g : (H → ℂ) → ℝ} (hc : Cost q c) (hg : Cost q g) :
    Cost q (fun b => max (c b) (g b)) := by
  refine ⟨hc.cont.max hg.cont,fun b d h => max_le (hc.bound b d h) (hg.bound b d h),?_⟩
  intro b d hd ε hε
  rcases le_total (g b) (c b) with h|h
  · obtain ⟨L,hL,ha,hb,he⟩ := hc.support b d hd ε hε
    refine ⟨L,hL,ha,fun w u hu => (hb w u hu).trans (le_max_left _ _),?_⟩
    simpa only [max_eq_left h] using he
  · obtain ⟨L,hL,ha,hb,he⟩ := hg.support b d hd ε hε
    refine ⟨L,hL,ha,fun w u hu => (hb w u hu).trans (le_max_right _ _),?_⟩
    simpa only [max_eq_right h] using he

theorem one_label (q : Expo →* H) (h : H) : Cost q (fun b => ‖b h‖) := by
  refine ⟨(continuous_apply h).norm, fun _ _ hd => hd.bound h, ?_⟩
  intro b d hd ε he
  let L : (H → ℂ) → ℝ := fun a => pair (a h) (b h) / ‖b h‖
  refine ⟨L,?_,?_,?_,?_⟩
  · unfold L pair
    fun_prop
  · intro x y a e _ _ _
    simp only [L,Pi.add_apply,Pi.smul_apply,scalar_pair]
    ring
  · intro a _ _
    show pair (a h) (b h) / ‖b h‖ ≤ ‖a h‖
    rcases (norm_nonneg (b h)).eq_or_lt with ht|ht
    · rw [← ht, div_zero]; exact norm_nonneg _
    · exact (div_le_iff₀ ht).mpr ((le_abs_self _).trans (pair_bound _ _))
  · have hl : L b = ‖b h‖ := by
      rw [show L b = pair (b h) (b h) / ‖b h‖ from rfl,diagonal_pair,sq]
      by_cases hz : ‖b h‖ = 0
      · simp [hz]
      · exact mul_div_cancel_right₀ _ hz
    rw [hl]
    linarith

variable [Fintype H]

theorem quadratic (q : Expo →* H) : Cost q rms := by
  refine ⟨rms_cont,fun _ _ hd => rms_limit hd.pos hd.bound,?_⟩
  intro b d hd ε he
  refine ⟨plane b,plane_cont b,fun x y a t _ _ _ => plane_mix _ x y a t,
    fun x _ _ => plane_bound _ x,?_⟩
  rw [plane_self]
  linarith

theorem half_quadratic (q : Expo →* H) : Cost q (fun b => rms b / 2) := by
  refine ⟨rms_cont.div_const _,fun b d hd => ?_,?_⟩
  · have := rms_limit hd.pos hd.bound
    linarith only [this,hd.pos]
  intro b d hd ε he
  refine ⟨fun a => plane b a / 2, (plane_cont b).div_const _,?_,?_,?_⟩
  · intro x y a t _ _ _
    simp only [plane_mix]
    ring
  · intro x _ _
    exact div_le_div_of_nonneg_right (plane_bound b x) (by norm_num)
  · simp only [plane_self]
    linarith only [he]

def single (h : H) (b : H → ℂ) : ℝ := max (rms b / 2) ‖b h‖

theorem single_cost (q : Expo →* H) (h : H) : Cost q (single h) :=
  larger (half_quadratic q) (one_label q h)

end Quartic7.Budget

end
end

section

/-!
The residue quadratic form with a separate bound for each edge.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic7.Net.Packing

open Twist Balance

variable {X H : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype H] [DecidableEq H] (S : Finset X) (u : H → X)

lemma term_bound (b z w : ℂ) : |term b z w| ≤ ‖b‖ * ((‖z‖^2 + ‖w‖^2)/2) := by
  refine (pair_bound (b*z) w).trans ?_
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖z‖-‖w‖)]) (norm_nonneg _)

omit [DecidableEq H] in
theorem form_bound (b : H → ℂ) (v : X → ℂ) :
    -form S u b v ≤ ∑ i ∈ posts S u, share i * (‖b i.1.2‖ * ‖v (owner u i)‖^2) := by
  rw [as_edges,← sum_neg_distrib,posts,sum_product]
  refine sum_le_sum fun e _ => ?_
  rw [Fintype.sum_bool,← mul_neg]
  simp only [share,owner,endAt,ite_true,Bool.false_eq_true,ite_false]
  have h := (neg_le_abs (weight b v u e)).trans
    (term_bound (b e.2) (v e.1) (v (e.1+u e.2)))
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring))

def price (a : ℝ) (i : Post X H) : ℝ := (1+a)*share i

omit [AddCommGroup X] [DecidableEq X] [DecidableEq H] in
lemma price_nonneg {a : ℝ} (ha : 0 ≤ a) (i : Post X H) :
    0 ≤ price a i := mul_nonneg (by linarith) (share_nonneg i)

omit [DecidableEq H] in
theorem sum_prices (a : ℝ) : (∑ i ∈ posts S u, price a i) = (1+a)*degree S u := by
  simp only [price,← mul_sum,sum_shares]

end Quartic7.Net.Packing

end
end

section

/-!
Capped costs and high-frequency charges in the full dual group.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic7.Net.Packing

open Twist Budget Balance Cell

variable {X H : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype H] [DecidableEq H] (S : Finset X) (u : H → X)

def cap (a : ℝ) (h : H) (b : H → ℂ) : ℝ := min 1 ((1+2*a)*‖b h‖)
def ticket (a δ : ℝ) (i : Post X H) (b : H → ℂ) : ℝ := gate δ b * cap a i.1.2 b

omit [AddCommGroup X] [DecidableEq X] [DecidableEq H] [Fintype H] in
lemma cap_nonneg {a : ℝ} (ha : 0 ≤ a) (h : H) (b : H → ℂ) : 0 ≤ cap a h b :=
  le_min zero_le_one (by positivity)

omit [AddCommGroup X] [DecidableEq X] [DecidableEq H] in
lemma ticket_le {a : ℝ} (ha : 0 ≤ a) (δ : ℝ) (i : Post X H) (b : H → ℂ) :
    ticket a δ i b ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (gate_le _ _) (cap_nonneg ha i.1.2 b)).trans ?_
  rw [one_mul]
  exact min_le_left _ _

omit [AddCommGroup X] [DecidableEq X] [DecidableEq H] [Fintype H] in
lemma cap_bound {a : ℝ} (ha : 0 ≤ a) (h : H) (b : H → ℂ) (hle : ‖b h‖ ≤ 1+a) :
    ‖b h‖ ≤ (1+a) * cap a h b := by
  have hn : 0 ≤ (1+2*a)*‖b h‖ := by positivity
  unfold cap
  rcases le_total 1 ((1+2*a)*‖b h‖) with he|he
  · rwa [min_eq_left he, mul_one]
  · rw [min_eq_right he]
    linarith only [mul_nonneg ha hn, mul_nonneg ha (norm_nonneg (b h))]

omit [DecidableEq H] in
theorem discounted {a : ℝ} (ha : 0 ≤ a) (δ : ℝ) (b : H → ℂ) (v : X → ℂ)
    (hc : ∀ h, ‖b h‖ ≤ 1+a) :
    -(∑ i ∈ posts S u, price a i * (ticket a δ i b * ‖v (owner u i)‖ ^ 2)) ≤
      gate δ b * form S u b v := by
  rw [neg_le, ← mul_neg]
  refine (mul_le_mul_of_nonneg_left (form_bound S u b v) (gate_nonneg _ _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := cap_bound ha i.1.2 b (hc _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (sq_nonneg ‖v (owner u i)‖)) (share_nonneg i))
    (gate_nonneg δ b)).trans (le_of_eq ?_)
  rw [ticket,price]
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G] [Fintype X]

omit [DecidableEq H] in
theorem restricted (π : G →+ X) (δ : ℝ) (b : D G → H → ℂ) (m : D G → ℝ)
    (f : D G → ℂ) (v : D G → X → ℂ)
    (hm : ∀ ξ η, m (turn π ξ η) = 𝔼 h, (b ξ h * η (u h)).re)
    (ht : ∀ ξ η, gate δ (b (turn π ξ η)) = gate δ (b ξ))
    (hf : ∀ ξ η, f (turn π ξ η) = expansion S (v ξ) η)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ ξ h, ‖b ξ h‖ ≤ 1+a) :
    -(∑ i ∈ posts S u, price a i *
      charge (fun ξ => ticket a δ i (b ξ)) (fun ξ => v ξ (owner u i))) ≤
        charge ((fun ξ => gate δ (b ξ))*m) f := by
  rw [orbit π S u b m (fun ξ => gate δ (b ξ)) f v hm ht hf]
  simp only [charge, mul_expect, ← expect_sum_comm, ← expect_neg_distrib]
  exact expect_le_expect fun ξ _ => discounted S u ha δ (b ξ) (v ξ) (hc ξ)

end Quartic7.Net.Packing

end
end

section

/-!
The finite data used to assemble all three frequency ranges.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic7.Net

open Edge Twist Cell Balance

structure Trial (X H : Type*) [AddCommGroup X] (N : ℕ) where
  P : Finset Quad
  J : Finset Quad
  U : Finset Quad
  z : Quad
  c : ℝ
  label : Quad → H
  π : Grid N →+ X

variable {X H : Type*} [AddCommGroup X] [DecidableEq X] [Fintype H] [DecidableEq H]
    {N : ℕ} [NeZero N] {S : Finset X} {u : H → X}

namespace Trial

variable (s : Trial X H N)

def r := s.π.comp (reduce N)
def a (δ : ℝ) (ξ : Freq N) := gate δ (adjusted s.z s.label s.U ξ)
def m : Freq N → ℝ := symbol s.z s.U
def f : Freq N → ℂ := wave s.P
def j (ξ : Freq N) : ℂ := s.c * wave s.J ξ
def FX (x : X) (ξ : Freq N) := slice s.r s.P ξ x
def JX (x : X) (ξ : Freq N) : ℂ := s.c * slice s.r s.J ξ x
def b : Freq N → H → ℂ := adjusted s.z s.label s.U

structure Valid (S : Finset X) (u : H → X) : Prop where
  p : ∀ y ∈ s.P, s.π (reduce N y) ∈ S
  j : ∀ y ∈ s.J, s.π (reduce N y) ∈ S
  step : ∀ y ∈ s.U, s.π (reduce N (prod y s.z)) = u (s.label y)

theorem j_split [Fintype X] {s : Trial X H N} (hs : s.Valid S u) (δ : ℝ) :
    charge (1-s.a δ) s.j = ∑ x ∈ S, charge (1-s.a δ) (s.JX x) := by
  refine disjoint s.π S (1-s.a δ) ?_ s.j (fun ξ x => s.JX x ξ) ?_
  · intro ξ η
    simp only [Pi.sub_apply,Pi.one_apply,a,gate_turn s.π s.z s.label δ s.U u hs.step]
  · intro ξ η
    rw [j,wave_turn s.π S s.J hs.j]
    simp only [expansion,mul_sum,JX,r]
    exact sum_congr rfl fun x _ => by ring

end Trial

namespace Packing

variable {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    [Fintype X] {u : H → X} {s : Trial X H N}

def atPost (a δ : ℝ) (s : Trial X H N) (i : Post X H) (ξ : Freq N) : ℝ :=
  ticket a δ i (s.b ξ)

theorem remainder (hs : s.Valid S u) {a : ℝ} (ha : 0 ≤ a) (δ : ℝ)
    (hc : ∀ ξ h, ‖s.b ξ h‖ ≤ 1+a) :
    -(∑ i ∈ posts S u, price a i * charge (atPost a δ s i)
      (s.FX (owner u i)-s.JX (owner u i))) ≤ charge (s.a δ * s.m) (s.f-s.j) := by
  exact restricted S u s.π δ s.b s.m (s.f-s.j)
    (fun ξ x => s.FX x ξ - s.JX x ξ)
    (symbol_turn s.π s.z s.label s.U u hs.step)
    (gate_turn s.π s.z s.label δ s.U u hs.step)
    (wave_remainder s.π S s.P s.J hs.p hs.j s.c) ha hc

theorem positive (hs : s.Valid S u) {a δ σ C : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) (ha : 0 < a) (hp : 0 < degree S u)
    (hc : ∀ ξ h, ‖s.b ξ h‖ ≤ 1+a)
    (hlo : -a*(degree S u*C) ≤ charge ((1-s.a δ)*s.m) s.f)
    (hh : (1-a)*(degree S u*C) ≤ main s.m s.f s.j)
    (hf : σ * energy s.f ≤ a*(degree S u*C))
    (hj : (1+σ⁻¹) * charge (1-s.a δ) s.j ≤ a*(degree S u*C))
    (hQ : ∀ i ∈ posts S u, charge (atPost a δ s i) (s.FX (owner u i)) ≤ (2-90*a)*C)
    (hJ : ∀ x ∈ S, energy (s.JX x) ≤ (1+a)*C)
    (hX : ∀ x ∈ S, (1-a)*C ≤ mixed (s.FX x) (s.JX x))
    (hF : ∀ x ∈ S, σ * energy (s.FX x) ≤ a*C)
    (hB : ∀ i ∈ posts S u, σ⁻¹ * miss (atPost a δ s i) (s.JX (owner u i)) ≤ a*C) :
    0 < score N s.P s.U s.z :=
  combine (s.a δ) s.m s.f s.j (posts S u) (price a) (atPost a δ s)
    (fun i => s.FX (owner u i)) (fun i => s.JX (owner u i))
    (symbol_bound s.z s.U) (fun _ => gate_nonneg _ _) (fun _ => gate_le _ _) hσ
    (fun i _ => price_nonneg ha.le i) (fun i _ _ => ticket_le ha.le δ i _)
    (remainder hs ha.le δ hc) hC ha (sum_prices S u a) hp hlo hh hf hj hQ
    (fun _ hi => hJ _ (owner_mem hi)) (fun _ hi => hX _ (owner_mem hi))
    (fun _ hi => hF _ (owner_mem hi)) hB

end Packing
end Quartic7.Net

end
end

section

/-! Packing of the powered residue fibres by a fixed dilation of the sampling pool. -/

noncomputable section
open Finset Filter Quartic7.Rank
open scoped Classical BigOperators Topology
namespace Quartic7.Fejer

open Quartic7.Field Orders

variable {t η : ℝ} {H : Type} [CommGroup H] [DecidableEq H] {q : Expo →* H}
  {E : ℕ} {B : Type} [Group B]

/-- Distinct short powers give mutually disjoint copies of any one fibre. -/
theorem fibre_pack (g : Expo) (hq : q (g^E) = 1) (π : Expo →* B)
    (U V : Finset Expo) (a : H) (m : ℕ) (hm : m ≤ orderOf (π (g^E)))
    (hV : ∀ u ∈ U, ∀ j < m, g^(E*j) * u ∈ V)
    (A : Finset Expo) (ha : ∀ u ∈ A, u ∈ U ∧ q u = a)
    (hp : ∀ u ∈ A, ∀ v ∈ A, π u = π v) :
    m * A.card ≤ (V.filter (fun u => q u = a)).card := by
  rw [←card_range m,←card_product]
  apply card_le_card_of_injOn (fun e : ℕ × Expo => (g^E)^e.1 * e.2)
  · rintro ⟨j,u⟩ h
    obtain ⟨hj,hu⟩ := mem_product.mp h
    have hu' := ha _ hu
    apply mem_filter.mpr
    constructor
    · simpa only [pow_mul] using hV u hu'.1 j (mem_range.mp hj)
    · simp only [map_mul,map_pow,hu'.2]
      rw [←map_pow,hq,one_pow,one_mul]
  · rintro ⟨i,u⟩ hi ⟨j,v⟩ hj he
    obtain ⟨hi,hu⟩ := mem_product.mp hi
    obtain ⟨hj,hv⟩ := mem_product.mp hj
    change (g^E)^i * u = (g^E)^j * v at he
    have hv' := congrArg π he
    rw [map_mul,map_mul,map_pow _ (g^E),map_pow _ (g^E),hp _ hu _ hv,mul_right_cancel_iff] at hv'
    have hij : i = j := pow_injOn_Iio_orderOf ((mem_range.mp hi).trans_le hm)
      ((mem_range.mp hj).trans_le hm) hv'
    subst j
    exact Prod.ext rfl (mul_left_cancel he)

theorem pack_cost {L P ζ : ℝ} (hL : 0 < L) (hP : 0 < P) (hE : 0 < E) {d : ℕ}
    (hd : P^ζ ≤ (d:ℝ)) :
    1 ≤ (P^(-ζ) + E/L) * (min d ⌈L/E⌉₊ : ℕ) := by
  have hE' : 0 < (E:ℝ) := by exact_mod_cast hE
  rw [Nat.cast_min, Real.rpow_neg hP.le]
  rcases le_total (d:ℝ) (⌈L/E⌉₊:ℝ) with h | h
  · rw [min_eq_left h]
    exact le_trans (le_of_eq (inv_mul_cancel₀
      (Real.rpow_pos_of_pos hP ζ).ne').symm)
      (mul_le_mul (le_add_of_nonneg_right (by positivity)) hd (by positivity) (by positivity))
  · rw [min_eq_right h]
    have hu : E/L * (L/E) = (1:ℝ) := by field_simp
    exact le_trans (le_of_eq hu.symm)
      (mul_le_mul (le_add_of_nonneg_left (by positivity)) (Nat.le_ceil _)
        (by positivity) (by positivity))

theorem Root.fibre_for (r : Root t) (hη : regular η) (g : Expo) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Type) [CommGroup H] [Fintype H] [DecidableEq H]
      (q : Expo →* H), Function.Surjective q →
    ∀ E : ℕ, 0 < E → q (g^E) = 1 →
    ∀ᶠ T : ℕ in atTop, ∀ (a : H) (B : Type) [Group B] (π : Expo →* B)
      (P ζ : ℝ), 0 < P → P^ζ ≤ orderOf (π (g^E)) →
    ∀ A : Finset Expo, (∀ u ∈ A, u ∈ primary t η T ∧ q u = a) →
    (∀ u ∈ A, ∀ v ∈ A, π u = π v) →
      (A.card : ℝ) ≤ C * (P^(-ζ) + E/logSize T) *
        ((primary t η T).filter fun u => q u = a).card := by
  obtain ⟨K,hK,hk⟩ := r.power_dilate hη g
  have hpos : 0 < enlargement r η hη K := by
    have h₀ : 0 < normal r η hη := (r.primary_log_lower hη).choose_spec.1
    have h₁ := hη.1
    have h₂ := sub_pos.mpr hη.2
    have h₃ := r.step_pos
    have h₄ := r.depth_pos
    unfold enlargement
    positivity
  refine ⟨enlargement r η hη K,hpos,?_⟩
  intro H hH hf hD q hq E hE h₁
  filter_upwards [hk,r.packet_dilate hη hq hK,eventually_ge_atTop 2]
    with T ht hd hT a B hB π P ζ hP hp A hA hfib
  let m := min (orderOf (π (g^E))) ⌈logSize T/E⌉₊
  have hu (u : Expo) (hu : u ∈ primary t η T) (j : ℕ) (hj : j < m) :
      g ^ (E*j) * u ∈ pool t η (T^K) := by
    apply ht _ hu
    have hj' := Nat.lt_ceil.mp (lt_of_lt_of_le hj (min_le_right _ _))
    rw [Nat.cast_mul, mul_comm]
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr hE)).mp hj').le
  have hs := fibre_pack g h₁ π (primary t η T) (pool t η (T^K)) a m
    (min_le_left _ _) hu A hA hfib
  have hv := (Nat.cast_le (α := ℝ)).mpr hs
  rw [Nat.cast_mul] at hv
  have hp₀ := logSize_pos hT
  have hm : 1 ≤ (P^(-ζ) + E/logSize T) * (m:ℝ) := pack_cost hp₀ hP hE hp
  have hx := mul_le_mul_of_nonneg_left (hv.trans (hd a))
    (by positivity : 0 ≤ P^(-ζ) + E/logSize T)
  exact (le_mul_of_one_le_left (by positivity) hm).trans (by linarith only [hx])


theorem Root.fibre_estimate (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (I : Ideal O), I.IsPrime → I ≠ ⊥ →
      ∀ ζ : ℝ, (I.absNorm:ℝ)^ζ ≤ poweredOrder E I →
      ∀ A : Finset Expo, (∀ u ∈ A, u ∈ primary t η T ∧ labelMap E u = a) →
        (∀ u ∈ A, ∀ v ∈ A, residueUnit I u = residueUnit I v) →
      (A.card : ℝ) ≤ C * ((I.absNorm:ℝ)^(-(ζ/2)) + E/logSize T) *
        ((primary t η T).filter fun u => labelMap E u = a).card := by
  obtain ⟨C,hC,hc⟩ := r.fibre_for hη grow
  obtain ⟨D,hD,hd⟩ := r.fibre_for hη turn
  refine ⟨max C D, lt_max_of_lt_left hC,?_⟩
  intro E hE he
  have hq := labelMap_surjective E
  have hv (g : Expo) : labelMap E (g^E) = 1 :=
    (labelMap_eq_one_iff E he _).mpr ⟨_,rfl⟩
  filter_upwards [hc _ _ hq E (NeZero.pos E) (hv grow),hd _ _ hq E (NeZero.pos E) (hv turn),
    eventually_ge_atTop 2] with T hg hw hT a I hI hI₀ ζ hζ A ha hf
  have hp : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    ((Ideal.absNorm_ne_zero_iff I).mpr (Ideal.finiteQuotientOfFreeOfNeBot I hI₀)))
  have ht := logSize_pos hT
  rcases poweredOrder_pow_le_one_generator E he I hI hI₀ ζ hζ with hg'|hw'
  · exact (hg a _ (residueUnit I) _ _ hp hg' A ha hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity))
  · exact (hw a _ (residueUnit I) _ _ hp hw' A ha hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity))

theorem act_param_inj {z : Quad} (hz : z ≠ 0) :
    Function.Injective (fun u => act u z) := by
  obtain ⟨t,r⟩ := root_exists
  intro u v huv
  have hi : realPlaces t 0 z ≠ 0 := by
    rw [← map_zero (realPlaces t 0)]
    exact (r.places_inj _).ne hz
  apply r.place_inj 0
  have hv := congrArg (realPlaces t 0) huv
  change realPlaces t 0 (act u z) = realPlaces t 0 (act v z) at hv
  rw [r.act_place,r.act_place] at hv
  exact mul_right_cancel₀ hi hv

def satellites (t η : ℝ) (T : ℕ) (E : ℕ) (a : Orders.Label E) (z : Quad) : Finset Quad :=
  ((primary t η T).filter fun u => labelMap E u = a).image fun u => act u z

theorem satellites_eq (t η : ℝ) (T E : ℕ) (a : Orders.Label E) (z : Quad) :
    satellites t η T E a z =
      (Cell.packet (poolLabel (labelMap E)) (pool3 t η T) a).image (fun u => prod u z) := by
  rw [packet_eq,map_eq_image,image_image]
  rfl

theorem satellites_card (t η : ℝ) (T E : ℕ) (a : Orders.Label E) {z : Quad} (hz : z ≠ 0) :
    (satellites t η T E a z).card = ((primary t η T).filter fun u => labelMap E u = a).card :=
  card_image_of_injective _ (act_param_inj hz)

theorem satellites_mem {T : ℕ} {a : Orders.Label E} {z x : Quad} :
    x ∈ satellites t η T E a z ↔
    ∃ g ∈ primary t η T, labelMap E g = a ∧ act g z = x := by
  simp [satellites,and_assoc]

theorem act_res (I : Ideal O) (z : Quad) (u : Expo) :
    Ideal.Quotient.mk I (ofQuad (act u z)) =
      (residueUnit I u : O ⧸ I) * Ideal.Quotient.mk I (ofQuad z) := by
  rw [act_apply,ofQuad_mul,unitVec_eval,map_mul,residueUnit_val]

theorem Root.satellites_fibre (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (I : Ideal O), I.IsPrime → I ≠ ⊥ →
      ∀ ζ : ℝ, (I.absNorm:ℝ)^ζ ≤ poweredOrder E I →
      ∀ z : Quad, ofQuad z ∉ I → ∀ v : O ⧸ I,
      (((satellites t η T E a z).filter fun x => Ideal.Quotient.mk I (ofQuad x) = v).card : ℝ)
       ≤ C * ((I.absNorm:ℝ)^(-(ζ/2)) + E/logSize T) * (satellites t η T E a z).card := by
  obtain ⟨C,hC,hc⟩ := r.fibre_estimate hη
  refine ⟨C,hC,fun E _ he => ?_⟩
  filter_upwards [hc E he] with T ht a I hI hI₀ ζ hζ z hz v
  let _ := hI
  have hz₀ : z ≠ 0 := by intro he; apply hz; simp [he]
  have hz' : Ideal.Quotient.mk I (ofQuad z) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [satellites_card _ _ _ _ _ hz₀,satellites,filter_image,
    card_image_of_injective _ (act_param_inj hz₀)]
  apply ht a I hI hI₀ ζ hζ
  · exact fun _ hu => mem_filter.mp (mem_filter.mp hu).1
  · intro u hu w hw
    have hh := (mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm
    rw [act_res,act_res] at hh
    exact Units.ext (mul_right_cancel₀ hz' hh)


theorem Root.satellites_many (r : Root t) (hη : regular η) (E : ℕ) [NeZero E] (K : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (z : Quad), z ≠ 0 →
    K * Real.log T ≤ (satellites t η T E a z).card := by
  let c := normal r η hη
  have hc : 0 < c := (r.primary_log_lower hη).choose_spec.1
  let m := (Fintype.card (Orders.Label E):ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  apply eventually_all.mpr
  intro a
  have he := r.packet_floor hη (labelMap_surjective E)
  have hl := logSize_lim.eventually (eventually_ge_atTop (m * K / 4 / (c/2)))
  filter_upwards [he,hl,eventually_ge_atTop 2] with T ht hv hT z hz
  have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hc)).mp hv)
    (logSize_pos hT).le
  have hx := ht a
  rw [satellites_card _ _ _ _ _ hz]
  apply le_of_mul_le_mul_left _ hm
  unfold logSize at hu hx
  unfold m c at hu
  unfold m at hm
  linarith only [hu,hx]

theorem Root.satellites_short (r : Root t) (hη : regular η) (z : Quad) :
    ∀ᶠ T : ℕ in atTop, ∀ (E : ℕ) (a : Orders.Label E) (x : Quad),
    x ∈ satellites t η T E a z → ‖x‖ ≤ (T:ℝ) ^ (1-2*η) := by
  filter_upwards [r.primary_short hη z] with T ht E a x hx
  obtain ⟨g,hg,_,rfl⟩ := satellites_mem.mp hx
  exact ht g hg

theorem satellites_class (t η : ℝ) (T E : ℕ) (he : 2 ∣ E) (a : Orders.Label E)
    (z : Quad) (I : Ideal O) (hI : ∀ g : Expo, residueUnit I (g^E) = 1) :
    ∃ y : O, ∀ x ∈ satellites t η T E a z, Ideal.Quotient.mk I (ofQuad x) =
      Ideal.Quotient.mk I y := by
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective
    ((labelUnit E he I hI a : O ⧸ I) * Ideal.Quotient.mk I (ofQuad z))
  refine ⟨y,?_⟩
  intro x hx
  obtain ⟨u,_,hu,rfl⟩ := satellites_mem.mp hx
  rw [hy,act_res,←hu,labelUnit_apply]

theorem delta_cost {σ : ℝ} (hσ : σ < 2) (D : ℝ) (E : ℕ) :
    ∀ᶠ T : ℕ in atTop, D * ((E:ℝ)/logSize T) * (Real.log T)^(σ/2) ≤ 1 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ((tendsto_rpow_atTop (by linarith : 0 < 1-σ/2)).comp hl).eventually
    (eventually_ge_atTop (D*E/4))
  filter_upwards [he,hl.eventually (eventually_gt_atTop 0)] with T ht hT
  change 0 < Real.log T at hT
  change D*E/4 ≤ (Real.log T)^(1-σ/2) at ht
  rw [Real.rpow_sub hT,Real.rpow_one,le_div_iff₀ (by positivity)] at ht
  rw [logSize, ←mul_div_assoc,div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith


/-- A packet of the actual physical shifts, with constants fixed before the exponent E.
The finite power cutoff of the sampling domain contributes the error term δ. -/
theorem Root.satellites_uniform (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ (ζ : ℝ), ζ < 4 → ∀ (z : Quad), z ≠ 0 → ∀ K : ℝ,
    ∀ᶠ T : ℕ in atTop, ∃ δ : ℝ, 0 ≤ δ ∧ δ*(Real.log T)^((ζ/2)/2) ≤ 1 ∧
      ∀ a : Orders.Label E,
      K * Real.log T ≤ (satellites t η T E a z).card ∧
      (∀ x ∈ satellites t η T E a z, ‖x‖ ≤ (T:ℝ)) ∧
      ∀ I : Ideal O, I.IsPrime → I ≠ ⊥ → ofQuad z ∉ I →
        (I.absNorm:ℝ)^ζ ≤ poweredOrder E I → ∀ v : O ⧸ I,
      (((satellites t η T E a z).filter fun x => Ideal.Quotient.mk I (ofQuad x) = v).card : ℝ)
       ≤ (C * (I.absNorm:ℝ)^(-(ζ/2)) + δ) * (satellites t η T E a z).card := by
  obtain ⟨C,hC,hc⟩ := r.satellites_fibre hη
  refine ⟨C,hC,?_⟩
  intro E hE he ζ hζ z hz K
  filter_upwards [hc E he,delta_cost (by linarith : ζ/2 < 2) C E,
    r.satellites_short hη z,r.satellites_many hη E K,eventually_ge_atTop 2]
    with T ht hd hu hk hT
  have hL := logSize_pos hT
  refine ⟨C * ((E:ℝ)/logSize T),by positivity,hd, fun a => ⟨hk a z hz,?_,?_⟩⟩
  · intro x hx
    refine (hu E a x hx).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ) ≤ T)
      (by linarith [hη.1] : 1-2*η ≤ 1)).trans_eq (Real.rpow_one _)
  · intro I hp hi hzi hpow v
    have hh := ht a I hp hi ζ hpow z hzi v
    rwa [mul_add] at hh

end Quartic7.Fejer

end
end

section

/-! The integral modulus on which all unit exponents divisible by the chosen period are trivial. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace Quartic7.Orders

open Quartic7.Field Quartic7.Fejer
open Quartic7.Supply

def exponent (R : ℕ) : ℕ := 6 * Nat.lcmUpto R

theorem exponent_pos (R : ℕ) : 0 < exponent R :=
  Nat.mul_pos (by decide) (Nat.lcmUpto_pos R)

theorem exponent_even (R : ℕ) : 2 ∣ exponent R :=
  (show 2 ∣ 6 by decide).trans (dvd_mul_right _ _)

theorem dvd_exponent {R m : ℕ} (hm : 0 < m) (hle : m ≤ R) : m ∣ exponent R := by
  have hd : m ∣ Nat.lcmUpto R :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hm, hle⟩)
  exact hd.trans (dvd_mul_left _ _)

theorem exponent_log_linear {R : ℕ} (hR : 0 < R) :
    Real.log (exponent R : ℝ) ≤ (Real.log 6 + Real.log 4 + 4) * R := by
  have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (R : ℝ) by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hC : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hR' hC
  rw [exponent, Nat.cast_mul, Real.log_mul (by norm_num) (by exact_mod_cast
    (Nat.lcmUpto_pos R).ne')]
  push_cast
  simpa only [add_mul, one_mul, mul_one, add_assoc] using (add_le_add hmul h)

theorem exponent_log_quadratic :
    ∀ᶠ R : ℕ in atTop, Real.log (exponent R : ℝ) ≤ ((R : ℝ) ^ 2) := by
  filter_upwards [eventually_ge_atTop (⌈Real.log 6 + Real.log 4 + 4⌉₊),
    eventually_gt_atTop (0 : ℕ)] with R hR hR₀
  have hbound := (Nat.le_ceil _).trans (by exact_mod_cast hR :
    (⌈Real.log 6 + Real.log 4 + 4⌉₊ : ℝ) ≤ R)
  rw [pow_two]
  exact (exponent_log_linear hR₀).trans (mul_le_mul_of_nonneg_right hbound (by positivity))

theorem poweredOrder_span_dvd {E : ℕ} {I J : Ideal O} (hIJ : I ≤ J)
    (h : poweredOrder E I = 1) : poweredOrder E J = 1 := by
  rw [poweredOrder_eq_one_iff] at h ⊢
  intro u
  apply Units.ext
  change Ideal.Quotient.mk J (unitMap (u ^ E) : O) = Ideal.Quotient.mk J 1
  rw [Ideal.Quotient.eq]
  have hu : Ideal.Quotient.mk I (unitMap (u ^ E) : O) = Ideal.Quotient.mk I 1 :=
    congrArg (fun v : (O ⧸ I)ˣ => (v : O ⧸ I)) (h u)
  exact hIJ (Ideal.Quotient.eq.mp hu)

theorem poweredOrder_of_dvd {d E : ℕ} {I : Ideal O} (h : d ∣ E)
    (hd : poweredOrder d I = 1) : poweredOrder E I = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [poweredOrder_eq_one_iff] at hd ⊢
  intro u
  rw [pow_mul, map_pow, hd, one_pow]

theorem poweredOrder_one_when_card_sub_one_dvd (E : ℕ) {I : Ideal O} (hI : I.IsPrime)
    (hI₀ : I ≠ ⊥) (hd : I.absNorm - 1 ∣ E) : poweredOrder E I = 1 := by
  apply poweredOrder_of_dvd hd
  rw [poweredOrder_eq_one_iff, ← local_unit_card I hI hI₀]
  intro u
  rw [map_pow]
  exact pow_card_eq_one'

theorem poweredOrder_exponent_small (R : ℕ) {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (hP : I.absNorm ≤ R + 1) : poweredOrder (exponent R) I = 1 :=
  poweredOrder_one_when_card_sub_one_dvd _ hI hI₀ <|
    dvd_exponent (by have := prime_absNorm_ge_two hI hI₀; omega) (by omega)

/-- The smallest congruence relation killing all E-th powers from the
chosen unit subgroup. Working with ideals keeps the distinct primes over
a rational prime independent. -/
def unitModulus (E : ℕ) : Level :=
  Ideal.span (Set.range fun u : Expo => (unitMap (u ^ E) : O) - 1)

lemma unitModulus_le (E : ℕ) (I : Level) :
    unitModulus E ≤ I ↔ poweredOrder E I = 1 := by
  rw [unitModulus, Ideal.span_le, Set.range_subset_iff, poweredOrder_eq_one_iff]
  constructor
  · intro h u
    apply Units.ext
    change Ideal.Quotient.mk I (unitMap (u ^ E) : O) = Ideal.Quotient.mk I 1
    exact Ideal.Quotient.eq.mpr (h u)
  · intro h u
    have he : Ideal.Quotient.mk I (unitMap (u ^ E) : O) = Ideal.Quotient.mk I 1 :=
      congrArg (fun v : (O ⧸ I)ˣ => (v : O ⧸ I)) (h u)
    exact Ideal.Quotient.eq.mp he

theorem poweredOrder_unitModulus (E : ℕ) : poweredOrder E (modulus (unitModulus E)) = 1 :=
  (unitModulus_le _ _).mp le_rfl

theorem unitModulus_pos {E : ℕ} (hE : 0 < E) : 0 < unitModulus E := by
  have hm : turnDifference E ∈ unitModulus E := by
    have he : (unitMap turn : O) = turnU := by rw [← unitVec_eval, unitVec_turn]; rfl
    apply Ideal.subset_span
    refine ⟨turn,?_⟩
    dsimp only
    rw [map_pow,Units.val_pow_eq_pow_val,he]
    rfl
  exact bot_lt_iff_ne_bot.mpr fun h => turnDifference_ne_zero hE
    (by simpa only [h,Ideal.mem_bot] using hm)

def mainModulus (R : ℕ) : Level := unitModulus (exponent R)

theorem mainModulus_pos (R : ℕ) : 0 < mainModulus R := unitModulus_pos (exponent_pos R)

theorem poweredOrder_mainModulus (R : ℕ) :
    poweredOrder (exponent R) (modulus (mainModulus R)) = 1 :=
  poweredOrder_unitModulus _


theorem mainModulus_proper (R : ℕ) : mainModulus R ≠ ⊤ := by
  let I : Level := Ideal.span {root}
  have he : I.absNorm = 7 := by
    have ee : root = ofQuad (0,1,0,0) := by simp [ofQuad_def]
    rw [show I = Ideal.span {root} from rfl, Ideal.absNorm_span_singleton, ee, norm_eq]
    decide
  have hi : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    (by rw [he]; decide)
  have hn : I ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (by rw [he]; decide)
  have h : mainModulus R ≤ I := (unitModulus_le _ _).mpr
    (poweredOrder_one_when_card_sub_one_dvd _ hi hn (by rw [he]; exact dvd_mul_right 6 (Nat.lcmUpto R)))
  exact fun htop => hi.ne_top (top_le_iff.mp (htop ▸ h))

theorem poweredOrder_exponent_one_iff_mem {R : ℕ} {I : Ideal O} (hI : I.IsPrime)
    (_hI₀ : I ≠ ⊥) :
    poweredOrder (exponent R) I = 1 ↔ I ∈ primesAbove (mainModulus R) := by
  rw [mem_primesAbove (mainModulus_pos R), and_iff_right hI]
  exact (unitModulus_le _ _).symm

theorem small_mem_primesAbove_mainModulus {R : ℕ} {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (hP : I.absNorm ≤ R + 1) : I ∈ primesAbove (mainModulus R) :=
  (poweredOrder_exponent_one_iff_mem hI hI₀).mp (poweredOrder_exponent_small R hI hI₀ hP)

def mainLabelUnit (R : ℕ) : Label (exponent R) →* (O ⧸ modulus (mainModulus R))ˣ :=
  labelUnit (exponent R) (exponent_even R) (modulus (mainModulus R))
    ((poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R))

theorem fixed_prime_divisor_mem_mainModulus {x : O} (hx : x ≠ 0)
    {R : ℕ} (hR : ((Algebra.norm ℤ x : ℤ)).natAbs ≤ R + 1)
    {I : Ideal O} (hI : I ∈ primeDivisors x) :
    I ∈ primesAbove (mainModulus R) := by
  obtain ⟨hIp, him⟩ := (mem_primeDivisors hx).mp hI
  have hI₀ : I ≠ ⊥ := fun h => hx (by simpa only [h, Ideal.mem_bot] using him)
  apply small_mem_primesAbove_mainModulus hIp hI₀
  have hpos := Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hx)
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr him)
  rw [← Ideal.absNorm_span_singleton] at hR
  exact (Nat.le_of_dvd hpos hd).trans hR

end Quartic7.Orders

end
end
