import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup048

-- SPDX-License-Identifier: Apache-2.0

section
-- DyadicPath
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}
variable {a b j : ℕ}

def box (A : Row) (a : ℕ) : Finset (Tune A) := univ.filter fun u => rank u ≤ 2^a

def zones (A : Row) (Q a : ℕ) (i : ℕ) : Finset (Tune A) :=
  if i = 0 then box A a else
    univ.filter fun u => a ≤ i-1 ∧ 2^(i-1) ≤ rank u ∧ rank u ≤ min (2^i) (Q^2)

def depths (Q : ℕ) := Nat.log 2 (Q^2) + 2

lemma zone_cover (hp : ∀ p ∈ A, Prime p) (a : ℕ) (u : Tune A) (h : rank u ≤ Q^2) :
    ∃ i ∈ range (depths Q), u ∈ zones A Q a i := by
  rcases le_or_gt (rank u) (2^a) with ha|ha
  · exact ⟨0,mem_range.mpr (by unfold depths; omega),by simp [zones,box,ha]⟩
  let i := Nat.log 2 (rank u)
  have hi : i ≤ Nat.log 2 (Q^2) := Nat.log_mono_right h
  refine ⟨i+1,mem_range.mpr (by unfold depths; omega),?_⟩
  rw [zones,ite_eq_right (Nat.succ_ne_zero _)]
  exact mem_filter.mpr ⟨mem_univ _,Nat.le_log_of_pow_le (by decide) ha.le,
    Nat.pow_log_le_self _ (rank_pos hp u).ne',
    le_min (Nat.lt_pow_succ_log_self (by decide) _).le h⟩

def Narrow (φ : O →+ G) (H : ℕ) (s : Finset (Dual G)) (Q : ℕ) (R : ℝ) :=
  ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ Thin φ H Q s M ∧ Arrival H Q D ∧ M*D ≤ R

lemma Narrow.rows (hn : Narrow φ H s Q R) (hp : ∀ p ∈ A, Prime p)
    (hu : ∀ u ∈ U, rank u ≤ Q) (ht : ∀ x, ‖θ x‖ = 1) (hd : δ ≤ 1/8) (ξ : Dual G) :
    ∑ η ∈ s, flow U φ H θ δ ξ η ≤ R := by
  obtain ⟨m,d,_,hd',h,h',hh⟩ := hn
  exact (flow_rows h h' hp hu ht hd hd' _).trans hh

lemma Narrow.nonneg (h : Narrow φ H s Q R) : 0 ≤ R := by
  obtain ⟨m,d,hm,hd,_,_,hh⟩ := h
  exact (mul_nonneg hm hd).trans hh

lemma narrow_direct {N : ℝ} (h : Narrow φ H s Q R) (h' : Narrow φ H t Q M)
    (hp : ∀ p ∈ A, Prime p) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (he : M*R ≤ N^2) :
    Returns s t (flow U φ H θ (1/16)) N := by
  refine Returns.direct (flow_nn _ _ _ _ _) h.nonneg (fun i _ => h'.rows hp hu ht (by norm_num) i) ?_ he
  obtain ⟨m,d,_,hd,h,h₁,hh⟩ := h
  exact fun j _ => (flow_cols h h₁ hp hu ht (by norm_num) hd j).trans hh

end
end Sixteen.Front.High

end

section
-- ReturnZones
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {A : Row} {n B H Q : ℕ} {z : O} {δ L M R D : ℝ}
  {ξ η ζ : Dual G} {ρ θ σ : Freq} {s : Finset (Dual G)}
variable {U V : Finset (Tune A)} {t : Finset (Dual G)} {u v : Tune A}
variable {a b j : ℕ}

lemma zone_price {i : ℕ} (hi : i ≠ 0)
    (h : RangeInfo A L) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (hs : Spread φ 1 H D) (hd : 0 ≤ D)
    (hj : ∀ u : Tune A, rank u ≤ Q^2 → (used u).card ≤ j)
    (hr : 0 ≤ R) (hn : ∀ q : ℕ, 2^a ≤ q → q ≤ Q^2 → Narrow φ H s q (R*q))
    (t : Finset (Dual G)) (ξ : Dual G) :
    routes (zones A Q a i) U φ H θ s t ξ ≤ (D*Q^2)*(L^32 * (3^j * (2*R))) := by
  let V := zones A Q a i
  let q := min (2^i) (Q^2)
  have hv (u : Tune A) (he : u ∈ V) : a ≤ i-1 ∧ 2^(i-1) ≤ rank u ∧ rank u ≤ q := by
    simp only [V,zones,ite_eq_right hi] at he
    exact (mem_filter.mp he).2
  have hq : q ≤ Q^2 := min_le_right _ _
  by_cases hh : V.Nonempty
  · obtain ⟨v,he⟩ := hh
    have hlo : 2^a ≤ q :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (hv v he).1).trans
        ((hv v he).2.1.trans (hv v he).2.2)
    refine hard_rows (Z:=(2:ℝ)^(i-1)) h hu ht hs hd
      (fun u hu => ⟨by exact_mod_cast (hv u hu).2.1,hj u ((hv u hu).2.2.trans hq)⟩)
      (by positivity) ?_ t
    have he' := (hn q hlo hq).rows h.prime (U:=V) (fun u h => (hv u h).2.2)
      (θ:=1) (by simp) (δ:=1/8) le_rfl ξ
    refine he'.trans ?_
    have h₀ : (q:ℝ) ≤ 2^(i-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ i by omega)]
      exact_mod_cast (show q ≤ 2^i from min_le_left ..)
    exact (mul_le_mul_of_nonneg_left h₀ hr).trans_eq (by ring)
  have he : zones A Q a i = ∅ := not_nonempty_iff_eq_empty.mp hh
  simp only [he,routes,sum_empty,sum_const_zero]
  positivity

theorem narrow_path {N X : ℝ}
    (h : RangeInfo A L) (hu : ∀ u ∈ U, rank u ≤ Q)
    (ht : ∀ x, ‖θ x‖ = 1) (hs : Spread φ 1 H D) (hd : 0 ≤ D)
    (hj : ∀ u : Tune A, rank u ≤ Q^2 → (used u).card ≤ j)
    (hr : 0 ≤ R) (hn : ∀ q : ℕ, 2^a ≤ q → q ≤ Q^2 → Narrow φ H s q (R*q))
    (hb : Narrow φ H t Q M)
    (h₁ : M*(((2:ℝ)^a)^2*L^32 * D) ≤ X)
    (h₂ : (D*Q^2)*(L^32 * (3^j * (2*R))) ≤ X)
    (h₃ : depths Q * X ≤ N^2) :
    Returns s t (flow U φ H θ (1/16)) N := by
  intro ξ _
  refine (route_cover (range (depths Q)) (zones A Q a) h.prime hu ht
    (zone_cover h.prime a) s t ξ).trans (le_trans ?_ h₃)
  have hx : (depths Q:ℝ) * X = ∑ _ ∈ range (depths Q), X := by simp
  rw [hx]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = 0
  · subst i
    rw [zones,ite_eq_left rfl]
    exact (cheap_rows (Z:=(2:ℝ)^a) h hu ht hs hd
      (fun u hv => by exact_mod_cast (mem_filter.mp hv).2) hb.nonneg
      (hb.rows h.prime hu ht (by norm_num) ξ) s).trans h₁
  exact (zone_price hi h hu ht hs hd hj hr hn t ξ).trans h₂

end
end Sixteen.Front.High

end

section
-- BillOps
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {A : Row}
  {F D : G → ℂ} {P P' : Dual G → Dual G → ℝ} {L M R Z : ℝ}
  {s t : Finset (Dual G)} {ξ η : Dual G} {θ ρ : Freq} {B H n k : ℕ}

lemma bill_mono (h : ∀ ξ η, P ξ η ≤ P' ξ η) (F D : G → ℂ) :
    bill P F D ≤ bill P' F D :=
  expect_le_expect fun ξ _ => sum_le_sum fun η _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)) (norm_nonneg _)

lemma bill_add (P P' : Dual G → Dual G → ℝ) (F D : G → ℂ) :
    bill (fun ξ η => P ξ η + P' ξ η) F D = bill P F D + bill P' F D := by
  simp only [bill,mul_add,sum_add_distrib,expect_add_distrib]

lemma bill_scale (P : Dual G → Dual G → ℝ) (F D : G → ℂ) (R : ℝ) :
    bill (fun ξ η => R*P ξ η) F D = R * bill P F D := by
  rw [bill,bill,mul_expect]
  refine expect_congr rfl fun ξ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun η _ => by ring

lemma bill_sum {I : Type} (d : Finset I) (K : I → Dual G → Dual G → ℝ) (F D : G → ℂ) :
    bill (fun ξ η => ∑ i ∈ d, K i ξ η) F D = ∑ i ∈ d, bill (K i) F D := by
  unfold bill
  simp only [mul_sum]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun ξ _ => sum_comm

lemma lands (F : G → ℂ) : Limits univ F := fun ξ h => False.elim (h (mem_univ ξ))

lemma bill_one (F D : G → ℂ) :
    bill (fun _ _ => 1) F D ≤ Fintype.card G/2*(sqVol F + sqVol D) := by
  have he (i : Dual G) : (∑ _ : Dual G, (1:ℝ)) ≤ Fintype.card G := by simp [Dual]
  have hr : Returns (univ : Finset (Dual G)) (univ : Finset (Dual G))
      (fun _ _ => 1) (Fintype.card G) := Returns.direct (by intros; norm_num)
        (Nat.cast_nonneg _) (fun i _ => he i) (fun i _ => he i) (by rw [sq])
  exact hr.bill_bound (by intros; norm_num) (by positivity) (lands F) (lands D)

lemma bill_const (F D : G → ℂ) (hR : 0 ≤ R) :
    bill (fun _ _ => R) F D ≤ R * (Fintype.card G/2*(sqVol F + sqVol D)) := by
  simpa only [← bill_scale,mul_one] using mul_le_mul_of_nonneg_left (bill_one F D) hR

end
end Sixteen.Front.High

end

section
-- Blip
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}

def decay (H B k : ℕ) := (1024*(H:ℝ)/B)^k

def blip (n : ℕ) [Fintype (Γ n)] (B k : ℕ) (c : O) (ρ : Freq) :=
  blur (gridMap n) B k ρ (phase ρ c)

def echo (φ : O →+ Γ n) (H : ℕ) (ρ : Freq) (ξ η : Dual (Γ n)) : ℝ :=
  if Near φ H ξ η ρ (1/16) then 1 else 0

lemma echo_nn (φ : O →+ Γ n) (H : ℕ) (ρ : Freq) (ξ η : Dual (Γ n)) :
    0 ≤ echo φ H ρ ξ η := by unfold echo; split <;> norm_num

lemma blip_fourier (hρ : ∀ x, ‖ρ x‖ = 1) (hb : 0 < B) (c : O) (H k : ℕ)
    (ξ η : Dual (Γ n)) :
    ‖fiberFourier (blip n B k c ρ) (ξ-η)‖ ≤
      Fintype.card (Γ n) * (echo (gridMap n) H ρ ξ η + decay H B k) := by
  have he : 0 ≤ decay H B k := by unfold decay; positivity
  unfold echo
  split
  · refine (bounded_fourier (blur_bound hρ (phase_bound hρ c) _ hb _) _).trans ?_
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right he)
  rename_i hx
  have hx' : ¬Local H (pull (gridMap n) 1 (-(ξ-η))) ρ (1/16) := by
    rw [neg_sub]
    exact hx
  rw [zero_add,mul_comm]
  exact blur_tail hρ (phase_bound hρ c) hb hx'

lemma blip_bill (hρ : ∀ x, ‖ρ x‖ = 1) (hb : 0 < B) (c : O) (H k : ℕ) (F D : Γ n → ℂ) :
    ‖duet (blip n B k c ρ) F D‖ ≤ bill (echo (gridMap n) H ρ) F D +
      decay H B k * (Fintype.card (Γ n)/2 * (sqVol F+sqVol D)) := by
  have h := duet_bill (F:=F) (D:=D) (K:=fun ξ η => echo (gridMap n) H ρ ξ η + decay H B k)
    (fun ξ η => blip_fourier hρ hb c H k ξ η)
  rw [bill_add] at h
  exact h.trans (add_le_add_right (bill_const F D (by unfold decay; positivity)) _)

lemma echo_total (U : Finset (Tune A)) (θ : Freq) (H : ℕ) (F D : Γ n → ℂ) :
    ∑ u ∈ U, bill (echo (gridMap n) H (θ*tone u)) F D =
      bill (flow U (gridMap n) H θ (1/16)) F D := by
  rw [← bill_sum]
  simp only [flow_sum,path,echo,bill]
  rfl

end
end Sixteen.Front.High

end

section
-- BlurPay
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}

def workSum (F D : Γ n → ℂ) := (sqVol F+sqVol D)/2

lemma workSum_nn (F D : Γ n → ℂ) : 0 ≤ workSum F D := by unfold workSum sqVol; positivity

lemma group_bill (hp : ∀ p ∈ A, Prime p) (ht : ∀ x, ‖θ x‖ = 1) (hb : 0 < B)
    (h : Returns s t (flow U (gridMap n) H θ (1/16)) R) (hr : 0 < R)
    (hf : Limits s F) (hd : Limits t D) (c : O) (k : ℕ) :
    ∑ u ∈ U, ‖duet (blip n B k c (θ*tone u)) F D‖ ≤
      (R + U.card * decay H B k * Fintype.card (Γ n)) * workSum F D := by
  refine (sum_le_sum (s:=U) (fun u _ => blip_bill
    (ρ:=θ*tone u) (fun x => by rw [mul_apply,norm_mul,ht,tone_norm hp,one_mul])
    hb c H k F D)).trans ?_
  rw [sum_add_distrib,echo_total,sum_const,nsmul_eq_mul]
  refine (add_le_add_left (h.bill_bound (flow_nn _ _ _ _ _) hr hf hd) _).trans_eq ?_
  unfold workSum
  ring

lemma charge_group (hp : ∀ p ∈ A, Prime p) (ht : ∀ x, ‖θ x‖ = 1) (hb : 0 < B)
    (h : Returns s t (flow U (gridMap n) H θ (1/16)) R) (hr : 0 < R)
    (hf : Limits s F) (hd : Limits t D) (c : O) (k : ℕ)
    (a : Tune A → ℂ) (ha : ∀ u ∈ U, ‖a u‖ ≤ Z) (hz : 0 ≤ Z)
    (hm : Z * (R + U.card * decay H B k * Fintype.card (Γ n)) ≤ M) :
    ∑ u ∈ U, ‖a u * duet (blip n B k c (θ*tone u)) F D‖ ≤ M * workSum F D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (workSum_nn ..))
  rw [mul_assoc Z]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (group_bill hp ht hb h hr hf hd c k) hz)
  rw [mul_sum]
  exact sum_le_sum fun u hu => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha u hu) (norm_nonneg _)

def tariff (a : Row → ℝ) (u : Tune A) := (a (used u):ℂ) * (fare u:ℂ)

lemma tariff_le {a : Row → ℝ} (h : Band A Q Z a) (hh : (used u).card ≤ j)
    (hr : M ≤ rank u) (hM : 0 < M) (hz : 0 ≤ Z) :
    ‖tariff a u‖ ≤ Z * 16^j * (1/M) := by
  rw [tariff,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (fare_nn _)]
  exact mul_le_mul ((h.bound _ (mem_powerset.mpr (used_sub u))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hh) hz))
    (fare_upper hr hM) (fare_nn _) (by positivity)

end
end Sixteen.Front.High

end

section
-- Octaves
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}

def Extinct (A : Row) (d : ℕ) (a : Row → ℝ) :=
  ∀ e ∈ A.powerset, normD e ≤ d → a e = 0

def octave (A : Row) (d Q i : ℕ) : Finset (Tune A) :=
  univ.filter fun u => d < rank u ∧ rank u ≤ Q ∧ Nat.log 2 (rank u) = i

def roof (Q i : ℕ) := min Q (2^(i+1))

lemma octave_bounds (hp : ∀ p ∈ A, Prime p) {i : ℕ} (h : u ∈ octave A d Q i) :
    d < rank u ∧ (2:ℕ)^i ≤ rank u ∧ rank u ≤ roof Q i := by
  obtain ⟨hu,hq,rfl⟩ := (mem_filter.mp h).2
  exact ⟨hu,Nat.pow_log_le_self _ (rank_pos hp _).ne',le_min hq
    (Nat.lt_pow_succ_log_self (by decide) _).le⟩

lemma octave_cover (hh : Band A Q Z a) (hd : Extinct A d a) (f : Tune A → ℂ) :
    (∑ u, ‖tariff a u * f u‖) =
      ∑ i ∈ range (Nat.log 2 Q + 1), ∑ u ∈ octave A d Q i, ‖tariff a u * f u‖ := by
  unfold octave
  simp only [sum_filter]
  rw [sum_comm (s:=range _)]
  refine sum_congr rfl fun u _ => ?_
  by_cases he : a (used u) = 0
  · simp [tariff,he]
  have hm := mem_powerset.mpr (used_sub u)
  have h₁ : rank u ≤ Q := hh.level _ hm he
  have h₂ : d < rank u := lt_of_not_ge fun hz => he (hd _ hm hz)
  have h₃ := Nat.log_mono_right (b:=2) h₁
  simp [h₁,h₂,Nat.lt_succ_of_le h₃]

def LevelBound (A : Row) (H d Q : ℕ) (s t : Finset (Dual (Γ n))) (M : ℝ) :=
  ∀ q : ℕ, d < q → q ≤ Q → ∀ U : Finset (Tune A), (∀ u ∈ U, rank u ≤ q) →
    ∀ θ : Freq, (∀ x, ‖θ x‖ = 1) → Returns s t (flow U (gridMap n) H θ (1/16)) (M*q)

def mist (n H B k Q : ℕ) [Fintype (Γ n)] (L : ℝ) :=
  (Q:ℝ)^2 * L^32 * decay H B k * Fintype.card (Γ n)

lemma mist_nn (n H B k Q : ℕ) [Fintype (Γ n)] (L : ℝ) :
    0 ≤ mist n H B k Q L := by unfold mist decay; positivity

lemma octave_mist (h : RangeInfo A L) (d i H B k Q : ℕ) (n : ℕ) [Fintype (Γ n)] :
    (octave A d Q i).card * decay H B k * Fintype.card (Γ n) ≤ mist n H B k Q L := by
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by unfold decay; positivity))
    (Nat.cast_nonneg _)
  exact tone_count h (fun u hu => Nat.cast_le.mpr (mem_filter.mp hu).2.2.1)

end
end Sixteen.Front.High

end

section
-- ToneBill
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}

def octaveFee (n H B k Q j : ℕ) [Fintype (Γ n)] (Z M L : ℝ) :=
  Z*16^j*(2*M + mist n H B k Q L)

def totalFee (n H B k Q j : ℕ) [Fintype (Γ n)] (Z M L : ℝ) :=
  ((Nat.log 2 Q:ℝ)+1) * octaveFee n H B k Q j Z M L

lemma octave_nn (hZ : 0 ≤ Z) (hM : 0 ≤ M) :
    0 ≤ octaveFee n H B k Q j Z M L :=
  mul_nonneg (by positivity) (add_nonneg (by positivity) (mist_nn ..))

lemma octave_arith {i : ℕ} (hZ : 0 ≤ Z) (hM : 0 ≤ M) (hA : RangeInfo A L) :
    Z*16^j*(1/(2:ℝ)^i) * (M*roof Q i +
      (octave A d Q i).card * decay H B k * Fintype.card (Γ n)) ≤
      octaveFee n H B k Q j Z M L := by
  have h₁ : (roof Q i:ℝ) ≤ (2:ℝ)^(i+1) := by
    exact_mod_cast (show roof Q i ≤ 2^(i+1) from min_le_right ..)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hM
  have h₃ := (octave_mist hA d i H B k Q n).trans
    (le_mul_of_one_le_left (mist_nn ..) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)))
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃)
    (by positivity : 0 ≤ Z*16^j*(1/(2:ℝ)^i))).trans_eq ?_
  rw [octaveFee,pow_succ]
  field_simp

lemma octave_bill (hA : RangeInfo A L) (hh : Band A Q Z a) (hz : 0 ≤ Z)
    (hm : 0 < M) (h : LevelBound A H d Q s t M)
    (hj : ∀ u : Tune A, rank u ≤ Q → (used u).card ≤ j)
    (ht : ∀ x, ‖θ x‖ = 1) (hb : 0 < B)
    (hf : Limits s F) (hd : Limits t D) (c : O) (k i : ℕ) :
    ∑ u ∈ octave A d Q i, ‖tariff a u * duet (blip n B k c (θ*tone u)) F D‖ ≤
      octaveFee n H B k Q j Z M L * workSum F D := by
  by_cases he : (octave A d Q i).Nonempty
  · obtain ⟨u,hu⟩ := he
    have hx := octave_bounds hA.prime hu
    have hr := hx.1.trans_le hx.2.2
    have hp := (Nat.cast_pos (α:=ℝ)).mpr ((Nat.zero_le d).trans_lt hr)
    have hh' := h _ hr (min_le_left _ _) (octave A d Q i)
      (fun u hu => (octave_bounds hA.prime hu).2.2) θ ht
    refine charge_group hA.prime ht hb hh' (by positivity) hf hd c k _ ?_
      (by positivity) (octave_arith hz hm.le hA)
    intro v hv
    exact tariff_le hh (hj v (mem_filter.mp hv).2.2.1)
      (by exact_mod_cast (octave_bounds hA.prime hv).2.1) (by positivity) hz
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  exact mul_nonneg (octave_nn hz hm.le) (workSum_nn ..)

end
end Sixteen.Front.High

end

section
-- SoftGrid
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}

def sampleAt (c : O) (v : Γ n) (y : CubeDraw B k) :=
  lift (v+gridMap n (cubeSum y)) + c - cubeSum y

def soft (n : ℕ) [Fintype (Γ n)] (B k : ℕ) (c : O) (F : O → ℂ) (v : Γ n) :=
  𝔼 y : CubeDraw B k, F (sampleAt c v y)

lemma soft_eq (F : O → ℂ) (hb : 0 < B) {v : Γ n} (hv : Inner n B k v) :
    soft n B k c F v = F (lift v+c) := by
  let _ : Nonempty (CubeSample B) := cubeSample_nonempty hb
  refine (expect_congr rfl (g:=fun _ => F (lift v+c)) ?_).trans (Fintype.expect_const _)
  intro y _
  rw [sampleAt,hv _ (cubeSum_bound _),add_right_comm,add_sub_cancel_right]

lemma soft_duet (G : O → ℂ) (hb : 0 < B) (hf : ∀ x, F x ≠ 0 → Inner n B k x) :
    duet (soft n B k c G) F D = duet (fun x => G (lift x+c)) F D := by
  unfold duet
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : F x = 0
  · simp [hx]
  rw [soft_eq G hb (hf x hx)]

lemma soft_bound {G : O → ℂ} (hb : 0 < B) (he : ∀ (v : Γ n) (y : CubeDraw B k),
    ‖G (sampleAt c v y)‖ ≤ M) : Bounded (soft n B k c G) M := by
  let _ : Nonempty (CubeSample B) := cubeSample_nonempty hb
  intro v
  exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun y _ => he v y)

lemma soft_phase (hρ : ∀ x, ‖ρ x‖ = 1) (n : ℕ) [Fintype (Γ n)] (B k : ℕ) (c : O) :
    soft n B k c ρ = blip n B k c ρ := by
  funext v
  refine expect_congr rfl fun y _ => ?_
  change ρ (sampleAt c v y) = ρ (lift (v+gridMap n (cubeSum y)) + c) * conj (ρ (cubeSum y))
  rw [sampleAt,AddChar.map_sub_eq_div,div_eq_mul_inv]
  have hu : ρ (cubeSum y) * conj (ρ (cubeSum y)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hρ]
    simp
  rw [eq_inv_of_mul_eq_one_right hu]

lemma soft_sum {I : Type} [Fintype I] (F D : Γ n → ℂ) (B k : ℕ) (c : O)
    (h : I → O → ℂ) (w : I → ℂ) :
    duet (soft n B k c (fun x => ∑ i, w i * h i x)) F D =
      ∑ i, w i * duet (soft n B k c (h i)) F D := by
  unfold duet soft
  simp only [expect_sum_comm,← mul_expect,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  ring

end
end Sixteen.Front.High

end

section
-- SoftTransfer
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}

def mix (a : Row → ℝ) (A : Row) (x : O) := blend A a ram (divisors A x)

lemma soft_transform (n : ℕ) [Fintype (Γ n)] (B k : ℕ) (c : O) (F D : Γ n → ℂ)
    (g : O → ℝ) (f : O → ℂ) :
    duet (soft n B k c (fun x => (g x:ℂ)*f x)) F D =
    ∑ p : Γ n × CubeDraw B k, (star (F p.1) * D p.1 * (g (sampleAt c p.1 p.2):ℂ) /
      (Fintype.card (CubeDraw B k):ℂ)) * f (sampleAt c p.1 p.2) := by
  rw [Fintype.sum_prod_type]
  unfold duet soft
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,← mul_div_assoc]
  simp only [mul_sum,sum_div]
  exact sum_congr rfl fun y _ => by ring

lemma Synth.transfer (h : Synth L C f) (hM : 0 ≤ M) (g : O → ℝ)
    (hs : ∀ ρ, Rational L ρ →
      ‖duet (soft n B k c (fun x => (g x:ℂ) * ρ x)) F D‖ ≤ M) :
    ‖duet (soft n B k c (fun x => (g x:ℂ) * (f x:ℂ))) F D‖ ≤ C*M := by
  simp only [soft_transform] at hs ⊢
  exact h.2 (fun p : Γ n × CubeDraw B k => sampleAt c p.1 p.2) _ _ hM hs

lemma soft_mix (hp : ∀ p ∈ A, Prime p) (ht : ∀ x, ‖θ x‖ = 1) (n : ℕ) [Fintype (Γ n)]
    (B k : ℕ) (c : O) (F D : Γ n → ℂ) (a : Row → ℝ) :
    duet (soft n B k c (fun x => (mix a A x:ℂ) * θ x)) F D =
      ∑ u : Tune A, tariff a u * duet (blip n B k c (θ*tone u)) F D := by
  have he (x : O) : (mix a A x:ℂ) * θ x =
      ∑ u : Tune A, tariff a u * (θ*tone u) x := by
    rw [mix,blend_tone hp,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [tariff,mul_apply]; ring
  simp_rw [he]
  rw [soft_sum F D B k c (fun u : Tune A => (θ*tone u : Freq)) (tariff a)]
  refine sum_congr rfl fun u _ => ?_
  rw [soft_phase (ρ:=θ*tone u) (by intro x; rw [mul_apply,norm_mul,ht,tone_norm hp,one_mul])]

end
end Sixteen.Front.High

end

section
-- SoftEstimate
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}

lemma total_nn (hz : 0 ≤ Z) (hm : 0 ≤ M) :
    0 ≤ totalFee n H B k Q j Z M L :=
  mul_nonneg (by positivity) (octave_nn hz hm)

theorem soft_estimate (hA : RangeInfo A L) (hh : Band A Q Z a) (he : Extinct A d a)
    (hz : 0 ≤ Z) (hm : 0 < M) (h : LevelBound A H d Q s t M)
    (hj : ∀ u : Tune A, rank u ≤ Q → (used u).card ≤ j)
    (ht : ∀ x, ‖θ x‖ = 1) (hb : 0 < B)
    (hf : Limits s F) (hd : Limits t D) (c : O) (k : ℕ) :
    ‖duet (soft n B k c (fun x => (mix a A x:ℂ) * θ x)) F D‖ ≤
      totalFee n H B k Q j Z M L * workSum F D := by
  rw [soft_mix hA.prime ht]
  refine (norm_sum_le _ _).trans ?_
  rw [octave_cover hh he (fun u => duet (blip n B k c (θ*tone u)) F D)]
  refine (sum_le_sum fun i _ => octave_bill hA hh hz hm h hj ht hb hf hd c k i).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,totalFee,mul_assoc]

theorem short_estimate (hA : RangeInfo A L) (hh : Band A Q Z a) (he : Extinct A d a)
    (hz : 0 ≤ Z) (hm : 0 < M) (h : LevelBound A H d Q s t M)
    (hj : ∀ u : Tune A, rank u ≤ Q → (used u).card ≤ j)
    (hs : Synth R C f) (hb : 0 < B)
    (hf : Limits s F) (hd : Limits t D) (c : O) (k : ℕ) :
    ‖duet (soft n B k c (fun x => (mix a A x:ℂ) * (f x:ℂ))) F D‖ ≤
      C * totalFee n H B k Q j Z M L * workSum F D := by
  rw [mul_assoc]
  refine hs.transfer (mul_nonneg (total_nn hz hm.le) (workSum_nn ..)) _ ?_
  exact fun ρ hρ => soft_estimate hA hh he hz hm h hj hρ.finite.norm hb hf hd c k

end
end Sixteen.Front.High

end

section
-- MaskTransfer
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}
open Matrix

def shed (s : Finset (Dual (Γ n))) (F : Γ n → ℂ) := sqVol (F - mask s *ᵥ F)

lemma mask_limits (s : Finset (Dual (Γ n))) (F : Γ n → ℂ) :
    Limits s (mask s *ᵥ F) := by
  intro ξ h
  rw [mask_fourier,Project.slice,ite_eq_right h]

lemma mask_transfer {X : Γ n → ℝ} (hx : ∀ v, |X v| ≤ R) (hc : 0 ≤ C) (hz : 0 < Z)
    (hp : R^2 ≤ C*Z) (hm : 0 ≤ M)
    (hs : ∀ F D, Limits s F → Limits t D → ‖form X F D‖ ≤ M * workSum F D)
    (F D : Γ n → ℂ) :
    ‖form X F D‖ ≤ (M/2+Z)*(sqVol F+sqVol D) + C*(shed s F + shed t D) := by
  let f := mask s *ᵥ F
  let g := mask t *ᵥ D
  have he := hs f g (mask_limits s F) (mask_limits t D)
  rw [form_split X F D f g]
  refine (norm_add_le _ _).trans ?_
  rw [form_swap X f (D-g)]
  refine (add_le_add (norm_add_le _ _) (form_price (D-g) f hx hc hz hp)).trans ?_
  have hf : sqVol f ≤ sqVol F := mask_cost .. 
  have hg : sqVol g ≤ sqVol D := mask_cost ..
  change _ ≤ _ + C*(sqVol (F-f) + sqVol (D-g))
  unfold workSum at he
  linarith only [he,form_price (F-f) D hx hc hz hp,
    mul_le_mul_of_nonneg_left hf hz.le, mul_le_mul_of_nonneg_left (add_le_add hf hg) hm]

def softReal (n : ℕ) [Fintype (Γ n)] (B k : ℕ) (c : O) (f g : O → ℝ) (x : Γ n) :=
  𝔼 y : CubeDraw B k, g (sampleAt c x y) * f (sampleAt c x y)

lemma softReal_eq (n : ℕ) [Fintype (Γ n)] (B k : ℕ) (c : O) (f g : O → ℝ) (x : Γ n) :
    (softReal n B k c f g x:ℂ) = soft n B k c (fun z => (g z:ℂ)*(f z:ℂ)) x := by
  simp only [softReal,soft,Complex.ofReal_expect,Complex.ofReal_mul]

lemma real_duet (B k : ℕ) (c : O) (f g : O → ℝ) (F D : Γ n → ℂ) :
    form (softReal n B k c f g) F D =
      duet (soft n B k c (fun z => (g z:ℂ)*(f z:ℂ))) F D := by
  unfold form duet
  refine sum_congr rfl fun x _ => ?_
  rw [softReal_eq,mul_comm _ (D x)]

lemma softReal_le {X Y : ℝ} (hb : 0 < B)
    (hh : ∀ (v : Γ n) (y : CubeDraw B k),
      |g (sampleAt c v y)| ≤ X ∧ |f (sampleAt c v y)| ≤ Y) (x : Γ n) :
    |softReal n B k c f g x| ≤ X*Y := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,softReal_eq]
  refine soft_bound hb (fun v y => ?_) x
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  obtain ⟨hg,hf⟩ := hh v y
  exact mul_le_mul hg hf (abs_nonneg _) ((abs_nonneg _).trans hg)

end
end Sixteen.Front.High

end

section
-- Outer
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}

def outer (a : Row → ℝ) (d : ℕ) (e : Row) :=
  if normD e ≤ d then 0 else a e

lemma outer_band (h : Band A Q Z a) (hz : 0 ≤ Z) (d : ℕ) :
    Band A Q Z (outer a d) := by
  constructor
  · intro e he
    unfold outer
    split
    · rw [abs_zero]; positivity
    exact h.bound _ he
  intro e he hn
  exact h.level e he (fun h => hn (by simp [outer,h]))

lemma outer_zero (A : Row) (a : Row → ℝ) (d : ℕ) : Extinct A d (outer a d) :=
  fun _ _ h => ite_eq_left h

lemma outer_split (a : Row → ℝ) (d : ℕ) (A e : Row) :
    blend A a ram e = blend A (cut a d) ram e + blend A (outer a d) ram e := by
  unfold blend
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  unfold cut outer
  split <;> simp

lemma mix_sup (hA : RangeInfo A L) (hh : Band A Q (L^32) a)
    (hj : (divisors A x).card ≤ j) : |mix a A x| ≤ L^64 * 17^j := by
  have hh' := to_band hh hA
  rw [← pow_add] at hh'
  have he : ∑ e ∈ (divisors A x).powerset, (16:ℝ)^e.card =
      17^(divisors A x).card := by
    simpa [show (16:ℝ)+1=17 by norm_num] using
      (prod_add_one (f:=fun _ => (16:ℝ)) (divisors A x)).symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 17) hj) (by positivity : 0 ≤ L^64))
  rw [mix,to_hits,hit_sum,← he,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr
      (show A ∩ divisors A x ⊆ divisors A x from inter_subset_right)) (fun _ _ _ => by positivity))
  exact sum_le_sum fun e he => hh'.bound e (powerset_mono.mpr inter_subset_left he)

lemma tiled_split {E I : ℕ} (ha : Expansion A E I L a) (J : Row)
    (d : ℕ) (c : O) (F D : Γ n → ℂ) :
    form (tiled A J (selCentered A E I) c) F D =
      form (tiled A J (blend A (cut a d) ram) c) F D +
      form (tiled A J (blend A (outer a d) ram) c) F D := by
  rw [ha.eq,form,form,form,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold tiled weight
  rw [outer_split a d]
  push_cast
  ring

end
end Sixteen.Front.High

end

section
-- OutsideCost
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}
variable {P T X Y E : ℝ}

lemma approx_change (hb : 0 < B) (hf : ∀ x, F x ≠ 0 → Inner n B k x)
    (c : O) (J : Row) (a : Row → ℝ) (A : Row) (f : O → ℝ) (D : Γ n → ℂ) :
    form (tiled A J (blend A a ram) c) F D =
      form (softReal n B k c f (mix a A)) F D +
        form (fun v => weighted J f (mix a A) (lift v+c)) F D := by
  rw [real_duet,soft_duet _ hb hf,form,duet,form,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold tiled weight weighted mix
  push_cast
  ring

def spectralError (n H B k Q j : ℕ) [Fintype (Γ n)] (L C M : ℝ) :=
  C * totalFee n H B k Q j (L^32) M L

theorem outside_cost (hA : RangeInfo A L) (hh : Band A Q (L^32) a) (he : Extinct A d a)
    (hm : 0 < M) (h : LevelBound A H d Q s t M)
    (hj : ∀ u : Tune A, rank u ≤ Q → (used u).card ≤ j)
    (hs : Synth R C f) (hb : 0 < B) (hi : ∀ x, F x ≠ 0 → Inner n B k x)
    (hE : ∑ v : Γ n, defects J f (lift v+c) ≤ E)
    (h₁ : ∀ (v : Γ n) (y : CubeDraw B k),
      (divisors A (sampleAt c v y)).card ≤ j ∧ |f (sampleAt c v y)| ≤ P)
    (h₂ : ∀ v : Γ n, (divisors A (lift v+c)).card ≤ j)
    (hX : 0 ≤ X) (hY : 0 < Y) (hR : (L^64 * 17^j * P)^2 ≤ X*Y)
    (hf : Bounded F Z) (hd : Bounded D Z) (hz : 0 ≤ Z) :
    ‖form (tiled A J (blend A a ram) c) F D‖ ≤
      (spectralError n H B k Q j L C M / 2 + Y)*(sqVol F+sqVol D) + X*(shed s F + shed t D) +
        E*(L^64 * 17^j * Z^2) := by
  rw [approx_change hb hi c J a A f]
  refine (norm_add_le _ _).trans (add_le_add ?_ (change_form hf hd hz
    (by positivity) (fun v => mix_sup hA hh (h₂ v)) hE))
  refine mask_transfer (softReal_le hb fun v y => ⟨mix_sup hA hh (h₁ v y).1,(h₁ v y).2⟩)
    hX hY hR (mul_nonneg hs.1 (total_nn (by positivity) hm.le)) ?_ F D
  intro F D hF hD
  rw [real_duet]
  exact short_estimate hA hh he (by positivity) hm h hj hs hb hF hD c k

end
end Sixteen.Front.High

end

section
-- OuterRegime
open Real CMGold Finset
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Front.High
noncomputable section

open Project Sieve
open Seven (fiberFourier fiber_fourier_parseval)
variable {n : ℕ} [Fintype (Γ n)] {A J : Row} {F D : Γ n → ℂ}
  {s t : Finset (Dual (Γ n))} {ξ η : Dual (Γ n)} {B H m k j Q : ℕ}
  {θ ρ : Freq} {L M R C Z : ℝ} {x c : O} {u : Tune A}
  {U : Finset (Tune A)} {f g : O → ℝ}
variable {d : ℕ} {a : Row → ℝ}
variable {Y X P T : ℝ} {I S r ℓ : ℕ}

structure Range (A J : Row) (L Y : ℝ) (j m ℓ : ℕ) : Prop where
  large : RangeInfo A L
  small : RangeInfo J L
  lower : ∀ p ∈ A, ℓ ≤ p.absNorm
  big : 1 < ℓ
  norm : exp Y ≤ (ℓ:ℝ)^j
  log : (2:ℝ)^m ≤ Y
  top : ∀ p ∈ J, p.absNorm ≤ exp (2^m)

def Padded (n : ℕ) [Fintype (Γ n)] (B k : ℕ) (c : O) (Y : ℝ) :=
  ∀ v : Γ n, ∀ y, ht y ≤ k*(B:ℝ) → lift v + c - y ≠ 0 ∧ nrm (lift v+c-y) ≤ exp Y

lemma Padded.plain (h : Padded n B k c Y) (v : Γ n) :
    lift v+c ≠ 0 ∧ nrm (lift v+c) ≤ exp Y := by
  simpa using h v 0 (by rw [ht_zero]; positivity)

lemma Padded.draw (h : Padded n B k c Y) (v : Γ n) (y : CubeDraw B k) :
    sampleAt c v y ≠ 0 ∧ nrm (sampleAt c v y) ≤ exp Y :=
  h _ _ (cubeSum_bound _)

lemma Range.used_small (h : Range A J L Y j m ℓ) (hQ : Q ≤ exp Y)
    (u : Tune A) (hu : rank u ≤ Q) : (used u).card ≤ j :=
  tone_short h.big h.lower (Nat.cast_le (α:=ℝ) |>.mp (by
    rw [Nat.cast_pow]
    exact (Nat.cast_le.mpr hu).trans (hQ.trans h.norm)))

lemma Range.primes (h : Range A J L Y j m ℓ) (hx : x ≠ 0) (hn : nrm x ≤ exp Y) :
    (divisors A x).card ≤ j :=
  (Nat.pow_le_pow_iff_right h.big).mp ((power_bound h.large.prime h.lower hx).trans
    ((Nat.cast_le (α:=ℝ)).mp (by rw [Nat.cast_pow]; exact hn.trans h.norm)))

lemma Range.few (h : Range A J L Y j m ℓ) (hp : Padded n B k c Y) : Few A n c j :=
  fun v => h.primes (hp.plain v).1 (hp.plain v).2

def screenFee (C Y R : ℝ) (m r : ℕ) := exp (C * fee Y R m r)

def truncLoss (n : ℕ) [Fintype (Γ n)] (T L : ℝ) (r : ℕ) :=
  Fintype.card (Γ n) * (2 * (exp (2*T*log L)/T^r))

lemma Range.pick (h : Range A J L Y j m ℓ) (hp : Padded n B k c Y)
    (hc : Census C) (hC : 0 ≤ C) (hr : 1 ≤ R)
    (hT : 0 < T) (hi : geoConst K * I ≤ S) (hs : 32*(S:ℝ) ≤ n)
    (he : exp (r*(2:ℝ)^m) < (I:ℝ)^8) :
    ∃ f : O → ℝ, Synth (fee Y R m r) (screenFee C Y R m r) f ∧
      (∑ v : Γ n, defects J f (lift v+c)) ≤ truncLoss n T L r ∧
      ∀ (v : Γ n) (y : CubeDraw B k),
        (divisors A (sampleAt c v y)).card ≤ j ∧ |f (sampleAt c v y)| ≤ R^r := by
  obtain ⟨f,hf⟩ := screens hc hC hr m r h.log h.small.prime h.top
  refine ⟨f,hf.synth,hf.grid h.small hi hs (fun d hd => screen_norm h.top he hd)
    hp.plain hT,?_⟩
  intro v y
  obtain ⟨hx,hn⟩ := hp.draw v y
  exact ⟨h.primes hx hn,hf.max _ hx hn⟩

end
end Sixteen.Front.High

end
