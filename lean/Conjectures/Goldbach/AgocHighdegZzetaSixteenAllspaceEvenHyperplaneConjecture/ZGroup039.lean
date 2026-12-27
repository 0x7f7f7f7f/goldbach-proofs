import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup038

-- SPDX-License-Identifier: Apache-2.0

section
-- SheetCost
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Seven (fiberFourier fiber_fourier_parseval)
variable {G V E : Type} [AddCommGroup G] [Fintype G] [Fintype V] [Fintype E]
  {α : V → G} {β : E → G} {M : Matrix V V ℂ} {P : Matrix E E ℂ}
  {f g : G → ℂ} {R δ ε η : ℝ}
variable {X : G → ℝ} {A C D a b R₁ R₂ : ℝ}
  {S : Finset G}

def realSheet (α : V → G) (β : E → G) (X : G → ℝ) (x : G) (u : V × E) :=
  X (x+α u.1+β u.2)

lemma sheetForm (α : V → G) (β : E → G) (X : G → ℝ) (f g : G → ℂ) :
    (Fintype.card (V×E):ℝ)*‖form X f g‖ ≤
    ∑ x, ‖form (realSheet α β X x) (sheet α β f x) (sheet α β g x)‖ := by
  refine le_trans ?_ (norm_sum_le _ _)
  have h (u : V×E) : ∑ x, star (sheet α β f x u) *
      ((realSheet α β X x u:ℂ) * sheet α β g x u) = form X f g := by
    simp only [sheet,realSheet,add_assoc]
    exact Equiv.sum_comp (Equiv.addRight _) (fun x => star (f x) * ((X x:ℂ)*g x))
  unfold form
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  exact le_rfl

def fee (A C : ℝ) (P : Matrix E E ℂ) (M : Matrix V V ℂ) (h k : V × E → ℂ) :=
  A*(sqVol h+sqVol k) + C*(sqVol (h-along P h)+sqVol (k-across M k))

lemma fee_nn (ha : 0 ≤ A) (hc : 0 ≤ C) (P : Matrix E E ℂ) (M : Matrix V V ℂ)
    (h k : V × E → ℂ) : 0 ≤ fee A C P M h k := add_nonneg (mul_nonneg ha (add_nonneg (sqVol_nonneg _) (sqVol_nonneg _)))
    (mul_nonneg hc (add_nonneg (sqVol_nonneg _) (sqVol_nonneg _)))

lemma fee_total (hf : Captured P β f ε R₁) (hg : Captured M α g ε R₂)
    (A : ℝ) (hc : 0 ≤ C) :
    (∑ x, fee A C P M (sheet α β f x) (sheet α β g x)) ≤
    Fintype.card (V×E) * ((A+C*ε)*(sqVol f+sqVol g)+C*(R₁+R₂)) := by
  simp only [fee,sum_add_distrib,← Finset.mul_sum,sheet_total]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (hf.horizontal α) (hg.vertical β)) hc) _).trans_eq ?_
  ring

lemma sheetEstimate [DecidableEq E] (hp : Compression P a)
    (hx : ∀ x, |X x| ≤ R) (hf : Bounded f A) (hg : Bounded g A)
    (hd : 0 ≤ δ) (hC : 0 ≤ C) (hD : 0 < D) (hr : R^2 ≤ C*D)
    (h : ∀ x ∉ S, CrossBound P M (realSheet α β X x) δ) :
    (Fintype.card (V×E):ℝ)*‖form X f g‖ ≤
    (∑ x, fee (δ/2+D) C P M (sheet α β f x) (sheet α β g x)) +
      S.card*(Fintype.card (V×E)*(A*(R*A))) := by
  refine (sheetForm α β X f g).trans ?_
  rw [← nsmul_eq_mul,← sum_const,show S = univ.filter (· ∈ S) from by simp, sum_filter]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split
  · exact (form_trivial (fun _ => hx _) (fun _ => hf _) (fun _ => hg _)).trans
      (le_add_of_nonneg_left (fee_nn (by positivity) hC _ _ _ _))
  · rename_i he
    rw [add_zero]
    exact (h x he).cost hp (fun _ => hx _) hC hD hr _ _

theorem global_cost [Nonempty E] [Nonempty V] [DecidableEq E] (hp : Compression P a)
    (hx : ∀ x, |X x| ≤ R) (hf : Bounded f A) (hg : Bounded g A)
    (hd : 0 ≤ δ) (hC : 0 ≤ C) (hD : 0 < D) (hr : R^2 ≤ C*D)
    (hf' : Captured P β f ε R₁) (hg' : Captured M α g ε R₂)
    (h : ∀ x ∉ S, CrossBound P M (realSheet α β X x) δ) :
    ‖form X f g‖ ≤ (δ/2+D+C*ε)*(sqVol f+sqVol g)+C*(R₁+R₂)+S.card*(A*(R*A)) := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (V×E):ℝ) by positivity)
  refine (sheetEstimate hp hx hf hg hd hC hD hr h).trans ?_
  refine (add_le_add_left (fee_total hf' hg' _ hC) _).trans_eq ?_
  ring

end
end Sixteen.Front.Project

end

section
-- CubePoints
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open CMGold
variable {G : Type*} [AddCommGroup G] [Fintype G] {τ : O →+ G} {n B H : ℕ} {ε : ℝ}

def points (τ : O →+ G) (n : ℕ) (y : G) :=
  ∑ x ∈ cubeBase n, if τ x = y then (1:ℝ) else 0

lemma all_points (τ : O →+ G) (n : ℕ) : ∑ y, points τ n y = (n:ℝ)^8 := by
  rw [show (∑ y, points τ n y) = _ from
    sum_comm (s:=univ) (t:=cubeBase n) (f:=fun y x => if τ x = y then (1:ℝ) else 0)]
  simp [cube_card]

lemma points_move {y z : G} {u : O} (hu : ht u ≤ B)
    (he : τ u = z - y - τ (cubeBias B)) :
    points τ n y ≤ points τ (n+2*B) z := by
  let e := (Equiv.addRight (cubeBias B + u)).toEmbedding
  have hi : (cubeBase n).map e ⊆ cubeBase (n+2*B) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    change v + (cubeBias B + u) ∈ _
    rw [← add_assoc]
    exact (cube_overlap (n:=n+2*B) hu (by simpa using hv : v ∈ cubeBase (n+2*B-2*B))).2
  unfold points
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by split <;> norm_num))
  rw [sum_map]
  refine sum_le_sum fun x _ => ?_
  rw [show e x = x+(cubeBias B+u) from rfl,map_add,map_add,he]
  split
  · rename_i hh
    rw [hh,ite_eq_left (by abel)]
  · split <;> norm_num

def Radius (τ : O →+ G) (B : ℕ) := ∀ y, ∃ x, τ x = y ∧ ht x ≤ B

lemma points_compare (hr : Radius τ B) (n : ℕ) (y z : G) :
    points τ n y ≤ points τ (n+2*B) z := by
  obtain ⟨u,hu,hh⟩ := hr (z - y - τ (cubeBias B))
  exact points_move hh hu

lemma points_upper (hr : Radius τ B) (n : ℕ) (y : G) :
    Fintype.card G * points τ n y ≤ ((n:ℝ)+2*B)^8 := by
  have h := sum_le_sum (s:=univ) (fun z _ => points_compare hr n y z)
  simpa [all_points] using h

lemma points_lower (hr : Radius τ B) (hn : 2*B ≤ n) (y : G) :
    ((n:ℝ)-2*B)^8 ≤ Fintype.card G * points τ n y := by
  have h := sum_le_sum (s:=univ) (fun z _ => points_compare hr (n-2*B) z y)
  simpa [all_points,Nat.sub_add_cancel hn,Nat.cast_sub hn] using h

end
end Sixteen.Front.Project

end

section
-- CubeRelative
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open CMGold
variable {G : Type*} [AddCommGroup G] [Fintype G] {τ : O →+ G} {n B H : ℕ} {ε : ℝ}

lemma inset (hn : 0 < n) (hb : 2*B ≤ n) (he : 32*B ≤ ε*(n:ℝ)) :
    2*((n:ℝ)^8-((n:ℝ)-2*B)^8) ≤ ε*n^8 := by
  have h := (cubeLoss_le n B hn).trans ((div_le_iff₀ (by positivity)).mpr he)
  rw [cubeLoss,Nat.cast_sub hb,div_le_iff₀ (by positivity)] at h
  push_cast at h
  exact h

lemma outset (hn : 0 < n) (he : 32*B ≤ ε*(n:ℝ)) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    ((n:ℝ)+2*B)^8 - (n:ℝ)^8 ≤ ε*n^8 := by
  have h := inset (n:=n+2*B) (B:=B) (ε:=ε) (by omega) (by omega)
    (he.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show n ≤ n+2*B by omega)) he₀))
  push_cast at h
  rw [add_sub_cancel_right] at h
  have h₁ := mul_le_of_le_one_left (show 0 ≤ ((n:ℝ)+2*B)^8 by positivity) he₁
  have h₂ : ((n:ℝ)+2*B)^8 ≤ 2*(n:ℝ)^8 := by linarith only [h,h₁]
  linarith only [h,mul_le_mul_of_nonneg_left h₂ he₀]

lemma points_abs (hr : Radius τ B) (hn : 0 < n) (he : 32*B ≤ ε*(n:ℝ))
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (y : G) :
    |Fintype.card G * points τ n y - (n:ℝ)^8| ≤ ε*n^8 := by
  have hb : 2*B ≤ n := by
    have ht := he.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) he₁)
    exact_mod_cast (show (2:ℝ)*B ≤ n by linarith)
  have ht := inset hn hb he
  have hn' := points_lower hr hb y
  have hw := outset hn he he₀ he₁
  exact abs_le.mpr ⟨by linarith only [ht,hn',show 0 ≤ ε*n^8 by positivity],
    by linarith only [hw,points_upper hr n y]⟩

lemma points_rel (hr : Radius τ B) (hn : 0 < n) (he : 32*B ≤ ε*(n:ℝ))
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (y : G) :
    |points τ n y / (n:ℝ)^8 - 1/(Fintype.card G:ℝ)| ≤ ε*(1/Fintype.card G) := by
  have hd : 0 < (Fintype.card G:ℝ) := by positivity
  rw [div_sub_div _ _ (by positivity : (n:ℝ)^8 ≠ 0) hd.ne',abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^8*Fintype.card G),
    div_le_iff₀ (by positivity),mul_one,mul_comm (points _ _ _)]
  exact (points_abs hr hn he he₀ he₁ y).trans_eq (by field_simp)

end
end Sixteen.Front.Project

end

section
-- ResidueDraw
/- Adapted from @zhengjieji, Seven, Part024 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/

open Finset CMGold NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Project
noncomputable section

open Sieve
def resIdeal (P : Ideal O) := if Prime P then P else 1

lemma resIdeal_ne (P : Ideal O) : resIdeal P ≠ 0 := by
  unfold resIdeal
  split
  · exact (show Prime P from ‹_›).ne_zero
  · exact one_ne_zero

abbrev ResField (P : Ideal O) := O ⧸ resIdeal P

scoped instance (P : Ideal O) : Fintype (ResField P) := by
  let _ : Finite (O ⧸ resIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (resIdeal_ne P)).ne'
  exact Fintype.ofFinite _

def resMap (P : Ideal O) := Ideal.Quotient.mk (resIdeal P)

lemma resField_card {P : Ideal O} (hp : Prime P) :
    Fintype.card (ResField P) = Ideal.absNorm P := by
  rw [← Nat.card_eq_fintype_card]
  unfold ResField
  rw [show resIdeal P = P from ite_eq_left hp,Ideal.absNorm_apply,Submodule.cardQuot_apply]

lemma resMap_eq {P : Ideal O} (hp : Prime P) (x y : O) :
    resMap P x = resMap P y ↔ x-y ∈ P := by
  rw [resMap,Ideal.Quotient.eq,show resIdeal P = P from ite_eq_left hp]

lemma resMap_zero {P : Ideal O} (hp : Prime P) (x : O) :
    resMap P x = 0 ↔ x ∈ P := by
  rw [resMap,Ideal.Quotient.eq_zero_iff_mem,show resIdeal P = P from ite_eq_left hp]

lemma resIdeal_coprime {I : Finset (Ideal O)} (hp : ∀ P ∈ I, Prime P) :
    Pairwise (Function.onFun IsCoprime (fun p : I => resIdeal p.val)) := by
  intro P Q hne
  change IsCoprime (resIdeal P.val) (resIdeal Q.val)
  have h₁ := hp P.val P.property
  have h₂ := hp Q.val Q.property
  let _ := (Ideal.isPrime_of_prime h₁).isMaximal h₁.ne_zero
  let _ := (Ideal.isPrime_of_prime h₂).isMaximal h₂.ne_zero
  rw [resIdeal,resIdeal,ite_eq_left h₁,ite_eq_left h₂]
  exact Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne hne)

variable {n H B : ℕ} [Fintype (Γ n)] {ε : ℝ} {I : Row}
abbrev packet (I : Row) := (P : I) → ResField P

def readout (I : Row) : O →+ packet I := cubeMap I (fun p : I => resIdeal p.val)

lemma packet_card (hp : ∀ P ∈ I, Prime P) : Fintype.card (packet I) = normD I := by
  unfold packet
  rw [Fintype.card_pi,normD,←prod_attach I]
  exact prod_congr rfl fun p _ => resField_card (hp p p.property)

lemma readout_radius (hp : ∀ P ∈ I, Prime P) (hb : geoConst K * H ≤ B)
    (h : normD I < H^8) : Radius (readout I) B := by
  intro y
  obtain ⟨x,hx,hh⟩ := small_representative (readout I)
    (cubeMap_surj _ _ (resIdeal_coprime hp)) (cubeMap_mul _ _) ((packet_card hp).trans_lt h) y
  exact ⟨x,hx,hh.trans hb⟩

def readPlaces (v : Γ n) (P : Ideal O) := resMap P (lift v)

def uniform (n : ℕ) [Fintype (Γ n)] (_ : Γ n) : ℝ := 1/(Fintype.card (Γ n):ℝ)

lemma event_mass (n : ℕ) [Fintype (Γ n)] (I : Row) (y : ∀ P, ResField P) :
    (∑ v : Γ n, uniform n v * if ∀ P ∈ I, readPlaces v P = y P then 1 else 0) =
    points (readout I) n (fun p : I => y p.val) / (n:ℝ)^8 := by
  rw [torus_sum]
  simp only [uniform,torus_card,Nat.cast_pow]
  rw [← Finset.mul_sum,one_div,inv_mul_eq_div]
  unfold points
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have he : (∀ P ∈ I, readPlaces (gridMap n x) P = y P) ↔
      readout I x = (fun p : I => y p.val) := by
    simp only [readPlaces,lift_grid hx,funext_iff]
    exact ⟨fun h p => h p p.property,fun h p hp => h ⟨p,hp⟩⟩
  by_cases h : ∀ P ∈ I, readPlaces (gridMap n x) P = y P
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

theorem uniform_CRT (n : ℕ) [Fintype (Γ n)] (hp : ∀ P ∈ I, Prime P)
    (hb : geoConst K * H ≤ B) (he : 32*B ≤ ε*(n:ℝ)) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (h : normD I < H^8) : Seven.CRTApprox univ (uniform n) ResField readPlaces I ε := by
  intro y
  rw [event_mass]
  have he' : (∏ p ∈ I, 1/(Fintype.card (ResField p):ℝ)) = 1/(Fintype.card (packet I):ℝ) := by
    rw [packet_card hp,prod_div_distrib,prod_const_one,normD,Nat.cast_prod]
    congr 1
    exact prod_congr rfl fun p hp' => by rw [resField_card (hp p hp')]
  rw [he']
  exact points_rel (readout_radius hp hb h) (torus_pos n) he he₀ he₁ _

end
end Sixteen.Front.Project

end

section
-- Regime
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve CMGold
variable {A J : Row} {n H B D N k M s q : ℕ} [Fintype (Γ n)]
  {L ε m R : ℝ} {g : Row → ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Matrix E E ℂ} {Q : Matrix V V ℂ} {u r δ t : ℝ} {d : V × E → O}

structure Regime (n : ℕ) (A J : Row) (D N k H B M : ℕ) (L ε m : ℝ) : Prop where
  large : RangeInfo A L
  small : RangeInfo J L
  apart : Disjoint A J
  top : ∀ p ∈ J, Ideal.absNorm p ≤ M
  floor : ∀ p ∈ A, 1/(Ideal.absNorm p:ℝ) ≤ m
  positive : 1 ≤ M
  age : 0 ≤ m
  error : 0 ≤ ε
  half : ε ≤ 1
  budget : ((D^2)^N)*M^k < H^8
  height : geoConst K * H ≤ B
  slack : 32*B ≤ ε*(n:ℝ)

def aim (d : V × E → O) (v : V × E) (p : Ideal O) := resMap p (-d v)

def Clear (A : Row) (d : V × E → O) : Prop :=
  ∀ p ∈ A, Function.Injective (fun v => aim d v p)

lemma Regime.approx (hr : Regime n A J D N k H B M L ε m)
    {l i : Row} (hl : l ⊆ A) (hn : normD l ≤ (D^2)^N) (hi : i ⊆ J) (hk : i.card ≤ k) :
    Seven.CRTApprox univ (uniform n) ResField readPlaces (l ∪ i) ε := by
  have hp : ∀ p ∈ l ∪ i, Prime p := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact hr.large.prime p (hl h)
    · exact hr.small.prime p (hi h)
  refine uniform_CRT n hp hr.height hr.slack hr.error hr.half ?_
  have h : normD i ≤ M^k := by
    refine le_trans (b:=∏ _ ∈ i,M) ?_ ?_
    · exact prod_le_prod' (fun p h => hr.top p (hi h))
    rw [prod_const]
    exact pow_le_pow_right₀ hr.positive hk
  rw [normD,prod_union (hr.apart.mono hl hi)]
  exact (Nat.mul_le_mul hn h).trans_lt hr.budget

lemma Regime.sample (hr : Regime n A J D N k H B M L ε m) (h : Clear A d) :
    Sample A J D N k L ε m univ (uniform n) readPlaces (aim d) := by
  refine ⟨hr.large,hr.small,hr.apart,?_,h,fun x _ => by unfold uniform; positivity,
    hr.error,hr.floor,hr.age,fun _ hl hn _ hi hk => hr.approx hl hn hi hk⟩
  intro p hp
  apply resField_card
  rcases mem_union.mp hp with h|h
  · exact hr.large.prime p h
  · exact hr.small.prime p h

theorem Regime.tail [Nonempty V] (hr : Regime n A J D (2*(s+1)) k H B M L ε m)
    (hq : 1 ≤ q) (h : Clear A d) (hg : Centered A D L g)
    (hp : Compression P u) (hh : Compression Q r)
    (hd : 0 ≤ δ) (ht : 0 < t) (hc : (Fintype.card E:ℝ)*t + u*L^67 ≤ δ^2) :
    (↑(univ.filter (crossFails P Q A J g (readPlaces (n:=n)) (aim d) δ)).card:ℝ) ≤
      (Fintype.card (Γ n):ℝ) * ((Fintype.card E:ℝ)^2 *
        momentPrice (Fintype.card V) r L s k q ε m / t^(2*(s+1))) := by
  have hl := (hr.sample h).tail hq hg hp hh hd ht.le hc
  simp only [uniform,sum_const,nsmul_eq_mul] at hl
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Γ n))) using 1
  field_simp

end
end Sixteen.Front.Project

end

section
-- LatticeSample
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve CMGold
variable {A J : Row} {n H B D N k M s q : ℕ} [Fintype (Γ n)]
  {L ε m R : ℝ} {g : Row → ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Matrix E E ℂ} {Q : Matrix V V ℂ} {u r δ t : ℝ} {d : V × E → O}
variable {α : V → O} {β : E → O} {c : O}

def divisors (A : Row) (y : O) := A.filter (fun p => y ∈ p)
def avoid (J : Row) (y : O) : ℝ := ∏ p ∈ J, (1 - if y ∈ p then (1:ℝ) else 0)
def weight (A J : Row) (g : Row → ℝ) (y : O) := avoid J y * g (divisors A y)
def tiled (A J : Row) (g : Row → ℝ) (c : O) (v : Γ n) := weight A J g (lift v+c)

def offsets (α : V → O) (β : E → O) (c : O) (i : V×E) := α i.1+β i.2+c
def onGrid (n : ℕ) (α : V → O) (v : V) := gridMap n (α v)
def Interior (α : V → O) (β : E → O) (x : Γ n) :=
  ∀ v i, lift (x+gridMap n (α v+β i)) = lift x + (α v+β i)

lemma weight_eq (ha : ∀ p ∈ A, Prime p) (hj : ∀ p ∈ J, Prime p)
    (g : Row → ℝ) (d : V×E → O) (x : Γ n) (v : V×E) :
    weight A J g (lift x + d v) = placeX J A g readPlaces (aim d) x v := by
  have he (p : Ideal O) (hp : Prime p) : readPlaces x p = aim d v p ↔ lift x + d v ∈ p := by
    rw [readPlaces,aim,resMap_eq hp,sub_neg_eq_add]
  rw [weight,placeX]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    simp only [he p (hj p hp)]
  congr 1
  exact filter_congr (fun p hp => (he p (ha p hp)).symm)

lemma sheet_eq (ha : ∀ p ∈ A, Prime p) (hj : ∀ p ∈ J, Prime p)
    (g : Row → ℝ) {x : Γ n} (hx : Interior α β x) (c : O) :
    realSheet (onGrid n α) (onGrid n β) (tiled A J g c) x =
      placeX J A g readPlaces (aim (offsets α β c)) x := by
  funext v
  rw [← weight_eq ha hj,realSheet,onGrid,onGrid,tiled,add_assoc,← map_add,hx, add_assoc,offsets]

lemma margin (α : V → O) (β : E → O) {W : ℕ}
    (h : ∀ v i, ht (α v+β i) ≤ W) :
    (↑(univ.filter (fun x : Γ n => ¬Interior α β x)).card:ℝ) ≤
      Fintype.card (Γ n) * (64*W/n) := by
  let f (x : Γ n) : ℝ := if ¬Interior α β x then 4 else 0
  have hf : ∀ x, |f x| ≤ 4 := fun x => by unfold f; split <;> norm_num
  have he : (∑ x : Γ n, f x) = (↑(univ.filter (fun x : Γ n => ¬Interior α β x)).card:ℝ) * 4 := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  let e := (Equiv.addRight (cubeBias W)).toEmbedding
  have hi : (cubeBase (n-2*W)).map e ⊆ cubeBase n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (cube_overlap (a:=0) (B:=W) (by simp [ht_zero]) hx).1
  have ho := sum_omitted _ _ (fun x => f (gridMap n x)) (fun _ => hf _) hi
  have hz : (∑ x ∈ (cubeBase (n-2*W)).map e, f (gridMap n x)) = 0 := by
    rw [sum_map]
    refine sum_eq_zero fun x hx => ite_eq_right (not_not.mpr ?_)
    intro v i
    have hm := cube_overlap (h v i) hx
    rw [show e x = x + cubeBias W from rfl,← map_add,lift_grid hm.2,lift_grid hm.1]
  rw [hz,sub_zero,card_map,cube_card,cube_card,Nat.cast_pow,Nat.cast_pow,← torus_sum,he,
    abs_of_nonneg (by positivity)] at ho
  have hn := torus_pos n
  have hc := cubeLoss_le n W hn
  rw [cubeLoss,div_le_iff₀ (by positivity)] at hc
  rw [torus_card,Nat.cast_pow]
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [ho,hc,show 0 ≤ ((n:ℝ)^8)*(64*W*(n:ℝ)⁻¹) by positivity]

end
end Sixteen.Front.Project

end

section
-- TiledBound
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve CMGold
variable {A J : Row} {n H B D N k M s q : ℕ} [Fintype (Γ n)]
  {L ε m R : ℝ} {g : Row → ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Matrix E E ℂ} {Q : Matrix V V ℂ} {u r δ t : ℝ} {d : V × E → O}
variable {α : V → O} {β : E → O} {c : O} {W : ℕ}
  {D' C Z η R₁ R₂ : ℝ} {f h : Γ n → ℂ}

def ratio (nv ne : ℕ) (r L : ℝ) (s k q : ℕ) (ε m t : ℝ) :=
  (ne:ℝ)^2 * momentPrice nv r L s k q ε m / t^(2*(s+1))

def defects (P : Matrix E E ℂ) (Q : Matrix V V ℂ) (A J : Row) (g : Row → ℝ)
    (α : V → O) (β : E → O) (c : O) (n : ℕ) [Fintype (Γ n)] (δ : ℝ) : Finset (Γ n) :=
  univ.filter (fun x => ¬Interior α β x) ∪
  univ.filter (crossFails P Q A J g readPlaces (aim (offsets α β c)) δ)

lemma off_defects (ha : ∀ p ∈ A, Prime p) (hj : ∀ p ∈ J, Prime p)
    (x : Γ n) (hx : x ∉ defects P Q A J g α β c n δ) :
    CrossBound P Q (realSheet (onGrid n α) (onGrid n β) (tiled A J g c) x) δ := by
  simp only [defects,mem_union,mem_filter,mem_univ,true_and,not_or,not_not,
    crossFails] at hx
  rw [sheet_eq ha hj g hx.1]
  exact hx.2

theorem Regime.count [Nonempty V] (hr : Regime n A J D (2*(s+1)) k H B M L ε m)
    (hq : 1 ≤ q) (hd : Clear A (offsets α β c)) (hg : Centered A D L g)
    (hp : Compression P u) (hh : Compression Q r)
    (hδ : 0 ≤ δ) (ht : 0 < t) (hc : (Fintype.card E:ℝ)*t + u*L^67 ≤ δ^2)
    (hw : ∀ v i, CMGold.ht (α v+β i) ≤ W) :
    (↑(defects P Q A J g α β c n δ).card:ℝ) ≤ Fintype.card (Γ n) *
      (64*W/n + ratio (Fintype.card V) (Fintype.card E) r L s k q ε m t) := by
  unfold defects
  rw [mul_add]
  refine le_trans ?_ (add_le_add (margin (n:=n) α β hw) (hr.tail hq hd hg hp hh hδ ht hc))
  exact_mod_cast card_union_le _ _

theorem Regime.control [Nonempty V] [Nonempty E]
    (hr : Regime n A J D (2*(s+1)) k H B M L ε m)
    (hq : 1 ≤ q) (hd : Clear A (offsets α β c)) (hg : Centered A D L g)
    (hp : Compression P u) (hh : Compression Q r)
    (hδ : 0 ≤ δ) (ht : 0 < t) (hc : (Fintype.card E:ℝ)*t + u*L^67 ≤ δ^2)
    (hw : ∀ v i, CMGold.ht (α v+β i) ≤ W)
    (hX : ∀ x : Γ n, |tiled A J g c x| ≤ R) (hf : Bounded f Z) (hh' : Bounded h Z)
    (hC : 0 ≤ C) (hD : 0 < D') (hR : R^2 ≤ C*D')
    (hf' : Captured P (onGrid n β) f η R₁) (h₁ : Captured Q (onGrid n α) h η R₂) :
    ‖form (tiled A J g c) f h‖ ≤
      (δ/2+D'+C*η)*(sqVol f+sqVol h)+C*(R₁+R₂) +
      Fintype.card (Γ n) * (64*W/n +
        ratio (Fintype.card V) (Fintype.card E) r L s k q ε m t) * (Z*(R*Z)) := by
  have hz : 0 ≤ Z := (norm_nonneg _).trans (hf 0)
  have hx : 0 ≤ R := (abs_nonneg _).trans (hX 0)
  refine (global_cost hp hX hf hh' hδ hC hD hR hf' h₁
    (off_defects hr.large.prime hr.small.prime)).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (hr.count hq hd hg hp hh hδ ht hc hw)
    (by positivity)) _

end
end Sixteen.Front.Project

end

section
-- Removed
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sieve
noncomputable section

variable {A B d e : Row} {D E F : ℕ} {L M : ℝ} {a c : Row → ℝ}

lemma RangeInfo.subset (h : RangeInfo A L) (hb : B ⊆ A) : RangeInfo B L :=
  ⟨fun p hp => h.prime p (hb hp),fun p hp => h.size p (hb hp),h.scale⟩

lemma Band.subset (h : Band A D M a) (hb : B ⊆ A) : Band B D M a :=
  ⟨fun d hd => h.bound d (powerset_mono.mpr hb hd),
   fun d hd => h.level d (powerset_mono.mpr hb hd)⟩

lemma variance_mono (h : RangeInfo A L) (hb : B ⊆ A) (c : Row → ℝ) :
    variance B (blend B c ram) ≤ variance A (blend A c ram) := by
  rw [variance_eq (h.subset hb).prime,variance_eq h.prime]
  refine sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hb) fun d hd _ => ?_
  exact mul_nonneg (sq_nonneg _) (prod_nonneg fun P hP =>
    (selCost_pos (h.prime _ (mem_powerset.mp hd hP))).le)

lemma Centered.subset (h : RangeInfo A L) (hc : Band A F (L^32) c)
    (hg : Centered A F L (blend A c ram)) (hb : B ⊆ A) :
    Centered B F L (blend B c ram) := by
  refine ⟨hg.level,?_,(variance_mono h hb _).trans hg.price,?_⟩
  · rw [main_term,← main_term A c]
    exact hg.mean
  rw [to_hits]
  have he := to_band (hc.subset hb) (h.subset hb)
  rw [← pow_add] at he
  exact hit_iff.mpr ⟨_,he,rfl⟩

lemma hit_sum (A B : Row) (a : Row → ℝ) :
    blend A a hit B = ∑ d ∈ (A ∩ B).powerset, a d := by
  have he : (A ∩ B).powerset = A.powerset.filter (fun d => d ⊆ B) := by
    ext d
    simp
  rw [he,sum_filter,blend]
  refine sum_congr rfl fun d _ => ?_
  rw [hit_eq,hitAll]
  by_cases h : d ⊆ B
  · rw [ite_eq_left (fun _ hp => h hp),ite_eq_left h,mul_one]
  rw [ite_eq_right (fun hm => h (fun {_} hp => hm _ hp)),ite_eq_right h,mul_zero]

lemma Centered.bound {g : Row → ℝ} (hg : Centered A F L g) (B : Row) :
    |g B| ≤ L^64 * 17^B.card := by
  obtain ⟨a,ha,rfl⟩ := hit_iff.mp hg.poly
  rw [hit_sum]
  have h : ∑ d ∈ B.powerset, (16:ℝ)^d.card = 17^B.card := by
    simpa [show (16:ℝ)+1=17 by norm_num] using (prod_add_one (f:=fun _ => (16:ℝ)) B).symm
  rw [← h,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (show A ∩ B ⊆ B from inter_subset_right))
    (fun _ _ _ => by positivity))
  exact sum_le_sum fun d hd => ha.bound d (powerset_mono.mpr inter_subset_left hd)

end
end Sixteen.Front.Sieve

end

section
-- OmitPrime
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sieve
noncomputable section

variable {A B d e : Row} {D E F : ℕ} {L M : ℝ} {a c : Row → ℝ}
variable {f : Ideal O → ℝ}

lemma union_product (hf : ∀ P, 0 ≤ f P) (A : Row) :
    (∏ P ∈ A, (f P+1)) - 1 ≤ (∏ P ∈ A, (f P+1)) * ∑ P ∈ A, f P := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have ht : 0 ≤ ∏ P ∈ A, (f P+1) := prod_nonneg fun _ _ => add_nonneg (hf _) zero_le_one
    have hs : 0 ≤ ∑ P ∈ A, f P := sum_nonneg fun _ _ => hf _
    rw [prod_insert hp,sum_insert hp]
    linarith only [ih,mul_nonneg (sq_nonneg (f p)) ht,
      mul_nonneg (hf p) (mul_nonneg ht hs)]

lemma union_cost (hf : ∀ P, 0 ≤ f P) (hb : B ⊆ A) :
    (∑ d ∈ A.powerset \ B.powerset, ∏ P ∈ d, f P) ≤
    (∏ P ∈ A, (f P+1)) * ∑ P ∈ A \ B, f P := by
  have ht : 0 ≤ ∏ P ∈ B, (f P+1) := prod_nonneg fun _ _ => add_nonneg (hf _) zero_le_one
  rw [sum_sdiff_eq_sub (powerset_mono.mpr hb),← prod_add_one,← prod_add_one,
    ← prod_sdiff hb]
  linarith only [mul_le_mul_of_nonneg_right (union_product hf (A \ B)) ht]

lemma product_budget (h : RangeInfo A L) (r : ℕ) :
    (∏ P ∈ A, (r*prob P+1)) ≤ L^(2*r) := by
  have hl := (show 0 < (2:ℝ) by norm_num).trans_le h.two
  have he : (∑ P ∈ A, r*prob P) ≤ ((2*r:ℕ):ℝ)*log L := by
    rw [← mul_sum]
    push_cast
    exact (mul_le_mul_of_nonneg_left h.reciprocal (Nat.cast_nonneg r)).trans_eq (by ring)
  refine le_trans (b:=exp (∑ P ∈ A, r*prob P)) ?_ ?_
  · rw [exp_sum]
    exact prod_le_prod₀ (fun i _ => add_nonneg
      (mul_nonneg (Nat.cast_nonneg r) (prob_nn i)) zero_le_one) fun i _ => add_one_le_exp _
  exact (exp_le_exp.mpr he).trans_eq (by rw [exp_nat_mul,exp_log hl])

def factorAbs (B : Row) (P : Ideal O) := 16 * |point P B - prob P|

lemma factor_nn (B : Row) (P : Ideal O) : 0 ≤ factorAbs B P := by
  unfold factorAbs
  positivity

lemma factor_total (h : RangeInfo A L) (B : Row) :
    (∏ P ∈ A, (factorAbs B P+1)) ≤ L^32 * 17^B.card := by
  have h₁ := product_budget h 16
  norm_num at h₁
  refine le_trans (b:=∏ P ∈ A, (16*prob P+1)*(if P ∈ B then 17 else 1)) ?_ ?_
  · refine prod_le_prod₀ (fun i _ => add_nonneg (factor_nn B i) zero_le_one) fun i _ => ?_
    unfold factorAbs point
    have hn := prob_nn i
    by_cases hi : i ∈ B
    · simp only [hi,ite_true]
      linarith only [hn,abs_sub (1:ℝ) (prob i),abs_of_nonneg hn,abs_one (α:=ℝ)]
    simp [hi,abs_of_nonneg hn]
  rw [prod_mul_distrib,prod_ite_mem,prod_const]
  exact mul_le_mul h₁ (pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right))
    (by positivity) (by positivity)

end
end Sixteen.Front.Sieve

end

section
-- DropBound
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sieve
noncomputable section

variable {A B d e : Row} {D E F : ℕ} {L M : ℝ} {a c : Row → ℝ}

lemma Band.drop (h : RangeInfo A L) (hc : Band A F (L^32) c) (hb : B ⊆ A) (e : Row) :
    |blend A c ram e - blend B c ram e| ≤
      (L^64 * 17^e.card) * ∑ P ∈ A \ B, factorAbs e P := by
  simp only [blend,← sum_sdiff_eq_sub (powerset_mono.mpr hb)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn := sum_nonneg (s:=A \ B) (fun i _ => factor_nn e i)
  have h₁ : (∑ d ∈ A.powerset \ B.powerset, |c d * ram d e|) ≤
      L^32 * ∑ d ∈ A.powerset \ B.powerset, ∏ i ∈ d, factorAbs e i := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun d hd => ?_
    simp only [factorAbs,prod_mul_distrib,prod_const,ram,abs_mul,abs_prod,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc.bound d (mem_sdiff.mp hd).1)
      (prod_nonneg fun _ _ => abs_nonneg _)
  refine h₁.trans ?_
  refine (mul_le_mul_of_nonneg_left ((union_cost (factor_nn e) hb).trans
    (mul_le_mul_of_nonneg_right (factor_total h e) hn)) (by positivity : 0 ≤ L^32)).trans_eq ?_
  ring

open Project (divisors)

lemma blend_reduce (hb : B ⊆ A) (c : Row → ℝ) (y : O) :
    blend B c ram (divisors B y) = blend B c ram (divisors A y) := by
  refine sum_congr rfl fun d hd => congrArg (c d * ·) ?_
  refine prod_congr rfl fun i hi => ?_
  have hp := mem_powerset.mp hd hi
  simp [point,divisors,hp,hb hp]

lemma avoid_abs (J : Row) (y : O) : |Project.avoid J y| ≤ 1 := by
  rw [Project.avoid,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => by split <;> norm_num

lemma Centered.weight {g : Row → ℝ} (hg : Centered A F L g)
    (J : Row) (y : O) : |Project.weight A J g y| ≤ L^64 * 17^(divisors A y).card := by
  rw [Project.weight,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (avoid_abs _ _)).trans (hg.bound _)

lemma Band.drop_weight (h : RangeInfo A L) (hc : Band A F (L^32) c)
    (hb : B ⊆ A) (J : Row) (y : O) :
    |Project.weight A J (blend A c ram) y - Project.weight B J (blend B c ram) y| ≤
      (L^64 * 17^(divisors A y).card) * ∑ P ∈ A \ B, factorAbs (divisors A y) P := by
  rw [Project.weight,Project.weight,blend_reduce hb c y,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (avoid_abs _ _)).trans (hc.drop h hb _)

lemma factor_bound (P : Ideal O) (B : Row) :
    factorAbs B P ≤ 16*(point P B + prob P) := by
  unfold factorAbs
  have hp : 0 ≤ point P B := by unfold point; split <;> norm_num
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq
    (by rw [abs_of_nonneg hp,abs_of_nonneg (prob_nn _)])) (by norm_num)

end
end Sixteen.Front.Sieve

end

section
-- RareHits
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve CMGold
variable {A J : Row} {n H B D N k M s q : ℕ} [Fintype (Γ n)]
  {L ε m R : ℝ} {g : Row → ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Matrix E E ℂ} {Q : Matrix V V ℂ} {u r δ t : ℝ} {d : V × E → O}
variable {A' : Row} {a : Row → ℝ} {c : O} {j : ℕ}

def Rare (A : Row) (n : ℕ) [Fintype (Γ n)] (c : O) : Prop :=
  ∀ P ∈ A, (∑ v : Γ n, point P (divisors A (lift v+c))) ≤
    Fintype.card (Γ n) * (2*prob P)

theorem Regime.rare (hr : Regime n A J D N k H B M L ε m)
    (h : ∀ P ∈ A, Ideal.absNorm P < H^8) (c : O) : Rare A n c := by
  intro p hp
  let y (p : Ideal O) := resMap p (-c)
  have hh := uniform_CRT n (I:={p}) (by simpa using hr.large.prime p hp)
    hr.height hr.slack hr.error hr.half (by simpa [normD] using h p hp) y
  have he (v : Γ n) :
      (if ∀ P ∈ ({p} : Row), readPlaces v P = y P then (1:ℝ) else 0) =
        point p (divisors A (lift v+c)) := by
    simp [point,divisors,hp,y,readPlaces,-map_neg,resMap_eq (hr.large.prime _ hp)]
  simp only [he,prod_singleton,resField_card (hr.large.prime p hp),uniform,← Finset.mul_sum] at hh
  have hn : 0 < (Fintype.card (Γ n):ℝ) := by positivity
  rw [mul_comm (Fintype.card (Γ n):ℝ),← div_le_iff₀ hn,← inv_mul_eq_div,← one_div]
  unfold prob
  linarith only [(abs_le.mp hh).2,mul_le_of_le_one_left
    (show 0 ≤ 1 / (Ideal.absNorm p:ℝ) by positivity) hr.half]

lemma Rare.per_prime (h : Rare A n c) {p : Ideal O} (hp : p ∈ A) :
    (∑ v : Γ n, factorAbs (divisors A (lift v+c)) p) ≤
      Fintype.card (Γ n) * (48*prob p) := by
  refine (sum_le_sum fun _ _ => factor_bound _ _).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [h p hp]

lemma Rare.total (h : Rare A n c) (hm : ∀ p ∈ A, prob p ≤ m) (A' : Row) :
    (∑ v : Γ n, ∑ p ∈ A \ A', factorAbs (divisors A (lift v+c)) p) ≤
      Fintype.card (Γ n) * (48 * (A \ A').card * m) := by
  rw [sum_comm]
  have he : (Fintype.card (Γ n):ℝ) * (48 * (A \ A').card * m) =
      ∑ _ ∈ A \ A', (Fintype.card (Γ n):ℝ) * (48*m) := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [he]
  exact sum_le_sum fun p hp => (h.per_prime (mem_sdiff.mp hp).1).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hm p (mem_sdiff.mp hp).1) (by norm_num)) (by positivity))

end
end Sixteen.Front.Project

end

section
-- DropCost
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve CMGold
variable {A J : Row} {n H B D N k M s q : ℕ} [Fintype (Γ n)]
  {L ε m R : ℝ} {g : Row → ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Matrix E E ℂ} {Q : Matrix V V ℂ} {u r δ t : ℝ} {d : V × E → O}
variable {A' : Row} {a : Row → ℝ} {c : O} {j : ℕ}
variable {f h : Γ n → ℂ} {Z : ℝ}

def Few (A : Row) (n : ℕ) [Fintype (Γ n)] (c : O) (j : ℕ) : Prop :=
  ∀ x : Γ n, (divisors A (lift x+c)).card ≤ j

lemma Few.subset (h : Few A n c j) (h' : A' ⊆ A) : Few A' n c j :=
  fun x => le_trans (card_le_card (filter_subset_filter _ h')) (h x)

lemma Few.bound (hj : Few A n c j) (hg : Centered A D L g) (J : Row) (x : Γ n) :
    |tiled A J g c x| ≤ L^64 * 17^j :=
  (hg.weight J _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (hj x)) (by positivity))

lemma Rare.omit (ha : RangeInfo A L) (hr : Rare A n c) (hj : Few A n c j)
    (hm : ∀ p ∈ A, prob p ≤ m) (hc : Band A D (L^32) a) (hb : A' ⊆ A) (J : Row) :
    (∑ x : Γ n, |tiled A J (blend A a ram) c x - tiled A' J (blend A' a ram) c x|) ≤
      (L^64 * 17^j) * (Fintype.card (Γ n) * (48 * (A \ A').card * m)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.total hm A') (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => (hc.drop_weight ha hb J (lift x+c)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (hj x)) (by positivity))
    (sum_nonneg fun _ _ => factor_nn _ _)

lemma form_diff {X Y : Γ n → ℝ} (hf : Bounded f Z) (hh : Bounded h Z) :
    ‖form X f h - form Y f h‖ ≤ Z^2 * ∑ x, |X x - Y x| := by
  rw [form,form,← sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,← sub_mul,← Complex.ofReal_sub,norm_mul,norm_star,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_comm |X i - Y i|,← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hf _) (hh _) (norm_nonneg _) ((norm_nonneg _).trans (hf i))) (abs_nonneg _)

theorem Rare.form_bound (ha : RangeInfo A L) (hr : Rare A n c) (hj : Few A n c j)
    (hm : ∀ p ∈ A, prob p ≤ m) (hc : Band A D (L^32) a)
    (hb : A' ⊆ A) (J : Row) (hf : Bounded f Z) (hh : Bounded h Z) :
    ‖form (tiled A J (blend A a ram) c) f h‖ ≤
      ‖form (tiled A' J (blend A' a ram) c) f h‖ +
      Z^2 * ((L^64 * 17^j) * (Fintype.card (Γ n) * (48 * (A \ A').card * m))) := by
  rw [← sub_le_iff_le_add']
  exact (norm_sub_norm_le _ _).trans ((form_diff hf hh).trans
    (mul_le_mul_of_nonneg_left (hr.omit ha hj hm hc hb J) (sq_nonneg _)))

end
end Sixteen.Front.Project

end
