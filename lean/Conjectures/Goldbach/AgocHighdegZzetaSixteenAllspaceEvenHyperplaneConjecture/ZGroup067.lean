import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup044
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup046
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup066

-- SPDX-License-Identifier: Apache-2.0

section
-- DriftFourth
/- Adapted from @zhengjieji, Seven, Part028 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/

open Seven
open Finset NumberField CMGold Filter
open scoped Classical BigOperators ComplexConjugate Matrix.Norms.L2Operator
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Mobile
noncomputable section
open Sixteen.ConeSelection Sixteen.WedgeGrid

def home (_ : O) : O := 0

class Reach where
  width : ℝ → ℕ

def cover [Reach] (t : ℝ) : ℕ := Reach.width t

structure Scope [Reach] {m : ℕ} {z : O} {ε δ c C t : ℝ}
    (q : FiberShell m z ε δ c C t) where
  n : ℕ
  finite : Finite (Γ n)
  level : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D)
  pos : 0 < cover t
  grid : gridSide δ (scaleT t)+4*cover t < n
  size : (n:ℝ) ≤ 1001/1000 * gridSide δ (scaleT t)
  vol : (gridSide δ (scaleT t):ℝ) + 2*(cover t+(draws:ℝ)*smooth t) ≤ 11/10*n

open Sixteen.Fourth hiding targets targets_eq actual_classes unit_dom shiftedSum shift_dom normalized
variable {a : ℕ} {R R₀ ε : ℝ}

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

open Sixteen.ConeSelection

variable {Y T m h d l r n B H : ℕ} {z : O} {δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m (home z) ε δ c C T h S)

lemma frozen (b e : Fin 4) (i : ℤ × ℤ) :
    displacement z (positions root16) b e (unitScale m i : O) ∈ q.lattice := by
  have : Subsingleton (HalfRing q.D) := by
    rw [q.dempty]
    exact ⟨fun f g => funext fun i => False.elim (Finset.notMem_empty _ i.1.property)⟩
  unfold Sixteen.ConeSelection.lattice
  rw [coneLattice_mem,displacement]
  refine ⟨?_, Subsingleton.elim ..⟩
  rw [map_mul, map_sub, ((coneE_mem _ _).mp (unitScale_frozen m i)).2, map_one, sub_self, mul_zero]

def targets (j b e : Fin 4) (i : ℤ × ℤ) (P : Ideal O) : SelField P :=
  -selRes P (shifts m z b e i + shiftedPosition (home z) q.b₀ j)

lemma targets_eq {P : Ideal O} (hp : Prime P) (hz : z ∉ P)
    {j b e : Fin 4} (he : b ≠ e) {i i' : ℤ × ℤ}
    (heq : targets q j b e i P = targets q j b e i' P) :
    unitCongruence m i' i P := by
  rw [targets,targets,neg_inj,selRes_eq hp] at heq
  have heq' : z * ((positions root16 e - positions root16 b) *
      ((unitScale m i:O) - (unitScale m i':O))) ∈ P := by
    convert heq using 1
    unfold shifts displacement
    ring
  have hh := ((Ideal.isPrime_of_prime hp).mem_or_mem heq').resolve_left hz
  exact difference_mem hp he hh
lemma actual_classes (q : ConeSelection (freezeStep Y) (home z) ε δ c C T h S)
    (hb : Budget a R₀) (hR : 1 ≤ R) (hY : Real.exp R₀ ≤ Y)
    (hz : z ≠ 0) (hZ : nrm z ≤ Y) (hd : 0 < d) (hl : 0 < l)
    (hh : geoConst K * H ≤ B)
    (hq : Real.exp (4*a*R) * splitB q.D * q.lattice.index < (H:ℝ)^8)
    (h₁ : (32*B / (l:ℝ))^r * (H:ℝ)^8 ≤ 1/R^a)
    (hw : rowBound (freezeStep Y) T) (j b e : Fin 4) (he : b ≠ e) :
    (∑ u ∈ q.selSamples d l r,q.selPay d u * (∑ i ∈ unitSquare (freezeStep Y) T,
      unitAvoids (classes q R) selBase (targets q j b e) u i)^4) ≤
      2 * momentCost (classes q R) (unitSquare (freezeStep Y) T) (Real.exp 1)^4 := by
  refine fourth_moment (bad := unitCongruence (freezeStep Y)) (Real.exp_pos _).le
    hb hR (classes_band q hY) (fun _ hP => selField_card (class_mem q hP).1)
    (fun u _ => q.selPay_nonneg _ u) le_rfl (classes_crt q hd hl hh hq h₁) ?_ ?_
  · intro P hP i _ i' _
    have hp := class_mem q hP
    exact targets_eq q hp.1 (fun h => hp.2.2 (frozenFactor_of_mem hz hZ hp.1 h)) he
  · exact fun i hi => hw i hi _ (fun _ hP => ⟨(class_mem q hP).1,(class_mem q hP).2.2⟩)

lemma unit_dom (hn : h+2*d<n) (hc : 0 ≤ c) (hr : Real.exp R < (c*(8*T))^8)
    (j b e : Fin 4) (i : ℤ × ℤ) (hv : ht (shifts m z b e i) ≤ d)
    (u : O × CubeDraw l r) (hu : selPoint u ∈ slideCell h d q.n) :
    q.F n j (selCenter n u + gridMap n (shifts m z b e i)) ≤
      unitAvoids (classes q R) selBase (targets q j b e) u i := by
  have hi : Set.InjOn (gridMap n) (↑q.cell : Set O) := by
    apply (slideCell_inj q.n hn).mono
    intro x hx
    rw [SetLike.mem_coe] at hx
    exact slideCell_mem.mpr fun k => by have := coneCell_mem.mp hx k; omega
  rcases q.F_indicator hi j (selCenter n u + gridMap n (shifts m z b e i)) with hf|hf
  · rw [hf]
    rcases unitAvoids_binary (classes q R) selBase (targets q j b e) u i with h|h <;> simp [h]
  rw [hf]
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero (hf.trans_ne one_ne_zero)
  change (if gridMap n t = _ then q.P j t else 0) ≠ 0 at he
  split at he
  · rename_i heq
    have hh : t ∈ q.hits j := mem_filter.mpr ⟨ht,he⟩
    have ht' : t ∈ slideCell h 0 q.n := by simpa [slideCell_mem,coneCell_mem,cell] using ht
    have hv' : t - shifts m z b e i ∈ slideCell h d q.n := by simpa using slideCell_sub ht' hv
    have htu : t - shifts m z b e i = selPoint u :=
      slideCell_inj q.n hn hv' hu (by rw [map_sub,heq,add_sub_cancel_right]; rfl)
    refine le_of_eq (prod_eq_one fun P hP => ?_).symm
    have hp := class_mem q hP
    have hne : selBase u P ≠ targets q j b e i P := by
      intro h₁
      rw [selBase,targets,← add_eq_zero_iff_eq_neg,← map_add,selRes_zero hp.1,
        ← htu,← add_assoc,sub_add_cancel] at h₁
      exact q.selPrime_avoids hc hp.1 (hp.2.1.trans_lt hr) j hh h₁
    simp [hne]
  · contradiction

def shiftedSum (n : ℕ) (j b e : Fin 4) (x : Γ n) :=
  ∑ i ∈ unitSquare m T, q.F n j (x + gridMap n (shifts m z b e i))

lemma shift_dom [Fintype (Γ n)] (hn : h+2*d<n) (hc : 0 ≤ c) (hr : Real.exp R < (c*(8*T))^8)
    (hd : 0 < d) (hl : 0 < l) (j b e : Fin 4)
    (hv : ∀ i ∈ unitSquare m T, ht (shifts m z b e i) ≤ d) :
    (∑ x, shiftedSum q n j b e x ^ 4) ≤
      q.selPrice d l r * ∑ u ∈ q.selSamples d l r,q.selPay d u *
        (∑ i ∈ unitSquare m T,unitAvoids (classes q R) selBase (targets q j b e) u i)^4 := by
  let f := shiftedSum q n j b e
  let g (u : O × CubeDraw l r) := if selPoint u ∈ slideCell h d q.n then
    f (selCenter n u) else 0
  have h₁ (u) (_ : u ∈ q.selSamples d l r) (hu : u.1 + cubeSum u.2 ∈ slideCell h d q.n)
      (_ : u.1 + cubeSum u.2 ∈ q.lattice) : f (selCenter n u) = g u := (ite_eq_left hu).symm
  have h₂ (x : Γ n) (_ : x ∈ univ) (hx : x ∉ q.selCenters d n) : shiftedSum q n j b e x ^ 4 = 0 := by
    have he : shiftedSum q n j b e x = 0 := by
      refine sum_eq_zero fun i hi => q.sel_outside j x hx (hv i hi) ?_
      exact frozen q b e i
    rw [he,zero_pow (by decide : 4 ≠ 0)]
  rw [← sum_subset (subset_univ (q.selCenters d n)) h₂]
  refine (q.sel_dom f g h₁ hn hl hd (fun x => x^4) (fun x => by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (q.selPrice_pos hd).le
  intro u _
  apply mul_le_mul_of_nonneg_left _ (q.selPay_nonneg _ _)
  dsimp only [g]
  split
  · rename_i hu
    have hi : Set.InjOn (gridMap n) (↑q.cell : Set O) := by
      apply (slideCell_inj q.n hn).mono
      intro x hx
      exact slideCell_mem.mpr fun k => by have := coneCell_mem.mp hx k; omega
    refine pow_le_pow_left₀ (sum_nonneg fun i _ => ?_) (sum_le_sum fun i hi =>
      unit_dom q hn hc hr j b e i (hv i hi) u hu) 4
    rcases q.F_indicator hi j (selCenter n u + gridMap n (shifts m z b e i)) with h|h <;> simp [h]
  · rw [zero_pow (by decide : 4 ≠ 0)]
    positivity

lemma normalized (q : ConeSelection (freezeStep Y) (home z) ε δ c C T h S)
    [Fintype (Γ n)] (hb : Budget a R₀) (hR : 1 ≤ R) (hY : Real.exp R₀ ≤ Y)
    (hz : z ≠ 0) (hZ : nrm z ≤ Y) (hd : 0 < d) (hl : 0 < l)
    (hh : geoConst K * H ≤ B)
    (hq : Real.exp (4*a*R) * splitB q.D * q.lattice.index < (H:ℝ)^8)
    (h₁ : (32*B / (l:ℝ))^r * (H:ℝ)^8 ≤ 1/R^a)
    (hw : rowBound (freezeStep Y) T) (j b e : Fin 4) (he : b ≠ e)
    (hn : h+2*d<n) (hc : 0 ≤ c) (hr : Real.exp R < (c*(8*T))^8)
    (hv : ∀ i ∈ unitSquare (freezeStep Y) T, ht (shifts (freezeStep Y) z b e i) ≤ d)
    (hT : 0 < T) (hε : 0 < ε) (hε' : ε ≤ 1/1000)
    (hj : principalGrid n ≤ spanI (coneLevel (frozenLevel (freezeStep Y)) q.D))
    (hn' : (n:ℝ) ≤ 1001/1000 * h)
    (hsize : (h:ℝ) + 2*(d+(r:ℝ)*l) ≤ 11/10 * n)
    (hU : 1 ≤ (unitSquare (freezeStep Y) T).card * q.density)
    {D : ℝ} (hD : primeDensity (classes q R) ≤ D*q.density) :
    (∑ x, (𝔼 i ∈ unitSquare (freezeStep Y) T,
      q.F n j (x + gridMap n (shifts (freezeStep Y) z b e i)))^4) ≤
      (2 * (4+D*(1+4*Real.exp 1))^4) * totalMass (q.F n) * q.density^3 := by
  let M := momentCost (classes q R) (unitSquare (freezeStep Y) T) (Real.exp 1)
  let u := ((unitSquare (freezeStep Y) T).card:ℝ)
  let W := q.selPrice d l r
  let D' := 4 + D*(1+4*Real.exp 1)
  have hu : 0 < u := by unfold u; rw [unitSquare_card]; positivity
  have hW : 0 < W := q.selPrice_pos hd
  have hm : 0 < M := by
    have hp := primeDensity_pos (fun P hP => (class_mem q (R := R) (P:=P) hP).1)
    unfold M momentCost
    positivity
  have hρ := q.density_pos hT
  have h₃ := mul_le_mul_of_nonneg_right (q.selPrice_card hj hsize) hρ.le
  have h₄ := q.F_mass_lower hT hε hε' hj hn'
  have h₅ : W * q.density ≤ totalMass (q.F n) := by
    unfold W
    linarith only [h₃,h₄,mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (q.Δ n)))]
  have h₆ : M/u ≤ D'*q.density := cost_normalized q hU hD
  have h₇ : (∑ x,shiftedSum q n j b e x ^ 4) ≤ W*(2*M^4) :=
    (shift_dom q hn hc hr hd hl j b e hv).trans (mul_le_mul_of_nonneg_left
      (actual_classes q hb hR hY hz hZ hd hl hh hq h₁ hw j b e he) hW.le)
  simp only [expect_eq_sum_div_card,div_pow,← sum_div]
  calc
    _ ≤ W*(2*M^4)/u^4 := div_le_div_of_nonneg_right h₇ (by positivity)
    _ = W*2*(M/u)^4 := by ring
    _ ≤ W*2*(D'*q.density)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₆ 4) (by positivity)
    _ = (2*D'^4)*(W*q.density)*q.density^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₅ (by positivity)) (by positivity)


end
end Sixteen.Mobile

end

section
-- DriftSingle
/- Adapted from @zhengjieji, Seven, Part028 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/

open Seven
open Finset NumberField CMGold Filter
open scoped Classical BigOperators ComplexConjugate Matrix.Norms.L2Operator
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Mobile
noncomputable section
open Sixteen.ConeSelection Sixteen.WedgeGrid

open Sixteen.Screen Sixteen.Window
open scoped ComplexOrder
open Matrix
variable [Reach]
noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

variable {m T h n d l r u : ℕ} {z : O} {ε δ c C t : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    {W A J : Finset (Ideal O)} {V : Type*} (a : V → O) (j : Fin 4)
lemma screen_price (q : FiberShell m z ε δ c C t) (g : Scope q) (he : 0 < ε) (he' : ε ≤ 1/1000) (hT : 0 < scaleT t)
    (n : ℕ) [Fintype (Γ n)] (hsize : (gridSide δ (scaleT t):ℝ) + 2*(d+(u:ℝ)*l) ≤ 11/10 * g.n) :
    q.selPrice d l u ≤ totalMass (q.F n) / q.density := by
  let _ : Finite (Γ g.n) := g.finite
  let _ : Fintype (Γ g.n) := Fintype.ofFinite _
  have hρ := q.density_pos hT
  have h₁ := mul_le_mul_of_nonneg_right (q.selPrice_card g.level hsize) hρ.le
  have h₂ := q.F_mass_lower hT he he' g.level g.size
  rw [le_div_iff₀ hρ,q.F_mass,← q.F_mass (n := g.n)]
  linarith only [h₁,h₂,mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (q.Δ g.n)))]

set_option maxRecDepth 4096 in
lemma screen_crt (q : ConeSelection m z ε δ c C (scaleT t) h S)
    (hi : 0 < cover t) (ht : 100000 ≤ t^100) (ht' : 1 ≤ t)
    (hK : geoConst K ≤ Real.exp (0.0001*t^100))
    (hs : shellBudget (scaleT t) ≤ Real.exp (0.001 * slideBudget t))
    (hr : (r:ℝ)^600 ≤ t)
    (hp : ∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp t ∧ P ∉ q.selFixed)
    (e : Finset (Ideal O)) (he : e ⊆ J) (hc : e.card ≤ r^600) :
    CRTApprox (q.selSamples (cover t) (smooth t) draws) (q.selPay (cover t)) SelField selBase e
      (Real.exp (-((r:ℝ)^600))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := smooth_crt t ht hK
  refine q.selCRT (fun _ hP => (hp _ (he hP)).1)
    (disjoint_left.mpr fun _ hP => (hp _ (he hP)).2.2) hi h₂ h₃ ?_
      (h₄.trans (Real.exp_le_exp.mpr (neg_le_neg (hr.trans (le_self_pow₀ ht' (by decide))))))
  have hu : (e.card:ℝ) ≤ t := le_trans (by exact_mod_cast hc : (e.card:ℝ) ≤ (r:ℝ)^600) hr
  have h₅ : (∏ P ∈ e, (Ideal.absNorm P:ℝ)) ≤ Real.exp (t^100) := by
    refine (prod_le_prod₀ (fun _ _ => by positivity)
      (fun P hP => (hp _ (he hP)).2.1)).trans ?_
    rw [prod_const,← Real.exp_nat_mul,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ ht' (by decide))
  have hf : Real.exp (0.9979*t^100) ≤ (baseBox t:ℝ) := slide_floor (by linarith) (by linarith)
  have h₆ : (∏ P ∈ e, (Ideal.absNorm P:ℝ)) * splitB q.D * q.lattice.index <
      (baseBox t:ℝ)^8 := by
    rw [mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul h₅ ((fixed_level q).trans hs) (by positivity)
      (Real.exp_pos _).le) (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hf 8))
    rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_lt_exp,slideBudget]
    push_cast
    linarith only [ht]
  exact_mod_cast h₆

/-- A test vector with a sampled local synthesis and a spatial approximation. -/
def ScreenTest (n : ℕ) [Fintype (Γ n)] (t : ℝ) (r : ℕ) (j : Fin 4) (A : Finset (Ideal O))
    (H : ℝ) (g : Γ n → ℂ) : Prop :=
  let M := totalMass (q.F n)
  let p := q.density
  ∃ (V : Type) (_g : AddCommGroup V) (_f : Fintype V) (_d : DecidableEq V)
    (a : V → O) (B : Matrix V V ℂ) (g' : Γ n → ℂ),
    ‖B‖ ≤ 1 ∧
    (∀ P ∈ A, ∀ c, ‖weight (hit (q.stencil a j) P c)*B‖^2 ≤ 1/(r:ℝ)^8000) ∧
    Real.log (Fintype.card V : ℝ) ≤ (r:ℝ)^40 ∧
    (∀ v,ht (a v) ≤ cover t) ∧
    (∀ x ∉ q.selCenters (cover t) n, ∀ v,g' (x + gridMap n (a v)) = 0) ∧
    (∑ x,‖g x‖^2) ≤ H*M*p ∧
    (∑ x,‖g x-g' x‖^2) ≤ H*M*p/(r:ℝ)^20 ∧
    (∑ x,‖g' x‖^4) ≤ Real.exp ((r:ℝ)^400)*H^2*M*p^3 ∧
    leakage (gridMap n ∘ a) B g ≤ 2/(r:ℝ)^20 * ∑ x,‖g x‖^2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem screen_single (m : ℕ) (z : O) (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ)
    (c C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (b : Scope q)
      {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ {r : ℕ}, 100 ≤ r → (r:ℝ)^2400 ≤ t →
        ∀ {W A : Finset (Ideal O)}, Disjoint W A →
        (∀ P ∈ W ∪ A, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp t ∧ P ∉ q.selFixed) →
        (∑ P ∈ W ∪ A, 1/(Ideal.absNorm P:ℝ)) ≤ (r:ℝ)^8 →
        ∀ (j : Fin 4) {H : ℝ}, 0 < H → ∀ (g : Γ n → ℂ), ScreenTest q n t r j A H g →
        |(∑ x, q.selMask n (cover t) (W ∪ A) j x * ‖g x‖^2) -
          primeDensity A * (∑ x, q.selMask n (cover t) W j x * ‖g x‖^2)| ≤
          20*H*totalMass (q.F n)*q.density/(r:ℝ)^10 := by
  filter_upwards [scaleT_log,slide_price_budget,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t hT hs ht' ht hK q b n inst hn r hr hrt W A hd hp hA j H hH g hg
  obtain ⟨V,hVg,hVf,hVd,a,B,g',hB,hc,hV,ha,hS,hg,he₂,hf,hl⟩ := hg
  have hrr : 100 ≤ r^4 := hr.trans (le_self_pow₀ (by omega) (by decide))
  have ht₁ : ((r^4:ℕ):ℝ)^600 ≤ t := by rw [Nat.cast_pow,← pow_mul]; exact hrt
  have hn' := b.grid.trans_le hn
  obtain ⟨_,hsm,_⟩ := smooth_crt t ht hK
  have hu := q.screen_bad a j hn' (fun _ hP => (hp _ hP).1) hd ha hsm b.pos B hB hrr
    (by rw [Nat.cast_pow,← pow_mul]; exact hc)
    (by rw [Nat.cast_pow,← pow_mul]; exact hV) (by rw [Nat.cast_pow,← pow_mul]; exact hA)
    (screen_crt q b.pos ht ht' hK hs ht₁ hp)
  have hp' := q.density_pos hT.1
  have h₁ := screen_price q b he he' hT.1 n
    b.vol
  have hm := (q.selPrice_pos (l:=smooth t) (r:=draws) b.pos).le.trans h₁
  rw [le_div_iff₀ hp',zero_mul] at hm
  have hh := hu.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  simp only [Nat.cast_pow,← pow_mul] at hh
  have h₂ := Screen.global (gridMap n ∘ a) B (q.selDiff j n (cover t) W A) g g'
    (show 2 ≤ (r:ℝ) by exact_mod_cast (show 2 ≤ r by omega))
    hH hm hp' (q.selCenters (cover t) n)
    (q.selDiff_le j hn' (fun _ hP => (hp _ (mem_union_right _ hP)).1) W) hS hh
    hg he₂ hf hl
  simp only [selDiff,sub_mul,sum_sub_distrib,mul_assoc (primeDensity A),← Finset.mul_sum] at h₂
  exact h₂

end
end Sixteen.Mobile

end

section
-- DriftReady
/- Adapted from @zhengjieji, Seven, Part028 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/

open Seven
open Finset NumberField CMGold Filter
open scoped Classical BigOperators ComplexConjugate Matrix.Norms.L2Operator
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Mobile
noncomputable section
open Sixteen.ConeSelection Sixteen.WedgeGrid

open Real
open Sixteen.Window hiding Prepared screen_ready unit_screen
variable [Reach]

def Light (m : ℕ) (z : O) (t : ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ (∀ e i, ht (label m (scaleT t) z e i) ≤ B) ∧
    t * B ≤ (cover t : ℝ)/2

variable {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
  {r m h n T M Y : ℕ} [NeZero r] {z : O} {ε δ c C t : ℝ} {S : Finset ℕ}

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _
def Prepared (q : ConeSelection m z ε δ c C T h S) (n : ℕ) [Fintype (Γ n)]
    (t : ℝ) (r : ℕ) (H : ℝ) (g : Γ n → ℂ) : Prop :=
  let M := totalMass (q.F n)
  let p := q.density
  ∃ g' : Γ n → ℂ,
    (∀ x ∉ q.selCenters (cover t) n, ∀ a ∈ q.lattice, ht a ≤ (cover t:ℝ)/2 →
      g' (x + gridMap n a) = 0) ∧
    (∑ x,‖g x‖^2) ≤ H*M*p ∧
    (∑ x,‖g x-g' x‖^2) ≤ H*M*p/(r:ℝ)^20 ∧
    (∑ x,‖g' x‖^4) ≤ exp ((r:ℝ)^400)*H^2*M*p^3

set_option maxHeartbeats 700000 in
theorem screen_ready (q : ConeSelection m z ε δ c C T h S) [Fintype (Γ n)] {θ H : ℝ}
    (U : E → Ω → O) (f : Γ n → ℂ) (A : Finset (Ideal O))
    (hr : 20000 ≤ (r:ℝ)) (hc : collisionCost 20000 ≤ r) (hE : (Fintype.card E:ℝ) ≤ 36)
    (hθ : 1/(r:ℝ) ≤ θ) (hθ' : 1 ≤ θ^10*r)
    (hf : ∀ χ, fiberFourier f χ ≠ 0 →
      ∃ e, 2*θ ≤ ‖fiberMultiplier (fun i => gridMap n (U e i)) χ‖)
    (hA : (A.card:ℝ)*Fintype.card E ≤ exp r)
    (hg : ∀ p ∈ A, ∀ e b, prob (fun x => selRes p (U e x) = b) ≤ 1/(r:ℝ)^40026)
    (hU : ∀ e i, U e i ∈ q.lattice) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ e i, ht (U e i) ≤ B) (ht' : (r:ℝ)^126 * B ≤ (cover t:ℝ)/2)
    (hp : Prepared q n t r H f) (j : Fin 4) :
    ScreenTest q n t r j A H f := by
  let F (p : Ideal O) := SelField p
  let G (p : Ideal O) (e : E) (i : Ω) := selRes p (U e i)
  obtain ⟨x,hx,hx'⟩ := choose_batch (fun e i => gridMap n (U e i))
    f A F G hr hE hθ hf hA hg
  obtain ⟨g',hs,hg₁,hg₂,hg₄⟩ := hp
  have hu (v : Stage E r) : ht (move U x v) ≤ (cover t:ℝ)/2 :=
    (move_height U (by linarith) hE hB hh x v).trans ht'
  refine ⟨Stage E r,inferInstance,inferInstance,inferInstance,move U x,project E r 20000 θ,
    g',synth_contract _ _,?_,count_budget (by linarith) hE,?_,?_,hg₁,hg₂,hg₄,?_⟩
  · intro P hP b
    rw [residue_hit]
    exact project_good _ (lt_of_lt_of_le (by positivity) hθ) (G P) x (hx P hP)
      (collision_budget (by linarith) hc hθ') (by linarith) _
  · intro v
    linarith [hu v,Nat.cast_nonneg (α:=ℝ) (cover t)]
  · exact fun y hy v => hs y hy _ (move_subgroup q.lattice U hU x v) (hu v)
  · rw [move_map]
    exact hx'
set_option maxHeartbeats 700000 in
theorem unit_screen (Y : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {z : O}, z ≠ 0 → nrm z ≤ Y → Light (freezeStep Y) z t → ∀ {ε δ c C : ℝ} {S : Finset ℕ} {h n M r : ℕ}
      [Fintype (Γ n)] (q : ConeSelection (freezeStep Y) (home z) ε δ c C (scaleT t) h S)
      {A : Finset (Ideal O)} {θ H : ℝ} (j : Fin 4) (f : Γ n → ℂ),
      20000 ≤ (r:ℝ) → collisionCost 20000 ≤ r → (r:ℝ)^2400 ≤ t →
      1/(r:ℝ) ≤ θ → 1 ≤ θ^10*r →
      A ⊆ q.selGood M → (A.card:ℝ)*36 ≤ exp r →
      (∀ P ∈ A, exp (-sqrt (log (Ideal.absNorm P))) ≤ 1/(2*(r:ℝ)^40026)) →
      OnEdges n (freezeStep Y) (scaleT t) z θ f → Prepared q n t r H f →
      ScreenTest q n t r j A H f := by
  have hm := freezeStep_pos Y
  filter_upwards [radius_budget hm]
    with t hrad z hz hY ⟨B,hB,hlabel,hsm⟩ ε δ c C S h n M r inst q A θ H j f hr hc hrt hθ hθ' ha hA hg hf hp
  have hr' : (100:ℝ) ≤ r := by linarith
  have hn : (0:ℝ) < r := by linarith
  let : NeZero r := ⟨(Nat.cast_pos.mp hn).ne'⟩
  let : Nonempty (↑(unitSquare (freezeStep Y) (scaleT t))) := unit_nonempty _ _
  obtain ⟨_,hg'⟩ := hrad hr' hrt
  refine screen_ready q (label (freezeStep Y) (scaleT t) z) f A hr hc direction_card hθ
    hθ' ?_ ?_ ?_ ?_ hB hlabel
    ((mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by linarith : (1:ℝ)≤r)
      (by decide : 126 ≤ 2400)).trans hrt) hB).trans hsm) hp j
  · intro χ hχ
    obtain ⟨i,j,hij,hij'⟩ := hf χ hχ
    refine ⟨⟨(i,j),hij⟩,?_⟩
    rw [edge_eq (gridMap n) hm]
    exact hij'
  · exact (mul_le_mul_of_nonneg_left direction_card (by positivity)).trans hA
  · intro P hP e b
    obtain ⟨h₁,_,_,h₂,h₃⟩ := q.selGood_properties (ha hP)
    refine (label_prob hz hY h₁ h₂ h₃.2 e b).trans ((add_le_add (hg P hP) hg').trans_eq ?_)
    field_simp
    ring
  · intro e i
    exact frozen q _ _ i.val


end
end Sixteen.Mobile

end

section
-- DriftGate
/- Adapted from @zhengjieji, Seven, 30 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- GatePush
section
open scoped Classical
open Finset Real Filter
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open scoped BigOperators
open Sixteen.ConeSelection

section
open Sixteen.ConeSelection Sixteen.WedgeGrid
variable {m : ℕ} {z : O} {ε δ c C t : ℝ}
def moveGate (q : FiberShell m (home z) ε δ c C t) (N : ℕ) [Fintype (Γ N)]
    (i j k : Fin 4) (a : ℝ) : Γ N → ℂ :=
  wedgeInv fun ξ => (Gate.gate (a^2/4)
    (‖edgeSymbol (gridMap N) z (positions root16) (unitPool m (scaleT t)) ξ i j‖^2) : ℂ)
    * realTransform (q.F N k) ξ

end

namespace Gate
variable {m T h n N : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
  (q : ConeSelection m (home z) ε δ c C T h S) (i j k : Fin 4)

def shiftAvg (n : ℕ) (x : Γ n) :=
  𝔼 u ∈ unitPool m T, q.F n k (x + gridMap n (displacement z (positions root16) i j u))

lemma source_nn (n : ℕ) (x : Γ n) : 0 ≤ q.F n k x := by
  apply sum_nonneg
  intro y _
  simp only [P,latticeWeight]
  split_ifs <;> norm_num

lemma shift_nn (n : ℕ) (x : Γ n) : 0 ≤ shiftAvg q i j k n x :=
  expect_nonneg fun _ _ => source_nn q k n _

variable [Fintype (Γ n)] [Fintype (Γ N)]

omit [Fintype (Γ N)] in
lemma shift_mass (n : ℕ) [Fintype (Γ n)] :
    ∑ x, shiftAvg q i j k n x ≤ totalMass (q.F n) := by
  have he (d : Γ n) : ∑ x, q.F n k (x+d) = ∑ x, q.F n k x :=
    Equiv.sum_comp (Equiv.addRight d) (q.F n k)
  simp only [shiftAvg]
  rw [← expect_sum_comm]
  simp_rw [he]
  have h : (unitPool m T).Nonempty := by
    refine ⟨_,mem_image.mpr ⟨(0,0),?_,rfl⟩⟩
    simp [unitSquare,mem_unitIndices]
  rw [expect_const h]
  exact single_le_sum (f:=fun l => ∑ x, q.F n l x)
    (fun l _ => sum_nonneg fun x _ => source_nn q l n x) (mem_univ k)

omit [Fintype (Γ N)] in
lemma shift_pay (d : O) (a : Γ n → ℝ) :
    ∑ x, q.F n k (x+gridMap n d) * a x =
      ∑ y ∈ q.cell, q.P k y * a (gridMap n (y-d)) := by
  simp only [F,liftWeights,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul,zero_mul,← sub_eq_iff_eq_add,map_sub,sum_ite_eq,mem_univ,ite_true]

lemma shift_down (hl : principalGrid N ≤ principalGrid n) (a : Γ n → ℝ) :
    ∑ x, shiftAvg q i j k N x * a (gridDown hl x) =
    ∑ x, shiftAvg q i j k n x * a x := by
  simp only [shiftAvg,expect_mul]
  rw [← expect_sum_comm,← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  rw [shift_pay q k _ (fun x => a (gridDown hl x)),shift_pay]
  simp_rw [gridDown_mk]

lemma shift_le (hl : principalGrid N ≤ principalGrid n) (x : Γ N) :
    shiftAvg q i j k N x ≤ shiftAvg q i j k n (gridDown hl x) := by
  have h := shift_down q i j k hl (fun y => if y = gridDown hl x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
  rw [← h]
  exact le_trans (le_of_eq (ite_eq_left (rfl : gridDown hl x = gridDown hl x)).symm)
    (single_le_sum (f:=fun y => if gridDown hl y = gridDown hl x then shiftAvg q i j k N y else 0)
      (fun y _ => by split; exact shift_nn q i j k N y; exact le_rfl) (mem_univ x))

lemma shift_fourth (hl : principalGrid N ≤ principalGrid n) :
    (∑ x, (shiftAvg q i j k N x)^4) ≤ ∑ x, (shiftAvg q i j k n x)^4 := by
  apply le_trans _ ((shift_down q i j k hl (fun y => (shiftAvg q i j k n y)^3)).trans
    (sum_congr rfl fun _ _ => (pow_succ' _ 3).symm)).le
  refine sum_le_sum fun x _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shift_nn q i j k N x)
    (shift_le q i j k hl x) _) (shift_nn q i j k N x)

end Gate

end Aux
end
end Sixteen
end

-- GateBand
section
open scoped Classical
open Finset Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open scoped ComplexConjugate
namespace Gate

variable {G : Type} [AddCommGroup G] {π : O →+ G} {Δ : AddSubgroup O}
  {B b : ℝ} {x : AddChar G ℂ → ℝ}

def modify (n r : ℕ) (c x : ℝ) :=
  ∑ i ∈ range (n+1), if c*n ≤ i then x^(i-r)*(1-x)^(n-i)*(n.choose i:ℝ) else 0

lemma modify_zero (n : ℕ) (c x : ℝ) : modify n 0 c x = area n c x := by
  simp [modify,area,term]

lemma modify_one {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    modify n 1 c x * x = area n c x := by
  rw [modify,area,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : c*n ≤ i
  · have hi := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) h)
    rw [if_pos h,if_pos h,term,show x^i = x^(i-1)*x by
      rw [← pow_succ,Nat.sub_add_cancel hi]]
    ring
  · rw [if_neg h,if_neg h,zero_mul]

lemma band_modify (hB : 0 ≤ B) (hx : Band π Δ B 1 (fun χ => (x χ : ℂ)))
    (n r : ℕ) (c : ℝ) :
    Band π Δ (n*B) (3^n) (fun χ => (modify n r c (x χ) : ℂ)) := by
  have hy : Band π Δ B 2 (fun χ => ((1-x χ : ℝ) : ℂ)) := by
    have he := (Band.const π Δ 1).add (hx.smul (-1))
    simpa [max_eq_right hB,sub_eq_add_neg,one_add_one_eq_two] using he
  let l (i : ℕ) := (1:ℝ)^i * 2^(n-i) * (n.choose i:ℝ)
  have hl : (3:ℝ)^n = ∑ i ∈ range (n+1), l i := by
    rw [show (3:ℝ)=1+2 by norm_num,add_pow]
  rw [hl]
  simp only [modify,Complex.ofReal_sum]
  apply Band.sum _ (by positivity)
  intro i hi
  have hn : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases h : c*n ≤ i
  · have he := ((hx.pow (i-r)).mul (hy.pow (n-i))).smul (n.choose i:ℂ)
    have hb : ((i-r:ℕ):ℝ)*B + ((n-i:ℕ):ℝ)*B ≤ n*B := by
      rw [← add_mul,← Nat.cast_add]
      gcongr
      omega
    have ht := he.mono hb (M:=l i) (by simp [l,mul_comm])
    simpa only [if_pos h,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
      mul_comm (n.choose i:ℂ)] using ht
  · simpa only [if_neg h,Complex.ofReal_zero] using
      (Band.const π Δ 0).mono (show 0 ≤ (n:ℝ)*B by positivity)
        (show ‖(0:ℂ)‖ ≤ l i by rw [norm_zero]; unfold l; positivity)

def degree (b : ℝ) (j : ℕ) := ∑ i ∈ range (j+1), rounds b i

def tap (b x : ℝ) (j : ℕ) :=
  ∏ i ∈ range (j+1), modify (rounds b i) (if i=0 then 1 else 0) (cut b i) x

lemma tap_eq (hb : 0 < b) (x : ℝ) (j : ℕ) :
    tap b x j * x = approx b x j := by
  induction j with
  | zero =>
    simpa [tap,approx,piece] using modify_one (rounds_pos hb 0) (cut_pos hb 0) x
  | succ j ih =>
    rw [tap,prod_range_succ,mul_right_comm,approx_step]
    rw [← tap,ih,if_neg (Nat.succ_ne_zero _),modify_zero]
    rfl

lemma band_tap (hB : 0 ≤ B) (hx : Band π Δ B 1 (fun χ => (x χ : ℂ)))
    (b : ℝ) (j : ℕ) :
    Band π Δ (degree b j * B) (3^degree b j) (fun χ => (tap b (x χ) j : ℂ)) := by
  simp only [degree,Nat.cast_sum,sum_mul,← Finset.prod_pow_eq_pow_sum,tap,Complex.ofReal_prod]
  apply Band.prod
  exact fun i _ => band_modify hB hx _ _ _

lemma band_approx [Fintype G] (hB : 0 ≤ B) {A : AddChar G ℂ → ℂ} (ha : Band π Δ B 1 A)
    (hb : 0 < b) (j : ℕ) :
    ∃ ψ : AddChar G ℂ → ℂ, Band π Δ (degree b j * (B+B)+B) (3^degree b j) ψ ∧
      ∀ χ, (approx b (‖A χ‖^2) j:ℂ) = ψ χ * conj (A χ) := by
  have hx : Band π Δ (B+B) 1 (fun χ => ((‖A χ‖^2:ℝ) : ℂ)) := by
    simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_one] using ha.mul ha.conjBand
  have he := (band_tap (add_nonneg hB hB) hx b j).mul ha
  rw [mul_one] at he
  refine ⟨_,he,fun χ => ?_⟩
  rw [← tap_eq hb,Complex.ofReal_mul]
  simp only [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Gate

end Aux
end
end Sixteen
end

-- GateNorm
section
open scoped Classical
open Finset Real Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open scoped BigOperators ComplexConjugate
open Sixteen.ConeSelection
namespace Gate

variable {m T h n : ℕ} {z : O} {ε δ c C b t : ℝ} {S : Finset ℕ}
  (q : ConeSelection m (home z) ε δ c C T h S) (i j k : Fin 4) [Fintype (Γ n)]

def symbol (m T n : ℕ) (z : O) (i j : Fin 4) (χ : AddChar (Γ n) ℂ) :=
  edgeSymbol (gridMap n) z (positions root16) (unitPool m T) χ i j

lemma pool_ne (m T : ℕ) : (unitPool m T).Nonempty := by
  refine ⟨_,mem_image.mpr ⟨(0,0),?_,rfl⟩⟩
  simp [unitSquare,mem_unitIndices]

lemma symbol_le (m T : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) :
    ‖symbol m T n z i j χ‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  exact expect_le (pool_ne _ _) fun _ _ => (AddChar.norm_apply _ _).le

lemma symbol_unit (m T : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) :
    ‖symbol m T n z i j χ‖^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (symbol_le i j m T z χ)⟩

def shifted (n : ℕ) (x : Γ n) := (shiftAvg q i j k n x : ℂ)

lemma shifted_transform (χ : AddChar (Γ n) ℂ) :
    fiberFourier (shifted q i j k n) χ =
      conj (symbol m T n z i j χ) * realTransform (q.F n k) χ := by
  have he (f : O → ℂ) : conj (𝔼 u ∈ unitPool m T, f u) =
      𝔼 u ∈ unitPool m T, conj (f u) := by
    simp [expect_eq_sum_div_card,map_sum]
  simp only [fiberFourier,shifted,shiftAvg,Complex.ofReal_expect,expect_mul,
    symbol,edgeSymbol,he]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  let d := gridMap n (displacement z (positions root16) i j u)
  rw [realTransform,fiberFourier,mul_sum,← Equiv.sum_comp (Equiv.addRight d)
    (fun x => conj (χ d)*((q.F n k x:ℂ)*χ x))]
  refine sum_congr rfl fun x _ => ?_
  change (q.F n k (x+d):ℂ)*χ x = conj (χ d)*((q.F n k (x+d):ℂ)*χ (x+d))
  rw [← AddChar.inv_apply_eq_conj,AddChar.map_add_eq_mul]
  have hu : χ d ≠ 0 := by
    intro hh
    simpa [hh] using AddChar.norm_apply χ d
  field_simp

lemma shifted_second {D : ℝ} (hp : 0 < q.density)
    (hd : (∑ x, shiftAvg q i j k n x ^ 4) ≤ D * totalMass (q.F n) * q.density^3) :
    (∑ x, ‖shifted q i j k n x‖^2) ≤ (1+D)*totalMass (q.F n)*q.density := by
  let p := q.density
  have he (x : Γ n) : ‖shifted q i j k n x‖^2 * p^2 ≤
      shiftAvg q i j k n x * p^3 + shiftAvg q i j k n x ^ 4 := by
    let u := shiftAvg q i j k n x
    have hu : 0 ≤ u := shift_nn q i j k n x
    rw [shifted,Complex.norm_real,Real.norm_of_nonneg hu]
    rcases le_total u p with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact (show u^2*p^2 = u*p^2*u by ring).trans_le
        ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u*p^2)).trans_eq (by unfold u; ring))
    · apply le_add_of_nonneg_of_le (mul_nonneg hu (pow_nonneg hp.le 3))
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2)
        (sq_nonneg u)).trans_eq (by unfold u; ring)
  have h₁ := sum_le_sum (s:=univ) fun x _ => he x
  rw [← sum_mul,sum_add_distrib,← sum_mul] at h₁
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  exact h₁.trans ((add_le_add (mul_le_mul_of_nonneg_right (shift_mass q i j k n)
    (pow_nonneg hp.le 3)) hd).trans_eq (by ring))

lemma shifted_fourth (n : ℕ) [Fintype (Γ n)] :
    (∑ x, ‖shifted q i j k n x‖^4) = ∑ x, shiftAvg q i j k n x ^ 4 := by
  simp only [shifted,Complex.norm_real,Real.norm_of_nonneg (shift_nn q i j k n _)]

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma compare (f g : G → ℂ) {E : ℝ} (h : ∀ χ, ‖fiberFourier f χ‖ ≤ E*‖fiberFourier g χ‖) :
    ∑ x, ‖f x‖^2 ≤ E^2 * ∑ x, ‖g x‖^2 := by
  rw [← fiber_fourier_parseval,← fiber_fourier_parseval,mul_expect]
  exact expect_le_expect fun χ _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (h χ) 2).trans_eq (mul_pow _ _ _)

lemma fourier_sub (f g : G → ℂ) (χ : AddChar G ℂ) :
    fiberFourier (fun x => f x-g x) χ = fiberFourier f χ - fiberFourier g χ := by
  simp [fiberFourier,sub_mul,sum_sub_distrib]


variable (s : FiberShell m (home z) ε δ c C t) {a : ℝ}

lemma params (ha : 0 < a) (hu : a ≤ 1) (χ : AddChar (Γ n) ℂ) :
    Parameters (a^2/4) (‖symbol m (scaleT t) n z i j χ‖^2) := by
  refine ⟨by positivity,?_,symbol_unit i j _ _ _ _⟩
  linarith only [pow_le_one₀ ha.le hu (n:=2)]

lemma edge (ha : 0 < a) (hu : a ≤ 1) (hij : i ≠ j) :
    Window.OnEdges n m (scaleT t) z (a/4) (moveGate s n i j k a) := by
  intro χ hχ
  refine ⟨i,j,hij,?_⟩
  rw [moveGate,wedge_fourier_inv,← symbol] at hχ
  by_contra! hl
  have hh : ‖symbol m (scaleT t) n z i j χ‖^2 ≤ a^2/4 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hl.le 2).trans_eq
    ring
  exact hχ (by rw [show gate _ _ = 0 from (params (m:=m) (z:=z) (t:=t) i j ha hu χ).below hh,
    Complex.ofReal_zero,zero_mul])

def trial (n : ℕ) [Fintype (Γ n)] (a : ℝ) (l : ℕ) : Γ n → ℂ :=
  wedgeInv fun χ => (approx (a^2/4) (‖symbol m (scaleT t) n z i j χ‖^2) (l+1) : ℂ)
    * realTransform (s.F n k) χ

lemma energy (ha : 0 < a) (hu : a ≤ 1) :
    ∑ x, ‖moveGate s n i j k a x‖^2 ≤
    (rounds (a^2/4) 0:ℝ)^2 * ∑ x, ‖shifted s i j k n x‖^2 := by
  apply compare
  intro χ
  rw [moveGate,wedge_fourier_inv,shifted_transform,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_conj,← mul_assoc,← symbol]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have p := params (m:=m) (z:=z) (t:=t) i j ha hu χ
  rw [Real.norm_of_nonneg p.bounds.1]
  exact ((p.gate_le 0).trans p.first).trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) (symbol_le i j _ _ _ _))
    (Nat.cast_nonneg _))

lemma distance (ha : 0 < a) (hu : a ≤ 1) (l : ℕ) :
    ∑ x, ‖moveGate s n i j k a x - trial i j k s n a l x‖^2 ≤
    (rounds (a^2/4) 0 * exp (-(l:ℝ)))^2 * ∑ x, ‖shifted s i j k n x‖^2 := by
  refine compare (fun x => moveGate s n i j k a x - trial i j k s n a l x)
    (shifted s i j k n) (fun χ => ?_)
  rw [fourier_sub,moveGate,trial,wedge_fourier_inv,wedge_fourier_inv,shifted_transform,
    ← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm,Complex.norm_conj,← mul_assoc,← symbol]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have p := params (m:=m) (z:=z) (t:=t) i j ha hu χ
  exact (p.err l).trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) (symbol_le i j _ _ _ _))
    (by positivity))


end Gate

end Aux
end
end Sixteen
end

-- GateLocal
section
open scoped Classical
open Finset Real Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open scoped BigOperators ComplexConjugate
open Sixteen.ConeSelection CMGold Sixteen.WedgeGrid
namespace Gate

variable {m n : ℕ} {z : O} {ε δ c C t a B : ℝ} (q : FiberShell m (home z) ε δ c C t)
  (i j k : Fin 4) [Fintype (Γ n)]

omit [Fintype (Γ n)] in
lemma symbol_band (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B) :
    Band (gridMap n) q.lattice B 1 (symbol m (scaleT t) n z i j) := by
  apply Band.avg (unitPool m (scaleT t)) (pool_ne _ _) hb
    (u:=fun u χ => χ (gridMap n (displacement z (positions root16) i j u)))
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  refine Band.char _ _ _ (frozen q i j v) ?_
  exact h ⟨(i,j),hij⟩ ⟨v,hv⟩

lemma trial_band (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (ha : 0 < a) (l : ℕ) :
    ∃ ψ : AddChar (Γ n) ℂ → ℂ,
      Band (gridMap n) q.lattice (degree (a^2/4) (l+1)*(B+B)+B) (3^degree (a^2/4) (l+1)) ψ ∧
      trial i j k q n a l = wedgeInv (fun χ => ψ χ * fiberFourier (shifted q i j k n) χ) := by
  obtain ⟨ψ,hψ,he⟩ := band_approx hb (symbol_band (n:=n) q i j hij hb h)
    (show 0 < a^2/4 by positivity) (l+1)
  refine ⟨ψ,hψ,?_⟩
  simp only [trial,he,shifted_transform,mul_assoc]

lemma trial_small (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (ha : 0 < a) (l : ℕ)
    (hs : degree (a^2/4) (l+1)*(B+B) + B + B ≤ (cover t:ℝ)/2) :
    ∀ x ∉ q.selCenters (cover t) n, ∀ y ∈ q.lattice, ht y ≤ (cover t:ℝ)/2 →
      trial i j k q n a l (x+gridMap n y) = 0 := by
  obtain ⟨ψ,hψ,he⟩ := trial_band (n:=n) q i j k hij hb h ha l
  intro x hx y hy hy'
  rw [he]
  apply hψ.vanish
  intro v hv hv'
  rw [shifted,shiftAvg]
  apply Complex.ofReal_eq_zero.mpr
  refine expect_eq_zero fun u hu => ?_
  let d := displacement z (positions root16) i j u
  have hd : d ∈ q.lattice := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact frozen q i j v
  have hd' : ht d ≤ B := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact h ⟨(i,j),hij⟩ ⟨r,hr⟩
  have hsize : ht (y + -v + d) ≤ cover t := by
    apply (ht_add_le _ _).trans
    have h₁ := ht_add_le y (-v)
    rw [ht_neg] at h₁
    linarith only [hy',hv',hd',hs,h₁]
  have hz := q.sel_outside k x hx hsize (q.lattice.add_mem (q.lattice.add_mem hy
    (q.lattice.neg_mem hv)) hd)
  simpa only [map_add,map_neg,sub_eq_add_neg,add_assoc,d] using hz

end Gate

end Aux
end
end Sixteen
end

-- GatePrice
section
open scoped Classical
open Finset Real Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open Sixteen.WedgeGrid CMGold Sixteen.ConeSelection
namespace Gate

variable {w : ℕ} {a : ℝ}

lemma ceil_price {x y : ℝ} (h : 0 ≤ x) (h' : x + 1 ≤ y) : (⌈x⌉₊:ℝ) ≤ y :=
  (Nat.ceil_lt_add_one h).le.trans h'

lemma round_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a)
    {i : ℕ} (hi : i ≤ w+1) :
    (rounds (a^2/4) i : ℝ) ≤ (w:ℝ)^15 := by
  have hw' : 0 < (w:ℝ) := by linarith
  have ha' : 0 < a := (by positivity : 0 < 1/(w:ℝ)).trans_le ha
  have hi' : (i:ℝ)+2 ≤ 2*w := by
    have hh : (i:ℝ) ≤ w+1 := by exact_mod_cast hi
    linarith
  have hw₁ : (1:ℝ) ≤ w := by linarith
  have hp : 1 ≤ a*w := (div_le_iff₀ hw').mp ha
  apply ceil_price (by unfold pad; positivity)
  have h₁ : 16*((i:ℝ)+2)/pad (a^2/4) i^2 =
      16384*((i:ℝ)+2)^5 / a^4 := by
    unfold pad
    field_simp
    ring
  rw [h₁]
  have h₂ : 1/a^4 ≤ (w:ℝ)^4 := by
    rw [div_le_iff₀ (by positivity),← mul_pow,mul_comm]
    exact one_le_pow₀ hp
  have h₃ : 524289 ≤ (w:ℝ)^6 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hw 6)
  rw [div_eq_mul_one_div]
  apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hi' 5) (by norm_num : (0:ℝ) ≤ 16384))
    h₂ (by positivity) (by positivity)) (one_le_pow₀ (n:=9) hw₁)).trans
  convert mul_le_mul_of_nonneg_right h₃ (pow_nonneg hw'.le 9) using 1 <;> ring

lemma degree_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) :
    (degree (a^2/4) (w+1):ℝ) ≤ (w:ℝ)^17 := by
  rw [degree,Nat.cast_sum]
  apply (sum_le_sum (s:=range (w+1+1)) fun i hi =>
    round_price hw ha (Nat.le_of_lt_succ (mem_range.mp hi))).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have h : (w:ℝ)+1+1 ≤ (w:ℝ)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (w:ℝ)^15)).trans_eq (by ring)

lemma height_price {B r : ℝ} (hb : 0 ≤ B) (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a)
    (hr : (w:ℝ) ≤ r) :
    degree (a^2/4) (w+1)*(B+B) + B + B ≤ r^126*B := by
  have h : (1:ℝ) ≤ w := by linarith
  have h₁ : (w:ℝ)^18 ≤ r^126 :=
    (pow_le_pow_right₀ h (by decide : 18 ≤ 126)).trans (pow_le_pow_left₀ (by positivity) hr 126)
  have h₂ : 2*(degree (a^2/4) (w+1):ℝ) + 2 ≤ r^126 := by
    apply le_trans _ h₁
    rw [pow_succ (w:ℝ) 17]
    linarith only [degree_price hw ha,one_le_pow₀ (n:=17) h,
      mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (w:ℝ)^17 by positivity)]
  exact le_trans (le_of_eq (by ring : _ = (2*(degree (a^2/4) (w+1):ℝ)+2)*B))
    (mul_le_mul_of_nonneg_right h₂ hb)


lemma coeff_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) :
    ((3:ℝ)^degree (a^2/4) (w+1))^4 ≤ exp ((w:ℝ)^19) := by
  have ht : (3:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) ht
    (degree (a^2/4) (w+1))) 4).trans
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  have h₁ : 8 ≤ (w:ℝ)^2 := by nlinarith
  linarith only [degree_price hw ha,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (w:ℝ)^17 by positivity)]

lemma energy_price {D : ℝ} (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) (hd : 1+D ≤ w) :
    (rounds (a^2/4) 0:ℝ)^2 * (1+D) ≤ (w:ℝ)^32 := by
  have h := pow_le_pow_left₀ (by positivity) (round_price hw ha (Nat.zero_le _)) 2
  apply (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
  rw [← pow_mul,← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma price_late : ∀ᶠ w : ℕ in atTop, (w:ℝ)^32 ≤ exp w ∧ 100 ≤ (w:ℝ) := by
  have he := ((tendsto_pow_const_div_const_pow_of_one_lt 32 (show 1 < exp 1 by
    exact one_lt_exp_iff.mpr zero_lt_one))).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [he,eventually_ge_atTop 100] with w hw hw'
  have hu : (w:ℝ)^32 / exp 1 ^ w < 1 := hw
  rw [div_lt_one (by positivity),← exp_nat_mul,mul_one] at hu
  exact ⟨hu.le,by exact_mod_cast hw'⟩


end Gate

end Aux
end
end Sixteen
end

-- GateSupply
section
open scoped Classical
open Finset Real Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open Sixteen.WedgeGrid CMGold Sixteen.ConeSelection
namespace Gate

variable {m n w r : ℕ} {z : O} {ε δ c C t a D : ℝ}
  {q : FiberShell m (home z) ε δ c C t} {i j k : Fin 4} [Fintype (Γ n)]

structure Ready (q : FiberShell m (home z) ε δ c C t) (n : ℕ) [Fintype (Γ n)]
    (i j k : Fin 4) (a : ℝ) (w : ℕ) : Prop where
  density : 0 < q.density
  mass : 0 ≤ totalMass (q.F n)
  radius : 100 ≤ (w:ℝ)
  edge : Window.OnEdges n m (scaleT t) z (a/4) (moveGate q n i j k a)
  support : ∀ x ∉ q.selCenters (cover t) n, ∀ y ∈ q.lattice, ht y ≤ (cover t:ℝ)/2 →
    trial i j k q n a w (x+gridMap n y) = 0
  energy : ∑ x, ‖moveGate q n i j k a x‖^2 ≤
    (w:ℝ)^32 * totalMass (q.F n) * q.density
  error : ∑ x, ‖moveGate q n i j k a x - trial i j k q n a w x‖^2 ≤
    exp (-(w:ℝ)) * totalMass (q.F n) * q.density
  small : ∑ x, ‖trial i j k q n a w x‖^4 ≤
    exp ((w:ℝ)^20) * totalMass (q.F n) * q.density^3

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma ready {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (hB : (r:ℝ)^126 * B ≤ (cover t:ℝ)/2)
    (hw : 100 ≤ (w:ℝ)) (hr : w ≤ r) (hwe : (w:ℝ)^32 ≤ exp w)
    (ha : 1/(w:ℝ) ≤ a) (hu : a ≤ 1) (hij : i ≠ j)
    (hd : 1+D ≤ w) (hp : 0 < q.density) (hm : 0 ≤ totalMass (q.F n))
    (hf : (∑ x, shiftAvg q i j k n x ^ 4) ≤ D * totalMass (q.F n) * q.density^3) :
    Ready q n i j k a w := by
  have hpw : (0:ℝ) < w := by linarith
  have ha' := lt_of_lt_of_le (one_div_pos.mpr hpw) ha
  have h₂ := shifted_second q i j k hp hf
  have ht := energy_price hw ha hd
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hm) hp.le
  refine ⟨hp,hm,hw,edge i j k q ha' hu hij,trial_small q i j k hij hb h ha' w
    ((height_price hb hw ha (Nat.cast_le.mpr hr)).trans hB),?_,?_,?_⟩
  · apply ((energy i j k q ha' hu).trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans
    exact le_trans (le_of_eq (by ring)) h₁
  · apply ((distance i j k q ha' hu w).trans
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ht.trans hwe) hm) hp.le
    apply le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hv
      (sq_nonneg (exp (-(w:ℝ))))).trans ?_)
    rw [← mul_assoc,← mul_assoc,← exp_nat_mul,← exp_add]
    push_cast
    rw [show 2 * -(w:ℝ) + w = -(w:ℝ) by ring]
  · obtain ⟨ψ,hψ,he⟩ := trial_band (n:=n) q i j k hij hb h ha' w
    rw [he]
    have h₄ := hψ.fourth (shifted q i j k n)
    rw [shifted_fourth] at h₄
    apply (h₄.trans (mul_le_mul_of_nonneg_left hf (by positivity))).trans
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hm
    have hd' : D ≤ exp w := by linarith only [hd,add_one_le_exp w]
    apply (mul_le_mul_of_nonneg_left hd' (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right (coeff_price hw ha) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp,pow_succ (w:ℝ) 19]
    have hw' : 1 ≤ (w:ℝ) := by linarith
    linarith only [le_self_pow₀ hw' (by decide : 19 ≠ 0),
      mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (w:ℝ)^19 by positivity)]


lemma Ready.support' (h : Ready q n i j k a w) (x : Γ n) (hx : x ∉ q.selCenters (cover t) n) :
    trial i j k q n a w x = 0 := by
  simpa using h.support x hx 0 q.lattice.zero_mem (by rw [ht_zero]; positivity)

lemma Ready.prepared (h : Ready q n i j k a w) (hr : w ≤ r) (hr' : (r:ℝ)^20 ≤ exp w) :
    Mobile.Prepared q n t r ((w:ℝ)^32) (moveGate q n i j k a) := by
  have hw := h.radius
  have hw' : 1 ≤ (w:ℝ) := by linarith
  have hr₀ : (w:ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr₁ : 0 < (r:ℝ) := by linarith
  refine ⟨_,h.support,h.energy,h.error.trans ?_,h.small.trans ?_⟩
  · rw [le_div_iff₀ (by positivity),mul_right_comm,mul_right_comm _ _ ((r:ℝ)^20)]
    gcongr
    · exact h.density.le
    · exact h.mass
    rw [exp_neg,← div_eq_inv_mul]
    exact (div_le_one_of_le₀ hr' (exp_pos _).le).trans (one_le_pow₀ hw')
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg h.density.le _)
    apply mul_le_mul_of_nonneg_right _ h.mass
    apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ (one_le_pow₀ hw')))
    exact exp_le_exp.mpr ((pow_le_pow_right₀ hw' (by decide : 20 ≤ 400)).trans
      (pow_le_pow_left₀ (by positivity) hr₀ _))



lemma Ready.few (h : Ready q n i j k a w) (S : Finset (Γ n))
    (hs : (S.card:ℝ) ≤ exp (-((w:ℝ)^25)) * totalMass (q.F n)/q.density) :
    (∑ x ∈ S, ‖trial i j k q n a w x‖^2) ≤
      exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
  have hp := h.density
  have hm := h.mass
  have h₁ := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => ‖trial i j k q n a w x‖^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    show ∀ x : ℝ, (x^2)^2=x^4 by intro x;ring] at h₁
  have h₂ := (sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=fun x => ‖trial i j k q n a w x‖^4)
    (fun _ _ _ => by positivity)).trans h.small
  apply le_of_sq_le_sq _ (by positivity)
  apply h₁.trans
  apply (mul_le_mul hs h₂ (by positivity) (by positivity)).trans
  have he : exp (-((w:ℝ)^25)) * exp ((w:ℝ)^20) ≤ exp (-(w:ℝ))^2 := by
    rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    have hw := h.radius
    have hw' : 1 ≤ (w:ℝ) := by linarith
    have h₃ : 3 ≤ (w:ℝ)^5 := by linarith only [hw,le_self_pow₀ hw' (by decide : 5 ≠ 0)]
    linarith only [le_self_pow₀ hw' (by decide : 20 ≠ 0),
      mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ (w:ℝ)^20 by positivity)]
  convert mul_le_mul_of_nonneg_right he (sq_nonneg (totalMass (q.F n)*q.density)) using 1
  · field_simp
    <;> ring
  · ring

lemma Ready.sparse (h : Ready q n i j k a w) (S : Finset (Γ n))
    (hs : ((S ∩ q.selCenters (cover t) n).card:ℝ) ≤
      exp (-((w:ℝ)^25)) * totalMass (q.F n)/q.density) :
    (∑ x ∈ S, ‖moveGate q n i j k a x‖^2) ≤
      4 * exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
  let f := moveGate q n i j k a
  let g := trial i j k q n a w
  have he : (∑ x ∈ S, ‖g x‖^2) ≤ exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
    rw [← sum_subset (inter_subset_left (s₂:=q.selCenters (cover t) n))
      (fun x hx hx' => by rw [show g x = 0 from h.support' x
        (fun hh => hx' (mem_inter.mpr ⟨hx,hh⟩)),norm_zero]; norm_num)]
    exact h.few _ hs
  have hd := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f:=fun x => ‖f x-g x‖^2) (fun _ _ _ => sq_nonneg _)).trans h.error
  have hh (x) : ‖f x‖^2 ≤ 2 * ‖f x-g x‖^2 + 2 * ‖g x‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f x) (g x)) 2).trans
    nlinarith [sq_nonneg (‖f x-g x‖ - ‖g x‖)]
  apply (sum_le_sum fun x _ => hh x).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [he,hd]


end Gate

end Aux
end
end Sixteen
end

end

section
-- DriftMoment
/- Adapted from @zhengjieji, Seven, Part028 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/

open Seven
open Finset NumberField CMGold Filter
open scoped Classical BigOperators ComplexConjugate Matrix.Norms.L2Operator
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Mobile
noncomputable section
open Sixteen.ConeSelection Sixteen.WedgeGrid

open Real
open Sixteen.Fourth hiding normalized shifted_fourth
variable [Reach]
theorem price_lower (m : ℕ) {z : O} :
    ∀ᶠ t : ℝ in atTop, ∀ {h : ℕ} {ε δ c C : ℝ}
        (q : ConeSelection m z ε δ c C (scaleT t) h (shellSplit m z (scaleT t))),
      1 ≤ q.density*t^101 := by
  obtain ⟨a,b,ha,hb,hs⟩ := Front.Slide.density_moved (z:=z) m
  filter_upwards [hs,eventually_ge_atTop (1/a),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t hh ht hl h ε δ c C q
  have ht' : 1 ≤ a*t := by rw [mul_comm]; exact (div_le_iff₀ ha).mp ht
  have h₀ := (div_pos zero_lt_one ha).le.trans ht
  have h₁ := (hh q).1
  rw [show 101 = 100 + 1 by decide,pow_succ,← mul_assoc]
  exact ht'.trans (mul_le_mul_of_nonneg_right h₁ h₀)
set_option maxHeartbeats 1000000 in
theorem shifted_fourth :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 →
      0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ {z : O}, z ≠ 0 → nrm z ≤ Y → Light (freezeStep Y) z t → ∀ (q : FiberShell (freezeStep Y) (home z) ε δ c C t) (g : Scope q)
        [Fintype (Γ g.n)] (j b e : Fin 4), b ≠ e →
      (∑ x, (𝔼 u ∈ unitPool (freezeStep Y) (scaleT t),
        q.F g.n j (x + gridMap g.n (displacement z (positions root16) b e u)))^4) ≤
          D * totalMass (q.F g.n) * q.density^3 := by
  obtain ⟨a,R₀,ha⟩ := exists_budget
  obtain ⟨D,hD,hde⟩ := oneDegree_density
  have hκ := dedekindZeta_residue_pos K
  have ha' := ha.pos
  refine ⟨2 * (4+D*(8*a)*dedekindZeta_residue K*(1+4*exp 1))^4,by positivity,?_⟩
  filter_upwards [rowBound_eventually,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp R₀))]
    with Y hw hY ε δ c C hε hε' hδ hc
  have hm := freezeStep_pos Y
  filter_upwards [scaleT_atTop.eventually hw,(radius_atTop ha').eventually hde,
    fit ha' hc,scaleT_log,unit_card hm,price_lower (z:=0) (freezeStep Y),
    eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t hw' hde' hf hT hu hd ht0 ht hK z hz hZ hs q g inst j b e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := smooth_crt t ht hK
  have hh := g.grid
  obtain ⟨B,hB,hL,hS⟩ := hs
  have hs (i) (hi : i ∈ unitSquare (freezeStep Y) (scaleT t)) :
      CMGold.ht (shifts (freezeStep Y) z b e i) ≤ cover t := by
    have hz' := (le_mul_of_one_le_left hB ht0).trans hS
    exact (hL ⟨(b,e),he⟩ ⟨i,hi⟩).trans (by linarith)
  have hh' := g.vol
  have h₅ := classes_bound q ha hde' (show selLog t = _ from rfl)
    (show 8*a*radius a t = selLog t from mul_div_cancel₀ _ (by positivity))
    (zero_lt_one.trans_le hf.1)
  have heq (x : Γ g.n) :
      (𝔼 u ∈ unitPool (freezeStep Y) (scaleT t),
        q.F g.n j (x + gridMap g.n (displacement z (positions root16) b e u))) =
      (𝔼 i ∈ unitSquare (freezeStep Y) (scaleT t),
        q.F g.n j (x + gridMap g.n (shifts (freezeStep Y) z b e i))) := by
    rw [expect_eq_sum_div_card,unitPool_card hm,expect_eq_sum_div_card,unitPool,
      sum_image (fun _ _ _ _ h => unitScale_injective hm (Units.ext h))]
    rfl
  simp_rw [heq]
  refine normalized q ha hf.1 hY hz hZ g.pos h₂ h₃ ?_ (h₄.trans hf.2.2.1) hw' j b e he
    (by omega) hc.le hf.2.1 hs hT.1 hε hε' g.level g.size hh' ?_ h₅
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (fixed_level q) (exp_pos _).le).trans_lt hf.2.2.2
  · rw [mul_comm]
    exact (hd q).trans (mul_le_mul_of_nonneg_left hu (q.density_pos hT.1).le)

open Sixteen.Screen Sixteen.Window
variable {ε δ : ℝ}
noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _
private lemma flags {J : Finset (Ideal O)} {r : ℕ} {Ω : Type*} {U : Finset Ω} (G : Ω → Finset (Ideal O))
    (hG : ∀ x,G x ⊆ J) {price : ℝ} (hp : 0 ≤ price)
    (h : ∀ T ⊆ J,T.card ≤ r^5 →
      (∑ x ∈ U, if T ⊆ G x then (1:ℝ) else 0) ≤
      2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))
    (hr : 100 ≤ r) (hj : (∑ P ∈ J,1/(Ideal.absNorm P:ℝ)) ≤ r) :
    (((U.filter fun x => r^6 ≤ (G x).card).card):ℝ) ≤ exp (-((r:ℝ)^5))*price := by
  let F (T : Finset (Ideal O)) (x : Ω) : ℝ :=
    if T ⊆ G x ∧ r^6 ≤ (G x).card then 1 else 0
  have aux (k : ℕ) : ∀ T ⊆ J,T.card+k ≤ r^5 →
      (∑ x ∈ U,F T x) ≤ (2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))*(1/4:ℝ)^k := by
    induction k with
    | zero =>
      intro T hT hc
      rw [pow_zero,mul_one]
      refine le_trans (sum_le_sum ?_) (h T hT hc)
      intro x _
      unfold F
      split_ifs <;> norm_num
      tauto
    | succ k ih =>
      intro T hT hc
      have he (x) (_ : x ∈ U) : (4*(r:ℝ))*F T x ≤ ∑ P ∈ J \ T,F (insert P T) x := by
        by_cases hf : T ⊆ G x ∧ r^6 ≤ (G x).card
        · have hs : G x \ T ⊆ J \ T :=
            fun _ ha => mem_sdiff.mpr ⟨hG _ (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
            (fun P _ _ => by unfold F; split <;> norm_num))
          rw [sum_congr rfl (fun P hP => show F (insert P T) x = 1 from ite_eq_left
            ⟨insert_subset (mem_sdiff.mp hP).1 hf.1,hf.2⟩),sum_const,nsmul_eq_mul,
            card_sdiff_of_subset hf.1,mul_one,show F T x = 1 from ite_eq_left hf,mul_one]
          have h₁ : r^5 ≤ r^6 := pow_le_pow_right₀ (by omega) (by decide)
          have h₂ : r ≤ r^5 := le_self_pow₀ (by omega) (by decide)
          have h₃ : 5*r^5 ≤ r^6 := by
            rw [show 6=5+1 by decide,pow_succ' r 5]
            exact Nat.mul_le_mul_right _ (by omega)
          exact_mod_cast (show 4*r ≤ (G x).card - T.card by omega)
        · rw [show F T x = 0 from ite_eq_right hf,mul_zero]
          exact sum_nonneg fun _ _ => by unfold F; split <;> norm_num
      have hh := sum_le_sum he
      rw [← Finset.mul_sum,sum_comm] at hh
      apply le_of_mul_le_mul_left _ (show 0 < 4*(r:ℝ) by positivity)
      refine hh.trans ?_
      let b := (2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))*(1/4:ℝ)^k
      refine le_trans (b:=∑ P ∈ J \ T,(1/(Ideal.absNorm P:ℝ))*b) ?_ ?_
      · refine sum_le_sum fun P hP => ?_
        obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hP
        refine (ih _ (insert_subset hp₁ hT) (by rw [card_insert_of_notMem hp₂]; omega)).trans_eq ?_
        rw [prod_insert hp₂]
        unfold b
        ring
      rw [← sum_mul]
      have h' := (sum_le_sum_of_subset_of_nonneg (show J \ T ⊆ J from sdiff_subset)
        (fun _ _ _ => by positivity)).trans hj
      refine (mul_le_mul_of_nonneg_right h' (show 0 ≤ b by unfold b; positivity)).trans_eq ?_
      unfold b
      ring
  have hh := aux (r^5) ∅ (empty_subset _) (by simp)
  simp only [F,empty_subset,true_and,sum_boole,prod_empty,mul_one] at hh
  refine hh.trans ?_
  have h₁ : (2:ℝ)*exp ((r:ℝ)^5) ≤ (4:ℝ)^(r^5) := by
    rw [← Nat.cast_pow,show exp ((r^5:ℕ):ℝ) = exp 1 ^ (r^5) by rw [← Real.exp_nat_mul,mul_one]]
    have hr' : 3 ≤ r^5 := le_trans (by omega : 3 ≤ r) (le_self_pow₀ (by omega) (by decide))
    have h₂ : (2:ℝ) ≤ (4/3:ℝ)^(r^5) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr')
    refine (mul_le_mul h₂ (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le (r^5))
      (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    norm_num
  rw [Real.exp_neg,div_pow,one_pow]
  calc
    _ = (2/(4:ℝ)^(r^5))*price := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by rw [← one_div,div_le_div_iff₀ (by positivity) (exp_pos _),one_mul]; exact h₁) hp

set_option maxRecDepth 4096 in
theorem screen_hit_tail (m : ℕ) (z : O) (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ)
    (c C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (b : Scope q)
      {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ {r : ℕ}, 100 ≤ r → (r:ℝ)^2400 ≤ t →
      ∀ (j : Fin 4) (J : Finset (Ideal O)),
      (∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) →
      (∑ P ∈ J,1/(Ideal.absNorm P:ℝ)) ≤ r →
      (((q.selCenters (cover t) n).filter fun x =>
        r^6 ≤ (q.selLarge n (cover t) J j x).card).card:ℝ) ≤
      exp (-((r:ℝ)^5))*totalMass (q.F n)/q.density := by
  filter_upwards [scaleT_log,slide_price_budget,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t hT hs ht' ht hK q b n inst hn r hr hrt j J hp hJ
  have hn' := b.grid.trans_le hn
  obtain ⟨_,hsm,_⟩ := smooth_crt t ht hK
  have h₁ := screen_price q b he he' hT.1 n
    b.vol
  rw [mul_div_assoc]
  refine (flags (q.selLarge n (cover t) J j) (fun _ => filter_subset _ _)
    (q.selPrice_pos b.pos).le ?_ hr hJ).trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  intro I hi' hI
  have h₂ : ((r^4:ℕ):ℝ)^600 ≤ t := by rw [Nat.cast_pow,← pow_mul]; exact hrt
  have h₃ : r^5 ≤ (r^4)^600 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by omega) (by decide)
  exact q.screen_hit_count hn' hsm b.pos (fun _ hP => (hp _ hP).1) j hi'
    (screen_crt q b.pos ht ht' hK hs h₂ hp I hi' (hI.trans h₃)) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end
end Sixteen.Mobile

end
