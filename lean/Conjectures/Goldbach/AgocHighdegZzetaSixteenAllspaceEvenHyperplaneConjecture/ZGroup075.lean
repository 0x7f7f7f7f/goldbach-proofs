import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup073
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup074

-- SPDX-License-Identifier: Apache-2.0

section
-- BandsPlan
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable {p : ProductData} {x y w a b r : ℝ}

/-- Volume and moment inequalities for two different rays, where the larger
local score is at least x and conductors have size at most X^(w/2). -/
structure CrossOrder (w r : ℝ) (s : ℕ) : Prop where
  pos : 0 < w
  room : 2*((s:ℝ)+1)*w < 1
  saving : 1 < ((s:ℝ)+2)*r

def Budget (x w : ℝ) := ∃ (s : ℕ) (r : ℝ), CrossOrder w r s ∧ 0 < r ∧ r^3 < x

lemma budget_small (ha : 0 < a) (hb : a ≤ 1/25)
    (hx : (5*a)^3 < x) : Budget x (9/4*a) := by
  let j := ⌊1/(5*a)⌋₊
  have h₀ : 1 ≤ j := Nat.le_floor (by
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith only [hb])
  have h₁ : (j:ℝ)*(5*a) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h₂ : 1 < ((j:ℝ)+1)*(5*a) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  refine ⟨j-1,5*a,⟨by positivity,?_,?_⟩,by positivity,hx⟩
  · rw [Nat.cast_sub h₀,Nat.cast_one]
    linarith only [h₁]
  rw [Nat.cast_sub h₀,Nat.cast_one]
  linarith only [h₂]

lemma early_order (ha : 0 < a) (hb : a ≤ 1/25) : Budget a (9/4*a) := by
  refine budget_small ha hb ?_
  have h := pow_le_pow_left₀ ha.le hb 2
  linarith only [mul_le_mul_of_nonneg_left h ha.le,ha]

lemma medium_order (ha : 0 < a) (hb : a ≤ p.waste) : Budget ((a/2)^2) (9/4*a) := by
  have ht : a ≤ 1/1000 := hb.trans p.waist
  refine budget_small ha (by linarith only [ht]) ?_
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg a),sq_pos_of_pos ha]

lemma later_order (ha : 1/8+p.θ/4 ≤ a) : Budget a (495/1000) := by
  refine ⟨0,1/2+p.θ/32,⟨by norm_num,by norm_num,by push_cast;linarith only [p.gain]⟩,
    by linarith only [p.gain],?_⟩
  linarith only [ha,p.gain,mul_le_mul_of_nonneg_left p.gl p.gain.le,
    mul_le_mul_of_nonneg_right p.gl (sq_nonneg p.θ)]

lemma middle_order (ha : 1/25 ≤ a) : Budget a (1/4-p.θ/2) := by
  refine ⟨1,34/100,⟨?_,?_,by norm_num⟩,by norm_num,?_⟩
  · linarith only [p.gl]
  · push_cast
    linarith only [p.gain]
  linarith only [ha]

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- BandsChoice
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable {p : ProductData} {x y w a b r : ℝ}

lemma label_cap (p : ProductData) (x : ℝ) (hx : 0 ≤ x) :
    p.label x ≤ (1+2*p.θ)*x := by
  unfold label
  split
  · exact le_rfl
  linarith only [mul_nonneg p.gain.le hx]

lemma pair_cap (ha : 0 ≤ x) (hb : x ≤ y) :
    p.label x+p.label y ≤ (1+2*p.θ)*(2*y) := by
  have hl : 0 ≤ 1+2*p.θ := by linarith only [p.gain]
  linarith only [p.label_cap x ha,p.label_cap y (ha.trans hb),
    mul_le_mul_of_nonneg_left hb hl]

lemma central_cap (ha : 0 ≤ x) (hb : x ≤ y)
    (hl : x ≤ 1/8-2*p.θ) (ht : y ≤ 1/8+p.θ/4) :
    p.label x + p.label y < 1/4-p.θ/2 := by
  have h₁ : x+y ≤ 1/4-7*p.θ/4 := by linarith only [hl,ht]
  have h₂ : x+y ≤ 1/4 := by linarith only [h₁,p.gain]
  linarith only [p.label_cap x ha,p.label_cap y (ha.trans hb),h₁,p.gain,
    mul_le_mul_of_nonneg_left h₂ p.gain.le]

lemma low_cap (ha : 0 < x) (hb : x ≤ y) :
    p.label x + p.label y < 9/4*y := by
  have he := p.theta_tiny
  linarith only [pair_cap (p:=p) ha.le hb,ha.trans_le hb,
    mul_le_mul_of_nonneg_right he (ha.trans_le hb).le]

/-- The smaller divisor cutoff has a strict margin except for the case
where the high-conductor estimate covers the rest. -/
theorem order_cases (p : ProductData) (ha : 0 < x) (hb : x ≤ y) :
    (∃ w, Budget y w ∧ (p.label x+p.label y < w ∨ w = 495/1000)) ∨
      p.critical x ∧ p.critical y := by
  rcases le_total y (1/25) with h|h
  · exact Or.inl ⟨_,early_order (ha.trans_le hb) h,Or.inl (low_cap ha hb)⟩
  rcases le_total (1/8+p.θ/4) y with ht|ht
  · exact Or.inl ⟨_,later_order ht,Or.inr rfl⟩
  rcases le_total x (1/8-2*p.θ) with hl|hl
  · exact Or.inl ⟨_,middle_order (p:=p) h,Or.inl (central_cap ha.le hb hl ht)⟩
  exact Or.inr ⟨⟨hl,hb.trans ht⟩,⟨hl.trans hb,ht⟩⟩

lemma pivot_ready (ha : p.critical x) (hb : p.critical y) :
    p.label x+p.label y < 495/1000 ∧
    Budget (1/8+p.θ/2) (495/1000) ∧ 1 < 3*(37/100:ℝ) ∧
    (37/100:ℝ)^3 < 8/100 := by
  have hx : 0 ≤ x := by linarith only [ha.1,p.theta_tiny]
  have hy : 0 ≤ y := by linarith only [hb.1,p.theta_tiny]
  refine ⟨?_,later_order (p:=p) (by linarith only [p.gain]),by norm_num,by norm_num⟩
  have hi : x+y ≤ 1/3 := by linarith only [ha.2,hb.2,p.theta_tiny]
  linarith only [p.label_cap x hx,p.label_cap y hy,hi,p.theta_tiny,
    mul_le_mul_of_nonneg_left hi p.gain.le]

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- MicroChain
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Sixteen.Screen. Original credits include @zhengjieji, Seven,
   Part 027 (108bb05fa) and the conductor 20 community proof (d6fe13e96).
   https://github.com/CGandGameEngineLearner/goldbach-proofs -/

open Seven Real Finset CMGold NumberField Filter
open scoped Classical BigOperators ComplexConjugate
namespace Sixteen.Mobile
noncomputable section
open Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window

variable {J : Finset (Ideal O)} {t : ℝ}

lemma power_log40 :
    ∀ᶠ t : ℝ in atTop, (Real.log t)^40 ≤ t := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop 40 (by norm_num : (0:ℝ)<1)).bound
      (by norm_num : (0:ℝ)<1)] with t ht h
  rw [show (40:ℝ) = (40:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_one,one_mul,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (Real.log t)^40),
    Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t)] at h
  exact h

set_option maxRecDepth 16384 in
lemma layer_budget40 {L : ℕ} (hl : 100 ≤ L) (ht : 1 ≤ t)
    (h : (L:ℝ)^1000 ≤ (Real.log t)^40) :
    100 ≤ screenRadius L ∧ (screenRadius L : ℝ)^2400 ≤ t := by
  have hL : 100 ≤ (L:ℝ) := by exact_mod_cast hl
  have h₁ : exp (L:ℝ) ≤ (screenRadius L:ℝ) := Nat.le_ceil _
  have h₂ : (screenRadius L:ℝ) ≤ exp ((L:ℝ)+1) := by
    have he := Real.add_one_le_exp 1
    have he' := Real.add_one_le_exp L
    rw [Real.exp_add]
    refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
    nlinarith only [he,he',hL,exp_pos (L:ℝ)]
  refine ⟨by exact_mod_cast (show (100:ℝ) ≤ screenRadius L by
    linarith [Real.add_one_le_exp (L:ℝ)]),?_⟩
  have h₃ : 2400*((L:ℝ)+1) ≤ (L:ℝ)^25 := by
    have h₄ : (4800:ℝ) ≤ (L:ℝ)^2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 2)
    refine (show 2400*((L:ℝ)+1) ≤ 4800*L by linarith).trans ?_
    refine (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have h₄ : 2400*((L:ℝ)+1) ≤ log t := by
    apply h₃.trans
    apply le_of_not_gt
    intro he
    have hu := pow_lt_pow_left₀ he (Real.log_nonneg ht) (by decide : (40:ℕ) ≠ 0)
    rw [← pow_mul, show (25:ℕ)*40=1000 by decide] at hu
    exact (lt_irrefl (log t ^ 40)) (lt_of_lt_of_le hu h)
  refine (pow_le_pow_left₀ (by positivity) h₂ 2400).trans ?_
  rw [← Real.exp_nat_mul,← Real.le_log_iff_exp_le (by linarith : 0<t)]
  push_cast at h₄ ⊢
  linarith only [h₄]

private lemma prior_large40 {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {c : ℝ} (hc : ∀ P ∈ J, log (Ideal.absNorm P) ≤ c) :
    ∀ᶠ N : ℕ in atTop, prior J (f N) = J := by
  filter_upwards [hf.eventually (eventually_gt_atTop c)] with N h
  exact prefix_eq_full (fun P hP => (hc P hP).trans_lt h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem screen_telescope [Reach] :
    ∃ Lstar : ℕ, ∀ (m : ℕ) (z : O) {ε δ : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ →
      ∀ (c C : ℝ), ∀ᶠ t : ℝ in atTop, ∀ L₀ ≥ Lstar,
      ∀ (q : FiberShell m z ε δ c C t) (b : Scope q) {n : ℕ} [Fintype (Γ n)], b.n ≤ n →
      ∀ (j : Fin 4) (J : Finset (Ideal O)) {H : ℝ}, 0 < H → ∀ (g : Γ n → ℂ),
      (∀ P ∈ J, Prime P ∧ (L₀:ℝ)^1000 ≤ log (Ideal.absNorm P) ∧
        log (Ideal.absNorm P) ≤ (log t)^40 ∧ P ∉ q.selFixed) →
      (∀ L ≥ L₀, (screenLayer J L).Nonempty →
        ScreenTest q n t (screenRadius L) j (screenLayer J L) H g) →
      |(∑ x,q.selMask n (cover t) J j x*‖g x‖^2) -
        primeDensity J*(∑ x,q.selMask n (cover t) ∅ j x*‖g x‖^2)| ≤
        primeDensity J*(100*H*totalMass (q.F n)*q.density*exp (-9*L₀)) := by
  obtain ⟨Lstar,hstar⟩ := eventually_atTop.mp prefix_bound
  refine ⟨max 100 Lstar,?_⟩
  intro m z ε δ he he' hδ c C
  filter_upwards [screen_single m z he he' hδ c C,power_log40,eventually_ge_atTop (1:ℝ),
    scaleT_log] with t hu hlog ht hT L₀ hl₀ q b n inst hn j J H hH g hJ hg
  let D := H*totalMass (q.F n)*q.density
  have hM : 0 ≤ totalMass (q.F n) := by
    let _ : Finite (Γ b.n) := b.finite
    let _ : Fintype (Γ b.n) := Fintype.ofFinite _
    rw [q.F_mass,← q.F_mass (n := b.n)]
    exact le_trans (mul_nonneg (mul_nonneg (by norm_num) (q.density_pos hT.1).le)
      (Nat.cast_nonneg _)) (q.F_mass_lower hT.1 he he' b.level b.size)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hH.le hM) (q.density_pos hT.1).le
  let f (I : Finset (Ideal O)) := ∑ x,q.selMask n (cover t) I j x*‖g x‖^2
  have hp (P) (hP : P ∈ J) := (hJ P hP).1
  have h₁ (P) (hP : P ∈ J) := (hJ P hP).2.2.1
  have hseq : Tendsto (fun N : ℕ => (N:ℝ)^1000) atTop atTop :=
    (tendsto_pow_atTop (by decide : 1000 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hseq'' : ∀ᶠ N : ℕ in atTop,screenPrefix J N = J := prior_large40 hseq h₁
  obtain ⟨N,hN,hfull⟩ := ((eventually_ge_atTop L₀).and hseq'').exists
  have h₀ : screenPrefix J L₀ = ∅ := prefix_eq_empty (fun P hP => (hJ P hP).2.1)
  have hw (L) (hL : L₀ ≤ L) := hstar L (by omega) J hp
  rw [show 100*H*totalMass (q.F n)*q.density=100*D by unfold D; ring]
  refine layer_accumulate hD f hp h₀ hN hfull ?_ ?_
  · intro L hL
    exact (Real.exp_le_exp.mpr (by linarith only [hw L hL])).trans
      (density_lower (fun P hP => hp P (mem_filter.mp hP).1))
  · intro L hL hne
    have h₃ : (L:ℝ)^1000 ≤ (log t)^40 := strip_lower hne h₁
    obtain ⟨hr,hrt⟩ := layer_budget40 (by omega) ht h₃
    let r := screenRadius L
    have hp' (P) (hP : P ∈ screenPrefix J L ∪ screenLayer J L) :
        Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed := by
      rw [← prefix_succ] at hP
      have h₄ := hJ P (mem_filter.mp hP).1
      exact ⟨h₄.1,(Real.log_le_iff_le_exp (Nat.cast_pos.mpr (absNorm_pos h₄.1.ne_zero))).mp
        (h₄.2.2.1.trans hlog),h₄.2.2.2⟩
    have h₄ : (∑ P ∈ screenPrefix J L ∪ screenLayer J L,1/(Ideal.absNorm P:ℝ)) ≤
        (r:ℝ)^8 := by
      rw [← prefix_succ]
      have h₅ : exp L ≤ (r:ℝ) := Nat.le_ceil _
      refine (hw L hL).trans ((show (L:ℝ)/2 ≤ r by linarith [Real.add_one_le_exp L]).trans ?_)
      exact le_self_pow₀ (by linarith [Real.add_one_le_exp L]) (by decide)
    rw [prefix_succ,show 20*D=20*H*totalMass (q.F n)*q.density by unfold D; ring]
    exact hu q b hn hr hrt (prefix_disjoint J L) hp' h₄ j hH g (hg L hL hne)


end
end Sixteen.Mobile

end

section
-- MicroUnit
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


/-- A translated square of units. The outer multiplier may vary with
the sample. Its residue can be cancelled for each fixed vertical unit. -/
def action (m : ℕ) (t : ℝ) (z : O) (v : Oˣ)
    (i : ↥(unitSquare m (scaleT t))) :=
  z * ((unitScale m i.val:O) * (v:O) - 1)

omit [Fintype (Γ n)] in
lemma action_prob {P : Ideal O} (hz : z ≠ 0) (hY : nrm z ≤ Y)
    (hp : Prime P) (hn : P ∉ frozenFactors (freezeStep Y)) (hg : ¬slowCycles Y P)
    (v : Oˣ) (b : SelField P) :
    prob (fun i => selRes P (action (freezeStep Y) t z v i) = b) ≤
      exp (-sqrt (log (Ideal.absNorm P))) + 1/((unitRadius (freezeStep Y) (scaleT t):ℝ)+1) := by
  let m := freezeStep Y
  let U := unitSquare m (scaleT t)
  let cls (i : U) := selRes P (action m t z v i) = b
  by_cases h : ∃ i : U, cls i
  · obtain ⟨j,hj⟩ := h
    let d (i : ℤ × ℤ) := Ideal.Quotient.mk P (unitScale m i:O)
    have h₁ (i : U) (hi : cls i) : d i.val = d j.val := by
      have h₂ := (selRes_eq hp _ _).mp (hi.trans hj.symm)
      have h₃ : z * (((unitScale m i.val:O) - (unitScale m j.val:O)) * (v:O)) ∈ P := by
        convert h₂ using 1
        unfold action
        ring
      have h₄ := ((Ideal.isPrime_of_prime hp).mem_or_mem h₃).resolve_left
        (fun h => hn (frozenFactor_of_mem hz hY hp h))
      exact Ideal.Quotient.eq.mpr (((Ideal.isPrime_of_prime hp).mem_or_mem h₄).resolve_right
        (fun hv => (Ideal.isPrime_of_prime hp).ne_top (Ideal.eq_top_of_isUnit_mem _ hv v.isUnit)))
    refine (prob_mono (q:=fun i : U => d i.val = d j.val) h₁).trans ?_
    have h₅ := unitIndices_good hp hn hg (unitRadius m (scaleT t)) (d j.val)
    rw [prob,Fintype.expect_eq_sum_div_card,Fintype.card_coe]
    rw [expect_eq_sum_div_card] at h₅
    refine (le_of_eq ?_).trans h₅
    exact congrArg (fun z:ℝ => z/U.card)
      (sum_finset_coe (fun i => if d i = d j.val then (1:ℝ) else 0) U)
  push Not at h
  change prob cls ≤ _
  simp only [prob,ite_eq_right (h _),expect_const_zero]
  positivity

def points (m : ℕ) (t : ℝ) (V : Front.Batch) (z : O) (i : ((horizontal m t).pair V).I) :=
  z * (((horizontal m t).pair V).raw i-1)

lemma points_prob {P : Ideal O} (hz : z ≠ 0) (hY : nrm z ≤ Y)
    (hp : Prime P) (hn : P ∉ frozenFactors (freezeStep Y)) (hg : ¬slowCycles Y P)
    (V : Front.Batch) (b : SelField P) :
    prob (fun i => selRes P (points (freezeStep Y) t V z i) = b) ≤
      exp (-sqrt (log (Ideal.absNorm P))) + 1/((unitRadius (freezeStep Y) (scaleT t):ℝ)+1) := by
  let m := freezeStep Y
  let U := unitSquare m (scaleT t)
  change (𝔼 i : U × V.I,
    if selRes P (action m t z (V.u i.2) i.1) = b then (1:ℝ) else 0) ≤ _
  rw [← univ_product_univ,expect_product,expect_comm]
  exact expect_le univ_nonempty fun j _ => action_prob hz hY hp hn hg (V.u j) b

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroLabel
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis

variable [Reach] {q₀ : ConeSelection (freezeStep Y) z ε δ c C T h S}

def tag (m : ℕ) (t : ℝ) (V : Front.Batch) (u : E → O) (e : E) :=
  points m t V (u e)

def loud (m : ℕ) (t : ℝ) (V : Front.Batch) (u : E → O) (θ : ℝ) (f : Γ n → ℂ) :=
  ∀ χ, fiberFourier f χ ≠ 0 →
    ∃ e, 2*θ ≤ ‖fiberMultiplier (fun i => gridMap n (tag m t V u e i)) χ‖

structure Labels (q₀ : ConeSelection (freezeStep Y) z ε δ c C T h S)
    (t : ℝ) (V : Front.Batch) (u : E → O) : Prop where
  size : (Fintype.card E:ℝ) ≤ 36
  ne : ∀ e, u e ≠ 0
  norm : ∀ e, nrm (u e) ≤ Y
  on : ∀ e i, tag (freezeStep Y) t V u e i ∈ q₀.lattice
  small : ∃ B : ℝ, 0 ≤ B ∧
    (∀ e i, ht (tag (freezeStep Y) t V u e i) ≤ B) ∧ t*B ≤ (cover t:ℝ)/2

def Radius (Y : ℕ) (t : ℝ) :=
  ∀ r : ℕ, 100 ≤ (r:ℝ) → (r:ℝ)^2400 ≤ t →
    1/((unitRadius (freezeStep Y) (scaleT t):ℝ)+1) ≤ 1/(2*(r:ℝ)^40026)

omit [Reach] in
lemma radius (Y : ℕ) : ∀ᶠ t : ℝ in atTop, Radius Y t := by
  filter_upwards [radius_budget (freezeStep_pos Y)] with t h r hr ht
  exact (h hr ht).2

set_option maxHeartbeats 700000 in
lemma Labels.test (h : Labels q₀ t V u) (hl : loud (freezeStep Y) t V u θ f)
    (hs : Window.Fits k θ L)
    (ht : (screenRadius L:ℝ)^2400 ≤ t) (hr : Radius Y t) (hJ : J ⊆ micro Y N)
    (ha : Mobile.Prepared q₀ n t (screenRadius L) H f) (j : Fin 4) :
    Mobile.ScreenTest q₀ n t (screenRadius L) j (screenLayer J L) H f := by
  let r := screenRadius L
  obtain ⟨_,hh,hc,hθ,hθ',hp,hA⟩ := hs
  have h₀ : 100 ≤ (r:ℝ) := by linarith only [hh]
  have h₁ : 0 < (r:ℝ) := by linarith only [h₀]
  let _ : NeZero (screenRadius L) := ⟨(Nat.cast_pos.mp h₁).ne'⟩
  obtain ⟨B,hB,hU,hb⟩ := h.small
  have he := hr r h₀ ht
  have h₂ : (r:ℝ)^126 ≤ t := (pow_le_pow_right₀
    (by linarith only [h₀] : 1 ≤ (r:ℝ)) (by decide : 126 ≤ 2400)).trans ht
  refine Mobile.screen_ready q₀ (tag (freezeStep Y) t V u) f _ hh hc h.size hθ hθ' hl
    ?_ ?_ h.on hB hU ((mul_le_mul_of_nonneg_right h₂ hB).trans hb) ha j
  · exact (mul_le_mul_of_nonneg_left h.size (by positivity)).trans
      (hA J (fun _ hP => first_prime _ _ _ (hJ hP)))
  intro P hP e b
  obtain ⟨hpr,_,_,hfr,hg⟩ := first_fact (hJ (strip_mem.mp hP).1)
  refine (points_prob (h.ne e) (h.norm e) hpr hfr hg.2 V b).trans
    ((add_le_add (hp J P hP) he).trans_eq ?_)
  change 1/(2*(r:ℝ)^40026) + 1/(2*(r:ℝ)^40026) = 1/(r:ℝ)^40026
  field_simp
  ring

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroVerdict
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis

variable [Reach]
def eligible (q₀ : ConeSelection (freezeStep Y) z ε δ c C T h S) (t : ℝ)
    (k : ℕ) (θ H : ℝ) (f : Γ n → ℂ) :=
  (∃ (E : Type) (_ : Fintype E) (V : Front.Batch) (u : E → O),
    Labels q₀ t V u ∧ loud (freezeStep Y) t V u θ f) ∧
  ∀ r ≥ k, (r:ℝ)^2400 ≤ t → Mobile.Prepared q₀ n t r H f

variable {q₀ : ConeSelection (freezeStep Y) z ε δ c C T h ∅}

omit [Reach] in
lemma clean_row {P : Ideal O} (h : P ∈ micro Y N) : P ∉ q₀.selFixed := by
  intro ha
  rcases mem_union.mp ha with ha|ha
  · exact (first_fact h).2.2.2.1 ha
  obtain ⟨⟨i,j⟩,_ ,_⟩ := mem_image.mp ha
  exact notMem_empty _ (q₀.hD i.property)

def massAt (q : ConeSelection m z ε δ c C T h S)
    (t : ℝ) (J : Finset (Ideal O)) (j : Fin 4) (f : Γ n → ℂ) :=
  ∑ x, q.selMask n (cover t) J j x * ‖f x‖^2

def Correct (q₀ : ConeSelection (freezeStep Y) z ε δ c C T h S)
    (t : ℝ) (n k L₀ : ℕ) [Fintype (Γ n)] (θ : ℝ) :=
  ∀ {J N} {H : ℝ}, 0 < H → J ⊆ micro Y N →
    ((L₀:ℝ)^1000 ≤ log Y) → log N ≤ (log t)^40 →
    ∀ (f : Γ n → ℂ) (j : Fin 4), eligible q₀ t k θ H f →
    |massAt q₀ t J j f - primeDensity J * massAt q₀ t ∅ j f| ≤
      primeDensity J*(100*H*totalMass (q₀.F n)*q₀.density*exp (-9*L₀))

lemma eligible.test {P : ConeSelection (freezeStep Y) z ε δ c C T h S}
    (ha : eligible P t k θ H f) (hs : Window.Fits k θ L)
    (ht : (screenRadius L:ℝ)^2400 ≤ t) (hr : Radius Y t) (hJ : J ⊆ micro Y N)
    (j : Fin 4) :
    Mobile.ScreenTest P n t (screenRadius L) j (screenLayer J L) H f := by
  obtain ⟨⟨E,hE,V,u,hu,hl⟩,hp⟩ := ha
  let _ : Fintype E := hE
  exact hu.test hl hs ht hr hJ (hp _ hs.1 ht) j

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroPass
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis
variable [Reach]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem correct (k : ℕ) (hθ : 0 < θ) :
    ∀ᶠ L₀ : ℕ in atTop, ∀ Y : ℕ, 0 < Y → ∀ (z : O) {ε δ : ℝ}, 0 < ε →
      ε ≤ 1/1000 → 0 < δ → ∀ (c C : ℝ), ∀ᶠ t : ℝ in atTop,
      ∀ (P : FiberShell (freezeStep Y) z ε δ c C t) (b : Scope P)
        {n : ℕ} [Fintype (Γ n)], b.n ≤ n → Correct P t n k L₀ θ := by
  obtain ⟨Lstar,h⟩ := Mobile.screen_telescope
  obtain ⟨L₁,h₁⟩ := eventually_atTop.mp (Window.fits_eventually k hθ)
  filter_upwards [eventually_ge_atTop Lstar,eventually_ge_atTop L₁,eventually_ge_atTop 100]
    with L₀ hl hl' hl'' Y hY z ε δ he he' hd c C
  filter_upwards [h (freezeStep Y) z he he' hd c C,radius Y,eventually_ge_atTop (1:ℝ)]
    with t hh hr ht P b n inst hn J N H hH ha h₀ hN f j hf
  have hu (p : Ideal O) (hp : p ∈ J) : log p.absNorm ≤ (log t)^40 := by
    obtain ⟨hp',_,hx,_⟩ := first_fact (ha hp)
    exact (Real.log_le_log (Nat.cast_pos.mpr (absNorm_pos hp'.ne_zero))
      (Nat.cast_le.mpr hx)).trans hN
  apply hh L₀ hl P b hn j J hH f
  · intro p hp
    obtain ⟨hp',hx,_⟩ := first_fact (ha hp)
    refine ⟨hp',h₀.trans (Real.log_le_log (Nat.cast_pos.mpr hY)
      (Nat.cast_le.mpr hx.le)),hu p hp,clean_row (ha hp)⟩
  intro L hL hne
  have hx := (Mobile.layer_budget40 (hl''.trans hL) ht (strip_lower hne hu)).2
  exact hf.test (h₁ L (hl'.trans hL)) hx hr ha j

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroRadical
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Brun
variable {I P : Ideal O} {x : O}

lemma unit_ratio_eq {R S : Type*} [CommRing R] [CommRing S] [Finite R] [Finite S]
    (g : R →+* S) (hs : Function.Surjective g)
    (hl : ∀ a, IsUnit (g a) → IsUnit a) :
    Nat.card Rˣ * Nat.card S = Nat.card Sˣ * Nat.card R := by
  apply le_antisymm (unit_ratio g hs)
  choose s ht using hs
  let v (a : Sˣ × R) : R := s a.1 + (a.2-s (g a.2))
  have hv (a : Sˣ × R) : g (v a) = a.1 := by
    simp [v,ht]
  have hu (a : Sˣ × R) : IsUnit (v a) :=
    hl _ (by rw [hv]; exact a.1.isUnit)
  let p (a : Sˣ × R) : Rˣ × S := ((hu a).unit, g a.2)
  have hp : Function.Injective p := by
    rintro ⟨u,x⟩ ⟨w,y⟩ he
    have h₁ : g x = g y := congrArg Prod.snd he
    have h₂ : v (u,x) = v (w,y) := congrArg Units.val (congrArg Prod.fst he)
    have h₃ : u = w :=
      Units.ext ((hv (u,x)).symm.trans ((congrArg g h₂).trans (hv (w,y))))
    subst w
    simp only [v,h₁,add_right_inj,sub_left_inj] at h₂
    rw [h₂]
  rw [← Nat.card_prod,← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ hp

lemma unit_avoids (hx : IsUnit (Ideal.Quotient.mk I x)) (hp : Prime P) (hle : I ≤ P) :
    x ∉ P := by
  intro h
  let _ : P.IsPrime := Ideal.isPrime_of_prime hp
  have hu : IsUnit (Ideal.Quotient.mk P x) := hx.map (Ideal.Quotient.factor hle)
  exact hu.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr h)

lemma unit_of_avoids (hi : I ≠ 0)
    (h : ∀ P : Ideal O, Prime P → I ≤ P → x ∉ P) : IsUnit (Ideal.Quotient.mk I x) := by
  have hs : I ⊔ Ideal.span {x} = ⊤ := by
    by_contra he
    obtain ⟨P,hP,h₁⟩ := Ideal.exists_le_maximal _ he
    obtain ⟨h₂,h₃⟩ := sup_le_iff.mp h₁
    have hp : P ≠ ⊥ := fun h₀ => hi (le_bot_iff.mp (h₂.trans_eq h₀))
    exact h P (Ideal.prime_of_isPrime hp hP.isPrime) h₂ (h₃ (Ideal.subset_span (by simp)))
  have h₁ : (1:O) ∈ I ⊔ Ideal.span {x} := by simp [hs]
  obtain ⟨a,ha,b,hb,h₀⟩ := Submodule.mem_sup.mp h₁
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have he := congrArg (Ideal.Quotient.mk I) h₀
  rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add,map_mul,map_one] at he
  exact IsUnit.of_mul_eq_one _ he

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroTotient
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Brun Synthesis
variable {I P : Ideal O}

lemma prod_phi (hp : ∀ P ∈ A, Prime P) :
    phi (∏ P ∈ A, P) = primeDensity A * (∏ P ∈ A,P).absNorm := by
  rw [phi,primeDensity,rad_units hp,map_prod,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun P hP => ?_
  have hpos := absNorm_pos (hp P hP).ne_zero
  rw [Nat.cast_sub hpos,Nat.cast_one,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]

lemma phi_exact (hi : I ≠ 0) (hp : ∀ P ∈ A, Prime P)
    (hc : ∀ P : Ideal O, Prime P → (I ≤ P ↔ P ∈ A)) :
    phi I = primeDensity A * I.absNorm := by
  let J := ∏ P ∈ A,P
  have hj : J ≠ 0 := prod_ne_zero_iff.mpr fun P h => (hp P h).ne_zero
  have hle : I ≤ J := by
    rw [show J = _ from rad_eq hp]
    exact le_iInf fun p => (hc p (hp _ p.property)).mpr p.property
  let _ := finite_res hi
  let _ := finite_res hj
  have hl (a : O ⧸ I) (hu : IsUnit (Ideal.Quotient.factor hle a)) : IsUnit a := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply unit_of_avoids hi
    intro P hh hx
    have he : J ≤ P := by
      rw [show J = _ from rad_eq hp]
      exact iInf_le _ (⟨P,(hc P hh).mp hx⟩ : A)
    exact unit_avoids (x:=b) (I:=J) hu hh he
  have hs := unit_ratio_eq _ (Ideal.Quotient.factor_surjective hle) hl
  rw [←Submodule.cardQuot_apply,←Ideal.absNorm_apply,←Submodule.cardQuot_apply,
    ←Ideal.absNorm_apply] at hs
  have hh : phi I * J.absNorm = phi J * I.absNorm := by unfold phi; exact_mod_cast hs
  apply mul_right_cancel₀ (Nat.cast_pos.mpr (absNorm_pos hj) : 0 < (J.absNorm:ℝ)).ne'
  rw [hh,show phi J = _ from prod_phi hp,mul_right_comm]

def factors (m N : ℕ) (I : Ideal O) := (fresh m N).filter fun P => I ≤ P

lemma factors_sub (m N : ℕ) (I : Ideal O) : factors m N I ⊆ fresh m N :=
  filter_subset _ _

lemma factors_prime (m N : ℕ) (I : Ideal O) : ∀ P ∈ factors m N I, Prime P :=
  fun P h => fresh_prime m N P (factors_sub _ _ _ h)

lemma factors_all (hi : I ≠ 0) (hj : I ≤ frozenLevel m) (hn : I.absNorm ≤ N)
    (P : Ideal O) (hp : Prime P) :
    I ≤ P ↔ P ∈ factors m N I ∪ frozenFactors m := by
  constructor
  · intro h
    by_cases he : P ∈ frozenFactors m
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨selPrimes_mem.mpr
      ⟨hp,(absNorm_le_of_dvd hi (Ideal.dvd_iff_le.mpr h)).trans hn⟩,he⟩,h⟩)
  intro h
  rcases mem_union.mp h with h|h
  · exact (mem_filter.mp h).2
  apply hj.trans
  rw [frozenLevel,rad_eq (fun _ hx => frozenFactor_prime hx)]
  exact iInf_le _ (⟨P,h⟩ : ↥(frozenFactors m))

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroFraction
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}
variable {U₀ : Finset (Ideal O)}

open Brun Synthesis Fixed
variable {I : Ideal O} {v : ℝ} {x : O}

lemma divide {U W : Finset (Ideal O)} (h : U ⊆ W) :
    primeDensity U * primeDensity (W \ U) = primeDensity W := by
  rw [primeDensity,primeDensity,←prod_union (by exact disjoint_sdiff_self_right),
    union_sdiff_of_subset h]
  rfl

lemma portion (hA : ∀ P ∈ A, Prime P) (hJ : J ⊆ A) (h : primeDensity J ≤ v*primeDensity A)
    (hU : U₀ ⊆ A) :
    primeDensity (U₀ ∩ J) ≤ v*primeDensity U₀ := by
  have hsub : U₀ \ (U₀ ∩ J) ⊆ A \ J := by
    intro P hp
    obtain ⟨hu,h⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨hU hu,fun h₁ => h (mem_inter.mpr ⟨hu,h₁⟩)⟩
  have hp : ∀ P ∈ A \ J, Prime P := fun P hP => hA P (mem_sdiff.mp hP).1
  have h₁ := primeDensity_pos (fun P hP => hA P (hJ hP))
  have h₂ := primeDensity_pos hp
  have h₃ : 1 ≤ v * primeDensity (A \ J) := by
    apply le_of_mul_le_mul_left _ h₁
    rw [mul_one,mul_left_comm,divide hJ]
    exact h
  have h₄ := Fourth.density_anti hp hsub
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_left (zero_le_one.trans h₃) h₂
  have hh := h₃.trans (mul_le_mul_of_nonneg_left h₄ hv)
  have he := primeDensity_pos (A:=U₀ ∩ J) (fun P hP => hA P (hU (mem_inter.mp hP).1))
  have ht := mul_le_mul_of_nonneg_left hh he.le
  rwa [mul_one,mul_left_comm,divide inter_subset_left] at ht

def relevant (Y N : ℕ) (I : Ideal O) :=
  factors (freezeStep Y) N I ∩ micro Y N

lemma relevant_inside {P : Ideal O} (h : P ∈ relevant Y N I) : I ≤ P :=
  (mem_filter.mp (mem_inter.mp h).1).2

lemma relevant_cost (I : Ideal O)
    (h : primeDensity (micro Y N) ≤ v*primeDensity (fresh (freezeStep Y) N)) :
    primeDensity (relevant Y N I) ≤ v*primeDensity (factors (freezeStep Y) N I) :=
  portion (fresh_prime _ _) (filter_subset _ _) h (factors_sub _ _ I)

lemma price_lifts [Fintype (O ⧸ I)] (hi : I ≠ 0) (hj : I ≤ frozenLevel m)
    (hn : I.absNorm ≤ N) (hx : IsUnit (Ideal.Quotient.mk (frozenLevel m) x)) :
    primeDensity (factors m N I) * I.absNorm =
      ((lifts hj (Ideal.Quotient.mk (frozenLevel m) x)).card:ℝ) * (frozenLevel m).absNorm := by
  have h₁ := factors_prime m N I
  have h₂ : ∀ P ∈ frozenFactors m, Prime P := fun _ hp => frozenFactor_prime hp
  have hd := (fresh_disjoint m N).mono_left (factors_sub m N I)
  have ht := phi_exact hi (A:=factors m N I ∪ frozenFactors m)
    (fun P hp => (mem_union.mp hp).elim (h₁ P) (h₂ P)) (factors_all hi hj hn)
  have hw : primeDensity (factors m N I ∪ frozenFactors m) =
      primeDensity (factors m N I) * primeDensity (frozenFactors m) := prod_union hd
  let _ := finite_res (frozenLevel_ne m)
  let _ := Fintype.ofFinite (O ⧸ frozenLevel m)
  have he := lift_count hj hx
  have hh : phi (frozenLevel m) = primeDensity (frozenFactors m) * (frozenLevel m).absNorm := prod_phi h₂
  rw [ht,hw,hh] at he
  apply mul_left_cancel₀ (primeDensity_pos h₂).ne'
  linear_combination -he

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroMasks
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project Placement

def moveBy {G : Type} [AddCommGroup G] (b : G) (f : G → ℂ) (x : G) := f (x+b)

lemma energy_move {G : Type} [AddCommGroup G] [Fintype G] (b : G)
    (X : G → ℝ) (f : G → ℂ) : Synthesis.energy X (moveBy b f) =
      Synthesis.energy (fun x => X (x-b)) f := by
  symm
  refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun x => ?_
  simp [moveBy]

lemma volume_move {G : Type} [AddCommGroup G] [Fintype G] (b : G) (f : G → ℂ) :
    sqVol (moveBy b f) = sqVol f := Equiv.sum_comp (Equiv.addRight b) (fun x => ‖f x‖^2)

lemma avoid_indicator (J : Finset (Ideal O)) (x : O) :
    Project.avoid J x = if ∀ P ∈ J, x ∉ P then 1 else 0 := by
  unfold Project.avoid
  split
  next h => exact prod_eq_one fun p hp => by simp [h p hp]
  next h =>
    push Not at h
    obtain ⟨P,hP,h⟩ := h
    exact prod_eq_zero hP (by simp [h])

lemma shield_bounds (J : Finset (Ideal O)) (x : O) (v : Γ n) :
    shield J x v ∈ Set.Icc (0:ℝ) 1 := by
  rw [shield,avoid_indicator]
  split <;> simp

lemma mask_bounds {d : ℕ} (hn : h+4*d<n)
    (J : Finset (Ideal O)) (i : Fin 4) (v : Γ n) :
    q.selMask n d J i v ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨q.selMask_nonneg n d J i v,?_⟩
  by_cases he : q.selMask n d J i v = 0
  · exact he.trans_le zero_le_one
  unfold selMask liftWeights at he
  obtain ⟨x,hx,h₀⟩ := exists_ne_zero_of_sum_ne_zero he
  by_cases hv : gridMap n x = v
  · rw [← hv,q.selMask_val hn J i hx]
    split <;> simp
  exact (h₀ (ite_eq_right hv)).elim

lemma slide_lift {x : O} {e : ConeIndex} {d : ℕ} (hx : x ∈ slideCell h d e)
    (hj : d ≤ j) (hn : h+2*j ≤ n) :
    lift (gridMap n x - gridMap n (origin e h j)) = x - origin e h j := by
  rw [← map_sub]
  apply lift_grid
  rw [cube_mem]
  intro i
  rw [coord_sub,coord_origin]
  have := slideCell_mem.mp hx i
  omega

lemma center_match {q : ConeSelection m 0 ε δ c C T h S} {d : ℕ} (hn : h+4*d<n)
    (hj : d ≤ j) (hs : h+2*j ≤ n) (J : Finset (Ideal O)) {v : Γ n}
    (hv : v ∈ q.selCenters d n) :
    shield J (origin q.n h j+q.b₀) (v-gridMap n (origin q.n h j)) =
      q.selMask n d J 0 v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have hx' := (mem_filter.mp hx).1
  have ht : x ∈ slideCell h (d+d) q.n := by
    refine slideCell_mem.mpr fun i => ?_
    have := slideCell_mem.mp hx' i
    omega
  rw [shield,slide_lift hx' hj hs,← add_assoc,sub_add_cancel,avoid_indicator,q.selMask_val hn J 0 ht]
  simp only [shiftedPosition,zero_mul,add_zero]

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroMove
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project Placement
variable [Reach] {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}

lemma compare_mass {X : Γ n → ℝ} (hn : h+4*cover t<n)
    (hx : ∀ x, X x ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ x ∈ q.selCenters (cover t) n, X x = q.selMask n (cover t) J 0 x)
    (hp : Mobile.Prepared q n t r H f) :
    |Synthesis.energy X f - massAt q t J 0 f| ≤
      H*totalMass (q.F n)*q.density/(r:ℝ)^20 := by
  obtain ⟨f',hf',_,he,_⟩ := hp
  unfold Synthesis.energy massAt
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans he)
  intro x _
  by_cases h : x ∈ q.selCenters (cover t) n
  · rw [hm x h,sub_self,abs_zero]
    positivity
  have h₀ : f' x = 0 := by
    simpa only [map_zero,add_zero] using
      hf' x h 0 q.lattice.zero_mem (by rw [ht_zero]; positivity)
  rw [h₀,sub_zero,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖f x‖)]
  refine mul_le_of_le_one_left (sq_nonneg _) (abs_le.mpr ?_)
  obtain ⟨hl,hu⟩ := hx x
  obtain ⟨ha,hb⟩ := mask_bounds (q:=q) hn J 0 x
  constructor <;> linarith only [hl,hu,ha,hb]

def offset (q : ConeSelection m 0 ε δ c C T h S) (n j : ℕ) :=
  gridMap n (origin q.n h j)

def weightAt (q : ConeSelection m 0 ε δ c C T h S) (j : ℕ) (J : Finset (Ideal O)) :=
  shield (n:=n) J (origin q.n h j + q.b₀)

lemma compare_shield (hn : h+4*cover t<n) (hj : cover t ≤ j) (hs : h+2*j ≤ n)
    (J : Finset (Ideal O)) (hp : Mobile.Prepared q₀ n t r H f) :
    |Synthesis.energy (weightAt q₀ j J) (moveBy (offset q₀ n j) f) - massAt q₀ t J 0 f| ≤
      H*totalMass (q₀.F n)*q₀.density/(r:ℝ)^20 := by
  rw [energy_move]
  exact compare_mass hn (fun x => shield_bounds _ _ _) (fun x hx => center_match hn hj hs J hx) hp

lemma blank (hn : h+4*cover t<n) (hj : cover t ≤ j) (hs : h+2*j ≤ n)
    (hp : Mobile.Prepared q₀ n t r H f) :
    |sqVol f - massAt q₀ t ∅ 0 f| ≤ H*totalMass (q₀.F n)*q₀.density/(r:ℝ)^20 := by
  have he := compare_shield hn hj hs ∅ hp
  have hw : Synthesis.energy (weightAt q₀ j ∅) (moveBy (offset q₀ n j) f) =
      sqVol (moveBy (offset q₀ n j) f) := by
    simp [Synthesis.energy,sqVol,weightAt,shield,Project.avoid]
  rwa [hw,volume_move] at he

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroRadius
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Sieve Synthesis

lemma below_time (a : ℕ) : ∀ᶠ t : ℝ in atTop, (log t)^a ≤ t := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop (a:ℝ) (by norm_num : (0:ℝ)<1)).bound
      (by norm_num : (0:ℝ)<1)] with t ht h
  rw [Real.rpow_natCast,Real.rpow_one,one_mul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_nonneg ht) _),
    Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t)] at h
  exact h

def localDepth (t : ℝ) := (log t)^40

lemma depth_growth : Tendsto localDepth atTop atTop :=
  (tendsto_pow_atTop (by decide : 40 ≠ 0)).comp tendsto_log_atTop

lemma range_first (h : SelScale (localDepth t)) (hy : log N ≤ localDepth t)
    (hJ : J ⊆ micro Y N) : RangeInfo J (localDepth t) := by
  refine ⟨fun p hp => (first_fact (hJ hp)).1,?_,h⟩
  intro P hp
  obtain ⟨h₁,_,h₂,_⟩ := first_fact (hJ hp)
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (absNorm_pos h₁.ne_zero))).mp
    ((Real.log_le_log (Nat.cast_pos.mpr (absNorm_pos h₁.ne_zero))
      (Nat.cast_le.mpr h₂)).trans hy)

def forTail (k : ℕ) (v t : ℝ) :=
  ∃ r : ℕ, k ≤ r ∧ 0 < r ∧ (r:ℝ)^2400 ≤ t ∧
    ∀ {Y N J}, J ⊆ micro Y N → log N ≤ localDepth t → 1 ≤ (r:ℝ)^20*(v*primeDensity J)

lemma tail_exists (k : ℕ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ t : ℝ in atTop, forTail k v t := by
  filter_upwards [depth_growth.eventually selScale_eventually,
    depth_growth.eventually (eventually_ge_atTop (k:ℝ)),
    depth_growth.eventually (eventually_ge_atTop (1/v)),below_time (40*(2*2400))]
    with t hs hk he ht
  let W := localDepth t
  let r := ⌈W⌉₊
  have hW : 2 ≤ W := hs.1
  have h₁ : W ≤ (r:ℝ) := Nat.le_ceil _
  have h₂ : 1 ≤ (r:ℝ) := by linarith only [hW,h₁]
  refine ⟨r,Nat.cast_le.mp (hk.trans h₁),Nat.cast_pos.mp (by linarith only [h₂] : 0 < (r:ℝ)),
    ?_,?_⟩
  · have h₃ : (r:ℝ) ≤ W^2 := (Nat.ceil_lt_add_one
      (show 0 ≤ W by linarith only [hW])).le.trans (by nlinarith only [hW])
    rw [pow_mul,pow_mul] at ht
    exact (pow_le_pow_left₀ (by positivity) h₃ _).trans ht
  intro Y N J hJ hN
  have hr : 1 ≤ (r:ℝ)*v := (div_le_iff₀ hv).mp (he.trans h₁)
  have hd : W^4 ≤ (r:ℝ)^20*v := by
    refine (pow_le_pow_left₀ (by linarith only [hW]) h₁ 4).trans ?_
    refine (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ r^4) hr).trans ?_
    rw [←mul_assoc,←pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₂ (by decide)) hv.le
  have ha := range_first hs hN hJ
  rw [←mul_assoc]
  exact (Brun.least ha).trans
    (mul_le_mul_of_nonneg_right hd (primeDensity_pos ha.prime).le)

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroControl
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project Placement

lemma triangle {x y a b v ρ W : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hw : 0 ≤ W) (ha : |x-a| ≤ v*ρ*W)
    (hb : |y-b| ≤ v*ρ*W) (hc : |a-ρ*b| ≤ v*ρ*W) :
    |x-ρ*y| ≤ 3*v*ρ*W := by
  have ht := mul_nonneg (mul_nonneg hv hρ.1) hw
  have hd := mul_le_mul_of_nonneg_right hρ.2 ht
  have he := (mul_le_mul_of_nonneg_left hb hρ.1).trans (by simpa using hd)
  have hx : |ρ*(y-b)| ≤ v*ρ*W := by rwa [abs_mul,abs_of_nonneg hρ.1]
  rcases abs_le.mp hx with ⟨h₁,h₂⟩
  rcases abs_le.mp ha with ⟨h₃,h₄⟩
  rcases abs_le.mp hc with ⟨h₅,h₆⟩
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

variable [Reach] {v : ℝ} {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}

structure Screening (q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅)
    (n j k N : ℕ) [Fintype (Γ n)] (θ v t : ℝ) : Prop where
  good : 0 < v
  inner : h + 2*j ≤ n
  buffer : h + 4*cover t < n
  wide : cover t ≤ j
  depth : log N ≤ localDepth t
  tail : forTail k v t
  steps : ∃ L₀ : ℕ, (L₀:ℝ)^1000 ≤ log Y ∧ 100*exp (-9*L₀) ≤ v ∧ Correct q₀ t n k L₀ θ

def fundsAt (q : ConeSelection m z ε δ c C T h S) (n : ℕ) [Fintype (Γ n)] (H : ℝ) :=
  H*totalMass (q.F n)*q.density

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem Screening.cost (hs : Screening q₀ n j k N θ v t)
    (hH : 0 < H) (hJ : J ⊆ micro Y N) (hf : eligible q₀ t k θ H f) :
    |Synthesis.energy (weightAt q₀ j J) (moveBy (offset q₀ n j) f)
      - primeDensity J * sqVol f| ≤ 3*v*primeDensity J*fundsAt q₀ n H := by
  obtain ⟨L₀,hL,he,hc⟩ := hs.steps
  have hm := hc hH hJ hL hs.depth f 0 hf
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := hs.tail
  have hp := hf.2 r hr h₂
  have h₄ := h₃ hJ hs.depth
  have h₅ := fun P h => first_prime Y N P (hJ h)
  have hρ := primeDensity_pos h₅
  have hw : 0 ≤ fundsAt q₀ n H := by
    obtain ⟨_,_,hu,_⟩ := hp
    exact le_trans (sum_nonneg fun _ _ => sq_nonneg _) hu
  have hd : fundsAt q₀ n H/(r:ℝ)^20 ≤ v*primeDensity J*fundsAt q₀ n H := by
    rw [div_le_iff₀ (by positivity)]
    exact (le_mul_of_one_le_left hw h₄).trans_eq (by ring)
  refine triangle ⟨hρ.le,Fourth.density_bound h₅⟩ hs.good.le hw
    ((compare_shield hs.buffer hs.wide hs.inner J hp).trans hd)
    ((blank hs.buffer hs.wide hs.inner hp).trans hd) (hm.trans ?_)
  have hh := mul_le_mul_of_nonneg_right he (mul_nonneg hρ.le hw)
  unfold fundsAt at hh ⊢
  linarith only [hh]

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroPairCost
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project Placement
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma form_polar (X : G → ℝ) (f g : G → ℂ) :
    (form X f g).re = (Synthesis.energy X (f+g)-Synthesis.energy X (f-g))/4 := by
  have he (x : G) :
      (star (f x) * ((X x:ℂ)*g x)).re = X x * (‖f x+g x‖^2 - ‖f x-g x‖^2)/4 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply]
    simp
    ring
  simp only [form,Complex.re_sum,he,mul_sub,←sum_div,sum_sub_distrib,Synthesis.energy,
    Pi.add_apply,Pi.sub_apply]

lemma base_polar (b : G) (f g : G → ℂ) :
    (form (fun _ => 1) (moveBy b f) (moveBy b g)).re = (sqVol (f+g)-sqVol (f-g))/4 := by
  have h₁ : moveBy b f + moveBy b g = moveBy b (f+g) := rfl
  have h₂ : moveBy b f - moveBy b g = moveBy b (f-g) := rfl
  rw [form_polar,h₁,h₂,energy_move,energy_move]
  simp only [Synthesis.energy,one_mul,sqVol]

variable [Reach] {v H₁ H₂ : ℝ} {q₀ : ConeSelection (freezeStep Y) 0 ε δ c C T h ∅}
  {g : Γ n → ℂ}

theorem Screening.polar (hs : Screening q₀ n j k N θ v t)
    (h₁ : 0 < H₁) (h₂ : 0 < H₂) (hJ : J ⊆ micro Y N)
    (hf : eligible q₀ t k θ H₁ (f+g)) (hg : eligible q₀ t k θ H₂ (f-g)) :
    |(form (weightAt q₀ j J) (moveBy (offset q₀ n j) f) (moveBy (offset q₀ n j) g)).re -
     primeDensity J * (form (fun _ => 1) (moveBy (offset q₀ n j) f)
       (moveBy (offset q₀ n j) g)).re| ≤
       3*v*primeDensity J*(fundsAt q₀ n H₁+fundsAt q₀ n H₂)/4 := by
  rw [base_polar,form_polar]
  have h₃ := abs_le.mp (hs.cost h₁ hJ hf)
  have h₄ := abs_le.mp (hs.cost h₂ hJ hg)
  have ha : moveBy (offset q₀ n j) f + moveBy (offset q₀ n j) g =
      moveBy (offset q₀ n j) (f+g) := rfl
  have hb : moveBy (offset q₀ n j) f - moveBy (offset q₀ n j) g =
      moveBy (offset q₀ n j) (f-g) := rfl
  rw [ha,hb,abs_le]
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2]

end
end Sixteen.Front.Bridge.Mesh

end

section
-- MicroBlend
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Mesh
noncomputable section

open Sixteen Sixteen.ConeSelection Sixteen.WedgeGrid Sixteen.Screen Sixteen.Window Sixteen.Mobile
open Sixteen.Aux
variable {A J : Finset (Ideal O)} {m Y M T N n h j r L k : ℕ} {z : O}
  {t ε δ c C B H θ : ℝ} {S : Finset ℕ} {U V : Front.Batch}
  {E : Type} [Fintype E] [DecidableEq E] {u : E → O}
  {q : ConeSelection m z ε δ c C T h S} [Fintype (Γ n)] {f : Γ n → ℂ}


open Synthesis Project
variable {G : Type} [Fintype G] {g : Γ n → ℂ} {H₁ H₂ : ℝ} {b : Bool}

def mix (b : Bool) (f g : G → ℂ) := if b then f+g else f-g

lemma op_norm (b : Bool) (f g : G → ℂ) (x : G) :
    ‖mix b f g x‖ ≤ ‖f x‖+‖g x‖ := by
  cases b
  · exact norm_sub_le _ _
  exact norm_add_le _ _

lemma mix_sq (b : Bool) (f g : G → ℂ) :
    sqVol (mix b f g) ≤ 2*(sqVol f+sqVol g) := by
  rw [sqVol,sqVol,sqVol,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (op_norm b f g x) _).trans ?_
  linarith only [sq_nonneg (‖f x‖-‖g x‖)]

lemma mix_four (b : Bool) (f g : G → ℂ) :
    (∑ x, ‖mix b f g x‖^4) ≤ 8*((∑ x,‖f x‖^4)+(∑ x,‖g x‖^4)) := by
  rw [← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (op_norm b f g x) _).trans ?_
  have hh : (‖f x‖+‖g x‖)^2 ≤ 2*(‖f x‖^2+‖g x‖^2) :=
    by linarith only [sq_nonneg (‖f x‖-‖g x‖)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2, sq_nonneg (‖f x‖^2-‖g x‖^2)]

lemma mix_sub (b : Bool) (f g u v : G → ℂ) :
    mix b f g - mix b u v = mix b (f-u) (g-v) := by
  cases b <;> simp [mix] <;> abel

lemma prepare_pair {W p e : ℝ} (hW : 0 ≤ W*p) (he : 0 ≤ e)
    (h₁ : 0 < H₁) (h₂ : 0 < H₂) :
    2*(H₁*W*p+H₂*W*p) ≤ 4*(H₁+H₂)*W*p ∧
    8*(e*H₁^2*W*p^3+e*H₂^2*W*p^3) ≤ e*(4*(H₁+H₂))^2*W*p^3 := by
  constructor
  · linarith only [mul_nonneg (add_pos h₁ h₂).le hW]
  have hp := mul_nonneg he (mul_nonneg hW (sq_nonneg p))
  linarith only [mul_nonneg hp (sq_nonneg H₁),mul_nonneg hp (sq_nonneg H₂),
    mul_nonneg hp (mul_pos h₁ h₂).le]

lemma combine [Reach] (hf : Mobile.Prepared q n t r H₁ f)
    (hg : Mobile.Prepared q n t r H₂ g) (h₁ : 0 < H₁) (h₂ : 0 < H₂) (b : Bool) :
    Mobile.Prepared q n t r (4*(H₁+H₂)) (mix b f g) := by
  obtain ⟨u,hs,ht,hb,he⟩ := hf
  obtain ⟨v,hs',ht',hb',he'⟩ := hg
  have hn : 0 ≤ totalMass (q.F n)*q.density := by
    apply nonneg_of_mul_nonneg_right _ h₁
    rw [← mul_assoc]
    exact (sum_nonneg fun _ _ => sq_nonneg _).trans ht
  obtain ⟨hL,hU⟩ := prepare_pair hn (exp_pos ((r:ℝ)^400)).le h₁ h₂
  refine ⟨mix b u v,?_,(mix_sq b f g).trans
    ((mul_le_mul_of_nonneg_left (add_le_add ht ht') (by norm_num)).trans hL),?_,
    (mix_four b u v).trans ((mul_le_mul_of_nonneg_left (add_le_add he he') (by norm_num)).trans hU)⟩
  · intro x hx a ha hv
    cases b <;> simp [mix,hs x hx a ha hv,hs' x hx a ha hv]
  change sqVol (mix b f g - mix b u v) ≤ _
  rw [mix_sub]
  refine (mix_sq ..).trans ((mul_le_mul_of_nonneg_left (add_le_add hb hb') (by norm_num)).trans ?_)
  rw [← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hL (by positivity)

end
end Sixteen.Front.Bridge.Mesh

end
