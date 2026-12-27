import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup025
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup067
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup068

-- SPDX-License-Identifier: Apache-2.0

section
-- DriftStage
/- Adapted from @zhengjieji, Seven, 31 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- PreSingle
section
open Finset Real Filter NumberField CMGold
open scoped Classical
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]
open Sixteen.ConeSelection Sixteen.WedgeGrid

def stepW (i : ℕ) := ⌈exp ((2:ℝ)^i)⌉₊
def stepR (i : ℕ) := ⌈exp (((2:ℝ)^i)^4)⌉₊

variable {Y n i : ℕ} {z : O} {ε δ c C t : ℝ}

structure StepData (q : FiberShell (freezeStep Y) (home z) ε δ c C t) (n i : ℕ) [Fintype (Γ n)] : Prop where
  small : stepW i ≤ stepR i
  budget : (stepR i:ℝ)^2400 ≤ t
  tail : ((stepW i:ℝ)^5)^2400 ≤ t
  size : ∀ {M : ℕ} {J : Finset (Ideal O)}, J ⊆ q.selGood M →
    (∀ P∈J,log (Ideal.absNorm P) ≤ stepLog (i+1)) →
    stepMass J ≤ (stepW i:ℝ)^5 ∧ exp (-((2:ℝ)^i)) ≤ primeDensity J ∧
    (∀ P∈J,Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) ∧
    (J.card:ℝ)+1 ≤ exp (2*stepLog (i+1))
  single : ∀ {M : ℕ} {W A : Finset (Ideal O)}, Disjoint W A → W ∪ A ⊆ q.selGood M →
    (∀ P∈W∪A,log (Ideal.absNorm P) ≤ stepLog (i+1)) →
    (∀ P∈A,stepLog i ≤ log (Ideal.absNorm P)) →
    ∀ {a : ℝ} {u v j : Fin 4}, 1/(stepW i:ℝ) ≤ a → Gate.Ready q n u v j a (stepW i) →
    |(∑ x, q.selMask n (cover t) (W ∪ A) j x * ‖moveGate q n u v j a x‖^2) -
      primeDensity A * (∑ x, q.selMask n (cover t) W j x * ‖moveGate q n u v j a x‖^2)| ≤
      exp (-5*((2:ℝ)^i)^4)*totalMass (q.F n)*q.density

lemma stepW_left (i : ℕ) : exp ((2:ℝ)^i) ≤ (stepW i:ℝ) := Nat.le_ceil _
lemma stepR_left (i : ℕ) : exp (((2:ℝ)^i)^4) ≤ (stepR i:ℝ) := Nat.le_ceil _

private lemma ceil_exp {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊:ℝ) ≤ exp (x+1) := by
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  rw [exp_add]
  nlinarith only [Real.add_one_le_exp 1,Real.add_one_le_exp x,hx,exp_pos x]

lemma stepW_right (i : ℕ) : (stepW i:ℝ) ≤ exp ((2:ℝ)^i+1) := ceil_exp (by positivity)
lemma stepR_right (i : ℕ) : (stepR i:ℝ) ≤ exp (((2:ℝ)^i)^4+1) := ceil_exp (by positivity)

private lemma step_r_eq (i : ℕ) : stepR i = screenRadius ((2^i)^4) := by
  simp only [stepR,screenRadius,Nat.cast_pow,Nat.cast_ofNat]

private lemma step_budget (hi : 100 ≤ (2:ℝ)^i) (ht : 1 ≤ t)
    (h : stepLog i ≤ (log (t^100))^2) : (stepR i:ℝ)^2400 ≤ t := by
  have hv : 1 ≤ (2:ℝ)^i := by linarith
  have he : (100:ℕ) ≤ (2^i)^4 := by
    exact_mod_cast hi.trans (le_self_pow₀ hv (by decide : 4 ≠ 0))
  rw [stepLog_pow] at h
  rw [step_r_eq]
  refine (layer_budget he ht ?_).2
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  exact le_trans (pow_le_pow_right₀ hv (by decide : 4*1000 ≤ 10000)) h

private lemma step_sqrt {v a r : ℝ} (hv : 100000 ≤ v) (hr : 0 < r)
    (hr' : r ≤ exp (v^4+1)) (ha : v^10000 ≤ a) : exp (-sqrt a) ≤ 1/(2*r^40026) := by
  have h₁ : 1 ≤ v := by linarith
  have hs : v^5 ≤ sqrt a := by
    rw [← sqrt_sq (show 0 ≤ v^5 by positivity)]
    exact Real.sqrt_le_sqrt (le_trans (by rw [← pow_mul])
      ((pow_le_pow_right₀ h₁ (by decide : 5*2 ≤ 10000)).trans ha))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul h₂ (pow_le_pow_left₀ hr.le hr' 40026) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  linarith only [hs,one_le_pow₀ (n:=4) h₁,
    mul_le_mul_of_nonneg_right hv (show 0 ≤ v^4 by positivity)]

private lemma budgets {v w r : ℝ} (hv : 100 ≤ v) (hw : exp v ≤ w)
    (hw' : w ≤ exp (v+1)) (hr : exp (v^4) ≤ r) :
    w ≤ r ∧ w^5 ≤ r ∧ (∀ θ : ℝ,1/w ≤ θ → 1/r ≤ θ/4 ∧ 1 ≤ (θ/4)^10*r) ∧
    20*w^32/r^10 ≤ exp (-5*v^4) := by
  have h₁ : 1 ≤ v := by linarith
  have h₂ : 100*v ≤ v^4 := by
    apply (mul_le_mul_of_nonneg_right hv (show 0 ≤ v by linarith)).trans
    rw [← sq]
    exact pow_le_pow_right₀ h₁ (by decide)
  have hw₀ : 1 ≤ w := by linarith only [hv,hw,add_one_le_exp v]
  have hw₁ : 0 < w := zero_lt_one.trans_le hw₀
  have hr₀ : 0 < r := (exp_pos _).trans_le hr
  have hs : (4*w)^10 ≤ r := by
    have h₃ : 4 ≤ exp 3 := by linarith [add_one_le_exp 3]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul h₃ hw' hw₁.le (exp_pos _).le) 10).trans
      (le_trans ?_ hr)
    rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith
  have h₄ := (le_self_pow₀ (by linarith : 1 ≤ 4*w) (by decide : 10 ≠ 0)).trans hs
  refine ⟨by linarith,?_,?_,?_⟩
  · exact (pow_le_pow_right₀ hw₀ (by decide : 5 ≤ 10)).trans
      ((pow_le_pow_left₀ hw₁.le (by linarith : w ≤ 4*w) 10).trans hs)
  · intro θ h
    have hp : 0 < θ := (one_div_pos.mpr hw₁).trans_le h
    have ht : 1/(4*w) ≤ θ/4 := by rw [mul_comm,← div_div]; gcongr
    refine ⟨(one_div_le_one_div_of_le (by positivity) h₄).trans ht,?_⟩
    rw [← div_le_iff₀ hr₀]
    refine (one_div_le_one_div_of_le (by positivity) hs).trans ?_
    rw [← one_pow 10,← div_pow]
    exact pow_le_pow_left₀ (by positivity) ht _
  · have h₅ : 20 ≤ exp 19 := by linarith [add_one_le_exp 19]
    have hh : 20*w^32/r^10 ≤ exp 19 * exp (v+1)^32 / exp (v^4)^10 := by gcongr
    apply hh.trans
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_sub,exp_le_exp]
    push_cast
    linarith

private lemma poly_room (k : ℕ) (D : ℝ) :
    ∀ᶠ v : ℝ in atTop, D*v^k ≤ exp (v/4) := by
  filter_upwards [((tendsto_exp_div_pow_atTop k).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<4))).eventually
      (eventually_ge_atTop (D*4^k)),eventually_gt_atTop (0:ℝ)] with v h hv
  change D*4^k ≤ exp (v/4)/(v/4)^k at h
  rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num)] at h
  exact h

private lemma stepTop : Tendsto (fun i : ℕ => (2:ℝ)^i) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private lemma nextTop : Tendsto (fun i : ℕ => 2*stepLog (i+1)) atTop atTop := by
  simp only [stepLog_pow]
  exact (((tendsto_pow_atTop (by decide : 10000 ≠ 0)).comp
    (stepTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop (by norm_num : (0:ℝ)<2))

private lemma next_budget :
    ∀ᶠ i : ℕ in atTop, 2*stepLog (i+1) ≤ exp (((2:ℝ)^i)/4) := by
  filter_upwards [stepTop.eventually (poly_room 10000 (2*2^10000))] with i hi
  rw [stepLog_pow,pow_succ' (2:ℝ) i,mul_pow,← mul_assoc]
  exact hi

private lemma step_sqrt_bound (hv : 100000 ≤ (2:ℝ)^i) {a : ℝ} (ha : stepLog i ≤ a) :
    exp (-sqrt a) ≤ 1/(2*(stepR i:ℝ)^40026) := by
  rw [stepLog_pow] at ha
  exact step_sqrt hv ((exp_pos _).trans_le (stepR_left i)) (stepR_right i) ha



private lemma step_mertens :
    ∀ᶠ i : ℕ in atTop, ∀ J : Finset (Ideal O), (∀ P ∈ J,Prime P) →
    (∀ P ∈ J,log (Ideal.absNorm P) ≤ stepLog (i+1)) →
    stepMass J ≤ ((2:ℝ)^i)/2 := by
  obtain ⟨B,_,hB⟩ := mertens_all_powers K
  filter_upwards [nextTop.eventually hB,next_budget,stepTop.eventually (eventually_ge_atTop (4*B))]
    with i hi h h' J hp hj
  have h₁ := (abs_le.mp (show |(∑ n ∈ Finset.Icc 1
    ⌊exp (2*stepLog (i+1))⌋₊, mertensCoeff K n / (n:ℝ)) -
    log (2*stepLog (i+1))| ≤ B from hi)).2
  have hx := stepLog_pos (i+1)
  have he : J = prior J (2*stepLog (i+1)) := by
    exact (filter_true_of_mem (fun P hP =>
      (hj P hP).trans_lt (by linarith only [hx] : stepLog (i+1) < 2*stepLog (i+1)))).symm
  rw [he,stepMass]
  refine (prefix_weight J hp _).trans ?_
  have hh := (log_le_iff_le_exp (show 0 < 2*stepLog (i+1) by positivity)).mpr h
  linarith only [h₁,h',hh]

private lemma step_card :
    ∀ᶠ i : ℕ in atTop, ∀ J : Finset (Ideal O), (∀ P ∈ J,Prime P) →
    (∀ P ∈ J,log (Ideal.absNorm P) ≤ stepLog (i+1)) →
    (J.card:ℝ)+1 ≤ exp (2*stepLog (i+1)) ∧ (J.card:ℝ)*36 ≤ exp (2*stepLog (i+1)) := by
  filter_upwards [nextTop.eventually Window.sample_card,nextTop.eventually
    (eventually_ge_atTop 1)] with i h hi J hp hj
  have hh := h J (fun P hP => ⟨hp P hP,(hj P hP).trans (by rw [mul_div_cancel_left₀ _
    (by norm_num)])⟩)
  exact ⟨by linarith only [hh,hi,add_one_le_exp (2*stepLog (i+1))],hh⟩

private lemma radius_top : Tendsto (fun i : ℕ => (stepR i:ℝ)) atTop atTop :=
  tendsto_atTop_mono stepR_left (tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp stepTop))

private lemma step_prepared : ∀ᶠ i : ℕ in atTop,(stepR i:ℝ)^20 ≤ exp (stepW i) := by
  filter_upwards [stepTop.eventually (poly_room 4 40),stepTop.eventually (eventually_ge_atTop 1)]
    with i hi hv
  refine (pow_le_pow_left₀ (by positivity) (stepR_right i) 20).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  apply le_trans _ (stepW_left i)
  apply le_trans _ (exp_le_exp.mpr (show ((2:ℝ)^i)/4 ≤ (2:ℝ)^i by linarith))
  linarith only [hi,one_le_pow₀ (n:=4) hv]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem step_data :
    ∀ᶠ i₀ : ℕ in atTop, ∀ Y : ℕ,
    ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → ∀ c C : ℝ, ∀ᶠ t : ℝ in atTop,
    ∀ {z : O}, z ≠ 0 → nrm z ≤ Y → Light (freezeStep Y) z t → ∀ (q : FiberShell (freezeStep Y) (home z) ε δ c C t) (b : Scope q)
      {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ i ≥ i₀, stepLog i ≤ (log (t^100))^2 →
      StepData q n i := by
  obtain ⟨i₁,hi₁⟩ := eventually_atTop.mp (step_mertens.and (step_card.and
    (step_prepared.and (next_budget.and
    ((stepTop.eventually (eventually_ge_atTop 100000)).and
    ((radius_top.eventually (eventually_ge_atTop 20000)).and
      (radius_top.eventually (eventually_ge_atTop (Window.collisionCost 20000)))))))))
  filter_upwards [eventually_ge_atTop i₁] with i₀ hi₀ Y ε δ he he' hδ c C
  filter_upwards [eventually_ge_atTop (1:ℝ),Mobile.unit_screen Y,
    Mobile.screen_single (freezeStep Y) 0 he he' hδ c C] with t ht hu hs z hz hY hL q b n inst hn i hi h
  obtain ⟨hM,hJ,hp,hb,hv,hr,hc⟩ := hi₁ i (hi₀.trans hi)
  have hv' : 100 ≤ (2:ℝ)^i := by linarith
  have hr' : 100 ≤ stepR i := Nat.cast_le (α:=ℝ) |>.mp (by push_cast; linarith)
  have hr₀ : 1 ≤ (stepR i:ℝ) := by linarith
  have hw₀ : 1 ≤ (stepW i:ℝ) := one_le_exp (by positivity) |>.trans (stepW_left i)
  have hw₁ : 0 < (stepW i:ℝ) := zero_lt_one.trans_le hw₀
  have hrt := step_budget hv' ht h
  obtain ⟨hwr,hwr',hθ,he₁⟩ := budgets hv' (stepW_left i) (stepW_right i) (stepR_left i)
  have h₂ : 2*stepLog (i+1) ≤ stepR i := hb.trans
    ((exp_le_exp.mpr (by linarith : (2:ℝ)^i/4 ≤ (2:ℝ)^i)).trans ((stepW_left i).trans hwr))
  have h₃ : stepLog (i+1) ≤ t := (show stepLog (i+1) ≤ (stepR i:ℝ) by
    linarith only [h₂,hr₀]).trans ((le_self_pow₀ hr₀ (by decide : 2400 ≠ 0)).trans hrt)
  have hmain {M : ℕ} {J : Finset (Ideal O)} (hj : J ⊆ q.selGood M)
      (hupp : ∀ P∈J,log (Ideal.absNorm P) ≤ stepLog (i+1)) :
      stepMass J ≤ (stepW i:ℝ)^5 ∧ exp (-((2:ℝ)^i)) ≤ primeDensity J ∧
      (∀ P∈J,Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) ∧
      (J.card:ℝ)+1 ≤ exp (2*stepLog (i+1)) := by
    have hJp (P) (hP : P ∈ J) := (q.selGood_properties (hj hP)).1
    have h₁ := hM J hJp hupp
    refine ⟨h₁.trans (le_trans ?_ (le_self_pow₀ hw₀ (by decide : 5 ≠ 0))),
      le_trans (exp_le_exp.mpr ?_) (density_lower hJp),?_,(hJ J hJp hupp).1⟩
    · exact le_trans (by linarith only [hv,add_one_le_exp ((2:ℝ)^i)]) (stepW_left i)
    · unfold stepMass at h₁
      linarith only [h₁]
    · intro P hP
      exact ⟨hJp _ hP,(log_le_iff_le_exp
        (Nat.cast_pos.mpr (absNorm_pos (hJp _ hP).ne_zero))).mp ((hupp P hP).trans h₃),
        (mem_sdiff.mp (mem_filter.mp (hj hP)).1).2⟩
  refine ⟨Nat.cast_le.mp hwr,hrt,(pow_le_pow_left₀ (by positivity) hwr' _).trans hrt,
    hmain,?_⟩
  intro M W A hd hj hupp hlow a u v j ha ready
  obtain ⟨hm,_,hf,_⟩ := hmain hj hupp
  obtain ⟨hθ₁,hθ₂⟩ := hθ a ha
  have hAc : (A.card:ℝ)*36 ≤ exp (stepR i) :=
    (hJ A (fun _ hP => (hf _ (mem_union_right _ hP)).1)
      (fun _ hP => hupp _ (mem_union_right _ hP))).2.trans (exp_le_exp.mpr h₂)
  have hA : A ⊆ q.selGood M := fun _ hP => hj (mem_union_right _ hP)
  have hτ := hu hz hY hL q j _ hr hc hrt hθ₁ hθ₂ hA
    hAc (fun _ hP => step_sqrt_bound hv (hlow _ hP))
    ready.edge (ready.prepared (Nat.cast_le.mp hwr) hp)
  apply (hs q b hn hr' hrt hd hf (hm.trans
    (hwr'.trans (le_self_pow₀ hr₀ (by decide : 8 ≠ 0)))) j (pow_pos hw₁ 32) _ hτ).trans
  erw [div_eq_mul_inv,mul_right_comm _ q.density,mul_right_comm _ (totalMass (q.F n)),
    ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he₁ ready.mass) ready.density.le

end Aux
end
end Sixteen
end

-- BlendGrid
section
open scoped Classical
open Finset Real Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open Sixteen.WedgeGrid Sixteen.ConeSelection CMGold
namespace Sift

variable {m T h d n : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
  (q : ConeSelection m (home z) ε δ c C T h S)

def places (n d : ℕ) := (slideCell h (d+d) q.n).image (gridMap n)

def localMass (d : ℕ) (f : Γ n → ℂ) (x : Γ n) : ℝ :=
  if x ∈ places q n d then ‖f x‖^2 else 0

def pattern (n d : ℕ) (j : Fin 4) (P : Ideal O) (x : Γ n) : Prop :=
  ∃ y ∈ slideCell h (d+d) q.n, gridMap n y = x ∧ y + shiftedPosition (home z) q.b₀ j ∈ P

lemma hit_eq (n d : ℕ) (j : Fin 4) (A : Finset (Ideal O)) (x : Γ n) :
    hits (pattern q n d j) A x = (q.selLarge n d A j x).card := by
  unfold hits selLarge
  congr 1
  exact filter_congr fun _ _ => Iff.rfl

lemma places_cover : q.selCenters d n ⊆ places q n d := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨y,?_,rfl⟩
  simpa only [sub_zero] using slideCell_sub (mem_filter.mp hy).1
    (by rw [ht_zero]; positivity : ht (0:O) ≤ d)

lemma localMass_nn (d : ℕ) (f : Γ n → ℂ) (x) : 0 ≤ localMass q d f x := by
  unfold localMass
  split <;> positivity

lemma localMass_le (d : ℕ) (f : Γ n → ℂ) (x) : localMass q d f x ≤ ‖f x‖^2 := by
  unfold localMass
  split
  · exact le_rfl
  · positivity

variable [Fintype (Γ n)]

lemma score_actual (hn : h+4*d<n) (j : Fin 4) (A : Finset (Ideal O)) (f : Γ n → ℂ) :
    score (localMass q d f) (alive (pattern q n d j) A) =
      ∑ x, q.selMask n d A j x * ‖f x‖^2 := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ places q n d
  · rw [localMass,ite_eq_left hx,alive]
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have he (P : Ideal O) : pattern q n d j P (gridMap n y) ↔
        y + shiftedPosition (home z) q.b₀ j ∈ P := by
      refine ⟨?_,fun h => ⟨y,hy,rfl,h⟩⟩
      rintro ⟨y',hy',he,hP⟩
      exact (slideCell_inj q.n (by omega : h+2*(d+d)<n) hy' hy he) ▸ hP
    rw [q.selMask_val hn A j hy]
    simp only [he]
  rw [localMass,ite_eq_right hx,mul_zero,selMask,liftWeights,
    sum_eq_zero (fun y hy => ite_eq_right (fun h => hx (mem_image.mpr ⟨y,hy,h⟩))),zero_mul]

lemma score_inside {J f : Γ n → ℂ} {k : ℕ} {A : ℕ → Finset (Ideal O)} {j : Fin 4}
    (hJ : ∀ x ∈ places q n d,
      J x = ((∏ b ∈ range k, (1-((q.selLarge n d (A b) j x).card:ℝ)) : ℝ):ℂ)) :
    ∑ x ∈ places q n d, ‖J x * f x‖^2 =
      score (localMass q d f) (raw (pattern q n d j) A k) := by
  rw [score,← sum_subset (subset_univ (places q n d))
    (fun x _ hx => by rw [localMass,ite_eq_right hx,mul_zero])]
  refine sum_congr rfl fun x hx => ?_
  rw [hJ x hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    localMass,ite_eq_left hx,raw,← prod_pow]
  simp only [hit_eq]

end Sift

end Aux
end
end Sixteen
end

-- BlendStage
section
open scoped Classical
open Finset Real Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open Sixteen.WedgeGrid Sixteen.ConeSelection CMGold
namespace Sift

variable {Y n i M l u b : ℕ} {z : O} {ε δ c C t a : ℝ}
  {q : FiberShell (freezeStep Y) (home z) ε δ c C t} {e f j : Fin 4} [Fintype (Γ n)]

structure Stage (q : FiberShell (freezeStep Y) (home z) ε δ c C t) (n : ℕ) [Fintype (Γ n)]
    (e f j : Fin 4) (a : ℝ) (i : ℕ) : Prop where
  data : StepData q n i
  ready : Gate.Ready q n e f j a (stepW i)
  low : 1/(stepW i:ℝ) ≤ a
  bounds : Budget ((2:ℝ)^i) (stepW i)
  room : gridSide δ (scaleT t)+4*cover t<n
  hit : ∀ (J : Finset (Ideal O)),
      (∀ P∈J, Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) →
      stepMass J ≤ (stepW i:ℝ)^5 →
      (((q.selCenters (cover t) n).filter fun x =>
        (stepW i)^30 ≤ (q.selLarge n (cover t) J j x).card).card:ℝ) ≤
        exp (-((stepW i:ℝ)^25))*totalMass (q.F n)/q.density

lemma Stage.scarce (p : Stage q n e f j a i) {J : Finset (Ideal O)}
    (hJ : J ⊆ q.selGood M) (hn : ∀ P∈J, log (Ideal.absNorm P) ≤ stepLog (i+1)) :
    ∃ S : Finset (Γ n),
      (∀ x ∉ S, (hits (pattern q n (cover t) j) J x:ℝ) ≤ (stepW i:ℝ)^30) ∧
      (∑ x ∈ S,localMass q (cover t) (moveGate q n e f j a) x) ≤
        4*exp (-(stepW i:ℝ))*(totalMass (q.F n)*q.density) := by
  obtain ⟨hs,_,hp,_⟩ := p.data.size hJ hn
  let G := q.selLarge n (cover t) J j
  let S := univ.filter fun x => (stepW i)^30 ≤ (G x).card
  refine ⟨S,?_,?_⟩
  · intro x hx
    have h : (G x).card < (stepW i)^30 :=
      lt_of_not_ge fun hg => hx (mem_filter.mpr ⟨mem_univ _,hg⟩)
    rw [hit_eq]
    exact_mod_cast h.le
  have he : S ∩ q.selCenters (cover t) n = (q.selCenters (cover t) n).filter
      (fun x => (stepW i)^30 ≤ (G x).card) := by
    ext x
    simp [S,and_comm]
  have hh := p.ready.sparse S (by rw [he]; exact p.hit J hp hs)
  rw [← mul_assoc]
  exact (sum_le_sum fun x _ => localMass_le q _ _ x).trans hh

set_option maxHeartbeats 850000 in
set_option maxRecDepth 4096 in
lemma Stage.make (p : Stage q n e f j a i) {A : ℕ → Finset (Ideal O)}
    (hb : b+1 ≤ 2^i) (hd : Disjoint (seen A b) (A b)) (hμ : stepMass (A b) ≤ 1/4)
    (hJ : seen A (b+1) ⊆ q.selGood M)
    (hn : ∀ P ∈ seen A (b+1), log (Ideal.absNorm P) ≤ stepLog (i+1))
    (hl : ∀ P ∈ A b, stepLog i ≤ log (Ideal.absNorm P)) :
    Input (pattern q n (cover t) j) A b (localMass q (cover t) (moveGate q n e f j a))
      ((2:ℝ)^i) (stepW i) (totalMass (q.F n)*q.density) := by
  obtain ⟨_,hρ,hp,hu⟩ := p.data.size hJ hn
  refine ⟨p.bounds,by exact_mod_cast hb,hρ,?_,fun P hP =>
    (hp P (seen_sub A (by omega : b<b+1) hP)).1,hμ,?_,p.scarce hJ hn⟩
  · rw [stepLog_pow,pow_succ' (2:ℝ) i] at hu
    exact hu
  intro s hs t' ht'
  have hh : s ∪ t' ⊆ seen A (b+1) := by
    rw [seen_succ]
    exact union_subset_union hs ht'
  rw [score_actual q p.room,score_actual q p.room,← mul_assoc]
  exact p.data.single (hd.mono hs ht') (hh.trans hJ) (fun _ hP => hn _ (hh hP))
    (fun _ hP => hl _ (ht' hP)) p.low p.ready


private lemma credit_rate (k : ℕ) : ∀ᶠ v : ℝ in atTop, 4*(2*v)^k*v ≤ exp v/2 := by
  filter_upwards [(tendsto_exp_div_pow_atTop (k+1)).eventually
    (eventually_ge_atTop (8*(2:ℝ)^k)),eventually_gt_atTop (0:ℝ)] with v h hv
  rw [le_div_iff₀ (by positivity),pow_succ] at h
  rw [mul_pow,le_div_iff₀ (by norm_num)]
  exact (le_of_eq (by ring)).trans h

lemma budget_late : ∀ᶠ i : ℕ in atTop, Budget ((2:ℝ)^i) (stepW i) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  filter_upwards [h.eventually (credit_rate 10000),h.eventually
    (eventually_ge_atTop (100:ℝ))] with i hi hv
  refine ⟨hv,stepW_left _,(stepW_right i).trans (exp_le_exp.mpr (by linarith)),?_⟩
  exact hi.trans (div_le_div_of_nonneg_right (stepW_left i) (by norm_num))


end Sift

end Aux
end
end Sixteen
end

-- BlendOuter
section
open scoped Classical
open Finset Real Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open Sixteen.ConeSelection Sixteen.WedgeGrid
namespace Sift

lemma Budget.tail {v w H : ℝ} (p : Budget v w) (h : 10 * H ≤ exp v) :
    exp H ^ 2 * (4 * exp (-w)) ≤ exp (-v) := by
  have hv := p.large
  have hw := p.lo
  have h₁ : 4 ≤ exp v := by linarith only [hv,add_one_le_exp v]
  have h₂ : 4*v ≤ exp v := by
    have h₃ : 1 + v/2 ≤ exp (v/2) := by linarith only [add_one_le_exp (v/2)]
    apply le_trans _ ((pow_le_pow_left₀ (by linarith) h₃ 2).trans_eq ?_)
    · nlinarith
    rw [← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
    (sq_nonneg _)).trans
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_ofNat]
  linarith

variable {Y n i M : ℕ} {z : O} {ε δ c C t a H : ℝ}
  {q : FiberShell (freezeStep Y) (home z) ε δ c C t} {e f j : Fin 4} [Fintype (Γ n)]

lemma Stage.outside (p : Stage q n e f j a i) (h : 10 * H ≤ exp ((2:ℝ)^i))
    {J : Γ n → ℂ} (hJ : ∀ x, ‖J x‖ ≤ exp H) {A : Finset (Ideal O)}
    (hA : A ⊆ q.selGood M) (hR : ∀ P∈A, log (Ideal.absNorm P) ≤ stepLog (i+1)) :
    (∑ x ∈ (places q n (cover t))ᶜ, ‖J x * moveGate q n e f j a x‖^2) ≤
      primeDensity A * (totalMass (q.F n)*q.density) := by
  have hM := p.ready.mass
  have hp := p.ready.density
  have he : (places q n (cover t))ᶜ ∩ q.selCenters (cover t) n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact mem_compl.mp (mem_inter.mp hx).1 (places_cover q (mem_inter.mp hx).2)
  have h₁ := p.ready.sparse (places q n (cover t))ᶜ (by
    rw [he,card_empty,Nat.cast_zero];positivity)
  have h₂ := (p.bounds.tail h).trans (p.data.size hA hR).2.1
  simp only [norm_mul,mul_pow]
  refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hJ x) 2) (sq_nonneg ‖moveGate q n e f j a x‖))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hM hp.le)))

end Sift

end Aux
end
end Sixteen
end

-- BlendRows
section
open scoped Classical
open Finset Real Filter
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open Sixteen.ConeSelection Sixteen.WedgeGrid
namespace Sift

variable {Y n k l u M b : ℕ} {z : O} {ε δ c C t a H D : ℝ}
  {q : FiberShell (freezeStep Y) (home z) ε δ c C t} {e f j : Fin 4} [Fintype (Γ n)]
  {A : ℕ → Finset (Ideal O)} {ν : ℕ → ℕ}

structure Rows (A : ℕ → Finset (Ideal O)) (ν : ℕ → ℕ) (k l u : ℕ) (D : ℝ) : Prop where
  disjoint : (↑(range k) : Set ℕ).PairwiseDisjoint A
  sorted : MonotoneOn ν (↑(range k) : Set ℕ)
  valid : ∀ b < k, ν b ∈ Ico l u ∧ b+1 ≤ 2^(ν b) ∧ stepMass (A b) ≤ 1/4 ∧
    A b ⊆ stepBand (seen A k) (ν b)
  bill : (∑ b ∈ range k,stepMass (A b)^2) ≤ D

lemma Rows.high (p : Rows A ν k l u D) (hb : b < k) :
    ∀ P ∈ seen A (b+1), log (Ideal.absNorm P) ≤ stepLog (ν b+1) := by
  intro P hP
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have h := p.sorted (mem_range.mpr (hi'.trans_lt hb)) (mem_range.mpr hb) hi'
  exact (stepBand_mem.mp ((p.valid i (hi'.trans_lt hb)).2.2.2 hp)).2.2.le.trans
    (stepLog_mono (Nat.succ_le_succ h))

lemma Rows.total (p : Rows A ν k l u D) :
    ∀ P ∈ seen A k, log (Ideal.absNorm P) ≤ stepLog (u+1) := by
  intro P hP
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
  obtain ⟨hh,_,_,h⟩ := p.valid i (mem_range.mp hi)
  exact (stepBand_mem.mp (h hp)).2.2.le.trans
    (stepLog_mono (Nat.succ_le_succ (mem_Ico.mp hh).2.le))

lemma Rows.group (p : Rows A ν k l u D) (hb : b < k)
    (hp : Stage q n e f j a (ν b)) (hJ : seen A k ⊆ q.selGood M) :
    0 ≤ stepLog (ν b+1) ∧ ((A b).card:ℝ)+1 ≤ exp (2*stepLog (ν b+1)) ∧
    ∀ P ∈ A b, Prime P ∧ log (Ideal.absNorm P) ≤ stepLog (ν b+1) := by
  have hl (P) (hP : P ∈ A b) := p.high hb P (seen_sub A (Nat.lt_succ_self _) hP)
  have he := hp.data.size ((seen_sub A hb).trans hJ) hl
  exact ⟨(stepLog_pos _).le,he.2.2.2,fun P hP => ⟨(he.2.2.1 P hP).1,hl P hP⟩⟩

lemma Rows.item (p : Rows A ν k l u D) (hb : b < k)
    (hp : Stage q n e f j a (ν b)) (hJ : seen A k ⊆ q.selGood M) :
    Input (pattern q n (cover t) j) A b (localMass q (cover t) (moveGate q n e f j a))
      ((2:ℝ)^(ν b)) (stepW (ν b)) (totalMass (q.F n)*q.density) := by
  obtain ⟨_,hb',hμ,hA⟩ := p.valid b hb
  have hs : seen A (b+1) ⊆ seen A k := by
    intro P hP
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hP
    exact seen_sub A (lt_of_lt_of_le (mem_range.mp hi) hb) hp
  exact hp.make hb' (seen_disjoint A p.disjoint hb) hμ (hs.trans hJ) (p.high hb)
    fun P hP => (stepBand_mem.mp (hA hP)).2.1


lemma Rows.inside (p : Rows A ν k l u D) (h : ∀ b < k, Stage q n e f j a (ν b))
    (hM : 0 ≤ totalMass (q.F n)*q.density) (hJ : seen A k ⊆ q.selGood M)
    {J : Γ n → ℂ} (he : ∀ x ∈ places q n (cover t),
      J x = ((∏ b ∈ range k, (1-((q.selLarge n (cover t) (A b) j x).card:ℝ)) : ℝ):ℂ)) :
    ∑ x ∈ places q n (cover t), ‖J x * moveGate q n e f j a x‖^2 ≤
      primeDensity (seen A k) * exp (1+4*D) *
        ((∑ x, ‖moveGate q n e f j a x‖^2)+totalMass (q.F n)*q.density) := by
  rw [score_inside q he]
  have h₁ := accumulate (V:=fun b => (2:ℝ)^(ν b)) (U:=fun b => (stepW (ν b):ℝ))
    (localMass_nn q (cover t) (moveGate q n e f j a)) hM p.disjoint p.bill
    (fun b hb => p.item hb (h b hb) hJ)
  have hp := primeDensity_pos (fun P hP => (q.selGood_properties (hJ hP)).1)
  exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum (fun x _ =>
    localMass_le q _ _ x)) le_rfl) (mul_nonneg hp.le (exp_pos _).le))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma Rows.both (p : Rows A ν k l u D) (h : ∀ b < k, Stage q n e f j a (ν b))
    (hu : Stage q n e f j a u) (hu' : 10 * H ≤ exp ((2:ℝ)^u))
    (hJ : seen A k ⊆ q.selGood M)
    {J : Γ n → ℂ} (hsize : ∀ x, ‖J x‖ ≤ exp H)
    (he : ∀ x ∈ places q n (cover t),
      J x = ((∏ b ∈ range k, (1-((q.selLarge n (cover t) (A b) j x).card:ℝ)) : ℝ):ℂ)) :
    ∑ x, ‖J x * moveGate q n e f j a x‖^2 ≤
      (exp (1+4*D)+1) * primeDensity (seen A k) *
        ((∑ x, ‖moveGate q n e f j a x‖^2)+q.density*totalMass (q.F n)) := by
  have hm := mul_nonneg hu.ready.mass hu.ready.density.le
  have h₁ := p.inside h hm hJ he
  have h₂ := hu.outside hu' hsize hJ p.total
  have hp := primeDensity_pos (fun P hP => (q.selGood_properties (hJ hP)).1)
  have h₃ := mul_nonneg hp.le (sum_nonneg (s:=univ)
    (fun x _ => sq_nonneg ‖moveGate q n e f j a x‖))
  rw [← sum_add_sum_compl (places q n (cover t))]
  linarith only [h₁,h₂,h₃]


end Sift

end Aux
end
end Sixteen
end

-- BlendSupply
section
open Finset Filter Real
open scoped Classical
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]
open Sixteen.WedgeGrid Sixteen.ConeSelection CMGold
namespace Sift

variable {z : O}

lemma stepW_top : Tendsto (fun i => (stepW i:ℝ)) atTop atTop :=
  tendsto_atTop_mono stepW_left (tendsto_exp_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))

private lemma price_top : ∀ᶠ i : ℕ in atTop,
    (stepW i:ℝ)^32 ≤ exp (stepW i) ∧ 100 ≤ (stepW i:ℝ) := by
  obtain ⟨w₀,h⟩ := eventually_atTop.mp Gate.price_late
  filter_upwards [stepW_top.eventually (eventually_ge_atTop (w₀:ℝ))] with i hi
  exact h _ (Nat.cast_le.mp hi)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem stage_eventually :
    ∀ᶠ i₀ : ℕ in atTop, ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ},
      0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → ∀ᶠ t : ℝ in atTop,
      ∀ {z : O}, z ≠ 0 → nrm z ≤ Y → Light (freezeStep Y) z t → ∀ (q : FiberShell (freezeStep Y) (home z) ε δ c C t) (g : Scope q)
        {n : ℕ} [Fintype (Γ n)], g.n ≤ n → principalGrid n ≤ principalGrid g.n →
      ∀ i ≥ i₀, stepLog i ≤ (log (t^100))^2 →
      ∀ a : ℝ, 1/(stepW i:ℝ) ≤ a → a ≤ 1 →
      ∀ e f : Fin 4, e ≠ f → ∀ j : Fin 4, Stage q n e f j a i := by
  obtain ⟨D,_,hD⟩ := Mobile.shifted_fourth
  obtain ⟨i₁,hi₁⟩ := eventually_atTop.mp (budget_late.and (price_top.and
    (stepW_top.eventually (eventually_ge_atTop (1+D)))))
  filter_upwards [eventually_ge_atTop i₁,step_data] with i₀ hi₀ hstep
  filter_upwards [hD] with Y hD ε δ c C he he' hδ hc
  have hm := freezeStep_pos Y
  filter_upwards [hstep Y he he' hδ c C, hD he he' hδ hc,
    Mobile.screen_hit_tail (freezeStep Y) 0 he he' hδ c C,
    Window.radius_budget hm,scaleT_log,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ))]
    with t hs hf hh hr hT ht z hz hY hL q g n inst hn hg i hi h a ha ha' e f hef j
  obtain ⟨hb,⟨hw,hw'⟩,hd⟩ := hi₁ i (hi₀.trans hi)
  have data := hs hz hY hL q g hn i hi h
  have hw₀ : 100 ≤ stepW i := by exact_mod_cast hw'
  refine ⟨data,?_,ha,hb,g.grid.trans_le hn,?_⟩
  · obtain ⟨B,hB,hu,hsize⟩ := id hL
    have hu' : (stepR i:ℝ)^126 * B ≤ (cover t:ℝ)/2 :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀
        (le_trans (show (1:ℝ) ≤ 100 by norm_num) (hw'.trans (Nat.cast_le.mpr data.small)))
        (by decide : 126 ≤ 2400)).trans data.budget) hB).trans hsize
    refine Gate.ready hB hu hu' hw' data.small hw ha ha' hef hd
      (q.density_pos hT.1) ?_ ?_
    · exact sum_nonneg fun j _ => sum_nonneg fun x _ => Gate.source_nn q j n x
    · let _ : Finite (Γ g.n) := g.finite
      let _ : Fintype (Γ g.n) := Fintype.ofFinite _
      rw [q.F_mass,← q.F_mass g.n]
      exact (Gate.shift_fourth q e f j hg).trans (hf hz hY hL q g j e f hef)
  · intro J hJ hμ
    have hw₅ := hw₀.trans (le_self_pow₀ (show 1 ≤ stepW i by omega) (by decide : 5 ≠ 0))
    have hx := hh q g hn hw₅ (by rw [Nat.cast_pow]; exact data.tail) j J hJ
      (by rw [Nat.cast_pow]; exact hμ)
    rw [Nat.cast_pow,← pow_mul,← pow_mul] at hx
    exact hx

end Sift
end Aux
end
end Sixteen
end

end
