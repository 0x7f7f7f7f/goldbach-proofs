import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup050
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup053
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup054
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup065
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup066
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup070

-- SPDX-License-Identifier: Apache-2.0

section
-- AlightHeights
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}

def early (ρ t : ℝ) (u : Oˣ) := geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100)

def thin (m : ℕ) (ρ t : ℝ) (U : Batch) := U.safe m ((1-6*ρ)*t^100)

set_option maxHeartbeats 550000 in
theorem logged (hm : 0 < m) (hr : 0 < ρ) (hmρ : 1 ≤ ρ*narrowing m) (hθ : 0 < θ) :
    ∀ᶠ t : ℝ in atTop, 2 ≤ log t ∧ entryCut t ≤ θ ∧
      (rootsBox m t).safe m (ρ*t^100) ∧
      ∀ U, thin m ρ t U → ∀ i : U.I, early ρ t (U.u i) ∧
        ∀ w ∈ Three.series m t, early ρ t (U.u i * Three.vertical w) := by
  have hl : Tendsto (fun t : ℝ => ρ*t^100) atTop atTop :=
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop hr
  filter_upwards [scaleT_log,Three.tight_vertical (Three.stride_pos m) hr,
    (tendsto_exp_atTop.comp hl).eventually (eventually_ge_atTop (geoConst K*geoConst K)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/θ)]
    with t hT hv hC ht ht₁ hθ'
  have hp : 0 ≤ ρ*t^100 := by positivity
  have ht' := zero_lt_one.trans_le ht₁
  have h₀ := (geoConst_pos K).le
  have hz (w) (hw : w ∈ Three.series m t) :
      ‖emb (Three.vertical w : O)‖ ≤ exp (ρ/10*t^100) :=
    (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun σ => hv w hw σ.embedding
  refine ⟨ht,?_,?_,?_⟩
  · apply le_trans _ (show 1/t ≤ θ by rw [div_le_iff₀ ht'];exact (div_le_iff₀' hθ).mp hθ')
    rw [entryCut,div_le_div_iff₀ (by positivity) ht',one_mul]
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (log_le_self ht'.le) 6) ht'.le).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ ht₁ (by decide)
  · intro i
    change Three.unitScale m i.val ∈ _ ∧ ‖emb (Three.unitScale m i.val : O)‖ ≤ _
    refine ⟨Three.frozen i.property,?_⟩
    obtain ⟨hi,hj⟩ := mem_product.mp i.property
    have hu : ‖emb (unitScale m i.val.1:O)‖ ≤ exp (ρ/10*t^100) :=
      (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun σ =>
        (tight_embeddings hm hr hmρ (unitSquare_sub _ _ hi) σ.embedding).trans
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT.2.2 (by positivity)))
    rw [Three.unitScale,Units.val_mul,emb_mul]
    refine (norm_mul_le _ _).trans ((mul_le_mul hu (hz _ hj) (norm_nonneg _) (exp_pos _).le).trans ?_)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [hp])
  intro U hU i
  have grow (u : Oˣ) (h : ‖emb (u:O)‖ ≤ exp ((1-6*ρ)*t^100)*exp (ρ/10*t^100)) :
      early ρ t u := by
    refine (mul_le_mul_of_nonneg_left (ht_le_norm_emb _) h₀).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul hC h (norm_nonneg _) (exp_pos _).le).trans ?_
    change exp (ρ*t^100) * _ ≤ _
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith only [hp])
  constructor
  · exact grow _ ((hU i).2.trans (le_mul_of_one_le_right (exp_pos _).le
      (one_le_exp (by linarith only [hp]))))
  intro w hw
  apply grow
  rw [Units.val_mul,emb_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul (hU i).2 (hz w hw) (norm_nonneg _) (exp_pos _).le)

end
end Sixteen.Front.Slide

end

section
-- AlightCost
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}

def spread (n m : ℕ) (z : O) (ρ t θ e K₀ Y : ℝ) [Fintype (Γ n)]
    (f : Γ n → ℂ) : Prop :=
  ∀ U, thin m ρ t U → cost f (wage U n m z t θ) ≤ 5*e*Y ∧
    cost f (lightMean U n m z t (θ/5)) ≤ K₀*Y

lemma spread_intro
    (hl : ∀ U, thin m ρ t U → ∀ i : U.I, early ρ t (U.u i) ∧
        ∀ w ∈ Three.series m t, early ρ t (U.u i * Three.vertical w))
    (hc : ∀ j u, early ρ t u → clipped f
      (grain n m ((u:O)*(z*direction j)) t (Three.series m t)) (Three.topCut t) ≤ e*Y)
    (ht : ∀ j u, early ρ t u →
      Transfer (t:=t) f (plane n m ((u:O)*(z*direction j)) t) θ Y e K₀) :
    spread n m z ρ t θ e K₀ Y f := by
  intro U hU
  have h (i : U.I) (j : Fin 8) :
      cost f (waste n m t θ (z*U.raw i*direction j) (Three.series m t)) ≤ 5*e*Y ∧
      cost f (pulse n m t (θ/5) (z*U.raw i*direction j) (Three.series m t)) ≤ K₀*Y := by
    rw [Batch.raw,mul_comm z, mul_assoc]
    refine waste_cost (Three.series_nonempty m t) (hc j _ (hl U hU i).1) ?_
    intro w hw
    unfold strand
    rw [mul_right_comm (U.u i:O) (z * direction j),← Units.val_mul]
    exact ht j _ ((hl U hU i).2 w hw)
  constructor
  · unfold wage
    apply cost_avg
    intro i
    exact cost_avg _ fun j => (h i j).1
  unfold lightMean
  apply cost_avg
  intro i
  exact cost_avg _ fun j => (h i j).2

lemma ray_facts (hz : z ≠ 0) {R : ℕ} (hR : nrm z ≤ R) (i : Fin 8) :
    z * direction i ≠ 0 ∧ nrm (z * direction i) ≤ R := by
  obtain ⟨u,hu⟩ : IsUnit (direction i) := roots_units i
  rw [← hu,mul_comm,nrm_unit]
  exact ⟨mul_ne_zero u.ne_zero hz,hR⟩

end
end Sixteen.Front.Slide

end

section
-- AlightUniform
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}

set_option maxHeartbeats 300000 in
theorem spread_eventually (hr : 0 < ρ) (hr' : ρ ≤ 1/1000000) (he₀ : 0 < e) (w : ℕ) (hmw : 1 ≤ ρ*w) :
    ∃ θ K₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < K₀ ∧
    ∀ᶠ Y : ℕ in atTop, narrowing (freezeStep Y) = w →
    ∀ {z : O} {ε δ c C : ℝ}, z ≠ 0 → nrm z ≤ Y → 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t : ℝ in atTop, 2 ≤ log t ∧ entryCut t ≤ θ ∧
      (rootsBox (freezeStep Y) t).safe (freezeStep Y) (ρ*t^100) ∧
      (Sixteen.Aux.Good t → ∀ (q : FiberShell (freezeStep Y) 0 ε δ c C t)
      (n : ℕ) [Fintype (Γ n)], (1+ε/2)*gridSide δ (scaleT t) < n →
      (n:ℝ) ≤ (1+ε)*gridSide δ (scaleT t) →
      principalGrid n ≤ spanI (coneLevel (frozenLevel (freezeStep Y)) q.D) →
      ∀ j : Fin 4, spread n (freezeStep Y) z ρ t θ e K₀
        (q.density*totalMass (q.F n)) (q.slideSource n j)) := by
  obtain ⟨θ,K₀,hθ,hθ',hK,h⟩ := drift hr hr' he₀ w hmw
  refine ⟨θ,K₀,hθ,hθ',hK,?_⟩
  filter_upwards [h] with Y hv hw
  have hm := freezeStep_pos Y
  have hmρ : 1 ≤ ρ*narrowing (freezeStep Y) := hw.symm ▸ hmw

  intro z ε δ c C hz hZ he he' hd hc
  have hd₁ := eventually_all.mpr (fun i : Fin 8 => hv hw (z:=z*direction i) (C:=C) (ray_facts hz hZ i).1
    (ray_facts hz hZ i).2 he he' hd hc)
  have hd₂ := eventually_all.mpr (fun i : Fin 8 => orbit_low (z':=z*direction i) (Three.stride_pos (freezeStep Y)) hm
    (ray_facts hz hZ i).1 he he' hd hc he₀ hr hr' hmρ 0 C)
  filter_upwards [hd₁,hd₂,logged hm hr hmρ hθ] with t h₁ h₂ ⟨ht₁,ht₂,ht₃,hl⟩
  refine ⟨ht₁,ht₂,ht₃,?_⟩
  intro hg q n inst hn hu hp k
  refine spread_intro (n:=n) (z:=z) (m:=freezeStep Y) (Y:=q.density*totalMass (q.F n)) (e:=e) (θ:=θ) (K₀:=K₀) (f:=q.slideSource n k) hl ?_ (fun i u hy => h₁ i hg q n hn hu hp u hy k)
  intro i u hy
  rw [← mul_assoc e q.density]
  exact h₂ i hg q n hn u hy k

end
end Sixteen.Front.Slide

end

section
-- AlightFlat
-- SPDX-License-Identifier: Apache-2.0



open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}
open Sixteen.Front.Seats Sixteen.Front.Angles Sixteen.Front.Placement

lemma cost_shadow {x : ℤ} {qf : Flat m z ε x (scaleT t)} (hc : central qf) (he : 0 < ε)
    (hs : seated qf) (i : Vertex) (j : ℕ) (v : AddChar (Γ n) ℂ → ℝ) :
    cost ((shadow hs he hc.2 i).slideSource n 0) v = Project.pool v (datum qf n j i) := by
  apply expect_congr rfl
  intro ξ _
  unfold ConeSelection.slideSource
  rw [shadow_F]
  exact congrArg (fun u : ℝ => v ξ * u^2)
    (shift_fourier (fun w => (qf.F n i w:ℂ)) (gridMap n (origin qf.n _ j)) ξ).symm

def calm {x : ℤ} (qf : Flat m z ε x (scaleT t)) (n : ℕ) [Fintype (Γ n)]
    (ρ θ e K₀ : ℝ) :=
  2 ≤ log t ∧ entryCut t ≤ θ ∧ (rootsBox m t).safe m (ρ*t^100) ∧
  ∀ (U : Batch), thin m ρ t U → ∀ (j : ℕ) (i : Vertex),
    let p := datum qf n j i
    Project.pool (wage U n m z t θ) p ≤ e * qf.density * mass (qf.F n) i ∧
    Project.pool (lightMean U n m z t (θ/5)) p ≤ K₀ * qf.density * mass (qf.F n) i

set_option maxHeartbeats 800000 in
theorem calm_eventually (hr : 0 < ρ) (hr' : ρ ≤ 1/1000000) (he₀ : 0 < e) (w : ℕ) (hmw : 1 ≤ ρ*w) :
    ∃ θ K₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < K₀ ∧
    ∀ᶠ Y : ℕ in atTop, narrowing (freezeStep Y) = w →
    ∀ {z : O} {ε : ℝ} (x : ℤ), z ≠ 0 → nrm z ≤ Y → 0 < ε → ε ≤ 1/1000 →
      ∀ᶠ t : ℝ in atTop, Sixteen.Aux.Good t →
      ∀ (qf : Flat (freezeStep Y) z ε x (scaleT t)), central qf → seated qf → ∀ g : Grid qf,
        let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
        calm qf g.n ρ θ e K₀ := by
  obtain ⟨θ,L,hθ,hθ',hK,h⟩ := spread_eventually hr hr' (show 0 < e/20 by positivity) w hmw
  refine ⟨θ,4*L,hθ,hθ',by positivity,?_⟩
  filter_upwards [h] with Y hv hw
  intro z ε x hz hZ he he'
  filter_upwards [hv hw (C:=flatWidth x) hz hZ he he' portion_pos portion_pos]
    with t ⟨hl₀,ht₀,hr₀,hw⟩ hg qf hc hs g
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  refine ⟨hl₀,ht₀,hr₀,?_⟩
  intro U hu j i
  let q : FiberShell (freezeStep Y) 0 ε portion portion (flatWidth x) t := shadow hs he hc.2 i
  have hv := hw hg q g.n g.lo g.hi g.level 0 U hu
  have h' : totalMass (q.F g.n) = 4 * mass (qf.F g.n) i := shadow_size hs he hc.2 i _
  have hd : q.density = qf.density := rfl
  rw [h',hd] at hv
  dsimp only
  rw [← cost_shadow hc he hs i j,← cost_shadow hc he hs i j]
  exact ⟨hv.1.trans_eq (by ring),hv.2.trans_eq (by ring)⟩

end
end Sixteen.Front.Slide

end

section
-- Glint
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}

def flare (k : ℕ) (x : ℝ) := 1 - (1 - x)^k

lemma flare_range (k : ℕ) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    flare k x ∈ Set.Icc (0:ℝ) 1 := by
  have hp := sub_nonneg.mpr h.2
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hp (sub_le_self _ h.1)),sub_le_self _ (pow_nonneg hp _)⟩

lemma flare_upper (k : ℕ) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    flare k x ≤ k*x := by
  have hh := one_add_mul_le_pow (show -2 ≤ -x by linarith [h.2]) k
  rw [← sub_eq_add_neg,mul_neg] at hh
  unfold flare
  linarith only [hh]

lemma flare_lower (k : ℕ) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    k*x*(1-flare k x) ≤ flare k x := by
  have hp : 0 ≤ x := h.1
  have hq := sub_nonneg.mpr h.2
  have hh := one_add_mul_le_pow (show -2 ≤ x by linarith) k
  have hx : (1+k*x)*(1-x)^k ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hq _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith)
  unfold flare
  linarith only [hx]

def beacon (θ x : ℝ) := Gate.gate (θ^2/4) (x^2)

lemma beacon_bound (hθ : 0 < θ) (hu : θ ≤ 1) (hx : a ∈ Set.Icc (0:ℝ) 1) :
    lit θ a ≤ 2*beacon θ a ∧ beacon θ a ∈ Set.Icc (0:ℝ) 1 ∧
    beacon θ a ≤ lit (θ/5) a := by
  have hp : Gate.Parameters (θ^2/4) (a^2) := by
    refine ⟨by positivity,?_,sq_nonneg _,pow_le_one₀ hx.1 hx.2⟩
    linarith only [pow_le_one₀ hθ.le hu (n:=2)]
  refine ⟨?_,hp.bounds,?_⟩
  · unfold lit beacon
    split
    · rename_i h
      linarith only [hp.above (by nlinarith only [hθ,h])]
    · exact mul_nonneg (by norm_num) hp.bounds.1
  unfold lit
  split
  · exact hp.bounds.2
  · rename_i h
    exact (hp.below (by nlinarith only [hx.1,hθ,h])).le

end
end Sixteen.Front.Slide

end

section
-- GlintMean
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}
variable {U : Batch} {k : ℕ}

def jointMean (U : Batch) (n m : ℕ) (z : O) (t : ℝ) (F : ℝ → ℝ)
    (ξ : AddChar (Γ n) ℂ) :=
  𝔼 i, 𝔼 j, 𝔼 w ∈ Three.series m t,
    F (strand n m t (z*U.raw i*direction j) w ξ)

def flash (U : Batch) (n m : ℕ) (z : O) (t θ : ℝ) (k : ℕ) (ξ : AddChar (Γ n) ℂ) :=
  flare k (jointMean U n m z t (beacon θ) ξ)

lemma beacon_mean (hθ : 0 < θ) (hu : θ ≤ 1) (U : Batch) (m : ℕ) (z : O) (t : ℝ)
    (ξ : AddChar (Γ n) ℂ) :
    let x := jointMean U n m z t (beacon θ) ξ
    lightMean U n m z t θ ξ ≤ 2*x ∧ x ∈ Set.Icc (0:ℝ) 1 ∧
      x ≤ lightMean U n m z t (θ/5) ξ := by
  have h (a : O) (w : ℤ) := beacon_bound hθ hu (plane_range m (a * (Three.vertical w:O)) t n ξ)
  dsimp only [lightMean,pulse,jointMean,strand]
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · simp_rw [mul_expect]
    exact expect_le_expect fun i _ => expect_le_expect fun j _ => expect_le_expect fun w _ =>
      (h _ _).1
  · exact expect_nonneg fun i _ => expect_nonneg fun j _ => expect_nonneg fun w _ => (h _ _).2.1.1
  · exact expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun j _ =>
      expect_le (Three.series_nonempty _ _) fun w _ => (h _ _).2.1.2
  · exact expect_le_expect fun i _ => expect_le_expect fun j _ => expect_le_expect fun w _ =>
      (h _ _).2.2

lemma flash_range (hθ : 0 < θ) (hu : θ ≤ 1) (U : Batch) (m : ℕ) (z : O) (t : ℝ)
    (k : ℕ) (ξ : AddChar (Γ n) ℂ) :
    flash U n m z t θ k ξ ∈ Set.Icc (0:ℝ) 1 :=
  flare_range _ (beacon_mean hθ hu U m z t ξ).2.1

lemma spark (hk : 0 < k) {b x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ≤ b + 4*x) (hb : 0 ≤ b) :
    min y (4/k) ≤ b + 8/k * flare k x := by
  have h₁ : (0:ℝ) < k := by positivity
  have h₂ := flare_lower k hx
  have h₃ := flare_range k hx
  have h₄ := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h₃.2)
  have h₅ := mul_le_mul_of_nonneg_left (min_le_right y (4/(k:ℝ))) h₃.1
  have h₆ := mul_le_mul_of_nonneg_right (min_le_left y (4/(k:ℝ))) (sub_nonneg.mpr h₃.2)
  have he : x * (1-flare k x) ≤ flare k x/k := by
    rw [le_div_iff₀ h₁]
    exact (by rw [mul_comm,← mul_assoc]; exact h₂)
  rw [div_eq_mul_inv] at he
  simp only [div_eq_mul_inv] at h₅ h₆ ⊢
  linarith only [h₄,h₅,h₆,he,mul_nonneg hb h₃.1]

end
end Sixteen.Front.Slide

end

section
-- GlintPrice
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}
variable {U : Batch} {k : ℕ} {r s d l : ℝ}
open Project Placement Angles
variable {x : ℤ} {qf : Flat m z ε x (scaleT t)} {i : Vertex} {p : Γ n → ℂ}

def floorCost (w : AddChar (Γ n) ℂ → ℝ) (p : Γ n → ℂ) (r : ℝ) :=
  pool (fun ξ => min (w ξ) r) p

lemma flash_split (ht : 2 ≤ log t) (hh : entryCut t ≤ θ)
    (hθ : 0 < θ) (hu : θ ≤ 1) (hk : 0 < k) (U : Batch) (z : O) (m : ℕ)
    (p : Γ n → ℂ) :
    floorCost (((rootsBox m t).pair U).intensity (gridMap n) z) p (4/k) ≤
      pool (wage U n m z t θ) p + 8/k * pool (flash U n m z t θ k) p := by
  unfold floorCost pool
  rw [mul_expect,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  obtain ⟨h₁,h₂,_⟩ := beacon_mean hθ hu U m z t ξ
  have h₃ := light_split ht hh U z m ξ
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (spark hk h₂ (by linarith only [h₁,h₃])
    (wage_nonneg ht hh ξ)) (sq_nonneg _)

lemma flash_low (h : calm qf n ρ θ e K₀) (hθ : 0 < θ) (hu : θ ≤ 1) (hk : 0 < k)
    (hU : thin m ρ t U) (j : ℕ) (ha : 0 < a) (he : 0 < e) (hY : 0 ≤ Y)
    (h₀ : Y = qf.density * mass (qf.F n) i)
    (hs : 24 ≤ k * a * e)
    (hpaid : a*pool (flash U n m z t θ k) (datum qf n j i) ≤ 3*Y) :
    floorCost (((rootsBox m t).pair U).intensity (gridMap n) z) (datum qf n j i) (4/k) ≤
      2 * e * Y := by
  have hw := (h.2.2.2 U hU j i).1
  rw [mul_assoc,← h₀] at hw
  refine (flash_split h.1 h.2.1 hθ hu hk U z m _).trans ?_
  rw [show 2*e*Y=e*Y+e*Y by ring]
  apply add_le_add hw
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hpaid,mul_le_mul_of_nonneg_right hs hY]

lemma flash_limit {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∃ k : ℕ, 0 < k ∧ 24 ≤ k * a * e := by
  obtain ⟨k,hk⟩ := exists_nat_gt (24/(a*e))
  exact ⟨k,Nat.cast_pos.mp (lt_trans (by positivity) hk),
    by rw [mul_assoc];exact ((div_lt_iff₀ (by positivity)).mp hk).le⟩

end
end Sixteen.Front.Slide

end

section
-- OneScore
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}
variable {U : Batch} {k : ℕ} {r s d l : ℝ}
open Project Placement Angles
variable {x : ℤ} {qf : Flat m z ε x (scaleT t)} {i : Vertex} {p : Γ n → ℂ}
open Sieve Synthesis High Strict
variable {A J₀ J₁ : Row} {D : ℕ} {o : O} {v₀ : Dual (Γ n) → ℝ}
  {μ : ℝ}

def payable (μ a : ℝ) (v : Dual (Γ n) → ℝ) (p : Γ n → ℂ) :=
  ∃ (A J₀ J₁ : Row) (D : ℕ) (o : O) (d : ℝ),
    0 < d ∧ d ≤ 1/100000 ∧ 0 < μ ∧ clean (A ∪ (J₀ ∪ J₁)) o p ∧
    ∃ (k : ℕ) (C ρ V R δ L U E : ℝ),
      Calibration A J₀ J₁ (fun _ : Unit => D) (fun _ => a) k C ρ V ∧
      Tests A J₀ J₁ (fun _ : Unit => D) o
        (fun _ => through (fun ξ => a * v ξ) p) k ρ R δ L U E ∧
      price J₁ k ρ C ≤ (2+d)*μ ∧ 0 ≤ R ∧ 0 ≤ E ∧ 0 ≤ L ∧ 0 ≤ U ∧
      errors Unit J₁ k ρ V R δ L U E ≤ d*μ*(μ*sqVol p+a*pool v p)

lemma single_sum (v : Dual (Γ n) → ℝ) (p : Γ n → ℂ) (a : ℝ) :
    collected (fun _ : Unit => a) (fun ξ _ => v ξ) p = a*pool v p := by
  unfold collected
  simp only [WedgeGrid.localValue,sum_const,card_univ,Fintype.card_unit,nsmul_eq_mul,
    Nat.cast_one,one_mul,pool,mul_assoc,mul_expect]

lemma payable.single (h : payable μ a v₀ p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hv : ∀ ξ, v₀ ξ ∈ Set.Icc (0:ℝ) 1) :
    a*pool v₀ p ≤ 3*(μ*sqVol p) := by
  obtain ⟨A,J₀,J₁,D,o,d,hd,hd',hμ,hc,k,C,ρ,V,R,δ,L,U,E,hcal,ht,hprice,hR,hE,hL,hU,he⟩ := h
  let ψ (ξ) (_ : Unit) := v₀ ξ
  have hm : Masks (fun _ : Unit => a) ψ :=
    ⟨fun _ => ha,fun _ => ha',fun ξ _ => (hv ξ).1,fun ξ => by simpa [ψ] using (hv ξ).2⟩
  have gap : Gap d 1 1 := ⟨hd,hd',by norm_num,le_rfl,by linarith⟩
  have hle : (2+d)*μ*collected (fun _ : Unit => a) ψ p ≤
      ((2+d)*μ)^2*sqVol p + errors Unit J₁ k ρ V R δ L U E := by
    have h₁ := ht.saturation hcal hm hc hprice ((2+d)*μ)
    rw [show 2*((2+d)*μ) - (2+d)*μ = (2+d)*μ by ring] at h₁
    exact (le_add_of_nonneg_left (defect_nonneg _ _ _ _ _ _ _ _)).trans h₁
  rw [single_sum v₀] at hle
  have hp : 0 ≤ sqVol p := sum_nonneg fun _ _ => sq_nonneg _
  refine (bound_collect hd hd' hμ hp he hle).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hμ.le) hp

end
end Sixteen.Front.Slide

end

section
-- StepPrice
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}
variable {U : Batch} {k : ℕ} {r s d l : ℝ}
open Project Placement Angles
variable {x : ℤ} {qf : Flat m z ε x (scaleT t)} {i : Vertex} {p : Γ n → ℂ}
open Sieve Synthesis High Strict
variable {A J₀ J₁ : Row} {D : ℕ} {o : O} {v₀ : Dual (Γ n) → ℝ}
  {μ : ℝ}
variable {w : Dual (Γ n) → ℝ}

def stair (w : Dual (Γ n) → ℝ) (μ : ℝ) (p : Γ n → ℂ) (a : ℝ) :=
  ∃ v : Dual (Γ n) → ℝ, (∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ ξ, (a/2)^2 ≤ w ξ → 1/2 ≤ v ξ) ∧ payable μ a v p

lemma stair.next (hs : stair w μ p a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    floorCost w p (a^2) ≤ floorCost w p ((a/2)^2) + 6*a*(μ*sqVol p) := by
  obtain ⟨v,hv,hi,hp⟩ := hs
  have h₁ := hp.single ha ha' hv
  have h₂ : 2*a^2*pool v p ≤ 6*a*(μ*sqVol p) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ ha]
  refine le_trans ?_ (add_le_add le_rfl h₂)
  unfold floorCost pool
  rw [mul_expect,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  rw [← mul_assoc,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  dsimp only
  rcases le_total ((a/2)^2) (w ξ) with h|h
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by
      linarith only [sq_nonneg a,
        mul_le_mul_of_nonneg_left (hi ξ h) (sq_nonneg a)])
  rw [min_eq_left h]
  exact (min_le_left _ _).trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (hv ξ).1))

lemma floor_mono (w : Dual (Γ n) → ℝ) (p : Γ n → ℂ) (h : r ≤ s) :
    floorCost w p r ≤ floorCost w p s := by
  refine expect_le_expect fun ξ _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact min_le_min le_rfl h

theorem climb (ha : 0 < a) (ha' : a ≤ 1) (hμ : 0 < μ) (hr : 0 < r)
    (h : floorCost w p r ≤ s)
    (hs : ∀ b : ℝ, 0 < b → b ≤ a → r < b^2 → stair w μ p b) :
    floorCost w p (a^2) ≤ s + 12*a*(μ*sqVol p) := by
  have hp : 0 ≤ sqVol p := sum_nonneg fun _ _ => sq_nonneg _
  have ht : Tendsto (fun j : ℕ => ((1:ℝ)/2)^j*a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const a
  obtain ⟨j,hj⟩ := ((ht.pow 2).eventually (gt_mem_nhds (by simpa using hr : (0:ℝ)^2 < r))).exists
  have hi (j : ℕ) (b : ℝ) (hb : 0 < b) (hb' : b ≤ a) (hc : ((1/2)^j*b)^2 < r) :
      floorCost w p (b^2) ≤ s + 12*b*(μ*sqVol p) := by
    induction j generalizing b with
    | zero =>
      rw [pow_zero,one_mul] at hc
      exact ((floor_mono _ _ hc.le).trans h).trans (le_add_of_nonneg_right (by positivity))
    | succ k ih =>
      by_cases hu : b^2 ≤ r
      · exact ((floor_mono _ _ hu).trans h).trans (le_add_of_nonneg_right (by positivity))
      have hd := ih (b/2) (by positivity) (by linarith) (by
        rw [pow_succ ((1:ℝ)/2) k,mul_assoc,show (1:ℝ)/2*b=b/2 by ring] at hc
        exact hc)
      have hf := (hs b hb hb' (lt_of_not_ge hu)).next hb.le (hb'.trans ha')
      linarith only [hd,hf]
  exact hi j a ha le_rfl hj

end
end Sixteen.Front.Slide

end

section
-- LowPayment
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}
variable {U : Batch} {k : ℕ} {r s d l : ℝ}
open Project Placement Angles
variable {x : ℤ} {qf : Flat m z ε x (scaleT t)} {i : Vertex} {p : Γ n → ℂ}
open Sieve Synthesis High Strict
variable {A J₀ J₁ : Row} {D : ℕ} {o : O} {v₀ : Dual (Γ n) → ℝ}
  {μ : ℝ}

def LowBill (U : Batch) (n m : ℕ) [Fintype (Γ n)] (z : O)
    (t e θ a μ : ℝ) (p : Γ n → ℂ) :=
  ∃ k : ℕ, 0 < k ∧ ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ 24 ≤ k*s*e ∧
    payable μ s (flash U n m z t θ k) p ∧
    ∀ b : ℝ, 0 < b → b ≤ a → 4/k < b^2 →
      stair (((rootsBox m t).pair U).intensity (gridMap n) z) μ p b

lemma LowBill.price (hp : 0 < qf.density) (he : 0 < e) (ha : 0 < a) (ha' : a ≤ 1)
    (hθ : 0 < θ) (hu : θ ≤ 1)
    (h : calm qf n ρ θ e K₀) (hU : thin m ρ t U)
    (hs : sqVol (datum qf n j i) = mass (qf.F n) i)
    (hb : LowBill U n m z t e θ a qf.density (datum qf n j i)) :
    floorCost (((rootsBox m t).pair U).intensity (gridMap n) z)
        (datum qf n j i) (a^2) ≤
      (2*e+12*a)*(qf.density*mass (qf.F n) i) := by
  obtain ⟨k,hk,s,hs₀,hs₁,hsk,hpay,hstairs⟩ := hb
  have h₁ := hpay.single hs₀.le hs₁ (flash_range hθ hu U m z t k)
  rw [hs] at h₁
  have hv : 0 ≤ mass (qf.F n) i := hs ▸ (show 0 ≤ sqVol (datum qf n j i) from
    sum_nonneg fun _ _ => sq_nonneg _)
  have h₂ := flash_low h hθ hu hk hU j hs₀ he (mul_nonneg hp.le hv) rfl hsk h₁
  apply (climb ha ha' hp (by positivity) h₂ hstairs).trans
  rw [hs,add_mul]

end
end Sixteen.Front.Slide

end

section
-- Anchor
-- SPDX-License-Identifier: Apache-2.0







open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

/-- The fixed constants in the product test. They are chosen before the
frozen level and before the size of the prime box. -/
structure ProductData where
  S : ℕ
  F : ℕ
  G : ℕ
  M : ℕ
  D : ℕ
  H : ℕ
  e : ℕ
  α : ℝ
  δ : ℝ
  ρ : ℝ
  σ : ℝ
  θ : ℝ
  d : ℝ
  frame : Geometry.Frame S F G D M
  run : Schedule F D H e α
  ample : ∀ᶠ L : ℝ in atTop, 4 ≤ ∑ Q ∈ Strict.ample L α, selCost Q
  allow : Allow e δ ρ
  pos : 0 < σ
  small : σ ≤ 1/1000
  narrow : 16*σ ≤ ρ
  gain : 0 < θ
  little : 100000000*θ ≤ σ
  gap : Gap d θ (Products.reserve M H e)
  reward : Gap (16*σ) 1 (Products.reserve M H e)
  cut : 1000*d ≤ θ*σ

theorem product_data : Nonempty ProductData := by
  obtain ⟨S,F,G,D,hf⟩ := Geometry.design
  obtain ⟨M,hM⟩ := hf.frame
  have hF : 0 < F := by rw [hf.scale]; exact Nat.mul_pos (by decide) hf.nonzero
  obtain ⟨α,hα,hα',hA⟩ := Strict.width
  obtain ⟨H,e,hs⟩ := schedule hF hf.positive hα hα'
  obtain ⟨δ,ρ,ha⟩ := Products.allow e
  have hr : 0 < Products.reserve M H e := saving_pos hM.at_least hs.count_pos
  let σ := min (1/1600000) (min (ρ/16) (Products.reserve M H e/6400))
  have hp := ha.width
  have hσ : 0 < σ := by unfold σ; positivity
  have hs₁ : σ ≤ 1/1600000 := min_le_left _ _
  have hs₂ : σ ≤ ρ/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₃ : σ ≤ Products.reserve M H e/6400 := (min_le_right _ _).trans (min_le_right _ _)
  let θ := σ/100000000
  let d := θ*σ/1000
  have ht : 0 < θ := by unfold θ; positivity
  have hd : 0 < d := by unfold d; positivity
  have ht' : θ ≤ 1 := by unfold θ;linarith only [hs₁]
  have hg : Gap d θ (Products.reserve M H e) := by
    refine ⟨hd,?_,ht.le,ht',?_⟩ <;> unfold d
    · linarith only [hs₁,mul_le_of_le_one_left hσ.le ht']
    · linarith only [mul_le_mul_of_nonneg_left hs₃ ht.le,mul_pos ht hσ]
  have hg' : Gap (16*σ) 1 (Products.reserve M H e) :=
    ⟨by positivity,by linarith only [hs₁],zero_le_one,le_rfl,by linarith only [hs₃]⟩
  exact ⟨⟨S,F,G,M,D,H,e,α,δ,ρ,σ,θ,d,hM,hs,hA,ha,hσ,by linarith only [hs₁],
    by linarith only [hs₂],ht,by unfold θ; linarith,hg,hg',by unfold d;linarith⟩⟩

namespace ProductData
variable (p : ProductData)

def center := (p.D : ℤ)^2

lemma center_large : geoConst K + 2 ≤ |(p.center:ℝ)| := by
  have h := p.frame.sufficient
  have hp := geoConst_pos K
  rw [center,Int.cast_pow,Int.cast_natCast,abs_of_nonneg (sq_nonneg (p.D:ℝ))]
  exact h.trans (le_self_pow₀ (show 1 ≤ (p.D:ℝ) by linarith) (show 2 ≠ 0 by decide))

lemma portion : 0 < Geometry.fraction p.S p.F := by
  have hS : 0 < p.S := by have := p.frame.precise.1; omega
  have hF := p.run.pos
  unfold Geometry.fraction
  positivity

lemma buffer : 0 < Products.reserve p.M p.H p.e :=
  saving_pos p.frame.at_least p.run.count_pos

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- DualPrice
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable (p : ProductData) {U V W : ℝ}

def rate := 1-p.θ+p.d/4
def fee := p.θ*(1+3*p.σ)

lemma dl : p.d ≤ p.σ/1000 := by
  linarith only [p.cut,mul_le_of_le_one_left p.pos.le p.gap.right]

lemma gl : p.θ ≤ 1/4 := by linarith only [p.little,p.small]

lemma rl : 0 ≤ p.rate := by unfold rate;linarith only [p.gl,p.gap.pos]
lemma fl : 0 ≤ p.fee := by have := p.gain;have := p.pos;unfold fee; positivity

lemma off_rate : 1+p.d/4 ≤ p.rate*(1+2*p.θ) := by
  unfold rate
  linarith only [p.gain,mul_pos p.gain p.gap.pos,mul_le_mul_of_nonneg_left p.gl p.gain.le]

lemma peak_rate : 1+p.d/4 ≤ p.rate+p.fee*((1-p.σ)*(1-p.σ)) := by
  unfold rate fee
  have hs : 0 ≤ p.σ*(1-5*p.σ+3*p.σ^2) := mul_nonneg p.pos.le
    (by linarith only [p.small,sq_nonneg p.σ])
  linarith only [mul_nonneg p.gain.le hs]

lemma total_rate :
    p.rate*(2+4*p.d)+p.fee*(2-16*p.σ)+p.d/20 ≤ 2-p.d := by
  unfold rate fee
  have h₁ := mul_le_mul_of_nonneg_left p.gap.fine p.gap.pos.le
  have h₂ := mul_nonneg p.gain.le (sq_nonneg p.σ)
  linarith only [h₁,h₂,p.cut,mul_pos p.gain p.gap.pos,p.gap.pos]

lemma total (hW : 0 ≤ W) (hU : U ≤ (2+4*p.d)*W) (hV : V ≤ (2-16*p.σ)*W) :
    p.rate*U+p.fee*V+p.d/20*W ≤ (2-p.d)*W := by
  have h := mul_le_mul_of_nonneg_right p.total_rate hW
  linarith only [h,mul_le_mul_of_nonneg_left hU p.rl,mul_le_mul_of_nonneg_left hV p.fl]

def label (x : ℝ) : ℝ := if x ≤ 1-p.σ/2 then (1+2*p.θ)*x else x

lemma label_bounds {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1) :
    x ≤ p.label x ∧ p.label x ≤ Flex.boost x := by
  unfold label
  split
  next h =>
    refine ⟨by linarith only [mul_nonneg hx p.gain.le],?_⟩
    unfold Flex.boost
    have hc : 2000000*p.θ ≤ 1-x := by linarith only [h,p.little,p.gain]
    linarith only [mul_le_mul_of_nonneg_left hc hx]
  next => exact ⟨le_rfl, Flex.boost_lower hx ht⟩

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Receipt
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

variable {ι : Type} [Fintype ι] {n : ℕ} [Fintype (Γ n)] {a : ι → ℝ}
  {ψ : Dual (Γ n) → ι → ℝ} {P : Γ n → ℂ}
  {A J₀ J₁ : Row} {D : ι → ℕ} {o : O} {μ d e : ℝ}

/-- The output of a sieve for an arbitrary list of multipliers. -/
structure Receipt (A J₀ J₁ : Row) (D : ι → ℕ) (o : O)
    (a : ι → ℝ) (ψ : Dual (Γ n) → ι → ℝ) (P : Γ n → ℂ) (μ d : ℝ) : Prop where
  pos : 0 < μ
  masks : Masks a ψ
  data : clean (A ∪ (J₀ ∪ J₁)) o P
  paid : ∃ (k : ℕ) (C ρ V R δ L U E : ℝ),
    Calibration A J₀ J₁ D a k C ρ V ∧
    Tests A J₀ J₁ D o (channel a ψ P) k ρ R δ L U E ∧
    price J₁ k ρ C ≤ (2+d)*μ ∧
    0 ≤ R ∧ 0 ≤ E ∧ 0 ≤ L ∧ 0 ≤ U ∧
    errors ι J₁ k ρ V R δ L U E ≤ d*μ*funds a ψ P μ

lemma collect_nn (h : Masks a ψ) (P : Γ n → ℂ) : 0 ≤ collected a ψ P := by
  apply expect_nonneg
  exact fun ξ _ => mul_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (h.pos i) (h.nonneg ξ i)) (sq_nonneg _)

lemma funds_nn (h : Masks a ψ) (hμ : 0 < μ) (P : Γ n → ℂ) :
    0 ≤ funds a ψ P μ := add_nonneg (mul_nonneg hμ.le
  (sum_nonneg fun _ _ => sq_nonneg _)) (collect_nn h P)

namespace Receipt
variable (h : Receipt A J₀ J₁ D o a ψ P μ d)
include h

theorem upper (hd : 0 < d) (hd' : d ≤ 1/100000) :
    collected a ψ P ≤ (2+4*d)*μ*sqVol P := by
  obtain ⟨k,C,ρ,V,R,δ,L,U,E,hc,ht,hp,_,_,_,_,he⟩ := h.paid
  refine bound_collect hd hd' h.pos (sum_nonneg fun x _ => sq_nonneg _) he ?_
  have hx := ht.saturation hc h.masks h.data hp ((2+d)*μ)
  rw [show 2*((2+d)*μ) - (2+d)*μ = (2+d)*μ by ring] at hx
  exact (le_add_of_nonneg_left (defect_nonneg _ _ _ _ _ _ _ _)).trans hx

lemma mono (he : d ≤ e) : Receipt A J₀ J₁ D o a ψ P μ e := by
  obtain ⟨k,C,ρ,V,R,δ,L,U,E,hc,ht,hp,hR,hE,hL,hU,he'⟩ := h.paid
  exact ⟨h.pos,h.masks,h.data,k,C,ρ,V,R,δ,L,U,E,hc,ht,
    hp.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) h.pos.le),
    hR,hE,hL,hU,he'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he h.pos.le) (funds_nn h.masks h.pos P))⟩

end Receipt

variable {v : Dual (Γ n) → ℝ} {b : ℝ} {N : ℕ}

abbrev Scalar (A J₀ J₁ : Row) (N : ℕ) (o : O)
    (b : ℝ) (v : Dual (Γ n) → ℝ) (P : Γ n → ℂ) (μ d : ℝ) :=
  Receipt A J₀ J₁ (fun _ : Unit => N) o (fun _ => b) (fun ξ _ => v ξ) P μ d

lemma scalar_payable (hd : 0 < d) (hd' : d ≤ 1/100000)
    (h : Scalar A J₀ J₁ N o b v P μ d) : Slide.payable μ b v P := by
  obtain ⟨k,C,ρ,V,R,δ,L,U,E,hc,ht,hp,hR,hE,hL,hU,he⟩ := h.paid
  rw [funds,Slide.single_sum] at he
  exact ⟨A,J₀,J₁,N,o,d,hd,hd',h.pos,h.data,k,C,ρ,V,R,δ,L,U,E,hc,ht,hp,hR,hE,hL,hU,he⟩

lemma scalar_ledger (hd : 0 < d) (h : Scalar A J₀ J₁ N o b v P μ d) :
    Ledger A J₀ J₁ (fun _ : Unit => N) o (fun _ => b) (fun ξ _ => v ξ)
      P () μ d 1 (b*pool v P) := by
  refine ⟨h.pos,h.masks,h.data,?_,h.paid⟩
  rw [Slide.single_sum,show collected (fun _ : Unit => b) (cut () (fun ξ _ => v ξ)) P = 0
    by simp [collected,Sixteen.WedgeGrid.localValue,Strict.cut,pool]]
  rw [mul_zero, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg hd.le (funds_nn h.masks h.pos P))

end
end Sixteen.Front.Bridge

end

section
-- Closure
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Angles (Flat central)
open Seats
namespace ProductData

variable (p : ProductData) {m k n T : ℕ} {z : O} {ε η : ℝ} {J : Ideal O}

/-- Information from the unit sample needed by the semiprime argument. -/
def Tested [Fintype (O ⧸ J)] (q : Flat m z ε p.center T) (n : ℕ) [Fintype (Γ n)]
    (k : ℕ) (hj : J ≤ frozenLevel m) (π₀ : Γ n →+ (O ⧸ J)) : Prop :=
  ∃ (μ : Batch) (β δ γ R τ : ℝ) (H : ℕ),
    Atlas μ n H z m β δ γ R τ ∧
    Closeout k (stamp R z) (Geometry.cutoff (frozenLevel m)) ∧
    SparseRationals μ (gridMap n) z τ R (midH T) ∧ β ≤ p.σ ∧
    scale_ok T τ ∧ (∃ t, μ.safe m t) ∧
    Fits z m (gridSide Angles.portion T) ε μ.raw ∧
    ∀ i, 0 < mass (q.F n) i → Paid q hj π₀ p.α p.d p.σ μ i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem conclude [Fintype (O ⧸ J)] {q : Flat m z ε p.center T}
    {N : ℕ} (g : Grid q) [Fintype (Γ g.n)]
    (hj : J ≤ frozenLevel m) (heq : J = surround (frozenLevel m) k)
    (hs : Sweep p.F p.H p.e N T p.M p.D (frozenLevel m) J hj
      p.δ p.ρ (Products.factor p.ρ T) p.α)
    (ha : Acoustic (frozenLevel m) p.M p.D p.G (minorQ p.ρ T) T k p.ρ)
    (hm : small_marks m z T) (he : 0 < ε) (he' : ε ≤ 1/100000)
    (hq : central q) (π₀ : Γ g.n →+ (O ⧸ J))
    (hg : ∀ B : ℕ, Geometry.fraction p.S p.F*T ≤ B →
      (B:ℝ) ≤ (T:ℝ)/64 → Tuned q π₀ B η)
    (hw : p.Tested q g.n k hj π₀) : Success g (2-p.d) := by
  obtain ⟨μ,β,δ,γ,R,τ,H,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hw
  have hl : gridSide Angles.portion T < g.n := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact lt_of_le_of_lt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)) g.lo
  have hu : (g.n:ℝ) ≤ (1+1/100000:ℝ)*gridSide Angles.portion T :=
    g.hi.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h : Hall p.S p.F p.G p.M p.D p.e p.H N T m g.n k (minorQ p.ρ T)
      z p.α ε p.δ p.ρ τ p.σ μ q hj π₀ :=
    ⟨p.frame,hs,ha,⟨R,β,δ,γ,H,h₀,h₁,h₂,h₃⟩,h₄,p.pos,p.small,p.narrow,h₅,
      hq,hm,hl,hu,he',heq,η,hg⟩
  exact ⟨μ.I,inferInstance,inferInstance,μ.raw,h₆,h.bound p.reward h₇⟩

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Subsequence
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Angles (Flat central)
open Seats
namespace ProductData

variable (p : ProductData) {m k n T : ℕ} {z : O} {ε η : ℝ} {J : Ideal O}

def tile : ℝ := min (Geometry.fraction p.S p.F) (1/256)

lemma tile_pos : 0 < p.tile := lt_min p.portion (by norm_num)

def TrialAt (z : O) (m k : ℕ) (ε t : ℝ) :=
  ∀ (q : Flat m z ε p.center (scaleT t)), central q → seated q →
    ∀ g : Grid q, let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
    ∀ [Fintype (O ⧸ surround (frozenLevel m) k)]
      (π₀ : Γ g.n →+ (O ⧸ surround (frozenLevel m) k)),
      Chart (gridMap g.n) π₀ → p.Tested q g.n k (inside (frozenLevel m) k) π₀

def Trials (z : O) (m k : ℕ) :=
  ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/100000 →
    ∀ᶠ t : ℝ in atTop, Sixteen.Aux.Good t → p.TrialAt z m k ε t

lemma has_chart {q : Flat m z ε p.center T} (g : Grid q) [Fintype (Γ g.n)]
    (hT : 256 ≤ T) (π₀ : Γ g.n →+ (O ⧸ J))
    (hg : ∀ B : ℕ, p.tile*T ≤ B → (B:ℝ) ≤ (T:ℝ)/64 → Tuned q π₀ B η) :
    Chart (gridMap g.n) π₀ := by
  apply (hg ⌈p.tile*T⌉₊ (Nat.le_ceil _) ?_).chart
  refine (Nat.ceil_lt_add_one (mul_nonneg p.tile_pos.le (Nat.cast_nonneg T))).le.trans ?_
  have hu := mul_le_mul_of_nonneg_right (show p.tile ≤ 1/256 from min_le_right _ _)
    (Nat.cast_nonneg (α:=ℝ) T)
  linarith only [hu,show (256:ℝ) ≤ T by exact_mod_cast hT]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem finish_at (hx : p.Trials z m k) (he : 0 < ε) (he' : ε ≤ 1/100000) (η : ℝ) :
    ∃ᶠ t : ℝ in atTop, ∀ (q : Flat m z ε p.center (scaleT t)), central q → seated q →
      ∀ g : Grid q, Prepared q g (surround (frozenLevel m) k) p.tile η →
        let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
        Success g (2-p.d) := by
  let I := frozenLevel m
  let J := surround I k
  have hi : I ≠ 0 := frozenLevel_ne m
  have hj : J ≠ 0 := surround_ne hi k
  have hji : J ≤ I := inside I k
  let _ := finite_res hi
  let _ := Fintype.ofFinite (O ⧸ I)
  let _ := finite_res hj
  let _ := Fintype.ofFinite (O ⧸ J)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Products.sweep p.frame p.run p.allow hj hji)
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((hx he he').and (scaleT_atTop.eventually
    ((acoustic p.frame p.allow I hi k).and ((marks m z).and (eventually_ge_atTop 256)))))
  apply frequently_atTop.mpr
  intro x
  obtain ⟨t,ht,hg,l,hl,h⟩ := p.run.synchronize N (max x U)
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
  obtain ⟨hw,ha,ho,hT⟩ := hU t ht₂
  have hsl : Sweep p.F p.H p.e l (scaleT t) p.M p.D I J hji p.δ p.ρ
      (Products.factor p.ρ (scaleT t)) p.α := by
    rw [h]
    exact hN l hl
  refine ⟨t,ht₁,?_⟩
  intro q hc hs g hprep
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  obtain ⟨π₀,hπ⟩ := hprep
  exact p.conclude g hji rfl hsl ha ho he he' hc π₀ (η:=η)
    (fun B hb => hπ B ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hb))
    (hw hg q hc hs g π₀ (p.has_chart g hT π₀ hπ))

theorem seated_estimate (hz : enough m z) (hx : p.Trials z m k) :
    SeatedEstimate z (2-p.d) := by
  refine ⟨m,p.center,surround (frozenLevel m) k,p.tile,p.center_large,hz,
    surround_ne (frozenLevel_ne m) k,inside _ _,p.tile_pos,?_⟩
  intro η _ _
  apply Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1/100000 by norm_num))]
    with ε he he'
  exact p.finish_at hx he (le_of_lt he') η

theorem represents (ha : Admissible z)
    (hs : ∃ᶠ Y : ℕ in atTop, ∃ k, p.Trials z (freezeStep Y) k) : Represents z := by
  obtain ⟨Y,⟨k,hk⟩,he⟩ := (hs.and_eventually (enough_large z)).exists
  exact of_seated_estimate ha (sub_lt_self 2 p.gap.pos) (p.seated_estimate he hk)

end ProductData

end
end Sixteen.Front.Bridge

end
