import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup001
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup006
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup017
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup020
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup022
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup025

-- SPDX-License-Identifier: Apache-2.0

section
-- ThirdLoss
/- The arguments with edge labels and masses adapt Sixteen.FiberScale and
   Sixteen.Mid, based on the conductor 20 proof (d6fe13e96, Apache-2.0). -/
open Seven
open scoped Classical BigOperators
open Finset Filter Real
namespace Sixteen.Three
noncomputable section
open Sixteen.Aux Sixteen.ConeSelection

set_option maxRecDepth 4096 in
def pool (m : ℕ) (t : ℝ) (V : Finset ℤ) := (block m t V).image fun i => (unitScale m i : O)

variable {m b n : ℕ} {t c C ε δ a v D A : ℝ} {V : Finset ℤ} {z : O}

set_option maxRecDepth 4096 in
lemma val_inj (hm : 0 < m) : Function.Injective (fun i => (unitScale m i : O)) :=
  fun _ _ h => unitScale_injective hm (Units.ext h)

set_option maxRecDepth 4096 in
def poolEquiv (hm : 0 < m) (t : ℝ) (V : Finset ℤ) :
    ↥(block m t V) ≃ ↥(pool m t V) :=
  Equiv.ofBijective (fun i : ↥(block m t V) => (⟨(unitScale m i.val : O), mem_image.mpr
    ⟨i.val, i.property, rfl⟩⟩ : ↥(pool m t V))) (by
    constructor
    · exact fun _ _ h => Subtype.ext (val_inj hm (congrArg Subtype.val h))
    · intro u
      obtain ⟨i,hi,he⟩ := mem_image.mp u.property
      exact ⟨⟨i,hi⟩, Subtype.ext he⟩)

set_option maxRecDepth 4096 in
lemma hits_eq [Fintype (Γ n)] (hm : 0 < m) (hV : V.Nonempty) (i j : Fin 4) (a : ℝ) :
    hits n m (z*direction i j) t V a =
      fiberEvent (edgeLabels (gridMap n) z (positions root16) (poolEquiv hm t V) i j) a := by
  have hp : 0 < ((block m t V).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (block_nonempty _ _ hV))
  ext ξ
  simp only [hits, fiberEvent, mem_filter, mem_univ, true_and, fiberMultiplier,
    Fintype.expect_eq_sum_div_card]
  change _ ↔ a ≤ ‖(∑ w : ↥(block m t V), ξ (unitQ (gridMap n) m (z * direction i j) w.val)) /
    (Fintype.card ↥(block m t V) : ℂ)‖
  rw [show (∑ w : ↥(block m t V), ξ (unitQ (gridMap n) m (z * direction i j) w.val)) =
      ∑ w ∈ block m t V, ξ (unitQ (gridMap n) m (z * direction i j) w) from
      fiber_sum_reindex (s := block m t V) (Equiv.refl _) (fun w => ξ (unitQ (gridMap n) m (z*direction i j) w))]
  rw [Fintype.card_coe, norm_div,Complex.norm_natCast,le_div_iff₀ hp]

section Generic
variable {G R : Type*} [AddCommGroup G] [Fintype G] [CommRing R]
    (φ : R →+ G) (x : R) (p : Fin 4 → R) (U : Finset R) (F : Fin 4 → G → ℝ)

set_option maxRecDepth 4096 in
def cut (M : SixArray) (a D : ℝ) (i j : Fin 4) :=
  if i ≠ j ∧ a ≤ ‖M i j‖ then D else 0

set_option maxRecDepth 4096 in
lemma cut_pos (M : SixArray) (a : ℝ) (hD : 0 ≤ D) (i j : Fin 4) :
    0 ≤ cut M a D i j := by unfold cut; split <;> first | assumption | exact le_rfl

set_option maxRecDepth 4096 in
lemma cut_reduce (ha : 0 ≤ a) (hD : 0 ≤ D) (ξ : AddChar G ℂ) :
    lowSquareLoss φ x p U F D ξ ≤ 5*a*spectralPower F ξ +
      (∑ i, ∑ j, cut (edgeSymbol φ x p U ξ) a D i j) * spectralPower F ξ := by
  let M := edgeSymbol φ x p U ξ
  have h₀ : 0 ≤ ∑ i, ∑ j, cut M a D i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => cut_pos M a hD i j
  have hp := spectralPower_nonneg F ξ
  rw [← add_mul]
  unfold lowSquareLoss
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_right _ hp
    by_cases hb : ∃ i j, i ≠ j ∧ a ≤ ‖M i j‖
    · obtain ⟨i,j,hij,he⟩ := hb
      have hj := single_le_sum (f:=cut M a D i) (fun j _ => cut_pos M a hD i j) (mem_univ j)
      rw [cut,ite_eq_left ⟨hij,he⟩] at hj
      exact h.trans ((hj.trans (single_le_sum (f:=fun i => ∑ j, cut M a D i j)
        (fun i _ => sum_nonneg fun j _ => cut_pos M a hD i j) (mem_univ i))).trans
          (le_add_of_nonneg_left (by positivity)))
    push Not at hb
    exact (squareCost_le_five M ha (fun i j hij => (hb i j hij).le)).trans
      (le_add_of_nonneg_right h₀)
  · exact mul_nonneg (add_nonneg (by positivity) h₀) hp

set_option maxRecDepth 4096 in
theorem low_loss (ha : 0 ≤ a) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hind : ∀ i y, F i y = 0 ∨ F i y = 1)
    (hmass : ∀ i j, i ≠ j → ∀ k,
      upperMass (fun ξ => ‖realTransform (F k) ξ‖^2)
        (fun ξ => ‖edgeSymbol φ x p U ξ i j‖) a ≤ A) :
    (𝔼 ξ, lowSquareLoss φ x p U F D ξ) ≤ 5*a*totalMass F + 64 * (D * A) := by
  have he (i j k) :
      (𝔼 ξ, cut (edgeSymbol φ x p U ξ) a D i j * ‖realTransform (F k) ξ‖^2) ≤ D*A := by
    by_cases hij : i = j
    · simp [cut,hij,mul_nonneg hD hA]
    have hu := mul_le_mul_of_nonneg_left (hmass i j hij k) hD
    unfold upperMass at hu
    rw [mul_expect] at hu
    refine le_trans (le_of_eq ?_) hu
    exact expect_congr rfl fun ξ _ => by simp [cut,hij,ite_mul,mul_ite]
  refine (expect_le_expect (s:=univ) fun ξ _ => cut_reduce φ x p U F ha hD ξ).trans ?_
  rw [expect_add_distrib,← mul_expect,spectralPower_of_indicator F hind]
  refine add_le_add le_rfl ?_
  simp only [spectralPower,power6,sum_mul,mul_sum,expect_sum_comm]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => he j k i) ?_
  simp
  linarith

end Generic

variable (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem low_bound (hm : 0 < m) (hV : V.Nonempty) (ht : SlideReady m z δ t)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hs : ∀ i j, i ≠ j → Supply m (z*direction i j) t c V)
    {C₀ : ℝ} (h : LowBand t v C₀ m) (hG : Good t) :
    (𝔼 ξ, lowSquareLoss (gridMap g.n) z (positions root16) (pool m t V) (q.F g.n) D ξ) ≤
      (20*step t v V + 64 * (D * (4/(exp (-C₀)/64)) / (v*sqrt v))) * totalMass (q.F g.n) := by
  obtain ⟨r,hr,hL⟩ := hG
  have h₀ := h.vpos
  have ht' := ht.pos
  have hl : 0 < log t := h.log_pos
  have ha : 0 ≤ 4*step t v V := by unfold step lowBase; positivity
  have hS : 0 ≤ totalMass (q.F g.n) := le_trans (sum_nonneg fun _ _ => sq_nonneg _)
    (binary_mass _ (q.F_indicator (q.cell_injective g.inj)) 0)
  have hn : 0 < g.n := by
    have hn' := g.lo
    exact Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (by positivity) hn')
  refine le_trans (low_loss _ _ _ _ _ ha hD
    (show 0 ≤ 4/(exp (-C₀)/64) * totalMass (q.F g.n) / (v * sqrt v) by positivity)
    (q.F_indicator (q.cell_injective g.inj)) ?_) (le_of_eq (by ring))
  intro i j hij k
  have u := hs i j hij
  rw [edge_upper_mass _ _ _ (poolEquiv hm t V), ← hits_eq hm hV]
  exact weight_bound q g ht he he' hc (by positivity) u h.first k (u.setup h hr hL hn)

end
end Sixteen.Three

end

section
-- LowTail
open scoped Classical BigOperators
open Real Finset Filter
namespace Sixteen.Three
noncomputable section
open Sixteen.Aux Sixteen.ConeSelection

variable {m b : ℕ} {t C₀ c C ε δ e a : ℝ} {z : O}

set_option maxRecDepth 4096 in
def topCut (t : ℝ) := (log t)^7/t^100
set_option maxRecDepth 4096 in
def sample (t : ℝ) := (log t)^8

set_option maxRecDepth 4096 in
lemma topCut_eq (t : ℝ) : topCut t = log t * entryCut t := by
  rw [topCut,entryCut,pow_succ',mul_div_assoc]

set_option maxRecDepth 4096 in
lemma sample_eventually (K : ℝ) :
    ∀ᶠ t in atTop, K ≤ sample t ∧ sample t ≤ t^5 := by
  filter_upwards [((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp tendsto_log_atTop).eventually
    (eventually_ge_atTop K),eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    ((tendsto_exp_div_pow_atTop 8).comp tendsto_log_atTop).eventually
    (eventually_ge_atTop 1)] with t h ht hl hp
  change 1 ≤ exp (log t)/(log t)^8 at hp
  rw [exp_log (zero_lt_one.trans_le ht),one_le_div (by positivity)] at hp
  exact ⟨h,hp.trans (le_self_pow₀ ht (by decide))⟩

set_option maxRecDepth 4096 in
lemma step_price (hb : 0 < b) (ht : 0 < t) (hl : 1 ≤ log t) :
    step t (sample t) (levelsV b t) * t^100 * log t ≤ 1 := by
  have hlog := zero_lt_one.trans_le hl
  have hg : (log t)^12 ≤ sqrt (levelsV b t).card := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    exact levels_count hb t
  have hp : 0 < sqrt (levelsV b t).card := (by positivity : 0 < (log t)^12).trans_le hg
  rw [step,sample,lowBase,← mul_div_assoc,div_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),one_mul]
  have hs : sqrt (log t) ≤ log t :=
    sqrt_le_iff.mpr ⟨hlog.le,le_self_pow₀ hl (by decide)⟩
  calc
    _ ≤ (log t)^8 * log t * t^100 * log t := by gcongr
    _ = t^100 * (log t)^10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl (by decide : 10 ≤ 12)).trans hg)
      (by positivity)

set_option maxRecDepth 4096 in
lemma event_price (ht : 0 < t) (hl : 1 ≤ log t) {K : ℝ} (hk : 0 ≤ K) :
    topCut t * K / (sample t * sqrt (sample t)) * t^100 * log t ≤ K := by
  have hlog := zero_lt_one.trans_le hl
  have hs : 1 ≤ sqrt (sample t) := one_le_sqrt.mpr (one_le_pow₀ hl)
  have hp := zero_lt_one.trans_le hs
  have hv : 0 < sample t := by unfold sample; positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hv.le hs) hk)
  rw [topCut,sample]
  field_simp
  exact le_rfl

set_option maxRecDepth 4096 in
lemma rate (hb : 0 < b) (ht : 0 < t) (hl : 1 ≤ log t) (hC : 0 < C₀)
    (he : 0 < e) (ha : 0 < a) (hd : a ≤ c*t^100)
    (hk : (20+64*C₀)/(e*a) ≤ log t) :
    20*step t (sample t) (levelsV b t) +
      64*(topCut t * C₀ / (sample t * sqrt (sample t))) ≤ e*c := by
  have hlog := zero_lt_one.trans_le hl
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd he.le) hlog.le
  rw [div_le_iff₀ (by positivity)] at hk
  apply le_of_mul_le_mul_right _ (by positivity : 0 < t^100 * log t)
  linarith only [step_price hb ht hl, event_price ht hl hC.le, hk, h]

set_option maxRecDepth 4096 in
theorem supply_all (hb : 0 < b) (hm : 0 < m) (hz : z ≠ 0) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ i j, i ≠ j → Supply m (z*direction i j) t c (levelsV b t) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ h => (h hij).elim)
  exact (supply_eventually hb hm (mul_ne_zero hz (square_direction_ne hij)) hc).mono fun _ hh _ => hh

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem low_eventually (hb : 0 < b) (hm : 0 < m) (hz : z ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (h : 0 < e) :
    ∀ᶠ t : ℝ in atTop, Good t →
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
      (𝔼 ξ, lowSquareLoss (gridMap g.n) z (positions root16) (pool m t (levelsV b t))
        (q.F g.n) (topCut t) ξ) ≤ e*q.density*totalMass (q.F g.n) := by
  obtain ⟨a,b',ha,_,hp⟩ := scaleT_density m hz
  obtain ⟨C₀,K,hC,hK,hb₀⟩ := lowBand_eventually hm
  let K₁ := 4/(exp (-C₀)/64)
  filter_upwards [supply_all hb hm hz hc,slideReady_eventually hm z hd,hp,hb₀,sample_eventually K,
    tendsto_log_atTop.eventually (eventually_ge_atTop ((20+64*K₁)/(e*a)))]
    with t hs ht hden hb' hv hk hG q g _
  have hV : (levelsV b t).Nonempty := card_pos.mp (by rw [levels_card hb]; omega)
  have hD : 0 ≤ topCut t := by
    have ht' := ht.pos
    have hl := zero_lt_one.trans_le ht.loglarge
    unfold topCut
    positivity
  have hS : 0 ≤ totalMass (q.F g.n) := le_trans (sum_nonneg fun _ _ => sq_nonneg _)
    (binary_mass _ (q.F_indicator (q.cell_injective g.inj)) 0)
  exact (low_bound q g hm hV ht he he' hc.le hD hs (hb' _ hv.1 hv.2) hG).trans
    (mul_le_mul_of_nonneg_right (rate hb ht.pos ht.loglarge
      (show 0 < K₁ by unfold K₁; positivity) h ha (hden q).1 hk) hS)

end
end Sixteen.Three

end

section
-- Horizontal
open Seven
open scoped Classical BigOperators
open Finset Filter
namespace Sixteen.Three
noncomputable section
open Sixteen.Aux Sixteen.ConeSelection

variable {m b : ℕ} {t c C ε δ e a D : ℝ} {V : Finset ℤ} {z : O}
    {G : Type*} [AddCommGroup G] [Fintype G] (φ : O →+ G) (p : Fin 4 → O)

def spinZ (z : O) (j : ℤ) : O := z * (vertical j : O)

def raw (z : O) (U : Finset O) (ξ : AddChar G ℂ) (i j : Fin 4) :=
  𝔼 u ∈ U, ξ (φ (z * (p j - p i) * u))

lemma raw_eq (z : O) (U : Finset O) (ξ : AddChar G ℂ) (i j : Fin 4) :
    ‖edgeSymbol φ z p U ξ i j‖ = ‖raw φ p z U ξ i j‖ := by
  rw [edgeSymbol, raw]
  simp_rw [displacement, mul_sub (z * (p j-p i)) _ 1, mul_one, map_sub, AddChar.map_sub_eq_div]
  rw [← expect_div,norm_div,AddChar.norm_apply,div_one]

lemma raw_cost (z : O) (U : Finset O) (ξ : AddChar G ℂ) :
    squareCost (edgeSymbol φ z p U ξ) = squareCost (raw φ p z U ξ) := by
  rw [squareCost,squareCost,raw_eq,raw_eq]

lemma raw_avg (hm : 0 < m) (t : ℝ) (V : Finset ℤ) (z : O) (ξ : AddChar G ℂ) (i j : Fin 4) :
    raw φ p z (pool m t V) ξ i j =
      𝔼 w ∈ V, raw φ p (spinZ z w) (unitPool m (scaleT t)) ξ i j := by
  have hu : Function.Injective (fun i => (Sixteen.unitScale m i : O)) :=
    fun _ _ h => Sixteen.unitScale_injective hm (Units.ext h)
  rw [raw,pool,expect_image (val_inj hm).injOn, block,expect_product,expect_comm]
  refine expect_congr rfl fun w _ => ?_
  rw [raw,unitPool,expect_image hu.injOn]
  refine expect_congr rfl fun i _ => ?_
  rw [spinZ,unitScale,Units.val_mul]
  simp only [vertical]
  congr 2
  ring

lemma avg_cost (hm : 0 < m) (t : ℝ) (V : Finset ℤ) (z : O) (ξ : AddChar G ℂ) :
    squareCost (edgeSymbol φ z p (pool m t V) ξ) ≤
      𝔼 w ∈ V, squareCost (edgeSymbol φ (spinZ z w) p (unitPool m (scaleT t)) ξ) := by
  simp_rw [raw_cost]
  have he : raw φ p z (pool m t V) ξ =
      fun i j => 𝔼 w ∈ V, raw φ p (spinZ z w) (unitPool m (scaleT t)) ξ i j :=
    funext fun i => funext fun j => raw_avg φ p hm t V z ξ i j
  rw [he]
  exact squareCost_avg V _

lemma avg_clip (hV : V.Nonempty) {x : ℤ → ℝ} {X : ℝ}
    (ha : 0 ≤ a) (he : 0 < e) (hD : (1+e)*a ≤ e*D) (hx : X ≤ 𝔼 w ∈ V, x w) :
    (if D < X then X else 0) ≤ (1 + e) * 𝔼 w ∈ V, if a < x w then x w else 0 := by
  have hp : 0 ≤ 𝔼 w ∈ V, if a < x w then x w else 0 := by
    refine expect_nonneg fun w _ => ?_
    split <;> linarith
  split
  · rename_i h
    have h₁ : (𝔼 w ∈ V, x w) ≤ a + 𝔼 w ∈ V, if a < x w then x w else 0 := by
      conv_rhs => lhs; rw [← expect_const hV a]
      rw [← expect_add_distrib]
      refine expect_le_expect fun w _ => ?_
      split <;> linarith
    linarith only [hD, mul_le_mul_of_nonneg_left (hx.trans h₁) (show 0 ≤ 1+e by positivity),
      mul_le_mul_of_nonneg_left h.le he.le]
  · positivity

lemma avg_high (hm : 0 < m) (hV : V.Nonempty) (ha : 0 ≤ a) (he : 0 < e)
    (hD : (1+e)*a ≤ e*D) (t : ℝ) (z : O) (F : Fin 4 → G → ℝ) :
    (𝔼 ξ, highSquareLoss φ z p (pool m t V) F D ξ) ≤
      (1+e) * 𝔼 w ∈ V, 𝔼 ξ, highSquareLoss φ (spinZ z w) p (unitPool m (scaleT t)) F a ξ := by
  rw [expect_comm V, mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  have h := mul_le_mul_of_nonneg_right (avg_clip hV ha he hD (avg_cost φ p hm t V z ξ))
    (spectralPower_nonneg F ξ)
  rw [mul_assoc,expect_mul] at h
  simpa only [ite_mul,zero_mul,highSquareLoss,squareLoss] using h

set_option maxRecDepth 4096 in
lemma clips (he : 0 < e) :
    ∀ᶠ t in atTop, 0 ≤ entryCut t ∧ (1+e)*entryCut t ≤ e*topCut t := by
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((1+e)/e))] with t ht hl
  have hp : 0 ≤ entryCut t := by unfold entryCut; positivity
  rw [div_le_iff₀ he, mul_comm _ e] at hl
  rw [topCut_eq,← mul_assoc]
  exact ⟨hp,mul_le_mul_of_nonneg_right hl hp⟩

set_option maxRecDepth 4096 in
theorem transfer_eventually (hb : 0 < b) (hm : 0 < m) (hz : z ≠ 0)
    (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hc : 0 < c) (h : 0 < e) :
    ∀ᶠ t : ℝ in atTop, Good t →
      ∀ (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)],
      (𝔼 ξ, squareLoss (gridMap g.n) z (positions root16) (pool m t (levelsV b t))
        (q.F g.n) ξ) ≤
      (1+e) * (𝔼 w ∈ levelsV b t, 𝔼 ξ, highSquareLoss (gridMap g.n) (spinZ z w)
        (positions root16) (unitPool m (scaleT t)) (q.F g.n) (entryCut t) ξ) +
        e*q.density*totalMass (q.F g.n) := by
  filter_upwards [low_eventually (C:=C) hb hm hz he he' hd hc h,clips h] with t ht hl hG q g _
  have hV : (levelsV b t).Nonempty := card_pos.mp (by rw [levels_card hb]; omega)
  rw [squareLoss_split _ _ _ _ _ (topCut t)]
  exact add_le_add (avg_high _ _ hm hV hl.1 h hl.2 t z _) (ht hG q g)

end
end Sixteen.Three

end

section
-- Square
/-!
Four translated prime counts on the oriented sides of a square.
Both horizontal edges have displacement in direction one.
The vertical edges have displacement in direction ζ.
The diagonal pairs need not be unit differences.
-/
open scoped ComplexConjugate Classical BigOperators
open Finset NumberField
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section
private lemma square_entry_loss (x y a : ℂ) {c : ℝ} (hc : 0 ≤ c) (ha : ‖a‖ ≤ c) :
    -(x * conj y * a).re ≤ c / 2 * (‖x‖^2 + ‖y‖^2) := by
  calc
    _ ≤ |(x * conj y * a).re| := neg_le_abs _
    _ ≤ ‖x * conj y * a‖ := Complex.abs_re_le_norm _
    _ = ‖x‖ * ‖y‖ * ‖a‖ := by rw [norm_mul, norm_mul, RCLike.norm_conj]
    _ ≤ ‖x‖ * ‖y‖ * c := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hc (sq_nonneg (‖x‖ - ‖y‖))]


def squareEdge (A : SixArray) (v : SixVector) (i j : Fin 4) : ℝ :=
  (v i * conj (v j) * A i j).re

def squareForm (A : SixArray) (v : SixVector) : ℝ :=
  squareEdge A v 0 1 + squareEdge A v 2 3 + squareEdge A v 0 2 + squareEdge A v 1 3

lemma square_lower (A : SixArray) (v : SixVector) (h₁ : A 2 3 = A 0 1)
    (h₂ : A 1 3 = A 0 2) :
    -squareForm A v ≤ squareCost A * power6 v := by
  simp only [squareForm, squareEdge, h₁, h₂, squareCost, power6, Fin.sum_univ_four]
  linarith only [
    square_entry_loss (v 0) (v 1) (A 0 1) (norm_nonneg _) le_rfl,
    square_entry_loss (v 2) (v 3) (A 0 1) (norm_nonneg _) le_rfl,
    square_entry_loss (v 0) (v 2) (A 0 2) (norm_nonneg _) le_rfl,
    square_entry_loss (v 1) (v 3) (A 0 2) (norm_nonneg _) le_rfl]

lemma square_principal (v : Fin 4 → ℝ) :
    (∑ i, v i)^2 / 2 ≤ squareForm (fun _ _ => 1) (fun i => v i) +
      power6 (fun i => v i) := by
  simp only [squareForm,squareEdge,power6,Fin.sum_univ_four,Complex.conj_ofReal,
    mul_one,← Complex.ofReal_mul,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [sq_nonneg (v 0-v 3),sq_nonneg (v 1-v 2)]

section
variable {G : Type*} [AddCommGroup G] [Fintype G] (π : O →+ G) (z : O)
  (U : Finset O) (F : Fin 4 → G → ℝ)

def signedSquare (ξ : AddChar G ℂ) :=
  squareForm (edgeSymbol π z (positions root16) U ξ) (fun i => realTransform (F i) ξ)

lemma signedSquare_bound (ξ : AddChar G ℂ) :
    -signedSquare π z U F ξ ≤ squareLoss π z (positions root16) U F ξ := by
  apply square_lower
  · simp [edgeSymbol,displacement,positions]
  · simp [edgeSymbol,displacement,positions]

lemma signedSquare_principal (hu : U.Nonempty) {Δ : AddSubgroup G}
    (hs : ∀ i x, x ∉ Δ → F i x = 0)
    (hd : ∀ i j, ∀ u ∈ U, π (displacement z (positions root16) i j u) ∈ Δ) :
    totalMass F ^ 2 / 2 / Fintype.card Δ ≤ (𝔼 ξ, signedSquare π z U F ξ) +
      𝔼 ξ, squareLoss π z (positions root16) U F ξ := by
  rw [← expect_add_distrib, div_eq_mul_one_div (totalMass F ^ 2 / 2), ← trivialOn_density,
    Finset.mul_expect]
  refine expect_le_expect fun ξ _ => ?_
  by_cases h : trivialOn Δ ξ
  · rw [ite_eq_left h,mul_one,signedSquare,squareLoss,spectralPower,
      edge_trivialOn π z _ hu h hd,squareCost_ones,one_mul]
    have he (i) : realTransform (F i) ξ = ↑(∑ x, F i x) := transform_trivialOn h (hs i)
    simp_rw [he]
    exact square_principal (fun i => ∑ x, F i x)
  rw [ite_eq_right h,mul_zero,add_comm,← neg_le_iff_add_nonneg]
  exact signedSquare_bound _ _ _ _ ξ

end

open ConeSelection
variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    (g : UnitGridChoice q) [Fintype (Γ g.n)]

set_option maxHeartbeats 600000 in
lemma square_edge_missing (hn : ¬ Represents z) (i j : Fin 4) (hij : i ≠ j)
    (ha : j = first i ∨ j = second i) :
    (𝔼 ξ, squareEdge (edgeSymbol (gridMap g.n) z (positions root16) (unitPool m T) ξ)
      (fun k => realTransform (q.F g.n k) ξ) i j) = 0 := by
  simp only [squareEdge,edgeSymbol,Finset.mul_expect,Complex.re_expect]
  rw [expect_comm]
  refine expect_eq_zero fun u hu => ?_
  rw [edge_orthogonality,ConeSelection.F,ConeSelection.F,
    lift_product _ _ _ _ (q.P_support j) _
      (grid_displacement _ _ _ _ g.inj i j hij u hu)]
  refine sum_eq_zero fun x _ => ?_
  by_cases hi : q.P i x = 0
  · exact mul_eq_zero_of_left hi _
  apply mul_eq_zero_of_right
  by_contra hj
  exact hn (of_prime_edge z q.b₀ x u (positions root16)
    (positions_units root16 square_root_unit i j ha) (unitPool_units m T u hu)
    (q.P_prime i x hi) (q.P_prime j _ hj))

lemma square_missing (hn : ¬ Represents z) :
    (𝔼 ξ, signedSquare (gridMap g.n) z (unitPool m T) (q.F g.n) ξ) = 0 := by
  unfold signedSquare squareForm
  rw [expect_add_distrib,expect_add_distrib,expect_add_distrib,
    square_edge_missing q g hn 0 1 (by decide) (Or.inl rfl),
    square_edge_missing q g hn 2 3 (by decide) (Or.inl rfl),
    square_edge_missing q g hn 0 2 (by decide) (Or.inr rfl),
    square_edge_missing q g hn 1 3 (by decide) (Or.inr rfl)]
  simp

def fullLoss : ℝ :=
  𝔼 ξ, squareLoss (gridMap g.n) z (positions root16) (unitPool m T) (q.F g.n) ξ

theorem fullLoss_lower (hn : ¬ Represents z) :
    totalMass (q.F g.n)^2 / 2 / Fintype.card (q.Δ g.n) ≤ fullLoss q g := by
  have hu : (unitPool m T).Nonempty :=
    (card_pos.mp (by rw [unitSquare_card]; positivity :
      0 < (unitSquare m T).card)).image _
  have hh := signedSquare_principal (gridMap g.n) z (unitPool m T) (q.F g.n) hu
    (q.F_support g.n) (q.displacement_mem g.n)
  rwa [square_missing q g hn,zero_add] at hh

theorem represents_of_fullLoss {B : ℝ} (hB : 0 < B) (ht : 0 < T)
    (hm : (2 * B) * q.density * Fintype.card (q.Δ g.n) ≤ totalMass (q.F g.n))
    (h : fullLoss q g < B * q.density * totalMass (q.F g.n)) : Represents z := by
  by_contra hn
  have hp := q.density_pos ht
  have hh : 0 < totalMass (q.F g.n) := lt_of_lt_of_le (by positivity) hm
  have hu := (fullLoss_lower q g hn).trans_lt h
  rw [div_lt_iff₀ (by positivity),div_lt_iff₀ (by norm_num)] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hm hh.le]

end
end Sixteen

end

section
-- Zero
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen

lemma represents_zero : Represents (0 : O) := by
  let _ : IsPrincipalIdealRing O := sixteen_pid
  obtain ⟨I, hI⟩ := Ideal.exists_maximal O
  obtain ⟨p,hp⟩ := (inferInstance : Submodule.IsPrincipal I).principal
  have hp' : Irreducible p := by
    apply (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField
      (NumberField.RingOfIntegers.not_isField K)).mpr
    rw [← hp]
    exact hI
  have h : Prime p := hp'.prime
  exact ⟨p,-p,h,h.neg,add_neg_cancel _⟩

end Sixteen

end

section
-- Reduction
/-!
A sufficient estimate at the two-direction threshold for conductor 16.

The finite-group estimates and the sieve are adapted from @zhengjieji's
AgocHighdegZzetaSevenAllspaceUniversalConjecture (108bb05fa).
The variable-error reduction and the signed estimate are adapted from
the conductor 9 MassLimit, Signed, BridgeLimit, LowLimit, TailLimit and
Combined modules, based on CMGoldNine by @quietsmile (394f80a4a).
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/


open Filter CMGold
open scoped Topology Classical

/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
open Sixteen.ConeSelection Sixteen.Aux

private lemma mass_parameter {B : ℝ} (hB : B < 4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧
      (1 + ε) * (max B 0 * (1 + ε)^8) ≤ 4 * (1 - 2 * ε) := by
  let f : ℝ → ℝ := fun x => 4 * (1 - 2 * x) - (1 + x) * (max B 0 * (1 + x)^8)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : 0 < f 0 := by simpa [f, sub_pos] using (max_lt hB (by norm_num : (0:ℝ) < 4))
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  obtain ⟨x, hx, hy, hz⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (show (0:ℝ) < 1/1000 by norm_num))).and
      (ht.eventually (lt_mem_nhds h₀)))) : ∀ᶠ x in 𝓝[>] (0:ℝ),
        x ∈ Set.Ioi 0 ∧ x < 1/1000 ∧ 0 < f x).exists
  exact ⟨x,hx,hy.le,(sub_pos.mp hz).le⟩

private lemma mass_side {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      (gridSide δ T : ℝ) + 5 * unitRoom T ^ 4 ≤ (1 + ε) * gridSide δ T := by
  have hp := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp unitRoom_tendsto
  filter_upwards [gridSide_bounds hd, eventually_gt_atTop 0,
    hp.eventually (eventually_ge_atTop (5 / (ε * (4 * δ))))] with T hs ht h
  have hu : 5 ≤ ε * (4 * δ) * unitRoom T ^ 4 := (div_le_iff₀' (by positivity)).mp h
  have hh := mul_le_mul_of_nonneg_right hu (pow_pos (unitRoom_pos T) 4).le
  rw [mul_assoc _ (unitRoom T ^ 4), ← pow_add, show 4 + 4 = 8 by decide,
    unitRoom_pow ht, mul_assoc] at hh
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (hh.trans (mul_le_mul_of_nonneg_left hs.2.1 he.le))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem mass_near_four {B : ℝ} (hB : B < 4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000 ∧ ∀ {m : ℕ} {z : O} {δ c C : ℝ}, 0 < δ →
      ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
        (g : UnitGridChoice q) [Fintype (Γ g.n)],
        B * q.density * Fintype.card (q.Δ g.n) ≤ totalMass (q.F g.n) := by
  obtain ⟨ε,he,he',hnum⟩ := mass_parameter hB
  refine ⟨ε,he,he',?_⟩
  intro m z δ c C hd
  filter_upwards [scaleT_atTop.eventually (mass_side hd he),
    scaleT_atTop.eventually (eventually_gt_atTop 0)] with t hs ht q g inst
  have hc : (Fintype.card (q.Δ g.n) : ℝ) *
      ((frozenLevel m).absNorm * (splitB q.D : ℝ)) = (g.n : ℝ)^8 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast q.Δ_card g.level
  have hl : 4 * (1 - 2 * ε) * (gridSide δ (scaleT t) : ℝ)^8 ≤
      (1 + ε) * q.price * totalMass (q.F g.n) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg g.n) (g.hi.trans hs) 8
  rw [mul_pow] at hpow
  rw [density, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (q.price_pos ht),
    mul_assoc B, mul_comm _ (Fintype.card (q.Δ g.n) : ℝ), hc, mul_comm (totalMass _)]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  calc
    _ ≤ (1 + ε) * (max B 0 * ((1 + ε)^8 * (gridSide δ (scaleT t) : ℝ)^8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) hpow (by positivity)
        (le_max_right _ _)) (by positivity)
    _ ≤ 4 * (1 - 2 * ε) * (gridSide δ (scaleT t) : ℝ)^8 := by
      rw [← mul_assoc (max B 0), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ _ := hl.trans_eq (mul_assoc _ _ _)


def Saving (z : O) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/1000 → ∃ᶠ Y : ℕ in atTop,
    ∀ δ c C : ℝ, 0 < δ → 0 < c → 0 < C →
      (∀ᶠ t : ℝ in atTop, ∃ q : FiberShell (freezeStep Y) z ε δ c C t, Nonempty (UnitGridChoice q)) →
      ∃ᶠ t : ℝ in atTop, ∃ (q : FiberShell (freezeStep Y) z ε δ c C t)
        (g : UnitGridChoice q),
        let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
        fullLoss q g ≤ B * q.density * totalMass (q.F g.n)

set_option maxHeartbeats 600000 in
theorem represents_of_saving {z : O} (hz : z ≠ 0) (ha : Admissible z) {B : ℝ}
    (hB : B < 2) (h : Saving z B) : Represents z := by
  let A := (max B 0 + 2) / 2
  have h₀ : max B 0 < 2 := max_lt hB (by norm_num)
  have hA : 0 < A := by unfold A; linarith [le_max_right B (0:ℝ)]
  have hA' : 2*A < 4 := by unfold A; linarith
  have hAB : B < A := by unfold A; linarith [le_max_left B (0:ℝ)]
  obtain ⟨ε,he,he',hmass⟩ := mass_near_four hA'
  obtain ⟨Y,hY⟩ := (h ε he he').exists
  obtain ⟨δ,c,C,hd,hc,hC,hs⟩ := scaleT_unit_grid (freezeStep_pos Y) hz ha he he'
  obtain ⟨t,⟨q,g,hu⟩,ht,hm⟩ := ((hY δ c C hd hc hC hs).and_eventually
    (scaleT_log.and (hmass (m:=freezeStep Y) (z:=z) (c:=c) (C:=C) hd))).exists
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  have hp := q.density_pos ht.1
  have hs' : 0 < totalMass (q.F g.n) := lt_of_lt_of_le (by positivity) (hm q g)
  exact represents_of_fullLoss q g hA ht.1 (hm q g) (lt_of_le_of_lt hu
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hAB hp) hs'))

open Polynomial NumberField

lemma small_residue {P : Ideal O} (hp : Prime P) (hP : P.absNorm < 5)
    (x : O ⧸ P) (hx : x^8 + 1 = 0) : x = 1 ∧ (1 : O ⧸ P) + 1 = 0 := by
  let _ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let _ := Ideal.Quotient.field P
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (CMGold.absNorm_pos hp.ne_zero).ne'
  let _ : Fintype (O ⧸ P) := Fintype.ofFinite _
  have hne : x ≠ 0 := by rintro rfl; simp at hx
  have hc : Fintype.card (O ⧸ P) = P.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hpow := FiniteField.pow_card_sub_one_eq_one _ hne
  have hq := residue_two hp
  rw [hc] at hpow
  have h₈ : x^8 = -1 := eq_neg_of_add_eq_zero_left hx
  have h₁₆ : x^16 = 1 := by change x^(8*2) = 1; rw [pow_mul,h₈,neg_sq,one_pow]
  have h₁ : x = 1 := by
    rcases (show P.absNorm - 1 = 1 ∨ P.absNorm - 1 = 2 ∨ P.absNorm - 1 = 3 by omega)
        with h|h|h <;> rw [h] at hpow
    · simpa using hpow
    · have he : (1 : O ⧸ P) + 1 = 0 := by
        rw [show 8=2*4 by decide,pow_mul,hpow,one_pow] at hx
        exact hx
      have hh : (x-1)^2 = 0 := by linear_combination hpow + (1-x)*he
      by_contra hn
      exact pow_ne_zero 2 (sub_ne_zero.mpr hn) hh
    · change x^(3*5+1) = 1 at h₁₆
      rw [pow_succ,pow_mul,hpow,one_pow,one_mul] at h₁₆
      exact h₁₆
  exact ⟨h₁,by simpa [h₁] using hx⟩

abbrev Q16 := ℤ[X] ⧸ Ideal.span ({sixteenth} : Set ℤ[X])
noncomputable def vector16 (a : Fin 8 → ℤ) : Q16 :=
  Ideal.Quotient.mk _ (∑ k : Fin 8, Polynomial.C (a k) * X ^ (k : ℕ))

lemma even_admissible (a : Fin 8 → ℤ) (h : Even (∑ k : Fin 8, a k)) :
    Admissible (quotientEquiv (vector16 a)) := by
  intro P hp hP
  let f : ℤ[X] →+* (O ⧸ P) :=
    (Ideal.Quotient.mk P).comp (quotientEquiv.toRingHom.comp (Ideal.Quotient.mk _))
  have hs : f sixteenth = 0 := by
    have h' : Ideal.Quotient.mk (Ideal.span ({sixteenth} : Set ℤ[X])) sixteenth = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simp [f,h']
  rw [sixteenth,map_add,map_pow,map_one] at hs
  obtain ⟨hx,h₂⟩ := small_residue hp hP _ hs
  have hC (b : ℤ) : f (Polynomial.C b) = (b : O ⧸ P) := map_intCast (f.comp Polynomial.C) b
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change f (∑ k : Fin 8, Polynomial.C (a k) * X ^ (k : ℕ)) = 0
  simp only [map_sum,map_mul,hC,map_pow,hx,one_pow,mul_one,← Int.cast_sum]
  obtain ⟨b,hb⟩ := h
  rw [hb,Int.cast_add]
  exact (show (b : O ⧸ P) + b = ((1 : O ⧸ P) + 1)*b by ring).trans
    (mul_eq_zero_of_left h₂ _)

theorem reduce_all (hs : ∀ z : O, z ≠ 0 → Admissible z → ∃ B : ℝ, B < 2 ∧ Saving z B) :
    (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 8 + 1}
    let mk16 : (Fin 8 → ℤ) → Polynomial ℤ ⧸ I := fun a =>
      Ideal.Quotient.mk I (∑ k : Fin 8, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ))
    ∀ a : Fin 8 → ℤ,
      Even (∑ k : Fin 8, a k) →
      ∃ p q : Polynomial ℤ ⧸ I, Prime p ∧ Prime q ∧ p + q = mk16 a) := by
  intro I mk16 a ha
  change Represents (vector16 a)
  apply represents_ringEquiv quotientEquiv
  by_cases hz : quotientEquiv (vector16 a) = 0
  · rw [hz]
    exact represents_zero
  have had := even_admissible a ha
  obtain ⟨B,hB,h⟩ := hs _ hz had
  exact represents_of_saving hz had hB h

end Sixteen

end

section
-- FullGrid
/- Use the third powers that fix the residue cells. The enlarged grid uses
   the same projection estimate as Sixteen.UnitGrid and the same four-edge
   Fourier identity as Sixteen.Square. -/
open scoped ComplexConjugate Classical BigOperators
open Finset Filter NumberField CMGold
namespace Sixteen.Three
noncomputable section
open Sixteen.Aux Sixteen.ConeSelection

variable {m : ℕ} {t c C ε δ e : ℝ} {z : O}

set_option maxRecDepth 4096 in
def stride (m : ℕ) := (coneE (frozenLevel m)).index

set_option maxRecDepth 4096 in
lemma stride_pos (m : ℕ) : 0 < stride m := by
  let _ := coneE_finiteIndex _ (frozenLevel_ne m)
  exact Subgroup.index_pos

set_option maxRecDepth 4096 in
def series (m : ℕ) (t : ℝ) := levelsV (stride m) t

set_option maxRecDepth 4096 in
lemma series_nonempty (m : ℕ) (t : ℝ) : (series m t).Nonempty := by
  rw [series,← card_pos,levels_card (stride_pos m)]
  exact Nat.succ_pos _

set_option maxRecDepth 4096 in
lemma frozen_vertical {j : ℤ} (hj : j ∈ series m t) :
    vertical j ∈ coneE (frozenLevel m) := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp hj
  rw [vertical,zpow_natCast,pow_mul]
  exact Subgroup.pow_mem _ ((coneE (frozenLevel m)).pow_index_mem realUnit₃) _

set_option maxRecDepth 4096 in
lemma frozen {i : I} (hi : i ∈ block m t (series m t)) :
    unitScale m i ∈ coneE (frozenLevel m) :=
  Subgroup.mul_mem _ (unitScale_frozen _ _) (frozen_vertical (mem_product.mp hi).2)

set_option maxRecDepth 4096 in
def Grid (m : ℕ) (z : O) (t : ℝ) : Prop :=
  ∀ i j, ∀ u ∈ pool m t (series m t),
    ht (displacement z (positions root16) i j u) ≤ unitRoom (scaleT t)^2

set_option maxRecDepth 4096 in
theorem grid_eventually (hm : 0 < m) (z : O) : ∀ᶠ t in atTop, Grid m z t := by
  let a := positions root16
  let c := fun p : Fin 4 × Fin 4 => 2 * geoConst K * ‖emb (z * (a p.2 - a p.1))‖
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
  filter_upwards [(unitRoom_tendsto.comp scaleT_atTop).eventually (eventually_ge_atTop B),
    smallV_eventually (stride_pos m),scaleT_log] with t hT hv hl i j u hu
  let T := scaleT t
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hu
  have hle : 2 * geoConst K * ‖emb (z * (a j - a i))‖ ≤ unitRoom T :=
    (hB (Set.mem_range_self (i,j))).trans hT
  have hU : ‖emb (unitScale m g : O)‖ ≤ unitRoom T := by
    apply (pi_norm_le_iff_of_nonneg (unitRoom_pos T).le).mpr
    intro w
    apply (hv.unit_small hm g hg w.embedding).trans
    rw [unitRoom,Real.exp_le_exp]
    unfold T slideBudget
    linarith only [hl.2.1,show (0:ℝ) ≤ t^100 by positivity]
  have h' : ‖emb ((unitScale m g : O) - 1)‖ ≤ 2 * unitRoom T := by
    rw [emb_sub, emb_one]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [unitRoom_one T])
  refine (ht_le_norm_emb _).trans ?_
  rw [displacement, emb_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h' (norm_nonneg _))) (geoConst_pos K).le).trans ?_
  rw [sq]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hle (unitRoom_pos T).le)

variable (q : FiberShell m z ε δ c C t) (g : UnitGridChoice q) [Fintype (Γ g.n)]

set_option maxRecDepth 4096 in
lemma member (n : ℕ) :
    ∀ i j, ∀ u ∈ pool m t (series m t),
      gridMap n (displacement z (positions root16) i j u) ∈ q.Δ n := by
  intro i j u hu
  have : Subsingleton (HalfRing q.D) := by
    rw [q.dempty]
    exact ⟨fun f g => funext fun i => False.elim (Finset.notMem_empty _ i.1.property)⟩
  obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hu
  exact ⟨_, coneLattice_position_displacement (splitTuple q.φ) z (frozen hi') i j, rfl⟩

omit [Fintype (Γ g.n)] in
set_option maxRecDepth 4096 in
lemma grid_inj (h : Grid m z t) :
    Set.InjOn (gridMap g.n) (↑(enlarged z (positions root16) q.cell (pool m t (series m t))) : Set O) :=
  enlarged_grid_inj (sq_nonneg _) h g.lo _

set_option maxRecDepth 4096 in
lemma pool_units (u : O) (hu : u ∈ pool m t (series m t)) : IsUnit u := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact (unitScale m i).isUnit

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
lemma square_edge_missing (h : Grid m z t) (hn : ¬ Represents z) (i j : Fin 4) (hij : i ≠ j)
    (ha : j = first i ∨ j = second i) :
    (𝔼 ξ, squareEdge (edgeSymbol (gridMap g.n) z (positions root16) (pool m t (series m t)) ξ)
      (fun k => realTransform (q.F g.n k) ξ) i j) = 0 := by
  simp only [squareEdge,edgeSymbol,Finset.mul_expect,Complex.re_expect]
  rw [expect_comm]
  refine expect_eq_zero fun u hu => ?_
  rw [edge_orthogonality,ConeSelection.F,ConeSelection.F,
    lift_product _ _ _ _ (q.P_support j) _
      (grid_displacement _ _ _ _ (grid_inj q g h) i j hij u hu)]
  refine sum_eq_zero fun x _ => ?_
  by_cases hi : q.P i x = 0
  · exact mul_eq_zero_of_left hi _
  apply mul_eq_zero_of_right
  by_contra hj
  exact hn (of_prime_edge z q.b₀ x u (positions root16)
    (positions_units root16 square_root_unit i j ha) (pool_units u hu)
    (q.P_prime i x hi) (q.P_prime j _ hj))

set_option maxRecDepth 4096 in
lemma square_missing (h : Grid m z t) (hn : ¬ Represents z) :
    (𝔼 ξ, signedSquare (gridMap g.n) z (pool m t (series m t)) (q.F g.n) ξ) = 0 := by
  unfold signedSquare squareForm
  rw [expect_add_distrib,expect_add_distrib,expect_add_distrib,
    square_edge_missing q g h hn 0 1 (by decide) (Or.inl rfl),
    square_edge_missing q g h hn 2 3 (by decide) (Or.inl rfl),
    square_edge_missing q g h hn 0 2 (by decide) (Or.inr rfl),
    square_edge_missing q g h hn 1 3 (by decide) (Or.inr rfl)]
  simp

set_option maxRecDepth 4096 in
def fullLoss : ℝ :=
  𝔼 ξ, squareLoss (gridMap g.n) z (positions root16) (pool m t (series m t)) (q.F g.n) ξ

set_option maxRecDepth 4096 in
theorem fullLoss_lower (h : Grid m z t) (hn : ¬ Represents z) :
    totalMass (q.F g.n)^2 / 2 / Fintype.card (q.Δ g.n) ≤ fullLoss q g := by
  have hu : (pool m t (series m t)).Nonempty :=
    (block_nonempty m t (series_nonempty m t)).image _
  have hh := signedSquare_principal (gridMap g.n) z (pool m t (series m t)) (q.F g.n) hu
    (q.F_support g.n) (member q g.n)
  rwa [square_missing q g h hn,zero_add] at hh

set_option maxRecDepth 4096 in
theorem represents_of_fullLoss {B : ℝ} (hB : 0 < B) (ht : 0 < scaleT t) (hG : Grid m z t)
    (hm : (2 * B) * q.density * Fintype.card (q.Δ g.n) ≤ totalMass (q.F g.n))
    (h : fullLoss q g < B * q.density * totalMass (q.F g.n)) : Represents z := by
  by_contra hn
  have hp := q.density_pos ht
  have hh : 0 < totalMass (q.F g.n) := lt_of_lt_of_le (by positivity) hm
  have hu := (fullLoss_lower q g hG hn).trans_lt h
  rw [div_lt_iff₀ (by positivity),div_lt_iff₀ (by norm_num)] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hm hh.le]

end
end Sixteen.Three

end

section
-- RoundPlane
/- Round a pair of real logarithms to the horizontal unit lattice.
   Based on the rounding argument of Seven, Part021 (@zhengjieji). -/
open Filter
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front
noncomputable section

lemma plane_round {m : ℕ} (hm : 0 < m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : ℝ, ∃ w : ℤ × ℤ,
      |uLog₁ m w - x| ≤ D ∧ |uLog₂ m w - y| ≤ D := by
  let D := m * (|logAlpha| + |logBeta|)
  refine ⟨D, by unfold D; positivity, fun x y => ?_⟩
  let a := (x * logAlpha + y * logBeta) / (m*logDet)
  let b := (x * logBeta - y * logAlpha) / (m*logDet)
  have hd : 0 < logDet := log_det_pos
  have ha : m * (a*logAlpha + b*logBeta) = x := by
    unfold a b
    field_simp
    unfold logDet
    ring
  have hb : m * (a*logBeta + b*(-logAlpha)) = y := by
    unfold a b
    field_simp
    unfold logDet
    ring
  have h (x y : ℝ) : |((⌊x⌋:ℝ)-x)*y| ≤ |y| := by
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  refine ⟨(⌊a⌋,⌊b⌋),?_⟩
  have h₁ : |uLog₁ m (⌊a⌋,⌊b⌋) - x| ≤ D := by
    rw [uLog₁_eq, ← ha, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    exact (abs_add_le _ _).trans (add_le_add (h a _) (h b _))
  have h₂ : |uLog₂ m (⌊a⌋,⌊b⌋) - y| ≤ D := by
    rw [uLog₂_eq, ← hb, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    simpa only [abs_neg, add_comm] using
      (abs_add_le _ _).trans (add_le_add (h a logBeta) (h b (-logAlpha)))

  exact ⟨h₁,h₂⟩

def on_axis (i : Fin 4) (u : ℤ × ℤ) : ℤ × ℤ :=
  ![u, unitTurn (unitTurn (unitTurn u)), unitTurn (unitTurn u), unitTurn u] i

lemma log_primary (i : Fin 4) (u : ℤ × ℤ) (m : ℕ) :
    unitLog (wedgeEmb i) (unitScale m (on_axis i u)) = uLog₁ m u := by
  fin_cases i
  · rfl
  · change uLog₂ m (unitTurn (unitTurn (unitTurn u))) = _
    rw [uLog₂_turn, uLog₃_turn, uLog₄_turn]
  · change uLog₃ m (unitTurn (unitTurn u)) = _
    rw [uLog₃_turn, uLog₄_turn]
  · exact uLog₄_turn m u


lemma slot {m : ℕ} (hm : 0 < m) (i : Fin 4) {x y : ℝ} (h : x < y) :
    ∃ u : Oˣ, u ∈ coneE (frozenLevel m) ∧
      x < unitLog (wedgeEmb i) u ∧ unitLog (wedgeEmb i) u < y := by
  obtain ⟨g,hg,hg'⟩ := uLog₁_dense hm h
  exact ⟨unitScale m (on_axis i g),unitScale_frozen _ _,
    hg.trans_eq (log_primary i g m).symm,(log_primary i g m).trans_lt hg'⟩

end
end Sixteen.Front

end

section
-- RoundLattice
/- A bounded covering radius for the full logarithmic lattice.
   The powers in the vertical direction fix the frozen residue classes. -/
open Finset
namespace Sixteen.Front
noncomputable section

set_option maxRecDepth 4096 in
def rise (m : ℕ) := (realUnit₃ ^ Three.stride m)
set_option maxRecDepth 4096 in
def slope (m : ℕ) := (Three.stride m : ℝ) * Three.logGamma

set_option maxRecDepth 4096 in
lemma rise_mem (m : ℕ) : rise m ∈ coneE (frozenLevel m) :=
  (coneE _).pow_index_mem realUnit₃

set_option maxRecDepth 4096 in
lemma slope_ne (m : ℕ) : slope m ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Three.stride_pos m).ne') Three.logGamma_ne_zero

set_option maxRecDepth 4096 in
lemma rise_spin (m : ℕ) :
    Units.map periodRotate.toMonoidHom (rise m) = (rise m)⁻¹ := by
  rw [rise,map_pow,periodRotate_unit₃,inv_pow]

set_option maxRecDepth 4096 in
lemma rise_log (m : ℕ) (i : Fin 4) :
    unitLog (wedgeEmb i) (rise m) = ![slope m,-slope m,slope m,-slope m] i := by
  have h : unitLog embedO (rise m) = slope m := by
    rw [rise,← zpow_natCast,unitLog_zpow,Int.cast_natCast]
    rfl
  have hn : unitLog embedO (rise m)⁻¹ = -slope m := by
    rw [← zpow_neg_one,unitLog_zpow,h]
    simp
  fin_cases i
  · exact h
  · change unitLog (embedO.comp periodRotate) (rise m) = -slope m
    rw [unitLog_rotate,rise_spin,hn]
  · change unitLog ((embedO.comp periodRotate).comp periodRotate) (rise m) = slope m
    rw [unitLog_rotate,rise_spin,unitLog_rotate,map_inv,rise_spin,inv_inv,h]
  · change unitLog (((embedO.comp periodRotate).comp periodRotate).comp periodRotate)
      (rise m) = -slope m
    rw [unitLog_rotate,rise_spin,unitLog_rotate,map_inv,rise_spin,inv_inv,unitLog_rotate,rise_spin,hn]

set_option maxRecDepth 4096 in
lemma level_log (m : ℕ) (w : ℤ × ℤ) (i : Fin 4) :
    unitLog (wedgeEmb i) (unitScale m w) =
    ![uLog₁ m w,uLog₂ m w,-uLog₁ m w,-uLog₂ m w] i := by
  fin_cases i
  · rfl
  · rfl
  · exact uLog₃_eq _ _
  · exact uLog₄_eq _ _

set_option maxRecDepth 4096 in
lemma round_line {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    ∃ n : ℤ, |n*a-x| ≤ |a| := by
  refine ⟨⌊x/a⌋,?_⟩
  rw [show (⌊x/a⌋:ℝ)*a-x = ((⌊x/a⌋:ℝ) - x/a)*a by rw [sub_mul,div_mul_cancel₀ _ ha],
    abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x/a)],by linarith [Int.floor_le (x/a)]⟩

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem lattice_round {m : ℕ} (hm : 0 < m) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : Fin 4 → ℝ, ∑ i, x i = 0 →
    ∃ u : Oˣ, u ∈ coneE (frozenLevel m) ∧ ∀ i, |unitLog (wedgeEmb i) u - x i| ≤ D := by
  obtain ⟨D,hD,h⟩ := plane_round hm
  refine ⟨D+|slope m|, add_pos_of_nonneg_of_pos hD (abs_pos.mpr (slope_ne _)),?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := round_line (slope_ne m) ((x 0+x 2)/2)
  obtain ⟨w,hw,hw'⟩ := h ((x 0-x 2)/2) ((x 1-x 3)/2)
  refine ⟨unitScale m w * rise m ^ n,
    Subgroup.mul_mem _ (unitScale_frozen _ _) (Subgroup.zpow_mem _ (rise_mem _) _),?_⟩
  rw [Fin.sum_univ_four] at hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  obtain ⟨h₃,h₄⟩ := abs_le.mp hw'
  obtain ⟨h₅,h₆⟩ := abs_le.mp hn
  intro i
  rw [unitLog_mul,unitLog_zpow,rise_log,level_log,abs_le]
  fin_cases i <;> simp <;> constructor <;> linarith only [hx,h₁,h₂,h₃,h₄,h₅,h₆]

end
end Sixteen.Front

end
