import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.CoupledVolume
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ApproximateDraw
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.EmpiricalPass
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! A short set of anchor units. Its product with every secondary pool in
range lies in the uniformly weighted centre of the triangular grid. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace Quartic5.Sparse
open Edge Fejer Rank

variable {t η η' s α : ℝ} {T X Y : ℕ}

lemma pool_bound_small (r : Root t) (hη : regular η) :
    ∀ᶠ X : ℕ in atTop, ∀ u ∈ pool t η X, ∀ i, logPlace t u i ≤ 2*log X := by
  filter_upwards [r.pool_small hη,eventually_ge_atTop 2] with X hh hx u hu i
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hb := (hh u hu i).trans
    ((rpow_le_rpow_of_exponent_le hx' (show 1-3*η ≤ 1 by linarith [hη.1])).trans_eq (rpow_one _))
  have h := log_le_log (abs_pos.mpr (r.place_ne _ _)) hb
  unfold logPlace
  split
  · rw [log_pow]
    push_cast
    linarith
  · linarith [Real.log_nonneg hx']

lemma log_scale (hT : 1 < (T:ℝ)) (hx : 2 ≤ X) (hx' : (X:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) :
    2*log X ≤ 0.02*log T := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h := log_le_log hp hx'
  rw [log_rpow (by linarith : 0 < (T:ℝ))] at h
  linarith

lemma central_product (r : Root t) (_hT : 1 < (T:ℝ)) {u v : Expo}
    (hu : ∀ i, logPlace t u i ≤ 0.02*log T) (hv : ∀ i, logPlace t v i ≤ 0.02*log T) :
    ∀ i, |logPlace t (u*v) i| ≤ logSize T/50 := by
  have h (i : Axis) : logPlace t (u*v) i ≤ 0.04*log T := by
    rw [r.log_mul]
    linarith [hu i,hv i]
  have he := r.place_sum (u*v)
  rw [Fin.sum_univ_three] at he
  intro i
  unfold logSize
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
    apply abs_le.mpr <;> constructor <;> linarith [h 0,h 1,h 2]

lemma pool_many (r : Root t) (hη : regular η) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ X : ℕ in atTop, k * (log X)^2 ≤ (pool t η X).card := by
  let k := 4*(1-5*η)*η/(4*step t*depth t)
  have hk : 0 < k := by
    have := r.step_pos
    have := r.depth_pos
    have := hη.1
    have := sub_pos.mpr hη.2
    unfold k
    positivity
  refine ⟨k, hk, ?_⟩
  filter_upwards [(r.pool_ratio hη).eventually (lt_mem_nhds (show k/2 < k by linarith)),
    eventually_ge_atTop 2] with X hx hx'
  have hh := (lt_div_iff₀ (pow_pos (logSize_pos hx') 2)).mp hx
  unfold logSize at hh
  linarith [mul_nonneg hk.le (sq_nonneg (log X))]

lemma anchor_choice (n : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ X : ℕ, n ≤ X ∧ (T:ℝ)^(0.005:ℝ) ≤ X ∧ (X:ℝ) ≤ (T:ℝ)^(0.01:ℝ) := by
  have hu := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.005)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [later_power 2 (by norm_num : (0.005:ℝ) < 0.01),
    hu.eventually (eventually_ge_atTop (n:ℝ)),eventually_ge_atTop 1] with T hh hn ht
  have h₁ := Nat.le_ceil ((T:ℝ)^(0.005:ℝ))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ)^(0.005:ℝ) by positivity)
  have h₃ := one_le_rpow (by exact_mod_cast ht : 1 ≤ (T:ℝ)) (by norm_num : (0:ℝ) ≤ 0.005)
  exact ⟨_,Nat.cast_le.mp (hn.trans h₁),h₁,by linarith⟩

structure Anchor (t η η' α : ℝ) (T X Y₀ : ℕ) : Prop where
  nonempty : (pool t η' X).Nonempty
  short : (X:ℝ) ≤ (T:ℝ)^(0.01:ℝ)
  move : ∀ u ∈ pool t η' X, ∀ i, ‖act u (axisVec i)‖ ≤ X
  weight : ∀ Y : ℕ, Y₀ ≤ Y → (Y:ℝ) ≤ (T:ℝ)^(0.01:ℝ) →
    ∀ v ∈ pool t η' Y, ∀ u ∈ pool t η' X,
      u*v ∈ gridSupport t η T ∧ α ≤ gridMass t η T (u*v) * (pool t η' X).card

theorem anchor_exists (r : Root t) (hη' : regular η') :
    ∃ α : ℝ, 0 < α ∧ ∃ Y₀ : ℕ, ∀ η : ℝ, regular η → η ≤ 1/100 →
      ∀ᶠ T : ℕ in atTop, ∃ X : ℕ, Anchor t η η' α T X Y₀ := by
  obtain ⟨k,hk,hx⟩ := pool_many r hη'
  obtain ⟨c,hc,hC⟩ := r.primary_center
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((hx.and (pool_action r hη')).and (pool_bound_small r hη')).and (eventually_ge_atTop 2))
  refine ⟨c*k*0.005^2,by positivity,M,fun η hη hηc => ?_⟩
  filter_upwards [hC η hη hηc,anchor_choice M,eventually_gt_atTop 1] with T hcem hch ht
  obtain ⟨X,hX,hXl,hXu⟩ := hch
  obtain ⟨⟨⟨hcount,hact⟩,hlog⟩,hx'⟩ := hM X hX
  have hT : 1 < (T:ℝ) := by exact_mod_cast ht
  have htp : 0 < (T:ℝ) := by linarith
  refine ⟨X,⟨card_pos.mp (r.pool_pos hη' hx'),hXu,hact,?_⟩⟩
  intro Y hY hYu v hv u hu
  obtain ⟨⟨_,hlog'⟩,hy'⟩ := hM Y hY
  have he := central_product r hT
    (fun i => (hlog u hu i).trans (log_scale hT hx' hXu))
    (fun i => (hlog' v hv i).trans (log_scale hT hy' hYu))
  obtain ⟨hmem,hweight⟩ := hcem _ he
  refine ⟨hmem,?_⟩
  have hlin := log_le_log (rpow_pos_of_pos htp _) hXl
  rw [log_rpow htp] at hlin
  have hl := log_pos hT
  have hn := gridMass_nonneg t η T (u*v)
  calc
    _ ≤ gridMass t η T (u*v)*(log T)^2*k*0.005^2 := by gcongr
    _ = gridMass t η T (u*v)*(k*(0.005*log T)^2) := by ring
    _ ≤ gridMass t η T (u*v)*(k*(log X)^2) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount hn

end Quartic5.Sparse

end
end

section

/-! Many short unit translates of a near-saturated point are detected on
the secondary scale, even after replacing the point by its rational centre. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic5.Sparse
open Edge Fejer Rank

variable {t η η' s α c τ σ : ℝ} {T X Y Y₀ N : ℕ} [NeZero N]
  {D : Torus → ℝ} {r : Root t} {ξ ρ : Freq N}

def highVotes (r : Root t) (D : Torus → ℝ) (η τ : ℝ) (T : ℕ) (ξ : Freq N) : Prop :=
  1-6*τ ≤ ∑ u ∈ gridSupport t η T, gridMass t η T u * readout r D ξ u

def stable (r : Root t) (D : Torus → ℝ) (η' c σ : ℝ) (Y : ℕ) (N : ℕ)
    [NeZero N] : Prop :=
  ∀ ξ ρ : Freq N, near ξ ρ (c/Y) →
    |rating r η' Y D ξ - rating r η' Y D ρ| ≤ σ/4

def approved (r : Root t) (D : Torus → ℝ) (η' σ : ℝ) (Y : ℕ) (ρ : Freq N) :=
  1-σ/2 ≤ rating r η' Y D ρ

lemma Anchor.loss (h : Anchor t η η' α T X Y₀) (hα : 0 < α)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (hvotes : highVotes r D η τ T ξ)
    (hy : Y₀ ≤ Y) (hy' : (Y:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) (v : Expo) (hv : v ∈ pool t η' Y) :
    (𝔼 u ∈ pool t η' X, (1-readout r D ξ (u*v))) ≤ 6*τ/α := by
  let S := pool t η' X
  have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
  have hn (u : Expo) : 0 ≤ 1-readout r D ξ u := sub_nonneg.mpr (hD _).2
  rw [expect_eq_sum_div_card,div_le_div_iff₀ hs hα,sum_mul]
  calc
    _ ≤ ∑ w ∈ gridSupport t η T, gridMass t η T w * (1-readout r D ξ w) * S.card := by
      refine sum_le_sum_of_injOn (fun u => u*v) (fun _ _ _ _ he => mul_right_cancel he) ?_ ?_ ?_
      · intro w hw
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
        exact (h.weight Y hy hy' v hv u hu).1
      · intro u hu
        have he := (h.weight Y hy hy' v hv u hu).2
        exact (mul_le_mul_of_nonneg_left he (hn _)).trans_eq (by unfold S; ring)
      · exact fun w _ _ => mul_nonneg (mul_nonneg (gridMass_nonneg _ _ _ _) (hn w)) hs.le
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hs.le
      simp only [mul_sub,mul_one,sum_sub_distrib,gridMass_sum]
      unfold highVotes at hvotes
      linarith

lemma Anchor.average (h : Anchor t η η' α T X Y₀) (hα : 0 < α)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (hvotes : highVotes r D η τ T ξ)
    (hy : Y₀ ≤ Y) (hy' : (Y:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) (hp : (pool t η' Y).Nonempty) :
    (𝔼 u ∈ pool t η' X, (1-rating r η' Y D (pushUnit u ξ))) ≤ 6*τ/α := by
  have he (u : Expo) :
      1-rating r η' Y D (pushUnit u ξ) = 𝔼 v ∈ pool t η' Y, (1-readout r D ξ (u*v)) := by
    simp only [rating,expect_sub_distrib,expect_const hp,readout_mul]
  simp_rw [he]
  rw [expect_comm]
  exact expect_le hp (h.loss hα hD hvotes hy hy')

lemma Anchor.many (h : Anchor t η η' α T X Y₀) (hα : 0 < α)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (hvotes : highVotes r D η τ T ξ)
    (hy : Y₀ ≤ Y) (hy' : (Y:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) (hp : (pool t η' Y).Nonempty)
    (hσ : 0 < σ) (hτ : τ ≤ α*σ/100) (hstable : stable r D η' c σ Y N)
    (hc : 4*X*((T:ℝ)^s/T) ≤ c/Y) (hnear : near ξ ρ ((T:ℝ)^s/T)) :
    1/2 ≤ 𝔼 u ∈ pool t η' X, if approved r D η' σ Y (pushUnit u ρ) then (1:ℝ) else 0 := by
  let loss (u : Expo) := 1-rating r η' Y D (pushUnit u ξ)
  let vote (u : Expo) := if approved r D η' σ Y (pushUnit u ρ) then (1:ℝ) else 0
  have hu : (𝔼 u ∈ pool t η' X, loss u) ≤ σ/8 :=
    (h.average hα hD hvotes hy hy' hp).trans ((div_le_iff₀ hα).mpr (show 6*τ ≤ σ/8*α by linarith [mul_pos hα hσ]))
  have hh : σ/4 ≤ 𝔼 u ∈ pool t η' X, (loss u + σ/4 * vote u) := by
    refine le_expect h.nonempty fun u hu => ?_
    have hs := pushUnit_near (by positivity) (h.move u hu) hnear
    have hr := hstable (pushUnit u ξ) (pushUnit u ρ) (fun i => (hs i).trans hc)
    unfold loss vote
    split_ifs with hv
    · have hh' : rating r η' Y D (pushUnit u ξ) ≤ 1 :=
        expect_le hp (fun v _ => (hD _).2)
      linarith
    unfold approved at hv
    linarith [(abs_le.mp hr).2]
  rw [expect_add_distrib,← mul_expect] at hh
  apply (mul_le_mul_iff_right₀ hσ).mp
  change σ * (1/2) ≤ σ * (𝔼 u ∈ pool t η' X, vote u)
  linarith

lemma transfer_radius (hs : s ≤ 1/10^6) (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ X Y : ℕ, (X:ℝ) ≤ (T:ℝ)^(0.01:ℝ) →
      (Y:ℝ) ≤ (T:ℝ)^(0.01:ℝ) → 0 < Y → 4*X*((T:ℝ)^s/T) ≤ c/Y := by
  filter_upwards [later_power (4/c) (show 0.01+s+0.01 < 1 by linarith),
    eventually_gt_atTop 1] with T hh ht X Y hx hy hy'
  have ht' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  rw [rpow_add ht',rpow_add ht',rpow_one,div_mul_eq_mul_div,div_le_iff₀ hc] at hh
  rw [le_div_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ ht']
  calc
    _ ≤ 4*(T:ℝ)^(0.01:ℝ)*(T:ℝ)^s*(T:ℝ)^(0.01:ℝ) := by gcongr
    _ ≤ _ := by linarith

end Quartic5.Sparse

end
end

section

/-! Disjoint secondary balls and counting a shared set of rational centres. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic5.Sparse
open Edge Fejer Rank

variable {t η η' s α c τ σ ε : ℝ} {T X Y Y₀ N Q : ℕ} [NeZero N]
  {D : Torus → ℝ} {r : Root t} {ξ ρ : Freq N}

def contacts (E : Finset (Freq N)) (T : ℕ) (s : ℝ) (Q : ℕ) :=
  univ.filter fun ρ => addOrderOf ρ ≤ Q ∧ ∃ ξ ∈ E, near ξ ρ ((T:ℝ)^s/T)

def detected (r : Root t) (D : Torus → ℝ) (η' σ : ℝ) (Y : ℕ) (N : ℕ) [NeZero N] :=
  univ.filter (fun ξ : Freq N => 1-σ ≤ rating r η' Y D ξ)

lemma detected_bound
    (h : (𝔼 ξ : Freq N, if 1-σ ≤ rating r η' Y D ξ then (1:ℝ) else 0) ≤ (Y:ℝ)^(-4+ε)) :
    ((detected r D η' σ Y N).card:ℝ) ≤ (Y:ℝ)^(-4+ε)*(N:ℝ)^4 := by
  have hcard : Fintype.card (Freq N) = N^4 := by
    simp only [Freq,AddChar.card_eq,Grid,Fintype.card_prod,ZMod.card]
    ring
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ,hcard,
    Nat.cast_pow,div_le_iff₀ (by positivity)] at h
  exact h

omit [NeZero N] in
lemma near_symm {d : ℝ} (h : near ξ ρ d) : near ρ ξ d := by
  intro i
  rw [norm_sub_rev]
  exact h i

lemma pack_cost {M : ℝ} (hy : 0 < (Y:ℝ)) (hc : 0 < c)
    (h : M*((N:ℝ)*(c/Y)/8)^4 ≤ (Y:ℝ)^(-4+ε)*(N:ℝ)^4) :
    M ≤ (8/c)^4*(Y:ℝ)^ε := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have he : (Y:ℝ)^(-4+ε) = (Y:ℝ)^ε/(Y:ℝ)^4 := by
    rw [show (-4+ε) = ε-4 by ring,rpow_sub hy]
    norm_num
  rw [he] at h
  refine (mul_le_mul_iff_left₀ (by positivity : 0 < ((N:ℝ)*(c/Y)/8)^4)).mp (h.trans_eq ?_)
  field_simp

set_option maxHeartbeats 650000 in
lemma approved_count (hc : 0 < c) (hc' : c ≤ 1) (hs : 0 < σ)
    (hy : 0 < Y) (hq : Q^2 ≤ Y)
    (hst : stable r D η' c σ Y N)
    (hdet : ((detected r D η' σ Y N).card:ℝ) ≤ (Y:ℝ)^(-4+ε)*(N:ℝ)^4)
    (u : Expo) (S : Finset (Freq N)) (hS : ∀ ρ ∈ S, addOrderOf ρ ≤ Q)
    (hA : ∀ ρ ∈ S, approved r D η' σ Y (pushUnit u ρ)) :
    (S.card:ℝ) ≤ (8/c)^4*(Y:ℝ)^ε := by
  have hp : 0 < (Y:ℝ) := by exact_mod_cast hy
  have h₁ : c/Y ≤ 1 := (div_le_one hp).mpr
    (hc'.trans (by exact_mod_cast hy))
  have h₂ : (Q:ℝ)^2*(c/Y) < 2 := by
    have hm : (Q:ℝ)^2 ≤ Y := by exact_mod_cast hq
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    nlinarith
  let f (ρ : Freq N) := ball (pushUnit u ρ) (c/Y)
  have hsub : S.biUnion f ⊆ detected r D η' σ Y N := by
    intro ξ hξ
    obtain ⟨ρ,hρ,hx⟩ := mem_biUnion.mp hξ
    have he := hst ξ _ (mem_ball.mp hx)
    have ha := hA ρ hρ
    unfold approved at ha
    exact mem_filter.mpr ⟨mem_univ _,by linarith [(abs_le.mp he).1]⟩
  have hd : (S : Set (Freq N)).PairwiseDisjoint f := by
    intro ρ hρ ψ hψ hne
    refine Finset.disjoint_left.mpr (fun ξ hξ hξ' => hne (pushUnit_inj u ?_))
    exact near_unique ((pushUnit_order _ _).trans (hS _ hρ))
      ((pushUnit_order _ _).trans (hS _ hψ)) (by positivity) h₂
      (near_symm (mem_ball.mp hξ)) (near_symm (mem_ball.mp hξ'))
  apply pack_cost hp hc (N:=N)
  calc
    _ = ∑ _ρ ∈ S, ((N:ℝ)*(c/Y)/8)^4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ ρ ∈ S, ((f ρ).card:ℝ) := sum_le_sum (fun _ _ => ball_card_ge _ (by positivity) h₁)
    _ = ((S.biUnion f).card:ℝ) := by rw [card_biUnion hd,Nat.cast_sum]
    _ ≤ _ := (Nat.cast_le.mpr (card_le_card hsub)).trans hdet

lemma Anchor.count (h : Anchor t η η' α T X Y₀) (hα : 0 < α)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (E : Finset (Freq N))
    (hvotes : ∀ ξ ∈ E, highVotes r D η τ T ξ)
    (hy : Y₀ ≤ Y) (hy' : (Y:ℝ) ≤ (T:ℝ)^(0.01:ℝ)) (hp : (pool t η' Y).Nonempty)
    (hσ : 0 < σ) (hτ : τ ≤ α*σ/100) (hstable : stable r D η' c σ Y N)
    (hmove : 4*X*((T:ℝ)^s/T) ≤ c/Y) (hc : 0 < c) (hc' : c ≤ 1)
    (hy₀ : 0 < Y) (hq : Q^2 ≤ Y)
    (hdet : ((detected r D η' σ Y N).card:ℝ) ≤ (Y:ℝ)^(-4+ε)*(N:ℝ)^4) :
    ((contacts E T s Q).card:ℝ) ≤ 2*(8/c)^4*(Y:ℝ)^ε := by
  let S := contacts E T s Q
  let U := pool t η' X
  let R (u : Expo) (ρ : Freq N) := approved r D η' σ Y (pushUnit u ρ)
  have hv (ρ : Freq N) (hρ : ρ ∈ S) : 1/2 ≤ 𝔼 u ∈ U, if R u ρ then (1:ℝ) else 0 := by
    obtain ⟨ξ,hξ,he⟩ := (mem_filter.mp hρ).2.2
    exact h.many hα hD (hvotes ξ hξ) hy hy' hp hσ hτ hstable hmove he
  have hm : (S.card:ℝ)*(1/2) ≤ (8/c)^4*(Y:ℝ)^ε := by
    calc
      _ = ∑ _ρ ∈ S, (1:ℝ)/2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ ρ ∈ S, 𝔼 u ∈ U, if R u ρ then (1:ℝ) else 0 := sum_le_sum hv
      _ = 𝔼 u ∈ U, ∑ ρ ∈ S, if R u ρ then (1:ℝ) else 0 := by rw [expect_sum_comm]
      _ ≤ _ := by
        refine expect_le h.nonempty fun u _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact approved_count hc hc' hσ hy₀ hq hstable hdet u _
          (fun ρ hρ => (mem_filter.mp (mem_filter.mp hρ).1).2.1)
          (fun ρ hρ => (mem_filter.mp hρ).2)
  unfold S at hm
  linarith

end Quartic5.Sparse

end
end

section

/-! The secondary detector has fixed parameters, independent of s and
the main saturation tolerance. Uniformity in the label is taken only at
the end, by a finite conjunction. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic5.Sparse
open Edge Fejer Rank

variable {t η η' s α c τ σ : ℝ} {T X Y Y₀ N Q : ℕ} [NeZero N]
  {D : Torus → ℝ} {r : Root t} {ξ ρ : Freq N}

lemma order_range (hs : s ≤ 1/10^6) :
    ∀ᶠ T : ℕ in atTop, ∀ Q : ℕ, (Q:ℝ) ≤ 2*(T:ℝ)^s →
      ((Q^2:ℕ):ℝ) ≤ (T:ℝ)^(0.01:ℝ) ∧ Q^2 ≤ T := by
  filter_upwards [later_power 4 (show s+s < 0.01 by linarith),eventually_gt_atTop 1]
    with T hh ht Q hq
  have hT : 1 < (T:ℝ) := by exact_mod_cast ht
  have hp : 0 < (T:ℝ) := by linarith
  have hh' : ((Q^2:ℕ):ℝ) ≤ (T:ℝ)^(0.01:ℝ) := by
    rw [rpow_add hp] at hh
    rw [Nat.cast_pow]
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2]
  have hT' := rpow_le_rpow_of_exponent_le hT.le (show (0.01:ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at hT'
  exact ⟨hh',Nat.cast_le.mp (hh'.trans hT')⟩

def Few (t η τ s : ℝ) (z : Quad) {m : ℕ} [NeZero m] (j : Orders.Label m) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ Q₀ : ℕ, ∀ᶠ T : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ E : Finset (Freq N),
      Saturated (T:=T) t η τ z j E → ∀ Q : ℕ, Q₀ ≤ Q → (Q:ℝ) ≤ 2*(T:ℝ)^s →
        ((contacts E T s Q).card:ℝ) ≤ M*(Q:ℝ)^(0.02:ℝ)

lemma contact_bound (r : Root t) (hη' : regular η') (hα : 0 < α)
    (hs : s ≤ 1/10^6) (hσ : 0 < σ) (hτ : τ ≤ α*σ/100)
    (ha : ∀ᶠ T : ℕ in atTop, ∃ X, Anchor t η η' α T X Y₀)
    {z : Quad} {m : ℕ} [NeZero m] (j : Orders.Label m)
    (hd : Continuous D) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (hv : ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ ξ : Freq N,
      1-2*τ ≤ ‖Cell.adjusted z (poolLabel (Orders.labelMap m)) (pool3 t η T) ξ j‖ →
      highVotes r D η τ T ξ)
    (hdet : ∀ᶠ Y : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*Y < N →
      (𝔼 ξ : Freq N, if 1-σ ≤ rating r η' Y D ξ then (1:ℝ) else 0) ≤ (Y:ℝ)^(-4+(0.01:ℝ))) :
    Few t η τ s z j := by
  obtain ⟨c,hc,hc',hst⟩ := rating_stable r hη' hd (show 0 < σ/4 by positivity)
  obtain ⟨n,hn⟩ := eventually_atTop.1
    (((hst.and hdet).and (eventually_ge_atTop Y₀)).and (eventually_ge_atTop 2))
  refine ⟨2*(8/c)^4,by positivity,n,?_⟩
  filter_upwards [ha,hv,order_range hs,transfer_radius hs hc] with T hA hV hr hm
  intro N hN hnt E hE Q hQ hQ'
  obtain ⟨X,hX⟩ := hA
  have hsq : Q ≤ Q^2 := by nlinarith
  obtain ⟨⟨⟨hstable,hvolume⟩,hy⟩,hy'⟩ := hn _ (hQ.trans hsq)
  obtain ⟨hyu,hyt⟩ := hr Q hQ'
  have hy₀ : 0 < Q^2 := by omega
  have hp := card_pos.mp (r.pool_pos hη' hy')
  have hd' := detected_bound (hvolume N (by omega))
  have h₁ := hX.count hα hD E (fun ξ hξ => hV N hnt ξ (hE ξ hξ)) hy hyu hp hσ hτ
    (hstable N) (hm X _ hX.short hyu hy₀) hc hc' hy₀ le_rfl hd'
  refine h₁.trans_eq ?_
  rw [Nat.cast_pow,← rpow_natCast (Q:ℝ) 2,← rpow_mul (Nat.cast_nonneg _)]
  norm_num

set_option maxHeartbeats 650000 in
theorem sparse_contacts (r : Root t) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ {s τ η : ℝ} {z : Quad} {m : ℕ} [NeZero m],
      s ≤ 1/10^6 → 0 < τ → τ ≤ τ₀ → regular η → η ≤ τ/100 → z ≠ 0 →
      ∀ j : Orders.Label m, Few t η τ s z j := by
  let σ : ℝ := 0.00001
  let η' : ℝ := 0.00000001
  have hσ : 0 < σ := by unfold σ; norm_num
  have hη' : regular η' := by unfold regular η'; norm_num
  obtain ⟨α,hα,Y₀,ha⟩ := anchor_exists r hη'
  refine ⟨min σ (α*σ/100),by positivity,?_⟩
  intro s τ η z m hm hs ht ht' hη hη₀ hz j
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht'
  have hη₁ : η ≤ 1/100 := by unfold σ at h₁; linarith
  obtain ⟨D,hd,hD,hv,hdet⟩ := r.tickets (r.primary_signal hη) hz hη hη'
    (show (0:ℝ) < 0.01 by norm_num) (by norm_num) hσ
    (by unfold σ; norm_num) (by unfold η' σ; norm_num) ht h₁ hη₀ j
  exact contact_bound r hη' hα hs hσ h₂ (ha η hη hη₁) j hd hD hv hdet

end Quartic5.Sparse

end
end

section

/-! Geometric summation over doubling intervals of the rational order.
The finite recursion stops when the order exceeds the minor-arc cut. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic5.Sparse
open Edge Fejer

variable {s M D δ : ℝ} {T N W Q : ℕ} [NeZero N] {E : Finset (Freq N)}
  {f : Freq N → ℂ}

def dyadicPrice (M D : ℝ) : ℝ :=
  M*(2:ℝ)^(0.02:ℝ)*D/(1-(2:ℝ)^(-0.23:ℝ))

lemma ratio_pos : 0 < 1-(2:ℝ)^(-0.23:ℝ) :=
  sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

lemma dyadic_pos (hM : 0 < M) (hD : 0 < D) : 0 < dyadicPrice M D :=
  div_pos (by positivity) ratio_pos

lemma double_price (M D : ℝ) (hQ : 0 < Q) :
    M*((2*Q:ℕ):ℝ)^(0.02:ℝ) * (D*(Q:ℝ)^(-0.25:ℝ)) +
      dyadicPrice M D *((2*Q:ℕ):ℝ)^(-0.23:ℝ) = dyadicPrice M D * (Q:ℝ)^(-0.23:ℝ) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have h : (Q:ℝ)^(0.02:ℝ) * (Q:ℝ)^(-0.25:ℝ) = (Q:ℝ)^(-0.23:ℝ) := by
    rw [← rpow_add hq]
    norm_num
  push_cast
  rw [mul_rpow (by norm_num) hq.le,mul_rpow (by norm_num) hq.le,← h]
  unfold dyadicPrice
  field_simp [ratio_pos.ne']
  ring

lemma dyadic_late (M D : ℝ) (hd : 0 < δ) :
    ∀ᶠ Q : ℕ in atTop, dyadicPrice M D * (Q:ℝ)^(-0.23:ℝ) ≤ δ := by
  have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.23)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh.eventually (eventually_ge_atTop (dyadicPrice M D / δ)),
    eventually_gt_atTop 0] with Q h hq
  rw [rpow_neg (Nat.cast_nonneg Q),← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm δ]
  exact (div_le_iff₀ hd).mp h

lemma dyadic_bound (hM : 0 < M) (hD : 0 < D)
    (hcount : ∀ R : ℕ, Q ≤ R → R ≤ 2*W →
      ((contacts E T s R).card:ℝ) ≤ M*(R:ℝ)^(0.02:ℝ))
    (hcost : ∀ ρ : Freq N, addOrderOf ρ ≤ W →
      energy T (ball ρ ((T:ℝ)^s/T)) f ≤ D*(addOrderOf ρ:ℝ)^(-0.25:ℝ))
    (hq : 0 < Q) :
    (∑ ρ ∈ contacts E T s W with Q < addOrderOf ρ,
      energy T (ball ρ ((T:ℝ)^s/T)) f) ≤ dyadicPrice M D * (Q:ℝ)^(-0.23:ℝ) := by
  let S := contacts E T s W
  let U (m : ℕ) := S.filter fun ρ => m < addOrderOf ρ
  let g (ρ : Freq N) := energy T (ball ρ ((T:ℝ)^s/T)) f
  have hlarge (m : ℕ) (hm : W ≤ m) :
      (∑ ρ ∈ U m, g ρ) ≤ dyadicPrice M D * (m:ℝ)^(-0.23:ℝ) := by
    have hzero : U m = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ρ hρ
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hρ
      exact (not_lt_of_ge ((mem_filter.mp h₁).2.1.trans hm)) h₂
    rw [hzero,sum_empty]
    exact mul_nonneg (dyadic_pos hM hD).le (by positivity)
  have hi (n : ℕ) : ∀ m : ℕ, Q ≤ m → W ≤ m+n →
      (∑ ρ ∈ U m, g ρ) ≤ dyadicPrice M D * (m:ℝ)^(-0.23:ℝ) := by
    induction n with
    | zero => exact fun m _ h => hlarge m (by omega)
    | succ n ih =>
      intro m hm hw
      by_cases ht : W ≤ m
      · exact hlarge m ht
      have hp : 0 < m := hq.trans_le hm
      have hp' : 0 < (m:ℝ) := by exact_mod_cast hp
      let L := (U m).filter fun ρ => addOrderOf ρ ≤ 2*m
      have hs : L ⊆ contacts E T s (2*m) := by
        intro ρ hρ
        obtain ⟨hu,hl⟩ := mem_filter.mp hρ
        exact mem_filter.mpr ⟨mem_univ _,hl,(mem_filter.mp (mem_filter.mp hu).1).2.2⟩
      have hc : (L.card:ℝ) ≤ M*((2*m:ℕ):ℝ)^(0.02:ℝ) :=
        (Nat.cast_le.mpr (card_le_card hs)).trans (hcount _ (by omega) (by omega))
      have hl : (∑ ρ ∈ L, g ρ) ≤ M*((2*m:ℕ):ℝ)^(0.02:ℝ) * (D*(m:ℝ)^(-0.25:ℝ)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
        rw [← nsmul_eq_mul,← sum_const]
        refine sum_le_sum fun ρ hρ => ?_
        obtain ⟨hρ',horder⟩ := mem_filter.mp (mem_filter.mp hρ).1
        exact (hcost ρ (mem_filter.mp hρ').2.1).trans
          (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos hp' (Nat.cast_le.mpr horder.le) (by norm_num)) hD.le)
      have he : ((U m).filter fun ρ => ¬ addOrderOf ρ ≤ 2*m) = U (2*m) := by
        ext ρ
        simp only [U,mem_filter]
        exact ⟨fun h => ⟨h.1.1,lt_of_not_ge h.2⟩,
          fun h => ⟨⟨h.1,lt_of_le_of_lt (by omega : m ≤ 2*m) h.2⟩,not_le_of_gt h.2⟩⟩
      rw [← sum_filter_add_sum_filter_not (U m) (fun ρ => addOrderOf ρ ≤ 2*m),he,
        ← double_price M D hp]
      exact add_le_add hl (ih _ (by omega) (by omega))
  exact hi W Q le_rfl (by omega)

lemma energy_cover {U V S : Finset (Freq N)} {d : ℝ} (T : ℕ) (f : Freq N → ℂ)
    (h : ∀ ξ ∈ U, ξ ∈ V ∨ ∃ ρ ∈ S, ξ ∈ ball ρ d) :
    energy T U f ≤ energy T V f + ∑ ρ ∈ S, energy T (ball ρ d) f := by
  simp only [energy,← mul_sum,← expect_sum_comm,← mul_add,← expect_add_distrib]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun ξ _ => ?_) (by positivity)
  have hp (ρ : Freq N) (_hρ : ρ ∈ S) : 0 ≤ if ξ ∈ ball ρ d then ‖f ξ‖^2 else 0 := by
    split_ifs <;> positivity
  have hv : 0 ≤ if ξ ∈ V then ‖f ξ‖^2 else 0 := by split_ifs <;> positivity
  by_cases hu : ξ ∈ U
  · rw [ite_eq_left hu]
    rcases h ξ hu with he|⟨ρ,hρ,hξ⟩
    · exact le_add_of_le_of_nonneg (by simp [he]) (sum_nonneg hp)
    · exact le_add_of_nonneg_of_le hv ((by simp [hξ] : ‖f ξ‖^2 ≤
        if ξ ∈ ball ρ d then ‖f ξ‖^2 else 0).trans (single_le_sum hp hρ))
  · rw [ite_eq_right hu]
    exact add_nonneg hv (sum_nonneg hp)

lemma tail_cover (T : ℕ) (E : Finset (Freq N)) (s : ℝ) (Q W : ℕ) (f : Freq N → ℂ) :
    energy T (tail E T s Q) f ≤ energy T (tail E T s W) f +
      ∑ ρ ∈ contacts E T s W with Q < addOrderOf ρ,
        energy T (ball ρ ((T:ℝ)^s/T)) f := by
  apply energy_cover
  intro ξ hξ
  obtain ⟨hE,hq⟩ := mem_filter.mp hξ
  by_cases h : major T s W ξ
  · obtain ⟨ρ,hρ,hn⟩ := h
    have hc : ρ ∈ contacts E T s W := mem_filter.mpr ⟨mem_univ _,hρ,ξ,hE,hn⟩
    have hl : Q < addOrderOf ρ := lt_of_not_ge fun hh => hq ⟨ρ,hh,hn⟩
    exact Or.inr ⟨ρ,mem_filter.mpr ⟨hc,hl⟩,mem_ball.mpr hn⟩
  exact Or.inl (mem_filter.mpr ⟨hE,h⟩)

end Quartic5.Sparse

end
end

section

/-! The minor-arc power saving and rational-order tail bound, uniform over
all labels and over all semiprime samples with the stated geometric data. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic5.Sparse
open Edge Fejer

variable {t η τ s C δ : ℝ} {z : Quad} {m : ℕ} [NeZero m]

theorem Few.contribution (r : Root t) (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/10^6)
    (hd : 0 < δ) {j : Orders.Label m} (h : Few t η τ s z j) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ E : Finset (Freq N),
        volume E ≤ (T:ℝ)^(-4+s/100) → Saturated (T:=T) t η τ z j E →
        ∀ A B : Finset Quad, Pair t C T A B →
          energy T (tail E T s Q) (signal A B) ≤ δ := by
  obtain ⟨M,hM,Q₀,h₀⟩ := h
  obtain ⟨D,hD,h₁⟩ := order_energy r hC hs'
  have h₂ := minor_limit t hC hs (by linarith) (half_pos hd)
  filter_upwards [eventually_ge_atTop Q₀,eventually_gt_atTop 0,
    dyadic_late M D (half_pos hd)] with Q hQ hq hdy
  filter_upwards [h₀,h₁,h₂] with T hcount hcost hminor
  intro N hn hN hdiv E hE hsat A B hab
  let W := ⌊(T:ℝ)^s⌋₊
  have hw : (W:ℝ) ≤ (T:ℝ)^s := Nat.floor_le (by positivity)
  refine (tail_cover T E s Q W (signal A B)).trans ?_
  have hl := hminor N hdiv E hE A B hab
  have hc (R : ℕ) (hr : Q ≤ R) (hr' : R ≤ 2*W) :
      ((contacts E T s R).card:ℝ) ≤ M*(R:ℝ)^(0.02:ℝ) := by
    refine hcount N hN E hsat R (hQ.trans hr) ?_
    exact (show (R:ℝ) ≤ 2*W by exact_mod_cast hr').trans
      (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hp (ρ : Freq N) (hρ : addOrderOf ρ ≤ W) :=
    hcost N hdiv A B hab ρ ((Nat.cast_le.mpr hρ).trans hw)
  exact (add_le_add hl ((dyadic_bound hM hD hc hp hq).trans hdy)).trans_eq (add_halves _)

set_option maxHeartbeats 650000 in
theorem goal (r : Root t) : Goal t := by
  obtain ⟨τ₀,hτ₀,hh⟩ := sparse_contacts r
  refine ⟨τ₀,hτ₀,?_⟩
  intro s τ η C δ z m hm hs hs' ht ht' hη hη' hC hd hz
  have h := eventually_all.mpr (fun j : Orders.Label m =>
    Few.contribution r hC hs hs' hd (hh hs' ht ht' hη hη' hz j))
  apply eventually_atTop.mp
  filter_upwards [h] with Q hQ
  filter_upwards [eventually_all.mpr hQ] with T hT
  intro N hn hN hdiv j
  exact hT j N hN hdiv

end Quartic5.Sparse

end
end
