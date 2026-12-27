import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SignalCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LevelsCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from ScalarTransfer in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Layer-cake estimate at three spectral levels, before integration. -/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped InnerProductSpace Matrix

variable {c v y : ℝ} {j : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {A Q D : Mat H} (p : Plan j c v)

def tariff (j : ℕ) (c v : ℝ) : Fin 3 → ℝ :=
  ![2*threshold j v 1,2*threshold j v 2,c]

def stepCost (j : ℕ) (c v y : ℝ) := 2*v +
  ∑ i, tariff j c v i * trigger (threshold j v i) y ^ 2

include p

theorem Plan.tariff_pos (i : Fin 3) : 0 < tariff j c v i := by
  have h₁ := p.level_pos 1
  have h₂ := p.level_pos 2
  have hc := p.radius
  fin_cases i <;> simp [tariff] <;> positivity

theorem Plan.bound (hy : |y| ≤ c) : |y| ≤ stepCost j c v y := by
  have h₀ := p.level_pos 0
  have h₁ := p.level_pos 1
  have h₂ := p.level_pos 2
  have hv := p.level
  have hc := p.radius
  have a : (0:ℝ) ≤ 2*threshold j v 1 * trigger (threshold j v 0) y ^ 2 := by positivity
  have b : (0:ℝ) ≤ 2*threshold j v 2 * trigger (threshold j v 1) y ^ 2 := by positivity
  have d : (0:ℝ) ≤ c * trigger (threshold j v 2) y ^ 2 := by positivity
  rw [stepCost,Fin.sum_univ_three]
  simp only [tariff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  rcases le_or_gt |y| (2*threshold j v 0) with hs|hs
  · have he : threshold j v 0 = v := by simp [threshold,levelPow]
    linarith only [hs,he,a,b,d]
  rw [trigger_on h₀ hs.le]
  rcases le_or_gt |y| (2*threshold j v 1) with ht|ht
  · linarith only [ht,b,d,hv]
  rw [trigger_on h₁ ht.le]
  rcases le_or_gt |y| (2*threshold j v 2) with hr|hr
  · linarith only [hr,d,hv,h₁]
  rw [trigger_on h₂ hr.le]
  linarith only [hy,hv,h₁,h₂]

omit p

theorem cfc_stepCost (ha : IsSelfAdjoint A) (j : ℕ) (c v : ℝ) :
    cfc (stepCost j c v) A = (2*v) • (1 : Mat H) +
       ∑ i, tariff j c v i • (cfc (trigger (threshold j v i)) A)^2 := by
  have ht (i : Fin 3) :
      cfc (fun y => tariff j c v i * trigger (threshold j v i) y ^ 2) A =
        tariff j c v i • (cfc (trigger (threshold j v i)) A)^2 := by
    rw [cfc_const_mul _ _ A (mat_cont ha _),cfc_pow _ _ A (mat_cont ha _) ha]
  unfold stepCost
  simp only [Fin.sum_univ_three]
  rw [cfc_add A _ _ (mat_cont ha _) (mat_cont ha _),
    cfc_const _ A ha,Algebra.algebraMap_eq_smul_one,
    cfc_add A _ _ (mat_cont ha _) (mat_cont ha _),
    cfc_add A _ _ (mat_cont ha _) (mat_cont ha _),ht,ht,ht]

theorem cut_norm (hq : IsSelfAdjoint Q) (he : Q*Q = Q)
    (hd : IsSelfAdjoint D) (hc : 0 ≤ c) :
    ‖cutMatrix Q D c‖ ≤ c := by
  have hs := cut_self hq D c
  have hh : (cutMatrix Q D c)^2 ≤ c^2 • (1 : Mat H) :=
    compressed_bound hq he IsSelfAdjoint.cfc (sq_nonneg c) (clip_bound hd hc)
  have hs' := norm_sq_of_le (A:=cutMatrix Q D c) (sq_nonneg c)
    (by rw [hs.star_eq,← pow_two]; exact hh)
  exact (sq_le_sq₀ (norm_nonneg _) hc).mp hs'

include p

theorem Plan.spectral [Nonempty H] (ha : IsSelfAdjoint A) (hb : ‖A‖ ≤ c)
    (u : H → ℂ) :
    |(star u ⬝ᵥ (A *ᵥ u)).re| ≤
      2*v*(∑ i, ‖u i‖^2) +
      ∑ i, tariff j c v i * (star u ⬝ᵥ ((cfc (trigger (threshold j v i)) A)^2 *ᵥ u)).re := by
  have hs (y : ℝ) (hy : y ∈ spectrum ℝ A) : |y| ≤ stepCost j c v y :=
    p.bound ((Real.norm_eq_abs y).ge.trans ((spectrum.norm_le_norm_of_mem hy).trans hb))
  have h₁ := cfc_mono (a:=A) (f:=fun y : ℝ => y) (g:=stepCost j c v)
    (fun y hy => (le_abs_self y).trans (hs y hy)) (mat_cont ha _) (mat_cont ha _)
  have h₂ := cfc_mono (a:=A) (f:=fun y : ℝ => -y) (g:=stepCost j c v)
    (fun y hy => (neg_le_abs y).trans (hs y hy)) (mat_cont ha _) (mat_cont ha _)
  rw [cfc_id' ℝ A ha] at h₁
  rw [cfc_neg (fun y : ℝ => y),cfc_id' ℝ A ha] at h₂
  let w : Cell H := WithLp.toLp 2 u
  have ht := act_mono h₁ w
  have hu := act_mono h₂ w
  have h₀ : |(star u ⬝ᵥ (A *ᵥ u)).re| ≤ ⟪w,act (cfc (stepCost j c v) A) w⟫_ℝ := by
    rw [real_action] at ht hu
    rw [Matrix.neg_mulVec,dotProduct_neg,Complex.neg_re] at hu
    exact abs_le.mpr ⟨neg_le.mp hu,ht⟩
  rw [cfc_stepCost ha,act_add,inner_add_right,act_sum,inner_sum,act_smul,act_one,
    real_inner_smul_right,real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq] at h₀
  simp only [act_smul,real_inner_smul_right,real_action] at h₀
  exact h₀


end
end NineCM.Low

end

section

/-! The actual vector packets, retaining the signed quadratic form. -/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock

variable {H : Type*} [Fintype H] [DecidableEq H] {N T j : ℕ} [NeZero N]
  {γ γinv z : Triple} {W A U : Finset Triple} {α c v : ℝ}
  {B C : Finset H}

def avQ (T : ℕ) (W : Finset Triple) (f : Triple → Triple → H → ℂ)
    (M : Cubic81.Small.Symbol (Grid N) H) :=
  𝔼 x ∈ box3 (2*T), 𝔼 ξ : Freq N,
    (star (packet W f x ξ) ⬝ᵥ (M ξ *ᵥ packet W f x ξ)).re

def avMass (N : ℕ) [NeZero N] (T : ℕ) (W : Finset Triple) (f : Triple → Triple → H → ℂ) :=
  𝔼 x ∈ box3 (2*T), 𝔼 ξ : Freq N, ∑ i, ‖packet W f x ξ i‖^2

omit [DecidableEq H] in
theorem mass_nn (W : Finset Triple) (f : Triple → Triple → H → ℂ) :
    0 ≤ avMass N T W f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable [AddCommGroup H] (X : Steps (Grid N) H U) (p : Plan j c v)

include p in
theorem av_spectral (hs : X.Symmetric) (B : Finset H)
    (α : ℝ) (T : ℕ) (W : Finset Triple) (f : Triple → Triple → H → ℂ) :
    |avQ T W f (X.trim α B c)| ≤ 2*v*avMass N T W f +
      ∑ i, tariff j c v i * avQ T W f (X.detect α B c (threshold j v i) ^ 2) := by
  have h (x : Triple) (ξ : Freq N) := p.spectral
    (cut_self (gate_hermitian (Γ:=Grid N) B ξ).isSelfAdjoint (X.full α ξ) c)
    (cut_norm (gate_hermitian B ξ).isSelfAdjoint (congrFun (gate_gate (Γ:=Grid N) B) ξ)
      (X.full_hermitian hs α ξ).isSelfAdjoint p.radius.le) (packet W f x ξ)
  unfold avQ avMass Steps.trim Steps.detect
  simp only [Steps.trim,Pi.pow_apply]
  apply (abs_expect_le _ _).trans
  simp only [mul_expect,← expect_sum_comm,← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  apply (abs_expect_le _ _).trans
  exact expect_le_expect fun ξ _ => h x ξ

variable {P : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] (q : ∀ p, Grid N →+ F p)
  {Y : Triple →+ H} {E M : Cubic81.Small.Symbol (Grid N) H}

theorem av_split (d : ℝ) (hγ : NineCM.prod γinv γ = one)
    (hC : ∀ y ∈ A, -Y (NineCM.prod γinv y) ∈ C) :
    avQ T W (vecWork γ γinv A Y) (E^2) =
      avQ T W (vecWork γ γinv A Y) (firstBand F q d E M) +
      avQ T W (vecWork γ γinv A Y) (secondBand F q C d E M) := by
  have he : firstBand F q d E M + discarded F q d E M = E^2 := primary_add _ _ _ _ _
  rw [← he,avQ,avQ,avQ,← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  rw [← expect_add_distrib]
  refine expect_congr rfl fun ξ _ => ?_
  rw [Pi.add_apply,Matrix.add_mulVec,dotProduct_add,Complex.add_re]
  rw [secondBand,secondary,Pi.mul_apply,Pi.mul_apply,
    ← Matrix.mulVec_mulVec,vecWork_gate hγ hC,← Matrix.mulVec_mulVec,
    ← Fock.mul_symm (gate_hermitian C ξ),vecWork_gate hγ hC]
  rfl


def expense (a : ℝ) (W : Finset Triple) := (W.card:ℝ)^2 * exp (-0.018*a)
def price (j : ℕ) (i : Fin 3) := 128/(j:ℝ)^(gainPow i)

theorem price_nn (j : ℕ) (i : Fin 3) : 0 ≤ price j i := by unfold price; positivity

variable {Q : Type*} (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] (q' : ∀ p, Grid N →+ G p)
  [∀ p, Nontrivial (F p)] [∀ p, Nontrivial (G p)]
  {L a S R : ℝ} {i : Fin 3}

theorem av_pair (hf : Auxiliary F L a S j) (hg : Auxiliary G L a R j)
    (hL : L = 3 * log T) (hq : Residues F q T L) (hq' : Residues G q' T L)
    (hp : Pair F G q q' L a S R j C E M)
    (hγ : NineCM.prod γinv γ = one) (hδ : (normForm γinv).natAbs = 1)
    (hA : ∀ p y, y ∈ A → q p (reduce N (NineCM.prod γinv y)) ≠ 0)
    (hA' : ∀ p y, y ∈ A → q' p (reduce N (NineCM.prod γinv y)) ≠ 0)
    (hC : ∀ y ∈ A, -Y (NineCM.prod γinv y) ∈ C)
    (hj : 0 < (j:ℝ)) (hF : (j:ℝ)^(gainPow i) ≤ exp (sieveB F))
    (hG : (j:ℝ)^(gainPow i) ≤ exp (sieveB G)) :
    avQ T W (vecWork γ γinv A Y) (E^2) ≤
      price j i * avMass N T W (vecWork γ γinv A Y) + 2*expense a W := by
  have h₁ := vecWork_window (Y:=Y) (W:=W) hf.scale hL hq hp.first hγ hδ hA
  have h₂ := vecWork_window (Y:=Y) (W:=W) hg.scale hL hq' hp.second hγ hδ hA'
  rw [av_split F q (M:=M) (delta L j) hγ hC]
  apply (add_le_add h₁ h₂).trans
  have hprice : (sieveSaving (sieveB F))⁻¹ + (sieveSaving (sieveB G))⁻¹ ≤ price j i := by
    simp only [sieveSaving,inv_div,price]
    apply (add_le_add (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (64:ℝ))
      (by positivity) hF) (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (64:ℝ))
        (by positivity) hG)).trans
    rw [← add_div]
    norm_num
  have h3 := mul_le_mul_of_nonneg_right hprice
    (mass_nn (N:=N) (T:=T) W (vecWork γ γinv A Y))
  unfold expense avMass at *
  linarith only [h3]

end
end NineCM.Low

end

section

/-! Sum over the three thresholds and remove the finite label space. -/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock

variable {j N T : ℕ} {c v a L α : ℝ} (p : Plan j c v)

include p

theorem Plan.tariff_total (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60) :
    ∑ i, tariff j c v i ≤ 12*(j:ℝ)^60 := by
  have hu (m : ℕ) (hm : m ≤ 60) : v*(j:ℝ)^m ≤ (j:ℝ)^60 :=
    (mul_le_of_le_one_left (by positivity) hv).trans (pow_le_pow_right₀ p.oneR hm)
  have hh : ∑ i, tariff j c v i = 2*(v*(j:ℝ)^10)+2*(v*(j:ℝ)^30)+c := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hh]
  linarith only [hu 10 (by decide),hu 30 (by decide),hc]

theorem Plan.tariff_cost (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60) :
    ∑ i, tariff j c v i * price j i ≤ 1536 / (j:ℝ)^2 := by
  have hj := p.positive
  rw [Fin.sum_univ_three]
  change 2*(v*(j:ℝ)^10)*(128/(j:ℝ)^12) + 2*(v*(j:ℝ)^30)*(128/(j:ℝ)^32) +
    c*(128/(j:ℝ)^62) ≤ _
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity :
    (0:ℝ) ≤ 128/(j:ℝ)^62))).trans
  field_simp
  linarith only [hv]

omit p

def basePrice (j : ℕ) (v : ℝ) := 2*v + 1536/(j:ℝ)^2
def windowPrice (j : ℕ) := 24*(j:ℝ)^60

variable [NeZero N] {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]
  {γ γinv z : Triple} {W A U : Finset Triple} {B : Finset H}
  {X : Steps (Grid N) H U} {f : Triple → Triple → H → ℂ}
  {Y : Triple →+ H} {ρ : Grid N →+ H}

def AllCosts (X : Steps (Grid N) H U) (j T : ℕ) (a c v α : ℝ)
    (B : Finset H) (W : Finset Triple) (f : Triple → Triple → H → ℂ) :=
  ∀ i, avQ T W f (X.detect α B c (threshold j v i) ^ 2) ≤
    price j i * avMass N T W f + 2*expense a W

include p

theorem combine (hs : X.Symmetric) (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (h : AllCosts X j T a c v α B W f) :
    |avQ T W f (X.trim α B c)| ≤
      basePrice j v * avMass N T W f + windowPrice j * expense a W := by
  have ht (i : Fin 3) := mul_le_mul_of_nonneg_left (h i) (p.tariff_pos i).le
  apply (av_spectral X p hs B α T W f).trans
  apply (add_le_add le_rfl (sum_le_sum (s:=univ) (fun i _ => ht i))).trans
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  have he : 0 ≤ expense a W := by unfold expense; positivity
  have h₁ := mul_le_mul_of_nonneg_right (p.tariff_cost hv hc) (mass_nn (T:=T) (N:=N) W f)
  have h₂ := mul_le_mul_of_nonneg_right (p.tariff_total hv hc) he
  unfold basePrice windowPrice
  linarith only [h₁,h₂]

theorem collapse (hs : X.Symmetric) (hval : ∀ u, incl (X.val u) = u.val)
    (hfreq : ∀ t, X.freq t = reduce N (NineCM.prod (incl t) z))
    (htag : ∀ t, X.tag t = Y (NineCM.prod (incl t) z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    (hγ : NineCM.prod γinv γ = one)
    (hB : ∀ y ∈ A, -Y (NineCM.prod γinv y) ∈ B)
    (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (h : AllCosts X j T a c v (L/U.card) B W (vecWork γ γinv A Y)) :
    |𝔼 x ∈ box3 (2*T), 𝔼 ξ : Freq N, clip c (L * symbol z U ξ) *
      ‖scalarPacket W γ A x ξ‖^2| ≤
    basePrice j v * (𝔼 x ∈ box3 (2*T), 𝔼 ξ : Freq N, ‖scalarPacket W γ A x ξ‖^2) +
      windowPrice j * expense a W := by
  have hh := combine p hs hv hc h
  unfold avQ avMass at hh
  simpa only [packet_trim hs hval hfreq htag hρ hγ hB,packet_mass hρ] using hh


end
end NineCM.Low

end

section

/-!
Restoration of the scalar expression on the shifted unit piece. The
bound is uniform over all subsets of the selected physical vertices.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open scoped Matrix
open Supply Fock

variable {j N T D : ℕ} [NeZero N] {H : Type*} [Fintype H] [DecidableEq H] [AddCommGroup H]
  {γ γinv z : Triple} {A U : Finset Triple} {B : Finset H}
  {X : Steps (Grid N) H U} {Y : Triple →+ H} {ρ : Grid N →+ H}
  {c v a L R : ℝ} (p : Plan j c v)

def response (N : ℕ) [NeZero N] (U A : Finset Triple) (z : Triple) (L c : ℝ) :=
  𝔼 ξ : Freq N, clip c (L * symbol z U ξ) * ‖wave A ξ‖^2

def restError (T j D : ℕ) (a : ℝ) :=
  windowPrice j * (box3 D).card * ((box3 (2*T)).card:ℝ) * exp (-0.018*a)

def drift (D : ℕ) (L R : ℝ) := L * sqrt (24*R/(2*D+1))

include p in
theorem recover (hs : X.Symmetric) (hval : ∀ u, incl (X.val u) = u.val)
    (hfreq : ∀ t, X.freq t = reduce N (NineCM.prod (incl t) z))
    (htag : ∀ t, X.tag t = Y (NineCM.prod (incl t) z))
    (hρ : ∀ t, Y t = ρ (reduce N t))
    (hγ : NineCM.prod γinv γ = one) (hγ' : (normForm γ).natAbs = 1)
    (hB : ∀ y ∈ A, -Y (NineCM.prod γinv y) ∈ B)
    (hv : v ≤ 1) (hc : c ≤ 8*(j:ℝ)^60)
    (hA : A ⊆ box3 T) (hN : 4*T < N) (hD : D ≤ T)
    (hW : ∀ w ∈ box3 D, ‖NineCM.prod γ w‖ ≤ T)
    (hU : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (h : AllCosts X j T a c v (L/U.card) B (box3 D) (vecWork γ γinv A Y)) :
    |response N (Piece.shift γ U) A z L c| ≤
      (basePrice j v + drift D L R)*(A.card:ℝ) + restError T j D a := by
  let σ := Residue.unitAction N hγ'
  have hσ := Residue.unitAction_reduce N hγ'
  have hg := restore_gap (g := fun ξ => clip c (L*symbol z U ξ)) σ hσ hA hN hD hW
    (clip_step hL p.radius.le U z) hU hR hL
  have he (ξ : Freq N) : symbol z U (ξ.compAddMonoidHom σ.toAddMonoidHom) =
      symbol z (Piece.shift γ U) ξ := Mid.pull_symbol hγ' U z ξ
  simp only [he] at hg
  have hm := restore_mass σ hσ hA hN hD hW
  have hb := collapse p hs hval hfreq htag hρ hγ hB hv hc h
  let d := ((box3 D).card:ℝ)
  let b := ((box3 (2*T)).card:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (card_pos.mpr (box_nonempty D))
  have hn : 0 ≤ b/d := by unfold d b; positivity
  have hb' := mul_le_mul_of_nonneg_left hb hn
  have her : b/d * (windowPrice j * expense a (box3 D)) = restError T j D a := by
    change b/d * (windowPrice j * (d^2 * exp (-0.018*a))) =
      windowPrice j * d * b * exp (-0.018*a)
    field_simp
  rw [mul_add,mul_left_comm _ (basePrice j v),her] at hb'
  conv_lhs at hb' => lhs; rw [← abs_of_nonneg hn]
  rw [← abs_mul] at hb'
  unfold b d at hb'
  rw [hm] at hb'
  unfold response drift
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hg
  linarith only [hb',hh]


end
end NineCM.Low

end
