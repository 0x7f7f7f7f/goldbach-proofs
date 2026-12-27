import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WordCreator
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Power bounds for step differences of symbols. A single auxiliary
constant K bounds the dimension, finite summation lengths and inverse
thresholds. The step size is kept apart from K.
-/

namespace Quartic5.Small
open Finset Matrix
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H Γ ι : Type*} [Fintype H] [DecidableEq H]
  [AddCommGroup Γ] {K D : ℝ} {η : AddChar Γ ℂ}
  {n m r : ℕ} {A B : Symbol Γ H}

structure Growth (η : AddChar Γ ℂ) (K D : ℝ) (n : ℕ) (A : Symbol Γ H) : Prop where
  scale : 2 ≤ K
  step : 0 ≤ D
  size : ∀ ξ, ‖A ξ‖ ≤ K^n
  change : ∀ ξ, ‖A (ξ+η) - A ξ‖ ≤ K^n * D

namespace Growth

theorem one_le (ha : Growth η K D n A) : 1 ≤ K := by linarith only [ha.scale]
theorem pos (ha : Growth η K D n A) : 0 < K := by linarith only [ha.scale]
theorem up (ha : Growth η K D n A) (h : n ≤ m) : Growth η K D m A :=
  ⟨ha.scale,ha.step,fun ξ => (ha.size ξ).trans (pow_le_pow_right₀ ha.one_le h),
    fun ξ => (ha.change ξ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.one_le h) ha.step)⟩

theorem one (hk : 2 ≤ K) (hd : 0 ≤ D) : Growth η K D 0 (1 : Symbol Γ H) := by
  refine ⟨hk,hd,?_,?_⟩
  · intro ξ
    rw [Pi.one_apply,pow_zero]
    exact UnitCap.norm_le ⟨zero_le_one,le_rfl⟩
  · intro ξ; simp [hd]

theorem vertex (hk : 2 ≤ K) (hd : 0 ≤ D) (C : Finset H) :
    Growth η K D 0 (gate Γ C) := by
  refine ⟨hk,hd,fun ξ => ?_,fun ξ => ?_⟩
  · rw [pow_zero]; exact (gate_cap C ξ).norm_le
  · simp [gate,hd]

theorem translate (ha : Growth η K D n A) (δ : AddChar Γ ℂ) :
    Growth η K D n (shift δ A) := by
  refine ⟨ha.scale,ha.step,fun ξ => ha.size _,fun ξ => ?_⟩
  simp only [shift,add_right_comm ξ η δ]
  exact ha.change _

theorem twice {x y b : ℝ} (hk : 2 ≤ K) (hx : x ≤ b) (hy : y ≤ b) (hb : 0 ≤ b) :
    x+y ≤ K*b := by nlinarith only [hk,hx,hy,hb]

theorem add (ha : Growth η K D n A) (hb : Growth η K D n B) :
    Growth η K D (n+1) (A+B) := by
  have hk := ha.pos
  have hd := ha.step
  refine ⟨ha.scale,ha.step,fun ξ => ?_,fun ξ => ?_⟩
  · rw [Pi.add_apply,pow_succ']
    exact (norm_add_le _ _).trans (twice ha.scale (ha.size ξ) (hb.size ξ) (by positivity))
  · rw [Pi.add_apply,Pi.add_apply,pow_succ',mul_assoc,add_sub_add_comm]
    exact (norm_add_le _ _).trans (twice ha.scale (ha.change ξ) (hb.change ξ) (by positivity))

theorem sub (ha : Growth η K D n A) (hb : Growth η K D n B) :
    Growth η K D (n+1) (A-B) := by
  have hk := ha.pos
  have hd := ha.step
  refine ⟨ha.scale,ha.step,fun ξ => ?_,fun ξ => ?_⟩
  · rw [Pi.sub_apply,pow_succ']
    exact (norm_sub_le _ _).trans (twice ha.scale (ha.size ξ) (hb.size ξ) (by positivity))
  · rw [Pi.sub_apply,Pi.sub_apply,pow_succ',mul_assoc,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (twice ha.scale (ha.change ξ) (hb.change ξ) (by positivity))

theorem smul (ha : Growth η K D n A) {w : ℝ} (hw : |w| ≤ K^r) :
    Growth η K D (r+n) ((w:ℂ) • A) := by
  have hk := ha.pos
  refine ⟨ha.scale,ha.step,fun ξ => ?_,fun ξ => ?_⟩
  · rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,pow_add]
    exact mul_le_mul hw (ha.size ξ) (norm_nonneg _) (by positivity)
  · rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      pow_add,mul_assoc]
    exact mul_le_mul hw (ha.change ξ) (norm_nonneg _) (by positivity)

theorem mul (ha : Growth η K D n A) (hb : Growth η K D m B) :
    Growth η K D (n+m+1) (A*B) := by
  have hk := ha.pos
  have hd := ha.step
  refine ⟨ha.scale,ha.step,fun ξ => ?_,fun ξ => ?_⟩
  · rw [Pi.mul_apply,pow_succ',pow_add]
    exact (norm_mul_le _ _).trans ((mul_le_mul (ha.size ξ) (hb.size ξ)
      (norm_nonneg _) (by positivity)).trans (le_mul_of_one_le_left (by positivity) ha.one_le))
  · have he : A (ξ+η)*B (ξ+η) - A ξ*B ξ =
        A (ξ+η)*(B (ξ+η)-B ξ) + (A (ξ+η)-A ξ)*B ξ := by noncomm_ring
    rw [Pi.mul_apply,Pi.mul_apply,he,pow_succ',pow_add,mul_assoc K]
    apply (norm_add_le _ _).trans
    refine twice ha.scale ?_ ?_ (by positivity)
    · rw [mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul (ha.size _) (hb.change _) (norm_nonneg _) (by positivity))
    · rw [mul_right_comm (K^n)]
      exact (norm_mul_le _ _).trans (mul_le_mul (ha.change _) (hb.size _) (norm_nonneg _) (by positivity))

theorem pow (ha : Growth η K D n A) (r : ℕ) :
    Growth η K D ((n+1)*r) (A^r) := by
  induction r with
  | zero => rw [pow_zero]; exact one ha.scale ha.step
  | succ r ih =>
    rw [pow_succ]
    exact (ih.mul ha).up (by rw [Nat.mul_succ]; omega)

theorem sum (hk : 2 ≤ K) (hd : 0 ≤ D) {s : Finset ι} {X : ι → Symbol Γ H}
    (hs : (s.card:ℝ) ≤ K) (ha : ∀ i ∈ s, Growth η K D n (X i)) :
    Growth η K D (n+1) (∑ i ∈ s, X i) := by
  have hK : 0 < K := by linarith
  refine ⟨hk,hd,fun ξ => ?_,fun ξ => ?_⟩
  · rw [Finset.sum_apply,pow_succ']
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun i hi => (ha i hi).size ξ).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  · rw [Finset.sum_apply,Finset.sum_apply,←sum_sub_distrib,pow_succ',mul_assoc]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun i hi => (ha i hi).change ξ).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)

end Growth

theorem Growth.screening (ha : Growth η K D n A) (h : ∀ ξ, 0 ≤ A ξ)
    (hH : (Fintype.card H:ℝ) ≤ K) {d : ℝ} (hd : 0 < d) (hd' : 2/d ≤ K) :
    Growth η K D (n+2) (mask d A) := by
  have hk := ha.pos
  have hs := ha.step
  have ht (x y : ℝ) : |trigger (d/2) x-trigger (d/2) y| ≤ K*|x-y| := by
    apply (trigger_lip (by positivity : 0 < d/2) x y).trans
    rw [show |x-y|/(d/2) = 2/d * |x-y| by ring]
    exact mul_le_mul_of_nonneg_right hd' (abs_nonneg _)
  refine ⟨ha.scale,ha.step,fun ξ => ?_,fun ξ => ?_⟩
  · exact (mask_cap _ _ ξ).norm_le.trans (one_le_pow₀ ha.one_le)
  · apply (cfc_change (pos_self (h (ξ+η))).isHermitian (pos_self (h ξ)).isHermitian
      hk.le ht).trans
    apply (mul_le_mul hH (mul_le_mul_of_nonneg_left (ha.change ξ) hk.le)
      (by positivity) hk.le).trans
    exact le_of_eq (by rw [pow_add]; ring)

theorem Growth.spreading (ha : Growth η K D n A)
    {s : Finset ι} (hs : (s.card:ℝ) ≤ K) (p : ι → AddChar Γ ℂ) :
    Growth η K D ((n+1)*2+1) (spread s p A) :=
  Growth.sum ha.scale ha.step hs fun i _ => (ha.pow 2).translate (p i)

theorem Growth.compression (ha : Growth η K D n A) (C : Finset H) :
    Growth η K D (n+2) (gate Γ C * A * gate Γ C) := by
  have hq := Growth.vertex (η:=η) ha.scale ha.step C
  exact ((hq.mul ha).mul hq).up (by omega)

theorem Growth.signal (ha : Growth η K D n A) (h : ∀ ξ, IsSelfAdjoint (A ξ))
    (hH : (Fintype.card H:ℝ) ≤ K) {v : ℝ} (hv : 0 < v) (hv' : v⁻¹ ≤ K) :
    Growth η K D (n+2) (fun ξ => cfc (trigger v) (A ξ)) := by
  have hk := ha.pos
  have ht (x y : ℝ) : |trigger v x-trigger v y| ≤ K*|x-y| := by
    apply (trigger_lip hv x y).trans
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hv' (abs_nonneg _)
  refine ⟨ha.scale,ha.step,fun ξ => ?_,fun ξ => ?_⟩
  · exact (UnitCap.spect _ _).norm_le.trans (one_le_pow₀ ha.one_le)
  · apply (cfc_change (h (ξ+η)).isHermitian (h ξ).isHermitian hk.le ht).trans
    apply (mul_le_mul hH (mul_le_mul_of_nonneg_left (ha.change ξ) hk.le)
      (by positivity) hk.le).trans
    exact le_of_eq (by rw [pow_add]; ring)

theorem Growth.clipped (ha : Growth η K D n A) (h : ∀ ξ, IsSelfAdjoint (A ξ))
    (hH : (Fintype.card H:ℝ) ≤ K) {R : ℝ} (hr : 0 ≤ R) (hr' : R ≤ K) :
    Growth η K D (n+1) (fun ξ => cfc (clip R) (A ξ)) := by
  have ht (x y : ℝ) : |clip R x-clip R y| ≤ 1*|x-y| := by simpa using clip_lip hr x y
  have hk := ha.pos
  refine ⟨ha.scale,ha.step,fun ξ => ?_,fun ξ => ?_⟩
  · have hs : IsSelfAdjoint (cfc (clip R) (A ξ)) := cfc_predicate _ _
    have hh := norm_sq_of_star_le (A:=cfc (clip R) (A ξ)) (sq_nonneg R)
      (by rw [hs.star_eq,← pow_two]; exact clip_bound (h ξ) hr)
    exact (le_of_sq_le_sq hh hr).trans (hr'.trans (le_self_pow₀ ha.one_le (Nat.succ_ne_zero n)))
  · apply (cfc_change (h (ξ+η)).isHermitian (h ξ).isHermitian zero_le_one ht).trans
    rw [one_mul,pow_succ',mul_assoc]
    exact mul_le_mul hH (ha.change ξ) (norm_nonneg _) hk.le

end
end Quartic5.Small

end

section

/-!
Step estimates for the full and compressed symbols, their spectral
detectors, and the polynomial which bounds a detector.
-/

namespace Quartic5.Small
open Finset Matrix
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H Γ ι : Type*} [Fintype H] [DecidableEq H] [AddCommGroup Γ] {K D : ℝ} {η : AddChar Γ ℂ}
  {n m r : ℕ} {A B : Symbol Γ H}

structure Test.Limited (P : Test) (K : ℝ) : Prop where
  large : 2 ≤ K
  length : (P.k:ℝ)+1 ≤ K
  radius : 1 ≤ P.R
  upper : P.R ≤ K
  pos : 0 < P.v
  inverse : P.v⁻¹ ≤ K

theorem Test.Limited.leadBound {P : Test} (h : P.Limited K) :
    |lead P.k P.v| ≤ K^(1+2*P.k) := by
  have hp := h.pos
  have hk : 0 ≤ K := by linarith [h.large]
  rw [abs_of_nonneg (lead_nn _ hp.le),lead,div_eq_mul_inv,←inv_pow,pow_add,pow_one]
  exact mul_le_mul h.length (pow_le_pow_left₀ (by positivity) h.inverse _) (by positivity) hk

theorem Test.Limited.weightBound {P : Test} (h : P.Limited K) (i : ℕ) :
    |weight P.k P.J P.R P.v (i+1)| ≤ K^(1+4*P.k) := by
  have hp := h.pos
  have hr := h.radius
  have hk : 1 ≤ K := hr.trans h.upper
  have hr' : 0 < P.R := by linarith
  rw [abs_of_nonneg (weight_nn _ _ hr'.le hp.le _),weight,tailWeight,
    show 1+4*P.k = (1+2*P.k)+2*P.k by omega,pow_add]
  apply mul_le_mul ((le_abs_self _).trans h.leadBound) _ (by positivity) (pow_nonneg
    (zero_le_one.trans hk) _)
  apply (div_le_self (by positivity) (one_le_pow₀ hr)).trans
  exact (pow_le_pow_left₀ hr'.le h.upper _).trans (pow_le_pow_right₀ hk (by omega))

namespace Steps

variable {U : Type*} [Fintype Γ] [AddCommGroup H] [Fintype U]
  (S : Steps Γ H U) {a : ℝ}

structure Limited (η : AddChar Γ ℂ) (K D a : ℝ) : Prop where
  large : 2 ≤ K
  step : 0 ≤ D
  dimension : (Fintype.card H:ℝ) ≤ K
  size : (Fintype.card U:ℝ) ≤ K
  amplitude : |a| ≤ K
  short : ∀ u, ‖η (S.freq (S.val u)) - 1‖ ≤ D

variable (hs : S.Limited η K D a)
include hs

theorem Limited.jump (u : U) : Growth η K D 2 (S.jump a u) := by
  have hk : 0 ≤ K := by linarith [hs.large]
  have hD := hs.step
  refine ⟨hs.large,hs.step,fun ξ => ?_,fun ξ => ?_⟩
  · rw [pow_two]
    apply le_trans _ (mul_le_mul_of_nonneg_right hs.dimension hk)
    apply matrix_bound hk
    intro i j
    rw [Steps.jump,Matrix.of_apply]
    split
    · rw [norm_mul,AddChar.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hs.amplitude
    · rwa [norm_zero]
  · rw [pow_two,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right hs.dimension (mul_nonneg hk hD))
    apply matrix_bound (mul_nonneg hk hD)
    intro i j
    simp only [Steps.jump,Matrix.sub_apply,Matrix.of_apply]
    split
    · rw [AddChar.add_apply,←mul_assoc,← mul_sub_one,norm_mul,norm_mul,AddChar.norm_apply,
        mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul hs.amplitude (hs.short _) (norm_nonneg _) hk
    · simp [mul_nonneg hk hD]

theorem Limited.full : Growth η K D 3 (S.full a) :=
  Growth.sum hs.large hs.step (by rw [card_univ]; exact hs.size)
    fun u _ => Limited.jump S hs u

theorem Limited.restrict (C : Finset H) : Growth η K D 5 (S.restrict a C) :=
  (Limited.full S hs).compression C

theorem Limited.detector (hsym : S.Symmetric) (C : Finset H)
    {P : Test} (h : P.Limited K) : Growth η K D 8 (S.detect a C P.R P.v) := by
  have hc := (Limited.full S hs).clipped (fun ξ => (S.full_hermitian hsym a ξ).isSelfAdjoint)
    hs.dimension P.radius h.upper
  have hh : Growth η K D 6 (S.trim a C P.R) := hc.compression C
  exact hh.signal (fun ξ => cut_self (gate_cap C ξ).self _ _) hs.dimension h.pos h.inverse

theorem Limited.extra (C : Finset H) (i J : ℕ) :
    Growth η K D (12*i+8*J+4) (S.extra a C i J) := by
  have hx := (Limited.restrict S hs C).pow i
  have hy := (Limited.full S hs).pow (2*J)
  have hv := Growth.vertex (η:=η) hs.large hs.step C
  exact ((((hx.mul hv).mul hy).mul hv).mul hx).up (by omega)

theorem Limited.positive (C : Finset H) {P : Test} (h : P.Limited K) :
    Growth η K D (16*P.k+8*P.J+7) (S.test a P C) := by
  have hh := ((Limited.restrict S hs C).pow (2*P.k)).smul h.leadBound
  have hx : Growth η K D (16*P.k+8*P.J+5+1)
      (∑ i ∈ range P.k, (weight P.k P.J P.R P.v (i+1):ℂ) • S.extra a C i P.J) := by
    apply Growth.sum hs.large hs.step (by rw [card_range]; linarith [h.length])
    intro i hi
    have hi' := mem_range.mp hi
    exact ((Limited.extra S hs C i P.J).smul (h.weightBound i)).up (by omega)
  exact (hh.up (show 1+2*P.k+(5+1)*(2*P.k) ≤ 16*P.k+8*P.J+5+1 by omega)).add hx

end Steps

end
end Quartic5.Small

end

section

/-!
Propagating step bounds through both bands and the fibre masks.
The large exponents are applied only to the auxiliary quantity K.
-/

namespace Quartic5.Small
open Finset Matrix
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {H Γ ι : Type*} [Fintype H] [DecidableEq H] [AddCommGroup Γ] {K D d : ℝ} {η : AddChar Γ ℂ}
  {n : ℕ} {E S T : Symbol Γ H}

open Seven

variable (F : ι → Type*) [Fintype ι] [∀ p, AddCommGroup (F p)] [∀ p, Fintype (F p)]
  (π : ∀ p, Γ →+ F p)

theorem Growth.sieve [∀ p, Nontrivial (F p)] (hB : 0 < sieveB F)
    (h : (Fintype.card (SieveLabel F):ℝ) ≤ K) (ht : Growth η K D n T) :
    Growth η K D (n+1) (smix F π T) := by
  apply Growth.sum ht.scale ht.step (by rwa [card_univ])
  intro i _
  have hh : |amp F i| ≤ K^0 := by
    rw [abs_of_nonneg (amp_nn F i),pow_zero]
    exact (single_le_sum (s:=univ) (f:=amp F) (fun i _ => amp_nn F i)
      (mem_univ i)).trans_eq (sieve_amplitude_norm F hB)
  exact ((ht.translate (sieveLift F π i)).smul hh).up (by omega)

theorem Growth.fibre (ht : Growth η K D n T) (hT : ∀ ξ, UnitCap (T ξ)) {j : ℕ}
    (hH : (Fintype.card H:ℝ) ≤ K) (hd : 0 < d) (hd' : 2/d ≤ K)
    (p : ι) (h : ((ballLine F π j p).card:ℝ) ≤ K) :
    Growth η K D ((n+1)*2+3) (fibreMask F π j d T p) :=
  (ht.spreading h (along F π p)).screening (spread_pos _ _ hT) hH hd hd'

section split
variable {Y : Type*} {W : Finset Y} {w : Y → AddChar Γ ℂ}

theorem Growth.guarded (he : Growth η K D 8 E) (hs : Growth η K D n S)
    (hE : ∀ ξ, UnitCap (E ξ)) (hS : ∀ ξ, 0 ≤ S ξ) (hH : (Fintype.card H:ℝ) ≤ K)
    (hd : 0 < d) (hd' : 2/d ≤ K) (hw : (W.card:ℝ) ≤ K) (w : Y → AddChar Γ ℂ) :
    Growth η K D (2*n+27) (guardOp W w d E S) := by
  have hm := (hs.screening hS hH hd hd').spreading hw w
  have hy := (he.mul hm).mul he
  exact (hy.screening (aggregate_pos W w d hE S) hH hd hd').up (by omega)

theorem Growth.principal (he : Growth η K D 8 E) (hs : Growth η K D n S)
    (hE : ∀ ξ, UnitCap (E ξ)) (hS : ∀ ξ, 0 ≤ S ξ) (hH : (Fintype.card H:ℝ) ≤ K)
    (hd : 0 < d) (hd' : 2/d ≤ K) (hw : (W.card:ℝ) ≤ K) (w : Y → AddChar Γ ℂ) :
    Growth η K D (4*n+76) (primary W w d E S) := by
  have hg := (he.guarded hs hE hS hH hd hd' hw w).pow 2
  have ho := (Growth.one (η:=η) (H:=H) he.scale he.step).up
    (Nat.zero_le ((2*n+27+1)*2))
  exact ((he.mul (ho.sub hg)).mul he).up (by omega)

theorem Growth.second (he : Growth η K D 8 E) (hs : Growth η K D n S)
    (hE : ∀ ξ, UnitCap (E ξ)) (hS : ∀ ξ, 0 ≤ S ξ) (hH : (Fintype.card H:ℝ) ≤ K)
    (hd : 0 < d) (hd' : 2/d ≤ K) (hw : (W.card:ℝ) ≤ K) (w : Y → AddChar Γ ℂ)
    (C : Finset H) :
    Growth η K D (4*n+76) (secondary C W w d E S) := by
  have hg := (he.guarded hs hE hS hH hd hd' hw w).pow 2
  exact (((he.mul hg).mul he).compression C).up (by omega)
end split

def Test.bandDegree (P : Test) := 4*(16*P.k+8*P.J+8)+76

def Test.maskDegree (P : Test) := (P.bandDegree+1)*2+3

def firstBand (d : ℝ) (E T : Symbol Γ H) :=
  primary univ (fun v => -sieveLift F π v) d E (smix F π T)

def secondBand (C : Finset H) (d : ℝ) (E T : Symbol Γ H) :=
  secondary C univ (fun v => -sieveLift F π v) d E (smix F π T)

variable [∀ p, Nontrivial (F p)]
  {U : Type*} [Fintype Γ] [AddCommGroup H] [Fintype U] (X : Steps Γ H U)
  {a : ℝ} {P : Test}

theorem Steps.limited_bands (hx : X.Limited η K D a) (hX : X.Symmetric) (hP : P.Limited K)
    (hJ : 0 < P.J) (hB : 0 < sieveB F)
    (h : (Fintype.card (SieveLabel F):ℝ) ≤ K) (hd : 0 < d) (hd' : 2/d ≤ K)
    (B C : Finset H) :
    Growth η K D P.bandDegree (firstBand F π d (X.detect a B P.R P.v) (X.test a P B)) ∧
    Growth η K D P.bandDegree (secondBand F π C d (X.detect a B P.R P.v) (X.test a P B)) := by
  let E := X.detect a B P.R P.v
  have he : ∀ ξ, UnitCap (E ξ) := fun _ => UnitCap.spect _ _
  have ht : ∀ ξ, 0 ≤ X.test a P B ξ := fun ξ =>
    (he ξ).sq_nn.trans (X.detect_square hX B a
      (by linarith [hP.radius] : 0 < P.R) hJ hP.pos P.k ξ)
  have hh := Steps.Limited.detector X hx hX B hP
  have hs := Growth.sieve F π hB h (Steps.Limited.positive X hx B hP)
  have hw : ((univ : Finset (SieveLabel F)).card:ℝ) ≤ K := by rwa [card_univ]
  exact ⟨hh.principal hs he (smix_pos F π ht) hx.dimension hd hd' hw _,
    hh.second hs he (smix_pos F π ht) hx.dimension hd hd' hw _ C⟩


end
end Quartic5.Small

end

section

/-!
Cardinality and sensitivity budgets for the local matrix theorem.
We use the modulus count in Seven.Part006 (@zhengjieji, Apache-2.0).
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {P H Γ : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  {j : ℕ} {L a S K D : ℝ}

structure Auxiliary (L a S : ℝ) (j : ℕ) : Prop where
  band : Creation.Band F L j
  scale : Quartic5.Fock.Scale F L a S (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j)
  mass : 0 < sieveB F

variable (h : Auxiliary F L a S j)
include h

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.log_one : 1 ≤ log L := by
  rw [le_log_iff_exp_le (Band.pos F h.band)]
  linarith only [h.band.large,Real.exp_one_lt_d9]

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.one : 1 ≤ S := by linarith [Auxiliary.log_one F h,h.scale.small]

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.work : S ≤ (j:ℝ)*S :=
  le_mul_of_one_le_left (zero_le_one.trans (Auxiliary.one F h))
    (by exact_mod_cast h.band.length)

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.lower (p : P) : 1 ≤ charge F p := by
  linarith [Auxiliary.log_one F h,(h.scale.charges p).1]

omit [∀ p, Nontrivial (F p)] in
theorem Auxiliary.factor (p : P) : (Fintype.card (F p):ℝ) ≤ exp S := by
  rw [← charge_eq F p]
  exact exp_le_exp.mpr (h.scale.charges p).2

theorem Auxiliary.vertices : (Fintype.card P:ℝ) ≤ exp (2*S) := by
  apply (moduli_count F (fun p => (h.scale.charges p).2)).trans
  have hh : sieveB F ≤ exp S := by
    apply h.band.mass.trans
    exact (log_le_iff_le_exp (Band.pos F h.band)).mp
      (by linarith [Auxiliary.log_one F h,h.scale.small])
  rw [two_mul,exp_add]
  exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

theorem Auxiliary.labels : (Fintype.card (SieveLabel F):ℝ) ≤ exp (3*S) := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  have hh (p : P) : (Fintype.card {χ : AddChar (F p) ℂ // χ ≠ 0}:ℝ) ≤ exp S := by
    rw [sieve_card]
    exact (sub_le_self _ zero_le_one).trans (Auxiliary.factor F h p)
  apply (sum_le_sum fun p _ => hh p).trans
  rw [sum_const,card_univ,nsmul_eq_mul,show 3*S=2*S+S by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (Auxiliary.vertices F h) (exp_pos _).le

theorem Auxiliary.labels_add : (Fintype.card (SieveLabel F):ℝ)+1 ≤ exp (4*S) := by
  have hs := Auxiliary.one F h
  have ha : 1 ≤ exp (3*S) := one_le_exp_iff.mpr (by linarith)
  have hb : 2 ≤ exp S := by linarith [Real.add_one_le_exp S]
  rw [show 4*S=3*S+S by ring,exp_add]
  nlinarith only [ha,hb,Auxiliary.labels F h]

theorem Auxiliary.paths (p : P) :
    ((Fintype.card (SieveLabel F):ℝ)+1)^j * (Fintype.card (F p):ℝ) ≤ exp (5*j*S) := by
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) (Auxiliary.labels_add F h) j)
    (Auxiliary.factor F h p) (by positivity) (by positivity)).trans
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  linarith only [Auxiliary.work F h]

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.delta_size :
    2/delta L j ≤ exp (2*j*S) := by
  have hL := Band.pos F h.band
  have hs : 40 * log L ≤ S := by linarith [Auxiliary.log_one F h,h.scale.small]
  have ha : 2 ≤ exp (j*S) := by
    linarith [Real.add_one_le_exp (j*S),Auxiliary.work F h,Auxiliary.one F h]
  rw [delta,depth,div_inv_eq_mul,show 2*(j:ℝ)*S = j*S + j*S by ring,exp_add]
  apply mul_le_mul ha _ (by positivity) (exp_pos _).le
  rw [← log_le_iff_le_exp (by positivity),log_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]

theorem Auxiliary.rare [AddCommGroup Γ] [Fintype Γ] [Fintype H] [DecidableEq H]
    (q : ∀ p, Γ →+ F p) {T : Small.Symbol Γ H} (hT : ∀ ξ, UnitCap (T ξ))
    (ht : (𝔼 ξ, T ξ ^ 2) ≤ exp (-4000*j*S) • (1 : Mat H)) (p : P) :
    ‖𝔼 ξ, fibreMask F q j (delta L j) T p ξ ^ 4‖ ≤ exp (-50*S) := by
  apply (fibreMask_rare F q j (Band.d_pos F h.band) hT (exp_pos _).le ht p).trans
  apply (mul_le_mul (Auxiliary.delta_size F h) (mul_le_mul_of_nonneg_right
    (Auxiliary.paths F h p) (exp_pos (-4000*j*S)).le) (by positivity) (exp_pos _).le).trans
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [Auxiliary.work F h,Auxiliary.one F h]


theorem Auxiliary.ball [AddCommGroup Γ] (q : ∀ p, Γ →+ F p) (p : P) :
    ((ballLine F q j p).card:ℝ) ≤ exp (5*j*S) := by
  apply le_trans _ (Auxiliary.paths F h p)
  exact_mod_cast ballLine_size F q j p

variable [Fintype H] [DecidableEq H] {N : ℕ} [NeZero N] (q : ∀ p, Grid N →+ F p)

theorem Auxiliary.symbols {T : Small.Symbol (Grid N) H} (ht : ∀ ξ, UnitCap (T ξ))
    (hthin : Thin F q T (sieveB F * (4*delta L j)))
    (htiny : (𝔼 ξ, T ξ ^ 2) ≤ exp (-4000*j*S) • (1 : Mat H))
    (hdim : (Fintype.card H:ℝ) ≤ exp (a/1000))
    (hH : (Fintype.card H:ℝ) ≤ K) (hk : exp (5*j*S) ≤ K)
    {n : ℕ} (hstep : ∀ i, Growth (Quartic5.Fock.step N i) K D n T)
    (hr : K^((n+1)*2+3)*D ≤ exp (a/1000)/N) :
    Quartic5.Fock.Symbols F q a S (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j)
      T (fibreMask F q j (delta L j) T) := by
  have hd := Band.d_pos F h.band
  have he : 2/delta L j ≤ K :=
    (Auxiliary.delta_size F h).trans ((exp_le_exp.mpr
      (by linarith only [Auxiliary.work F h,Auxiliary.one F h] : 2*(j:ℝ)*S ≤ 5*j*S)).trans hk)
  refine ⟨hdim,fun ξ => ⟨(ht ξ).nn,(ht ξ).le⟩,
    fun p ξ => ⟨(fibreMask_cap F q _ _ T p ξ).nn,(fibreMask_cap F q _ _ T p ξ).le⟩,
    fibreMask_fixed F q _ _ T,Auxiliary.rare F h q ht htiny,?_,?_,?_⟩
  · exact Band.lower F h.band q (by linarith [h.scale.last,h.scale.large])
      (Auxiliary.lower F h) ht hthin le_rfl
  · intro ξ i
    exact (((hstep i).up (by omega : n ≤ (n+1)*2+3)).change ξ).trans hr
  · intro p ξ i
    have hb := (Auxiliary.ball F h q p).trans hk
    exact ((Growth.fibre F q (hstep i) ht hH hd he p hb).change ξ).trans hr

end
end Quartic5.Low

end

section

/-!
Selection for a pair of bands at one threshold. The output is valid on
all subsets of the selected vertices. The common vertex set for several
thresholds can therefore be taken after these selections.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {P Q H : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] [∀ p, Nontrivial (G p)]
  [Fintype H] [DecidableEq H] {N : ℕ} [NeZero N]
  (q : ∀ p, Grid N →+ F p) (q' : ∀ p, Grid N →+ G p)
  {j n : ℕ} {L a S R K D : ℝ} {B C : Finset H}
  {E T : Small.Symbol (Grid N) H}

def discarded (d : ℝ) (E T : Small.Symbol (Grid N) H) :=
  released univ (fun v => -sieveLift F q v) d E (smix F q T)

structure Pair (L a S R : ℝ) (j : ℕ) (C : Finset H)
    (E T : Small.Symbol (Grid N) H) : Prop where
  first : Quartic5.Fock.Symbols F q a S (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j)
    (firstBand F q (delta L j) E T) (fibreMask F q j (delta L j) (firstBand F q (delta L j) E T))
  second : Quartic5.Fock.Symbols G q' a R (sieveSaving (sieveB G)) (sievePenalty (sieveB G) j)
    (secondBand F q C (delta L j) E T)
      (fibreMask G q' j (delta L j) (secondBand F q C (delta L j) E T))

variable (hf : Auxiliary F L a S j) (hg : Auxiliary G L a R j)
include hf

omit [NeZero N] in
theorem first_thin (he : ∀ ξ, UnitCap (E ξ)) (ht : ∀ ξ, E ξ ^ 2 ≤ T ξ) :
    Thin F q (firstBand F q (delta L j) E T) (sieveB F * (4*delta L j)) :=
  primary_thin F q hf.mass (Band.d_pos F hf.band) he (smix_order F q ht)

include hg

omit [∀ p, Nontrivial (F p)] [NeZero N] in
theorem second_thin (C : Finset H) (T : Small.Symbol (Grid N) H)
    (he : ∀ ξ, UnitCap (E ξ))
    (h : ∀ p ξ, line G q' p (E^2) ξ ≤ delta L j • (1 : Mat H)) :
    Thin G q' (secondBand F q C (delta L j) E T) (sieveB G * (4*delta L j)) := by
  have hd := Band.d_pos F hf.band
  intro ξ
  apply (secondary_thin G q' (fun v => -sieveLift F q v) C (delta L j) he hd.le h
    (S:=smix F q T) (L:=univ) ξ).trans
  exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hd])
    hg.mass.le) zero_le_one

theorem pair_symbols
    (he : ∀ ξ, UnitCap (E ξ)) (ht : ∀ ξ, E ξ ^ 2 ≤ T ξ)
    (h₁ : (𝔼 ξ, E ξ ^ 2) ≤ exp (-4000*j*S) • (1 : Mat H))
    (h₂ : (𝔼 ξ, gate (Grid N) C ξ * discarded F q (delta L j) E T ξ * gate (Grid N) C ξ) ≤
      exp (-4000*j*R) • (1 : Mat H))
    (hl : ∀ p ξ, line G q' p (E^2) ξ ≤ delta L j • (1 : Mat H))
    (hdim : (Fintype.card H:ℝ) ≤ exp (a/1000)) (hH : (Fintype.card H:ℝ) ≤ K)
    (hk : exp (5*j*S) ≤ K) (hk' : exp (5*j*R) ≤ K)
    (hstep : ∀ i, Growth (Quartic5.Fock.step N i) K D n (firstBand F q (delta L j) E T) ∧
      Growth (Quartic5.Fock.step N i) K D n (secondBand F q C (delta L j) E T))
    (hr : K^((n+1)*2+3)*D ≤ exp (a/1000)/N) :
    Pair F G q q' L a S R j C E T := by
  let p := fun v => -sieveLift F q v
  have hm₁ := primary_mean univ p (delta L j) he (smix F q T) h₁
  have hm₂ := secondary_mean C univ p (delta L j) he (smix F q T) h₂
  exact ⟨Auxiliary.symbols F hf q (primary_cap univ p _ he _) (first_thin F q hf he ht)
      hm₁ hdim hH hk (fun i => (hstep i).1) hr,
    Auxiliary.symbols G hg q' (secondary_cap C univ p _ he _) (second_thin F G q q' hf hg C T he hl)
      hm₂ hdim hH hk' (fun i => (hstep i).2) hr⟩

omit hg [∀ p, Nontrivial (F p)] in
theorem discarded_mean {r : ℕ} {b : ℝ}
    (he : ∀ ξ, UnitCap (E ξ)) (ht : ∀ ξ, E ξ ^ 2 ≤ T ξ)
    (hb : 0 ≤ b) (hs : (𝔼 ξ, smix F q T ξ ^ r) ≤ b • (1 : Mat H)) :
    diagMean (discarded F q (delta L j) E T) ≤
      releasedCost (Fintype.card (SieveLabel F)) r (delta L j) b := by
  have hp : ∀ ξ, 0 ≤ T ξ := fun ξ => (he ξ).sq_nn.trans (ht ξ)
  have hh := released_mean univ (fun v => -sieveLift F q v) (Band.d_pos F hf.band) hb he
    (smix_pos F q hp) hs
  rwa [card_univ] at hh

variable [AddCommGroup H] {τ : AddChar H ℂ → Freq N}
omit hf hg [∀ p, Nontrivial (F p)] in
theorem discarded_select {b : ℝ} (he : ∀ ξ, UnitCap (E ξ)) (ht : ∀ ξ, E ξ ^ 2 ≤ T ξ)
    (hE : Covariant τ E) (hT : Covariant τ T)
    (hh : diagMean (discarded F q (delta L j) E T) ≤ exp (-4000*j*R)*b)
    (B : Finset H) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ b*Fintype.card H ∧
      ∀ C' ⊆ C, (𝔼 ξ, gate (Grid N) C' ξ * discarded F q (delta L j) E T ξ * gate (Grid N) C' ξ) ≤
        exp (-4000*j*R) • (1 : Mat H) := by
  let A := discarded F q (delta L j) E T
  have hp : ∀ ξ, 0 ≤ T ξ := fun ξ => (he ξ).sq_nn.trans (ht ξ)
  have ha : Covariant τ A := released_covariant _ _ _ he (smix_pos F q hp) hE (hT.mix _ _ _)
  have hc : ∀ ξ, 0 ≤ A ξ := fun ξ => (released_cap _ _ _ he _ ξ).nn
  let D := deleted A (exp (-4000*j*R))
  refine ⟨B \ D,sdiff_subset,?_,?_⟩
  · have hu : B \ (B \ D) ⊆ D := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact of_not_not fun hx => h₂ (mem_sdiff.mpr ⟨h₁,hx⟩)
    exact (Nat.cast_le.mpr (card_le_card hu)).trans (deleted_bound A (exp_pos _) hh)
  · intro C' hC'
    exact ha.selected hc (exp_pos _).le fun x hx => (mem_sdiff.mp (hC' hx)).2


end
end Quartic5.Low

end

section

/-!
Admitting both masks at a fixed threshold. The short test is used on
individual lines and in the long mixed moment, the tall test is used
only for the principal Haar estimate.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {P Q H : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] [∀ p, Nontrivial (G p)]
  [Fintype H] [DecidableEq H] {N : ℕ} [NeZero N]
  (q : ∀ p, Grid N →+ F p) (q' : ∀ p, Grid N →+ G p)
  {j n : ℕ} {L a S R K D : ℝ} {B C : Finset H}
  {E T : Small.Symbol (Grid N) H}

variable [AddCommGroup H] {U : Type*} [Fintype U] [Nonempty U]
  (X : Steps (Grid N) H U) {α : ℝ} {M : Test}
  {τ : AddChar H ℂ → Freq N}

omit [Nonempty U] in
theorem detect_mean {d : ℝ} (hs : X.Symmetric) (hR : 0 < M.R)
    (hJ : 0 < M.J) (hv : 0 < M.v) (hd : MeanCap (X.test α M B) d) :
    (𝔼 ξ, X.detect α B M.R M.v ξ ^ 2) ≤ d • (1 : Mat H) :=
  square_order hd (fun _ => UnitCap.spect _ _) (X.detect_square hs B α hR hJ hv M.k)

theorem label_expansion (hf : Auxiliary F L a S j) (hk : exp (5*j*S) ≤ K) :
    (Fintype.card (SieveLabel F):ℝ) ≤ K :=
  (Auxiliary.labels F hf).trans ((exp_le_exp.mpr
    (by linarith only [Auxiliary.work F hf,Auxiliary.one F hf] : 3*S ≤ 5*j*S)).trans hk)

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem mask_expansion (hf : Auxiliary F L a S j) (hk : exp (5*j*S) ≤ K) :
    2/delta L j ≤ K :=
  (Auxiliary.delta_size F hf).trans ((exp_le_exp.mpr
    (by linarith only [Auxiliary.work F hf,Auxiliary.one F hf] : 2*(j:ℝ)*S ≤ 5*j*S)).trans hk)

structure Frame (X : Steps (Grid N) H U) (α K D a : ℝ) (M : Test) : Prop where
  symmetry : X.Symmetric
  nonneg : 0 ≤ α
  positive : 0 < M.J
  test : M.Limited K
  limited : ∀ i, X.Limited (Quartic5.Fock.step N i) K D α
  dimension : (Fintype.card H:ℝ) ≤ exp (a/1000)
  step : K^M.maskDegree * D ≤ exp (a/1000)/N

def Clear (q' : ∀ p, Grid N →+ G p) (X : Steps (Grid N) H U) (l : ℕ) :=
  ∀ p, ∀ n ≤ l, ∀ w : Fin n → U, X.freq (X.total w) ≠ 0 →
    q' p (X.freq (X.total w)) ≠ 0

theorem layer_select {b : ℝ} (hf : Auxiliary F L a S j) (hg : Auxiliary G L a R j)
    (hk : exp (5*j*S) ≤ K) (hk' : exp (5*j*R) ≤ K)
    (hX : Frame X α K D a M) (hτ : X.Compatible τ)
    (hc : Clear G q' X M.len)
    (h₀ : MeanCap (X.test α M B) (delta L j))
    (h₁ : (𝔼 ξ, X.detect α B M.R M.v ξ ^ 2) ≤ exp (-4000*j*S) • (1 : Mat H))
    (h₂ : diagMean (discarded F q (delta L j) (X.detect α B M.R M.v) (X.test α M B)) ≤
      exp (-4000*j*R)*b) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ b*Fintype.card H ∧
      ∀ C' ⊆ C, Pair F G q q' L a S R j C' (X.detect α B M.R M.v) (X.test α M B) := by
  let E := X.detect α B M.R M.v
  let T := X.test α M B
  have hd := Band.d_pos F hf.band
  have hR : 0 < M.R := by linarith [hX.test.radius]
  have he : ∀ ξ, UnitCap (E ξ) := fun _ => UnitCap.spect _ _
  have ht : ∀ ξ, E ξ ^ 2 ≤ T ξ :=
    X.detect_square hX.symmetry B α hR hX.positive hX.test.pos M.k
  have hl (p : Q) (ξ : Freq N) :
      line G q' p (E^2) ξ ≤ delta L j • (1 : Mat H) :=
    X.line_cap G q' hX.nonneg p (hc p) hX.symmetry hR hX.positive hX.test.pos h₀ ξ
  obtain ⟨C,hC,hc',hmean⟩ := discarded_select F q he ht
    (X.detect_covariant hτ hX.symmetry _ _ _ _) (X.positive_covariant hτ _ _ _ _ _ _) h₂ B
  refine ⟨C,hC,hc',?_⟩
  intro C' hC'
  exact pair_symbols F G q q' hf hg he ht h₁ (hmean C' hC') hl hX.dimension
    (hX.limited 0).dimension hk hk'
    (fun i => X.limited_bands F q (hX.limited i) hX.symmetry hX.test hX.positive hf.mass
      (label_expansion F hf hk) hd (mask_expansion F hf hk) B C') hX.step


end
end Quartic5.Low

end

section

/-!
Bounds for both terms of the symbol partition. The mixed moment uses
only the short test. Positivity gives the matrix inequalities for
the full characters and for every restricted set of safe vertices.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

section scalar
variable {j k n u : ℕ} {L B W S R : ℝ}

def grain (k : ℕ) := exp (-10000*k)

theorem grain_pos (k : ℕ) : 0 < grain k := exp_pos _

theorem grain_mask (hk : 1 ≤ (k:ℝ)) (hL : 0 < L) (ht : (j:ℝ)*log L ≤ 3*k) :
    grain k ≤ delta L j ∧ 2/delta L j ≤ exp (200*k) := by
  have he : delta L j = exp (-(40*(j:ℝ)*log L)) := by
    rw [delta,depth,exp_neg,mul_assoc,show (40:ℝ) = ((40:ℕ):ℝ) by simp,
      exp_nat_mul,exp_nat_mul,exp_log hL]
  rw [he,div_eq_mul_inv,exp_neg,inv_inv]
  constructor
  · rw [← exp_neg,grain,exp_le_exp]
    linarith
  · apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [exp_one_gt_d9])
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith

theorem mix_factor (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hW : W = 2*exp (-((j:ℝ)^22))) :
    (L^2*W + W*B)/B ≤ exp (2+2*log L-(j:ℝ)^22) := by
  have hp : 0 < L := by linarith
  have hp' : 0 < W := hW.symm ▸ (by positivity : 0 < 2*exp (-((j:ℝ)^22)))
  calc
    _ = L^2*W/B + W := by rw [add_div,mul_div_cancel_right₀ _ (by linarith : B ≠ 0)]
    _ ≤ L^2*W+L^2*W := add_le_add (div_le_self (by positivity) hB)
        (le_mul_of_one_le_left hp'.le (one_le_pow₀ hL))
    _ = 4 * exp (2*log L) * exp (-((j:ℝ)^22)) := by
      rw [hW,show (2:ℝ)*log L = ((2:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log hp]
      ring
    _ ≤ _ := by
      rw [sub_eq_add_neg,exp_add,exp_add]
      gcongr
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [exp_one_gt_d9]

theorem mix_term (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hW : W = 2*exp (-((j:ℝ)^22))) (hk : 1 ≤ (k:ℝ)) (hjk : k = j^21)
    (ht : (j:ℝ)*log L ≤ 3*k) (hj : 10020 + 115 * log j ≤ (j:ℝ))
    (hw : 0 ≤ W) {c : ℝ} (hc : c ≤ (j:ℝ)^(115*k)) :
    (L^2*W + W*B)/B * c ≤ grain k := by
  have hj' : 1 ≤ (j:ℝ) := by
    by_contra! h
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast h : j < 1))
    norm_num [this,hjk] at hk
  have hjp : 0 < (j:ℝ) := by linarith
  have hl : log L ≤ 3*k :=
    (le_mul_of_one_le_left (log_nonneg hL) hj').trans ht
  have hpow : (j:ℝ)^22 = (k:ℝ)*j := by rw [hjk,Nat.cast_pow,pow_succ]
  have h := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (k:ℝ))
  have hbn : 0 ≤ B := by linarith
  apply (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ (L^2*W+W*B)/B)).trans
  apply (mul_le_mul_of_nonneg_right (mix_factor hL hB hW) (by positivity :
    0 ≤ (j:ℝ)^(115*k))).trans
  have hev : (j:ℝ)^(115*k) = exp (((115*k:ℕ):ℝ)*log j) := by rw [exp_nat_mul,exp_log hjp]
  rw [hev,← exp_add,grain,exp_le_exp,hpow]
  push_cast
  linarith only [h,hk,hl]

theorem grain_pow (hk : 1 ≤ (k:ℝ)) {c : ℝ} (h : 0 ≤ c)
    (hc : c ≤ grain k) :
    (grain k + c)^n ≤ exp (-9000*k*n) := by
  have h₀ := (grain_pos k).le
  have ht : grain k+c ≤ exp (-9000*k) := by
    calc
      _ ≤ 2*grain k := by linarith
      _ ≤ exp 1 * grain k := by gcongr; linarith [exp_one_gt_d9]
      _ ≤ _ := by rw [grain,← exp_add,exp_le_exp]; linarith
  rw [mul_comm _ (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (add_nonneg h₀ h) ht _

theorem waste (hk : 1 ≤ (k:ℝ)) (hn : 1 ≤ (n:ℝ)) (hL : 0 < L)
    (ht : (j:ℝ)*log L ≤ 3*k) (hS : S ≤ (k:ℝ)*n)
    (hR : (j:ℝ)*R = (k:ℝ)*n) (hu : (u:ℝ) ≤ exp (3*S)) :
    releasedCost u n (delta L j) (exp (-9000*k*n)) ≤ exp (-4000*j*R)*exp (-(k:ℝ)) := by
  have hd := (grain_mask hk hL ht).2
  have hd' : 0 < delta L j := by unfold delta depth; positivity
  have hm : (k:ℝ) ≤ (k:ℝ)*n := le_mul_of_one_le_right (by positivity) hn
  apply le_trans (b:=exp (200*k)*(exp (3*S)*(exp (200*k)^n*exp (-9000*k*n))))
  · unfold releasedCost
    gcongr
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add,exp_le_exp]
  linarith only [hS,hR,hm,hk]


end scalar

variable {P Q H : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] [∀ p, Nontrivial (G p)]
  [Fintype H] [DecidableEq H] {N : ℕ} [NeZero N]
  (q : ∀ p, Grid N →+ F p) (q' : ∀ p, Grid N →+ G p)
  {j n : ℕ} {L a S R K D : ℝ} {B C : Finset H}
  {E T : Small.Symbol (Grid N) H}

variable [AddCommGroup H] {U : Type*} [Fintype U] [Nonempty U]
  (X : Steps (Grid N) H U) {α : ℝ} {M M' : Test}
  {τ : AddChar H ℂ → Freq N} {l s h : ℕ} {t : ℝ}

def Rare (q : ∀ p, Grid N →+ F p) (X : Steps (Grid N) H U) (l : ℕ) (L : ℝ) :=
  ∀ n ≤ l, ∀ w : Fin n → U, X.freq (X.total w) ≠ 0 →
    ((sieveBad F q (X.freq (X.total w))).card:ℝ) ≤ L^2

theorem mixed_nn (M : Test) (d n : ℕ) (α : ℝ) : 0 ≤ M.mixedCost d α n := by
  unfold Test.mixedCost cost
  exact sum_nonneg fun i _ =>
    mul_nonneg (weight_nn _ _ M.radius M.level i) (pow_nonneg (M.rate_nn _ _ _) _)

theorem smix_power (hf : Auxiliary F L a S j)
    (hX : Frame X α K D a M)
    (hw : X.NoWrap l) (hW : Word.Window t h X.val) (hg : Word.scaleGood t h)
    (hb : Word.Budget l h s (Fintype.card U)) (hT : M.len*n ≤ l)
    (hr : Rare F q X M.len L) (hb' : 1 ≤ sieveB F)
    (hu : ∀ p, sieveW F p ≤ 2*exp (-((j:ℝ)^22)))
    (hjk : M.k = j^21) (ht : (j:ℝ)*log L ≤ 3*M.k)
    (hj : 10020 + 115*log j ≤ (j:ℝ))
    (hc : M.mixedCost (Fintype.card U) α n ≤ (j:ℝ)^(115*M.k))
    (h₀ : MeanCap (X.test α M B) (grain M.k)) :
    (𝔼 ξ, smix F q (X.test α M B) ξ ^ n) ≤ exp (-9000*M.k*n) • (1 : Mat H) := by
  let W := 2*exp (-((j:ℝ)^22))
  have hR : 0 < M.R := by linarith [hX.test.radius]
  have hp : 0 ≤ W := by unfold W; positivity
  have hk : 1 ≤ (M.k:ℝ) := by exact_mod_cast M.pos
  have hm := hf.mass
  have hh := X.smix_cap F q hX.nonneg hw hW hg hb hT hX.symmetry hR hX.positive
    hX.test.pos (grain_pos M.k).le h₀ hm hp (sq_nonneg L) hu hr
  apply hh.trans
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  exact grain_pow hk (mul_nonneg (by positivity) (mixed_nn M _ _ _))
    (mix_term (Band.one F hf.band) hb' rfl hk hjk ht hj hp hc)

theorem get_pair (hf : Auxiliary F L a S j) (hg : Auxiliary G L a R j)
    (hk : exp (5*j*S) ≤ K) (hk' : exp (5*j*R) ≤ K)
    (hX : Frame X α K D a M) (hτ : X.Compatible τ)
    (hw : X.NoWrap l) (hW : Word.Window t h X.val) (hg' : Word.scaleGood t h)
    (hb : Word.Budget l h s (Fintype.card U)) (hT : M.len*n ≤ l)
    (hr : Rare F q X M.len L) (hc' : Clear G q' X M.len)
    (hb' : 1 ≤ sieveB F) (hu : ∀ p, sieveW F p ≤ 2*exp (-((j:ℝ)^22)))
    (hjk : M.k = j^21) (ht : (j:ℝ)*log L ≤ 3*M.k)
    (hj : 10020 + 115*log j ≤ (j:ℝ))
    (hn : 1 ≤ n) (hS : S ≤ (M.k:ℝ)*n) (hR : (j:ℝ)*R = (M.k:ℝ)*n)
    (hh : (j:ℝ)*S = (M'.k:ℝ))
    (hv : M'.v = M.v) (hr' : M'.R = M.R) (hJ : 0 < M'.J)
    (hc : M.mixedCost (Fintype.card U) α n ≤ (j:ℝ)^(115*M.k))
    (h₀ : MeanCap (X.test α M B) (grain M.k))
    (h₁ : MeanCap (X.test α M' B) (grain M'.k)) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ exp (-(M.k:ℝ))*Fintype.card H ∧
      ∀ C' ⊆ C, Pair F G q q' L a S R j C' (X.detect α B M.R M.v) (X.test α M B) := by
  have hk₀ : 1 ≤ (M.k:ℝ) := by exact_mod_cast M.pos
  have hL := Band.pos F hf.band
  have hr₀ : 0 < M.R := by linarith [hX.test.radius]
  refine layer_select F G q q' X hf hg hk hk' hX hτ hc'
    (h₀.mono (grain_mask hk₀ hL ht).1) ?_ ?_
  · rw [← hr',← hv]
    apply detect_mean X hX.symmetry (hr' ▸ hr₀) hJ (hv ▸ hX.test.pos)
    apply h₁.mono
    rw [grain,exp_le_exp]
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) M'.k]
  · have hz := smix_power F q X hf hX hw hW hg' hb hT hr hb' hu hjk ht hj hc h₀
    apply (discarded_mean F q hf (fun _ => UnitCap.spect _ _)
      (X.detect_square hX.symmetry B α hr₀ hX.positive hX.test.pos M.k)
      (exp_pos _).le hz).trans
    exact waste hk₀ (by exact_mod_cast hn) hL ht hS hR (Auxiliary.labels F hf)

end
end Quartic5.Low

end

section

/-! Numeric bounds for the positive test and the two moment estimates. -/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open CubicCount

variable {M : Test} {x τ a f : ℝ} {i d r n k : ℕ}

/-- Conditions common to the ordinary and the mixed moment. -/
structure Envelope (M : Test) (x : ℝ) : Prop where
  x0 : exp 20020 ≤ x
  exponent : M.J = 100*M.k
  level : 0 < M.v
  inverse : (M.v^2)⁻¹ ≤ x
  radius : x^120 ≤ M.R^2
  radiusUp : M.R^2 ≤ x^121

variable (h : Envelope M x)
include h

theorem Envelope.x1 : 1 ≤ x :=
  (one_le_exp (by norm_num : (0:ℝ) ≤ 20020)).trans h.x0

theorem Envelope.xpos : 0 < x := zero_lt_one.trans_le h.x1

theorem Envelope.rpos : 0 < M.R := by
  have ha := (one_le_pow₀ h.x1).trans h.radius
  rcases M.radius.eq_or_lt with hz|hs
  · rw [← hz] at ha
    norm_num at ha
  exact hs

theorem Envelope.k1 : (M.k:ℝ)+1 ≤ x^M.k := by
  rw [← exp_log h.xpos,← exp_nat_mul]
  apply (add_one_le_exp _).trans
  exact exp_le_exp.mpr (le_mul_of_one_le_right (by positivity)
    ((by norm_num : (1:ℝ) ≤ 20020).trans (le_log_iff_exp_le h.xpos |>.mpr h.x0)))

theorem Envelope.kk : (M.k:ℝ) ≤ x^M.k :=
  (le_add_of_nonneg_right zero_le_one).trans h.k1

theorem Envelope.lead :
    Small.lead M.k M.v ≤ ((M.k:ℝ)+1)*x^M.k := by
  rw [Small.lead,pow_mul,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.inverse _) (by positivity)

theorem Envelope.tail (hf : 0 ≤ f) (hu : f ≤ x^110) (hi : i ≤ M.k) :
    weight M.k M.J M.R M.v (i+1) * f^(i+M.J) ≤ ((M.k:ℝ)+1) / x^M.k := by
  have hx := h.xpos
  have hr := h.rpos
  have h₀ := h.x1
  have hq : f / M.R^2 ≤ (x^10)⁻¹ := by
    rw [div_le_iff₀ (by positivity : 0 < M.R^2),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x^10)).trans
      ((pow_add x 110 10).ge.trans h.radius)
  have h₁ : (M.R^2)^(M.k-i) ≤ (x^121)^M.k :=
    (pow_le_pow_left₀ (sq_nonneg M.R) h.radiusUp _).trans
      (pow_le_pow_right₀ (one_le_pow₀ h₀) (Nat.sub_le _ _))
  have h₂ : f^i ≤ (x^110)^M.k :=
    (pow_le_pow_left₀ hf hu _).trans (pow_le_pow_right₀ (one_le_pow₀ h₀) hi)
  calc
    _ = Small.lead M.k M.v * (M.R^2)^(M.k-i) * f^i * (f/M.R^2)^M.J := by
      rw [weight,tailWeight,pow_mul,pow_mul,pow_add,div_pow]
      ring
    _ ≤ (((M.k:ℝ)+1)*x^M.k) * (x^121)^M.k * (x^110)^M.k * ((x^10)⁻¹)^M.J := by
      have hv := h.level
      have hl := lead_nn M.k hv.le
      gcongr
      exact h.lead
    _ ≤ _ := by
      rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      simp only [mul_assoc,← pow_mul,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀
        (by rw [h.exponent]; omega)) (by positivity)

theorem Envelope.tails (hf : 0 ≤ f) (hu : f ≤ x^110) :
    (∑ i ∈ range M.k, weight M.k M.J M.R M.v (i+1) * f^(i+M.J)) ≤
      (M.k:ℝ) * ((M.k:ℝ)+1) / x^M.k := by
  apply (sum_le_sum (s:=range M.k) fun i hi => h.tail hf hu (mem_range.mp hi).le).trans
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_assoc]

theorem Envelope.mixed (hu : M.rate d a r ≤ x^110) :
    M.mixedCost d a r ≤ x^(115*M.k) := by
  have hf := M.rate_nn d a r
  have h₀ := h.x1
  have hx := h.xpos
  have hk := h.kk
  have hk₁ := h.k1
  have h₂ : 2 ≤ x^M.k := by linarith only [hk₁,show 1 ≤ (M.k:ℝ) by exact_mod_cast M.pos]
  have ht : (M.k:ℝ) * ((M.k:ℝ)+1) / x^M.k ≤ x^(112*M.k) := by
    apply (div_le_self (by positivity) (one_le_pow₀ h₀)).trans
    apply (mul_le_mul hk hk₁ (by positivity) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ h₀ (by omega)
  rw [Test.mixedCost,cost_split]
  apply (add_le_add (mul_le_mul h.lead (pow_le_pow_left₀ hf hu M.k) (by positivity)
    (by positivity)) ((h.tails hf hu).trans ht)).trans
  have ht' : (((M.k:ℝ)+1)*x^M.k) * (x^110)^M.k ≤ x^(112*M.k) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₁
      (by positivity : 0 ≤ x^M.k)) (by positivity : 0 ≤ (x^110)^M.k)).trans
    rw [← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ h₀ (by omega)
  apply (add_le_add ht' le_rfl).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ x^(112*M.k))).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h₀ (by omega)


theorem Envelope.main (hw : Alphabet.weightMax (2*M.k) τ ≤ ((2*M.k:ℕ):ℝ)+2)
    (hd : Alphabet.decay (2*M.k) d a τ / M.v^2 ≤ x⁻¹) :
    Small.lead M.k M.v * M.main d a τ ≤ (((2*M.k:ℕ):ℝ)+2)^4 / x^M.k := by
  have hx := h.xpos
  have hv := h.level
  have hnn : 0 ≤ Alphabet.decay (2*M.k) d a τ := by unfold Alphabet.decay; positivity
  have h₁ : 0 ≤ Alphabet.weightMax (2*M.k) τ :=
    zero_le_one.trans (le_max_left _ _)
  have hk : (M.k:ℝ)+1 ≤ ((2*M.k:ℕ):ℝ)+2 := by push_cast; linarith
  calc
    _ = ((M.k:ℝ)+1) * (((2*M.k:ℕ):ℝ)+2)^2 * Alphabet.weightMax (2*M.k) τ *
          (Alphabet.decay (2*M.k) d a τ / M.v^2)^M.k := by
      rw [Small.lead,pow_mul,Test.main,div_pow]
      ring
    _ ≤ (((2*M.k:ℕ):ℝ)+2) * (((2*M.k:ℕ):ℝ)+2)^2 * (((2*M.k:ℕ):ℝ)+2) *
          (x⁻¹)^M.k := by gcongr
    _ = _ := by rw [inv_pow,← div_eq_mul_inv]; ring

theorem Envelope.trace (hw : Alphabet.weightMax (2*M.k) τ ≤ ((2*M.k:ℕ):ℝ)+2)
    (hd : Alphabet.decay (2*M.k) d a τ / M.v^2 ≤ x⁻¹)
    (hu : M.rate d a 1 ≤ x^110) :
    M.traceCost d a τ ≤ grain M.k * grain M.k := by
  have hx := h.xpos
  have hk : 1 ≤ (M.k:ℝ) := by exact_mod_cast M.pos
  have hi : ((2*M.k:ℕ):ℝ)+2 ≤ exp (4*M.k) := by
    apply le_trans _ (add_one_le_exp _)
    push_cast
    linarith
  have hq : ((2*M.k:ℕ):ℝ)+2 ≤ exp (8*M.k) :=
    hi.trans (exp_le_exp.mpr (by linarith))
  have ht : (M.k:ℝ)*((M.k:ℝ)+1) ≤ exp (8*M.k)*exp (8*M.k) :=
    mul_le_mul (by apply le_trans _ hq; push_cast; linarith)
      (by apply le_trans _ hq; push_cast; linarith) (by positivity) (by positivity)
  rw [Test.traceCost]
  apply (add_le_add (h.main hw hd) (h.tails (M.rate_nn _ _ _) hu)).trans
  rw [← add_div,div_le_iff₀ (by positivity)]
  apply (add_le_add (pow_le_pow_left₀ (by positivity) hi 4) ht).trans
  rw [← exp_nat_mul,← exp_add]
  have he : exp (4*M.k)^4 = exp (8*M.k + 8*M.k) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [exp_nat_mul,he,← two_mul]
  have hb : 2 ≤ exp (4*M.k) := by
    apply le_trans _ (add_one_le_exp _); linarith
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,grain,← exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h.x0 M.k)
    (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith

end
end Quartic5.Low

end

section

/-! Explicit polynomial envelopes for the head and tail moments. -/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open CubicCount

variable {x α v τ c : ℝ} {d r k j m : ℕ} {M : Test}

/-- One common choice of scale for the six polynomials. -/
structure Uniform (x c v α τ : ℝ) (d : ℕ) : Prop where
  large : exp 20020 ≤ x
  radius : x^120 ≤ c^2
  radiusUp : c^2 ≤ x^121
  radiusPos : 0 < c
  level : 0 < v
  inverse : (v^2)⁻¹ ≤ x
  sparse : τ ≤ (x^19)⁻¹
  density : 64*α^2*d*203 ≤ x
  loss : (32*α*(1000*log x))^2*d*4 ≤ x*v^2

structure Instance (M : Test) (x c v : ℝ) (m : ℕ) : Prop where
  low : x^21 ≤ M.k
  high : (M.k:ℝ) ≤ x^86
  main : (M.k:ℝ) ≤ x^(36 + 2*m)
  order : M.J = 100*M.k
  radius : M.R = c
  level : M.v = v*x^m

variable (u : Uniform x c v α τ d)
include u

theorem Uniform.xlog : 20020 ≤ log x :=
  (le_log_iff_exp_le ((exp_pos _).trans_le u.large)).mpr u.large

theorem Uniform.x4 : 4 ≤ x := by linarith only [u.large,add_one_le_exp 20020]

theorem Uniform.x1 : 1 ≤ x := by linarith only [u.x4]

theorem Uniform.xpos : 0 < x := zero_lt_one.trans_le u.x1

theorem Uniform.atLevel (m : ℕ) : 0 < v*x^m :=
  mul_pos u.level (pow_pos u.xpos _)

theorem Uniform.env (i : Instance M x c v m) : Envelope M x := by
  have hx := u.xpos
  have hv := u.level
  refine ⟨u.large,i.order,i.level.symm ▸ u.atLevel m,?_,i.radius.symm ▸ u.radius,
    i.radius.symm ▸ u.radiusUp⟩
  rw [i.level,mul_pow,mul_inv_rev]
  apply le_trans _ u.inverse
  apply mul_le_of_le_one_left (by positivity)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ u.x1))

theorem Uniform.rate (i : Instance M x c v m) (hr : ((M.k*r:ℕ):ℝ) ≤ x^106) :
    M.rate d α r ≤ x^110 := by
  have hx := u.x1
  have hs : ((M.len*r:ℕ):ℝ)+1 ≤ 203*x^106 := by
    rw [Test.len,i.order]
    push_cast at *
    linarith only [hr,one_le_pow₀ (n:=106) hx]
  rw [Test.rate]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 64*α^2*d)).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right u.density (by positivity : 0 ≤ x^106)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hx (by decide)

theorem Uniform.edge (i : Instance M x c v m) :
    (WalkFamily.edgeFactor (2*M.k):ℝ) ≤ 1000*log x := by
  have hx := u.xpos
  have hq : (((2*M.k:ℕ):ℝ)+1) ≤ x^87 := by
    rw [pow_succ]
    push_cast
    have hh := one_le_pow₀ (n:=86) u.x1
    have h₄ := mul_le_mul_of_nonneg_left u.x4 (by positivity : 0 ≤ x^86)
    linarith only [i.high,h₄,hh]
  have hl := log_le_log (by positivity) hq
  rw [log_pow] at hl
  have hd : 0 ≤ log (((2*M.k:ℕ):ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (2*M.k)])
  have ht := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd)
  rw [WalkFamily.edgeFactor]
  push_cast at hl ht ⊢
  linarith only [ht,hl,u.xlog]

theorem Uniform.weightFine (i : Instance M x c v m) :
    Alphabet.weightMax (2*M.k) τ ≤ (((2*M.k:ℕ):ℝ)+2) / x^19 := by
  have hx := u.xpos
  rw [Alphabet.weightMax,div_eq_mul_inv]
  refine max_le ?_ (mul_le_mul_of_nonneg_left u.sparse (by positivity))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  apply (pow_le_pow_right₀ u.x1 (show 19 ≤ 21 by decide)).trans
  apply i.low.trans
  push_cast
  linarith

theorem Uniform.weight (i : Instance M x c v m) :
    Alphabet.weightMax (2*M.k) τ ≤ ((2*M.k:ℕ):ℝ)+2 :=
  (u.weightFine i).trans (div_le_self (by positivity) (one_le_pow₀ u.x1))

theorem Uniform.loss_bound (i : Instance M x c v m) :
    (32*α*WalkFamily.edgeFactor (2*M.k))^2*d*4 ≤ x*v^2 := by
  apply le_trans _ u.loss
  rw [mul_pow,mul_pow (32*α)]
  gcongr
  exact u.edge i

theorem Uniform.decay (i : Instance M x c v m) :
    Alphabet.decay (2*M.k) d α τ / M.v^2 ≤ x⁻¹ := by
  let n := ((2*M.k:ℕ):ℝ)+2
  let y := (32*α*WalkFamily.edgeFactor (2*M.k))^2*d
  let w := Alphabet.weightMax (2*M.k) τ
  have hw : 0 ≤ w := zero_le_one.trans (le_max_left _ _)
  have hy : 0 ≤ y := by unfold y; positivity
  have hv := u.level
  have hx := u.xpos
  have hn : 0 < n := by unfold n; positivity
  have hk : n ≤ 4*(M.k:ℝ) := by
    unfold n
    push_cast
    linarith only [show 1 ≤ (M.k:ℝ) by exact_mod_cast M.pos]
  have h₀ : y * n ≤ x*v^2 * x^(36+2*m) := by
    apply (mul_le_mul_of_nonneg_left hk hy).trans
    rw [← mul_assoc]
    exact mul_le_mul (u.loss_bound i) i.main (by positivity) (by positivity)
  change y * w^2 / n / M.v^2 ≤ _
  calc
    _ ≤ y * (n/x^19)^2 / n / M.v^2 := by gcongr; exact u.weightFine i
    _ = y * n / (x^19)^2 / M.v^2 := by field_simp
    _ ≤ x*v^2 * x^(36+2*m) / (x^19)^2 / M.v^2 := by gcongr
    _ = x⁻¹ := by
      rw [i.level,pow_add,pow_mul]
      field_simp
      ring

theorem Uniform.trace (i : Instance M x c v m) :
    M.traceCost d α τ ≤ grain M.k * grain M.k := by
  apply (u.env i).trace (u.weight i) (u.decay i)
  apply u.rate i
  rw [mul_one]
  exact i.high.trans (pow_le_pow_right₀ u.x1 (by decide))

theorem Uniform.mixed (i : Instance M x c v m) (hr : ((M.k*r:ℕ):ℝ) ≤ x^106) :
    M.mixedCost d α r ≤ x^(115*M.k) := (u.env i).mixed (u.rate i hr)


end
end Quartic5.Low

end

section

/-!
Three levels suffice between the fixed spectral tolerance and the
cut-off at the cube of the iterated logarithm.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

def gainPow : Fin 3 → ℕ := ![12,32,62]
def levelPow : Fin 3 → ℕ := ![0,10,30]
def testPow (i : Fin 3) (tall : Bool) : ℕ := if tall then 24+gainPow i else 21
def reps (j : ℕ) (i : Fin 3) := j^(23+gainPow i)
def mainSize (j : ℕ) (i : Fin 3) := (j:ℝ)^(23+gainPow i)
def auxSize (j : ℕ) (i : Fin 3) := (j:ℝ)^(43+gainPow i)
def threshold (j : ℕ) (v : ℝ) (i : Fin 3) := v*(j:ℝ)^levelPow i

structure Plan (j : ℕ) (c v : ℝ) : Prop where
  large : 202 ≤ j
  radius : 0 < c
  level : 0 < v

variable {j d k : ℕ} {c v α τ : ℝ} (p : Plan j c v)

theorem Uniform.plan (u : Uniform (j:ℝ) c v α τ d) : Plan j c v := by
  refine ⟨?_,u.radiusPos,u.level⟩
  exact_mod_cast (by linarith only [u.large,add_one_le_exp 20020] : (202:ℝ) ≤ j)

theorem gain_bounds (i : Fin 3) :
    12 ≤ gainPow i ∧ gainPow i ≤ 62 ∧ 24+gainPow i ≤ 36+2*levelPow i := by
  fin_cases i <;> decide

theorem test_bounds (i : Fin 3) (b : Bool) :
    21 ≤ testPow i b ∧ testPow i b ≤ 86 ∧ testPow i b ≤ 36+2*levelPow i := by
  obtain ⟨hl,hu,h⟩ := gain_bounds i
  rw [testPow]
  split <;> omega

include p
theorem Plan.one : 1 ≤ j := le_trans (by decide) p.large

theorem Plan.oneR : 1 ≤ (j:ℝ) := by exact_mod_cast p.one

theorem Plan.positive : 0 < (j:ℝ) := zero_lt_one.trans_le p.oneR

theorem Plan.level_pos (i : Fin 3) : 0 < threshold j v i :=
  mul_pos p.level (pow_pos p.positive _)

def Plan.poly (i : Fin 3) (b : Bool) : Test :=
  ⟨j^testPow i b,100*j^testPow i b,c,threshold j v i,
    pow_pos p.one _,p.radius.le,(p.level_pos i).le⟩

theorem Plan.spec (i : Fin 3) (b : Bool) :
    Instance (p.poly i b) j c v (levelPow i) := by
  obtain ⟨hl,hu,hv⟩ := test_bounds i b
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩ <;>
    simp only [Plan.poly,Nat.cast_pow] <;> exact pow_le_pow_right₀ p.oneR (by assumption)

theorem Plan.klo (i : Fin 3) (b : Bool) : j^21 ≤ (p.poly i b).k :=
  Nat.pow_le_pow_right p.one (test_bounds i b).1

theorem Plan.khi (i : Fin 3) (b : Bool) : (p.poly i b).k ≤ j^86 :=
  Nat.pow_le_pow_right p.one (test_bounds i b).2.1

theorem Plan.tall (i : Fin 3) : (j:ℝ) * mainSize j i = ((p.poly i true).k:ℝ) := by
  simp only [mainSize,Plan.poly,testPow,ite_true,Nat.cast_pow]
  rw [← pow_succ',show 23 + gainPow i + 1 = 24 + gainPow i by omega]

theorem Plan.short (i : Fin 3) : (p.poly i false).k = j^21 := rfl

theorem Plan.pos_reps (i : Fin 3) : 1 ≤ reps j i :=
  one_le_pow₀ p.one

omit p in
theorem reps_cast (i : Fin 3) : (reps j i:ℝ) = mainSize j i :=
  Nat.cast_pow _ _

theorem Plan.repeat_le (i : Fin 3) :
    mainSize j i ≤ (j:ℝ)^21*reps j i := by
  rw [reps_cast]
  exact le_mul_of_one_le_left (by unfold mainSize; positivity) (one_le_pow₀ p.oneR)

omit p in
theorem repeat_eq (i : Fin 3) : (j:ℝ)*auxSize j i = (j:ℝ)^21*reps j i := by
  rw [reps_cast,auxSize,mainSize,← pow_succ',← pow_add,show 43+gainPow i+1 = 21+(23+gainPow i)
    by omega]

theorem Plan.repeat_hi (i : Fin 3) : j^21*reps j i ≤ j^106 := by
  rw [reps,← pow_add]
  exact Nat.pow_le_pow_right p.one (by have := gain_bounds i; omega)

theorem Plan.len (i : Fin 3) (b : Bool) : (p.poly i b).len = 202*(p.poly i b).k := by
  rw [Test.len,(p.spec i b).order]
  omega

theorem Plan.tiny {n : ℕ} (hn : n ≤ j^106) : 202*n ≤ j^110 := by
  apply (Nat.mul_le_mul p.large hn).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right p.one (by decide)

theorem Plan.len_bound (i : Fin 3) (b : Bool) : (p.poly i b).len ≤ j^110 :=
  (p.len i b).le.trans (p.tiny ((p.khi i b).trans (Nat.pow_le_pow_right p.one (by decide))))

theorem Plan.long_bound (i : Fin 3) : (p.poly i false).len*reps j i ≤ j^110 := by
  rw [p.len,mul_assoc,p.short]
  exact p.tiny (p.repeat_hi i)

theorem Plan.grain_bound (i : Fin 3) (b : Bool) :
    grain (p.poly i b).k ≤ exp (-((j:ℝ)^21)) := by
  apply exp_le_exp.mpr
  linarith only [(p.spec i b).low,Nat.cast_nonneg (α:=ℝ) (p.poly i b).k]

theorem Plan.trace (u : Uniform (j:ℝ) c v α τ d) (i : Fin 3) (b : Bool) :
    (p.poly i b).traceCost d α τ ≤ grain (p.poly i b).k * grain (p.poly i b).k :=
  u.trace (p.spec i b)

theorem Plan.mixed (u : Uniform (j:ℝ) c v α τ d) (i : Fin 3) :
    (p.poly i false).mixedCost d α (reps j i) ≤ (j:ℝ)^(115*(p.poly i false).k) :=
  u.mixed (p.spec i false) (by rw [p.short]; exact_mod_cast p.repeat_hi i)


end
end Quartic5.Low

end

section

/-!
Six base tests use the same initial compression. The last three
selections preserve validity on every smaller set.
-/

namespace Quartic5.Low
open Finset Real Seven Quartic5.Small Quartic5.Creation Quartic5.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open CubicCount

variable {H U : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype U] [Nonempty U]
  {N : ℕ} [NeZero N] (X : Steps (Grid N) H U) {α c v : ℝ} {j h s m : ℕ} {t : ℝ}
  {z u : Quad} (p : Plan j c v)

def loss (j : ℕ) := exp (-((j:ℝ)^21))

def Six (α : ℝ) (B : Finset H) :=
  ∀ i b, MeanCap (X.test α (p.poly i b) B) (grain (p.poly i b).k)

theorem six_select {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] {ρ : ∀ i, Word.Residue (K i)}
    (X : Steps (Grid N) (∀ i, K i) U)
    (ha : 0 ≤ α) (hw : X.NoWrap (j^110)) (htag : ∀ x, X.tag (X.val x) = Word.tags ρ z X.val x)
    (hs : Word.Suitable X.val ρ z t h s (j^110) m u) (hb : 0 < reciprocalSum K)
    (hu : Uniform (j:ℝ) c v α (exp (-(reciprocalSum K))) (Fintype.card U)) :
    ∃ B ⊆ safe K, ((safe K \ B).card:ℝ) ≤ 6*loss j*Fintype.card (∀ i, K i) ∧ Six X p α B := by
  let M := fun i : Fin 3 × Bool => p.poly i.1 i.2
  let d := fun i => grain (M i).k
  obtain ⟨B,hB,hcard,h⟩ := X.select_tests univ M d d ha hw htag hs hb
    (fun i _ => p.len_bound i.1 i.2) (fun i _ => grain_pos _)
    (fun i _ => p.trace hu i.1 i.2)
  refine ⟨B,hB,hcard.trans ?_,fun i b => h (i,b) (mem_univ _)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (s:=univ) (fun i _ =>
    (show d i ≤ loss j from p.grain_bound i.1 i.2))).trans
  simp [sum_const,nsmul_eq_mul]

omit [AddCommGroup H] in
theorem three_select (A B : Finset H) (D : Fin 3 → Finset H → Prop)
    (hb : B ⊆ A) (h0 : ((A \ B).card:ℝ) ≤ 6*loss j*Fintype.card H)
    (h : ∀ i, ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ loss j*Fintype.card H ∧ ∀ C' ⊆ C, D i C') :
    ∃ C ⊆ B, ((A \ C).card:ℝ) ≤ 9*loss j*Fintype.card H ∧ ∀ i, D i C := by
  choose W hW hc hp using h
  let E := univ.biUnion (fun i => B \ W i)
  let C := B \ E
  have hcb : C ⊆ B := sdiff_subset
  have hsmall (i : Fin 3) : C ⊆ W i := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact of_not_not fun h' => h₂ (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨h₁,h'⟩⟩)
  refine ⟨C,hcb,?_,fun i => hp i _ (hsmall i)⟩
  have hE : (E.card:ℝ) ≤ 3 * (loss j*Fintype.card H) := by
    calc
      _ ≤ ∑ i, ((B \ W i).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ : Fin 3, (loss j*Fintype.card H) := sum_le_sum (fun i _ => hc i)
      _ = _ := by simp [nsmul_eq_mul]
  have hsd : B \ C ⊆ E := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact of_not_not fun h' => h₂ (mem_sdiff.mpr ⟨h₁,h'⟩)
  have h₁ := card_le_card hsd
  have h₂ := card_le_card hcb
  have h₃ := card_le_card hb
  have he : ((A \ C).card:ℝ) ≤ ((A \ B).card:ℝ) + E.card := by
    exact_mod_cast (show (A \ C).card ≤ (A \ B).card + E.card by
      rw [card_sdiff_of_subset (hcb.trans hb),card_sdiff_of_subset hb]
      rw [card_sdiff_of_subset hcb] at h₁
      omega)
  linarith only [he,h0,hE]


section

variable {P Q : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] [∀ p, Nontrivial (G p)]
  (q : ∀ p, Grid N →+ F p) (q' : ∀ p, Grid N →+ G p)
  {L a K D η : ℝ} {B : Finset H} {τ : AddChar H ℂ → Freq N}

theorem layer (i : Fin 3)
    (hf : Auxiliary F L a (mainSize j i) j) (hg : Auxiliary G L a (auxSize j i) j)
    (hk : exp (5*(j:ℝ)*mainSize j i) ≤ K) (hk' : exp (5*(j:ℝ)*auxSize j i) ≤ K)
    (hX : Frame X α K D a (p.poly i false)) (hτ : X.Compatible τ)
    (hw : X.NoWrap (j^110)) (hW : Word.Window t h X.val) (hg' : Word.scaleGood t h)
    (hb : Word.Budget (j^110) h s (Fintype.card U))
    (hr : Rare F q X (202*j^21) L) (hc : Clear G q' X (202*j^21))
    (hb' : 1 ≤ sieveB F) (hu : ∀ p, sieveW F p ≤ 2*exp (-((j:ℝ)^22)))
    (ht : log L ≤ 3*(j:ℝ)^20) (hj : 10020 + 115*log j ≤ (j:ℝ))
    (hU : Uniform (j:ℝ) c v α η (Fintype.card U))
    (h₀ : Six X p α B) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ loss j*Fintype.card H ∧
      ∀ C' ⊆ C, Pair F G q q' L a (mainSize j i) (auxSize j i) j C'
        (X.detect α B c (threshold j v i)) (X.test α (p.poly i false) B) := by
  have htv : (j:ℝ)*log L ≤ 3*((p.poly i false).k:ℝ) := by
    rw [p.short,Nat.cast_pow,pow_succ' (j:ℝ) 20,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hlo : (p.poly i false).len = 202*j^21 := by rw [p.len,p.short]
  have hJ : 0 < (p.poly i true).J := by
    rw [(p.spec i true).order]
    exact Nat.mul_pos (by decide) (p.poly i true).pos
  have hres := get_pair F G q q' X hf hg hk hk' hX hτ hw hW hg' hb (p.long_bound i)
    (hlo.symm ▸ hr) (hlo.symm ▸ hc) hb' hu (p.short i) htv hj (p.pos_reps i)
    (by rw [p.short,Nat.cast_pow]; exact p.repeat_le i)
    (by rw [p.short,Nat.cast_pow]; exact repeat_eq i)
    (p.tall i) rfl rfl hJ (p.mixed hU i) (h₀ i false) (h₀ i true)
  rw [p.short,Nat.cast_pow] at hres
  exact hres

end

end
end Quartic5.Low

end
