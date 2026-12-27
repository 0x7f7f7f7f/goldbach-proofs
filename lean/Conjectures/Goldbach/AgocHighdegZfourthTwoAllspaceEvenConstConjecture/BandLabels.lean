import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.WordRelations
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Correlation

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from WindowStatistics in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Sparsity on every residue line implies the full family of sector estimates
for the charged scalar form. Only the first contraction needs the restriction.
-/

open Finset Function Seven
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Qrt2.Mid

section General
variable {α β Γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [AddCommGroup Γ]
    {a : β → ℂ} {δ : ℝ}

lemma kernel_sum {f : β → ℂ} (h : (∑ v, if f v ≠ 0 then ‖a v‖^2 else 0) ≤ δ) :
    ‖∑ v, conj (a v)*f v‖^2 ≤ δ * ∑ v, ‖f v‖^2 := by
  let b := fun v => if f v ≠ 0 then ‖a v‖ else 0
  have he : (∑ v, b v ^ 2) ≤ δ := by simpa [b,ite_pow] using h
  have hx : ‖∑ v, conj (a v)*f v‖ ≤ ∑ v, b v * ‖f v‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => ?_)
    by_cases hv : f v = 0 <;> simp [b,hv]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ b (fun v => ‖f v‖)).trans
      (mul_le_mul_of_nonneg_right he (by positivity)))

lemma kernel_swap (ha : ∑ v, ‖a v‖^2 = 1) (i : α) (f : MaskSpace α β) :
    (∑ w, ‖a (w i)‖^2 * ∑ v, ‖f (update w i v)‖^2) = ‖f‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ w, (∑ v, ‖a v‖^2) * ‖f w‖^2 := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (maskSwap i) _ _ (fun _ => rfl)
    _ = _ := by simp only [ha,one_mul]

lemma sparse_kernel (ha : ∑ v, ‖a v‖^2 = 1) (χ : β → AddChar Γ ℂ)
    (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ)
    (hm : ∀ ξ, (∑ v, if Ω (ξ+χ v) then ‖a v‖^2 else 0) ≤ δ)
    (i : α) (f : MaskSpace α β)
    (hf : ∀ w, f w ≠ 0 → Ω (maskFrequency χ κ w)) :
    ‖maskKernel i a a f‖^2 ≤ δ*‖f‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← kernel_swap ha i f,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mask_kernel_apply,norm_mul,mul_pow,mul_left_comm δ]
  refine mul_le_mul_of_nonneg_left (kernel_sum ?_) (sq_nonneg _)
  refine le_trans ?_ (hm (maskFrequency χ κ w - χ (w i)))
  refine sum_le_sum fun v _ => ?_
  by_cases hv : f (update w i v) = 0
  · simp only [hv,ne_eq,not_true_eq_false,ite_false]
    split <;> positivity
  have he : maskFrequency χ κ (update w i v) = maskFrequency χ κ w - χ (w i) + χ v := by
    apply add_right_cancel (b:=χ (w i))
    rw [mask_frequency_update]
    abel
  have hh := hf _ hv
  rw [he] at hh
  simp [hv,hh]

variable {n : ℕ}

lemma sector_any (ha : ∑ v, ‖a v‖^2 = 1) (j : ℕ) (f : Sector β n) :
    sectorEnergy a j f ≤ (n:ℝ)^j * ‖f‖^2 := by
  have he : ∑ v, conj (a v) * a v = 1 := by
    simp_rw [mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum,ha,Complex.ofReal_one]
  induction j generalizing f with
  | zero => simp [sectorEnergy,jointEnergy]
  | succ j ih =>
    have hi (i : Fin n) (_ : i ∈ univ) :
        sectorEnergy a j (maskKernel i a a f) ≤ (n:ℝ)^j * ‖f‖^2 :=
      (ih _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((mask_kernel_plane i he).contract f) 2)
        (by positivity))
    simpa only [sectorEnergy,jointEnergy,Nat.cast_zero,zero_mul,zero_add,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ',mul_assoc] using sum_le_sum hi

lemma sector_sparse (ha : ∑ v, ‖a v‖^2 = 1) (χ : β → AddChar Γ ℂ)
    (Ω : AddChar Γ ℂ → Prop) (κ : AddChar Γ ℂ)
    (hm : ∀ ξ, (∑ v, if Ω (ξ+χ v) then ‖a v‖^2 else 0) ≤ δ)
    (f : Sector β n) (hf : ∀ w, f w ≠ 0 → Ω (maskFrequency χ κ w))
    (j : ℕ) (hj : 0 < j) :
    sectorEnergy a j f ≤ (n:ℝ)^j * (δ*‖f‖^2) := by
  obtain _|j := j
  · omega
  have hi (i : Fin n) (_ : i ∈ univ) :
      sectorEnergy a j (maskKernel i a a f) ≤ (n:ℝ)^j * (δ*‖f‖^2) :=
    (sector_any ha _ _).trans
      (mul_le_mul_of_nonneg_left (sparse_kernel ha χ Ω κ hm i f hf) (by positivity))
  simpa only [sectorEnergy,jointEnergy,Nat.cast_zero,zero_mul,zero_add,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ',mul_assoc] using sum_le_sum hi

end General


section Lines

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*)
    [∀ p, AddCommGroup (F p)] (π : ∀ p, Γ →+ F p)
    [Fintype P] [∀ p, Fintype (F p)]

def LineSparse (Ω : AddChar Γ ℂ → Prop) (δ : ℝ) : Prop :=
  ∀ p ξ, chance (fun χ : AddChar (F p) ℂ => Ω (ξ + χ.compAddMonoidHom (π p))) ≤ δ

variable {F π} {Ω : AddChar Γ ℂ → Prop} {δ ε : ℝ}

lemma nonzero_mass {G : Type*} [AddCommGroup G] [Fintype G]
    (V : AddChar G ℂ → Prop) {w : ℝ} (hw : 0 ≤ w) (hv : chance V ≤ δ) :
    (∑ χ : {χ : AddChar G ℂ // χ ≠ 0}, if V χ.val then w else 0) ≤
      δ * Fintype.card G * w := by
  rw [← sum_subtype (p:=fun χ : AddChar G ℂ => χ ≠ 0) (F:=inferInstance)
    (univ.erase 0) (by simp) (fun χ => if V χ then w else 0)]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun χ _ _ => by split <;> linarith)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,chance_set]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) hw

variable [∀ p, Nontrivial (F p)]

lemma LineSparse.label (h : LineSparse F π Ω δ) (hδ : 0 ≤ δ)
    (hB : 0 < sieveB F) (ξ : AddChar Γ ℂ) :
    (∑ v, if Ω (ξ+sieveLift F π v) then ‖sieveAmplitude F v‖^2 else 0) ≤ 2*δ := by
  have hp (p : P) : (Fintype.card (F p):ℝ) ≤ 2*(Fintype.card (F p)-1:ℝ) := by
    have ht : 2 ≤ (Fintype.card (F p):ℝ) := by
      exact_mod_cast (Fintype.one_lt_card (α:=F p))
    linarith
  simp_rw [sieve_amplitude_sq F hB]
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ p, (2*δ) * sieveW F p / sieveB F := by
      refine sum_le_sum fun p _ => ?_
      refine (nonzero_mass (w:=sieveW F p ^ 2 / sieveB F) _ (by positivity) (h p ξ)).trans ?_
      have h₁ := mul_le_mul_of_nonneg_left (hp p) hδ
      refine (mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ sieveW F p ^ 2 / sieveB F by positivity)).trans_eq ?_
      conv_rhs => rw [← sieve_weight_id F p]
      ring
    _ = _ := by rw [← sum_div,← mul_sum,← sieveB,mul_div_cancel_right₀ _ hB.ne']

theorem LineSparse.sector (h : LineSparse F π Ω δ) (hδ : 0 ≤ δ)
    (hB : 0 < sieveB F) {H k : ℕ}
    (hs : ∀ j : ℕ, 0 < j → j ≤ k → (sieveB F*H)^j*(2*δ) ≤ ε^2) (κ : AddChar Γ ℂ) :
    SectorEstimate F π Ω κ H k ε := by
  intro n hn f hf j hj hj'
  have hh := sector_sparse (sieve_amplitude_norm F hB) (sieveLift F π) Ω κ
    (h.label hδ hB) f hf j hj
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ sieveB F ^ j)).trans ?_
  rw [← mul_assoc,← mul_pow,← mul_assoc]
  have he : (sieveB F*n)^j*(2*δ) ≤ (sieveB F*H)^j*(2*δ) := by gcongr
  exact mul_le_mul_of_nonneg_right (he.trans (hs j hj hj')) (sq_nonneg _)

end Lines
end Qrt2.Mid

end
end

section

/-!
The residue families on a finite set of prime ideals. They provide exact
joint surjectivity for the CRT map, with a uniform bound on the divisors
of each nonzero vector in the sampling box.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge Orders

abbrev family (J : Finset Label) (p : J) := LocalField p.val
abbrev residues (N : ℕ) [NeZero N] (J : Finset Label) (p : J) : Grid N →+ family J p :=
  gridMap N p.val

variable {J : Finset Label} {T N : ℕ} [NeZero N]

lemma family_nontrivial (hp : ∀ P ∈ J, Prime P) (p : J) : Nontrivial (family J p) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [field_card (hp _ p.property)]
  exact two_le_absNorm_of_prime (hp _ p.property)

lemma family_charge (hp : ∀ P ∈ J, Prime P) (p : J) :
    Seven.charge (family J) p = log (p.val.absNorm:ℝ) := by
  rw [Seven.charge,field_card (hp _ p.property)]

lemma family_weight (hp : ∀ P ∈ J, Prime P) (p : J) :
    Seven.sieveW (family J) p = 1 / ((p.val.absNorm:ℝ)-1) := by
  rw [Seven.sieveW,field_card (hp _ p.property),one_div]

lemma family_mass (hp : ∀ P ∈ J, Prime P) :
    Seven.sieveB (family J) = ∑ P ∈ J, 1 / ((P.absNorm:ℝ)-1) := by
  simp only [Seven.sieveB,family_weight hp]
  rw [univ_eq_attach J,sum_attach J (fun P => 1 / ((P.absNorm:ℝ)-1))]

lemma family_price (hp : ∀ P ∈ J, Prime P) :
    (∑ p, Seven.sieveW (family J) p * Seven.charge (family J) p) =
      ∑ P ∈ J, log (P.absNorm:ℝ) / ((P.absNorm:ℝ)-1) := by
  simp only [family_weight hp,family_charge hp,one_div,← div_eq_inv_mul]
  rw [univ_eq_attach J,sum_attach J (fun P => log (P.absNorm:ℝ) / ((P.absNorm:ℝ)-1))]

lemma family_divisors (hn : T.factorial ∣ N) (hp : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T)
    {x : Triple} (hx : x ≠ 0) :
    (Seven.sieveBad (family J) (residues N J) (reduce N x)).card ≤
      (primeDivisors (ofTriple x)).card := by
  have hne : ofTriple x ≠ 0 := fun he => hx (ofTriple_inj (by rw [he,map_zero]))
  refine card_le_card_of_injOn Subtype.val (fun p h => ?_) Subtype.val_injective.injOn
  obtain ⟨hP,hT⟩ := hp _ p.property
  have he : gridMap N p.val (reduce N x) = 0 := (mem_filter.mp h).2
  rw [gridMap_small hn hP hT,localMap_zero hP] at he
  exact (mem_primeDivisors hne).mpr ⟨Ideal.isPrime_of_prime hP,he⟩

theorem residues_late : ∀ᶠ T : ℕ in atTop, ∀ {N : ℕ} [NeZero N], T.factorial ∣ N →
    ∀ {J : Finset Label}, (∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) →
      Fock.Residues (family J) (residues N J) T (3*log T) := by
  filter_upwards [divisors_late] with T hT N inst hn J hp
  exact ⟨grid_surjective hn hp, fun x hx h => (Nat.cast_le.mpr
    (family_divisors hn hp hx)).trans (hT x hx h)⟩

end Qrt2.Mid

end
end

section

/-!
Ramps above finite unions of translates. Taking a maximum preserves the
Lipschitz constant regardless of the number of translates.
-/

open Finset Filter Seven
open Real (log exp exp_pos exp_add exp_neg exp_le_exp)
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {T N : ℕ} [NeZero N] {L v S D : ℝ} {z γ : Triple} {U : Finset Triple}
    {W : Finset (Freq N)}

def peak (L v : ℝ) (z : Triple) (U : Finset Triple) (W : Finset (Freq N)) :=
  peakSignal W (fun ξ => (4*L/v)*|symbol z U ξ|)

def ramp (L v : ℝ) (z : Triple) (U : Finset Triple) (W : Finset (Freq N)) (ξ : Freq N) :=
  maskRamp (peak L v z U W ξ)

def stepSize (z : Triple) (U : Finset Triple) (ψ : Freq N) :=
  𝔼 u ∈ U, ‖ψ (reduce N (prod u z)) - 1‖

omit [NeZero N] in
lemma step_nonneg (z : Triple) (U : Finset Triple) (ψ : Freq N) :
    0 ≤ stepSize z U ψ := expect_nonneg (fun _ _ => norm_nonneg _)

lemma symbol_step (z : Triple) (U : Finset Triple) (ξ ψ : Freq N) :
    |symbol z U ξ - symbol z U (ξ+ψ)| ≤ stepSize z U ψ := by
  rw [symbol,symbol,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun u _ => ?_)
  rw [abs_sub_comm,← Complex.sub_re,AddChar.add_apply]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [← mul_sub_one,norm_mul,AddChar.norm_apply,one_mul]

lemma peak_step_size (hL : 0 < L) (hv : 0 < v)
    (z : Triple) (U : Finset Triple) (W : Finset (Freq N)) (ξ ψ : Freq N) :
    |peak L v z U W ξ - peak L v z U W (ξ+ψ)| ≤ 4*L/v * stepSize z U ψ := by
  refine peak_step W _ ψ (mul_nonneg (by positivity) (step_nonneg _ _ _)) (fun χ => ?_) ξ
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 4*L/v)]
  exact mul_le_mul_of_nonneg_left
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (symbol_step _ _ _ _)) (by positivity)

lemma ramp_lipschitz (hL : 0 < L) (hv : 1 ≤ v)
    (z : Triple) (U : Finset Triple) (W : Finset (Freq N)) (ξ ψ : Freq N) :
    |ramp L v z U W (ξ+ψ) ^ 2 - ramp L v z U W ξ ^ 2| ≤
      8*L * (𝔼 u ∈ U, ‖ψ (reduce N (prod u z)) - 1‖) := by
  rw [abs_sub_comm]
  refine (ramp_sq_lip _ _).trans
    ((mul_le_mul_of_nonneg_left (peak_step_size hL (by linarith : 0 < v) z U W ξ ψ)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (div_le_self (by positivity) hv)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)) (step_nonneg _ _ _)

omit [NeZero N] in
lemma peak_found (hL : 0 < L) (hv : 0 < v) {a : ℝ} (ha : 0 < a)
    {ξ : Freq N} (h : a ≤ peak L v z U W ξ) :
    ∃ χ ∈ W, a*v/(4*L) ≤ |symbol z U (ξ-χ)| := by
  obtain ⟨χ,hχ,he⟩ := upper_some (show 0 < peak L v z U W ξ from ha.trans_le h)
  refine ⟨χ,hχ,?_⟩
  unfold peak peakSignal at h
  rw [he] at h
  change a ≤ 4*L/v*|symbol z U (ξ-χ)| at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hv] at h
  rw [div_le_iff₀ (by positivity),mul_comm |symbol z U (ξ-χ)|]
  exact h

omit [NeZero N] in
lemma ramp_covers (hL : 0 < L) (hv : 0 < v)
    {ξ χ : Freq N} (hχ : χ ∈ W) (h : v/L/2 ≤ |symbol z U (ξ-χ)|) :
    ramp L v z U W ξ = 1 := by
  refine ramp_eq_one (le_trans ?_ (upper_ge (fun y => 4*L/v*|symbol z U (ξ-y)|) hχ))
  exact (le_of_eq (by field_simp;ring : (2:ℝ) = 4*L/v*(v/L/2))).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

lemma ramp_shift (hL : 0 < L) (hv : 0 < v) (hγ : (normForm γ).natAbs = 1)
    (ξ : Freq N) :
    (if ∃ χ ∈ W, v/L/2 ≤ |symbol z (Piece.shift γ U) (ξ-χ)| then (1:ℝ) else 0) ≤
      ramp L v z U (W.image (pull (GridResidue.unitAction N hγ)))
        (pull (GridResidue.unitAction N hγ) ξ) ^ 2 := by
  split
  · rename_i h
    obtain ⟨χ,hχ,hh⟩ := h
    rw [← pull_sub hγ U] at hh
    rw [ramp_covers hL hv (mem_image_of_mem _ hχ) hh,one_pow]
  exact sq_nonneg _

set_option maxHeartbeats 600000 in
lemma peak_line (h : Probe T L z U) (hL : 0 < L) (hl : 1 ≤ log L)
    (hv : 1 ≤ v) (hv' : (log L)^3 ≤ v) (hn : T.factorial ∣ N)
    (hW : (W.card:ℝ) ≤ exp (widthBound L v))
    {P : Label} (hp : Prime P) (ht : P.absNorm ≤ T) (he : P ∉ excluded L z U)
    (ξ : Freq N) :
    chance (fun χ : AddChar (LocalField P) ℂ =>
      1 ≤ peak L v z U W (ξ + χ.compAddMonoidHom (gridMap N P))) ≤ lineCost L v := by
  refine (chance_cover (V:=exp (-(order L:ℝ) * log v)) _ W (fun d (χ : AddChar (LocalField P) ℂ) =>
    v/(4*L) ≤ |symbol z U (ξ-d + χ.compAddMonoidHom (gridMap N P))|) ?_
    (fun d _ => h.cuts (N:=N) (P:=P) hn hp ht he v hv' (ξ-d))).trans (line_cover hl hv hW)
  intro χ hh
  obtain ⟨d,hd,hh'⟩ := peak_found hL (by linarith : 0 < v) zero_lt_one hh
  exact ⟨d,hd,by simpa only [one_mul,add_sub_right_comm] using hh'⟩

lemma peak_chance (hL : 0 < L) (hv : 0 < v)
    {E : ℝ} (h : chance (fun ξ : Freq N => v/(16*L) ≤ |symbol z U ξ|) ≤ E) :
    chance (fun ξ => 1/4 ≤ peak L v z U W ξ) ≤ W.card * E := by
  refine chance_cover _ W (fun d ξ => v/(16*L) ≤ |symbol z U (ξ-d)|) ?_
    (fun d _ => (chance_shift (fun ξ : Freq N => v/(16*L) ≤ |symbol z U ξ|) d).trans_le h)
  intro ξ hx
  obtain ⟨d,hd,hh⟩ := peak_found hL hv (by norm_num : (0:ℝ)<1/4) hx
  exact ⟨d,hd,by rw [show v/(16*L) = (1:ℝ)/4*v/(4*L) by ring];exact hh⟩

def allowance (L : ℝ) := (3*L)/1000

lemma lip_price {θ : ℝ} (hθ : θ ≤ 1/10000000) :
    ∀ᶠ T : ℕ in atTop, 2 * (4 * log T * (2 * Real.pi * (T:ℝ)^θ)) ≤
      exp (allowance (log T)/2000) := by
  let d := (3:ℝ)/1000/2000 - θ
  have hd : 0 < d := by unfold d;linarith
  have he := (((isLittleO_log_rpow_atTop hd).const_mul_left (16*Real.pi)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_gt_atTop 0,he] with T hT hh
  change ‖16*Real.pi*log T‖ ≤ 1*‖(T:ℝ)^d‖ at hh
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),one_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hh)
    (show 0 ≤ (T:ℝ)^θ by positivity)
  rw [← Real.rpow_add (by positivity : 0 < (T:ℝ))] at h₁
  conv_rhs at h₁ => rw [Real.rpow_def_of_pos (by positivity)]
  rw [show log T * (d+θ) = allowance (log T)/2000 by unfold d allowance;ring] at h₁
  linarith only [h₁]

lemma peak_lattice {θ : ℝ} (hL : 0 < L) (hv : 1 ≤ v) (hu : U.Nonempty)
    (hs : ∀ u ∈ U, ‖prod u z‖ ≤ (T:ℝ)^θ)
    (hcost : 2 * (4 * L * (2 * Real.pi * (T:ℝ)^θ)) ≤ exp (allowance L/2000))
    (W : Finset (Freq N)) (i : Fin 4) (ξ : Freq N) :
    |peak L v z U W ξ - peak L v z U W (ξ + Fock.step N i)| ≤
      exp (allowance L/2000)/N/2 := by
  have he : stepSize z U (Fock.step N i) ≤ 2*Real.pi*(T:ℝ)^θ/N := by
    apply expect_le hu
    intro u h
    exact (Fock.step_small i _).trans (by gcongr; exact hs u h)
  refine (peak_step_size hL (by linarith : 0 < v) z U W ξ _).trans ?_
  refine (mul_le_mul (div_le_self (by positivity) hv) he
    (step_nonneg _ _ _) (by positivity)).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,mul_comm _ (2:ℝ)]
  exact div_le_div_of_nonneg_right hcost (by positivity)

section Masks

variable {P : Type} (F : P → Type) [∀ p, AddCommGroup (F p)]
    (q : ∀ p, Grid N →+ F p) [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]

omit [∀ p, Nontrivial (F p)] in
lemma charged_lattice {A : ℝ} (Q : ℝ) (f : Freq N → ℝ)
    (h : ∀ i ξ, |f ξ - f (ξ + Fock.step N i)| ≤ exp (A/2000)/N/2) (p : P)
    (ξ : Freq N) (i : Fin 4) :
    |chargedMask F q Q f p (ξ+Fock.step N i) - chargedMask F q Q f p ξ| ≤
      exp (A/2000)/N := by
  rw [abs_sub_comm]
  apply (ramp_lip _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (peak_step _ f _ (by positivity) (h i) ξ)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma charged_expect {A : ℝ} (hS : ∀ p, charge F p ≤ S) {f : Freq N → ℝ}
    {u : ℝ} (hu : 0 ≤ u) (hf : chance (fun ξ => 1/4 ≤ f ξ) ≤ u)
    (he : exp (2*(A+S) + sieveB F) * u ≤ exp (-50*S))
    (p : P) :
    (𝔼 ξ, chargedMask F q A f p ξ ^ 4) ≤ exp (-50*S) := by
  obtain ⟨Z,hZ,hc⟩ := charged_rare F q A S f hf hu he
  have hh : (𝔼 ξ, chargedMask F q A f p ξ ^ 4) ≤ chance (fun ξ => ξ ∈ Z) := by
    refine expect_le_expect fun ξ _ => ?_
    split
    · have ht : |chargedMask F q A f p ξ| ≤ 1 := ramp_bound _
      exact (le_abs_self _).trans ((abs_pow _ _).le.trans (pow_le_one₀ (abs_nonneg _) ht))
    rename_i hn
    have ht : chargedMask F q A f p ξ = 0 := by
      by_contra hz
      have hi := charged_agree F q A hS f p ξ hz
      rw [hZ ξ hn] at hi
      exact zero_ne_one hi
    rw [ht,zero_pow (by decide)]
  refine hh.trans (le_of_mul_le_mul_right ?_
    (show 0 < (Fintype.card (Grid N):ℝ) by positivity))
  rw [← chance_set]
  refine le_trans ?_ hc
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  simpa only [mem_filter,mem_univ,true_and] using hx

end Masks
end Qrt2.Mid

end
end

section

/-!
Price of the high prime band after removing all divisors of nonzero short sums.
-/

open Finset Real Filter
open Seven (oneDegreeBand mem_oneDegreeBand sieveW sieveB charge sieveSaving)
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid
open Qrt2.Field Supply Edge

variable {T N : ℕ} {L v S D E : ℝ} {z : Triple} {U : Finset Triple}
    {J : Finset Label}

def select (L S : ℝ) (z : Triple) (U : Finset Triple) : Finset Label :=
  oneDegreeBand K (start L) S \ excluded L z U

lemma select_bounds {P : Label} (h : P ∈ select L S z U) :
    Prime P ∧ P ∉ excluded L z U ∧ exp (start L) < P.absNorm ∧
      (P.absNorm:ℝ) ≤ exp S := by
  obtain ⟨hP,he⟩ := mem_sdiff.mp h
  exact ⟨Sieve.band_prime hP,he,((mem_oneDegreeBand K).mp hP).2⟩

lemma select_prime (P : Label) (h : P ∈ select L S z U) : Prime P :=
  (select_bounds h).1

lemma select_grid (hS : S ≤ L) (hL : L = log T) (ht : 0 < (T:ℝ))
    (P : Label) (h : P ∈ select L S z U) : Prime P ∧ P.absNorm ≤ T := by
  obtain ⟨hp,_,_,hu⟩ := select_bounds h
  exact ⟨hp,Nat.cast_le.mp (hu.trans ((exp_le_exp.mpr (hS.trans_eq hL)).trans_eq (exp_log ht)))⟩

lemma select_charge (p : select L S z U) :
    start L ≤ charge (family (select L S z U)) p ∧ charge (family (select L S z U)) p ≤ S := by
  obtain ⟨hp,_,hl,hu⟩ := select_bounds p.property
  rw [family_charge select_prime]
  exact ⟨(le_log_iff_exp_le (Sieve.norm_pos hp)).mpr hl.le,
    (log_le_iff_le_exp (Sieve.norm_pos hp)).mpr hu⟩

lemma selected_cost (h : Probe T L z U) (hr : 0 ≤ start L) (S : ℝ) :
    (∑ P ∈ oneDegreeBand K (start L) S \ select L S z U,
      1 / ((P.absNorm:ℝ)-1)) ≤ 2 := by
  let X := oneDegreeBand K (start L) S \ select L S z U
  have hx : X ⊆ excluded L z U := by
    intro P hP
    by_contra hn
    exact (mem_sdiff.mp hP).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hP).1,hn⟩)
  have hc : (X.card:ℝ) ≤ exp (start L) :=
    (Nat.cast_le.mpr (card_le_card hx)).trans (h.few.trans (exp_le_exp.mpr (by linarith)))
  have hp : ∀ P ∈ X, Prime P := fun P hP => Sieve.band_prime (mem_sdiff.mp hP).1
  change (∑ P ∈ X, 1 / ((P.absNorm:ℝ)-1)) ≤ 2
  refine (Sieve.cost_sum_le hp).trans (le_trans ?_ (le_of_eq (mul_one (2:ℝ))))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ _ ∈ X, 1/exp (start L) := sum_le_sum fun P hP =>
      one_div_le_one_div_of_le (exp_pos _)
        (((mem_oneDegreeBand K).mp (mem_sdiff.mp hP).1).2.1.le)
    _ ≤ 1 := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one (exp_pos _)];exact hc

structure Tariff (L S D E : ℝ) (J : Finset Label) : Prop where
  mass : |sieveB (family J) - log (S / start L)| ≤ E
  total : 4 * (∑ p, sieveW (family J) p * charge (family J) p) ≤ D*S

theorem tariff_late : ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ᶠ L : ℝ in atTop,
    ∀ S ≥ start L, ∀ {T : ℕ} {z : Triple} {U : Finset Triple}, Probe T L z U →
      Tariff L S D E (select L S z U) := by
  obtain ⟨C,hC,h⟩ := Sieve.mertens_selCost
  obtain ⟨D,hD,hw⟩ := Sieve.prime_log_weight_le
  obtain ⟨R,hR⟩ := eventually_atTop.mp hw
  have ht : Tendsto start atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 10000000)
  refine ⟨4*D,C+2,by positivity,by positivity,?_⟩
  filter_upwards [ht.eventually h,ht.eventually (eventually_ge_atTop R),
    ht.eventually (eventually_ge_atTop 0)] with L hm hr hl S hs T z U hp
  constructor
  · rw [family_mass select_prime]
    have hc := selected_cost hp hl S
    have hx : select L S z U ⊆ oneDegreeBand K (start L) S := sdiff_subset
    have hd := sum_le_sum_of_subset_of_nonneg hx
      (f:=fun P => 1/((P.absNorm:ℝ)-1))
      (fun P hP _ => one_div_nonneg.mpr (sub_nonneg.mpr (Sieve.norm_one (Sieve.band_prime hP)).le))
    rw [sum_sdiff_eq_sub hx] at hc
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hm S hs)
    rw [abs_le]
    exact ⟨by linarith only [h₁,hc],by linarith only [h₂,hd]⟩
  · rw [family_price select_prime,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hR S (hr.trans hs) _ fun _ hP => ⟨(select_bounds hP).1,(select_bounds hP).2.2.2⟩)
      (by norm_num)

lemma Tariff.saving (h : Tariff L S D E J) (hr : 0 < start L) (hs : 0 < S) :
    (sieveSaving (sieveB (family J)))⁻¹ ≤ 64 * exp E * start L / S := by
  have hh := (abs_le.mp h.mass).1
  rw [sieveSaving,inv_div]
  calc
    _ = 64 * exp (-sieveB (family J)) := by rw [exp_neg,div_eq_mul_inv]
    _ ≤ 64 * exp (E - log (S/start L)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hh])) (by norm_num)
    _ = _ := by rw [exp_sub,exp_log (by positivity),div_div_eq_mul_div]; ring

end Qrt2.Mid

end
end

section

/-!
Uniform inequalities for the charged scalar test. The length of the
creation polynomial depends on the height v tested on the line.
-/

open Finset Real Filter
open Seven (sieveB sieveW charge sieveSaving sievePenalty)
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Mid

def particles (L : ℝ) := ⌈3*L⌉₊
def degree (v : ℝ) := ⌈20*log v⌉₊
def smallError (L v : ℝ) := exp (-100*log L*log v)
def tiny (L : ℝ) := exp (-10 * log L)

structure Regime (L v S : ℝ) : Prop where
  time : 100 ≤ log L
  spare : 1000000000*log L ≤ L
  floor : (log L)^3 ≤ v
  ceiling : v ≤ L
  early : start L ≤ S
  late : S ≤ allowance L/1000

structure Rates (L v S B : ℝ) : Prop extends Regime L v S where
  saving : 6 ≤ B
  cost : B ≤ 2*log v

variable {L v S B : ℝ}

namespace Regime
variable (h : Regime L v S)
include h

lemma log_one : 1 ≤ log L := by linarith only [h.time]
lemma large : 1000000 ≤ L := by linarith only [h.time,h.spare]
lemma positive : 0 < L := by linarith only [h.large]
lemma first : 3 ≤ v := by
  linarith only [h.time,h.floor,le_self_pow₀ h.log_one (by decide : 3 ≠ 0)]
lemma vpos : 0 < v := by linarith only [h.first]
lemma vlog : 1 ≤ log v := (le_log_iff_exp_le h.vpos).mpr (exp_one_lt_three.le.trans h.first)
lemma vlog_le : log v ≤ log L := log_le_log h.vpos h.ceiling
lemma allowance_pos : 0 < allowance L := by unfold allowance; linarith only [h.large]
lemma start_big : 1000 * log (3*L) ≤ start L := by
  rw [log_mul (by norm_num) h.positive.ne',start]
  nlinarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),h.time]

lemma start_lower : 1000 * log L ≤ start L := by
  unfold start
  nlinarith only [h.time]
lemma start_pos : 0 < start L := by linarith only [h.time,h.start_lower]
lemma spos : 0 < S := h.start_pos.trans_le h.early
lemma sle : S ≤ L := by
  have h₁ := h.late
  unfold allowance at h₁
  linarith only [h₁,h.large]
lemma band : widthBound L v ≤ S := by
  unfold widthBound
  apply le_trans _ h.early
  unfold start
  nlinarith only [mul_le_mul_of_nonneg_left h.vlog_le (zero_le_one.trans h.log_one),
    sq_nonneg (log L)]
lemma particle_bound : (particles L:ℝ) ≤ 4*L := by
  unfold particles
  linarith only [Nat.ceil_lt_add_one (by linarith only [h.large] : 0 ≤ 3*L),h.large]
lemma particle_allowance : allowance L ≤ (particles L:ℝ) :=
  le_trans (by unfold allowance;linarith only [h.large] : allowance L ≤ 3*L) (Nat.le_ceil _)

omit h in
lemma degree_low (v : ℝ) : 20*log v ≤ degree v := Nat.le_ceil _
lemma degree_pos : 0 < degree v := (Nat.cast_pos (α:=ℝ)).mp (by
  linarith only [Regime.degree_low v,h.vlog])
lemma degree_bound : (degree v:ℝ) ≤ 21*log v := by
  unfold degree
  linarith only [Nat.ceil_lt_add_one (by linarith only [h.vlog] : 0 ≤ 20*log v),h.vlog]
lemma degree_small : (degree v:ℝ)+1 ≤ L := by
  linarith only [h.degree_bound,h.vlog_le,h.time,h.spare]
lemma small : smallError L v ≤ 1 := by
  rw [smallError,exp_le_one_iff]
  nlinarith only [h.time,h.vlog]
lemma scaled_line : 4 * log L ≤ S := by linarith only [h.early,h.start_lower,h.time]

end Regime

namespace Rates
variable (h : Rates L v S B)
include h

lemma pos : 0 < B := by linarith only [h.saving]
lemma cap : B+1 ≤ L := by linarith only [h.cost,h.vlog_le,h.time,h.spare]
lemma capS : B ≤ S := by linarith only [h.cost,h.vlog_le,h.scaled_line,h.time]
lemma rank : 4*B ≤ (degree v:ℝ)+1 := by
  linarith only [h.cost,Regime.degree_low v,h.vlog]

lemma gain : 1 ≤ sieveSaving B := by
  rw [sieveSaving,one_le_div (by norm_num)]
  have he : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  calc
    (64:ℝ) = 2^6 := by norm_num
    _ ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he _
    _ ≤ exp B := by rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat,mul_one]; exact h.saving

lemma gain_limit : sieveSaving B ≤ exp (allowance L/1000) :=
  (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 64)).trans
    (exp_le_exp.mpr (h.capS.trans h.late))

lemma penalty_limit : sievePenalty B (degree v) ≤ (3*L)^32 := by
  have he : exp (2*B) ≤ L^4 := by
    nth_rw 1 [← exp_log h.positive]
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    linarith only [h.cost,h.vlog_le]
  have hL : 1 ≤ L := by linarith only [h.large]
  have hb := h.pos
  unfold sievePenalty
  calc
    _ ≤ L*L^2*L^4*L := by
      gcongr
      · linarith only [h.large]
      · exact h.degree_small
      · linarith only [h.cap]
    _ = L^8 := by ring
    _ ≤ L^32 := pow_le_pow_right₀ hL (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

lemma err_small :
    (degree v+1:ℝ)^2 * (B+1)^(degree v) * smallError L v ≤ 1 := by
  have hb := h.pos
  have hl := h.positive
  have he : (degree v+1:ℝ)^2 * (B+1)^(degree v) ≤ L^2 * L^(degree v) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) h.degree_small _)
      (pow_le_pow_left₀ (by positivity) h.cap _) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_log hl]
  simp only [log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
  have h₁ := mul_le_mul_of_nonneg_right h.degree_bound (zero_le_one.trans h.log_one)
  have h₂ := mul_le_mul_of_nonneg_left h.vlog (zero_le_one.trans h.log_one)
  nlinarith only [h₁,h₂,h.time]

lemma err_rare :
    6 * (degree v+1:ℝ) * (((particles L:ℝ)+degree v) * tiny L) * exp B ≤ 1 := by
  have hl := h.positive
  have ht : exp B ≤ L^2 := by
    rw [← exp_log hl,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    exact h.cost.trans (by linarith only [h.vlog_le])
  have he : (particles L:ℝ)+degree v ≤ 5*L := by
    linarith only [h.particle_bound,h.degree_small]
  have hw : 0 < tiny L := exp_pos _
  calc
    _ ≤ 6*L*(5*L*tiny L)*L^2 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.degree_small (by norm_num))
        (mul_le_mul_of_nonneg_right he hw.le) (by positivity) (by positivity))
        ht (by positivity) (by positivity)
    _ = 30*L^4 * exp (-10*log L) := by rw [tiny];ring
    _ ≤ L*L^4 * exp (-10*log L) := by gcongr; linarith only [h.large]
    _ ≤ 1 := by
      rw [← exp_log hl]
      simp only [log_exp,← exp_nat_mul,← exp_add,exp_le_one_iff,Nat.cast_ofNat]
      linarith only [h.time]

lemma reduction (i : ℕ) (hi : i ≤ degree v) :
    (B*particles L)^i * (2*lineCost L v) ≤ smallError L v ^ 2 := by
  have hl := h.positive
  have hb := h.pos
  have h₀ : B * particles L ≤ exp (3*log L) := by
    rw [show 3*log L = (↑(3:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log hl]
    calc
      _ ≤ L*(4*L) := mul_le_mul (by linarith only [h.cap]) h.particle_bound
        (by positivity) hl.le
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right (by linarith only [h.large] : 4 ≤ L) (sq_nonneg L)
        linarith only [h₁]
  have h₁ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  unfold lineCost smallError
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₀ i)
    (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  have h₂ := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hi).trans h.degree_bound)
    (zero_le_one.trans h.log_one)
  have h₃ := mul_le_mul_of_nonneg_left h.vlog (zero_le_one.trans h.log_one)
  linarith only [h₂,h₃,h.time]

lemma screen {D : ℝ} {m : ℝ} (hm : m ≤ exp (widthBound L v)) :
    exp (2*(D*S+S) + B) * (m * exp (-(2*D+60)*S)) ≤ exp (-50*S) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.spos,h.band,h.capS]

end Rates

variable {P : Type} {F : P → Type} [∀ p, AddCommGroup (F p)]
    [Fintype P] [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]

omit [Fintype P] in
lemma small_weight (h : Regime L v S) (p : P) (hl : start L ≤ charge F p) :
    sieveW F p ≤ tiny L := by
  have hp : 2 ≤ (Fintype.card (F p):ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F p)
  have h₁ : 2 ≤ exp (start L - 10*log L) := by
    exact (by linarith only [h.start_lower,h.time] : (2:ℝ) ≤ start L - 10*log L + 1).trans
      (add_one_le_exp _)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h₁
  have h₂ := (exp_le_exp.mpr hl).trans_eq (Seven.charge_eq F p)
  rw [sieveW,tiny,neg_mul,exp_neg]
  exact inv_anti₀ (exp_pos _) (by linarith only [h₁,h₂,hp])

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
lemma charged_scale (h : Rates L v S (sieveB F))
    (hc : ∀ p, start L ≤ charge F p ∧ charge F p ≤ S) :
    Fock.Scale F (3*L) (allowance L) S (sieveSaving (sieveB F))
      (sievePenalty (sieveB F) (degree v)) := by
  have hp := h.pos
  refine ⟨by linarith only [h.large],le_rfl,?_,h.start_big.trans h.early,h.late,
    fun p => ⟨h.start_big.trans (hc p).1,(hc p).2⟩,?_,h.gain,h.gain_limit,?_,h.penalty_limit⟩
  · unfold allowance
    linarith only [h.large]
  · linarith only [h.capS,h.late,h.spos]
  unfold sievePenalty
  positivity

end Qrt2.Mid

end
end
