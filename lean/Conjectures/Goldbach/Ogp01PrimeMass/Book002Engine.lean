import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp01PrimeMass.Book001Engine
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01PrimeMassProof

-- Engine.Reduction
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical
open Real (log)
namespace HolShift
def HasCM (a : ℕ → ℂ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
def meanAbs (a : ℕ → ℂ) : ℝ := if HasCM a then 2/Real.pi else 8/(3*Real.pi)
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {α : ℝ}
end HolShift
end
end

-- Engine.Abel
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (exp log)
namespace HolShift.Prime
variable {Q H n : ℕ} {F : ℕ → ℝ} {G : ℕ → ℂ} {α δ : ℝ}
def mark (p : ℕ) : ℝ := if p.Prime then log p else 0
def total (F : ℕ → ℝ) (H : ℕ) : ℝ := ∑ p ∈ range (H+1), mark p * F p
def theta (H : ℕ) := total plain H
lemma mark_nn (p : ℕ) : 0 ≤ mark p := by
  unfold mark
  split
  next hp => exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  exact le_rfl
lemma real_pl (p : ℕ) : (mark p : ℂ) = pl p := by
  by_cases hp : p.Prime <;> simp only [mark,Pairs.pl,hp,ite_true,ite_false,Complex.ofReal_zero]
lemma total_eq (F : ℕ → ℝ) (H : ℕ) :
    total F H = ∑ p ∈ primes H, log p * F p := by
  have he : (range (H+1)).filter Nat.Prime = primes H := by
    ext p
    rw [mem_filter,mem_range,mem_primes (Nat.cast_nonneg H),Nat.cast_le]
    exact ⟨fun h => ⟨h.2,Nat.lt_succ_iff.mp h.1⟩, fun h => ⟨Nat.lt_succ_iff.mpr h.2,h.1⟩⟩
  rw [← he,sum_filter,total]
  exact sum_congr rfl fun p _ => by simp [mark,ite_mul]
lemma theta_eq (H : ℕ) : (theta H : ℂ) = ∑ p ∈ range (H+1), pl p := by
  simp only [theta,total,plain,mul_one,Complex.ofReal_sum,real_pl]
lemma powlog (D : ℝ) : ∀ᶠ X : ℝ in atTop, log X ^ D ≤ X := by
  have ht := (isLittleO_log_rpow_atTop (r:=1) one_pos).bound
    (by positivity : 0 < 1/(|D|+1))
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually ht,Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with X hx h hh
  have hl := zero_lt_one.trans hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.rpow_one,abs_of_pos hl] at h
  rw [Real.rpow_def_of_pos hl]
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hx)
  have h' := (le_div_iff₀ (by positivity : 0 < |D|+1)).mp
    ((show log (log X) ≤ |log (log X)| from le_abs_self _).trans
      (h.trans_eq (by ring : 1 / (|D| + 1) * log X = log X / (|D|+1))))
  exact (mul_le_mul_of_nonneg_left ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
    (Real.log_pos hh).le).trans h'
lemma pnt (hd : 0 < δ) : ∀ᶠ H : ℕ in atTop, |theta H-H| ≤ δ*H := by
  filter_upwards [save_eventually (D:=1) le_rfl,
    tendsto_natCast_atTop_atTop.eventually (powlog (Pairs.price 1)),
    logs.eventually_ge_atTop (1/δ)] with H hs hx hl
  have ht := hs.plain H le_rfl hx
  rw [← theta_eq,← Complex.ofReal_natCast H,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Real.rpow_one] at ht
  have hl' := (by positivity : 0 < 1/δ).trans_le hl
  rw [div_le_iff₀ hd] at hl
  exact ht.trans ((div_le_iff₀ hl').mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) H)]))
def price (n : ℕ) := (log n * n)⁻¹
lemma price_pos (hn : 2 ≤ n) : 0 < price n := by
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  unfold price
  positivity
lemma price_desc (hn : 2 ≤ n) : price (n+1) ≤ price n := by
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  have hx : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold price
  rw [← one_div,← one_div]
  refine one_div_le_one_div_of_le (mul_pos hl hx) ?_
  gcongr <;> omega
lemma mass_eq (F : ℕ → ℝ) (H : ℕ) :
    unionMass F (primes H) = ∑ n ∈ range (H+1), price n * (mark n * F n) := by
  rw [show (∑ n ∈ range (H+1), price n * (mark n * F n)) =
    total (fun p => price p * F p) H from sum_congr rfl (fun p _ => mul_left_comm _ _ _),
    total_eq,unionMass]
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_primes (Nat.cast_nonneg _)).mp hp
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast h.1.pos
  have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast h.1.one_lt)
  unfold price
  field_simp
lemma abel (h : ∀ᶠ H : ℕ in atTop, total F H ≤ 0) :
    ∃ C : ℝ, ∀ᶠ H : ℕ in atTop, unionMass F (primes H) ≤ C := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 2))
  let b (n : ℕ) := unionMass F (primes n) - price n * total F n
  have hs (n : ℕ) (hn : M ≤ n) : b (n+1) ≤ b n := by
    have ht := mul_le_mul_of_nonpos_right (price_desc (hm n hn).2) (hm n hn).1
    unfold b
    rw [mass_eq,mass_eq,total,total,sum_range_succ _ (n+1),sum_range_succ (fun i => mark i * F i) (n+1)]
    unfold total at ht
    linarith only [ht]
  refine ⟨b M,?_⟩
  filter_upwards [eventually_ge_atTop M] with H hH
  have h₁ : b H ≤ b M := by
    induction H, hH using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hs n hn).trans ih
  have hi := mul_nonpos_of_nonneg_of_nonpos (price_pos (hm H hH).2).le (hm H hH).1
  unfold b at h₁ ⊢
  linarith only [h₁,hi]
end HolShift.Prime
end
end

-- Angles.Basic
section
noncomputable section
open Finset Filter MeasureTheory
open scoped Real Classical
open Real (exp log)
namespace GLPrime
variable {p N k M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {X : ℝ} {J : Set ℝ}
def Angles (k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) (ζ : ℂ → ℂ) (θ : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ p ∣ N → ζ (χ p)^2 = χ p ∧ 0 ≤ θ p ∧ θ p ≤ π ∧
      (2 : ℂ) * Real.cos (θ p) * ζ (χ p) = OGP.normalized k a p
def good (N : ℕ) (X : ℝ) := (Icc 2 ⌊X⌋₊).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)
lemma mem_good (hx : 0 ≤ X) :
    p ∈ good N X ↔ p.Prime ∧ ¬p ∣ N ∧ (p:ℝ) ≤ X := by
  rw [good,mem_filter,mem_Icc,Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2.2⟩,h.1,h.2.1⟩⟩
lemma good_sub (N : ℕ) (X : ℝ) : good N X ⊆ OGP.Model.primes X :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
lemma Angles.range (h : Angles k χ a ζ θ) (hp : p ∈ good N X) : θ p ∈ Set.Icc 0 π := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
  exact ⟨(h p h₁ h₂).2.1,(h p h₁ h₂).2.2.1⟩
lemma Angles.value (h : Angles k χ a ζ θ) (hp : p.Prime) (hd : ¬p ∣ N) :
    HolShift.absolute k a p = |2 * Real.cos (θ p)| := by
  obtain ⟨h₀,_,_,h₁⟩ := h p hp hd
  have hu := (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hd)
  have hz : ‖χ p‖ = 1 := χ.unit_norm_eq_one hu.unit
  have hv : ‖ζ (χ p)‖ ^ 2 = 1 := by rw [← norm_pow,h₀,hz]
  have he : ‖ζ (χ p)‖ = 1 := by nlinarith [norm_nonneg (ζ (χ p))]
  rw [HolShift.absolute,← h₁,norm_mul,he,mul_one,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs]
def U (m : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ range (m+1), Complex.exp (Complex.I * t * ((m:ℝ)-2*i))
@[simp] theorem U_zero (t : ℝ) : U 0 t = 1 := by simp [U]
lemma U_norm (m : ℕ) (t : ℝ) : ‖U m t‖ ≤ (m:ℝ)+1 := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans_eq ?_)
  · intro i _
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  simp
lemma U_real (m : ℕ) (t : ℝ) : (U m t).re = Vaaler.U m t := by
  have hr : range (m+1) = Icc 0 m := by ext; simp
  rw [U,Vaaler.U,hr,Complex.re_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [Complex.exp_re,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
    Complex.natCast_re,Complex.natCast_im,Complex.re_ofNat,Complex.im_ofNat]
  simp
  rw [show t * (m-2*(i:ℝ)) = -((2*(i:ℝ)-m)*t) by ring,Real.cos_neg]
def dens (x : ℝ) := (2/π)*(Real.sin x)^2
def ST (J : Set ℝ) := ∫ x in J, dens x
lemma dens_nn (x : ℝ) : 0 ≤ dens x := by unfold dens; positivity
lemma dens_cont : Continuous dens := by unfold dens;fun_prop
lemma st_Icc {a b : ℝ} (hab : a ≤ b) : ST (Set.Icc a b) = Vaaler.mu a b := by
  rw [ST,← setIntegral_congr_set Ioc_ae_eq_Icc,Vaaler.mu,intervalIntegral.integral_of_le hab]
  unfold dens
  rw [integral_const_mul]
lemma st_singleton (x : ℝ) : ST {x} = 0 := by simp [ST]
lemma st_all : ST (Set.Icc 0 π) = 1 := by
  have he := Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich.2.1 0
  have hh (t : ℝ) : Vaaler.U 0 t = 1 := by rw [← U_real,U_zero,Complex.one_re]
  rw [ite_eq_left rfl] at he
  change (2/π)*(∫ t in (0:ℝ)..π, Vaaler.U 0 t * (Real.sin t)^2) =
    1 at he
  simp only [hh,one_mul] at he
  rw [st_Icc Real.pi_pos.le]
  exact he
lemma st_nn (J : Set ℝ) : 0 ≤ ST J :=
  integral_nonneg fun _ => dens_nn _
lemma st_abs : (∫ x in Set.Icc (0:ℝ) π, |2*Real.cos x| * dens x) = 8/(3*π) := by
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc,← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact Conjectures.Goldbach.Ms01SatakeDivisorEnvelopeAndSatoTateCmMeans.2.1
end GLPrime
end
end

-- Angles.Transfer
section
noncomputable section
open Finset Filter MeasureTheory
open scoped Real Classical
namespace GLPrime
variable {S : Finset ℕ} {w θ c : ℕ → ℝ} {J : Set ℝ} {a b C A : ℝ} {M : ℕ}
def bin (S : Finset ℕ) (w θ : ℕ → ℝ) (J : Set ℝ) :=
  ∑ p ∈ S, if θ p ∈ J then w p else 0
def mom (S : Finset ℕ) (w θ : ℕ → ℝ) (m : ℕ) :=
  ∑ p ∈ S, w p * (U m (θ p)).re
def cost (S : Finset ℕ) (w θ : ℕ → ℝ) (M : ℕ) :=
  (∑ p ∈ S, w p) / M + ∑ m ∈ Icc 1 M, |mom S w θ m|
lemma cost_nn (hw : ∀ p ∈ S, 0 ≤ w p) (θ : ℕ → ℝ) (M : ℕ) :
    0 ≤ cost S w θ M := add_nonneg (div_nonneg (sum_nonneg hw) (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)
lemma weighted (S : Finset ℕ) (w θ c : ℕ → ℝ) (M : ℕ) :
    (∑ p ∈ S, w p * ∑ m ∈ Icc 0 M, c m * Vaaler.U m (θ p)) =
      c 0 * (∑ p ∈ S, w p) + ∑ m ∈ Icc 1 M, c m * mom S w θ m := by
  simp_rw [mul_sum,← U_real,mul_left_comm (w _) (c _)]
  rw [sum_comm,show Icc 0 M = insert 0 (Icc 1 M) by ext; simp;omega,
    sum_insert (by simp)]
  simp only [U_zero,Complex.one_re,mul_one,mom,mul_sum]
lemma poly_cost (hw : ∀ p ∈ S, 0 ≤ w p) (θ : ℕ → ℝ)
    (hc : ∀ m ≤ M, |c m| ≤ C) (h₀ : |c 0-A| ≤ C/M) :
    |(∑ p ∈ S, w p * ∑ m ∈ Icc 0 M, c m * Vaaler.U m (θ p)) -
      A * (∑ p ∈ S, w p)| ≤ C * cost S w θ M := by
  rw [weighted,add_sub_right_comm,← sub_mul,cost,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (sum_nonneg hw)]
    exact (mul_le_mul_of_nonneg_right h₀ (sum_nonneg hw)).trans_eq (by ring)
  · rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc m (mem_Icc.mp hm).2) (abs_nonneg _)
theorem closed_transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ S : Finset ℕ, ∀ w θ : ℕ → ℝ,
      (∀ p ∈ S, 0 ≤ w p) → (∀ p ∈ S, θ p ∈ Set.Icc 0 π) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π →
      |bin S w θ (Set.Icc a b) - ST (Set.Icc a b) * (∑ p ∈ S, w p)| ≤ C * cost S w θ M := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich.2.2
  refine ⟨C,hC,?_⟩
  intro M hM S w θ hw ht a b ha hab hb
  obtain ⟨d,e,hde,hd,he,hbnd⟩ := h a b M ha hab hb hM
  rw [st_Icc hab]
  have hl := (abs_le.mp (poly_cost (c:=d) (A:=Vaaler.mu a b) hw θ
    (fun m hm => (hde m hm).1) hd)).1
  have hu := (abs_le.mp (poly_cost (c:=e) (A:=Vaaler.mu a b) hw θ
    (fun m hm => (hde m hm).2) he)).2
  refine abs_le.mpr ⟨hl.trans (sub_le_sub ?_ le_rfl),?_⟩
  · refine sum_le_sum fun p hp => ?_
    have h := mul_le_mul_of_nonneg_left (hbnd (θ p) (ht _ hp).1 (ht _ hp).2).1 (hw p hp)
    exact h.trans_eq (by by_cases v : a ≤ θ p ∧ θ p ≤ b <;> simp [Set.mem_Icc,v])
  · refine le_trans (sub_le_sub ?_ le_rfl) hu
    refine sum_le_sum fun p hp => ?_
    have h := mul_le_mul_of_nonneg_left (hbnd (θ p) (ht _ hp).1 (ht _ hp).2).2 (hw p hp)
    exact le_trans (le_of_eq (by by_cases v : a ≤ θ p ∧ θ p ≤ b <;> simp [Set.mem_Icc,v])) h
lemma interval_hull (hJ : J.OrdConnected) (hj : J ⊆ Set.Icc 0 π) (hn : J.Nonempty) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ π ∧ Set.Ioo a b ⊆ J ∧ J ⊆ Set.Icc a b ∧
      ST J = ST (Set.Icc a b) := by
  have hs : BddBelow J := ⟨0,fun _ ht => (hj ht).1⟩
  have ht : BddAbove J := ⟨π,fun _ ht => (hj ht).2⟩
  have h₁ : Set.Ioo (sInf J) (sSup J) ⊆ J := by
    intro x hx
    obtain ⟨a,ha,ax⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨b,hb,bx⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hJ.out ha hb ⟨ax.le,bx.le⟩
  have h₂ : J ⊆ Set.Icc (sInf J) (sSup J) :=
    fun _ hx => ⟨csInf_le hs hx,le_csSup ht hx⟩
  obtain ⟨x,hx⟩ := hn
  refine ⟨_,_,le_csInf ⟨x,hx⟩ (fun _ he => (hj he).1),
    (h₂ hx).1.trans (h₂ hx).2,csSup_le ⟨x,hx⟩ (fun _ he => (hj he).2),h₁,h₂,?_⟩
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Icc (a:=sInf J) (b:=sSup J) (μ:=volume)] with x he
  exact ⟨@h₂ x,fun hx => h₁ (he.mpr hx)⟩
lemma bin_mono (hw : ∀ p ∈ S, 0 ≤ w p) (θ : ℕ → ℝ) {T : Set ℝ} (h : J ⊆ T) :
    bin S w θ J ≤ bin S w θ T := by
  refine sum_le_sum fun p hp => ?_
  split
  next he => rw [ite_eq_left (h he)]
  split <;> simp [hw p hp]
lemma endpoints (hw : ∀ p ∈ S, 0 ≤ w p) (θ : ℕ → ℝ) (h : Set.Ioo a b ⊆ J) :
    bin S w θ (Set.Icc a b) ≤ bin S w θ J + bin S w θ {a} + bin S w θ {b} := by
  unfold bin
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hv : θ p ∈ Set.Icc a b → θ p ∈ J ∨ θ p ∈ ({a} : Set ℝ) ∨ θ p ∈ ({b} : Set ℝ) := by
    intro hc
    rcases hc.1.eq_or_lt with he|he
    · exact Or.inr (Or.inl he.symm)
    rcases hc.2.eq_or_lt with he'|he'
    · exact Or.inr (Or.inr he')
    exact Or.inl (h ⟨he,he'⟩)
  have hz := hw p hp
  split_ifs <;> first | linarith only [hz] | tauto
theorem transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ S : Finset ℕ, ∀ w θ : ℕ → ℝ,
      (∀ p ∈ S, 0 ≤ w p) → (∀ p ∈ S, θ p ∈ Set.Icc 0 π) →
      ∀ J : Set ℝ, J.OrdConnected → J ⊆ Set.Icc 0 π →
      |bin S w θ J - ST J * (∑ p ∈ S, w p)| ≤ C * cost S w θ M := by
  obtain ⟨C,hC,h⟩ := closed_transfer
  refine ⟨3*C,by positivity,?_⟩
  intro M hM S w θ hw ht J hJ hj
  have hz := mul_nonneg hC.le (cost_nn hw θ M)
  rcases J.eq_empty_or_nonempty with rfl|hn
  · simp only [bin,Set.notMem_empty,ite_false,sum_const_zero,ST,setIntegral_empty,zero_mul,
      sub_zero,abs_zero]
    linarith only [hz]
  obtain ⟨a,b,ha,hab,hb,h₁,h₂,h₃⟩ := interval_hull hJ hj hn
  have hh := h M hM S w θ hw ht
  have h₄ (x : ℝ) (hx : x ∈ Set.Icc 0 π) : bin S w θ {x} ≤ C * cost S w θ M := by
    have u := (abs_le.mp (hh x x hx.1 le_rfl hx.2)).2
    rwa [Set.Icc_self,st_singleton,zero_mul,sub_zero] at u
  rw [h₃]
  obtain ⟨u,v⟩ := abs_le.mp (hh a b ha hab hb)
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [u,h₄ a ⟨ha,hab.trans hb⟩,h₄ b ⟨ha.trans hab,hb⟩,endpoints hw θ h₁]
  · linarith only [v,hz,bin_mono hw θ h₂]
end GLPrime
end
end

-- Angles.Buckets
section
noncomputable section
open Finset Filter MeasureTheory
open scoped Real Classical
namespace GLPrime
variable {S : Finset ℕ} {w θ : ℕ → ℝ} {X D x : ℝ} {L j : ℕ}
def trace (x : ℝ) := 2*Real.cos x
lemma trace_range (x : ℝ) : -2 ≤ trace x ∧ trace x ≤ 2 := by
  unfold trace
  constructor <;> linarith [Real.neg_one_le_cos x,Real.cos_le_one x]
end GLPrime
end
end

-- Angles.Means
section
noncomputable section
open Finset Filter MeasureTheory OGP OGP.Model
open scoped Real Classical
open Real (log)
namespace GLPrime
open HolShift
variable {p N k H M L : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {ε δ : ℝ}
def Equi (N : ℕ) (θ : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
    ‖∑ p ∈ good N H, (log p:ℂ) * U m (θ p)‖ ≤ δ * Prime.theta H
def logwt (p : ℕ) := log p
lemma logwt_nn (hp : p ∈ good N H) : 0 ≤ logwt p :=
  Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
lemma tot_eq (H : ℕ) : Prime.theta H = ∑ p ∈ primes H, logwt p := by
  simp only [Prime.theta,Prime.total_eq,plain,mul_one,logwt]
lemma tot_nn (H : ℕ) : 0 ≤ Prime.theta H := by
  rw [tot_eq]
  exact sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (primeSet_primes _ p hp).one_le)
lemma good_le (N H : ℕ) : (∑ p ∈ good N H, logwt p) ≤ Prime.theta H := by
  rw [tot_eq]
  exact sum_le_sum_of_subset_of_nonneg (good_sub N _) fun p hp _ =>
    Real.log_nonneg (by exact_mod_cast (primeSet_primes _ p hp).one_le)
lemma tot_grow : Tendsto Prime.theta atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  filter_upwards [Prime.pnt (by norm_num : (0:ℝ) < 1/2)] with H hp
  linarith only [(abs_le.mp hp).1]
lemma moment_le (N H m : ℕ) (θ : ℕ → ℝ) :
    |mom (good N H) logwt θ m| ≤ ‖∑ p ∈ good N H, (log p:ℂ) * U m (θ p)‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,logwt,mom]
  exact le_rfl
lemma Equi.cost_bound (he : Equi N θ) (hM : 2 ≤ M) :
    ∀ᶠ H : ℕ in atTop, cost (good N H) logwt θ M ≤ 2/(M:ℝ) * Prime.theta H := by
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  let D : ℝ := 1/(M:ℝ)^2
  have hd : 0 < D := by unfold D;positivity
  have hs : ∀ᶠ H : ℕ in atTop, ∀ m ∈ Icc 1 M,
      |mom (good N H) logwt θ m| ≤ D * Prime.theta H := by
    refine (eventually_all_finset _).mpr fun m h => ?_
    filter_upwards [he m (mem_Icc.mp h).1 D hd] with H hh using (moment_le _ _ _ _).trans hh
  filter_upwards [hs] with H hh
  refine (add_le_add (div_le_div_of_nonneg_right (good_le N H) hm.le)
    (sum_le_card_nsmul _ _ _ hh)).trans_eq ?_
  rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  unfold D
  field_simp
  ring
lemma Equi.intervals (he : Equi N θ) (hr : Angles k χ a ζ θ) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ J : Set ℝ, J.OrdConnected → J ⊆ Set.Icc 0 π →
      bin (good N H) logwt θ J ≤ (ST J + δ)*Prime.theta H := by
  obtain ⟨C,hC,h⟩ := transfer
  obtain ⟨M,hM⟩ := exists_nat_gt (max 2 (2*C/δ))
  obtain ⟨h₂,h₀⟩ := max_lt_iff.mp hM
  have hm : 2 ≤ M := by exact_mod_cast h₂.le
  have hw : C * (2 / (M:ℝ)) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ)<M)]
    rw [div_lt_iff₀ hd] at h₀
    linarith
  filter_upwards [he.cost_bound hm] with H hc J hJ hj
  have hu := (abs_le.mp (h M hm (good N H) logwt θ (fun _ hp => logwt_nn hp)
    (fun _ hp => hr.range hp) J hJ hj)).2
  have hv := (mul_le_mul_of_nonneg_left hc hC.le).trans
    ((mul_assoc C _ _).symm.le.trans (mul_le_mul_of_nonneg_right hw (tot_nn H)))
  have hx := mul_le_mul_of_nonneg_left (good_le N H) (st_nn J)
  linarith only [hx,hu,hv]
lemma omit_level (hN : 0 < N) (H : ℕ) (F : ℕ → ℝ) (hf : ∀ p, 0 ≤ F p) :
    Prime.total F H ≤ (∑ p ∈ good N H, logwt p * F p) + Prime.total F N := by
  have hs : primes H \ good N H ⊆ primes N := by
    intro p hp
    obtain ⟨h₀,h₁⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp h₀
    have hd : p ∣ N := by
      by_contra hd
      exact h₁ (mem_filter.mpr ⟨hi,hp,hd⟩)
    exact (mem_primes (Nat.cast_nonneg N)).mpr ⟨hp,Nat.cast_le.mpr (Nat.le_of_dvd hN hd)⟩
  have hw := sum_le_sum_of_subset_of_nonneg (f:=fun p => logwt p * F p) hs (fun p hp _ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_primes _ _ hp).one_le)) (hf p))
  rw [sum_sdiff_eq_sub (good_sub N H)] at hw
  rw [Prime.total_eq,Prime.total_eq]
  exact (sub_le_iff_le_add'.mp hw)
end GLPrime
end
end

-- Angles.RMSInput
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs
open scoped Real Classical
open Real (log)
namespace GLPrime
open HolShift
variable {p N k H m : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {ε δ X : ℝ}
def Bounded (f : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
def energy (N : ℕ) (θ : ℕ → ℝ) (X : ℝ) (g : ℕ → ℂ) (m : ℕ) :=
  ∑ h ∈ Icc 1 ⌊X⌋₊, ‖∑ p ∈ good N X, (log p:ℂ) * U m (θ p) * g (p+h)‖^2
def RMS (N : ℕ) (θ : ℕ → ℝ) : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ (g : ℕ → ℂ) (m : ℕ),
  Bounded g → 1 ≤ m → (m:ℝ) ≤ center X ^ 2 →
  energy N θ X g m ≤ C*((m : ℝ)+1)^2 * X^3 / log X
lemma bounded_one : Bounded (fun _ => 1) := by simp [Bounded]
lemma energy_one (N : ℕ) (θ : ℕ → ℝ) (H m : ℕ) :
    energy N θ H (fun _ => 1) m =
    (H:ℝ)*‖∑ p ∈ good N H, (log p:ℂ) * U m (θ p)‖^2 := by
  simp [energy,sum_const,nsmul_eq_mul]
lemma RMS.equi (h : RMS N θ) : Equi N θ := by
  obtain ⟨C,X₀,hC,h⟩ := h
  intro m hm δ hd
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop X₀,
    centers.eventually_ge_atTop (m:ℝ),Prime.pnt (by norm_num : (0:ℝ) < 1/2),
    logs.eventually_ge_atTop (C*((m:ℝ)+1)^2/(δ/2)^2),logs.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with H hx hy hp hc hl hH
  have hc' : C*((m:ℝ)+1)^2 / log H ≤ (δ/2)^2 := by
    rw [div_le_iff₀ (by positivity)] at hc
    rw [div_le_iff₀ hl,mul_comm _ (log H)]
    exact hc
  have hu : (m:ℝ) ≤ center H ^ 2 :=
    hy.trans (le_self_pow₀ ((by exact_mod_cast hm : (1:ℝ) ≤ m).trans hy) (by decide))
  have ht := h _ hx _ m bounded_one hm hu
  rw [energy_one] at ht
  have hw := ht.trans ((show C*((m:ℝ)+1)^2 * H^3 / log H =
    C*((m:ℝ)+1)^2 / log H * H^3 by ring).le.trans
    (mul_le_mul_of_nonneg_right hc' (by positivity)))
  rw [show (δ/2)^2 * (H:ℝ)^3 = H * (δ*(H/2:ℝ))^2 by ring] at hw
  have hv := le_of_mul_le_mul_left hw (Nat.cast_pos.mpr hH)
  refine (le_of_sq_le_sq hv (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hp).1]) hd.le
def RMSInput : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a → ¬HasCM a →
    ∀ (ζ : ℂ → ℂ) (θ : ℕ → ℝ), Angles k χ a ζ θ → RMS N θ
end GLPrime
end
end

-- Angles.Existence
section
noncomputable section
open Finset Filter OGP OGP.Model
open scoped Real ComplexConjugate Classical
namespace GLPrime
open HolShift
variable {p N k H : ℕ} {χ : DirichletCharacter ℂ N} {a a' : ℕ → ℂ}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
lemma rotate {z u : ℂ} (hz : ‖z‖ = 1) (hu : u = z^2 * conj u) (hb : ‖u‖ ≤ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ π ∧ (2:ℂ)*Real.cos t*z = u := by
  let r := u*conj z
  have hx : conj z*z = 1 := by rw [Complex.conj_mul',hz];norm_num
  have hy : conj r = r := by
    unfold r
    rw [map_mul,starRingEnd_self_apply]
    calc
      _ = z^2 * conj u * conj z := by
        rw [show z^2 * conj u * conj z = conj u*z*(conj z*z) by ring,hx,mul_one]
      _ = u * conj z := by rw [← hu]
  have hr : ‖r‖ ≤ 2 := by simpa [r,norm_mul,hz] using hb
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm r).trans hr)
  refine ⟨Real.arccos (r.re/2),Real.arccos_nonneg _,Real.arccos_le_pi _,?_⟩
  rw [Real.cos_arccos (by linarith) (by linarith),← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Complex.conj_eq_iff_re.mp hy]
  unfold r
  rw [mul_assoc,hx,mul_one]
lemma exists_angles (f : Form N k χ a) (hb : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    absolute k a p ≤ 2) : ∃ ζ θ, Angles k χ a ζ θ := by
  choose z hz using fun x : ℂ => IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have he (p : ℕ) : ∃ t : ℝ, p.Prime → ¬ p ∣ N →
      0 ≤ t ∧ t ≤ π ∧ (2:ℂ)*Real.cos t*z (χ p) = OGP.normalized k a p := by
    by_cases hp : p.Prime
    · by_cases hd : p ∣ N
      · exact ⟨0,fun _ h => (h hd).elim⟩
      have hc := hp.coprime_iff_not_dvd.mpr hd
      have hu := (ZMod.isUnit_iff_coprime p N).mpr hc
      have hy : ‖χ p‖ = 1 := χ.unit_norm_eq_one hu.unit
      have hv : ‖z (χ p)‖^2 = 1 := by rw [← norm_pow,hz,hy]
      have hx : OGP.normalized k a p = z (χ p)^2 * conj (OGP.normalized k a p) := by
        rw [hz,OGP.normalized,map_div₀,Complex.conj_ofReal,← mul_div_assoc,← self_dual f hp hc]
      obtain ⟨t,ht⟩ := rotate (by nlinarith [norm_nonneg (z (χ p))]) hx (hb p hp hd)
      exact ⟨t,fun _ _ => ht⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose t ht using he
  exact ⟨z,t,fun p hp hd => ⟨hz _,ht p hp hd⟩⟩
theorem depleted (f : Form N k χ a) (hn : ¬HasCM a) :
    ∃ (N' : ℕ) (χ' : DirichletCharacter ℂ N') (a' : ℕ → ℂ) (ζ : ℂ → ℂ) (θ : ℕ → ℝ),
      Form N' k χ' a' ∧ ¬ HasCM a' ∧ Angles k χ' a' ζ θ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N' → a' p = a p := by
  obtain ⟨P,hP⟩ := f.ramanujan
  let Q := P.factorial
  have hq : 0 < Q := Nat.factorial_pos _
  have : NeZero Q := ⟨hq.ne'⟩
  have g := DM.Exclude.form (q:=Q) f
  have hv (p : ℕ) (hp : p.Prime) (hd : ¬p ∣ N*Q^2) : ¬ p ∣ Q :=
    fun h => hd (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) N)
  have he (p : ℕ) (hp : p.Prime) (hd : ¬p ∣ N*Q^2) : DM.Exclude.remove Q a p = a p :=
    DM.Exclude.value a (hp.coprime_iff_not_dvd.mpr (hv p hp hd))
  obtain ⟨z,t,ht⟩ := exists_angles g (by
    intro p hp hd
    have hx : P < p := lt_of_not_ge (fun h => hv p hp hd (hp.dvd_factorial.mpr h))
    have hx' := hP p hx.le hp 1
    rw [pow_one,wt] at hx'
    have hb : OGP.normalized k (DM.Exclude.remove Q a) p = OGP.normalized k a p := by
      rw [OGP.normalized,OGP.normalized,he p hp hd]
    rw [absolute,hb]
    norm_num at hx'
    nlinarith [norm_nonneg (OGP.normalized k a p)])
  exact ⟨_,_,_,z,t,g,DM.Exclude.noncm hq hn,ht,he⟩
end GLPrime
end
end

-- Local.Scalar
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open HolShift UpperHalfPlane
lemma char_zero (hp : p.Prime) (hd : p ∣ N) (χ : DirichletCharacter ℂ N) :
    χ p = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd]
  exact not_not.mpr hd
lemma thin_eq (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (m : ℕ) :
    thin p a m = a p * a m := by
  rw [at_all f hp,char_zero hp hd,zero_mul,zero_mul,add_zero]
lemma ramified_pow (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (j : ℕ) :
    a (p^j) = a p ^ j := by
  induction j with
  | zero => simp [f.one]
  | succ j ih =>
    rw [pow_succ',pow_succ',← ih]
    exact thin_eq f hp hd _
lemma ramified_normalized (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (j : ℕ) :
    OGP.normalized k a (p^j) = OGP.normalized k a p ^ j := by
  rw [OGP.normalized,OGP.normalized,ramified_pow f hp hd,Nat.cast_pow,div_pow,
    ← Complex.ofReal_pow,← Real.rpow_mul_natCast (by positivity),
    mul_comm,Real.rpow_natCast_mul (by positivity)]
lemma ramified_local (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N)
    (ha : absolute k a p ≤ 1) (j : ℕ) : absolute k a (p^j) ≤ j+1 := by
  rw [absolute,ramified_normalized f hp hd,norm_pow]
  exact (pow_le_one₀ (norm_nonneg _) ha).trans (by simp)
def diagonal (n k : ℕ) (a : ℕ → ℂ) := dot n k (series a) (series a)
variable [NeZero n]
lemma diagonal_ne (f : Form N k χ a) (h : N ∣ n) : diagonal n k a ≠ 0 := by
  obtain ⟨C,hC⟩ := form_bound f
  have g := form_regular f hC h
  rw [diagonal,dot_main g g]
  exact mul_ne_zero (by exact_mod_cast NeZero.ne n) (main_nonzero f)
lemma diagonal_real (f : Form N k χ a) (h : N ∣ n) :
    conj (diagonal n k a) = diagonal n k a := by
  obtain ⟨C,hC⟩ := form_bound f
  have g := form_regular f hC h
  have e := main_real (ψ:=(1:DirichletCharacter ℂ 1)) (by simp) g
    (by rw [twist_one]; exact g)
  rw [twist_one] at e
  rw [diagonal,dot_main g g,map_mul,map_natCast,e]
lemma high_dot (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (h : p*N ∣ n) :
    (p:ℂ)^k * dot n k (raise p (series a)) (series a) = conj (a p) * diagonal n k a := by
  obtain ⟨C,hC⟩ := form_bound f
  have hN := dvd_trans (dvd_mul_left N p) h
  have g := form_regular f hC hN
  have e := dot_reflect f hp h (ψ:=(1:DirichletCharacter ℂ 1)) (C:=C)
    (by simp) (by rw [twist_one]; exact g)
  have y := dot_hecke f hp h g g
  rw [char_zero hp hd,zero_mul,zero_mul,add_zero] at y
  rw [twist_one,DirichletCharacter.modOne_eq_one',one_mul,← y,map_mul,
    ← diagonal,diagonal_real f hN] at e
  exact e
lemma criterion (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (h : p*N ∣ n)
    (hu : p*a p*dot n k (raise p (series a)) (series a) = diagonal n k a) :
    absolute k a p = 1 := by
  have hc := congrArg (fun x => (p:ℂ)^k*x) hu
  rw [mul_left_comm,high_dot f hp hd h,← mul_assoc] at hc
  have h₁ := mul_right_cancel₀ (diagonal_ne f (dvd_trans (dvd_mul_left N p) h)) hc
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_pow] at h₁
  have ht := Complex.ofReal_injective h₁
  have hy : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h₂ : ‖a p‖^2 = (p:ℝ)^(k-1) := by
    apply mul_left_cancel₀ hy.ne'
    rw [ht,← pow_succ',Nat.sub_add_cancel (by have := f.weight;omega)]
  have he : absolute k a p ^ 2 = 1 := by
    change wt k a p = 1
    rw [wt_eq f.weight,h₂,div_self (by positivity)]
  nlinarith [absolute_nn k a p]
end GLPrime.Local
end
end

-- Local.Translations
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open UpperHalfPlane
def translate (a : ℕ → ℂ) (x : ZMod p) (z : ℂ) := series a (freq p 1 x.val + z)
lemma translate_zero (p : ℕ) (a : ℕ → ℂ) :
    translate a (0:ZMod p) = series a := by
  funext z
  simp [translate,freq]
lemma dot_linear {ι : Type} [Fintype ι] [NeZero n] {U : ι → ℂ → ℂ}
    (hu : ∀ i, Nice n k (U i)) (hf : Nice n k F) (hg : Nice n k G)
    (c : ℂ) (he : ∀ z : ℂ, 0 < z.im → ∑ i, U i z = c*F z) :
    ∑ i, dot n k (U i) G = c * dot n k F G := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => dot_limit (hu i) hg)) ?_
  refine ((dot_limit hf hg).const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  let u (i : ι) (x : ℝ) := sweep n (dotView k (U i) G) (atY y x)
  have hi (i) : IntervalIntegrable (u i) MeasureTheory.volume 0 1 := by
    obtain ⟨_,_,hh,_⟩ := common (hu i) hg hf hg
    exact hh.axis_int hy
  change c * axis n (dotView k F G) y = ∑ i, ∫ x in (0:ℝ)..1, u i x
  rw [axis,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_finsetSum (f:=u) (fun i _ => hi i)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold u sweep
  rw [mul_sum,sum_comm (s:=univ)]
  refine sum_congr rfl fun j _ => ?_
  simp only [dot_def,← sum_mul,← mul_sum]
  rw [he _ (im_pos _)]
  ring
lemma trace_eq [NeZero p] (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (hz : 0 < z.im) :
    ∑ x : ZMod p, translate a x z = p*a p*raise p (series a) z := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hg := dil_pos p hz
  have he (x : ZMod p) : translate a x z = lower p (series a) (x.val+p*z) := by
    rw [translate,lower,freq,Nat.cast_one,one_mul,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_natCast,add_div,mul_div_cancel_left₀ _ hp']
  simp_rw [he]
  rw [trace_thin f.summ p hg,mul_assoc,raise]
  refine congrArg ((p:ℂ) * ·) ?_
  rw [series,series,← tsum_mul_left]
  exact tsum_congr fun m => by rw [term,term,thin_eq f hp hd,mul_assoc]
lemma label_one {g : SL} {i : Fin 2} (h : label n g = 1) : (g i i:ZMod n) = 1 := by
  have he : reduce n g = 1 := congrArg Subtype.val h
  rw [← reduce_apply,he]
  simp
lemma translate_nice [NeZero p] (f : Form N k χ a) (x : ZMod p) :
    Nice (N*p^2) k (translate a x) := by
  obtain ⟨C,hC⟩ := form_bound f
  refine ⟨⟨C,hC.pos,fun z hz => hC.shift hz _,fun z hz => ?_⟩,fun g hg z => ?_⟩
  · simpa [translate] using hC.growth (freq p 1 x.val+z) (by simpa using hz)
  have hp : p ∣ N*p^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have h₀ (i) : (g i i:ZMod p) = 1 := by
    simpa using weaken (v:=1) hp (by simpa using label_one (i:=i) hg)
  have h₁ : (g 1 1:ZMod N) = 1 := by
    simpa using weaken (v:=1) (dvd_mul_right N (p^2)) (by simpa using label_one (i:=1) hg)
  obtain ⟨t,ht⟩ := (lower_zero g hg).1
  have hw : g 1 0 = (p:ℤ)^2*((N:ℤ)*t) := by rw [ht];push_cast;ring
  obtain ⟨r,hr⟩ := mult_residue (q:=p) (m:=1)
    (by simpa only [Matrix.det_fin_two] using g.property :
      g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (dvd_trans (by exact_mod_cast hp) (lower_zero g hg).1) (by rw [h₀];simp)
  have he := g.property
  rw [Matrix.det_fin_two] at he
  have hu := shifted_action f he hw (dvd_mul_right _ _) hr x.val z.im_pos
  rw [neb_one _ _ h₁,one_mul] at hu
  rw [translate,translate,image_eq,top,ModularGroup.denom_apply]
  exact hu
end GLPrime.Local
end
end

-- Local.Lower
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open UpperHalfPlane
lemma one_shift [NeZero p] (f : Form N k χ a) {D t x y : ℤ}
    (hD : (N:ℤ) ∣ p*D) (ht : x-y-x*D*y = p*t) (hz : 0 < z.im) :
    series a (x/(p:ℂ)+z/((p:ℂ)*D*z+1)) =
      χ ((1-D*y:ℤ):ZMod N) * ((p:ℂ)*D*z+1)^k * series a (y/(p:ℂ)+z) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hm : (1+x*D)*(1-D*y)-t*((p:ℤ)*D) = 1 := by
    linear_combination D*ht
  have hi : 0 < ((y:ℂ)/p+z).im := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_intCast,← Complex.ofReal_div]
    simpa using hz
  have h := f.modular _ _ _ _ hm hD _ hi
  have hd : (p:ℂ)*D*z+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=(p:ℤ)*D) (by ring) hz
  have h₁ : ((p:ℤ)*D:ℤ)*(y/(p:ℂ)+z)+((1-D*y:ℤ):ℂ) = (p:ℂ)*D*z+1 := by
    push_cast
    field_simp
    ring
  rw [h₁] at h
  rw [← h]
  refine congrArg _ ?_
  have hr : (x:ℂ)-y-x*D*y = p*t := by exact_mod_cast ht
  rw [eq_div_iff hd,add_mul,div_mul_cancel₀ _ hd]
  push_cast
  field_simp
  linear_combination hr
def lowerMatrix (p : ℕ) (D : ℤ) : SL :=
  ⟨!![1,0;(p:ℤ)*D,1],by simp [Matrix.det_fin_two]⟩
lemma translate_move [NeZero p] (f : Form N k χ a) {D : ℤ} {x y : ZMod p}
    (hD : (N:ℤ) ∣ p*D) (ht : x-y-x*D*y = 0) (z : ℍ) :
    translate a x (lowerMatrix p D • z : ℍ) =
      χ ((1-D*y.val:ℤ):ZMod N) * (denom (lowerMatrix p D) z)^k * translate a y z := by
  have hm : (p:ℤ) ∣ (x.val:ℤ)-y.val-x.val*D*y.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using ht
  obtain ⟨t,ht'⟩ := hm
  have h := one_shift f hD ht' z.im_pos
  rw [translate,translate,image_eq,top,ModularGroup.denom_apply]
  change series a ((freq p 1 x.val:ℂ)+((↑(1:ℤ):ℂ)*z+↑(0:ℤ))/(↑((p:ℤ)*D)*z+↑(1:ℤ))) =
    _ * ((↑((p:ℤ)*D):ℂ)*z+↑(1:ℤ))^k * _
  simpa only [freq,Int.cast_one,Int.cast_zero,Int.cast_natCast,one_mul,add_zero,Int.cast_mul,
    Complex.ofReal_div,Nat.cast_one,Complex.ofReal_natCast] using h
lemma translate_dot [NeZero p] (f : Form N k χ a) {D : ℤ} {x y : ZMod p}
    (hD : (N:ℤ) ∣ p*D) (ht : x-y-x*D*y = 0) :
    dot (N*p^2) k (translate a x) (series a) =
      χ ((1-D*y.val:ℤ):ZMod N) * dot (N*p^2) k (translate a y) (series a) := by
  let _ : NeZero (N*p^2) := ⟨mul_ne_zero f.level.ne' (pow_ne_zero _ (NeZero.ne _))⟩
  obtain ⟨_,hC⟩ := form_bound f
  have hf := (form_regular f hC (dvd_mul_right N (p^2))).nice
  refine dot_move (translate_nice f _) hf (translate_nice f _) hf (lowerMatrix p D) _ ?_
  intro z
  have he := (form_rule f).apply (lowerMatrix p D) hD z
  have h := dot_symm _ _ (translate_move f hD ht z) he
  rw [show lowerMatrix p D 1 1 = 1 from rfl,neb_one _ _ (by simp),map_one,mul_one] at h
  exact h
end GLPrime.Local
end
end

-- Local.Primitive
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open HolShift
lemma witness [NeZero N] [Fact p.Prime] (he : N = p*M) (h : ¬χ.FactorsThrough M) :
    ∃ s : ℤ, ((1+M*s:ℤ):ZMod p) ≠ 0 ∧ χ ((1+M*s:ℤ):ZMod N) ≠ 1 := by
  have hd : M ∣ N := he.symm ▸ dvd_mul_left M p
  have hp : p ∣ N := he.symm ▸ dvd_mul_right p M
  by_contra! hh
  apply h
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  let d : ℤ := x.val.val
  have h₁ : (d:ZMod N) = x.val := by simp [d]
  have h₂ : (d:ZMod M) = 1 := by
    rw [← map_intCast (ZMod.castHom hd (ZMod M)),h₁]
    exact congrArg Units.val hx
  have h₃ : (d:ZMod p) ≠ 0 := by
    rw [← map_intCast (ZMod.castHom hp (ZMod p)),h₁]
    exact (ZMod.unitsMap hp x).ne_zero
  obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d-1) M).mp
    (by rw [Int.cast_sub,h₂,Int.cast_one,sub_self])
  have hv : 1+(M:ℤ)*s=d := by omega
  rw [Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one,← h₁]
  exact hv ▸ hh s (hv.symm ▸ h₃)
variable [Fact p.Prime]
lemma substitution (he : N = p*M) (s : ℤ) {y : ZMod p} (hy : y ≠ 0) :
    ∃ D : ℤ, (N:ℤ) ∣ p*D ∧ (1-D*(y.val:ℤ):ℤ) ≡ 1+M*s [ZMOD N] ∧
      (1-D*y:ZMod p) = ↑(1+M*s:ℤ) := by
  let t : ℤ := ((-(s:ZMod p)/y).val:ℕ)
  have ht : (t:ZMod p)*y = -s := by simp [t,hy]
  have hd : (p:ℤ) ∣ s+t*y.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [t,hy]
  refine ⟨M*t,?_,?_,?_⟩
  · rw [he,Nat.cast_mul,← mul_assoc]
    exact dvd_mul_right _ _
  · rw [Int.modEq_iff_dvd,he,Nat.cast_mul,show
      1+(M:ℤ)*s-(1-M*t*y.val) = (s+t*y.val)*M by ring]
    exact mul_dvd_mul hd dvd_rfl
  push_cast
  rw [mul_assoc,ht]
  ring
lemma phase_change (f : Form N k χ a) (he : N = p*M) (s : ℤ)
    (hr : ((1+M*s:ℤ):ZMod p) ≠ 0) (x : ZMod p) (hx : x ≠ 0) :
    dot (N*p^2) k (translate a x) (series a) =
      χ ((1+M*s:ℤ):ZMod N) * dot (N*p^2) k
        (translate a (((1+M*s:ℤ):ZMod p)*x)) (series a) := by
  obtain ⟨D,hd,hm,ht⟩ := substitution he s (mul_ne_zero hr hx)
  have hv := congrArg (fun y => x*y) ht
  have ht' : x - ((1+M*s:ℤ):ZMod p)*x -
      x*D*(((1+M*s:ℤ):ZMod p)*x) = 0 := by
    linear_combination hv
  rw [translate_dot f hd ht',(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    (Int.modEq_iff_dvd.mp hm)]
lemma cancel_orbit {r : ZMod p} (hr : r ≠ 0) {c : ℂ} (hc : c ≠ 1)
    (v : ZMod p → ℂ) (h : ∀ i, i ≠ 0 → v i = c*v (r*i)) :
    ∑ i, v i = v 0 := by
  have he : ∑ i, v i = ∑ i, v (r*i) := Equiv.sum_comp (Equiv.mulLeft₀ r hr) v |>.symm
  rw [← add_sum_erase _ v (mem_univ 0),← add_sum_erase _ (fun i => v (r*i)) (mem_univ 0),
    mul_zero] at he
  have hd := add_left_cancel he
  have hh : (∑ i ∈ univ.erase 0, v i) = c*∑ i ∈ univ.erase 0, v i := by
    conv_rhs => rw [hd,mul_sum]
    exact sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  have hz := (mul_eq_zero.mp (show (1-c)*(∑ i ∈ univ.erase 0, v i) = 0 by
    rw [sub_mul,one_mul,← hh,sub_self])).resolve_left (sub_ne_zero.mpr hc.symm)
  rw [← add_sum_erase _ v (mem_univ 0),hz,add_zero]
theorem primitive (f : Form N k χ a) (he : N = p*M) (h : ¬χ.FactorsThrough M) :
    absolute k a p = 1 := by
  have hp := Fact.out (p:=p.Prime)
  let _ : NeZero N := ⟨f.level.ne'⟩
  let _ : NeZero (N*p^2) := ⟨mul_ne_zero f.level.ne' (pow_ne_zero _ hp.ne_zero)⟩
  have hd : p ∣ N := he.symm ▸ dvd_mul_right p M
  have hu : p*N ∣ N*p^2 := by
    rw [mul_comm p N,sq]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
  obtain ⟨s,hr,hc⟩ := witness he h
  obtain ⟨_,hC⟩ := form_bound f
  have ha := (form_regular f hC (dvd_mul_right N (p^2))).nice
  refine criterion f hp hd hu ?_
  have h₁ := cancel_orbit hr hc _ (phase_change f he s hr)
  rw [dot_linear (translate_nice f) (nice_raise f hu) ha _ (fun _ hz => trace_eq f hp hd hz),
    translate_zero] at h₁
  exact h₁
end GLPrime.Local
end
end

-- Local.Satake
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open HolShift
variable {x y c : ℂ} {R : ℝ}
def root (k p : ℕ) : ℝ := Real.sqrt ((p:ℝ)^(k-1))
lemma root_pos (k : ℕ) (hp : p.Prime) : 0 < root k p := by
  have := hp.pos
  unfold root
  positivity
lemma root_sq (k p : ℕ) : root k p ^ 2 = (p:ℝ)^(k-1) :=
  Real.sq_sqrt (by positivity)
lemma root_cast (k p : ℕ) : (root k p:ℂ) ^ 2 = (p:ℂ)^(k-1) := by
  rw [← Complex.ofReal_pow,root_sq,Complex.ofReal_pow,Complex.ofReal_natCast]
lemma unit_root (hc : ‖c‖ = 1) (hr : 0 < R) (he : x+y = c*conj (x+y))
    (hv : x*y = c*(R:ℂ)^2) (ht : ‖x+y‖ ≤ 2*R) : ‖x‖ = R := by
  have hc' := DM.conj_norm hc
  have hu : c*conj x + c*conj y = x+y := by rw [← mul_add,← map_add,← he]
  have hd : c*conj x * (c*conj y) = x*y := by
    rw [mul_mul_mul_comm,← map_mul,hv,map_mul,map_pow,Complex.conj_ofReal]
    linear_combination c*(R:ℂ)^2*hc'
  have hw : (c*conj x-x)*(c*conj x-y) = 0 := by
    linear_combination (c*conj x)*hu-hd
  rcases mul_eq_zero.mp hw with h|h
  · have ha : (x+y)*x = c*((‖x‖:ℂ)^2+(R:ℂ)^2) := by
      rw [add_mul,mul_comm y x,hv,mul_add]
      have hx : x*x = c*((‖x‖:ℂ)^2) := by
        rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
          mul_comm x (conj x),← mul_assoc,sub_eq_zero.mp h]
      rw [hx]
    have hz := congrArg norm ha
    rw [norm_mul,norm_mul,hc,one_mul,← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hz
    nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg x)]
  have h' : ‖x‖=‖y‖ := by rw [← sub_eq_zero.mp h,norm_mul,hc,one_mul,Complex.norm_conj]
  have hh := congrArg norm hv
  rw [norm_mul,norm_mul,norm_pow,hc,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    ← h'] at hh
  exact (sq_eq_sq₀ (norm_nonneg x) hr.le).mp (by rw [sq];exact hh)
lemma abs_mul_root (hk : 2 ≤ k) (hp : p.Prime) (a : ℕ → ℂ) :
    absolute k a p * root k p = ‖a p‖ := by
  have hv : 0 ≤ absolute k a p := absolute_nn _ _ _
  have hr := root_pos k hp
  refine (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow,root_sq]
  change wt k a p * _ = _
  have := hp.pos
  rw [wt_eq hk,div_mul_cancel₀ _ (by positivity)]
end GLPrime.Local
end
end

-- Local.Sheets
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {u v w' d r s R S t B D : ℤ} {hMN : M ∣ N}
lemma lower_char (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hd : u*d-v*w'=1) (hw : (N:ℤ) ∣ w') (hz : 0 < z.im) :
    series a ((u*z+v)/(w'*z+d)) = ψ (d:ZMod M) * (w'*z+d)^k * series a z := by
  have he : IsCoprime d (N:ℤ) := by
    obtain ⟨t,rfl⟩ := hw
    exact ⟨u,-v*t,by linear_combination hd⟩
  rw [f.modular _ _ _ _ hd hw _ hz,hχ,DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hMN he]
def entry (p k : ℕ) (a : ℕ → ℂ) (u v w d : ℤ) (z : ℂ) :=
  series a (((u:ℂ)*z+v)/(p*((w:ℂ)*z+d))) / ((w:ℂ)*z+d)^k
def sheet (p k : ℕ) (a : ℕ → ℂ) (b c : ℤ) (z : ℂ) :=
  entry p k a (1+b*c) b c 1 z
lemma sheet_zero (p k : ℕ) (a : ℕ → ℂ) (b : ℤ) (z : ℂ) :
    sheet p k a b 0 z = lower p (series a) (b+z) := by
  simp [sheet,entry,lower,add_comm]
lemma entry_right (p k : ℕ) (a : ℕ → ℂ) (he : u*d-v*w'=1) (b c : ℤ) (hz : 0 < z.im) :
    sheet p k a b c ((u*z+v)/(w'*z+d)) =
      ((w':ℂ)*z+d)^k * entry p k a
        ((1+b*c)*u+b*w') ((1+b*c)*v+b*d) (c*u+w') (c*v+d) z := by
  have hn := raw_ne he hz
  have h (x y : ℤ) : (x:ℂ)*((u*z+v)/(w'*z+d))+y =
      (((x*u+y*w':ℤ):ℂ)*z+((x*v+y*d:ℤ):ℂ))/((w':ℂ)*z+d) := by
    rw [eq_div_iff hn,add_mul,mul_assoc,div_mul_cancel₀ _ hn]
    push_cast
    ring
  rw [sheet,entry,entry,h,h]
  simp only [one_mul]
  rw [← mul_div_assoc,div_div_div_cancel_right₀ hn,div_pow,
    div_div_eq_mul_div,← mul_div_assoc,mul_comm _ (((w':ℂ)*z+d)^k)]
lemma entry_lower [NeZero p] (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (he : r*S-s*R=1) (hR : (M:ℤ) ∣ R) (hD : (M:ℤ) ∣ D)
    (ht : s*(1+B*D)-r*B = p*t) (hz : 0 < z.im) :
    entry p k a r s R S z = ψ (S:ZMod M)*sheet p k a B D z := by
  let U := r-s*D
  let W := (p:ℤ)*(R-S*D)
  let V := S*(1+B*D)-R*B
  have hdet : U*V-t*W = 1 := by
    unfold U V W
    linear_combination he + (R-S*D)*ht
  have hw : (N:ℤ) ∣ W := by
    rw [hN,Nat.cast_mul]
    exact mul_dvd_mul dvd_rfl (dvd_sub hR (dvd_mul_of_dvd_right hD _))
  have hv : (V:ZMod M) = S := by
    unfold V
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hR,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD]
    ring
  have h₀ : (1+B*D)*1-B*D = 1 := by ring
  have hd : (D:ℂ)*z+1 ≠ 0 := by simpa using raw_ne h₀ hz
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  let x := (((1+B*D:ℤ):ℂ)*z+B)/(p*((D:ℂ)*z+1))
  have hx : 0 < x.im := by
    have hu := shr_pos p (raw_pos h₀ hz)
    simpa only [x,div_div,Int.cast_one,mul_comm (p:ℂ)] using hu
  have h₁ : (W:ℂ)*x+V = ((R:ℂ)*z+S)/(D*z+1) := by
    unfold W V x
    push_cast
    field_simp
    ring
  have h₂ : (U:ℂ)*x+t = ((r:ℂ)*z+s)/(p*(D*z+1)) := by
    have hj : (s:ℂ)*(1+B*D)-r*B = p*t := by exact_mod_cast ht
    unfold U x
    push_cast
    field_simp
    linear_combination -(D*z+1)*hj
  have hL := lower_char f hχ hdet hw hx
  rw [hv,h₁,h₂,show ((r:ℂ)*z+s)/(p*(D*z+1)) = ((r:ℂ)*z+s)/p/(D*z+1)
    from (div_div ..).symm,div_div_div_cancel_right₀ hd,div_div,div_pow] at hL
  rw [entry,sheet,entry,Int.cast_one,hL]
  have hn := raw_ne he hz
  change _ = _ * (series a x / _)
  field_simp
end GLPrime.Local
end
end

-- Local.Projective
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {ι : Type} {B D : ι → ℤ} {hMN : M ∣ N} {u v W d : ℤ}
def first (p : ℕ) (B D : ℤ) := (1+(B:ZMod p)*D)
def Distinct (p : ℕ) (B D : ι → ℤ) :=
  ∀ i j, first p (B i) (D i)*B j = B i*first p (B j) (D j) → i=j
def Complete (p M : ℕ) (B D : ι → ℤ) :=
  ∀ r s : ZMod p, (r ≠ 0 ∨ s ≠ 0) → (p ∣ M → r ≠ 0) →
    ∃ i, s*first p (B i) (D i) = r*B i
lemma projective (hD : ∀ i, (M:ℤ) ∣ D i) (ha : Distinct p B D)
    (hc : Complete p M B D) [Fintype ι] [Fact p.Prime]
    (he : u*d-v*W=1) (hw : (M:ℤ) ∣ W) :
    ∃ e : Equiv.Perm ι, ∀ i, (p:ℤ) ∣
      ((1+B i*D i)*v+B i*d)*(1+B (e i)*D (e i)) -
      ((1+B i*D i)*u+B i*W)*B (e i) := by
  let a i := first p (B i) (D i)
  let r (i : ι) : ZMod p := a i*u + B i*W
  let s (i : ι) : ZMod p := a i*v + B i*d
  have he' : (u:ZMod p)*d-v*W=1 := by exact_mod_cast congrArg (Int.cast (R:=ZMod p)) he
  have hr (i) : r i*d - s i*W = a i := by
    unfold r s
    linear_combination a i*he'
  have hs (i) : s i*u - r i*v = (B i:ZMod p) := by
    unfold r s
    linear_combination (B i:ZMod p)*he'
  have hl (i) : r i ≠ 0 ∨ s i ≠ 0 := by
    by_contra! h
    have ht : a i - B i*D i = 1 := by unfold a first;ring
    rw [← hr,← hs,h.1,h.2] at ht
    simp at ht
  have ht (i) (hp : p ∣ M) : r i ≠ 0 := by
    have hp' : (p:ℤ) ∣ M := by exact_mod_cast hp
    have hw' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hp' hw)
    have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hp' (hD i))
    intro h
    have h' := hr i
    rw [h,hw'] at h'
    simp [a,first,hd'] at h'
  choose g hg using fun i => hc (r i) (s i) (hl i) (ht i)
  have hgi : Function.Injective g := by
    intro i j hij
    have hi := hg i
    have hj := hg j
    rw [hij] at hi
    have hv : r i*s j-s i*r j = 0 := by
      have hv' : first p (B (g j)) (D (g j))-(B (g j):ZMod p)*D (g j) = 1 := by
        unfold first;ring
      linear_combination (r i-s i*D (g j))*hj - (r j-s j*D (g j))*hi -
        (r i*s j-s i*r j)*hv'
    refine ha i j ?_
    change a i*B j = B i*a j
    rw [← hr,← hr,← hs,← hs]
    linear_combination (u*d-(v:ZMod p)*W)*hv
  let e := Equiv.ofBijective g ⟨hgi,Finite.surjective_of_injective hgi⟩
  refine ⟨e,fun i => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr (hg i)
def trace (p k : ℕ) (a : ℕ → ℂ) [Fintype ι] (B D : ι → ℤ) (z : ℂ) :=
  ∑ i, sheet p k a (B i) (D i) z
theorem trace_rule [Fintype ι] [Fact p.Prime] (f : Form N k χ a)
    (hχ : χ = DirichletCharacter.changeLevel hMN ψ) (hN : N = p*M)
    (hD : ∀ i, (M:ℤ) ∣ D i) (ha : Distinct p B D) (hc : Complete p M B D) :
    Rule M k (neb ψ) (trace p k a B D) := by
  intro u v W d he hw z hz
  obtain ⟨e,ht⟩ := projective hD ha hc he hw
  unfold trace
  rw [← Equiv.sum_comp e (fun j => sheet p k a (B j) (D j) z),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨t,ht⟩ := ht i
  have hd : ((1+B i*D i)*u+B i*W)*(D i*v+d) -
      ((1+B i*D i)*v+B i*d)*(D i*u+W) = 1 := by
    linear_combination he
  have hu : ((D i*v+d:ℤ):ZMod M) = d := by
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hD i),zero_mul,zero_add]
  rw [entry_right _ _ _ he _ _ hz,entry_lower f hχ hN hd
    (dvd_add (dvd_mul_of_dvd_left (hD i) _) hw) (hD _) ht hz,hu,neb]
  ring
end GLPrime.Local
end
end

-- Local.Level
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable [Fact p.Prime] {hMN : M ∣ N}
def finiteRows (j : ZMod p) : ℤ := j.val
lemma finite_trace (f : Form N k χ a) (hd : p ∣ N) (hz : 0 < z.im) :
    trace p k a (finiteRows (p:=p)) 0 z = p*a p*series a z := by
  have hp := Fact.out (p:=p.Prime)
  unfold trace
  simp only [Pi.zero_apply,sheet_zero,finiteRows,Int.cast_natCast]
  rw [trace_thin f.summ p hz,mul_assoc]
  refine congrArg ((p:ℂ)* ·) ?_
  rw [series,series,← tsum_mul_left]
  exact tsum_congr fun m => by rw [term,term,thin_eq f hp hd,mul_assoc]
lemma finite_distinct (p : ℕ) [Fact p.Prime] :
    Distinct p (finiteRows (p:=p)) 0 := by
  intro i j h
  simpa [first,finiteRows] using h.symm
lemma finite_complete (hd : p ∣ M) :
    Complete p M (finiteRows (p:=p)) 0 := by
  intro r s _ hr
  refine ⟨s/r,?_⟩
  simp [first,finiteRows,mul_div_cancel₀ _ (hr hd)]
lemma lower_rule (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hd : p ∣ M) (ha : a p ≠ 0) :
    Rule M k (neb ψ) (series a) := by
  have hp : p ∣ N := hN.symm ▸ dvd_mul_right _ _
  have he := trace_rule (D:=(0:ZMod p → ℤ)) f hχ hN (fun _ => dvd_zero _) (finite_distinct p) (finite_complete hd)
  intro u v W d h hw z hz
  have hv := he _ _ _ _ h hw z hz
  rw [finite_trace f hp (raw_pos h hz),finite_trace f hp hz] at hv
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  refine mul_left_cancel₀ (mul_ne_zero hp' ha) ?_
  linear_combination hv
omit [Fact p.Prime] in
lemma char_equal (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hd : p ∣ M) (n : ℕ) : χ n = ψ n := by
  by_cases hc : n.Coprime M
  · have hn : n.Coprime N := hN.symm ▸ (hc.of_dvd_right hd).mul_right hc
    rw [hχ]
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hMN hn.isCoprime
  have hn : ¬n.Coprime N := fun h => hc (h.of_dvd_right hMN)
  rw [MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp hn),
    MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]
theorem descend (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hd : p ∣ M) (ha : a p ≠ 0) : Form M k ψ a := by
  refine ⟨Nat.pos_of_dvd_of_pos hMN f.level,f.weight,f.zero,f.one,f.summ,f.bound,
    lower_rule f hχ hN hd ha,fun m n hm hn => ?_⟩
  simp only [f.hecke m n hm hn,char_equal hχ hN hd]
end GLPrime.Local
end
end

-- Local.Full
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {r t : ℤ}
def fullB (p : ℕ) (t : ℤ) : Option (ZMod p) → ℤ
  | none => t
  | some i => finiteRows i
def fullD (p M : ℕ) : Option (ZMod p) → ℤ
  | none => M
  | some _ => 0
lemma full_dvd (p M : ℕ) (i : Option (ZMod p)) : (M:ℤ) ∣ fullD p M i := by
  cases i <;> simp [fullD]
lemma choice_eq (h : (p:ℤ)*r-t*M=1) : first p t M = 0 := by
  have he : 1 + t*(M:ℤ) = p*r := by linear_combination -h
  have hh := congrArg (Int.cast (R:=ZMod p)) he
  simpa [first,ZMod.natCast_self] using hh
lemma choice_unit (h : (p:ℤ)*r-t*M=1) [Fact p.Prime] : (t:ZMod p) ≠ 0 := by
  have ht := choice_eq h
  intro hz
  simp [first,hz] at ht
lemma full_distinct (h : (p:ℤ)*r-t*M=1) [Fact p.Prime] :
    Distinct p (fullB p t) (fullD p M) := by
  have h₀ (i) : first p (finiteRows (p:=p) i) 0 = 1 := by simp [first]
  intro i j hj
  cases i <;> cases j <;>
    simp [fullB,fullD,h₀,choice_eq h,choice_unit h,(choice_unit h).symm] at hj ⊢
  simpa [finiteRows] using hj.symm
lemma full_complete (h : (p:ℤ)*r-t*M=1) [Fact p.Prime] :
    Complete p M (fullB p t) (fullD p M) := by
  intro x y _ _
  by_cases hx : x = 0
  · exact ⟨none,by simp [fullB,fullD,hx,choice_eq h]⟩
  refine ⟨some (y/x),?_⟩
  simp [fullB,fullD,finiteRows,first,mul_div_cancel₀ _ hx]
def enlarged (p M k : ℕ) (a : ℕ → ℂ) (t : ℤ) (z : ℂ) :=
  p*a p * series a z + sheet p k a t M z
lemma enlarged_rule (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*r-t*M=1) [Fact p.Prime] :
    Rule M k (neb ψ) (enlarged p M k a t) := by
  have hf := trace_rule f hχ hN (full_dvd p M) (full_distinct h) (full_complete h)
  have he (z : ℂ) (hz : 0 < z.im) :
      trace p k a (fullB p t) (fullD p M) z = enlarged p M k a t z := by
    rw [trace,Fintype.sum_option,enlarged,add_comm]
    refine congrArg (· + sheet p k a t M z) ?_
    exact finite_trace f (hN.symm ▸ dvd_mul_right _ _) hz
  intro u v W d hd hw z hz
  have hu := hf _ _ _ _ hd hw z hz
  rwa [he _ hz,he _ (raw_pos hd hz)] at hu
end GLPrime.Local
end
end

-- Local.Involution
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {r t : ℤ} [NeZero p]
def atkin (p M : ℕ) (r t : ℤ) (z : ℂ) :=
  ((r:ℂ)*p*z+t)/(p*(M*z+1))
lemma atkin_formula (p M : ℕ) (r t : ℤ) (z : ℂ) :
    atkin p M r t z = ((r:ℂ)*(p*z)+t)/(M*(p*z)+p) := by
  rw [atkin]
  congr 1 <;> ring
lemma atkin_pos (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im) :
    0 < (atkin p M r t z).im := by
  rw [atkin_formula]
  have hd : r*(p:ℤ)-t*M=1 := by rwa [mul_comm]
  simpa only [Int.cast_natCast] using raw_pos hd (dil_pos p hz)
lemma atkin_rule (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im)
    (hg : Rule M k (neb ψ) F) :
    F (atkin p M r t z) = ψ p * p^k * (M*z+1)^k * F (p*z) := by
  have hd : r*(p:ℤ)-t*M=1 := by rwa [mul_comm]
  have hc := hg _ _ _ _ hd dvd_rfl _ (dil_pos p hz)
  simp only [neb,Int.cast_natCast] at hc
  rw [atkin_formula,hc,show (M:ℂ)*(p*z)+p = p*(M*z+1) by ring,mul_pow]
  ring
omit [NeZero p] in
lemma atkin_sheet (h : (p:ℤ)*r-t*M=1) (a : ℕ → ℂ) (k : ℕ) (z : ℂ) :
    sheet p k a t M z = series a (atkin p M r t z) / (M*z+1)^k := by
  rw [sheet,entry,show 1+t*(M:ℤ)=r*p by linear_combination -h]
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_one,atkin]
lemma atkin_square (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im) :
    sheet p k a t M (atkin p M r t z) = ψ p * p^k * (M*z+1)^k * series a z := by
  let U := (p:ℤ)*r^2+t*M
  let V := t*(r+1)
  let W := (p:ℤ)*M*(r+1)
  let D := (M:ℤ)*t+p
  have hd : U*D-V*W = 1 := by
    unfold U V W D
    linear_combination ((p:ℤ)*r-t*M+1)*h
  have hw : (N:ℤ) ∣ W := by rw [hN,Nat.cast_mul];exact dvd_mul_right _ _
  have he : (D:ZMod M) = p := by simp [D,ZMod.natCast_self]
  have h₁ := lower_char f hχ hd hw hz
  rw [he] at h₁
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hn (y : ℂ) (hy : 0 < y.im) : (M:ℂ)*y+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=M) (by ring) hy
  have hv := hn z hz
  have hw' := hn _ (atkin_pos h hz)
  have h₂ : (M:ℂ)*atkin p M r t z + 1 = ((W:ℂ)*z+D)/(p*(M*z+1)) := by
    rw [atkin,eq_div_iff (mul_ne_zero hp hv),add_mul,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hp hv)]
    unfold W D
    push_cast
    ring
  have h₃ : atkin p M r t (atkin p M r t z) = ((U:ℂ)*z+V)/((W:ℂ)*z+D) := by
    rw [atkin,div_eq_div_iff (mul_ne_zero hp hw') (raw_ne hd hz),h₂,atkin]
    have hpv := mul_ne_zero hp hv
    apply mul_right_cancel₀ hpv
    rw [mul_right_comm (_ + _) _ _,add_mul,mul_assoc,div_mul_cancel₀ _ hpv,
      mul_assoc (_ + _) ((p:ℂ) * _),mul_assoc (p:ℂ),div_mul_cancel₀ _ hpv]
    unfold W D U V
    push_cast
    ring
  rw [atkin_sheet h,h₃,h₁,h₂,div_pow]
  have h₄ := raw_ne hd hz
  field_simp
  rw [mul_pow]
  ring
omit [NeZero p] in
lemma trace_dilate [Fact p.Prime] (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im) :
    ψ p * p^k * enlarged p M k a t (p*z) =
      p*a p*sheet p k a t M z + ψ p*p^k*series a z := by
  have e := atkin_rule h hz (enlarged_rule f hχ hN h)
  have hn : (M:ℂ)*z+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=M) (by ring) hz
  rw [enlarged,atkin_square f hχ hN h hz] at e
  rw [atkin_sheet h]
  apply mul_right_cancel₀ (pow_ne_zero k hn)
  rw [add_mul,mul_assoc _ (_ / _),div_mul_cancel₀ _ (pow_ne_zero k hn)]
  linear_combination -e
end GLPrime.Local
end
end

end Ogp01PrimeMassProof
