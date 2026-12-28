import Conjectures.Goldbach.Ogp01AnglesTypical.Book060Weights
import Conjectures.Goldbach.Ogp01AnglesTypical.Book061Projection
import Conjectures.Goldbach.Ogp01AnglesTypical.Book062Incline
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Priced.Sync
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} {ψ : DirichletCharacter ℂ q} {β : DirichletCharacter ℂ H}
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
abbrev Duo (q : ℕ) := DirichletCharacter ℂ q × DirichletCharacter ℂ q
structure Applies (ρ : DirichletCharacter ℂ f) (o : Side) (β : Duo H) (ψ : Duo q) : Prop where
  left : Applicable β.1 q
  right : Applicable β.2 q
  eqn : ∀ n : ℕ, n.Coprime base →
    combine (β.2,ψ.2) n = combine (β.1,ψ.1) n * Crossing.across ρ o n
structure Sync (ρ : DirichletCharacter ℂ f) (o : Side) (i : PartLevel) (δ : Divisor)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (β : Duo H) (ψ : Duo q) : Prop where
  split : Split i δ θ β.1 ψ.1
  applies : Applies ρ o β ψ
lemma product_val (β ζ : DirichletCharacter ℂ H) (ψ ω : DirichletCharacter ℂ q) (n : ℕ) :
    combine (β*ζ,ψ*ω) n = combine (β,ψ) n * combine (ζ,ω) n := by
  simp only [combine_nat,MulChar.mul_apply]
  ring
lemma sync [NeZero H] [NeZero q] (hs : Split i δ θ β ψ)
    (hf : f ∣ base) (ρ : DirichletCharacter ℂ f) (o : Side) :
    ∃ (β' : DirichletCharacter ℂ H) (ψ' : DirichletCharacter ℂ q),
      Sync ρ o i δ θ (β,β') (ψ,ψ') := by
  have ha := hs.applies
  by_cases ho : o.isSome
  · exact ⟨β,ψ,hs,ha,ha,fun n hn => by simp [Crossing.across,ho]⟩
  have hd : f^2 ∣ H*q := (pow_dvd_pow_of_dvd hf 2).trans hs.alloc.full
  have hd' := (dvd_pow_self _ two_ne_zero).trans hd
  obtain ⟨⟨ζ,ω⟩,he⟩ := (combine_bijective hs.alloc.away).surjective (ρ.changeLevel hd')
  have hb : ζ.conductor^2 ∣ H :=
    ((hs.alloc.away.of_dvd_left ζ.conductor_dvd_level).pow_left 2).dvd_of_dvd_mul_right
      ((pow_dvd_pow_of_dvd (high_conductor hs.alloc he) 2).trans hd)
  refine ⟨β*ζ,ψ*ω,hs,ha,⟨hs.alloc,ha.away,high_twist hs.prim hb⟩,fun n hn => ?_⟩
  have h : n.Coprime (H*q) := (ha.away n hn).mul_right (low_coprime hs.alloc hn)
  simp only [product_val,he,Crossing.across,ho,Bool.false_eq_true,↓reduceIte]
  congr 1
  simpa using changeLevel_eq_cast_of_dvd' ρ hd' h.isCoprime
theorem synchronized (hf : f ∣ base) (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) :
    ∃ H q : ℕ, 0 < H ∧ 0 < q ∧ ∃ (β : Duo H) (ψ : Duo q), Sync ρ o i δ θ β ψ := by
  obtain ⟨H,q,hH,hq,β,ψ,hs⟩ := Ramified.split θ
  have : NeZero H := ⟨hH.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨β',ψ',ht⟩ := sync hs hf ρ o
  exact ⟨H,q,hH,hq,(β,β'),(ψ,ψ'),ht⟩
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Cross
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Quadrature (pick)
open Paired (sign color)
variable {γ : DirichletCharacter ℂ v} {ε₀ : ℂ}
def angles (γ : DirichletCharacter ℂ v) (β : Duo H) (ψ : Duo q) : Duplex.Angles :=
  (!Residual.archChoice (combine (γ,β.1)) ψ.1,
    !Residual.archChoice (combine (γ,β.2)) ψ.2)
def fare (β : Duo H) (ψ : Duo q) (R : ℕ) [NeZero R] (j : Duplex.Angles) :=
  conj (steady β.1 ψ.1 (q^3) R * unitAt j.1) * (steady β.2 ψ.2 (q^3) R * unitAt j.2)
lemma unit_cancel {z : ℂ} (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm,mul_conj,normSq_eq_norm_sq,h]
  simp
lemma Applies.weight (ha : Applies ρ o β ψ) (hρ : Mark ρ) (hf : f ∣ base)
    (hc : v.Coprime base) :
    along ρ o v * (conj (combine (β.1,ψ.1) v ^3) * combine (β.2,ψ.2) v ^3) = ρ v := by
  rw [ha.eqn v hc,mul_pow,mul_comm (combine _ v ^3),mul_left_comm (conj _),
    unit_cancel (by rw [norm_pow,norm_at _ ((ha.left.away v hc).mul_right
      (low_coprime ha.left.allocation hc)),one_pow]),mul_one]
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_right hf)
  cases o <;> simp [along,Crossing.across,pow_succ _ 2,hρ.square hu]
lemma cross_aux (A B C D F G H z t : ℂ) (hA : ‖A‖ = 1)
    (h : t * (conj D * F) = z) :
    t * (conj (A*B*(D*conj G)) * (A*C*(F*conj H))) =
      z * (conj B * C) * (conj H * G) := by
  rw [← h]
  simp only [map_mul,starRingEnd_self_apply]
  linear_combination (t * conj D * F * conj B * C * conj H * G) * (unit_cancel hA)
variable [NeZero v] [NeZero R]
set_option maxHeartbeats 600000 in
lemma Applies.cross (ha : Applies ρ o β ψ) (hρ : Mark ρ) (hf : f ∣ base)
    (hc : v.Coprime base) (hg : γ.IsPrimitive) (hε : ‖ε₀‖ = 1)
    (hu : (v*H).Coprime (q^3*R)) (neg : Bool) (m n : ℕ) :
    along ρ o v * pick neg m n γ *
      (conj (toll ε₀ ψ.1 (q^3) R (combine (γ,β.1))) *
        toll ε₀ ψ.2 (q^3) R (combine (γ,β.2))) =
      ρ v * fare β ψ R (angles γ β ψ) *
        pick neg (m*ψ.2.conductor) (n*ψ.1.conductor) γ := by
  have hv := ha.left.away v hc
  have hq := (low_coprime ha.left.allocation hc).mul_left ha.left.allocation.away
  rw [mul_right_comm (along _ _ _) (pick _ _ _ _),
    separate ε₀ ha.left.primitive hg hv hq hu,
    separate ε₀ ha.right.primitive hg hv hq hu,
    cross_aux _ _ _ _ _ _ _ _ _ (variablePhase_norm hε hg hv
      (hu.of_dvd_left (dvd_mul_right _ _))) (ha.weight hρ hf hc)]
  simp only [fare,angles,pick,color,Nat.cast_mul,map_mul]
  ring
end GLPrime.Eisen.Higher.Priced
end
end

-- Priced.Parity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Priced
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Quadrature (pick)
open Paired (sign color)
variable {γ : DirichletCharacter ℂ v} {ε₀ : ℂ}
def pickAngle (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q) (j : Bool) :=
  !decide ((if j then -1 else 1) * combine (β,ψ.primitiveCharacter) (-1) = 1)
def pairAngle (β : Duo H) (ψ : Duo q) (j : Bool) : Duplex.Angles :=
  (pickAngle β.1 ψ.1 j,pickAngle β.2 ψ.2 j)
def share (neg j s : Bool) : ℂ :=
  if neg = s then 1/2 else (if j then -1 else 1)/2
lemma share_le (neg j s : Bool) : ‖share neg j s‖ ≤ 1 := by
  unfold share
  split_ifs <;> norm_num
lemma angle_value (γ : DirichletCharacter ℂ v) (β : Duo H) (ψ : Duo q)
    (j : Bool) (h : γ (-1) = if j then -1 else 1) :
    angles γ β ψ = pairAngle β ψ j := by
  simp only [angles,pairAngle,pickAngle,Ramified.arch,h]
theorem resolve (γ : DirichletCharacter ℂ v) (β : Duo H) (ψ : Duo q)
    (neg : Bool) (m n : ℕ) (F : Duplex.Angles → ℂ) :
    pick neg m n γ * F (angles γ β ψ) =
      ∑ j : Bool, ∑ s : Bool, share neg j s * (pick s m n γ * F (pairAngle β ψ j)) := by
  rcases γ.even_or_odd with h|h
  · rw [angle_value γ β ψ false h]
    cases neg <;> simp [share,pick,sign,show γ (-1) = 1 from h] <;> ring
  rw [angle_value γ β ψ true h]
  cases neg <;> simp [share,pick,sign,show γ (-1) = -1 from h] <;> ring
end GLPrime.Eisen.Higher.Priced
end
end

-- Bilateral.Disk
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Bilateral
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
open Duplex (dualSpectrum dualCut dual_meas synth_dual integrated_dual)
open Midpoint (lower centered middle center_cont center_int center_bound cutoff_norm
  volumeRatio volume_nn lower_meas)
open Oriented (Mode cutGap sliced flipGap gate_edge ret ret_meas ret_primitive reflected_int
  cutGap_load decay_bound)
def disk (j : Duplex.Angles) (v p : Pair) :=
  conj (centered (mult j.1) v.1 p.1) * centered (mult j.2) v.2 p.2
lemma disk_cont (j : Duplex.Angles) (v : Pair) : Continuous (disk j v) :=
  ((center_cont (mult_strip j.1) _).comp continuous_fst).star.mul
    ((center_cont (mult_strip j.2) _).comp continuous_snd)
lemma disk_int (j : Duplex.Angles) (v : Pair) : Integrable (disk j v) := by
  rw [Measure.volume_eq_prod]
  refine ((center_int (mult_strip j.1) v.1).norm.mul_prod
    (center_int (mult_strip j.2) v.2).norm).mono' (disk_cont j v).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [disk,norm_mul,norm_conj]
theorem synth_disk (j : Duplex.Angles) (v : Pair) (x y : ℝ) :
    synth (disk j v) x y = E (x+y) * synth (dualCut j v) x y := by
  rw [synth_dual,middle,middle,← integral_conj,
    ← integral_prod_mul,← integral_const_mul,synth,Measure.volume_eq_prod]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [disk,liftPair,liftWave,liftWave,map_mul,map_mul,E_add,E,E,conj_ofReal]
  ring
theorem disk_bound (j : Duplex.Angles) (v p : Pair) :
    ‖disk j v p‖ ≤ ‖doubleGauss (p-v)‖ := by
  rw [disk,doubleGauss,norm_mul,norm_mul,norm_conj,norm_conj]
  exact mul_le_mul (center_bound _ _ _) (center_bound _ _ _) (norm_nonneg _) (norm_nonneg _)
lemma orbit_disk (j : Duplex.Angles) (v : Pair) (k : Signal) (x y : ℝ) :
    addUp (orbit (disk j v) (lower k)) x y =
      E (x+y) * addUp (orbit (dualCut j v) k) x y := by
  simp only [addUp,← integral_const_mul,orbit,lower,synth_disk]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [mul_mul_mul_comm,← E_add,show -(p.1+p.2)+(x+p.1+(y+p.2))=x+y by ring]
theorem same_cut (hk : Load k) (hl : Load (lower k)) (j : Duplex.Angles) (v : Pair) (x y : ℝ) :
    synth (fun p => disk j v p * Spectral.read (lower k) p) x y =
    E (x+y) * synth (cut (dualSpectrum k j) v) x y := by
  rw [← orbit_value (disk_cont _ _).measurable (disk_int _ _) hl,orbit_disk,
    integrated_dual j hk]
end GLPrime.Eisen.Higher.Bilateral
end
end

-- Bilateral.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Bilateral
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
open Duplex (dualSpectrum dualCut dual_meas synth_dual integrated_dual)
open Midpoint (lower centered middle center_cont center_int center_bound cutoff_norm
  volumeRatio volume_nn lower_meas)
open Oriented (Mode cutGap sliced flipGap gate_edge ret ret_meas ret_primitive reflected_int
  cutGap_load decay_bound)
theorem family_est (hk : Load k) (hl : Load (lower k))
    (hi : Integrable (Spectral.read (lower k))) (j : Duplex.Angles) (v : Pair) (x y : ℝ) :
    ‖family (dualSpectrum k j) v x y‖ ≤ ∫ p, ‖cut (Spectral.read (lower k)) v p‖ := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (x+y))
  rw [family,mul_comm,← E_norm,← norm_mul,← same_cut hk hl,synth]
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le
    ((single_cut (read_meas hl.meas) hi v).norm.mul_const _)
  filter_upwards with p
  rw [norm_mul,lift_norm,cut,norm_mul,norm_mul,E_norm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (disk_bound j v p) (norm_nonneg (Spectral.read (lower k) p))) (Real.exp_pos (x+y)).le
theorem synth_est (hk : Load k) (hl : Load (lower k))
    (hi : Integrable (Spectral.read (lower k))) (j : Duplex.Angles) (hj : Integrable (dualSpectrum k j))
    (x y : ℝ) :
    ‖jac * synth (dualSpectrum k j) x y‖ ≤ volumeRatio * ∫ p, ‖Spectral.read (lower k) p‖ := by
  have h : ‖addUp (family (dualSpectrum k j)) x y‖ ≤
      (∫ p, ‖doubleGauss p‖) * ∫ p, ‖Spectral.read (lower k) p‖ := by
    rw [← cutoff_norm (read_meas hl.meas) hi]
    exact norm_integral_le_of_norm_le
      (joint_cut (read_meas hl.meas) hi).norm.integral_prod_left
      (.of_forall fun v => family_est hk hl hi j v x y)
  rw [family_integral (dual_meas hk.meas _) hj,scaleBy,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos mass_pos] at h
  rw [norm_mul,volumeRatio,mul_assoc,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos mass_pos _)).mpr
    (by rw [mul_comm];exact h)) (norm_nonneg _)
end GLPrime.Eisen.Higher.Bilateral
end
end

-- Bilateral.Triangle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Bilateral
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
open Duplex (dualSpectrum dualCut dual_meas synth_dual integrated_dual)
open Midpoint (lower centered middle center_cont center_int center_bound cutoff_norm
  volumeRatio volume_nn lower_meas)
open Oriented (Mode cutGap sliced flipGap gate_edge ret ret_meas ret_primitive reflected_int
  cutGap_load decay_bound)
def flatRead (n : Mode) (W : Test) (r : ℝ) (p : Pair) : Signal :=
  fun z => lower (cutGap n W r) z * liftPair p z
theorem flat_meas (hw : Fast W) (n : Mode) (r : ℝ) (p : Pair) :
    Measurable (flatRead n W r p) :=
  (lower_meas (Oriented.across hw n r).measurable).mul (lift_meas measurable_const measurable_id)
theorem flat_pull (n : Mode) (W : Test) (r : ℝ) (p : Pair) :
    flatRead n W r p ∘ triangle r =
      mode (sliced n W 0 0 0 r) (horizontal false p) (GapAnalysis.vertical false r p) := by
  funext z
  have he := lift_triangle false r p z
  simp only [orient,direction,Bool.false_eq_true,ite_false,one_mul] at he
  rw [Function.comp_apply,flatRead,lower,he]
  simp only [mode,cutGap,Spectral.trace,flipGap,sliced,term,gate_edge,
    triangle,pow_zero,mul_one,zero_mul,E_zero,one_mul]
  have hh : E (-(z.1+edge r z.1 z.2))*E (z.1+edge r z.1 z.2) = 1 := by
    rw [← E_add,neg_add_cancel,E_zero]
  linear_combination Oriented.gate n z.2 * complementary n.neg W r z.1 (edge r z.1 z.2) * wave (horizontal false p) z.1 *
    wave (GapAnalysis.vertical false r p) z.2 * hh
theorem flat_int (hw : Fast W) (n : Mode) (r : ℝ) (p : Pair) :
    Integrable (flatRead n W r p ∘ triangle r) := by
  rw [flat_pull]
  exact (Oriented.covered hw n (show |(0:ℝ)| ≤ 1 by simp) (i:=0) (j:=0)
    (by decide)).choose_spec.mode_int _ _ _
theorem flat_load (hw : Fast W) (n : Mode) (r : ℝ) : Load (lower (cutGap n W r)) := by
  refine ⟨lower_meas (Oriented.across hw n r).measurable,?_⟩
  have ht := (triangle_int (flat_meas hw n r 0) r (flat_int hw n r 0)).norm
  simp only [flatRead,norm_mul,lift_norm] at ht
  exact ht
theorem flat_formula (hw : Fast W) (n : Mode) (r : ℝ) (p : Pair) :
    Spectral.read (lower (cutGap n W r)) p = E r *
      four (sliced n W 0 0 0 r) (horizontal false p) (GapAnalysis.vertical false r p) := by
  have he := triangle_integral (flat_meas hw n r p) r (flat_int hw n r p)
  have hh := flat_pull n W r p
  exact he.trans (congrArg (E r * ·) (integral_congr_ae (.of_forall (fun z => congrFun hh z))))
end GLPrime.Eisen.Higher.Bilateral
end
end

-- Bilateral.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Bilateral
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
open Duplex (dualSpectrum dualCut dual_meas synth_dual integrated_dual)
open Midpoint (lower centered middle center_cont center_int center_bound cutoff_norm
  volumeRatio volume_nn lower_meas)
open Oriented (Mode cutGap sliced flipGap gate_edge ret ret_meas ret_primitive reflected_int
  cutGap_load decay_bound)
lemma flat_cost (h : Good 10 W) (n : Mode) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r p,
    ‖Spectral.read (lower (cutGap n W r)) p‖ ≤ C * (Real.exp r * weight r) * surface r p := by
  obtain ⟨A,hA,hp⟩ := Oriented.decay_both h n (show |(0:ℝ)| ≤ 1 by simp)
  refine ⟨4*A,by positivity,fun r p => ?_⟩
  rw [flat_formula h.fast,norm_mul,E_norm,← div_le_iff₀ (surface_pos _ _),div_eq_mul_inv]
  have hc := band_cover (horizontal false p) (GapAnalysis.vertical false r p)
  rw [surface_eq] at hc
  have hc' := hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (band_one _ _) (by decide : (4:ℕ) ≤ 10)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hc' (mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _))).trans ?_
  have hw := mul_le_mul_of_nonneg_left (hp r (horizontal false p) (GapAnalysis.vertical false r p))
    (show 0 ≤ 4*Real.exp r by positivity)
  refine (le_of_eq ?_).trans (hw.trans_eq ?_) <;> ring
lemma flat_est (h : Good 10 W) (n : Mode) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r,
      Integrable (Spectral.read (lower (cutGap n W r))) ∧
      (∫ p, ‖Spectral.read (lower (cutGap n W r)) p‖) ≤ C * weight r := by
  obtain ⟨A,hA,hp⟩ := flat_cost h n
  refine ⟨A*area,mul_nonneg hA area_nonneg,fun r => ?_⟩
  have hm := read_meas (flat_load h.fast n r).meas
  have hi := ((surface_int r).const_mul (A*(Real.exp r*weight r))).mono'
    hm.aestronglyMeasurable (.of_forall (hp r))
  refine ⟨hi,(integral_mono hi.norm ((surface_int r).const_mul _) (hp r)).trans_eq ?_⟩
  rw [integral_const_mul,surface_integral,Real.exp_neg]
  field_simp
theorem uniform (h : Good 10 W) (n : Mode) (j : Duplex.Angles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r x y,
      ‖ret n W j r x y‖ ≤ C*Real.exp (-8*max r 0) := by
  obtain ⟨C,hC,hb⟩ := flat_est h n
  refine ⟨volumeRatio*C,mul_nonneg volume_nn hC,fun r x y => ?_⟩
  have he := synth_est (k:=cutGap n W r) (cutGap_load h.fast n false r)
    (flat_load h.fast n r) (hb r).1 j (reflected_int h n r j) (x+3*r) (y+3*r)
  exact he.trans ((mul_le_mul_of_nonneg_left (hb r).2 volume_nn).trans_eq
    (mul_assoc _ _ _).symm)
end GLPrime.Eisen.Higher.Bilateral
end
end

-- Bilateral.Interpolate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Bilateral
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
open Duplex (dualSpectrum dualCut dual_meas synth_dual integrated_dual)
open Midpoint (lower centered middle center_cont center_int center_bound cutoff_norm
  volumeRatio volume_nn lower_meas)
open Oriented (Mode cutGap sliced flipGap gate_edge ret ret_meas ret_primitive reflected_int
  cutGap_load decay_bound)
lemma intermediate (hw : Good 10 W) (n : Mode) (j : Duplex.Angles) {σ : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s t, ‖ret n W j r s t‖ ≤ C * Real.exp (σ*(s+t)-2*max r 0) := by
  obtain ⟨A,hA,ha⟩ := decay_bound hw n j
  obtain ⟨B,hB,hb⟩ := uniform hw n j
  refine ⟨A+B,by positivity,fun r s t => ?_⟩
  rcases le_total (s+t) 0 with h|h
  · refine (ha _ _ _).trans (mul_le_mul (le_add_of_nonneg_right hB)
      (Real.exp_le_exp.mpr (sub_le_sub_right ?_ _)) (Real.exp_pos _).le (by positivity))
    simpa using mul_le_mul_of_nonpos_right hs' h
  refine (hb _ _ _).trans (mul_le_mul (le_add_of_nonneg_left hA)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
  linarith [mul_nonneg hs h,le_max_right r 0]
theorem derivative (hw : Good 11 W) (n : Mode) (j : Duplex.Angles) {σ η : ℝ}
    (hs : 0 ≤ σ) (hs' : σ ≤ 1) (he : 0 < η) (he' : η < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, ∃ g,
      Tail (fun r => ret n W j r s t) g ∧ Integrable (tilted η g) ∧
      (∫ r, tilted η g r) ≤ C*Real.exp (σ*(s+t)) := by
  obtain ⟨hf,U,S,T,hd,hu,hs₁,ht⟩ := hw
  have h' : Good 10 (directionTest U S T) := hu.combine hs₁ ht _ _ _
  obtain ⟨B,hb,hg⟩ := intermediate h' n j hs hs'
  let D := ret n (directionTest U S T) j
  let M := ∫ r, GapAnalysis.envelope η r
  have hm : 0 ≤ M := integral_nonneg fun r => (Real.exp_pos _).le
  have hi (s t : ℝ) {a : ℝ} (hy : 0<a) (hy' : a<2) :
      Integrable (tilted a (fun r => D r s t)) ∧
        (∫ r, tilted a (fun r => D r s t) r) ≤
          B * (∫ r, GapAnalysis.envelope a r) * Real.exp (σ*(s+t)) := by
    simpa only [add_sub_cancel_left] using cost_bound (g:=fun z r => D r s (z-s)) (θ:=σ) (C:=B)
      (fun z => ret_meas h'.fast n j s (z-s)) (fun z r => by
        simpa only [add_sub_cancel] using hg r s (z-s)) hy hy' (s+t)
  refine ⟨B*M,by positivity,fun s t => ⟨fun r => D r s t,?_,hi s t he he'⟩⟩
  refine ⟨ret_meas h'.fast n j s t,
    (hi s t (by norm_num : (0:ℝ)<1) (by norm_num)).1,fun r => ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact ret_primitive hd hf h' n j s t r
end GLPrime.Eisen.Higher.Bilateral
end
end

-- Quiet.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quiet
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quadrature
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
open Oriented (Mode ret)
variable {W : Test}
lemma total_bound {L g : ℝ → ℂ} (hl : Limited w)
    (hw : ∀ x, ‖prefixOf w (count x)‖ ≤ C * Real.exp (η*x))
    (h : Tail L g) (hi : Integrable (tilted η g)) (q : ℝ) :
    ‖total w L q‖ ≤ C * Real.exp (η*q) * ∫ r, tilted η g r := by
  rw [total,(hl.counted h q).tsum_eq,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun r => ?_)
  rw [stepAt,norm_mul,tilted,← mul_assoc,mul_assoc C,← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
theorem direct (h : Good 11 W) (n : Mode) (j : Duplex.Angles)
    (U : ℕ) [NeZero U] (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hε : 0 < ε) (hη : 2*ε < η) (hη' : η < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℕ → ℂ), NullWeight U w →
      ∀ e m k : ℕ, 0 < e → 0 < m → 0 < k → ∀ sign : Bool,
      ∀ q s t : ℝ,
      let F := fun r => ret n W j r s t
      let K := orbitWeight w e m k sign
      ‖total K F q‖ ≤
        C * Real.exp (ε*(Real.log e+Real.log m+Real.log k)+η*q+σ*(s+t)) := by
  obtain ⟨A,hA,ha⟩ := Bilateral.derivative h n j hs hs' (show 0<η by linarith) hη'
  obtain ⟨B,hB,hb⟩ := savings U hε hη
  refine ⟨B*A,by positivity,fun w hw e m k he hm hk sign q s t => ?_⟩
  obtain ⟨g,hg,hi,hg'⟩ := ha s t
  refine (total_bound (limited he hw.le m k sign)
    (hb w hw e m k he hm hk sign) hg hi q).trans ?_
  refine (mul_le_mul_of_nonneg_left hg' (by positivity)).trans_eq ?_
  rw [Real.exp_add,Real.exp_add]
  ring
end GLPrime.Eisen.Higher.Quiet
end
end

-- Coupled.Surface
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
def surface (neg : Mode) (W : Test) (j₀ : Duplex.Angles) (sg : Bool) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq × Seq) (a b t : ℝ) (p : Indices) (v : ℕ) :=
  orbitWeight w e (m*p.2) (n*p.1) sg v * Sampling.summand g.1 g.2 a b (ret neg W j₀ (Real.log v-t)) p
def integral (neg : Mode) (W : Test) (j₀ : Duplex.Angles) (sg : Bool) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq × Seq) (a b t : ℝ) (p : Indices) :=
  massAt g.1 g.2 p * total (orbitWeight w e (m*p.2) (n*p.1) sg)
    (fun r => ret neg W j₀ r (a-Real.log p.1) (b-Real.log p.2)) t
lemma shape (hw : Good 10 W) (neg : Mode) (j₀ : Duplex.Angles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (v : ℕ), Sampling.Grade 1 (C*Real.exp (2*t)*Weyl.fade 2 v)
      (ret neg W j₀ (Real.log v-t)) := by
  obtain ⟨C,hC,h⟩ := Bilateral.intermediate (Λ:=Λ) hw neg j₀ (by norm_num : (0:ℝ) ≤ 1) le_rfl
  refine ⟨C,hC,fun t v s r => (h _ _ _).trans ?_⟩
  rw [Weyl.fade,mul_assoc C,mul_assoc C,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [le_max_left (Real.log (v:ℝ)-t) (0:ℝ)])) hC
theorem surface_sum (hw : Good 10 W) (he : 0 < e) (hl : Limited w)
    (hg : FiniteAt 1 g.1 ∧ FiniteAt 1 g.2) (neg : Mode) (j₀ : Duplex.Angles) (sg : Bool) (m n : ℕ) (a b t : ℝ) :
    Summable (Function.uncurry (surface neg W j₀ sg w e m n g a b t)) := by
  obtain ⟨C,hC,h⟩ := shape (Λ:=Λ) hw neg j₀
  have hp : ∀ p, 0 ≤ tariff 1 g.1 g.2 p := fun _ =>
    mul_nonneg (Sampling.expense_nn ..) (Sampling.expense_nn ..)
  have hv := (tariff_sum hg.1 hg.2).summable.mul_of_nonneg (fade_sum (by norm_num : (1:ℝ)<2))
    hp (fun v => fade_nn _ _)
  refine Summable.of_norm_bounded (hv.mul_left (C*Real.exp (2*t)*Real.exp (1*(a+b)))) ?_
  rintro ⟨p,v⟩
  rw [Function.uncurry_apply_pair,surface,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (limited he hl _ _ sg v)).trans
    ((Sampling.point_cost (h t v) g.1 g.2 a b p).trans_eq ?_)
  dsimp
  ring
lemma surface_integral (hw : Good 10 W) (he : 0 < e) (hl : Limited w)
    (hg : FiniteAt 1 g.1 ∧ FiniteAt 1 g.2) (neg : Mode) (j₀ : Duplex.Angles) (sg : Bool) (m n : ℕ) (a b t : ℝ) (p : Indices) :
    HasSum (surface neg W j₀ sg w e m n g a b t p)
      (integral neg W j₀ sg w e m n g a b t p) := by
  have hs : Summable (surface neg W j₀ sg w e m n g a b t p) := (surface_sum (Λ:=Λ) hw he hl hg neg j₀ sg m n a b t).prod_factor p
  convert hs.hasSum using 1
  unfold integral total
  rw [← tsum_mul_left]
  refine tsum_congr fun v => ?_
  by_cases hv : v = 0
  · simp [readings,surface,orbitWeight,Quadrature.kernel,hv]
  simp only [readings,ite_eq_left hv,Function.uncurry_apply_pair,surface,Sampling.summand]
  ring
def row (neg : Mode) (W : Test) (j₀ : Duplex.Angles) (sg : Bool) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq × Seq) (a b t : ℝ) (v : ℕ) :=
  ∑' p, surface neg W j₀ sg w e m n g a b t p v
def plane (neg : Mode) (W : Test) (j₀ : Duplex.Angles) (sg : Bool) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq × Seq) (a b t : ℝ) :=
  ∑' p, integral neg W j₀ sg w e m n g a b t p
theorem switch (hw : Good 10 W) (he : 0 < e) (hl : Limited w)
    (hg : FiniteAt 1 g.1 ∧ FiniteAt 1 g.2) (neg : Mode) (j₀ : Duplex.Angles) (sg : Bool) (m n : ℕ) (a b t : ℝ) :
    Summable (integral neg W j₀ sg w e m n g a b t) ∧
    HasSum (row neg W j₀ sg w e m n g a b t) (plane neg W j₀ sg w e m n g a b t) := by
  have hs := surface_sum (Λ:=Λ) hw he hl hg neg j₀ sg m n a b t
  have hh := hs.hasSum.prod_fiberwise
    (surface_integral (Λ:=Λ) hw he hl hg neg j₀ sg m n a b t)
  refine ⟨hh.summable,?_⟩
  unfold plane
  rw [hh.tsum_eq]
  exact (Equiv.prodComm ℕ Indices).hasSum_iff.mpr hs.hasSum |>.prod_fiberwise
    fun v => (hs.prod_symm.prod_factor v).hasSum
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Read
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
lemma reverse_pick (γ : DirichletCharacter ℂ v) (β : Duo H) (g : Seq × Seq)
    (neg : Bool) (m n : ℕ) (p : Indices) :
    pick neg m n γ * massAt (tw (combine (γ,β.1))⁻¹ g.1) (tw (combine (γ,β.2))⁻¹ g.2) p =
    pick neg (m*p.2) (n*p.1) γ * massAt (tw β.1⁻¹ g.1) (tw β.2⁻¹ g.2) p := by
  have h (n : ℕ) : γ⁻¹ n = conj (γ n) := (MulChar.star_apply' γ n).symm
  simp only [pick,color,massAt,Sampling.adjusted,tw,Residual.combine_inv,combine_nat,Nat.cast_mul,
    map_mul,h,starRingEnd_apply,star_star]
  ring
set_option maxHeartbeats 600000 in
theorem read_row [NeZero v] (hw : Good 10 W) (he : 0 < e)
    (hg : Right g.1 ∧ Right g.2) (β : Duo H) (neg : Mode) (j₀ : Duplex.Angles) (sg : Bool)
    (w : ℕ → ℂ) (m n : ℕ) (a b t : ℝ) :
    row neg W j₀ sg w e m n (tw β.1⁻¹ g.1,tw β.2⁻¹ g.2) a b t v =
      normal e v * w v * ∑ χ ∈ primitive v, pick sg m n χ *
        two (tw (combine (χ,β.1))⁻¹ g.1) (tw (combine (χ,β.2))⁻¹ g.2) a b
          (ret neg W j₀ (Real.log v-t)) := by
  obtain ⟨C,_,h⟩ := shape (Λ:=Λ) hw neg j₀
  have hs := hasSum_sum (s:=primitive v) fun χ _ =>
    (two_sum (h t v) (variable_right (combine (χ,β.1))⁻¹ hg.1).finite
      (variable_right (combine (χ,β.2))⁻¹ hg.2).finite a b).mul_left (pick sg m n χ)
  unfold row
  rw [← hs.tsum_eq,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [surface,Quadrature.identity he,Ramified.normal,mul_assoc,Finset.sum_mul]
  apply congrArg (fun z => ((e.totient:ℂ)/(↑(e*v).totient:ℂ))*w v*z)
  refine sum_congr rfl fun χ _ => ?_
  rw [Sampling.summand,Sampling.summand,← mul_assoc,← mul_assoc,reverse_pick]
lemma row_zero (neg : Mode) (j₀ : Duplex.Angles) (sg : Bool) (W : Test) (w : ℕ → ℂ) (e m n : ℕ)
    (g : Seq × Seq) (a b t : ℝ) :
    row neg W j₀ sg w e m n g a b t 0 = 0 := by
  simp [row,surface,orbitWeight,Quadrature.kernel]
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Exponent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
def height (ε η σ : ℝ) (e m n : ℕ) (a b t : ℝ) :=
  ε*(Real.log e+Real.log m+Real.log n)+η*t+σ*(a+b)
lemma exponent (hm : 0 < m) (hn : 0 < n) (g : Seq × Seq) (hz : g.1 0=0 ∧ g.2 0=0)
    (ε η σ : ℝ) (e : ℕ) (a b t : ℝ) (p : Indices) :
    ‖massAt g.1 g.2 p‖ * Real.exp (height ε η σ e (m*p.2) (n*p.1)
      (a-Real.log p.1) (b-Real.log p.2) t) =
    Real.exp (height ε η σ e m n a b t) * tariff (σ-ε) g.1 g.2 p := by
  by_cases h₁ : p.1=0
  · simp [massAt,Sampling.adjusted,tariff,Sampling.expense,h₁,hz.1,hz.2]
  by_cases h₂ : p.2=0
  · simp [massAt,Sampling.adjusted,tariff,Sampling.expense,h₂,hz.1,hz.2]
  have he : height ε η σ e (m*p.2) (n*p.1) (a-Real.log p.1) (b-Real.log p.2) t =
      height ε η σ e m n a b t + (σ-ε)*(0-Real.log p.1+(0-Real.log p.2)) := by
    simp only [height,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr h₂),
      Real.log_mul (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr h₁)]
    ring
  rw [he,Real.exp_add,mul_left_comm,Sampling.scaling]
  simp
def Comparison (neg : Mode) (j₀ : Duplex.Angles) (W : Test) (U : ℕ) (ε η σ C : ℝ) :=
  ∀ (w : ℕ → ℂ), NullWeight U w → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ sg : Bool,
  ∀ t a b : ℝ, let F := fun r => ret neg W j₀ r a b
               let K := orbitWeight w e m n sg
               ‖total K F t‖ ≤
                 C * Real.exp (height ε η σ e m n a b t)
theorem integrate_bound (hc : Comparison neg j₀ W U ε η σ C)
    (he : 0 < e) (hm : 0 < m) (hn : 0 < n) (hl : NullWeight U w) (hz : g.1 0=0 ∧ g.2 0=0)
    (sg : Bool) (a b t : ℝ) (p : Indices) :
    ‖integral neg W j₀ sg w e m n g a b t p‖ ≤
      (C * Real.exp (height ε η σ e m n a b t)) * tariff (σ-ε) g.1 g.2 p := by
  rw [integral,norm_mul]
  rw [mul_assoc C,← exponent hm hn g hz,mul_left_comm C]
  by_cases h₁ : p.1=0
  · simp [massAt,Sampling.adjusted,h₁,hz.1,hz.2]
  by_cases h₂ : p.2=0
  · simp [massAt,Sampling.adjusted,h₂,hz.1,hz.2]
  exact mul_le_mul_of_nonneg_left
    (hc w hl _ _ _ he (mul_pos hm (Nat.pos_of_ne_zero h₂)) (mul_pos hn (Nat.pos_of_ne_zero h₁))
      sg _ _ _) (norm_nonneg _)
theorem compare_plane (hw : Good 10 W) (hc : Comparison (Λ:=Λ) neg j₀ W U ε η σ C)
    (he : 0 < e) (hm : 0 < m) (hn : 0 < n) (hl : NullWeight U w)
    (hz : g.1 0=0 ∧ g.2 0=0) (hr : FiniteAt 1 g.1 ∧ FiniteAt 1 g.2) (hg : FiniteAt (σ-ε) g.1 ∧ FiniteAt (σ-ε) g.2)
    (sg : Bool) (a b t : ℝ) :
    ‖plane neg W j₀ sg w e m n g a b t‖ ≤
      C * (Sampling.size (σ-ε) g.1 * Sampling.size (σ-ε) g.2) * Real.exp (height ε η σ e m n a b t) := by
  rw [plane,mul_right_comm C]
  exact tsum_of_norm_bounded ((tariff_sum hg.1 hg.2).mul_left _)
    (integrate_bound hc he hm hn hl hz sg a b t)
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Reflect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Sampling (Action Turn adjusted atomic)
open Oriented (flipGap cutGap cutGap_modes)
variable {f₁ f₂ g₁ g₂ : Seq} {ω₁ ω₂ : ℂ} {j₁ j₂ : Bool}
lemma reads {φ ψ : ℂ → ℂ} (hφ : Strip φ) (hψ : Strip ψ)
    (hf : Right f₁) (hg : Right f₂) (a b : ℝ) (v z : Pair) :
    two f₁ f₂ a b (beams φ ψ z.1 v.1 z.2 v.2) =
      conj (sumAt φ f₁ (a+z.1) v.1) * sumAt ψ f₂ (b+z.2) v.2 := by
  have hh := Voronoi.hermitian_sum (sumAt_summable hφ hf.zero hf.sum (a+z.1) v.1).hasSum
    (sumAt_summable hψ hg.zero hg.sum (b+z.2) v.2).hasSum
  symm
  refine HasSum.tsum_eq (hh.congr_fun fun p => ?_) |>.symm
  dsimp only [massAt,adjusted,beams,sample]
  rw [show a-Real.log p.1+z.1 = a+z.1-Real.log p.1 by ring,
    show b-Real.log p.2+z.2 = b+z.2-Real.log p.2 by ring]
  simp only [map_mul]
  ring
lemma average_eq (z : ℂ) : Weyl.average z z z z = z := by rw [Weyl.average];ring
theorem reflect (hf : Right f₁) (hg : Right f₂) (hf' : Right g₁) (hg' : Right g₂)
    (h₁ : Turn j₁ ω₁ u f₁ g₁) (h₂ : Turn j₂ ω₂ s f₂ g₂)
    (hw : Good 10 W) (n : Mode) (a b r : ℝ) :
    two f₁ f₂ a b (flipGap n W r) =
      (conj ω₁ * ω₂) * two g₁ g₂ (u-a-3*r) (s-b-3*r) (ret n W (j₁,j₂) r) := by
  let A : Duplex.Circuit := ⟨_,fun _ _ F => (conj ω₁ * ω₂) * two g₁ g₂ (u-a) (s-b) F,
    fun _ => (j₁,j₂), hf.action hg a b,fun _ _ => (hf'.action hg' _ _).mul _⟩
  have he : A.law := by
    intro z v
    simp only [A,Duplex.Matches,average_eq,Duplex.cross]
    rw [reads one_strip one_strip hf hg,
      reads (mult_strip _) (mult_strip _) hf' hg',h₁,h₂,map_mul,
      Prod.fst_neg,Prod.snd_neg,Prod.fst_neg,Prod.snd_neg,← sub_eq_add_neg,← sub_eq_add_neg,
      ← sub_add_eq_sub_sub,← sub_add_eq_sub_sub,mul_mul_mul_comm]
  have ht := (cutGap_modes hw n r).matches (Oriented.across hw.fast n r) he
  simp only [A,Duplex.Matches,average_eq] at ht
  refine ht.trans ?_
  simp only [two,atomic,ret,Duplex.images,shiftBy,cutGap,show ∀ c d : ℝ, c-3*r-d+3*r=c-d
    by intros;ring]
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Route
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
def Permit (q H : ℕ) (z₀ : Bool) (v : ℕ) :=
  v.Coprime base ∧ Enabled (v*H) (q^3) (width z₀)
def weight (ρ : DirichletCharacter ℂ f) (q H : ℕ) (z₀ : Bool) (v : ℕ) : ℂ :=
  if Permit q H z₀ v then ρ v else 0
lemma Permit.away (ha : Allocation H q) (h : Permit q H z₀ v) :
    (v*H).Coprime (q^3*width z₀) := by
  rcases h with ⟨hc,⟨he,_⟩|⟨_,_,he⟩⟩
  · rw [he,mul_one]
    exact ((low_coprime ha hc).mul_left ha.away).pow_right _
  rw [he]
  exact Nat.coprime_one_left _
lemma Permit.prim [NeZero v] {β : DirichletCharacter ℂ H} (ha : Applicable β q)
    (hi : Permit q H z₀ v) (hg : γ ∈ primitive v) : (combine (γ,β)).IsPrimitive :=
  Residual.primitive_prod (ha.away v hi.1) (mem_filter.mp hg).2 ha.primitive
lemma exists_reg (ha : Allocation H q) (hv : 0 < v) (hc : v.Coprime base) :
    ∃ z₀, Permit q H z₀ v := by
  obtain ⟨i,hi⟩ := route_exists ha hv hc
  exact ⟨i.1,hi.1,hi.2.1⟩
lemma unique_reg {s t : Bool} (hi : Permit q H s v) (hj : Permit q H t v) : s = t := by
  have h := hi.2
  have h' := hj.2
  rcases h with ⟨h,h₂⟩|⟨h,_,h₂⟩ <;> rcases h' with ⟨k,k'⟩|⟨k,_,k'⟩
  all_goals first | omega | cases s <;> cases t <;> simp [width] at h k ⊢
lemma quiet (hρ : Mark ρ) (hf : f ∣ base) (H : ℕ) [NeZero H] (q : ℕ) [NeZero q] (z₀ : Bool) :
    NullWeight base (weight ρ q H z₀) := by
  have hl : Limited (weight ρ q H z₀) := by
    intro n
    unfold weight
    split
    · exact ρ.norm_le_one _
    simp
  cases z₀
  · have hn : ρ.changeLevel hf ≠ 1 :=
      fun h => hρ.nontrivial (changeLevel_injective hf (h.trans (map_one _).symm))
    refine Quiet.of_character _ hn hl (fun n hn' => ?_)
    have ht : 1 < n*H := hn'.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos _))
    rw [weight,Permit,Ramified.ev_enabled ht]
    by_cases hc : n.Coprime base
    · rw [if_pos (And.intro hc (show width false = 1 by rfl))]
      symm
      simpa using changeLevel_eq_cast_of_dvd' ρ hf hc.isCoprime
    have hu := mt (ZMod.isUnit_iff_coprime n base).mp hc
    simp [hc,MulChar.map_nonunit _ hu]
  refine ⟨hl,fun l h N => ?_⟩
  by_cases hN : N = 0
  · simp [Quadrature.prefixOf,hN,Ioc_self]; positivity
  rw [Quadrature.prefixOf,sum_eq_single 1]
  · exact (hl _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) base])
  · intro n hn hn'
    have h₁ : 1 < n := by have := (mem_Ioc.mp hn).1;omega
    have ht : 1 < l*n*H := h₁.trans_le ((Nat.le_mul_of_pos_left _ h).trans
      (Nat.le_mul_of_pos_right _ (NeZero.pos _)))
    rw [weight,Permit,Ramified.ev_enabled ht]
    simp [width]
  intro hn
  exact False.elim (hn (mem_Ioc.mpr ⟨Nat.zero_lt_one,Nat.pos_of_ne_zero hN⟩))
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Return
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
def root (q : ℕ) [NeZero q] (z₀ : Bool) :=
  (Priced.universal (Λ:=Λ) (q:=q) (R:=width z₀)).choose
lemma root_norm (q : ℕ) [NeZero q] (z₀ : Bool) : ‖root q z₀‖ = 1 :=
  (Priced.universal (Λ:=Λ) (q:=q) (R:=width z₀)).choose_spec.1
def rev (ψ : DirichletCharacter ℂ q) (z₀ : Bool) :=
  ((Priced.universal (Λ:=Λ) (q:=q) (R:=width z₀)).choose_spec.2 ψ).choose
lemma rev_spec (ψ : DirichletCharacter ℂ q) (z₀ : Bool) :
    Family (R:=width z₀) (root q z₀) ψ data.k data.c (rev ψ z₀) :=
  ((Priced.universal (Λ:=Λ) (q:=q) (R:=width z₀)).choose_spec.2 ψ).choose_spec
lemma rev_right (ψ : DirichletCharacter ℂ q) (z₀ : Bool) : Right (rev ψ z₀) :=
  ⟨(rev_spec ψ z₀).2.1,(rev_spec ψ z₀).1.sum (by norm_num)⟩
def offset (ψ : DirichletCharacter ℂ q) (z₀ : Bool) : ℝ :=
  3*Real.log (q^3*width z₀:ℕ) - Real.log ψ.conductor
def moved (ψ : DirichletCharacter ℂ q) (z₀ : Bool) (H : ℕ) (a : ℝ) : ℝ :=
  3*Real.log H+offset ψ z₀-a
def initial (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q)
    (χ : DirichletCharacter ℂ v) :=
  tw (combine (χ,β)) (low ψ)
def finalSeq (β : DirichletCharacter ℂ H) (ψ : DirichletCharacter ℂ q)
    (z₀ : Bool) (χ : DirichletCharacter ℂ v) :=
  tw (combine (χ,β))⁻¹ (rev ψ z₀)
lemma simplify_lengths (ψ : DirichletCharacter ℂ q) (z₀ : Bool)
    (H v : ℕ) [NeZero H] [NeZero v] (a t : ℝ) :
    3*Real.log (v*H:ℕ)+3*Real.log (q^3*width z₀:ℕ)-Real.log ψ.conductor-(3*t+a)-
      3*(Real.log v-t) = moved ψ z₀ H a := by
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne _))
    (Nat.cast_ne_zero.mpr (NeZero.ne _)),moved,offset]
  ring
lemma turn [NeZero v] {β : DirichletCharacter ℂ H} (ha : Applicable β q)
    (hi : Permit q H z₀ v) (hg : γ ∈ primitive v) (ψ : DirichletCharacter ℂ q) :
    Sampling.Turn (!Residual.archChoice (combine (γ,β)) ψ)
      (toll (root q z₀) ψ (q^3) (width z₀) (combine (γ,β)))
      (3*Real.log (v*H:ℕ)+3*Real.log (q^3*width z₀:ℕ)-Real.log ψ.conductor)
      (initial β ψ γ) (finalSeq β ψ z₀ γ) := by
  have hd := (rev_spec ψ z₀).2.2 _ (combine (γ,β)) (hi.away ha.allocation)
    (ha.allocation.extend v) hi.2 (hi.prim ha hg)
  intro x t
  simp only [initial,finalSeq,← input_twist,mult,Voronoi.arch,Bool.not_not]
  exact hd.2 x t
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Mirror
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
def direct (neg : Mode) (W : Test) (β : Duo H) (ψ : Duo q)
    (a b t : ℝ) (χ : DirichletCharacter ℂ v) :=
  two (initial β.1 ψ.1 χ) (initial β.2 ψ.2 χ) (3*t+a) (3*t+b)
    (flipGap neg W (Real.log v-t))
def returned (neg : Mode) (W : Test) (β : Duo H) (ψ : Duo q)
    (z₀ : Bool) (a b t : ℝ) (χ : DirichletCharacter ℂ v) (j : Duplex.Angles) :=
  two (finalSeq β.1 ψ.1 z₀ χ) (finalSeq β.2 ψ.2 z₀ χ)
    (moved ψ.1 z₀ H a) (moved ψ.2 z₀ H b) (ret neg W j (Real.log v-t))
theorem mirror [NeZero v] (ha : Applies ρ o β ψ) (hi : Permit q H z₀ v)
    (hg : γ ∈ primitive v) (hw : Good 10 W) (neg : Mode) (a b t : ℝ) :
    direct neg W β ψ a b t γ =
      (conj (toll (root q z₀) ψ.1 (q^3) (width z₀) (combine (γ,β.1))) *
        toll (root q z₀) ψ.2 (q^3) (width z₀) (combine (γ,β.2))) *
          returned neg W β ψ z₀ a b t γ (angles γ β ψ) := by
  have he := reflect (Λ:=Λ) (variable_right _ (low_right ψ.1)) (variable_right _ (low_right ψ.2))
    (variable_right _ (rev_right ψ.1 z₀)) (variable_right _ (rev_right ψ.2 z₀))
    (turn ha.left hi hg _) (turn ha.right hi hg _) hw neg (3*t+a) (3*t+b) (Real.log v-t)
  rw [simplify_lengths,simplify_lengths] at he
  exact he
lemma crossed [NeZero v] (ha : Applies ρ o β ψ) (hρ : Mark ρ) (hf : f ∣ base)
    (hi : Permit q H z₀ v) (hg : γ ∈ primitive v) (hw : Good 10 W)
    (neg : Mode) (m n : ℕ) (a b t : ℝ) :
    along ρ o v * (pick neg.neg m n γ * direct neg W β ψ a b t γ) =
      ρ v * (pick neg.neg (m*ψ.2.conductor) (n*ψ.1.conductor) γ *
        (fare β ψ (width z₀) (angles γ β ψ) *
          returned neg W β ψ z₀ a b t γ (angles γ β ψ))) := by
  rw [mirror ha hi hg hw,← mul_assoc,← mul_assoc,ha.cross hρ hf hi.1
    (mem_filter.mp hg).2 (root_norm _ _) (hi.away ha.left.allocation)]
  ring
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Weighted
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
def basis (neg : Mode) (β : Duo H) (ψ : Duo q) (z₀ j s : Bool) :=
  share neg.neg j s * fare β ψ (width z₀) (pairAngle β ψ j)
def weighted (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (β : Duo H)
    (ψ : Duo q) (e m n : ℕ) (a b t : ℝ) (v : ℕ) :=
  normal e v * ∑ χ ∈ primitive v, along ρ o v *
    (pick (polarity o) m n χ * direct (Crossing.mode ρ o) W β ψ a b t χ)
def gate (q H : ℕ) (z₀ : Bool) (v : ℕ) : ℂ := if Permit q H z₀ v then 1 else 0
lemma insert_mirror [NeZero v] (ha : Applies ρ o β ψ) (hρ : Mark ρ) (hf : f ∣ base)
    (hg : γ ∈ primitive v) (hw : Good 10 W)
    (z₀ : Bool) (e m n : ℕ) (a b t : ℝ) :
    gate q H z₀ v * (normal e v * (along ρ o v *
      (pick (polarity o) m n γ * direct (Crossing.mode ρ o) W β ψ a b t γ))) =
      ∑ j : Bool, ∑ s : Bool, basis (Crossing.mode ρ o) β ψ z₀ j s *
        (normal e v * weight ρ q H z₀ v *
        (pick s (m*ψ.2.conductor) (n*ψ.1.conductor) γ *
          returned (Crossing.mode ρ o) W β ψ z₀ a b t γ (pairAngle β ψ j))) := by
  by_cases hi : Permit q H z₀ v
  case neg => simp [weight,gate,hi]
  let F := fun j => fare β ψ (width z₀) j * returned (Crossing.mode ρ o) W β ψ z₀ a b t γ j
  rw [show polarity o = (Crossing.mode ρ o).neg from rfl,
    crossed ha hρ hf hi hg hw,gate,if_pos hi,weight,if_pos hi]
  rw [Priced.resolve γ β ψ _ _ _ F]
  simp only [basis,F,Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  ring
def revPair (β : Duo H) (ψ : Duo q) (z₀ : Bool) :=
  (tw β.1⁻¹ (rev ψ.1 z₀),tw β.2⁻¹ (rev ψ.2 z₀))
set_option maxHeartbeats 600000 in
theorem weighted_row (ha : Applies ρ o β ψ) (hρ : Mark ρ) (hf : f ∣ base)
    (hw : Good 10 W) (he : 0 < e) (z₀ : Bool) (m n : ℕ) (a b t : ℝ) (v : ℕ) :
    gate q H z₀ v * weighted ρ o W β ψ e m n a b t v =
      ∑ j : Bool, ∑ s : Bool, basis (Crossing.mode ρ o) β ψ z₀ j s *
        row (Crossing.mode ρ o) W (pairAngle β ψ j) s (weight ρ q H z₀)
          e (m*ψ.2.conductor) (n*ψ.1.conductor) (revPair β ψ z₀)
          (moved ψ.1 z₀ H a) (moved ψ.2 z₀ H b) t v := by
  by_cases hv : v=0
  · simp [hv,weighted,Ramified.normal,row_zero]
  have : NeZero v := ⟨hv⟩
  rw [weighted,Finset.mul_sum,Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun χ hχ => insert_mirror ha hρ hf hχ hw z₀ e m n a b t),sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [revPair,read_row (g:=(rev ψ.1 z₀,rev ψ.2 z₀)) hw he
    ⟨rev_right _ _,rev_right _ _⟩ β,Finset.mul_sum,Finset.mul_sum]
  rfl
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Assembly
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
lemma complete (ha : Allocation H q) (hv : 0 < v) :
    (∑ z₀ : Bool, gate q H z₀ v) = clean v := by
  by_cases hc : v.Coprime base
  · obtain ⟨i,hi⟩ := exists_reg ha hv hc
    rw [sum_eq_single i,gate,ite_eq_left hi,clean,ite_eq_left hc]
    · intro j _ hj
      exact ite_eq_right (fun he => hj (unique_reg he hi))
    simp
  simp [gate,Permit,clean,hc]
def localSum (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (β : Duo H)
    (ψ : Duo q) (e m n : ℕ) (a b t : ℝ) (v : ℕ) :=
  clean v * weighted ρ o W β ψ e m n a b t v
def subtotal (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (β : Duo H)
    (ψ : Duo q) (e m n : ℕ) (a b t : ℝ) :=
  ∑' v, localSum ρ o W β ψ e m n a b t v
def part (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (β : Duo H)
    (ψ : Duo q) (e m n : ℕ) (a b t : ℝ) (z₀ j s : Bool) :=
  basis (Crossing.mode ρ o) β ψ z₀ j s *
    plane (Crossing.mode ρ o) W (pairAngle β ψ j) s (weight ρ q H z₀)
      e (m*ψ.2.conductor) (n*ψ.1.conductor) (revPair β ψ z₀)
      (moved ψ.1 z₀ H a) (moved ψ.2 z₀ H b) t
set_option maxHeartbeats 600000 in
theorem assemble (ha : Applies ρ o β ψ) (hρ : Mark ρ) (hf : f ∣ base)
    (hw : Good 10 W) (he : 0 < e) (m n : ℕ) (a b t : ℝ) :
    HasSum (localSum ρ o W β ψ e m n a b t)
      (∑ z₀ : Bool, ∑ j : Bool, ∑ s : Bool, part ρ o W β ψ e m n a b t z₀ j s) := by
  refine (hasSum_sum (s:=univ) fun z₀ _ => hasSum_sum (s:=univ) fun j _ =>
    hasSum_sum (s:=univ) fun s _ =>
      ((switch (Λ:=Λ) (g:=revPair β ψ z₀) hw he (quiet hρ hf H q z₀).le
        ⟨(variable_right _ (rev_right _ _)).finite,(variable_right _ (rev_right _ _)).finite⟩
        (Crossing.mode ρ o) (pairAngle β ψ j) s (m*ψ.2.conductor) (n*ψ.1.conductor)
        (moved ψ.1 z₀ H a) (moved ψ.2 z₀ H b) t).2.mul_left
        (basis (Crossing.mode ρ o) β ψ z₀ j s))).congr_fun ?_
  intro v
  simp only [← weighted_row ha hρ hf hw he]
  rw [← Finset.sum_mul,localSum]
  by_cases hv : v=0
  · simp [weighted,Ramified.normal,hv]
  rw [complete ha.left.allocation (Nat.pos_of_ne_zero hv)]
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Fare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
lemma steady_le {β : DirichletCharacter ℂ H} (ha : Applicable β q)
    (ψ : DirichletCharacter ℂ q) (z₀ : Bool) :
    ‖steady β ψ (q^3) (width z₀)‖ ≤ charge (q^3) (width z₀) := by
  have h := ha.allocation.away
  have hn : 0 ≤ charge (q^3) (width z₀) := by unfold charge;positivity
  rw [steady,norm_div,norm_div,norm_mul,norm_pow,norm_mul,norm_mul,
    gphase_norm ha.primitive,norm_at _ h,norm_at _ (h.of_dvd_right ψ.conductor_dvd_level).symm,
    lowPhase_norm,norm_real,Real.norm_of_nonneg hn,one_mul,mul_one,div_one,div_one]
  exact mul_le_of_le_one_right hn (pow_le_one₀ (norm_nonneg _) (β.norm_le_one _))
lemma basis_le (ha : Applies ρ o β ψ) (neg : Mode) (z₀ j s : Bool) :
    ‖basis neg β ψ z₀ j s‖ ≤ (charge (q^3) (width z₀))^2 := by
  rw [basis,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (Priced.share_le ..)).trans
  rw [fare,norm_mul,norm_conj,norm_mul,norm_mul,unitAt_norm,unitAt_norm,mul_one,mul_one,sq]
  exact mul_le_mul (steady_le ha.left _ _) (steady_le ha.right _ _) (norm_nonneg _)
    (by unfold charge; positivity)
theorem all_angles (hw : Good 11 W) (neg : Mode) (hp : Parameters ε η σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Duplex.Angles, Comparison neg j W base ε η σ C := by
  choose C hC hc using fun j => Quiet.direct (Λ:=Λ) hw neg j base
    hp.nonneg hp.left hp.small hp.lower hp.upper
  refine ⟨∑ j, C j,sum_nonneg fun j _ => hC j,fun j w hl e m n he hm hn s t a b => ?_⟩
  apply (hc j w hl e m n he hm hn s t a b).trans
  exact mul_le_mul_of_nonneg_right (single_le_sum (f:=C) (fun i _ => hC i)
    (mem_univ j)) (Real.exp_pos _).le
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
def extraCost (ε σ : ℝ) (ψ : Duo q) (z₀ : Bool) :=
  ε*(Real.log ψ.1.conductor + Real.log ψ.2.conductor) +
    σ*(offset ψ.1 z₀+offset ψ.2 z₀)
lemma translate (hm : 0 < m) (hn : 0 < n) (ψ : Duo q) (z₀ : Bool)
    (ε η σ : ℝ) (H e : ℕ) (a b t : ℝ) :
    Real.exp (height ε η σ e (m*ψ.2.conductor) (n*ψ.1.conductor)
       (moved ψ.1 z₀ H a) (moved ψ.2 z₀ H b) t) =
    Real.exp (extraCost ε σ ψ z₀) * target ε η σ H e m n a b t := by
  simp only [height,moved,target,extraCost,Nat.cast_mul,← Real.exp_add,
    Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr ψ.2.conductor_ne_zero),
    Real.log_mul (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr ψ.1.conductor_ne_zero)]
  ring_nf
lemma route_comparison (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 11 W)
    (o : Side) (ψ : Duo q) (hp : Parameters ε η σ) (z₀ j s : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : Duo H,
    Applies ρ o β ψ → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖part ρ o W β ψ e m n a b t z₀ j s‖ ≤ C * target ε η σ H e m n a b t := by
  obtain ⟨C,hC,hc⟩ := all_angles (Λ:=Λ) hw (Crossing.mode ρ o) hp
  have hg (ψ : DirichletCharacter ℂ q) :=
    Sampling.from_tiny (rev_spec ψ z₀).2.1 (rev_spec ψ z₀).1 hp.right
  refine ⟨(charge (q^3) (width z₀))^2 *
      (C * (Sampling.size (σ-ε) (rev ψ.1 z₀) * Sampling.size (σ-ε) (rev ψ.2 z₀))) *
      Real.exp (extraCost ε σ ψ z₀),?_,?_⟩
  · exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hC (mul_nonneg (Sampling.size_nn _ _) (Sampling.size_nn _ _)))) (Real.exp_pos _).le
  intro H hH β ha e m n he hm hn a b t
  have h := compare_plane (g:=revPair β ψ z₀) hw.lower (hc (pairAngle β ψ j)) he
    (mul_pos hm (Nat.pos_of_ne_zero ψ.2.conductor_ne_zero))
    (mul_pos hn (Nat.pos_of_ne_zero ψ.1.conductor_ne_zero)) (quiet hρ hf H q z₀)
    ⟨(variable_right _ (rev_right _ _)).zero,(variable_right _ (rev_right _ _)).zero⟩
    ⟨(variable_right _ (rev_right _ _)).finite,(variable_right _ (rev_right _ _)).finite⟩
    ⟨known β.1⁻¹ (hg _),known β.2⁻¹ (hg _)⟩ s (moved ψ.1 z₀ H a) (moved ψ.2 z₀ H b) t
  have hh := mul_le_mul (cheaper β.1⁻¹ (hg ψ.1)) (cheaper β.2⁻¹ (hg ψ.2))
    (Sampling.size_nn _ _) (Sampling.size_nn _ _)
  rw [part,norm_mul]
  refine (mul_le_mul (basis_le ha ..) (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hC) (Real.exp_pos _).le))
    (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [translate hm hn]
  ring
lemma sum_bound {ι : Type} (S : Finset ι) {F : ι → ℂ} {Z : ι → ℝ} {D : ℝ}
    (h : ∀ i ∈ S, ‖F i‖ ≤ Z i * D) :
    ‖∑ i ∈ S, F i‖ ≤ (∑ i ∈ S, Z i)*D := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum h)
theorem uniform (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 11 W)
    (o : Side) (ψ : Duo q) (hp : Parameters ε η σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : Duo H,
    Applies ρ o β ψ → ∀ e m n : ℕ, 0 < e → 0 < m → 0 < n → ∀ a b t : ℝ,
      ‖subtotal ρ o W β ψ e m n a b t‖ ≤ C * target ε η σ H e m n a b t := by
  choose C hC hc using route_comparison hρ hf hw o ψ hp
  refine ⟨∑ z₀ : Bool, ∑ j : Bool, ∑ s : Bool, C z₀ j s,
    sum_nonneg fun z₀ _ => sum_nonneg fun j _ => sum_nonneg fun s _ => hC z₀ j s,?_⟩
  intro H hH β ha e m n he hm hn a b t
  rw [subtotal,(assemble ha hρ hf hw.lower he m n a b t).tsum_eq]
  exact sum_bound _ fun z₀ _ => sum_bound _ fun j _ => sum_bound _
    fun s _ => hc z₀ j s H β ha e m n he hm hn a b t
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Smooth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
def pairCost {ι : Type} (c₁ c₂ : ι → ℂ) (i : ι × ι) : ℂ := conj (c₁ i.1) * c₂ i.2
def corrected (f₁ f₂ : Seq) (c₁ c₂ : Residual.Smooth q → ℂ) (a b : ℝ) (i : PP q) (F : Face) :=
  pairCost c₁ c₂ i * two f₁ f₂ (a-Real.log i.1.val) (b-Real.log i.2.val) F
lemma price (hc₁ : legal c₁) (hc₂ : legal c₂) (hf₁ : FiniteAt σ f₁) (hf₂ : FiniteAt σ f₂) (h : Grade σ C F)
    (a b : ℝ) (i : PP q) :
    ‖corrected f₁ f₂ c₁ c₂ a b i F‖ ≤
      C * (Real.exp (σ*(a+b)) * (Sampling.size σ f₁ * Sampling.size σ f₂) * costAt (1/2+σ) i) := by
  rw [corrected,norm_mul,pairCost,norm_mul,norm_conj]
  apply (mul_le_mul (mul_le_mul (hc₁ _) (hc₂ _) (norm_nonneg _) (fade_nn _ _))
    (Sampling.two_cost h hf₁ hf₂ _ _) (norm_nonneg _) (costAt_nn (1/2) i)).trans_eq
  have hh (s t : ℝ) :
      Real.exp (-(1/2)*s) * Real.exp (-(1/2)*t) * Real.exp (σ*(a-s+(b-t))) =
      Real.exp (σ*(a+b)) * (Real.exp (-(1/2+σ)*s)*Real.exp (-(1/2+σ)*t)) := by
    simp only [← Real.exp_add]
    ring_nf
  simp only [costAt,fade]
  linear_combination C*(Sampling.size σ f₁ * Sampling.size σ f₂) * hh (Real.log i.1.val) (Real.log i.2.val)
lemma corrected_act (hc₁ : legal c₁) (hc₂ : legal c₂) (hf₁ : Right f₁) (hf₂ : Right f₂) (a b : ℝ) :
    Action (fun F => ∑' i, corrected f₁ f₂ c₁ c₂ a b i F) := by
  have hh {K : Pair → Face} (hk : BoundedFamily K) : ∃ g,
      Bound (fun i z => corrected f₁ f₂ c₁ c₂ a b i (K z)) g
        (fun i => Real.exp (1*(a+b)) * (Sampling.size 1 f₁ * Sampling.size 1 f₂) * costAt (1/2+1) i) := by
    obtain ⟨g,hg⟩ := hk
    refine ⟨g,hg.int,(costAt_sum q (by norm_num : (0:ℝ)<1/2+1)).mul_left _,?_,?_⟩
    · intro i
      refine measurable_const.mul (Measurable.tsum (fun p => measurable_const.mul (hg.meas _ _)))
    exact fun i z => price hc₁ hc₂ hf₁.finite hf₂.finite (show Grade 1 (g z) (K z) by
      intro s t;rw [one_mul];exact hg.le _ _ _) a b i
  have ha (i : PP q) : Action (corrected f₁ f₂ c₁ c₂ a b i) := (hf₁.action hf₂ _ _).mul _
  refine ⟨fun u F => ?_,fun {_} hk => (hh hk).choose_spec.int_sum,fun {K} hk => ?_⟩
  · rw [← tsum_mul_left]
    exact tsum_congr fun i => (ha i).scale _ _
  rw [← (hh hk).choose_spec.swap]
  exact tsum_congr fun i => (ha i).commute hk
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Restore
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
lemma direct_price (hw : Fast W) (n : Mode) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, Grade 1 (C*Real.exp (-2*r)) (flipGap n W r) := by
  obtain ⟨C,hC,h⟩ := Sampling.direct_price hw n.neg
  refine ⟨C,hC,fun r s t => ?_⟩
  rw [flipGap,norm_mul,Oriented.gate_norm,one_mul]
  exact h _ _ _
include Λ in
lemma identify {A B : Face → ℂ} (ha : Action A) (hb : Action B)
    (he : ∀ v z, probe A (fun _ => 1) v z = probe B (fun _ => 1) v z)
    (hW : Good 10 W) (n : Mode) (r : ℝ) :
    A (flipGap n W r) = B (flipGap n W r) := by
  have h := cutGap_modes hW n r
  have hm : Modes (cutGap n W r) := ⟨h.plus,h.minus,h.direct_int,fun p => h.dual_int (p,p)⟩
  have hc := Oriented.across hW.fast n r
  apply mul_left_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr mass_pos.ne'))
  change (mass:ℂ)^2 * A (fun s t => cutGap n W r (s,t)) = _ * B (fun s t => cutGap n W r (s,t))
  rw [recover_one ha hm hc,recover_one hb hm hc]
  simp only [he]
theorem packet_restore (hf₁ : Right f₁) (hf₂ : Right f₂) (hg₁ : Right g₁) (hg₂ : Right g₂)
    (hr₁ : Restore f₁ g₁ c₁) (hr₂ : Restore f₂ g₂ c₂) (a b : ℝ) (v z : Pair) :
    probe (two f₁ f₂ a b) (fun _ => 1) v z =
      probe (fun F => ∑' i, corrected g₁ g₂ c₁ c₂ a b i F) (fun _ => 1) v z := by
  rw [probe,reads one_strip one_strip hf₁ hf₂]
  symm
  refine (paired_sum (hr₁ (a+z.1) v.1) (hr₂ (b+z.2) v.2)).congr_fun ?_ |>.tsum_eq
  intro i
  rw [corrected,pairCost,reads one_strip one_strip hg₁ hg₂,map_mul,
    show a-Real.log i.1.val+z.1=a+z.1-Real.log i.1.val by ring,
    show b-Real.log i.2.val+z.2=b+z.2-Real.log i.2.val by ring]
  ring
lemma corrected_sum (hc₁ : legal c₁) (hc₂ : legal c₂) (hf₁ : Right f₁) (hf₂ : Right f₂)
    (h : Grade 1 C F) (a b : ℝ) :
    Summable (fun i => corrected f₁ f₂ c₁ c₂ a b i F) := by
  refine ((costAt_sum q (by norm_num : (0:ℝ)<1/2+1)).mul_left
    (C * (Real.exp (1*(a+b)) * (Sampling.size 1 f₁ * Sampling.size 1 f₂)))).of_norm_bounded fun i => ?_
  exact (price hc₁ hc₂ hf₁.finite hf₂.finite h a b i).trans_eq (mul_assoc _ _ _).symm
include Λ in
theorem restore (hf₁ : Right f₁) (hf₂ : Right f₂) (hg₁ : Right g₁) (hg₂ : Right g₂)
    (hc₁ : legal c₁) (hc₂ : legal c₂) (hr₁ : Restore f₁ g₁ c₁) (hr₂ : Restore f₂ g₂ c₂)
    (hw : Good 10 W) (n : Mode) (a b r : ℝ) :
    HasSum (fun i => corrected g₁ g₂ c₁ c₂ a b i (flipGap n W r))
      (two f₁ f₂ a b (flipGap n W r)) := by
  have he := identify (Λ:=Λ) (hf₁.action hf₂ a b) (corrected_act hc₁ hc₂ hg₁ hg₂ a b)
    (packet_restore hf₁ hf₂ hg₁ hg₂ hr₁ hr₂ a b) hw n r
  obtain ⟨C,_,h⟩ := direct_price hw.fast n
  rw [he]
  exact (corrected_sum hc₁ hc₂ hg₁ hg₂ (h r) a b).hasSum
end GLPrime.Eisen.Higher.Coupled
end
end

-- Coupled.Trivial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Coupled
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open General (combine combine_nat combine_bijective Enabled Tiny)
open Sampling (Seq Right FiniteAt)
open Paired (level PartLevel Divisor)
open Rankin (tw)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s a b η C D σ ε : ℝ} {l d e j k f U V H R X Y v M K : ℕ}
  {α : DirichletCharacter ℂ Q} 
  {i : PartLevel} {δ : Divisor}
open Incline (Mark)
open Crossing (Side along across polarity)
open Ramified (Allocation Split Applicable low_coprime)
variable {ρ : DirichletCharacter ℂ f} {o : Side}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
open Priced (Duo Applies Sync)
variable {β : Duo H} {ψ : Duo q} [NeZero H] [NeZero q]
open Weyl GapAnalysis Spectral
open Paired (color sign)
open Quartic (primitive)
open Quadrature (pick pick_norm orbitWeight Limited limited total)
open Sampling (two massAt tariff tariff_sum summand two_sum)
open Oriented (Mode ret)
open Quiet (NullWeight)
open Ramified (normal variable_right)
variable {W : Test} {γ : DirichletCharacter ℂ v}
  {w : ℕ → ℂ} {g : Seq × Seq} {j₀ : Duplex.Angles} {sg : Bool} {neg : Mode}
open Ramified (width route_exists low low_right input_twist)
open Priced (Family Precise toll angles fare)
variable {z₀ : Bool} 
open Crossing (mode)
open Oriented (flipGap)
open Priced (pairAngle share)
open Ramified (clean target Parameters cheaper known)
open Priced (steady gphase_norm lowPhase_norm norm_at unitAt_norm)
open Residual (charge)
open Sampling (PP costAt costAt_nn costAt_sum Grade Action Restore probe paired_sum
  recover_one legal)
open Oriented (cutGap cutGap_modes)
open Residual (twistCost smooth_ne)
variable {p : PP q} {f₁ f₂ g₁ g₂ : Seq} {c₁ c₂ : Residual.Smooth q → ℂ}
  {F : Face}
open Ramified (clean_bound primitive_average marked marked_right cost_right attached_right spanLog
  cost_log dualExp boundExp combine_exponents join_estimates)
theorem direct_bound (hw : Good 10 W) (ρ : DirichletCharacter ℂ f) (o : Side) (ψ : Duo q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : Duo H,
    ∀ e m n : ℕ, 0 < e → ∀ a b t : ℝ, ∀ v : ℕ,
      ‖localSum ρ o W β ψ e m n a b t v‖ ≤ C * Real.exp (8*t+a+b) * Weyl.fade 2 v := by
  obtain ⟨C,hC,h⟩ := direct_price hw.fast (Crossing.mode ρ o)
  have h₀ := Sampling.size_nn 1 (low ψ.1)
  have h₁ := Sampling.size_nn 1 (low ψ.2)
  refine ⟨C*(Sampling.size 1 (low ψ.1)*Sampling.size 1 (low ψ.2)),by positivity,?_⟩
  intro H hH β e m n he a b t v
  have hd := fade_nn 2 v
  by_cases hv : v=0
  · rw [localSum,weighted,Ramified.normal,hv]
    simp [Weyl.fade]
    positivity
  have : NeZero v := ⟨hv⟩
  rw [localSum,norm_mul,weighted]
  refine (mul_le_of_le_one_left (norm_nonneg _) (clean_bound _)).trans
    (primitive_average he (by positivity) fun χ _ => ?_)
  rw [norm_mul,norm_mul]
  have hi := (variable_right (combine (χ,β.1)) (low_right ψ.1)).finite
  have hj := (variable_right (combine (χ,β.2)) (low_right ψ.2)).finite
  have hs := mul_le_mul (cheaper (combine (χ,β.1)) (low_right ψ.1).finite)
    (cheaper (combine (χ,β.2)) (low_right ψ.2).finite) (Sampling.size_nn _ _) h₀
  have hb := Sampling.two_cost (h (Real.log v-t)) hi hj (3*t+a) (3*t+b)
  refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Crossing.along_bound ρ o v)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (pick_norm m n (polarity o) χ)).trans
    ((hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq ?_)
  rw [Weyl.fade,mul_assoc C,← Real.exp_add,mul_right_comm _ _
    (Sampling.size 1 (low ψ.1) * Sampling.size 1 (low ψ.2)),mul_assoc _ (Real.exp _),← Real.exp_add]
  ring_nf
theorem direct_total (hw : Good 10 W) (ρ : DirichletCharacter ℂ f) (o : Side) (ψ : Duo q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ [NeZero H], ∀ β : Duo H,
    ∀ e m n : ℕ, 0 < e → ∀ a b t : ℝ,
      ‖subtotal ρ o W β ψ e m n a b t‖ ≤ C * Real.exp (8*t+a+b) := by
  obtain ⟨C,hC,h⟩ := direct_bound (Λ:=Λ) hw ρ o ψ
  have hh := fade_sum (by norm_num : (1:ℝ)<2)
  have hs : 0 ≤ ∑' v, Weyl.fade 2 v := tsum_nonneg (fun v => fade_nn 2 v)
  refine ⟨C * (∑' v, Weyl.fade 2 v),by positivity,?_⟩
  intro H hH β e m n he a b t
  rw [mul_right_comm]
  exact tsum_of_norm_bounded (hh.hasSum.mul_left _) (h H β e m n he a b t)
end GLPrime.Eisen.Higher.Coupled
end
end

end Ogp01AnglesTypicalProof
