import Conjectures.Goldbach.Ogp01AnglesTypical.Book060Weights
import Conjectures.Goldbach.Ogp01AnglesTypical.Book061Projection
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Incline.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
variable {x y s t u : ℝ} {F G : ℂ → ℂ} {neg : Bool}
variable {L R : Bool → ℕ → ℂ}
open Sampling (Action)
open Spectral (Pair scaleBy)
lemma crest_bound [NeZero q] [NeZero f] (ρ : DirichletCharacter ℂ f)
    (neg : Bool) (m n : ℕ) :
    ‖crest ρ neg q m n‖ ≤ (units q).card := by
  have h (i : ℕ) (_ : i ∈ units q) : ‖ρ i * biPhase neg q m n i‖ ≤ 1 := by
    cases neg <;> simpa [biPhase,rev,norm_mul,unit_phase] using ρ.norm_le_one (i:ZMod f)
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by simp))
lemma cell_action (C D : Indices → ℂ) (hd : 0 < d) (x T : ℝ)
    (hc : ∀ p, ‖C p‖ ≤ 1) (hD : ∀ p, ‖D p‖ ≤ T) :
    Action (fun F => ∑' p, C p * score F x d p * D p) := by
  let c := fun p => C p * score (fun _ _ => 1) x d p * D p
  let l := fun n : ℕ => x-Real.log (d^2:ℕ)-Real.log n
  have he (F : Face) (p : Indices) :
      C p * score F x d p * D p = c p * F (l p.1) (l p.2) := by
    simp only [c,score,l]
    ring
  have hh : (fun F => ∑' p, C p * score F x d p * D p) =
      Sampling.atomic c (fun p => l p.1) (fun p => l p.2) := funext fun F => tsum_congr (he F)
  rw [hh]
  apply Sampling.atomic_action
  refine ((Spectral.plane_regular x d hd).norm.mul_right T).of_norm_bounded fun p => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have H := congrArg norm (he Spectral.plane p)
  rw [Spectral.plane,norm_mul (c p),E_norm] at H
  rw [← H,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hc p)) (hD p) (norm_nonneg _)
    (norm_nonneg _)
lemma direct_action [NeZero f] (ρ : DirichletCharacter ℂ f) (x : ℝ) (K : ℕ) :
    Action (fun F => direct ρ F x K) := by
  apply Action.sum
  intro d hd
  have : NeZero (K/d) := ⟨quotient_ne hd⟩
  exact cell_action (fun p => ρ p.2) (fun p => ram false (K/d) p.1 p.2)
    (Nat.pos_of_mem_divisors hd) x _ (fun p => ρ.norm_le_one _) (fun p => ram_bound false _ _)
lemma back_action [NeZero f] (ρ : DirichletCharacter ℂ f) (neg : Bool) (x : ℝ) (K : ℕ) :
    Action (fun F => back ρ neg F x K) := by
  apply Action.sum
  intro d hd
  have : NeZero (K/d) := ⟨quotient_ne hd⟩
  exact cell_action (fun _ => ρ d) (fun p => crest ρ neg (K/d) p.1 p.2)
    (Nat.pos_of_mem_divisors hd) x _ (fun _ => ρ.norm_le_one _) (fun p => crest_bound ρ neg _ _)
end GLPrime.Eisen.Higher.Incline
end
end

-- Incline.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
variable {x y s t u : ℝ} {F G : ℂ → ℂ} {neg : Bool}
variable {L R : Bool → ℕ → ℂ}
open Sampling (Action)
open Spectral (Pair scaleBy)
open Duplex (Circuit cross)
open Spectral (mult mult_strip shiftBy)
variable [NeZero f]
def modes (ρ : DirichletCharacter ℂ f) (p : Bool) : Duplex.Angles := (flip ρ p,p)
def machine (ρ : DirichletCharacter ℂ f) (K : ℕ) (x : ℝ) : Circuit where
  src F := direct ρ F x K
  back n p F := conj (angle ρ p) * back ρ n F (Voronoi.shift K x) K
  angle := modes ρ
  source := direct_action ρ x K
  target n _ := (back_action ρ n _ _).mul _
lemma Mark.crossed [NeZero K] (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K)
    (neg p : Bool) (x : ℝ) (u v : Pair) :
    (machine ρ K x).back neg p (cross ((machine ρ K x).angle p) (-u) (-v)) =
      innerF K (paint ρ (dualTest K (x+u.1) v.1) p)
        (atSign neg K (dualTest K (x+u.2) v.2 p)) := by
  rw [unpaint]
  simp only [machine,modes,cross,Prod.fst_neg,Prod.snd_neg]
  rw [hρ.back_beams hf hk neg (mult_strip _) (mult_strip _)]
  simp only [dualTest,mult,Voronoi.shift,← sub_eq_add_neg,
    show ∀ a b c : ℝ, a-b-c=a-(b+c) by intros; ring]
theorem Mark.law [NeZero K] (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K) (x : ℝ) :
    (machine ρ K x).law := by
  intro u v
  rw [Duplex.Matches]
  simp only [hρ.crossed hf hk]
  change direct ρ _ x K = _
  rw [hρ.direct_beams hf hk,hρ.parseval hf hk]
  rfl
end GLPrime.Eisen.Higher.Incline
end
end

-- Duplex.UBBeam
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Duplex
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (Indices Face score beams)
open Spectral
open Sampling (Action)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def jointSymbol (j : Angles) (p : Pair) :=
  conj (mult j.1 (line 1 p.1)) * mult j.2 (line 1 p.2)
theorem joint_cont (j : Angles) : Continuous (jointSymbol j) := by
  have hc (a : Bool) : Continuous (fun p => mult a (line 1 p)) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact ((mult_strip a).diff _ (by simp [Set.mem_Icc])).continuousAt.comp (line_cont 1).continuousAt
  exact ((hc _).comp continuous_fst).star.mul ((hc _).comp continuous_snd)
def dualCut (j : Angles) (v : Pair) := cut (jointSymbol j) v
theorem dualCut_eq (j : Angles) (v p : Pair) :
    dualCut j v p = conj (ray (mult j.1) v.1 p.1) * ray (mult j.2) v.2 p.2 := by
  rw [dualCut,cut,doubleGauss,jointSymbol,ray,ray,map_mul,Prod.fst_sub,Prod.snd_sub]
  ring
theorem dualCut_cont (j : Angles) (v : Pair) : Continuous (dualCut j v) := by
  rw [show dualCut j v = _ from funext (dualCut_eq j v)]
  exact ((ray_cont (mult_strip _) _).comp continuous_fst).star.mul
    ((ray_cont (mult_strip _) _).comp continuous_snd)
theorem dualCut_int (j : Angles) (v : Pair) : Integrable (dualCut j v) := by
  have hg := (ray_int (mult_strip j.1) v.1).norm.mul_prod (ray_int (mult_strip j.2) v.2).norm
  rw [Measure.volume_eq_prod]
  refine hg.mono' (dualCut_cont j v).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [dualCut_eq,norm_mul,norm_conj]
theorem synth_dual (j : Angles) (v : Pair) (x y : ℝ) :
    synth (dualCut j v) x y =
      conj (kernel (mult j.1) x v.1) * kernel (mult j.2) y v.2 := by
  rw [synth,Measure.volume_eq_prod,right_edge (mult_strip _),right_edge (mult_strip _),
    ← integral_conj,← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [dualCut_eq,liftPair,map_mul,mul_mul_mul_comm]
theorem beam_match {A : Circuit} (h : A.law) (v w : Pair) :
    Matches A (fun s t => synth (direct v) (s+w.1) (t+w.2))
      (fun p s t => synth (dualCut (A.angle p) (-v)) (s+(-w).1) (t+(-w).2)) := by
  simp only [direct,synth_value one_strip,synth_dual]
  exact h w v
end GLPrime.Eisen.Higher.Duplex
end
end

-- Duplex.UBTranslate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Duplex
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (Indices Face score beams)
open Spectral
open Sampling (Action)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {A : Circuit}
def dualSpectrum (k : Signal) (j : Angles) : Signal :=
  fun p => jointSymbol j p * read k p
theorem dual_meas {k : Signal} (h : Measurable k) (j : Angles) :
    Measurable (dualSpectrum k j) :=
  (joint_cont j).measurable.mul (read_meas h)
theorem orbit_match (h : A.law) (k : Signal) (v w : Pair) :
    Matches A (orbit (direct v) (flip k) w)
      (fun p => orbit (dualCut (A.angle p) (-v)) k (-w)) := by
  exact (beam_match h v w).mul (k (-w))
theorem integrated_dual {k : Signal} (j : Angles) (hk : Load k) (v : Pair) :
    addUp (orbit (dualCut j v) k) = synth (cut (dualSpectrum k j) v) := by
  rw [orbit_value (dualCut_cont j v).measurable (dualCut_int j v) hk]
  refine congrArg synth ?_
  funext p
  rw [dualCut,cut,cut,dualSpectrum,mul_assoc]
theorem first (h : A.law) {k : Signal} (hk : Load k) (hn : Load (flip k)) (v : Pair) :
    Matches A (synth (cut (read (flip k)) v))
      (fun p => synth (cut (dualSpectrum k (A.angle p)) (-v))) := by
  have hf : BoundedFamily (orbit (direct v) (flip k)) :=
    orbit_family (cut_cont one_strip v).measurable (cut_int one_strip v) hn
  have hh (p : Bool) : BoundedFamily (orbit (dualCut (A.angle p) (-v)) k) :=
    orbit_family (dualCut_cont _ _).measurable (dualCut_int _ _) hk
  have he := Matches.integrate (G:=fun p w => orbit (dualCut (A.angle p) (-v)) k (-w))
    (orbit_match h k v) hf (fun p => neg_family (hh p))
  simp only [neg_sum,direct,integrated_cut one_strip hn,integrated_dual _ hk] at he
  simpa only [show symbol (fun _ => 1) = fun _ => 1 by funext p;simp [symbol],one_mul] using he
structure Frequencies (k : Signal) : Prop where
  plus : Load k
  minus : Load (flip k)
  direct_int : Integrable (read (flip k))
  dual_int : ∀ j, Integrable (dualSpectrum k j)
theorem Frequencies.second {k : Signal} (h : Frequencies k) (ha : A.law) :
    Matches A (synth (read (flip k))) (fun p => synth (dualSpectrum k (A.angle p))) := by
  have hd := read_meas h.minus.meas
  have hm := dual_meas h.plus.meas
  have hh (j : Angles) := family_bound (hm j) (h.dual_int j)
  have he := Matches.integrate (G:=fun p v => family (dualSpectrum k (A.angle p)) (-v))
    (H:=family (read (flip k))) (first ha h.plus h.minus) (family_bound hd h.direct_int)
    (fun p => neg_family (hh _))
  simp only [neg_sum,family_integral hd h.direct_int,
    family_integral (hm _) (h.dual_int _)] at he
  exact Matches.cancel (c:=(mass:ℂ)^2) he
    (pow_ne_zero _ (ofReal_ne_zero.mpr mass_pos.ne'))
end GLPrime.Eisen.Higher.Duplex
end
end

-- Duplex.UBChange
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Duplex
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl (Indices Face score beams)
open Spectral
open Sampling (Action)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {A : Circuit} {k : Signal}
def dualImage (k : Signal) (j : Angles) := scaleBy jac (synth (dualSpectrum k j))
def images (W : Weyl.Joint) (j : Angles) : Weyl.Joint :=
  fun r => shiftBy (dualImage (Spectral.trace W r) j) (3*r)
theorem Frequencies.matches (h : Frequencies k) (hc : Continuous k) (ha : A.law) :
    Matches A (fun s t => k (s,t)) (fun p => dualImage k (A.angle p)) := by
  have hm : Modes k := ⟨h.plus,h.minus,h.direct_int,fun p => h.dual_int (p,p)⟩
  have hh := (h.second ha).mul jac
  rw [hm.invert hc] at hh
  exact hh
end GLPrime.Eisen.Higher.Duplex
end
end

-- Oriented.UCGate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
structure Mode where
  neg : Bool
  odd : Bool
def gate (n : Mode) (b : ℝ) : ℂ := if n.neg=false ∧ n.odd=true ∧ b<0 then -1 else 1
theorem gate_norm (n : Mode) (b : ℝ) : ‖gate n b‖ = 1 := by
  unfold gate
  split <;> simp
theorem gate_meas (n : Mode) : Measurable (gate n) := by
  unfold gate
  exact Measurable.ite (by simp only [Set.ofPred_and]; measurability)
    measurable_const measurable_const
theorem gate_eq (n : Mode) {b : ℝ} (h : ¬(n.neg=false ∧ b=0)) :
    gate n =ᶠ[𝓝 b] fun _ => gate n b := by
  by_cases hn : n.neg=false
  · rcases lt_or_gt_of_ne (fun he => h ⟨hn,he⟩) with he|he
    · filter_upwards [gt_mem_nhds he] with x hx
      simp only [gate,he,show x < 0 from hx]
    · filter_upwards [lt_mem_nhds he] with x hx
      simp only [gate,not_lt_of_ge he.le,not_lt_of_ge (show 0 < x from hx).le]
  exact .of_forall fun x => by simp [gate,hn]
theorem gate_edge (n : Mode) (r a b : ℝ) :
    gate n (edge r a b-a) = gate n b := by
  simp [edge,gate,show Real.exp r * b < 0 ↔ b < 0 from
    by simpa using (mul_lt_mul_iff_right₀ (Real.exp_pos r) (b:=b) (c:=0))]
def flipGap (n : Mode) (W : Test) : Test :=
  fun r s t => gate n (t-s) * complementary n.neg W r s t
def cutGap (n : Mode) (W : Test) (r : ℝ) := Spectral.trace (flipGap n W) r
theorem across {W : Test} (h : Fast W) (n : Mode) (r : ℝ) : Continuous (cutGap n W r) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hv : ContinuousAt (switched n.neg W r) z := (h.across n.neg r).continuousAt
  change ContinuousAt (fun x : Pair => gate n (x.2-x.1) * switched n.neg W r x) z
  by_cases hz : n.neg=false ∧ z.2-z.1=0
  · have he : delta n.neg z.1 z.2=0 := by rw [hz.1];exact delta_zero.mpr (sub_eq_zero.mp hz.2).symm
    have ht : switched n.neg W r z = 0 := by simp only [switched,Spectral.trace,complementary,ite_eq_left he]
    have hl : Tendsto (switched n.neg W r) (𝓝 z) (𝓝 0) := ht ▸ (show
      Tendsto (switched n.neg W r) (𝓝 z) (𝓝 (switched n.neg W r z)) from hv)
    rw [ContinuousAt,ht,mul_zero,tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul,gate_norm,one_mul]
    exact tendsto_zero_iff_norm_tendsto_zero.mp hl
  have hc : ContinuousAt (gate n) (z.2-z.1) :=
    continuousAt_const.congr (gate_eq n hz).symm
  have hu : ContinuousAt (fun x : Pair => gate n (x.2-x.1)) z :=
    ContinuousAt.comp (f:=fun x : Pair => x.2-x.1) hc (continuous_snd.sub continuous_fst).continuousAt
  exact hu.mul hv
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UCSection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def sliced (n : Mode) (W : Test) (σ : ℝ) (i j : ℕ) : Test :=
  fun r a b => gate n b * term n.neg W σ r i j a b
variable {W U S T : Test} {σ : ℝ} {i j : ℕ}
theorem covered (h : Fast W) (n : Mode) (hs : |σ| ≤ 1) (hij : i+j ≤ 10) :
    ∃ C, Covered (sliced n W σ i j) C := by
  obtain ⟨C,hc⟩ := h.covered n.neg hs hij
  refine ⟨C,hc.nn,fun r => ?_,fun r a b => ?_⟩
  · exact ((gate_meas n).comp measurable_snd).mul (hc.meas r)
  rw [sliced,norm_mul,gate_norm,one_mul]
  exact hc.le _ _ _
theorem signed_row (hd : Differential W U S T) (n : Mode) (σ r a b : ℝ) (i j : ℕ) :
    HasDerivAt (fun v => sliced n W σ i j r v b)
      (sliced n (nextRow σ W U S T) σ i j r a b) a :=
  (row_deriv hd n.neg σ r a b i j).const_mul (gate n b)
theorem signed_col (hw : Fast W) (hd : Differential W U S T) (hs : |σ| ≤ 1)
    (hij : i+j ≤ 10) (n : Mode) (r a b : ℝ) :
    HasDerivAt (sliced n W σ i j r a)
      (sliced n (nextCol σ j W T) σ (i+1) j r a b +
       sliced n (nextSlope j W U) σ i (j+1) r a b) b := by
  by_cases hz : n.neg=false ∧ b=0
  · have hh := (nonsingular n.neg r a b).mpr hz
    simp only [sliced,term_zero hh,mul_zero,add_zero]
    obtain ⟨C,_,hc⟩ := hw.quadratic hs hij
    rw [hz.2]
    refine quadratic_deriv (C:=C) fun y => ?_
    rw [sliced,norm_mul,gate_norm,one_mul,hz.1]
    exact hc _ _ _
  simp only [sliced,← mul_add]
  refine ((column_deriv hw hd hs hij n.neg r a b).const_mul (gate n b)).congr_of_eventuallyEq ?_
  filter_upwards [gate_eq n hz] with v hv
  rw [sliced,hv]
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UCDecay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem decay_row {W : Test} {k : ℕ} (hw : Good k W) (n : Mode) {σ : ℝ} (hs : |σ| ≤ 1) :
    PowerCost (sliced n W σ 0 0) k (fun u _ => u) := by
  induction k generalizing W with
  | zero => exact (covered hw.fast n hs (i:=0) (j:=0) (by decide)).choose_spec.base _
  | succ k ih =>
    obtain ⟨hf,U,S,T,hd,hu,hs',ht⟩ := hw
    have hn := nextRow_good (Good.lower (k:=k) (W:=W) ⟨hf,U,S,T,hd,hu,hs',ht⟩)
      hu hs' ht σ
    obtain ⟨A,ha,h⟩ := ih hn
    have hf' := (covered hf n hs (i:=0) (j:=0) (by decide)).choose_spec
    have hg := (covered hn.fast n hs (i:=0) (j:=0) (by decide)).choose_spec
    refine ⟨A,ha,fun r u v => ?_⟩
    rw [pow_succ',← mul_assoc,four_row hf' hg r u v (fun a b => signed_row hd n σ r a b 0 0)]
    exact h r u v
theorem decay_col {W : Test} {k : ℕ} (hw : Good k W) (n : Mode) {σ : ℝ}
    (hs : |σ| ≤ 1) {i j : ℕ} (hij : i+j+k ≤ 10) :
    PowerCost (sliced n W σ i j) k (fun _ v => v) := by
  induction k generalizing W i j with
  | zero => exact (covered hw.fast n hs (i:=i) (j:=j) (by omega)).choose_spec.base _
  | succ k ih =>
    have hlow := hw.lower
    obtain ⟨hf,U,S,T,hd,hu,_,ht⟩ := hw
    have ha := nextCol_good hlow ht σ j
    have hb := nextSlope_good hlow hu j
    obtain ⟨A,hA,h₁⟩ := ih ha (i:=i+1) (j:=j) (by omega)
    obtain ⟨B,hB,h₂⟩ := ih hb (i:=i) (j:=j+1) (by omega)
    have hf' := (covered hf n hs (i:=i) (j:=j) (by omega)).choose_spec
    have h₃ := (covered ha.fast n hs (i:=i+1) (j:=j) (by omega)).choose_spec
    have h₄ := (covered hb.fast n hs (i:=i) (j:=j+1) (by omega)).choose_spec
    refine ⟨A+B,by positivity,fun r u v => ?_⟩
    rw [pow_succ',← mul_assoc,four_col hf' (h₃.add h₄) r u v (fun a b =>
      signed_col hf hd hs (i:=i) (j:=j) (by omega) n r a b),four_add h₃ h₄,add_mul]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
    rw [add_mul]
    exact add_le_add (h₁ r u v) (h₂ r u v)
theorem decay_both {W : Test} (h : Good 10 W) (n : Mode) {σ : ℝ} (hs : |σ| ≤ 1) :
    FourierPrice (sliced n W σ 0 0) := by
  have hx := covered h.fast n hs (i:=0) (j:=0) (by decide)
  obtain ⟨C,hc,hg⟩ := hx.choose_spec.base (fun _ _ => 1)
  obtain ⟨A,ha,hf⟩ := decay_row h n hs
  obtain ⟨B,hb,hh⟩ := decay_col h n hs (i:=0) (j:=0) (by decide)
  refine ⟨C+A+B,by positivity,fun r u v => ?_⟩
  have hw := weight_pos r
  have h₁ := hg r u v
  rw [pow_zero,mul_one] at h₁
  unfold band
  rcases le_total (max |u| |v|) 1 with h₂|h₂
  · rw [max_eq_left h₂,one_pow,mul_one]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
  rw [max_eq_right h₂]
  rcases le_total |u| |v| with h₃|h₃
  · rw [max_eq_right h₃]
    exact (hh r u v).trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
  rw [max_eq_left h₃]
  exact (hf r u v).trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UCRead
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def sampled (n : Mode) (j : Bool) (W : Test) (r : ℝ) (p : Pair) : Signal :=
  fun z => cutGap n W r z * liftPair p (GapAnalysis.orient j z)
variable {W : Test}
theorem sampled_meas (hw : Fast W) (n : Mode) (j : Bool) (r : ℝ) (p : Pair) :
    Measurable (sampled n j W r p) :=
  (across hw n r).measurable.mul (lift_meas measurable_const (orient_cont j).measurable)
theorem sampled_pull (n : Mode) (j : Bool) (W : Test) (r : ℝ) (p : Pair) :
    sampled n j W r p ∘ triangle r =
      mode (sliced n W (direction j) 0 0 r) (horizontal j p) (GapAnalysis.vertical j r p) := by
  funext z
  rw [Function.comp_apply,sampled,lift_triangle,mode]
  simp only [cutGap,Spectral.trace,flipGap,sliced,term,triangle,gate_edge,pow_zero,mul_one]
  ring
theorem sampled_int (hw : Fast W) (n : Mode) (j : Bool) (r : ℝ) (p : Pair) :
    Integrable (sampled n j W r p ∘ triangle r) := by
  rw [sampled_pull]
  exact (covered hw n (direction_norm j).le (i:=0) (j:=0) (by decide)).choose_spec.mode_int _ _ _
theorem cutGap_load (hw : Fast W) (n : Mode) (j : Bool) (r : ℝ) :
    Load (GapAnalysis.turn j (cutGap n W r)) := by
  refine ⟨(across hw n r).measurable.comp (orient_cont j).measurable,?_⟩
  have ht := (triangle_int (sampled_meas hw n j r 0) r (sampled_int hw n j r 0)).norm
  simp only [sampled,norm_mul,lift_norm] at ht
  cases j
  · exact ht
  simpa only [GapAnalysis.turn,GapAnalysis.orient,ite_true,neg_neg] using ht.comp_neg
theorem oriented_formula (hw : Fast W) (n : Mode) (j : Bool) (r : ℝ) (p : Pair) :
    Spectral.read (GapAnalysis.turn j (cutGap n W r)) p = E r *
      four (sliced n W (direction j) 0 0 r) (horizontal j p) (GapAnalysis.vertical j r p) := by
  have he := triangle_integral (sampled_meas hw n j r p) r (sampled_int hw n j r p)
  have hh := sampled_pull n j W r p
  rw [read_turn]
  exact he.trans (congrArg (E r * ·) (integral_congr_ae (.of_forall (fun z => congrFun hh z))))
theorem oriented_paid {W : Test} (h : Good 10 W) (n : Mode) (j : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r p,
      ‖Spectral.read (GapAnalysis.turn j (cutGap n W r)) p‖ * tax p ≤
        C * (Real.exp r*rate r) * surface r p := by
  obtain ⟨B,hb,h₁⟩ := decay_both h n (direction_norm j).le
  refine ⟨4*3^6*B,by positivity,fun r p => ?_⟩
  rw [oriented_formula h.fast,norm_mul,E_norm]
  exact paid (norm_nonneg _) j p (h₁ _ _ _)
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UCModes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem single_price (j : Bool) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, ‖mult j (line 1 v)‖ ≤ B * (1+|v|)^3 := by
  obtain ⟨B,hB,h⟩ := transform_growth (Voronoi.arch j)
    (Adjoint.params_bound data.k (!j))
  refine ⟨B,hB,fun v => ?_⟩
  simpa only [Spectral.mult,line_im,show (2+1:ℕ)=3 by rfl] using h 1 (by simp) (line 1 v) (line_re _ _)
theorem both_price (j : Duplex.Angles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Pair, ‖jointSymbol j p‖ ≤ C * tax p := by
  obtain ⟨A,hA,h₁⟩ := single_price j.1
  obtain ⟨B,hB,h₂⟩ := single_price j.2
  refine ⟨A*B,by positivity,fun p => ?_⟩
  rw [jointSymbol,norm_mul,norm_conj,tax,mul_mul_mul_comm A B]
  exact mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) (by positivity)
variable {W : Test}
theorem ordinary_int (h : Good 10 W) (n : Mode) (r : ℝ) :
    Integrable (Spectral.read (Spectral.flip (cutGap n W r))) := by
  obtain ⟨C,_,hb⟩ := oriented_paid h n true
  have hm := read_meas (cutGap_load h.fast n true r).meas
  refine ((surface_int r).const_mul (C*(Real.exp r*rate r))).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  exact (le_mul_of_one_le_right (norm_nonneg _) (tax_one p)).trans (hb r p)
theorem both_paid (h : Good 10 W) (n : Mode) (j : Duplex.Angles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r p, ‖dualSpectrum (cutGap n W r) j p‖ ≤
        C * (Real.exp r*rate r) * surface r p := by
  obtain ⟨A,ha,hh⟩ := oriented_paid h n false
  obtain ⟨B,hb,hp⟩ := both_price j
  refine ⟨B*A,by positivity,fun r p => ?_⟩
  rw [dualSpectrum,norm_mul]
  apply (mul_le_mul_of_nonneg_right (hp p) (norm_nonneg _)).trans
  rw [mul_assoc B,mul_comm (tax p),mul_assoc B A,mul_assoc B (A*_)]
  exact mul_le_mul_of_nonneg_left (hh r p) hb
theorem reflected_int (h : Good 10 W) (n : Mode) (r : ℝ) (j : Duplex.Angles) :
    Integrable (dualSpectrum (cutGap n W r) j) := by
  obtain ⟨C,_,hb⟩ := both_paid h n j
  have hm := dual_meas (across h.fast n r).measurable j
  exact ((surface_int r).const_mul _).mono' hm.aestronglyMeasurable (.of_forall (hb r))
theorem cutGap_modes (h : Good 10 W) (n : Mode) (r : ℝ) :
    Frequencies (cutGap n W r) :=
  ⟨cutGap_load h.fast n false r,cutGap_load h.fast n true r,
    ordinary_int h n r,reflected_int h n r⟩
theorem funded (h : Good 10 W) (n : Mode) (j : Duplex.Angles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, (∫ p, ‖dualSpectrum (cutGap n W r) j p‖) ≤ C * rate r := by
  obtain ⟨A,ha,hp⟩ := both_paid h n j
  refine ⟨A*area,mul_nonneg ha area_nonneg,fun r => ?_⟩
  apply (integral_mono (reflected_int h n r j).norm ((surface_int r).const_mul _)
    (hp r)).trans_eq
  rw [integral_const_mul,surface_integral,Real.exp_neg]
  field_simp
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UCBound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def ret (n : Mode) (W : Test) (p : Duplex.Angles) := images (flipGap n W) p
variable {W : Test}
theorem decay_bound (h : Good 10 W) (n : Mode) (p : Duplex.Angles) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s t, ‖ret n W p r s t‖ ≤ C * Real.exp (s+t-2*max r 0) := by
  obtain ⟨A,ha,hb⟩ := funded h n p
  refine ⟨‖jac‖*A,by positivity,fun r s t => ?_⟩
  change ‖jac * synth (dualSpectrum (cutGap n W r) p) (s+3*r) (t+3*r)‖ ≤ _
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (synth_bound (reflected_int h n r p) _ _)
    (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb r)
    (Real.exp_pos _).le) (norm_nonneg _)).trans_eq
  rw [mul_assoc A,rate,← Real.exp_add,← mul_assoc]
  ring_nf
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UCCenter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W : Test}
def centered (n : Mode) (W : Test) (r : ℝ) (z : Pair) :=
  cutGap n W r (z-diagShift r)
theorem centered_eq (n : Mode) (W : Test) (r : ℝ) (z : Pair) :
    centered n W r z = gate n (z.2-z.1) * recentered n.neg W r z := by
  simp only [centered,cutGap,recentered,flipGap,switched,Spectral.trace,diagShift,
    Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
theorem center_meas (h : Fast W) (n : Mode) :
    Measurable (Function.uncurry (centered n W)) := by
  change Measurable (fun x : ℝ × Pair => centered n W x.1 x.2)
  simp only [centered_eq]
  exact ((gate_meas n).comp ((measurable_snd.comp measurable_snd).sub
    (measurable_fst.comp measurable_snd))).mul (recenter_meas h n.neg)
theorem center_freq_meas (h : Fast W) (n : Mode) (p : Duplex.Angles) :
    Measurable (fun x : ℝ × Pair => dualSpectrum (centered n W x.1) p x.2) := by
  refine ((joint_cont p).measurable.comp measurable_snd).mul ?_
  unfold Spectral.read
  apply param_meas
  exact ((center_meas h n).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (lift_meas (measurable_snd.comp measurable_fst) measurable_snd)
theorem center_read (n : Mode) (W : Test) (r : ℝ) (q : Pair) :
    Spectral.read (centered n W r) q =
      Spectral.read (cutGap n W r) q * liftPair q (diagShift r) := by
  simp only [Spectral.read,← integral_mul_const,mul_assoc,← lift_add]
  rw [← integral_sub_right_eq_self (fun z =>
    cutGap n W r z * liftPair q (z + diagShift r)) (diagShift r)]
  simp only [sub_add_cancel,centered]
theorem center_spectrum (n : Mode) (W : Test) (r : ℝ) (p : Duplex.Angles) (q : Pair) :
    dualSpectrum (centered n W r) p q =
      dualSpectrum (cutGap n W r) p q * liftPair q (diagShift r) := by
  rw [dualSpectrum,dualSpectrum,center_read,mul_assoc]
theorem ret_eq (n : Mode) (W : Test) (p : Duplex.Angles) (r s t : ℝ) :
    ret n W p r s t = dualImage (centered n W r) p s t := by
  change jac * (∫ q, dualSpectrum (cutGap n W r) p q * liftPair q ((s,t) + diagShift r)) =
    jac * (∫ q, dualSpectrum (centered n W r) p q * liftPair q (s,t))
  simp only [center_spectrum,lift_add,mul_assoc,mul_comm (liftPair _ (s,t))]
theorem ret_meas (h : Fast W) (n : Mode) (p : Duplex.Angles) (s t : ℝ) :
    Measurable (fun r => ret n W p r s t) := by
  simp only [ret_eq,dualImage,scaleBy,synth]
  exact measurable_const.mul (param_meas ((center_freq_meas h n p).mul
    (lift_meas measurable_snd measurable_const)))
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UCIntegral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W U S T : Test}
theorem centered_decay (h : Fast W) (n : Mode) :
    ∃ A : ℝ, ∀ r (z : Pair), ‖centered n W r z‖ * height z ≤
      A * Real.exp (-2*r) * expTail (z - diagShift r) := by
  simpa only [centered_eq,norm_mul,gate_norm,one_mul] using shifted_decay h n.neg
theorem center_int (h : Differential W U S T) (hw : Fast W)
    (hd : Fast (directionTest U S T)) (n : Mode) (z : Pair) (r : ℝ) :
    centered n W r z = ∫ v in Set.Ioi r, centered n (directionTest U S T) v z := by
  simp only [centered_eq,integral_const_mul,← primitive h hw hd]
theorem swap_center (h : Fast W) (n : Mode) (q : Pair) (r : ℝ) :
    (∫ v in Set.Ioi r, Spectral.read (centered n W v) q) =
      ∫ z, ∫ v in Set.Ioi r, centered n W v z * liftPair q z := by
  obtain ⟨A,hp⟩ := centered_decay h n
  have hm : Measurable (fun x : ℝ × Pair => centered n W x.1 x.2 * liftPair q x.2) :=
    (center_meas h n).mul (lift_meas measurable_const measurable_snd)
  have hb (v : ℝ) (z : Pair) : ‖centered n W v z * liftPair q z‖ ≤
      A * Real.exp (-2*v) * expTail (z - diagShift v) := by
    rw [norm_mul,lift_norm]
    exact hp v z
  have hi (v : ℝ) : Integrable (fun z => centered n W v z * liftPair q z) :=
    ((expTail_int.comp_sub_right (diagShift v)).const_mul _).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hb v))
  refine swap_identity (F:=fun v z => centered n W v z * liftPair q z) hm hi ⟨A*(∫ z, expTail z),fun v => ?_⟩ r
  apply (integral_mono (hi v).norm
    ((expTail_int.comp_sub_right (diagShift v)).const_mul _) (hb v)).trans_eq
  rw [integral_const_mul,integral_sub_right_eq_self,mul_right_comm]
theorem center_primitive (h : Differential W U S T) (hw : Fast W)
    (hd : Fast (directionTest U S T)) (n : Mode) (q : Pair) (r : ℝ) :
    Spectral.read (centered n W r) q =
      ∫ v in Set.Ioi r, Spectral.read (centered n (directionTest U S T) v) q := by
  rw [swap_center hd]
  simp only [Spectral.read,integral_mul_const,← center_int h hw hd]
theorem frequency_primitive (h : Differential W U S T) (hw : Fast W)
    (hd : Fast (directionTest U S T)) (n : Mode) (p : Duplex.Angles) (q : Pair) (r : ℝ) :
    dualSpectrum (centered n W r) p q =
      ∫ v in Set.Ioi r, dualSpectrum (centered n (directionTest U S T) v) p q := by
  simp only [dualSpectrum,integral_const_mul,← center_primitive h hw hd]
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UCPrimitive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {W U S T : Test}
theorem swap_dual (h : Good 10 W) (n : Mode) (p : Duplex.Angles) (z : Pair) (r : ℝ) :
    (∫ v in Set.Ioi r, synth (dualSpectrum (centered n W v) p) z.1 z.2) =
      ∫ q, ∫ v in Set.Ioi r, dualSpectrum (centered n W v) p q * liftPair q z := by
  obtain ⟨A,ha,hp⟩ := funded h n p
  refine swap_identity (F:=fun v q => dualSpectrum (centered n W v) p q * liftPair q z)
    ((center_freq_meas h.fast n p).mul (lift_meas measurable_snd measurable_const))
    (fun v => ?_) ⟨A*height z,fun v => ?_⟩ r
  · simp only [center_spectrum,mul_assoc,← lift_add]
    exact synth_integrable (reflected_int h n v p) _
  simp only [center_spectrum,mul_assoc,← lift_add,norm_mul,lift_norm]
  rw [integral_mul_const,height_add,height_shift]
  have hz := height_pos z
  apply (mul_le_mul_of_nonneg_right (hp v) (by positivity)).trans
  rw [rate,← mul_assoc A (height z)]
  have he : -6*v - 2*max v 0 + 6*v ≤ -2*v := by linarith [le_max_left v 0]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg ha hz.le))
  rw [Real.exp_add]
  exact le_of_eq (by ring)
theorem ret_primitive (h : Differential W U S T) (hw : Fast W)
    (hd : Good 10 (directionTest U S T)) (n : Mode) (p : Duplex.Angles) (s t r : ℝ) :
    ret n W p r s t = ∫ v in Set.Ioi r, ret n (directionTest U S T) p v s t := by
  simp only [ret_eq,dualImage,scaleBy,integral_const_mul]
  rw [swap_dual hd n p (s,t)]
  simp only [synth,integral_mul_const,← frequency_primitive h hw hd.fast]
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UDForward
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Packets
open scoped Real
def tensor (f g : ℝ → ℂ) (z : Pair) := conj (f z.1) * g z.2
def productSignal (j : Duplex.Angles) (z : Pair) :=
  (↑((2*π)^2:ℝ):ℂ) * tensor (Packets.sectionAt (dualPart j.1) 1)
    (Packets.sectionAt (dualPart j.2) 1) z
theorem tensor_int {f g : ℝ → ℂ} (h : Integrable f) (hh : Integrable g) :
    Integrable (tensor f g) := by
  rw [Measure.volume_eq_prod]
  have hc : Integrable (fun x => conj (f x)) := h.norm.mono'
    h.aestronglyMeasurable.star (.of_forall fun _ => (norm_conj _).le)
  exact hc.mul_prod hh
theorem forward (j : Duplex.Angles) :
    dualSpectrum (outer (signal initialPart)) j = productSignal j := by
  funext z
  rw [dualSpectrum,outer_read,outer,initial_moderate.scalar,initial_moderate.scalar,
    jointSymbol,productSignal,tensor,Packets.sectionAt,Packets.sectionAt,
    ← dual_identity j.1 _ (by simp),← dual_identity j.2 _ (by simp)]
  simp only [map_mul,conj_ofReal,ofReal_pow]
  ring
theorem all_freq : Frequencies (outer (signal initialPart)) := by
  refine ⟨initial_moderate.load,initial_moderate.load_flip,modes.direct_int,fun j => ?_⟩
  rw [forward]
  exact (tensor_int ((dual_moderate j.1).slice_int 1) ((dual_moderate j.2).slice_int 1)).const_mul _
theorem tensor_write (f g : ℝ → ℂ) (s t : ℝ) :
    synth (tensor f g) s t = tensor (scalarWrite f) (scalarWrite g) (s,t) := by
  rw [tensor,synth,Measure.volume_eq_prod,scalarWrite,scalarWrite,← integral_conj,← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [tensor,liftPair,map_mul,mul_mul_mul_comm]
theorem eval_image (j : Duplex.Angles) (s t : ℝ) :
    dualImage (outer (signal initialPart)) j s t =
      tensor (signal (dualPart j.1)) (signal (dualPart j.2)) (s,t) := by
  rw [dualImage,scaleBy,forward]
  simp only [synth,productSignal,mul_assoc,integral_const_mul]
  rw [jac,inv_mul_cancel_left₀ (ofReal_ne_zero.mpr (by positivity))]
  change synth (tensor (Packets.sectionAt (dualPart j.1) 1) (Packets.sectionAt (dualPart j.2) 1)) s t = _
  rw [tensor_write,
    show scalarWrite (Packets.sectionAt (dualPart j.1) 1) = _ from funext (dual_moderate j.1).synthesis,
    show scalarWrite (Packets.sectionAt (dualPart j.2) 1) = _ from funext (dual_moderate j.2).synthesis]
end GLPrime.Eisen.Higher.Oriented
end
end

-- Oriented.UDPacket
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Oriented
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
open Duplex (Frequencies Circuit dualSpectrum jointSymbol dual_meas joint_cont images dualImage)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Packets
open scoped Real
def partnerPacket (F : Part) (j : Duplex.Angles) :=
  joint 3 F (dualPart j.1) (dualPart j.2)
def faces (j : Duplex.Angles) : Face := fun s t =>
  tensor (signal (dualPart j.1)) (signal (dualPart j.2)) (s,t)
theorem matched {A : Circuit} (h : A.law) :
    Duplex.Matches A (fun s t => outer (signal initialPart) (s,t))
      (fun p => faces (A.angle p)) := by
  have hh := all_freq.matches (outer_cont initial_moderate.cont) h
  have he : dualImage (outer (signal initialPart)) = faces := by
    funext j s t
    exact eval_image j s t
  rw [he] at hh
  exact hh
theorem packet_good {F : Part} (h : Moderate F) (j : Duplex.Angles) (m : ℕ) :
    Good m (partnerPacket F j) :=
  joint_good h (dual_moderate j.1) (dual_moderate j.2) 3 m
theorem start_good {F : Part} (h : Moderate F) (m : ℕ) : Good m (start F) :=
  joint_good h initial_moderate initial_moderate 0 m
end GLPrime.Eisen.Higher.Oriented
end
end

-- Incline.Packet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
variable {x y s t u : ℝ} {F G : ℂ → ℂ} {neg : Bool}
variable {L R : Bool → ℕ → ℂ}
open Sampling (Action)
open Spectral (Pair scaleBy)
open Duplex (Circuit cross)
open Spectral (mult mult_strip shiftBy)
variable [NeZero f]
open Oriented (partnerPacket faces)
open Packets
def facing (ρ : DirichletCharacter ℂ f) (F : Part) (p : Bool) :=
  partnerPacket F (modes ρ p)
omit [NeZero f] in
lemma back_shift (ρ : DirichletCharacter ℂ f) (n : Bool) (H : Face) (x v : ℝ) (K : ℕ) :
    back ρ n (shiftBy H v) (x-v) K = back ρ n H x K := by
  refine sum_congr rfl fun d _ => tsum_congr fun p => ?_
  simp only [score,shiftBy]
  rw [show x-v-Real.log (↑(d^2):ℝ)-Real.log p.1+v =
      x-Real.log (↑(d^2):ℝ)-Real.log p.1 by ring,
    show x-v-Real.log (↑(d^2):ℝ)-Real.log p.2+v =
      x-Real.log (↑(d^2):ℝ)-Real.log p.2 by ring]
def reflect (ρ : DirichletCharacter ℂ f) (F : Part) (n p : Bool) (r x : ℝ) (K : ℕ) :=
  conj (angle ρ p) * back ρ n (facing ρ F p r) (Voronoi.shift K x-3*r) K
theorem Mark.packet [NeZero K] (hρ : Mark ρ) (hf : f ∣ base) (hk : base^2 ∣ K)
    (F : Part) (r x : ℝ) :
    direct ρ (start F r) x K = average
      (reflect ρ F false false r x K) (reflect ρ F true false r x K)
      (reflect ρ F false true r x K) (reflect ρ F true true r x K) := by
  have hs : start F r = scaleBy (signal F r)
      (fun s t => outer (signal initialPart) (s,t)) := by
    funext s t
    simp only [start,joint,zero_mul,add_zero,scaleBy,outer]
  have ha (p : Bool) : facing ρ F p r =
      shiftBy (scaleBy (signal F r) (faces (modes ρ p))) (3*r) := rfl
  simp only [hs,reflect,ha,back_shift]
  exact (Oriented.matched (hρ.law hf hk x)).mul (signal F r)
end GLPrime.Eisen.Higher.Incline
end
end

-- Incline.Rotate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Incline
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open GLPrime.Registry (firstMod lastMod new_fibers)
open General (combine combine_nat)
open Rankin (phaseSum lift_unit)
variable [NeZero q]
open Weyl
open Oriented (Mode gate)
variable {neg : Bool}
lemma Mark.scale (hρ : Mark ρ) (hf : f ∣ q) {u : ZMod q} (hu : IsUnit u)
    (z : ZMod q) :
    phaseSum (ρ.changeLevel hf) (u*z) =
      (ρ.changeLevel hf u) * phaseSum (ρ.changeLevel hf) z := by
  let ψ := ρ.changeLevel hf
  have hs : ψ u ^ 2 = 1 := by
    rw [show ψ u = _ from lift_unit hf ρ hu]
    exact hρ.square (hu.map _)
  change phaseSum ψ _ = ψ u * phaseSum ψ z
  rw [phaseSum,phaseSum,← Equiv.sum_comp hu.unit.mulLeft (fun t => stdAddChar (z*t) * ψ t),mul_sum]
  refine sum_congr rfl fun t _ => ?_
  change _ = ψ u * (stdAddChar (z*(u*t))*ψ (u*t))
  rw [map_mul ψ u,mul_comm u z,mul_assoc z u,
    show ∀ a b : ℂ, ψ u * (a * (ψ u*b)) = (ψ u)^2 * (a*b) by intros;ring,hs,one_mul]
lemma Mark.empty (hρ : Mark ρ) (hf : f ∣ q) (m : ℕ) :
    crest ρ false q m m = 0 := by
  have h : ρ.changeLevel hf ≠ 1 := mt (changeLevel_eq_one_iff hf).mp hρ.nontrivial
  rw [← flagged ρ hf,phaseSum]
  simpa only [diff,Bool.false_eq_true,ite_false,sub_self,zero_mul,AddChar.map_zero_eq_one,one_mul]
    using MulChar.sum_eq_zero_of_ne_one h
def reverseSign (ρ : DirichletCharacter ℂ f) (neg : Bool) (m n : ℕ) :=
  if neg = false ∧ m<n then ρ (-1) else 1
theorem Mark.spin (hρ : Mark ρ) (hf : f ∣ q) (m n : ℕ) (neg : Bool) :
    crest ρ neg q m n =
      reverseSign ρ neg m n * crest ρ false q (gap neg m n) 0 := by
  rw [← flagged ρ hf,← flagged ρ hf]
  by_cases h : neg = false ∧ m<n
  · rw [reverseSign,ite_eq_left h,h.1]
    have H : diff q false m n = (-1:ZMod q) * diff q false (gap false m n) 0 := by
      simp [diff,gap,Nat.sub_eq_zero_of_le h.2.le,Nat.cast_sub h.2.le]
    rw [H,hρ.scale hf isUnit_one.neg,lift_unit _ _ isUnit_one.neg,map_neg,map_one]
  have H : diff q neg m n = diff q false (gap neg m n) 0 := by
    cases neg
    · have hn := le_of_not_gt (fun hm => h ⟨rfl,hm⟩)
      simp [diff,gap,Nat.sub_eq_zero_of_le hn,Nat.cast_sub hn]
    simp [diff,gap]
    ring
  rw [H,reverseSign,ite_eq_right h,one_mul]
theorem Mark.twirl (hρ : Mark ρ) (hf : f ∣ q) (hv : v.Coprime q) (i : ℕ) :
    crest ρ false q (i*v) 0 = ρ v * crest ρ false q i 0 := by
  have he : diff q false (i*v) 0 = (v:ZMod q)*diff q false i 0 := by
    simp [diff,mul_comm]
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hv
  rw [← flagged ρ hf,← flagged ρ hf,he,hρ.scale hf hu,lift_unit _ _ hu,map_natCast]
def orient (ρ : DirichletCharacter ℂ f) (neg : Bool) : Mode :=
  ⟨neg,decide (¬ρ.Even)⟩
omit [NeZero q] in
lemma orient_sign (ρ : DirichletCharacter ℂ f) (neg : Bool) (s : ℝ)
    (hm : 0 < m) (hn : 0 < n) :
    gate (orient ρ neg) (s-Real.log n-(s-Real.log m)) = reverseSign ρ neg m n := by
  have hi : s-Real.log n-(s-Real.log m)<0 ↔ m<n := by
    rw [sub_neg,sub_lt_sub_iff_left,Real.log_lt_log_iff (by positivity) (by positivity),
      Nat.cast_lt]
  unfold Oriented.gate
  simp only [hi]
  rcases ρ.even_or_odd with h|h
  · simp [orient,reverseSign,h,show ρ (-1)=1 from h]
  simp [orient,reverseSign,h.not_even,show ρ (-1)= -1 from h]
end GLPrime.Eisen.Higher.Incline
end
end

-- Crossing.Side
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
abbrev Side := Option Bool
def polarity (o : Side) := o.getD false
def along (ρ : DirichletCharacter ℂ f) (o : Side) (d : ℕ) :=
  if o.isSome then ρ d else 1
def across (ρ : DirichletCharacter ℂ f) (o : Side) (b : ℕ) :=
  if o.isSome then 1 else ρ b
def patch (ρ : DirichletCharacter ℂ f) (o : Side) (p : Indices) :=
  if o.isSome then crest ρ (polarity o) level p.1 p.2
  else ρ p.2 * Paired.badge false p
def sealAt (ρ : DirichletCharacter ℂ f) (o : Side) (d q : ℕ) (p : Indices) :=
  along ρ o (d*q) * patch ρ o p
def cell (ρ : DirichletCharacter ℂ f) (o : Side) (F : Face) (x : ℝ) (d q : ℕ) :=
  if o.isSome then backCell ρ (polarity o) F x d q else directCell ρ F x d q
def lay (ρ : DirichletCharacter ℂ f) (o : Side) (F : Face) (x : ℝ) (K : ℕ) :=
  if o.isSome then back ρ (polarity o) F x K else direct ρ F x K
def matchAt (ρ : DirichletCharacter ℂ f) (o : Side) (d q : ℕ) (f₀ : Indices → ℂ) :=
  ∑' p, sealAt ρ o d q p * matchRow (polarity o) q f₀ p
variable {o : Side}
lemma along_bound (ρ : DirichletCharacter ℂ f) (o : Side) (a : ℕ) :
    ‖along ρ o a‖ ≤ 1 := by
  unfold along
  split
  · exact ρ.norm_le_one _
  simp
lemma across_bound (ρ : DirichletCharacter ℂ f) (o : Side) (a : ℕ) :
    ‖across ρ o a‖ ≤ 1 := by
  unfold across
  split
  · simp
  exact ρ.norm_le_one _
variable [NeZero f]
lemma patch_bound (ρ : DirichletCharacter ℂ f) (o : Side) (p : Indices) :
    ‖patch ρ o p‖ ≤ (units level).card := by
  unfold patch
  split
  · exact crest_bound _ _ _ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ρ.norm_le_one _)).trans (Paired.badge_bound _ _)
lemma sealAt_bound (ρ : DirichletCharacter ℂ f) (o : Side) (d q : ℕ) (p : Indices) :
    ‖sealAt ρ o d q p‖ ≤ (units level).card := by
  rw [sealAt,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (along_bound _ _ _)).trans (patch_bound _ _ _)
omit [NeZero f] in
lemma lay_level (ρ : DirichletCharacter ℂ f) (o : Side) (F : Face) (x : ℝ) (q : ℕ) :
    lay ρ o F x (level*q) =
      ∑ d ∈ q.divisors, cell ρ o F x d (level*(q/d)) := by
  have hh : lay ρ o F x (level*q) =
      ∑ d ∈ (level*q).divisors, cell ρ o F x d (level*q/d) := by
    cases o <;> rfl
  rw [hh]
  by_cases hq : q=0
  · simp [hq]
  have h₀ : level*q ≠ 0 := mul_ne_zero (NeZero.ne _) hq
  have hd : q.divisors ⊆ (level*q).divisors := fun d hh =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hh).trans (dvd_mul_left _ _),h₀⟩
  rw [← sum_subset hd]
  · exact sum_congr rfl fun d hd => by rw [Nat.mul_div_assoc level (Nat.dvd_of_mem_divisors hd)]
  intro d hd hn
  have hu : ¬ d.Coprime base := fun h => hn (Nat.mem_divisors.mpr
    ⟨(h.pow_right 2).dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hd),hq⟩)
  simp [cell,directCell,backCell,score,Paired.dead hu]
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Whole
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {a b : ℕ}
lemma sealed_sum (hf : f ∣ base) (hF : Regular F) (hd : 0 < d)
    (hc : q.Coprime base) (x : ℝ) (ha : a ∈ q.divisors) :
    HasSum (fun p : Indices =>
      sealAt ρ o d q p * (score F x d p * ram (polarity o) (q/a) p.1 p.2))
      (along ρ o a * cell ρ o F x d (level*(q/a))) := by
  have hs := (hF.has_cell hd (quotient_ne ha) (polarity o) x).summable.norm
  have hh := hs.mul_left ((units level).card:ℝ)
  have : NeZero (q/a) := ⟨quotient_ne ha⟩
  have h : Summable (fun p : Indices => sealAt ρ o d q p *
      (score F x d p * ram (polarity o) (q/a) p.1 p.2)) := by
    exact hh.of_norm_bounded fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (sealAt_bound _ _ _ _ _) (norm_nonneg _)
  have hco := ((prime_to _).mpr hc).symm.of_dvd_right (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha))
  convert h.hasSum using 1
  have hl : f ∣ level := hf.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  cases o with
  | none =>
    simp only [cell,polarity,along,Option.isSome_none,Bool.false_eq_true,ite_false,
      directCell,sealAt,patch,one_mul,Paired.badge,Option.getD_none]
    refine tsum_congr fun p => ?_
    rw [Paired.ram_factor _ _ _ (NeZero.ne _) (quotient_ne ha) hco]
    ring
  | some n =>
    simp only [cell,polarity,along,Option.isSome_some,ite_true,backCell,sealAt,patch,
      Option.getD_some,← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [separated _ hl hco]
    have hj : ρ (d*q:ℕ) = ρ d * (ρ a * ρ (q/a:ℕ)) := by
      rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha),Nat.cast_mul,
        map_mul]
    rw [hj]
    ring
lemma whole (hf : f ∣ base) (hF : Regular F) (hd : 0 < d)
    (hq : q ≠ 0) (hc : q.Coprime base) (x : ℝ) :
    (∑ a ∈ q.divisors, along ρ o a * cell ρ o F x d (level*(q/a))) =
      (q:ℂ) * matchAt ρ o d q (score F x d) := by
  have : NeZero q := ⟨hq⟩
  have h := hasSum_sum (s:=q.divisors) fun a ha => sealed_sum (o:=o) (ρ:=ρ) hf hF hd hc x ha
  rw [← h.tsum_eq,matchAt,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [← mul_sum,← mul_sum,ram_sum,matchRow]
  split <;> ring
theorem weighted (hf : f ∣ base) (hF : Regular F) (hc : h.Coprime base)
    (ρ : DirichletCharacter ℂ f) (o : Side) (x : ℝ) :
    (h:ℂ)⁻¹ * (∑ a ∈ h.divisors, along ρ o a * lay ρ o F x (level*(h/a))) =
      ∑ d ∈ h.divisors, (d:ℂ)⁻¹ * matchAt ρ o d (h/d) (score F x d) := by
  have eq : (∑ a ∈ h.divisors, along ρ o a * lay ρ o F x (level*(h/a))) =
      ∑ a ∈ h.divisors, ∑ d ∈ (h/a).divisors, along ρ o a * cell ρ o F x d (level*((h/d)/a)) := by
    simp only [lay_level,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul h d a,mul_comm d a,Nat.div_div_eq_div_mul]
  rw [eq,Voronoi.swap (n:=h) (fun a d => along ρ o a * cell ρ o F x d (level*((h/d)/a))),mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [whole hf hF (Nat.pos_of_mem_divisors hd) (quotient_ne hd)
    (hc.of_dvd_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))) x]
  have hh : (h:ℂ) = (d:ℂ) * ↑(h/d) := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hx := Nat.cast_ne_zero (R:=ℂ) |>.mpr (quotient_ne hd)
  rw [hh,mul_inv,mul_assoc,inv_mul_cancel_left₀ hx]
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Portion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
def ticket (ρ : DirichletCharacter ℂ f) (o : Side) (p : Point) :=
  across ρ o p.1 * sealAt ρ o p.2.2.1 p.2.2.2.1 p.2.2.2.2
lemma ticket_bound (ρ : DirichletCharacter ℂ f) (o : Side) (p : Point) :
    ‖ticket ρ o p‖ ≤ (units level).card := by
  rw [ticket,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (across_bound _ _ _)).trans
    (sealAt_bound _ _ _ _ _)
def mark (ρ : DirichletCharacter ℂ f) (o : Side) (p : Point) :=
  if valid (Weyl.key p) then ticket ρ o p else 0
def bundle (ρ : DirichletCharacter ℂ f) (o : Side) (g : Point → ℂ) :=
  fun p => mark ρ o p * g p
lemma bundled {g : Point → ℂ} (hg : Summable g) (ρ : DirichletCharacter ℂ f) (o : Side) :
    Summable (bundle ρ o g) := by
  refine (hg.norm.mul_left ((units level).card:ℝ)).of_norm_bounded fun p => ?_
  rw [bundle,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mark]
  split
  · exact ticket_bound _ _ _
  simp
def portion (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ) (k : ℕ × ℕ) :=
  fun p => ticket ρ o p * part (polarity o) W x t k p
lemma portion_sum (he : Summable (entry (polarity o) W x t)) (k : ℕ × ℕ) :
    Summable (portion ρ o W x t k) := by
  refine ((part_sum he k).norm.mul_left ((units level).card:ℝ)).of_norm_bounded fun p => ?_
  rw [portion,norm_mul]
  exact mul_le_mul_of_nonneg_right (ticket_bound ρ o p) (norm_nonneg _)
omit [NeZero f] in
theorem reduce_portion (h : Summable (portion ρ o W x t (c,v))) :
    (∑' p, portion ρ o W x t (c,v) p) =
      ∑ b ∈ v.divisors, ∑ d ∈ (v/b).divisors, ∑' p : Indices,
        portion ρ o W x t (c,v) (b,c,d,v/b/d,p) := by
  rw [h.tsum_prod,tsum_eq_sum (s:=v.divisors)]
  · refine sum_congr rfl fun b _ => ?_
    have hb := h.prod_factor b
    rw [hb.tsum_prod,tsum_eq_single c]
    · have hc := hb.prod_factor c
      rw [hc.tsum_prod,tsum_eq_sum (s:=(v/b).divisors)]
      · refine sum_congr rfl fun d _ => ?_
        rw [(hc.prod_factor d).tsum_prod,tsum_eq_single (v/b/d)]
        intro j hj
        exact Weyl.tsum_eq_zero fun ⟨m,n⟩ => Classical.byContradiction fun hz => hj (Weyl.support (right_ne_zero_of_mul hz)).2.2.2
      intro d hd
      exact Weyl.tsum_eq_zero fun ⟨j,m,n⟩ => Classical.byContradiction fun hz => hd (Weyl.support (right_ne_zero_of_mul hz)).2.2.1
    intro i hi
    exact Weyl.tsum_eq_zero fun ⟨d,j,m,n⟩ => Classical.byContradiction fun hz => hi (Weyl.support (right_ne_zero_of_mul hz)).2.1
  intro b hb
  exact Weyl.tsum_eq_zero fun ⟨i,d,j,m,n⟩ => Classical.byContradiction fun hz => hb (Weyl.support (right_ne_zero_of_mul hz)).1
omit [NeZero f] in
theorem sum_portion (h : Summable (portion ρ o W x t (c,v))) :
    (∑' p, portion ρ o W x t (c,v) p) =
      ∑ b ∈ v.divisors, across ρ o b * (b:ℂ)⁻¹ * (c:ℂ)⁻¹ *
        ∑ d ∈ (v/b).divisors, (d:ℂ)⁻¹ * matchAt ρ o d (v/b/d)
          (score (W (arg t c v)) (lengthAt x b c) d) := by
  rw [reduce_portion h]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  simp only [portion,ticket,part_eq hb hd,matchAt,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  ring
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Tower
section
namespace GLPrime.BaseCrossingTower
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BaseCrossingTower
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
def pile (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ) (k : ℕ × ℕ) :=
  let c := k.1
  let v := k.2
  (v:ℂ)⁻¹ * (c:ℂ)⁻¹ * ∑ b ∈ v.divisors, across ρ o b * ∑ a ∈ (v/b).divisors,
    along ρ o a * lay ρ o (W (arg t c v)) (lengthAt x b c) (level*(v/b/a))
theorem pile_value (hf : f ∣ base) (hW : Admissible W) (ρ : DirichletCharacter ℂ f) (o : Side) (x t : ℝ)
    (c v : ℕ) (hv : v.Coprime base) (h : Summable (portion ρ o W x t (c,v))) :
    pile ρ o W x t (c,v) = ∑' p, portion ρ o W x t (c,v) p := by
  rw [sum_portion h]
  simp only [pile]
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← weighted hf (hW (arg t c v)) (hv.of_dvd_left (Nat.div_dvd_of_dvd
    (Nat.dvd_of_mem_divisors hb))) ρ o (lengthAt x b c)]
  have he : (v:ℂ)⁻¹ = (b:ℂ)⁻¹ * (↑(v/b):ℂ)⁻¹ := by
    rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]
  rw [he]
  ring
def family (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ) (k : ℕ × ℕ) :=
  if valid k then pile ρ o W x t k else 0
def moment (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ) :=
  ∑' p, bundle ρ o (entry (polarity o) W x (t-Real.log level)) p
theorem family_sum (hf : f ∣ base) {x t : ℝ} (hW : Admissible W)
    (h : Summable (entry (polarity o) W x (t-Real.log level))) :
    HasSum (family ρ o W x (t-Real.log level)) (moment ρ o W x t) := by
  refine ((bundled h ρ o).hasSum.tsum_fiberwise Weyl.key).congr_fun ?_
  rintro ⟨c,v⟩
  rw [GLPrime.BaseCrossingTower.tsum_subtypeBase,family]
  by_cases hk : valid (c,v)
  · rw [ite_eq_left hk,pile_value hf hW ρ o _ _ _ _ hk.2 (portion_sum h _)]
    exact tsum_congr fun p => by
      by_cases hu : Weyl.key p = (c,v) <;>
        simp [portion,part,bundle,mark,Set.indicator,hu,hk]
  rw [ite_eq_right hk]
  symm
  exact Weyl.tsum_eq_zero fun p => by
    by_cases hu : Weyl.key p = (c,v) <;>
      simp [bundle,mark,Set.indicator,hu,hk]
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Swap
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Incline (angle facing modes)
open Packets (Part start Moderate)
open GapAnalysis (Good)
variable {D : Part}
omit [NeZero f] in
theorem turn (ρ : DirichletCharacter ℂ f) (W : Joint) (x t : ℝ) (c v : ℕ) :
    pile ρ none W x t (c,v) = (v:ℂ)⁻¹ * (c:ℂ)⁻¹ *
      ∑ a ∈ v.divisors, ∑ b ∈ (v/a).divisors,
        ρ b * direct ρ (W (arg t c v)) (lengthAt x b c) (level*(v/a/b)) := by
  simp only [pile,across,along,Option.isSome_none,Bool.false_eq_true,ite_false,one_mul,
    lay]
  refine congrArg ((v:ℂ)⁻¹ * (c:ℂ)⁻¹ * ·) ?_
  simp only [mul_sum]
  rw [Voronoi.swap (n:=v) (fun b a =>
    ρ b * direct ρ (W (arg t c v)) (lengthAt x b c) (level*(v/b/a)))]
  exact sum_congr rfl fun a _ => sum_congr rfl
    fun b _ => by rw [reverse_levels v a b]
def mix (ρ : DirichletCharacter ℂ f) (a b c d : ℂ) :=
  average (conj (angle ρ false)*a) (conj (angle ρ false)*b)
    (conj (angle ρ true)*c) (conj (angle ρ true)*d)
def returnPile (ρ : DirichletCharacter ℂ f) (D : Part) (x t : ℝ) (k : ℕ × ℕ) (n p : Bool) :=
  pile ρ (some n) (facing ρ D p) (3*t-x) (t-Real.log level) k
theorem exchange (hρ : Mark ρ) (hf : f ∣ base) (D : Part) (x t : ℝ) (k : ℕ × ℕ) :
    pile ρ none (start D) x (t-Real.log level) k =
      mix ρ (returnPile ρ D x t k false false) (returnPile ρ D x t k true false)
        (returnPile ρ D x t k false true) (returnPile ρ D x t k true true) := by
  obtain ⟨c,v⟩ := k
  rw [turn]
  let g := fun (neg : Bool) (p : Bool) (a b : ℕ) =>
    ρ b * back ρ neg (facing ρ D p (arg (t-Real.log level) c v)) (lengthAt (3*t-x) a c)
      (level*(v/a/b))
  trans (v:ℂ)⁻¹ * (c:ℂ)⁻¹ *
    ∑ a ∈ v.divisors, ∑ b ∈ (v/a).divisors,
      mix ρ (g false false a b) (g true false a b) (g false true a b) (g true true a b)
  · refine congrArg ((v:ℂ)⁻¹ * (c:ℂ)⁻¹ * ·) (sum_congr rfl fun a ha =>
      sum_congr rfl fun b hb => ?_)
    have : NeZero (level*(v/a/b)) := ⟨mul_ne_zero (NeZero.ne _) (quotient_ne hb)⟩
    rw [hρ.packet hf (dvd_mul_right level (v/a/b))]
    simp only [Incline.reflect,Paired.newLength ha hb,mix,average,g]
    ring
  simp only [mix,average,← sum_div,sum_sub_distrib,sum_add_distrib,g,returnPile,pile,across,
    along,lay,Option.isSome_some,ite_true,one_mul,polarity,Option.getD_some]
  simp_rw [← mul_sum]
  ring
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Identity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Incline (angle facing modes)
open Packets (Part start Moderate)
open GapAnalysis (Good)
variable {D : Part}
omit [NeZero f] in
lemma mix_sum {ι : Type} {a b c d : ι → ℂ} {A B C D : ℂ}
    (ρ : DirichletCharacter ℂ f)
    (ha : HasSum a A) (hb : HasSum b B) (hc : HasSum c C) (hd : HasSum d D) :
    HasSum (fun i => mix ρ (a i) (b i) (c i) (d i)) (mix ρ A B C D) :=
  Paired.average_sum (ha.mul_left _) (hb.mul_left _) (hc.mul_left _) (hd.mul_left _)
lemma good_sum (hf : f ∣ base) (h : Good 11 W) (ρ : DirichletCharacter ℂ f)
    (o : Side) (x t : ℝ) :
    HasSum (family ρ o W x (t-Real.log level)) (moment ρ o W x t) :=
  family_sum hf (h.fast.valid (polarity o)).admissible (h.fast.valid _ _ _)
def returned (ρ : DirichletCharacter ℂ f) (D : Part) (x t : ℝ) (n p : Bool) :=
  moment ρ (some n) (facing ρ D p) (3*t-x) t
theorem identity (hρ : Mark ρ) (hf : f ∣ base) (hD : Moderate D) (x t : ℝ) :
    moment ρ none (start D) x t =
      mix ρ (returned ρ D x t false false) (returned ρ D x t true false)
        (returned ρ D x t false true) (returned ρ D x t true true) := by
  have hs (n p : Bool) := good_sum hf (Oriented.packet_good hD (modes ρ p) 11)
    ρ (some n) (3*t-x) t
  refine (good_sum hf (Oriented.start_good hD 11) ρ none x t).unique ?_
  exact (mix_sum ρ (hs false false) (hs true false) (hs false true) (hs true true)).congr_fun
    fun k => by
      simp only [family]
      split
      · exact exchange hρ hf D x t k
      simp [mix,average]
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Incline (angle facing modes)
open Packets (Part start Moderate)
open GapAnalysis (Good)
variable {D : Part}
open Paired (included onlyRays only_sum constant vol)
open Quartic.Select (mu sum_mobius)
variable {θ η C : ℝ} {g : Face}
def diagonal (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ) :=
  ∑' p, bundle ρ o (diag (polarity o) W x (t-Real.log level)) p
def remainder (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ) :=
  ∑' p, bundle ρ o (off (polarity o) W x (t-Real.log level)) p
theorem break_up (h : Valid (polarity o) W) (x t : ℝ) :
    moment ρ o W x t = diagonal ρ o W x t + remainder ρ o W x t := by
  unfold moment diagonal remainder
  rw [← (bundled (diag_sum (h x _)) ρ o).tsum_add (bundled (off_sum (h x _)) ρ o)]
  exact tsum_congr fun p => by simp only [bundle,entry_split,mul_add]
omit [NeZero f] in
lemma no_diag (hρ : Mark ρ) (hf : f ∣ base) (n : Bool) (W : Joint) (x t : ℝ) :
    diagonal ρ (some n) W x t = 0 := by
  apply Weyl.tsum_eq_zero
  rintro ⟨b,c,d,j,m,l⟩
  cases n
  · have hh : f ∣ level := hf.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    by_cases he : m=l
    · subst l
      simp [bundle,mark,ticket,sealAt,patch,polarity,hρ.empty hh]
    simp [bundle,Weyl.diag,polarity,gap_zero,he]
  simp only [bundle,Weyl.diag,polarity,Option.getD_some,gap,ite_true]
  split
  next h => rw [amp_zero (Or.inl (by omega)),zero_mul,mul_zero]
  simp
def single (ρ : DirichletCharacter ℂ f) (p : Ray) := ρ p.1 * ρ p.2.2.2
def collect (ρ : DirichletCharacter ℂ f) (J : Ray → ℂ) (p : Ray) :=
  single ρ p * onlyRays J p
omit [NeZero f] in
lemma single_bound (ρ : DirichletCharacter ℂ f) (p : Ray) : ‖single ρ p‖ ≤ 1 := by
  rw [single,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ρ.norm_le_one _)).trans (ρ.norm_le_one _)
omit [NeZero f] in
lemma collect_sum (ρ : DirichletCharacter ℂ f) {J : Ray → ℂ} (h : Summable J) :
    Summable (collect ρ J) :=
  (only_sum h).norm.of_norm_bounded fun p => by
    rw [collect,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (single_bound _ _)
omit [NeZero f] in
lemma embedded (ρ : DirichletCharacter ℂ f) (p : Ray) (j : ℕ) :
    mark ρ none (embed (p,j)) = single ρ p * Paired.mark false (embed (p,j)) := by
  rw [mark,Paired.mark,mul_ite,mul_zero]
  congr 1
  obtain ⟨b,c,d,m⟩ := p
  simp [single,ticket,sealAt,embed,across,along,patch,tail,mul_assoc]
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Principal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side}
variable {c b a : ℕ} {neg : Bool}
open Incline (angle facing modes)
open Packets (Part start Moderate)
open GapAnalysis (Good)
variable {D : Part}
open Paired (included onlyRays only_sum constant vol)
open Quartic.Select (mu sum_mobius)
variable {θ η C : ℝ} {g : Face}
open Paired (finite by_shift exp_nat)
def sample (ρ : DirichletCharacter ℂ f) (W : Joint) (x t : ℝ) :=
  ∑' p, collect ρ (sampleLine W x t) p
def principal (ρ : DirichletCharacter ℂ f) (g : Face) (x : ℝ) := ∑' p, collect ρ (lead g x) p
lemma integration (ρ : DirichletCharacter ℂ f) (h : Profile W g θ η C) (hw : Valid false W) :
    Approx θ η (sample ρ W) (principal ρ g) := by
  refine ⟨C * damped θ,mul_nonneg h.hc (damped_nn _),fun x t => ?_⟩
  have hs := collect_sum ρ (diagonal_sum (hw x t)).summable
  have hl := collect_sum ρ (h.leading_sum hw x)
  rw [sample,principal,← (hs.hasSum.sub (hl.hasSum.mul_left (Real.exp t:ℂ))).tsum_eq,
    mul_right_comm]
  refine tsum_of_norm_bounded ((damp_sum h.hθ).hasSum.mul_left _) (fun p => ?_)
  simp only [collect,mul_left_comm (Real.exp t:ℂ) (single ρ p),← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (single_bound ρ p)).trans ?_
  unfold onlyRays
  by_cases hp : included p
  · simp only [hp,ite_true]
    exact h.price x t p
  have hh := h.hc
  simp only [hp,ite_false,mul_zero,sub_zero,norm_zero]
  exact mul_nonneg (by positivity) (damp_nn _ _)
lemma averaged (ρ : DirichletCharacter ℂ f) (hw : Valid false W) (x t : ℝ) (p : Ray) :
    HasSum (fun j => bundle ρ none (Weyl.diag false W x t) (embed (p,j)))
      (∑ e ∈ base.divisors, (vol*mu e) * collect ρ (sampleLine W x (t-Real.log e)) p) := by
  have h := (Paired.averaged hw x t p).mul_left (single ρ p)
  rw [mul_sum] at h
  simp only [collect,mul_left_comm (vol * _) (single ρ p)]
  refine h.congr_fun fun j => ?_
  rw [bundle,embedded,Paired.bundle,mul_assoc]
theorem exact_d [NeZero f] (ρ : DirichletCharacter ℂ f) (hw : Valid false W) (x t : ℝ) :
    diagonal ρ none W x t =
      ∑ e ∈ base.divisors, (vol*mu e) * sample ρ W x (t-Real.log level-Real.log e) := by
  let u := t-Real.log level
  have hg := bundled (diag_sum (hw x u)) ρ none
  have he : HasSum (bundle ρ none (Weyl.diag false W x u) ∘ embed) (diagonal ρ none W x t) := by
    refine (embed_inj.hasSum_iff ?_).mpr hg.hasSum
    rintro ⟨b,c,d,j,m,n⟩ hn
    have hm : m ≠ n := by
      rintro rfl
      exact hn ⟨((b,c,d,m),j),rfl⟩
    simp [bundle,Weyl.diag,gap_zero,hm]
  have hr := he.prod_fiberwise (averaged ρ hw x u)
  exact hr.unique (hasSum_sum (s:=base.divisors) fun e _ =>
    (collect_sum ρ (diagonal_sum (hw x (u-Real.log e))).summable).hasSum.mul_left (vol*mu e))
theorem diagonal_main [NeZero f] (ρ : DirichletCharacter ℂ f) (h : Profile W g θ η C) (hw : Valid false W) :
    Approx θ η (diagonal ρ none W) (fun x => constant * principal ρ g x) := by
  have he := finite base.divisors
    (fun e x t => (vol*mu e)*sample ρ W x (t-Real.log level-Real.log e))
    (fun e x => vol*mu e*E (-Real.log level-Real.log e)*principal ρ g x)
    (fun e _ => by_shift (integration ρ h hw) _ _ _)
  have hz : ∀ x, constant * principal ρ g x =
      ∑ e ∈ base.divisors, vol*mu e*E (-Real.log level-Real.log e)*principal ρ g x := by
    intro x
    rw [constant,← sum_mobius,mul_sum,sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [sub_eq_add_neg,E_add,exp_nat (NeZero.ne level),exp_nat (Nat.pos_of_mem_divisors he).ne']
    ring
  simpa only [← exact_d ρ hw,← hz] using he
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Incline (angle facing modes)
open Packets (Part start Moderate)
open GapAnalysis (Good)
variable {D : Part}
open Paired (included onlyRays only_sum constant vol)
open Quartic.Select (mu sum_mobius)
variable {θ η C : ℝ} {g : Face}
open Paired (slow slow_sub slow_avg slow_mul)
open Packets (profile rho density_eq initial_moderate joint_zero joint_fast)
def Reduction (ρ : DirichletCharacter ℂ f) :=
  ∀ {W : Joint}, Good 11 W → ∀ o, slow (fun t => remainder ρ o W (3*t) (2*t))
def smoothed (ρ : DirichletCharacter ℂ f) (x : ℝ) :=
  ∑' p : Ray, collect ρ (fun a => Weyl.factor a *
    ((Real.exp (-modShift a):ℂ) * (rho (x-rayShift a):ℂ))) p
lemma central (ρ : DirichletCharacter ℂ f) :
    Approx loss loss (diagonal ρ none (start (fun _ => 1))) (fun x => constant * smoothed ρ x) := by
  have he : principal ρ profile = smoothed ρ := by
    funext x
    simp only [principal,collect,onlyRays,lead,density_eq,smoothed]
  rw [← he]
  have hw := Oriented.start_good Moderate.one 11
  obtain ⟨C,h⟩ := (hw.initial (joint_zero Moderate.one initial_moderate initial_moderate)
      (joint_fast Moderate.one.advance initial_moderate initial_moderate 0)).profile
  exact diagonal_main ρ h (hw.fast.valid _)
lemma central_slow (hρ : Mark ρ) (hf : f ∣ base) (hc : Reduction ρ) :
    slow (fun t => diagonal ρ none (start (fun _ => 1)) (3*t) (2*t)) := by
  let D : Part := fun _ => 1
  have hw := Oriented.start_good Moderate.one 11
  have hu (p : Bool) : Good 11 (facing ρ D p) := Oriented.packet_good Moderate.one _ _
  have hp (n p : Bool) : slow (fun t =>
      conj (angle ρ p)*returned ρ D (3*t) (2*t) n p) := by
    convert slow_mul (conj (angle ρ p)) (hc (hu p) (some n)) using 1
    funext t
    rw [returned,show 3*(2*t)-3*t = 3*t by ring,break_up ((hu p).fast.valid _),
      no_diag hρ hf,zero_add]
  convert slow_sub (slow_avg (hp false false) (hp true false) (hp false true) (hp true true))
    (hc hw none) using 1
  funext t
  have h := identity hρ hf Moderate.one (3*t) (2*t)
  rw [break_up (hw.fast.valid _)] at h
  exact eq_sub_of_add_eq h
theorem decay (hρ : Mark ρ) (hf : f ∣ base) (hc : Reduction ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      ‖smoothed ρ x‖ ≤ C * Real.exp (-(13/20)*x) := by
  obtain ⟨A,hA,h₁⟩ := central_slow hρ hf hc
  obtain ⟨B,hB,h₂⟩ := central ρ
  have hh := norm_pos_iff.mpr (Paired.constant_ne (Λ:=Λ))
  refine ⟨(A+B)/‖constant‖,by positivity,fun x hx => ?_⟩
  have h := h₁ (x/3)
  dsimp only at h h₂
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] at h
  have h' := (norm_sub_le _ _).trans (add_le_add h (h₂ x (2*(x/3))))
  rw [sub_sub_cancel,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h'
  rw [div_mul_eq_mul_div,le_div_iff₀ hh,mul_comm _ ‖constant‖,
    ← mul_le_mul_iff_right₀ (Real.exp_pos (2*(x/3)))]
  refine h'.trans ?_
  rw [mul_left_comm (Real.exp _),← Real.exp_add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by unfold Paired.rate;linarith)) hA) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by unfold loss;linarith)) hB)
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Split
section
namespace GLPrime.BaseCrossingSplit
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BaseCrossingSplit
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Residual (Exact smooth_ne smooth_unit)
open Paired (PartLevel badgeAt chosen weightedEntry admissible_member flipped_cell pick pick_spec exchangeAt)
open Oriented (Mode flipGap)
open Incline (orient reverseSign)
variable {i₀ : PartLevel}
def mode (ρ : DirichletCharacter ℂ f) (o : Side) : Mode :=
  ⟨polarity o,if o.isSome then decide (¬ρ.Even) else false⟩
def label (ρ : DirichletCharacter ℂ f) (o : Side) (i : PartLevel) :=
  if o.isSome then crest ρ false level i.val 0 else badgeAt i
def extra (ρ : DirichletCharacter ℂ f) (o : Side) (c d j : ℕ) :=
  across ρ o c * along ρ o (d*j)
def post (ρ : DirichletCharacter ℂ f) (o : Side) (p : Point) :=
  extra ρ o p.2.1 p.2.2.1 p.2.2.2.1 * across ρ o p.2.2.2.2.2
def direction (ρ : DirichletCharacter ℂ f) (o : Side) (m n : ℕ) :=
  if o.isSome then reverseSign ρ (polarity o) m n else 1
omit [NeZero f] in
lemma post_bound (ρ : DirichletCharacter ℂ f) (o : Side) (p : Point) : ‖post ρ o p‖ ≤ 1 := by
  rw [post,extra,norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _)
    (across_bound _ _ _)).trans (along_bound _ _ _))).trans (across_bound _ _ _)
lemma label_bound (ρ : DirichletCharacter ℂ f) (o : Side) (i : PartLevel) :
    ‖label ρ o i‖ ≤ (units level).card := by
  unfold label
  split
  · exact crest_bound _ _ _ _
  exact Paired.cost_badge _
omit [NeZero f] in
lemma flip_cell (ρ : DirichletCharacter ℂ f) (o : Side)
    (hm : m ≠ 0) (hn : n ≠ 0) (W : Joint) (x t : ℝ) (b c d j : ℕ) :
    cellAt (flipGap (mode ρ o) W) x t b c d j m n =
      direction ρ o m n * cellAt (complementary (polarity o) W) x t b c d j m n := by
  cases o
  · simp [cellAt,flipGap,mode,Oriented.gate,direction,polarity]
  rw [cellAt,flipGap,direction,cellAt]
  simp only [Option.isSome_some,ite_true]
  exact congrArg (· * _) (Incline.orient_sign ρ _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
def piece (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x u : ℝ) (i : PartLevel) (p : Point) :=
  if Exact (gap (polarity o) (tail p).1 (tail p).2) i then bundle ρ o (off (polarity o) W x u) p else 0
theorem pieces (hw : Valid (polarity o) W) (x t : ℝ) :
    HasSum (fun i => ∑' p, piece ρ o W x (t-Real.log level) i p) (remainder ρ o W x t) := by
  refine ((bundled (off_sum (hw x (t-Real.log level))) ρ o).hasSum.tsum_fiberwise
    (Paired.select (polarity o))).congr_fun fun i => ?_
  rw [GLPrime.BaseCrossingSplit.tsum_subtypeBase]
  refine tsum_congr ?_
  rintro ⟨b,c,d,j,m,n⟩
  by_cases hg : gap (polarity o) m n = 0
  · simp [piece,Set.indicator,bundle,off,hg]
  have he : Exact (gap (polarity o) m n) i ↔ pick (gap (polarity o) m n) = i :=
    ⟨fun he => (pick_spec hg).unique he,fun he => he ▸ pick_spec hg⟩
  simp [piece,Set.indicator,Paired.select,tail,he]
end GLPrime.Eisen.Higher.Crossing
end
end

-- Priced.Primitive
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
lemma dominates {a b : ℕ} (hH : 0 < H) (ha : a ∣ H) (hb : b^2 ∣ H)
    (h : H ∣ Nat.lcm a b) : a = H := by
  obtain ⟨d,hd⟩ := ha
  by_cases he : d = 1
  · simpa [he] using hd.symm
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
  have hpa : p*a ∣ H := by rw [hd,mul_comm p]; exact Nat.mul_dvd_mul_left _ hpd
  have hph := (dvd_mul_right _ _).trans hpa
  have hpb : p*b ∣ H := by
    by_cases hw : p ∣ b
    · rw [sq] at hb
      exact (Nat.mul_dvd_mul hw (dvd_refl _)).trans hb
    exact (hp.coprime_iff_not_dvd.mpr hw).mul_dvd_of_dvd_of_dvd hph
      ((dvd_pow_self _ two_ne_zero).trans hb)
  have hq : H ∣ H/p := h.trans (Nat.lcm_dvd ((Nat.dvd_div_iff_mul_dvd hph).mpr
      (mul_comm p a ▸ hpa)) ((Nat.dvd_div_iff_mul_dvd hph).mpr (mul_comm p b ▸ hpb)))
  exact False.elim ((Nat.not_le_of_lt (Nat.div_lt_self hH hp.one_lt))
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hH hph) hp.pos) hq))
lemma high_twist [NeZero H] (hb : β.IsPrimitive) {ζ : DirichletCharacter ℂ H}
    (hz : ζ.conductor ^2 ∣ H) : (β*ζ).IsPrimitive := by
  have h := conductor_mul_dvd_lcm_conductor (β*ζ) ζ⁻¹
  rw [mul_inv_cancel_right,conductor_inv,show β.conductor = H from hb] at h
  exact dominates (NeZero.pos _) (conductor_dvd_level _) hz h
lemma high_conductor [NeZero H] [NeZero q] {ζ : DirichletCharacter ℂ H} {ω : DirichletCharacter ℂ q}
    (ha : Allocation H q) {hd : f ∣ H*q} (e : combine (ζ,ω) = ρ.changeLevel hd) :
    ζ.conductor ∣ f := by
  have h := conductor_mul_dvd_lcm_conductor (combine (ζ,ω))
    ((ω.changeLevel (dvd_mul_left q H))⁻¹)
  rw [conductor_inv,conductor_changeLevel] at h
  have hc : (combine (ζ,ω) * (ω.changeLevel (dvd_mul_left q H))⁻¹).conductor =
      ζ.conductor := by
    unfold General.combine
    rw [mul_inv_cancel_right,conductor_changeLevel]
  rw [hc,e,conductor_changeLevel] at h
  exact ((ha.away.of_dvd_left ζ.conductor_dvd_level).of_dvd_right
    ω.conductor_dvd_level).dvd_of_dvd_mul_right ((h.trans (Nat.lcm_dvd_mul _ _)).trans
      (Nat.mul_dvd_mul ρ.conductor_dvd_level (dvd_refl _)))
end GLPrime.Eisen.Higher.Priced
end
end

end Ogp01AnglesTypicalProof
