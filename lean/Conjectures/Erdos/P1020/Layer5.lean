import Conjectures.Erdos.P1020.Layer4

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Erdos1020General.CertRegions
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
open Domains
structure Coordinates where
  e : ℝ
  eStar : ℝ
  v : ℝ
  vStar : ℝ
  pi : ℝ
def ext (n k : ℕ) : Row n := univ.filter (fun i => k-1 ≤ i.val)
def exteriorAverage {n : ℕ} (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  Score (k-1) (r-1) (avg (layer r (ext n k)) (ind G))
    (avg (layer (r-1) (ext n k)) H)
def coordinates {n : ℕ} (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Coordinates :=
  let x := 1/((k-1 : ℕ):ℝ)
  let y := 1/(r:ℝ)
  let b := lowWeight k r
  let B := lowWeight (k-1) r
  let E := 1 - target k r
  let D := failure k r
  let a := 1 + x*(1-y)
  let s := (a-x)/(a*(a-x*y))
  let tau := y/((1+x)*(1-y))
  let c := (a-x*y)/(a-x)*(D+B*y*E-B*y*E*a)/b
  { e := mean r (ind G) - mean (r-1) H
    eStar := y * E
    v := variance r (label (k-1) r G H)
    vStar := s * c^2 * (1+tau)
    pi := exteriorAverage k r G H }
def floorV (k r : ℕ) : ℝ := if 25 ≤ k ∧ 24 ≤ r then 1/16 else 1/1000
structure Window (k r : ℕ) (p : Coordinates) : Prop where
  edge : p.eStar ≤ p.e
  cap : p.e ≤ 61/100
  lower : floorV k r ≤ p.v
  upper : p.v ≤ 9/4
  small : 3/100 ≤ p.pi
  large : p.pi ≤ 1
def Near (p : Coordinates) :=
  p.eStar ≤ p.e ∧ p.e ≤ p.eStar+1/10 ∧ 17/20*p.vStar ≤ p.v ∧ p.v ≤ 11/10*p.vStar
def InRegion (k r : ℕ) (p : Coordinates) : Region → Prop
  | .low => p.eStar ≤ p.e ∧ p.e ≤ p.eStar+1/10 ∧ floorV k r ≤ p.v ∧ p.v ≤ 17/20*p.vStar
  | .high => p.eStar ≤ p.e ∧ p.e ≤ p.eStar+1/10 ∧ 11/10*p.vStar ≤ p.v ∧ p.v ≤ 9/4
  | .middle => p.eStar+1/10 ≤ p.e ∧ p.e ≤ p.eStar+3/10 ∧ 1/1000 ≤ p.v ∧ p.v ≤ 9/4
  | .far => p.eStar+3/10 ≤ p.e ∧ p.e ≤ 61/100 ∧ 1/1000 ≤ p.v ∧ p.v ≤ 9/4
  | .small => Near p ∧ 3/100 ≤ p.pi ∧ p.pi ≤ 7/50
  | .medium => Near p ∧ 7/50 ≤ p.pi ∧ p.pi ≤ 13/50
  | .large => Near p ∧ 13/50 ≤ p.pi ∧ p.pi ≤ 1
theorem Window.some {k r : ℕ} {p : Coordinates} (h : Window k r p) :
    ∃ z, InRegion k r p z := by
  have v0 : 1/1000 ≤ p.v := le_trans (by unfold floorV; split <;> norm_num) h.lower
  rcases le_total (p.eStar+1/10) p.e with hi | lo
  · rcases le_total (p.eStar+3/10) p.e with a | b
    · exact ⟨.far,a,h.cap,v0,h.upper⟩
    exact ⟨.middle,hi,b,v0,h.upper⟩
  rcases le_total p.v (17/20*p.vStar) with a | b
  · exact ⟨.low,h.edge,lo,h.lower,a⟩
  rcases le_total (11/10*p.vStar) p.v with u | v
  · exact ⟨.high,h.edge,lo,u,h.upper⟩
  have near : Near p := ⟨h.edge,lo,b,v⟩
  rcases le_total p.pi (7/50) with s | m
  · exact ⟨.small,near,h.small,s⟩
  rcases le_total p.pi (13/50) with l | t
  · exact ⟨.medium,near,m,l⟩
  exact ⟨.large,near,t,h.large⟩
def BoundsInput : Prop :=
  ∀ k r : ℕ, 4 ≤ k → 3 ≤ r → Smaller k r →
    ∀ (G : Family (k*r-1)) (H : Row (k*r-1) → ℝ), Obstruction k r G H →
      Window k r (coordinates k r G H)
def RegionFree (z : Region) (k r : ℕ) : Prop :=
  4 ≤ k → 3 ≤ r → Smaller k r →
    ∀ (G : Family (k*r-1)) (H : Row (k*r-1) → ℝ), Obstruction k r G H →
      ¬ InRegion k r (coordinates k r G H) z
def PieceInputs : Prop := ∀ z, Claims (RegionFree z) (plan z)
theorem covered (bounds : BoundsInput) (checked : PieceInputs) (k r : ℕ)
    (hk : 4 ≤ k) (hr : 3 ≤ r) (s : Smaller k r) : Excludes k r := by
  intro G H h
  obtain ⟨z,hz⟩ := (bounds k r hk hr s G H h).some
  exact Domains.complete (P := RegionFree) checked z k r hk hr hk hr s G H h hz
theorem by_pieces (three : ThreeExclusion) (pat : ThreePatterns.AtThree)
    (bounds : BoundsInput) (checked : PieceInputs) : AnalyticInput :=
  from_patterns three pat (covered bounds checked)
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordRange
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {α : Type*} {n k r : ℕ} {G : Family n} {H f : Row n → ℝ}
def Probability (r : ℕ) (f : Row n → ℝ) :=
  ∀ X ∈ space r (Fin n), 0 ≤ f X ∧ f X ≤ 1
def gapField (r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  ind G X - nested (r-1) H X
def liftFactor (n r : ℕ) :=
  (((r-1:ℕ):ℝ)/r) * (((n-r:ℕ):ℝ)/(n-(r-1):ℕ))
theorem ind_range (G : Family n) (X : Row n) : 0 ≤ ind G X ∧ ind G X ≤ 1 := by
  unfold ind
  split <;> norm_num
theorem avg_range {S : Finset α} {q : α → ℝ}
    (h : ∀ X ∈ S, 0 ≤ q X ∧ q X ≤ 1) : 0 ≤ avg S q ∧ avg S q ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun X hx => (h X hx).1) (Nat.cast_nonneg _),?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [avg]
  exact (avg_mono fun X hx => (h X hx).2).trans_eq (avg_const hs _)
theorem score_range {g h : ℝ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (a : 0 ≤ g ∧ g ≤ 1) (b : 0 ≤ h ∧ h ≤ 1) :
    0 ≤ Score k r g h ∧ Score k r g h ≤ 1 := by
  have u := up_nonneg hk hr
  have l := (low_pos hk hr).le
  exact ⟨add_nonneg (mul_nonneg u a.1) (mul_nonneg l b.1),
    (add_le_add (mul_le_of_le_one_right u a.2) (mul_le_of_le_one_right l b.2)).trans_eq
      (weight_sum k r)⟩
theorem Pair.lift (p : Pair k r G H) (hr : 1 ≤ r) {X : Row n} (hx : X ∈ space r (Fin n)) :
    0 ≤ nested (r-1) H X ∧ nested (r-1) H X ≤ ind G X := by
  have size := (mem_powersetCard.mp hx).2
  have pos := avg_range (S := layer (r-1) X) (fun Y _ => p.range Y)
  refine ⟨pos.1,?_⟩
  by_cases g : X ∈ G
  · rw [ind,ite_eq_left g]
    exact pos.2
  have room : r-1 ≤ X.card := by omega
  rw [ind,ite_eq_right g,nested,← avg_const (powersetCard_nonempty.mpr room) 0]
  refine avg_mono fun Y hy => le_of_not_gt fun h => ?_
  have sub := (mem_powersetCard.mp hy).1
  have complete : Twin.Completes G (Positives H) :=
    fun _ e i hi => p.insert (mem_filter.mp e).2 hi
  exact g (completes_superset complete (mem_filter.mpr ⟨mem_univ _,h⟩) sub
    (by rw [size,(mem_powersetCard.mp hy).2]; omega))
theorem Pair.gap_prob (p : Pair k r G H) (hr : 1 ≤ r) : Probability r (gapField r G H) := by
  intro X hx
  have h := p.lift hr hx
  exact ⟨sub_nonneg.mpr h.2,(sub_le_self _ h.1).trans (ind_range G X).2⟩
theorem Pair.blend_prob (p : Pair k r G H) (hr : 2 ≤ r) (s : ℕ) (hs : 2 ≤ s) :
    Probability r (upperTest s r G H) := by
  intro X _
  exact score_range hs hr (ind_range G X) (avg_range fun Y _ => p.range Y)
theorem Probability.mean_range (p : Probability r f) : 0 ≤ mean r f ∧ mean r f ≤ 1 := avg_range p
theorem Probability.variance_bound (p : Probability r f) :
    cov r f f ≤ mean r f * (1-mean r f) := by
  have e : ip r f f ≤ mean r f := avg_mono fun X hx =>
    mul_le_of_le_one_right (p X hx).1 (p X hx).2
  unfold cov
  linarith only [e]
theorem Probability.quarter (p : Probability r f) : cov r f f ≤ 1/4 :=
  p.variance_bound.trans (by nlinarith only [sq_nonneg (mean r f - 1/2)])
theorem gap_mean (hn : r ≤ n) (G : Family n) (H : Row n → ℝ) :
    mean r (gapField r G H) = excess r G H := by
  unfold gapField excess
  rw [← lower_identity hn H]
  exact avg_sub _ _ _
theorem test_mean (hn : r ≤ n) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    mean r (upperTest k r G H) = Score k r (mean r (ind G)) (mean (r-1) H) := by
  rw [← lower_identity hn H]
  unfold upperTest blend mean Score
  rw [avg_add,avg_mul_left,avg_mul_left]
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordVariance
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ}
def varLimit (n k r : ℕ) (e h : ℝ) :=
  let b := lowWeight (k+1) r
  let B := lowWeight k r
  (1-e) * ((1-b)*b + (B-b)^2 * e) - B^2 * (1-liftFactor n r) * h * (1-h)
theorem centered_square (hn : r ≤ n) (f : Row n → ℝ) :
    avg (space r (Fin n)) (fun X => (f X - mean r f)^2) = cov r f f := by
  have ne : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  simp only [sub_sq,avg_add,avg_sub,avg_mul_right,avg_mul_left,avg_const ne]
  simp only [cov,ip,dot,sq,mean]
  ring
theorem lift_bound (hn : r ≤ n) (H : Row n → ℝ) :
    cov r (nested (r-1) H) (nested (r-1) H) ≤ liftFactor n r * cov (r-1) H H := by
  have h := nested_variance (Nat.sub_le r 1)
    (show r ≤ (univ : Finset (Fin n)).card by simpa) H
  rw [← centered_square hn,← centered_square ((Nat.sub_le r 1).trans hn),lower_identity hn]
  simpa only [liftFactor,space,mean,card_univ,Fintype.card_fin] using h
theorem Pair.lift_square (p : Pair k r G H) (hn : r ≤ n) :
    ip r (nested (r-1) H) (nested (r-1) H) ≤
      mean (r-1) H ^ 2 + liftFactor n r * mean (r-1) H * (1-mean (r-1) H) := by
  have prob : Probability (r-1) H := fun Y _ => p.range Y
  have pos : 0 ≤ liftFactor n r := by unfold liftFactor; positivity
  have h := (lift_bound hn H).trans (mul_le_mul_of_nonneg_left prob.variance_bound pos)
  unfold cov at h
  rw [lower_identity hn] at h
  linarith only [h]
theorem Pair.blend_square (p : Pair k r G H) (hr : 1 ≤ r)
    (hn : r ≤ n) (a b : ℝ) :
    ip r (blend r G H a b) (blend r G H a b) =
      a^2 * mean r (ind G) + (2*a*b) * mean (r-1) H +
      b^2 * ip r (nested (r-1) H) (nested (r-1) H) := by
  rw [← lower_identity hn H]
  unfold ip dot mean
  rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
  refine avg_congr fun X hx => ?_
  dsimp only [blend]
  by_cases g : X ∈ G
  · rw [ind,ite_eq_left g]
    ring
  have h := p.lift hr hx
  have e := le_antisymm (h.2.trans (show ind G X ≤ 0 by simp [ind,g])) h.1
  simp [ind,g,e]
theorem OnLine.test_average (p : OnLine (k+1) r G H) (hn : r ≤ n) :
    mean r (upperTest k r G H) =
      upWeight k r + (lowWeight k r - lowWeight (k+1) r) * (1 - excess r G H) := by
  rw [test_mean hn,Score,p.densities.1,p.densities.2]
  unfold upWeight
  ring
theorem OnLine.test_variance (p : OnLine (k+1) r G H) (hr : 1 ≤ r) (hn : r ≤ n) :
    cov r (upperTest k r G H) (upperTest k r G H) ≤
      varLimit n k r (excess r G H) (mean (r-1) H) := by
  rw [cov,p.test_average hn,upperTest,p.blend_square hr hn]
  have h := mul_le_mul_of_nonneg_left (p.lift_square hn) (sq_nonneg (lowWeight k r))
  rw [p.densities.1,p.densities.2]
  rw [p.densities.2] at h
  unfold varLimit upWeight at *
  dsimp only
  linarith only [h]
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordEnergy
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ}
def energy (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  variance r (label k r G H)
theorem linear_size (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    0 ≤ linearGram r f f ∧ linearGram r f f ≤ cov r f f := by
  have size : r < Fintype.card (Fin n) := by simpa
  refine ⟨EMC.Spec.nonneg _ _,sub_nonneg.mp ?_⟩
  rw [← rest_pair hr size]
  exact EMC.Spec.nonneg _ _
theorem label_lin (hk : 2 ≤ k) (hr : 2 ≤ r) (G : Family n) (H : Row n → ℝ) (X : Row n) :
    linPart r (upperTest k r G H) X =
      lowWeight (k+1) r * lin (label k r G H) X := by
  have pos := low_pos (by omega : 2 ≤ k+1) hr
  unfold linPart lin label price upperTest
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => (mul_div_cancel₀ _ pos.ne').symm
theorem scaled_energy (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n) (G : Family n) (H : Row n → ℝ) :
    linearGram r (upperTest k r G H) (upperTest k r G H) = lowWeight (k+1) r ^ 2 * energy k r G H := by
  rw [energy,variance_eq (by omega : 1 ≤ r) hn (label_zero _ _ _ _)]
  unfold linearGram ip dot mean
  rw [← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [label_lin hk hr]
  ring
theorem Pair.quarter_energy (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn : r < n) : lowWeight (k+1) r ^ 2 * energy k r G H ≤ 1/4 := by
  rw [← scaled_energy hk hr hn]
  exact (linear_size (by omega) hn _).2.trans (p.blend_prob hr k hk).quarter
theorem Pair.energy_cap (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn : r < n) (hb : 1/3 ≤ lowWeight (k+1) r) : energy k r G H ≤ 9/4 := by
  have le : 1/9 ≤ lowWeight (k+1) r ^ 2 := by nlinarith only [hb]
  have pos := low_pos (by omega : 2 ≤ k+1) hr
  exact le_of_mul_le_mul_left ((p.quarter_energy hk hr hn).trans
    (by linarith only [le] : (1:ℝ)/4 ≤ lowWeight (k+1) r ^ 2 * (9/4))) (pow_pos pos _)
theorem OnLine.energy_bound (p : OnLine (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn : r < n) : lowWeight (k+1) r ^ 2 * energy k r G H ≤
      varLimit n k r (excess r G H) (mean (r-1) H) := by
  rw [← scaled_energy hk hr hn]
  exact (linear_size (by omega) hn _).2.trans (p.test_variance (by omega) hn.le)
theorem OnLine.slack_mean (p : OnLine (k+1) r G H) (hn : r ≤ n) :
    avgSlack k r G H = -(lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) /
      (rate n r * lowWeight (k+1) r) := by
  rw [avgSlack,p.test_average hn]
  ring
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordRates
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ}
def xParam (k : ℕ) := 1/(k:ℝ)
theorem x_pos (hk : 2 ≤ k) : 0 < xParam k := by unfold xParam; positivity
theorem x_half (hk : 2 ≤ k) : xParam k ≤ 1/2 := by
  have b : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold xParam
  exact one_div_le_one_div_of_le (by norm_num) b
theorem lo_bound (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    lo r (n-r) ≤ xParam k := by
  have cap := (off_size hk (by omega) pop).1
  have room : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < (k:ℝ)*r-2 := sub_pos.mpr (by exact_mod_cast (show 2 < k*r by omega))
  rw [lo,cap,Nat.sub_sub,Nat.cast_sub (by omega : 2 ≤ k*r),
    Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,Nat.cast_ofNat,xParam]
  rw [div_le_div_iff₀ pos (by positivity)]
  linarith
theorem hi_bound (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    hi r (n-r) ≤ xParam k ^ 2 := by
  have cap := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).1
  have room : 3*r ≤ k*r := Nat.mul_le_mul_right r hk
  rw [hi,sq]
  refine mul_le_mul (lo_bound (by omega) hr pop) ?_ (by positivity) (x_pos (by omega)).le
  have kp : (3:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < (k:ℝ)*r-3 := sub_pos.mpr (by exact_mod_cast (show 3 < k*r by omega))
  rw [cap,Nat.sub_sub,Nat.cast_sub (by omega : 3 ≤ k*r),Nat.cast_mul,
    Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat,Nat.cast_ofNat,xParam]
  rw [div_le_div_iff₀ pos (by positivity)]
  linarith
theorem second_bound (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    rate n r * lo r (n-r) ≤ xParam k ^ 2 := by
  have cap := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).1
  have room : 3*r ≤ k*r := Nat.mul_le_mul_right r hk
  have kp : (3:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < (k:ℝ)*r-2 := sub_pos.mpr (by exact_mod_cast (show 2 < k*r by omega))
  have pos' : (0:ℝ) < (k:ℝ)*r-1 := by linarith
  rw [rate,lo,cap,Nat.sub_sub,Nat.cast_sub (by omega : 2 ≤ k*r),
    Nat.cast_sub (by omega : 1 ≤ k*r),Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one,Nat.cast_ofNat,xParam]
  rw [div_mul_div_comm,div_pow,div_le_div_iff₀ (mul_pos pos' pos) (by positivity)]
  linarith only [mul_nonneg (show (0:ℝ) ≤ (k:ℝ)*r by positivity) (sub_nonneg.mpr kp)]
theorem rates (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    0 ≤ lo r (n-r) ∧ lo r (n-r) ≤ xParam k ∧ 0 ≤ hi r (n-r) ∧ hi r (n-r) ≤ xParam k^2 ∧
    rate n r * lo r (n-r) ≤ xParam k ^ 2 :=
  ⟨lo_nonneg _ _,lo_bound (by omega) hr pop,hi_nonneg _ _,hi_bound hk hr pop,
    second_bound hk hr pop⟩
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordSpectral
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {f : Row n → ℝ}
theorem projected_fin (hr : 3 ≤ r) (hn : 2*r ≤ n) (f : Row n → ℝ) :
    let l := linearGram r f f
    Band (lo r (n-r)) (hi r (n-r)) (cov r f f - l) (ip r (D r f) f - l)
      (ip r (D r f) (D r f) - l) := by
  simpa only [Projected,Fintype.card_fin] using
    projected hr (show 2*r ≤ Fintype.card (Fin n) by simpa) f
theorem D_pair (hr : 2 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    rate n r * ip r (D r f) g = mean r f * mean r g - ip r (K r univ f) g := by
  have pos := rate_pos hr hn
  have op : D r f = fun X => (mean r f - K r univ f X) / rate n r := by
    ext X
    rw [D,Fintype.card_fin,ratio_one]; rfl
  rw [op]
  unfold ip dot mean
  rw [← avg_mul_left,← avg_mul_left,← avg_sub]
  refine avg_congr fun X _ => ?_
  field_simp
theorem Band.square_bound {a b R W Z : ℝ} (p : Band a b R W Z) (h : b ≤ a) :
    Z ≤ a^2 * R := by
  linarith only [p.2.2,mul_le_mul_of_nonpos_left p.1 (sub_nonpos.mpr h)]
theorem Probability.first_bound (p : Probability r f) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (D r f) f ≤ cov r f f ∧
    ip r (D r f) f ≤ linearGram r f f + xParam k ^ 2/4 ∧
    ip r (D r f) (D r f) ≤ linearGram r f f + xParam k ^ 2/4 := by
  have hn := (off_size (by omega) (by omega) pop).2.2
  obtain ⟨pn,le⟩ := linear_size (by omega : 1 ≤ r) (by omega) f
  have b := projected_fin hr hn f
  have h := hi_le_lo hr (show r ≤ n-r by omega)
  have hlo := lo_bound (by omega) hr pop
  have one : hi r (n-r) ≤ 1 := by linarith only [h,hlo,x_half (by omega : 2 ≤ k)]
  have nonneg := sub_nonneg.mpr le
  have upper : cov r f f - linearGram r f f ≤ 1/4 :=
    le_trans (sub_le_self _ pn) p.quarter
  have sqlo : lo r (n-r)^2 ≤ xParam k^2 := by
    nlinarith only [lo_nonneg r (n-r),hlo]
  refine ⟨?_,?_,?_⟩
  · linarith only [b.2.1,mul_le_of_le_one_left nonneg one]
  · linarith only [b.2.1,mul_le_mul (hi_bound hk hr pop) upper nonneg (sq_nonneg _)]
  linarith only [b.square_bound h,mul_le_mul sqlo upper nonneg (sq_nonneg _)]
theorem Probability.away (p : Probability r f) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    (1-xParam k ^ 2) * mean r f * (1-mean r f) ≤
      mean r f - ip r (K r univ f) f := by
  obtain ⟨_,lt,hn⟩ := off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop
  have pn := (linear_size (by omega) lt f).1
  have b := projected_fin hr hn f
  have h : -(lo r (n-r)) * cov r f f ≤ ip r (D r f) f := by
    linarith only [b.1,pn,mul_nonneg (lo_nonneg r (n-r)) pn]
  have z := mul_le_mul_of_nonneg_left h (rate_pos (by omega) lt).le
  rw [D_pair (by omega) lt] at z
  have bnd := mul_le_mul (second_bound hk hr pop) p.variance_bound
    (pn.trans (linear_size (by omega) lt f).2) (sq_nonneg _)
  linarith only [z,bnd]
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordMix
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {Y : Row n}
def alpha (n k r : ℕ) := xParam k * upWeight k r / (rate n r * (1 - xParam k))
theorem alpha_range (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n) :
    0 < alpha n k r ∧ rate n r * alpha n k r ≤ upWeight k r := by
  have pos := rate_pos hr hn
  have up := up_pos hk hr
  have le : 0 < 1-xParam k := by linarith only [x_half hk]
  unfold alpha
  refine ⟨div_pos (mul_pos (x_pos hk) up) (mul_pos pos le),?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos pos le)]
  linarith only [mul_le_mul_of_nonneg_left (x_half hk) (mul_pos pos up).le]
theorem gap_K (hr : r ≤ Yᶜ.card) (G : Family n) (H : Row n → ℝ) :
    K r univ (gapField r G H) Y = K r univ (ind G) Y - K (r-1) univ H Y := by
  rw [← K_nested (S := univ) (X := Y) hr]
  exact avg_sub _ _ _
theorem lower_scale (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    {g h : ℝ} (p : LowerBound k r g h) :
    alpha n k r * (g-h) ≤ lowWeight (k+1) r *
      ((upWeight k r - Score k r g h)/(rate n r * lowWeight (k+1) r)) := by
  have pos := rate_pos hr hn
  have t := low_pos (by omega : 2 ≤ k+1) hr
  have le : 0 < 1-xParam k := by linarith only [x_half hk]
  rw [alpha,div_mul_eq_mul_div,div_le_iff₀ (mul_pos pos le)]
  have he (z : ℝ) :
      lowWeight (k+1) r * (z / (rate n r * lowWeight (k+1) r)) * (rate n r * (1-xParam k)) =
        z * (1-xParam k) := by field_simp
  rw [he]
  change Score k r g h ≤ upWeight k r - xParam k * (upWeight k r - h) at p
  unfold Score upWeight at p ⊢
  linarith only [p]
theorem Pair.scaled_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (hy : 0 < H Y) :
    alpha n k r * extend Y (K r univ (gapField r G H)) ≤
      lowWeight (k+1) r * extend Y (slack k r G H) := by
  have room := (p.off_size_lower hk hr pop hy).2
  have a : r ≤ Yᶜ.card := by omega
  unfold slack
  rw [extend_K room,extend_affine room,K_test a,gap_K a]
  exact lower_scale hk hr (off_size hk hr pop).2.1 (p.off_lower hk hr pop ls Y hy)
theorem Pair.mixed_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    alpha n k r * ip r (nested (r-1) H) (K r univ (gapField r G H)) ≤
      lowWeight (k+1) r * ip r (nested (r-1) H) (slack k r G H) := by
  have hn := (off_size hk hr pop).2.1.le
  rw [adj_extend (by omega) hn, adj_extend (by omega) hn]
  unfold ip dot
  rw [← avg_mul_left,← avg_mul_left]
  refine avg_mono fun Y _ => ?_
  by_cases hy : 0 < H Y
  · rw [mul_left_comm,mul_left_comm (lowWeight _ _)]
    exact mul_le_mul_of_nonneg_left (p.scaled_lower hk hr pop ls hy) hy.le
  have he := le_antisymm (le_of_not_gt hy) (p.range Y).1
  simp [he]
theorem Pair.gap_slack (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    0 ≤ ip r (gapField r G H) (slack k r G H) := by
  refine div_nonneg (sum_nonneg fun X hx => ?_) (Nat.cast_nonneg _)
  have ne := p.lift (by omega) hx
  by_cases h : X ∈ G
  · exact mul_nonneg (sub_nonneg.mpr ne.2) (p.localizes hk hr pop ls X h).1
  have e := le_antisymm (ne.2.trans (show ind G X ≤ 0 by simp [ind,h])) ne.1
  simp [gapField,ind,h,e]
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordMixTotal
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
def totalSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  lowWeight (k+1) r * ip r (upperTest k r G H) (slack k r G H)
def mixBound (k r : ℕ) (e : ℝ) :=
  (1-xParam k*(1/(r:ℝ))) * (1+xParam k) * upWeight k r ^ 2 * e * (1-e)
theorem split_test (k r : ℕ) (G : Family n) (H : Row n → ℝ) :
    upperTest k r G H =
      fun X => nested (r-1) H X + upWeight k r * gapField r G H X := by
  ext X
  unfold upperTest blend upWeight gapField
  ring
theorem split_pair (k r : ℕ) (G : Family n) (H f : Row n → ℝ) :
    ip r (upperTest k r G H) f = ip r (nested (r-1) H) f +
      upWeight k r * ip r (gapField r G H) f := by
  unfold ip
  rw [split_test,EMC.Spec.add,EMC.Spec.scale]
theorem slack_pair (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H f : Row n → ℝ) :
    rate n r * lowWeight (k+1) r * ip r f (slack k r G H) =
      upWeight k r * mean r f - ip r (upperTest k r G H) (K r univ f) := by
  have pos := rate_pos hr hn
  have bpos := low_pos (by omega : 2 ≤ k+1) hr
  unfold ip mean space
  rw [comm _ (upperTest k r G H),dotK]
  unfold dot
  rw [← avg_mul_left,← avg_mul_left,← avg_sub]
  refine avg_congr fun X _ => ?_
  unfold slack
  field_simp
theorem Pair.mixed_alpha (p : Pair (k+1) r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let V := gapField r G H
    alpha n k r * upWeight k r * (mean r V - ip r (K r univ V) V) ≤ totalSlack k r G H := by
  let V := gapField r G H
  have hn := (off_size hk hr pop).2.1
  have a := alpha_range hk hr hn
  have lower := p.mixed_lower hk hr pop ls
  have w := mul_nonneg (mul_nonneg (sub_nonneg.mpr a.2) (low_pos (by omega : 2 ≤ k+1) hr).le)
    (p.gap_slack hk hr pop ls)
  have e := slack_pair hk hr hn G H V
  rw [split_pair] at e
  have sym : ip r V (K r univ V) = ip r (K r univ V) V := comm _ _ _
  rw [sym] at e
  dsimp only [totalSlack]
  rw [split_pair]
  unfold V at e
  linarith only [w,lower,congrArg (alpha n k r * ·) e]
theorem scaled_alpha (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (e : ℝ) :
    alpha n k r * upWeight k r * ((1-xParam k ^ 2)*e*(1-e)) = mixBound k r e := by
  have nz : 0 < 1-xParam k := by linarith only [x_half hk]
  have pos := rate_pos hr (off_size hk hr pop).2.1
  have identity : xParam k / rate n r = 1-xParam k*(1/(r:ℝ)) := inverse_rate hk hr pop
  rw [mixBound,← identity,alpha]
  field_simp
  ring
theorem Pair.mixed_total (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    mixBound k r (excess r G H) ≤ totalSlack k r G H := by
  have h : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size h t pop).2.1
  rw [← gap_mean hn.le,← scaled_alpha h t pop]
  exact (mul_le_mul_of_nonneg_left ((p.gap_prob (by omega)).away hk hr pop)
    (mul_pos (alpha_range h t hn).1 (up_pos h t)).le).trans (p.mixed_alpha h t pop ls)
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordSandwich
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem total_decomposition (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) :
    let T := upperTest k r G H
    totalSlack k r G H =
      lowWeight (k+1) r * mean r T * avgSlack k r G H + ip r (D r T) T := by
  let T := upperTest k r G H
  have pos := rate_pos hr hn
  have pb := low_pos (by omega : 2 ≤ k+1) hr
  have q := slack_pair hk hr hn G H T
  have e : ip r (upperTest k r G H) (K r univ T) = ip r (K r univ T) T := comm _ _ _
  rw [e,mul_assoc (rate n r)] at q
  have s : rate n r * totalSlack k r G H =
      upWeight k r * mean r T - ip r (K r univ T) T := q
  have u : rate n r * (lowWeight (k+1) r * mean r T * avgSlack k r G H) =
      mean r T * (upWeight k r - mean r T) := by
    unfold avgSlack T
    field_simp
  apply mul_left_cancel₀ pos.ne'
  rw [s,mul_add,u,D_pair hr hn]
  ring
theorem Pair.sandwich (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    mixBound k r (excess r G H) ≤ totalSlack k r G H ∧
    totalSlack k r G H ≤
      lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H +
      lowWeight (k+1) r ^ 2 * energy k r G H + xParam k ^ 2/4 := by
  have h : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size h t pop).2.1
  refine ⟨p.mixed_total hk hr pop ls,?_⟩
  rw [total_decomposition h t hn,← scaled_energy h t hn,add_assoc]
  exact add_le_add_right ((p.blend_prob t k h).first_bound hk hr pop).2.1 _
theorem OnLine.total_upper (p : OnLine (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) :
    let e := excess r G H
    let T := upperTest k r G H
    let h := mean (r-1) H
    totalSlack k r G H ≤ varLimit n k r e h -
      mean r T / rate n r * (lowWeight k r - lowWeight (k+1) r) * (1-e) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  have pos := rate_pos t hn
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have b := ((p.blend_prob t k a).first_bound hk hr pop).1.trans (p.test_variance (by omega) hn.le)
  dsimp only
  rw [total_decomposition a t hn,p.slack_mean hn.le]
  refine (add_le_add_right b _).trans_eq ?_
  field_simp
  ring
end Erdos1020.Slice
end
end

-- Erdos1020General.ChordClique
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
def cliqueTest (k r : ℕ) (e h : ℝ) :=
  let x := xParam k
  let y := 1/(r:ℝ)
  let a := upWeight (k+1) r
  let b := lowWeight (k+1) r
  let A := upWeight k r
  let B := lowWeight k r
  let d := B-b
  let mu := A + d*(1-e)
  (1-x*y)*(1+x)*A^2*e+B^2*(1-(1-y)*(1-x*y))*a*(1-h)+
    ((k-y)*mu-d*e)*d ≤ a*b
theorem lift_eq (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    liftFactor n r = (1-1/(r:ℝ)) * (1-xParam k*(1/(r:ℝ))) := by
  have cap := (off_size hk hr pop).1
  have m : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  have t : n-(r-1) = k*r := by
    have := (off_size hk hr pop).2.1
    omega
  rw [liftFactor,t,cap,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_sub (by omega : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one,xParam]
  have pos : (0:ℝ) < r := by positivity
  have pos' : (0:ℝ) < k := by positivity
  field_simp
theorem div_rate (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (z : ℝ) :
    z / rate n r = ((k:ℝ)-1/(r:ℝ))*z := by
  rw [rate,(off_size hk hr pop).1,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
    (by positivity : k*r ≠ 0)),Nat.cast_mul,Nat.cast_one,div_div_eq_mul_div]
  have pos : (0:ℝ) < r := by positivity
  field_simp
theorem Obstruction.clique (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    cliqueTest k r (excess r G H) (mean (r-1) H) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1.le
  have z := (p.mixed_total hk hr pop ls).trans (p.total_upper hk hr pop)
  dsimp only [varLimit,mixBound] at z
  rw [lift_eq a t pop,div_rate a t pop,p.test_average hn,p.densities.2] at z
  have d := sub_pos.mpr (p.nontrivial (by omega) t).1
  dsimp only [cliqueTest]
  apply le_of_mul_le_mul_right _ d
  rw [p.densities.2]
  unfold upWeight at z ⊢
  linarith only [z]
theorem OnLine.energy_test (p : OnLine (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let e := excess r G H
    let d := lowWeight k r - lowWeight (k+1) r
    let mu := upWeight k r + d*(1-e)
    mixBound k r e + ((k:ℝ)-1/(r:ℝ))*mu*d*(1-e) ≤
      lowWeight (k+1) r^2 * energy k r G H + xParam k ^ 2/4 := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  obtain ⟨l,u⟩ := p.sandwich hk hr pop ls
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have pr := rate_pos t hn
  have eq : lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(mean r (upperTest k r G H) / rate n r) *
        (lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [eq,div_rate a t pop,p.test_average hn.le] at u
  dsimp only
  linarith only [l,u]
end Erdos1020.Slice
end
end

-- Erdos1020General.CertWindow
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
structure WeightBounds (k r : ℕ) : Prop where
  third : 1/3 ≤ lowWeight (k+1) r
  gap : ∀ e h, 0 ≤ e → e < 1 → h = upWeight (k+1) r * (1-e) →
    cliqueTest k r e h → 13/50 ≤ h
def EnergyInput : Prop :=
  ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → Smaller (k+1) r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ), Obstruction (k+1) r G H →
      excess r G H ≤ 61/100 → floorV (k+1) r ≤ energy k r G H
def ExteriorInput : Prop :=
  ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → Smaller (k+1) r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ), Obstruction (k+1) r G H →
      3/100 ≤ exteriorAverage (k+1) r G H
theorem Pair.exterior_range (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 3 ≤ r) :
    0 ≤ exteriorAverage (k+1) r G H ∧ exteriorAverage (k+1) r G H ≤ 1 :=
  score_range hk (by omega) (avg_range fun X _ => ind_range G X) (avg_range fun Y _ => p.range Y)
theorem Obstruction.excess_cap (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (w : WeightBounds k r) : excess r G H ≤ 61/100 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have e := (p.gap_prob (by omega)).mean_range.1
  rw [gap_mean hn.le] at e
  have lt := (p.nontrivial (by omega) (by omega)).1
  have d := w.gap _ _ e lt p.densities.2 (p.clique hk hr pop ls)
  rw [p.densities.2,upWeight] at d
  linarith only [d,mul_le_mul_of_nonneg_right w.third (sub_nonneg.mpr lt.le)]
set_option maxHeartbeats 800000 in
theorem assemble_windows (w : ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → WeightBounds k r)
    (energyInput : EnergyInput) (exteriorInput : ExteriorInput) : BoundsInput := by
  intro k r hk hr s G H p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have m : 3 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have h : 2 ≤ k := by omega
  have cap := p.excess_cap m hr rfl (s hk).1 (w k r m hr)
  have hn := (off_size h t (n := (k+1)*r-1) rfl).2.1
  exact ⟨p.edge (by omega) t rfl,cap,energyInput k r m hr s G H p cap,
    p.energy_cap h t hn (w k r m hr).third,exteriorInput k r m hr s G H p,
    (p.exterior_range h hr).2⟩
end Erdos1020.Slice
end
end

-- Erdos1020General.CliqueScalar
section
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}
def testAt (M y a A B d D : ℝ) : Prop :=
  a*(1-a) < (1-1/M*y)*(1+1/M)*A^2*(1-(33/125)/a) +
    B^2*y*a*(1-33/125) + ((M-y)*A-D)*d
theorem scalar {M y a A B d D b t e h : ℝ}
    (m : 3 ≤ M) (yl : 0 ≤ y) (yu : y ≤ 1/3)
    (pa : 1/2 ≤ a) (pA : 1/2 ≤ A) (pB : 0 ≤ B)
    (lo : 0 ≤ d) (hi : D ≤ 1/10)
    (ba : a ≤ 1-b) (tA : A ≤ 1-t) (tB : B ≤ t)
    (dl : d ≤ t-b) (du : t-b ≤ D)
    (test : testAt M y a A B d D)
    (eu : e < 1) (he : h = (1-b)*(1-e))
    (cond : (1-1/M*y)*(1+1/M)*(1-t)^2*e +
      t^2*(1-(1-y)*(1-1/M*y))*(1-b)*(1-h) +
      ((M-y)*(1-t+(t-b)*(1-e))-(t-b)*e)*(t-b) ≤ (1-b)*b) :
    33/125 < h := by
  by_contra! hsmall
  have ap : 0 < a := by linarith
  have al : 0 < A := by linarith
  have mp : 0 < M := by linarith
  have dp := lo.trans dl
  have xy : 0 ≤ 1/M*y := by positivity
  have xy' : 1/M*y ≤ 1 :=
    (mul_le_of_le_one_left yl (by rw [div_le_iff₀ mp]; linarith)).trans (by linarith)
  have l : 1-33/125/a ≤ e := by
    rw [sub_le_comm,le_div_iff₀ ap]
    linarith only [he,hsmall,mul_le_mul_of_nonneg_right ba (sub_nonneg.mpr eu.le)]
  have lp : 0 ≤ 1-33/125/a := sub_nonneg.mpr ((div_le_iff₀ ap).mpr (by linarith))
  have ul : a*(1-a) ≥ (1-b)*b := by
    linarith only [mul_nonneg (sub_nonneg.mpr ba) (by linarith : 0 ≤ a-b)]
  have l1 : (1-1/M*y)*(1+1/M)*A^2*(1-33/125/a) ≤
      (1-1/M*y)*(1+1/M)*(1-t)^2*e :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ al.le tA 2)
      (mul_nonneg (sub_nonneg.mpr xy') (by positivity))) l lp
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr xy') (by positivity)) (sq_nonneg _))
  have inner : y ≤ 1-(1-y)*(1-1/M*y) := by
    linarith only [mul_nonneg (by linarith : 0 ≤ 1-y) xy]
  have l2 : B^2*y*a*(1-33/125) ≤ t^2*(1-(1-y)*(1-1/M*y))*(1-b)*(1-h) := by
    have j := mul_le_mul (pow_le_pow_left₀ pB tB 2) inner yl (sq_nonneg _)
    have j' := mul_le_mul j ba ap.le (mul_nonneg (sq_nonneg _) (yl.trans inner))
    exact mul_le_mul j' (sub_le_sub_left hsmall 1) (by norm_num)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (yl.trans inner)) (ap.le.trans ba))
  have body : 0 ≤ (M-y)*A-D := by
    linarith only [hi,mul_le_mul (by linarith : 8/3 ≤ M-y) pA (by norm_num) (by linarith)]
  have l3 : ((M-y)*A-D)*d ≤ ((M-y)*(1-t+(t-b)*(1-e))-(t-b)*e)*(t-b) := by
    have price : (M-y)*A-D ≤ (M-y)*(1-t+(t-b)*(1-e))-(t-b)*e :=
      sub_le_sub (mul_le_mul_of_nonneg_left
        (tA.trans (le_add_of_nonneg_right (mul_nonneg dp (sub_nonneg.mpr eu.le)))) (by linarith))
        ((mul_le_of_le_one_right dp eu.le).trans du)
    exact mul_le_mul price dl lo (body.trans price)
  exact (not_lt.mpr ((add_le_add (add_le_add l1 l2) l3).trans (cond.trans ul))) test
theorem sign_three {y : ℝ} (yu : y ≤ 1/3) :
    testAt 3 y (37/64) (5/9) (3/7) (21/1000) (4/9-39/100) := by
  unfold testAt
  linarith
theorem sign_four {y : ℝ} (yu : y ≤ 1/3) :
    testAt 4 y (1-256/625) (37/64) (1/3) (1/(6*4*(4+1))) (9/100) := by
  unfold testAt
  linarith
def aMin (M : ℝ) := 1-linear (1/M)
def bigMin (M : ℝ) := 1-46/125-23/(100*M)
set_option maxHeartbeats 800000 in
theorem sign_many (hm : 5 ≤ m) (hr : 3 ≤ r) :
    testAt m (1/r) (aMin m) (bigMin m) (1/3) (1/(6*m*(m+1))) (9/100) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hr
  have am : aMin (5+(j:ℝ)) = (372+79*(j:ℝ))/(125*(5+j)) := by
    rw [aMin,linear]
    field_simp
    ring
  unfold testAt
  push_cast
  rw [am,bigMin]
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity
end Erdos1020.Slice.Weights
end
end

-- Erdos1020General.CliqueGap
section
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}
theorem bigMin_bound (hm : 5 ≤ m) (hr : 2 ≤ r) :
    bigMin m ≤ 1 - lowWeight m r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have a : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have h := affine (by omega : 3 ≤ j) hr
  have t : linear (1/(j:ℝ)) ≤ 46/125+23/(100*(j+1)) := by
    rw [linear]
    field_simp
    linarith
  rw [bigMin,Nat.cast_succ]
  linarith only [h,t]
theorem test_gap (hm : 3 ≤ m) (hr : 3 ≤ r) {e h : ℝ} (eu : e < 1)
    (he : h = upWeight (m+1) r * (1-e)) (test : cliqueTest m r e h) : 33/125 < h := by
  have rt : 2 ≤ r := by omega
  have yl : (0:ℝ) ≤ 1/r := by positivity
  have yu : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have m' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have small := upper (by omega : 4 ≤ m+1) rt
  by_cases a : m = 3
  · subst m
    obtain ⟨b,t,lo,dl⟩ := four_bounds hr
    exact scalar (by norm_num : (3:ℝ) ≤ 3) yl yu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [small]) (by linarith only [t]) b dl
      (by linarith only [t,lo]) (sign_three yu) eu he (by simpa [cliqueTest,xParam,upWeight] using test)
  have k : 4 ≤ m := by omega
  have b := third (by omega : 2 ≤ m) rt
  have dl := delta (by omega : 2 ≤ m) rt
  have du : lowWeight m r - lowWeight (m+1) r ≤ 9/100 := by
    linarith only [upper k rt,third (by omega : 2 ≤ m+1) rt]
  by_cases c : m = 4
  · subst m
    have low : lowWeight (4+1) r ≤ 256/625 :=
      (upper_limit (by decide : 3 ≤ 4) rt).trans (by norm_num [power])
    push_cast at dl
    refine scalar (by norm_num : (3:ℝ) ≤ 4) yl yu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [low]) (by linarith only [upper k rt])
      b dl du (sign_four yu) eu he ?_
    simpa [cliqueTest,xParam,upWeight] using test
  have l : 5 ≤ m := by omega
  have mp : (5:ℝ) ≤ m := by exact_mod_cast l
  have u : 1/2 ≤ aMin m := by rw [aMin,linear]; field_simp; linarith
  have v : 1/2 ≤ bigMin m := by rw [bigMin]; field_simp; linarith
  exact scalar m' yl yu u v (by norm_num) (by positivity) (by norm_num)
    (sub_le_sub_left (affine hm rt) 1) (bigMin_bound l rt) b dl du
    (sign_many l hr) eu he test
theorem bounds (m r : ℕ) (hm : 3 ≤ m) (hr : 3 ≤ r) : WeightBounds m r := by
  refine ⟨third (by omega) (by omega),?_⟩
  intro e h _ u he cl
  linarith only [test_gap hm hr u he cl]
end Erdos1020.Slice.Weights
open Finset EMC
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem Obstruction.clique_gap (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    33/125 < mean (r-1) H ∧ excess r G H < 151/250 := by
  have t : 2 ≤ r := by omega
  have u := (p.nontrivial (by omega) t).1
  have a := Weights.test_gap hk hr u p.densities.2 (p.clique hk hr pop ls)
  refine ⟨a,?_⟩
  rw [p.densities.2,upWeight] at a
  linarith only [a,mul_le_mul_of_nonneg_right (Weights.third (by omega : 2 ≤ k+1) t)
    (sub_nonneg.mpr u.le)]
theorem gap_windows : EnergyInput → ExteriorInput → BoundsInput :=
  assemble_windows Weights.bounds
end Erdos1020.Slice
end
end

-- Erdos1020General.FirstCoarse
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {e : ℝ}
def loss (k r : ℕ) (e : ℝ) :=
  let d := lowWeight k r - lowWeight (k+1) r
  ((k:ℝ)-1/(r:ℝ))*(upWeight k r+d*(1-e))*d
theorem loss_base (hk : 3 ≤ k) (hr : 3 ≤ r) (eu : e ≤ 1) {a d : ℝ}
    (l : 0 ≤ a) (a0 : a ≤ upWeight k r) (pos : 0 ≤ d)
    (dl : d ≤ lowWeight k r - lowWeight (k+1) r) :
    ((k:ℝ)-1/(r:ℝ))*a*d ≤ loss k r e := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have f : 0 ≤ (k:ℝ)-1/(r:ℝ) := by linarith only [y,show (3:ℝ) ≤ k by exact_mod_cast hk]
  have z := a0.trans (le_add_of_nonneg_right (mul_nonneg (pos.trans dl) (sub_nonneg.mpr eu)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left z f) dl pos (mul_nonneg f (l.trans z))
theorem mix_base (hk : 3 ≤ k) (hr : 3 ≤ r) (ep : 0 ≤ e) (el : e ≤ 1) {a : ℝ}
    (ap : 0 ≤ a) (la : a ≤ upWeight k r) :
    a^2 * e * (1-e) ≤ mixBound k r e := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have s : 1 ≤ (1-xParam k*(1/(r:ℝ)))*(1+xParam k) := by
    have q := mul_le_mul y (add_le_add_right (x_half (by omega : 2 ≤ k)) 1)
      (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left q xp,xp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ ap la 2).trans (le_mul_of_one_le_left (sq_nonneg _) s)) ep) (sub_nonneg.mpr el)
theorem first_general (hk : 4 ≤ k) (hr : 3 ≤ r) (ep : 0 ≤ e) (eu : e < 151/250) :
    (3/400)*xParam k + (11/100)*e + xParam k ^ 2/4 ≤
      mixBound k r e + loss k r e * (1-e) := by
  have kp : (4:ℝ) ≤ k := by exact_mod_cast hk
  have u : e ≤ 1 := by linarith
  have a : 37/64 ≤ upWeight k r := by
    rw [upWeight]
    linarith only [Weights.upper hk (by omega : 2 ≤ r)]
  have l : 7/100*xParam k ≤ loss k r e := by
    refine le_trans ?_ (loss_base (by omega) hr u (by norm_num) a (by positivity)
      (Weights.delta (by omega) (by omega)))
    unfold xParam
    field_simp
    have rp : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]
  have m : 13/100*e ≤ mixBound k r e := by
    refine le_trans ?_ (mix_base (by omega) hr ep u (by norm_num) a)
    linarith only [mul_le_mul_of_nonneg_left eu.le ep,ep]
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have h : xParam k ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) kp
  linarith only [m,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr u),ep,
    mul_le_mul_of_nonneg_left h xp,mul_le_mul_of_nonneg_left h ep]
theorem first_four (hr : 3 ≤ r) (ep : 0 ≤ e) (eu : e < 151/250) :
    (3/400)*xParam 3 + (11/100)*e + xParam 3 ^ 2/4 ≤
      mixBound 3 r e + loss 3 r e * (1-e) := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  obtain ⟨_,cap,_,d⟩ := Weights.four_bounds hr
  have a : 5/9 ≤ upWeight 3 r := by rw [upWeight]; linarith
  have u : e ≤ 1 := by linarith
  have l : 31/1000 ≤ loss 3 r e := by
    refine le_trans ?_ (loss_base (by decide) hr u (by norm_num) a (by norm_num) d)
    push_cast
    linarith
  have m : 144/1000*e ≤ mixBound 3 r e := by
    have s : 32/27 ≤ (1-xParam 3*(1/(r:ℝ)))*(1+xParam 3) := by
      unfold xParam
      push_cast
      linarith
    have p := mul_le_mul s (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/9) a 2)
      (sq_nonneg _) (by linarith only [s])
    unfold mixBound
    linarith only [ep,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p ep)
      (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left eu.le ep]
  have q : xParam 3 = 1/3 := by norm_num [xParam]
  rw [q]
  linarith only [ep,m,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr u)]
theorem Obstruction.coarse (p : Obstruction (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    (3/400)*xParam k + (11/100)*excess r G H ≤ lowWeight (k+1) r ^ 2 * energy k r G H := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have ep := (p.gap_prob (by omega)).mean_range.1
  rw [gap_mean hn.le] at ep
  have eu := (p.clique_gap hk hr pop ls).2
  have t := p.energy_test hk hr pop ls
  apply le_of_add_le_add_right (a := xParam k ^ 2/4)
  refine le_trans ?_ t
  rcases hk.eq_or_lt with rfl | v
  · exact first_four hr ep eu
  exact first_general v hr ep eu
end Erdos1020.Slice
end
end

-- Erdos1020General.FirstStrips
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem weight_quarter (hk : 2 ≤ k) (hr : 2 ≤ r) : 1/4 ≤ failure k r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have a : (2:ℝ) ≤ r := by exact_mod_cast hr
  have b : 1/((r:ℝ)-1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h : 1/failure (k+1) r ≤ 4 := (Weights.inv_D_upper (by omega) hr).trans (by linarith)
  rw [div_le_iff₀ (failure_pos hk hr)] at h
  linarith only [h]
theorem star_quarter (hk : 2 ≤ k) (hr : 2 ≤ r) : 1/4 ≤ 1-target k r := by
  have a := failure_ratio hk hr
  have z : 0 ≤ eMin k r := by
    rw [eMin,target_eq hk hr rfl,sub_sub_cancel,ChordCut.avoidance]
    positivity
  linarith only [a,z,weight_quarter hk hr]
theorem energy_nonneg (hr : 1 ≤ r) (hn : r < n) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    0 ≤ energy k r G H :=
  mul_nonneg (kap_pos_nat hr hn).le (sum_nonneg fun _ _ => sq_nonneg _)
theorem OnLine.min_rate (p : OnLine k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = k*r-1) : 1/(r:ℝ) * (1/4) ≤ excess r G H :=
  (mul_le_mul_of_nonneg_left (star_quarter hk hr) (by positivity)).trans (p.edge hk hr pop)
theorem Obstruction.energy_pos (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) : 0 < energy k r G H := by
  have e := p.min_rate (by omega) (by omega) pop
  have u := p.coarse hk hr pop ls
  have pos := x_pos (by omega : 2 ≤ k)
  exact pos_of_mul_pos_right (by linarith only [u,e,pos,show 0 < 1/(r:ℝ) by positivity] :
    0 < lowWeight (k+1) r^2 * energy k r G H) (sq_nonneg _)
theorem Obstruction.strip (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : k ≤ 23 ∨ r ≤ 23) :
    1/1000 < energy k r G H := by
  have lo := p.min_rate (by omega) (by omega) pop
  have u := p.coarse hk hr pop ls
  have v := p.energy_pos hk hr pop ls
  have b2 : lowWeight (k+1) r ^ 2 ≤ 1/4 :=
    (pow_le_pow_left₀ (low_pos (by omega) (by omega)).le
      (Weights.upper (by omega) (by omega)) 2).trans (by norm_num)
  have z := u.trans (mul_le_mul_of_nonneg_right b2 v.le)
  rcases small with sk | sr
  · have x : (1:ℝ)/23 ≤ xParam k := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast sk)
    linarith only [lo,x,z,show (0:ℝ) ≤ 1/r by positivity]
  have y : (1:ℝ)/23 ≤ 1/r := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast sr)
  linarith only [lo,y,z,x_pos (by omega : 2 ≤ k)]
def CornerInput : Prop :=
  ∀ k r : ℕ, 24 ≤ k → 24 ≤ r → LSStatement k r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ),
      Obstruction (k+1) r G H → 1/16 < energy k r G H
theorem by_corner (corner : CornerInput) : EnergyInput := by
  intro k r hk hr s G H p _
  have small := (s (by omega)).1
  unfold floorV
  split
  · exact (corner k r (by omega) (by omega) small G H p).le
  exact (p.strip hk hr rfl small (by omega)).le
end Erdos1020.Slice
end
end

-- Erdos1020General.TailRange
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {e : ℝ}
def inflation (n r : ℕ) := ((n:ℝ)-1)/(n-r)
theorem inv24 (hk : 24 ≤ k) : 1/(k:ℝ) ≤ 1/24 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
theorem corner_weights (hk : 24 ≤ k) (hr : 24 ≤ r) :
    351/1000 ≤ lowWeight (k+1) r ∧ lowWeight (k+1) r ≤ lowWeight k r ∧
    lowWeight k r ≤ 377/1000 := by
  have t : 2 ≤ r := by omega
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have u := Weights.delta (by omega : 2 ≤ k) t
  refine ⟨le_trans ?_ (Weights.tail (by omega) t),?_,?_⟩
  · linarith only [inv24 hr]
  · linarith only [u,show 0 ≤ 1/(6*(k:ℝ)*(k+1)) by positivity]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine (Weights.affine (by omega) t).trans ?_
  have jp : (23:ℝ) ≤ j := by exact_mod_cast (show 23 ≤ j by omega)
  unfold Weights.linear
  field_simp
  linarith only [jp]
theorem corner_inflation (hk : 24 ≤ k) (hr : 24 ≤ r) (pop : n = (k+1)*r-1) :
    inflation n r ≤ 521/500 := by
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have pos : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  have f : (n:ℝ) = ((k:ℝ)+1)*r - 1 := by
    rw [pop,Nat.cast_sub (show 1 ≤ (k+1)*r by omega),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [inflation,div_le_iff₀ pos]
  linarith only [f,rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]
theorem corner_loss (hk : 24 ≤ k) (hr : 24 ≤ r) (eu : e ≤ 1) :
    199/2000 * xParam k ≤ loss k r e := by
  have a : 623/1000 ≤ upWeight k r := by
    rw [upWeight]
    linarith only [(corner_weights hk hr).2.2]
  refine le_trans ?_ (loss_base (by omega) (by omega) eu (by norm_num) a (by positivity)
    (Weights.delta (by omega) (by omega)))
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  unfold xParam
  field_simp
  linarith only [rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]
theorem corner_mix (hk : 24 ≤ k) (hr : 24 ≤ r) (ep : 0 ≤ e) (eu : e ≤ 1) :
    (623/1000)^2*e*(1-e) ≤ mixBound k r e := by
  refine mix_base (by omega) (by omega) ep eu (by norm_num) ?_
  rw [upWeight]
  linarith only [(corner_weights hk hr).2.2]
theorem Obstruction.small_rates (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    xParam k ≤ 2*energy k r G H ∧ excess r G H ≤ 2/5*energy k r G H ∧
    excess r G H ≤ 1/40 ∧ 607/1000 ≤ mean (r-1) H := by
  have s : 3 ≤ k := by omega
  have t : 3 ≤ r := by omega
  have lt := (p.nontrivial (by omega) (by omega)).1
  have ep : 0 ≤ excess r G H := (by positivity : 0 ≤ 1/(r:ℝ)*(1/4)).trans
    (p.min_rate (by omega) (by omega) pop)
  have v := p.energy_pos s t pop ls
  have xp := (x_pos (by omega : 2 ≤ k)).le
  obtain ⟨bl,bb,bu⟩ := corner_weights hk hr
  have b2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ lowWeight (k+1) r) (bb.trans bu) 2) v.le
  have e : excess r G H ≤ 81/1000 := by
    linarith only [(p.coarse s t pop ls).trans b2,xp,small]
  have mm := add_le_add (corner_mix hk hr ep lt.le)
    (mul_le_mul_of_nonneg_right (corner_loss hk hr lt.le) (sub_nonneg.mpr lt.le))
  have g := mm.trans (p.energy_test s t pop ls)
  have x := mul_le_mul_of_nonneg_left (inv24 hk) xp
  change xParam k * xParam k ≤ _ at x
  have a : (199/2000*(919/1000)-1/96)*xParam k + (623/1000)^2*(919/1000)*excess r G H ≤
      (377/1000)^2 * energy k r G H := by
    linarith only [g,x,b2,mul_le_mul_of_nonneg_left e xp,mul_le_mul_of_nonneg_left e ep]
  have z : excess r G H ≤ 2/5*energy k r G H := by linarith only [a,xp,v]
  have j : excess r G H ≤ 1/40 := by linarith only [z,small]
  refine ⟨by linarith only [a,ep,v],z,j,?_⟩
  rw [p.densities.2,upWeight]
  linarith only [mul_le_mul (by linarith : 623/1000 ≤ 1-lowWeight (k+1) r)
    (by linarith : 39/40 ≤ 1-excess r G H) (by norm_num) (by linarith)]
end Erdos1020.Slice
end
end

-- Erdos1020General.TailMean
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
def supportMass (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ip r (nested (r-1) H) (slack k r G H)
theorem Pair.mass_le (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    lowWeight (k+1) r * supportMass k r G H ≤ totalSlack k r G H := by
  rw [totalSlack,split_pair]
  have u := p.gap_slack (by omega) (by omega) pop ls
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (up_nonneg (by omega) (by omega)) u)) (low_pos (by omega) (by omega)).le
theorem OnLine.mean_cost (p : OnLine (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) :
    lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(loss k r (excess r G H) * (1-excess r G H)) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have pr := rate_pos t hn
  have eq : lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(mean r (upperTest k r G H) / rate n r) *
        (lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [eq,div_rate a t pop,p.test_average hn.le,loss]
  ring
theorem Obstruction.mean_sign (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) : avgSlack k r G H ≤ 0 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have s := rate_pos (by omega : 2 ≤ r) hn
  have d := Weights.delta (by omega : 2 ≤ k) (by omega : 2 ≤ r)
  have a := (p.nontrivial (by omega) (by omega)).1
  rw [p.slack_mean hn.le]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ((by positivity : 0 ≤ 1/(6*(k:ℝ)*(k+1))).trans d))
    (sub_nonneg.mpr a.le)) (mul_pos s b).le
theorem Obstruction.mass_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    supportMass k r G H ≤ 377/1000*energy k r G H - 227/1000*xParam k := by
  have v := p.energy_pos (by omega) (by omega) pop ls
  have e := (p.small_rates hk hr pop ls small).2.2.1
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have lt := (p.nontrivial (by omega) (by omega)).1
  have w := (corner_weights hk hr).2
  have b := w.1.trans w.2
  have pos := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have u := (p.mass_le (by omega) (by omega) pop ls).trans
    (p.sandwich (by omega) (by omega) pop ls).2
  rw [p.mean_cost (by omega) (by omega) pop] at u
  have g := mul_le_mul (corner_loss hk hr lt.le)
    (by linarith : 39/40 ≤ 1-excess r G H) (by norm_num)
    ((by positivity : 0 ≤ 199/2000*xParam k).trans (corner_loss hk hr lt.le))
  have x : xParam k * xParam k ≤ (1/24)*xParam k :=
    mul_le_mul_of_nonneg_right (inv24 hk) xp
  apply le_of_mul_le_mul_left _ pos
  linarith only [u,g,x,xp,mul_le_mul_of_nonneg_right b xp,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b pos.le) v.le]
end Erdos1020.Slice
end
end

-- Erdos1020General.TailSpectral
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
def higherSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack k r G H X - avgSlack k r G H - lin (label k r G H) X
theorem lin_blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) :
    linPart r (blend r G H a b) =
      fun X => a * linPart r (ind G) X + b * linPart r (nested (r-1) H) X := by
  ext X
  unfold linPart lin
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold coeff blend
  simp only [add_mul,mul_assoc,avg_add,avg_mul_left]
  ring
theorem gram_blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) :
    let V := nested (r-1) H
    linearGram r (blend r G H a b) (blend r G H a b) =
      a^2 * linearGram r (ind G) (ind G) + 2*a*b*linearGram r (ind G) V + b^2 * linearGram r V V := by
  dsimp only [linearGram,ip]
  rw [lin_blend]
  simp only [dot,← avg_mul_left,← avg_add]
  refine avg_congr fun X _ => ?_
  ring
theorem Pair.lift_energy (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r) (hn : r < n) :
    linearGram r (nested (r-1) H) (nested (r-1) H) ≤ energy k r G H := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have e := scaled_energy a t hn G H
  rw [upperTest,gram_blend] at e
  have c := mul_nonneg (sq_nonneg (upWeight k r)) (linear_size (by omega) hn (ind G)).1
  have d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (up_nonneg a t)) (low_pos a t).le) (p.cross t hn)
  have f := (linear_size (by omega) hn (nested (r-1) H)).1
  have g : lowWeight (k+1) r ≤ lowWeight k r := sub_nonneg.mp
    (le_trans (by positivity) (Weights.delta a t))
  have b := low_pos (by omega : 2 ≤ k+1) t
  apply le_of_mul_le_mul_left _ (pow_pos b 2)
  linarith only [e,c,d,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.le g 2) f]
theorem Pair.second_bound (p : Pair (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (secondField r H) (secondField r H) ≤ energy k r G H + xParam k ^ 2/4 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have l : Probability r (nested (r-1) H) := fun X _ => avg_range fun Y _ => p.range Y
  rw [second_eq hn.le]
  exact (l.first_bound hk hr pop).2.2.trans (add_le_add_left (p.lift_energy hk hr hn) _)
theorem higher_rep (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) :
    Drest r (upperTest k r G H) = fun X => lowWeight (k+1) r * higherSlack k r G H X := by
  ext X
  have pb := low_pos (by omega : 2 ≤ k+1) hr
  have pr := rate_pos hr hn
  rw [Drest,D,Fintype.card_fin,ratio_one,label_lin hk hr,higherSlack,slack,avgSlack]
  change (_ - _)/rate n r - 0 - _ = _
  field_simp
  ring
theorem Pair.higher_bound (p : Pair (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    lowWeight (k+1) r ^ 2 * ip r (higherSlack k r G H) (higherSlack k r G H) ≤ xParam k^2 / 4 := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := off_size a t pop
  have b := ((p.blend_prob t k a).first_bound hk hr pop).2.2
  rw [add_comm,← sub_le_iff_le_add,← second_pair (by omega : 0 < r)
    (by simpa using hn.2.2 : 2*r ≤ Fintype.card (Fin n)),higher_rep a t hn.2.1,ip,
    scale,comm,scale,← mul_assoc,← sq] at b
  exact b
end Erdos1020.Slice
end
end

-- Erdos1020General.TailField
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem Pair.small_higher (p : Pair (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (higherSlack k r G H) (higherSlack k r G H) ≤ 203/100 * xParam k ^ 2 := by
  have a := (corner_weights hk hr).1
  have b := p.higher_bound (by omega) (by omega) pop
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 351/1000) a 2
  have d : 0 ≤ ip r (higherSlack k r G H) (higherSlack k r G H) := EMC.Spec.nonneg _ _
  linarith only [b,d,mul_le_mul_of_nonneg_right c d,sq_nonneg (xParam k)]
theorem Obstruction.small_second (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    ip r (secondField r H) (secondField r H) ≤ (1011/1000)^2*energy k r G H := by
  have v := p.energy_pos (by omega) (by omega) pop ls
  have a := (p.small_rates hk hr pop ls small).1
  have b := p.second_bound (by omega) (by omega) pop
  have t : xParam k ≤ 1/24 := inv24 hk
  linarith only [b,v,mul_le_mul t a (x_pos (by omega)).le (by norm_num)]
theorem Pair.weighted_norm (p : Pair (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (hn : r < n) :
    let T := upperTest k r G H
    let L := lin (label k r G H)
    let f := fun X => (upWeight k r - T X) * L X
    ip r f f ≤ (649/1000)^2 * energy k r G H := by
  obtain ⟨bl,bb,bu⟩ := corner_weights hk hr
  have a : 351/1000 ≤ lowWeight k r := bl.trans bb
  rw [energy,variance_eq (by omega) hn (label_zero _ _ _ _)]
  dsimp only [ip,dot,mean]
  rw [← avg_mul_left]
  refine avg_mono fun X hx => ?_
  have h := p.blend_prob (by omega) k (by omega) X hx
  have s : (upWeight k r - upperTest k r G H X)^2 ≤ (649/1000)^2 := by
    unfold upWeight
    exact sq_le_sq' (by linarith only [bu,h.2]) (by linarith only [a,h.1])
  rw [← sq,mul_pow]
  exact mul_le_mul_of_nonneg_right s (sq_nonneg _)
theorem mixed_young {v : ℝ} {f g : Row n → ℝ}
    (a : ip r f f ≤ (1011/1000)^2*v) (b : ip r g g ≤ (649/1000)^2*v) :
    -(1011/1000)*(649/1000)*v ≤ ip r f g := by
  have z := EMC.Spec.nonneg (space r (Fin n)) (fun X => 649*f X + 1011*g X)
  have e : ip r (fun X => 649*f X + 1011*g X) (fun X => 649*f X + 1011*g X) =
      649^2 * ip r f f + 2*649*1011 * ip r f g + 1011^2 * ip r g g := by
    simp only [ip,dot,← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  change 0 ≤ ip _ _ _ at z
  linarith only [e,a,b,z]
theorem Obstruction.mixed_loss (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    -(117/1000) ≤ mixed k r G H H (label k r G H) := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have e := mixed_young (p.small_second hk hr pop ls small) (p.weighted_norm hk hr hn)
  rw [mixed,le_div_iff₀ (low_pos (by omega) (by omega))]
  linarith only [small,e,(corner_weights hk hr).1]
theorem Obstruction.boundary_min (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    (1-(1/24)^2)*(607/1000)*energy k r G H-117/1000*xParam k ≤
      moment r H (label k r G H) (slack k r G H) (xParam k) := by
  have h := (p.small_rates hk hr pop ls small).2.2.2
  have v := p.energy_pos (by omega) (by omega) pop ls
  have w : 1-((1:ℝ)/24)^2 ≤ 1-1/(k:ℝ)*(1/(r:ℝ)) := by
    rw [sq]
    exact sub_le_sub_left (mul_le_mul (inv24 hk) (inv24 hr) (by positivity) (by positivity)) 1
  have a := mul_le_mul_of_nonneg_right (mul_le_mul w h (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 1-(1/24)^2).trans w)) v.le
  have b := mul_le_mul_of_nonneg_left (p.mixed_loss hk hr pop ls small) (x_pos (by omega : 2 ≤ k)).le
  refine le_trans ?_ (p.first_lower (by omega) (by omega) pop ls)
  unfold xParam energy at *
  linarith only [a,b]
end Erdos1020.Slice
end
end

-- Erdos1020General.JointMoment
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n r : ℕ} {c : Fin n → ℝ}
variable {f g : Row n → Row n → ℝ}
def diff (c : Fin n → ℝ) (X Y : Row n) := lin c X - lin c Y
def reduced (c : Fin n → ℝ) (x : ℝ) (X Y : Row n) := lin c X - x*diff c X Y
theorem JointAvg.mono (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, f X Y ≤ g X Y) :
    JointAvg r f ≤ JointAvg r g :=
  avg_mono fun X hx => avg_mono fun Y hy => h X hx Y hy
theorem JointAvg.congr (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, f X Y = g X Y) :
    JointAvg r f = JointAvg r g :=
  avg_congr fun X hx => avg_congr fun Y hy => h X hx Y hy
theorem JointAvg.add (r : ℕ) (f g : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => f X Y + g X Y) = JointAvg r f + JointAvg r g := by
  simp only [JointAvg,avg_add]
theorem JointAvg.sub (r : ℕ) (f g : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => f X Y - g X Y) = JointAvg r f - JointAvg r g := by
  simp only [JointAvg,avg_sub]
theorem JointAvg.scale (r : ℕ) (z : ℝ) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => z * f X Y) = z * JointAvg r f := by
  simp only [JointAvg,avg_mul_left]
theorem JointAvg.upper (r : ℕ) (f : Row n → ℝ) : JointAvg r (fun X _ => f X) = mean r f := by
  refine avg_congr fun X hx => avg_const (powersetCard_nonempty.mpr ?_) _
  rw [(mem_powersetCard.mp hx).2]
  exact Nat.sub_le _ _
theorem JointAvg.lower (hn : r ≤ n) (f : Row n → ℝ) :
    JointAvg r (fun _ Y => f Y) = mean (r-1) f := lower_identity hn f
theorem diff_erase (c : Fin n → ℝ) {X : Row n} {i : Fin n} (hi : i ∈ X) :
    diff c X (X.erase i) = c i := by
  rw [diff,lin,lin,sum_erase_eq_sub hi]
  ring
theorem JointAvg.deleted (hr : 1 ≤ r) (hn : r ≤ n) (f : ℝ → ℝ) (c : Fin n → ℝ) :
    JointAvg r (fun X Y => f (diff c X Y)) = (1/(n:ℝ)) * ∑ i, f (c i) := by
  have pos : (0:ℝ) < r := by positivity
  have e : JointAvg r (fun X Y => f (diff c X Y)) =
      (1/(r:ℝ)) * mean r (lin (fun i => f (c i))) := by
    unfold mean
    rw [← avg_mul_left]
    refine avg_congr fun X hx => ?_
    rw [delete_avg hr (mem_powersetCard.mp hx).2,lin,mul_comm (1/(r:ℝ)),← div_eq_mul_one_div]
    congr 1
    exact sum_congr rfl fun i hi => congrArg f (diff_erase c hi)
  rw [e,linear_mean hn,lin]
  field_simp
theorem inflation_pos (hr : 1 ≤ r) (hn : r < n) : 0 < inflation n r := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (by linarith) (by linarith)
theorem inflate_kap (hr : 1 ≤ r) (hn : r < n) :
    inflation n r * kap n r = (r:ℝ)/n := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : 0 < (n:ℝ)-1 := by linarith
  have h' : 0 < (n:ℝ)-r := by linarith
  unfold inflation kap
  field_simp
theorem deleted_square (hr : 1 ≤ r) (hn : r < n) (c : Fin n → ℝ) :
    JointAvg r (fun X Y => diff c X Y ^ 2) = 1/(r:ℝ) * inflation n r * variance r c := by
  rw [JointAvg.deleted hr hn.le (fun t => t^2),variance,← mul_assoc, mul_assoc (1/(r:ℝ)),
    inflate_kap hr hn]
  field_simp
end Erdos1020.Slice
end
end

-- Erdos1020General.PointIncidence
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ} {Y : Row n}
def atLabel (i : Fin n) (X : Row n) : ℝ := if i ∈ X then 1 else 0
def site (r : ℕ) (f : Row n → ℝ) (i : Fin n) := ip r f (atLabel i)
def extensions (n r : ℕ) := (n:ℝ)-r+1
theorem atLabel_lin (i : Fin n) : atLabel i = lin (fun j => if j=i then 1 else 0) := by
  ext X
  simp [lin,atLabel]
theorem extensions_pos (hn : r ≤ n) : 0 < extensions n r := by
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast hn)) zero_lt_one
theorem Probability.site_range (p : Probability r f) (hn : r ≤ n) (i : Fin n) :
    0 ≤ site r f i ∧ site r f i ≤ (r:ℝ)/n := by
  have t := avg_coord (show r ≤ Fintype.card (Fin n) by simpa) i
  rw [Fintype.card_fin] at t
  refine ⟨div_nonneg (sum_nonneg fun X hx => mul_nonneg (p X hx).1 ?_) (Nat.cast_nonneg _),?_⟩
  · unfold atLabel
    split <;> norm_num
  rw [← t]
  refine avg_mono fun X hx => ?_
  unfold atLabel
  split
  · simpa using (p X hx).2
  simp
theorem site_eq (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (i : Fin n) :
    site r f i = (r:ℝ)/n * mean r f + kap n r * coeff r f i := by
  simpa only [site,ip,dot,space,atLabel,mean,Fintype.card_fin] using
    avg_mul_coord hr (show r < Fintype.card (Fin n) by simpa) f i
theorem extend_label (hr : 1 ≤ r) (hn : r ≤ n) (hY : Y.card = r-1) (i : Fin n) :
    extend Y (atLabel i) = atLabel i Y + (1-atLabel i Y)/extensions n r := by
  have h : 1 ≤ Yᶜ.card := by rw [card_compl,Fintype.card_fin,hY]; omega
  have t : (Yᶜ.card:ℝ) = extensions n r := by
    rw [card_compl,Fintype.card_fin,hY,Nat.cast_sub (show r-1 ≤ n by omega),
      Nat.cast_sub hr,Nat.cast_one,extensions]
    ring
  have e : atLabel i Yᶜ = 1-atLabel i Y := by by_cases a : i ∈ Y <;> simp [atLabel,a]
  rw [atLabel_lin,extend_lin h,t,← atLabel_lin,e]
theorem site_lift (hr : 1 ≤ r) (hn : r ≤ n) (H : Row n → ℝ) (i : Fin n) :
    site r (nested (r-1) H) i = site (r-1) H i +
      (mean (r-1) H - site (r-1) H i)/extensions n r := by
  unfold site
  rw [adj_extend hr hn]
  unfold ip dot mean
  rw [← avg_sub,div_eq_mul_inv,← avg_mul_right,← avg_add]
  refine avg_congr fun Y hy => ?_
  dsimp only
  rw [extend_label hr hn (mem_powersetCard.mp hy).2]
  ring
theorem site_delete (hr : 1 ≤ r) (f : Row n → ℝ) (i : Fin n) :
    JointAvg r (fun X Y => f X * (atLabel i X-atLabel i Y)) = site r f i/r := by
  rw [site,ip,dot,div_eq_mul_inv,← avg_mul_right]
  refine avg_congr fun X hx => ?_
  rw [delete_avg hr (mem_powersetCard.mp hx).2,← div_eq_mul_inv]
  congr 1
  have a {j : Fin n} (hj : j ∈ X) :
      atLabel i X-atLabel i (X.erase j) = if j=i then 1 else 0 := by
    rw [atLabel_lin]
    exact diff_erase (fun z => if z=i then 1 else 0) hj
  rw [sum_congr rfl (fun j hj => congrArg (f X * ·) (a hj))]
  simp [atLabel]
theorem Pair.site_insert (p : Pair k r G H) (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    (mean (r-1) H-site (r-1) H i)/extensions n r ≤ site r (ind G) i / r := by
  have eq : JointAvg r (fun X Y => H Y * (atLabel i X-atLabel i Y)) =
      site r (nested (r-1) H) i - site (r-1) H i := by
    rw [show site (r-1) H i = JointAvg r (fun _ Y => H Y * atLabel i Y)
      from (JointAvg.lower hn _).symm]
    simp only [JointAvg,site,ip,dot,nested,mul_sub,avg_sub,avg_mul_right]
  rw [site_lift hr hn,add_sub_cancel_left] at eq
  rw [← eq,← site_delete hr]
  refine JointAvg.mono fun X hx Y hy => ?_
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  have lower : H Y ≤ ind G X := by
    by_cases g : X ∈ G
    · simpa [ind,g] using (p.range Y).2
    have le : H Y ≤ 0 := le_of_not_gt fun h => g
      (completes_superset (G := G) (H := Positives H)
        (fun _ e _ v => p.insert (mem_filter.mp e).2 v) (mem_filter.mpr ⟨mem_univ _,h⟩) sub
        (by rw [sy,(mem_powersetCard.mp hx).2]; omega))
    simpa [ind,g] using le
  refine mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr ?_)
  by_cases a : i ∈ Y
  · simp [atLabel,a,sub a]
  simp [atLabel,a]
  split <;> norm_num
end Erdos1020.Slice
end
end

-- Erdos1020General.PointBounds
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem weight_room (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    (r:ℝ) ≤ lowWeight k r * n := by
  have q : (k:ℝ)*r ≤ n := by
    exact_mod_cast (show k*r ≤ n by rw [Nat.succ_mul] at pop; omega)
  have e : (1:ℝ)/k ≤ lowWeight k r := point_share hk hr
  have t := mul_le_mul e q (by positivity) (low_pos hk hr).le
  rwa [show (1:ℝ)/k*((k:ℝ)*r) = r by field_simp] at t
theorem site_test (k r : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    site r (upperTest k r G H) i = upWeight k r * site r (ind G) i +
      lowWeight k r * site r (nested (r-1) H) i := by
  unfold site ip upperTest blend
  rw [EMC.Spec.add,scale,scale]
theorem Pair.site_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    (upWeight k r*r+lowWeight k r)*mean (r-1) H ≤
      extensions n r * site r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have w := weight_room hk hr pop
  have pos := extensions_pos hn.le
  have t := p.site_insert (by omega) hn.le i
  rw [div_le_div_iff₀ pos (by positivity)] at t
  have l := mul_le_mul_of_nonneg_left t (up_nonneg hk hr)
  have h : Probability (r-1) H := fun Y _ => p.range Y
  have z := (h.site_range ((Nat.sub_le r 1).trans hn.le) i).1
  rw [site_test,site_lift (by omega) hn.le]
  have e := mul_nonneg (sub_nonneg.mpr w) z
  have c := mul_div_cancel₀ (mean (r-1) H - site (r-1) H i) pos.ne'
  simp only [extensions,upWeight] at l c ⊢
  linarith only [l,e,congrArg (lowWeight k r * ·) c]
theorem Pair.site_upper (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    extensions n r * site r (upperTest k r G H) i ≤
      extensions n r * ((r:ℝ)/n) - lowWeight k r * (1-mean (r-1) H) := by
  have hn := (off_size hk hr pop).2.1
  have pos := extensions_pos hn.le
  have b := low_pos hk hr
  have f : Probability (r-1) H := fun Y _ => p.range Y
  have g : Probability r (ind G) := fun X _ => ind_range G X
  have h := (f.site_range ((Nat.sub_le r 1).trans hn.le) i).2
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at h
  have a := mul_le_mul_of_nonneg_left (g.site_range hn.le i).2
    (mul_nonneg pos.le (up_nonneg hk hr))
  have z := mul_le_mul_of_nonneg_left h
    (mul_nonneg b.le (sub_nonneg.mpr (by exact_mod_cast hn.le : (r:ℝ) ≤ n)))
  rw [site_test,site_lift (by omega) hn.le]
  have c := mul_div_cancel₀ (mean (r-1) H - site (r-1) H i) pos.ne'
  have nz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have q : ((r:ℝ)-1)/n*((n:ℝ)-r) + 1 = extensions n r * ((r:ℝ)/n) := by
    unfold extensions
    field_simp
    ring
  simp only [extensions,upWeight] at a q c ⊢
  linarith only [a,z,congrArg (lowWeight k r * ·) q,congrArg (lowWeight k r * ·) c]
theorem Pair.site_min (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    ((r:ℝ)/n)*(upWeight k r*mean (r-1) H) ≤ site r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have e := p.site_lower hk hr pop i
  have f : Probability (r-1) H := fun Y _ => p.range Y
  have h := f.mean_range.1
  have t : extensions n r ≤ (n:ℝ) := by
    rw [extensions]
    linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  have b := mul_le_mul_of_nonneg_right t
    (mul_nonneg (by positivity : 0 ≤ (r:ℝ)/n) (mul_nonneg (up_nonneg hk hr) h))
  have nz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← mul_assoc (n:ℝ),mul_div_cancel₀ _ nz.ne'] at b
  apply le_of_mul_le_mul_left _ (extensions_pos hn.le)
  linarith only [e,b,mul_nonneg (low_pos hk hr).le h]
end Erdos1020.Slice
end
end

-- Erdos1020General.PointLabels
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ} {a b : ℝ}
def siteMean (r : ℕ) (f : Row n → ℝ) (i : Fin n) :=
  site r f i / ((r:ℝ)/n)
def siteScale (n r : ℕ) := (n:ℝ)/extensions n r
theorem label_formula (hr : 1 ≤ r) (hn : r < n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    let T := upperTest k r G H
    label k r G H i = inflation n r * (siteMean r T i - mean r T) / lowWeight (k+1) r := by
  have nz : 0 < n := by omega
  have pos : 0 < (r:ℝ)/n := by positivity
  dsimp only [siteMean]
  rw [site_eq hr hn,← inflate_kap hr hn,label,price,← show
    upperTest k r G H = blend r G H (upWeight k r) (lowWeight k r) from rfl]
  congr 1
  have u := inflation_pos hr hn
  have v := kap_pos_nat hr hn
  field_simp
  ring
theorem siteMean_range (p : Probability r f) (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    0 ≤ siteMean r f i ∧ siteMean r f i ≤ 1 := by
  have a : 0 < n := by omega
  have h := p.site_range hn i
  exact ⟨div_nonneg h.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (by simpa using h.2)⟩
theorem Pair.siteMean_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    (upWeight k r + lowWeight k r*(1/(r:ℝ))) * mean (r-1) H * siteScale n r ≤
      siteMean r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have nz : 0 < n := by omega
  have d := extensions_pos hn.le
  have h := p.site_lower hk hr pop i
  rw [siteMean,siteScale,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [h]
theorem Pair.siteMean_upper (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    siteMean r (upperTest k r G H) i ≤
      1 - lowWeight k r * (1/(r:ℝ)) * (1-mean (r-1) H) * siteScale n r := by
  have hn := (off_size hk hr pop).2.1
  have nz : 0 < n := by omega
  have d := extensions_pos hn.le
  have h := p.site_upper hk hr pop i
  rw [siteMean,siteScale,div_le_iff₀ (by positivity)]
  field_simp at h ⊢
  linarith only [h]
theorem Pair.point_caps (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    let f := inflation n r
    let B := lowWeight k r
    let mu := mean r (upperTest k r G H)
    let h := mean (r-1) H
    let b := lowWeight (k+1) r
    let a := upWeight k r;
    -(f*(mu-(a+B*(1/(r:ℝ)))*h*siteScale n r)/b) ≤ label k r G H i ∧
    label k r G H i ≤ f*(1-mu)/b-f*B*(1/(r:ℝ))*(1-h)*siteScale n r/b := by
  have hn := (off_size hk hr pop).2.1
  have d := inflation_pos (by omega) hn
  have b := low_pos (by omega : 2 ≤ k+1) hr
  dsimp only
  rw [label_formula (by omega) hn]
  constructor
  · rw [← neg_div,div_le_div_iff_of_pos_right b]
    linarith only [mul_le_mul_of_nonneg_left (p.siteMean_lower hk hr pop i) d.le]
  rw [← sub_div,div_le_div_iff_of_pos_right b]
  linarith only [mul_le_mul_of_nonneg_left (p.siteMean_upper hk hr pop i) d.le]
end Erdos1020.Slice
end
end

-- Erdos1020General.TailLabels
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem OnLine.mean_interval (p : OnLine (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (hn : r ≤ n) :
    upWeight k r ≤ mean r (upperTest k r G H) ∧
    mean r (upperTest k r G H) ≤ upWeight (k+1) r := by
  have a := (p.gap_prob (by omega)).mean_range
  rw [gap_mean hn] at a
  have b : 0 ≤ lowWeight k r - lowWeight (k+1) r :=
    le_trans (by positivity) (Weights.delta (by omega) (by omega))
  rw [p.test_average hn]
  exact ⟨le_add_of_nonneg_right (mul_nonneg b (sub_nonneg.mpr a.2)),
    by unfold upWeight; linarith only [mul_nonneg b a.1]⟩
theorem Obstruction.small_labels (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) (i : Fin n) : |label k r G H i| ≤ 209/200 := by
  have s : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size s t pop).2.1
  have nz : 0 < n := by omega
  obtain ⟨bl,_,bu⟩ := corner_weights hk hr
  have h := (p.small_rates hk hr pop ls small).2.2.2
  have siteMin : upWeight k r * mean (r-1) H ≤ siteMean r (upperTest k r G H) i := by
    rw [siteMean,le_div_iff₀ (by positivity),mul_comm]
    exact p.site_min s t pop i
  have lower : (623/1000)*(607/1000) ≤ siteMean r (upperTest k r G H) i :=
    le_trans (mul_le_mul (by unfold upWeight; linarith only [bu] : 623/1000 ≤ upWeight k r)
      h (by norm_num) (up_nonneg s t)) siteMin
  have cap := (siteMean_range (p.blend_prob t k s) (by omega : 1 ≤ r) hn.le i).2
  obtain ⟨mu,ma⟩ := p.mean_interval (by omega) (by omega) hn.le
  unfold upWeight at mu ma
  have b := low_pos (by omega : 2 ≤ k+1) t
  have f := inflation_pos (by omega) hn
  have g := corner_inflation hk hr pop
  have d := Weights.delta_cap (by omega : 4 ≤ k) t
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv24 hk) 2) b.le
  rw [label_formula (by omega) hn,abs_le,le_div_iff₀ b,div_le_iff₀ b]
  constructor
  · have e : mean r (upperTest k r G H) - siteMean r (upperTest k r G H) i ≤ 3/10 :=
      by linarith only [ma,bl,lower]
    linarith only [bl,mul_le_mul e g f.le (by norm_num)]
  have l : siteMean r (upperTest k r G H) i - mean r (upperTest k r G H) ≤
      (1+(1/24)^2)*lowWeight (k+1) r := by linarith only [cap,mu,d,u]
  linarith only [mul_le_mul l g f.le (by positivity),b]
theorem Obstruction.deleted_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    JointAvg r (fun X Y => diff (label k r G H) X Y ^ 2) ≤ 3/1000 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have f := inflation_pos (by omega) hn
  have v := p.energy_pos (by omega) (by omega) pop ls
  rw [deleted_square (by omega) hn]
  refine le_trans (mul_le_mul (mul_le_mul (inv24 hr) (corner_inflation hk hr pop)
    f.le (by norm_num)) small v.le (by norm_num)) ?_
  norm_num
end Erdos1020.Slice
end
end

-- EMC.Moments
section
open Finset
namespace EMC
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]
private def outsidePow (c : α → ℝ) (A : Finset α) (r : ℕ) :=
  ∑ i ∈ univ \ A, c i ^ r
private theorem outsidePow_insert (c : α → ℝ) {A : Finset α} {i : α} (hi : i ∉ A) (r : ℕ) :
    outsidePow c (insert i A) r = outsidePow c A r - c i ^ r := by
  rw [outsidePow, outsidePow, sum_outside, sum_outside, sum_insert hi]
  ring
private theorem outside_first {c : α → ℝ} (hc : ∑ i, c i = 0) (A : Finset α) :
    ∑ i ∈ univ \ A, c i = -lin c A := by
  rw [sum_outside, hc, zero_sub]
  rfl
private theorem subMoment_two {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) (A : Finset α) :
    let p := inclusionProb (Fintype.card α) k
    let j := A.card
    subMoment k 2 c A = (p j - 2*p (j+1) + p (j+2)) * lin c A ^ 2 +
      (p (j+1) - p (j+2)) * outsidePow c A 2 := by
  let p := inclusionProb (Fintype.card α) k
  let j := A.card
  have hs : ∑ i ∈ univ \ A, c i * subMoment k 1 c (insert i A) =
      (p (j+1) - p (j+2)) * (outsidePow c A 2 + lin c A * ∑ i ∈ univ \ A, c i) := by
    rw [outsidePow, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_sdiff.mp hi).2
    rw [subMoment_one hk hc, card_insert_of_notMem hi', lin, sum_insert hi', lin]
    unfold p j
    ring
  dsimp only
  rw [subMoment_step k 1, subMoment_one hk hc, hs, outside_first hc]
  unfold p j
  ring
private theorem subMoment_three {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) (A : Finset α) :
    let p := inclusionProb (Fintype.card α) k
    let j := A.card
    subMoment k 3 c A = (p j - 3*p (j+1) + 3*p (j+2) - p (j+3)) * lin c A ^ 3 +
      3 * (p (j+1) - 2*p (j+2) + p (j+3)) * lin c A * outsidePow c A 2 +
      (p (j+1) - 3*p (j+2) + 2*p (j+3)) * outsidePow c A 3 := by
  let p := inclusionProb (Fintype.card α) k
  let j := A.card
  let a := p (j+1) - 2*p (j+2) + p (j+3)
  let b := p (j+2) - p (j+3)
  have hs : ∑ i ∈ univ \ A, c i * subMoment k 2 c (insert i A) =
      (a * lin c A ^ 2 + b * outsidePow c A 2) * (∑ i ∈ univ \ A, c i) +
      2*a*lin c A * outsidePow c A 2 + (a-b) * outsidePow c A 3 := by
    conv_rhs =>
      arg 1; arg 2; rw [outsidePow]
    conv_rhs =>
      arg 2; rw [outsidePow]
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_sdiff.mp hi).2
    rw [subMoment_two hk hc, card_insert_of_notMem hi', outsidePow_insert c hi', lin,
      sum_insert hi', lin]
    unfold a b p j
    ring
  dsimp only
  rw [subMoment_step k 2, subMoment_two hk hc, hs, outside_first hc]
  unfold a b p j
  ring
theorem lin_cube {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) :
    let p := inclusionProb (Fintype.card α) k
    avg (layer k univ) (fun X => lin c X ^ 3) =
      (p 1 - 3*p 2 + 2*p 3) * ∑ i, c i ^ 3 := by
  simpa [subMoment_empty, show lin c ∅ = 0 by simp [lin], outsidePow]
    using subMoment_three hk hc ∅
theorem lin_fourth {k : ℕ} (hk : k ≤ Fintype.card α) {c : α → ℝ}
    (hc : ∑ i, c i = 0) :
    let p := inclusionProb (Fintype.card α) k
    avg (layer k univ) (fun X => lin c X ^ 4) =
      3*(p 2 - 2*p 3 + p 4) * (∑ i, c i ^ 2) ^ 2 +
        (p 1 - 7*p 2 + 12*p 3 - 6*p 4) * ∑ i, c i ^ 4 := by
  let p := inclusionProb (Fintype.card α) k
  have h : ∀ i, c i * subMoment k 3 c {i} =
      3*(p 2 - 2*p 3 + p 4) * (∑ j, c j ^ 2) * c i ^ 2 +
      (p 1 - 7*p 2 + 12*p 3 - 6*p 4) * c i ^ 4 +
      (p 2 - 3*p 3 + 2*p 4) * (∑ j, c j ^ 3) * c i := by
    intro i
    rw [subMoment_three hk hc]
    simp only [card_singleton, lin, sum_singleton, outsidePow, sum_outside]
    unfold p
    ring
  dsimp only
  rw [← subMoment_empty, subMoment_succ k 3]
  simp only [insert_empty_eq, h, sum_add_distrib, ← mul_sum, hc]
  unfold p
  ring
omit [DecidableEq α] in
theorem kap_critical {k : ℕ} (hn : Fintype.card α = 3*k+1) :
    kap (Fintype.card α) k = Cert.κ k := by
  rw [hn, kap, Cert.κ]
  push_cast
  ring_nf
theorem avg_lin_sq_critical {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => lin c X ^ 2) = Cert.κ k * ∑ i, c i ^ 2 := by
  rw [avg_lin_sq (by omega) (by omega) hc, kap_critical hn]
private theorem prob_succ {n k j : ℕ} (hjk : j ≤ k) (hjn : j ≤ n) :
    inclusionProb n k (j+1) = inclusionProb n k j * (k-j : ℝ) / (n-j : ℝ) := by
  rw [inclusionProb, inclusionProb, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjk, Nat.cast_sub hjn]
  rw [div_mul_eq_div_div]
  ring
private theorem probs_critical {k : ℕ} (hk : 3 ≤ k) :
    let p := inclusionProb (3*k+1) k
    p 1 = Cert.p₁ k ∧ p 2 = Cert.p₂ k ∧ p 3 = Cert.p₃ k ∧ p 4 = Cert.p₄ k := by
  dsimp only
  rw [prob_succ (show 3 ≤ k from hk) (by omega), prob_succ (show 2 ≤ k by omega) (by omega),
      prob_succ (show 1 ≤ k by omega) (by omega), inclusionProb_one]
  unfold Cert.p₄ Cert.p₃ Cert.p₂ Cert.p₁
  push_cast
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> ring_nf
theorem lin_cube_critical {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => lin c X ^ 3) =
      Cert.H3 k * (Cert.κ k * ∑ i, c i ^ 3) := by
  have hp := (kap_pos_nat (show 0 < k by omega) (show k < Fintype.card α by omega))
  rw [kap_critical hn] at hp
  obtain ⟨h₁,h₂,h₃,_⟩ := probs_critical hk
  rw [lin_cube (by omega) hc, hn, h₁, h₂, h₃, Cert.H3, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
theorem lin_fourth_critical {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    {c : α → ℝ} (hc : ∑ i, c i = 0) :
    avg (layer k univ) (fun X => lin c X ^ 4) =
      Cert.H22 k * (Cert.κ k * ∑ i, c i ^ 2) ^ 2 +
      Cert.H4 k * (Cert.κ k * ∑ i, c i ^ 4) := by
  have hp := (kap_pos_nat (show 0 < k by omega) (show k < Fintype.card α by omega))
  rw [kap_critical hn] at hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := probs_critical hk
  rw [lin_fourth (by omega) hc, hn, h₁, h₂, h₃, h₄, Cert.H22, Cert.H4, mul_pow,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne'), ← mul_assoc _ (Cert.κ k),
    div_mul_cancel₀ _ hp.ne']
end
end EMC
end

-- Erdos1020General.LabelFourth
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n j r i : ℕ} {c : Fin n → ℝ} {M : ℝ}
theorem inclusion_step (hn : j < n) (hi : i ≤ j) :
    inclusionProb n j (i+1) = inclusionProb n j i * (((j:ℝ)-i)/(n-i)) := by
  rw [inclusionProb,inclusionProb,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_sub (hi.trans hn.le),div_mul_div_comm]
  ring
theorem inclusion_bound (hn : j < n) (hi : i ≤ j) :
    inclusionProb n j (i+1) ≤ inclusionProb n j i * ((j:ℝ)/n) := by
  rw [inclusion_step hn hi]
  have nj : (j:ℝ) < n := by exact_mod_cast hn
  have a : (i:ℝ) ≤ j := by exact_mod_cast hi
  refine mul_le_mul_of_nonneg_left ?_ (by unfold inclusionProb; positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left nj.le (Nat.cast_nonneg (α := ℝ) i)]
theorem fourth_coeff (hj : 3 ≤ j) (hn : 2*j ≤ n) :
    let p := inclusionProb n j
    p 2-2*p 3+p 4 ≤ ((j:ℝ)/n)^2 ∧ p 1-7*p 2+12*p 3-6*p 4 ≤ (j:ℝ)/n := by
  have h : j < n := by omega
  have nz : 0 < n := by omega
  have cap : (j:ℝ)/n ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show 2*(j:ℝ) ≤ n by exact_mod_cast hn]
  have t (i : ℕ) : 0 ≤ inclusionProb n j i := by unfold inclusionProb; positivity
  have a := inclusion_bound h (by omega : 1 ≤ j)
  have b := (inclusion_bound h (by omega : 2 ≤ j)).trans (mul_le_mul_of_nonneg_left cap (t 2))
  have d := (inclusion_bound h hj).trans (mul_le_mul_of_nonneg_left cap (t 3))
  dsimp only
  rw [inclusionProb_one] at a ⊢
  constructor
  · linarith only [a,d,t 3]
  linarith only [b,t 4,t 2]
theorem capped_fourth (hj : 3 ≤ j) (hn : 2*j ≤ n)
    (zero : ∑ i, c i = 0) (cap : ∀ i, |c i| ≤ M) :
    let z := (j:ℝ)/n * ∑ i, c i^2
    mean j (fun X => lin c X ^ 4) ≤ 3*z^2+M^2*z := by
  have room : j ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have t : ∑ i, c i ^ 4 ≤ M^2 * ∑ i, c i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs] at a
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (c i))]
  have e := fourth_coeff hj hn
  have p := mul_le_mul_of_nonneg_right e.1 (sq_nonneg (∑ i, c i ^ 2))
  have u := mul_le_mul_of_nonneg_right e.2 (by positivity : 0 ≤ ∑ i, c i ^ 4)
  have v := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (j:ℝ)/n)
  dsimp only [mean,space]
  rw [lin_fourth room zero,Fintype.card_fin]
  linarith only [p,u,v]
theorem fourth_rounded (hr : 4 ≤ r) (hn : 2*r ≤ n) (hj : 3 ≤ j) (le : j ≤ r)
    (zero : ∑ i, c i = 0) (cap : ∀ i, |c i| ≤ 209/200)
    (f : inflation n r ≤ 521/500) (v : variance r c ≤ 1/16) :
    mean j (fun X => lin c X ^ 4) ≤ 1343/1000 * variance r c := by
  have lt : r < n := by omega
  have pos : 0 ≤ variance r c :=
    mul_nonneg (kap_pos_nat (by omega) lt).le (by positivity)
  have h : (j:ℝ)/n * (∑ i, c i^2) ≤ 521/500 * variance r c := calc
    _ ≤ (r:ℝ)/n * (∑ i, c i ^ 2) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)) (by positivity)
    _ = inflation n r * variance r c := by rw [variance,← mul_assoc,inflate_kap (by omega) lt]
    _ ≤ _ := mul_le_mul_of_nonneg_right f pos
  have sq := pow_le_pow_left₀ (by positivity) h 2
  refine (capped_fourth hj (by omega) zero cap).trans ?_
  linarith only [sq,h,mul_le_mul_of_nonneg_left v pos,pos]
end Erdos1020.Slice
end
end

-- Erdos1020General.TailFourth
section
open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {a b x : ℝ}
theorem convex_sq (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    (a-x*(a-b))^2 ≤ (1-x)*a^2+x*b^2 := by
  linarith only [mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg (a-b))]
theorem convex_four (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    (a-x*(a-b))^4 ≤ (1-x)*a^4+x*b^4 := by
  have t := pow_le_pow_left₀ (sq_nonneg _) (convex_sq lo hi a b) 2
  linarith only [t,convex_sq lo hi (a^2) (b^2)]
theorem Obstruction.reduced_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    JointAvg r (fun X Y => reduced (label k r G H) (xParam k) X Y ^ 4) ≤
      1343/1000 * energy k r G H := by
  have s : 2 ≤ k := by omega
  have hn := (off_size s (by omega) pop).2.2
  have x := (x_pos s).le
  have xl : xParam k ≤ 1 := by linarith only [x_half s]
  let c := label k r G H
  have f (j : ℕ) (hj : 3 ≤ j) (le : j ≤ r) :
      mean j (fun X => lin c X ^ 4) ≤ 1343/1000 * energy k r G H :=
    fourth_rounded (by omega) hn hj le (label_zero _ _ _ _)
      (p.small_labels hk hr pop ls small) (corner_inflation hk hr pop) small
  have test : JointAvg r (fun X Y => reduced c (xParam k) X Y ^ 4) ≤
      JointAvg r (fun X Y => (1-xParam k)*lin c X ^ 4+xParam k*lin c Y ^ 4) :=
    JointAvg.mono fun X _ Y _ => convex_four x xl (lin c X) (lin c Y)
  rw [JointAvg.add,JointAvg.scale,JointAvg.scale,JointAvg.upper,
    JointAvg.lower (show r ≤ n by omega)] at test
  refine test.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (f r (by omega) le_rfl) (sub_nonneg.mpr xl),
    mul_le_mul_of_nonneg_left (f (r-1) (by omega) (by omega)) x]
theorem excess_tail (a : ℝ) (h : 1 ≤ a) : a*(a-1) ≤ 4/27*a^4 ∧ (a-1)^2 ≤ a^4/16 := by
  have u : 0 ≤ a := by linarith
  constructor
  · linarith only [mul_nonneg (mul_nonneg u (show 0 ≤ a+3 by linarith)) (sq_nonneg (2*a-3))]
  have z : a-1 ≤ a^2/4 := by linarith only [sq_nonneg (a-2)]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) z 2]
theorem tail_pay {H U R u W q : ℝ} (xp : 0 ≤ x) (h : 0 ≤ H) (h' : H ≤ 1)
    (hu : 0 ≤ H*U) (mean : u ≤ 0) (e : U = R+u+W+x*q) :
    x*(H*R*U-H*U) ≤ (4/27*x+83/128*x^2)*R^4 + 1/40*W^2 + (2/3*x^2)*q^2 := by
  have pay : 0 ≤ (4/27*x+83/128*x^2)*R^4 + 1/40*W^2 + (2/3*x^2)*q^2 := by positivity
  rcases le_total R 1 with a | b
  · refine le_trans ?_ pay
    linarith only [mul_nonneg (mul_nonneg xp hu) (sub_nonneg.mpr a)]
  by_cases z : 0 < H
  · have pu := nonneg_of_mul_nonneg_right hu z
    have le : x*(H*R*U-H*U) ≤ x*(U*(R-1)) := by
      linarith only [mul_nonneg (mul_nonneg xp (mul_nonneg pu (sub_nonneg.mpr b)))
        (sub_nonneg.mpr h')]
    refine le.trans ?_
    obtain ⟨l,t⟩ := excess_tail R b
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left l xp,
      mul_le_mul_of_nonneg_left t (sq_nonneg x),sq_nonneg (W-20*x*(R-1)),
      mul_nonneg (sq_nonneg x) (sq_nonneg (4*q-3*(R-1))),
      mul_nonpos_of_nonpos_of_nonneg mean (mul_nonneg xp (sub_nonneg.mpr b))]
  have t := le_antisymm (le_of_not_gt z) h
  simpa [t] using pay
end Erdos1020.Slice
end
end

-- Erdos1020General.TailClose
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
theorem Pair.active (p : Pair k r G H) (hr : 1 ≤ r)
    {X Y : Row n} (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X)
    (pos : 0 < H Y) : X ∈ G := by
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  exact completes_superset (G := G) (H := Positives H)
    (fun _ e _ v => p.insert (mem_filter.mp e).2 v) (mem_filter.mpr ⟨mem_univ _,pos⟩) sub
    (by rw [sy,(mem_powersetCard.mp hx).2]; omega)
theorem Obstruction.tail_integral (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    moment r H (label k r G H) (slack k r G H) (xParam k) ≤
      supportMass k r G H + 4/27*(1343/1000)*energy k r G H + 108/1000*xParam k := by
  let c := label k r G H
  let x := xParam k
  let U := slack k r G H
  let u := avgSlack k r G H
  let W := higherSlack k r G H
  have xp : 0 < x := x_pos (by omega)
  have eq : JointAvg r (fun X Y => H Y * U X) = supportMass k r G H := by
    simp only [JointAvg,supportMass,ip,dot,nested,avg_mul_right,U]
  have z : JointAvg r (fun X Y => x * (H Y*reduced c x X Y*U X - H Y*U X)) ≤
      JointAvg r (fun X Y => (4/27*x+83/128*x^2)*reduced c x X Y^4 +
        1/40*W X^2+(2/3*x^2)*diff c X Y^2) := by
    refine JointAvg.mono fun X hx Y hy => tail_pay xp.le (p.range Y).1 (p.range Y).2 ?_
      (p.mean_sign (by omega) (by omega) pop) ?_
    · rcases (p.range Y).1.eq_or_lt with a | b
      · simp [← a]
      exact mul_nonneg b.le (p.localizes (by omega) (by omega) pop ls X
        (p.active (by omega) hx hy b)).1
    unfold reduced W higherSlack U c
    ring
  rw [JointAvg.scale,JointAvg.sub,eq,JointAvg.add,JointAvg.add,JointAvg.scale,
    JointAvg.scale,JointAvg.scale,JointAvg.upper] at z
  rw [show mean r (fun X => W X^2) = ip r W W by simp only [mean,sq,ip,dot]] at z
  change x * (moment r H c U x - supportMass k r G H) ≤ _ at z
  have a := mul_le_mul_of_nonneg_left (p.reduced_bound hk hr pop ls small)
    (show 0 ≤ 4/27*x+83/128*x^2 by positivity)
  have b := p.small_higher hk hr pop
  have d := mul_le_mul_of_nonneg_left (p.deleted_bound hk hr pop ls small) (sq_nonneg x)
  apply le_of_mul_le_mul_left _ xp
  unfold c U W x at *
  linarith only [z,a,b,d,mul_le_mul_of_nonneg_left small (sq_nonneg (xParam k)),
    sq_nonneg (xParam k)]
theorem Obstruction.corner (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    1/16 < energy k r G H := by
  by_contra! h
  linarith only [p.boundary_min hk hr pop ls h,p.mass_bound hk hr pop ls h,
    p.tail_integral hk hr pop ls h,p.energy_pos (by omega) (by omega) pop ls,
    x_pos (by omega : 2 ≤ k)]
theorem corner_certified : CornerInput := fun _ _ hk hr ls _ _ p => p.corner hk hr rfl ls
theorem energy_certified : EnergyInput := by_corner corner_certified
theorem window_of_exterior : ExteriorInput → BoundsInput := gap_windows energy_certified
end Erdos1020.Slice
end
end

-- Erdos1020General.ExteriorFourth
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {u : Fin n → ℝ} {M : ℝ}
theorem quad_coeff {p j : ℝ} (hj : 3 ≤ j) (hn : 5*j ≤ p) :
    j/p*((j-1)/(p-1))*((p-j)/(p-2))*((p-j-1)/(p-3)) ≤ kap p j ^ 2 := by
  have a : 0 < p := by linarith
  have b : 0 < p-1 := by linarith
  have c : 0 < p-2 := by linarith
  have d : 0 < p-3 := by linarith
  have e : 0 < p-j := by linarith
  have up : (j-1)*p*(p-1) ≤ j*(p-2)*(p-3) := by
    linarith only [mul_nonneg a.le (show 0 ≤ p-4*j-1 by linarith),hj]
  have z : (j-1)*p*(p-1)*(p-j-1) ≤ j*(p-2)*(p-3)*(p-j) := by
    apply mul_le_mul up (by linarith) (by linarith) (by positivity)
  have f : 0 < j := by linarith
  rw [kap]
  field_simp
  linarith only [z]
theorem inclusion_cap (hr : 3 ≤ r) (hn : 5*r ≤ n) :
    let p := inclusionProb n r
    p 2-2*p 3+p 4 ≤ kap n r ^ 2 ∧ p 1-7*p 2+12*p 3-6*p 4 ≤ kap n r := by
  have h : r < n := by omega
  have hj : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hl : 5*(r:ℝ) ≤ n := by exact_mod_cast hn
  have nz : 0 < (n:ℝ) := by linarith
  have a : 0 < (n:ℝ)-1 := by linarith
  have b : 0 < (n:ℝ)-2 := by linarith
  have c : 0 < (n:ℝ)-3 := by linarith
  have two : inclusionProb n r 2 = (r:ℝ)/n*((r-1)/(n-1)) := by
    simpa [inclusionProb_one] using inclusion_step h (show 1 ≤ r by omega)
  have s : inclusionProb n r 1 - inclusionProb n r 2 = kap n r := by
    rw [inclusionProb_one,two,kap]
    field_simp
    ring
  dsimp only
  constructor
  · have e : inclusionProb n r 2-2*inclusionProb n r 3+inclusionProb n r 4 =
        (r:ℝ)/n*((r-1)/(n-1))*((n-r)/(n-2))*((n-r-1)/(n-3)) := by
      rw [inclusion_step h hr,inclusion_step h (by omega : 2 ≤ r),two]
      norm_num
      field_simp
      ring
    rw [e]
    exact quad_coeff hj hl
  have a2 : 0 ≤ inclusionProb n r 2 := by unfold inclusionProb; positivity
  have a4 : 0 ≤ inclusionProb n r 4 := by unfold inclusionProb; positivity
  have cap : (r:ℝ)/n ≤ 1/2 := (div_le_iff₀ nz).mpr (by linarith)
  have u := (inclusion_bound h (by omega : 2 ≤ r)).trans (mul_le_mul_of_nonneg_left cap a2)
  linarith only [u,a4,s]
theorem sharp_fourth (hr : 3 ≤ r) (hn : 5*r ≤ n)
    (zero : ∑ i, u i = 0) (cap : ∀ i, |u i| ≤ M) :
    mean r (fun X => lin u X ^ 4) ≤ 3*(variance r u)^2 + M^2*variance r u := by
  have room : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have t : ∑ i, u i ^ 4 ≤ M^2 * ∑ i, u i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs] at a
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (u i))]
  have e := inclusion_cap hr hn
  have p := mul_le_mul_of_nonneg_right e.1 (sq_nonneg (∑ i, u i ^ 2))
  have z := mul_le_mul_of_nonneg_right e.2 (by positivity : 0 ≤ ∑ i, u i ^ 4)
  have v := mul_le_mul_of_nonneg_left t (kap_pos_nat (by omega : 0 < r) (by omega : r < n)).le
  unfold mean space variance
  rw [lin_fourth room zero,Fintype.card_fin]
  linarith only [p,z,v]
end Erdos1020.Slice.Exterior
end
end

-- Erdos1020General.ExteriorLinear
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {f g : Row n → ℝ} {a : ℝ}
theorem gram_eq (hr : 1 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    linearGram r f g = ip r (linPart r f) g := by
  have room : r < Fintype.card (Fin n) := by simpa
  have v := ((van_rest hr room g).lin_mul (coeff r f)).mean (by decide)
  have e := avg_lin room.le (sum_coeff r f)
  simp only [rest,sub_mul,avg_sub,avg_mul_left,linPart,e,mul_zero,sub_zero] at v
  rw [linearGram,ip,ip,comm _ _ g,comm _ (linPart r f) (linPart r g)]
  exact (sub_eq_zero.mp v).symm
theorem gram_variance (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    linearGram r f f = variance r (coeff r f) := by
  simp only [linearGram,ip,dot,linPart,variance_eq hr hn (sum_coeff r f),mean,sq]
theorem coeff_eq (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (i : Fin n) :
    coeff r f i = inflation n r * (siteMean r f i - mean r f) := by
  have z : 0 < n := by omega
  have a := inflation_pos hr hn
  have b := kap_pos_nat hr hn
  rw [siteMean,site_eq hr hn,← inflate_kap hr hn]
  field_simp
  ring
theorem inflation_le (hn : r < n) (s : rate n r ≤ 3/29) :
    inflation n r ≤ 32/29 := by
  have lt : (r:ℝ) < n := by exact_mod_cast hn
  rw [rate,Nat.cast_sub hn.le,div_le_iff₀ (by linarith)] at s
  rw [inflation,div_le_iff₀ (by linarith)]
  linarith only [s]
theorem coeff_bound (hr : 1 ≤ r) (hn : r < n) (s : rate n r ≤ 3/29)
    (p : Probability r f) (link : ∀ i, siteMean r f i ≤ 7/3*mean r f) (i : Fin n) :
    |coeff r f i| ≤ 3/2*mean r f := by
  have h := p.mean_range.1
  have a := (siteMean_range p hr hn.le i).1
  have d := link i
  rw [coeff_eq hr hn,abs_mul,abs_of_pos (inflation_pos hr hn)]
  have l : |siteMean r f i - mean r f| ≤ 4/3*mean r f :=
    abs_le.mpr ⟨by linarith only [h,a],by linarith only [d]⟩
  exact (mul_le_mul (inflation_le hn s) l (abs_nonneg _) (by norm_num)).trans
    (by linarith only [h])
theorem centered_square (hr : 3 ≤ r) (hn : 5*r ≤ n) (s : rate n r ≤ 3/29)
    (p : Probability r f) (link : ∀ i, siteMean r f i ≤ 7/3*mean r f) :
    let v := linearGram r f f
    let u := fun X => linPart r f X ^ 2 - v
    ip r u u ≤ 2*v^2 + 9/4*(mean r f)^2*v := by
  have t : 1 ≤ r := by omega
  have l : r < n := by omega
  have b := sharp_fourth hr hn (sum_coeff r f) (coeff_bound t l s p link)
  rw [← gram_variance t l] at b
  let v := linearGram r f f
  let L := linPart r f
  have id : ip r (fun X => L X ^ 2 - v) (fun X => L X ^ 2 - v) =
      mean r (fun X => L X ^ 4) - 2*v*ip r L L + v^2 := by
    have ne : (space r (Fin n)).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)
    simp only [ip,dot,mean]
    rw [← avg_mul_left,← avg_sub,← avg_const ne (v^2),← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  change mean r (fun X => L X ^ 4) ≤ 3*v^2 + (3/2*mean r f)^2*v at b
  change ip r (fun X => L X ^ 2 - v) (fun X => L X ^ 2 - v) ≤ 2*v^2+9/4*mean r f^2*v
  rw [id,show ip r L L = v from rfl]
  linarith only [b]
end Erdos1020.Slice.Exterior
end
end

-- Erdos1020General.ExteriorSplit
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z L : Row n → ℝ} {a : ℝ}
structure Costs (r : ℕ) (W Z : Row n → ℝ) : Prop where
  range : Probability r W
  marked : ∀ X ∈ space r (Fin n), 0 ≤ Z X ∧ Z X ≤ 21/10
  loss : mean r Z ≤ 107/100*mean r W
def split (W Z L : Row n → ℝ) (X : Row n) := if 0 < L X then 5/2 * W X else Z X
theorem split_point {w z l : ℝ} (p : 0 ≤ w) (u : w ≤ 1) (q : 0 ≤ z)
    (v : z ≤ 21/10) (ha : 0 ≤ a) :
    let s := if 0 < l then (5:ℝ)/2*w else z
    s ≤ 5/2*w+z ∧ s*s ≤ 25/4*w+21/10*z ∧
    5*a*(l*w)-3/5*(l*z)-5/2*a^2*w-9/100*z ≤ s*l^2 := by
  dsimp only
  split_ifs with h
  · refine ⟨le_add_of_nonneg_right q,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right u p,q]
    linarith only [mul_nonneg p (sq_nonneg (l-a)),mul_nonneg h.le q,q]
  have hl := le_of_not_gt h
  refine ⟨le_add_of_nonneg_left (by positivity),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right v q,p]
  linarith only [mul_nonneg q (sq_nonneg (l+3/10)),
    mul_nonpos_of_nonpos_of_nonneg hl (mul_nonneg ha p),mul_nonneg (sq_nonneg a) p]
theorem Costs.split_mean (h : Costs r W Z) (L : Row n → ℝ) :
    mean r (split W Z L) ≤ 357/100*mean r W := by
  have t : mean r (split W Z L) ≤ mean r (fun X => 5/2*W X+Z X) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 zero_le_one).1
  unfold mean at *
  rw [avg_add,avg_mul_left] at t
  have q := h.loss
  unfold mean at q
  linarith only [t,q]
theorem Costs.split_square (h : Costs r W Z) (L : Row n → ℝ) :
    ip r (split W Z L) (split W Z L) ≤ 8497/1000*mean r W := by
  have t : ip r (split W Z L) (split W Z L) ≤ mean r (fun X => 25/4*W X+21/10*Z X) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 zero_le_one).2.1
  have q := h.loss
  unfold mean at *
  rw [avg_add,avg_mul_left,avg_mul_left] at t
  linarith only [t,q]
theorem Costs.split_lower (h : Costs r W Z) (L : Row n → ℝ) (ha : 0 ≤ a) :
    5*a*ip r L W-3/5*ip r L Z-5/2*a^2*mean r W-963/10000*mean r W ≤
      ip r (split W Z L) (fun X => L X ^ 2) := by
  have t : mean r (fun X => 5*a*(L X*W X)-3/5*(L X*Z X)-5/2*a^2*W X-9/100*Z X) ≤
      ip r (split W Z L) (fun X => L X ^ 2) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 ha).2.2
  have q := h.loss
  unfold mean at *
  simp only [avg_sub,avg_mul_left] at t
  unfold ip dot at *
  linarith only [t,q]
theorem ip_cauchy (r : ℕ) (f g : Row n → ℝ) :
    (ip r f g)^2 ≤ ip r f f * ip r g g := by
  have p := nonneg (space r (Fin n)) f
  rcases p.eq_or_lt with e | e
  · unfold ip
    rw [dot_zero _ f g e.symm,← e]
    norm_num
  let a := ip r f f
  let b := ip r f g
  let h := fun X => a*g X-b*f X
  have q : 0 ≤ ip r h h := nonneg _ _
  have t : ip r h h = a^2 * ip r g g - 2*a*b*ip r f g + b^2 * ip r f f := by
    simp only [ip,dot,← avg_mul_left,← avg_add,← avg_sub]
    refine avg_congr fun X _ => ?_
    unfold h
    ring
  apply le_of_mul_le_mul_left _ (show 0 < ip r f f from e)
  unfold a b at t
  linarith only [t,q]
end Erdos1020.Slice.Exterior
end
end

-- Erdos1020General.FixedLayerPair
section
open Finset EMC
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n k r : ℕ} {G L : Family n} {H : Row n → ℝ} {c : ℝ}
structure Balanced (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop
    extends Pair k r G H where
  balance : Score k r (mean r (ind G)) (mean (r-1) H) = upWeight k r
  miss : mean r (ind G) < 1
  exterior : Exterior k G
structure Scaled (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop
    extends Balanced k r G H where
  constant : ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ Y, 0 < H Y → H Y = c
def NoScaledCounterexample (m r : ℕ) : Prop :=
  ∀ (G : Family ((m+1)*r-1)) (H : Row ((m+1)*r-1) → ℝ), ¬ Scaled (m+1) r G H
theorem balanced_of (h : Slice.Obstruction k r G H) : Balanced k r G H :=
  ⟨h.toPair,h.balance,h.miss,h.exterior⟩
theorem pair_scale (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = r)
    (sl : IsLeftShifted L) (sub : L ⊆ Twin.eligible k r G) (c0 : 0 < c) (c1 : c ≤ 1) :
    Pair k r G (fun Y => c * ind L Y) := by
  have p := Pair.actual sh ug sl sub
  refine ⟨sh,ug,fun X i j lt hj hi => mul_le_mul_of_nonneg_left (p.dec X i j lt hj hi) c0.le,
    fun Y => ⟨mul_nonneg c0.le (p.range Y).1,(mul_le_of_le_one_right c0.le (p.range Y).2).trans c1⟩,
    fun Y hy => p.support Y (pos_of_mul_pos_right hy c0.le)⟩
theorem Balanced.densities (p : Balanced k r G H) :
    mean r (ind G) = upWeight k r + lowWeight k r * excess r G H ∧
    mean (r-1) H = upWeight k r * (1-excess r G H) := by
  have eq := p.balance
  unfold Score upWeight at eq
  unfold excess upWeight
  constructor
  · linear_combination eq
  linear_combination eq
theorem Balanced.at_star (h : Balanced k r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    Twin.star n (k-1) r ≤ G.card := by
  by_contra! less
  have cap := ChordCut.to_star hk hr pop h.uniform h.pos_sub less.le
  have a : ∑ Y ∈ Twin.layer n (r-1), H Y ≤ (Twin.star n (k-1) (r-1) : ℝ) :=
    h.total_dom.trans (by exact_mod_cast cap)
  have size := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have pos : 0 < Twin.star n (k-1) (r-1) := by
    have e := ChordCut.strict_lower hk hr pop
    unfold ChordCut.avoidance at e
    have b : (0:ℚ) < n.choose (r-1) := by
      exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
    exact Nat.sub_pos_of_lt (by exact_mod_cast (div_lt_one b).mp e)
  have b : (G.card:ℝ) < Twin.star n (k-1) r := by exact_mod_cast less
  have split := Twin.star_split n (k-1) r
  have eq := (balance_iff hk hr pop h.uniform H).mp h.balance
  have id : (Twin.star n (k-1) r:ℝ) + (n-(k-1)).choose r = n.choose r := by exact_mod_cast split
  rw [← id] at eq
  have ps : 0 < (Twin.star n (k-1) (r-1):ℝ) := by exact_mod_cast pos
  linarith only [eq,mul_lt_mul_of_pos_right b ps,
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg ((n-(k-1)).choose r) : (0:ℝ) ≤ _)]
theorem Balanced.edge (p : Balanced k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = k*r-1) : eMin k r ≤ excess r G H := by
  have room := (ChordCut.room hk hr pop).trans (Nat.sub_le _ _)
  have pos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos room
  have h : 1 - Slice.failure k r ≤ mean r (ind G) := by
    rw [Slice.failure,← pop,one_sub_div pos.ne',mean,← density_mean p.uniform,density,
      ← Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast p.at_star hk hr pop) pos.le
  rw [star_line hk hr,p.densities.1] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) (low_pos hk hr)
theorem Balanced.nontrivial (p : Balanced k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    excess r G H < 1 ∧ 0 < mean (r-1) H := by
  have h := p.miss
  rw [p.densities.1,upWeight] at h
  have e : excess r G H < 1 := lt_of_mul_lt_mul_left
    (by linarith only [h] : lowWeight k r * excess r G H < lowWeight k r * 1) (low_pos hk hr).le
  rw [p.densities.2]
  exact ⟨e,mul_pos (up_pos hk hr) (sub_pos.mpr e)⟩
end Erdos1020.FixedLayer
end
end

