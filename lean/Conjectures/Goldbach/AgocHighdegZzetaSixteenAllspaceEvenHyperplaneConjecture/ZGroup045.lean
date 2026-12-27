import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup040
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup044

-- SPDX-License-Identifier: Apache-2.0

section
-- PulseScore
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
open scoped unitInterval
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}

abbrev Sensors := Fin 8 × Bool

def signal (U : Batch) (φ : O →+ G) (z : O) (i : Fin 8) (ξ : AddChar G ℂ) :=
  𝔼 u, ξ (φ (z * direction i * (U.raw u - 1)))

lemma signal_le (U : Batch) (φ : O →+ G) (z : O) (i : Fin 8) (ξ : AddChar G ℂ) :
    ‖signal U φ z i ξ‖ ≤ 1 :=
  (RCLike.norm_expect_le (K:=ℂ)).trans
    (expect_le univ_nonempty fun _ _ => (ξ.norm_apply _).le)

def sensors (U : Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) (i : Sensors) :=
  encode (signal U φ z i.1 ξ) (signal_le _ _ _ _ _) i.2

def sense (x : Sensors → I) := 𝔼 i : Fin 8, ‖decode fun b => x (i,b)‖

lemma sense_sensors (U : Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    sense (sensors U φ z ξ) = U.intensity φ z ξ := by
  unfold sense sensors
  refine expect_congr rfl fun i _ => ?_
  exact congrArg norm (decode_encode (signal U φ z i ξ) (signal_le _ _ _ _ _))

lemma sense_lip (x y : Sensors → I) (h : ∀ i, |(x i:ℝ)-y i| ≤ d) :
    |sense x - sense y| ≤ 4*d := by
  unfold sense
  rw [← expect_sub_distrib,← Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le univ_nonempty fun i _ => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans (decode_lip _ _ fun b => h (i,b))

def Small (U : Batch) (z : O) (Δ : AddSubgroup O) (B : ℝ) :=
  ∀ i u, z * direction i * (U.raw u - 1) ∈ Δ ∧
    ht (z * direction i * (U.raw u - 1)) ≤ B

lemma Small.sensors (h : Small U z Δ B) (hB : 0 ≤ B) (φ : O →+ G) (i : Sensors) :
    Band φ Δ B 1 (fun ξ => ((Project.sensors U φ z ξ i : ℝ) : ℂ)) := by
  refine band_encode hB (signal_le U φ z i.1) ?_ i.2
  exact Band.avg univ univ_nonempty hB fun u _ =>
    Band.char _ _ _ (h i.1 u).1 (h i.1 u).2

end
end Sixteen.Front.Project

end

section
-- CoarsePulse
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
open scoped unitInterval
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}

def coarse (n : ℕ) (a d : ℝ) (x : Sensors → I) :=
  interpolate n (fun s => Window.rise a d (sense s)) x

lemma coarse_range (n : ℕ) (a d : ℝ) (x : Sensors → I) :
    coarse n a d x ∈ Set.Icc (0:ℝ) 1 := by
  unfold coarse interpolate
  constructor
  · exact sum_nonneg fun u _ => mul_nonneg (clip_bounds _).1 (poly_nonneg _ _)
  conv_rhs => rw [← poly_sum n x]
  exact sum_le_sum fun u _ => mul_le_of_le_one_left (poly_nonneg _ _) (clip_bounds _).2

def precise (n : ℕ) (d : ℝ) :=
  n ≠ 0 ∧ (4/d)^2*(Fintype.card Sensors:ℝ)/n ≤ (1/16:ℝ)^2

lemma precise_exists (d : ℝ) : ∃ n, precise n d := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((4/d)^2*(Fintype.card Sensors:ℝ)*256 + 1)
  have hp : (0:ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n, (Nat.cast_pos (α:=ℝ) |>.mp hp).ne', (div_le_iff₀ hp).mpr ?_⟩
  linarith only [hn]

lemma precise.error (h : precise n d) (hd : 0 < d) (a : ℝ) (x : Sensors → I) :
    |Window.rise a d (sense x) - coarse n a d x| ≤ 1/16 := by
  have ht (x y : Sensors → I) (D : ℝ) (_ : 0 ≤ D) (he : ∀ i, |(x i:ℝ)-y i| ≤ D) :
      |Window.rise a d (sense x) - Window.rise a d (sense y)| ≤ (4/d)*D :=
    (rise_lip a hd _ _).trans <| (div_le_div_of_nonneg_right (sense_lip x y he) hd.le).trans_eq
      (by ring)
  have he := (poly_error h.1 (F:=fun s => Window.rise a d (sense s)) ht x).trans h.2
  unfold coarse
  nlinarith only [he, sq_abs (Window.rise a d (sense x) -
      interpolate n (fun s => Window.rise a d (sense s)) x)]

def coarseAt (n : ℕ) (a d : ℝ) (U : Batch) (φ : O →+ G) (z : O)
    (ξ : AddChar G ℂ) : I :=
  ⟨coarse n a d (sensors U φ z ξ),coarse_range _ _ _ _⟩

lemma coarse_band (hB : 0 ≤ B) (h : Small U z Δ B) (n : ℕ) (a d : ℝ) (φ : O →+ G) :
    Band φ Δ (Fintype.card Sensors*(n*B)) ((3^n)^Fintype.card Sensors)
      (fun ξ => ((coarseAt n a d U φ z ξ:ℝ):ℂ)) := by
  rw [← one_mul ((3^n:ℝ)^Fintype.card Sensors)]
  refine interpolation_band hB (sensors U φ z) (h.sensors hB φ)
    (F:=fun s => Window.rise a d (sense s)) (fun s => ?_) n
  rw [Window.rise,abs_of_nonneg (clip_bounds _).1]
  exact (clip_bounds _).2

end
end Sixteen.Front.Project

end

section
-- MajorityVote
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
open scoped unitInterval
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}

def majority (k : ℕ) (x : I) :=
  ∑ i : Fin (2*k+1), if k ≤ i.val then bernstein (2*k) i x else 0

lemma majority_range (k : ℕ) (x : I) :
    majority k x ∈ Set.Icc (0:ℝ) 1 := by
  have hs : ∑ i : Fin (2*k+1), bernstein (2*k) i x = 1 := by simp
  unfold majority
  constructor
  · refine sum_nonneg fun i _ => ?_
    split <;> simp [bernstein_nonneg]
  refine le_trans ?_ hs.le
  refine sum_le_sum fun i _ => ?_
  split <;> simp [bernstein_nonneg]

lemma vote_sum (k : ℕ) : ∑ i : Fin (2*k+1), (((2*k).choose i:ℝ) * (1/16)^k) =
    (1/4:ℝ)^k := by
  rw [← sum_mul,← Finset.sum_range (fun i => ((2*k).choose i:ℝ)),← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,
    Nat.cast_ofNat,pow_mul,← mul_pow]
  norm_num

lemma majority_low (k : ℕ) {x : I} (hx : (x:ℝ) ≤ 1/16) :
    majority k x ≤ (1/4:ℝ)^k := by
  unfold majority
  refine le_trans ?_ (vote_sum k).le
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    rw [bernstein_apply,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_of_le_one_right (pow_nonneg x.2.1 _)
      (pow_le_one₀ (sub_nonneg.mpr x.2.2) (by linarith [x.2.1]))).trans ?_
    exact (pow_le_pow_of_le_one x.2.1 x.2.2 hi).trans (pow_le_pow_left₀ x.2.1 hx _)
  positivity

lemma majority_high (k : ℕ) {x : I} (hx : 1-(x:ℝ) ≤ 1/16) :
    1 - majority k x ≤ (1/4:ℝ)^k := by
  have hs : ∑ i : Fin (2*k+1), bernstein (2*k) i x = 1 := by simp
  unfold majority
  conv_lhs => rw [← hs,← sum_sub_distrib]
  refine le_trans ?_ (vote_sum k).le
  refine sum_le_sum fun i _ => ?_
  split
  · rw [sub_self]; positivity
  rename_i hi
  rw [sub_zero,bernstein_apply,mul_assoc]
  have hp := sub_nonneg.mpr x.2.2
  have hq : 1 - (x:ℝ) ≤ 1 := by linarith [x.2.1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (mul_le_of_le_one_left (pow_nonneg hp _) (pow_le_one₀ x.2.1 x.2.2)).trans ?_
  exact (pow_le_pow_of_le_one hp hq (show k ≤ 2*k-i.val by omega)).trans
    (pow_le_pow_left₀ hp hx _)

end
end Sixteen.Front.Project

end

section
-- VoteFee
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
open scoped unitInterval
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}

def voteFee (L : ℝ) (n : ℕ) (i : Fin (n+1)) :=
  L^i.val * (1+L)^(n-i.val) * (n.choose i.val:ℝ)

lemma voteFee_sum (L : ℝ) (n : ℕ) :
    ∑ i, voteFee L n i = (L+(1+L))^n := by
  rw [add_pow,Finset.sum_range]
  rfl

lemma complement {x : AddChar G ℂ → ℝ}
    (hx : Band φ Δ B L (fun ξ => (x ξ:ℂ))) (hB : 0 ≤ B) :
    Band φ Δ B (1+L) (fun ξ => ((1-x ξ:ℝ):ℂ)) := by
  have he := (Band.const φ Δ 1).add (hx.smul (-1))
  simpa [max_eq_right hB,sub_eq_add_neg] using he

lemma vote_band (hB : 0 ≤ B) (x : AddChar G ℂ → I)
    (hx : Band φ Δ B L (fun ξ => ((x ξ:ℝ):ℂ))) (i : Fin (n+1)) :
    Band φ Δ (n*B) (voteFee L n i) (fun ξ => (bernstein n i (x ξ):ℂ)) := by
  have hy := complement (x:=fun ξ => (x ξ:ℝ)) hx hB
  have he := ((hx.pow i.val).mul (hy.pow (n-i.val))).smul (n.choose i.val:ℂ)
  have hb : ((i.val:ℝ)*B + ((n-i.val:ℕ):ℝ)*B) = n*B := by
    rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le i.is_le]
  have ht := he.mono hb.le (M:=voteFee L n i) (by simp [voteFee,mul_comm])
  simpa only [bernstein_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_sub,Complex.ofReal_one,mul_assoc] using ht

lemma majority_band (hB : 0 ≤ B) (hL : 0 ≤ L) (x : AddChar G ℂ → I)
    (hx : Band φ Δ B L (fun ξ => ((x ξ:ℝ):ℂ))) (k : ℕ) :
    Band φ Δ (((2*k:ℕ):ℝ)*B) ((L+(1+L))^(2*k)) (fun ξ => (majority k (x ξ):ℂ)) := by
  rw [← voteFee_sum]
  simp only [majority,Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
  refine Band.sum univ (by positivity) fun i _ => ?_
  by_cases hi : k ≤ i.val
  · simpa [hi] using vote_band hB x hx i
  simp only [if_neg hi]
  refine (Band.const _ _ 0).mono (by positivity) ?_
  rw [norm_zero]
  unfold voteFee
  positivity

end
end Sixteen.Front.Project

end

section
-- Switch
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
open scoped unitInterval
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}

structure Smooth (φ : O →+ G) (Δ : AddSubgroup O) (B L : ℝ) (v : AddChar G ℂ → ℝ) :
    Prop where
  bound : ∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1
  band : Band φ Δ B L (fun ξ => (v ξ : ℂ))

def Toggles (x v : AddChar G ℂ → ℝ) (a d ε : ℝ) :=
  ∀ ξ, (x ξ ≤ a → v ξ ≤ ε) ∧ (a+d ≤ x ξ → 1-v ξ ≤ ε)

def switch (n k : ℕ) (a d : ℝ) (U : Batch) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :=
  majority k (coarseAt n a d U φ z ξ)

def switchRad (n k : ℕ) (B : ℝ) := ((2*k:ℕ):ℝ) * (Fintype.card Sensors*(n*B))

def switchCost (n k : ℕ) :=
  let L := (3^n:ℝ)^Fintype.card Sensors
  (L+(1+L))^(2*k)

lemma switch_smooth (hB : 0 ≤ B) (h : Small U z Δ B) (n k : ℕ) (a d : ℝ) (φ : O →+ G) :
    Smooth φ Δ (switchRad n k B) (switchCost n k) (switch n k a d U φ z) where
  bound _ := majority_range _ _
  band := majority_band (by positivity) (by positivity) _ (coarse_band hB h n a d φ) k

lemma switch_toggles (h : precise n d) (hd : 0 < d) (k : ℕ) (a : ℝ)
    (U : Batch) (φ : O →+ G) (z : O) :
    Toggles (U.intensity φ z) (switch n k a d U φ z) a d ((1/4)^k) := by
  intro ξ
  have he := h.error hd a (sensors U φ z ξ)
  rw [sense_sensors] at he
  change |Window.rise a d _ - (coarseAt n a d U φ z ξ:ℝ)| ≤ _ at he
  constructor
  · intro hl
    apply majority_low
    have hr : Window.rise a d (U.intensity φ z ξ) = 0 := by
      rw [Window.rise,edgeClip,max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hl) hd.le),min_eq_right zero_le_one]
    rw [hr,zero_sub,abs_neg] at he
    exact (le_abs_self _).trans he
  intro hh
  apply majority_high
  have h₁ : 1 ≤ (U.intensity φ z ξ-a) / d :=
    (le_div_iff₀ hd).mpr (by linarith only [hh])
  rw [Window.rise,edgeClip,min_eq_left (h₁.trans (le_max_right ..))] at he
  exact (le_abs_self _).trans he

end
end Sixteen.Front.Project

end

section
-- SmoothOps
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
variable {G : Type} [AddCommGroup G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {f g : AddChar G ℂ → ℝ} {C M : ℝ}

omit [Nonempty I] [Nonempty J] in
lemma univ_pairs {V : Type} [AddCommMonoid V] [Module ℚ≥0 V] (v : I × J → V) :
    (𝔼 i, v i) = 𝔼 i, 𝔼 j, v (i,j) := by
  rw [← univ_product_univ,expect_product]

lemma Smooth.mul (hf : Smooth φ Δ B L f) (hg : Smooth φ Δ C M g) :
    Smooth φ Δ (B+C) (L*M) (fun ξ => f ξ * g ξ) where
  bound ξ := ⟨mul_nonneg (hf.bound ξ).1 (hg.bound ξ).1,
    (mul_le_of_le_one_left (hg.bound ξ).1 (hf.bound ξ).2).trans (hg.bound ξ).2⟩
  band := by simpa only [Complex.ofReal_mul] using hf.band.mul hg.band

lemma Smooth.zero (φ : O →+ G) (Δ : AddSubgroup O) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    Smooth φ Δ B L (fun _ => 0) where
  bound _ := ⟨le_rfl,zero_le_one⟩
  band := by simpa using (Band.const φ Δ 0).mono hB (M:=L) (by simpa using hL)

lemma Smooth.flip [Fintype G] (hf : Smooth φ Δ B L f) (hB : 0 ≤ B) :
    Smooth φ Δ B (1+L) (fun ξ => 1-f ξ) where
  bound ξ := ⟨sub_nonneg.mpr (hf.bound ξ).2,sub_le_self _ (hf.bound ξ).1⟩
  band := complement hf.band hB

lemma Smooth.pow (hf : Smooth φ Δ B L f) (k : ℕ) :
    Smooth φ Δ (k*B) (L^k) (fun ξ => (f ξ)^k) where
  bound ξ := ⟨pow_nonneg (hf.bound ξ).1 _,pow_le_one₀ (hf.bound ξ).1 (hf.bound ξ).2⟩
  band := by simpa only [Complex.ofReal_pow] using hf.band.pow k

lemma Smooth.avg {w : I → AddChar G ℂ → ℝ} (h : ∀ i, Smooth φ Δ B L (w i)) (hB : 0 ≤ B) :
    Smooth φ Δ B L (fun ξ => 𝔼 i, w i ξ) where
  bound ξ := ⟨expect_nonneg fun i _ => ((h i).bound ξ).1,
    expect_le univ_nonempty fun i _ => ((h i).bound ξ).2⟩
  band := by
    simp only [Complex.ofReal_expect]
    exact Band.avg univ univ_nonempty hB fun i _ => (h i).band

lemma Smooth.or [Fintype G] (hf : Smooth φ Δ B L f) (hB : 0 ≤ B) (k : ℕ) :
    Smooth φ Δ (k*B) (1+(1+L)^k) (fun ξ => 1-(1-f ξ)^k) :=
  ((hf.flip hB).pow k).flip (by positivity)

end
end Sixteen.Front.Project

end

section
-- DistinctDraw
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
variable {G : Type} [AddCommGroup G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {f g : AddChar G ℂ → ℝ} {C M : ℝ}

def splitDraw (w : I → J → ℝ) (t : I × J × J) :=
  if t.2.1 = t.2.2 then 0 else w t.1 t.2.1 * w t.1 t.2.2

lemma splitDraw_mean {w : I → J → ℝ} (hw : ∀ i j, w i j ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 i, 𝔼 j, w i j)^2 ≤ (𝔼 t, splitDraw w t) + 1 / Fintype.card J := by
  have hh (i : I) (j : J) :
      𝔼 l, w i j * w i l ≤ (𝔼 l, splitDraw w (i,j,l)) + 1 / Fintype.card J := by
    have he : 1 / (Fintype.card J : ℝ) = 𝔼 l : J, if j=l then (1:ℝ) else 0 := by
      rw [Fintype.expect_eq_sum_div_card]
      simp
    rw [he, ← expect_add_distrib]
    refine expect_le_expect fun l _ => ?_
    by_cases e : j=l
    · simp only [splitDraw,e,ite_true,zero_add]
      exact (mul_le_of_le_one_left (hw i l).1 (hw i l).2).trans (hw i l).2
    simp [splitDraw,e]
  rw [univ_pairs]
  simp_rw [univ_pairs (I:=J) (J:=J)]
  refine (expect_sq _).trans ?_
  calc
    _ ≤ 𝔼 i, 𝔼 j, ((𝔼 l, splitDraw w (i,j,l)) + 1 / Fintype.card J) := by
      refine expect_le_expect fun i _ => ?_
      rw [sq, Fintype.expect_mul_expect]
      exact expect_le_expect fun j _ => hh i j
    _ = _ := by simp only [expect_add_distrib,Fintype.expect_const]

lemma splitDraw_bound {w : I → J → ℝ} (hw : ∀ i j, w i j ∈ Set.Icc (0:ℝ) 1)
    (t : I × J × J) : splitDraw w t ∈ Set.Icc (0:ℝ) 1 := by
  unfold splitDraw
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨mul_nonneg (hw _ _).1 (hw _ _).1,
    (mul_le_of_le_one_left (hw _ _).1 (hw _ _).2).trans (hw _ _).2⟩

end
end Sixteen.Front.Project

end

section
-- PairStrength
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
variable {G : Type} [AddCommGroup G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {f g : AddChar G ℂ → ℝ} {C M : ℝ}

lemma splitDraw_smooth {w : I → J → AddChar G ℂ → ℝ} (hB : 0 ≤ B)
    (hw : ∀ i j, Smooth φ Δ B L (w i j)) (t : I × J × J) :
    Smooth φ Δ (B+B) (L*L) (fun ξ => splitDraw (fun i j => w i j ξ) t) := by
  unfold splitDraw
  by_cases e : t.2.1 = t.2.2
  · simp only [if_pos e]
    exact Smooth.zero φ Δ (by positivity) (mul_self_nonneg _)
  simp only [if_neg e]
  exact (hw _ _).mul (hw _ _)

lemma splitDraw_many {x w : I → J → ℝ} {ε : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hε : ε ≤ d) (hx : ∀ i j, x i j ≤ 1) (hw : ∀ i j, w i j ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i j, a+d ≤ x i j → 1-w i j ≤ ε)
    (hc : 1 / (Fintype.card J : ℝ) ≤ d^2/2) (hm : a+3*d ≤ 𝔼 i, 𝔼 j, x i j) :
    d^2/2 ≤ 𝔼 t, splitDraw w t := by
  have he (i : I) (j : J) : x i j ≤ w i j + (a+2*d) := by
    rcases le_total (a+d) (x i j) with h₁|h₂
    · linarith only [h i j h₁, hx i j, hε, ha, hd]
    linarith only [h₂, (hw i j).1, hd]
  have h₁ : a+3*d ≤ 𝔼 i, 𝔼 j, (w i j + (a+2*d)) :=
    hm.trans (expect_le_expect fun i _ => expect_le_expect fun j _ => he i j)
  simp only [expect_add_distrib,Fintype.expect_const] at h₁
  have h₂ : d ≤ 𝔼 i, 𝔼 j, w i j := by linarith only [h₁]
  have h₃ := (pow_le_pow_left₀ hd h₂ 2).trans (splitDraw_mean hw)
  linarith only [h₃,hc]

lemma splitDraw_le {w : I → J → ℝ} (hw : ∀ i j, w i j ∈ Set.Icc (0:ℝ) 1)
    (t : I × J × J) :
    splitDraw w t ≤ w t.1 t.2.1 ∧ splitDraw w t ≤ w t.1 t.2.2 := by
  unfold splitDraw
  split
  · exact ⟨(hw _ _).1,(hw _ _).1⟩
  exact ⟨mul_le_of_le_one_right (hw _ _).1 (hw _ _).2,
    mul_le_of_le_one_left (hw _ _).1 (hw _ _).2⟩

end
end Sixteen.Front.Project

end

section
-- VoteExpand
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
variable {G : Type} [AddCommGroup G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d : ℝ} {U : Batch} {z : O} {k n : ℕ}
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {f g : AddChar G ℂ → ℝ} {C M : ℝ}

def vote (k : ℕ) (w : I → ℝ) := 1-(1-(𝔼 i, w i))^k

def portion (k : ℕ) (w : I → ℝ) (i : I) := w i * ∑ j ∈ range k, (1-(𝔼 l, w l))^j

lemma vote_eq (k : ℕ) (w : I → ℝ) : vote k w = 𝔼 i, portion k w i := by
  unfold vote portion
  rw [← expect_mul]
  linarith only [mul_geom_sum (1-(𝔼 i, w i)) k]

lemma portion_range {w : I → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (i : I) :
    portion k w i ∈ Set.Icc (0:ℝ) (w i * k) := by
  have he : 0 ≤ 1-(𝔼 i, w i) := sub_nonneg.mpr (expect_le univ_nonempty fun i _ => (hw i).2)
  have he' : 1-(𝔼 i, w i) ≤ 1 := sub_le_self _ (expect_nonneg fun i _ => (hw i).1)
  unfold portion
  constructor
  · exact mul_nonneg (hw i).1 (sum_nonneg fun j _ => pow_nonneg he _)
  refine mul_le_mul_of_nonneg_left ?_ (hw i).1
  simpa using (sum_le_sum (s:=range k) fun j _ => pow_le_one₀ he he' (n:=j))

variable [Fintype G] {w : I → AddChar G ℂ → ℝ}

lemma vote_smooth (hB : 0 ≤ B) (h : ∀ i, Smooth φ Δ B L (w i)) (k : ℕ) :
    Smooth φ Δ (k*B) (1+(1+L)^k) (fun ξ => vote k fun i => w i ξ) :=
  (Smooth.avg h hB).or hB k

lemma portion_band (hB : 0 ≤ B) (hL : 0 ≤ L) (h : ∀ i, Smooth φ Δ B L (w i)) (k : ℕ) (i : I) :
    Band φ Δ (B+k*B) (L*(k*(1+L)^k)) (fun ξ => (portion k (fun j => w j ξ) i : ℂ)) := by
  have hm := (Smooth.avg h hB).flip hB
  have he (j) (hj : j ∈ range k) : Band φ Δ (k*B) ((1+L)^k)
      (fun ξ => ((1-𝔼 l, w l ξ:ℝ):ℂ)^j) := by
    have hj' := (mem_range.mp hj).le
    refine (hm.band.pow j).mono ?_ (pow_le_pow_right₀ (by linarith) hj')
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj') hB
  have ht := (h i).band.mul (Band.sum (range k) (by positivity) he)
  simpa only [portion,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,sum_const,
    card_range,nsmul_eq_mul] using ht

end
end Sixteen.Front.Project

end

section
-- Deck
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d τ : ℝ} {U : Batch} {z : O} {k n b : ℕ}

structure Deck where
  V : Batch
  W : Batch
  S : Batch

namespace Deck
variable (P : Deck)

abbrev Ticket := P.W.I × P.S.I × P.S.I

def scale (i : P.W.I) (j : P.S.I) := P.W.u i * P.S.u j

def unit1 (t : P.Ticket) := P.scale t.1 t.2.1
def unit2 (t : P.Ticket) := P.scale t.1 t.2.2

def Readable (z : O) (Δ : AddSubgroup O) (B : ℝ) :=
  ∀ i j, Small P.V (z*(P.scale i j:O)) Δ B

def Local (n k : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    (i : P.W.I) (j : P.S.I) := switch n k a d P.V φ (z*(P.scale i j:O))

def dual (n k : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    (t : P.Ticket) (ξ : AddChar G ℂ) :=
  splitDraw (fun i j => P.Local n k a d φ z i j ξ) t

def whole (n k b : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    (ξ : AddChar G ℂ) := vote b fun t => P.dual n k a d φ z t ξ

def item (n k b : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    (t : P.Ticket) (ξ : AddChar G ℂ) :=
  portion b (fun t => P.dual n k a d φ z t ξ) t

def Accurate (U : Batch) (d τ : ℝ) :=
  Samples U P.V P.W P.S ∧ 1/(Fintype.card P.S.I:ℝ) ≤ d^2/2 ∧ Spaced P.S τ

lemma local_range (n k : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    (i : P.W.I) (j : P.S.I) (ξ : AddChar G ℂ) :
    P.Local n k a d φ z i j ξ ∈ Set.Icc (0:ℝ) 1 := majority_range _ _

lemma dual_range (n k : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    (t : P.Ticket) (ξ : AddChar G ℂ) :
    P.dual n k a d φ z t ξ ∈ Set.Icc (0:ℝ) 1 :=
  splitDraw_bound (fun i j => P.local_range _ _ _ _ _ _ i j ξ) _

lemma item_range (n k b : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    (t : P.Ticket) (ξ : AddChar G ℂ) :
    P.item n k b a d φ z t ξ ∈ Set.Icc (0:ℝ) (P.dual n k a d φ z t ξ * b) :=
  portion_range (fun t => P.dual_range _ _ _ _ _ _ t ξ) _ _

lemma whole_eq (n k b : ℕ) (a d : ℝ) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    P.whole n k b a d φ z ξ = 𝔼 t, P.item n k b a d φ z t ξ :=
  vote_eq _ _

end Deck

end
end Sixteen.Front.Project

end

section
-- TicketCost
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d τ : ℝ} {U : Batch} {z : O} {k n b : ℕ}
namespace Deck
variable {P : Deck}

def dualRad (n k : ℕ) (B : ℝ) := switchRad n k B + switchRad n k B
def dualCost (n k : ℕ) := switchCost n k * switchCost n k
def itemRad (n k b : ℕ) (B : ℝ) := dualRad n k B + b * dualRad n k B
def itemCost (n k b : ℕ) := dualCost n k * (b*(1+dualCost n k)^b)
def wholeRad (n k b : ℕ) (B : ℝ) := b * dualRad n k B
def wholeCost (n k b : ℕ) := 1+(1+dualCost n k)^b

lemma Readable.dual_smooth (h : P.Readable z Δ B) (hB : 0 ≤ B) (n k : ℕ)
    (a d : ℝ) (φ : O →+ G) (t : P.Ticket) :
    Smooth φ Δ (dualRad n k B) (dualCost n k) (P.dual n k a d φ z t) :=
  splitDraw_smooth (w:=P.Local n k a d φ z) (by unfold switchRad; positivity)
    (fun i j => switch_smooth hB (h i j) n k a d φ) t

lemma Readable.whole_smooth (h : P.Readable z Δ B) (hB : 0 ≤ B) (n k b : ℕ)
    (a d : ℝ) (φ : O →+ G) :
    Smooth φ Δ (wholeRad n k b B) (wholeCost n k b) (P.whole n k b a d φ z) :=
  vote_smooth (by unfold dualRad switchRad; positivity) (h.dual_smooth hB n k a d φ) b

lemma Readable.item_band (h : P.Readable z Δ B) (hB : 0 ≤ B) (n k b : ℕ)
    (a d : ℝ) (φ : O →+ G) (t : P.Ticket) :
    Band φ Δ (itemRad n k b B) (itemCost n k b)
      (fun ξ => (P.item n k b a d φ z t ξ : ℂ)) :=
  portion_band (by unfold dualRad switchRad; positivity)
    (by unfold dualCost; exact mul_self_nonneg _) (h.dual_smooth hB n k a d φ) b t

lemma item_le (P : Deck) (n k b : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    (t : P.Ticket) (ξ : AddChar G ℂ) :
    P.item n k b a d φ z t ξ ≤ b :=
  (P.item_range n k b a d φ z t ξ).2.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (P.dual_range _ _ _ _ _ _ _ _).2)

end Deck

end
end Sixteen.Front.Project

end

section
-- TicketMass
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.Window Sixteen.Aux CMGold
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {Δ : AddSubgroup O} {B L a d τ : ℝ} {U : Batch} {z : O} {k n b : ℕ}
namespace Deck
variable {P : Deck}

lemma Accurate.mean (h : P.Accurate U d τ) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    U.intensity φ z ξ ≤ 𝔼 i, 𝔼 j, P.V.intensity φ (z * (P.scale i j:O)) ξ := by
  simpa only [scale,Units.val_mul,mul_assoc,Batch.raw] using h.1 φ z ξ

lemma Accurate.high (h : P.Accurate U d τ) (ha : 0 ≤ a) (hd : 0 < d)
    (hn : precise n d) (hk : (1/4:ℝ)^k ≤ d) (b : ℕ)
    {ξ : AddChar G ℂ} (hx : a+3*d ≤ U.intensity φ z ξ) :
    1 - P.whole n k b a d φ z ξ ≤ (1-d^2/2)^b := by
  have he : d^2/2 ≤ 𝔼 t, P.dual n k a d φ z t ξ := by
    refine splitDraw_many (x:=fun i j => P.V.intensity φ (z*(P.scale i j:O)) ξ)
      (w:=fun i j => P.Local n k a d φ z i j ξ) ha hd.le hk
      (fun i j => Batch.intensity_le _ _ _ _) (fun i j => P.local_range _ _ _ _ _ _ i j ξ)
      ?_ h.2.1 (hx.trans (h.mean φ z ξ))
    exact fun i j => (switch_toggles hn hd k a P.V φ (z*(P.scale i j:O)) ξ).2
  unfold whole vote
  rw [sub_sub_cancel]
  exact pow_le_pow_left₀
    (sub_nonneg.mpr (expect_le univ_nonempty fun t _ => (P.dual_range _ _ _ _ _ _ t ξ).2))
    (sub_le_sub_left he 1) _

lemma item_both (P : Deck) (ha : precise n d) (hd : 0 < d) (b : ℕ)
    (t : P.Ticket) (ξ : AddChar G ℂ)
    (h : P.V.intensity φ (z*(P.unit1 t:O)) ξ ≤ a ∨
         P.V.intensity φ (z*(P.unit2 t:O)) ξ ≤ a) :
    P.item n k b a d φ z t ξ ≤ (1/4)^k*b := by
  have hv := splitDraw_le (w:=fun i j => P.Local n k a d φ z i j ξ)
    (fun i j => P.local_range _ _ _ _ _ _ i j ξ) t
  refine (P.item_range _ _ _ _ _ _ _ _ _).2.trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rcases h with h|h
  · exact hv.1.trans ((switch_toggles ha hd k a P.V φ (z*(P.unit1 t:O)) ξ).1 h)
  exact hv.2.trans ((switch_toggles ha hd k a P.V φ (z*(P.unit2 t:O)) ξ).1 h)

lemma item_null (P : Deck) (n k b : ℕ) (a d : ℝ) (φ : O →+ G) (z : O)
    {t : P.Ticket} (ht : t.2.1 = t.2.2) (ξ : AddChar G ℂ) :
    P.item n k b a d φ z t ξ = 0 := by
  simp [item,portion,dual,splitDraw,ht]

lemma Accurate.far (h : P.Accurate U d τ)
    {t : P.Ticket} (ht : t.2.1 ≠ t.2.2) :
    τ < |unitLog embedO (P.unit1 t) - unitLog embedO (P.unit2 t)| :=
  h.2.2.mul _ ht

end Deck

end
end Sixteen.Front.Project

end
