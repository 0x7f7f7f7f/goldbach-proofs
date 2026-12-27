import Conjectures.Erdos.P787.Interface
import Conjectures.Erdos.P787.Bohr

section
namespace AV787

open Erdos787Beker Finset
open scoped Pointwise NNReal
variable {m : ℕ} [NeZero m]

def Fits (B : BohrSet (ZMod m)) (ρ : ℝ≥0) (l : ℝ) : Prop :=
  B.Regular ∧ (B.rank : ℝ) ≤ l ∧ 0 < ρ ∧ ρ ≤ 1 ∧
    -Real.log (ρ : ℝ) ≤ l ∧ ∀ γ, B.width γ = ρ

def Ball (D : Finset (ZMod m)) (l : ℝ) : Prop :=
  ∃ B : BohrSet (ZMod m), ∃ ρ : ℝ≥0, D = B.carrier ∧ Fits B ρ l

structure BallFacts (m r : ℕ) [NeZero m] (ε : ℝ) : Prop where
  initial : Ball (univ : Finset (ZMod m)) 1
  level : ∀ {D : Finset (ZMod m)} {l}, Ball D l → 0 ≤ l
  nonempty : ∀ {D : Finset (ZMod m)} {l}, Ball D l → D.Nonempty
  symmetric : ∀ {D : Finset (ZMod m)} {l}, Ball D l → ∀ x ∈ D, -x ∈ D
  large : ∀ {D : Finset (ZMod m)} {l}, Ball D l → l ≤ (r : ℝ)^20 → 1 / ε ≤ (D.card : ℝ)
  double : ∀ {D : Finset (ZMod m)} {l}, Ball D l → Ball (D.image fun x => x+x) l
  shrink : ∀ {D : Finset (ZMod m)} {l}, Ball D l → l ≤ (r : ℝ)^20 →
    ∃ C l', Ball C l' ∧ l' ≤ l + (r : ℝ)^4 ∧ smallShift ε D C ∧
      ((D+C).card : ℝ) ≤ 2 * D.card

def CanMakeBalls : Prop :=
  ∀ᶠ r : ℕ in Filter.atTop, ∀ (m : ℕ) [NeZero m], Odd m →
    (r : ℝ)^100 ≤ Real.log (m : ℝ) → BallFacts m r (1 / ((2 : ℝ)^r)^(r^2))

end AV787
end

section
noncomputable section

namespace AV787

open Finset Erdos787Beker
open scoped Pointwise NNReal

variable {m : ℕ} [NeZero m]

def RadiusEstimate (r : ℕ) : Prop :=
  ∀ {l b d ρ : ℝ}, -Real.log ρ ≤ l → 0 < ρ → 1 ≤ b → b ≤ (r:ℝ)^20 →
    0 ≤ d → d ≤ (r:ℝ)^9 →
    -Real.log (ρ * (1 / ((2:ℝ)^r)^(300*r)) / (400000 * b^2 * (2*d+1)) / 2) ≤ l + (r:ℝ)^9

open scoped Classical in
theorem narrow {r : ℕ} (hest : RadiusEstimate r) (hr : 1 ≤ r)
    (B R : BohrSet (ZMod m)) (J : Finset (AddCharacter (ZMod m)))
    (ρ ν ρ' : ℝ≥0) (d : ℕ) {l : ℝ} (hB : Fits B ρ l) (hl : l ≤ (r:ℝ)^20)
    (hν : (ν:ℝ) = 1 / ((2:ℝ)^r)^(300*r))
    (hJ : R.frequencies = B.frequencies ∪ J) (hcard : J.card ≤ d)
    (hd : (d:ℝ) ≤ (r:ℝ)^9) (hflat : ∀ γ, R.width γ = ρ')
    (hsize : ρ * ν / (400000 * (max B.rank 1 : ℕ)^2 * (2*(d:ℝ≥0)+1)) ≤ ρ') :
    ∃ W : Finset (ZMod m), Ball W (l + (r:ℝ)^9) ∧ W ⊆ B.carrier ∧ W ⊆ R.carrier := by
  obtain ⟨_,hrank,hpos,hu,hlog,hwidth⟩ := hB
  let b := max B.rank 1
  have hb : (1:ℝ) ≤ b := by exact_mod_cast le_max_right B.rank 1
  have hb' : (b:ℝ) ≤ (r:ℝ)^20 := by
    dsimp [b]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (hrank.trans hl) (one_le_pow₀ (by exact_mod_cast hr))
  have hv : (0:ℝ≥0) < ν := by
    change (0:ℝ) < ν
    rw [hν]
    positivity
  have hv1 : ν ≤ 1 := by
    change (ν:ℝ) ≤ 1
    rw [hν]
    exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num))) |>.trans (by norm_num)
  let q := ρ * ν / (400000 * (b:ℝ≥0)^2 * (2*(d:ℝ≥0)+1))
  have hb₁ : (1:ℝ≥0) ≤ (b:ℝ≥0) := by exact_mod_cast le_max_right B.rank 1
  have hden : (1:ℝ≥0) ≤ 400000 * (b:ℝ≥0)^2 * (2*(d:ℝ≥0)+1) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb₁))
      (le_add_self)
  have hq : 0 < q := div_pos (mul_pos hpos hv) (lt_of_lt_of_le zero_lt_one hden)
  have hqρ : q ≤ ρ := (div_le_self (by positivity) hden).trans (mul_le_of_le_one_right (by positivity) hv1)
  let F : BohrSet (ZMod m) := ⟨R.frequencies, fun _ => q⟩
  obtain ⟨s,hs,hs',hsreg⟩ := F.exists_regular_dilate
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have sw : s*q ≤ q := mul_le_of_le_one_left hq.le hs'
  have hsq : q/2 ≤ s*q := by
    rw [show q/2=(1/2:ℝ≥0)*q by rw [one_div,inv_mul_eq_div]]
    exact mul_le_mul_of_nonneg_right hs hq.le
  have hcost := hest hlog (by exact_mod_cast hpos) hb hb' (Nat.cast_nonneg _) hd
  have hlog' : -Real.log ((s*q:ℝ≥0) : ℝ) ≤ l+(r:ℝ)^9 := by
    have ht : (0:ℝ) < ((q/2:ℝ≥0):ℝ) := by exact_mod_cast (show (0:ℝ≥0)<q/2 by positivity)
    refine le_trans (neg_le_neg (Real.log_le_log ht (by exact_mod_cast hsq))) ?_
    dsimp only [q]
    push_cast
    rw [hν]
    exact hcost
  have hrank' : ((F.dilate s).rank : ℝ) ≤ l+(r:ℝ)^9 := by
    change (R.frequencies.card : ℝ) ≤ _
    rw [hJ]
    have hbd : (B.frequencies ∪ J).card ≤ B.rank + d :=
      (card_union_le _ _).trans (Nat.add_le_add_left hcard _)
    exact le_trans (Nat.cast_le.mpr hbd) (by rw [Nat.cast_add]; exact add_le_add hrank hd)
  refine ⟨(F.dilate s).carrier, ⟨F.dilate s,s*q,rfl,hsreg,hrank',mul_pos hspos hq,sw.trans (hqρ.trans hu),hlog',fun _ => rfl⟩,?_,?_⟩
  · intro x hx
    rw [BohrSet.mem_carrier] at hx ⊢
    intro γ hγ
    have hγ' : γ ∈ R.frequencies := hJ.symm ▸ mem_union_left J hγ
    have hvv : ‖γ x‖ ≤ ((s*q:ℝ≥0):ℝ) := hx γ hγ'
    rw [hwidth]
    exact hvv.trans (by exact_mod_cast sw.trans hqρ)
  · intro x hx
    rw [BohrSet.mem_carrier] at hx ⊢
    intro γ hγ
    have hvv : ‖γ x‖ ≤ ((s*q:ℝ≥0):ℝ) := hx γ hγ
    rw [hflat]
    exact hvv.trans (by exact_mod_cast sw.trans hsize)

end AV787
end
end
