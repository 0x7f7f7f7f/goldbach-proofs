import Conjectures.TriangleLogSaving.Ek04.TagMass

open Real Finset
noncomputable section
namespace EK04

/-- Exponents for the two separated prime bands. -/
structure Levels (j k : ℕ) : Prop where
  rlo : 400 ≤ j
  rhi : j ≤ 495
  low : 1376 ≤ k
  high : k ≤ 1456
  gap : j + k = 1871

lemma left_levels : Levels 415 1456 :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩
lemma right_levels : Levels 495 1376 :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

def beginSet (Y d j : ℕ) (D : Finset (ℕ × ℕ)) := addBand (tags d D) Y j (j+1)

def narrow (Y R m : ℕ) : Finset ℕ :=
  let x := (Y:ℝ)^2000 / (m:ℝ)
  (Ioc ⌊x/(R:ℝ)^6⌋₊ ⌊x/(R:ℝ)^5⌋₊).filter Nat.Prime

def roster (R Y d j : ℕ) (D : Finset (ℕ × ℕ)) :=
  appendPrimes (beginSet Y d j D) (narrow Y R)

variable {U R Y Z d P j k i p v r : ℕ} {σ : ℤ} {D : Finset (ℕ × ℕ)}

theorem middle_bounds (s : Scale Y Z d P) (hv : Tagged R Y d σ v)
    (hr : r ∈ band Y j (j+1)) :
    Y^(125+j) ≤ v*r ∧ v*r ≤ Y^(128+j) := by
  obtain ⟨h₁,h₂⟩ := hv.sizes s
  obtain ⟨_,h₃,h₄⟩ := mem_band.mp hr
  refine ⟨by rw [pow_add]; exact Nat.mul_le_mul h₁.le h₃.le,?_⟩
  refine (Nat.mul_le_mul h₂ h₄).trans_eq ?_
  rw [← pow_add, show 127+(j+1) = 128+j by omega]

theorem powDown {x y n m : ℕ} (h : y^n ≤ x) (hy : 2 ≤ y) (hle : m ≤ n) :
    y^m ≤ x := (Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hy) hle).trans h

theorem begin_bounds (s : Scale Y Z d P) (l : Levels j k)
    (h : Marked R Y σ D) (hi : i ∈ beginSet Y d j D) :
    Y^(125+j) ≤ i ∧ i ≤ Y^(128+j) ∧ Y^400 ≤ i ∧ i ≤ Y^623 := by
  obtain ⟨v,hv,r,hr,rfl⟩ := mem_addBand.mp hi
  obtain ⟨ha,hb⟩ := middle_bounds s (tagged_of_mem h hv) hr
  have := l.rlo
  have := l.rhi
  exact ⟨ha,hb,powDown ha s.hy (by omega : 400 ≤ 125+j),
    powUp hb s.hy (by omega : 128+j ≤ 623)⟩

lemma begin_mass (a : Params U R Y Z d P) (l : Levels j k) (h : Marked R Y σ D)
    (hm : (U:ℝ)^1901 ≤ ∑ v ∈ D, (v.1:ℝ)⁻¹) :
    (U:ℝ)^1901 * (1/(10000*(U:ℝ)^1000)) * smallC ≤ mass (beginSet Y d j D) := by
  have h' : ∀ v ∈ tags d D, 0 < v ∧ v ≤ Y^j := by
    intro v hv
    obtain ⟨hl, hu⟩ := (tagged_of_mem h hv).sizes a.sc
    exact ⟨(a.sc.ypow _).trans hl,powUp hu a.sc.hy ((by decide : 127 ≤ 400).trans l.rlo)⟩
  rw [beginSet, mass_addBand h']
  have hlo := l.rlo
  have hhi := l.rhi
  exact mul_le_mul (mass_tags a h hm)
    (a.sc.supply.band_lower a.sc.hy (by omega) (Nat.lt_succ_self j) (by omega))
    smallC_pos.le (by unfold mass; exact sum_nonneg (by intros; positivity))

lemma narrow_iff (a : Params U R Y Z d P) (hi : 0 < i) :
    p ∈ narrow Y R i ↔ p.Prime ∧ Y^2000 < i*p*R^6 ∧ i*p*R^5 ≤ Y^2000 := by
  have hr := a.rpos
  unfold narrow
  simp only [mem_filter,mem_Ioc,Nat.floor_lt (by positivity :
    0 ≤ (Y:ℝ)^2000 / i / (R:ℝ)^6),Nat.le_floor_iff (by positivity :
    0 ≤ (Y:ℝ)^2000 / i / (R:ℝ)^5)]
  rw [div_lt_iff₀ (by positivity),div_lt_iff₀ (by positivity),
      le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
      show (p:ℝ)*R^6*i = i*p*(R:ℝ)^6 by ring,
      show (p:ℝ)*R^5*i = i*p*(R:ℝ)^5 by ring,and_comm]
  norm_cast

lemma band_narrow (a : Params U R Y Z d P) (l : Levels j k) (h : Marked R Y σ D)
    (hi : i ∈ beginSet Y d j D) (hp : p ∈ narrow Y R i) :
    p ∈ band Y k (k+4) ∧ i < p := by
  obtain ⟨hlo,hhi,h₀,h₁⟩ := begin_bounds a.sc l h hi
  obtain ⟨hp',hl,hu⟩ := (narrow_iff a ((a.sc.ypow _).trans_le h₀)).mp hp
  have heq := l.gap
  have hpl : Y^k < p := by
    by_contra! hle
    have e := Nat.mul_le_mul (Nat.mul_le_mul hhi hle) (a.rbound (by decide : 6 ≤ 20))
    rw [← pow_add, ← pow_succ, show 128+j+k+1 = 2000 by omega] at e
    exact hl.not_ge e
  have hpu : p ≤ Y^(k+4) := by
    apply Nat.le_of_mul_le_mul_left _ (a.sc.ypow (125+j))
    rw [← pow_add,show 125+j+(k+4) = 2000 by omega]
    exact (Nat.mul_le_mul_right p hlo).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos a.rpos)).trans hu)
  exact ⟨mem_band.mpr ⟨hp',hpl,hpu⟩,
    (powUp h₁ a.sc.hy ((by decide : 623 ≤ 1376).trans l.low)).trans_lt hpl⟩

end EK04
