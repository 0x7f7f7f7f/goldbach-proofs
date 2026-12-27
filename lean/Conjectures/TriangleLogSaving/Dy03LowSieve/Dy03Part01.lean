import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Dy03Dual
/-! 实权余类检验和同一份有上界的分数解之间的对偶。不要求目标集和候选集不交。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

abbrev Weights := ℕ → ℕ → ℝ

def score (D : ℕ) (u : Weights) (m : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, u d (m % d)

def Slack (D : ℕ) (U W : Finset ℕ) (c : ℝ) : Prop :=
  ∀ u : Weights, c * (∑ m ∈ U, score D u m) ≤ ∑ m ∈ W, max (score D u m) 0

def fiber (S : Finset ℕ) (d a : ℕ) : Finset ℕ := S.filter fun m => m % d = a

def Matches (D : ℕ) (U W : Finset ℕ) (c : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ d ∈ Icc 1 D, ∀ a : ℕ, (∑ m ∈ fiber W d a, t m) = c * (fiber U d a).card

def Feasible (D : ℕ) (U W : Finset ℕ) (c : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, (∀ m ∈ W, 0 ≤ t m ∧ t m ≤ 1) ∧ Matches D U W c t

variable {D : ℕ} {U W : Finset ℕ} {c : ℝ} {t : ℕ → ℝ}

theorem Matches.sum_eq (h : Matches D U W c t) (u : Weights) :
    (∑ m ∈ W, t m * score D u m) = c * ∑ m ∈ U, score D u m := by
  simp only [score, mul_sum]
  rw [sum_comm, sum_comm (s := U)]
  refine sum_congr rfl fun d hd => ?_
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have cover (S : Finset ℕ) : ∀ m ∈ S, m % d ∈ range d :=
    fun m _ => mem_range.mpr (Nat.mod_lt m hd')
  rw [← sum_fiberwise_of_maps_to (cover W), ← sum_fiberwise_of_maps_to (cover U)]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ m ∈ fiber W d a, t m * u d a := by
      refine sum_congr rfl fun m hm => ?_
      rw [(mem_filter.mp hm).2]
    _ = c * (fiber U d a).card * u d a := by rw [← sum_mul, h d hd a]
    _ = ∑ _m ∈ fiber U d a, c * u d a := by
      rw [sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm]
    _ = _ := by
      refine sum_congr rfl fun m hm => ?_
      rw [(mem_filter.mp hm).2]

theorem mul_le_posPart {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    a * b ≤ max b 0 := by
  rcases le_total b 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos ha h).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h hb).trans (le_max_left _ _)

theorem Feasible.slack (h : Feasible D U W c) : Slack D U W c := by
  obtain ⟨t, ht, hm⟩ := h
  intro u
  rw [← hm.sum_eq u]
  exact sum_le_sum fun m hmem => mul_le_posPart (ht m hmem).1 (ht m hmem).2

/-- 保存每个检验的读数，连续线性泛函只须在各单格检验的对偶向量上求值。 -/
def row (D m : ℕ) : Weights → ℝ := ∑ d ∈ Icc 1 D, fun u : Weights => u d (m % d)

theorem row_apply (D m : ℕ) (u : Weights) : row D m u = score D u m := by
  rw [row, Finset.sum_apply (M := fun _ : Weights => ℝ), score]

def measureMap (D : ℕ) (W : Finset ℕ) : (ℕ → ℝ) →ₗ[ℝ] (Weights → ℝ) where
  toFun v := ∑ m ∈ W, v m • row D m
  map_add' := by intro x y; simp [add_smul, sum_add_distrib]
  map_smul' := by intro a x; simp [smul_sum, mul_smul]

theorem measureMap_continuous (D : ℕ) (W : Finset ℕ) : Continuous (measureMap D W) :=
  continuous_finsetSum W fun m _ => (continuous_apply m).smul continuous_const

theorem score_single (D d a m : ℕ) (hd : d ∈ Icc 1 D) :
    score D (fun e b => if e = d ∧ b = a then 1 else 0) m =
      if m % d = a then 1 else 0 := by
  simp [score, ite_and, hd]

theorem Slack.feasible (h : Slack D U W c) : Feasible D U W c := by
  let box := Set.Icc (0 : ℕ → ℝ) 1
  let goal : Weights → ℝ := c • ∑ m ∈ U, row D m
  have hg : goal ∈ measureMap D W '' box := by
    by_contra hn
    have hc : Convex ℝ box := convex_Icc _ _
    have hk : IsCompact box := isCompact_Icc
    obtain ⟨l, b, hl, hb⟩ := geometric_hahn_banach_closed_point
      (hc.linear_image (measureMap D W)) (hk.image (measureMap_continuous D W)).isClosed hn
    let u : Weights := fun d a => l (fun v : Weights => v d a)
    have lr (m : ℕ) : l (row D m) = score D u m := by rw [row, map_sum]; rfl
    let v := fun m => if 0 ≤ score D u m then (1:ℝ) else 0
    have hv : v ∈ box := by
      constructor <;> intro m <;> simp only [v, Pi.zero_apply, Pi.one_apply] <;>
        split <;> simp
    have ht := hl _ ⟨v,hv,rfl⟩
    have hz : l (measureMap D W v) = ∑ m ∈ W, max (score D u m) 0 := by
      change l (∑ m ∈ W, v m • row D m) = _
      rw [map_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [map_smul, lr, smul_eq_mul]
      dsimp only [v]
      split
      · next h0 => rw [one_mul, max_eq_left h0]
      · next h0 => rw [zero_mul, max_eq_right (le_of_not_ge h0)]
    rw [hz] at ht
    simp only [goal, map_smul, map_sum, lr, smul_eq_mul] at hb
    exact (not_lt_of_ge (h u)) (ht.trans hb)
  obtain ⟨v,hv,hg⟩ := hg
  refine ⟨v,fun m _ => ⟨hv.1 m, hv.2 m⟩,?_⟩
  intro d hd a
  have e := congrFun hg (fun e b => if e = d ∧ b = a then 1 else 0)
  simp only [measureMap, LinearMap.coe_mk, AddHom.coe_mk, goal,
    Finset.sum_apply (M := fun _ : Weights => ℝ), Pi.smul_apply,
    smul_eq_mul, row_apply, score_single D d a _ hd, mul_ite, mul_one, mul_zero] at e
  simpa only [fiber, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using e

theorem slack_iff : Slack D U W c ↔ Feasible D U W c := ⟨Slack.feasible, Feasible.slack⟩

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Support
/-! 所有禁用余类在非负解中自动取得零权。允许把候选位置扩大后再一次删去这些零权。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
open scoped Classical
noncomputable section

def Allowed (D : ℕ) (U : Finset ℕ) (m : ℕ) : Prop :=
  ∀ d ∈ Icc 1 D, ∃ n ∈ U, n % d = m % d

variable {D : ℕ} {U W B : Finset ℕ} {c : ℝ} {t : ℕ → ℝ}

theorem Matches.support (h : Matches D U B c t) (hn : ∀ m ∈ B, 0 ≤ t m)
    {m : ℕ} (hm : m ∈ B) (hp : t m ≠ 0) : Allowed D U m := by
  intro d hd
  by_contra hmiss
  have he : fiber U d (m % d) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hh
    exact hmiss ⟨n, mem_filter.mp hh⟩
  have h0 := h d hd (m % d)
  rw [he, card_empty, Nat.cast_zero, mul_zero] at h0
  have nonneg : ∀ n ∈ fiber B d (m % d), 0 ≤ t n :=
    fun n hn' => hn n (mem_filter.mp hn').1
  exact hp ((sum_eq_zero_iff_of_nonneg nonneg).mp h0 m (mem_filter.mpr ⟨hm,rfl⟩))

theorem Slack.enlarge (h : Slack D U W c) (hw : W ⊆ B) : Slack D U B c := by
  intro u
  exact (h u).trans (sum_le_sum_of_subset_of_nonneg hw fun _ _ _ => le_max_right _ _)

theorem Slack.prune (h : Slack D U B c)
    (hw : W ⊆ B) (hp : ∀ m ∈ B, Allowed D U m → m ∈ W) : Slack D U W c := by
  obtain ⟨t,ht,hm⟩ := h.feasible
  apply Feasible.slack
  refine ⟨t,fun m hmem => ht m (hw hmem),?_⟩
  intro d hd a
  rw [← hm d hd a]
  apply sum_subset (filter_subset_filter _ hw)
  intro m hmb hmw
  obtain ⟨hb,he⟩ := mem_filter.mp hmb
  by_contra hn
  exact hmw (mem_filter.mpr ⟨hp m hb (hm.support (fun n hn' => (ht n hn').1) hb hn), he⟩)

theorem slack_prune_iff (hw : W ⊆ B) (hp : ∀ m ∈ B, Allowed D U m → m ∈ W) :
    Slack D U W c ↔ Slack D U B c :=
  ⟨fun h => h.enlarge hw, fun h => h.prune hw hp⟩

theorem Slack.lower_level (h : Slack D U W c) {D' : ℕ} (hd : D' ≤ D) : Slack D' U W c := by
  obtain ⟨t,ht,hm⟩ := h.feasible
  apply Feasible.slack
  exact ⟨t,ht,fun d h => hm d (mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hd⟩)⟩

theorem Slack.lower_factor (h : Slack D U W c) {c' : ℝ} (hn : 0 ≤ c') (hc : c' ≤ c) :
    Slack D U W c' := by
  intro u
  rcases le_total 0 (∑ m ∈ U, score D u m) with hpos | hneg
  · exact (mul_le_mul_of_nonneg_right hc hpos).trans (h u)
  · exact (mul_nonpos_of_nonneg_of_nonpos hn hneg).trans (sum_nonneg fun _ _ => le_max_right _ _)

theorem Slack.cell_bound (h : Slack D U W c) (d : ℕ) (hd : d ∈ Icc 1 D) (a : ℕ) :
    c * (fiber U d a).card ≤ (fiber W d a).card := by
  obtain ⟨t, ht, hm⟩ := h.feasible
  rw [← hm d hd a]
  simpa using sum_le_sum (s := fiber W d a) (g := fun _ => (1:ℝ))
    (fun m hmem => (ht m (mem_filter.mp hmem).1).2)

theorem Slack.bounded_match (h : Slack D U W c) (hc : 1 ≤ c) :
    ∃ t : ℕ → ℝ, (∀ m ∈ W, 0 ≤ t m ∧ t m ≤ c⁻¹) ∧ Matches D U W 1 t := by
  obtain ⟨v,hv,hm⟩ := h.feasible
  have hp : 0 < c := zero_lt_one.trans_le hc
  refine ⟨fun m => c⁻¹ * v m,fun m hmem => ⟨mul_nonneg (inv_nonneg.mpr hp.le) (hv m hmem).1,
    mul_le_of_le_one_right (inv_nonneg.mpr hp.le) (hv m hmem).2⟩,?_⟩
  intro d hd a
  rw [← mul_sum,hm d hd a,← mul_assoc,inv_mul_cancel₀ hp.ne']

theorem slack_of_bounded_match (hc : 1 ≤ c) (ht : ∀ m ∈ W, 0 ≤ t m ∧ t m ≤ c⁻¹)
    (hm : Matches D U W 1 t) : Slack D U W c := by
  have hp : 0 < c := zero_lt_one.trans_le hc
  apply Feasible.slack
  refine ⟨fun m => c * t m,fun m hmem => ⟨mul_nonneg hp.le (ht m hmem).1,?_⟩,?_⟩
  · exact (mul_le_mul_of_nonneg_left (ht m hmem).2 hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
  · intro d hd a
    rw [← mul_sum,hm d hd a,one_mul]

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Reduction
/-! 冻结量词保持不变。对每个充分大的二幂，可把候选域直接取成中间区间内的全部非素数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Filter Real
open scoped Classical
noncomputable section

def window (X : ℕ) := Icc (3*X/8) (5*X/8)

/-- 筛限与筛尾精度可以分别指定。冻结命题固定使用下方的原题参数。 -/
class SieveScale (X : ℕ) where
  limit : ℕ
  height : ℕ

abbrev originalScale (X : ℕ) : SieveScale X where
  limit := ⌊Real.exp (Real.sqrt (Real.log X))⌋₊
  height := ⌊Real.exp (Real.sqrt (Real.log X) * Real.log (Real.log X) / 400)⌋₊

namespace FrozenSieve
scoped instance standard (X : ℕ) : SieveScale X := originalScale X
end FrozenSieve

abbrev cutoff (X : ℕ) [s : SieveScale X] := s.limit
abbrev sieveHeight (X : ℕ) [s : SieveScale X] := s.height
def level (X : ℕ) (θ : ℝ) := ⌊(X:ℝ)^θ⌋₊

def clean (X : ℕ) [SieveScale X] :=
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  (window X).filter fun m => cutoff X < m.minFac ∧ cutoff X < (X-m).minFac

def source (X : ℕ) [SieveScale X] :=
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  (clean X).filter fun m => Nat.Prime (X-m)

def eligible (X : ℕ) [SieveScale X] (D : ℕ) :=
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  (clean X).filter fun m => Allowed D (source X) m

def pool (X : ℕ) [SieveScale X] (D : ℕ) :=
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  (eligible X D).filter fun m => ¬Nat.Prime m

def supply (X : ℕ) := (window X).filter fun m => ¬Nat.Prime m

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve in
def Target : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ, 12 ≤ K ∧
    ∀ k : ℕ, K ≤ k → Slack (level (2^k) θ) (source (2^k))
      (pool (2^k) (level (2^k) θ)) (1+η)

theorem mem_source {X : ℕ} [SieveScale X] {m : ℕ} : m ∈ source X ↔ m ∈ window X ∧
    cutoff X < m.minFac ∧ cutoff X < (X-m).minFac ∧ Nat.Prime (X-m) := by
  simp only [source,clean,mem_filter,and_assoc]

theorem pool_subset (X : ℕ) [SieveScale X] (D : ℕ) : pool X D ⊆ supply X := by
  intro m hm
  simp only [pool,eligible,clean,mem_filter] at hm
  exact mem_filter.mpr ⟨hm.1.1.1,hm.2⟩

theorem rough_of_allowed {X : ℕ} [SieveScale X] {D m : ℕ} (hX : 12 ≤ X) (hD : cutoff X ≤ D)
    (hm : m ∈ window X) (ha : Allowed D (source X) m) :
    cutoff X < m.minFac ∧ cutoff X < (X-m).minFac := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  have hm2 : 2 ≤ m := by omega
  have hr2 : 2 ≤ X-m := by omega
  constructor
  · by_contra! hu
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    obtain ⟨n,hn,he⟩ := ha m.minFac (mem_Icc.mpr ⟨hp.pos,hu.trans hD⟩)
    have hd : m.minFac ∣ n := Nat.dvd_of_mod_eq_zero
      (he.trans (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)))
    have hs := mem_source.mp hn
    exact (not_lt_of_ge ((Nat.minFac_le_of_dvd hp.two_le hd).trans hu)) hs.2.1
  · by_contra! hu
    have hp := Nat.minFac_prime (show X-m ≠ 1 by omega)
    obtain ⟨n,hn,he⟩ := ha (X-m).minFac (mem_Icc.mpr ⟨hp.pos,hu.trans hD⟩)
    have hs := mem_source.mp hn
    have hn' := mem_Icc.mp hs.1
    have hmn : n ≡ m [MOD (X-m).minFac] := he
    have hmx : m ≡ X [MOD (X-m).minFac] :=
      (Nat.modEq_iff_dvd' (by omega : m ≤ X)).mpr (Nat.minFac_dvd _)
    have hd : (X-m).minFac ∣ X-n :=
      (Nat.modEq_iff_dvd' (by omega : n ≤ X)).mp (hmn.trans hmx)
    exact (not_lt_of_ge ((Nat.minFac_le_of_dvd hp.two_le hd).trans hu)) hs.2.2.1

theorem pool_iff_supply {X : ℕ} [SieveScale X] {D : ℕ} (hX : 12 ≤ X) (hD : cutoff X ≤ D) (c : ℝ) :
    Slack D (source X) (pool X D) c ↔ Slack D (source X) (supply X) c := by
  refine slack_prune_iff (pool_subset X D) ?_
  intro m hm ha
  obtain ⟨hw,hp⟩ := mem_filter.mp hm
  simp only [pool,eligible,clean,mem_filter]
  exact ⟨⟨⟨hw,rough_of_allowed hX hD hw ha⟩,ha⟩,hp⟩

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem eventually_level {θ : ℝ} (ht : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, cutoff X ≤ level X θ := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (θ^2)⁻¹),
    eventually_ge_atTop (1:ℕ)] with X h hx
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hl := Real.log_nonneg hx'
  have hb : 1 ≤ θ^2 * Real.log (X:ℝ) := (inv_le_iff_one_le_mul₀' (by positivity : 0 < θ^2)).mp h
  apply Nat.floor_mono
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx'), Real.exp_le_exp]
  apply (Real.sqrt_le_iff.mpr ⟨mul_nonneg hl ht.le,?_⟩)
  nlinarith only [mul_le_mul_of_nonneg_left hb hl]

def BoundedSolution (X D : ℕ) (ρ : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, (∀ m ∈ supply X, 0 ≤ t m ∧ t m ≤ ρ) ∧ Matches D (source X) (supply X) 1 t

theorem target_iff :
    Target ↔ ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ k : ℕ in atTop, BoundedSolution (2^k) (level (2^k) θ) ρ := by
  have grow : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  constructor
  · rintro ⟨θ,ht,ht',η,he,K,_,h⟩
    have hi : 1 < 1 + η := lt_add_of_pos_right _ he
    refine ⟨θ,ht,ht',(1+η)⁻¹,inv_pos.mpr (zero_lt_one.trans hi),inv_lt_one_of_one_lt₀ hi,?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    exact ((h k hk).enlarge (pool_subset _ _)).bounded_match hi.le
  · rintro ⟨θ,ht,ht',ρ,hp,hr,h⟩
    have hi : 1 < ρ⁻¹ := one_lt_inv₀ hp |>.mpr hr
    refine ⟨θ,ht,ht',ρ⁻¹-1,sub_pos.mpr hi,?_⟩
    obtain ⟨K,hK⟩ := eventually_atTop.mp
      (h.and ((grow.eventually (eventually_level ht)).and (grow.eventually (eventually_ge_atTop 12))))
    refine ⟨max K 12,le_max_right _ _,?_⟩
    intro k hk
    obtain ⟨⟨t,htm,hm⟩,hd,hx⟩ := hK k ((le_max_left _ _).trans hk)
    rw [add_sub_cancel, pool_iff_supply hx hd]
    apply slack_of_bounded_match hi.le _ hm
    simpa only [inv_inv] using htm

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Inversion
/-! 由每个约数上的平均量重建原读数。反演只涉及不超过给定上限的模数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset ArithmeticFunction
noncomputable section

def layer (F : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (moebius (n/d) : ℝ) * F d

def combine (D : ℕ) (F : ℕ → ℝ) : ℝ := ∑ n ∈ Icc 1 D, layer F n

theorem invert_iff {F G : ℕ → ℝ} :
    (∀ n > 0, ∑ d ∈ n.divisors, G d = F n) ↔ ∀ n > 0, layer F n = G n := by
  rw [sum_eq_iff_sum_mul_moebius_eq]
  simp only [layer, Nat.sum_divisorsAntidiagonal' (fun a b => (moebius a:ℝ) * F b)]

theorem restore (F : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, layer F d = F n :=
  invert_iff.mpr (fun _ _ => rfl) n hn

theorem layer_gcd (F : ℕ → ℝ) {e : ℕ} (he : 0 < e) (n : ℕ) (hn : 0 < n) :
    layer (fun d => F (Nat.gcd e d)) n = if n ∣ e then layer F n else 0 := by
  suffices h : ∀ k > 0, ∑ d ∈ k.divisors, (if d ∣ e then layer F d else 0) =
      F (Nat.gcd e k) from invert_iff.mp h n hn
  intro k hk
  have hg := Nat.gcd_pos_of_pos_left k he
  have hf : k.divisors.filter (fun d => d ∣ e) = (Nat.gcd e k).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hk.ne',hg.ne',ne_eq,
      not_false_eq_true,true_and,and_comm]
  rw [← sum_filter,hf,restore F hg]

theorem combine_gcd {e D : ℕ} (he : e ∈ Icc 1 D) (F : ℕ → ℝ) :
    combine D (fun d => F (Nat.gcd e d)) = F e := by
  obtain ⟨hp,hd⟩ := mem_Icc.mp he
  have hf : (Icc 1 D).filter (fun n => n ∣ e) = e.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,Nat.ne_of_gt hp⟩,fun h =>
      ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hd⟩,h.1⟩⟩
  calc
    _ = ∑ n ∈ Icc 1 D, if n ∣ e then layer F n else 0 :=
      sum_congr rfl fun n hn => layer_gcd F hp n (mem_Icc.mp hn).1
    _ = F e := by rw [← sum_filter,hf,restore F hp]

theorem combine_sub (D : ℕ) (F G : ℕ → ℝ) :
    combine D (fun j => F j - G j) = combine D F - combine D G := by
  simp only [combine,layer,mul_sub,sum_sub_distrib]

theorem combine_smul (D : ℕ) (a : ℝ) (F : ℕ → ℝ) :
    combine D (fun j => a * F j) = a * combine D F := by
  simp only [combine,layer,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem combine_sum {ι : Type} (D : ℕ) (S : Finset ι) (F : ι → ℕ → ℝ) :
    combine D (fun j => ∑ i ∈ S, F i j) = ∑ i ∈ S, combine D (F i) := by
  simp only [combine,layer,mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem combine_abs {D : ℕ} {F : ℕ → ℝ} {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ d ∈ Icc 1 D, |F d| ≤ E) :
    |combine D F| ≤ (D:ℝ)^2 * E := by
  have hcard : #(Icc 1 D) = D := by simp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Icc 1 D, (D:ℝ) * E := by
      apply sum_le_sum
      intro n hn
      have hi : n.divisors ⊆ Icc 1 D := by
        intro d hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.mem_divisors.mp hd).1).trans (mem_Icc.mp hn).2⟩
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ n.divisors, E := by
          apply sum_le_sum
          intro d hd
          rw [abs_mul]
          have hu : |(moebius (n/d):ℝ)| ≤ 1 := by
            rw [← Int.cast_abs]
            exact_mod_cast (abs_moebius_le_one (n := n/d))
          exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (h d (hi hd))
        _ ≤ (D:ℝ) * E := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hi).trans_eq hcard)) hE
    _ = _ := by rw [sum_const,hcard,nsmul_eq_mul,sq,mul_assoc]

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Cells
/-! 用实际样本上的余类和定义误差。只要求在有代表元的格子上比较，空余类不作除法。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

abbrev Mass := ℕ → ℝ

theorem sum_div {ι : Type} (s : Finset ι) (f : ι → ℝ) (b : ℝ) :
    (∑ i ∈ s, f i) / b = ∑ i ∈ s, f i / b := by
  simp only [div_eq_mul_inv, sum_mul]

def cell (S : Finset ℕ) (d m : ℕ) := fiber S d (m % d)

def reading (S : Finset ℕ) (r A : Mass) (d m : ℕ) : ℝ :=
  (∑ x ∈ cell S d m, r x) / A d

def Small (D : ℕ) (S : Finset ℕ) (A r : Mass) (δ : ℝ) : Prop :=
  ∀ d ∈ Icc 1 D, ∀ m ∈ S, |reading S r A d m| ≤ δ

def gap (S : Finset ℕ) (A v : Mass) (e m d n : ℕ) : ℝ :=
  (∑ y ∈ cell S e m, if y % d = n % d then v y else 0) / A e -
    if n % (Nat.gcd e d) = m % (Nat.gcd e d) then A d / A (Nat.gcd e d) else 0

def Mixing (D : ℕ) (S : Finset ℕ) (A v : Mass) (ε : ℝ) : Prop :=
  ∀ e ∈ Icc 1 D, ∀ m ∈ S, ∀ d ∈ Icc 1 D, ∀ n ∈ S, |gap S A v e m d n| ≤ ε

variable {D d e m : ℕ} {S : Finset ℕ} {A r v : Mass} {δ ε : ℝ}

theorem mem_cell {n : ℕ} : n ∈ cell S d m ↔ n ∈ S ∧ n % d = m % d := mem_filter

theorem gap_congr {a b : ℕ} (h : a % d = b % d) :
    gap S A v e m d a = gap S A v e m d b := by
  have hg : a % (Nat.gcd e d) = b % (Nat.gcd e d) :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_right e d) h
  simp only [gap,h,hg]

theorem Small.pair (h : Small D S A r δ) (hd : d ∈ Icc 1 D)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (g : ℕ → ℝ)
    (he : ∀ n ∈ S, |g n| ≤ ε)
    (hp : ∀ a b : ℕ, a % d = b % d → g a = g b) :
    |∑ n ∈ S, r n / A d * g n| ≤ (D:ℝ) * (δ * ε) := by
  have hcover : ∀ n ∈ S, n % d ∈ range d :=
    fun n _ => mem_range.mpr (Nat.mod_lt n (mem_Icc.mp hd).1)
  rw [← sum_fiberwise_of_maps_to hcover]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ range d, δ * ε := by
      apply sum_le_sum
      intro a _
      rcases (fiber S d a).eq_empty_or_nonempty with hz | ⟨x,hx⟩
      · change |∑ n ∈ fiber S d a, r n / A d * g n| ≤ _
        rw [hz,sum_empty,abs_zero]
        exact mul_nonneg hδ hε
      obtain ⟨hx,ha⟩ := mem_filter.mp hx
      have eq : (∑ n ∈ fiber S d a, r n / A d * g n) = reading S r A d x * g x := by
        rw [reading, cell, ha, sum_div, sum_mul]
        refine sum_congr rfl fun n hn => ?_
        rw [hp n x ((mem_filter.mp hn).2.trans ha.symm)]
      rw [show ({n ∈ S | n % d = a} : Finset ℕ) = fiber S d a from rfl,eq,abs_mul]
      exact mul_le_mul (h d hd x hx) (he x hx) (abs_nonneg _) hδ
    _ ≤ _ := by
      rw [sum_const, card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hd).2) (mul_nonneg hδ hε)

/-- 逐格展开一次修正。把不相容的格子记为零后，只留下最大公因数上的读数。 -/
theorem reading_step (hd : A d ≠ 0) :
    reading S (fun y => v y * reading S r A d y) A e m -
      reading S r A (Nat.gcd e d) m =
      ∑ n ∈ S, r n / A d * gap S A v e m d n := by
  have h₁ :
      reading S (fun y => v y * reading S r A d y) A e m =
        ∑ n ∈ S, r n / A d * ((∑ y ∈ cell S e m, if y % d = n % d then v y else 0) / A e) := by
    simp only [reading, cell, fiber, sum_filter, sum_div, mul_sum]
    rw [sum_comm (s := S) (t := S) (f := fun n y =>
      r n / A d * ((if y % e = m % e then if y % d = n % d then v y else 0 else 0) / A e))]
    apply sum_congr rfl
    intro y _
    split
    · rw [sum_div]
      apply sum_congr rfl
      intro n _
      simp only [eq_comm (a := n % d) (b := y % d)]
      split <;> ring
    · simp
  have h₂ :
      reading S r A (Nat.gcd e d) m =
        ∑ n ∈ S, r n / A d *
          (if n % (Nat.gcd e d) = m % (Nat.gcd e d) then A d / A (Nat.gcd e d) else 0) := by
    rw [reading, cell, fiber, sum_filter,sum_div]
    apply sum_congr rfl
    intro n _
    split
    · rw [← mul_div_assoc, div_mul_cancel₀ _ hd]
    · simp
  rw [h₁,h₂,← sum_sub_distrib]
  simp only [gap,mul_sub]

theorem Mixing.step (h : Mixing D S A v ε) (ha : ∀ d ∈ Icc 1 D, A d ≠ 0)
    (hs : Small D S A r δ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (he : e ∈ Icc 1 D) (hm : m ∈ S) (hd : d ∈ Icc 1 D) :
    |reading S (fun y => v y * reading S r A d y) A e m -
      reading S r A (Nat.gcd e d) m| ≤ (D:ℝ) * (δ * ε) := by
  rw [reading_step (ha d hd)]
  exact hs.pair hd hδ hε _ (h e he m hm d hd) (fun _ _ h => gap_congr h)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Iteration
/-! 用同一个逐点修正同时减小各模数误差。收缩率独立于读数的符号和表示方式。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def adjust (D : ℕ) (S : Finset ℕ) (A r : Mass) (m : ℕ) :=
  combine D (fun d => reading S r A d m)

def remainder (D : ℕ) (S : Finset ℕ) (A v r : Mass) (m : ℕ) :=
  r m - v m * adjust D S A r m

variable {D e m : ℕ} {S : Finset ℕ} {A r v : Mass} {δ ε : ℝ}

theorem Small.adjust_bound (h : Small D S A r δ) (hδ : 0 ≤ δ) (hm : m ∈ S) :
    |adjust D S A r m| ≤ (D:ℝ)^2 * δ := combine_abs hδ fun d hd => h d hd m hm

theorem reading_adjust :
    reading S (fun y => v y * adjust D S A r y) A e m =
      combine D (fun d => reading S (fun y => v y * reading S r A d y) A e m) := by
  change (∑ y ∈ cell S e m, v y * adjust D S A r y) / A e =
    combine D (fun d => (∑ y ∈ cell S e m, v y * reading S r A d y) / A e)
  simp only [div_eq_mul_inv,mul_comm _ (A e)⁻¹,combine_smul]
  rw [combine_sum D (cell S e m) (fun y d => v y * reading S r A d y)]
  simp only [combine_smul,adjust]

theorem reading_remainder (he : e ∈ Icc 1 D) :
    reading S (remainder D S A v r) A e m =
      combine D (fun d => reading S r A (Nat.gcd e d) m -
        reading S (fun y => v y * reading S r A d y) A e m) := by
  rw [combine_sub, combine_gcd he (fun k => reading S r A k m), ← reading_adjust]
  simp only [reading, remainder, sum_sub_distrib, sub_div]

theorem Mixing.shrink (h : Mixing D S A v ε) (ha : ∀ d ∈ Icc 1 D, A d ≠ 0)
    (hs : Small D S A r δ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    Small D S A (remainder D S A v r) ((D:ℝ)^3 * ε * δ) := by
  intro e he m hm
  rw [reading_remainder he]
  have hn : 0 ≤ (D:ℝ) * (δ * ε) := by positivity
  calc
    _ ≤ (D:ℝ)^2 * ((D:ℝ) * (δ * ε)) := by
      apply combine_abs hn
      intro d hd
      rw [abs_sub_comm]
      exact h.step ha hs hδ hε he hm hd
    _ = _ := by ring

def cost (D : ℕ) (A : Mass) (u : Weights) : ℝ :=
  ∑ d ∈ Icc 1 D, ∑ a ∈ range d, |A d| * |u d a|

theorem cost_nonneg (D : ℕ) (A : Mass) (u : Weights) : 0 ≤ cost D A u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem Small.test_bound (h : Small D S A r δ) (hδ : 0 ≤ δ)
    (ha : ∀ d ∈ Icc 1 D, A d ≠ 0) (u : Weights) :
    |∑ m ∈ S, r m * score D u m| ≤ cost D A u * δ := by
  simp only [cost,score,mul_sum,sum_mul]
  rw [sum_comm (s := S)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hh : ∀ m ∈ S, m % d ∈ range d :=
    fun m _ => mem_range.mpr (Nat.mod_lt m (mem_Icc.mp hd).1)
  rw [← sum_fiberwise_of_maps_to hh]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  change |∑ m ∈ fiber S d a, r m * u d (m % d)| ≤ _
  rcases (fiber S d a).eq_empty_or_nonempty with hz | ⟨x,hx⟩
  · rw [hz,sum_empty,abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hδ
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have ht : (∑ m ∈ fiber S d a, r m * u d (m % d)) =
      (reading S r A d x * A d) * u d a := by
    rw [reading,cell,he,div_mul_cancel₀ _ (ha d hd),sum_mul]
    exact sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]
  rw [ht,abs_mul,abs_mul,mul_assoc,mul_comm |reading S r A d x|]
  exact mul_le_mul_of_nonneg_left (h d hd x hx) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem Small.step_cost (hs : Small D S A r δ) (hδ : 0 ≤ δ)
    (hv : ∀ m ∈ S, 0 ≤ v m) (f : ℕ → ℝ) :
    |∑ m ∈ S, r m * f m| ≤
      (D:ℝ)^2 * (∑ m ∈ S, v m * |f m|) * δ +
      |∑ m ∈ S, remainder D S A v r m * f m| := by
  have eq : (∑ m ∈ S, r m * f m) =
      (∑ m ∈ S, v m * adjust D S A r m * f m) +
      (∑ m ∈ S, remainder D S A v r m * f m) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m _ => by unfold remainder; ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hv m hm)]
  calc
    _ ≤ v m * ((D:ℝ)^2 * δ) * |f m| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs.adjust_bound hδ hm) (hv m hm)) (abs_nonneg _)
    _ = _ := by ring

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Transfer
/-! 有限步保留每次修正的符号。只对其后的几何余项作统一估计。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Filter
open scoped Topology
noncomputable section

variable {D : ℕ} {S U W : Finset ℕ} {A r v : Mass} {δ ε : ℝ}

structure Stable (D : ℕ) (S : Finset ℕ) (A v : Mass) : Prop where
  nonneg : ∀ m ∈ S, 0 ≤ v m
  nz : ∀ d ∈ Icc 1 D, A d ≠ 0
  halve : ∀ (r : Mass) (δ : ℝ), 0 ≤ δ → Small D S A r δ →
    Small D S A (remainder D S A v r) (δ/2)

theorem Mixing.stable (h : Mixing D S A v ε) (ha : ∀ d ∈ Icc 1 D, A d ≠ 0)
    (hv : ∀ m ∈ S, 0 ≤ v m) (he : 0 ≤ ε) (hc : (D:ℝ)^3 * ε ≤ 1/2) :
    Stable D S A v := by
  refine ⟨hv,ha,?_⟩
  intro r δ hδ hs d hd m hm
  exact (h.shrink ha hs hδ he d hd m hm).trans
    (by linarith only [mul_le_mul_of_nonneg_right hc hδ])

theorem Stable.bound_aux (h : Stable D S A v)
    (u : Weights) (n : ℕ) (hδ : 0 ≤ δ) (hs : Small D S A r δ) :
    |∑ m ∈ S, r m * score D u m| ≤
      (2 * (D:ℝ)^2 * (∑ m ∈ S, v m * |score D u m|) + cost D A u * (1/2:ℝ)^n) * δ := by
  induction n generalizing r δ with
  | zero =>
    have hp : 0 ≤ ∑ m ∈ S, v m * |score D u m| :=
      sum_nonneg fun m hm => mul_nonneg (h.nonneg m hm) (abs_nonneg _)
    rw [pow_zero,mul_one]
    exact (hs.test_bound hδ h.nz u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hδ)
  | succ n ih =>
    have h' := ih (div_nonneg hδ (by norm_num)) (h.halve r _ hδ hs)
    exact (hs.step_cost hδ h.nonneg (score D u)).trans (by
      rw [pow_succ (1/2:ℝ) n]
      linarith only [h'])

theorem Stable.bound (h : Stable D S A v) (hδ : 0 ≤ δ)
    (hs : Small D S A r δ) (u : Weights) :
    |∑ m ∈ S, r m * score D u m| ≤ 2 * (D:ℝ)^2 * δ * ∑ m ∈ S, v m * |score D u m| := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hlim := (((ht.const_mul (cost D A u)).const_add
    (2 * (D:ℝ)^2 * ∑ m ∈ S, v m * |score D u m|)).mul_const δ)
  have hb := ge_of_tendsto' hlim (fun n => h.bound_aux u n hδ hs)
  simpa only [mul_zero,add_zero,mul_right_comm _ δ] using hb

def targetMass (U : Finset ℕ) (c : ℝ) (m : ℕ) : ℝ := if m ∈ U then c else 0

theorem targetMass_test (hu : U ⊆ S) (c : ℝ) (f : ℕ → ℝ) :
    (∑ m ∈ S, targetMass U c m * f m) = c * ∑ m ∈ U, f m := by
  have h : S.filter (· ∈ U) = U := by
    ext m
    exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨hu a,a⟩⟩
  simp only [targetMass,ite_mul,zero_mul,← sum_filter,h,mul_sum]

theorem Stable.transfer (h : Stable D S A v) {p : Mass} {c : ℝ}
    (hu : U ⊆ S) (hδ : 0 ≤ δ) (hs : Small D S A (fun m => targetMass U c m - p m) δ)
    (hp : ∀ m ∈ S, 2 * (D:ℝ)^2 * δ * v m ≤ p m ∧
        p m + 2 * (D:ℝ)^2 * δ * v m ≤ if m ∈ W then 1 else 0) :
    Slack D U W c := by
  intro u
  have hb := (le_abs_self _).trans (h.bound hδ hs u)
  simp only [sub_mul, sum_sub_distrib, targetMass_test hu, mul_sum] at hb
  have hh : c * (∑ m ∈ U, score D u m) ≤
      (∑ m ∈ S, p m * score D u m) +
      (∑ m ∈ S, 2 * (D:ℝ)^2 * δ * (v m * |score D u m|)) := by
    rw [mul_sum]
    exact sub_le_iff_le_add'.mp hb
  refine hh.trans ?_
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ m ∈ S, if m ∈ W then max (score D u m) 0 else 0 := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨lo,hi⟩ := hp m hm
      rcases le_total 0 (score D u m) with h0 | h0
      · rw [abs_of_nonneg h0,max_eq_left h0]
        have eq := mul_le_mul_of_nonneg_right hi h0
        rw [add_mul,ite_mul,one_mul,zero_mul,mul_assoc (2 * (D:ℝ)^2 * δ)] at eq
        exact eq
      · rw [abs_of_nonpos h0,max_eq_right h0,ite_self]
        linarith only [mul_le_mul_of_nonpos_right lo h0]
    _ ≤ _ := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hm => (mem_filter.mp hm).2)
        fun _ _ _ => le_max_right _ _

theorem Stable.direct (h : Stable D S A v) {c : ℝ}
    (hu : U ⊆ S) (hδ : 0 ≤ δ) (hs : Small D S A (fun m => targetMass U c m - v m) δ)
    (hc : 2 * (D:ℝ)^2 * δ ≤ 1) (hv : ∀ m ∈ S, 2 * v m ≤ if m ∈ W then 1 else 0) :
    Slack D U W c := by
  apply h.transfer hu hδ hs
  intro m hm
  have hi := mul_le_of_le_one_left (h.nonneg m hm) hc
  exact ⟨hi,by linarith only [hi,hv m hm]⟩

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Criterion
/-! 把解析所需的输入限制为单余类和两余类交集上的计数误差。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def joint (B : Finset ℕ) (e m d n : ℕ) := (cell B e m).filter fun y => y % d = n % d

theorem mem_joint {B : Finset ℕ} {e m d n y : ℕ} :
    y ∈ joint B e m d n ↔ (y ∈ B ∧ y % e = m % e) ∧ y % d = n % d := by
  simp only [joint,mem_filter,mem_cell]

theorem joint_empty {B : Finset ℕ} {e m d n : ℕ}
    (h : n % Nat.gcd e d ≠ m % Nat.gcd e d) : joint B e m d n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨⟨_,hu⟩,hv⟩ := mem_joint.mp hx
  exact h ((Nat.ModEq.symm (Nat.ModEq.of_dvd (Nat.gcd_dvd_right e d) hv)).trans
    (Nat.ModEq.of_dvd (Nat.gcd_dvd_left e d) hu))

theorem joint_lcm {B : Finset ℕ} {e m d n a : ℕ}
    (he : a ≡ m [MOD e]) (hd : a ≡ n [MOD d]) :
    joint B e m d n = cell B (Nat.lcm e d) a := by
  ext y
  rw [mem_joint,mem_cell]
  exact ⟨fun h => ⟨h.1.1, Nat.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨Nat.ModEq.trans h.1.2 he.symm, Nat.ModEq.trans h.2 hd.symm⟩⟩,
    fun h => ⟨⟨h.1,(Nat.ModEq.of_dvd (Nat.dvd_lcm_left e d) h.2).trans he⟩,
      (Nat.ModEq.of_dvd (Nat.dvd_lcm_right e d) h.2).trans hd⟩⟩

structure Fits (D : ℕ) (U B : Finset ℕ) (A : Mass) (c w ε : ℝ) : Prop where
  pos : ∀ d ∈ Icc 1 D, 0 < A d
  left : ∀ d ∈ Icc 1 D, ∀ m ∈ U ∪ B,
    |c * (cell U d m).card - A d| ≤ ε * A d
  right : ∀ d ∈ Icc 1 D, ∀ m ∈ U ∪ B,
    |w * (cell B d m).card - A d| ≤ ε * A d
  pairs : ∀ e ∈ Icc 1 D, ∀ m ∈ U ∪ B, ∀ d ∈ Icc 1 D, ∀ n ∈ U ∪ B,
    n % Nat.gcd e d = m % Nat.gcd e d →
    |w * (joint B e m d n).card - (A d / A (Nat.gcd e d)) * A e| ≤ ε * A e

variable {D : ℕ} {U B S : Finset ℕ} {A : Mass} {c w ε : ℝ}


theorem target_cell (hu : U ⊆ S) (c : ℝ) (d m : ℕ) :
    (∑ x ∈ cell S d m, targetMass U c x) = c * (cell U d m).card := by
  have hh : (cell S d m).filter (· ∈ U) = cell U d m := by
    ext x
    simp only [mem_filter,mem_cell]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨hu a.1,a.2⟩,a.1⟩⟩
  rw [show (∑ x ∈ cell S d m, targetMass U c x) = ∑ x ∈ cell S d m, if x ∈ U then c else 0 from rfl,
    ← sum_filter,hh,sum_const,nsmul_eq_mul,mul_comm]

theorem target_joint (hb : B ⊆ S) (w : ℝ) (e m d n : ℕ) :
    (∑ y ∈ cell S e m, if y % d = n % d then targetMass B w y else 0) =
      w * (joint B e m d n).card := by
  have hh : (joint S e m d n).filter (· ∈ B) = joint B e m d n := by
    ext x
    simp only [mem_filter,mem_joint]
    exact ⟨fun a => ⟨⟨a.2,a.1.1.2⟩,a.1.2⟩,fun a => ⟨⟨⟨hb a.1.1,a.1.2⟩,a.2⟩,a.1.1⟩⟩
  rw [← sum_filter]
  change (∑ y ∈ joint S e m d n, if y ∈ B then w else 0) = _
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul,mul_comm]

theorem Fits.small (h : Fits D U B A c w ε) :
    Small D (U ∪ B) A (fun m => targetMass U c m - targetMass B w m) (2*ε) := by
  intro d hd m hm
  rw [reading,sum_sub_distrib,target_cell subset_union_left,target_cell subset_union_right,
    abs_div,abs_of_pos (h.pos d hd),div_le_iff₀ (h.pos d hd)]
  have ht := abs_sub_le (c * (cell U d m).card) (A d) (w * (cell B d m).card)
  rw [abs_sub_comm (A d)] at ht
  linarith only [ht,h.left d hd m hm,h.right d hd m hm]

theorem Fits.mixing (h : Fits D U B A c w ε) (hε : 0 ≤ ε) :
    Mixing D (U ∪ B) A (targetMass B w) ε := by
  intro e he m hm d hd n hn
  rw [gap,target_joint subset_union_right]
  split
  · next hmn =>
      rw [div_sub' (h.pos e he).ne', abs_div, abs_of_pos (h.pos e he),
        div_le_iff₀ (h.pos e he)]
      rw [mul_comm (A e)]
      exact h.pairs e he m hm d hd n hn hmn
  · next hmn => simpa only [joint_empty hmn,card_empty,Nat.cast_zero,mul_zero,zero_div,
      sub_zero,abs_zero] using hε

theorem Fits.slack (h : Fits D U B A c w ε) (hD : 1 ≤ D)
    (hw : 0 ≤ w) (hw' : 2*w ≤ 1) (hε : 0 ≤ ε) (hc : 4 * (D:ℝ)^3 * ε ≤ 1) :
    Slack D U B c := by
  have h1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have h2 : (D:ℝ)^2 ≤ (D:ℝ)^3 := pow_le_pow_right₀ h1 (by decide)
  have hv (m : ℕ) (_ : m ∈ U ∪ B) : 0 ≤ targetMass B w m := by
    unfold targetMass
    split
    · exact hw
    · exact le_rfl
  have hstable := (h.mixing hε).stable (fun d hd => (h.pos d hd).ne') hv hε
    (by linarith only [hc])
  apply hstable.direct subset_union_left (by positivity) h.small
  · linarith only [hc,mul_le_mul_of_nonneg_right h2 hε]
  · intro m _
    unfold targetMass
    split
    · exact hw'
    · simp

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Sift
/-! 在一个指定余类内逐素数筛选。坏余类可有零个、一个或两个。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

abbrev Exclusions := ℕ → Finset ℕ

def keep (S : Finset ℕ) (b : Exclusions) (P : Finset ℕ) :=
  S.filter fun m => ∀ p ∈ P, m % p ∉ b p

def tally (S : Finset ℕ) (b : Exclusions) (P : Finset ℕ) (d a : ℕ) : ℝ :=
  (cell (keep S b P) d a).card

def joinClass (d p a i : ℕ) :=
  if h : d.Coprime p then (Nat.chineseRemainder h a i).val else 0

variable {S P : Finset ℕ} {b : Exclusions} {p a d i : ℕ}

theorem join_left (h : d.Coprime p) (a i : ℕ) : joinClass d p a i ≡ a [MOD d] := by
  rw [joinClass,dite_eq_left h]
  exact (Nat.chineseRemainder h a i).property.1

theorem join_right (h : d.Coprime p) (a i : ℕ) : joinClass d p a i ≡ i [MOD p] := by
  rw [joinClass,dite_eq_left h]
  exact (Nat.chineseRemainder h a i).property.2

theorem cell_join (h : d.Coprime p) (hi : i < p) (S : Finset ℕ) (a : ℕ) :
    cell S (d*p) (joinClass d p a i) = (cell S d a).filter fun m => m % p = i := by
  rw [← h.lcm_eq_mul, ← joint_lcm (join_left h a i) (join_right h a i)]
  simp only [joint, Nat.mod_eq_of_lt hi]

theorem mem_keep {m : ℕ} :
    m ∈ keep S b P ↔ m ∈ S ∧ ∀ p ∈ P, m % p ∉ b p := mem_filter

theorem tally_empty (S : Finset ℕ) (b : Exclusions) (d a : ℕ) :
    tally S b ∅ d a = ((cell S d a).card:ℝ) := by
  simp [tally, keep]

theorem tally_nonneg (S : Finset ℕ) (b : Exclusions) (P : Finset ℕ) (d a : ℕ) :
    0 ≤ tally S b P d a := Nat.cast_nonneg _

theorem tally_le (S : Finset ℕ) (b : Exclusions) (P : Finset ℕ) (d a : ℕ) :
    tally S b P d a ≤ ((cell S d a).card:ℝ) := by
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))

theorem tally_insert (h : d.Coprime p) (hi : ∀ i ∈ b p, i < p)
    (S P : Finset ℕ) (a : ℕ) :
    tally S b (insert p P) d a = tally S b P d a -
      ∑ i ∈ b p, tally S b P (d*p) (joinClass d p a i) := by
  let T := cell (keep S b P) d a
  have he : cell (keep S b (insert p P)) d a = T.filter fun m => m % p ∉ b p := by
    ext m
    simp only [T,mem_filter,mem_cell,mem_keep,forall_mem_insert]
    tauto
  have hf : ∑ i ∈ b p, tally S b P (d*p) (joinClass d p a i) =
      ((T.filter fun m => m % p ∈ b p).card:ℝ) := by
    calc
      _ = ∑ i ∈ b p, ∑ m ∈ T, if m % p = i then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro i hmem
        rw [tally,cell_join h (hi i hmem),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      _ = _ := by
        rw [sum_comm]
        simp only [sum_ite_eq]
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hf,tally,he,eq_sub_iff_add_eq]
  change _ = (T.card:ℝ)
  rw [add_comm, ← Nat.cast_add,card_filter_add_card_filter_not]

def localLoss (b : Exclusions) (rate : Mass) (p : ℕ) : ℝ := (b p).card * rate p

def factor (P : Finset ℕ) (α : Mass) := ∏ p ∈ P, (1 - α p)

def tilt (P : Finset ℕ) (α : Mass) (T : ℝ) := ∏ p ∈ P, (1 + T * α p)

/-- 主项、单格误差和加入新素因子的转移规律。只对递归中实际用到的余类作要求。 -/
structure SieveData (S P : Finset ℕ) (b : Exclusions) (A rate : Mass)
    (good : ℕ → ℕ → Prop) (Z Q : ℕ) (E : ℝ) : Prop where
  error_nonneg : 0 ≤ E
  range_pos : 1 ≤ Z
  main_nonneg : ∀ d : ℕ, 0 < d → 0 ≤ A d
  raw : ∀ d : ℕ, 0 < d → d ≤ Q → ∀ a : ℕ, good d a →
    |((cell S d a).card:ℝ) - A d| ≤ E
  prime : ∀ p ∈ P, Nat.Prime p
  le : ∀ p ∈ P, p ≤ Z
  few : ∀ p ∈ P, (b p).card ≤ 2
  reduced : ∀ p ∈ P, ∀ i ∈ b p, i < p
  loss : ∀ p ∈ P, 0 ≤ localLoss b rate p ∧ localLoss b rate p ≤ 1
  ratio : ∀ p ∈ P, ∀ d : ℕ, 0 < d → d.Coprime p → A (d*p) = A d * rate p
  extend : ∀ p ∈ P, ∀ d : ℕ, 0 < d → d.Coprime p → ∀ a : ℕ, good d a →
    ∀ i ∈ b p, good (d*p) (joinClass d p a i)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Brun
/-! 截断阶数只限制递归中进入坏余类的次数。误差用带正参数的生成函数控制。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

variable {S P R : Finset ℕ} {b : Exclusions} {A rate α : Mass} {good : ℕ → ℕ → Prop}
    {Z Q d a p k : ℕ} {E T : ℝ}

def budget (P : Finset ℕ) (α : Mass) (E T M : ℝ) (k : ℕ) :=
  (1 + 2 * (P.card:ℝ))^k * E + (T⁻¹)^k * tilt P α T * M

theorem budget_step (hp : p ∉ R) (hc : (b p).card ≤ 2) (he : 0 ≤ E) (ht : 0 < T)
    (M : ℝ) (k : ℕ) (rate : Mass) :
    budget R (localLoss b rate) E T M (k+1) +
      (b p).card * budget R (localLoss b rate) E T (M * rate p) k ≤
    budget (insert p R) (localLoss b rate) E T M (k+1) := by
  have hbase : 0 ≤ 1 + 2 * (R.card:ℝ) := by positivity
  have ht' : (T⁻¹)^(k+1) * T = (T⁻¹)^k := by
    rw [pow_succ,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]
  have hpow :
      (1 + 2 * (R.card:ℝ))^(k+1) + (b p).card * (1 + 2 * (R.card:ℝ))^k ≤
        (1 + 2 * ((R.card:ℝ)+1))^(k+1) := by
    rw [pow_succ,pow_succ,mul_comm ((b p).card:ℝ),← mul_add]
    have hc' : ((b p).card:ℝ) ≤ 2 := by exact_mod_cast hc
    exact mul_le_mul (pow_le_pow_left₀ hbase (by linarith) k)
      (by linarith) (by positivity) (by positivity)
  have htlt : tilt (insert p R) (localLoss b rate) T =
      (1 + T * localLoss b rate p) * tilt R (localLoss b rate) T :=
    prod_insert hp
  unfold budget
  rw [htlt,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
  have he' := mul_le_mul_of_nonneg_right hpow he
  have ht'' := congrArg (fun z : ℝ =>
    z * localLoss b rate p * tilt R (localLoss b rate) T * M) ht'
  unfold localLoss at *
  linarith only [he',ht'']

theorem sieve_trivial (h : SieveData S P b A rate good Z Q E)
    (hr : R ⊆ P) (ht : 0 < T) (hd : 0 < d) (hq : d ≤ Q) (ha : good d a) :
    |tally S b R d a - A d * factor R (localLoss b rate)| ≤
      budget R (localLoss b rate) E T (A d) 0 := by
  have hf : 0 ≤ factor R (localLoss b rate) :=
    prod_nonneg fun p hp => sub_nonneg.mpr (h.loss p (hr hp)).2
  have hf' : factor R (localLoss b rate) ≤ 1 :=
    prod_le_one₀ (fun p hp => sub_nonneg.mpr (h.loss p (hr hp)).2)
      fun p hp => sub_le_self _ (h.loss p (hr hp)).1
  have hu : 1 ≤ tilt R (localLoss b rate) T :=
    one_le_prod₀ fun p hp => le_add_of_nonneg_right (mul_nonneg ht.le (h.loss p (hr hp)).1)
  have hm := h.main_nonneg d hd
  have he := h.raw d hd hq a ha
  simp only [budget,pow_zero,one_mul]
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [(abs_sub_le_iff.mp he).1,tally_le S b R d a,
      mul_nonneg hm hf,mul_le_mul_of_nonneg_right hu hm]
  · linarith only [h.error_nonneg,tally_nonneg S b R d a,
      mul_le_mul_of_nonneg_left hf' hm,mul_le_mul_of_nonneg_right hu hm]

theorem SieveData.sieve (h : SieveData S P b A rate good Z Q E) (ht : 0 < T)
    (hr : R ⊆ P) (hd : 0 < d) (ha : good d a) (hcop : ∀ p ∈ R, d.Coprime p)
    (hq : d * Z^k ≤ Q) :
    |tally S b R d a - A d * factor R (localLoss b rate)| ≤
      budget R (localLoss b rate) E T (A d) k := by
  induction R using Finset.induction_on generalizing d a k with
  | empty =>
    have hd' : d ≤ Q := (Nat.le_mul_of_pos_right d (pow_pos h.range_pos k)).trans hq
    simp only [tally_empty, factor, prod_empty,mul_one,budget,card_empty,Nat.cast_zero,
      mul_zero,add_zero,one_pow,one_mul,tilt]
    exact (h.raw d hd hd' a ha).trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) _) (h.main_nonneg d hd)))
  | @insert p R hp ih =>
    cases k with
    | zero =>
      rw [pow_zero,mul_one] at hq
      exact sieve_trivial h hr ht hd hq ha
    | succ k =>
      have hp' := hr (mem_insert_self p R)
      have hr' : R ⊆ P := (subset_insert p R).trans hr
      have hdp := hcop p (mem_insert_self p R)
      have ih₀ := ih hr' hd ha (fun q hq => hcop q (mem_insert_of_mem hq)) hq
      have hd' : 0 < d*p := Nat.mul_pos hd (h.prime p hp').pos
      have hq' : d*p*Z^k ≤ Q := by
        rw [pow_succ',← mul_assoc] at hq
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d (h.le p hp'))).trans hq
      have hcop' (q : ℕ) (hq : q ∈ R) : (d*p).Coprime q := by
        exact Nat.coprime_mul_iff_left.mpr ⟨hcop q (mem_insert_of_mem hq),
          (Nat.coprime_primes (h.prime p hp') (h.prime q (hr' hq))).mpr
            (by rintro rfl; exact hp hq)⟩
      let child := fun i => tally S b R (d*p) (joinClass d p a i)
      let z := A (d*p) * factor R (localLoss b rate)
      have ih₁ : |∑ i ∈ b p, (child i - z)| ≤
          (b p).card * budget R (localLoss b rate) E T (A (d*p)) k := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun i hi =>
          ih hr' hd' (h.extend p hp' d hd hdp a ha i hi) hcop' hq'
      have he :
          tally S b (insert p R) d a - A d * factor (insert p R) (localLoss b rate) =
          (tally S b R d a - A d * factor R (localLoss b rate)) -
            ∑ i ∈ b p, (child i - z) := by
        rw [tally_insert hdp (h.reduced p hp'),sum_sub_distrib,sum_const,nsmul_eq_mul]
        have hf : factor (insert p R) (localLoss b rate) =
            (1 - localLoss b rate p) * factor R (localLoss b rate) := prod_insert hp
        rw [hf]
        unfold child z
        rw [h.ratio p hp' d hd hdp]
        unfold localLoss
        ring
      rw [he]
      refine (abs_sub _ _).trans ((add_le_add ih₀ ih₁).trans ?_)
      rw [h.ratio p hp' d hd hdp]
      exact budget_step hp (h.few p hp') h.error_nonneg ht _ _ _

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Local
/-! 以下使用反射端 q 作坐标。基本筛始终排除 q 的小素因子，奇素数再视情况排除 X−q 的小素因子。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def primes (z : ℕ) := (range (z+1)).filter Nat.Prime
def wheel (z : ℕ) : ℝ := ∏ p ∈ primes z, (1 - 1 / (p:ℝ))
def pure (X : ℕ) : Prop := 2 ∣ X ∧ ∀ p : ℕ, Nat.Prime p → 2 < p → ¬p ∣ X

def loss (y p : ℕ) : ℝ := if 2 < p ∧ p ≤ y then 1 / ((p:ℝ)-1) else 0
def combined (y p : ℕ) : ℝ := 1 - (1 - 1 / (p:ℝ)) * (1 - loss y p)
def saving (y : ℕ) := factor (primes y) (loss y)
def width (y d : ℕ) : ℝ := d * factor d.primeFactors (combined y)

def primeBad (X y : ℕ) : Exclusions :=
  fun p => if 2 < p ∧ p ≤ y then {X % p} else ∅

def plainBad (X y D : ℕ) : Exclusions :=
  fun p => if p ≤ D then insert 0 (primeBad X y p) else {X % p}

variable {X y D d p z : ℕ}

theorem mem_primes : p ∈ primes z ↔ Nat.Prime p ∧ p ≤ z := by
  simp only [primes,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

theorem primes_mono {a b : ℕ} (h : a ≤ b) : primes a ⊆ primes b := fun _ hx =>
  mem_primes.mpr ⟨(mem_primes.mp hx).1,(mem_primes.mp hx).2.trans h⟩

theorem pow_pure {k : ℕ} (hk : 1 ≤ k) : pure (2^k) := by
  refine ⟨dvd_pow_self _ (Nat.ne_of_gt hk),?_⟩
  intro p hp he hd
  exact (Nat.not_le_of_lt he) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd))

theorem primeBad_small (X y p : ℕ) : (primeBad X y p).card ≤ 1 := by
  unfold primeBad
  split <;> simp

theorem plainBad_small (X y D p : ℕ) : (plainBad X y D p).card ≤ 2 := by
  unfold plainBad
  split
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ (primeBad_small X y p))
  · simp

theorem primeBad_spec {i : ℕ} :
    i ∈ primeBad X y p ↔ 2 < p ∧ p ≤ y ∧ i = X % p := by
  unfold primeBad
  split <;> simp_all

theorem plainBad_lt (X y D : ℕ) (hp : Nat.Prime p) {i : ℕ}
    (h : i ∈ plainBad X y D p) : i < p := by
  unfold plainBad at h
  split at h
  · rcases mem_insert.mp h with rfl | h
    · exact hp.pos
    · rw [(primeBad_spec.mp h).2.2]
      exact Nat.mod_lt _ hp.pos
  · rw [mem_singleton.mp h]
    exact Nat.mod_lt _ hp.pos

theorem loss_primeBad (X y p : ℕ) :
    localLoss (primeBad X y) (fun p => 1 / ((p:ℝ)-1)) p = loss y p := by
  unfold localLoss primeBad loss
  split <;> simp

theorem loss_plainBad (hX : pure X) (hy : y ≤ D) (hp : Nat.Prime p) :
    localLoss (plainBad X y D) (fun p => 1 / (p:ℝ)) p = combined y p := by
  have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold localLoss combined plainBad primeBad loss
  by_cases h : 2 < p ∧ p ≤ y
  · have hn : (0:ℕ) ≠ X % p := fun e => hX.2 p hp h.1 (Nat.dvd_of_mod_eq_zero e.symm)
    have hp1 : (p:ℝ) - 1 ≠ 0 := by
      have : (2:ℝ) < p := by exact_mod_cast h.1
      linarith
    rw [ite_eq_left (h.2.trans hy),ite_eq_left h,ite_eq_left h,card_insert_of_notMem
      (show (0:ℕ) ∉ ({X % p} : Finset ℕ) by simpa using hn),card_singleton]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right h,ite_eq_right h]
    split <;> simp

theorem loss_bounds (y : ℕ) (_hp : Nat.Prime p) :
    0 ≤ loss y p ∧ loss y p < 1 ∧ loss y p ≤ 2 / (p:ℝ) := by
  unfold loss
  split
  · next h =>
      have he : (2:ℝ) < p := by exact_mod_cast h.1
      have hb : 0 < (p:ℝ)-1 := by linarith
      refine ⟨by positivity,(div_lt_one hb).mpr (by linarith),?_⟩
      rw [div_le_div_iff₀ hb (by linarith : (0:ℝ) < p)]
      linarith
  · exact ⟨le_rfl,zero_lt_one,by positivity⟩

theorem combined_formula (y : ℕ) (_hp : Nat.Prime p) :
    combined y p = if 2 < p ∧ p ≤ y then 2/(p:ℝ) else 1/(p:ℝ) := by
  unfold combined loss
  split
  · next h =>
      have he : (2:ℝ) < p := by exact_mod_cast h.1
      have hb : 0 < (p:ℝ)-1 := by linarith
      field_simp
      ring
  · ring

theorem combined_bounds (y : ℕ) (hp : Nat.Prime p) :
    0 ≤ combined y p ∧ combined y p < 1 ∧ combined y p ≤ 2 / (p:ℝ) := by
  rw [combined_formula y hp]
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  split
  · next h => exact ⟨by positivity,(div_lt_one hp').mpr (by exact_mod_cast h.1),le_rfl⟩
  · exact ⟨by positivity,(div_lt_one hp').mpr (by linarith),
      div_le_div_of_nonneg_right (by norm_num) hp'.le⟩

theorem factor_pos {P : Finset ℕ} {α : Mass} (h : ∀ p ∈ P, α p < 1) :
    0 < factor P α := prod_pos fun p hp => sub_pos.mpr (h p hp)

theorem width_pos (y : ℕ) (hd : 0 < d) : 0 < width y d := by
  exact mul_pos (Nat.cast_pos.mpr hd) (factor_pos fun p hp =>
    (combined_bounds y (Nat.mem_primeFactors.mp hp).1).2.1)

theorem width_le (y d : ℕ) : width y d ≤ d := by
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  exact prod_le_one₀ (fun _ h =>
    (sub_pos.mpr (combined_bounds y (Nat.mem_primeFactors.mp h).1).2.1).le)
    fun _ h => sub_le_self _ (combined_bounds y (Nat.mem_primeFactors.mp h).1).1

theorem saving_pos (y : ℕ) : 0 < saving y :=
  factor_pos fun _ hp => (loss_bounds y (mem_primes.mp hp).1).2.1

theorem wheel_pos (z : ℕ) : 0 < wheel z := by
  apply prod_pos
  intro p hp
  have hh : (2:ℝ) ≤ p := by exact_mod_cast (mem_primes.mp hp).1.two_le
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr (by linarith))

end
end GoldbachResearch.Dy03LowSieve
