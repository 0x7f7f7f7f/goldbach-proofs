import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup073

-- SPDX-License-Identifier: Apache-2.0

section
-- Quotation
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Sixteen.WedgeGrid (Margin selLog selLog_atTop selLog_bounds)
namespace ProductData
variable {p : ProductData} {m n T j k h N M Y : ℕ} {t b ε u C δ : ℝ} {z : O}
  {ι : Type} [Fintype ι] {S : Finset ℕ}
  {a : ι → ℝ}

structure Quotes (p : ProductData) (Y N M k : ℕ) (t : ℝ) : Prop where
  even : Even k
  enough : (frozenLevel (freezeStep Y)).absNorm ≤ N
  lower : N ≤ M
  upper : M ≤ p.last t
  strip : Strip.average k (selUpper N M) ≤ (1+p.margin.u) * primeDensity (selUpper N M)
  first : primeDensity (micro Y N) ≤ (1+p.margin.u) * primeDensity (fresh (freezeStep Y) N)
  available : Access (micro Y N ∪ selUpper N M) M (p.last t) (p.crownLevel t)
    (selLog t) p.α
  safe : (p.last t:ℝ) < (Angles.portion*(8*(scaleT t:ℝ)))^8
  time : 0 < scaleT t

def GoodPrice (p : ProductData) (a : ι → ℝ) (b t : ℝ) :=
  ∀ Y N M k, Even k →
    Calibration (large p.margin M t) (micro Y N) (selUpper N M)
      (Synthesis.levels p.margin a t) a k (p.margin.rate M t / 2)
      (primeDensity (micro Y N)) (p.margin.rate M t / 2 / b)

lemma prices (p : ProductData) (hb : 0 < b) (ha : ∀ i, b ≤ a i) (ht : ∀ i, a i ≤ 1) :
    ∀ᶠ t : ℝ in atTop, p.GoodPrice a b t := calibrate p.margin hb ha ht

namespace Quotes
variable (w : Quotes p Y N M k t)
  (q : Cluster (freezeStep Y) z ε δ u C (scaleT t) h S)
include w

lemma cost :
    price (selUpper N M) k (primeDensity (micro Y N)) (p.margin.rate M t / 2) ≤
      (2+p.d)*q.density :=
  (Synthesis.row_price p.margin q w.enough w.lower w.strip w.first).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl p.margin_cost) (q.density_pos w.time).le)

lemma one (hb : 0 < b) :
    p.margin.rate M t / 2 / b * primeDensity (fresh (freezeStep Y) M) * b ≤
      3*q.density := by
  rw [mul_right_comm,div_mul_cancel₀ _ hb.ne',← normalization q (w.enough.trans w.lower)]
  unfold Margin.rate selLog
  rw [show ∀ (x y f : ℝ), x/y/2*f = x/2*(f/y) from fun _ _ _ => by ring]
  exact mul_le_mul_of_nonneg_right (by linarith only [p.margin.small]) (div_nonneg
    (primeDensity_pos (fresh_prime _ _)).le
    (mul_nonneg (mul_nonneg (dedekindZeta_residue_pos _).le (log_natCast_nonneg _))
      (primeDensity_pos (selPrimes_prime _)).le))

lemma two (hb : 0 < b) :
    p.margin.rate M t / 2 / b * Strip.average k (selUpper N M) *
      primeDensity (micro Y N) * b ≤ 3*q.density := by
  rw [mul_right_comm _ _ b,mul_right_comm _ _ b,div_mul_cancel₀ _ hb.ne',
    mul_assoc,mul_comm (p.margin.rate M t / 2)]
  exact (w.cost q).trans (mul_le_mul_of_nonneg_right (by linarith only [p.gap.fine])
    (q.density_pos w.time).le)

open Placement
open Angles (Flat)
lemma pure {q : Flat (freezeStep Y) z ε p.center (scaleT t)}
    {i : Vertex} [Fintype (Γ n)] {B l : ℕ}
    (hl : Located n (gridSide Angles.portion (scaleT t)) j B l q.n (site z q.b₀ i)
      Angles.portion (Angles.flatWidth p.center) (8*scaleT t) Angles.portion (sizeLog t)) :
    clean (large p.margin M t ∪ (micro Y N ∪ selUpper N M))
      (Placement.base q j i) (datum q n j i) := by
  intro x hx P hP
  obtain ⟨hp,hu⟩ := selPrimes_mem.mp (p.row_subset Y w.lower w.upper hP)
  exact no_small hl hx hp ((Nat.cast_le.mpr hu).trans_lt w.safe)

end Quotes
end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Costed
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Angles (Flat)
open Placement
namespace ProductData
variable {p : ProductData} {m n T j k h N M Y : ℕ} {t b ε u C δ : ℝ} {z : O}
  {ι : Type} [Fintype ι] {S : Finset ℕ}
  {a : ι → ℝ} [Fintype (Γ n)] {ψ : Dual (Γ n) → ι → ℝ} {i : Vertex}
  {q : Flat (freezeStep Y) z ε p.center (scaleT t)}

def Checked (p : ProductData) (Y N M k : ℕ) (t b : ℝ)
    (a : ι → ℝ) (ψ : Dual (Γ n) → ι → ℝ) (P : Γ n → ℂ) (o : O) (μ : ℝ) :=
  let W := funds a ψ P μ
  let ρ := primeDensity (micro Y N)
  let η := p.tolerance ι b
  let X := primeDensity (fresh (freezeStep Y) M)
  Tests (large p.margin M t) (micro Y N) (selUpper N M) (Synthesis.levels p.margin a t)
    o (channel a ψ P) k ρ (4*W) (η*X) (η*X*W) (η*ρ*W) (η*μ*W)

namespace Quotes

set_option maxRecDepth 4096 in
lemma receipt (w : Quotes p Y N M k t) {B l : ℕ}
    (hl : Located n (gridSide Angles.portion (scaleT t)) j B l q.n (site z q.b₀ i)
      Angles.portion (Angles.flatWidth p.center) (8*scaleT t) Angles.portion (sizeLog t))
    (hb : 0 < b) (hb' : b ≤ 1)
    (ha : p.GoodPrice a b t) (hv : Masks a ψ)
    (ht : p.Checked Y N M k t b a ψ (datum q n j i) (Placement.base q j i) q.density) :
    Receipt (large p.margin M t) (micro Y N) (selUpper N M) (Synthesis.levels p.margin a t)
      (Placement.base q j i) a ψ (datum q n j i) q.density p.d := by
  have hμ := q.density_pos w.time
  have hW := funds_nn hv hμ (datum q n j i)
  have hη := p.toll_pos ι hb
  have hρ := primeDensity_pos (first_prime Y N)
  have hX := primeDensity_pos (fresh_prime (freezeStep Y) M)
  have hV := div_nonneg (div_nonneg (p.margin.rate_nonneg M t) (by norm_num :
    (0:ℝ) ≤ 2)) hb.le
  refine ⟨hμ,hv,w.pure hl,k,_,_,_,_,_,_,_,_,ha Y N M k w.even,ht,w.cost q,
    by positivity,by positivity,by positivity,by positivity,?_⟩
  exact p.balance ι _ k hb hb' hμ hV hX (Fourth.density_bound (fresh_prime _ _))
    (strip_nonneg (selUpper_prime _ _) w.even) hρ.le hW (w.one q hb) (w.two q hb)

end Quotes
end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Stairs
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Slide (floorCost stair floor_mono)
variable {n : ℕ} [Fintype (Γ n)] {P : Γ n → ℂ} {y : Dual (Γ n) → ℝ}
  {μ a r b C : ℝ} {D : Finset ℝ}

def steps (a r : ℝ) (k : ℕ) := ((Finset.range k).image
  fun j => ((1:ℝ)/2)^j * a).filter fun b => r < b^2

lemma steps_mem (ha : 0 < a) {k : ℕ} (hb : b ∈ steps a r k) :
    0 < b ∧ b ≤ a ∧ r < b^2 := by
  obtain ⟨hs,hb'⟩ := mem_filter.mp hb
  obtain ⟨j,_,rfl⟩ := mem_image.mp hs
  exact ⟨by positivity,mul_le_of_le_one_left ha.le
    (pow_le_one₀ (by norm_num) (by norm_num)),hb'⟩

lemma steps_limit (a : ℝ) (hr : 0 < r) :
    ∃ k : ℕ, (((1:ℝ)/2)^k*a)^2 ≤ r := by
  have ht : Tendsto (fun j : ℕ => ((1:ℝ)/2)^j*a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const a
  exact ((ht.pow 2).eventually (ge_mem_nhds (by simpa using hr : (0:ℝ)^2 < r))).exists

lemma stairs (ha : 0 < a) (ha' : a ≤ 1) (hμ : 0 < μ)
    (h : floorCost y P r ≤ C)
    {k : ℕ} (hc : (((1:ℝ)/2)^k*a)^2 ≤ r)
    (hd : ∀ b ∈ steps a r k, stair y μ P b) :
    floorCost y P (a^2) ≤ C + 12*a*(μ*sqVol P) := by
  have hP : 0 ≤ sqVol P := sum_nonneg fun _ _ => sq_nonneg _
  induction k generalizing a with
  | zero =>
    rw [pow_zero,one_mul] at hc
    exact ((floor_mono _ _ hc).trans h).trans (le_add_of_nonneg_right (by positivity))
  | succ k ih =>
    by_cases hu : a^2 ≤ r
    · exact ((floor_mono _ _ hu).trans h).trans (le_add_of_nonneg_right (by positivity))
    have hv : a ∈ steps a r (k+1) := mem_filter.mpr
      ⟨mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩,lt_of_not_ge hu⟩
    have hw (i : ℕ) : ((1:ℝ)/2)^(i+1)*a=((1:ℝ)/2)^i*(a/2) := by rw [pow_succ];ring
    rw [hw] at hc
    have hs : steps (a/2) r k ⊆ steps a r (k+1) := by
      intro b hb
      obtain ⟨hh,hb'⟩ := mem_filter.mp hb
      obtain ⟨j,hj,hj'⟩ := mem_image.mp hh
      exact mem_filter.mpr ⟨mem_image.mpr
        ⟨j+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)),(hw j).trans hj'⟩,hb'⟩
    have he := ih (a:=a/2) (by positivity) (by linarith) hc (fun b hb => hd b (hs hb))
    have hf := (hd a hv).next ha.le ha'
    linarith only [he,hf]

namespace ProductData
variable (p : ProductData)

structure Low where
  s : ℝ
  k : ℕ
  l : ℕ
  pos : 0 < s
  small : s ≤ 1/100
  many : 0 < k
  large : 24 ≤ k*s*p.waste
  enough : (((1:ℝ)/2)^l*p.waste)^2 ≤ 4/k

lemma low {s : ℝ} (hs : 0 < s) (ht : s ≤ 1/100) :
    ∃ d : p.Low, d.s = s := by
  obtain ⟨k,hk,h⟩ := Slide.flash_limit hs p.waste_pos
  obtain ⟨l,hl⟩ := steps_limit p.waste (by positivity : (0:ℝ) < 4/k)
  exact ⟨⟨s,k,l,hs,ht,hk,h,hl⟩,rfl⟩

namespace Low
variable {p : ProductData} (d : p.Low)

def list := steps p.waste (4/d.k) d.l

lemma each (hb : b ∈ d.list) : 0 < b ∧ b ≤ p.waste ∧ 4/d.k < b^2 :=
  steps_mem p.waste_pos hb

lemma climb (hμ : 0 < μ)
    (h : floorCost y P (4/d.k) ≤ 2*p.waste*(μ*sqVol P))
    (hs : ∀ b ∈ d.list, stair y μ P b) :
    floorCost y P (p.waste^2) ≤ p.d/20*(μ*sqVol P) := by
  have hp : 0 ≤ μ*sqVol P := mul_nonneg hμ.le (sum_nonneg fun _ _ => sq_nonneg _)
  refine (stairs p.waste_pos (by linarith only [p.waist]) hμ h d.enough hs).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hp
  unfold waste
  linarith only [p.gap.pos]

end Low
end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Beacon
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Slide (rootsBox strand lightMean pulse lit flare wage calm thin spark floorCost stair)
open Angles (Flat)
open Placement
variable {m n j : ℕ} [Fintype (Γ n)] {z : O} {t θ ε ρ K₀ : ℝ} {U : Batch}
  {p : ProductData} {q : Flat m z ε p.center (scaleT t)} {i : Vertex}

def column (m : ℕ) (t : ℝ) : Batch where
  I := ↥(Three.series m t)
  ne := (Three.series_nonempty _ _).to_subtype
  u w := Three.vertical w.val

def visits (U : Batch) (m : ℕ) (t : ℝ) := U.pair (column m t)

structure Beacons (U : Batch) (m n : ℕ) (z : O) (t θ : ℝ) where
  read : (visits U m t).I → Dual (Γ n) → ℝ
  range : ∀ i ξ, read i ξ ∈ Set.Icc (0:ℝ) 1
  detects : ∀ i (w : ↥(Three.series m t)) j ξ,
    θ ≤ strand n m t (z*U.raw i*direction j) w.val ξ → 1/2 ≤ read (i,w) ξ

namespace Beacons
variable (f : Beacons U m n z t θ)
def mean (ξ : Dual (Γ n)) := 𝔼 a, f.read a ξ
def signal (k : ℕ) (ξ : Dual (Γ n)) := flare k (f.mean ξ)

omit [Fintype (Γ n)] in
lemma unit (ξ : Dual (Γ n)) : f.mean ξ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨expect_nonneg fun i _ => (f.range i ξ).1,expect_le univ_nonempty fun i _ => (f.range i ξ).2⟩

omit [Fintype (Γ n)] in
lemma span (k : ℕ) (ξ : Dual (Γ n)) : f.signal k ξ ∈ Set.Icc (0:ℝ) 1 :=
  Slide.flare_range _ (f.unit ξ)

lemma reading (ξ : Dual (Γ n)) : lightMean U n m z t θ ξ ≤ 2*f.mean ξ := by
  change _ ≤ 2*(𝔼 a : U.I × ↥(Three.series m t), f.read a ξ)
  rw [← univ_product_univ,expect_product,mul_expect]
  refine expect_le_expect fun i _ => expect_le univ_nonempty fun j _ => ?_
  have he (V : Finset ℤ) (r : ℤ → ℝ) :
      (𝔼 a ∈ V, r a) = 𝔼 a : ↥V, r a.val := by
    rw [expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.card_coe]
    exact congrArg (fun x : ℝ => x/V.card) (sum_finset_coe r V).symm
  unfold Slide.pulse
  rw [he,mul_expect]
  apply expect_le_expect
  intro w _
  unfold lit
  split
  · exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp (f.detects i w j ξ (by assumption))
  exact mul_nonneg (by norm_num) (f.range _ ξ).1

variable {P : Γ n → ℂ} {μ : ℝ}

lemma price (h : calm q n ρ θ p.waste K₀)
    (hu : thin m ρ t U) (d : p.Low)
    (hs : sqVol (datum q n j i) = mass (q.F n) i)
    (hp : 0 < q.density) (hh : Slide.payable q.density d.s (f.signal d.k) (datum q n j i)) :
    floorCost (((rootsBox m t).pair U).intensity (gridMap n) z) (datum q n j i) (4/d.k)
      ≤ 2*p.waste*(q.density*sqVol (datum q n j i)) := by
  have h₁ := hh.single d.pos.le (by linarith only [d.small]) (f.span _)
  have h₂ := (h.2.2.2 U hu j i).1
  rw [← hs,mul_assoc] at h₂
  have h₃ := d.many
  have hn : 0 ≤ q.density*sqVol (datum q n j i) :=
    mul_nonneg hp.le (sum_nonneg fun _ _ => sq_nonneg _)
  have h₄ : 8/(d.k:ℝ)*pool (f.signal d.k) (datum q n j i)
      ≤ p.waste*(q.density*sqVol (datum q n j i)) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ d.pos
    linarith only [h₁,mul_le_mul_of_nonneg_right d.large hn]
  rw [show ∀ x y : ℝ, 2*x*y=x*y+x*y by intros;ring]
  refine le_trans ?_ (add_le_add h₂ h₄)
  unfold floorCost pool
  rw [mul_expect,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  rw [← mul_assoc,← add_mul]
  refine mul_le_mul_of_nonneg_right (spark h₃ (f.unit ξ) ?_
    (Slide.wage_nonneg h.1 h.2.1 ξ)) (sq_nonneg _)
  linarith only [Slide.light_split h.1 h.2.1 U z m ξ,f.reading ξ]

end Beacons

end
end Sixteen.Front.Bridge

end

section
-- Validated
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
open Placement
open Angles (Flat)
variable {p : ProductData} {c : Tariff p} {d : Low p} {t a θ ε : ℝ}
  {m n N M Y l k B j : ℕ} [Fintype (Γ n)] {z : O}
  {q : Flat (freezeStep Y) z ε p.center (scaleT t)}
  {i : Vertex} {v : Dual (Γ n) → ℝ}

def singlePrice (p : ProductData) (a t : ℝ) :=
  p.GoodPrice (fun _ : Unit => a) a t

lemma single_price (p : ProductData) (ha : 0 < a) (hu : a ≤ 1) :
    ∀ᶠ t : ℝ in atTop, p.singlePrice a t :=
  p.prices ha (fun _ => le_rfl) (fun _ => hu)

structure Listed (c : Tariff p) (d : Low p) (t : ℝ) : Prop where
  main : p.GoodPrice c.pay p.feeMin t
  crowned : p.singlePrice p.crown t
  flash : p.singlePrice d.s t
  steps : ∀ a ∈ d.list, p.singlePrice a t

lemma listed (c : Tariff p) (d : Low p) : ∀ᶠ t : ℝ in atTop, Listed c d t := by
  have hd : ∀ᶠ t : ℝ in atTop, ∀ a ∈ d.list, p.singlePrice a t := by
    apply (eventually_all_finset d.list).mpr
    intro a ha
    exact p.single_price (d.each ha).1 ((d.each ha).2.1.trans (by linarith [p.waist]))
  filter_upwards [p.prices p.mp (a:=c.pay) (fun i => (c.lower i).trans (c.floor i))
    c.high,p.single_price p.crown_pos p.crown_top,
    p.single_price d.pos (by linarith only [d.small]),hd] with t h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

def TestedOne (p : ProductData) (Y N M k : ℕ) (t a : ℝ)
    (v : Dual (Γ n) → ℝ) (P : Γ n → ℂ) (o : O) (μ : ℝ) :=
  p.Checked Y N M k t a (fun _ : Unit => a) (fun ξ _ => v ξ) P o μ

lemma single_masks (ha : 0 ≤ a) (hu : a ≤ 1) (hv : ∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1) :
    Masks (fun _ : Unit => a) (fun ξ _ => v ξ) :=
  ⟨fun _ => ha,fun _ => hu,fun ξ _ => (hv ξ).1,fun ξ => by simpa using (hv ξ).2⟩

abbrev AtSite (q : Flat m z ε p.center (scaleT t)) (n j B l : ℕ) (i : Vertex) :=
  Located n (gridSide Angles.portion (scaleT t)) j B l q.n (site z q.b₀ i)
    Angles.portion (Angles.flatWidth p.center) (8*scaleT t) Angles.portion (sizeLog t)

lemma Quotes.solo (w : Quotes p Y N M k t) (hl : AtSite (p:=p) q n j B l i)
    (ha : 0 < a) (hu : a ≤ 1) (hv : ∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1)
    (hc : p.singlePrice a t)
    (ht : p.TestedOne Y N M k t a v (datum q n j i) (Placement.base q j i) q.density) :
    Scalar (large p.margin M t) (micro Y N) (selUpper N M) (depth p.margin a t)
      (Placement.base q j i) a v (datum q n j i) q.density p.d :=
  w.receipt hl ha hu hc (single_masks ha.le hu hv) ht

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Offers
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Angles (Flat)
open Seats Placement
open Slide (rootsBox calm thin stair floorCost)
namespace ProductData
variable {p : ProductData} {c : Tariff p} {d : Low p} {t a θ ε ρ K₀ : ℝ}
  {m n N M Y l k B j : ℕ} [Fintype (Γ n)] {z : O} {U : Batch}
  {q : Flat (freezeStep Y) z ε p.center (scaleT t)}
  {i : Vertex} {J : Ideal O} [Fintype (O ⧸ J)] {hj : J ≤ frozenLevel (freezeStep Y)}
  {π₀ : Γ n →+ (O ⧸ J)}

def scoreAt (n m : ℕ) (z : O) (t : ℝ) (U : Batch) :=
  ((rootsBox m t).pair U).intensity (gridMap n) z

structure Offer (c : Tariff p) (d : Low p) (N M k j : ℕ) (U : Batch) (θ : ℝ)
    (q : Flat (freezeStep Y) z ε p.center (scaleT t)) (i : Vertex)
    (hj : J ≤ frozenLevel (freezeStep Y)) (π₀ : Γ n →+ (O ⧸ J)) where
  b : Board c (scoreAt n (freezeStep Y) z t U)
  earned : b.Earned (datum q n j i)
  f : Beacons U (freezeStep Y) n z t θ
  main : p.Checked Y N M k t p.feeMin c.pay b.ψ (datum q n j i) (Placement.base q j i) q.density
  peak : p.TestedOne Y N M k t p.crown b.v (datum q n j i) (Placement.base q j i) q.density
  capped : sqVol (through (fun ξ => p.crown*b.v ξ) (datum q n j i)) ≤
       2001/1000*q.density*mass (q.F n) i → regulated q π₀ hj j i (fun ξ => p.crown*b.v ξ)
  tiny : p.TestedOne Y N M k t d.s (f.signal d.k) (datum q n j i)
       (Placement.base q j i) q.density
  medium : ∀ a ∈ d.list, ∃ v : Dual (Γ n) → ℝ, (∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ ξ, (a/2)^2 ≤ scoreAt n (freezeStep Y) z t U ξ → 1/2 ≤ v ξ) ∧
      p.TestedOne Y N M k t a v (datum q n j i) (Placement.base q j i) q.density

namespace Offer
variable (o : Offer c d N M k j U θ q i hj π₀) (w : Quotes p Y N M k t)
    (hl : AtSite (p:=p) q n j B l i) (ha : Listed c d t)
include o w hl ha

lemma middle : ∀ a ∈ d.list,
    stair (scoreAt n (freezeStep Y) z t U) q.density (datum q n j i) a := by
  intro a h
  obtain ⟨v,hv,hs,ht⟩ := o.medium a h
  obtain ⟨h₁,h₂,_⟩ := d.each h
  have h₃ : a ≤ 1 := h₂.trans (by linarith [p.waist])
  exact ⟨v,hv,hs,scalar_payable p.gap.pos p.gap.fine
    (w.solo hl h₁ h₃ hv (ha.steps a h) ht)⟩

lemma bottom (hc : calm q n ρ θ p.waste K₀) (hu : thin (freezeStep Y) ρ t U)
    (hs : sqVol (datum q n j i) = mass (q.F n) i) :
    floorCost (scoreAt n (freezeStep Y) z t U) (datum q n j i) (p.waste^2)
        ≤ p.d/20*(q.density*mass (q.F n) i) := by
  have hp := q.density_pos w.time
  rw [← hs]
  exact d.climb hp (o.f.price hc hu d hs hp (scalar_payable p.gap.pos p.gap.fine
    (w.solo hl d.pos (by linarith only [d.small]) (o.f.span _) ha.flash o.tiny)))
      (o.middle w hl ha)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem earn (hc : calm q n ρ θ p.waste K₀) (hu : thin (freezeStep Y) ρ t U)
    (hs : sqVol (datum q n j i) = mass (q.F n) i) :
    Paid q hj π₀ p.α p.d p.σ ((rootsBox (freezeStep Y) t).pair U) i :=
  o.b.paid o.earned hl.spacings hs w.available
    (w.receipt hl p.mp (by linarith only [p.ms]) ha.main o.b.masks o.main)
    (w.solo hl p.crown_pos p.crown_top o.b.vmax ha.crowned o.peak)
    (o.bottom w hl ha hc hu hs) o.capped

end Offer
end ProductData

end
end Sixteen.Front.Bridge

end

section
-- FlatShift
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Sixteen.Aux (baseBox)
variable {m n : ℕ} {t R S : ℝ} {U V : Batch}

def horizontal (m : ℕ) (t : ℝ) : Batch where
  I := ↥(baseBox m t)
  ne := Finset.Nonempty.to_subtype (by
    rw [← card_pos,baseBox,unitSquare_card]; positivity)
  u i := unitScale m i.val

def FlatMoves (U : Batch) (m : ℕ) (R : ℝ) :=
  ∀ j, ∃ h : ℤ × ℤ, U.u j = unitScale m h ∧ |(h.1:ℝ)| ≤ R ∧ |(h.2:ℝ)| ≤ R

lemma FlatMoves.pair (hu : FlatMoves U m R) (hv : FlatMoves V m S) :
    FlatMoves (U.pair V) m (R+S) := by
  rintro ⟨i,j⟩
  obtain ⟨a,ha,ha₁,ha₂⟩ := hu i
  obtain ⟨b,hb,hb₁,hb₂⟩ := hv j
  refine ⟨a+b,?_,?_,?_⟩
  · change U.u i * V.u j = _
    rw [ha,hb,unitScale_mul]
  · simp only [Prod.fst_add,Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ha₁ hb₁)
  · simp only [Prod.snd_add,Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ha₂ hb₂)

lemma FlatMoves.mono (hu : FlatMoves U m R) (h : R ≤ S) : FlatMoves U m S := by
  intro i
  obtain ⟨a,h₁,h₂,h₃⟩ := hu i
  exact ⟨a,h₁,h₂.trans h,h₃.trans h⟩

lemma visits_eq (U : Batch) (m : ℕ) (t : ℝ) (z : O) (i : U.I) (j : Fin 8)
    (w : ↥(Three.series m t)) (ξ : AddChar (Γ n) ℂ) :
    Slide.strand n m t (z*U.raw i*direction j) w.val ξ =
      Slide.plane n m (z*(visits U m t).raw (i,w)*direction j) t ξ := by
  unfold Slide.strand
  change Slide.plane n m (z * U.raw i * direction j * (Three.vertical w.val:O)) t ξ =
    Slide.plane n m (z * (U.raw i * (Three.vertical w.val:O)) * direction j) t ξ
  rw [mul_right_comm _ (direction j),mul_assoc z]

lemma wave_raw [Fintype (Γ n)] (z : O) (U : Batch) (i : Fin 8) (ξ : AddChar (Γ n) ℂ) :
    wave (gridMap n) z U.raw i ξ =
      ‖𝔼 w, ξ (gridMap n (z*direction i*U.raw w))‖ := by
  have hh (w : U.I) : ξ (gridMap n (z*direction i*(U.raw w-1))) =
      ξ (gridMap n (z*direction i*U.raw w)) / ξ (gridMap n (z*direction i)) := by
    rw [mul_sub,mul_one,map_sub,AddChar.map_sub_eq_div]
  simp_rw [wave,hh]
  rw [← expect_div,norm_div,AddChar.norm_apply,div_one]

lemma horizontal_expect (m : ℕ) (t : ℝ) (f : ℤ × ℤ → ℂ) :
    (𝔼 w : ↥(baseBox m t), f w.val) =
      𝔼 w ∈ unitIndices (unitRadius m (scaleT t)), f w := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,expect_eq_sum_div_card]
  exact congrArg (fun x : ℂ => x/(baseBox m t).card) (sum_finset_coe f (baseBox m t))

lemma horizontal_shift [Fintype (Γ n)] (hu : FlatMoves U m R) (z : O) (ξ : AddChar (Γ n) ℂ) :
    Slide.plane n m z t ξ ≤
      ‖𝔼 w, ξ (gridMap n (z*((horizontal m t).pair U).raw w))‖ +
      8*R/(unitRadius m (scaleT t)+1:ℝ) := by
  let g (a : ℤ × ℤ) := ξ (gridMap n (z*(unitScale m a:O)))
  let G (i : U.I) (a : ↥(baseBox m t)) :=
    ξ (gridMap n (z*((unitScale m a.val:O)*U.raw i)))
  have bound (i : U.I) :
      ‖(𝔼 w : ↥(baseBox m t), g w.val) - 𝔼 a, G i a‖ ≤
        8*R/(unitRadius m (scaleT t)+1:ℝ) := by
    obtain ⟨h,hi,h₁,h₂⟩ := hu i
    have he (a : ↥(baseBox m t)) : G i a = g (a.val+h) := by
      simp only [G,g,Batch.raw,hi,unitScale_mul,Units.val_mul]
    simp_rw [he]
    rw [horizontal_expect m t g,horizontal_expect m t (fun a => g (a+h))]
    exact unitIndices_shift h h₁ h₂ g (fun _ => (AddChar.norm_apply _ _).le)
  change _ ≤ ‖𝔼 w : ↥(baseBox m t) × U.I, G w.2 w.1‖ + _
  rw [← univ_product_univ,expect_product,expect_comm]
  refine le_trans (norm_le_norm_add_norm_sub' _ _) (add_le_add le_rfl ?_)
  rw [← expect_const (univ_nonempty (α:=U.I)) (𝔼 w : ↥(baseBox m t), _),
    ← expect_sub_distrib]
  exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun i _ => bound i)

end
end Sixteen.Front.Bridge

end

section
-- Visits
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

variable {m n : ℕ} [Fintype (Γ n)] {t θ : ℝ} {U V : Batch} {z : O}

lemma average8 (v : Fin 8 → ℝ) (hv : ∀ j, 0 ≤ v j) (i : Fin 8) :
    v i ≤ 8 * (𝔼 j, v j) := by
  have h : v i ≤ ∑ j, v j := Finset.single_le_sum (f:=v) (fun j _ => hv j) (mem_univ i)
  rw [← Fintype.card_mul_expect] at h
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using h

omit [Fintype (Γ n)] in
lemma one_wave (U : Batch) (z : O) (i : Fin 8) (ξ : Dual (Γ n)) :
    wave (gridMap n) z U.raw i ξ ≤ 8 * U.intensity (gridMap n) z ξ :=
  average8 (fun j => wave (gridMap n) z U.raw j ξ) (fun _ => norm_nonneg _) i

lemma shift_limit (hm : 0 < m) (hθ : 0 < θ) :
    ∀ᶠ t : ℝ in atTop, 8*t^84/(unitRadius m (scaleT t)+1:ℝ) ≤ θ/2 := by
  have h := unitIndexCost_pos hm
  filter_upwards [scaleT_log,(tendsto_pow_atTop (by decide : 16 ≠ 0)).eventually
    (eventually_ge_atTop (32*unitIndexCost m/θ))] with t ht h₁
  have hu : t^100/2 ≤ (unitRadius m (scaleT t)+1:ℝ)*unitIndexCost m :=
    ht.2.1.trans ((div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)).le
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ h
  have hl := mul_le_mul_of_nonneg_left ((div_le_iff₀ hθ).mp h₁)
    (show 0 ≤ t^84 by positivity)
  rw [show 100=84+16 by decide,pow_add] at hu
  linarith only [hl,mul_le_mul_of_nonneg_left hu hθ.le]

lemma sees (hV : FlatMoves V m (t^84))
    (h : 8*t^84/(unitRadius m (scaleT t)+1:ℝ) ≤ θ/2)
    (i : U.I) (w : ↥(Three.series m t)) (j : Fin 8) (ξ : Dual (Γ n))
    (hh : θ ≤ Slide.strand n m t (z*U.raw i*direction j) w.val ξ) :
    θ/16 ≤ ((horizontal m t).pair V).intensity (gridMap n)
      (z * (visits U m t).raw (i,w)) ξ := by
  rw [visits_eq] at hh
  have hu := one_wave ((horizontal m t).pair V) (z*(visits U m t).raw (i,w)) j ξ
  rw [wave_raw] at hu
  have hd := horizontal_shift (t:=t) hV (z*(visits U m t).raw (i,w)*direction j) ξ
  linarith only [h,hh,hu,hd]

def signals (U V : Batch) (n m : ℕ) (z : O) (t : ℝ)
    (a : (visits U m t).I) (ξ : Dual (Γ n)) :=
  ((horizontal m t).pair V).intensity (gridMap n) (z * (visits U m t).raw a) ξ

def indicators (hV : FlatMoves V m (t^84))
    (h : 8*t^84/(unitRadius m (scaleT t)+1:ℝ) ≤ θ/2)
    (f : (visits U m t).I → Dual (Γ n) → ℝ)
    (hr : ∀ i ξ, f i ξ ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ i ξ, θ/16 ≤ signals U V n m z t i ξ → 1/2 ≤ f i ξ) :
    Beacons U m n z t θ :=
  ⟨f,hr,fun i w j ξ hi => hg _ _ (sees hV h i w j ξ hi)⟩

end
end Sixteen.Front.Bridge

end

section
-- Lineset
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Stripe
noncomputable section

open Sixteen.Front.Sieve Project
variable {L : Type} [Fintype L] {k m n N : ℕ} {a B T R : ℝ} {z : O}

def digitSet (u : L → Fin k → O) (i : L) := univ.image (u i)
def arrayHit (u : L → Fin k → O) (f : L → Fin k) := ∑ i, u i (f i)
def noise (u : L → Fin k → O) (ξ : Freq) :=
  ∏ i, (1 + probe (digitSet u i) ξ)

variable {u : L → Fin k → O}

lemma array_free [DecidableEq L] [NeZero k] (h : Function.Injective (arrayHit u))
    {A : L → Finset O} (hA : ∀ i, A i = {0} ∨ A i = digitSet u i) :
    Free A := by
  let g (i : L) := if A i = {0} then u i 0 else 0
  have translate {f : L → O} (hf : f ∈ Fintype.piFinset A) :
      ∃ b : L → Fin k, ∀ i, f i + g i = u i (b i) := by
    have hm := Fintype.mem_piFinset.mp hf
    choose b hb using show ∀ i, ∃ y, f i + g i = u i y from by
      intro i
      have hi := hm i
      unfold g
      split
      next he =>
        rw [he,mem_singleton] at hi
        exact ⟨0,by rw [hi,zero_add]⟩
      next he =>
        rw [(hA i).resolve_left he] at hi
        obtain ⟨j,_,hj⟩ := mem_image.mp hi
        exact ⟨j,by rw [add_zero,hj]⟩
    exact ⟨b,hb⟩
  intro x hx y hy he
  obtain ⟨b,hb⟩ := translate hx
  obtain ⟨c,hc⟩ := translate hy
  have he' : b = c := by
    apply h
    unfold arrayHit
    simp_rw [← hb,← hc,sum_add_distrib,he]
  funext i
  rw [he'] at hb
  exact add_right_cancel ((hb i).trans (hc i).symm)

lemma small_stack [DecidableEq L] {A : L → Finset O}
    (hA : ∀ i, A i = {0} ∨ A i = digitSet u i) (hp : 0 ≤ B)
    (hu : ∀ i x, ‖emb (u i x)‖ ≤ B) :
    ∀ x ∈ stack A, ‖emb x‖ ≤ (Fintype.card L:ℝ)*B := by
  intro x hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  have he₀ : emb (0:O) = 0 := by ext v; simp [emb]
  have he (s : Finset L) : emb (∑ i ∈ s, f i) = ∑ i ∈ s, emb (f i) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty,he₀]
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,emb_add,ih]
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => B) ?_).trans_eq
  · simp
  intro i _
  have hi := Fintype.mem_piFinset.mp hf i
  rcases hA i with he|he <;> rw [he] at hi
  · rwa [mem_singleton.mp hi,he₀,norm_zero]
  obtain ⟨y,_,hy⟩ := mem_image.mp hi
  exact hy ▸ hu i y

lemma admits [NeZero k] (h : Function.Injective (arrayHit u))
    (hp : 0 ≤ B) (hu : ∀ i x, ‖emb (u i x)‖ ≤ B) :
    Admits (fun A => ∀ x ∈ A, ‖emb x‖ ≤ (Fintype.card L:ℝ)*B)
      (2^Fintype.card L) (noise u) := by
  classical
  let Q (i : L) (A : Finset O) := A = {0} ∨ A = digitSet u i
  have h₁ (i : L) : Admits (Q i) (1+1) (fun ξ => 1+probe (digitSet u i) ξ) :=
    (Admits.one (Or.inl rfl)).add (Admits.basic (Or.inr rfl))
  have h₂ := Admits.product (P:=fun A => ∀ x ∈ A, ‖emb x‖ ≤ (Fintype.card L:ℝ)*B)
    h₁ (fun i ξ => add_nonneg zero_le_one (probe_nn _ _))
    (fun V hV => ⟨array_free h hV,small_stack hV hp hu⟩)
  rw [prod_const,card_univ,one_add_one_eq_two] at h₂
  exact h₂

end
end Sixteen.Front.Bridge.Stripe

end

section
-- LineNoise
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Stripe
noncomputable section

open Sixteen.Front.Sieve Project
variable {L : Type} [Fintype L] {k m n N : ℕ} {a B T R : ℝ} {z : O}

variable {u : L → Fin k → O} {x : ℝ}

lemma row_injective (hu : Function.Injective (arrayHit u)) (i : L) :
    Function.Injective (u i) := by
  classical
  intro x y h
  let f (j : L) := if j = i then y else x
  have he : arrayHit u (fun _ => x) = arrayHit u f := by
    refine sum_congr rfl fun j _ => ?_
    unfold f
    split
    · subst j; exact h
    rfl
  simpa [f] using congrFun (hu he) i

lemma row_average (hu : Function.Injective (arrayHit u)) (i : L) (ξ : Freq) :
    amp (digitSet u i) ξ = 𝔼 x, ξ (u i x) := by
  rw [amp,digitSet,expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    sum_image (row_injective hu i).injOn,card_image_of_injective _ (row_injective hu i),card_univ]

lemma row_size (hu : Function.Injective (arrayHit u)) (i : L) :
    (digitSet u i).card = k := by
  rw [digitSet,card_image_of_injective _ (row_injective hu i),card_univ,Fintype.card_fin]

lemma weight_step (ha : 0 < a) (ha' : a ≤ 1) (hk : 1 ≤ (k:ℝ))
    (h : log 2 + 2*log (2/a) ≤ (a/4)*log k)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    log 2 + (x-3*a/4)*log k ≤ log (1+k*x^2) := by
  have hl := log_nonneg hk
  have hi : 0 ≤ log (2/a) := log_nonneg ((one_le_div ha).mpr (by linarith))
  rcases le_total x (a/2) with le|le
  · have hr := mul_le_mul_of_nonneg_right le hl
    exact le_trans (by linarith only [h,hr,hi]) (log_nonneg
      (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ k*x^2)))
  have hk' := zero_lt_one.trans_le hk
  have hx₀ : 0 < x := by linarith
  have hc : 0 < (k:ℝ)*x^2 := by positivity
  have hb := log_le_log (by positivity : 0 < a/2) le
  have hg : log (2/a) = -log (a/2) := by rw [← log_inv,inv_div]
  have hd := log_le_log hc (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 from zero_le_one))
  rw [log_mul hk'.ne' (by positivity),log_pow] at hd
  push_cast at hd
  linarith only [hg,h,hd,hb,mul_le_of_le_one_right hl hx',mul_nonneg ha.le hl]

lemma weight_rise (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ (k:ℝ) ∧ log 2 + 2*log (2/a) ≤ (a/4)*log k := by
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 1)).and
    (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < a/4)).eventually (eventually_ge_atTop _))

end
end Sixteen.Front.Bridge.Stripe

end

section
-- LineCharge
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Stripe
noncomputable section

open Sixteen.Front.Sieve Project High
variable {L : Type} [Fintype L] {k m n N : ℕ} {a B T R : ℝ} {z : O}

variable {u : L → Fin k → O}

def high (u : L → Fin k → O) (ξ : Freq) := ‖𝔼 p : L × Fin k, ξ (u p.1 p.2)‖

lemma rows (hu : Function.Injective (arrayHit u)) (ξ : Freq) :
    high u ξ ≤ 𝔼 i, ‖amp (digitSet u i) ξ‖ := by
  unfold high
  rw [← univ_product_univ,expect_product]
  simp_rw [row_average hu]
  exact RCLike.norm_expect_le (K:=ℂ)

lemma noise_charge [Nonempty L] [NeZero k] (ha : 0 < a) (ha' : a ≤ 1) (hk : 1 ≤ (k:ℝ))
    (h : log 2 + 2*log (2/a) ≤ (a/4)*log k)
    (hu : Function.Injective (arrayHit u)) (ξ : Freq) (hn : ∀ x, ‖ξ x‖ = 1) (hx : a ≤ high u ξ) :
    2^Fintype.card L * exp ((a/4)*log k*Fintype.card L) ≤ noise u ξ := by
  have hp (i : L) : 0 < 1 + probe (digitSet u i) ξ := add_pos_of_pos_of_nonneg one_pos (probe_nn _ _)
  have hb : 0 < noise u ξ := prod_pos fun i _ => hp i
  rw [← log_le_log_iff (by positivity) hb,log_mul (by positivity) (exp_pos _).ne',
      log_pow,log_exp,noise,log_prod (fun i _ => (hp i).ne')]
  let v (i : L) := ‖amp (digitSet u i) ξ‖
  have h₁ (i : L) : v i ≤ 1 := by
    unfold v
    rw [row_average hu]
    exact (RCLike.norm_expect_le (K:=ℂ)).trans
      (expect_le univ_nonempty fun _ _ => (hn _).le)
  have h₂ := sum_le_sum (s:=univ) fun i _ =>
    weight_step ha ha' hk h (norm_nonneg _) (h₁ i)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,
    sum_sub_distrib] at h₂
  have h₃ : a ≤ 𝔼 i, v i := hx.trans (rows hu ξ)
  rw [Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity)] at h₃
  simp only [probe,row_size hu]
  refine le_trans ?_ h₂
  linarith only [mul_le_mul_of_nonneg_right h₃ (log_nonneg hk)]

lemma count_high [Nonempty L] [NeZero k] [Fintype (Γ n)] (ha : 0 < a) (ha' : a ≤ 1)
    (hk : 1 ≤ (k:ℝ)) (h : log 2 + 2*log (2/a) ≤ (a/4)*log k)
    (hu : Function.Injective (arrayHit u))
    (hp : 0 ≤ B) (hw : ∀ i x, ‖emb (u i x)‖ ≤ B)
    (hi : ∀ W : Finset O, (∀ x ∈ W, ‖emb x‖ ≤ (Fintype.card L:ℝ)*B) →
      Set.InjOn (fun x => gridMap n (z*x)) (W:Set O))
    (s : Finset (Dual (Γ n))) (hs : ∀ ξ ∈ s, a ≤ high u (pull (gridMap n) z ξ)) :
    s.card * exp ((a/4)*log k*Fintype.card L) ≤ Fintype.card (Dual (Γ n)) := by
  have hm := (admits hu hp hw).mass (gridMap n) z s
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Dual (Γ n))))
    (fun W hW => probe_total W _ _ (hi W hW) _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^Fintype.card L by positivity)
  refine le_trans ?_ hm
  have he := sum_le_sum fun ξ hξ => noise_charge ha ha' hk h hu _ (pull_unit _ _ _) (hs ξ hξ)
  rw [sum_const,nsmul_eq_mul,mul_left_comm] at he
  exact he

end
end Sixteen.Front.Bridge.Stripe

end

section
-- LineMeasure
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Stripe
noncomputable section

open Sixteen.Front.Sieve Project High
variable {L : Type} [Fintype L] {k m n N : ℕ} {a B T R : ℝ} {z : O}

lemma grid_law (hz : z ≠ 0)
    (hh : geoConst K * (‖emb z‖*(B+B)) < n)
    {W : Finset O} (hw : ∀ x ∈ W, ‖emb x‖ ≤ B) :
    Set.InjOn (fun x => gridMap n (z*x)) (W:Set O) := by
  intro x hx y hy he
  apply mul_left_cancel₀ hz
  apply gridMap_eq_of_ht _ he
  refine (ht_le_norm_emb _).trans_lt (lt_of_le_of_lt ?_ hh)
  rw [← mul_sub,emb_mul,emb_sub]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (hw x hx) (hw y hy))) (norm_nonneg _))) (geoConst_pos _).le

def digits [Nonempty L] [NeZero k] (u : L → Fin k → Oˣ) : Batch where
  I := L × Fin k
  u p := u p.1 p.2

variable [Nonempty L] [NeZero k] {u : L → Fin k → Oˣ} [Fintype (Γ n)]

def setAt (n : ℕ) [Fintype (Γ n)] (u : L → Fin k → Oˣ) (a : ℝ) (z : O) :=
  univ.filter fun ξ =>
    a ≤ high (fun i x => (u i x:O)) (pull (gridMap n) z ξ)

lemma sup (u : L → Fin k → Oˣ) (z : O) (a : ℝ) :
    spectrum (digits u).u a (gridMap n) z ⊆ univ.biUnion
      (fun j => setAt n u a (z * direction j)) := by
  intro ξ hξ
  have he : a ≤ 𝔼 i, wave (gridMap n) z (digits u).raw i ξ :=
    (mem_filter.mp hξ).2
  obtain ⟨j,hj,h⟩ := exists_le_of_le_expect univ_nonempty he
  rw [wave_raw] at h
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩

set_option maxHeartbeats 500000 in
lemma eight (ha : 0 < a) (ha' : a ≤ 1)
    (hk : 1 ≤ (k:ℝ)) (h : log 2 + 2*log (2/a) ≤ (a/4)*log k)
    (hu : Function.Injective (arrayHit (fun i x => (u i x:O))))
    (hp : 0 ≤ B) (hw : ∀ i x, ‖emb (u i x:O)‖ ≤ B)
    (hh : ∀ j, geoConst K * (‖emb (direction j)‖*
      (Fintype.card L*B+Fintype.card L*B)) < n) :
    (spectrum (digits u).u a (gridMap n) 1).card *
      exp ((a/4)*log k*Fintype.card L) ≤ 8*Fintype.card (Dual (Γ n)) := by
  have hs := sup (n:=n) u 1 a
  simp only [one_mul] at hs
  have hc := (card_le_card hs).trans card_biUnion_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (exp_pos _).le).trans ?_
  rw [Nat.cast_sum,sum_mul]
  refine le_trans (sum_le_sum (g:=fun _ => (Fintype.card (Dual (Γ n)):ℝ)) ?_) ?_
  · intro j _
    have hz : direction j ≠ 0 := (roots_units j).ne_zero
    exact count_high ha ha' hk h hu hp hw
      (fun _ hW => grid_law hz (hh j) hW) _ fun ξ hξ => (mem_filter.mp hξ).2
  simp

end
end Sixteen.Front.Bridge.Stripe

end

section
-- LinePick
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Stripe
noncomputable section

open Sixteen.Front.Sieve Project High
variable {L : Type} [Fintype L] {k m n N : ℕ} {a B T R : ℝ} {z : O}

def count (k : ℕ) (T : ℝ) := ⌊T/(4*log k)⌋₊

lemma count_limit (hk : 1 < k) : Tendsto (count k) atTop atTop := by
  have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk)
  exact tendsto_nat_floor_atTop.comp
    (tendsto_id.atTop_div_const (by positivity : (0:ℝ) < 4*log k))

lemma count_size (hk : 1 < k) (h : 8*log k ≤ T) :
    T/8 ≤ count k T * log k ∧ count k T * log k ≤ T/4 := by
  have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk)
  have ht : 0 ≤ T := (by positivity : (0:ℝ) ≤ 8*log k).trans h
  have hp : 0 < 4*log k := by positivity
  have hi : (count k T:ℝ) ≤ T/(4*log k) := Nat.floor_le (by positivity)
  have hx : T/(4*log k) < (count k T:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · linarith only [h,(div_lt_iff₀ hp).mp hx]
  linarith only [(le_div_iff₀ hp).mp hi]

lemma count_weight (hk : 1 < k) (h : 8*log k ≤ T) :
    (k:ℝ)^((1+(1:ℝ)/2)*count k T:ℝ) ≤ exp (T/2) := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [rpow_def_of_pos hp,exp_le_exp]
  have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk)
  linarith only [(count_size hk h).2,h,hl]

lemma count_room (hk : 1 < k) (C : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      C*count k T ≤ T^2 ∧
      ∀ j, geoConst K * (‖emb (direction j)‖*
        (((4*count k T:ℕ):ℝ)*exp (T/2)+((4*count k T:ℕ):ℝ)*exp (T/2))) < exp T := by
  have hl := log_pos (show (1:ℝ) < k by exact_mod_cast hk)
  have h (j : Fin 8) := eventually_beats_line (by norm_num : (0:ℝ) < 1/2)
    (2*geoConst K*‖emb (direction j)‖/log k)
  filter_upwards [eventually_all.mpr h,eventually_ge_atTop (8*log k),
    eventually_ge_atTop (C/log k)] with T h₁ h₂ h₃
  have ht : 0 ≤ T := (by positivity : (0:ℝ) ≤ 8*log k).trans h₂
  have hn := (count_size hk h₂).2
  constructor
  · have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp h₃)
      (Nat.cast_nonneg (α:=ℝ) (count k T))
    linarith only [hu,mul_le_mul_of_nonneg_right hn ht,sq_nonneg T]
  intro j
  have h₀ := h₁ j
  rw [div_mul_eq_mul_div,div_lt_iff₀ hl] at h₀
  have hp := geoConst_pos K
  have hv : geoConst K * ‖emb (direction j)‖ * (8*count k T) < exp (T/2) := by
    apply lt_of_mul_lt_mul_right _ hl.le
    rw [show (1:ℝ)/2*T = T/2 by ring] at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_left hn
      (mul_nonneg hp.le (norm_nonneg (emb (direction j))))]
  push_cast
  refine lt_of_eq_of_lt (by ring) ((mul_lt_mul_of_pos_right hv (exp_pos (T/2))).trans_eq ?_)
  rw [← exp_add,add_halves]

end
end Sixteen.Front.Bridge.Stripe

end

section
-- LineBatch
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Stripe
noncomputable section

open Sixteen.Front.Sieve Project High
variable {L : Type} [Fintype L] {k m n N : ℕ} {a B T R : ℝ} {z : O}

def Efficient (U : Batch) (a T : ℝ) :=
  ∀ n : ℕ, ∀ [Fintype (Γ n)], exp T ≤ n →
    Compression (Project.frame n U 1 a) (exp (-(a/16)*T))

lemma group_charge {c r T U r₀ : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (ht : log 8 ≤ r₀*T)
    (hu : 2*r₀*T ≤ U) (hh : c * exp U ≤ 8*r) : c ≤ exp (-r₀*T)*r := by
  have h₁ : 8*exp (r₀*T) ≤ exp U := by
    rw [← exp_log (by norm_num : (0:ℝ) < 8),← exp_add,exp_le_exp]
    linarith only [ht,hu]
  rw [neg_mul,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc,hh]

lemma active {k : ℕ} [NeZero k] (ha : 0 < a) (ha' : a ≤ 1) (hk : 1 < k)
    (h : log 2 + 2*log (2/a) ≤ (a/4)*log k)
    (ht : 8*log k ≤ T) (hl : log 8 ≤ a/16*T)
    (u : Fin (4*count k T) → Fin k → Oˣ)
    (hu : Function.Injective (arrayHit (fun i x => (u i x:O))))
    (hw : ∀ i x, ‖emb (u i x:O)‖ ≤ exp (T/2))
    (hh : ∀ j, geoConst K * (‖emb (direction j)‖*
      (((4*count k T:ℕ):ℝ)*exp (T/2)+((4*count k T:ℕ):ℝ)*exp (T/2))) < exp T)
    [Nonempty (Fin (4*count k T))] :
    Efficient (digits u) a T := by
  intro n inst hn
  have hm := eight (n:=n) ha ha' (by exact_mod_cast hk.le) h hu (exp_pos _).le hw
    (fun i => by rw [Fintype.card_fin];exact (hh i).trans_le hn)
  apply mask_compress (exp_pos _)
  refine group_charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ?_ hm
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (count_size hk ht).1 ha.le]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 750000 in
theorem sample (hm : 0 < m) (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∃ V : Batch, V.safe m (T/2) ∧
      FlatMoves V m (T^2) ∧ Efficient V a T := by
  obtain ⟨k,⟨C,hC,hW⟩,⟨_,h⟩,hk⟩ :=
    ((wedge_geometry hm (show (0:ℝ) < 1 by norm_num)).and
      ((weight_rise ha ha').and (eventually_gt_atTop 1))).exists
  let _ : NeZero k := ⟨by omega⟩
  filter_upwards [(count_limit hk).eventually (hW.and (eventually_gt_atTop 0)),
    count_room hk C,eventually_ge_atTop (8*log k),
    (tendsto_id.const_mul_atTop (by positivity : 0 < a/16)).eventually
      (eventually_ge_atTop (log 8))] with T h₀ h₁ h₂ h₃
  let N := count k T
  obtain ⟨⟨g,hg,hg',hi⟩,hn⟩ := h₀
  let _ : Nonempty (Fin (4*count k T)) := Fin.pos_iff_nonempty.mp (Nat.mul_pos (by decide) hn)
  let u := fun (i : Fin (4*N)) (x : Fin k) => unitScale m (g i x)
  have hw (i x) : ‖emb (u i x:O)‖ ≤ exp (T/2) :=
    (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun v =>
      (unitScale_emb_le_cubicHeight m (g i x) v).trans ((hg' i x).trans (count_weight hk h₂))
  have hu : Function.Injective (arrayHit (fun i x => (u i x:O))) := by
    have hh := hi (fun _ => 1) (fun _ => rfl)
    simpa only [Function.Injective,arrayHit,u,one_mul] using hh
  refine ⟨digits u,?_,?_,active ha ha' hk h h₂ h₃ u hu hw h₁.2⟩
  · rintro ⟨i,x⟩
    exact ⟨unitScale_frozen _ _,hw i x⟩
  rintro ⟨i,x⟩
  exact ⟨g i x,rfl,(hg i x).1.trans h₁.1,(hg i x).2.trans h₁.1⟩

end
end Sixteen.Front.Bridge.Stripe

end

section
-- LineSpace
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Stripe
noncomputable section

open Sixteen.Front.Sieve Project High
variable {L : Type} [Fintype L] {k m n N : ℕ} {a B T R : ℝ} {z : O}

lemma shift_power (m l : ℕ) :
    unitScale m (1,0)^l = unitScale m (l,0) := by
  induction l with
  | zero => rw [pow_zero,Nat.cast_zero];exact (unitScale_zero m).symm
  | succ j h => rw [pow_succ,h,← unitScale_mul];simp

theorem gap_sample (hm : 0 < m) (N : ℕ) [NeZero N] :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ S : Batch, S.safe m (C*T) ∧ FlatMoves S m (C*T) ∧
        Spaced S T ∧ Fintype.card S.I = N := by
  let u := unitScale m (1,0)
  let a := |unitLog embedO u|
  let b := ‖emb (u:O)‖
  have ha : 0 < a := by
    change 0 < |uLog₁ m (1,0)|
    rw [uLog₁_eq,abs_pos]
    simp [hm.ne',logAlpha_ne_zero]
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨N*(1/a+1)*(b+1)+1,by positivity,?_⟩
  intro T hT
  let k := ⌊T/a⌋₊+1
  have ht : 0 < T := by linarith
  have hl : T < (k:ℝ)*a := (div_lt_iff₀ ha).mp (by
    simpa [k] using Nat.lt_floor_add_one (T/a))
  have hk : (k:ℝ) ≤ (1/a+1)*T := by
    rw [show (k:ℝ) = ↑⌊T/a⌋₊ + (1:ℝ) by simp [k]]
    have he := add_le_add (Nat.floor_le (show 0 ≤ T/a by positivity)) hT
    exact he.trans_eq (by ring)
  have h₁ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) N)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hb
  have h₃ : 0 ≤ (N:ℝ)*k := by positivity
  have h₄ := mul_nonneg h₃ hb
  refine ⟨powers u k N,(powers_safe (unitScale_frozen _ _) k N).mono ?_,?_,
    powers_spaced hl _,Fintype.card_fin _⟩
  · change (N:ℝ)*k*b ≤ _
    linarith only [h₁,h₂,ht,h₃]
  intro i
  let j : Fin N := i
  refine ⟨(↑(j.val*k),0),shift_power m _,?_,?_⟩
  · rw [Int.cast_natCast,Nat.cast_mul,abs_of_nonneg (by positivity)]
    have hn : (j.val:ℝ) ≤ N := Nat.cast_le.mpr j.isLt.le
    linarith only [h₁,h₂,ht,h₄,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) k)]
  · simp only [Int.cast_zero,abs_zero]
    positivity

end
end Sixteen.Front.Bridge.Stripe

end
