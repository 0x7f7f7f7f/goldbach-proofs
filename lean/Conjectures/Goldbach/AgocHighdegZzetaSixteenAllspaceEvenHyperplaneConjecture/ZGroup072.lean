import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup071

-- SPDX-License-Identifier: Apache-2.0

section
-- Zoom
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

/-- The logarithmic scale for the unit simplex and the padding of its Fourier grid. -/
structure Zoom where
  β : ℝ
  pos : 0 < β
  tiny : β ≤ 1/10000000000

namespace Zoom
variable (s : Zoom)

def δ := s.β/2000
def γ := s.β/20
def ρ := s.δ/100
def time (t : ℝ) := t^100 / (1+14*s.δ)
def width (v t : ℝ) := exp ((1+v*s.δ)*s.time t)
def H (t : ℝ) := ⌈s.width 10 t⌉₊
def B (t : ℝ) := ⌈s.width 11 t⌉₊
def widthCap (t : ℝ) := s.width 6 t

lemma dp : 0 < s.δ := div_pos s.pos (by norm_num)
lemma gp : 0 < s.γ := div_pos s.pos (by norm_num)
lemma rp : 0 < s.ρ := div_pos s.dp (by norm_num)
lemma gamma : s.γ ≤ s.β/10 := by unfold γ; linarith [s.pos]
lemma delta : s.δ ≤ s.β/1000 := by unfold δ; linarith [s.pos]
lemma dt : s.δ ≤ 1/1000000 := by linarith [s.delta,s.tiny]
lemma rt : s.ρ ≤ 1/1000000 := by unfold ρ; linarith [s.dt]
lemma gt : s.γ ≤ 1/10000 := by linarith [s.gamma,s.tiny]
lemma limit : Tendsto s.time atTop atTop := by
  have := s.dp
  exact (tendsto_pow_atTop (by decide : 100 ≠ 0)).atTop_div_const (by positivity)

lemma clock (t : ℝ) : (1+14*s.δ)*s.time t = t^100 := by
  have := s.dp
  exact mul_div_cancel₀ _ (by positivity)
lemma raw (t : ℝ) : s.width 14 t = exp (t^100) := by rw [width,s.clock]
lemma tp (t : ℝ) : 0 ≤ s.time t := by
  have := s.dp
  unfold time
  positivity
lemma positive (v t : ℝ) : 0 < s.width v t := exp_pos _
lemma compare {u v : ℝ} (h : u ≤ v) (t : ℝ) : s.width u t ≤ s.width v t :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_right h s.dp.le]) (s.tp t))
lemma unit {v : ℝ} (h : 0 ≤ v) (t : ℝ) : 1 ≤ s.width v t :=
  one_le_exp_iff.mpr (mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg h s.dp.le)) (s.tp t))

set_option maxRecDepth 4096 in
lemma beats {u v : ℝ} (h : u < v) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C*s.width u t ≤ s.width v t := by
  have hp := mul_pos (sub_pos.mpr h) s.dp
  filter_upwards [(tendsto_exp_atTop.comp (s.limit.const_mul_atTop hp)).eventually
    (eventually_ge_atTop C)] with t ht
  refine (mul_le_mul_of_nonneg_right ht (s.positive u t).le).trans_eq ?_
  simp only [Function.comp_apply,width,← exp_add]
  apply congrArg Real.exp
  ring

lemma scale :
    ∀ᶠ t : ℝ in atTop, 64*s.width 13 t ≤ scaleT t ∧
      (scaleT t:ℝ) ≤ s.width 14 t ∧ scale_ok (scaleT t) (s.time t) ∧
      s.width 10 t ≤ s.H t ∧ s.width 11 t ≤ s.B t ∧
      (s.H t:ℝ) ≤ 2*s.width 10 t ∧ (s.B t:ℝ) ≤ 2*s.width 11 t := by
  filter_upwards [s.beats (show (13:ℝ)<14 by norm_num) 65,
    s.beats (show (14:ℝ)<15 by norm_num) 8] with t h h'
  have hi : (scaleT t:ℝ) ≤ s.width 14 t := by
    rw [s.raw];exact Nat.floor_le (exp_pos _).le
  have hv : 64*s.width 13 t ≤ scaleT t := by
    have hl : s.width 14 t < scaleT t + (1:ℝ) := by rw [s.raw]; exact Nat.lt_floor_add_one _
    linarith only [hl,h,s.unit (show (0:ℝ)≤13 by norm_num) t]
  refine ⟨hv,hi,⟨?_,?_⟩,Nat.le_ceil _,Nat.le_ceil _,?_,?_⟩
  · have hT := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<64) (s.positive 13 t)) hv
    have hb : 8*(scaleT t:ℝ) ≤ s.width 15 t := by linarith
    have hg := (log_le_iff_le_exp (by positivity : (0:ℝ)<8*scaleT t)).mpr hb
    have hδ := mul_le_mul_of_nonneg_right s.dt (s.tp t)
    unfold clockT
    linarith only [hg,hδ,s.tp t]
  · have hT := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<64) (s.positive 13 t)) hv
    apply (le_log_iff_exp_le (by positivity : (0:ℝ)<8*scaleT t)).mpr
    have hu : exp (s.time t) ≤ s.width 13 t := by
      simpa only [width,zero_mul,add_zero,one_mul] using
        s.compare (show (0:ℝ) ≤ 13 by norm_num) t
    linarith only [hu,hv,s.positive 13 t]
  · exact (Nat.ceil_lt_add_one (s.positive 10 t).le).le.trans
      (by linarith [s.unit (show (0:ℝ)≤10 by norm_num) t])
  · exact (Nat.ceil_lt_add_one (s.positive 11 t).le).le.trans
      (by linarith [s.unit (show (0:ℝ)≤11 by norm_num) t])

end Zoom

end
end Sixteen.Front.Bridge

end

section
-- Ranges
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace Zoom
variable (s : Zoom) {m n : ℕ} {ε t R : ℝ} {z : O} {U V : Batch}

def top (t : ℝ) := (1+4*s.δ)*s.time t

lemma top_nonneg (t : ℝ) : 0 ≤ s.top t :=
  mul_nonneg (by linarith [s.dp]) (s.tp _)

lemma grid : ∀ᶠ t : ℝ in atTop, ∀ {n : ℕ} {ε : ℝ}, 0 < ε → ε ≤ 1 →
    (1+ε/2)*gridSide Angles.portion (scaleT t) < n →
    (n:ℝ) ≤ (1+ε)*gridSide Angles.portion (scaleT t) →
    s.width 13 t ≤ gridSide Angles.portion (scaleT t) ∧
    s.width 12 t ≤ n ∧ (n:ℝ) ≤ s.width 16 t := by
  filter_upwards [s.scale,scaleT_atTop.eventually (gridSide_bounds Angles.portion_pos)]
    with t h hh n ε he he' hl hu
  have h₀ := hh.2.1
  have h₁ := hh.2.2
  change 4*(1/128:ℝ)*scaleT t ≤ gridSide Angles.portion (scaleT t) at h₀
  change (gridSide Angles.portion (scaleT t):ℝ) ≤ 1/128*(8*scaleT t) at h₁
  have hs : s.width 13 t ≤ gridSide Angles.portion (scaleT t) := by
    linarith only [h₀,h.1,s.positive 13 t]
  refine ⟨hs,(s.compare (by norm_num : (12:ℝ) ≤ 13) t).trans (hs.trans ?_),?_⟩
  · exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)).trans hl.le
  · refine hu.trans ((mul_le_mul (by linarith : 1+ε ≤ 2) h₁
      (Nat.cast_nonneg _) (by norm_num)).trans ?_)
    linarith only [s.compare (by norm_num : (14:ℝ) ≤ 16) t,h.2.1,
      Nat.cast_nonneg (α:=ℝ) (scaleT t)]

lemma fits (z : O) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ {h m : ℕ} {U : Batch}, s.width 13 t ≤ h →
      U.safe m (s.top t) → Fits z m h ε U.raw := by
  obtain ⟨C,hc⟩ := (Set.finite_range (Sixteen.Front.near z)).bddAbove
  have hp := geoConst_pos K
  filter_upwards [s.beats (show (4:ℝ) < 13 by norm_num) (geoConst K*(C*2)/(ε/2))]
    with t hv h m U hh hU
  refine ⟨fun i => (U.u i).isUnit,fun i => ((coneE_mem _ _).mp (hU i).1).2,?_⟩
  intro v i x
  have hw : ‖emb (U.raw x - 1)‖ ≤ 2*s.width 4 t := by
    rw [emb_sub,emb_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,two_mul]
    exact add_le_add (hU x).2 (s.unit (by norm_num) _)
  refine (ht_le_norm_emb _).trans ?_
  rw [shift,emb_mul]
  have hC := hc (Set.mem_range_self (v,i))
  have hcn := (norm_nonneg _).trans hC
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hC hw (norm_nonneg _) hcn)) hp.le).trans ?_
  rw [div_mul_eq_mul_div] at hv
  linarith only [(div_le_iff₀' (by positivity : 0 < ε/2)).mp (hv.trans hh)]

def Licensed (t R : ℝ) (n m : ℕ) [Fintype (Γ n)] (z : O) (U : Batch) :=
    Atlas U n (s.H t) z m s.β s.δ s.γ R (s.time t) ∧
    SparseRationals U (gridMap n) z (s.time t) R (midH (scaleT t))

theorem license (hR : 0 < R) (hz : z ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ {n m : ℕ} [Fintype (Γ n)] {U V : Batch},
      s.width 12 t ≤ n → (n:ℝ) ≤ s.width 16 t →
      Rich V m s.γ s.δ R (s.time t) → U.Covers V m (s.δ*s.time t) →
      s.Licensed t R n m z U := by
  filter_upwards [s.scale,s.limit.eventually (atlas_eventually s.pos s.tiny s.dp s.delta hR hz),
    s.limit.eventually (seen_count hz s.dp s.dt hR)] with t h hw hr n m inst U V hn hn' hv hu
  have hh : exp (9/10*s.time t) ≤ midH (scaleT t) :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2.2.1.2 (by norm_num))).trans (Nat.le_ceil _)
  exact ⟨(hw n (s.H t) h.2.2.2.1 hn hn').2 s.gp.le s.gamma hv.1 hu,
    hr _ hh s.gp.le s.gt hv hu (gridMap n)⟩

end Zoom

end
end Sixteen.Front.Bridge

end

section
-- Sample
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Slide (rootsBox thin)
namespace Zoom
variable (s : Zoom) {m n : ℕ} {t R : ℝ} {U V W : Batch}

def allowance (t : ℝ) := s.δ*s.time t/2

lemma allowance_nn (t : ℝ) : 0 ≤ s.allowance t :=
  div_nonneg (mul_nonneg s.dp.le (s.tp t)) (by norm_num)

lemma allowance_limit : Tendsto s.allowance atTop atTop :=
  (s.limit.const_mul_atTop s.dp).atTop_div_const (by norm_num)

lemma cover_radius (t : ℝ) : s.ρ*t^100 ≤ s.allowance t := by
  have h : s.ρ*(1+14*s.δ) ≤ s.δ/2 := by
    unfold ρ
    linarith only [mul_le_mul_of_nonneg_left s.dt s.dp.le,s.dp]
  rw [← s.clock t,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (s.tp t)).trans_eq (by unfold allowance;ring)

lemma compact (t : ℝ) :
    (1+2*s.δ)*s.time t + s.allowance t ≤ (1-6*s.ρ)*t^100 := by
  have h : 1+2*s.δ + s.δ/2 ≤ (1-6*s.ρ)*(1+14*s.δ) := by
    unfold ρ
    linarith only [mul_le_mul_of_nonneg_left s.dt s.dp.le,s.dp]
  rw [← s.clock t,← mul_assoc]
  exact le_trans (le_of_eq (by unfold allowance;ring))
    (mul_le_mul_of_nonneg_right h (s.tp t))

lemma inside (hv : Rich V m s.γ s.δ R (s.time t)) (hw : W.safe m (s.allowance t)) :
    thin m s.ρ t (V.pair W) :=
  (hv.1.1.1.pair hw).mono (s.compact t)

lemma linked (hu : (rootsBox m t).safe m (s.ρ*t^100))
    (hw : W.safe m (s.allowance t)) (V : Batch) :
    ((rootsBox m t).pair (V.pair W)).Covers V m (s.δ*s.time t) :=
  ((Batch.Covers.right (V.pair W) hu).trans (Batch.Covers.left V hw)).mono
    (by have h := s.cover_radius t;unfold allowance at *; linarith)

lemma valid (hu : (rootsBox m t).safe m (s.ρ*t^100))
    (hv : Rich V m s.γ s.δ R (s.time t)) (hw : W.safe m (s.allowance t)) :
    ((rootsBox m t).pair (V.pair W)).safe m (s.top t) := by
  refine (hu.pair (hv.1.1.1.pair hw)).mono ?_
  have h := s.cover_radius t
  unfold allowance at h
  unfold top allowance
  linarith only [h,mul_nonneg s.dp.le (s.tp t)]

set_option maxRecDepth 4096 in
lemma rational_index (z : O) (m : ℕ) (hm : 0 < m) :
    ∃ (R : ℝ) (k : ℕ), 1 ≤ R ∧
      Closeout k (stamp R z) (Geometry.cutoff (frozenLevel m)) ∧
      ∀ᶠ t : ℝ in atTop, ∃ V, Rich V m s.γ s.δ R (s.time t) := by
  obtain ⟨R,hr,h⟩ := Patch.rich hm s.gp s.dp (by linarith [s.dt])
  have hu : 0 < Geometry.cutoff (frozenLevel m) :=
    div_pos (pow_pos (Geometry.allowance_pos (frozenLevel_ne _)) 2) (by norm_num)
  obtain ⟨k,hk⟩ := Arcs.closeout (stamp R z) hu
  exact ⟨R,k,hr,hk,s.limit.eventually h⟩

end Zoom

end
end Sixteen.Front.Bridge

end

section
-- Refinement
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open Angles (Flat central)
open Seats
open Slide (rootsBox calm)
namespace ProductData

variable (p : ProductData) (s : Zoom) {m k n T : ℕ} {z : O}
  {θ K₀ ε η t R : ℝ} {J : Ideal O}

def waste := p.d / 1000
lemma waste_pos : 0 < p.waste := div_pos p.gap.pos (by norm_num)

def refined (z : O) (m : ℕ) (θ K₀ : ℝ) (k : ℕ) (R ε t : ℝ) :=
  let J := surround (frozenLevel m) k
  ∀ (q : Flat m z ε p.center (scaleT t)), central q → seated q →
  ∀ g : Grid q, let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  calm q g.n s.ρ θ p.waste K₀ →
  ∀ [Fintype (O ⧸ J)] (π₀ : Γ g.n →+ (O ⧸ J)), Chart (gridMap g.n) π₀ →
  ∀ V, Rich V m s.γ s.δ R (s.time t) →
  ∃ W : Batch, W.safe m (s.allowance t) ∧
    let μ := (rootsBox m t).pair (V.pair W)
    s.Licensed t R g.n m z μ → ∀ i, 0 < mass (q.F g.n) i →
      Paid q (Fixed.inside _ k) π₀ p.α p.d p.σ μ i

def Refinement (z : O) (m : ℕ) (θ K₀ : ℝ) :=
  ∀ (k : ℕ) (R : ℝ), 0 < R → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/100000 →
    ∀ᶠ t : ℝ in atTop, Sixteen.Aux.Good t → p.refined s z m θ K₀ k R ε t

def CalmAt (z : O) (m : ℕ) (θ K₀ ε t : ℝ) :=
    ∀ (q : Flat m z ε p.center (scaleT t)), central q → seated q → ∀ g : Grid q,
      let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
      calm q g.n s.ρ θ p.waste K₀

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem trials (hz : z ≠ 0) (hm : 0 < m) (hs : s.β ≤ p.σ)
    (hp : p.Refinement s z m θ K₀)
    (hc : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/100000 →
      ∀ᶠ t in atTop, Sixteen.Aux.Good t → p.CalmAt s z m θ K₀ ε t) :
    ∃ k, p.Trials z m k := by
  obtain ⟨kR,k,h₀,hk,hR⟩ := s.rational_index z m hm
  have hpos := zero_lt_one.trans_le h₀
  refine ⟨k,?_⟩
  intro ε he he'
  filter_upwards [hp k kR hpos he he',hc he he',hR,s.license hpos hz,s.grid,
    s.fits z he,s.scale]
    with t hw hd ⟨V,hV⟩ hl hg hf ha hgood q hq hseat g inst instJ π₀ hπ
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  have hc₁ := hd hgood q hq hseat g
  obtain ⟨W,hW,h⟩ := hw hgood q hq hseat g hc₁ π₀ hπ V hV
  let μ := (rootsBox m t).pair (V.pair W)
  have hroot := hc₁.2.2.1
  have hu := s.valid hroot hV hW
  obtain ⟨hh,hn,hn'⟩ := hg he (by linarith only [he']) g.lo g.hi
  have hx := hl hn hn' hV (s.linked hroot hW V)
  exact ⟨μ,s.β,s.δ,s.γ,kR,s.time t,s.H t,hx.1,hk,hx.2,hs,ha.2.2.1,
    ⟨_,hu⟩,hf hh hu,h hx⟩

set_option maxRecDepth 4096 in
theorem via_refinement (hz : z ≠ 0) (had : Admissible z) (hs : s.β ≤ p.σ)
    (h : ∀ θ K₀ : ℝ, 0 < θ → θ ≤ 1 → 0 < K₀ →
      ∀ᶠ Y : ℕ in atTop, p.Refinement s z (freezeStep Y) θ K₀) :
    Represents z := by
  obtain ⟨w,hw⟩ := exists_nat_gt (1/s.ρ)
  have hw' := ((div_lt_iff₀' s.rp).mp hw).le
  obtain ⟨θ,K₀,ht,ht',hK,hc⟩ := Slide.calm_eventually s.rp s.rt p.waste_pos w hw'
  apply p.represents had
  refine ((narrowing_often w).and_eventually
    (hc.and ((h θ K₀ ht ht' hK).and (eventually_ge_atTop (nrm z))))).mono ?_
  rintro Y ⟨hy,h₁,h₂,hz'⟩
  apply p.trials s hz (freezeStep_pos Y) hs h₂
  intro ε he he'
  exact h₁ hy p.center hz hz' he (by linarith only [he'])

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Tariff
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable (p : ProductData)

def feeMin := p.waste^2/2
def mesh := p.d*p.feeMin/1000

lemma waist : p.waste ≤ 1/1000 := by unfold waste;linarith only [p.gap.fine]
lemma mp : 0 < p.feeMin := by have := p.waste_pos; unfold feeMin; positivity
lemma ms : p.feeMin ≤ 1/2000 := by
  have := p.waste_pos
  unfold feeMin
  linarith only [p.waist,pow_le_of_le_one this.le (show p.waste ≤ 1 by linarith [p.waist])
    (show 2 ≠ 0 by decide)]
lemma hp : 0 < p.mesh := by have := p.mp; have := p.gap.pos;unfold mesh; positivity
lemma hm : p.mesh ≤ p.feeMin := by
  unfold mesh
  linarith only [p.mp,mul_le_mul_of_nonneg_right p.gap.fine p.mp.le]
lemma ht : p.mesh ≤ p.d/1000 := by
  unfold mesh
  linarith only [p.gap.pos,mul_le_mul_of_nonneg_left p.ms p.gap.pos.le]
lemma hs : p.mesh ≤ p.σ/2 := by linarith only [p.ht,p.dl,p.pos]

structure Tariff where
  N : ℕ
  x : Fin (N+1) → ℝ
  lower : ∀ i, p.feeMin ≤ x i
  upper : ∀ i, x i ≤ 1
  decreasing : Antitone x
  locates : ∀ y : ℝ, p.waste^2 ≤ y → y ≤ 1 →
    ∃ i, x i + p.mesh ≤ y ∧ y ≤ x i + 2*p.mesh

theorem tariff : Nonempty p.Tariff := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/p.mesh)
  have hn : (0:ℝ) < N := (one_div_pos.mpr p.hp).trans hN
  have hb := (div_lt_iff₀ p.hp).mp hN
  let x (i : Fin (N+1)) := max p.feeMin (1-i.val/(N:ℝ))
  refine ⟨⟨N,x,fun i => le_max_left _ _,fun i => max_le
    (by linarith only [p.ms]) (sub_le_self _ (by positivity)),?_,?_⟩⟩
  · intro i j hij
    exact max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hij) hn.le) _)
  intro y hy h
  have hl : p.feeMin + p.mesh ≤ y := by
    have hx := p.hm
    unfold feeMin at *
    linarith only [hy,hx]
  have hz : 0 ≤ 1+p.mesh-y := by linarith only [h,p.hp]
  let i := ⌈(1+p.mesh-y)*N⌉₊
  have hi : i ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hn.le
    (by linarith only [hl,p.mp]))
  let j : Fin (N+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have hw : 1+p.mesh-y ≤ j.val/(N:ℝ) := (le_div_iff₀ hn).mpr (Nat.le_ceil _)
  have hv : (j.val:ℝ)/N ≤ 1+2*p.mesh-y := by
    apply (div_le_iff₀ hn).mpr
    have hc : (j.val:ℝ) < (1+p.mesh-y)*N+1 :=
      Nat.ceil_lt_add_one (mul_nonneg hz hn.le)
    linarith only [hc,hb]
  exact ⟨j,by unfold x; apply le_sub_iff_add_le.mp; exact max_le (by linarith only [hl]) (by linarith only [hw]),
    by linarith only [hv, show 1-j.val/(N:ℝ) ≤ x j from le_max_right _ _]⟩

end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Stagger
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

open WedgeGrid
section
variable {ι : Type} [Fintype ι] [LinearOrder ι] {w b : ι → ℝ}

def stagger (v : ι → ℝ) (i : ι) :=
  v i * ∏ j ∈ univ with j < i, (1-v j)

lemma stagger_nn (h : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    0 ≤ stagger w i := mul_nonneg (h i).1
  (prod_nonneg fun j _ => sub_nonneg.mpr (h j).2)

lemma stagger_sum (h : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i, stagger w i ≤ 1 := by
  apply sub_nonneg.mp
  unfold stagger
  rw [← prod_one_sub_ordered]
  exact prod_nonneg fun i _ => sub_nonneg.mpr (h i).2

lemma stagger_part (h : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    w i ≤ ∑ j ∈ univ with j ≤ i, stagger w j := by
  let I := univ.filter (· ≤ i)
  have hi : i ∈ I := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have hl := prod_le_prod_of_subset_of_le_one₀ (f:=fun j => 1-w j)
    (singleton_subset_iff.mpr hi) (fun j _ => sub_nonneg.mpr (h j).2)
    (fun j _ _ => sub_le_self _ (h j).1)
  rw [prod_singleton,prod_one_sub_ordered] at hl
  refine (show w i ≤ ∑ j ∈ I, w j * ∏ l ∈ I with l < j, (1 - w l) by linarith only [hl]).trans_eq ?_
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_filter.mp hj).2
  have he : I.filter (· < j) = univ.filter (· < j) := by
    ext l
    simp only [mem_filter,I,mem_univ,true_and,and_iff_right_iff_imp]
    exact fun h => le_trans h.le hj'
  rw [he]
  rfl

lemma stagger_floor (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ i, 0 ≤ b i) (i : ι) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ j, j ≤ i → w j ≠ 0 → q ≤ b j) :
    q*w i ≤ Sixteen.WedgeGrid.localValue b (stagger w) := by
  refine (mul_le_mul_of_nonneg_left (stagger_part hw i) hq).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun j => b j * stagger w j)
    (filter_subset (· ≤ i) univ) (fun j _ _ => mul_nonneg (hb j) (stagger_nn hw j)))
  apply sum_le_sum
  intro j hj
  by_cases hz : w j = 0
  · simp [stagger,hz]
  exact mul_le_mul_of_nonneg_right (h j (mem_filter.mp hj).2 hz) (stagger_nn hw j)

end

end
end Sixteen.Front.Bridge

end

section
-- Sticker
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable {p : ProductData} {x y w v : ℝ}

structure Gated (p : ProductData) (x y w : ℝ) : Prop where
  range : w ∈ Set.Icc (0:ℝ) 1
  live : w ≠ 0 → x ≤ y
  full : x + p.mesh ≤ y → 1-p.mesh ≤ w

def crown (p : ProductData) := 1-p.σ

lemma crown_high (p : ProductData) : p.feeMin ≤ p.crown := by
  unfold crown
  linarith only [p.small,p.ms]
lemma crown_top (p : ProductData) : p.crown ≤ 1 := sub_le_self _ p.pos.le
lemma crown_pos (p : ProductData) : 0 < p.crown := p.mp.trans_le p.crown_high
lemma crown_full (p : ProductData) : 1999/2000 ≤ p.crown*(1-p.mesh) := by
  unfold crown
  linarith only [p.hs,p.reward.fine,mul_pos p.pos p.hp]

lemma Gated.cost (h : p.Gated x y w) (ha : p.feeMin ≤ x) (hb : x ≤ 1)
    (hm : x + p.mesh ≤ y) (hm' : y ≤ x + 2*p.mesh) : y ≤ (1+p.d/4)*(x*w) := by
  have hx := p.mp.trans_le ha
  have hr := mul_le_mul_of_nonneg_left (h.full hm) hx.le
  have h₁ : p.mesh ≤ 1/2 := by linarith only [p.hm,p.ms]
  have h₂ : x/2 ≤ x*w := by linarith only [hr,mul_le_mul_of_nonneg_left h₁ hx.le]
  have h₃ : x ≤ x*w + p.mesh := by linarith only [hr,mul_le_of_le_one_left p.hp.le hb]
  have h₄ : p.mesh ≤ p.d*(x*w)/500 := by
    unfold mesh
    linarith only [mul_le_mul_of_nonneg_left ha p.gap.pos.le,
      mul_le_mul_of_nonneg_left h₂ p.gap.pos.le]
  linarith only [h₃,hm',h₄,p.hp]

namespace Tariff
variable (c : Tariff p)

abbrev Index := Fin (c.N+1)
def pay (i : c.Index) := p.label (c.x i)

lemma xp (i : c.Index) : 0 < c.x i := p.mp.trans_le (c.lower i)
lemma floor (i : c.Index) : c.x i ≤ c.pay i :=
  (p.label_bounds (c.xp i).le (c.upper i)).1
lemma boost (i : c.Index) : c.pay i ≤ Flex.boost (c.x i) :=
  (p.label_bounds (c.xp i).le (c.upper i)).2
lemma low (i : c.Index) : 0 ≤ c.pay i := (c.xp i).le.trans (c.floor i)
lemma high (i : c.Index) : c.pay i ≤ 1 := (c.boost i).trans (Flex.boost_le (c.upper i))

open Sixteen.WedgeGrid (localValue)

set_option maxHeartbeats 640000 in
lemma acceptance (f : c.Index → ℝ) (h : ∀ i, p.Gated (c.x i) y (f i))
    (g : p.Gated p.crown y v) (hy : p.waste^2 ≤ y) (ht : y ≤ 1) :
    y ≤ p.rate * localValue c.pay (stagger f) + p.fee*(p.crown*v) := by
  obtain ⟨i,hi,hj⟩ := c.locates y hy ht
  have hx := (h i).cost (c.lower i) (c.upper i) hi hj
  have hr := fun j => (h j).range
  have hl := mul_nonneg (c.xp i).le (hr i).1
  by_cases ho : y ≤ 1-p.σ/2
  · have hp : (1+2*p.θ)*(c.x i*f i) ≤ localValue c.pay (stagger f) := by
      rw [← mul_assoc]
      have hn : 0 ≤ 1+2*p.θ := by have := p.gain; positivity
      refine stagger_floor hr c.low i (mul_nonneg hn (c.xp i).le) ?_
      intro j hji hnz
      rw [pay,label,ite_eq_left (((h j).live hnz).trans ho)]
      exact mul_le_mul_of_nonneg_left (c.decreasing hji) hn
    refine hx.trans (le_add_of_le_of_nonneg ?_ (mul_nonneg p.fl
      (mul_nonneg p.crown_pos.le g.range.1)))
    exact (mul_le_mul_of_nonneg_right p.off_rate hl).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp p.rl)
  have hv : 1-p.σ ≤ v := by
    have hh : p.crown+p.mesh ≤ y := by unfold crown; linarith only [ho,p.hs]
    linarith only [p.hs,p.pos,g.full hh]
  have hu : c.x i * f i ≤ localValue c.pay (stagger f) :=
    stagger_floor hr c.low i (c.xp i).le fun j hji _ => (c.decreasing hji).trans (c.floor j)
  have hw : p.crown*(1-p.σ)*(c.x i*f i) ≤ p.crown*v :=
    (mul_le_of_le_one_right (mul_nonneg p.crown_pos.le p.crown_pos.le)
      ((mul_le_of_le_one_right (c.xp i).le (hr i).2).trans (c.upper i))).trans
        (mul_le_mul_of_nonneg_left hv p.crown_pos.le)
  refine hx.trans ((mul_le_mul_of_nonneg_right p.peak_rate hl).trans ?_)
  rw [add_mul,mul_assoc p.fee]
  exact add_le_add (mul_le_mul_of_nonneg_left hu p.rl) (mul_le_mul_of_nonneg_left hw p.fl)

end Tariff
end ProductData

end
end Sixteen.Front.Bridge

end

section
-- Board
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge
noncomputable section

open Sixteen.Front.Geometry Linear Factors Fixed Arcs Brun Products Sieve Project Synthesis High Patch Strict

namespace ProductData
variable {n : ℕ} [Fintype (Γ n)] {p : ProductData} {c : Tariff p}
  {y : Dual (Γ n) → ℝ}

structure Board (c : Tariff p) (y : Dual (Γ n) → ℝ) where
  f : Dual (Γ n) → c.Index → ℝ
  v : Dual (Γ n) → ℝ
  gates : ∀ ξ i, f ξ i ∈ Set.Icc (0:ℝ) 1
  peak : ∀ ξ, p.Gated p.crown (y ξ) (v ξ)

namespace Board
variable (b : Board c y)
def ψ (ξ : Dual (Γ n)) := stagger (b.f ξ)

omit [Fintype (Γ n)] in
lemma masks : Masks c.pay b.ψ :=
  ⟨c.low,c.high,fun ξ => stagger_nn (fun i => b.gates ξ i),
   fun ξ => stagger_sum (fun i => b.gates ξ i)⟩

omit [Fintype (Γ n)] in
lemma vmax : ∀ ξ, b.v ξ ∈ Set.Icc (0:ℝ) 1 := fun ξ => (b.peak ξ).range

lemma dial {U : Batch} {z : O} (b : Board c (U.intensity (gridMap n) z)) :
    Peak U z p.σ (fun ξ => p.crown*b.v ξ) := by
  refine ⟨fun ξ => ⟨mul_nonneg p.crown_pos.le (b.vmax ξ).1,
    (mul_le_of_le_one_right p.crown_pos.le (b.vmax ξ).2).trans p.crown_top⟩,?_,?_⟩
  · intro ξ h
    apply p.crown_full.trans
    apply mul_le_mul_of_nonneg_left _ p.crown_pos.le
    apply (b.peak ξ).full
    rw [h,crown]
    linarith only [p.hs,p.pos]
  intro ξ h
  exact (b.peak ξ).live (right_ne_zero_of_mul h)

omit [Fintype (Γ n)] in
def Earned (P : Γ n → ℂ) : Prop :=
    pool y P ≤ p.rate*collected c.pay b.ψ P + p.fee*(p.crown*pool b.v P) +
      Slide.floorCost y P (p.waste^2)

variable {P : Γ n → ℂ} {A J₀ J₁ : Row} {D : c.Index → ℕ} {o : O} {μ : ℝ}

lemma deduct (he : b.Earned P)
    (h : Receipt A J₀ J₁ D o c.pay b.ψ P μ p.d)
    (hv : p.crown*pool b.v P ≤ (2-16*p.σ)*μ*sqVol P)
    (hr : Slide.floorCost y P (p.waste^2) ≤ p.d/20*(μ*sqVol P)) :
    pool y P ≤ (2-p.d)*μ*sqVol P := by
  have hu := h.upper p.gap.pos p.gap.fine
  rw [mul_assoc] at hu hv ⊢
  exact (show _ ≤ _ from he).trans ((add_le_add le_rfl hr).trans
    (p.total (mul_nonneg h.pos.le (sum_nonneg fun _ _ => sq_nonneg _)) hu hv))

end Board
end ProductData

end
end Sixteen.Front.Bridge

end
