import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Mathlib.Algebra.Category.Grp.Injective
import Conjectures.Bsd.ClosureOaiPort02.OAI_Geometry_Convex_FiniteSimplex
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase01
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.RankCircuits.PF.Penalty -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Filter Topology

structure Penalty (E : Type*) where
  s : Finset E
  w : E → ℝ
  pos : ∀ i, 0 < w i
  δ : ℝ
  small : 0 < δ

namespace Penalty

variable {E : Type*} (p : Penalty E)

structure Ok (z : Stock E) : Prop where
  on : On p.s z
  lo : 0 ≤ z
  hi : ∀ i, z i ≤ 2*p.δ

def cost (z : Stock E) :=
  ∑ i ∈ p.s, p.w i / p.δ * (z i - p.δ)^2

def price (z : Stock E) (i : E) :=
  2 * (p.w i / p.δ) * (z i - p.δ)

variable {z x : Stock E}

lemma bound (h : p.Ok z) (i : E) : |p.price z i| ≤ 2 * p.w i := by
  have : 0 ≤ z i := h.lo i
  unfold price
  have d := p.small
  have w := p.pos i
  have u : 0 ≤ 2*(p.w i / p.δ) := by positivity
  rw [abs_mul, abs_of_nonneg u]
  have h₀ : |z i - p.δ| ≤ p.δ := by rw [abs_le]; constructor <;> linarith only [this,h.hi i]
  exact (mul_le_mul_of_nonneg_left h₀ u).trans (by field_simp <;> norm_num)

lemma mix_ok (hx : p.Ok x) (hz : p.Ok z) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    p.Ok (t • x + (1-t) • z) := by
  refine ⟨(hx.on.smul _).add (hz.on.smul _), add_nonneg (smul_nonneg h0 hx.lo) (smul_nonneg (by exact sub_nonneg.mpr h1) hz.lo), fun i => ?_⟩
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hx.hi i) h0, mul_le_mul_of_nonneg_left (hz.hi i) (sub_nonneg.mpr h1)]

lemma convex {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x z : Stock E) :
    p.cost (t • x + (1-t) • z) ≤ t * p.cost x + (1-t) * p.cost z := by
  unfold cost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  have h : 0 ≤ (p.w i / p.δ) * t * (1-t) * (x i - z i)^2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (p.pos i).le p.small.le) h0) (sub_nonneg.mpr h1)) (sq_nonneg _)
  linarith only [h]

lemma expense (z : Stock E) (hx : On p.s x) {g : ℝ}
    (hg : bill (p.price z) x < g) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), p.cost (z + r • x) < p.cost z + r*g := by
  let b := bill (p.price z) x
  let c := ∑ i ∈ p.s, p.w i / p.δ * (x i)^2
  have h : Tendsto (fun r : ℝ => b + r*c) (𝓝[>] 0) (𝓝 b) := by
    have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (t.mul_const c).const_add b
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hg)] with r hr hr'
  refine lt_of_eq_of_lt ?_ (add_lt_add_right (mul_lt_mul_of_pos_left hr' hr) (p.cost z))
  unfold cost b c
  simp only [hx.cost, Finset.mul_sum, ← Finset.sum_add_distrib]

  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  unfold price; ring

structure Inside (z : Stock E) : Prop extends p.Ok z where
  interior : ∀ i ∈ p.s, 0 < z i ∧ z i < 2*p.δ

lemma feasible (hz : p.Inside z) (hx : On p.s x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), p.Ok (z + r • x) := by
  have H : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i ∈ p.s, (z + r • x) i ∈ Set.Icc 0 (2*p.δ) := by
    refine (eventually_all_finset _).mpr (fun i hi => ?_)
    have t : Tendsto (fun r : ℝ => (z + r • x) i) (𝓝 0) (𝓝 (z i)) := by
      have u : Continuous (fun r : ℝ => z i + r * x i) := by fun_prop
      simpa using u.tendsto 0
    exact t.eventually (Icc_mem_nhds (hz.interior i hi).1 (hz.interior i hi).2)
  filter_upwards [H.filter_mono nhdsWithin_le_nhds] with r hr
  have hon := hz.on.add (hx.smul r)
  have hh i : (z + r • x) i ∈ Set.Icc 0 (2*p.δ) := by
    by_cases hi : i ∈ p.s
    · exact hr i hi
    rw [hon i hi]; exact ⟨le_rfl, by linarith only [p.small]⟩
  exact ⟨hon, fun i => (hh i).1, fun i => (hh i).2⟩

lemma reset (hz : p.Ok z) {i} (hi : i ∈ p.s) :
    let x := z + (p.δ - z i) • lot i
    p.Ok x ∧ p.cost z - p.cost x = p.w i / p.δ * (z i - p.δ)^2 := by
  classical
  intro x
  have e : x i = p.δ := by simp [x, lot_apply]
  have eq j (hj : j ≠ i) : x j = z j := by simp [x, lot_apply,hj.symm]
  have b j : 0 ≤ x j ∧ x j ≤ 2*p.δ := by
    obtain rfl|hne := eq_or_ne j i
    · constructor <;> linarith [p.small]
    rw [eq j hne]
    exact ⟨hz.lo j,hz.hi j⟩
  refine ⟨⟨fun j hj => (eq j (ne_of_mem_of_not_mem hi hj).symm).trans (hz.on j hj),
    fun j => (b j).1, fun j => (b j).2⟩, ?_⟩
  unfold cost
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi (by
    intro j _ hj; rw [eq j hj,sub_self]), e]
  (first | linarith | positivity | ring_nf <;> linarith)

abbrev Dom := E → Set.Icc (0:ℝ) (2*p.δ)

instance : Nonempty p.Dom := ⟨fun _ => ⟨0, le_rfl, by linarith only [p.small]⟩⟩

def stock (t : p.Dom) : Stock E :=
  ∑ i ∈ p.s, (t i).val • lot i

lemma offers : Offers p.stock :=
  Offers.sum (fun i _ => (Offers.const _).smul (by fun_prop))

lemma stock_ok (t : p.Dom) : p.Ok (p.stock t) := by
  classical
  have e i : p.stock t i = if i ∈ p.s then (t i).val else 0 := by
    simp [stock,lot_apply]
  refine ⟨fun i h => by simp [e,h], ?_, ?_⟩
  · exact Finset.sum_nonneg (fun i _ => smul_nonneg (t i).property.1 (lot_nn i))
  · intro i
    rw [e]
    split
    · exact (t i).property.2
    · linarith [p.small]

lemma exists_stock (h : p.Ok z) : ∃ t, p.stock t = z :=
  ⟨fun i => ⟨z i,h.lo i,h.hi i⟩, h.on.expand.symm⟩

lemma continuous : Continuous (fun t => p.cost (p.stock t)) :=
  continuous_finsetSum _ (fun i _ =>
    (continuous_const (y := p.w i / p.δ)).mul (((p.offers.cont i).sub (continuous_const (y := p.δ))).pow 2))

end Penalty
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Tangent -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S K : Type} [Field K] {P : Market V S}

open Filter Topology

lemma max_two {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    (f : A → B → ℝ) (c : Continuous (Function.uncurry f)) :
    ∃ x y, ∀ a b, f a b ≤ f x y := by
  obtain ⟨⟨x,y⟩,_,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
  exact ⟨x,y,fun a b => h (Set.mem_univ (a,b))⟩

structure Auction {A E : Type*} [TopologicalSpace A]
    (f : A → Stock E) (score : A → ℝ) : Prop where
  offers : Offers f
  nn : ∀ a, 0 ≤ f a
  cont : Continuous score
  mix : ∀ a b, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ c, f c = t • f a + (1-t) • f b ∧ t * score a + (1-t) * score b ≤ score c

namespace Session

variable (s : Session P K)

def Exchange (x y z : Stock (Goods S K)) (g : ℝ) : Prop :=
  ∀ b, 0 ≤ b → ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    s.Q (b + r • x) + r * g ≤ s.Q (b + r • (t • y + (1-t) • z))

def Stable (p : (Goods S K) → ℝ) : Prop :=
  ∀ x y z g, s.Exchange x y z g →
    bill p x + g ≤ max (bill p y) (bill p z)

variable {A : Type*} [TopologicalSpace A] {f : A → Stock (Goods S K)} {score : A → ℝ}

private structure Best (f : A → Stock (Goods S K)) (score : A → ℝ) (p : Penalty (Goods S K))
    (a : A) (m : Stock (Goods S K)) : Prop where
  ok : p.Ok m
  top (b : A) (n : Stock (Goods S K)) (hn : p.Ok n) :
    s.Q (f b + n) + score b - p.cost n ≤
      s.Q (f a + m) + score a - p.cost m

variable {s} (h : Auction f score) {p : Penalty (Goods S K)} {a : A} {m : Stock (Goods S K)}

include h

private lemma clears (hb : s.Best f score p a m) (hi : p.Inside m)
    (hf : ∀ a, On p.s (f a)) (b : A) :
    bill (p.price m) (f b) + score b ≤ bill (p.price m) (f a) + score a := by
  by_contra! hh
  have hd : bill (p.price m) (f a - f b) < score b - score a := by
    rw [map_sub]
    linarith
  have hon := (hf a).sub (hf b)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,⟨⟨ht,ht'⟩,ho⟩,he⟩ :=
    ((hp.and (p.feasible hi hon)).and (p.expense m hon hd)).exists
  obtain ⟨c,hc,hs⟩ := h.mix b a t ht.le ht'
  have v := hb.top c _ ho
  rw [show f c + (m + t • (f a - f b)) = f a + m by rw [hc]; module] at v
  nlinarith only [v,hs,he,ht]

private lemma obeys (hb : s.Best f score p a m) (hi : p.Inside m)
    {x y z g} (hx : On p.s x) (hy : On p.s y) (hz : On p.s z) (he : s.Exchange x y z g) :
    let q := bill (p.price m)
    q x + g ≤ max (q y) (q z) := by
  intro q
  by_contra! hh
  have h1 : q (y-x) < g := by rw [map_sub]; linarith only [(max_lt_iff.mp hh).1]
  have h2 : q (z-x) < g := by rw [map_sub]; linarith only [(max_lt_iff.mp hh).2]
  have hn : On p.s (-x) := by simpa using hx.smul (-1)
  obtain ⟨r,hr,hw,hY,hZ,eY,eZ⟩ :
      ∃ r : ℝ, 0 < r ∧ p.Ok (m + r • -x) ∧ p.Ok (m + r • (y-x)) ∧ p.Ok (m + r • (z-x)) ∧
        p.cost (m + r • (y-x)) < p.cost m + r*g ∧
        p.cost (m + r • (z-x)) < p.cost m + r*g := by
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin, p.feasible hi hn, p.feasible hi (hy.sub hx),
      p.feasible hi (hz.sub hx), p.expense m (hy.sub hx) h1, p.expense m (hz.sub hx) h2]
      with _ a b c d e f using ⟨a,b,c,d,e,f⟩
  obtain ⟨t,t0,t1,ht⟩ := he _ (add_nonneg (h.nn a) hw.lo) r hr

  let Y := m + r • (y-x)
  let Z := m + r • (z-x)
  rw [show f a + (m + r • -x) + r • x = f a + m by module,
      show f a + (m + r • -x) + r • (t • y + (1 - t) • z) =
        f a + (t • Y + (1-t) • Z) by dsimp [Y,Z]; module] at ht
  have htop := hb.top a _ (p.mix_ok hY hZ t0 t1)
  have cv := p.convex t0 t1 Y Z
  unfold Y Z at cv ht
  rcases t0.eq_or_lt with ht0|ht0
  · rw [← ht0] at cv ht htop
    linarith only [ht,htop,cv,eZ]
  linarith only [ht,htop,cv,mul_lt_mul_of_pos_left eY ht0,
    mul_le_mul_of_nonneg_left eZ.le (sub_nonneg.mpr t1)]

omit h

private def weight (s : Session P K) (i : Goods S K) :=
  |s.k * s.high i| + P.spread * size i + 1

include h

variable [Fintype V] [Nonempty V]

private lemma inside (hb : s.Best f score p a m) (hw : p.w = s.weight) :
    p.Inside m := by
  refine ⟨hb.ok, fun i hi => ?_⟩
  let z := m + (p.δ - m i) • lot i
  obtain ⟨hz,e⟩ := p.reset hb.ok hi
  have ht : p.w i / p.δ * (m i - p.δ)^2 ≤ s.Q (f a + m) - s.Q (f a + z) := by
    linarith [hb.top a _ hz]
  have hd := smul_nonneg p.small.le (lot_nn i)
  have hsz := size_nonneg i
  have hsp := P.spread_pos
  have hp := p.small
  rw [hw, weight] at ht
  constructor

  · refine lt_of_le_of_ne (hb.ok.lo i) (fun h0 => ?_)
    have hi' : m i = 0 := h0.symm
    rw [hi'] at ht
    have h1 := (s.Q_inc (add_nonneg (h.nn a) hb.ok.lo) hd).1
    rw [map_smul, bill_lot, smul_eq_mul,
      show f a + m + p.δ • lot i = f a + z by simp [z,hi',add_assoc]] at h1
    field_simp at ht
    rw [zero_sub,neg_sq] at ht
    have bo := (mul_le_mul_of_nonneg_right (neg_le_abs (s.k * s.high i)) hp.le)
    linarith only [ht,mul_le_mul_of_nonneg_left h1 hp.le,
      mul_le_mul_of_nonneg_right bo hp.le,mul_nonneg (mul_nonneg hsp.le hsz) (sq_nonneg p.δ),
      pow_pos hp 2]
  · refine lt_of_le_of_ne (hb.ok.hi i) (fun hi' => ?_)
    rw [hi'] at ht
    have h0 : 0 ≤ f a + z := add_nonneg (h.nn a) hz.lo
    have h1 := (s.Q_inc h0 hd).2
    rw [show f a + z + p.δ • lot i = f a + m by unfold z; rw [hi']; module] at h1
    simp only [map_smul, bill_lot, smul_eq_mul] at h1
    field_simp at ht
    linarith only [h1,ht,mul_le_mul_of_nonneg_right (le_abs_self (s.k * s.high i)) hp.le,hp]

private lemma near (hb : s.Best f score p a m) (b : A) :
    s.Q (f b) + score b ≤ s.Q (f a) + score a + 2 * p.δ * (P.spread * ∑ i ∈ p.s, size i) := by
  have hsz : bill size m ≤ 2 * p.δ * ∑ i ∈ p.s, size i := by
    rw [hb.ok.on.cost, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb.ok.hi i) (size_nonneg _))
  linarith only [(s.Q_inc (h.nn b) hb.ok.lo).1,(s.Q_inc (h.nn a) hb.ok.lo).2,
    hb.top b m hb.ok, mul_le_mul_of_nonneg_left hsz P.spread_pos.le]

variable [CompactSpace A] [Nonempty A] (s)

private lemma exists_best (p : Penalty (Goods S K)) : ∃ a m, s.Best f score p a m := by
  have c : Continuous (fun w : A × p.Dom =>
      s.Q (f w.1 + p.stock w.2) + score w.1 - p.cost (p.stock w.2)) := by
    apply Continuous.sub _ (p.continuous.comp continuous_snd)
    apply Continuous.add _ (h.cont.comp continuous_fst)
    exact s.cont ((h.offers.comp continuous_fst).add (p.offers.comp continuous_snd))
      (fun w => add_nonneg (h.nn _) (p.stock_ok _).lo)
  obtain ⟨a,t,ht⟩ := max_two
    (fun a t => s.Q (f a + p.stock t) + score a - p.cost (p.stock t)) c
  refine ⟨a,p.stock t,p.stock_ok t, fun b n hn => ?_⟩
  obtain ⟨u,rfl⟩ := p.exists_stock hn
  exact ht b u

theorem tangent : ∃ (p : Goods S K → ℝ) (a : A), s.Stable p ∧
    (∀ b, s.Q (f b) + score b ≤ s.Q (f a) + score a) ∧
    (∀ b, bill p (f b) + score b ≤ bill p (f a) + score a) := by
  let I := Finset (Goods S K) × ℕ
  let d (i : I) := P.spread * ∑ j ∈ i.1, size j
  have hd i : 0 ≤ d i :=
    mul_nonneg P.spread_pos.le (Finset.sum_nonneg (fun _ _ => size_nonneg _))
  let ε (i : I) := 1 / ((i.2:ℝ)+1)
  have he i : 0 < ε i := by unfold ε; positivity

  let p (i : I) : Penalty (Goods S K) :=
    { s := i.1
      w := s.weight
      pos := fun e => by unfold weight; have := P.spread_pos; have he := size_nonneg e; positivity
      δ := ε i / (2*(d i+1))
      small := by have := he i; have u := hd i; positivity }
  choose a m hb using fun i => exists_best s h (p i)
  have hi i := inside h (hb i) rfl
  let q i := (p i).price (m i)
  let l := (atTop : Filter (Finset (Goods S K))) ×ˢ (atTop : Filter ℕ)
  let u := Ultrafilter.of l
  have le : ↑u ≤ (atTop : Filter (Finset (Goods S K))) ×ˢ (atTop : Filter ℕ) :=
    Ultrafilter.of_le l
  have hfst : Tendsto (Prod.fst : I → Finset (Goods S K)) u atTop :=
    tendsto_fst.mono_left le
  have hsnd : Tendsto (Prod.snd : I → ℕ) u atTop :=
    tendsto_snd.mono_left le
  have te : Tendsto ε u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd
  obtain ⟨a',_,hta⟩ := isCompact_univ.ultrafilter_le_nhds (u.map a) (by simp)
  change Tendsto a u (𝓝 a') at hta
  choose q' tq using fun j => limit_between (u := u) tendsto_const_nhds tendsto_const_nhds
    (f := fun i => q i j)
    (a := fun _ => -(2*s.weight j)) (b := fun _ => 2*s.weight j)
    (Eventually.of_forall (fun i => abs_le.mp ((p i).bound (hb i).ok j)))

  have tc x : Tendsto (fun i => bill (q i) x) u (𝓝 (bill q' x)) := by
    simp only [(on_support x).cost]
    exact tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (tq j))
  have ts := (h.cont.tendsto a').comp hta
  refine ⟨q',a', ?_, fun b => ?_, fun b => ?_⟩
  · intro x y z g ex
    apply le_of_tendsto_of_tendsto ((tc x).add_const g) ((tc y).max (tc z))
    filter_upwards [hfst.eventually (eventually_on x), hfst.eventually (eventually_on y),
      hfst.eventually (eventually_on z)] with i hx hy hz using
        obeys h (hb i) (hi i) hx hy hz ex
  · have ht := ((((s.cont h.offers h.nn).tendsto a').comp hta).add ts).add te
    rw [add_zero] at ht
    apply ge_of_tendsto' ht
    intro i
    refine (near h (hb i) b).trans (add_le_add le_rfl ?_)
    change 2 * (ε i / (2*(d i+1))) * d i ≤ ε i
    have := hd i; have u := he i; field_simp <;> linarith
  · have ta : Tendsto (fun i => bill (q i) (f (a i))) u (𝓝 (bill q' (f a'))) := by
      obtain ⟨t,ht⟩ := h.offers.fin.exists
      simp only [(ht _).cost]
      exact tendsto_finsetSum _ (fun j _ => (((h.offers.cont j).tendsto a').comp hta).mul (tq j))
    apply le_of_tendsto_of_tendsto ((tc _).add_const _) (ta.add ts)
    exact (hfst.eventually h.offers.fin).mono (fun i hf => clears h (hb i) (hi i) hf b)

end Session
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Stable -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

namespace Session

variable {s : Session P K} {p : Goods S K → ℝ}

lemma Stable.one_way {x y g} (hp : s.Stable p)
    (h : ∀ b, 0 ≤ b → ∀ r : ℝ, 0 < r →
      s.Q (b + r • x) + r*g ≤ s.Q (b + r • y)) :
    bill p x + g ≤ bill p y := by
  rw [← max_self (bill p y)]
  exact hp x y y g (fun b hb r hr =>
    ⟨0,le_rfl,zero_le_one, by simpa using h b hb r hr⟩)

variable [Fintype V] [Nonempty V]

lemma Stable.mul (hp : s.Stable p) (x y : Goods S K) :
    p (x*y) = p x + p y := by
  have he (b) (hb : 0 ≤ b) (r : ℝ) (hr : 0 < r) :
      s.Q (b + r • lot (x*y)) = s.Q (b + r • (lot x + lot y)) := by
    obtain ⟨a,ha⟩ := P.realize hb
    obtain ⟨k,hk⟩ := P.exists_rate hr.le
    refine tendsto_nhds_unique (s.limit (ha.mul (.pow hk (x*y)))) ?_
    simpa only [smul_add, mul_pow] using s.limit (ha.mul ((Rate.pow hk x).mul (.pow hk y)))

  have h1 := hp.one_way (x := lot (x*y)) (y := lot x + lot y) (g := 0)
    (fun b hb r hr => by simp [he b hb r hr])
  have h2 := hp.one_way (x := lot x + lot y) (y := lot (x*y)) (g := 0)
    (fun b hb r hr => by simp [he b hb r hr])
  simp only [map_add,bill_lot,add_zero] at h1 h2
  exact le_antisymm h1 h2

omit [Fintype V] [Nonempty V] in
private lemma binary_many {x y z : Goods S K} {g : ℝ}
    (h : ∀ a, s.raw (a*x) + g ≤ max (s.raw (a*y)) (s.raw (a*z)))
    (a : Goods S K) (k : ℕ) :
    ∃ i j : ℕ, i+j=k ∧
      s.raw (a * x^k) + k*g ≤ s.raw (a * (y^i * z^j)) := by
  induction k generalizing a with
  | zero => exact ⟨0,0,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨i,j,e,hk⟩ := ih (a*x)
    rw [show a*x*x^k = a * x^(k+1) by rw [pow_succ]; ac_rfl,
        show a*x*(y^i*z^j) = a*(y^i*z^j)*x by ac_rfl] at hk
    rcases le_max_iff.mp (h (a*(y^i*z^j))) with h|h
    · refine ⟨i+1,j,by omega, ?_⟩
      rw [pow_succ y, show a*(y^i*y*z^j) = a*(y^i*z^j)*y by ac_rfl]
      push_cast; linarith only [hk,h]
    · refine ⟨i,j+1,by omega, ?_⟩
      rw [pow_succ z, ← mul_assoc (y^i), ← mul_assoc]
      push_cast; linarith only [hk,h]

lemma Stable.binary {x y z : Goods S K} {g : ℝ}
    (hp : s.Stable p)
    (h : ∀ a, s.raw (a*x) + g ≤ max (s.raw (a*y)) (s.raw (a*z))) :
    p x + g ≤ max (p y) (p z) := by
  rw [← bill_lot p x, ← bill_lot p y, ← bill_lot p z]
  apply hp
  intro b hb r hr
  obtain ⟨a,ha⟩ := P.realize hb
  obtain ⟨k,hk⟩ := P.exists_rate hr.le
  choose i j e hh using fun n => binary_many h (a n) (k n)
  obtain ⟨u,tu⟩ := limit_between (tendsto_const_nhds (x := 0)) hk
    (f := fun n => P.ρ n * i n) (Eventually.of_forall (fun n =>
      by
        constructor
        · exact mul_nonneg (P.ρpos n).le (Nat.cast_nonneg _)
        · rw [← e n, Nat.cast_add]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) (P.ρpos n).le))
  have tv : Tendsto (fun n => P.ρ n * j n) P.ultra (𝓝 (r-u)) :=
    (hk.sub tu).congr (fun n => by rw [← e n, Nat.cast_add]; ring)
  have hupos := ge_of_tendsto' tu (show ∀ n, 0 ≤ P.ρ n * i n from fun n => by exact mul_nonneg (P.ρpos n).le (Nat.cast_nonneg _))
  have hvpos := ge_of_tendsto' tv (show ∀ n, 0 ≤ P.ρ n * j n from fun n => by exact mul_nonneg (P.ρpos n).le (Nat.cast_nonneg _))
  refine ⟨u/r, by exact div_nonneg hupos hr.le, by exact (div_le_one hr).mpr (sub_nonneg.mp hvpos), ?_⟩
  rw [smul_add, smul_smul, smul_smul, show r*(u/r) = u by exact mul_div_cancel₀ u hr.ne', show r*(1-u/r) = r-u by rw [mul_sub,mul_one,mul_div_cancel₀ u hr.ne']]

  apply le_of_tendsto_of_tendsto'
    ((s.limit (ha.mul (.pow hk x))).add (hk.mul_const g))
    (s.limit (ha.mul ((Rate.pow tu y).mul (.pow tv z))))
  intro n
  linarith only [mul_le_mul_of_nonneg_left (hh n) (P.ρpos n).le]

lemma Stable.equal {x y : Goods S K} {g : ℝ}
    (hp : s.Stable p)
    (h : ∀ a, s.raw (a*x) = s.raw (a*y) + g) :
    p x = p y + g := by
  have h1 := hp.binary (x := x) (g := -g) (y := y) (z := y) (fun a => by rw [max_self]; linarith only [h a])
  have h2 := hp.binary (x := y) (g := g) (y := x) (z := x) (fun a => by rw [max_self]; linarith only [h a])
  rw [max_self] at h1 h2; linarith

lemma Stable.smul (hp : s.Stable p) [Finite X] (L : Layout S X)
    {T : X → K} (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    p (pack L (smul_ne_zero hz ht)) = p (pack L ht) + s.k * log (s.v z) := by
  refine hp.equal (fun a => ?_)
  obtain ⟨Y,_,N,W,hw,rfl⟩ := presentation a
  let := Fintype.ofFinite X
  rw [pack_mul, pack_mul, raw_pack, raw_pack,
    show tmul W (z • T) = z • tmul W T by ext; simp [mul_left_comm]]
  exact s.q_smul _ (tmul_ne_zero hw ht) hz

lemma Stable.add (hp : s.Stable p) [Finite X] (L : Layout S X)
    {T U : X → K} (ht : T ≠ 0) (hu : U ≠ 0) (ha : T + U ≠ 0) :
    p (pack L ha) ≤ max (p (pack L ht)) (p (pack L hu)) + P.fee := by
  rw [← sub_le_iff_le_add, sub_eq_add_neg]
  refine hp.binary (fun a => ?_)
  obtain ⟨Y,_,N,W,hw,rfl⟩ := presentation a
  let := Fintype.ofFinite X
  have e : tmul W (T+U) = tmul W T + tmul W U := by ext; simp [mul_add]
  rw [pack_mul,pack_mul,pack_mul,raw_pack,raw_pack,raw_pack,e,← sub_eq_add_neg,
    sub_le_iff_le_add]
  exact s.q_add _ (tmul_ne_zero hw ht) (tmul_ne_zero hw hu)
    (e ▸ tmul_ne_zero hw ha)

omit [Fintype V] [Nonempty V] in
private lemma log_small {k : ℕ → ℕ} {r}
    (hk : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r)) :
    Tendsto (fun n => P.ρ n * log (k n+1)) P.ultra (𝓝 0) := by
  have h := (P.ρsmall.mul (hk.add P.ρsmall)).sqrt.const_mul 2
  simp only [zero_mul,Real.sqrt_zero,mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => mul_nonneg (P.ρpos n).le (Real.log_nonneg (by simp))) ?_
  intro n
  have l := Real.log_le_rpow_div (x := k n+1) (by positivity) (ε := 1/2) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at l
  have hp := P.ρpos n
  dsimp only
  rw [show P.ρ n * (P.ρ n * k n + P.ρ n) = (P.ρ n)^2 * ((k n:ℝ)+1) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
  linarith only [mul_le_mul_of_nonneg_left l hp.le]

lemma Stable.kernel (hp : s.Stable p) [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    {L : Layout S X} {N : Layout S Y}
    {T : X → K} {U : Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (hf : (L.prod N).Pure f)
    (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p (pack N hu) ≤ p (pack L ht) := by
  rw [← bill_lot p, ← bill_lot p (pack L ht), ← add_zero (bill p _)]
  apply hp.one_way

  intro b hb r hr
  obtain ⟨a,ha⟩ := P.realize hb
  obtain ⟨k,hk⟩ := P.exists_rate hr.le
  rw [mul_zero,add_zero]
  let C := P.spread * (Fintype.card (X × Y) + bits Y * Fintype.card S : ℕ)
  have hlim := (s.limit (ha.mul (.pow hk (pack L ht)))).add ((log_small hk).const_mul C)
  rw [mul_zero,add_zero] at hlim
  apply le_of_tendsto_of_tendsto' (s.limit (ha.mul (.pow hk (pack N hu)))) hlim
  intro n
  obtain ⟨Z,_,R,W,hw,e⟩ := presentation (a n)
  rw [e, pack_pow, pack_pow, pack_mul, pack_mul, raw_pack, raw_pack]
  rw [mul_left_comm C, ← mul_add]
  exact mul_le_mul_of_nonneg_left (s.q_exchange ht hu hf h hu' (k n) R hw) (P.ρpos n).le

end Session
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Prices -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis

section

variable {v : AbsoluteValue K ℝ} {na k} (p : QPrice S v na k)

def value : Goods S K → ℝ := descend (fun L T => p.real L T)

lemma value_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    value p (pack L ht) = p.real L T := by
  let := Fintype.ofFinite X
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U _ _ e he h
  unfold QPrice.real
  rw [p.val_equiv e he h]

lemma value_mul (a b : Goods S K) :
    value p (a*b) = value p a + value p b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul,value_pack,value_pack,value_pack,p.real_tmul L N ht hu]

lemma value_pow (a : Goods S K) (n : ℕ) :
    value p (a^n) = n * value p a := by
  induction n with
  | zero => have h := value_mul p 1 1; rw [one_mul] at h; rw [pow_zero,Nat.cast_zero,zero_mul]; linarith
  | succ n ih => rw [pow_succ,value_mul]; push_cast; linarith only [ih]

end

namespace Session

abbrev Prices (s : Session P K) := QPrice S s.v s.na s.k

open scoped Classical

private def quoteVal (p : Goods S K → ℝ) [Finite X] (L : Layout S X) (T : X → K) :
    WithBot ℝ :=
  if ht : T ≠ 0 then (p (pack L ht) : ℝ) else (⊥ : WithBot ℝ)

variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]

private def price {s : Session P K} {p} (hp : s.Stable p) : s.Prices where
  val := quoteVal p
  val_eq_bot := by simp [quoteVal]
  val_tmul := by
    intro X Y _ _ L N T U
    rcases eq_or_ne T 0 with rfl|ht
    · rw [show tmul 0 U = (0 : X × Y → K) by ext; simp]
      simp [quoteVal]
    rcases eq_or_ne U 0 with rfl|hu
    · rw [show tmul T 0 = (0 : X × Y → K) by ext; simp]
      simp [quoteVal]
    unfold quoteVal
    rw [dite_eq_left ht, dite_eq_left hu, dite_eq_left (tmul_ne_zero ht hu),
      ← pack_mul, hp.mul, WithBot.coe_add]
  val_smul := by
    intro X _ L z T
    rcases eq_or_ne T 0 with rfl|ht
    · simp [quoteVal]
    rcases eq_or_ne z 0 with rfl|hz
    · simp [quoteVal,logBot,scaleBot]
    unfold quoteVal
    rw [dite_eq_left ht,dite_eq_left (smul_ne_zero hz ht), hp.smul L ht hz]
    simp [logBot,scaleBot,hz,add_comm]
  mono_kernel := by
    intro X Y _ _ L N T U f hf hi he
    unfold quoteVal
    split
    · next hu =>
        have ht : T ≠ 0 := by rintro rfl; apply hu; ext; simp [he]
        rw [dite_eq_left ht, WithBot.coe_le_coe]
        exact hp.kernel ht hu hf hi he
    · exact bot_le

  binary _ _ := by
    refine ⟨P.fee, ?_⟩
    intro X _ L _ T U
    have hfee : (0 : WithBot ℝ) ≤ ↑P.fee := WithBot.coe_le_coe.mpr P.fee_pos.le
    rcases eq_or_ne T 0 with rfl|ht
    · rw [zero_add]
      exact (le_max_right ..).trans (le_add_of_nonneg_right hfee)
    rcases eq_or_ne U 0 with rfl|hu
    · rw [add_zero]
      exact (le_max_left ..).trans (le_add_of_nonneg_right hfee)
    unfold quoteVal
    rw [dite_eq_left ht,dite_eq_left hu]
    split
    · next ha =>
        rw [← WithBot.coe_max, ← WithBot.coe_add, WithBot.coe_le_coe]
        exact hp.add L ht hu ha
    · exact bot_le

lemma supports (s : Session P K) {B : Type*} [TopologicalSpace B] [CompactSpace B]
    [Nonempty B] {f : B → Stock (Goods S K)} {score : B → ℝ}
    (h : Auction f score) :
    ∃ (p : s.Prices) (a : B),
      (∀ b, s.Q (f b) + score b ≤ s.Q (f a) + score a) ∧
      (∀ b, bill (value p) (f b) + score b ≤ bill (value p) (f a) + score a) := by
  obtain ⟨p,a,hp,h1,h2⟩ := s.tangent h
  refine ⟨price hp,a,h1,?_⟩
  suffices value (price hp) = p by simpa only [this]
  funext g
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation g
  rw [value_pack]
  change (quoteVal p L T).unbotD 0 = _
  rw [quoteVal,dite_eq_left ht]
  rfl

lemma compare (s : Session P K) {x y : Stock (Goods S K)} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {c : ℝ} (h : ∀ p : s.Prices, bill (value p) x ≤ bill (value p) y + c) :
    s.Q x ≤ s.Q y + c := by
  by_contra! hh
  obtain ⟨d,hd,hd'⟩ := exists_between (show c < s.Q x - s.Q y from by (first | linarith | positivity | ring_nf <;> linarith))
  let f (t : unitInterval) := t.val • x + (1-t.val) • y
  let cost (t : unitInterval) := -t.val * d
  have ha : Auction f cost := by
    refine ⟨?_, fun t => ?_, by unfold cost; fun_prop, ?_⟩
    · exact ((Offers.const x).smul continuous_subtype_val).add
        ((Offers.const y).smul (continuous_const.sub continuous_subtype_val))
    · exact add_nonneg (smul_nonneg t.prop.1 hx) (smul_nonneg (sub_nonneg.mpr t.prop.2) hy)
    · intro a b t h0 h1
      have hm : t * a + (1-t)*b ∈ Set.Icc (0:ℝ) 1 := by
        constructor <;> (first | linarith [a.prop.1, a.prop.2, b.prop.1, b.prop.2] | positivity | nlinarith [a.prop.1, a.prop.2, b.prop.1, b.prop.2])
      refine ⟨⟨_,hm⟩,?_,?_⟩
      · dsimp [f]; module
      · dsimp [cost]; (first | linarith | positivity | ring_nf <;> linarith)
  obtain ⟨p,t,h1,h2⟩ := s.supports ha

  specialize h2 0
  simp [f,cost] at h2
  have ht : t.val = 0 := by (first | linarith [t.prop.1, h p] | positivity | nlinarith [t.prop.1, h p])
  specialize h1 1
  simp [f,cost,ht] at h1
  (first | linarith | positivity | ring_nf <;> linarith)

lemma mono (s : Session P K) {x y : Stock (Goods S K)} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ p : s.Prices, bill (value p) x ≤ bill (value p) y) :
    s.Q x ≤ s.Q y := by
  simpa only [add_zero] using s.compare (c := 0) hx hy (by simpa only [add_zero])

omit [Fintype S] [Nonempty S] in
lemma Q_collapse (s : Session P K) {x : Stock (Goods S K)} (hx : 0 ≤ x)
    (f : S → S) (hf : f ∘ P.inc = P.inc) :
    s.Q x ≤ s.Q (ship (name f) x) := by
  obtain ⟨a,ha⟩ := P.realize hx
  apply le_of_tendsto_of_tendsto' (s.limit ha) (s.limit (ha.map (name f)))
  intro n
  refine mul_le_mul_of_nonneg_left ?_ (P.ρpos _).le
  obtain ⟨X,_,L,T,ht,e⟩ := presentation (a n)
  rw [e,name_pack,raw_pack,raw_pack]
  exact s.q_collapse ht f hf

omit [Fintype S] [Nonempty S] in
lemma Q_pattern (s : Session P K) (hk : s.k = 0) {r : ℝ} (hr : 0 ≤ r) :
    s.Q (r • lot (pack (P.L.map P.inc) (P.tensor_ne_zero K))) ≤ P.m * r := by
  obtain ⟨k,h⟩ := P.exists_rate hr
  apply le_of_tendsto_of_tendsto' (s.limit (.pow h _)) (h.const_mul _)

  intro n
  rw [pack_pow, raw_pack]
  (first | linarith [s.q_pattern hk (k n), P.ρpos n] | positivity | nlinarith [s.q_pattern hk (k n), P.ρpos n])

end Session
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Cold -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

def fourier (t : ℝ) : ℂ →+ UnitAddCircle :=
  (res.comp (AddMonoidHom.mulLeft t)).comp Complex.reAddGroupHom

lemma circle_le_one (x : UnitAddCircle) : ‖x‖ ≤ 1 := by
  (first | linarith [AddCircle.norm_le_half_period (x := x) 1 one_ne_zero] | positivity | nlinarith [AddCircle.norm_le_half_period (x := x) 1 one_ne_zero])

lemma admits_trivial (χ : K →+ UnitAddCircle) : Admits (trivAV K) χ 0 := by
  intro z
  rcases eq_or_ne z 0 with rfl|h
  · simp
  simpa [trivAV,h] using circle_le_one (χ z)

lemma fourier_test : 1/8 < ‖fourier (1/3) 1‖ := by
  change 1/8 < ‖((1/3 * (1:ℂ).re : ℝ) : UnitAddCircle)‖
  rw [AddCircle.norm_eq]
  norm_num

def Market.cold (P : Market V S) : Session P ℂ where
  v := trivAV ℂ
  na := true
  k := 0
  knn := le_rfl
  kle := P.μpos.le
  nat := by
    intro _ n
    rcases eq_or_ne n 0 with rfl|h <;> simp [trivAV, *]
  arch := by simp
  test := ⟨_, admits_trivial _, fourier_test⟩

namespace Pattern

def asTensor (D : Pattern V) (K : Type) [Field K] : D.Y → K :=
  fun y => D.pat y

lemma nz (D : Pattern V) (K : Type) [Field K] : D.asTensor K ≠ 0 := by
  obtain ⟨y,h⟩ := D.hits
  exact Function.ne_iff.mpr ⟨y, by simp [asTensor,h]⟩

def place (D : Pattern V) (K : Type) [Field K] (i : V → S) : Goods S K :=
  pack (D.L.map i) (D.nz K)

end Pattern

open Modular

lemma error_dilate {d : ℕ} {x y : ℚ}
    (h : ‖res ((2^d)⁻¹ * x) - resQ y‖ ≤ err (2*d)) :
    Error d (x - 2^d * y) := by
  let z := (2^d)⁻¹ * (x:ℝ) - y
  have hz : ‖(z : UnitAddCircle)‖ ≤ err (2*d) := by
    change ‖res (_ - _)‖ ≤ _
    rw [map_sub]
    exact h
  rw [UnitAddCircle.norm_eq] at hz
  refine ⟨round z, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 2^d)
  rw [err, two_mul, pow_add, mul_inv, mul_inv_cancel_left₀ (by positivity)] at hh
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^d), ← abs_mul] at hh

  have e : 2^d * (z - round z) = x - 2^d * (y:ℝ) - 2^d * round z := by unfold z; field_simp <;> ring
  rw [e, abs_of_pos (by positivity : (0:ℝ) < 2^d)] at hh
  apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact hh

namespace Market

variable [Fintype V] [Nonempty V]

lemma detect (P : Market V S) (D : Pattern V) (n : ℕ)
    (hq : P.cold.raw ((D.place ℂ P.inc)^n) + P.μ * (2*(P.c*n:ℕ)) * log 2 ≤ P.m * n) :
    Approx (P.c*n) ((3*P.c + P.C)*n) (n/P.c)
      (D.L.pow n) (D.rat n) (P.L.pow n) (P.rat n) := by
  classical
  let T := tpow (D.asTensor ℂ) n
  let M := D.L.pow n
  rw [Pattern.place, pack_pow, Session.raw_pack] at hq
  have e : (D.L.map P.inc).pow n = M.map P.inc := (Layout.map_pi ..).symm
  rw [e] at hq
  let g (a : (Fin n → D.Y) × (Fin n → D.Y)) := if a.1 = a.2 then (1:ℕ) else 0
  have hg : Box ((M.map P.inc).prod (M.map P.inc)) g :=
    box_eq (M := M.map P.inc) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)

  let d := P.c*n
  let χ := fourier ((2^d)⁻¹)
  have ht : T ≠ 0 := tpow_ne_zero (D.nz ℂ) n
  have hs := P.cold.ask ht hg (admits_trivial χ) (2*d)
  obtain ⟨f,hf,he⟩ := hs.answer (n := n) (by
    unfold T d
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hq,P.mpos])
  have hm : Small d ((2:ℚ)^d) := (Whole.two_pow d).small (by rw [abs_of_pos (by positivity : (0:ℚ) < 2^d)])
  refine ⟨_, ((Pure.const _ hm).mix.mul hf).mono (by dsimp [d]; simp only [Nat.add_mul,Nat.mul_assoc]; omega) (by omega), fun x => ?_⟩
  rw [applyK, finsum_eq_sum_of_fintype]
  simp only [mul_assoc, ← Finset.mul_sum]
  apply error_dilate
  have hz : (T x).re = D.rat n x := by
    rw [show T x = ((↑(D.rat n x) : ℝ) : ℂ) by simp [T,Pattern.asTensor,Pattern.rat]]
    rfl
  have hresp : reply g χ T x = χ (T x) := by simp [reply,g,ite_smul]
  rw [← hz]
  specialize he x; rw [hresp] at he; exact he

lemma separate {D Y : Pattern V}
    (h : ¬ Comparison D.L (D.asTensor ℚ) Y.L (Y.asTensor ℚ))
    {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hd : 0 < δ)
    (i : V → S) (hi : ∃ f, f ∘ i = id) :
    ∃ P : Market V S, P.toPattern = Y ∧ P.inc = i ∧ P.m = m ∧
      r*m - δ ≤ P.cold.Q (r • lot (D.place ℂ i)) := by
  unfold Comparison at h
  rw [not_forall] at h
  obtain ⟨c,h⟩ := h
  obtain ⟨hc,h⟩ := Classical.not_imp.mp h
  have hn := not_exists.mp h (3*c+Y.C)
  rw [eventually_atTop] at hn
  push Not at hn
  choose k hk bad using fun n => hn (n+1)
  have kp n : 0 < (k n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.succ_pos n) (hk n)
  have kt : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show n ≤ k n from (hk n).trans' (Nat.le_succ _)) tendsto_id)
  let μ := δ / (r * (2*c*log 2))
  let P : Market V S :=
    { toPattern := Y
      m := m, mpos := hm
      c := c, cpos := hc
      μ := μ, μpos := by unfold μ; positivity
      ultra := Ultrafilter.of atTop
      ρ := fun n => r / k n
      ρpos := fun n => by have := kp n; positivity
      ρsmall := (tendsto_const_nhds.div_atTop kt).mono_left (Ultrafilter.of_le _)
      inc := i
      split := hi }
  have er n : P.ρ n * k n = r := div_mul_cancel₀ _ (kp n).ne'
  have t : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r) := by simp [er]
  refine ⟨P,rfl,rfl,rfl,ge_of_tendsto' (P.cold.limit (.pow t _)) (fun n => ?_)⟩
  have h : m * k n < P.cold.raw ((D.place ℂ i)^(k n)) + μ * (2*(c*k n:ℕ)) * log 2 :=
    lt_of_not_ge (fun h => bad n (P.detect D (k n) h))
  have hμ : μ * (r * (2*c*log 2)) = δ := div_mul_cancel₀ _ (by positivity)
  push_cast at h
  have v := mul_lt_mul_of_pos_left h (P.ρpos n)
  linarith only [v,hμ,congrArg (fun y => (m:ℝ)*y) (er n),congrArg (fun y => μ*y*(2*c*log 2)) (er n)]

end Market
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Characters -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open Module NumberField

lemma extend_character {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (χ : A →+ UnitAddCircle) (h : ∀ a, f a = 0 → χ a = 0) :
    ∃ ψ : B →+ UnitAddCircle, ∀ a, ψ (f a) = χ a := by
  let u := QuotientAddGroup.lift f.ker χ (fun _ => h _)
  have := (Baer.of_divisible UnitAddCircle).injective
  obtain ⟨v,hv⟩ := Injective.out (QuotientAddGroup.kerLift f).toIntLinearMap
    (QuotientAddGroup.kerLift_injective f) u.toIntLinearMap
  exact ⟨v.toAddMonoidHom, fun a => hv (a : A ⧸ f.ker)⟩

section normed

variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

lemma detect_one (x : E) (hx : 2 ≤ ‖x‖) (c : UnitAddCircle) :
    ∃ ψ : E →+ UnitAddCircle, ψ x = c ∧ ∀ y, ‖ψ y‖ ≤ ‖y‖ / 2 := by
  obtain ⟨g,hg,hxg⟩ := exists_dual_vector ℝ x (by linarith only [hx])
  change g x = ‖x‖ at hxg
  let r : ℝ := AddCircle.equivIco 1 0 c
  have hr : 0 ≤ r ∧ r < 0+1 := (AddCircle.equivIco 1 0 c).property
  let u := r / ‖x‖
  refine ⟨res.comp ((AddMonoidHom.mulLeft u).comp g.toLinearMap.toAddMonoidHom), ?_, ?_⟩
  · change res (u * g x) = _
    rw [hxg, show u * ‖x‖ = r from by exact div_mul_cancel₀ _ (by linarith only [hx])]
    exact AddCircle.coe_equivIco
  intro y
  have h := g.le_opNorm y; rw [Real.norm_eq_abs,hg] at h
  apply (norm_res (u * g y)).trans
  rw [abs_mul, abs_of_nonneg (by exact div_nonneg hr.1 (norm_nonneg x) : 0 ≤ u)]
  have : u ≤ 1/2 := by unfold u; rw [div_le_iff₀ (by linarith)]; linarith only [hr.2,hx]
  linarith only [mul_le_mul_of_nonneg_right this (abs_nonneg (g y)),h]

lemma extend_spaced {A : Type} [AddCommGroup A] [FiniteDimensional ℝ E]
    (n : ℕ) (hn : finrank ℝ E ≤ n)
    (f : A →+ E) (χ : A →+ UnitAddCircle)
    (h : ∀ a, ‖f a‖ < 16 ^ n → f a = 0 ∧ χ a = 0) :
    ∃ ψ : E →+ UnitAddCircle, (∀ a, ψ (f a) = χ a) ∧ ∀ y, ‖ψ y‖ ≤ ‖y‖ := by
  induction n using Nat.strong_induction_on generalizing E χ with
  | ind n ih =>
  by_cases trivial : ∀ a, f a = 0
  · exact ⟨0,fun a => (h a (by rw [trivial,norm_zero]; (first | linarith | positivity | ring_nf <;> linarith))).2.symm,fun y => by simp⟩
  push Not at trivial
  let R := {r | ∃ a, f a ≠ 0 ∧ r = ‖f a‖}
  let d := sInf R
  have low : ∀ r ∈ R, 16 ^ n ≤ r := by
    rintro _ ⟨a,ha,rfl⟩
    exact not_lt.mp fun hh => ha (h a hh).1
  have ne : R.Nonempty := ⟨_,trivial.choose,trivial.choose_spec,rfl⟩
  have hd : 16 ^ n ≤ d := le_csInf ne low
  have short y (hy : ‖f y‖ < d) : f y = 0 :=
    by_contradiction fun h => not_le.mpr hy (csInf_le ⟨_,low⟩ ⟨y,h,rfl⟩)
  obtain ⟨_,⟨a,ha,rfl⟩,hshort⟩ := exists_lt_of_csInf_lt ne (by linarith : d < d+1)

  let D := ℝ ∙ f a
  have dim : finrank ℝ (E ⧸ D) < n := by
    have hr : finrank ℝ D = 1 := finrank_span_singleton ha
    have := D.finrank_quotient_add_finrank
    omega
  let m := n - 1
  have ex : (16:ℝ) ^ n = 16 ^ m * 16 := by rw [← pow_succ, show m+1=n by omega]
  have ep : (1:ℝ) ≤ 16 ^ m := one_le_pow₀ (by norm_num)
  obtain ⟨u,hu,bnd⟩ := detect_one (f a) (by (first | linarith [low _ ⟨a,ha,rfl⟩] | positivity | nlinarith [low _ ⟨a,ha,rfl⟩])) (χ a)

  let π := ((1/2:ℝ) • D.mkQ).toAddMonoidHom
  have normπ y : ‖π y‖ = ‖D.mkQ y‖ / 2 := by
    change ‖(1/2:ℝ) • D.mkQ y‖ = _
    rw [norm_smul, Real.norm_eq_abs]
    (first | linarith | positivity | ring_nf <;> linarith)

  suffices ok : ∀ y, ‖(π.comp f) y‖ < 16 ^ m →
      (π.comp f) y = 0 ∧ (χ - u.comp f) y = 0 by
    obtain ⟨v,hv,bv⟩ := ih m (by omega) (E := E ⧸ D) (by omega) (π.comp f) (χ - u.comp f) ok
    refine ⟨u + v.comp π, fun y => ?_, fun y => ?_⟩
    · exact (add_eq_of_eq_sub' (hv y))
    apply (norm_add_le _ _).trans ((add_le_add (bnd y) (bv _)).trans ?_)
    rw [normπ]
    have : ‖D.mkQ y‖ ≤ ‖y‖ := Submodule.Quotient.norm_mk_le _ _
    (first | linarith | positivity | ring_nf <;> linarith)

  intro y hy
  rw [AddMonoidHom.coe_comp, Function.comp_apply, normπ] at hy
  obtain ⟨z,hz,bz⟩ := Submodule.Quotient.norm_mk_lt (D.mkQ (f y)) zero_lt_one
  have he : f y - z ∈ D := (Submodule.Quotient.eq _).mp hz.symm
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp he
  let b := y - round r • a
  have hz' : f b = 0 := by
    apply short
    have ee : f b = z + (r - round r) • f a := by
      rw [sub_smul, hr, Int.cast_smul_eq_zsmul]
      simp only [b,map_sub,map_zsmul]
      abel
    rw [ee]
    apply (norm_add_le ..).trans_lt
    rw [norm_smul, Real.norm_eq_abs]
    (first | linarith [abs_sub_round r,norm_nonneg (f a)] | positivity | nlinarith [abs_sub_round r,norm_nonneg (f a)])
  have hb := (h b (by rw [hz',norm_zero]; (first | linarith | positivity | ring_nf <;> linarith))).2
  have e : f y = round r • f a :=
    sub_eq_zero.mp (by rwa [← map_zsmul, ← map_sub])
  have e' : χ y = round r • χ a :=
    sub_eq_zero.mp (by rwa [← map_zsmul, ← map_sub])
  have p0 : π (f a) = 0 := by
    change (1/2:ℝ) • D.mkQ (f a) = _
    have : D.mkQ (f a) = 0 := (Submodule.Quotient.mk_eq_zero ..).mpr (Submodule.mem_span_singleton_self _)
    rw [this,smul_zero]
  constructor
  · rw [AddMonoidHom.comp_apply,e,map_zsmul,p0,zsmul_zero]
  simp [e,e',hu]

end normed

def ball (p : Nat.Primes) (β : ℝ) : AddSubgroup (Cp p) :=
  { add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
    carrier := {x | ‖x‖ < exp (-β)}
    zero_mem' := by simp [Real.exp_pos]
    neg_mem' := by simp }

abbrev LocalCode (p : Nat.Primes) (β : ℝ) := Cp p ⧸ ball p β
def localMap (p : Nat.Primes) (β : ℝ) : Cp p →+ LocalCode p β := QuotientAddGroup.mk' _

lemma local_zero (p : Nat.Primes) (β : ℝ) (x : Cp p) :
    localMap p β x = 0 ↔ ‖x‖ < exp (-β) :=
  QuotientAddGroup.eq_zero_iff _

lemma local_admits {p : Nat.Primes} {β : ℝ} (χ : LocalCode p β →+ UnitAddCircle) :
    Admits (NormedField.toAbsoluteValue _) (χ.comp (localMap p β)) β := by
  intro x
  change ‖χ (localMap p β x)‖ ≤ exp β * ‖x‖
  rcases lt_or_ge ‖x‖ (exp (-β)) with h|h
  · rw [(local_zero ..).mpr h, map_zero, norm_zero]
    positivity
  rw [Real.exp_neg] at h
  exact (circle_le_one _).trans ((inv_mul_cancel₀ (Real.exp_pos β).ne').symm.le.trans
    ((mul_le_mul_of_nonneg_right h (Real.exp_pos β).le).trans_eq (mul_comm ..)))

lemma local_test (p : Nat.Primes) :
    ∃ χ : Cp p →+ UnitAddCircle, Admits (NormedField.toAbsoluteValue _) χ 0 ∧ 1/8 < ‖χ 1‖ := by
  let k := round ((p.val : ℝ) / 2)
  let r := (k : ℝ) / p.val
  let χ := res.comp ((AddMonoidHom.mulLeft r).comp (Int.castRingHom ℝ).toAddMonoidHom)
  let f := (localMap p 0).comp (Int.castRingHom _).toAddMonoidHom
  have hp : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  have sep : 1/8 < ‖χ 1‖ := by
    change 1/8 < ‖((r * ((1:ℤ):ℝ) : ℝ) : UnitAddCircle)‖
    rw [Int.cast_one,mul_one,UnitAddCircle.norm_eq]
    have hp' : 0 < (p.val:ℝ) := by linarith
    have hk : |(p.val:ℝ)/2 - (k:ℝ)| ≤ 1/2 := abs_sub_round _
    have hr : 1/4 ≤ r := (le_div_iff₀ hp').mpr (by linarith only [hp,(abs_le.mp hk).2])
    have hu : r ≤ 3/4 := (div_le_iff₀ hp').mpr (by linarith only [hp,(abs_le.mp hk).1])
    rcases le_or_gt (round r) 0 with h|h
    · have h' : (round r:ℝ) ≤ 0 := by exact_mod_cast h
      linarith only [hr,h',le_abs_self (r - (round r:ℝ))]
    · have h' : 1 ≤ (round r:ℝ) := by exact_mod_cast (show 1 ≤ round r by omega)
      linarith only [hu,h',neg_le_abs (r - (round r:ℝ))]
  have kernel (n : ℤ) (hn : f n = 0) : χ n = 0 := by
    have h := (local_zero p 0 n).mp hn; rw [neg_zero,Real.exp_zero] at h
    obtain ⟨t,rfl⟩ := not_not.mp (mt cp_norm_int_unit.mpr h.ne)
    change ((r * (((p.val:ℤ)*t : ℤ):ℝ) : ℝ) : UnitAddCircle) = 0
    rw [show r * (((p.val:ℤ)*t:ℤ):ℝ) = (((k*t:ℤ)):ℝ) from by
      have hp' : 0 < (p.val:ℝ) := by linarith
      unfold r; push_cast; field_simp]
    rw [← norm_eq_zero, UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero]
  obtain ⟨ψ,hψ⟩ := extend_character f χ kernel
  exact ⟨_,local_admits ψ,by simpa [← hψ, f] using sep⟩

structure Air (K : Type) [Field K] where
  L : Type
  [field : Field L]
  σ : K →+* L
  v : AbsoluteValue L ℝ
  na : Bool
  nat : na = true → ∀ n : ℕ, v n ≤ 1
  arch : na = false → ∀ n : ℕ, v n = n
  test : ∃ χ : L →+ UnitAddCircle, Admits v χ 0 ∧ 1/8 < ‖χ 1‖

instance (a : Air K) : Field a.L := a.field

def warm : Place K → Air K
  | .arch σ =>
    { L := ℂ
      σ := σ
      v := NormedField.toAbsoluteValue ℂ
      na := false
      nat := by simp
      arch := fun _ n => Complex.norm_natCast n
      test := ⟨fourier (1/3), by
        intro z
        change ‖res (1/3 * z.re)‖ ≤ exp 0 * ‖z‖
        rw [Real.exp_zero]
        exact (norm_res _).trans (by
          rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
          linarith only [Complex.abs_re_le_norm z,norm_nonneg z]), fourier_test⟩ }
  | .fin e =>
    { L := Cp e.1
      σ := e.2
      v := cpAbsoluteValue e.1
      na := true
      nat := fun _ => cpAbsoluteValue_nat_le_one e.1
      arch := by simp
      test := local_test _ }

variable [NumberField K]

def arch0 (K : Type) [Field K] [NumberField K] : Arch K := Classical.ofNonempty

def cold (K : Type) [Field K] [NumberField K] : Air K where
  L := ℂ
  σ := arch0 K
  v := OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ
  na := true
  nat := by
    intro _ n
    rcases eq_or_ne n 0 with rfl|h <;> simp [OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV, *]
  arch := by simp
  test := ⟨_,admits_trivial _,fourier_test⟩

private def ia : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
private def ip : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩

def spots (s : Finset (FinPlace K)) : Finset (Place K) :=
  Finset.disjUnion (Finset.univ.map ia) (s.map ip) (by simp [Finset.disjoint_left,ia,ip])

lemma sum_spots {G : Type*} [AddCommMonoid G] (s : Finset (FinPlace K)) (f : Place K → G) :
    ∑ w ∈ spots s, f w = (∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v) := by
  erw [spots, Finset.sum_disjUnion]
  exact congrArg₂ (· + ·) (Finset.sum_map Finset.univ ia f) (Finset.sum_map s ip f)

@[simp] lemma spots_arch (s : Finset (FinPlace K)) (σ : Arch K) : .arch σ ∈ spots s := by
  exact Finset.mem_disjUnion.mpr (.inl (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩))
@[simp] lemma spots_fin (s : Finset (FinPlace K)) (v : FinPlace K) :
    .fin v ∈ spots s ↔ v ∈ s := by
  constructor
  · intro h
    rcases Finset.mem_disjUnion.mp h with a|a
    · obtain ⟨σ,_,ha⟩ := Finset.mem_map.mp a
      change Place.arch σ = Place.fin v at ha
      cases ha
    · obtain ⟨w,hw,ha⟩ := Finset.mem_map.mp a
      exact Place.fin.inj ha ▸ hw
  · intro h
    exact Finset.mem_disjUnion.mpr (.inr (Finset.mem_map.mpr ⟨v,h,rfl⟩))

lemma spots_ne (s : Finset (FinPlace K)) : (spots s).Nonempty := ⟨_,spots_arch s (arch0 K)⟩

lemma spots_log_nonneg (s : Finset (FinPlace K)) (x : 𝓞 K) :
    0 ≤ ∑ w ∈ spots s, log (w.abs x) := by
  classical
  let f (w : Place K) := log (w.abs x)
  have hf : (Function.support f).Finite := cofinite_log _
  let t := spots s ∪ hf.toFinset
  have e : ∑ w ∈ t, f w = 0 :=
    (finsum_eq_sum_of_support_subset f fun _ h => Finset.mem_union_right _
      (hf.mem_toFinset.mpr h)).symm.trans (finsum_log _)
  have hh : ∑ w ∈ t \ spots s, f w ≤ 0 := by
    apply Finset.sum_nonpos
    rintro (σ|v) h
    · simp at h
    exact Real.log_nonpos ((Place.fin v).abs.nonneg _) (finEmb_norm_le_one v.2 x)
  rw [Finset.sum_sdiff_eq_sub (show spots s ⊆ t from Finset.subset_union_left),e] at hh
  exact sub_nonpos.mp hh

def gap (K : Type) [Field K] [NumberField K] : ℝ :=
  16 ^ finrank ℝ (Arch K → ℂ)

private def assemble (a : Arch K → ℂ →+ UnitAddCircle)
    (b : ∀ v : FinPlace K, Cp v.1 →+ UnitAddCircle) :
    ∀ w : Place K, (warm w).L →+ UnitAddCircle
  | .arch σ => a σ
  | .fin e => b e

lemma decompose (s : Finset (FinPlace K)) (β : Place K → ℝ)
    (hb : ∑ _ ∈ spots s, log (gap K) ≤ ∑ w ∈ spots s, β w)
    (χ : 𝓞 K →+ UnitAddCircle) :
    ∃ ψ : ∀ w : Place K, (warm w).L →+ UnitAddCircle,
      (∀ w ∈ spots s, Admits (warm w).v (ψ w) (β w)) ∧
      ∀ x, ∑ w ∈ spots s, ψ w ((warm w).σ (x:𝓞 K)) = χ x := by
  classical
  let D (σ : Arch K) := AddMonoidHom.mulLeft (exp (β (.arch σ)) : ℂ)
  let inc := (algebraMap (𝓞 K) K).toAddMonoidHom
  let F : 𝓞 K →+ (Arch K → ℂ) :=
    .pi fun σ => (D σ).comp (σ.toAddMonoidHom.comp inc)
  let loc (v : s) := localMap v.val.1 (β (.fin v))
  let G := AddMonoidHom.pi fun v => (loc v).comp (v.val.2.toAddMonoidHom.comp inc)

  have sep (x : 𝓞 K) (hx : G x = 0) (hx' : ‖F x‖ < gap K) : x = 0 := by
    by_contra ne
    have hg : 1 ≤ gap K := one_le_pow₀ (by norm_num)
    have : (∑ w ∈ spots s, (log (w.abs x) + β w)) < ∑ _ ∈ spots s, log (gap K) := by
      apply Finset.sum_lt_sum_of_nonempty (spots_ne s)
      intro w hw
      rw [add_comm, ← Real.exp_lt_exp, Real.exp_add, Real.exp_log (by linarith only [hg] : 0 < gap K),
        Real.exp_log (show 0 < w.abs (x:K) from w.abs.pos (fun h => ne (Subtype.ext h)))]
      cases w with
      | arch σ =>
        have := (norm_le_pi_norm (F x) σ).trans_lt hx'
        change ‖(exp (β (.arch σ)) : ℂ) * σ x‖ < gap K at this
        rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at this
      | fin v =>
        have := (local_zero _ (β (.fin v)) (v.2 x)).mp
          (congrFun hx ⟨v,(spots_fin ..).mp hw⟩)
        rw [Real.exp_neg] at this
        rw [Place.fin_abs]
        apply lt_of_lt_of_le _ hg
        exact (mul_lt_mul_of_pos_left this (Real.exp_pos _)).trans_eq
          (mul_inv_cancel₀ (Real.exp_pos _).ne')

    rw [Finset.sum_add_distrib] at this
    (first | linarith [spots_log_nonneg s x] | positivity | nlinarith [spots_log_nonneg s x])

  let i := G.ker.subtype
  obtain ⟨u,hu,bu⟩ := extend_spaced _ le_rfl (F.comp i) (χ.comp i) (fun a h => by
    have : a = 0 := Subtype.ext (sep a a.property h)
    simp [this])
  obtain ⟨v,hv⟩ := extend_character G (χ - u.comp F)
    (fun x hx => sub_eq_zero.mpr (hu ⟨x,hx⟩).symm)

  let a σ := u.comp ((AddMonoidHom.single (fun _ => ℂ) σ).comp (D σ))
  let b (e : s) :=
    (v.comp (AddMonoidHom.single
      (fun i : s => LocalCode i.val.1 (β (.fin i))) e)).comp (loc e)
  let ψ := assemble a (fun e => if h : e ∈ s then b ⟨e,h⟩ else 0)
  refine ⟨ψ, ?_, fun x => ?_⟩
  · rintro (σ|e) h
    · intro z; change ℂ at z
      apply (bu (Pi.single σ (D σ z))).trans
      rw [Pi.norm_single]
      change ‖(exp (β (.arch σ)) : ℂ) * (z:ℂ)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact le_rfl
    dsimp only [ψ,assemble]
    rw [dite_eq_left ((spots_fin ..).mp h)]
    apply local_admits

  rw [sum_spots, ← s.sum_attach]

  refine Eq.trans ?_ (show u (F x) + v (G x) = χ x from add_eq_of_eq_sub' (hv x))
  congr 1
  · rw [← Finset.univ_sum_single (F x), map_sum]; rfl
  rw [← Finset.univ_sum_single (G x), map_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [ψ,assemble]
  rw [dite_eq_left e.property]
  rfl

end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Compare -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice NumberField Filter Topology

def domestic (S K : Type) [Field K] : Submonoid (Goods S K) where
  carrier := {g | ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
    g = pack L h ∧ ∀ x, IsIntegral ℤ (T x)}
  one_mem' := ⟨Unit, inferInstance, .subsingle .., fun _ => 1,
    Function.ne_iff.mpr ⟨(),one_ne_zero⟩,rfl,fun _ => isIntegral_one⟩
  mul_mem' := by
    rintro _ _ ⟨X,_,L,T,h,rfl,ht⟩ ⟨Y,_,M,U,i,rfl,hu⟩
    exact ⟨_,inferInstance,L.prod M,tmul T U,OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero h i,rfl,
      fun x => (ht x.1).mul (hu x.2)⟩

abbrev Domestic (S K : Type) [Field K] := (domestic S K : Type _)

def dpack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) : Domestic S K :=
  ⟨pack L h,_,Fintype.ofFinite _,L,T,h,rfl,ht⟩

lemma domestic_presentation (g : Domestic S K) :
    ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0), ∃ ht,
      g = dpack L h ht := by
  obtain ⟨X,_,L,T,h,e,ht⟩ := g.property
  exact ⟨X,inferInstance,L,T,h,ht,Subtype.ext e⟩

namespace Air
variable (a : Air K)

lemma nz {T : X → K} (h : T ≠ 0) : a.σ ∘ T ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨x,(map_ne_zero a.σ).mpr hx⟩

def embed : Domestic S K →* Goods S a.L :=
  ((Obj.base a.σ).toMonoidHom.comp
    ((goods _ _).subtype.comp (domestic _ _).subtype)).codRestrict (goods ..)
    (fun g => mt (Obj.base_eq_zero _ _).mp g.val.property)

lemma embed_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.embed (dpack L h ht) = pack L (a.nz h) := rfl

end Air

def bulk : Stock (Domestic S K) →ₗ[ℝ] ℝ := bill (fun x => size x.val)

lemma bulk_nn {x : Stock (Domestic S K)} (hx : 0 ≤ x) : 0 ≤ bulk x :=
  bill_nn hx (fun _ => size_nonneg _)

lemma bulk_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    bulk (lot (dpack L h ht)) = fmt X := (bill_lot ..).trans (size_pack L h)

abbrev Temp (P : Market V S) := Set.Icc 0 P.μ

def Market.frozen (P : Market V S) : Temp P := ⟨0,le_rfl,P.μpos.le⟩

def Market.tax (P : Market V S) := 1 + 2*P.m*P.c / (P.μ * log 2)

lemma Market.tax_pos (P : Market V S) : 0 < P.tax := by
  unfold tax
  have hm := P.mpos
  have hμ := P.μpos
  have hl := log2pos
  positivity

namespace Air
variable (a : Air K) (k : Temp P)

lemma bulk_eq (x : Stock (Domestic S K)) :
    bill size (ship a.embed x) = bulk x := by
  rw [bill_ship]
  unfold bulk
  congr 2
  funext g
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  exact (size_pack L (a.nz h)).trans (size_pack L h).symm

def session : Session P a.L where
  v := a.v
  na := a.na
  k := k
  knn := k.property.1
  kle := k.property.2
  nat := a.nat
  arch := a.arch
  test := a.test

lemma session_k : (a.session k).k = k := rfl

def Q (x : Stock (Domestic S K)) : ℝ :=
  (a.session k).Q (ship a.embed x)

def height : Stock (Domestic S K) →ₗ[ℝ] ℝ :=
  (bill (a.session k).high).comp (ship a.embed)

lemma height_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.height k (lot (dpack L h ht)) = (a.session k).ht (a.σ ∘ T) := by
  rw [height,LinearMap.comp_apply,ship_lot,bill_lot,embed_pack,Session.high_pack]

def raw (g : Domestic S K) := (a.session k).raw (a.embed g)

variable [Fintype V] [Nonempty V]

lemma raw_pack [Fintype X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.raw k (dpack L h ht) = (a.session k).q L (a.σ ∘ T) :=
  (a.session k).raw_pack L (a.nz h)

lemma limit {g : ℕ → Domestic S K} {x} (hg : Rate P g x) :
    Tendsto (fun n => P.ρ n * a.raw k (g n)) P.ultra (𝓝 (a.Q k x)) :=
  (a.session k).limit (hg.map a.embed)

lemma Q_inc {x y : Stock (Domestic S K)} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    k.val * a.height k y ≤ a.Q k (x+y) - a.Q k x ∧
      a.Q k (x+y) - a.Q k x ≤ k.val * a.height k y + P.spread * bulk y := by
  unfold Q
  rw [map_add, ← a.bulk_eq]
  exact (a.session k).Q_inc (ship_nn _ hx) (ship_nn _ hy)

variable [NumberField K]

lemma raw_upper (g : Domestic S K) :
    a.raw k g ≤ (cold K).raw P.frozen g + k.val *
      ((a.session k).high (a.embed g) + P.tax * size (a.embed g) + 3 * log 2) := by
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  rw [raw_pack,raw_pack,embed_pack,size_pack,Session.high_pack]
  let a₀ := cold K
  let s₀ := a₀.session P.frozen
  let q := s₀.q L (a₀.σ ∘ T)
  have zero : s₀.k = 0 := rfl
  have low : -(P.μ * 3 * log 2) ≤ q := by
    have := (s₀.good L (a₀.nz h)).lower (a₀.nz h)
    rw [zero] at this
    unfold q
    linarith only [this]
  let H := (a.session k).ht (a.σ ∘ T)
  change _ ≤ q + k.val * (H + _ + _)
  refine (a.session k).upper (a.nz h) ?_
  intro A M f hf χ β hχ τ
  by_cases tiny : Tiny (reply f χ (a.σ ∘ T)) τ
  · exact .inl tiny
  have fee : 0 ≤ H + β + τ*log 2 + fmt X := Session.fee (a.nz h) hf hχ tiny

  obtain ⟨ψ,hψ⟩ := extend_character a₀.σ.toAddMonoidHom (χ.comp a.σ.toAddMonoidHom)
    (fun x hx => by rw [(map_eq_zero a₀.σ).mp hx, map_zero])

  rw [session_k]
  let cap := (P.tax - 1) * fmt X + 3 * log 2
  have pos : 0 ≤ k.val := k.property.1
  rcases le_total (τ * log 2) cap with short|long
  · change ∀ x, ψ (a₀.σ x) = χ (a.σ x) at hψ
    have hc := s₀.ask (a₀.nz h) hf (admits_trivial ψ) τ
    rw [show reply f χ (a.σ ∘ T) = reply f ψ (a₀.σ ∘ T) by
      funext; simp [reply,hψ]]
    apply hc.mono
    rw [mul_zero]
    change q + 0 + _ ≤ _
    have u := mul_le_mul_of_nonneg_left short pos
    unfold cap at u
    linarith only [mul_nonneg pos fee,u]
  · have hh : P.m * P.c * bits X ≤ P.μ * (cap - 3*log 2) := by
      apply (mul_le_mul_of_nonneg_left (show (bits X : ℝ) ≤ 2*fmt X/log 2 from
        by exact (le_div_iff₀ log2pos).mpr (bits_le X))
        (show 0 ≤ P.m * P.c from mul_nonneg P.mpos.le (Nat.cast_nonneg _))).trans
      unfold cap Market.tax
      have hl := log2pos
      have hμ := P.μpos
      apply le_of_eq
      field_simp
      <;> ring
    apply (Session.direct hf χ _ τ).mono
    have u := mul_nonneg (sub_nonneg.mpr k.property.2) (sub_nonneg.mpr long)
    unfold cap at u hh
    linarith only [low,hh,u,mul_nonneg pos fee]

lemma Q_upper {x : Stock (Domestic S K)} (hx : 0 ≤ x) :
    a.Q k x ≤ (cold K).Q P.frozen x + k.val * (a.height k x + P.tax * bulk x) := by
  obtain ⟨g,hg⟩ := P.realize hx
  have hfmt := ((hg.map a.embed).cost _ size_mul).const_mul P.tax
  rw [a.bulk_eq] at hfmt
  have h := (((hg.map a.embed).cost _ (a.session k).high_mul).add hfmt).add
    (P.ρsmall.mul_const (3*log 2))
  rw [zero_mul, add_zero] at h
  apply le_of_tendsto_of_tendsto' (a.limit k hg)
    (((cold K).limit _ hg).add (h.const_mul k.val))
  intro n
  linarith only [mul_le_mul_of_nonneg_left (a.raw_upper k (g n)) (P.ρpos n).le]

lemma raw_product (hk : 0 < k.val) (s : Finset (FinPlace K)) (g : Domestic S K) :
    ∑ _ ∈ spots s, (cold K).raw P.frozen g ≤
      ∑ w ∈ spots s, ((warm w).raw k g +
        (P.fee * bits (spots s) + 1 + k.val * log (gap K))) := by
  let a₀ := cold K
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  let q (w : Place K) := (warm w).raw k (dpack L h ht)
  let q₀ := (a₀.session P.frozen).q L (a₀.σ ∘ T)
  let d := P.fee * bits (spots s)
  rw [raw_pack]
  change ∑ _ ∈ _, q₀ ≤ ∑ w ∈ _, (q w + (d + 1 + _))
  let β w := (q₀ - d - 1 - q w) / k.val
  have eq w : q w + k.val * β w = q₀ - d - 1 := by
    unfold β
    rw [mul_div_cancel₀ _ hk.ne']
    ring

  suffices lo : ∑ w ∈ spots s, β w < ∑ _ ∈ spots s, log (gap K) by
    have better : ∑ w ∈ spots s, k.val * β w ≤ ∑ _ ∈ spots s, k.val * log (gap K) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_le_mul_iff_right₀ hk]
      exact lo.le
    simp_rw [← add_assoc]
    rw [Finset.sum_add_distrib]
    apply (add_le_add (le_refl _) better).trans'
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => by (first | linarith [eq w] | positivity | nlinarith [eq w])

  by_contra! hi
  suffices q₀ ≤ q₀ - 1 from by linarith
  apply (a₀.session P.frozen).upper (a₀.nz h)
  intro A M f hf χ b _
  obtain ⟨ψ,hψ,sum⟩ := decompose s β hi
    ((χ.comp a₀.σ.toAddMonoidHom).comp (algebraMap (𝓞 K) K).toAddMonoidHom)
  have warm_q (w : spots s) : P.Quote M (reply f (ψ w) ((warm w.val).σ ∘ T)) (q₀ - d - 1) := by
    rw [← eq w.val]; dsimp only [q]; rw [raw_pack]
    exact ((warm w.val).session k).ask ((warm w.val).nz h) hf (hψ w w.property)
  apply (Market.quote_sum (card_le_bits _) warm_q).adjust
  · intro y
    simp only [reply,Function.comp_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.smul_sum]
    have hh := sum ⟨_,ht x⟩
    rw [← Finset.sum_attach] at hh
    exact congrArg _ hh.symm
  · rw [show (a₀.session P.frozen).k = 0 from rfl]
    (first | linarith | positivity | ring_nf <;> linarith)

lemma Q_product (hk : 0 < k.val) (s : Finset (FinPlace K))
    {x : Stock (Domestic S K)} (hx : 0 ≤ x) :
    ∑ _ ∈ spots s, (cold K).Q P.frozen x ≤ ∑ w ∈ spots s, (warm w).Q k x := by
  obtain ⟨g,hg⟩ := P.realize hx
  let C := P.fee * bits (spots s) + 1 + k.val * log (gap K)
  have h (w : Place K) :
      Tendsto (fun n => P.ρ n * ((warm w).raw k (g n) + C))
        P.ultra (𝓝 ((warm w).Q k x)) := by
    simpa only [zero_mul, add_zero, mul_add] using
      ((warm w).limit k hg).add (P.ρsmall.mul_const C)
  apply le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ (fun _ _ => (cold K).limit _ hg))
    (tendsto_finsetSum _ (fun w _ => h w))
  intro n
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (raw_product k hk s _) (P.ρpos n).le

end Air
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Game -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

abbrev Toss (I : Type) [Fintype I] : Type := OAI.finiteSimplex I

variable {I J : Type} [Fintype I] [Fintype J]

namespace Toss
variable (μ : Toss I)
variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

instance : FunLike (Toss I) I ℝ where
  coe μ := μ.val
  coe_injective := Subtype.val_injective

theorem total : ∑ i, μ i = 1 := μ.property.2

instance : CompactSpace (Toss I) :=
  isCompact_iff_compactSpace.mp (OAI.isCompact_finiteSimplex I)

def avg (f : I → E) := ∑ i, μ i • f i

lemma avg_congr {f g : I → E} (h : ∀ i, μ i ≠ 0 → f i = g i) :
    μ.avg f = μ.avg g :=
  Finset.sum_congr rfl fun i _ => by
    rcases eq_or_ne (μ i) 0 with z|z
    · simp [z]
    rw [h i z]

lemma const (x : E) : μ.avg (fun _ => x) = x := by
  rw [avg,← Finset.sum_smul,μ.total,one_smul]

lemma linear (p : E →ₗ[ℝ] F) (f : I → E) :
    p (μ.avg f) = μ.avg (fun i => p (f i)) := by simp [avg]

lemma add (f g : I → E) : μ.avg (fun i => f i + g i) = μ.avg f + μ.avg g := by
  simp [avg, smul_add, Finset.sum_add_distrib]

lemma sub (f g : I → ℝ) : μ.avg (fun i => f i - g i) = μ.avg f - μ.avg g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

lemma mul (c : ℝ) (f : I → ℝ) : μ.avg (fun i => c * f i) = c * μ.avg f := by
  simp only [avg,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by (first | linarith | positivity | ring_nf <;> linarith)

lemma nn (i) : 0 ≤ μ i := μ.property.1 i

lemma mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : μ.avg f ≤ μ.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nn i)

lemma le {f : I → ℝ} {c} (h : ∀ i, f i ≤ c) : μ.avg f ≤ c :=
  (μ.mono h).trans_eq (μ.const c)

lemma ge {f : I → ℝ} {c} (h : ∀ i, c ≤ f i) : c ≤ μ.avg f :=
  (μ.const c).symm.trans_le (μ.mono h)

lemma maximal {f : I → ℝ} (h : ∀ i, f i ≤ μ.avg f) {i} (hi : μ i ≠ 0) :
    ∀ j, f j ≤ f i := by
  by_contra! bad
  obtain ⟨j,hj⟩ := bad
  have hh : μ.avg f < μ.avg (fun _ => μ.avg f) :=
    Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nn i))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hj.trans_le (h j)) ((μ.nn i).lt_of_ne hi.symm)⟩
  rw [const] at hh
  exact lt_irrefl _ hh

open scoped Classical

def point (i : I) : Toss I := OAI.finiteSimplex.vertex i

lemma point_avg (i : I) (f : I → E) : (point i).avg f = f i := by
  classical
  change (∑ j, (Pi.single i (1 : ℝ) : I → ℝ) j • f j) = f i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h, zero_smul]
  · simp

def blend (ν : Toss I) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Toss I :=
  ⟨fun i => t * μ i + (1 - t) * ν i, by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg h0 (μ.nn i))
        (mul_nonneg (sub_nonneg.mpr h1) (ν.nn i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.total, ν.total]
      ring⟩

lemma blend_avg (ν : Toss I) (t : ℝ) (h0 h1) (f : I → E) :
    (μ.blend ν t h0 h1).avg f = t • μ.avg f + (1-t) • ν.avg f := by
  change (∑ i, (t * μ i + (1-t) * ν i) • f i) = _
  simp only [add_smul,mul_smul,avg,Finset.sum_add_distrib,Finset.smul_sum]

def bind (ν : I → Toss J) : Toss J :=
  ⟨fun j => μ.avg (fun i => ν i j),
    fun j => μ.ge (fun i => (ν i).nn j), by
      dsimp only [avg]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,Toss.total,smul_eq_mul,mul_one]⟩

lemma bind_avg (ν : I → Toss J) (f : J → E) :
    (μ.bind ν).avg f = μ.avg (fun i => (ν i).avg f) := by
  change (∑ j, (∑ i, μ i * ν i j) • f j) = _
  simp only [avg, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

def map (g : I → J) := μ.bind (point ∘ g)

lemma map_avg (g : I → J) (f : J → E) :
    (μ.map g).avg f = μ.avg (fun i => f (g i)) := by
  simp only [map,bind_avg,Function.comp_apply,point_avg]

end Toss

abbrev Bundle (S K : Type) [Field K] := Stock (Domestic S K)

structure Game (S K : Type) [Field K] (I : Type) where
  lot : I → Bundle S K
  nn : ∀ i, 0 ≤ lot i
  score : I → ℝ

abbrev Ticket (S K : Type) [Field K] := Bundle S K →ₗ[ℝ] ℝ

def Air.ticket (a : Air K) {k : ℝ} (p : QPrice S a.v a.na k) : Ticket S K :=
  (bill (value p)).comp (ship a.embed)

lemma Air.ticket_pack (a : Air K) {k : ℝ} (p : QPrice S a.v a.na k) [Finite X]
    (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.ticket p (lot (dpack L h ht)) = p.real L (a.σ ∘ T) := by
  rw [ticket,LinearMap.comp_apply,ship_lot,bill_lot,embed_pack,value_pack]

namespace Game

def zero (S K : Type) [Field K] : Game S K Unit where
  lot := fun _ => 0
  nn := fun _ => le_rfl
  score := fun _ => 0

variable (G : Game S K I) (H : Game S K J)

def stock (μ : Toss I) := μ.avg G.lot

lemma stock_nn (μ : Toss I) : 0 ≤ G.stock μ :=
  Finset.sum_nonneg fun i _ => smul_nonneg (μ.nn i) (G.nn i)

lemma offers : Offers G.stock :=
  Offers.sum (fun i _ => (Offers.const _).smul
    ((continuous_apply i).comp continuous_subtype_val))

lemma score_cont : Continuous fun μ : Toss I => μ.avg G.score :=
  continuous_finsetSum _ (fun i _ =>
    (((continuous_apply i).comp continuous_subtype_val).smul continuous_const))

def reward (p : Ticket S K) (i : I) := p (G.lot i) + G.score i

lemma reward_avg (p : Ticket S K) (μ : Toss I) :
    μ.avg (G.reward p) = p (G.stock μ) + μ.avg G.score := by
  rw [stock,Toss.linear,← Toss.add]; rfl

def play (p : Ticket S K) := ⨆ i, G.reward p i

lemma le_play (p : Ticket S K) (i : I) : G.reward p i ≤ G.play p :=
  le_ciSup (Set.finite_range _).bddAbove i

def winnings (a : Air K) (k : Temp P) (μ : Toss I) (ν : Toss J) : ℝ :=
  a.Q k (G.stock μ + H.stock ν) + (μ.avg G.score + ν.avg H.score)

def pot (a : Air K) (k : Temp P) : ℝ :=
  ⨆ e : Toss I × Toss J, G.winnings H a k e.1 e.2

def solo (a : Air K) (k : Temp P) (μ : Toss I) :=
  a.Q k (G.stock μ) + μ.avg G.score

lemma winnings_zero (a : Air K) (k : Temp P) (μ : Toss I) (ν : Toss Unit) :
    G.winnings (zero S K) a k μ ν = G.solo a k μ := by
  simp [winnings,solo,stock,zero,Toss.const]

private lemma auction (a : Air K) :
    Auction (fun e : Toss I × Toss J => ship a.embed (G.stock e.1 + H.stock e.2))
      (fun e => e.1.avg G.score + e.2.avg H.score) := by
  refine ⟨((G.offers.comp continuous_fst).add (H.offers.comp continuous_snd)).via _,
    fun _ => ship_nn _ (add_nonneg (G.stock_nn _) (H.stock_nn _)),
    (G.score_cont.comp continuous_fst).add (H.score_cont.comp continuous_snd), ?_⟩
  rintro ⟨μ,ν⟩ ⟨u,v⟩ t h0 h1
  refine ⟨(μ.blend u t h0 h1, ν.blend v t h0 h1), ?_, ?_⟩
  · rw [← map_smul,← map_smul,← map_add]
    simp only [stock,Toss.blend_avg,smul_add]
    rw [add_add_add_comm]
  · simp only [Toss.blend_avg,smul_eq_mul]
    (first | linarith | positivity | ring_nf <;> linarith)

section
variable [Nonempty I] [Nonempty J] [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
variable (a : Air K) (k : Temp P)

lemma winner :
    ∃ (p : QPrice S a.v a.na k) (μ : Toss I) (ν : Toss J),
      (∀ u v, G.winnings H a k u v ≤ G.winnings H a k μ ν) ∧
      (∀ i, G.reward (a.ticket p) i ≤ μ.avg (G.reward (a.ticket p))) ∧
      (∀ j, H.reward (a.ticket p) j ≤ ν.avg (H.reward (a.ticket p))) := by
  obtain ⟨p,⟨μ,ν⟩,hm,hr⟩ := (a.session k).supports (G.auction H a)

  change QPrice S a.v a.na k at p
  have h (u : Toss I) (v : Toss J) :
      u.avg (G.reward (a.ticket p)) + v.avg (H.reward (a.ticket p)) ≤
        μ.avg (G.reward (a.ticket p)) + ν.avg (H.reward (a.ticket p)) := by
    rw [reward_avg,reward_avg,reward_avg,reward_avg]
    rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    rw [← map_add,← map_add]
    exact hr (u,v)
  refine ⟨p,μ,ν,fun u v => hm (u,v),fun i => ?_,fun j => ?_⟩
  · simpa only [Toss.point_avg,add_le_add_iff_right] using h (.point i) ν
  · simpa only [Toss.point_avg,add_le_add_iff_left] using h μ (.point j)

lemma le_pot (μ : Toss I) (ν : Toss J) :
    G.winnings H a k μ ν ≤ G.pot H a k := by
  obtain ⟨_,u,v,h,_⟩ := G.winner H a k
  unfold pot
  apply le_ciSup (f := fun e : Toss I × Toss J => G.winnings H a k e.1 e.2) _ (μ,ν)
  exact ⟨_,by rintro _ ⟨_,rfl⟩; exact h ..⟩

lemma pot_attained : ∃ μ ν, G.pot H a k = G.winnings H a k μ ν := by
  obtain ⟨_,u,v,h,_⟩ := G.winner H a k
  exact ⟨u,v,le_antisymm (ciSup_le fun _ => h ..) (G.le_pot H a k u v)⟩

lemma solo_le (μ : Toss I) : G.solo a k μ ≤ G.pot (zero S K) a k := by
  rw [← winnings_zero _ _ _ _ (.point ())]
  exact G.le_pot ..

lemma solo_attained : ∃ μ, G.pot (zero S K) a k = G.solo a k μ := by
  obtain ⟨μ,ν,h⟩ := G.pot_attained (zero S K) a k
  exact ⟨μ,h.trans (G.winnings_zero ..)⟩

end

def either (b : ℝ) : Game S K (I ⊕ J) where
  lot := Sum.elim G.lot H.lot
  nn := by rintro (i|j); exact G.nn _; exact H.nn _
  score := Sum.elim (fun i => G.score i - b) H.score

variable [Nonempty I] [Nonempty J] [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]

lemma difference {J' : Type} [Fintype J'] [Nonempty J'] (H' : Game S K J')
    (a : Air K) (k : Temp P)
    {B : ℝ} (h : ∀ j, bulk (H.lot j) ≤ B) (h' : ∀ j, bulk (H'.lot j) ≤ B)
    {b : ℝ} (hb : b < G.pot H a k - G.pot H' a k) :
    ∃ (p : QPrice S a.v a.na k) (μ : Toss I),
      (∀ u, G.solo a k u ≤ G.solo a k μ + P.spread * B) ∧
      (∀ i, G.reward (a.ticket p) i ≤ μ.avg (G.reward (a.ticket p))) ∧
      b ≤ H.play (a.ticket p) - H'.play (a.ticket p) := by
  let M := H.either H' b
  obtain ⟨p,μ,ν,hm,hr,hν⟩ := G.winner M a k
  refine ⟨p,μ,?_,hr,?_⟩
  · intro u
    have hbnd : bulk (M.stock ν) ≤ B := by
      rw [stock,Toss.linear]
      apply ν.le
      rintro (j|j)
      · exact h j
      · exact h' j
    (simp only [winnings,solo] at *; first | linarith [hm u ν,mul_le_mul_of_nonneg_left hbnd P.spread_pos.le, (a.Q_inc k (G.stock_nn u) (M.stock_nn ν)).1, (a.Q_inc k (G.stock_nn μ) (M.stock_nn ν)).2] | positivity | nlinarith [hm u ν,mul_le_mul_of_nonneg_left hbnd P.spread_pos.le, (a.Q_inc k (G.stock_nn u) (M.stock_nn ν)).1, (a.Q_inc k (G.stock_nn μ) (M.stock_nn ν)).2])

  suffices ∃ j, ν (.inl j) ≠ 0 by
    obtain ⟨j,hj⟩ := this
    have hh : H'.play (a.ticket p) ≤ M.reward (a.ticket p) (.inl j) :=
      ciSup_le (fun i => ν.maximal hν hj (.inr i))
    dsimp only [M,either,reward,Sum.elim_inl] at hh
    have hj := H.le_play (a.ticket p) j
    unfold reward at hj
    linarith only [hj,hh]

  by_contra! hz
  let r := Sum.elim (fun _ : J => Classical.ofNonempty) (id : J' → J')
  have er : G.winnings H' a k μ (ν.map r) = G.winnings M a k μ ν := by
    have e1 : H'.stock (ν.map r) = M.stock ν := by
      unfold stock; rw [Toss.map_avg]
      exact ν.avg_congr (by rintro (i|i) hi; exact (hi (hz i)).elim; rfl)
    rw [winnings,winnings,e1,Toss.map_avg]
    congr 2
    exact ν.avg_congr (by rintro (i|i) hi; exact (hi (hz i)).elim; rfl)

  obtain ⟨u,v,eq⟩ := G.pot_attained H a k
  have el : G.winnings M a k u (v.map Sum.inl) = G.winnings H a k u v - b := by
    simp only [winnings,stock,Toss.map_avg,M,either,Sum.elim_inl,Toss.sub,Toss.const]
    (first | linarith | positivity | ring_nf <;> linarith)
  (first | linarith [G.le_pot H' a k μ (ν.map r), hm u (v.map Sum.inl)] | positivity | nlinarith [G.le_pot H' a k μ (ν.map r), hm u (v.map Sum.inl)])

lemma pot_product [NumberField K] (k : Temp P) (hk : 0 < k.val)
    (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, G.pot H (cold K) P.frozen ≤
      ∑ w ∈ spots s, G.pot H (warm w) k := by
  obtain ⟨μ,ν,h⟩ := G.pot_attained H (cold K) P.frozen
  rw [h]
  apply le_trans _ (Finset.sum_le_sum (fun _ _ => G.le_pot H _ k μ ν))
  unfold winnings
  simp only [Finset.sum_add_distrib]
  apply add_le_add _ (le_refl _)
  exact Air.Q_product k hk s (add_nonneg (G.stock_nn _) (H.stock_nn _))

end Game
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Pattern -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

namespace Pattern
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {v : AbsoluteValue K ℝ} {na k} {I : Type} [Fintype I]

def cost (D : Pattern V) (p : QPrice V v na k) : ℝ :=
  p.real D.L (D.asTensor K)

lemma val (D : Pattern V) (p : QPrice V v na k) :
    p.val D.L (D.asTensor K) = ↑(D.cost p) :=
  p.val_eq_real _ (D.nz K)

lemma value_place (D : Pattern V) (p : QPrice S v na k) (g : V → S) :
    value p (D.place K g) = D.cost (p.pull g) :=
  value_pack p _ _

def base (D : Pattern V) : D.Y := D.hits.choose

@[simp] lemma pat_base (D : Pattern V) : D.pat D.base = 1 := D.hits.choose_spec

def pi (D : I → Pattern V) : Pattern V where
  Y := (i : I) → (D i).Y
  L := Layout.pi (fun i => (D i).L)
  pat := tpi (fun i => (D i).pat)
  bit := fun _ => Finset.prod_le_one (fun i _ => (D i).bit _)
  hits := ⟨fun i => (D i).base, by simp⟩

lemma cost_pi (p : QPrice V v na k) (D : I → Pattern V) :
    (pi D).cost p = ∑ i, (D i).cost p := by
  have e : (pi D).asTensor K = tpi (fun i => (D i).asTensor K) := by
    funext x
    change ((∏ i, (D i).pat (x i) : ℕ) : K) = ∏ i, ((D i).pat (x i) : K)
    exact Nat.cast_prod _ _
  rw [cost,e]
  exact p.real_tpi _ (fun i => (D i).nz K)

def line (a b : V) (k : ℕ) : Pattern V where
  Y := Fin (2^k) × Fin (2^k)
  L := Layout.wire a b _
  pat := wire _ ℕ
  bit := by intro y; unfold wire; split <;> decide
  hits := ⟨(0,0), by simp [wire]⟩

lemma cost_line (p : QPrice V v na k) (a b : V) (n : ℕ) :
    (line a b n).cost p = p.dist a b * (n * log 2) := by
  have e : (line a b n).asTensor K = wire _ K := by
    funext x; simp [line,asTensor,wire]
  apply WithBot.coe_eq_coe.mp
  rw [← val,e]
  simpa [line,Real.log_pow] using p.val_wire a b (Fin (2^n))

variable (D : I → Pattern V)

abbrev Shape := I × ((i : I) → (D i).Y)

def frame (i) (y : (D i).Y) : Shape D :=
  (i, Function.update (fun j => (D j).base) i y)

omit [Fintype I] in lemma fetch (i y) : (frame D i y).2 i = y := by simp [frame]

variable [Nonempty V] [Nonempty I]

def group : Pattern V where
  Y := Shape D
  L := (Layout.atom (Classical.arbitrary V) I).prod (pi D).L
  pat x := if frame D x.1 (x.2 x.1) = x then (D x.1).pat (x.2 x.1) else 0
  bit := by intro x; split; exact (D _).bit _; decide
  hits := by
    let i := Classical.arbitrary I
    exact ⟨frame D i (D i).base, by simp [frame]⟩

lemma local_frame (i) : (D i).L.Local (group D).L (frame D i) := by
  intro v x y h
  refine ⟨Layout.refl .., fun j => ?_⟩
  obtain rfl|hne := eq_or_ne j i
  · simpa [pi,frame]
  · simp [frame,hne]

lemma le_group (p : QPrice V v na k) (i) :
    (D i).cost p ≤ (group D).cost p := by
  rw [← WithBot.coe_le_coe, ← val, ← val]
  have hi : Function.LeftInverse (fun x => x.2 i) (frame D i) := fetch D i
  exact p.val_le_of_pull (local_frame D i) hi.injective (by simp [asTensor,group,frame])

lemma group_le [Fintype V] (p : QPrice V v na k)
    {b : ℝ} (h : ∀ i, (D i).cost p ≤ b) :
    (group D).cost p ≤ b + p.width Finset.univ * log (Fintype.card I) := by
  let block (i : I) (x : Shape D) : K :=
    if frame D i (x.2 i) = x then (D i).pat (x.2 i) else 0

  have e : (group D).asTensor K = ∑ i, block i := by
    funext x
    change Shape D at x
    erw [Finset.sum_apply, Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _)]
    · simp [asTensor,group,block]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (congrArg Prod.fst h))
  rw [← WithBot.coe_le_coe, ← val, e, WithBot.coe_add]
  refine p.val_sum_le Finset.univ_nonempty (by simp) (fun i => ?_)
  have hi : p.val (D i).L ((D i).asTensor K) ≤ ↑b := by rw [val]; exact_mod_cast h i
  refine le_trans (p.val_le_of_push (local_frame D i) ?_) hi
  intro x
  rw [Finset.sum_eq_single_of_mem (x.2 i) (Finset.mem_univ _)]
  · unfold block
    split_ifs <;> first | rfl | contradiction
  · intro y _ hy
    exact ite_eq_right (by rintro rfl; exact hy (fetch D i y).symm)

end Pattern
end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Calibration -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

lemma wire_nz (K : Type) [Field K] : wire Bool K ≠ 0 :=
  Function.ne_iff.mpr ⟨(true,true), by simp [wire]⟩

def cable (K : Type) [Field K] (a b : S) : Stock (Goods S K) :=
  (log 2)⁻¹ • lot (pack (Layout.wire a b Bool) (wire_nz K))

def net (K : Type) [Field K] [Fintype V] (i : V → S)
    (y : V × V → ℝ) : Stock (Goods S K) :=
  ∑ e, y e • cable K (i e.1) (i e.2)

variable [Fintype V]

lemma net_nn (K : Type) [Field K] (i : V → S) {y} (h : 0 ≤ y) :
    0 ≤ net K i y :=
  Finset.sum_nonneg (fun e _ =>
    smul_nonneg (h e) (smul_nonneg (inv_nonneg.mpr log2pos.le) (lot_nn _)))

section

variable {v : AbsoluteValue K ℝ} {na k} (p : QPrice S v na k)

lemma value_cable (a b) : bill (value p) (cable K a b) = p.dist a b := by
  rw [cable,map_smul,bill_lot,value_pack,QPrice.real,p.val_wire]
  simp only [WithBot.unbotD_coe,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat,
    smul_eq_mul]
  have hl := log2pos
  field_simp

lemma value_net (i : V → S) (y) :
    bill (value p) (net K i y) = ∑ e, y e * p.dist (i e.1) (i e.2) := by
  simp [net,value_cable]

end

structure Calibrated (P : Market V S) (d : V → V → ℝ) (δ : ℝ) : Prop where
  upper (y) (lo : 0 ≤ y) (hi : ∀ e, y e ≤ 2) :
    P.cold.Q (net ℂ P.inc y) ≤ (∑ e, y e * d e.1 e.2) + δ
  lower :
    (∑ e : V × V, d e.1 e.2) - δ ≤ P.cold.Q (net ℂ P.inc 1)

open Filter

private lemma degrees {I : Type} [Fintype I] {d : I → ℝ} (h : ∀ e, 0 ≤ d e)
    (hs : 0 < ∑ e, d e) {η : ℝ} (hη : 0 < η) (b : ℝ) :
    ∃ (n : ℕ) (m : ℝ) (k : I → ℕ), 0 < n ∧ 0 < m ∧ m = n * log 2 * ∑ e, d e ∧
      ∀ e, 0 < k e ∧ d e * (k e * log 2) ≤ m - b ∧ m ≤ (d e + η) * (k e * log 2) := by
  let f (n : ℕ) := n * log 2 * ∑ e, d e
  have tf : Tendsto f atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const log2pos).atTop_mul_const hs
  let k n e := ⌈f n / ((d e + η)*log 2)⌉₊

  have ev : ∀ᶠ n in atTop, ∀ e, b + d e * log 2 ≤
      f n / ((d e + η)*log 2) * (η * log 2) := by
    refine eventually_all.mpr (fun e => ?_)
    exact ((tf.atTop_div_const (by exact mul_pos (add_pos_of_nonneg_of_pos (h e) hη) log2pos)).atTop_mul_const (by exact mul_pos hη log2pos)).eventually
      (eventually_ge_atTop _)
  obtain ⟨n,hlo,hn,hf⟩ := (ev.and ((eventually_gt_atTop 0).and
    (tf.eventually (eventually_gt_atTop 0)))).exists
  refine ⟨n,f n,k n,hn,hf,rfl, fun e => ?_⟩
  have eq := div_mul_cancel₀ (f n) (show (d e + η)*log 2 ≠ 0 by exact (mul_pos (add_pos_of_nonneg_of_pos (h e) hη) log2pos).ne')
  dsimp only [k]
  refine ⟨Nat.ceil_pos.mpr (by exact div_pos hf (mul_pos (add_pos_of_nonneg_of_pos (h e) hη) log2pos)), ?_, ?_⟩
  · have hd := h e
    have hlog := log2pos
    have u := Nat.ceil_lt_add_one (show 0 ≤ f n / ((d e + η)*log 2) by positivity)
    linarith only [eq,hlo e,mul_le_mul_of_nonneg_right u.le (mul_nonneg hd hlog.le)]
  · have pd := mul_pos (add_pos_of_nonneg_of_pos (h e) hη) log2pos
    rw [mul_left_comm]
    exact (div_le_iff₀ pd).mp (Nat.le_ceil (f n / ((d e + η)*log 2)))

variable [Nonempty V] [Fintype S] [Nonempty S]

theorem calibrate (i : V → S) (hi : ∃ f, f ∘ i = id)
    {d} (hd : Modular.Distances V d) (hs : 0 < ∑ e : V × V, d e.1 e.2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Market V S, P.inc = i ∧ Calibrated P d δ := by
  obtain ⟨W,q,hq,eq⟩ := hd
  let p := QPrice.ofUnitPrice q
  have hp a b : p.dist a b = d a b := by
    rw [eq,p.dist_eq]
    exact QPrice.ofPrice_width _ _ _ (by simp)

  have hc : (0:ℝ) < Fintype.card (V × V) := by positivity
  let η := δ / (2 * (Fintype.card (V × V):ℝ))
  have hη : 0 < η := by unfold η; positivity
  let b := p.width Finset.univ * log (Fintype.card (V × V)) + 1
  obtain ⟨n,m,k,hn,hm,em,hk⟩ :=
    degrees (d := fun e : V × V => d e.1 e.2)
      (fun e => by rw [← hp]; exact p.dist_nonneg ..) hs hη b
  let A (e : V × V) := Pattern.line e.1 e.2 (k e)
  let D := Pattern.pi (fun e : V × V => Pattern.line e.1 e.2 n)
  let Y := Pattern.group A
  have hD : D.cost p = m := by
    simp only [D, Pattern.cost_pi, Pattern.cost_line, hp, ← Finset.sum_mul]
    rw [em]; ring
  have hY : Y.cost p < m := by
    have ha e : (A e).cost p ≤ m - b := by
      simpa [A, Pattern.cost_line, hp] using (hk e).2.1
    exact lt_of_le_of_lt (Pattern.group_le A p ha) (by unfold b; linarith)
  have hsep : ¬ Modular.Comparison D.L (D.asTensor ℚ) Y.L (Y.asTensor ℚ) := by
    intro h
    have : D.cost p ≤ Y.cost p := by
      rw [← WithBot.coe_le_coe, ← Pattern.val, ← Pattern.val]
      exact hq h
    linarith
  let r := ((n:ℝ)*log 2)⁻¹
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨P,eY,ei,ePm,v⟩ := Market.separate hsep hm hr hδ i hi
  refine ⟨P,ei, ?_⟩

  constructor
  · intro y hlo hhi
    let k' (e : V × V) := k e * log 2
    have kp e : 0 < k' e := by exact mul_pos (Nat.cast_pos.mpr (hk e).1) log2pos
    let t := ∑ e, y e / k' e
    have yp e : 0 ≤ y e := hlo e
    have tp : 0 ≤ t := Finset.sum_nonneg (fun e _ => div_nonneg (yp e) (kp e).le)
    calc
      _ ≤ P.cold.Q (t • lot (Y.place ℂ P.inc)) := by
        apply P.cold.mono (net_nn ℂ _ hlo) (smul_nonneg tp (lot_nn _))
        intro z
        rw [value_net, map_smul,bill_lot, Pattern.value_place, smul_eq_mul,
          show t = ∑ e, y e / k' e from rfl, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro e _
        have h : (A e).cost (z.pull P.inc) ≤ Y.cost (z.pull P.inc) :=
          Pattern.le_group ..
        simp only [A,Pattern.cost_line,QPrice.pull_dist] at h
        change _ * k' e ≤ _ at h
        have he := kp e
        rw [div_mul_eq_mul_div,le_div_iff₀ he]
        linarith only [mul_le_mul_of_nonneg_left h (yp e)]
      _ ≤ m * t := by
        rw [← eY, ← ePm]; exact P.cold.Q_pattern rfl tp
      _ ≤ ∑ e, (y e * d e.1 e.2 + 2*η) := by
        unfold t
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro e _
        have h : m ≤ (d e.1 e.2 + η) * k' e := (hk e).2.2
        have he := kp e
        rw [← mul_div_assoc, div_le_iff₀ he]
        linarith only [mul_le_mul_of_nonneg_right h (yp e),mul_le_mul_of_nonneg_right (hhi e) (mul_pos hη he).le]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        unfold η; field_simp <;> ring

  · have e : r*m = ∑ e : V × V, d e.1 e.2 := by rw [em]; unfold r; field_simp
    rw [← e, ei]
    refine v.trans (P.cold.mono (smul_nonneg hr.le (lot_nn _))
      (net_nn _ _ (fun _ => zero_le_one)) ?_)
    intro z
    simp only [map_smul,bill_lot,Pattern.value_place,D,Pattern.cost_pi,Pattern.cost_line,
      QPrice.pull_dist,← Finset.sum_mul,smul_eq_mul,value_net,Pi.one_apply,one_mul]
    unfold r; field_simp <;> linarith

end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Chart -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

structure Chart (S : Scene) where
  V : Finset S.Site
  H : Finset ℝ
  R : ℝ
  ε : ℝ
  d : V → V → ℝ
  P : Market V (V ⊕ H)
  big : 2 ≤ R
  pos : 0 < ε
  small : ε < 1
  left : S.core (-R) ∈ V
  right : S.core R ∈ V
  named (x : H) : S.core x ∈ V
  lo (x : H) : -R < x.val
  hi (x : H) : x.val < R - 1
  exact_d (x y : V) (r) : Scene.Step x.val y.val r → d x y = r
  inc : P.inc = Sum.inl
  calibrated : Calibrated P d (ε/100)

namespace Chart

open scoped Classical
variable (C : Chart S)

def L : C.V := ⟨_,C.left⟩
def U : C.V := ⟨_,C.right⟩

abbrev Site := C.V ⊕ C.H

instance : Nonempty C.V := ⟨C.L⟩

def A := 2*C.R - C.ε

lemma Apos : 0 < C.A := by unfold A; linarith only [C.big,C.small]

lemma length : C.d C.L C.U = 2*C.R := by
  rw [C.exact_d C.L C.U _ (Scene.Step.core (-C.R) C.R), Real.dist_eq]
  rw [abs_of_nonpos (by linarith only [C.big])]; ring

def visible (x : S.Site) : C.V := if h : x ∈ C.V then ⟨x,h⟩ else C.L

lemma visible_val (x : S.Site) (h : x ∈ C.V) : (C.visible x).val = x := by
  simp [visible,h]

def name (x : S.Site) : C.Site :=
  if h : x.1 ∈ C.H ∧ x ∈ Set.range S.core then Sum.inr ⟨x.1,h.1⟩
  else Sum.inl (C.visible x)

lemma name_core (x : ℝ) (h : x ∈ C.H) : C.name (S.core x) = Sum.inr ⟨x,h⟩ := by
  rw [name,dite_eq_left (show (S.core x).1 ∈ C.H ∧ _ from ⟨h,x,rfl⟩)]
  rfl

lemma name_off (x : S.Site) (h : x ∉ Set.range S.core) :
    C.name x = Sum.inl (C.visible x) := by simp [name,h]

lemma exists_chart (h : S.ModularPrices) (s : Finset S.Site) (H : Finset ℝ)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Chart S, s ⊆ C.V ∧ C.H = H ∧ r ≤ C.R ∧ C.ε * C.R ≤ δ := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun x : H => |x.val|)).bddAbove
  let R := max (max r 2) (b+2)
  have big : 2 ≤ R := le_trans (le_max_right ..) (le_max_left ..)
  have hbR : b+2 ≤ R := le_max_right ..
  have hR : 0 < R := by linarith only [big]
  let ε := min (1/2) (δ/R)
  have pos : 0 < ε := by (first | positivity | linarith)

  let V := insert (S.core (-R)) (insert (S.core R) (s ∪ H.image S.core))
  let L : V := ⟨S.core (-R),by simp [V]⟩
  let U : V := ⟨S.core R,by simp [V]⟩
  obtain ⟨d,hd,ex⟩ := h V
  have hs : 0 < ∑ e : V × V, d e.1 e.2 := by
    obtain ⟨_,p,_,eq⟩ := hd
    apply Finset.sum_pos'
    · intro e _
      rw [eq]; exact p.width_nonneg _ (by simp)
    · refine ⟨(L,U),Finset.mem_univ _,?_⟩
      rw [ex L U _ (Scene.Step.core (-R) R),Real.dist_eq]
      rw [abs_of_nonpos (by linarith only [big] : -R-R ≤ 0)]; linarith only [big]

  have : Nonempty V := ⟨L⟩
  obtain ⟨P,i,cal⟩ := calibrate (Sum.inl : V → V ⊕ H)
    ⟨Sum.elim id (fun _ => L),rfl⟩ hd hs (by positivity : 0 < ε/100)

  have named (x : H) : S.core x ∈ V := by
    have : S.core x ∈ H.image S.core := Finset.mem_image_of_mem _ x.property
    simp only [V, Finset.mem_insert, Finset.mem_union,this,or_true]
  have bx (x : H) : |x.val| ≤ b := hb (Set.mem_range_self x)
  refine ⟨⟨V,H,R,ε,d,P,big,pos,lt_of_le_of_lt (min_le_left ..) (by norm_num),L.prop,U.prop,named,
    fun x => by linarith only [(abs_le.mp (bx x)).1,hbR],
    fun x => by linarith only [(abs_le.mp (bx x)).2,hbR],ex,i,cal⟩,
    (show s ⊆ V from fun x hx => by simp [V,hx]),rfl,
    (show r ≤ R from le_trans (le_max_left ..) (le_max_left ..)),
    (show ε * R ≤ δ from (le_div_iff₀ hR).mp (min_le_right ..))⟩

end Chart

structure Atlas (S : Scene) where
  u : Ultrafilter (Chart S)
  visible (x : S.Site) : ∀ᶠ C in u.toFilter, x ∈ C.V
  hidden (x : ℝ) : ∀ᶠ C in u.toFilter, x ∈ C.H
  large (r) : ∀ᶠ C in u.toFilter, r ≤ C.R
  precise (δ : ℝ) (h : 0 < δ) : ∀ᶠ C in u.toFilter, C.ε * C.R ≤ δ

lemma atlas (h : S.ModularPrices) : Nonempty (Atlas S) := by
  classical
  let I := Finset S.Site × Finset ℝ × ℝ
  choose C v hd l p using fun i : I =>
    Chart.exists_chart h i.1 i.2.1 i.2.2 (by positivity : 0 < 1 / max 1 i.2.2)
  let u : Ultrafilter I := Ultrafilter.of atTop
  have tails (i) : ∀ᶠ j in u.toFilter, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop _)
  refine ⟨u.map C,fun x => ?_,fun x => ?_,fun r => ?_,fun δ hδ => ?_⟩

  · exact (tails ({x},∅,0)).mono fun i hi => v i (hi.1 (Finset.mem_singleton_self _))
  · change ∀ᶠ i in u.toFilter, x ∈ (C i).H
    simp only [hd]
    exact (tails (∅,{x},0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self _)
  · change ∀ᶠ i in u.toFilter, r ≤ (C i).R
    exact (tails (∅,∅,r)).mono fun i hi => le_trans hi.2.2 (l i)
  · change ∀ᶠ i in u.toFilter, (C i).ε * (C i).R ≤ δ
    filter_upwards [tails (∅,∅,δ⁻¹)] with i hi
    have : δ⁻¹ ≤ i.2.2 := hi.2.2
    apply (p i).trans
    rw [one_div]
    exact inv_le_of_inv_le₀ hδ (this.trans (le_max_right ..))

end OAI.NumberTheory.RankCircuits.PF
end
end

/- OAI.NumberTheory.RankCircuits.PF.Reservoir -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]

open scoped Classical

def line (K : Type) [Field K] {D : Type} (x y : D) : Bundle D K :=
  (log 2)⁻¹ • lot (dpack (Layout.wire x y Bool) (wire_nz K)
    (by intro i; simp only [wire]; split; exact isIntegral_one; exact isIntegral_zero))

lemma line_nn (K : Type) [Field K] {D : Type} (x y : D) : 0 ≤ line K x y :=
  smul_nonneg (by (first | linarith | positivity | ring_nf <;> linarith)) (lot_nn _)

lemma Air.send_line {D : Type} (a : Air K) (x y : D) :
    ship a.embed (line K x y) = cable a.L x y := by
  rw [line,map_smul, ship_lot,embed_pack,cable]
  have h : a.σ ∘ wire Bool K = wire Bool a.L := by
    funext i; simp [wire,apply_ite a.σ]
  congr 3

lemma Air.line {D : Type} (a : Air K) {k : ℝ} (p : QPrice D a.v a.na k) (x y : D) :
    a.ticket p (PF.line K x y) = p.dist x y := by
  rw [ticket, LinearMap.comp_apply,send_line,value_cable]

lemma name_cable {D D' : Type} (f : D → D') (x y) :
    ship (name f) (cable K x y) = cable K (f x) (f y) := by
  rw [cable,map_smul,ship_lot,name_pack,cable]
  simp [Layout.wire]

namespace Chart
variable (C : Chart S)

inductive Node where
  | start | stop | core (x : C.H)
  deriving Fintype

def posn : C.Node → ℝ
  | .start => 0
  | .stop => C.A
  | .core x => x.val + C.R

def pin : C.Node → C.Site
  | .start => .inl C.L
  | .stop => .inl C.U
  | .core x => .inr x

abbrev Edge := C.V × C.V

inductive Move where
  | stay
  | plus (e : C.Edge)
  | minus (e : C.Edge)
  | path (x y : C.Node)
  deriving Fintype

instance : Nonempty C.Move := ⟨.stay⟩

def reaches (x y : C.Node) : ℝ :=
  if (x = .stop ↔ y = .stop) then 0 else 1

lemma reaches_bounds (x y) : 0 ≤ C.reaches x y ∧ C.reaches x y ≤ 1 := by
  rw [reaches]
  split <;> constructor <;> (first | linarith | positivity | ring_nf <;> linarith)

def anchor : C.Edge := (C.L,C.U)

section
variable (K) 

def lineV (e : C.Edge) : Bundle C.Site K := line K (.inl e.1) (.inl e.2)

def base : Bundle C.Site K := ∑ e, C.lineV K e

def wires : C.Move → Bundle C.Site K
  | .stay => C.base K
  | .plus e => C.base K + C.lineV K e
  | .minus e => C.base K - C.lineV K e
  | .path x y =>
    C.base K - C.reaches x y • C.lineV K C.anchor + line K (C.pin x) (C.pin y)

lemma wires_nn (m) : 0 ≤ C.wires K m := by
  have h (e) : 0 ≤ C.lineV K e := line_nn _ _ _
  have one (e) : C.lineV K e ≤ C.base K :=
    Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ e)
  have base : 0 ≤ C.base K := Finset.sum_nonneg fun i _ => h i
  cases m with
  | stay => exact base
  | plus => exact add_nonneg base (h _)
  | minus => exact sub_nonneg.mpr (one _)
  | path x y =>
    exact add_nonneg (sub_nonneg.mpr
      ((smul_le_of_le_one_left (h _) (C.reaches_bounds x y).2).trans (one _))) (line_nn _ _ _)

end

def score (η : ℝ) : C.Move → ℝ
  | .stay => 0
  | .plus e => -C.d e.1 e.2 - C.ε
  | .minus e => C.d e.1 e.2 - C.ε
  | .path x y => C.A * C.reaches x y - |C.posn x - C.posn y| - η

def reservoir (K : Type) [Field K] (η : ℝ) : Game C.Site K C.Move :=
  ⟨C.wires K,C.wires_nn K,C.score η⟩

structure Sound (d : C.Site → C.Site → ℝ) (η : ℝ) : Prop where
  visible (x y : C.V) : |d (.inl x) (.inl y) - C.d x y| ≤ C.ε
  core (x y : C.H) : |d (.inr x) (.inr y) - abs (x.val - y.val)| ≤ 2*η
  left (x : C.H) : d (.inl C.L) (.inr x) ≤ x.val + C.R + η
  right (x : C.H) :
    d (.inr x) (.inl C.U) ≤ d (.inl C.L) (.inl C.U) - (x.val+C.R) + η

lemma core_range (x : C.H) : 0 < x.val + C.R ∧ x.val + C.R < C.A := by
  unfold A; constructor <;> linarith only [C.lo x,C.hi x,C.small]

lemma sound (a : Air K) {k : ℝ} (p : QPrice C.Site a.v a.na k) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ m, (C.reservoir K η).reward (a.ticket p) m ≤
      (C.reservoir K η).reward (a.ticket p) .stay) :
    C.Sound p.dist η := by
  simp only [Game.reward,reservoir] at h
  have path (x y) := h (.path x y)
  simp only [wires,score,map_add,map_sub,map_smul,lineV,Air.line,
    anchor,smul_eq_mul] at path
  have left (x : C.H) : p.dist (.inl C.L) (.inr x) ≤ x.val + C.R + η := by
    have := path .start (.core x)
    simp [reaches,pin,posn] at this
    rw [abs_of_nonpos (show -C.R + -x.val ≤ 0 by linarith only [(C.core_range x).1])] at this
    linarith only [this]
  have right (x : C.H) :
      p.dist (.inr x) (.inl C.U) ≤ p.dist (.inl C.L) (.inl C.U) - (x.val+C.R) + η := by
    have := path (.core x) .stop
    simp [reaches,pin,posn] at this
    rw [abs_of_nonpos (show x.val + C.R - C.A ≤ 0 by linarith only [(C.core_range x).2])] at this
    linarith only [this]
  refine ⟨?_,?_,left,right⟩
  · intro x y
    have lo := h (.minus (x,y))
    have hi := h (.plus (x,y))
    simp only [wires,score,map_add,map_sub,lineV,Air.line] at lo hi
    rw [abs_le]; constructor <;> linarith only [lo,hi]

  · have low (x y : C.H) : y.val - x.val ≤ p.dist (.inr x) (.inr y) + 2*η := by
      (first | linarith [p.dist_triangle (.inl C.L) (.inr x) (.inl C.U), p.dist_triangle (.inr x) (.inr y) (.inl C.U),left x,right y] | positivity | nlinarith [p.dist_triangle (.inl C.L) (.inr x) (.inl C.U), p.dist_triangle (.inr x) (.inr y) (.inl C.U),left x,right y])
    intro x y
    have hi := path (.core x) (.core y)
    simp [reaches,pin,posn] at hi
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add']
      rw [abs_le]; constructor <;> linarith only [low x y,low y x,p.dist_comm (.inr x) (.inr y)]
    · linarith only [hi,hη]

def dark : C.Move → ℝ
  | .path .. => 1
  | _ => 0

lemma dark_nn (m) : 0 ≤ C.dark m := by cases m <;> simp [dark]

def lit : C.Move → ℝ
  | .plus .. | .minus .. => 1
  | _ => 0

lemma lit_nn (m) : 0 ≤ C.lit m := by cases m <;> simp [lit]

lemma stay_live (μ : Toss C.Move) (h : μ.avg C.dark + μ.avg C.lit < 1) :
    μ .stay ≠ 0 := by
  intro hz
  rw [← Toss.add] at h
  have eq := μ.avg_congr (f := fun m => C.dark m + C.lit m) (g := fun _ => 1)
    (by intro m hm; cases m; contradiction; all_goals simp [dark,lit])
  rw [eq,Toss.const] at h
  exact lt_irrefl _ h

section light

variable [NumberField K]

def baseline : ℝ := ∑ e : C.Edge, C.d e.1 e.2

lemma stay_value (η : ℝ) :
    C.baseline - C.ε/100 ≤
      (C.reservoir K η).solo (cold K) C.P.frozen (.point .stay) := by
  simp only [Game.solo,reservoir,Game.stock,Toss.point_avg,score,add_zero,Air.Q,wires,
    base,map_sum,lineV,Air.send_line]
  have h := C.calibrated.lower
  simp only [net,C.inc,Pi.one_apply,one_smul] at h
  exact h

private def rates : C.Move → C.Edge → ℝ
  | .plus i => fun e => 1 + (if i = e then 1 else 0)
  | .minus i => fun e => 1 - (if i = e then 1 else 0)
  | _ => fun _ => 1

lemma light_value (η : ℝ) (μ : Toss C.Move) (h : μ.avg C.dark = 0) :
    (C.reservoir K η).solo (cold K) C.P.frozen μ + C.ε * μ.avg C.lit ≤
      C.baseline + C.ε/100 := by
  have clear (m) (hm : μ m ≠ 0) : C.dark m = 0 := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => smul_nonneg (μ.nn i) (C.dark_nn i))).mp h m (Finset.mem_univ _)
    exact (mul_eq_zero.mp z).resolve_left hm
  let y e := μ.avg (fun m => C.rates m e)
  have hr m e : 0 ≤ C.rates m e ∧ C.rates m e ≤ 2 := by
    cases m <;> dsimp [rates] <;> (try split_ifs) <;> constructor <;> (first | linarith | positivity | ring_nf <;> linarith)
  have upper := C.calibrated.upper y
    (fun e => μ.ge fun _ => (hr ..).1)
    (fun e => μ.le fun _ => (hr ..).2)

  have stock : μ.avg (C.wires K) = ∑ e, y e • C.lineV K e := by
    have := μ.avg_congr (f := C.wires K)
      (g := fun m => ∑ e, C.rates m e • C.lineV K e)
      (by
        intro m hm
        have hm := clear m hm
        cases m <;> simp [wires,rates,base,add_smul,sub_smul,ite_smul,
          Finset.sum_add_distrib,Finset.sum_sub_distrib,dark] at hm ⊢)

    rw [this]
    simp only [y,Toss.avg, Finset.sum_smul, Finset.smul_sum,smul_eq_mul,mul_smul]
    rw [Finset.sum_comm]

  have s := μ.avg_congr (f := C.score η) (g := fun m =>
      C.baseline - C.ε * C.lit m - ∑ e, C.rates m e * C.d e.1 e.2)
      (by
        intro m hm
        have hm := clear m hm
        cases m <;> simp [score,rates,baseline,lit,add_mul,sub_mul,ite_mul,
          Finset.sum_add_distrib,Finset.sum_sub_distrib,dark] at hm ⊢
        (first | linarith | positivity | ring_nf <;> linarith))
  have split :
      μ.avg (fun m => ∑ e, C.rates m e * C.d e.1 e.2) = ∑ e, y e * C.d e.1 e.2 := by
    simp only [y,Toss.avg,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [Toss.sub,Toss.sub,Toss.const,Toss.mul,split] at s

  simp only [Game.solo,Game.stock,reservoir,Air.Q,s,stock,map_sum,map_smul,lineV,Air.send_line]
  change C.P.cold.Q (net ℂ (@Sum.inl C.V C.H) y) + _ + _ ≤ _
  rw [← C.inc]
  (first | linarith | positivity | ring_nf <;> linarith)

end light

def lengthMove : C.Move → ℝ
  | .path x y => |C.posn x - C.posn y|
  | _ => 0

def touch : C.Move → ℝ
  | .path x y => C.reaches x y
  | _ => 0

def crosses (r : ℝ) (x y : C.Node) : ℝ :=
  if (C.posn x < r ↔ C.posn y < r) then 0 else 1

def cross (r : ℝ) : C.Move → ℝ
  | .path x y => C.crosses r x y
  | _ => 0

lemma cross_top : C.cross C.A = C.touch := by
  have p x : C.posn x < C.A ↔ x ≠ .stop := by
    cases x with
    | core x => simp [posn,(C.core_range x).2]
    | stop => simp [posn]
    | start => simp [posn,C.Apos]
  funext m; cases m <;> simp [cross,touch,crosses,reaches,p,not_iff_not]

section
open MeasureTheory Set

lemma crossIntegral (m : C.Move) :
    IntegrableOn (fun r => C.cross r m) (Ioc 0 C.A) ∧
    (∫ r in Ioc 0 C.A, C.cross r m) = C.lengthMove m := by
  cases m <;> try solve | simp [cross,lengthMove]
  case path x y =>
    have bounds (z : C.Node) : C.posn z ∈ Icc 0 C.A := by
      cases z with
      | core v => exact ⟨(C.core_range v).1.le,(C.core_range v).2.le⟩
      | start => exact ⟨le_rfl,C.Apos.le⟩
      | stop => exact ⟨C.Apos.le,le_rfl⟩
    let s := Ioc (min (C.posn x) (C.posn y)) (max (C.posn x) (C.posn y))
    have sub : s ⊆ Ioc 0 C.A := Ioc_subset_Ioc (le_min (bounds x).1 (bounds y).1)
      (max_le (bounds x).2 (bounds y).2)
    have e : (fun r => C.cross r (.path x y)) = s.indicator (fun _ => 1) := by
      funext r
      simp only [cross,crosses,s,indicator,mem_Ioc]
      grind
    rw [e]
    refine ⟨(integrable_const _).indicator measurableSet_Ioc,?_⟩
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right sub, setIntegral_const]
    simp [s,lengthMove]

    rcases le_total (C.posn x) (C.posn y) with h | h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (by linarith)]
      (first | linarith | positivity | ring_nf <;> linarith)
    rw [max_eq_left h,min_eq_right h,abs_of_nonneg (by linarith)]

lemma cut (μ : Toss C.Move) :
    ∃ r ∈ Ioc 0 C.A,
      C.A * μ.avg (C.cross r) ≤ μ.avg C.lengthMove ∧
      μ.avg (C.cross r) ≤ μ.avg C.touch := by
  by_cases h : C.A * μ.avg C.touch ≤ μ.avg C.lengthMove
  · exact ⟨C.A,⟨C.Apos,le_rfl⟩,by rw [cross_top]; exact h,by rw [cross_top]⟩
  have hi (m) : Integrable (fun r => μ m • C.cross r m) (volume.restrict (Ioc 0 C.A)) :=
    (C.crossIntegral m).1.const_mul _
  have ht : IntegrableOn (fun r => μ.avg (C.cross r)) (Ioc 0 C.A) :=
    integrable_finsetSum _ (fun i _ => hi i)
  have he : (∫ r in Ioc 0 C.A, μ.avg (C.cross r)) = μ.avg C.lengthMove := by
    unfold Toss.avg
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_smul, (C.crossIntegral i).2]
  obtain ⟨r,hr,b⟩ := exists_le_setAverage (by simp [C.Apos]) (by simp) ht
  rw [setAverage_eq,he] at b
  simp [C.Apos.le] at b
  have u := (le_inv_mul_iff₀ C.Apos).mp b
  exact ⟨r,hr,u,(le_of_mul_le_mul_left (u.trans (not_le.mp h).le) C.Apos)⟩

end

def foldSite (r : ℝ) : C.Site → C.Site
  | .inl x => .inl x
  | .inr x => if C.posn (.core x) < r then .inl C.L else .inl C.U

lemma fold_pin {r} (h : r ∈ Set.Ioc 0 C.A) (x : C.Node) :
    C.foldSite r (C.pin x) =
      if C.posn x < r then .inl C.L else .inl C.U := by
  cases x <;> simp [foldSite,pin,posn,h.1,not_lt.mpr h.2]

abbrev ColdPrice := QPrice C.Site (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0

lemma dist_fold (p : C.ColdPrice) {r} (h : r ∈ Set.Ioc 0 C.A) (x y : C.Node) :
    p.dist (C.foldSite r (C.pin x)) (C.foldSite r (C.pin y)) =
      C.crosses r x y * p.dist (.inl C.L) (.inl C.U) := by
  have hp z : p.dist z z = 0 := by simp [p.dist_eq,p.width_singleton_na]
  rw [fold_pin _ h,fold_pin _ h]
  by_cases hx : C.posn x < r <;> by_cases hy : C.posn y < r <;>
    simp [hx,hy,crosses,hp]
  exact p.dist_comm ..

section

variable (t : unitInterval)

def relay : C.Move → Toss C.Move
  | .path .. => (Toss.point (.minus C.anchor)).blend (.point .stay) t t.prop.1 t.prop.2
  | m => .point m

lemma relay_dark (m) : (C.relay t m).avg C.dark = 0 := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,dark]

lemma relay_lit (m) : C.lit m ≤ (C.relay t m).avg C.lit := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,lit]
  exact t.prop.1

lemma relay_score (m) (η) :
    (C.relay t m).avg (C.score η) =
      C.score η m + C.lengthMove m + η * C.dark m - C.A * (C.touch m - t.val * C.dark m) := by
  cases m <;> simp [relay,Toss.blend_avg,Toss.point_avg,lengthMove,score,touch,dark,anchor,length]
  unfold A; ring

variable [NumberField K]

def cool : Bundle C.Site K →ₗ[ℝ] Stock (Goods C.Site ℂ) := ship (cold K).embed

lemma cool_line (x y) : C.cool (line K x y) = cable ℂ x y :=
  (cold K).send_line ..

lemma fold_lineV (r e) :
    ship (PF.name (C.foldSite r)) (C.cool (C.lineV K e)) = C.cool (C.lineV K e) := by
  rw [lineV,cool_line,name_cable]; rfl

lemma fold_base (r) :
    ship (PF.name (C.foldSite r)) (C.cool (C.base K)) = C.cool (C.base K) := by
  simp only [base,map_sum,fold_lineV]

lemma relay_bill (p : C.ColdPrice) {r} (h : r ∈ Set.Ioc 0 C.A) (m) :
    bill (value p) (ship (PF.name (C.foldSite r)) (C.cool (C.wires K m))) =
      bill (value p) (C.cool ((C.relay t m).avg (C.wires K))) +
        p.dist (.inl C.L) (.inl C.U) * (C.cross r m - C.touch m + t.val * C.dark m) := by
  cases m <;> simp only [relay,Toss.blend_avg,Toss.point_avg,wires,map_add,map_smul,map_sub,
    fold_lineV,fold_base,touch,cross,dark,smul_eq_mul,mul_zero,add_zero,sub_zero]
  simp only [lineV,cool_line,name_cable,value_cable,dist_fold _ p h,anchor]
  (first | linarith | positivity | ring_nf <;> linarith)

lemma relay_stock (μ : Toss C.Move) {r} (h : r ∈ Set.Ioc 0 C.A)
    (ht : t.val * μ.avg C.dark = μ.avg C.touch - μ.avg (C.cross r)) :
    (cold K).Q C.P.frozen (μ.avg (C.wires K)) ≤
      (cold K).Q C.P.frozen ((μ.bind (C.relay t)).avg (C.wires K)) := by
  have nn (ν : Toss C.Move) : 0 ≤ C.cool (ν.avg (C.wires K)) :=
    ship_nn _ ((C.reservoir K 0).stock_nn ν)
  have map : C.foldSite r ∘ C.P.inc = C.P.inc := by rw [C.inc]; rfl
  refine (C.P.cold.Q_collapse (nn μ) _ map).trans
    (C.P.cold.mono (ship_nn _ (nn μ)) (nn (μ.bind (C.relay t))) ?_)

  intro p
  change C.ColdPrice at p
  change bill (value p) (ship _ (C.cool (μ.avg _))) ≤
    bill (value p) (C.cool ((μ.bind _).avg (C.wires K)))
  
  rw [Toss.linear,Toss.linear,Toss.linear]
  simp_rw [relay_bill _ t p h]
  rw [Toss.add,Toss.mul,Toss.add,Toss.sub,Toss.mul,ht]
  rw [sub_add_sub_cancel ..,sub_self,mul_zero,add_zero,Toss.bind_avg,← Toss.linear,← Toss.linear]

end

variable [NumberField K]

lemma surface (μ : Toss C.Move) (η : ℝ) :
    ∃ ν : Toss C.Move, ν.avg C.dark = 0 ∧ μ.avg C.lit ≤ ν.avg C.lit ∧
      (C.reservoir K η).solo (cold K) C.P.frozen μ + η * μ.avg C.dark ≤
        (C.reservoir K η).solo (cold K) C.P.frozen ν := by
  obtain ⟨r,h,hlo,hhi⟩ := C.cut μ
  have cr : 0 ≤ μ.avg (C.cross r) := by
    apply μ.ge
    intro m; cases m <;> simp [cross,crosses]
    split <;> (first | linarith | positivity | ring_nf <;> linarith)
  have toc : μ.avg C.touch ≤ μ.avg C.dark := by
    apply μ.mono
    intro m; cases m <;> simp [touch,dark]
    exact (C.reaches_bounds ..).2

  obtain ⟨t,ht⟩ : ∃ t : unitInterval,
      t.val * μ.avg C.dark = μ.avg C.touch - μ.avg (C.cross r) := by
    rcases le_or_gt (μ.avg C.dark) 0 with e|e
    · exact ⟨0, by change 0 * _ = _; (first | linarith | positivity | ring_nf <;> linarith)⟩
    exact ⟨⟨(_ - _) / μ.avg C.dark,
      ⟨div_nonneg (sub_nonneg.mpr hhi) e.le,(div_le_one e).mpr (by linarith only [cr,toc])⟩⟩,
      div_mul_cancel₀ _ e.ne'⟩
  refine ⟨μ.bind (C.relay t), ?_,?_,?_⟩
  · simp only [Toss.bind_avg, relay_dark, Toss.const]
  · rw [Toss.bind_avg]
    exact μ.mono (C.relay_lit t)
  · dsimp only [Game.solo,Game.stock,reservoir]
    rw [add_assoc]
    apply add_le_add (C.relay_stock _ _ h ht)
    simp only [Toss.bind_avg, relay_score,Toss.sub,Toss.add,Toss.mul,ht]
    (first | linarith | positivity | ring_nf <;> linarith)

lemma interior (μ : Toss C.Move) {η} (hη : 0 < η) (hle : η ≤ C.ε)
    (h : ∀ ν, (C.reservoir K η).solo (cold K) C.P.frozen ν ≤
      (C.reservoir K η).solo (cold K) C.P.frozen μ + η/10) :
    μ .stay ≠ 0 := by
  obtain ⟨ν,hd,hl,hs⟩ := C.surface (K := K) μ η
  have hn : 0 ≤ μ.avg C.dark := μ.ge C.dark_nn
  have h1 : μ.avg C.dark < 1/2 := by (first | linarith [h ν] | positivity | nlinarith [h ν])
  have h2 : μ.avg C.lit < 1/2 := by
    (first | linarith [C.light_value (K := K) η ν hd,h (.point .stay),C.stay_value (K := K) η] | positivity | nlinarith [C.light_value (K := K) η ν hd,h (.point .stay),C.stay_value (K := K) η])
  exact C.stay_live μ (by (first | linarith | positivity | ring_nf <;> linarith))

end Chart
end OAI.NumberTheory.RankCircuits.PF
end
end
