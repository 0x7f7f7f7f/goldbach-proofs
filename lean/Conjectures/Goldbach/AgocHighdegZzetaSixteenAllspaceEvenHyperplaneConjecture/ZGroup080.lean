import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup079

-- SPDX-License-Identifier: Apache-2.0

section
-- PageSteps
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Close
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette
variable {n m h Y N M j T k : ℕ} [Fintype (Γ n)]
  {p : ProductData} {q : ProductData.Tariff p} {d : ProductData.Low p}
  {a b μ θ C ε B t η τ v H : ℝ} {z o : O} {F f g : Γ n → ℂ}
  {U V : Front.Batch} {s : Gauge} {J : Suite}
  {ι : Type} [Fintype ι] {A : ι → ℝ} {ψ : Dual (Γ n) → ι → ℝ}


open Mesh
variable [Mobile.Reach] {u : Page} {δ c W : ℝ} {r : Allocation}
  {Q : ConeSelection (freezeStep u.Y) 0 ε δ c W T h ∅} {w : Ink (Γ n)}
variable {τ' : ℝ} {w' : Ink (Γ n)} {x y : ℝ} {j₀ : Center J}

lemma Page.Room.one (hr : u.Room μ η) (hη : η ≤ p.tolerance Unit a)
    {v : Dual (Γ n) → ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hv : ∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1) (he : through (fun ξ => a*v ξ) F = f)
    (h₁ : u.main p o a a F f f) (h₂ : u.minor o F f f) (h₃ : u.little o μ η F f f) :
    p.TestedOne u.Y u.N u.M u.h u.t a v F o μ := by
  subst f
  exact hr.check hη (ProductData.single_masks ha ha' hv)
    (fun _ _ => h₁) (fun _ _ => h₂) (fun _ _ => h₃)

namespace Desk
variable (h₀ : Desk u q d s r Q n j B μ o F θ k U z J τ)
include h₀

set_option maxHeartbeats 450000 in
theorem mid (ha : a ∈ d.list) :
    ∃ v : Dual (Γ n) → ℝ, (∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ ξ, (a/2)^2 ≤ ProductData.scoreAt n (freezeStep u.Y) z s.t U ξ → 1/2 ≤ v ξ) ∧
      p.TestedOne u.Y u.N u.M u.h u.t a v F o μ := by
  let A := Palette.trunk (freezeStep u.Y) s.t U
  let v := Palette.probe s J A z k ((a/2)^2) (gridMap n) none
  have hv : ∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1 := probe_range _ _ _ _ _ _ _ _
  have ht := h₀.terms.mid ha
  refine ⟨v,hv,fun ξ hx => h₀.terms.setup.probe h₀.sample ht.1 hx,?_⟩
  have h₁ := (d.each ha).1.le
  have h₂ : a ≤ 1 := (d.each ha).2.1.trans (by linarith only [p.waist])
  have hw := (h₀.reads.solo s k h₁ h₂ ((a/2)^2) (gridMap n)).mono h₀.terms.medium
  have hl := h₀.site.main h₀.shines h₀.reads.full hw ht.2
  have he : (fun ξ => a*v ξ) = Palette.solo s J A z k a ((a/2)^2) (gridMap n) none := rfl
  exact h₀.room.one (h₀.terms.steps a ha) h₁ h₂ hv (congrArg (fun v => through v F) he)
    (h₀.tests.medium a ha _ hw)
    (h₀.tests.strip _ (mid_mem q ha) _ (mid_mem q ha) _ _ _ _ hw hw)
    (h₀.site.little hl hl)

end Desk

end
end Sixteen.Front.Bridge.Close

end

section
-- PageFlash
-- SPDX-License-Identifier: Apache-2.0


open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Close
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette
variable {n m h Y N M j T k : ℕ} [Fintype (Γ n)]
  {p : ProductData} {q : ProductData.Tariff p} {d : ProductData.Low p}
  {a b μ θ C ε B t η τ v H : ℝ} {z o : O} {F f g : Γ n → ℂ}
  {U V : Front.Batch} {s : Gauge} {J : Suite}
  {ι : Type} [Fintype ι] {A : ι → ℝ} {ψ : Dual (Γ n) → ι → ℝ}


open Mesh
variable [Mobile.Reach] {u : Page} {δ c W : ℝ} {r : Allocation}
  {Q : ConeSelection (freezeStep u.Y) 0 ε δ c W T h ∅} {w : Ink (Γ n)}
variable {τ' : ℝ} {w' : Ink (Γ n)} {x y : ℝ} {j₀ : Center J}

namespace Side
variable (h₀ : Side u d s r.C J U V z k Q.lattice B θ τ o F)
include h₀

lemma group_little (hg : Site u s r Q n j B μ o F)
    (ht : Terms q d s r k θ)
    (hV : ∀ i, shines u.Y s.t (z*(flashShift u s U).raw i) V) :
    u.little o μ r.η F (group u d s J U V z k θ F) (group u d s J U V z k θ F) := by
  have he (i) := h₀.shot ht.low i
  have hh : Accepted u s r Q n j V (group u d s J U V z k θ F) :=
    hg.group (ws:=shots u d s J U V z k θ) fun i =>
      hg.toGate.offer (hV i) (h₀.reads i).full (he i).tame ((he i).above ht.flash.2)
  exact hg.little hh hh

theorem test (hg : Site u s r Q n j B μ o F)
    (ht : Terms q d s r k θ) (hr : u.Room μ r.η)
    (hV : ∀ i, shines u.Y s.t (z*(flashShift u s U).raw i) V) :
    p.TestedOne u.Y u.N u.M u.h u.t d.s (h₀.sign ht.setup ht.flash.1 |>.signal d.k) F o μ := by
  obtain ⟨h₁,h₂⟩ := h₀.tests_group ht.low
  exact hr.one ht.tiny d.pos.le (by linarith only [d.small])
    ((h₀.sign ht.setup ht.flash.1).span _) (h₀.price ht.setup ht.flash.1)
    h₁ h₂ (h₀.group_little hg ht hV)

end Side

end
end Sixteen.Front.Bridge.Close

end

section
-- PageOffer
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Close
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette
variable {n m h Y N M j T k : ℕ} [Fintype (Γ n)]
  {p : ProductData} {q : ProductData.Tariff p} {d : ProductData.Low p}
  {a b μ θ C ε B t η τ v H : ℝ} {z o : O} {F f g : Γ n → ℂ}
  {U V : Front.Batch} {s : Gauge} {J : Suite}
  {ι : Type} [Fintype ι] {A : ι → ℝ} {ψ : Dual (Γ n) → ι → ℝ}


open Mesh Placement Fixed Products
variable [Mobile.Reach] {u : Page} {r : Allocation} {i : Vertex}
  {Q : Angles.Flat (freezeStep u.Y) z ε p.center (scaleT u.t)}
  {I : Ideal O} [Fintype (O ⧸ I)] {π₀ : Γ n →+ (O ⧸ I)}
  {hj : I ≤ frozenLevel (freezeStep u.Y)}
  {w : AddChar (Γ n) ℂ → ℝ}
open ProductData

omit [Mobile.Reach] in
lemma join (he : t = u.t) (b : Board q (scoreAt n (freezeStep u.Y) z t U))
    (f : Beacons U (freezeStep u.Y) n z t θ)
    (hearn : b.Earned (datum Q n j i))
    (hh : p.Checked u.Y u.N u.M u.h u.t p.feeMin q.pay b.ψ (datum Q n j i)
      (Placement.base Q j i) Q.density)
    (hp : p.TestedOne u.Y u.N u.M u.h u.t p.crown b.v (datum Q n j i)
      (Placement.base Q j i) Q.density)
    (hc : sqVol (through (fun ξ => p.crown*b.v ξ) (datum Q n j i)) ≤
       2001/1000*Q.density*mass (Q.F n) i → Products.regulated Q π₀ hj j i
         (fun ξ => p.crown*b.v ξ))
    (ht : p.TestedOne u.Y u.N u.M u.h u.t d.s (f.signal d.k) (datum Q n j i)
       (Placement.base Q j i) Q.density)
    (hm : ∀ a ∈ d.list, ∃ v : Dual (Γ n) → ℝ, (∀ ξ, v ξ ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ ξ, (a/2)^2 ≤ scoreAt n (freezeStep u.Y) z t U ξ → 1/2 ≤ v ξ) ∧
      p.TestedOne u.Y u.N u.M u.h u.t a v (datum Q n j i)
        (Placement.base Q j i) Q.density) :
    Nonempty (Offer (t:=u.t) q d u.N u.M u.h j U θ Q i hj π₀) := by
  subst t
  exact ⟨⟨b,hearn,f,hh,hp,hc,ht,hm⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 750000 in
theorem propose {L : Suite} {τ' : ℝ}
    (hs : Seats.seated Q) (he : 0 < ε) (hm : Angles.balanced_mass Q)
    (hc : Chart (gridMap n) π₀) (hI : I ≠ 0) (hn : I.absNorm ≤ u.N)
    (hq : p.Quotes u.Y u.N u.M u.h u.t)
    (hd : sqVol (datum Q n j i) = mass (Q.F n) i)
    (h₀ : Desk u q d s r (Seats.shadow hs he hm i) n j B Q.density
      (Placement.base Q j i) (datum Q n j i) θ k U z J τ)
    (h₁ : Side u d s r.C L U V z k (Seats.shadow hs he hm i).lattice B θ τ'
      (Placement.base Q j i) (datum Q n j i))
    (hV : ∀ a, shines u.Y s.t (z*(flashShift u s U).raw a) V) :
    Nonempty (Offer (t:=u.t) q d u.N u.M u.h j U θ Q i hj π₀) := by
  obtain ⟨a,ha⟩ := h₀.pick
  refine join h₀.site.tick (h₀.board a) (h₁.sign h₀.terms.setup h₀.terms.flash.1) ha
    (h₀.high a) (h₀.crown a) ?_ (h₁.test h₀.site h₀.terms h₀.room hV)
    (fun _ hv => h₀.mid hv)
  exact capped hs he hm hc hI hn hq h₀.site hd (h₀.crown_signal a)

end
end Sixteen.Front.Bridge.Close

end

section
-- RateBase
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


structure Meter (l : Filter ι) where
  size : ι → ℝ
  large : Tendsto size l atTop

namespace Meter
variable {R S : Meter l}

def Slope (R : Meter l) (f : ι → ℝ) (a : ℝ) :=
  Tendsto (fun i => f i / R.size i) l (𝓝 a)

structure Rate (R : Meter l) (f : ι → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < f i
  slope : R.Slope (fun i => log (f i)) a

def Upper (R : Meter l) (f : ι → ℝ) (a : ℝ) :=
  ∃ g, R.Rate g a ∧ ∀ᶠ i in l, |f i| ≤ g i

lemma pos (R : Meter l) : ∀ᶠ i in l, 0 < R.size i := R.large.eventually (eventually_gt_atTop 0)

lemma self (R : Meter l) : R.Slope R.size 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [R.pos] with i hi using (div_self hi.ne').symm

lemma const (R : Meter l) (a : ℝ) : R.Slope (fun _ => a) 0 :=
  tendsto_const_nhds.div_atTop R.large

lemma Slope.congr (hf : R.Slope f a) (h : f =ᶠ[l] g) : R.Slope g a :=
  Tendsto.congr' (h.mono fun _ e => congrArg (· / _) e) hf

lemma Slope.cast (hf : R.Slope f a) (e : a = b) : R.Slope f b := e ▸ hf

lemma Slope.add (hf : R.Slope f a) (hg : R.Slope g b) :
    R.Slope (fun i => f i + g i) (a+b) := by
  simpa only [Slope, add_div] using Tendsto.add hf hg

lemma Slope.sub (hf : R.Slope f a) (hg : R.Slope g b) :
    R.Slope (fun i => f i - g i) (a-b) := by
  simpa only [Slope, sub_div] using Tendsto.sub hf hg

lemma Slope.neg (hf : R.Slope f a) : R.Slope (fun i => -f i) (-a) := by
  simpa only [Slope, neg_div] using Tendsto.neg hf

lemma Slope.scale (hf : R.Slope f a) (b : ℝ) : R.Slope (fun i => b * f i) (b*a) := by
  simpa only [Slope, mul_div_assoc] using Tendsto.const_mul b hf

lemma Slope.mul (hf : R.Slope f a) (hg : Tendsto g l (𝓝 b)) :
    R.Slope (fun i => f i * g i) (a*b) := by
  simpa only [Slope, div_mul_eq_mul_div] using Tendsto.mul hf hg

lemma Slope.chain (hf : S.Slope f a) (hS : R.Slope S.size b) : R.Slope f (a*b) := by
  apply (Tendsto.mul hf hS).congr'
  filter_upwards [S.pos] with i hi
  exact div_mul_div_cancel₀ hi.ne'

lemma Slope.lt (hf : R.Slope f a) (hg : R.Slope g b) (hab : a < b) :
    ∀ᶠ i in l, f i < g i := by
  obtain ⟨c,h₁,h₂⟩ := exists_between hab
  filter_upwards [Tendsto.eventually hf (gt_mem_nhds h₁), Tendsto.eventually hg (lt_mem_nhds h₂),
    R.pos] with i hi hj hk
  exact (div_lt_div_iff_of_pos_right hk).mp (lt_trans hi hj)

lemma Slope.big (hf : R.Slope f a) (ha : 0 < a) : Tendsto f l atTop :=
  tendsto_atTop.2 fun b => ((R.const b).lt hf ha).mono fun _ e => e.le

lemma Slope.squeeze (hf : R.Slope f a) (hg : R.Slope g a)
    (hm : ∀ᶠ i in l, f i ≤ h i ∧ h i ≤ g i) : R.Slope h a := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg
  · filter_upwards [R.pos,hm] with i hi he using div_le_div_of_nonneg_right he.1 hi.le
  filter_upwards [R.pos,hm] with i hi he using div_le_div_of_nonneg_right he.2 hi.le

end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateExact
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


namespace Meter
variable {R S : Meter l}

lemma Slope.exp (hf : R.Slope f a) : R.Rate (fun i => Real.exp (f i)) a :=
  ⟨Eventually.of_forall fun _ => exp_pos _, by simpa only [log_exp]⟩

lemma fixed (R : Meter l) {x : ℝ} (hx : 0 < x) : R.Rate (fun _ => x) 0 :=
  ⟨Eventually.of_forall fun _ => hx, R.const (log x)⟩

lemma Rate.congr (hf : R.Rate f a) (h : f =ᶠ[l] g) : R.Rate g a :=
  ⟨(hf.pos.and h).mono fun _ ⟨p,e⟩ => e ▸ p, hf.slope.congr (h.mono fun _ e => congrArg log e)⟩

lemma Rate.cast (hf : R.Rate f a) (e : a = b) : R.Rate f b := e ▸ hf

lemma Rate.upper (hf : R.Rate f a) : R.Upper f a :=
  ⟨f,hf,hf.pos.mono fun _ h => (abs_of_pos h).le⟩

lemma Rate.mul (hf : R.Rate f a) (hg : R.Rate g b) :
    R.Rate (fun i => f i * g i) (a+b) := by
  refine ⟨(hf.pos.and hg.pos).mono fun _ h => mul_pos h.1 h.2, (hf.slope.add hg.slope).congr ?_⟩
  filter_upwards [hf.pos,hg.pos] with i hi hj using (log_mul hi.ne' hj.ne').symm

lemma Rate.div (hf : R.Rate f a) (hg : R.Rate g b) :
    R.Rate (fun i => f i / g i) (a-b) := by
  refine ⟨(hf.pos.and hg.pos).mono fun _ h => div_pos h.1 h.2, (hf.slope.sub hg.slope).congr ?_⟩
  filter_upwards [hf.pos,hg.pos] with i hi hj using (log_div hi.ne' hj.ne').symm

lemma Rate.inv (hf : R.Rate f a) : R.Rate (fun i => (f i)⁻¹) (-a) := by
  refine ⟨hf.pos.mono fun _ h => inv_pos.mpr h, hf.slope.neg.congr ?_⟩
  exact Eventually.of_forall fun _ => (log_inv _).symm

lemma Rate.pow (hf : R.Rate f a) (k : ℕ) :
    R.Rate (fun i => f i ^ k) (k*a) :=
  ⟨hf.pos.mono fun _ h => pow_pos h _, (hf.slope.scale k).congr
    (Eventually.of_forall fun _ => (log_pow _ _).symm)⟩

lemma Rate.powers (hx : 0 < b) {n : ι → ℕ} (hn : R.Slope (fun i => (n i:ℝ)) a) :
    R.Rate (fun i => b ^ n i) (log b*a) := by
  refine ⟨Eventually.of_forall fun _ => pow_pos hx _, (hn.scale _).congr ?_⟩
  filter_upwards with i
  rw [log_pow,mul_comm]

lemma Rate.lt (hf : R.Rate f a) (hg : R.Rate g b) (hab : a < b) :
    ∀ᶠ i in l, f i < g i := by
  filter_upwards [hf.slope.lt hg.slope hab,hf.pos,hg.pos] with i hi hj hk using
    (log_lt_log_iff hj hk).mp hi

lemma Rate.le (hf : R.Rate f a) (hg : R.Rate g b) (hab : a < b) :
    ∀ᶠ i in l, f i ≤ g i := (hf.lt hg hab).mono fun _ h => h.le

lemma Rate.big (hf : R.Rate f a) (ha : 0 < a) : Tendsto f l atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [(R.fixed (x := |x|+1) (by positivity)).le hf ha] with i hi
  linarith [le_abs_self x]

lemma Rate.small (hf : R.Rate f a) (ha : a < 0) : Tendsto f l (𝓝 0) := by
  apply tendsto_order.2
  exact ⟨fun _ e => hf.pos.mono fun _ h => lt_trans e h, fun _ e => hf.lt (R.fixed e) ha⟩

lemma Rate.chain (hf : S.Rate f a) (hS : R.Slope S.size b) : R.Rate f (a*b) :=
  ⟨hf.pos,hf.slope.chain hS⟩

lemma Rate.lift (hf : S.Rate f a) (hS : R.Slope S.size 0) : R.Rate f 0 :=
  (hf.chain hS).cast (mul_zero _)

lemma Rate.squeeze (hf : R.Rate f a) (hg : R.Rate g a)
    (hm : ∀ᶠ i in l, f i ≤ h i ∧ h i ≤ g i) : R.Rate h a := by
  have hp := (hf.pos.and hm).mono fun _ h => lt_of_lt_of_le h.1 h.2.1
  refine ⟨hp, hf.slope.squeeze hg.slope ?_⟩
  filter_upwards [hp,hf.pos,hm] with i hi hj hk using
    ⟨log_le_log hj hk.1,log_le_log hi hk.2⟩

end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateRound
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


namespace Meter
variable {R S : Meter l}

lemma Slope.ceil (hf : R.Slope f a) (hp : ∀ᶠ i in l, 0 ≤ f i) :
    R.Slope (fun i => (⌈f i⌉₊:ℝ)) a := by
  apply hf.squeeze ((hf.add (R.const 1)).cast (add_zero _))
  filter_upwards [hp] with i hi using ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one hi).le⟩

lemma Slope.floor (hf : R.Slope f a) (hp : ∀ᶠ i in l, 0 ≤ f i) :
    R.Slope (fun i => (⌊f i⌋₊:ℝ)) a := by
  apply ((hf.sub (R.const 1)).cast (sub_zero _)).squeeze hf
  filter_upwards [hp] with i hi
  exact ⟨sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le,Nat.floor_le hi⟩

lemma Rate.max (hf : R.Rate f a) (hg : R.Rate g b) :
    R.Rate (fun i => Max.max (f i) (g i)) (Max.max a b) := by
  refine ⟨hf.pos.mono fun _ h => lt_of_lt_of_le h (le_max_left ..),?_⟩
  apply (Tendsto.max hf.slope hg.slope).congr'
  filter_upwards [hf.pos,hg.pos,R.pos] with i hi hj hk
  rcases le_total (f i) (g i) with h|h
  · rw [max_eq_right (div_le_div_of_nonneg_right (log_le_log hi h) hk.le),max_eq_right h]
  rw [max_eq_left (div_le_div_of_nonneg_right (log_le_log hj h) hk.le),max_eq_left h]

lemma Rate.add (hf : R.Rate f a) (hg : R.Rate g b) :
    R.Rate (fun i => f i + g i) (Max.max a b) := by
  have hs := hf.max hg
  apply hs.squeeze ((hs.mul (R.fixed (show (0:ℝ) < 2 by norm_num))).cast (add_zero _))
  filter_upwards [hf.pos,hg.pos] with i hi hj
  constructor
  · exact max_le (le_add_of_nonneg_right hj.le) (le_add_of_nonneg_left hi.le)
  linarith [le_max_left (f i) (g i),le_max_right (f i) (g i)]

lemma Rate.double (hf : R.Rate f a) (hg : R.Rate g a) :
    R.Rate (fun i => f i + g i) a := (hf.add hg).cast (max_self _)

lemma Rate.ceil_of (hf : R.Rate f a) (hp : ∀ᶠ i in l, 1 ≤ f i) :
    R.Rate (fun i => (⌈f i⌉₊:ℝ)) a := by
  apply hf.squeeze (hf.double hf)
  filter_upwards [hp] with i hi
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans hi)).le.trans
    (add_le_add_right hi _)⟩

lemma Rate.ceil (hf : R.Rate f a) (ha : 0 < a) :
    R.Rate (fun i => (⌈f i⌉₊:ℝ)) a := hf.ceil_of ((hf.big ha).eventually (eventually_ge_atTop 1))

lemma Rate.floor_of (hf : R.Rate f a) (hp : ∀ᶠ i in l, 2 ≤ f i) :
    R.Rate (fun i => (⌊f i⌋₊:ℝ)) a := by
  apply ((hf.div (R.fixed (show (0:ℝ) < 2 by norm_num))).cast (sub_zero _)).squeeze hf
  filter_upwards [hp,hf.pos] with i hi hj
  have h := Nat.lt_floor_add_one (f i)
  exact ⟨by linarith,Nat.floor_le hj.le⟩

lemma Rate.floor (hf : R.Rate f a) (ha : 0 < a) :
    R.Rate (fun i => (⌊f i⌋₊:ℝ)) a := hf.floor_of ((hf.big ha).eventually (eventually_ge_atTop 2))

lemma Rate.log (hf : R.Rate f a) (ha : 0 < a) :
    R.Rate (fun i => Real.log (f i)) 0 := by
  have h := hf.slope.big ha
  refine ⟨h.eventually (eventually_gt_atTop 0),?_⟩
  have hd : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  apply Slope.cast (a := 0*a) _ (zero_mul _)
  apply (Tendsto.mul (hd.comp h) hf.slope).congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_div_cancel₀ (ne_of_gt hi)

end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateBound
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


namespace Meter
variable {R S : Meter l}

lemma Upper.cast (hf : R.Upper f a) (e : a = b) : R.Upper f b := e ▸ hf

lemma Upper.mono (hf : R.Upper f a) (h : ∀ᶠ i in l, |g i| ≤ f i) :
    R.Upper g a := by
  obtain ⟨w,r,p⟩ := hf
  exact ⟨w,r,(h.and p).mono fun _ he => he.1.trans ((le_abs_self _).trans he.2)⟩

lemma Upper.of_le (hf : R.Upper f a) (h : ∀ᶠ i in l, 0 ≤ g i ∧ g i ≤ f i) :
    R.Upper g a := hf.mono (h.mono fun _ he => (abs_of_nonneg he.1).trans_le he.2)

lemma Upper.lt (hf : R.Upper f a) (hg : R.Rate g b) (hab : a < b) :
    ∀ᶠ i in l, f i < g i := by
  obtain ⟨w,r,p⟩ := hf
  filter_upwards [r.lt hg hab,p] with i hi hj using lt_of_le_of_lt ((le_abs_self _).trans hj) hi

lemma Upper.le (hf : R.Upper f a) (hg : R.Rate g b) (hab : a < b) :
    ∀ᶠ i in l, f i ≤ g i := (hf.lt hg hab).mono fun _ h => h.le

lemma bounded (R : Meter l) (a : ℝ) : R.Upper (fun _ => a) 0 :=
  ⟨_,R.fixed (show 0 < |a|+1 by positivity), Eventually.of_forall fun _ =>
    le_add_of_nonneg_right zero_le_one⟩

lemma Upper.lift (hf : S.Upper f a) (hS : R.Slope S.size 0) : R.Upper f 0 := by
  obtain ⟨w,r,p⟩ := hf
  exact ⟨_,r.lift hS,p⟩

lemma Upper.escape (hf : S.Upper f a) (ha : a < 0) (hS : S.Slope R.size 0) (b : ℝ) :
    R.Upper f b := by
  obtain ⟨w,r,p⟩ := hf
  have e := ((R.self.scale b).cast (mul_one _)).exp
  exact ⟨_,e,(p.and (r.le (e.lift hS) ha)).mono fun _ h => h.1.trans h.2⟩

lemma Upper.add (hf : R.Upper f a) (hg : R.Upper g b) :
    R.Upper (fun i => f i + g i) (max a b) := by
  obtain ⟨w,r,p⟩ := hf
  obtain ⟨v,s,q⟩ := hg
  exact ⟨_,r.add s,(p.and q).mono fun _ h => (abs_add_le _ _).trans (add_le_add h.1 h.2)⟩

lemma Upper.mul (hf : R.Upper f a) (hg : R.Upper g b) :
    R.Upper (fun i => f i * g i) (a+b) := by
  obtain ⟨w,r,p⟩ := hf
  obtain ⟨v,s,q⟩ := hg
  refine ⟨_,r.mul s,?_⟩
  filter_upwards [p,q,r.pos] with i hi hj hk
  rw [abs_mul]
  exact mul_le_mul hi hj (abs_nonneg _) hk.le

lemma Upper.div (hf : R.Upper f a) (hg : R.Rate g b) :
    R.Upper (fun i => f i / g i) (a-b) := by
  simpa only [div_eq_mul_inv,sub_eq_add_neg] using hf.mul hg.inv.upper

lemma Upper.pow (hf : R.Upper f a) (n : ℕ) :
    R.Upper (fun i => f i ^ n) (n*a) := by
  obtain ⟨w,r,p⟩ := hf
  refine ⟨_,r.pow n,?_⟩
  filter_upwards [p] with i hi
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hi _

lemma Upper.small (hf : R.Upper f a) (ha : a < 0) : Tendsto f l (𝓝 0) := by
  obtain ⟨w,r,p⟩ := hf
  apply squeeze_zero_norm' _ (r.small ha)
  simpa only [Real.norm_eq_abs] using p

lemma Upper.tiny (hf : R.Upper f a) (ha : a < 0) (S : Meter l) :
    S.Slope f 0 := (hf.small ha).div_atTop S.large

lemma Rate.squeezeBelow (hf : R.Rate f a) (hg : R.Upper g b) (h : b < a) :
    R.Rate (fun i => f i - g i) a := by
  have hp := (hf.div (R.fixed (show (0:ℝ) < 2 by norm_num))).cast (sub_zero _)
  obtain ⟨w,r,p⟩ := hg
  apply hp.squeeze (hf.double hf)
  filter_upwards [hf.pos,p,r.le hp h] with i hi hj hk
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hj.trans hk)
  constructor <;> linarith

end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateScales
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


namespace Meter
variable {R S : Meter l}

def pow (R : Meter l) (j : ℕ) [NeZero j] : Meter l :=
  ⟨fun i => R.size i ^ j, (tendsto_pow_atTop (NeZero.ne j)).comp R.large⟩

def logs (R : Meter l) : Meter l :=
  ⟨fun i => log (R.size i), tendsto_log_atTop.comp R.large⟩

lemma unit (R : Meter l) : R.logs.Rate R.size 1 := ⟨R.pos,R.logs.self⟩

lemma rise (R : Meter l) (j : ℕ) [NeZero j] :
    R.logs.Rate (R.pow j).size j := (R.unit.pow j).cast (mul_one _)

lemma drop (R : Meter l) (j : ℕ) [NeZero j] : R.Slope (R.logs.pow j).size 0 := by
  have h : Tendsto (fun x : ℝ => (log x)^j / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero
  exact h.comp R.large

lemma slower (R : Meter l) : R.Slope R.logs.size 0 := by
  have h := R.drop 1
  simpa only [pow,pow_one] using h

lemma weak (R : Meter l) : R.Rate R.size 0 := R.unit.lift R.slower

lemma step (R : Meter l) {m n : ℕ} [NeZero n] [NeZero m] (h : m < n) :
    (R.pow n).Slope (R.pow m).size 0 :=
  (tendsto_pow_div_pow_atTop_zero h).comp R.large

lemma base (R : Meter l) (j : ℕ) [NeZero j] (hj : 1 < j) :
    (R.pow j).Slope R.size 0 := by
  simpa only [pow,pow_one] using R.step hj

lemma short (R : Meter l) (j : ℕ) [NeZero j] (hj : 1 < j) :
    (R.pow j).Rate R.size 0 := R.weak.lift (R.base j hj)

lemma Slope.lift (hf : S.Slope f a) (hS : R.Slope S.size 0) :
    R.Slope f 0 := (hf.chain hS).cast (mul_zero _)

lemma Slope.shrink (hf : R.Slope f 0) (hg : S.Slope R.size b) :
    S.Slope f 0 := (hf.chain hg).cast (zero_mul _)

lemma Slope.right (hf : R.Slope f a) (b : ℝ) :
    R.Slope (fun i => f i * b) (a*b) := hf.mul tendsto_const_nhds

lemma Slope.divConst (hf : R.Slope f a) (b : ℝ) :
    R.Slope (fun i => f i / b) (a/b) := by simpa only [div_eq_mul_inv] using hf.right b⁻¹

lemma Slope.to_zero (hf : R.Slope f a) (hg : S.Slope g b)
    (hl : S.Slope R.size 0) : S.Slope (fun i => f i + g i) b :=
  ((hf.lift hl).add hg).cast (zero_add _)

lemma at_varying_power {n : ι → ℕ} (hp : ∀ᶠ i in l, 0 < f i)
    (h : R.Slope (fun i => (n i:ℝ)*log (f i)) a) :
    R.Rate (fun i => f i ^ n i) a :=
  ⟨hp.mono fun _ e => pow_pos e _,h.congr (Eventually.of_forall fun _ => (log_pow _ _).symm)⟩

lemma large_of_small (hf : R.Rate f a) (hg : R.Rate g b) (h : a < b) :
    Tendsto (fun i => f i / g i) l (𝓝 0) :=
  (hf.div hg).small (sub_neg.mpr h)

lemma Slope.of_rate (hf : R.logs.Rate f a) (ha : a < 1) :
    R.Slope f 0 := large_of_small hf R.unit ha

lemma Slope.below (hf : R.logs.Upper f a) (ha : a < 1) :
    R.Slope f 0 := (hf.div R.unit).small (sub_neg.mpr ha)

lemma Rate.vanish (hf : R.Rate f a) (hg : R.Rate g b) (h : a < b)
    (hs : S.size = g) : S.Slope f 0 := by
  unfold Slope
  rw [hs]
  exact large_of_small hf hg h

end Meter

end
end Sixteen.Front.Bridge.Rates

end
