import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalPrimeWindows
-- SPDX-License-Identifier: Apache-2.0

open Ogp01AnglesFixedProof

section
/-! Transport of a log-weighted defect to each source of the graph. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

variable {F : Level} {I Y Z : Type} [Fintype Y] [Fintype Z]
  {R L X C : ℝ} {S : Sides F I Y} {T : Sides F (Fin 2) Z}
  {bad : Finset Nat.Primes}
  {n m : ℕ} {a : Fin 30} {v : ℕ → ℝ}

def err (m : ℕ) (v : ℕ → ℝ) (q : ℕ) := |1 - Frozen.signal m v q|

lemma err_nn (m v q) : 0 ≤ err m v q := abs_nonneg _

def central (n : ℕ) (a : Fin 30) := HeckeShadow.part (HeckeShadow.primes n) a

lemma mem_central {q : ℕ} (hq : q.Prime) (hc : q % 30=a.val)
    (h : (n:ℝ) ≤ 3*q ∧ 3*(q:ℝ) ≤ 2*n) : q ∈ central n a := by
  have h₁ : n ≤ 3*q := by exact_mod_cast h.1
  have h₂ : 3*q ≤ 2*n := by exact_mod_cast h.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr (by omega),hq⟩,hc⟩

lemma low {q : ℕ} (h : q ∈ central n a) : (n:ℝ) ≤ 3*q := by
  have ht := (HeckeShadow.prime_facts (mem_filter.mp h).1).2.1
  exact_mod_cast (by omega : n ≤ 3*q)

variable (g : Geom S T R L X C) (y : I × Y) (u : Z → ℕ)

def Tracks (g : Geom S T R L X C) (bad : Finset Nat.Primes)
    (y : I × Y) (u : Z → ℕ) (n : ℕ) (a : Fin 30) :=
  ∀ z q, g.Edge bad y (0,z) q → u z = q.val ∧ q.val ∈ central n a

lemma track_sum (h : Tracks g bad y u n a) (m : ℕ) (v : ℕ → ℝ) :
    ∑ z, g.flow bad y (0,z) * err m v (u z) =
      ∑ q ∈ central n a, ∑ z, if u z = q then g.flow bad y (0,z) * err m v q else 0 := by
  rw [Finset.sum_comm (s:=central n a)]
  refine sum_congr rfl fun z _ => ?_
  rcases (g.flow_nonneg bad y (0,z)).eq_or_lt with hz|hz
  · simp [← hz]
  obtain ⟨q,hq⟩ := g.edge_of_pos hz
  have hm : u z ∈ central n a := (h z q hq).1.symm ▸ (h z q hq).2
  simp [hm]

lemma track_mass (h : Tracks g bad y u n a) (m : ℕ) (v : ℕ → ℝ) (q : Nat.Primes) :
    (∑ z, if u z = q.val then g.flow bad y (0,z) * err m v q.val else 0) ≤
    C*√R * Graph.weight q * err m v q.val := by
  have hc := g.band.c0
  have hw := weight_pos q
  have hd := err_nn m v q.val
  calc
    _ ≤ ∑ z, (C*√R * Graph.weight q * err m v q.val) * g.k q y (0,z) := by
      refine sum_le_sum fun z _ => ?_
      have hk := g.k_nonneg q y (0,z)
      split
      next hu =>
        rcases (g.flow_nonneg bad y (0,z)).eq_or_lt with hz|hz
        · rw [← hz,zero_mul];positivity
        obtain ⟨r,hr⟩ := g.edge_of_pos hz
        have he : r = q := Subtype.ext ((h z r hr).1.symm.trans hu)
        subst r
        rw [hr.flow_eq,mul_right_comm _ (g.k q y (0,z))]
        gcongr
        exact g.rho_snk _
      positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) (g.k_sum q y 0).1

lemma track_price (h : Tracks g bad y u n a) (hn : 0 < (n:ℝ)) (m : ℕ) (v : ℕ → ℝ) :
    ∑ z, g.flow bad y (0,z) * err m v (u z) ≤
      C*√R * (3/n) * Frozen.defect n m a v := by
  have hc := g.band.c0
  rw [track_sum g y u h]
  change _ ≤ _ * ∑ q ∈ central n a, HeckeShadow.wt q * err m v q
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  let r : Nat.Primes := ⟨q,(HeckeShadow.prime_facts (mem_filter.mp hq).1).1⟩
  refine (track_mass g y u h m v r).trans ?_
  have he : Graph.weight r ≤ 3/n * HeckeShadow.wt q := by
    change log q / (q:ℝ) ≤ _ * log q
    rw [div_eq_mul_one_div,mul_comm (3/(n:ℝ))]
    exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (size_pos r) hn).mpr
      (by rw [one_mul];exact low hq)) (log_natCast_nonneg _)
  rw [← mul_assoc _ (HeckeShadow.wt q),mul_assoc (C*√R) (3/(n:ℝ))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*√R)) (err_nn m v q)

end
end HeckeResearch.Windows
end

section
/-! The data needed from the two graphs at a single scale. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

open HeckeResearch.Readings HeckeResearch.Readings.Word

variable {p m r M b D : ℕ} {U X E d δ : ℝ}
  {Y Z Z' ι : Type} [Fintype Y] [Fintype Z] [Fintype Z'] [Fintype ι]
  {g : Bip (Fin (r+1)) (Fin r) Y Z d} {g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ}
  {v : ℕ → ℝ}

def gap (X s t : ℝ) (q : ℕ) := |s+log q-t| ≤ 1/X^6

structure Routes (p m M b D : ℕ) (U X E : ℝ) (v : ℕ → ℝ)
    (g : Bip (Fin (r+1)) (Fin r) Y Z d)
    (g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ) (ι : Type) [Fintype ι] where
  panel : Fin (r+1) × Y → Panel p r M b
  extra : Fin (r+1) × Y → W p M
  read : Reader panel extra D
  near : (z : Fin r × Z) → Row p M z.1
  zeta : Fin r × Z → W p M
  s : Fin (r+1) × Y → ℝ
  t : Fin r × Z → ℝ
  src : ∀ y, exp (-s y) ≤ 2
  snk : ∀ z, exp (t z) ∈ Set.Icc 1 U
  short : ∀ y z, 0 < g.f y z →
    ∃ (q : ℕ) (j : Fin m), q.Prime ∧ (q:ℝ) ≤ U ∧ gap X (s y) (t z) q ∧
      (near z).v ⬝ᵥ (panel y).col = (tauZ q j : W p M) ∧
      extra y = ((q^Sampling.weight m:ℕ):W p M) * zeta z
  time : Z' → ι
  clock : ι → ℝ
  prime : ι → Fin (r+1) × Y → ℕ
  count : (Fintype.card ι:ℝ) ≤ X^6
  valid : ∀ i y, prime i y = 0 ∨
    (prime i y).Prime ∧ (prime i y:ℝ) ≤ X ∧ gap X (s y) (clock i) (prime i y)
  far : (Fin m → ℤ) → Z' → Front p r M
  long : ∀ a y z, 0 < g'.f y (0,z) → (prime (time z) y).Prime ∧
    far a z ⬝ᵥ (panel y).col = (jointZ (prime (time z) y) a : W p M)
  error : ∀ y, ∑ z, g'.f y (0,z) * err m v (prime (time z) y) ≤ E

def price (C R X : ℝ) := C * √R * (3/X) * √X

lemma hit_gap {F : Level} {I J : Type} {S : Sides F I Y} {T : Sides F J Z}
    {R L C : ℝ} (h : Geom S T R L X C) {q : Nat.Primes} {y : I × Y}
    {z : J × Z} {bad : Finset Nat.Primes} (he : h.Edge bad y z q) :
    gap X (S.cell y).mid (T.cell z).mid q.val :=
  ((T.cell z).abs_sub_le ((T.cell z).sub (he.hit _ (S.cell y).mid_box)) (T.cell z).mid_box).trans
    (h.fine_snk z).2

end
end HeckeResearch.Windows
end

section
/-! One prime per time slot for a fixed source. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

variable {F : Level} {I : Type} {r : ℕ} {c C R L X : ℝ}

namespace PairedGrid
variable (U : PairedGrid r c R L X C)
  (s : Colors F (Fin (r+1)) c) (f : Colors F (Fin 2) c)
  (bad : Finset Nat.Primes)

def occurs (i : U.far.T) (y : Fin (r+1) × U.src.Vert s) (q : Nat.Primes) :=
  ∃ z : U.far.Vert f, z.1 = i ∧ (U.far_geom s f).Edge bad y (0,z) q

def pick (i : U.far.T) (y : Fin (r+1) × U.src.Vert s) : ℕ :=
  if h : ∃ q, U.occurs s f bad i y q then h.choose.val else 0

lemma pick_eq {q : Nat.Primes} {y : Fin (r+1) × U.src.Vert s} {z : U.far.Vert f}
    (h : (U.far_geom s f).Edge bad y (0,z) q) :
    U.pick s f bad z.1 y = q.val := by
  have e : ∃ r, U.occurs s f bad z.1 y r := ⟨q,z,rfl,h⟩
  rw [pick,dite_eq_left e]
  obtain ⟨z',he,h'⟩ := e.choose_spec
  exact congrArg Subtype.val (U.common s f h' h he)

def srcTime (y : Fin (r+1) × U.src.Vert s) := ((U.src.sides s).cell y).mid
def farTime (i : U.far.T) := (U.far.slot (0,i)).mid

include f in
lemma src_le (y) : exp (-(U.srcTime s y)) ≤ 2 := by
  have h := U.far_geom s f
  refine (h.src y _ (Slot.mid_box _)).2.trans ?_
  have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) h.band.rr
  linarith

lemma valid (i y) :
    U.pick s f bad i y = 0 ∨
    (U.pick s f bad i y).Prime ∧ (U.pick s f bad i y : ℝ) ≤ X ∧
      gap X (U.srcTime s y) (U.farTime i) (U.pick s f bad i y) := by
  unfold pick
  split
  next h =>
    obtain ⟨z,rfl,hz⟩ := h.choose_spec
    have hi := U.inside s f hz
    have hg := hit_gap (U.far_geom s f) hz
    exact .inr ⟨h.choose.prop,by change Graph.size h.choose ≤ X;linarith only [hi.2,size_pos h.choose],
      hg⟩
  exact .inl rfl

variable (t : Colors F (Fin r) c)

def nearTime (z : Fin r × U.near.Vert t) := ((U.near.sides t).cell z).mid

include s in
lemma near_range (z) : exp (U.nearTime t z) ∈ Set.Icc 1 (C*L) := by
  have h := U.near_geom s t
  have he := h.snk z _ (Slot.mid_box _)
  exact ⟨(by linarith only [h.band.lower_div] : 1 ≤ 2*(L/C)).trans he.1,
    he.2.trans (half_le_self (mul_pos h.band.c0 h.band.l0).le)⟩

end PairedGrid

end
end HeckeResearch.Windows
end

section
/-! Reading the prime assigned to an edge of the two finite graphs. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

open HeckeResearch.Readings.Word

variable {p : ℕ} [hp : Fact p.Prime] {n m B P t M b : ℕ}
  {ρ : GLPrime.PlaceTheory.GQ →* M₂ ℚ_[p]} {r : Nat.Primes}
  {c R L C d δ : ℝ} {a : Fin 30} {v : ℕ → ℝ}
  {A : Ground ρ B P} {T : SamplingFamily ρ B t m} {D : Cut A.hr 30 M}
  (V : Paint A T D a c) (U : PairedGrid (Sampling.size m) c R L n C)
  (hm : 2 ≤ m) (hb : b ≤ M)

lemma tracks (y : V.Src U.src.T) :
    Tracks (U.far_geom V.src V.far) (omitted P 30) y
      (fun z => U.pick V.src V.far (omitted P 30) z.1 y) n a := by
  intro z q h
  refine ⟨U.pick_eq V.src V.far _ h,mem_central q.prop ?_ (U.inside V.src V.far h)⟩
  have he := h.conj (A.unram M D q h.1)
  exact V.far_class (i:=y.1) (x:=y.2.2) (j:=0) (z:=z.2) h.1 he

lemma error_le (hv : Frozen.defect n m a v ≤ √(n:ℝ)) (y : V.Src U.src.T) :
    ∑ z, (U.far_geom V.src V.far).flow (omitted P 30) y (0,z) *
      err m v (U.pick V.src V.far (omitted P 30) z.1 y) ≤ price C R n := by
  have H := (U.far_geom V.src V.far).band
  have hc := H.c0
  exact (track_price _ _ _ (tracks V U y) H.x0 m v).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))

lemma short (y : V.Src U.src.T) (z : V.Near U.near.T)
    (h : 0 < (U.near_geom V.src V.near).flow (omitted P 30) y z) :
    ∃ (q : ℕ) (j : Fin m), q.Prime ∧ (q:ℝ) ≤ C*L ∧
      gap n (U.srcTime V.src y) (U.nearTime V.near z) q ∧
      (V.nearRow z).v ⬝ᵥ (V.panels hm hb y).col = (tauZ q j : W p M) ∧
      V.extra y = ((q^Sampling.weight m:ℕ):W p M) * V.zeta z := by
  obtain ⟨q,hq⟩ := (U.near_geom V.src V.near).edge_of_pos h
  have he := hq.conj (A.unram M D q hq.1)
  have hg := hit_gap (U.near_geom V.src V.near) hq
  exact ⟨q.val,(index m z.1).1,q.prop,hq.size_le,hg,
    V.near_dot hm hb y z hq.1 he,V.extra_edge y z hq.1 he⟩

lemma long (u : Fin m → ℤ) (y : V.Src U.src.T) (z : U.far.Vert V.far)
    (h : 0 < (U.far_geom V.src V.far).flow (omitted P 30) y (0,z)) :
    (U.pick V.src V.far (omitted P 30) z.1 y).Prime ∧
    V.farRow u (0,z) ⬝ᵥ (V.panels hm hb y).col =
      (jointZ (U.pick V.src V.far (omitted P 30) z.1 y) u : W p M) := by
  obtain ⟨q,hq⟩ := (U.far_geom V.src V.far).edge_of_pos h
  have he := hq.conj (A.unram M D q hq.1)
  rw [U.pick_eq V.src V.far _ hq]
  exact ⟨q.prop,V.far_dot hm hb u y (0,z) hq.1 he⟩

end
end HeckeResearch.Windows
end

section
/-! A common source for the two weighted comparisons. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

open HeckeResearch.Readings.Word

variable {p : ℕ} [hp : Fact p.Prime] {n m B P t M b : ℕ}
  {ρ : GLPrime.PlaceTheory.GQ →* M₂ ℚ_[p]} {r : Nat.Primes}
  {c R L C d δ : ℝ} {a : Fin 30} {v : ℕ → ℝ}
  {A : Ground ρ B P} {T : SamplingFamily ρ B t m} {D : Cut A.hr 30 M}
  (V : Paint A T D a c) (U : PairedGrid (Sampling.size m) c R L n C)
  (hm : 2 ≤ m) (hb : b ≤ M)

variable {W₀ H H' C₀ : ℝ}
  (s : Scene (U.src.sides V.src) (U.near.sides V.near) (omitted P 30)
    R L n C W₀ H d)
  (s' : Scene (U.src.sides V.src) (U.far.sides V.far) (omitted P 30)
    R (n/2) n C W₀ H' δ)

def routes (hm : 2 ≤ m) (hfit : jointLoss B t m + b ≤ M)
    (hv : Frozen.defect n m a v ≤ √(n:ℝ)) :
    Routes p m M b (jointLoss B t m) (C*L) n (price C R n) v
      (Scene.bip s) (Scene.bip s') U.far.T where
  panel := V.panels (X:=U.src.T) hm (Nat.le_of_add_left_le hfit)
  extra := V.extra (X:=U.src.T)
  read := V.reader hm hfit U.src.T
  near := V.nearRow (Z:=U.near.T)
  zeta := V.zeta (Z:=U.near.T)
  s := U.srcTime V.src
  t := U.nearTime V.near
  src := U.src_le V.src V.far
  snk := U.near_range V.src V.near
  short := short V U hm (Nat.le_of_add_left_le hfit)
  time z := z.1
  clock := U.farTime
  prime := U.pick V.src V.far (omitted P 30)
  count := U.count
  valid := U.valid V.src V.far (omitted P 30)
  far u z := V.farRow (Z:=U.far.T) u (0,z)
  long := long V U hm (Nat.le_of_add_left_le hfit)
  error := error_le V U hv

structure Realized (p m r M b D : ℕ) (U X E d δ C₀ : ℝ) (v : ℕ → ℝ) where
  Y : Type
  Z : Type
  Z' : Type
  ι : Type
  [fy : Fintype Y]
  [fz : Fintype Z]
  [fz' : Fintype Z']
  [fi : Fintype ι]
  g : Bip (Fin (r+1)) (Fin r) Y Z d
  g' : Bip (Fin (r+1)) (Fin 2) Y Z' δ
  data : ProfileData C₀ g
  data' : ProfileData C₀ g'
  ratio : ∃ k : ℕ, data'.H = k * data.H
  same : data.P = data'.P
  track : Routes p m M b D U X E v g g' ι

include s s' in
theorem realize (hm : 2 ≤ m) (hfit : jointLoss B t m + b ≤ M)
    (hv : Frozen.defect n m a v ≤ √(n:ℝ))
    (hw : C₀ ≤ W₀) (hh : ∃ k : ℕ, H' = k * H) :
    Nonempty (Realized p m (Sampling.size m) M b (jointLoss B t m)
      (C*L) n (price C R n) d δ C₀ v) :=
  ⟨{
    Y := U.src.Vert V.src
    Z := U.near.Vert V.near
    Z' := U.far.Vert V.far
    ι := U.far.T
    g := Scene.bip s
    g' := Scene.bip s'
    data := Scene.data s hw
    data' := Scene.data s' hw
    ratio := hh
    same := rfl
    track := routes V U s s' hm hfit hv
  }⟩

end
end HeckeResearch.Windows
end

section
/-! Conditions on the scales sufficient for realizing the sampled relation. -/

open Finset Filter Real
open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 Graph
open DeltaShadowAngles
open DeltaShadowAngles.CurveBSD.BSD.P7.Graph
open GLPrime.Fiber GLPrime.Lie GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.Swell GLPrime.Swell.Extension
open HeckeResearch.Sampling
open scoped Classical Topology BigOperators
namespace HeckeResearch.Windows
noncomputable section

open HeckeResearch.Readings.Word

variable {p : ℕ} [hp : Fact p.Prime] {n m B P t M b : ℕ}
  {ρ : GLPrime.PlaceTheory.GQ →* M₂ ℚ_[p]} {r : Nat.Primes}
  {c R L C d δ : ℝ} {a : Fin 30} {v : ℕ → ℝ}
  {A : Ground ρ B P} {T : SamplingFamily ρ B t m} {D : Cut A.hr 30 M}
  (V : Paint A T D a c) (U : PairedGrid (Sampling.size m) c R L n C)
  (hm : 2 ≤ m) (hb : b ≤ M)

def demand (p B t m : ℕ) := (p:ℝ)^(5*coarse B t m)*30

structure Feasible (p B P t m M b : ℕ) (K C₀ C R L X d δ : ℝ) : Prop where
  deg : 2 ≤ m
  power : 2*m ≤ p^t
  tall : coarse B t m ≤ M
  fit : jointLoss B t m + b ≤ M
  spacing : Spacing (Sampling.size m) (demand p B t m) R L X C
  energy : cap p P M K C X ≤ R
  cost : C₀ ≤ R
  small : (P:ℝ)+30 ≤ √L
  central : L ≤ X/2
  distinguish : (C*X)^2 ≤ (p:ℝ)^M
  heights : ∃ H : ℝ, ∃ k : ℕ, Budget R L X C R H d ∧ Budget R (X/2) X C R (k*H) δ

variable {K C₀ : ℝ}

theorem feasible (A : Ground ρ B P) (hK : EnergyEstimate K)
    (h : Feasible p B P t m M b K C₀ C R L n d δ)
    (ha : a.val.Coprime 30) (hv : Frozen.defect n m a v ≤ √(n:ℝ)) :
    Nonempty (Realized p m (Sampling.size m) M b (jointLoss B t m)
      (C*L) n (price C R n) d δ C₀ v) := by
  have hpM : 0 < M := lt_of_lt_of_le (by unfold coarse; omega) h.tall
  obtain ⟨T⟩ := system_exists A.hr h.power
  obtain ⟨D⟩ := finite_level A.hr 30 A.odd hpM
  obtain ⟨V⟩ := paint_exists A T D h.tall (c:=demand p B t m) le_rfl ha
  obtain ⟨G⟩ := h.spacing.windows
  obtain ⟨H,k,hn,hf⟩ := h.heights
  have s := scene A D hK (G.near_geom V.src V.near) hn h.energy h.small h.distinguish
  have s' := scene A D hK (G.far_geom V.src V.far) hf h.energy
    (h.small.trans (sqrt_le_sqrt h.central)) h.distinguish
  exact realize V G s s' h.deg h.fit hv h.cost ⟨k,rfl⟩

end
end HeckeResearch.Windows
end
