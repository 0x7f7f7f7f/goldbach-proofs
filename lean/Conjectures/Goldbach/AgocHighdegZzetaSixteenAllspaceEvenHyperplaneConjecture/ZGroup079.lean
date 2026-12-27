import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup078

-- SPDX-License-Identifier: Apache-2.0

section
-- PanelSolo
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


def probe (s : Gauge) (J : Suite) (U : Front.Batch) (z : O) (k : ℕ) (x : ℝ)
    (φ : O →+ G) := panel s J U z k (x-3*s.d) (x-6*s.d) φ

def solo (s : Gauge) (J : Suite) (U : Front.Batch) (z : O) (k : ℕ) (a x : ℝ)
    (φ : O →+ G) : Ink G := fun l ξ => a * probe s J U z k x φ l ξ

lemma probe_range (s : Gauge) (J : Suite) (U : Front.Batch) (z : O) (k : ℕ) (x : ℝ)
    (φ : O →+ G) : UnitCost (probe s J U z k x φ) :=
  panel_range s J U z k _ _ φ

lemma SetUp.probe (hs : SetUp s p k) (hJ : Sampled s J U τ)
    (hx : 6*s.d ≤ x) {ξ : AddChar G ℂ} (h : x ≤ U.intensity φ z ξ) :
    1/2 ≤ Palette.probe s J U z k x φ none ξ := by
  have he := panel_full hs hJ (sub_nonneg.mpr hx)
    (f:=x-3*s.d) (by linarith only [h] : x-3*s.d+3*s.d ≤ U.intensity φ z ξ)
    (by linarith only [h])
  unfold Palette.probe
  linarith only [he,hs.tiny]

lemma Registered.priced (h : Registered s φ Δ B C J U z k f g v)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Registered s φ Δ B (2*C*1) J U z k f g (fun l ξ => a*v l ξ) := by
  convert h.mul (Tame.const s φ Δ h.tame.scale le_rfl ((abs_of_nonneg ha).trans_le ha')) using 1
  funext l ξ
  exact mul_comm _ _

lemma Readings.solo (h : Readings J U z Δ B) (s : Gauge) (k : ℕ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) (φ : O →+ G) :
    Registered s φ Δ B (2*panelPrice s.n s.d k*1) J U z k (x-3*s.d) (x-6*s.d)
      (Palette.solo s J U z k a x φ) :=
  (h.registered s φ k _ _).priced ha ha'

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelFlash
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


variable {V : Front.Batch} {m : ℕ} {θ : ℝ}

def flashPrice (n : ℕ) (d : ℝ) (k h : ℕ) :=
  2*(2*panelPrice n d k*sumPrice (panelPrice n d k) h)*1

def flash (s : Gauge) (J : Suite) (V U : Front.Batch) (z : O)
    (k h : ℕ) (a x : ℝ) (φ : O →+ G) (i : V.I) : Ink G :=
  fun l ξ => a * portion h (fun j => probe s J U (z*V.raw j) k x φ l ξ) i

lemma flash_registered (hV : ∀ i, Readings J U (z*V.raw i) Δ B)
    (s : Gauge) (k h : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) (φ : O →+ G)
    (i : V.I) : Registered s φ Δ B (flashPrice s.n s.d k h) J U (z*V.raw i)
      k (x-3*s.d) (x-6*s.d) (flash s J V U z k h a x φ i) := by
  have ht (j) := (hV j).registered s φ k (x-3*s.d) (x-6*s.d)
  exact ((ht i).mul ((Tame.avg (fun j => (ht j).tame)).series h)).priced ha ha'

lemma flash_eq (s : Gauge) (J : Suite) (V U : Front.Batch) (z : O)
    (k h : ℕ) (a x : ℝ) (φ : O →+ G) (l : Option Tier) (ξ : AddChar G ℂ) :
    a * Slide.flare h (𝔼 j, probe s J U (z*V.raw j) k x φ l ξ) =
    𝔼 i, flash s J V U z k h a x φ i l ξ := by
  change a * vote h (fun j => probe s J U (z*V.raw j) k x φ l ξ) = _
  rw [vote_eq,mul_expect]
  rfl

variable [Fintype (Γ n)]

def SetUp.beacons (hs : SetUp s p k) (hJ : Sampled s J ((horizontal m s.t).pair V) τ)
    (hf : FlatMoves V m (s.t^84))
    (h : 8*s.t^84/(unitRadius m (scaleT s.t)+1:ℝ) ≤ θ/2)
    (he : 6*s.d ≤ θ/16) (U : Front.Batch) (z : O) :
    Beacons U m n z s.t θ where
  read i := Palette.probe s J ((horizontal m s.t).pair V) (z*(visits U m s.t).raw i)
    k (θ/16) (gridMap n) none
  range i ξ := probe_range _ _ _ _ _ _ _ _ _
  detects i w j ξ hj := hs.probe hJ he (sees hf h i w j ξ hj)

end
end Sixteen.Front.Bridge.Palette

end

section
-- PanelAlign
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Palette
noncomputable section

open Sixteen Sixteen.Aux Sixteen.Window Project
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {Δ : AddSubgroup O}
  {a b c d x y τ ε B L C D : ℝ} {i j k n r : ℕ} {U : Front.Batch} {z : O}
variable {s : Gauge} {v w : Ink G} {l : Tier} {P : Deck}
variable {p : ProductData} {J : Suite} {q : ProductData.Tariff p} {f g : ℝ}


open Slide (rootsBox)
variable {m : ℕ} {t : ℝ}

def trunk (m : ℕ) (t : ℝ) (U : Front.Batch) := (rootsBox m t).pair U

def foliage (m : ℕ) (t : ℝ) (U : Front.Batch) := (horizontal m t).pair (visits U m t)

def matchRoots (m : ℕ) (t : ℝ) (U : Front.Batch) :
    (foliage m t U).I ≃ (trunk m t U).I where
  toFun a := (⟨(a.1.val,a.2.2.val),mem_product.mpr ⟨a.1.property,a.2.2.property⟩⟩,a.2.1)
  invFun b := (⟨b.1.val.1,(mem_product.mp b.1.property).1⟩,b.2,
    ⟨b.1.val.2,(mem_product.mp b.1.property).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

lemma matched (m : ℕ) (t : ℝ) (U : Front.Batch) (i : (foliage m t U).I) :
    (foliage m t U).raw i = (trunk m t U).raw (matchRoots m t U i) := by
  change (unitScale m i.1.val:O) * (U.raw i.2.1 * (Three.vertical i.2.2.val:O)) =
    ((unitScale m i.1.val:O) * (Three.vertical i.2.2.val:O))*U.raw i.2.1
  ring

lemma identical (m : ℕ) (t : ℝ) (U : Front.Batch) (φ : O →+ G) (z : O) :
    (foliage m t U).intensity φ z = (trunk m t U).intensity φ z := by
  funext χ
  refine expect_congr rfl fun i _ => congrArg norm ?_
  exact Fintype.expect_equiv (matchRoots m t U) _ _ fun x => by rw [matched]

lemma aligned (h : Small (trunk m t U) z Δ B) : Small (foliage m t U) z Δ B := by
  intro i j
  rw [matched]
  exact h i _

lemma Registered.above_main {θ : ℝ}
    (h : Registered s φ Δ B C J (trunk m t U) z k f g v) (ht : 2*θ ≤ f) :
    Mesh.above (foliage m t U) φ z θ (v none) := by
  intro χ hχ
  rw [identical]
  exact ht.trans (h.supported χ hχ)

end
end Sixteen.Front.Bridge.Palette

end

section
-- PageInputs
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


lemma channels (h : Masks A ψ) (F : Γ n → ℂ) (i : ι) :
    sqVol (channel A ψ F i) ≤ collected A ψ F := by
  have hle (ξ : Dual (Γ n)) : (A i * ψ ξ i)^2 ≤ localValue A (ψ ξ) := by
    have hp : ψ ξ i ≤ 1 := (single_le_sum (f:=ψ ξ)
      (fun j _ => h.nonneg ξ j) (mem_univ i)).trans (h.partition ξ)
    have h₀ := mul_nonneg (h.pos i) (h.nonneg ξ i)
    have h₁ := mul_le_of_le_one_right (h.pos i) hp
    rw [sq]
    exact (mul_le_of_le_one_right h₀ (h₁.trans (h.top i))).trans
      (single_le_sum (f:=fun j => A j*ψ ξ j)
        (fun j _ => mul_nonneg (h.pos j) (h.nonneg ξ j)) (mem_univ i))
  unfold collected channel
  rw [sqVol,← fiber_fourier_parseval,pool]
  apply expect_le_expect
  intro ξ _
  rw [through_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (hle ξ) (sq_nonneg _)

structure Page where
  Y : ℕ
  N : ℕ
  M : ℕ
  h : ℕ
  t : ℝ

namespace Page
variable (u : Page)

def small := micro u.Y u.N
def middle := selUpper u.N u.M
def top (p : ProductData) := Synthesis.large p.margin u.M u.t
def depthAt (p : ProductData) (a : ℝ) := Synthesis.depth p.margin a u.t
def rate := primeDensity u.small
def ratio := primeDensity (fresh (freezeStep u.Y) u.M)
def budget := 1/u.t^2000

def coarse (p : ProductData) (o : O) (a b : ℝ) : Γ n → ℝ :=
  tiled (u.top p) (u.small ∪ u.middle)
    (selCentered (u.top p) (u.depthAt p a) (u.depthAt p b)) o

def fine (o : O) : Γ n → ℝ := tiled u.middle u.small (Strip.centered u.h u.middle) o

def main (p : ProductData) (o : O) (a b : ℝ) (F f g : Γ n → ℂ) :=
  ‖form (u.coarse p o a b) f g‖ ≤ u.budget*sqVol F

def minor (o : O) (F f g : Γ n → ℂ) :=
  ‖form (u.fine o) f g‖ ≤ u.budget*sqVol F

def little (o : O) (μ η : ℝ) (F f g : Γ n → ℂ) :=
  |Mesh.gap (shield u.small o) u.rate f g| ≤ η*u.rate*(μ*sqVol F)

structure Room (μ η : ℝ) : Prop where
  density : 0 < μ
  pos : 0 < η
  main : u.budget ≤ η*μ*μ
  minor : u.budget ≤ η*u.ratio*μ

end Page

end
end Sixteen.Front.Bridge.Close

end

section
-- PageCheck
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


variable {u : Page}

lemma main_swap (h : u.main p o a b F f g) : u.main p o b a F g f := by
  have he : u.coarse (n:=n) p o b a = u.coarse p o a b := by
    have hw : selCentered (u.top p) (u.depthAt p b) (u.depthAt p a) =
        selCentered (u.top p) (u.depthAt p a) (u.depthAt p b) := by
      funext l
      rw [selCentered,selCentered,mul_comm,selCov_symm]
    rw [Page.coarse,Page.coarse,hw]
  rw [Page.main,he,form_swap]
  exact h

lemma minor_swap (h : u.minor o F f g) : u.minor o F g f := by
  rw [Page.minor,form_swap]
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem Page.Room.check (hr : u.Room μ η) (hη : η ≤ p.tolerance ι b)
    (hA : Masks A ψ)
    (h₁ : ∀ i j, u.main p o (A i) (A j) F (channel A ψ F i) (channel A ψ F j))
    (h₂ : ∀ i j, u.minor o F (channel A ψ F i) (channel A ψ F j))
    (h₃ : ∀ i j, u.little o μ η F (channel A ψ F i) (channel A ψ F j)) :
    p.Checked u.Y u.N u.M u.h u.t b A ψ F o μ := by
  have hf : 0 ≤ sqVol F := sum_nonneg fun _ _ => sq_nonneg _
  have hμ := hr.density
  have hε := hr.pos.trans_le hη
  have hρ : 0 < u.rate := primeDensity_pos (first_prime _ _)
  have hX : 0 < u.ratio := primeDensity_pos (fresh_prime _ _)
  have hv := collect_nn hA F
  have hw : μ*sqVol F ≤ funds A ψ F μ := le_add_of_nonneg_right hv
  have hd : 0 ≤ funds A ψ F μ := (mul_nonneg hμ.le hf).trans hw
  have hs (i) : sqVol (channel A ψ F i) ≤ 4*funds A ψ F μ := by
    unfold funds
    linarith only [channels hA F i,mul_nonneg hμ.le hf,hv]
  have hp : 0 < p.tolerance ι b * u.ratio := by positivity
  unfold ProductData.Checked
  refine ⟨hp,hs,fun i j => (h₁ i j).trans ?_,
    channel A ψ F,fun _ => 1,hs,fun i => ?_,fun _ => le_rfl,
    fun i j => (h₂ i j).trans ?_,fun i j => (h₃ i j).trans ?_⟩
  · refine (mul_le_mul_of_nonneg_right hr.main hf).trans ?_
    rw [mul_assoc (η*μ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hη hμ.le) hw (by positivity) (by positivity)
  · rw [sub_self]
    simp only [sqVol,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero]
    change 0 ≤ (p.tolerance ι b * u.ratio)^2*(4*funds A ψ F μ)
    positivity
  · refine (mul_le_mul_of_nonneg_right hr.minor hf).trans ?_
    rw [mul_assoc (η*u.ratio)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hη hX.le) hw (by positivity) hp.le
  exact mul_le_mul (mul_le_mul_of_nonneg_right hη hρ.le) hw (mul_nonneg hμ.le hf) (mul_nonneg hε.le hρ.le)

end
end Sixteen.Front.Bridge.Close

end

section
-- PageData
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
variable {u : Page}

structure Allocation where
  C : ℝ
  θ : ℝ
  η : ℝ
  D : ℝ
  v : ℝ
  k : ℕ
  pos : 0 < D
  toll : 0 < η
  risk : 0 < v
  cap : C ≤ k
  pair : 48*v*Mesh.budget D C θ ≤ η
  peak : 12*v*Mesh.budget D C θ ≤ 1/5000

def Allocation.cash (a : Allocation) := Mesh.budget a.D a.C a.θ

lemma allocation {D : ℝ} (hD : 0 < D) (hη : 0 < η) (C θ : ℝ)
    (k : ℕ) (hk : C ≤ k) :
    ∃ w : Allocation, w.C = C ∧ w.θ = θ ∧ w.η = η ∧ w.D = D ∧ w.k = k := by
  let L := Mesh.budget D C θ
  have hl : 0 < L := (allowance_le hD).1
  let v := min (η/(48*L)) ((1/5000)/(12*L))
  have hv : 0 < v := by unfold v; positivity
  have h₁ : 48*v*L ≤ η := by
    linarith only [(le_div_iff₀ (show 0 < 48*L by positivity)).mp
      (show v ≤ η/(48*L) from min_le_left ..)]
  have h₂ : 12*v*L ≤ 1/5000 := by
    linarith only [(le_div_iff₀ (show 0 < 12*L by positivity)).mp
      (show v ≤ (1/5000)/(12*L) from min_le_right ..)]
  exact ⟨⟨C,θ,η,D,v,k,hD,hη,hv,hk,h₁,h₂⟩,rfl,rfl,rfl,rfl,rfl⟩

variable [Mobile.Reach] {δ c W : ℝ} {r : Allocation}
  {Q : ConeSelection (freezeStep u.Y) 0 ε δ c W T h ∅}

structure Gate (u : Page) (s : Gauge) (r : Allocation)
    (Q : ConeSelection (freezeStep u.Y) 0 ε δ c W T h ∅)
    (n j : ℕ) [Fintype (Γ n)] (B : ℝ) : Prop where
  tick : s.t = u.t
  time : 0 ≤ s.t
  cap : s.t*B ≤ (Mobile.cover s.t:ℝ)/2
  price : Rating r.C r.θ r.k
  paid : Screening Q n j r.k u.N r.θ r.v s.t
  light : ∀ z V, shines u.Y s.t z V →
    Lamp Q n ((horizontal (freezeStep u.Y) s.t).pair V) z r.D

end
end Sixteen.Front.Bridge.Close

end

section
-- PageSite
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

def raw (Q : ConeSelection (freezeStep u.Y) 0 ε δ c W T h ∅) (n : ℕ) (x : Γ n) :=
  (Q.F n 0 x:ℂ)

structure Site (u : Page) (s : Gauge) (r : Allocation)
    (Q : ConeSelection (freezeStep u.Y) 0 ε δ c W T h ∅)
    (n j : ℕ) [Fintype (Γ n)] (B μ : ℝ) (o : O) (F : Γ n → ℂ) : Prop extends
    Gate u s r Q n j B where
  density : μ = Q.density
  pos : 0 < μ
  size : totalMass (Q.F n) = 4*sqVol F
  place : ∀ J, shield (n:=n) J o = weightAt Q j J
  data : F = moveBy (offset Q n j) (raw (u:=u) Q n)

def Accepted (u : Page) (s : Gauge) (r : Allocation)
    (Q : ConeSelection (freezeStep u.Y) 0 ε δ c W T h ∅)
    (n j : ℕ) [Fintype (Γ n)] (V : Front.Batch) (f : Γ n → ℂ) :=
  SumOf Q V s.t j r.k r.θ (fundsAt Q n r.cash) f

lemma Gate.offer (g : Gate u s r Q n j B)
    (hz : shines u.Y s.t z V)
    (hU : Small ((horizontal (freezeStep u.Y) s.t).pair V) z Q.lattice B)
    (hw : Tame s (gridMap n) Q.lattice B r.C w)
    (hh : above ((horizontal (freezeStep u.Y) s.t).pair V) (gridMap n) z r.θ (w none)) :
    Signal Q V s.t r.k r.θ r.cash (through (w none) (raw (u:=u) Q n)) :=
  offered (g.light _ _ hz) g.price r.cap hz.1 hz.2.1 g.cap hU hw hh

lemma Site.one (g : Site u s r Q n j B μ o F)
    (h : Signal Q V s.t r.k r.θ r.cash (through (w none) (raw (u:=u) Q n))) :
    Accepted u s r Q n j V (through (w none) F) := by
  refine ⟨Unit,inferInstance,inferInstance,fun _ => _,fun _ => r.cash,
    fun _ => h,fun x => ?_,?_⟩
  · rw [Fintype.expect_const,g.data,through_move]
  rw [Fintype.expect_const]

lemma Site.group (g : Site u s r Q n j B μ o F)
    {I : Type} [Fintype I] [Nonempty I] {ws : I → Ink (Γ n)}
    (h : ∀ i, Signal Q V s.t r.k r.θ r.cash (through (ws i none) (raw (u:=u) Q n))) :
    Accepted u s r Q n j V (through (fun χ => 𝔼 i, ws i none χ) F) := by
  refine ⟨I,inferInstance,inferInstance,fun i => through (ws i none) (raw (u:=u) Q n),
    fun _ => r.cash,h,fun x => ?_,?_⟩
  · rw [through_avg (fun i => ws i none),g.data]
    exact expect_congr rfl fun i _ => congrFun (through_move _ _ _) x
  rw [Fintype.expect_const]

end
end Sixteen.Front.Bridge.Close

end

section
-- PageLight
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

lemma Site.little (h : Site u s r Q n j B μ o F) (hf : Accepted u s r Q n j V f)
    (hg : Accepted u s r Q n j V g) : u.little o μ r.η F f g := by
  unfold Page.little
  rw [h.place]
  apply (h.paid.sum h.time hf hg).trans
  have hρ : 0 < u.rate := primeDensity_pos (first_prime _ _)
  have hf₀ : 0 ≤ sqVol F := sum_nonneg fun _ _ => sq_nonneg _
  have hμ := h.pos
  rw [fundsAt,h.size,← h.density]
  change 6*r.v*u.rate*(r.cash*(4*sqVol F)*μ + r.cash*(4*sqVol F)*μ) ≤ _
  have hp : 48*r.v*r.cash ≤ r.η := r.pair
  linarith only [mul_le_mul_of_nonneg_right hp
    (show 0 ≤ u.rate*μ*sqVol F by positivity)]

lemma Site.peak_fee (h : Site u s r Q n j B μ o F) :
    3*r.v*fundsAt Q n r.cash ≤ 1/5000*(μ*sqVol F) := by
  have hx : 0 ≤ sqVol F := sum_nonneg fun _ _ => sq_nonneg _
  rw [fundsAt,h.size,← h.density]
  have hp : 12*r.v*r.cash ≤ 1/5000 := r.peak
  linarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg h.pos.le hx)]

lemma Gate.main (h : Gate u s r Q n j B)
    (hz : shines u.Y s.t z (visits U (freezeStep u.Y) s.t))
    (hU : Project.Small (Palette.trunk (freezeStep u.Y) s.t U) z Q.lattice B)
    {x y : ℝ} (hw : Registered s (gridMap n) Q.lattice B r.C J
      (Palette.trunk (freezeStep u.Y) s.t U) z k x y w) (ht : 2*r.θ ≤ x) :
    Signal Q (visits U (freezeStep u.Y) s.t) s.t r.k r.θ r.cash
      (through (w none) (raw (u:=u) Q n)) :=
  h.offer hz (aligned hU) hw.tame (hw.above_main ht)

lemma Site.main (h : Site u s r Q n j B μ o F)
    (hz : shines u.Y s.t z (visits U (freezeStep u.Y) s.t))
    (hU : Project.Small (Palette.trunk (freezeStep u.Y) s.t U) z Q.lattice B)
    {x y : ℝ} (hw : Registered s (gridMap n) Q.lattice B r.C J
      (Palette.trunk (freezeStep u.Y) s.t U) z k x y w) (ht : 2*r.θ ≤ x) :
    Accepted u s r Q n j (visits U (freezeStep u.Y) s.t) (through (w none) F) :=
  h.one (h.toGate.main hz hU hw ht)

end
end Sixteen.Front.Bridge.Close

end

section
-- PageSeat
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

set_option maxHeartbeats 500000 in
theorem shadow (hs : Seats.seated Q) (he : 0 < ε) (hm : Angles.balanced_mass Q)
    (ht : 0 < scaleT u.t) (h : Gate u s r (Seats.shadow hs he hm i) n j B)
    (hd : sqVol (datum Q n j i) = mass (Q.F n) i) :
    Site u s r (Seats.shadow hs he hm i) n j B Q.density (Placement.base Q j i)
      (datum Q n j i) := by
  refine ⟨h,rfl,Q.density_pos ht,?_,fun _ => rfl,?_⟩
  · rw [Seats.shadow_size,hd]
  funext v
  unfold moveBy raw
  rw [Seats.shadow_F]
  rfl

lemma quotes_small (hq : p.Quotes u.Y u.N u.M u.h u.t) :
    primeDensity (micro u.Y u.N) ≤ (1+1/10000)*primeDensity (fresh (freezeStep u.Y) u.N) :=
  hq.first.trans (mul_le_mul_of_nonneg_right (by linarith only [p.margin_cost,p.gap.fine])
    (primeDensity_pos (fresh_prime _ _)).le)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem capped (hs : Seats.seated Q) (he : 0 < ε) (hm : Angles.balanced_mass Q)
    (hc : Chart (gridMap n) π₀) (hI : I ≠ 0) (hn : I.absNorm ≤ u.N)
    (hq : p.Quotes u.Y u.N u.M u.h u.t)
    (h : Site u s r (Seats.shadow hs he hm i) n j B Q.density (Placement.base Q j i)
      (datum Q n j i))
    (hd : sqVol (datum Q n j i) = mass (Q.F n) i)
    (hf : Signal (Seats.shadow hs he hm i) V s.t r.k r.θ r.cash
      (through w (raw (u:=u) (Seats.shadow hs he hm i) n)))
    (hp : sqVol (through w (datum Q n j i)) ≤ 2001/1000*Q.density*mass (Q.F n) i) :
    Products.regulated Q π₀ hj j i w := by
  have hu := h.peak_fee
  rw [hd] at hu
  have heq : raw (u:=u) (Seats.shadow hs he hm i) n = fun x => (Q.F n i x:ℂ) := by
    funext x
    rw [raw,Seats.shadow_F]
  rw [heq] at hf
  exact Mesh.regulated hs he hm hc hI hn (quotes_small hq) h.paid hf hp hu

end
end Sixteen.Front.Bridge.Close

end

section
-- PageTerms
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

def tops (q : p.Tariff) := insert p.crown (univ.image q.x)

def rows (q : p.Tariff) (d : p.Low) := tops q ∪ d.list.image (fun a => (a/2)^2)

lemma top_mem (q : p.Tariff) : p.crown ∈ tops q := mem_insert_self .. 
lemma level_mem (q : p.Tariff) (i : q.Index) : q.x i ∈ tops q :=
  mem_insert_of_mem (mem_image_of_mem q.x (mem_univ i))

lemma top_props (ha : a ∈ tops q) : p.feeMin ≤ a ∧ a ≤ 1 := by
  rcases mem_insert.mp ha with rfl|h
  · exact ⟨p.crown_high,p.crown_top⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨q.lower i,q.upper i⟩

lemma mid_mem (q : p.Tariff) (ha : a ∈ d.list) : (a/2)^2 ∈ rows q d :=
  mem_union_right _ (mem_image_of_mem _ ha)

lemma row_props (ha : a ∈ rows q d) : 0 < a ∧ a ≤ 1 := by
  rcases mem_union.mp ha with ht|h
  · exact ⟨p.mp.trans_le (top_props ht).1,(top_props ht).2⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨h₁,h₂,_⟩ := d.each hx
  exact ⟨by positivity,pow_le_one₀ (by positivity) (by linarith only [h₂,p.waist])⟩

structure Terms (q : p.Tariff) (d : p.Low) (s : Gauge) (r : Allocation) (k : ℕ) (θ : ℝ) :
    Prop where
  setup : SetUp s p k
  score : ∀ x ∈ rows q d, 6*s.d ≤ x ∧ 2*r.θ ≤ x-3*s.d
  flash : 6*s.d ≤ θ/16 ∧ 2*r.θ ≤ θ/16-3*s.d
  high : gradePrice s.n s.d k q.N ≤ r.C
  medium : 2*panelPrice s.n s.d k*1 ≤ r.C
  low : flashPrice s.n s.d k d.k ≤ r.C
  graded : r.η ≤ p.tolerance q.Index p.feeMin
  crown : r.η ≤ p.tolerance Unit p.crown
  tiny : r.η ≤ p.tolerance Unit d.s
  steps : ∀ x ∈ d.list, r.η ≤ p.tolerance Unit x

lemma Terms.upper {r : Allocation} (h : Terms q d s r k θ) (ha : a ∈ tops q) :
    2*r.θ ≤ a :=
  ((h.score _ (mem_union_left _ ha)).2).trans (sub_le_self _ (by have := s.gap; positivity))

lemma Terms.mid {r : Allocation} (h : Terms q d s r k θ) (ha : a ∈ d.list) :
    6*s.d ≤ (a/2)^2 ∧ 2*r.θ ≤ (a/2)^2-3*s.d :=
  h.score _ (mid_mem q ha)

end
end Sixteen.Front.Bridge.Close

end

section
-- PageTargets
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


def ladder (p : ProductData) (x a : ℝ) := x ≤ a ∧ a ≤ p.label x

structure MainTests (u : Page) (q : p.Tariff) (d : p.Low) (s : Gauge) (C : ℝ)
    (J : Suite) (U : Front.Batch) (z : O) (k : ℕ) (Δ : AddSubgroup O)
    (B : ℝ) (o : O) (F : Γ n → ℂ) : Prop where
  high : ∀ x ∈ tops q, ∀ y ∈ tops q, x ≤ y →
    ∀ a b, ladder p x a → ladder p y b → ∀ (j₀ : Center J) (v w : Ink (Γ n)),
    Marked s (gridMap n) Δ B C p J U z k j₀ x v →
    Marked s (gridMap n) Δ B C p J U z k j₀ y w →
    u.main p o a b F (through (v none) F) (through (w none) F)
  medium : ∀ a ∈ d.list, ∀ v : Ink (Γ n),
    Registered s (gridMap n) Δ B C J U z k ((a/2)^2-3*s.d) ((a/2)^2-6*s.d) v →
    u.main p o a a F (through (v none) F) (through (v none) F)
  strip : ∀ x ∈ rows q d, ∀ y ∈ rows q d, ∀ (f g : ℝ) (v w : Ink (Γ n)),
    Registered s (gridMap n) Δ B C J U z k f (x-6*s.d) v →
    Registered s (gridMap n) Δ B C J U z k g (y-6*s.d) w →
    u.minor o F (through (v none) F) (through (w none) F)

def SideTests (u : Page) (p : ProductData) (s : Gauge) (C : ℝ)
    (J : Suite) (U V : Front.Batch) (z : O) (k : ℕ) (Δ : AddSubgroup O)
    (B : ℝ) (a x : ℝ) (o : O) (F : Γ n → ℂ) :=
  ∀ (i j : V.I) (v w : Ink (Γ n)),
    Registered s (gridMap n) Δ B C J U (z*V.raw i) k (x-3*s.d) (x-6*s.d) v →
    Registered s (gridMap n) Δ B C J U (z*V.raw j) k (x-3*s.d) (x-6*s.d) w →
    u.main p o a a F (through (v none) F) (through (w none) F) ∧
    u.minor o F (through (v none) F) (through (w none) F)

variable {u : Page} {r : Allocation} {Δ : AddSubgroup O} {x y : ℝ}
  {v w : Ink (Γ n)} {j₀ : Center J}

lemma MainTests.ordered (h : MainTests u q d s C J U z k Δ B o F)
    (hx : x ∈ tops q) (hy : y ∈ tops q) (ha : ladder p x a) (hb : ladder p y b)
    (hv : Marked s (gridMap n) Δ B C p J U z k j₀ x v)
    (hw : Marked s (gridMap n) Δ B C p J U z k j₀ y w) :
    u.main p o a b F (through (v none) F) (through (w none) F) := by
  rcases le_total x y with hl|hl
  · exact h.high x hx y hy hl a b ha hb j₀ v w hv hw
  exact main_swap (h.high y hy x hx hl b a hb ha j₀ w v hw hv)

end
end Sixteen.Front.Bridge.Close

end

section
-- PageDesk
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

structure Desk (u : Page) (q : p.Tariff) (d : p.Low) (s : Gauge) (r : Allocation)
    (Q : ConeSelection (freezeStep u.Y) 0 ε δ c W T h ∅)
    (n j : ℕ) [Fintype (Γ n)] (B μ : ℝ) (o : O) (F : Γ n → ℂ) (θ : ℝ)
    (k : ℕ) (U : Front.Batch) (z : O) (J : Suite) (τ : ℝ) : Prop where
  site : Site u s r Q n j B μ o F
  terms : Terms q d s r k θ
  room : u.Room μ r.η
  reads : Readings J (Palette.trunk (freezeStep u.Y) s.t U) z Q.lattice B
  sample : Sampled s J (Palette.trunk (freezeStep u.Y) s.t U) τ
  shines : Mesh.shines u.Y s.t z (visits U (freezeStep u.Y) s.t)
  tests : MainTests u q d s r.C J (Palette.trunk (freezeStep u.Y) s.t U) z k Q.lattice B o F

namespace Desk
variable (h₀ : Desk u q d s r Q n j B μ o F θ k U z J τ)
include h₀

lemma entry (j₀ : Center J) (i : q.Index) :
    Marked s (gridMap n) Q.lattice B r.C p J (Palette.trunk (freezeStep u.Y) s.t U)
      z k j₀ (q.x i) (grade s q J (Palette.trunk (freezeStep u.Y) s.t U) z k j₀ (gridMap n) i) :=
  (h₀.reads.grade s q k j₀ _ i).mono h₀.terms.high

lemma peak (j₀ : Center J) :
    Marked s (gridMap n) Q.lattice B r.C p J (Palette.trunk (freezeStep u.Y) s.t U)
      z k j₀ p.crown (Palette.crest s p J (Palette.trunk (freezeStep u.Y) s.t U) z k (gridMap n)) :=
  (h₀.reads.crest s p k _).mono h₀.terms.medium

lemma marked_pair (hx : x ∈ tops q) (hy : y ∈ tops q) (ha : ladder p x a) (hb : ladder p y b)
    (h₁ : Marked s (gridMap n) Q.lattice B r.C p J (Palette.trunk (freezeStep u.Y) s.t U)
      z k j₀ x w)
    (h₂ : Marked s (gridMap n) Q.lattice B r.C p J (Palette.trunk (freezeStep u.Y) s.t U)
      z k j₀ y w') :
    u.main p o a b F (through (w none) F) (through (w' none) F) ∧
    u.minor o F (through (w none) F) (through (w' none) F) ∧
    u.little o μ r.η F (through (w none) F) (through (w' none) F) := by
  exact ⟨h₀.tests.ordered hx hy ha hb h₁ h₂,
    h₀.tests.strip x (mem_union_left _ hx) y (mem_union_left _ hy) _ _ _ _ h₁.reg h₂.reg,
    h₀.site.little (h₀.site.main h₀.shines h₀.reads.full h₁.reg (h₀.terms.upper hx))
      (h₀.site.main h₀.shines h₀.reads.full h₂.reg (h₀.terms.upper hy))⟩

end Desk

end
end Sixteen.Front.Bridge.Close

end

section
-- PageBoard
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

namespace Desk
variable (h₀ : Desk u q d s r Q n j B μ o F θ k U z J τ)
include h₀

def board (j₀ : Center J) : ProductData.Board q (ProductData.scoreAt n (freezeStep u.Y) z s.t U) :=
  h₀.terms.setup.board h₀.sample q z j₀

lemma pick : ∃ j₀, (h₀.board j₀).Earned F :=
  h₀.terms.setup.pick h₀.sample q z F

set_option maxHeartbeats 550000 in
theorem high (j₀ : Center J) :
    p.Checked u.Y u.N u.M u.h u.t p.feeMin q.pay (h₀.board j₀).ψ F o μ := by
  have h (i l : q.Index) := h₀.marked_pair (level_mem q i) (level_mem q l)
    (a:=q.pay i) (b:=q.pay l) ⟨q.floor i,le_rfl⟩ ⟨q.floor l,le_rfl⟩
    (h₀.entry j₀ i) (h₀.entry j₀ l)
  exact h₀.room.check h₀.terms.graded (h₀.board j₀).masks
    (fun i l => (h i l).1) (fun i l => (h i l).2.1) (fun i l => (h i l).2.2)

set_option maxHeartbeats 550000 in
theorem crown (j₀ : Center J) :
    p.TestedOne u.Y u.N u.M u.h u.t p.crown (h₀.board j₀).v F o μ := by
  have ht : ladder p p.crown p.crown :=
    ⟨le_rfl,(p.label_bounds p.crown_pos.le p.crown_top).1⟩
  have h := h₀.marked_pair (top_mem q) (top_mem q) ht ht (h₀.peak j₀) (h₀.peak j₀)
  exact h₀.room.check h₀.terms.crown
    (ProductData.single_masks p.crown_pos.le p.crown_top (h₀.board j₀).vmax)
    (fun _ _ => h.1) (fun _ _ => h.2.1) (fun _ _ => h.2.2)

set_option maxHeartbeats 550000 in
lemma crown_signal (j₀ : Center J) :
    Signal Q (visits U (freezeStep u.Y) s.t) s.t r.k r.θ r.cash
      (through (fun ξ => p.crown * (h₀.board j₀).v ξ) (raw (u:=u) Q n)) := by
  have he : (fun ξ => p.crown * (h₀.board j₀).v ξ) =
      Palette.crest s p J (Palette.trunk (freezeStep u.Y) s.t U) z k (gridMap n) none := rfl
  rw [he]
  exact h₀.site.toGate.main h₀.shines h₀.reads.full (h₀.peak j₀).reg
    (h₀.terms.upper (top_mem q))

end Desk

end
end Sixteen.Front.Bridge.Close

end

section
-- PageSide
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


abbrev flashBase (u : Page) (s : Gauge) (V : Front.Batch) :=
  (horizontal (freezeStep u.Y) s.t).pair V

abbrev flashShift (u : Page) (s : Gauge) (U : Front.Batch) :=
  visits U (freezeStep u.Y) s.t

structure Side (u : Page) (d : ProductData.Low p) (s : Gauge) (C : ℝ)
    (J : Suite) (U V : Front.Batch) (z : O) (k : ℕ) (Δ : AddSubgroup O)
    (B θ τ : ℝ) (o : O) (F : Γ n → ℂ) : Prop where
  flat : FlatMoves V (freezeStep u.Y) (s.t^84)
  step : 8*s.t^84/(unitRadius (freezeStep u.Y) (scaleT s.t)+1:ℝ) ≤ θ/2
  sample : Sampled s J (flashBase u s V) τ
  reads : ∀ i, Readings J (flashBase u s V) (z*(flashShift u s U).raw i) Δ B
  tests : SideTests u p s C J (flashBase u s V) (flashShift u s U) z k Δ B d.s (θ/16) o F

def shots (u : Page) (d : ProductData.Low p) (s : Gauge) (J : Suite) (U V : Front.Batch)
    (z : O) (k : ℕ) (θ : ℝ) (i : (flashShift u s U).I) : Ink (Γ n) :=
  Palette.flash s J (flashShift u s U) (flashBase u s V) z k d.k d.s (θ/16) (gridMap n) i

variable {u : Page} {r : Allocation} {Δ : AddSubgroup O} {x y : ℝ}
  {v w : Ink (Γ n)} {j₀ : Center J}
variable (h₀ : Side u d s C J U V z k Δ B θ τ o F)
include h₀

lemma Side.shot (hc : flashPrice s.n s.d k d.k ≤ C) (i : (flashShift u s U).I) :
    Registered s (gridMap n) Δ B C J (flashBase u s V)
      (z*(flashShift u s U).raw i) k (θ/16-3*s.d) (θ/16-6*s.d)
      (shots u d s J U V z k θ i) :=
  (flash_registered h₀.reads s k d.k d.pos.le
    (by linarith only [d.small]) (θ/16) (gridMap n) i).mono hc

def Side.sign (hs : SetUp s p k) (ht : 6*s.d ≤ θ/16) :
    Beacons U (freezeStep u.Y) n z s.t θ :=
  hs.beacons h₀.sample h₀.flat h₀.step ht U z

end
end Sixteen.Front.Bridge.Close

end

section
-- PageGroup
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


def group (u : Page) (d : ProductData.Low p) (s : Gauge) (J : Suite) (U V : Front.Batch)
    (z : O) (k : ℕ) (θ : ℝ) (F : Γ n → ℂ) :=
  through (fun ξ => 𝔼 i, shots (n:=n) u d s J U V z k θ i none ξ) F

variable {u : Page} {r : Allocation} {Δ : AddSubgroup O} {x y : ℝ}
  {v w : Ink (Γ n)} {j₀ : Center J}

namespace Side
variable (h₀ : Side u d s C J U V z k Δ B θ τ o F)
include h₀

lemma price (hs : SetUp s p k) (ht : 6*s.d ≤ θ/16) :
    through (fun ξ => d.s*(h₀.sign hs ht).signal d.k ξ) F =
      group u d s J U V z k θ F := by
  apply congrArg (fun v => through v F)
  funext ξ
  exact flash_eq s J (flashShift u s U) (flashBase u s V) z k d.k d.s (θ/16) (gridMap n) none ξ

lemma tests_group (hc : flashPrice s.n s.d k d.k ≤ C) :
    u.main p o d.s d.s F (group u d s J U V z k θ F) (group u d s J U V z k θ F) ∧
    u.minor o F (group u d s J U V z k θ F) (group u d s J U V z k θ F) := by
  have he := through_avg (fun i => shots u d s J U V z k θ i none) F
  have hh (i j) := h₀.tests i j _ _ (h₀.shot hc i) (h₀.shot hc j)
  exact ⟨form_both he he (fun i j => (hh i j).1),form_both he he (fun i j => (hh i j).2)⟩

end Side

end
end Sixteen.Front.Bridge.Close

end
