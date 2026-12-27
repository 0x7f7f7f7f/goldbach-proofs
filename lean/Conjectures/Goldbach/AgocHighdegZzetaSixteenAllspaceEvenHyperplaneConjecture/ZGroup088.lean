import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup087

-- SPDX-License-Identifier: Apache-2.0

section
-- RulerArea
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



structure Area (s : Zoom) (C t : ℝ) (n : ℕ) : Prop where
  inner : spanSide t + 2*shelfN s t ≤ n
  buffer : spanSide t + 4*shelfN s t < n
  free : t * (reachW s t:ℝ) ≤ (shelfN s t:ℝ)/2
  room : C*(stepK t:ℝ)*(reachW s t:ℝ)+(blur s:ℝ)*(s.B t:ℝ) ≤ shelfN s t
  spread : ∀ [Fintype (Γ n)], Spread (gridMap n) 1 (s.H t) (pwr (s.time t) s.β)

lemma Ruler.area (s : Zoom) (he : 0 < ε) (he' : ε ≤ 1) (hC : 0 < C) :
    ∀ᶠ i in during ε, Area s C i.t i.n := by
  let R := scale ε
  have h₀ := s.limit.eventually (atlas_eventually s.pos s.tiny s.dp s.delta
    zero_lt_one (show (1:O) ≠ 0 from one_ne_zero))
  filter_upwards [R.capacity_shelfN s hC,R.free_space s,R.buffer s he,
    R.large.eventually s.grid,R.large.eventually s.scale,R.large.eventually h₀]
      with i hroom hfree hb hg hs hh
  have hj : spanSide i.t+4*shelfN s i.t < i.n := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change (4:ℝ)*(shelfN s i.t:ℝ) ≤ ε/2*spanSide i.t at hb
    linarith only [hb,i.lo]
  refine ⟨by omega,hj,hfree,hroom,?_⟩
  intro ft
  have hn := hg he he' i.lo i.hi
  exact (hh i.n (s.H i.t) hs.2.2.2.1 hn.2.1 hn.2.2).1

structure ScheduleAt (p : ProductData) (q : p.Tariff) (lo : p.Low) (s : Zoom)
    (Y : ℕ) (C D θ d t : ℝ) (n : ℕ) : Prop where
  place : Area s C t n
  docket : ∃ L, Docket s L D t n
  intervals : Intervals p (passage Y t)
  fit : Fits p s t
  produce : ∀ (G : Gauge) [Fintype (Γ n)] (o : O),
    G.K = stepK t → G.H = stepH t → Padded n (s.B t) (blur s) o (sizeLog t) →
      Provision (passage Y t) p G C o n
  marks : ∀ S, Densities S d t → Marks S q lo t d D n (reachW s t)
  visits : ∀ S, Lights S d t θ → VisitMarks S lo t d D θ n (reachW s t)

set_option maxHeartbeats 650000 in
set_option maxRecDepth 4096 in
lemma schedule_at (Y : ℕ) (he : 0 < ε) (he' : ε ≤ 1) (hs : Sized p s)
    (hC : 0 < C) (hD : 0 < D) (hd : 0 < d)
    (hg : RegularLevels q₀ lo d) (ho : LowRoom lo θ) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (1+ε/2)*spanSide t < n →
      (n:ℝ) ≤ (1+ε)*spanSide t → ScheduleAt p q₀ lo s Y C D θ d t n := by
  apply Ruler.lift (ε:=ε) (P:=ScheduleAt p q₀ lo s Y C D θ d)
  obtain ⟨L,hL,hc⟩ := High.census
  let R := Ruler.scale ε
  have hr := Ruler.reach s he
  filter_upwards [Ruler.area s he he' hC,R.docket s (n:=Ruler.n) (Ruler.grid he) hL hc hD,
    R.intervals p Y,R.fit hs,R.provision p hC,hr.marks hD hd hg,hr.visits hD ho]
      with i ha hw hi hf hp hm hv
  exact ⟨ha,⟨L,hw⟩,hi,hf,fun G _ o => hp (passage Y i.t) G i.n (s.B i.t) (blur s) o rfl hi,hm,fun S => hv S d⟩


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerSite
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}
open Angles (Flat)
open Placement
variable {Q : Flat (freezeStep Y₀) z ε p.center (scaleT t)}
  {i : Vertex} [Fintype (Γ n)] {v : Ink (Γ n)}



lemma Area.out (ha : Area s C t n) (hk : G.K = stepK t)
    (hv : Tame G (gridMap n) Q.lattice (reachW s t) C v) :
    outdoors s (mainInk (datum Q n (shelfN s t) i) v) t := by
  intro x hx
  have hh := hv.fee .main trivial
  have hb : C*G.cost .main*(reachW s t:ℝ)+(blur s:ℝ)*(s.B t:ℝ) ≤ shelfN s t := by
    rw [Gauge.cost,hk]
    exact ha.room
  exact (Placement.supported_inner (q:=Q) (i:=i) (w:=v (some .main)) ha.inner hh hb hx).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 520000 in
lemma ScheduleAt.wide (h : ScheduleAt p q₀ lo s Y₀ C D θ d t n)
    (hu : s.Licensed t r n (freezeStep Y₀) z U)
    (hi : Set.InjOn (gridMap n) (↑Q.cell : Set O))
    (hl : ProductData.AtSite (p:=p) Q n (shelfN s t) (s.B t) (blur s) i)
    (hm : Rich t (datum Q n (shelfN s t) i)) (ht : OnTime G k t C D) :
    Wide (passage Y₀ t) p (datum Q n (shelfN s t) i)
      (Placement.base Q (shelfN s t) i) z U s G Q.lattice (reachW s t) C := by
  have hp : Padded n (s.B t) (blur s) (Placement.base Q (shelfN s t) i) (sizeLog t) := hl.padding
  obtain ⟨L,hL⟩ := h.docket
  exact ⟨h.produce G _ ht.main ht.strip hp,h.fit,hm,datum_bound hi _ _,
    fun _ hv => h.place.out ht.main hv,L,D,r,freezeStep Y₀,ht.cost,hL,h.fit,hu.1,
    h.place.spread,h.intervals.in_range,hp⟩


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerGate
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



open Sixteen.ConeSelection

lemma below_depth : ∀ᶠ t : ℝ in atTop, log (lower t) ≤ localDepth t := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  filter_upwards [R.lower_rate.pos] with t ht
  exact (log_le_iff_le_exp ht).mpr (Nat.floor_le (exp_pos _).le)

lemma pick_floor [Reach] (fee : Allocation) (hp : 0 < fee.θ) :
    ∃ L : ℕ, 100*exp (-9*(L:ℝ)) ≤ fee.v ∧
      ∀ Y : ℕ, 0 < Y → ∀ (z : O) {ε δ : ℝ}, 0 < ε → ε ≤ 1/1000 →
      0 < δ → ∀ (c C : ℝ), ∀ᶠ t : ℝ in atTop,
      ∀ (P : FiberShell (freezeStep Y) z ε δ c C t) (b : Scope P)
        {n : ℕ} [Fintype (Γ n)], b.n ≤ n → Correct P t n fee.k L fee.θ := by
  let R : Meter (atTop : Filter ℕ) := ⟨fun i => (i:ℝ),tendsto_natCast_atTop_atTop⟩
  have hh := ((R.exp_rate (-9)).scale (show (0:ℝ)<100 by norm_num)).le
    (R.fixed fee.risk) (by norm_num)
  exact (hh.and (Mesh.correct fee.k hp)).exists

def Guarded (s : Zoom) (Y : ℕ) (ε c C : ℝ) (fee : Allocation) (t : ℝ) :=
  letI : Reach := Slide.ceiling s.ρ
  ∀ G : Gauge, G.t = t →
  ∀ (Q : FiberShell (freezeStep Y) 0 ε Angles.portion c C t)
    (n : ℕ) [Fintype (Γ n)], (1+ε/2)*spanSide t < n →
    (n:ℝ) ≤ (1+ε)*spanSide t →
    principalGrid n ≤ spanI (coneLevel (frozenLevel (freezeStep Y)) Q.D) →
    Area s fee.C t n →
    Close.Gate (passage Y t) G fee Q n (shelfN s t) (reachW s t)


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerGuard
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



open Sixteen.ConeSelection

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem guards (s : Zoom) :
    ∃ D : ℝ, 0 < D ∧ ∀ fee : Allocation, fee.D = D → Rating fee.C fee.θ fee.k →
      ∀ᶠ Y : ℕ in atTop, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/1000 →
      ∀ (c C : ℝ), 0 < c → ∀ᶠ t : ℝ in atTop, Guarded s Y ε c C fee t := by
  letI : Reach := Slide.ceiling s.ρ
  obtain ⟨D,hD,hl⟩ := Mesh.lamp
  refine ⟨D,hD,?_⟩
  intro fee hf hr
  subst D
  obtain ⟨L,hL,h₀⟩ := pick_floor fee hr.positive
  have hlog : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl,eventually_gt_atTop (0:ℕ),hlog.eventually
    (eventually_ge_atTop ((L:ℝ)^1000))] with Y hlamp hY hl₀ ε he he' c C hc
  have h₁ := hlamp (C:=C) he he' Angles.portion_pos hc
  have h₂ := h₀ Y hY 0 he he' Angles.portion_pos c C
  have h₃ := Slide.available (m:=freezeStep Y) (z:=0) (c:=c) (C:=C)
    he he' Angles.portion_pos s.rp s.rt
  filter_upwards [h₁,h₂,h₃,below_depth,tail_exists fee.k fee.risk,
    eventually_ge_atTop (0:ℝ)] with t hl hc' hs hdep ht ht'
  intro G hg Q n ft hn hn' hi ha
  subst t
  obtain ⟨b,hb⟩ := hs Q n hn hn' hi
  subst n
  exact ⟨rfl,ht',ha.free,hr,⟨fee.risk,ha.inner,ha.buffer,le_rfl,hdep,ht,
    L,hl₀,hL,hc' Q b le_rfl⟩,hl Q b⟩


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerDesk
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



variable [Fintype (Γ n)] {F : Γ n → ℂ} {T h : ℕ}
  {Q : ConeSelection (freezeStep Y₀) 0 ε δ c W T h ∅}

lemma Plot.shelves (h₀ : Plot s Y₀ z G θ U V J S)
    (hz : z ≠ 0)
    (h₁ : ScheduleAt p q₀ lo s Y₀ C D θ G.d G.t n)
    (h₂ : Wide (passage Y₀ G.t) p F o z (Palette.trunk (freezeStep Y₀) G.t U) s G Δ (reachW s G.t) C)
    (h₃ : OnTime G k G.t C D) (h₄ : Allows (freezeStep Y₀) Δ) :
    Side (passage Y₀ G.t) lo G C S U V z k Δ (reachW s G.t) θ (G.t^41) o F := by
  have hv := h₀.sideways Δ h₄
  refine ⟨h₀.flat,h₀.step,h₀.side,fun i => (hv i).1,?_⟩
  exact h₂.visit (Z:=visits U (freezeStep Y₀) G.t) h₁.intervals h₃ hz
    (h₁.visits S h₀.bright) (fun i => (hv i).2) _

lemma Plot.desk (h₀ : Plot s Y₀ z G θ U V J S)
    (hz : z ≠ 0)
    (h₁ : ScheduleAt p q₀ lo s Y₀ fee.C D θ G.d G.t n)
    (h₂ : Wide (passage Y₀ G.t) p F o z (Palette.trunk (freezeStep Y₀) G.t U) s G
      Q.lattice (reachW s G.t) fee.C)
    (h₃ : OnTime G k G.t fee.C D) (hh : Terms q₀ lo G fee k θ)
    (hr : (passage Y₀ G.t).Room μ fee.η) :
    letI : Reach := Slide.ceiling s.ρ
    Site (passage Y₀ G.t) G fee Q n j (reachW s G.t) μ o F →
      Desk (passage Y₀ G.t) q₀ lo G fee Q n j (reachW s G.t) μ o F θ k U z J (G.t^41) := by
  let _ : Reach := Slide.ceiling s.ρ
  intro hsite
  obtain ⟨hrd,hf⟩ := h₀.reads Q.lattice (allows Q)
  exact ⟨hsite,hh,hr,hrd,h₀.main,h₀.shine,
    h₂.full h₁.intervals h₃ hz (h₁.marks J h₀.dense) hf⟩


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerEarn
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}
open Angles (Flat)
open Placement ProductData Fixed
variable {Q : Flat (freezeStep Y₀) z ε p.center (scaleT G.t)} {g₀ : Grid Q}
  {i : Vertex} [Fintype (Γ g₀.n)] {I : Ideal O} [Fintype (O ⧸ I)]
  {π₀ : Γ g₀.n →+ (O ⧸ I)} {hj : I ≤ frozenLevel (freezeStep Y₀)}



set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Plot.earn (h₀ : Plot s Y₀ z G θ U V J S) (hz : z ≠ 0)
    (h₁ : ScheduleAt p q₀ lo s Y₀ fee.C D θ G.d G.t g₀.n)
    (h₃ : OnTime G k G.t fee.C D) (hh : Terms q₀ lo G fee k θ)
    (hr : (passage Y₀ G.t).Room Q.density fee.η)
    (hgate : Guarded s Y₀ ε Angles.portion (Angles.flatWidth p.center) fee G.t)
    (hu : s.Licensed G.t r g₀.n (freezeStep Y₀) z (Palette.trunk (freezeStep Y₀) G.t U))
    (hl : ProductData.AtSite (p:=p) Q g₀.n (shelfN s G.t) (s.B G.t) (blur s) i)
    (hx : Rich G.t (datum Q g₀.n (shelfN s G.t) i))
    (hs : Seats.seated Q) (he : 0 < ε) (hm : Angles.balanced_mass Q)
    (hc : Chart (gridMap g₀.n) π₀) (hI : I ≠ 0) (hn : I.absNorm ≤ lower G.t)
    (hq : p.Quotes Y₀ (lower G.t) (upper G.t) (odds G.t) G.t)
    (hlst : Listed q₀ lo G.t) (hcalm : Slide.calm Q g₀.n s.ρ θ p.waste K₀) :
    Products.Paid Q hj π₀ p.α p.d p.σ (Palette.trunk (freezeStep Y₀) G.t U) i := by
  let _ : Reach := Slide.ceiling s.ρ
  have hi := g₀.cell_spacing he
  have hd := Placement.datum_size hi i (shelfN s G.t)
  have hwide := h₁.wide hu hi hl hx h₃
  rw [← Seats.shadow_lattice hs he hm i] at hwide
  have hw := hgate G rfl (Seats.shadow hs he hm i) g₀.n g₀.lo g₀.hi g₀.level h₁.place
  have hsite := Close.shadow (u:=passage Y₀ G.t) (p:=p) (i:=i) (Q:=Q)
    hs he hm hq.time hw hd
  have hdesk := h₀.desk hz h₁ hwide h₃ hh hr hsite
  have hside := h₀.shelves hz h₁ hwide h₃ (allows _)
  obtain ⟨f⟩ := Close.propose (u:=passage Y₀ G.t) (hj:=hj) (Q:=Q) (i:=i)
    hs he hm hc hI hn hq hd hdesk hside h₀.visit
  exact f.earn hq hl hlst hcalm h₀.thin hd


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerMoney
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}
open Angles (Flat)
open Placement
variable {Q : Flat (freezeStep Y₀) z ε p.center (scaleT t)}
  {i : Vertex} [Fintype (Γ n)] {v : Ink (Γ n)}



def densityAt (m : ℕ) (t : ℝ) := frozenDensityFactor m / selLog t

lemma density_at (Q : Flat m z ε p.center (scaleT t)) :
    Q.density = densityAt m t := cluster_density Q

lemma Meter.money (R : Meter l) (m : ℕ) :
    R.logs.Rate (fun i => densityAt m (R.size i)) (-100) := by
  have hs := R.selection.compare (by norm_num) (R.rise 100)
  exact ((R.logs.fixed (frozenDensityFactor_pos m)).div hs).cast (by norm_num)

set_option maxRecDepth 4096 in
lemma Intervals.floor {v : Page} (hi : Intervals p v) :
    1/(sizeLog v.t)^4 ≤ v.ratio := by
  have h : RangeInfo (fresh (freezeStep v.Y) v.M) (sizeLog v.t) := by
    refine ⟨fresh_prime _ _,?_,hi.scale⟩
    intro P hp
    have hn := (selPrimes_mem.mp (mem_sdiff.mp hp).1).2
    refine (Nat.cast_le.mpr hn).trans (hi.short.trans (exp_le_exp.mpr ?_))
    unfold sizeLog
    linarith only [show 0 ≤ v.t^100 by positivity]
  have ht : 0 < sizeLog v.t := by linarith only [h.two]
  apply (div_le_iff₀' (pow_pos ht 4)).mpr
  exact Brun.least h

set_option maxRecDepth 4096 in
lemma paid_room (p : ProductData) (Y : ℕ) (hx : 0 < x) :
    ∀ᶠ t : ℝ in atTop, (passage Y t).Room (densityAt (freezeStep Y) t) x := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  have hm := R.money (freezeStep Y)
  have hf := ((R.logs.fixed zero_lt_one).div (R.book.pow 4)).scale hx
  filter_upwards [R.intervals p Y,hm.pos,R.discount.le ((hm.scale hx).mul hm) (by norm_num),
    R.discount.le (hf.mul hm) (by norm_num)] with t hi hd h₁ h₂
  exact ⟨hd,hx,h₁,h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi.floor hx.le) hd.le)⟩

lemma price_room (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, 1024*((frozenLevel m).absNorm:ℝ) ≤ t^1000*densityAt m t := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  have hn : 0 < ((frozenLevel m).absNorm:ℝ) :=
    Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne m))
  exact (R.logs.fixed (mul_pos (by norm_num : (0:ℝ)<1024) hn)).le
    ((R.unit.pow 1000).mul (R.money m)) (by norm_num)


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerMass
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}
open Angles (Flat)
open Placement
variable {Q : Flat (freezeStep Y₀) z ε p.center (scaleT t)}
  {i : Vertex} [Fintype (Γ n)] {v : Ink (Γ n)}



lemma mass_ratio (h : (1-ε)*(H:ℝ)^8 ≤ (1+ε)*x) (he : ε ≤ 1/4) (hx : 0 ≤ x)
    (hn : (n:ℝ) ≤ (1+ε)*H) : (n:ℝ)^8 ≤ 1024*x := by
  have hn' : (n:ℝ) ≤ 2*H := hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hm := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) hn' 8
  rw [mul_pow] at hm
  linarith only [h,mul_le_mul_of_nonneg_right he hx,
    mul_le_mul_of_nonneg_right he (show 0 ≤ (H:ℝ)^8 by positivity),hm,hx]

set_option maxRecDepth 4096 in
lemma richness (ht : 0 < scaleT t)
    (hprice : 1024*((frozenLevel (freezeStep Y₀)).absNorm:ℝ) ≤ t^1000*densityAt (freezeStep Y₀) t)
    (he : ε ≤ 1/4) (hQ : Angles.balanced_mass Q)
    (hi : Set.InjOn (gridMap n) (↑Q.cell : Set O))
    (hn : (n:ℝ) ≤ (1+ε)*spanSide t) (hx : 0 < mass (Q.F n) i) (j : ℕ) :
    Rich t (datum Q n j i) := by
  have h₁ := (hQ i).1
  rw [← Products.price_mass Q i n] at h₁
  have h₂ := mass_ratio h₁ he (mul_nonneg (Q.price_pos ht).le hx.le) hn
  have h₃ : 1024*Q.price ≤ t^1000 := by
    rw [← density_at Q,Products.density_eq,← mul_div_assoc] at hprice
    apply le_of_mul_le_mul_right _ (show 0 < ((frozenLevel (freezeStep Y₀)).absNorm:ℝ)
      from Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne _)))
    linarith only [(le_div_iff₀ (Q.price_pos ht)).mp hprice]
  rw [Rich,torus_card,Nat.cast_pow,datum_size hi]
  rw [← mul_assoc] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_right h₃ hx.le)


end
end Sixteen.Front.Bridge.Rates

end

section
-- RulerQuote
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



lemma Meter.sieve_cost (R : Meter l) (hd : 0 < d) :
    ∀ᶠ i in l, sizeLog (R.size i)^6/(2:ℝ)^odds (R.size i) ≤ d*(1/(sizeLog (R.size i))^4) := by
  have hi := R.logs.base 2 (by decide)
  have hs := R.book.lift hi
  have hp := Meter.Rate.powers zero_lt_two R.order_strip
  have hl := (log_pos (show (1:ℝ)<2 by norm_num))
  have hm := (((R.logs.pow 2).fixed zero_lt_one).div (hs.power 4)).scale hd
  exact ((hs.power 6).div hp).le hm (by linarith only [hl])

set_option maxRecDepth 4096 in
lemma Intervals.strip {v : Page} (hi : Intervals p v)
    (hc : sizeLog v.t^6/(2:ℝ)^v.h ≤ p.margin.u*(1/(sizeLog v.t)^4)) :
    Strip.average v.h (selUpper v.N v.M) ≤ (1+p.margin.u)*primeDensity (selUpper v.N v.M) := by
  have h : RangeInfo (selUpper v.N v.M) (sizeLog v.t) := hi.main false
  refine strip_density p.margin h (hc.trans (mul_le_mul_of_nonneg_left ?_ p.margin.pos.le))
  have hp : 0 < sizeLog v.t := by linarith only [h.two]
  exact (div_le_iff₀' (pow_pos hp 4)).mpr (Brun.least h)

lemma Meter.lower_large (R : Meter l) (N : ℕ) :
    ∀ᶠ i in l, N ≤ lower (R.size i) :=
  ((R.lower_rate.big zero_lt_one).eventually (eventually_ge_atTop (N:ℝ))).mono
    fun _ h => Nat.cast_le.mp h

set_option maxRecDepth 4096 in
lemma quotations (p : ProductData) :
    ∀ᶠ Y : ℕ in atTop, ∀ᶠ t : ℝ in atTop, p.Quotes Y (lower t) (upper t) (odds t) t := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  have hm := R.upper_rate.lift R.age'
  have hx := hm.le (R.depth_rate p.margin zero_lt_one) (by linarith only [p.margin.small])
  have hh := hm.le (R.selection.scale p.α).exp (by linarith only [p.run.small])
  filter_upwards [micro_density p.margin] with Y hy
  filter_upwards [R.lower_large (frozenLevel (freezeStep Y)).absNorm,R.intervals p Y,
    hx,hh,R.sieve_cost p.margin.pos,p.access,p.last_small,scaleT_log]
    with t hn hi h₁ h₂ hc ha hs ht
  have hk : Even (odds t) := ⟨_,two_mul _⟩
  exact ⟨hk,hn,hi.extend,Nat.cast_le.mp h₁,hi.strip hc,hy _,ha Y hi.extend h₂,hs,ht.1⟩


end
end Sixteen.Front.Bridge.Rates

end

section
-- FinalTuning
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



lemma Sized.narrow (hs : Sized p s) : s.β ≤ p.σ := by
  have h := mul_le_of_le_one_right p.margin.pos.le (show p.feeMin ≤ 1 by linarith only [p.ms])
  unfold Sized at hs
  linarith only [hs,h,p.margin_cost,p.dl,p.pos]

lemma tiny (h : 0 < x) : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ x := by
  have hx : ∀ᶠ a : ℝ in 𝓝 0, a < x := gt_mem_nhds h
  exact (hx.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

structure Tune (q : p.Tariff) (lo : p.Low) (d θ : ℝ) : Prop where
  levels : RegularLevels q lo d
  top : d ≤ 1/8
  small : 6*d ≤ θ/32
  step : 8*d ≤ p.mesh
  room : 8*d ≤ p.θ

lemma tune (q : p.Tariff) (lo : p.Low) (hθ : 0 < θ) : ∃ d, Tune q lo d θ := by
  have he := (regular_levels q lo).and ((tiny (show (0:ℝ) < 1/8 by norm_num)).and
    ((tiny (show 0 < θ/192 by positivity)).and
      ((tiny (div_pos p.hp (by norm_num : (0:ℝ)<8))).and
      (tiny (div_pos p.gain (by norm_num : (0:ℝ)<8))))))
  obtain ⟨d,hg,hd,ht,h₁,h₂⟩ := he.exists
  exact ⟨d,hg,hd,by linarith,by linarith,by linarith⟩

lemma Tune.vote (h : Tune q₀ lo d θ) : ∃ k : ℕ, (1-d^2/2)^k ≤ d := by
  have h₁ : 0 ≤ 1-d^2/2 := by nlinarith only [h.top,h.levels.pos]
  have h₂ : 1-d^2/2 < 1 := by linarith only [sq_pos_of_pos h.levels.pos]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).eventually
    (gt_mem_nhds h.levels.pos)).exists.imp fun _ h => le_of_lt h

lemma Tune.score (h : Tune q₀ lo d θ) (hx : x ∈ rows q₀ lo) :
    6*d ≤ x ∧ 2*d ≤ x-3*d := by
  obtain ⟨y,hy,hh,_⟩ := h.levels.row _ hx
  constructor <;> linarith only [hh,pow_pos hy 3,h.levels.pos]

structure Discount (q : p.Tariff) (lo : p.Low) (η : ℝ) : Prop where
  pos : 0 < η
  graded : η ≤ p.tolerance q.Index p.feeMin
  crown : η ≤ p.tolerance Unit p.crown
  tiny : η ≤ p.tolerance Unit lo.s
  steps : ∀ x ∈ lo.list, η ≤ p.tolerance Unit x

lemma discount_for (q : p.Tariff) (lo : p.Low) : ∃ η, Discount q lo η := by
  have h : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ lo.list, η ≤ p.tolerance Unit x :=
    (eventually_all_finset _).mpr fun _ hx => tiny (p.toll_pos Unit (lo.each hx).1)
  have h₁ := (tiny (p.toll_pos q.Index p.mp)).and
    ((tiny (p.toll_pos Unit p.crown_pos)).and ((tiny (p.toll_pos Unit lo.pos)).and h))
  have hp₀ : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hp,hg,hc,ht,hs⟩ := (hp₀.and h₁).exists
  exact ⟨η,hp,hg,hc,ht,hs⟩


end
end Sixteen.Front.Bridge.Rates

end

section
-- FinalPrices
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



structure SetPrices (q : p.Tariff) (lo : p.Low) (d : ℝ) (k n : ℕ) (C D : ℝ) : Prop where
  cost : 0 < C
  high : gradePrice n d k q.N ≤ C
  medium : 2*panelPrice n d k*1 ≤ C
  low : flashPrice n d k lo.k ≤ C
  limit : C ≤ D
  cap : 2*lensPrice n d k*C ≤ D

lemma set_prices (q : p.Tariff) (lo : p.Low) (d : ℝ) (k n : ℕ) :
    ∃ C D, SetPrices q lo d k n C D := by
  let C := max 1 (max (gradePrice n d k q.N)
    (max (2*panelPrice n d k*1) (flashPrice n d k lo.k)))
  exact ⟨C,max C (2*lensPrice n d k*C),zero_lt_one.trans_le (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    le_max_left _ _,le_max_right _ _⟩

lemma Tune.allocate [Reach] (h : Tune q₀ lo d θ) (h₀ : 0 < x) (hC : 0 < C)
    (hη : Discount q₀ lo y) :
    ∃ fee : Allocation, fee.C = C ∧ fee.θ = d ∧ fee.η = y ∧ fee.D = x ∧
      Rating fee.C fee.θ fee.k := by
  have ht := Mesh.rating hC.le h.levels.pos (by linarith only [h.top])
  obtain ⟨k,hk,hh⟩ := (ht.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C))).exists
  obtain ⟨fee,h₁,h₂,h₃,h₄,h₅⟩ := allocation h₀ hη.pos C d k hh
  exact ⟨fee,h₁,h₂,h₃,h₄,by rw [h₁,h₂,h₅];exact hk⟩

lemma Tune.settle (h : Tune q₀ lo d θ) (hh : Discount q₀ lo fee.η) (he : fee.θ = d)
    (hc : SetPrices q₀ lo d k n fee.C D) (hvote : (1-d^2/2)^k ≤ d)
    (hn : Project.precise n d) :
    ∀ᶠ t : ℝ in atTop, ∃ G : Gauge, G.d = d ∧ G.t = t ∧
      Terms q₀ lo G fee k θ ∧ OnTime G k t fee.C D := by
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  have hd := h.levels.pos
  filter_upwards [R.gauges hn hd hd] with t ⟨G,hg,ht,hg',hH,hK,hw⟩
  refine ⟨G,hg',ht,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,hh.graded,hh.crown,hh.tiny,hh.steps⟩,
    hK,hH,hc.limit,?_⟩
  · rw [hg']; exact h.step
  · rw [hg']; exact h.room
  · rw [hg']; exact hw
  · rw [hg']; exact hvote
  · rw [he,hg']; exact fun _ hx => h.score hx
  · rw [he,hg']; constructor <;> linarith only [h.small,hd]
  · rw [hg,hg']; exact hc.high
  · rw [hg,hg']; exact hc.medium
  · rw [hg,hg']; exact hc.low
  · rw [hg,hg']; exact hc.cap


end
end Sixteen.Front.Bridge.Rates

end

section
-- FinalControls
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



structure Booking (q : p.Tariff) (lo : p.Low) (fee : Allocation) (d θ D : ℝ) (k : ℕ) : Prop where
  tune : Tune q lo d θ
  cost : 0 < fee.C
  price : 0 < D
  rated : Rating fee.C fee.θ fee.k
  time : ∀ᶠ t : ℝ in atTop, ∃ G : Gauge, G.d = d ∧ G.t = t ∧
    Terms q lo G fee k θ ∧ OnTime G k t fee.C D

lemma booking (s : Zoom) (q : p.Tariff) (lo : p.Low) (hθ : 0 < θ) (hx : 0 < x) :
    ∃ (fee : Allocation) (d D : ℝ) (k : ℕ), fee.D = x ∧ Booking q lo fee d θ D k := by
  let _ : Reach := Slide.ceiling s.ρ
  obtain ⟨d,hd⟩ := tune q lo hθ
  obtain ⟨η,hη⟩ := discount_for q lo
  obtain ⟨k,hk⟩ := hd.vote
  obtain ⟨n,hn⟩ := precise_exists d
  obtain ⟨C,D,hc⟩ := set_prices q lo d k n
  obtain ⟨fee,hC,h₁,h₂,hD,hr⟩ := hd.allocate hx hc.cost hη
  subst C η
  exact ⟨fee,d,D,k,hD,hd,hc.cost,hc.cost.trans_le hc.limit,hr,hd.settle hη h₁ hc hk hn⟩

structure FixedAt (p : ProductData) (s : Zoom) (Y : ℕ) (fee : Allocation) : Prop where
  quote : ∀ᶠ t : ℝ in atTop, p.Quotes Y (lower t) (upper t) (odds t) t
  guard : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/1000 →
    ∀ᶠ t : ℝ in atTop, Guarded s Y ε Angles.portion (Angles.flatWidth p.center) fee t

theorem fixed_choices (s : Zoom) (q : p.Tariff) (lo : p.Low) (hθ : 0 < θ) :
    ∃ fee d D k, Booking q lo fee d θ D k ∧ ∀ᶠ Y : ℕ in atTop, FixedAt p s Y fee := by
  obtain ⟨L,hL,hg⟩ := guards s
  obtain ⟨fee,d,D,k,hD,hb⟩ := booking s q lo hθ hL
  refine ⟨fee,d,D,k,hb,?_⟩
  filter_upwards [quotations p,hg fee hD hb.rated] with Y hh h
  exact ⟨hh,fun he he' => h he he' _ _ Angles.portion_pos⟩


end
end Sixteen.Front.Bridge.Rates

end

section
-- FinalEarn
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



open Placement Fixed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem Booking.refine (h : Booking q₀ lo fee d θ D k) (hlow : LowRoom lo θ)
    (hs : Sized p s) (hz : z ≠ 0) (hw : 1 ≤ s.ρ*narrowing (freezeStep Y₀))
    (hy : nrm z ≤ Y₀) (hf : FixedAt p s Y₀ fee) (K₀ : ℝ) :
    p.Refinement s z (freezeStep Y₀) θ K₀ := by
  intro e r _hr ε he he'
  let m := freezeStep Y₀
  let R : Meter (atTop : Filter ℝ) := ⟨id,tendsto_id⟩
  have hd := h.tune.levels.pos
  have hplans := plots hw hz hy hd h.tune.top hlow.pos hlow.cap h.tune.small
  have hsch := schedule_at Y₀ he (by linarith only [he']) hs h.cost h.price hd h.tune.levels hlow
  have hg := hf.guard he (by linarith only [he'])
  have hN := R.lower_large (surround (frozenLevel m) e).absNorm
  filter_upwards [h.time,hplans,hsch,hg,hN,hf.quote,ProductData.listed q₀ lo,
    p.padding s m (blur s),price_room m,paid_room p Y₀ fee.toll] with
      t ⟨G,hgd,hgt,terms,clock⟩ plans sch gate hlimit hquote listed padding price room _good
  subst t
  let I := surround (frozenLevel m) e
  intro Q central seated g ft calm inst π₀ chart A hA
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  obtain ⟨W,V,J,S,hW,hp⟩ := plans G hgd rfl r A hA
  refine ⟨W,hW,?_⟩
  intro μ licensed i hmass
  have h₁ := sch g.n g.lo g.hi
  have hl := padding Q he he' seated g (shelfN s G.t) h₁.place.inner i
  have hx := richness (Q:=Q) hquote.time price (by linarith only [he']) central.2
    (g.cell_spacing he) g.hi hmass (shelfN s G.t)
  have hr : (passage Y₀ G.t).Room Q.density fee.η := by
    rw [density_at (p:=p) Q]
    exact room
  rw [← hgd] at h₁
  exact hp.earn (Q:=Q) (g₀:=g) (i:=i) (I:=I) (π₀:=π₀) (hj:=Fixed.inside _ e)
    hz h₁ clock terms hr gate licensed hl hx seated he central.2 chart
    (surround_ne (frozenLevel_ne _) e) hlimit hquote listed calm


end
end Sixteen.Front.Bridge.Rates

end

section
-- FinalResult
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}

open Sixteen.Aux Sixteen.Window Sixteen.Mobile Mesh
variable {ε δ K₀ μ : ℝ} {p : ProductData} {lo : p.Low} {q₀ : ProductData.Tariff p}
  {Y₀ : ℕ} {o : O} {J : Suite} {fee : Allocation}



/-- The three independent unit directions give a jointly sampled family. At each
fixed level the two local tests and the large-denominator estimate hold on
the same cells. The product inequality then gives a prime representation. -/
theorem represents (z : O) (hz : z ≠ 0) (had : Admissible z) : Represents z := by
  obtain ⟨p⟩ := product_data
  obtain ⟨q⟩ := p.tariff
  obtain ⟨s,hs⟩ := sized p
  apply by_narrowing p s hz had hs.narrow
  intro θ K₀ hθ hθ' _
  obtain ⟨lo,hlo⟩ := choose_low p hθ hθ'
  obtain ⟨fee,d,D,k,hb,hf⟩ := fixed_choices s q lo hθ
  exact hf.mono fun _ h hw hy => hb.refine hlo hs hz hw hy h K₀

theorem even_vector (a : Fin 8 → ℤ) (ha : Even (∑ k, a k)) : Represents (vector16 a) := by
  apply represents_ringEquiv quotientEquiv
  by_cases hz : quotientEquiv (vector16 a) = 0
  · rw [hz]
    exact represents_zero
  exact represents _ hz (even_admissible a ha)


end
end Sixteen.Front.Bridge.Rates

end
