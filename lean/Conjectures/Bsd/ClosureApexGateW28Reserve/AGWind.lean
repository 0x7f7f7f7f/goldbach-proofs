import Conjectures.Bsd.ClosureShaInitialV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`p619` Wave W7a).

Complete verbatim `OAI` port of the shared geometric, activation, and housing core
for dual-stage `EllipticRank` pillars (`Apex.hospitality`, `Casting.fees`, `Geo.relative`,
`Gate.fullAudience`):
- `Wind.{Mom, Slope, Face, dir, slope, coord, side, Poly, Sector, radius, rootTau,
  normalizer, dim, dens, angular, Sector.mass}` (`Apex/Wind/{Sector,Angular}.lean`)
- `Apex.{Problem, Problem.Range, Grouping, Grouping.Valid, Grouping.CoverX/Y/Z}` (`Apex/ACT/Cert.lean`)
- `Apex.ACT.{Spec, Spec.Valid, box, Block, Block.Valid, Cert, Cert.Valid, Activates}` (`Apex/ACT/Cert.lean`)
- `Apex.Hop.{Cert, Cert.claim, Cert.Valid, Activates}` (`Apex/ACT/Hop.lean`)
- `Housing.{Rect, Point, Tag, Tags, Axis, Momentum, Env, Env.Valid, Cell, Brick,
  GoodCell, GoodBrick, CellCone, BrickCone, Stock, Fits, Table, Scalar, Gate,
  zoneOf, cellSector, brickSector, activation, activationMass, Ready}`
  (`Housing/{Basic,Region,Ready}.lean`)

Zero stubs, zero omitted `ACT.Activates` hypotheses, LF-only, strictly standard axioms.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

open scoped Classical

namespace Conjectures.Bsd.ShaInitialV2.W7a

/-! ## 1. Verbatim `Apex.Wind` (`Sector.lean` & `Angular.lean`) -/

namespace Wind

open Set MeasureTheory
open scoped Topology

abbrev Mom (ι : Type) := Option ι → ℝ
abbrev Slope (ι : Type) := ι → ℝ
abbrev Face (ι : Type) [Fintype ι] := Mom ι →L[ℝ] ℝ

variable {ι : Type}

/-- Unit-vertical momentum at a slope (verbatim `Wind.dir`). -/
def dir (x : Slope ι) : Mom ι
  | none => 1
  | some i => x i

def slope (p : Mom ι) : Slope ι := fun i => p (some i) / p none

variable [Fintype ι]

def coord (i : Option ι) : Face ι := ContinuousLinearMap.proj i

def side (a : Face ι) : Set (Slope ι) := {x | a (dir x) ≤ 0}

/-- Polyhedral region in slope space (verbatim `Wind.Poly`). -/
def Poly (s : Set (Slope ι)) : Prop :=
  ∃ cuts : Finset (Face ι), ∀ x, x ∈ s ↔ ∀ a ∈ cuts, a (dir x) ≤ 0

/-- Sector of slopes: polytope with nonempty interior (verbatim `Wind.Sector`). -/
structure Sector (ι : Type) [Fintype ι] where
  carrier : Set (Slope ι)
  poly : Poly carrier
  compact : IsCompact carrier
  solid : (interior carrier).Nonempty

namespace Sector

instance : SetLike (Sector ι) (Slope ι) where
  coe := carrier
  coe_injective a b h := by cases a; cases b; cases h; rfl

instance : PartialOrder (Sector ι) :=
  PartialOrder.lift (fun K : Sector ι => (K : Set (Slope ι))) (fun _ _ h => SetLike.coe_injective h)

/-- Closed cone extending a sector (verbatim `Wind.Sector.cone`). -/
def cone (K : Sector ι) : Set (Mom ι) :=
  {p | ∃ r : ℝ, 0 ≤ r ∧ ∃ s ∈ K, p = r • dir s}

end Sector

/-- Euclidean norm on momentum space (verbatim `Wind.radius`). -/
def radius (p : Mom ι) : ℝ := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Option ι))‖

def rootTau : ℝ := Real.sqrt (2 * Real.pi)

/-- In dimension `n`, momentum density at radius one (verbatim `Wind.normalizer`). -/
def normalizer (n : ℕ) : ℝ :=
  (∫⁻ r in Ioi (0 : ℝ),
    ENNReal.ofReal ((r / rootTau) ^ n *
      ((rootTau⁻¹) ^ n * Real.exp (-((r / rootTau) ^ 2 / 2))))).toReal

abbrev dim (ι : Type) [Fintype ι] := Fintype.card (Option ι)

/-- Momentum density as a function of radius, off zero (verbatim `Wind.dens`). -/
def dens (ι : Type) [Fintype ι] (r : ℝ) : ℝ :=
  normalizer (dim ι) / r ^ (dim ι + 1)

/-- Angular probability measure on the vertical-one slice (verbatim `Wind.angular`). -/
def angular (ι : Type) [Fintype ι] : Measure (Slope ι) :=
  volume.withDensity (fun x => ENNReal.ofReal (dens ι (radius (dir x))))

/-- Sector mass under the angular measure (verbatim `Wind.Sector.mass`). -/
def Sector.mass (K : Sector ι) : ℝ := (angular ι).real (K : Set (Slope ι))

end Wind

/-! ## 2. Verbatim `Apex.{Problem, Grouping, ACT, Hop}` (`ACT/Cert.lean`, `ACT/Hop.lean`) -/

namespace Apex

open Wind

/-- Single activation problem (verbatim `Apex.Problem`). -/
structure Problem (ι : Type) [Fintype ι] where
  X : Type
  Y : Type
  Z : Type
  xfin : Finite X
  yfin : Finite Y
  zfin : Finite Z
  sx : X → Sector ι
  sy : Y → Sector ι
  sz : Z → Sector ι
  edge : X → Y → Z → Prop

instance instProblemXFin {ι : Type} [Fintype ι] (A : Problem ι) : Finite A.X := A.xfin
instance instProblemYFin {ι : Type} [Fintype ι] (A : Problem ι) : Finite A.Y := A.yfin
instance instProblemZFin {ι : Type} [Fintype ι] (A : Problem ι) : Finite A.Z := A.zfin

variable {ι : Type} [Fintype ι]

/-- Equilibrium range for propagating costs (verbatim `Apex.Problem.Range`). -/
def Problem.Range (A : Problem ι) (a b : ℝ) : Prop :=
  ∀ x y z, A.edge x y z →
  ∀ p ∈ (A.sx x).cone, ∀ q ∈ (A.sy y).cone,
    p + q ∈ (A.sz z).cone → (p + q) none = 1 → q none ∈ Set.Icc a b

/-- Group inputs and outputs for an activation problem (verbatim `Apex.Grouping`). -/
structure Grouping (A : Problem ι) where
  X : Type
  Y : Type
  Z : Type
  gx : A.X → X
  gy : A.Y → Y
  gz : A.Z → Z
  E : X → Y → Z → Prop
  xfin : Finite X
  yfin : Finite Y
  zfin : Finite Z

instance instGroupingXFin {A : Problem ι} (G : Grouping A) : Finite G.X := G.xfin
instance instGroupingYFin {A : Problem ι} (G : Grouping A) : Finite G.Y := G.yfin
instance instGroupingZFin {A : Problem ι} (G : Grouping A) : Finite G.Z := G.zfin

def Grouping.Valid {A : Problem ι} (G : Grouping A) : Prop :=
  ∀ x y z, A.edge x y z ↔ G.E (G.gx x) (G.gy y) (G.gz z)

def Grouping.CoverX {A : Problem ι} (G : Grouping A) (g : G.X) (p : Mom ι) : Prop :=
  ∃ x, G.gx x = g ∧ p ∈ (A.sx x).cone

def Grouping.CoverY {A : Problem ι} (G : Grouping A) (g : G.Y) (p : Mom ι) : Prop :=
  ∃ y, G.gy y = g ∧ p ∈ (A.sy y).cone

def Grouping.CoverZ {A : Problem ι} (G : Grouping A) (g : G.Z) (p : Mom ι) : Prop :=
  ∃ z, G.gz z = g ∧ p ∈ (A.sz z).cone

namespace ACT

/-- Common parameters for ACT certificates (verbatim `ACT.Spec`). -/
structure Spec (ι : Type) where
  q : ℝ
  h : ℝ
  δ : ℝ
  P : ℝ
  axes : Finset (Option ι)

/-- Validity constraints on ACT parameters (verbatim `ACT.Spec.Valid`). -/
structure Spec.Valid (s : Spec ι) : Prop where
  q_pos : 0 < s.q
  q_le : s.q ≤ 1 / 10 ^ 6
  h_pos : 0 < s.h
  h_le : s.h ≤ s.q
  δ_pos : 0 < s.δ
  δ_le : s.δ ≤ s.q * s.h
  P_ge : 1 / s.q ≤ s.P
  axes_card : s.axes.card ≤ 12
  axes_none : none ∈ s.axes

/-- Closed box, full widths (verbatim `ACT.box`). -/
def box (c w : Mom ι) : Set (Mom ι) := {p | ∀ k, |p k - c k| ≤ w k / 2}

/-- One rectangular product block (verbatim `ACT.Block`). -/
structure Block {A : Problem ι} (G : Grouping A) where
  I : Type
  R : Type
  J : Type
  ifin : Finite I
  rfin : Finite R
  jfin : Finite J
  x : I → J → G.X
  y : R → I → G.Y
  z : R → J → G.Z
  t : ℝ
  C : J → Mom ι
  D : Mom ι
  w : Mom ι
  Rx : ℝ
  Ry : ℝ
  χ : Face ι
  fx : I → J → Mom ι → ℝ
  fy : R → I → Mom ι → ℝ
  fz : R → J → Mom ι → ℝ

instance instBlockIFin {A : Problem ι} {G : Grouping A} (B : Block G) : Finite B.I := B.ifin
instance instBlockRFin {A : Problem ι} {G : Grouping A} (B : Block G) : Finite B.R := B.rfin
instance instBlockJFin {A : Problem ι} {G : Grouping A} (B : Block G) : Finite B.J := B.jfin

namespace Block
variable {A : Problem ι} {G : Grouping A} (B : Block G)

def wz (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then B.w k else (1 + B.t) * B.w k

def wy (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then 6 * B.w k / s.P else B.t * B.w k

def bx (j : B.J) := box (B.C j) B.w
def by' (s : Spec ι) := box B.D (B.wy s)
def bz (s : Spec ι) (j : B.J) := box (B.C j + B.D) (B.wz s)

def claim : ℝ :=
  Nat.card B.I * (Nat.card B.J : ℝ) * dens ι B.Rx * ∏ k : ι, B.w (some k)

/-- Block-level constraints (verbatim `ACT.Block.Valid`). -/
structure Valid (s : Spec ι) (M : ℝ) : Prop where
  match_edge (i r j) : G.E (B.x i j) (B.y r i) (B.z r j)
  t_pos : 0 < B.t
  t_le : B.t ≤ s.P
  w_pos (k) : 0 < B.w k
  C_none (j) : B.C j none = 1
  D_none : B.D none = s.δ
  w_none : B.w none = s.h
  Rx_pos : 0 < B.Rx
  Ry_pos : 0 < B.Ry
  radius_x : ∀ j, ∀ p ∈ B.bx j, radius p ≤ B.Rx
  radius_y : ∀ p ∈ B.by' s, radius p ≤ B.Ry
  χ_y : ∀ p ∈ B.by' s, |B.χ p - 1| ≤ s.h / 8
  vert_y : ∀ p ∈ B.by' s, |p none - s.δ| ≤ s.q * s.δ
  cover_x : ∀ i j, ∀ p ∈ B.bx j, G.CoverX (B.x i j) p
  cover_y : ∀ r i, ∀ p ∈ B.by' s, G.CoverY (B.y r i) p
  cover_z : ∀ r j, ∀ p ∈ B.bz s j, G.CoverZ (B.z r j) p
  cols : s.P ^ 200 * Nat.card B.J * M ≤ Nat.card B.I
  rows : Nonempty B.J →
    (1 - s.q) * Nat.card B.I * (1 + B.t) ^ s.axes.card *
      (1 + (B.Ry / B.Rx) ^ (dim ι + 1) / B.t ^ dim ι) ≤ Nat.card B.R
  fx_cont (i j) : Continuous (B.fx i j)
  fy_cont (r i) : Continuous (B.fy r i)
  fz_cont (r j) : Continuous (B.fz r j)
  score_eq : ∀ i r j, ∀ p ∈ B.bx j, ∀ q ∈ B.by' s, p + q ∈ B.bz s j →
    B.fx i j p + B.fy r i q = B.fz r j (p + q)

end Block

/-- Assembly of blocks (verbatim `ACT.Cert`). -/
structure Cert (A : Problem ι) where
  G : Grouping A
  s : Spec ι
  Key : Type
  finite_key : Finite Key
  B : Key → Block G

instance instCertKeyFin {A : Problem ι} (T : Cert A) : Finite T.Key := T.finite_key

namespace Cert
variable {A : Problem ι} (T : Cert A)

def claim : ℝ :=
  (1 - 10 ^ 4 * T.s.q) * Real.log 2 * ∑ᶠ k, (T.B k).claim

/-- Inter-block compatibility and strict score gap on nonmatches (verbatim `ACT.Cert.Valid`). -/
structure Valid (M : ℝ) : Prop where
  range : A.Range ((1 - T.s.q) * T.s.δ) ((1 + T.s.q) * T.s.δ)
  spec : T.s.Valid
  grouping : T.G.Valid
  block : ∀ k, (T.B k).Valid T.s M
  chi : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
      (T.B a).χ = (T.B c).χ ∧ (T.B b).χ = (T.B c).χ
  select : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
    ∀ p ∈ (T.B a).bx j, ∀ q ∈ (T.B b).by' T.s, p + q ∈ (T.B c).bz T.s j' →
    (T.B a).fx i j p + (T.B b).fy r i' q ≤ (T.B c).fz r' j' (p + q) →
      a = c ∧ b = c ∧ HEq i i' ∧ HEq r r' ∧ HEq j j'

end Cert

/-- Verbatim `ACT.Activates` (`Apex/ACT/Cert.lean`). -/
def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ T : Cert A, T.Valid M ∧ claim ≤ T.claim

end ACT

namespace Hop

/-- Diagonal edge match certificate (verbatim `Apex.Hop.Cert`). -/
structure Cert (A : Problem ι) where
  q : ℝ
  δ : ℝ
  I : Type
  finite : Finite I
  x : I → A.X
  y : I → A.Y
  z : I → A.Z
  K : I → Sector ι

instance instHopCertFin {A : Problem ι} (C : Cert A) : Finite C.I := C.finite

def Cert.claim {A : Problem ι} (C : Cert A) : ℝ :=
  (1 - 10 ^ 4 * C.q) * Real.log 2 * ∑ᶠ i, (C.K i).mass

structure Cert.Valid {A : Problem ι} (C : Cert A) (M : ℝ) : Prop where
  δ_pos : 0 < C.δ
  δ_le : C.δ ≤ C.q
  q_le : C.q ≤ 1 / 10 ^ 6
  range : A.Range ((1 - C.q) * C.δ) ((1 + C.q) * C.δ)
  match_edge (i) : A.edge (C.x i) (C.y i) (C.z i)
  diagonal (i j y) : A.edge (C.x i) y (C.z j) → i = j ∧ C.y i = y
  subset (i) : C.K i ≤ A.sx (C.x i)
  mix (i) : ∀ u ∈ C.K i, ∀ v ∈ A.sy (C.y i),
    (1 - C.δ) • u + C.δ • v ∈ interior (A.sz (C.z i) : Set (Slope ι))
  load (y) : M * (∑ᶠ i : {i // C.y i = y}, (C.K i.1).mass) ≤ C.q * (A.sy y).mass / C.δ

/-- Verbatim `Apex.Hop.Activates` (`Apex/ACT/Hop.lean`). -/
def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ C : Cert A, C.Valid M ∧ claim ≤ C.claim

end Hop
end Apex

/-! ## 3. Verbatim `Housing.{Rect, Env, Cell, Brick, Stock, Fits, Gate, activation, Ready}` -/

namespace Housing

open Wind Apex

/-- Center and width of a rectangle (verbatim `Housing.Rect`). -/
structure Rect (d : ℕ) where
  c : Fin d → ℝ
  w : Fin d → ℝ

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Tag := Fin 6
abbrev Tags := Tag → ℝ
abbrev Axis (d : ℕ) := Fin d ⊕ Tag
abbrev Momentum (d : ℕ) := Option (Axis d) → ℝ

def Rect.vol {d : ℕ} (R : Rect d) : ℝ := ∏ i, R.w i

/-- Numeric parameters for primitive housing geometry (verbatim `Housing.Env`). -/
structure Env where
  d : ℕ
  s : ℝ
  zmin : ℝ
  M : ℝ
  eps : ℝ

def Env.delta (e : Env) : ℝ := e.eps * e.s ^ 20
def Env.guard (e : Env) : ℝ := e.s ^ 5
def Env.margin (e : Env) : ℝ := e.s ^ 100
def Env.dust (e : Env) : ℝ := e.s ^ 1000
def Env.repeatCap (e : Env) : ℝ := 1 / e.s ^ 10

structure Env.Valid (e : Env) : Prop where
  d_lo : 1000 ≤ (e.d : ℝ)
  s_pos : 0 < e.s
  s_hi : (e.d : ℝ) ^ 2 * e.s ≤ 1
  z_lo : 1 / e.s ^ 1000 ≤ e.zmin
  m_lo : e.zmin ≤ e.M
  eps_pos : 0 < e.eps
  eps_hi : e.eps * e.M ^ 10 ≤ 1

structure Cell (d : ℕ) where
  z : ℝ
  tag : Tags
  box : Rect d

structure Brick (d : ℕ) where
  active : Tag
  shift : Tags
  box : Rect d

def Cell.withH {d : ℕ} (x : Cell d) (h : ℝ) : Cell d :=
  { x with tag := fun i => if i = 0 then h else x.tag i }

structure GoodCell (e : Env) (x : Cell e.d) : Prop where
  z_lo : e.zmin ≤ x.z
  z_hi : x.z ≤ e.M
  tag_bdd (i) : |x.tag i| ≤ e.d
  near (i) : |x.box.c i - x.z| ≤ e.dust
  lo (i) : 1 / e.M ≤ x.box.w i
  hi (i) : x.box.w i ≤ e.dust

structure GoodBrick (e : Env) (b : Brick e.d) : Prop where
  step : |b.shift b.active| = 1
  shift_bdd (i) : |b.shift i| ≤ 2 * e.d
  far (i) : |b.box.c i| ≤ e.M
  lo (i) : 1 / e.M ≤ b.box.w i
  hi (i) : b.box.w i ≤ e.dust

structure CellCone (e : Env) (x : Cell e.d) (v : Momentum e.d) (t : ℝ := 0) : Prop where
  r0 : 0 ≤ v none
  tags (i) : |v (some (.inr i)) - v none * x.tag i| ≤ v none * ((1 - t) * e.eps / 2)
  ball (i) : |v (some (.inl i)) - v none * x.box.c i| ≤ v none * (x.box.w i / 2)

def Brick.travel {d : ℕ} (b : Brick d) (v : Momentum d) : ℝ :=
  v (some (.inr b.active)) * b.shift b.active

structure BrickCone (e : Env) (b : Brick e.d) (v : Momentum e.d) : Prop where
  travel_nonneg : 0 ≤ b.travel v
  vertical : |v none - b.travel v * e.delta| ≤ b.travel v * e.delta * e.s ^ 10
  tags (i) : |v (some (.inr i)) - b.travel v * b.shift i| ≤ b.travel v * e.eps * e.s ^ 10
  ball (i) : |v (some (.inl i)) - b.travel v * b.box.c i| ≤ b.travel v * (b.box.w i / 2)

def Cell.payload {d : ℕ} (x : Cell d) : ℝ := x.box.vol / x.z ^ (d + 8)

/-- One whole primitive stack (verbatim `Housing.Stock`). -/
structure Stock (d : ℕ) where
  C : Type
  cfin : Finite C
  cell : C → Cell d
  Y : Type
  yfin : Finite Y
  brick : Y → Brick d
  slot : Type
  sfin : Finite slot
  color : slot → C

instance instStockCFin {d : ℕ} (S : Stock d) : Finite S.C := S.cfin
instance instStockYFin {d : ℕ} (S : Stock d) : Finite S.Y := S.yfin
instance instStockSlotFin {d : ℕ} (S : Stock d) : Finite S.slot := S.sfin

def Stock.place {d : ℕ} (S : Stock d) (i : S.slot) : Cell d := S.cell (S.color i)

abbrev Stock.Table {d : ℕ} (S : Stock d) : Type := S.slot → S.slot → S.Y → ℤ
abbrev Stock.Scalar {d : ℕ} (S : Stock d) : Type := S.slot → S.slot → ℤ

/-- Basic admissibility (verbatim `Housing.Fits`). -/
structure Fits (e : Env) (S : Stock e.d) : Prop where
  cells (c) : GoodCell e (S.cell c)
  bricks (y) : GoodBrick e (S.brick y)
  tag_h (c) : (S.cell c).tag 0 = 0
  shift_h (y) : (S.brick y).shift 0 = 0
  inhabited : Nonempty S.slot
  count_cell : Nat.card S.C ≤ e.M
  count_brick : Nat.card S.Y ≤ e.M
  count_slot : Nat.card S.slot ≤ e.M

/-- Trit gate with exact tag-center support restriction (verbatim `Housing.Gate`). -/
structure Gate {d : ℕ} (S : Stock d) (G : S.Table) : Prop where
  trit (z x y) : |G z x y| ≤ 1
  tags {z x y} : G z x y ≠ 0 →
    ∀ i, (S.place z).tag i - (S.place x).tag i = (S.brick y).shift i

def zoneOf {ι : Type} [Fintype ι] (P : Mom ι → Prop) : Sector ι :=
  if h : ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔ P p then h.choose
  else
    { carrier := Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))
      poly := by
        refine ⟨Finset.univ.biUnion fun i : ι =>
          {(-1 : ℝ) • coord none - coord (some i), coord (some i) - (1 : ℝ) • coord none}, ?_⟩
        intro x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Set.mem_Icc, Pi.le_def]
        constructor
        · rintro ⟨hl, hu⟩ a ⟨i, rfl | rfl⟩
          · change (-1 : ℝ) * 1 - x i ≤ 0; linarith [hl i]
          · change x i - (1 : ℝ) * 1 ≤ 0; linarith [hu i]
        · intro hx
          refine ⟨fun i => ?_, fun i => ?_⟩
          · have h1 := hx ((-1 : ℝ) • coord none - coord (some i)) ⟨i, Or.inl rfl⟩
            change (-1 : ℝ) * 1 - x i ≤ 0 at h1; linarith
          · have h2 := hx (coord (some i) - (1 : ℝ) • coord none) ⟨i, Or.inr rfl⟩
            change x i - (1 : ℝ) * 1 ≤ 0 at h2; linarith
      compact := isCompact_Icc
      solid := ⟨0, mem_interior_iff_mem_nhds.mpr (by
        let U : Set (Slope ι) := Set.pi Set.univ fun _ : ι => Set.Ioo (-1 : ℝ) 1
        have hopen : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
        have hmem : (0 : Slope ι) ∈ U := fun _ _ => ⟨by norm_num, by norm_num⟩
        have hsub : U ⊆ Set.Icc (fun _ : ι => (-1 : ℝ)) (fun _ : ι => (1 : ℝ)) :=
          fun x hx => ⟨fun i => (hx i (Set.mem_univ i)).1.le,
                       fun i => (hx i (Set.mem_univ i)).2.le⟩
        exact Filter.mem_of_superset (hopen.mem_nhds hmem) hsub)⟩ }

def cellSector (e : Env) (x : Cell e.d) (t : ℝ := 0) : Sector (Axis e.d) :=
  zoneOf (fun p => CellCone e x p t)

def brickSector (e : Env) (b : Brick e.d) : Sector (Axis e.d) :=
  zoneOf (BrickCone e b)

/-- Sector problem after repeating slots with shared fuel (verbatim `Housing.activation`). -/
def activation (e : Env) (S : Stock e.d) (G : S.Table) {D : Type} [Finite D] (h : D → ℝ) :
    Problem (Axis e.d) where
  X := S.slot × D
  Y := S.Y
  Z := S.slot × D
  xfin := inferInstance
  yfin := inferInstance
  zfin := inferInstance
  sx x := cellSector e ((S.place x.1).withH (h x.2))
  sy y := brickSector e (S.brick y)
  sz z := cellSector e ((S.place z.1).withH (h z.2))
  edge x y z := x.2 = z.2 ∧ G z.1 x.1 y ≠ 0

def activationMass (e : Env) (S : Stock e.d) {D : Type} [Finite D] (h : D → ℝ) : ℝ :=
  ∑ᶠ x : S.slot × D, (cellSector e ((S.place x.1).withH (h x.2))).mass

/-- Verbatim `Housing.Ready` WITH FULL `ACT.Activates` (`Housing/Ready.lean`). -/
structure Ready (e : Env) (S : Stock e.d) (tol : ℝ) (G : S.Table) : Prop where
  gate : Gate S G
  nonneg (z x y) : 0 ≤ G z x y
  activates {D : Type} [Finite D] (h : D → ℝ) (N : ℝ) :
    (∀ i, |h i| ≤ 1) → 1 ≤ N → Nat.card D * N ≤ e.repeatCap →
      ACT.Activates (activation e S G h) N
        ((1 - tol) * Real.log 2 * activationMass e S h)

end Housing

end Conjectures.Bsd.ShaInitialV2.W7a

/- Additional sector lemmas from openai/math, Apex/Wind/Sector.lean
   (same revision and license as the definitions above). -/
namespace Conjectures.Bsd.ShaInitialV2.W7a.Wind
open Set
open scoped Topology
variable {ι : Type}


theorem dir_none (x : Slope ι) : dir x none = 1 := rfl
theorem dir_some (x : Slope ι) (i : ι) : dir x (some i) = x i := rfl

theorem slope_dir (x : Slope ι) : slope (dir x) = x := by
  funext i
  simp [slope, dir_none, dir_some]

theorem smul_dir_slope {p : Mom ι} (h : p none ≠ 0) :
    p none • dir (slope p) = p := by
  ext (_|i) <;> simp [slope, dir_none, dir_some, mul_div_cancel₀ _ h]

theorem slope_smul (p : Mom ι) {a : ℝ} (ha : a ≠ 0) :
    slope (a • p) = slope p := by ext; simp [slope, mul_div_mul_left _ _ ha]

theorem Sector.cone_iff [Fintype ι] {K : Sector ι} {p : Mom ι} (h : 0 < p none) :
    p ∈ K.cone ↔ slope p ∈ K := by
  constructor
  · rintro ⟨r,hr,s,hs,rfl⟩
    simp [dir_none] at h
    rwa [slope_smul _ h.ne', slope_dir]
  · exact fun hs => ⟨_, h.le, _, hs, (smul_dir_slope h.ne').symm⟩

theorem Sector.dir_mem_cone [Fintype ι] {K : Sector ι} (s) : dir s ∈ K.cone ↔ s ∈ K := by
  rw [Sector.cone_iff (by simp [dir_none]), slope_dir]

end Conjectures.Bsd.ShaInitialV2.W7a.Wind
