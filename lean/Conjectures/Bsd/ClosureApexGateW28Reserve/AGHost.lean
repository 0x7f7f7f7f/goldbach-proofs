import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Scale
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase18
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase20
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase24
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Mathlib.Data.ZMod.ValMinAbs
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase29

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Gate.Dial -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

structure Dial extends Housing.Env where
  I : Inv.Scale
  N : ℕ
  n : ℕ
  k : ℕ
  d_large : 1000000 ≤ (d : ℝ)
  s_pos : 0 < s
  eps_pos : 0 < eps
  d_N : (d : ℝ) ^ 10000 ≤ N
  G_N : (I.G : ℝ) ^ 10000 ≤ N
  eps_N : (Real.log eps⁻¹) ^ 10000 ≤ N
  N_n : (N : ℝ) ^ 10000 ≤ n
  n_H : (n : ℝ) ≤ I.H
  H_s : I.H ^ 10000 ≤ s⁻¹
  s_z : s⁻¹ ^ 1000 ≤ zmin
  z_M : zmin ≤ M
  M_eps : M ^ (100000 * d) ≤ eps⁻¹
  width_ge : 1 ≤ k * Real.log 2 / n
  width_le : k * Real.log 2 / n ≤ I.G

namespace Dial

variable (d : Dial)

def width : ℝ := d.k * Real.log 2 / d.n

private theorem carry {x y : ℝ} {n : ℕ}
    (h : 1000000 ≤ x) (hxy : x ^ n ≤ y) (hn : n ≠ 0) : 1000000 ≤ y :=
  h.trans ((le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans h) hn).trans hxy)

theorem N_large : 1000000 ≤ (d.N : ℝ) := carry d.d_large d.d_N (by decide)

theorem n_large : 1000000 ≤ (d.n : ℝ) := carry d.N_large d.N_n (by decide)

theorem H_large : 1000000 ≤ d.I.H := d.n_large.trans d.n_H

theorem k_large : (d.n : ℝ) ≤ d.k := by
  have hn : 0 < (d.n : ℝ) := lt_of_lt_of_le (by norm_num) d.n_large
  have hl : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
  exact ((one_le_div hn).mp d.width_ge).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)

private theorem nezero {a : ℕ} (h : 1000000 ≤ (a : ℝ)) : NeZero a :=
  ⟨(Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) h)).ne'⟩

instance : NeZero d.k := nezero (d.n_large.trans d.k_large)
instance : NeZero d.n := nezero d.n_large
instance : NeZero d.N := nezero d.N_large

theorem inv_s_large : 1000000 ≤ d.s⁻¹ := carry d.H_large d.H_s (by decide)

theorem s_small : d.s ≤ 1 / 1000000 := by
  rw [one_div]
  exact le_inv_of_le_inv₀ (by norm_num) d.inv_s_large

theorem M_large : 1000000 ≤ d.M :=
  (carry d.inv_s_large d.s_z (by decide)).trans d.z_M

theorem M_eps' : d.M ^ 10000 ≤ d.eps⁻¹ := by
  have hd : 1 ≤ d.d := Nat.one_le_cast.mp ((by norm_num : (1:ℝ) ≤ 1000000).trans d.d_large)
  exact (pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.M_large)
    (show 10000 ≤ 100000 * d.d by omega)).trans d.M_eps

private theorem eps_pow {s m ε : ℝ} (hs : 0 < s) (he : 0 < ε)
    {a b : ℕ} (lo : s⁻¹ ^ a ≤ m) (hi : m ^ b ≤ ε⁻¹)
    (k : ℕ) (hk : k = a * b) : ε ≤ s ^ k := by
  apply (inv_le_inv₀ (pow_pos hs k) he).mp
  rw [← inv_pow, hk, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr hs.le) a) lo b).trans hi

set_option maxRecDepth 16384 in
theorem eps_s : d.eps ≤ d.s ^ 1000000 := by
  have m : 1 ≤ d.M := le_trans (by norm_num) d.M_large
  have hM : d.M ^ 1000 ≤ d.M ^ 10000 := pow_le_pow_right₀ m (by decide)
  exact eps_pow d.s_pos d.eps_pos (d.s_z.trans d.z_M) (hM.trans d.M_eps') 1000000 rfl

def half : ℝ := d.eps / d.s ^ 100

set_option maxRecDepth 16384 in
theorem half_range : 0 < d.half ∧ d.half ≤ 1 := by
  constructor
  · exact div_pos d.eps_pos (pow_pos d.s_pos _)
  apply (div_le_one (pow_pos d.s_pos 100)).mpr
  exact d.eps_s.trans (pow_le_pow_of_le_one d.s_pos.le (d.s_small.trans (by norm_num))
    (by decide : 100 ≤ (1000000 : ℕ)))

end Dial

theorem Dial.valid (d : Dial) : d.toEnv.Valid where
  d_lo := (by norm_num : (1000:ℝ) ≤ 1000000).trans d.d_large
  s_pos := d.s_pos
  s_hi := by
    have up {x : ℝ} (h : 1000000 ≤ x) : x ≤ x^10000 :=
      le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans h) (by decide)
    have hd : (d.d : ℝ)^2 ≤ (d.d : ℝ)^10000 :=
      pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.d_large) (by decide)
    have h := hd.trans (d.d_N.trans ((up d.N_large).trans
      (d.N_n.trans (d.n_H.trans ((up d.H_large).trans d.H_s)))))
    rw [← one_div] at h
    exact (le_div_iff₀ d.s_pos).mp h
  z_lo := by simpa [one_div,inv_pow] using d.s_z
  m_lo := d.z_M
  eps_pos := d.eps_pos
  eps_hi := by
    have h : d.M ^ 10 ≤ d.eps⁻¹ :=
      (pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 1000000).trans d.M_large)
        (by decide : (10 : ℕ) ≤ 10000)).trans d.M_eps'
    rw [← one_div] at h
    exact (le_div_iff₀' d.eps_pos).mp h
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Stage -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems Housing Wind
open scoped Classical

structure Shard where
  label : Type
  [fintype : Fintype label]
  [nonempty : Nonempty label]
instance (r : Shard) : Fintype r.label := r.fintype
instance (r : Shard) : Nonempty r.label := r.nonempty

def Shard.one : Shard := {label := Unit}

structure Stage extends Dial where
  stock : Stock d
  fits : Fits toEnv stock
  D : Type
  [fin : Finite D]
  [nonempty : Nonempty D]
  card : (Nat.card D : ℝ) ≤ s⁻¹
  ratio : ℝ
  ratio_ge : 1 ≤ ratio
  ratio_le : ratio ≤ I.G

instance (t : Stage) : Finite t.D := t.fin
instance (t : Stage) : Nonempty t.D := t.nonempty

namespace Stage

variable (t : Stage)

abbrev Row := Fin (2*t.N)

instance : Nonempty t.stock.slot := t.fits.inhabited

abbrev RowLabel (r : Shard) := r.label × t.Row

def offset (i : t.Row) := if i.val % 2 = 0 then t.half else -t.half

def site (i : t.Row) (c : t.stock.C) : Sector (Axis t.d) :=
  cellSector t.toEnv ((t.stock.cell c).withH (t.offset i))

def ω (c : t.stock.C) := (∑ i : t.Row, (t.site i c).mass) / (2*t.N : ℝ)

def W := (∑ᶠ a : t.stock.slot × t.D, t.ω (t.stock.color a.1)) / t.ratio

theorem width_pos : 0 < t.width := zero_lt_one.trans_le t.width_ge

theorem ratio_pos : 0 < t.ratio := zero_lt_one.trans_le t.ratio_ge

theorem ω_pos (c) : 0 < t.ω c :=
  div_pos (Finset.sum_pos (fun i _ => Sector.mass_pos _) Finset.univ_nonempty) (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) t.N_large))

theorem W_pos : 0 < t.W := by
  unfold W
  let := Fintype.ofFinite (t.stock.slot × t.D)
  rw [finsum_eq_sum_of_fintype]
  exact div_pos (Finset.sum_pos (fun _ _ => ω_pos ..) Finset.univ_nonempty) t.ratio_pos

abbrev g (r : Shard) : Grid where
  C := t.stock.C
  mass c := t.ω c * t.width / t.W
  mass_nonneg c := (div_pos (mul_pos (t.ω_pos c) t.width_pos) t.W_pos).le
  m := 2^t.k
  m_big := one_lt_pow₀ (by norm_num) (NeZero.ne _)
  Rep := t.RowLabel r

abbrev R := ZMod (2^t.k : ℕ)

abbrev S (r : Shard) : Shape (t.g r) :=
  .of _ fun a : t.stock.slot × t.D => t.stock.color a.1

@[simp] theorem vol (r : Shard) : (t.S r).vol = t.ratio * t.width := by
  let := Fintype.ofFinite (t.stock.slot × t.D)
  change (∑ᶠ a : t.stock.slot × t.D, t.ω (t.stock.color a.1)*t.width/t.W) = _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_div, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
    div_eq_iff t.W_pos.ne']
  unfold W
  field_simp [t.ratio_pos.ne']

abbrev adjust {r : Shard} (s : Shard) (a : Shape (t.g r)) : Shape (t.g s) :=
  { slot := a.slot, cell := a.cell, Sig := a.Sig, coord := a.coord,
    mod := a.mod, coord_smul := a.coord_smul }

end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Theater -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Gems
open scoped NumberField

namespace Stage
variable (t : Stage) (r : Shard)

def E := t.n * Nat.card (t.RowLabel r) * t.W

def Z := t.E r * t.n

theorem n_pos : 0 < (t.n : ℝ) := lt_of_lt_of_le (by norm_num) t.n_large

theorem E_pos : 0 < t.E r :=
  mul_pos (mul_pos t.n_pos (Nat.cast_pos.mpr Nat.card_pos)) t.W_pos

theorem Z_pos : 0 < t.Z r := mul_pos (t.E_pos r) t.n_pos

end Stage

structure Theater extends Stage where
  K : Type
  [field : Field K]
  [num : NumberField K]
  [gal : IsGalois ℚ K]
  scene : Scene
  C : Config.Costs scene K
  kit : Kit C
  frame : Chart scene (Housing.Axis d)
  retain : Finset (FinPlace K)
  wt_le : retain.card * wt K ≤ I.l

instance (t : Theater) : Field t.K := t.field
instance (t : Theater) : NumberField t.K := t.num
instance (t : Theater) : IsGalois ℚ t.K := t.gal

namespace Theater
variable (t : Theater)

abbrev clock : Gems.Clock where
  V := t.retain
  wt _ := wt t.K
  hot v := ports t.scene (some v.val)

abbrev P := t.kit.setup

abbrev mode : Option t.clock.V → Option (FinPlace t.K)
  | none => none
  | some v => some v.val

abbrev toTest {Ω : Type} : (v : Option t.clock.V) → Flow.Test (t.clock.ports v) Ω →
    Flow.Test (ports t.scene (t.mode v)) Ω
  | none => id
  | some _ => id

abbrev raw (d : ℝ) := d * t.n

end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Space -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory
open ANG Housing

namespace Theater
variable (t : Theater)

abbrev spaceAt {D Z : ℝ} (h : 0 < D) (k : 0 < Z) : Studio (Axis t.d) where
  K := t.K
  S := t.scene
  C := t.C
  kit := t.kit
  a := t.frame
  D := D
  D_pos := h
  Z := Z
  Z_pos := k

variable (r : Shard)

abbrev space := t.spaceAt t.n_pos (t.Z_pos r)
abbrev Ω := (t.space r).Ω
 
abbrev lab := (t.space r).lex

theorem DZ : (t.space r).D / (t.space r).Z = (t.E r)⁻¹ := by
  change (t.n : ℝ) / (t.E r * t.n) = _
  field_simp [t.n_pos.ne']
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Script -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory Gems ANG
open Arrow (Duo)

abbrev Stage.Pair (t : Stage) (r : Shard) := Duo (t.S r)

namespace Theater
variable (t : Theater)

def base := (t.n : ℝ) * Nat.card t.D / t.ratio

structure Item where
  sku : SKU t.K (t.D ⊕ t.D)
  width (a) : sku.width a ≤ t.n * (t.width - (t.N : ℝ)⁻¹^100)
  band (c) (hc : c ∈ sku.stripes) : c.band.b ≤ 2 * c.band.a
  h : ℝ
  e : ℝ
  supply : sku.Supply t.P (h * (base t * t.n)) (e * base t)
  h_le : h ≤ (t.I.G : ℝ) ^ 4
  e_lo : 0 ≤ e
  e_le : e ≤ (t.I.G : ℝ) ^ 4

abbrev Packet (A : Type) := Flow.Packet t.P.flow A

abbrev Pe {A : Type} (r : Shard) (p : t.Packet A) := t.P.flow.e p.desk / t.E r

abbrev Ph {A : Type} (r : Shard) (p : t.Packet A) := t.P.flow.ht p.desk / t.Z r

structure Sidecar (r : Shard) where
  Aux : Type
  alphabet : Aux → Type
  [finite (a) : Finite (alphabet a)]
  [inh (a) : Nonempty (alphabet a)]
  packet : (a : Aux) → t.Packet (alphabet a)
  rate_le (a) : t.Pe r (packet a) ≤ (t.I.M : ℝ)^4
  cost_le (a) : t.Ph r (packet a) ≤ (t.I.M : ℝ)^4

instance {t : Theater} {r : Shard} (x : t.Sidecar r) (a) : Finite (x.alphabet a) := x.finite a
instance {t : Theater} {r : Shard} (x : t.Sidecar r) (a) : Nonempty (x.alphabet a) := x.inh a

end Theater

structure Demand (t : Stage) (U : Type) (roll : Inv.Roll) where
  src : Shape (t.g .one)
  dst : roll.Ω → Shape (t.g .one)
  noise : SlotList (Option U)
  test : (j : roll.Ω) →
    (src.prod (.pi fun _ : noise.I => t.Pair .one)).Hom (dst j)
  src_le : src.vol ≤ t.I.M
  dst_le (j) : (dst j).vol ≤ t.I.M
  noise_le : noise.size ≤ t.I.M

structure Script extends Theater where
  U : Type
  [finiteItem : Finite U]
  item : U → toTheater.Item
  roll : Inv.Roll
  J : Type
  [finiteDemand : Finite J]
  demand : J → Demand toStage U roll
  side : (r : Shard) → toTheater.Sidecar r

instance (t : Script) : Finite t.U := t.finiteItem
instance (t : Script) : Finite t.J := t.finiteDemand

namespace Script

variable (t : Script)

inductive Mark (t : Script)
  | mask (u : Option t.U)
  | gate (G : t.stock.Table)

abbrev Stub := { a : Shape.Code (t.g .one) // a.shape.vol ≤ t.I.M }

inductive Key (t : Script)
  | mark (m : t.Mark)
  | win (j : t.J)
  | nil (a : t.Stub)

abbrev source (r : Shard) (j : t.J) := t.adjust r (t.demand j).src

abbrev cat (r : Shard) : Catalog (t.g r) where
  Key := t.Key
  shape
    | .mark _ => t.Pair r
    | .win j => t.source r j
    | .nil a => t.adjust r a.val.shape
  Aux := (t.side r).Aux
  auxSym := (t.side r).alphabet

abbrev read (r : Shard) :
    Rename (Arrow.aln (t.S r) t.Mark) (t.cat r).tokens.Sym where
  slot m := .key (.seed (.mark m))
  alphabet _ := .refl _

abbrev request (r : Shard) (j : t.J) (S : ℝ) :
    Inv.Coupon (t.cat r) t.roll where
  src := t.source r j
  fog := .pi fun _ : (t.demand j).noise.I => t.Pair r
  noise := SlotList.wrap (t.cat r) ((t.demand j).noise.map fun u => Key.mark (.mask u))
  dst i := t.adjust r ((t.demand j).dst i)
  test := (t.demand j).test
  S := S
end Script
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tone -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Gems ANG Wind

namespace Stage
variable (t : Stage)

abbrev Lane := t.D ⊕ t.D

abbrev line (r : Shard) (l : t.stock.slot) : t.Lane → (t.Pair r).slot
  | .inl a => .inl (l,a)
  | .inr a => .inr (l,a)

abbrev pitch (r : Shard) {a : Shape (t.g r)}
    (i : t.RowLabel r) (z : a.slot) (v : a.Label) : t.R :=
  a.coord (v i) z

abbrev lineLift (r : Shard) (i : t.RowLabel r) (l : t.stock.slot)
    (v : (t.Pair r).Label) (a : t.Lane) : ℤ :=
  (t.pitch r (a := t.Pair r) i (t.line r l a) v).valMinAbs

end Stage

namespace Theater

variable (t : Theater) (r : Shard)

abbrev Reg (a : Shape (t.g r)) := t.Packet a.Label

def Tone (a : Shape (t.g r)) (p : t.Reg r a) : Prop :=
  ∀ (i : t.RowLabel r) (z : a.slot) φ,
  (∀ s ∈ t.site i.2 (a.cell z), φ (dir s) ≤ 0) →
  solo (Kit.st p.desk.2) t.frame (t.pitch r (a := a) i z ∘ p.signal) φ = 0

def Tuned (T : t.Item) (p : t.Reg r (t.Pair r)) : Prop :=
  t.Tone r _ p ∧
  ∀ i l, T.sku.Fit ((t.N : ℝ)^10) (t.s^5) p.desk.2 (t.lineLift r i l ∘ p.signal)

def Limit (T : t.Item) (b : ℝ) : Prop :=
  ∀ p, t.Tuned r T p → t.Pe r p ≤ b
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cast -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.EllipticRank.Inv

def Script.plain (t : Script) (r : Shard) : (t.cat r).Slot → Prop
  | .key (.mark (.gate _)) => False
  | _ => True

structure Cast (t : Script) (r : Shard) where
  packet (s : (t.cat r).Slot) : t.Packet ((t.cat r).Sym s)
  score : t.J → ℝ

theorem Dial.G_large (d : Dial) : 10^6 ≤ (d.I.G : ℝ) := by
  have h : (10:ℝ)^6 ≤ d.I.l := by exact_mod_cast (d.I.large.trans d.I.J_le)
  have hl : (1:ℝ) ≤ d.I.l := (by norm_num : (1:ℝ) ≤ 10^6).trans h
  have hL := (le_self_pow₀ hl (by decide : (32:ℕ) ≠ 0)).trans d.I.l_le
  exact (h.trans hL).trans ((le_self_pow₀ (hl.trans hL) (by decide : (32:ℕ) ≠ 0)).trans d.I.L_le)

namespace Cast

variable {t : Script} {r : Shard} (x : Cast t r)

abbrev rate (s : (t.cat r).Slot) := t.Pe r (x.packet s)
abbrev cost (s : (t.cat r).Slot) := t.Ph r (x.packet s)

abbrev award (j : t.J) := t.request r j (x.score j)

inductive Accept (x : Cast t r) : Coupon (t.cat r) t.roll → Prop
  | award (j) : Accept x (x.award j)
  | pad (a : Shape (t.g r)) (h : a.vol ≤ t.I.M) : Accept x (.pad _ _ a)

structure Meets : Prop where
  rate_nn (s) : 0 ≤ x.rate s
  cost_nn (s) : 0 ≤ x.cost s
  rate_le (s) : x.rate s ≤ (t.I.M : ℝ)^4
  cost_le (s) : x.cost s ≤ (t.I.M : ℝ)^4
  nil (a) : x.rate (.key (.nil a)) = 0 ∧ x.cost (.key (.nil a)) = 0
  score_le (j) : |x.score j| ≤ (t.I.M : ℝ)^5

abbrev palette (m : x.Meets) : Palette where
  g := t.g r
  C := t.cat r
  K := t.clock
  s := t.I
  rate := x.rate
  cost := x.cost
  roll := t.roll
  accept := x.Accept
  pads := Accept.pad
  wt_nn _ := by
    change 0 ≤ OAI.NumberTheory.RankCircuits.DeskTheory.wt t.K
    unfold OAI.NumberTheory.RankCircuits.DeskTheory.wt
    positivity
  wt_le := by
    change ∑ _ : t.retain, _ ≤ _
    simpa [Theater.clock] using t.wt_le
  vol_le
    | .mark _ => by
      change ((t.S r).prod (t.S r)).vol ≤ _
      rw [Shape.vol_prod, Stage.vol]
      rw [← two_mul]
      have g : (2:ℝ) ≤ t.I.G := (by norm_num : (2:ℝ) ≤ 10^6).trans t.G_large
      have w : 0 ≤ t.width := zero_le_one.trans t.width_ge
      have h : t.ratio * t.width ≤ (t.I.G : ℝ) * t.I.G :=
        mul_le_mul t.ratio_le t.width_le w (Nat.cast_nonneg _)
      refine (mul_le_mul g h (mul_nonneg (zero_le_one.trans t.ratio_ge) w)
        (Nat.cast_nonneg _)).trans ?_
      rw [← pow_two, ← pow_succ']
      exact (pow_le_pow_right₀ (le_trans (by norm_num : (1:ℝ) ≤ 2) g)
        (by decide : (3:ℕ) ≤ 64)).trans t.I.G_le
    | .win j => (t.demand j).src_le
    | .nil a => a.property
  rate_nn := m.rate_nn
  cost_nn := m.cost_nn
  rate_le := m.rate_le
  cost_le := m.cost_le
  zero a h := by
    let b := t.adjust .one a
    let u : t.Stub := ⟨b.code, by rw [Shape.vol_code]; exact h⟩
    exact ⟨.nil u, ⟨b.codeIso.symm⟩,m.nil u⟩
  src_le h := by cases h with
    | award j => exact (t.demand j).src_le
    | pad a h => exact h
  noise_le h := by cases h with
    | award j => exact (t.demand j).noise_le
    | pad => exact Nat.zero_le _
  S_le h := by cases h with
    | award j => exact m.score_le j
    | pad => simp
end Cast
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Plain -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.EllipticRank.Inv OAI.NumberTheory.RankCircuits

abbrev Script.Price (t : Script) (r : Shard) := Db (t.cat r).tokens.Sym t.clock

namespace Cast

variable {t : Script} {r : Shard} (x : Cast t r)

abbrev cues (c : Ctx (t.cat r).Sym) : Flow.Ctx t.P.flow :=
  .ofFamily fun i => (x.packet (c.slot i)).desk

abbrev messages (c : Ctx (t.cat r).Sym) (a : (x.cues c).Ω) : c.Ω :=
  c.symbols.symm fun i => (x.packet (c.slot i)).signal (a i)

def physical : Db (t.cat r).Sym t.clock := fun q =>
  (x.cues q.c).Q (t.mode q.v) (fun i => t.n * q.s i)
    (((t.toTest q.v q.t).retime (t.n * ·)).pull (x.messages q.c)) /
    t.Z r + ∑ i, q.s i * x.rate (q.c.slot i)

structure Direct (p : t.Price r) : Prop where
  plain (q : Query (t.cat r).Sym t.clock)
      (h : q.c.size ≤ t.I.M ^ 5)
      (good : ∀ i, t.plain r (q.c.slot i)) :
    p ((t.cat r).offer.query q) = x.physical q
  winner (j : t.J) :
    x.score j ≤ - x.cost (.key (.win j)) +
      t.I.L * p.rkey (.seed (.win j)) -
      2 * t.I.L * (x.award j).ask (t.cat r).offer p
        (.single (t.cat r).tokens (.seed (.win j))) + t.I.dust

end Cast
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Arrow.Lane -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate.Stage
open Gems Housing
open scoped Classical

def taps {g : Grid} (S : Shape g) {I : Type} [Finite I]
    (read : S.slot → I → S.slot) (m : S.slot → I → ℤ)
    (h : ∀ z i, m z i ≠ 0 → S.cell z = S.cell (read z i)) : S.Hom S where
  toFun x := S.coord.symm fun z => ∑ᶠ i, m z i • S.coord x (read z i)
  map_add' x y := by
    let := Fintype.ofFinite I
    apply S.coord.injective; funext z
    simp only [map_add, AddEquiv.apply_symm_apply, Pi.add_apply, smul_add,
      finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' a x := by
    let := Fintype.ofFinite I
    apply S.coord.injective; funext z
    simp only [AddEquiv.apply_symm_apply, S.coord_smul, RingHom.id_apply, finsum_eq_sum_of_fintype,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : m z i = 0
    · simp [hh]
    · rw [h z i hh, smul_comm]

variable (t : Stage) (r : Shard)

def trim (s : t.stock.Scalar) : t.stock.Scalar :=
  fun z x => if t.stock.color z = t.stock.color x then s z x else 0

def slotMul (s : t.stock.Scalar) : (t.S r).Hom (t.S r) :=
  taps _ (fun z i => (i,z.2)) (fun z => t.trim s z.1) fun z i h => by
    exact (show t.stock.color z.1 = t.stock.color i by by_contra h'; simp [trim,h'] at h)

def laneMul (a : t.D → t.D → ℤ) : (t.S r).Hom (t.S r) :=
  taps _ (fun z j => (z.1,j)) (fun z => a z.2) fun _ _ _ => rfl

theorem slotMul_trim (s : t.stock.Scalar) (x : (t.S r).Sig) (z j) :
    (t.S r).coord (t.slotMul r s x) (z,j) =
      ∑ᶠ i, t.trim s z i • (t.S r).coord x (i,j) := by
  simp [slotMul,taps]

theorem trim_eq {s : t.stock.Scalar} (h : Scalar t.stock s) : t.trim s = s := by
  funext z i
  by_cases e : s z i = 0
  · simp [trim,e]
  simp [trim,h.color e]

theorem slotMul_coord {s : t.stock.Scalar} (h : Scalar t.stock s) (x : (t.S r).Sig) (z j) :
    (t.S r).coord (t.slotMul r s x) (z,j) =
      ∑ᶠ i, s z i • (t.S r).coord x (i,j) := by
  rw [slotMul_trim,trim_eq t h]

theorem laneMul_coord (a) (x : (t.S r).Sig) (z j) :
    (t.S r).coord (t.laneMul r a x) (z,j) =
      ∑ᶠ k, a j k • (t.S r).coord x (z,k) := by
  simp [laneMul,taps]

theorem slot_lane_comm (s a) :
    (t.slotMul r s).comp (t.laneMul r a) = (t.laneMul r a).comp (t.slotMul r s) := by
  let := Fintype.ofFinite t.stock.slot
  let := Fintype.ofFinite t.D
  apply LinearMap.ext
  intro x; apply (t.S r).coord.injective
  funext b; obtain ⟨z,j⟩ := b
  simp -proj only [LinearMap.comp_apply, slotMul_trim, laneMul_coord, finsum_eq_sum_of_fintype,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem slotMul_identity :
    t.slotMul r t.stock.identity = LinearMap.id := by
  let := Fintype.ofFinite t.stock.slot
  have h z i : t.trim t.stock.identity z i = if z=i then 1 else 0 := by
    by_cases e : z=i <;> simp [trim,Stock.identity,e]
  apply LinearMap.ext
  intro x; apply (t.S r).coord.injective
  funext b; obtain ⟨z,j⟩ := b
  rw [slotMul_trim,finsum_eq_sum_of_fintype]
  simp [h,ite_smul]

theorem slotMul_add (s q) :
    t.slotMul r (s+q) = t.slotMul r s + t.slotMul r q := by
  let := Fintype.ofFinite t.stock.slot
  have h z i : t.trim (s+q) z i = t.trim s z i + t.trim q z i := by
    unfold trim; split <;> simp
  apply LinearMap.ext
  intro x; apply (t.S r).coord.injective
  funext b; obtain ⟨z,j⟩ := b
  simp -proj only [LinearMap.add_apply, map_add, Pi.add_apply, slotMul_trim, h, add_smul,
    finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

theorem slotMul_mul {s q} (hs : Scalar t.stock s) (hq : Scalar t.stock q)
    (hm : Scalar t.stock (t.stock.mul s q)) :
    t.slotMul r (t.stock.mul s q) = (t.slotMul r s).comp (t.slotMul r q) := by
  let := Fintype.ofFinite t.stock.slot
  apply LinearMap.ext
  intro x; apply (t.S r).coord.injective
  funext b; obtain ⟨z,j⟩ := b
  rw [slotMul_coord _ _ hm, LinearMap.comp_apply, slotMul_coord _ _ hs]
  simp only [slotMul_coord _ _ hq, Stock.mul, finsum_eq_sum_of_fintype, Finset.smul_sum,
    Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

end OAI.NumberTheory.EllipticRank.Gate.Stage
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Voice -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.EllipticRank.Inv Arrow Housing

namespace Script

variable (t : Script) (r : Shard)

def lyr (p : t.Price r) : Db (aln (t.S r) t.Mark) t.clock :=
  p ∘ (t.read r).query

open Mark

def PlainSum (p : t.Price r) (u : t.U) (s : t.stock.Scalar) : ℝ :=
  let c := Ctx.single (aln (t.S r) t.Mark) (mask (some u))
  let f := t.slotMul r s
  (t.lyr r p).ent (c.prod c)
    (fun z i => z.2 i + (f (z.1 i).1, f (z.1 i).2))

structure Voice (p : t.Price r) : Prop where
  graph (a) (ha : Gate t.stock a) : IsGraph (t.lyr r p) t.s (gate a)

  playAdd (a b) (ha : Gate t.stock a) (hb : Gate t.stock b)
      (h : Gate t.stock (a+b)) :
    Adds (t.lyr r p) t.s (gate a) (gate b) (gate (a+b))

  lane (a L) (ha : Gate t.stock a) :
    Slides (t.lyr r p) t.s (t.laneMul r L) (t.laneMul r L) (gate a) (gate a)

  post (s a) (hs : Scalar t.stock s) (ha : Gate t.stock a)
      (h : Gate t.stock (t.stock.post s a)) :
    Slides (t.lyr r p) t.s (t.slotMul r s) LinearMap.id
      (gate a) (gate (t.stock.post s a))

  pre (s a) (hs : Scalar t.stock s) (ha : Gate t.stock a)
      (h : Gate t.stock (t.stock.pre a s)) :
    Slides (t.lyr r p) t.s LinearMap.id (t.slotMul r s)
      (gate (t.stock.pre a s)) (gate a)

  missing (a) (ha : Gate t.stock a) (h : Missing t.toEnv t.stock a) :
    Slides (t.lyr r p) t.s LinearMap.id 0 (gate a) (gate a)

  square (a b c d) (ha : Gate t.stock a) (hb : Gate t.stock b)
      (hc : Gate t.stock c) (hd : Gate t.stock d)
      (h : Square t.toEnv t.stock c a d b) :
    Squares (t.lyr r p) t.s (gate a) (gate b) (gate c) (gate d)

  keeps (a) (ha : Gate t.stock a) (u : t.U) (b)
      (good : t.Limit r (t.item u) b) :
    Keeps (t.lyr r p) (b - (t.lyr r p).rate (mask (some u)) + t.s)
      (mask (some u)) (mask (some u)) (gate a) (gate a)

  keepsSlot (s) (hs : Scalar t.stock s) (u : t.U) (b)
      (good : t.Limit r (t.item u) b) : t.PlainSum r p u s ≤ b + t.s

  active (a) (tol) (nn : 0 ≤ tol) (h : Ready t.toEnv t.stock tol a) :
    Active (t.lyr r p) (tol * (t.S r).vol + t.s) (gate a)
end Script
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Contract -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.EllipticRank.Inv

namespace Cast

variable {t : Script} {r : Shard} (x : Cast t r)

def extra (m : x.Meets) : (x.palette m).Extra :=
  fun _ => {p | x.Direct p ∧ t.Voice r p}

abbrev keySlot (k : t.Key) : (t.cat r).Slot := .key k

structure Quality : Prop where
  tone (k : t.Key) : t.Tone r _ (x.packet (.key k))
  side (a) : x.packet (.aux a) = (t.side r).packet a
  fresh_rate : x.rate (.key (.mark (.mask none))) = (t.Pair r).vol
  fresh_cost : x.cost (.key (.mark (.mask none))) = 0
  gate_rate (a) : x.rate (.key (.mark (.gate a))) = (t.S r).vol
  gate_cost (a) : x.cost (.key (.mark (.gate a))) = 0
  mask (u : t.U) :
    t.Tuned r (t.item u) (x.packet (.key (.mark (.mask (some u)))))
  mask_rate (u : t.U) :
    (t.item u).e ≤ x.rate (.key (.mark (.mask (some u)))) + (t.N : ℝ)⁻¹
  mask_cost (u : t.U) :
    x.cost (.key (.mark (.mask (some u)))) ≤ (t.item u).h + (t.N : ℝ)⁻¹

end Cast

structure Show (t : Script) where
  r : Shard
  x : Cast t r
  quality : x.Quality
  meets : x.Meets
  contract : (x.palette meets).Contract (x.extra meets)

def Booking (t : Script) : Prop := Nonempty (Show t)
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.House -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof

variable [Spectrum.WAPI]

structure Theater.House (t : Theater) where
  estate : Estate t.kit
  spirit {D Z : ℝ} (h : 0 < D) (k : 0 < Z) :
    Apex.Spirit (t.spaceAt h k)

theorem Theater.House.atSpace {t : Theater} (h : t.House) (r : Shard) :
    Apex.Spirit (t.space r) :=
  h.spirit _ _

def Audience : Prop := ∀ (t : Script), t.toTheater.House → Booking t
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Ambient.Host -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Spectrum

structure ConcertHost [WAPI] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (d : ℕ) where
  scene : Scene
  costs : Config.Costs scene K
  desk : DeskTheory.Proof.Kit costs
  chart : Wind.Chart scene (Housing.Axis d)
  tripods : Sharp.Tripods scene
  estate : DeskTheory.Proof.Estate desk
  spirit {D Z : ℝ} (h : 0 < D) (k : 0 < Z) :
    Apex.Spirit (ι := Housing.Axis d) {
      K := K
      S := scene
      C := costs
      kit := desk
      a := chart
      D := D
      D_pos := h
      Z := Z
      Z_pos := k }

def Hospitality [WAPI] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], (∃ i : K, i^2 = -1) →
    ∀ d, Nonempty (ConcertHost K d)

end OAI.NumberTheory.EllipticRank.Casting
end
end
