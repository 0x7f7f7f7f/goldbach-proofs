import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P01_Foundation
import Conjectures.Bsd.ClosureExportRadcomC06Ext4
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_47_RoomFixed_03_Directed

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   BSD/RADCOM/C09/{Volume/Edges,Matrix/Expand,Matrix/MatrixLaw,Volume/MiddleLaw,
   Center/Coeff,Center/BaseLaw,Center/CenterLaw,Volume/Error},
   C10/{Actual/AtomLaw,Actual/PulseTr,Actual/Exit,Actual/RoomGood,Qry/Star,Qry/Calib}.
   Based on the community C09Room declarations. Use actual open packets,
   directed edges, clipped determinant, right translations and actual exits.
   The finite and limit kits have the same atom and pressure tests. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677

open PatchC09C13Faithful (nwUl finTen meets)
open LowerWaveFV1 (Packet)
open C09.Raw (Edges atOne budget)
open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet EvalTheory)
open Conjectures.Bsd.SeedC07 (QGroup Z Rotation PhaseRF)
open Conjectures.Bsd.SeedC08 (CoreAction)
open Conjectures.Bsd.SeedC10C13 (QCol)
open Conjectures.Bsd.RadcomC08Spine (Rotor HasTapes rotor)
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Conjectures.Bsd.RadcomMegaC07C08 (FreeUl cohN cohNuEta curveTr)
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet model instUPTensor)

namespace C09

abbrev NW := ℕ × ℕ

structure Pulse where
  q : ℍ
  offset : ℝ
  zero_offset : q = 0 → offset = 0

def Pulse.zero : Pulse := ⟨0, 0, fun _ => rfl⟩


/-- PulseTr is the right action of the phase with square-root frequency. -/
def Pulse.rt {G : QGroup} (p : Pulse) (z : Z G) : Pulse :=
  let q := p.q * (Real.exp (z.t / 2) • (z.g : ℍ))
  letI := Classical.propDecidable
  ⟨q, if q = 0 then 0 else p.offset + z.t, fun h => ite_eq_left h⟩

structure Signal where
  val : NW → Pulse
  norm_bdd : ∃ C : ℝ, ∀ x, ‖(val x).q‖ ≤ C
  offset_bdd : ∃ C : ℝ, ∀ x, C ≤ (val x).offset

def Signal.zero : Signal := ⟨fun _ => Pulse.zero, ⟨0, fun _ => by simp [Pulse.zero]⟩, ⟨0, fun _ => le_rfl⟩⟩

def Signal.mapFin {I I' : Type} (v : I → Signal) (f : I ↪ I') : I' → Signal :=
  letI := Classical.propDecidable
  Function.extend f v (fun _ => Signal.zero)

abbrev Shade := ℕ ⊕ ℕ

inductive Hue
  | anc (tag : ℕ)
  | spr (tag : Shade)
  | ind (tag : ℕ)
  | extra (tag : ℕ)

inductive Plug
  | anc
  | spr (width : NW → ℝ) (r : ℝ)
  | ind (width : NW → ℝ) (l r : ℝ)

structure Ind (I : Type) where
  ask : I → Signal
  b : ℝ
  h : ℝ
  nonneg : 0 ≤ b
  fits : b ≤ h

def Ind.map {I I' : Type} (v : Ind I) (f : I ↪ I') : Ind I' where
  ask := Signal.mapFin v.ask f
  b := v.b
  h := v.h
  nonneg := v.nonneg
  fits := v.fits

structure Pins (I : Type) where
  J : Type
  fin : Fintype J
  mat : SeedC03.QMat I J

local instance pinsFintype {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance pinsFinite {I : Type} (P : Pins I) : Finite P.J := P.fin.finite

def fiberSize {L J : Type} [Finite L] (f : L → J) (j : J) : ℕ :=
  Nat.card {l : L // f l = j}

private def ofEntries {I : Type} [Finite I] (d : I → I → ℍ)
    (h : ∀ i j, star (d j i) = d i j) : SeedC03.HMat I where
  mat := SeedC03.QMat.ofMatrix (Matrix.of d)
  adj_mat := by
    apply SeedC03.QMat.ext
    intro i j
    rw [SeedC03.QMat.adj_apply, SeedC03.QMat.ofMatrix_apply, Matrix.of_apply,
      SeedC03.QMat.ofMatrix_apply, Matrix.of_apply]
    exact h i j

def expandMat {J K L : Type} [Finite J] [Finite K] [Finite L]
    (a : ℕ) (f : L → J) (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat (L ⊕ K) :=
  ofEntries (fun u v =>
      match u, v with
      | .inl l1, .inl l2 =>
        (a : ℝ)⁻¹ • (1 : SeedC03.HMat L) l1 l2 +
          ((Real.sqrt (fiberSize f (f l1) : ℝ))⁻¹ *
           (Real.sqrt (fiberSize f (f l2) : ℝ))⁻¹) •
          (D (.inl (f l1)) (.inl (f l2)) - (1 : SeedC03.HMat J) (f l1) (f l2))
      | .inl l, .inr k => (Real.sqrt (fiberSize f (f l) : ℝ))⁻¹ • D (.inl (f l)) (.inr k)
      | .inr k, .inl l => (Real.sqrt (fiberSize f (f l) : ℝ))⁻¹ • D (.inr k) (.inl (f l))
      | .inr k1, .inr k2 => D (.inr k1) (.inr k2)) (by
      intro u v
      cases u <;> cases v <;>
        simp only [star_add, star_sub, star_smul, star_trivial, SeedC03.HMat.star_apply]
      all_goals first | rfl | rw [mul_comm])

def hmatSelect {I J : Type} [Finite I] [Finite J] (f : I → J) (D : SeedC03.HMat J) :
    SeedC03.HMat I :=
  D.select f

def hmatBlock {I K : Type} [Finite I] [Finite K]
    (A : SeedC03.HMat I) (B : SeedC03.QMat I K) (D : SeedC03.HMat K) : SeedC03.HMat (I ⊕ K) :=
  ofEntries (fun i j => match i, j with
    | .inl u, .inl v => A u v
    | .inl u, .inr v => B u v
    | .inr u, .inl v => star (B v u)
    | .inr u, .inr v => D u v) (by
      intro i j
      cases i <;> cases j <;> simp only [SeedC03.HMat.star_apply, star_star])

def hmatSchur {I K : Type} [Finite I] [Finite K]
    (A : SeedC03.HMat I) (B : SeedC03.QMat I K) (D : SeedC03.HMat K) : SeedC03.HMat K :=
  D - (RadcomC14C15A.hmatInv A).pull B

def hmatAug {K : Type} [Finite K] (C : SeedC03.HMat K) (b : SeedC03.QCol K) (c : ℝ) :
    SeedC03.HMat (K ⊕ Unit) :=
  hmatBlock C b (SeedC03.HMat.diag (fun _ => c))

def hmatUl {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat J :=
  hmatSelect Sum.inl D

def hmatLr {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) : SeedC03.HMat K :=
  hmatSelect Sum.inr D


/-- The positive determinant vanishes on the entire complement of the positive cone. -/
abbrev hmatDetP {I : Type} [Finite I] (A : SeedC03.HMat I) : ℝ := A.detP

def hmatUr {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K)) : SeedC03.QMat J K :=
  SeedC03.QMat.ofMatrix (Matrix.of fun j k => D (.inl j) (.inr k))

abbrev Sky := Raw.Sky

/-- Coordinatewise convergence is the finite-dimensional matrix topology. -/
def EntryLimit {ι α : Type} (l : Filter α) (f : α → SeedC03.HMat ι)
    (D : SeedC03.HMat ι) : Prop :=
  ∀ i j, Tendsto (fun n => f n i j) l (𝓝 (D i j))

def widths {ι : Type} (a : ℕ) (D : SeedC03.HMat ι) (i : ι) := (a : ℝ) * D.diagonal i

def wdiag {ι : Type} [Finite ι] (a : ℕ) (k : ι → ℝ) : SeedC03.HMat ι :=
  SeedC03.HMat.diag (fun i => k i / a)

/-- Both orientations enter the forward error in the tie case. -/
structure Centering {ι : Type} (a : ℕ) {α : Type} (l : Filter α) [Finite ι]
    (r : ι → ℕ) (A : α → Edges ι Packet) (k : α → ι → ℝ) (D : SeedC03.HMat ι) : Prop where
  err : Tendsto (fun n => (A n).err r) l (𝓝 0)
  coeff : ∀ i j, Tendsto (fun n => wdiag a (k n) i j + (A n j i).q) l (𝓝 (D i j))

namespace Raw.Sky
variable {G : QGroup} {a : ℕ} (S : Sky G a)

def IsCenter {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι) (x : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃r A k⦄, Centering a l r A k D →
    Tendsto (fun n => S.v (B + A n) (k n)) l (𝓝 x)

/-- The centered value is fixed by the limit characterization. -/
def center {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι) : ℝ :=
  Classical.epsilon (S.IsCenter B D)

/-- Spread and individual slots use the same centered volume. -/
def spreadVol {J K : Type} [Finite J] [Finite K]
    (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) : ℝ :=
  (hmatUl D).detP ^ a * S.center B (hmatSchur (hmatUl D) (hmatUr D) (hmatLr D))

def loss {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι)
    (x : SeedC03.QCol ι) (t : ℝ) : ℝ :=
  t * S.center B D - S.center (B.aug 0) (hmatAug D x (t/a))

def rate {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι)
    (x : SeedC03.QCol ι) : ℝ :=
  ⨆ t : Set.Ici (0:ℝ), S.loss B D x t

/-- Base, middle, loss and first variation laws for this very same raw volume. -/
structure CenterLaw : Prop where
  raw_laws : S.Laws
  isCenter {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    S.IsCenter B D (S.center B D)
  continuous_center {ι : Type} [Finite ι] (B : Edges ι Packet) :
    ∀ D : SeedC03.HMat ι, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ D' : SeedC03.HMat ι,
      (∀ i j, ‖D' i j - D i j‖ < δ) → |S.center B D' - S.center B D| < ε
  center_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    0 ≤ S.center B D
  center_bound {ι : Type} [Fintype ι] (B : Edges ι Packet) (D) :
    S.center B D ≤ ∏ i, max (widths a D i) 0
  center_le_budget {ι : Type} [Finite ι] (B : Edges ι Packet) (D) :
    S.center B D ≤ budget (widths a D)
  center_eq_zero {ι : Type} [Finite ι] (B : Edges ι Packet) {D} {i}
      (hi : widths a D i ≤ 0) :
    S.center B D = 0
  center_wdiag {ι : Type} [Finite ι] (B : Edges ι Packet) (k) :
    S.center B (wdiag a k) = S.v B k
  center_wdiag_zero {ι : Type} [Fintype ι] (k : ι → ℝ) :
    S.center 0 (wdiag a k) = ∏ i, max (k i) 0
  center_reindex {ι κ : Type} [Finite ι] [Finite κ] (B : Edges ι Packet)
      (D : SeedC03.HMat ι) (f : κ ≃ ι) :
    S.center (B.submatrix f) (D.select f) = S.center B D
  center_block {ι κ : Type} [Finite ι] [Finite κ]
      (B : Edges ι Packet) (B' : Edges κ Packet) (D D') :
    S.center (B.block B' 0) (hmatBlock D 0 D') = S.center B D * S.center B' D'
  center_secant {ι : Type} [Finite ι] (B : Edges ι Packet)
      (D : SeedC03.HMat ι) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + wdiag a (atOne i s)) - S.center B D ∈
      Set.Icc 0 (s * S.center (B.erase i) (D.select Subtype.val))
  center_convex {ι : Type} [Finite ι] (B : Edges ι Packet) (D : SeedC03.HMat ι) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.center B (D + wdiag a (atOne i s)))
  center_scale {ι : Type} [Fintype ι] (B : Edges ι Packet) (D : SeedC03.HMat ι)
      (s : ι → ℝ) (hs : 0 ≤ s) (hsupp : ∀ i, s i ≠ 1 → ∀ j, B i j = 0) :
    S.center B (D.push (SeedC03.HMat.diag s).mat) = (∏ i, s i ^ 2) * S.center B D

  center_proj {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : SeedC03.HMat ι) (x : SeedC03.QCol ι) (i : ι)
      {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    S.center (B.aug 0) (hmatAug D' x (T/a)) - S.center (B.aug 0) (hmatAug D x (T/a)) ≤
      (T-t) * (S.center B D' - S.center B D) +
        s * S.center ((B.erase i).aug 0)
          (hmatAug (D.select f) (SeedC03.QMat.select f * x) (t/a))
  loss_aug {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : SeedC03.HMat ι) (x y : SeedC03.QCol ι)
      {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    S.loss (B.aug 0) (hmatAug D x (t/a)) ((SeedC03.QMat.select (Sum.inl : ι → ι ⊕ Unit)).adj * y) u ≤ t * S.loss B D y u
  center_three {ι : Type} [Finite ι]
      (D : SeedC03.HMat ι) (hD : ∀ i, 0 < widths a D i)
      (x : SeedC03.QCol ι) (i j : ι) (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    widths a D j * (S.center 0 (hmatAug D' x (t/a)) - S.center 0 (hmatAug D x (t/a))) ≤
      (S.center 0 D' - S.center 0 D) *
        S.center 0 (hmatAug (D.select f) (SeedC03.QMat.select f * x) (t/a))
  center_internal {ι κ : Type} [Finite ι] [Finite κ]
      (D : SeedC03.HMat (ι ⊕ κ)) (hD : ∀ i, 0 < widths a D i)
      (A : Edges ι Packet) (d : ι → ℝ) (hd : A.fee ≤ d)
      (x : SeedC03.QCol (ι ⊕ κ)) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t)
      (hzero : S.center 0 (hmatAug (hmatLr D) (SeedC03.QMat.select (Sum.inr : κ → ι ⊕ κ) * x) (b/a)) = 0) :
    let D' := D - wdiag a (Sum.elim d 0)
    let B : Edges (ι ⊕ κ) Packet := A.block 0 0
    S.center 0 (hmatAug D x (t/a)) - S.center (B.aug 0) (hmatAug D' x (t/a)) ≤
      (t-b) * (S.center 0 D - S.center B D')

  /-- Iterated centering. -/
  tendsto_center_add {ι α : Type} [Finite ι] (B : Edges ι Packet)
      {l : Filter α} {r A} {D : SeedC03.HMat ι} {f : α → SeedC03.HMat ι} {D'}
      (h : Centering a l r A 0 D) (hf : EntryLimit l f D') :
    Tendsto (fun n => S.center (B + A n) (f n)) l (𝓝 (S.center B (D' + D)))
  loss_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι)
      {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S.loss B D x t
  loss_mono_width {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι)
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S.loss B D x s ≤ S.loss B D x t
  rate_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι) :
    0 ≤ S.rate B D x
  loss_le_rate {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι)
      {t : ℝ} (ht : 0 ≤ t) :
    S.loss B D x t ≤ S.rate B D x
  tendsto_loss {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι) :
    Tendsto (S.loss B D x) atTop (𝓝 (S.rate B D x))
  rate_le_loss_add (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ {ι : Type} [Fintype ι]
      (B : Edges ι Packet) (D) (x : SeedC03.QCol ι), (∑ i, ‖x i ()‖) ≤ b →
      S.rate B D x ≤
        S.loss B (D + η • SeedC03.HMat.diag (fun i => ‖x i ()‖)) x t +
        η * budget (widths a D)

  center_mono {ι : Type} [Finite ι] (B : Edges ι Packet)
      {D D' : SeedC03.HMat ι} (h : D ≤ D') :
    S.center B D ≤ S.center B D'
  loss_mono {ι : Type} [Finite ι] (B : Edges ι Packet)
      {D D' : SeedC03.HMat ι} (h : D ≤ D') (x : SeedC03.QCol ι) {t : ℝ} (ht : 0 ≤ t) :
    S.loss B D x t ≤ S.loss B D' x t
  rate_mono {ι : Type} [Finite ι] (B : Edges ι Packet)
      {D D' : SeedC03.HMat ι} (h : D ≤ D') (x : SeedC03.QCol ι) :
    S.rate B D x ≤ S.rate B D' x
  secant_cov {ι : Type} [Finite ι] (B : Edges ι Packet)
      (D : SeedC03.HMat ι) (x : SeedC03.QCol ι) {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + s • x.cov) - S.center B D ∈
      Set.Icc (s * S.rate B D x) (s * S.rate B (D + s • x.cov) x)
  deriv_center {ι : Type} [Finite ι] (B : Edges ι Packet)
      (D : SeedC03.HMat ι) (x : SeedC03.QCol ι) (t : ℝ) :
    HasDerivWithinAt (fun s => S.center B (D + s • x.cov))
      (S.rate B (D + t • x.cov) x) (Set.Iic t) t
  rate_le {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : SeedC03.QCol ι) :
    S.rate B D x ≤ Real.exp 1 * a * (∑ᶠ i, ‖x i ()‖ ^ 2) * budget (widths a D)
  center_sub_le {ι : Type} [Finite ι] (B : Edges ι Packet)
      {D D' : SeedC03.HMat ι} (h : D ≤ D') :
    S.center B D' - S.center B D ≤
      Real.exp 1 * a * (D'-D).tr * budget (widths a D')
  eventually_probeLoss_le {ι α : Type} [Finite ι] (B : Edges ι Packet)
      {l : Filter α} {r A k} {D : SeedC03.HMat ι} (x : SeedC03.QCol ι) {p : α → ι → Packet}
      (h : Centering a l r A k D)
      (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
      (hδ : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
      {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ t, 0 ≤ t → S.probeLoss (B + A n) (k n) (p n) t ≤
      (S.center B (D + s • x.cov) - S.center B D) / s + ε

end Raw.Sky

namespace Raw.Sky

structure MatrixLaw {G : QGroup} {a : ℕ} (S : Sky G a) : Prop extends S.CenterLaw where
  center_repeat {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K))
      (f : L → J) (hf : ∀ j, fiberSize f j = a) :
    S.center (Edges.block (0 : Edges L Packet) B 0)
      (hmatSelect (I := L ⊕ K) (J := J ⊕ K) (Sum.map f id) D) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D
  center_expand {J K : Type} [Finite J] [Finite K]
      (D : SeedC03.HMat (J ⊕ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ D' : SeedC03.HMat (J ⊕ K),
      (∀ i j, ‖D' i j - D i j‖ < (m + 1 : ℝ)⁻¹) →
      ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      (∀ j, (∀ i, D (.inl j) i = (1 : SeedC03.HMat (J ⊕ K)) (.inl j) i) ∨ m ≤ fiberSize f j) →
      |S.center (Edges.block (0 : Edges L Packet) B 0) (expandMat a f D') -
        S.spreadVol B D| < ε
  continuous_spreadVol {J K : Type} [Finite J] [Finite K]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D' : SeedC03.HMat (J ⊕ K),
      (∀ i j, ‖D' i j - D i j‖ < δ) → |S.spreadVol B D' - S.spreadVol B D| < ε
  spreadVol_mono {J K : Type} [Finite J] [Finite K]
      (B : Edges K Packet) : Monotone (S.spreadVol (J := J) B)
  spreadVol_reindex {J K J' K' : Type} [Finite J] [Finite K] [Finite J'] [Finite K']
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) (f : J' ≃ J) (g : K' ≃ K) :
    S.spreadVol (B.submatrix g) (hmatSelect (Sum.map f g) D) = S.spreadVol B D
  spreadVol_elim {I J K : Type} [Finite I] [Finite J] [Finite K]
      (B : Edges K Packet) (A : SeedC03.HMat I) (X : SeedC03.QMat I (J ⊕ K))
      (D : SeedC03.HMat (J ⊕ K)) :
    S.spreadVol B (hmatSelect (Equiv.sumAssoc I J K) (hmatBlock A X D)) =
      hmatDetP A ^ a * S.spreadVol B (hmatSchur A X D)
  spreadVol_no_spread {J K : Type} [IsEmpty J] [Finite K]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) :
    S.spreadVol B D = S.center B (hmatLr D)
  spreadVol_all_spread {J K : Type} [Finite J] [IsEmpty K]
      (B : Edges K Packet) (D : SeedC03.HMat (J ⊕ K)) :
    S.spreadVol B D = hmatDetP (hmatUl D) ^ a

end Raw.Sky

def signalQ (σ : Signal) : ℍ :=
  limUnder nwUl (fun x => (σ.val x).q)

end C09

/-! ## 2. C10 Fees, Atom, Kit, AtomLaw, Calib, Room, Room.Good (`C10/*`) -/

namespace C10

open C09

structure Fees where
  sprFee : ℍ → NW → ℝ
  indFee : Signal → NW → ℝ
  sprFee_zero : sprFee 0 = 0
  indFee_zero : indFee Signal.zero = 0
  sprFee_nonneg (q) : 0 ≤ sprFee q
  indFee_nonneg (q) : 0 ≤ indFee q

def Fees.sprWidth (s : Fees) {I : Type} [Fintype I] (P : Pins I) (j : P.J) : NW → ℝ :=
  1 + ∑ i, s.sprFee (P.mat i j)

def Fees.indWidth (s : Fees) {I : Type} [Fintype I] (v : Ind I) : NW → ℝ :=
  (fun _ => v.b) + ∑ i, s.indFee (v.ask i)

def Fees.sprPlug (s : Fees) {I : Type} [Fintype I] (P : Pins I) (j : P.J) (r : ℝ) : Plug :=
  .spr (s.sprWidth P j) r

def Fees.indPlug (s : Fees) {I : Type} [Fintype I] (v : Ind I) (l r : ℝ) : Plug :=
  .ind (s.indWidth v) l r

inductive PlugTo : Plug → Plug → Prop
  | refl (p : Plug) : PlugTo p p
  | spr {w : NW → ℝ} {r r' : ℝ} (hl : 0 < r') (hle : r' ≤ r) (hu : r ≤ 1) :
      PlugTo (.spr w r) (.spr w r')
  | ind {w : NW → ℝ} {l r l' r' : ℝ} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
      PlugTo (.ind w l r) (.ind w l' r')

def PlugPassive (b : ℝ) : Plug := .ind (fun _ => b) 0 b

def IndPassive {I : Type} (v : Ind I) : Prop := (∀ i, v.ask i = Signal.zero) ∧ v.h = v.b

structure Atom (I : Type) where
  spr : Pins I
  tint : spr.J ↪ Shade
  K : Type
  fin : Fintype K
  ind : K → Ind I
  ink : K ↪ ℕ
  bg : Edges K Packet

local instance atomFintype {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance atomFinite {I : Type} (A : Atom I) : Finite A.K := A.fin.finite

def Atom.plusBg {I : Type} (A : Atom I) (E : Edges A.K Packet) : Atom I :=
  { A with bg := A.bg + E }

def hmatDiag {K : Type} [Finite K] (d : K → ℝ) : SeedC03.HMat K :=
  SeedC03.HMat.diag d

def qmatVcat {I J K : Type} [Finite I] [Finite J] [Finite K]
    (A : SeedC03.QMat I K) (B : SeedC03.QMat J K) : SeedC03.QMat (I ⊕ J) K :=
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite K
  SeedC03.QMat.of (fun u k => match u with | .inl i => A i k | .inr j => B j k)
    ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

def Atom.eff {I : Type} [Fintype I] (A : Atom I) (k : A.K) : ℝ :=
  (A.ind k).b - Edges.fee A.bg k

def Atom.indD {I : Type} [Fintype I] (A : Atom I) (a : ℕ) : SeedC03.HMat A.K :=
  hmatDiag fun k => A.eff k / (a : ℝ)

def Atom.asks {I : Type} [Fintype I] (A : Atom I) : SeedC03.QMat I A.K :=
  SeedC03.QMat.of (fun i k => signalQ ((A.ind k).ask i))
    ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

def Atom.rawWith {I : Type} [Fintype I] (A : Atom I) (a : ℕ)
    (Q : SeedC03.QMat I A.K) : SeedC03.HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  letI := A.spr.fin
  letI : Finite A.spr.J := A.spr.fin.finite
  let z0 : SeedC03.QMat A.spr.J A.K :=
    SeedC03.QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩
  hmatBlock (hmatBlock (1 : SeedC03.HMat I) A.spr.mat (1 : SeedC03.HMat A.spr.J))
    (qmatVcat Q z0) (A.indD a)

def Atom.raw {I : Type} [Fintype I] (A : Atom I) (a : ℕ) :
    SeedC03.HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  A.rawWith a A.asks

structure AtomEmb {I I' : Type} [Finite I] (f : I ↪ I') (A : Atom I) (B : Atom I') where
  spr : A.spr.J ↪ B.spr.J
  ind : A.K ↪ B.K
  cols :
    letI := A.spr.fin
    letI := B.spr.fin
    letI : Finite A.spr.J := A.spr.fin.finite
    letI : Finite B.spr.J := B.spr.fin.finite
    B.spr.mat * (SeedC03.QMat.select spr).adj =
      (SeedC03.QMat.select f).adj * A.spr.mat
  verts : ∀ k, B.ind (ind k) = (A.ind k).map f
  edges : ∀ k l, B.bg.toFun (ind k) (ind l) = A.bg.toFun k l

structure AtomEmb.Preserving {I I' : Type} [Finite I] {f : I ↪ I'} {A : Atom I} {B : Atom I'}
    (e : AtomEmb f A B) : Prop where
  tint : ∀ j, B.tint (e.spr j) = A.tint j
  ink : ∀ k, B.ink (e.ind k) = A.ink k

structure AtomEmb.Full {I I' : Type} [Finite I] {f : I ↪ I'} {A : Atom I} {B : Atom I'}
    (e : AtomEmb f A B) : Prop where
  spr : Function.Surjective e.spr
  ind : Function.Surjective e.ind

structure AtomSplit {I₁ I₂ I : Type} [Finite I₁] [Finite I₂]
    {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
    (e₁ : AtomEmb f₁ A₁ A) (e₂ : AtomEmb f₂ A₂ A) : Prop where
  disj_anc : Disjoint (Set.range f₁) (Set.range f₂)
  cover_anc (i) : i ∈ Set.range f₁ ∨ i ∈ Set.range f₂
  disj_spr : Disjoint (Set.range e₁.spr) (Set.range e₂.spr)
  cover_spr (j) : j ∈ Set.range e₁.spr ∨ j ∈ Set.range e₂.spr
  disj_ind : Disjoint (Set.range e₁.ind) (Set.range e₂.ind)
  cover_ind (k) : k ∈ Set.range e₁.ind ∨ k ∈ Set.range e₂.ind
  bg_cross (k₁ k₂) : A.bg.toFun (e₁.ind k₁) (e₂.ind k₂) = (0 : Packet)

structure AtomGrow {I : Type} [Finite I] (A B : Atom I) (v : Ind I) (k : ℕ) where
  e : AtomEmb (.refl _) A B
  pos : B.K
  pres : e.Preserving
  spr : Function.Surjective e.spr
  ne (i) : e.ind i ≠ pos
  image (j) : j = pos ∨ j ∈ Set.range e.ind
  ind : B.ind pos = v
  ink : B.ink pos = k
  bg (j) : B.bg.toFun pos j = (0 : Packet)

def offRange {I I' : Type} [Fintype I'] (f : I ↪ I') : Finset I' :=
  letI := Classical.propDecidable
  Finset.univ.filter fun i => i ∉ Set.range f

structure Kit extends Fees where
  a : ℕ
  pos : 0 < a
  N : Sheet
  ab : N.Ab
  tensor : N.Tensor
  rectangle : N.Rectangle
  biexact : N.Biexact
  length : N.Length
  ranked : N.Ranked
  complete : N.Complete
  tag : N.Tag
  rk_mul (X Y : N.Ob) : (X * Y).rk = X.rk * Y.rk
  rk_one : (1 : N.Ob).rk = 1
  extra : ℕ ↪ ℝ
  plug : Hue → Plug → N.Ob
  retag (c d : Hue) (p : Plug) : N.Arr
  exit (c : Hue) (p p' : Plug) : N.Arr
  atom {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) : N.Cut
  passive (tag tag' : ℕ) (b b' : ℝ) (p : Packet) : N.Cut
  vol {J K : Type} [Fintype J] [Fintype K] (bg : Edges K Packet)
      (D : SeedC03.HMat (J ⊕ K)) : ℝ

local instance kitAb (s : Kit) : s.N.Ab := s.ab
local instance kitTen (s : Kit) : s.N.Tensor := s.tensor
local instance kitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance kitBiex (s : Kit) : s.N.Biexact := s.biexact
local instance kitLen (s : Kit) : s.N.Length := s.length
local instance kitRank (s : Kit) : s.N.Ranked := s.ranked
local instance kitComp (s : Kit) : s.N.Complete := s.complete
local instance kitTag (s : Kit) : s.N.Tag := s.tag

namespace Kit

variable (s : Kit) {I I' : Type} [Fintype I] [Fintype I']

def window (v : Ind I) (k : ℕ) (l r : ℝ) : s.N.Ob := s.plug (.ind k) (s.indPlug v l r)
def full (v : Ind I) (k : ℕ) : s.N.Ob := s.window v k 0 v.h
def project (v : Ind I) (k : ℕ) (l r : ℝ) : s.N.Arr :=
  s.exit (.ind k) (s.indPlug v 0 v.h) (s.indPlug v l r)
def pinWindows (P : Pins I) (t : P.J ↪ Shade) (r : P.J → ℝ) : s.N.Ob :=
  letI := P.fin
  finTen Finset.univ fun j => s.plug (.spr (t j)) (s.sprPlug P j (r j))
def plate (P : Pins I) (t : P.J ↪ Shade) : s.N.Ob := s.pinWindows P t (fun _ => 1)
def tray (A : Atom I) : s.N.Ob := finTen Finset.univ fun k => s.full (A.ind k) (A.ink k)
def panel (A : Atom I) : s.N.Ob := s.plate A.spr A.tint * s.tray A
def anc (t : I ↪ ℕ) : s.N.Ob := finTen Finset.univ fun i => s.plug (.anc (t i)) .anc
def board (t : I ↪ ℕ) (A : Atom I) : s.N.Ob := s.anc t * s.panel A

def ancOn (t : I ↪ ℕ) (S : Finset I) : s.N.Ob := finTen S fun i => s.plug (.anc (t i)) .anc
def plateOn (P : Pins I) (c : P.J ↪ Shade) (S : Finset P.J) : s.N.Ob :=
  finTen S fun j => s.plug (.spr (c j)) (s.sprPlug P j 1)
def trayOn (A : Atom I) (S : Finset A.K) : s.N.Ob :=
  finTen S fun k => s.full (A.ind k) (A.ink k)
def panelRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) : s.N.Ob :=
  letI := B.spr.fin
  s.plateOn B.spr B.tint (offRange e.spr) * s.trayOn B (offRange e.ind)
def boardRest {A : Atom I} {B : Atom I'} {f : I ↪ I'} (t' : I' ↪ ℕ) (e : AtomEmb f A B) :
    s.N.Ob := s.ancOn t' (offRange f) * s.panelRest e

def ancRetag (t t' : I ↪ ℕ) : s.N.Arr :=
  finTen Finset.univ fun i => s.retag (.anc (t i)) (.anc (t' i)) .anc
def plateRetag (P : Pins I) (c c' : P.J ↪ Shade) : s.N.Arr :=
  letI := P.fin
  finTen Finset.univ fun j => s.retag (.spr (c j)) (.spr (c' j)) (s.sprPlug P j 1)
def trayRetag (A : Atom I) (d' : A.K ↪ ℕ) : s.N.Arr :=
  finTen Finset.univ fun k =>
    s.retag (.ind (A.ink k)) (.ind (d' k)) (s.indPlug (A.ind k) 0 (A.ind k).h)
def boardMap {A : Atom I} {B : Atom I'} {f : I ↪ I'} (t : I ↪ ℕ) (t' : I' ↪ ℕ)
    (e : AtomEmb f A B) : s.N.Arr :=
  s.ancRetag t (f.trans t') *
    (s.plateRetag A.spr A.tint (e.spr.trans B.tint) * s.trayRetag A (e.ind.trans B.ink))

def passiveWindow (k : ℕ) (b : ℝ) : s.N.Ob := s.plug (.ind k) (PlugPassive b)

def passivePanel (A : Atom I) (i j : A.K) (p : Packet) : s.N.Cut :=
  letI := Classical.propDecidable
  (s.plate A.spr A.tint).full *
    (s.passive (A.ink i) (A.ink j) (A.ind i).b (A.ind j).b p *
      (s.trayOn A (Finset.univ.filter fun k => k ≠ i ∧ k ≠ j)).full)

def trial {ι : Type} [Fintype ι] (X Y : s.N.Ob) (v : Ind I) (k : ℕ)
    (C : s.N.Cut) (p : Pens ι s.N.Cut) (lo : ι → ℝ) : s.N.Cut :=
  meets ((X.id * (s.full v k).swap Y).map (C * Y.full)) fun i =>
    (X.id * Y.id * s.project v k (lo i) (lo i + p.w i)).comap
      (p.tgt i * (s.window v k (lo i) (lo i + p.w i)).full)

def indVol {K : Type} [Fintype K] (bg : Edges K Packet) (D : SeedC03.HMat K) : ℝ :=
  s.vol (J := Empty) bg
    (hmatBlock (1 : SeedC03.HMat Empty)
      (SeedC03.QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩) D)

def bareVol {K : Type} [Fintype K] (D : SeedC03.HMat K) : ℝ :=
  s.indVol 0 D

structure PlugLaw : Prop where
  plug_apart {c d : Hue} {p q : Plug} : c ≠ d → (s.plug c p).Apart (s.plug d q)
  plug_apart_extra (c p) (Y : s.N.Ob) (k) : (s.plug c p).Apart (Y.tag (s.extra k))
  retag_on (c d p) : Arr.On (s.retag c d p) (s.plug c p) (s.plug d p)
  retag_self (c p) : s.retag c c p = (s.plug c p).id
  retag_comp (c d e p) : Arr.comp (s.retag d e p) (s.retag c d p) = s.retag c e p
  exit_on (c p q) : Arr.On (s.exit c p q) (s.plug c p) (s.plug c q)
  exit_self (c p) : s.exit c p p = (s.plug c p).id
  exit_epi (c) {p q : Plug} : PlugTo p q → (s.exit c p q).Epi
  exit_comp (c) {p q u : Plug} : PlugTo p q → PlugTo q u →
    Arr.comp (s.exit c q u) (s.exit c p q) = s.exit c p u
  retag_exit (c d p q) :
    Arr.comp (s.retag c d q) (s.exit c p q) = Arr.comp (s.exit d p q) (s.retag c d p)
  rk_plug_anc (c) : (s.plug c .anc).rk = 1
  rk_plug_spr_le (c w r) : (s.plug c (.spr w r)).rk ≤ 1
  rk_plug_spr (c) {w : NW → ℝ} {r : ℝ} : (∀ x, 1 ≤ w x) → 0 < r → r ≤ 1 →
    (s.plug c (.spr w r)).rk = r ^ s.a
  rk_plug_ind_le (c w l r) : (s.plug c (.ind w l r)).rk ≤ max (r - l) 0
  rk_plug_ind (c) {w : NW → ℝ} {l r : ℝ} : l ≤ r → (∀ x, r - l ≤ w x) →
    (s.plug c (.ind w l r)).rk = r - l

/-- Approximation from above by finite intersections of crosses. -/
inductive Grid (X Y : s.N.Ob) : s.N.Cut → Prop
  | cross {U V : s.N.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
      Grid X Y (U * Y.full ⊔ X.full * V)
  | inf {A B : s.N.Cut} (ha : Grid X Y A) (hb : Grid X Y B) : Grid X Y (A ⊓ B)

structure Grille (X Y : s.N.Ob) (U : s.N.Cut) : Prop where
  le : U ≤ X.full * Y.full
  approx (ε : ℝ) : 0 < ε → ∃ V, s.Grid X Y V ∧ U ≤ V ∧ len V < len U + ε

structure AtomLaw : Prop extends s.PlugLaw where
  atom_le {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    s.atom t A ≤ (s.board t A).full
  atom_free {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    A.spr.mat = 0 → (∀ k i, (A.ind k).ask i = Signal.zero) → A.bg = 0 →
    s.atom t A = (s.board t A).full
  atom_emb {I I' : Type} [Fintype I] [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (t' : I' ↪ ℕ) {e : AtomEmb f A B} : e.Preserving →
    s.atom t' B ≤ s.atom (f.trans t') A * (s.boardRest t' e).full
  atom_iso {I I' : Type} [Fintype I] [Fintype I'] {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (t : I ↪ ℕ) (t' : I' ↪ ℕ) {e : AtomEmb f A B} :
    Function.Surjective f → e.Full →
    s.atom t' B = (s.boardMap t t' e).map (s.atom t A)
  atom_split {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
      {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
      (t : I ↪ ℕ) {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A} :
    AtomSplit e₁ e₂ → e₁.Preserving → e₂.Preserving →
    s.atom t A = s.atom (f₁.trans t) A₁ * s.atom (f₂.trans t) A₂
  passive_grille (k l b b' p) :
    s.Grille (s.passiveWindow k b) (s.passiveWindow l b') (s.passive k l b b' p)
  atom_passive {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      {i j : A.K} : i ≠ j → IndPassive (A.ind i) → IndPassive (A.ind j) →
    A.bg.toFun i j = (0 : Packet) → ∀ p : Packet,
    s.atom t (A.plusBg (Edges.single i j p)) =
      s.atom t A ⊓ (s.anc t).full * s.passivePanel A i j p

def sweepPath (c s : ℝ) : ℝ := 1 + s * (c - 1)
def sweepRate (c s : ℝ) : ℝ := (c - 1) / sweepPath c s

def sweepPeel {J K : Type} [Finite J] [Finite K] (D : SeedC03.HMat (J ⊕ K))
    (q : J) (m c : ℝ) (b : SeedC03.QCol K) (C : SeedC03.HMat K) : Prop :=
  0 < c ∧ ∃ I : Type, ∃ _ : Fintype I, ∃ f : I ↪ J,
    (∀ j, j ∈ Set.range f ↔ j ≠ q) ∧ ∃ (A : SeedC03.HMat I) (B : SeedC03.QMat I (K ⊕ Unit))
      (C₀ : SeedC03.HMat (K ⊕ Unit)),
      hmatSelect (Sum.elim (Sum.inl ∘ f) (Sum.elim Sum.inr fun _ => Sum.inl q)) D =
        hmatBlock A B C₀ ∧
      A.PosDef ∧ m = hmatDetP A ∧ hmatSchur A B C₀ = hmatAug C b c

open Classical in
def exitInd (t : I ↪ ℕ) (A : Atom I) (k : A.K) (l r : ℝ) : s.N.Arr :=
  s.project (A.ind k) (A.ink k) l r *
    (s.anc t * (s.plate A.spr A.tint * s.trayOn A (Finset.univ.filter (· ≠ k)))).id

open Classical in
def exitSpr (t : I ↪ ℕ) (A : Atom I) (q : A.spr.J) (r : ℝ) : s.N.Arr :=
  letI := A.spr.fin
  s.exit (.spr (A.tint q)) (s.sprPlug A.spr q 1) (s.sprPlug A.spr q r) *
    (s.anc t * (s.plateOn A.spr A.tint (Finset.univ.filter (· ≠ q)) * s.tray A)).id

structure Calib : Prop where
  len_atom {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) :
    letI := A.spr.fin
    len (s.atom t A) = s.vol A.bg (A.raw s.a)
  len_ker_exitInd {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (k : A.K) {l r : ℝ} :
    0 ≤ l → l ≤ r → r ≤ (A.ind k).h →
    len (s.atom t A ⊓ (s.exitInd t A k l r).ker) =
        letI := A.spr.fin
        s.vol A.bg (A.raw s.a - ((r - l) / s.a) • SeedC03.HMat.diagId {Sum.inr k})
  len_ker_exitSpr_le {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
      (q : A.spr.J) {r m c : ℝ} {b : SeedC03.QCol A.K} {C : SeedC03.HMat A.K} :
    letI := A.spr.fin
    letI : Finite A.spr.J := A.spr.fin.finite
    r ∈ Set.Ioc (0 : ℝ) 1 → A.bg = 0 →
    sweepPeel (A.raw s.a) (Sum.inr q) m c b C →
    len (s.atom t A ⊓ (s.exitSpr t A q r).ker) ≤
        m ^ s.a * ⨆ t' : Set.Icc (0 : ℝ) 1,
          sweepPath c t' ^ s.a *
            s.bareVol (hmatAug (C - (t' / sweepPath c t') • b.cov)
              ((sweepPath c t')⁻¹ • b) (sweepRate c t' - sweepRate r t'))

end Kit

private lemma rank_one_s {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] :
    (1 : D.Ob).rk = 1 := by
  change len (1 : D.Ob).full = 1; rw [Rectangle.full_one]; exact ProductLength.len_one

private lemma rank_mul_s {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength]
    (x y : D.Ob) : (x * y).rk = x.rk * y.rk := by
  change len (x * y).full = len x.full * len y.full
  rw [Rectangle.full_mul]; exact ProductLength.len_mul le_rfl le_rfl

private abbrev limSheet (W : Coh) [W.Core] [UPTheory] : Sheet :=
  upSheet nwUl (fun _ => cohN W)

private abbrev limTen (W : Coh) [W.Core] [UPTheory] : (limSheet W).Tensor :=
  instUPTensor (U := nwUl) (C := fun _ => cohN W)

/-- Canonical ultraproduct sheet structure pack pinned to `UPP.model` (`Cat/UP/{Algebra,Rectangle,Extras}`). -/
structure RoomLim (W : Coh) [W.Core] [UPTheory] where
  ab : (limSheet W).Ab
  rectangle : @Sheet.Rectangle (limSheet W) (limTen W)
  biexact : @Sheet.Biexact (limSheet W) (limTen W)
  complete : (limSheet W).Complete
  tag : @Sheet.Tag (limSheet W) (limTen W)
  rk_mul (X Y : (limSheet W).Ob) :
    Ob.rk ((limTen W).obMonoid.mul X Y) = Ob.rk X * Ob.rk Y
  rk_one : Ob.rk (limTen W).obMonoid.one = 1
  rect_cut_one :
    (model nwUl (fun _ => cohN W)).data.cut (fun _ => (1 : (cohN W).Cut)) =
      rectangle.cutMonoid.one
  rect_cut_mul {A B : NW → (cohN W).Cut} :
    UP.FitsCut nwUl A → UP.FitsCut nwUl B →
    (model nwUl (fun _ => cohN W)).data.cut (fun x => A x * B x) =
      rectangle.cutMonoid.mul ((model nwUl (fun _ => cohN W)).data.cut A)
        ((model nwUl (fun _ => cohN W)).data.cut B)
  tag_ob {X : NW → (cohN W).Ob} (r : ℝ) :
    UP.Fits nwUl X →
    (model nwUl (fun _ => cohN W)).data.ob (fun x => (X x).tag r) =
      tag.tagged ((model nwUl (fun _ => cohN W)).data.ob X) r
  tag_enter {X : NW → (cohN W).Ob} (r : ℝ) :
    UP.Fits nwUl X →
    (model nwUl (fun _ => cohN W)).data.arr (fun x => (X x).enter r) =
      tag.enter ((model nwUl (fun _ => cohN W)).data.ob X) r

/-- Faithful `C10.Room` built directly over real `RadcomMegaC07C08.cohN W` (`C10/Actual/Room.lean`). -/
structure Room (W : Coh) [W.Core] (G : QGroup) (a : ℕ) where
  Φ : CoreAction W G
  sky : Sky G a
  pos : 0 < a
  extra : ℕ ↪ ℝ
  fees : Fees
  toll : NW → Pulse → ℝ
  plug : NW → Hue → Plug → (cohN W).Ob
  retag : NW → Hue → Hue → Plug → (cohN W).Arr
  exit : NW → Hue → Plug → Plug → (cohN W).Arr
  atom {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → (cohN W).Cut
  passive : NW → ℕ → ℕ → ℝ → ℝ → Packet → (cohN W).Cut
  query {I : Type} [Fintype I] : NW → (I ↪ ℕ) → Atom I → (I → Pulse) → W.G.Cut
  limExtra : ∀ [UPTheory], RoomLim W

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)

def due {I : Type} [Fintype I] (x : NW) (p : I → Pulse) : ℝ :=
  ∑ i, r.toll x (p i)

def kit (x : NW) : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := cohN W
  ab := inferInstance
  tensor := inferInstance
  rectangle := inferInstance
  biexact := inferInstance
  length := inferInstance
  ranked := inferInstance
  complete := inferInstance
  tag := inferInstance
  rk_mul := rank_mul_s
  rk_one := rank_one_s
  extra := r.extra
  plug := r.plug x
  retag := r.retag x
  exit := r.exit x
  atom := r.atom x
  passive := r.passive x
  vol := r.sky.spreadVol

def limit [UPTheory] : Kit where
  toFees := r.fees
  a := a
  pos := r.pos
  N := limSheet W
  ab := r.limExtra.ab
  tensor := limTen W
  rectangle := r.limExtra.rectangle
  biexact := r.limExtra.biexact
  length := inferInstance
  ranked := inferInstance
  complete := r.limExtra.complete
  tag := r.limExtra.tag
  rk_mul := r.limExtra.rk_mul
  rk_one := r.limExtra.rk_one
  extra := r.extra
  plug c p := (model nwUl (fun _ => cohN W)).data.ob (fun x => (r.kit x).plug c p)
  retag c d p := (model nwUl (fun _ => cohN W)).data.arr (fun x => (r.kit x).retag c d p)
  exit c p q := (model nwUl (fun _ => cohN W)).data.arr (fun x => (r.kit x).exit c p q)
  atom t A := (model nwUl (fun _ => cohN W)).data.cut (fun x => (r.kit x).atom t A)
  passive k l b b' p := (model nwUl (fun _ => cohN W)).data.cut (fun x => (r.kit x).passive k l b b' p)
  vol := r.sky.spreadVol

structure QueryLaw : Prop where
  atoms (x) : (r.kit x).AtomLaw
  toll_nonneg (x p) : 0 ≤ r.toll x p
  toll_zero (x) : r.toll x Pulse.zero = 0
  toll_rt (x) (p : Pulse) (z : Z G) : r.toll x (p.rt z) = z.R * r.toll x p
  indFee_eq (σ x) : r.fees.indFee σ x = r.toll x (σ.val x)
  query_le {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) :
    r.query x t A p ≤ (cohNuEta W).cut ((r.kit x).atom t A)
  query_zero {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) :
    r.query x t A (fun _ => Pulse.zero) = (cohNuEta W).cut ((r.kit x).atom t A)
  query_code {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) :
    r.Φ.Code ((r.kit x).board t A).1 (r.query x t A p)
  query_tr {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p z) :
    r.Φ.tr ((r.kit x).board t A).1 (r.query x t A p) z =
      r.query x t A (fun i => (p i).rt z)
  query_emb {I I' : Type} [Fintype I] [Fintype I']
      {A : Atom I} {B : Atom I'} {f : I ↪ I'} (x) (t' : I' ↪ ℕ) (p)
      {e : AtomEmb f A B} : e.Preserving →
    r.query x t' B p ≤
      r.query x (f.trans t') A (p ∘ f) * ((cohNuEta W).ob ((r.kit x).boardRest t' e)).full
  query_iso {I I' : Type} [Fintype I] [Fintype I']
      {A : Atom I} {B : Atom I'} {f : I ↪ I'}
      (x) (t : I ↪ ℕ) (t' : I' ↪ ℕ) (p) {e : AtomEmb f A B} :
    Function.Surjective f → e.Full →
    r.query x t' B p =
      ((cohNuEta W).arr ((r.kit x).boardMap t t' e)).map (r.query x t A (p ∘ f))
  query_split {I₁ I₂ I : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
      {A₁ : Atom I₁} {A₂ : Atom I₂} {A : Atom I} {f₁ : I₁ ↪ I} {f₂ : I₂ ↪ I}
      (x) (t : I ↪ ℕ) (p) {e₁ : AtomEmb f₁ A₁ A} {e₂ : AtomEmb f₂ A₂ A} :
    AtomSplit e₁ e₂ → e₁.Preserving → e₂.Preserving →
    r.query x t A p =
      r.query x (f₁.trans t) A₁ (p ∘ f₁) * r.query x (f₂.trans t) A₂ (p ∘ f₂)

structure TrialLaw : Prop where
  query_pressure {ι I : Type} [Fintype ι] [Fintype I]
      (x) (t : I ↪ ℕ) {A B : Atom I} {v : Ind I} {k : ℕ} (g : AtomGrow A B v k)
      (q : I → Pulse) (hq : ∀ i, (v.ask i).val x = q i)
      (Y : (cohN W).Ob) (p : Pens ι (cohN W).Cut)
      (ht : ∀ i, p.tgt i ≤
        let b : (cohN W).Ob := (r.kit x).board t A
        (b * Y).full)
      {lo : ι → ℝ} (hlo : ∀ i, 0 ≤ lo i) (hw : ∀ i, 0 ≤ p.w i)
      (hhi : ∀ i, lo i + p.w i ≤ v.h)
      (hdisj : Pairwise fun i j => Disjoint (Set.Ico (lo i) (lo i + p.w i))
        (Set.Ico (lo j) (lo j + p.w j))) :
    let b : (cohN W).Ob := (r.kit x).board t A
    ((W.D (b * Y).1).restrict
        (· ≤ r.query x t A q * ((cohNuEta W).ob Y).full)).P
        (p.map (cohNuEta W).cut) (v.b + r.due x q) =
      len ((r.kit x).trial b Y v k ((r.kit x).atom t B) p lo)

structure Secants [UPTheory] : Prop where
  query_loss {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I)
      (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ p : I → Pulse, (∀ i, ‖(p i).q‖ ≤ C) →
      (∀ i, p i ≠ Pulse.zero → K ≤ (p i).offset) →
      len ((r.kit x).atom t A) - len (r.query x t A p) < ε
  query_len {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) (σ : I → Signal) :
    Tendsto (fun x => len (r.query x t A fun i => (σ i).val x))
      nwUl (𝓝 (len (r.limit.atom t A)))
  query_secant {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I) (σ : I → Signal)
      (q : SeedC03.QCol I) (hq : ∀ i, q i () = signalQ (σ i))
      {s c : ℝ} (hs : 0 < s)
      (hc :
        letI := A.spr.fin
        letI : Finite A.spr.J := A.spr.fin.finite
        let zIS : SeedC03.QMat I A.spr.J :=
          SeedC03.QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩
        let zK : SeedC03.QMat (I ⊕ A.spr.J) A.K :=
          SeedC03.QMat.of (fun _ _ => 0) ⟨∅, ∅, fun _ _ h => (h rfl).elim⟩
        c < -((r.limit.vol A.bg (A.raw a +
          hmatBlock (hmatBlock (s • q.cov) zIS (0 : SeedC03.HMat A.spr.J))
            zK (0 : SeedC03.HMat A.K)) -
        r.limit.vol A.bg (A.raw a)) / s)) :
    ∀ᶠ x in (nwUl : Filter NW),
      let p := fun i => (σ i).val x
      let U := r.query x t A p
      c < W.deg ((r.kit x).board t A).1 U + r.due x p * len U

/-- Combined room laws (`C10/Actual/RoomGood.lean:64`). -/
structure Good [UPTheory] : Prop extends r.QueryLaw, r.TrialLaw, r.Secants where
  skyLaw : r.sky.MatrixLaw
  atomLaw : r.limit.AtomLaw
  calib : r.limit.Calib

end Room

end C10

end Conjectures.Bsd.SpineP677
end
