import Conjectures.Bsd.W28P709RoomTask.RoomLift.CenterLaw

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C10, signal limits, atom leaves, wave centering and secant calibration. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.PatchC09C13Faithful (nwUl natUl)
open Filter
open scoped Quaternion Topology Classical
namespace Conjectures.Bsd.SpineP677.C09
open Raw
namespace NW

/-- Spread size. -/
def n (x : NW) : ℕ := x.1 + 1

/-- Wave window width. -/
def w (x : NW) : ℝ := x.2 + 2

lemma n_pos (x : NW) : 0 < n x := Nat.succ_pos _

lemma one_lt_w (x : NW) : 1 < w x := by
  unfold w
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_add_of_nonneg_left (Nat.cast_nonneg _))

abbrev f : Ultrafilter ℕ := natUl

lemma f_le : (f : Filter ℕ) ≤ atTop := Ultrafilter.of_le _


abbrev ul : Ultrafilter NW := nwUl

theorem eventually_iff {p : NW → Prop} :
    (∀ᶠ x in (ul : Filter NW), p x) ↔
      ∀ᶠ n in (f : Filter ℕ), ∀ᶠ w in (f : Filter ℕ), p (n,w) := Iff.rfl

theorem tendsto {α : Type} [TopologicalSpace α] {u : NW → α} {v : ℕ → α} {a : α}
    (h : ∀ᶠ n in (f : Filter ℕ), Tendsto (fun w => u (n,w)) f (𝓝 (v n)))
    (hv : Tendsto v f (𝓝 a)) : Tendsto u ul (𝓝 a) := by
  intro t ht
  apply eventually_iff.mpr
  exact (h.and (hv.eventually (eventually_eventually_nhds.mpr ht))).mono fun _ hi => hi.1 hi.2

end NW

namespace Pulse

lemma ext {p q : Pulse} (h : p.q = q.q) (e : p.offset = q.offset) : p = q := by
  cases p; cases q; congr

instance : Zero Pulse := ⟨Pulse.zero⟩
@[simp] lemma q_zero : q 0 = 0 := rfl
@[simp] lemma offset_zero : offset 0 = 0 := rfl

lemma q_eq_zero {p : Pulse} : p.q = 0 ↔ p = 0 :=
  ⟨fun h => Pulse.ext h (p.zero_offset h), fun h => h ▸ rfl⟩

def make (q : ℍ) (offset : ℝ) : Pulse :=
  ⟨q, if q = 0 then 0 else offset, fun h => ite_eq_left h⟩

@[simp] lemma q_make (q : ℍ) (s : ℝ) : (make q s).q = q := rfl
lemma offset_make {q : ℍ} (h : q ≠ 0) (s : ℝ) : (make q s).offset = s := ite_eq_right h
@[simp] lemma make_zero (s : ℝ) : make 0 s = 0 := q_eq_zero.mp rfl

end Pulse
namespace Signal

def const (p : Pulse) : Signal := ⟨fun _ => p, ⟨_, fun _ => le_rfl⟩, ⟨_, fun _ => le_rfl⟩⟩

instance : Zero Signal := ⟨const 0⟩

@[simp] lemma val_zero (x) : val 0 x = 0 := rfl
@[simp] lemma val_const (p : Pulse) (x) : (const p).val x = p := rfl
@[simp] lemma const_zero : const 0 = 0 := rfl

def std (q : ℍ) : Signal := const ⟨q, 0, fun _ => rfl⟩
@[simp] lemma std_zero : std 0 = 0 := rfl

/-- Limiting mixed quaternion. -/
abbrev q (s : Signal) : ℍ := signalQ s

lemma tendsto_q (s : Signal) : Tendsto (fun x => (s.val x).q) NW.ul (𝓝 s.q) := by
  obtain ⟨C, hC⟩ := s.norm_bdd
  let g := fun x => (s.val x).q
  have mem : Metric.closedBall (0 : ℍ) C ∈ (NW.ul.map g) := by
    change g ⁻¹' _ ∈ (NW.ul : Filter _)
    apply Filter.mem_of_superset Filter.univ_mem
    intro x _
    change g x ∈ Metric.closedBall 0 C
    exact Metric.mem_closedBall.mpr (by simpa [g] using hC x)
  obtain ⟨r, -, hr⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds (NW.ul.map g) (le_principal_iff.mpr mem)
  have h : Tendsto g NW.ul (𝓝 r) := by
    rw [Tendsto, ← Ultrafilter.coe_map]
    exact hr
  have hq : s.q = r := h.limUnder_eq
  rw [hq]
  exact h

@[simp] lemma q_const (p : Pulse) : (const p).q = p.q :=
  tendsto_nhds_unique (tendsto_q (const p)) tendsto_const_nhds

@[simp] lemma q_zero : q 0 = 0 := q_const _
@[simp] lemma q_std (u : ℍ) : (std u).q = u := q_const _

end Signal


namespace Pulse
variable {G : QGroup}

lemma s_ne_zero (z : Z G) : z.s ≠ 0 := by
  intro he
  have h := Z.norm_s z
  rw [he, norm_zero] at h
  exact (Real.exp_pos _).ne h
@[simp] lemma q_rt (p : Pulse) (z : Z G) : (p.rt z).q = p.q * z.s := rfl

lemma offset_rt {p : Pulse} (hp : p ≠ 0) (z : Z G) : (p.rt z).offset = p.offset + z.t :=
  offset_make (mul_ne_zero (mt q_eq_zero.mp hp) (s_ne_zero z)) _

@[simp] lemma zero_rt (z : Z G) : (0 : Pulse).rt z = 0 := by apply q_eq_zero.mp; rw [q_rt, q_zero, zero_mul]

end Pulse

namespace Pulse
variable (x : NW) (c : ℝ) (p : Pulse)

/-- Wave for a pulse; `c` is spreading factor. -/
def wave : Wave where
  q := c • p.q
  b := 8 * ‖c • p.q‖
  left := x.w + p.offset
  right := x.w + p.offset + x.w
  amp := le_rfl
  len := by linarith [x.one_lt_w]

lemma wave_L : (p.wave x c).L = x.w := by simp [Wave.L, wave]

/-- Packet for a pulse (literally zero for the zero pulse). -/
def packet : Packet := if p = 0 then 0 else (p.wave x c).packet

@[simp] lemma packet_zero : packet x c 0 = 0 := by simp [packet]

@[simp] lemma packet_q : (p.packet x c).q = c • p.q := by
  by_cases h : p = 0
  · simp [h]
  simp [packet, h, wave]

lemma packet_δ : (p.packet x c).δ = 8 * ‖c • p.q‖ / Real.sqrt x.w := by
  by_cases h : p = 0
  · simp [h]
  rw [packet, ite_eq_right h, Packet.δ_packet, Wave.δ, wave_L]; rfl

lemma packet_mass_le :
    (p.packet x c).mass ≤ Real.exp (-(x.w + p.offset) / 2) * (16 * ‖c • p.q‖) := by
  by_cases h : p = 0
  · simp [h]
  rw [packet, ite_eq_right h, Packet.mass_packet, Wave.mass, wave_L]
  calc
    _ ≤ 2 * Real.exp (-(x.w + p.offset) / 2) * (8 * ‖c • p.q‖) / x.w := by
      have : 0 < x.w := zero_lt_one.trans x.one_lt_w
      simp only [wave]
      gcongr
      exact sub_le_self _ (Real.exp_pos _).le
    _ ≤ _ := (div_le_self (by positivity) x.one_lt_w.le).trans_eq (by ring)

lemma packet_rt {G : QGroup} (z : Z G) :
    (p.rt z).packet x c = (p.packet x c).rt z := by
  by_cases h : p = 0
  · simp [h]
  have h' : p.rt z ≠ 0 := by simp [Ne, ← q_eq_zero, s_ne_zero z, mt q_eq_zero.mp h]
  rw [packet, packet, ite_eq_right h, ite_eq_right h', Packet.rt_packet]
  apply congrArg Wave.packet
  apply Wave.ext
  · simp [wave]
  · simp [wave, norm_smul, norm_mul, Z.norm_s]
    ring
  · simp [wave, offset_rt h, add_assoc]
  · simp [wave, offset_rt h]
    abel

end Pulse

namespace NW

/-- Anchor leaf packet from an individual. -/
def indPacket (x : NW) (p : Pulse) := p.packet x (Real.sqrt x.n)⁻¹

/-- Anchor leaf packet from a spread leaf. -/
def sprPacket (x : NW) (q : ℍ) := (Pulse.make q 0).packet x (x.n : ℝ)⁻¹

@[simp] lemma indPacket_zero (x : NW) : x.indPacket 0 = 0 := by simp [indPacket]
@[simp] lemma sprPacket_zero (x : NW) : x.sprPacket 0 = 0 := by simp [sprPacket]

lemma indPacket_rt {G : QGroup} (x : NW) (p : Pulse) (z : Z G) :
    x.indPacket (p.rt z) = (x.indPacket p).rt z :=
  Pulse.packet_rt ..

end NW

end Conjectures.Bsd.SpineP677.C09

namespace Conjectures.Bsd.SpineP677.C10
open C09 C09.Raw


local instance pinsFintype {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance pinsFinite {I : Type} (P : Pins I) : Finite P.J := P.fin.finite
local instance calAtomFintype {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance calAtomFinite {I : Type} (A : Atom I) : Finite A.K := A.fin.finite

namespace Atom
variable {I : Type}

/-- Leaves of a spread-out atom. -/
abbrev Leaf (A : Atom I) (n : ℕ) : Type := ((I ⊕ A.spr.J) × Fin n) ⊕ A.K

/-- Probe edges, towards the probe (so stars of the query). -/
def probe (A : Atom I) (x : NW) (p : I → Pulse) : A.Leaf x.n → Packet
  | .inl (.inl i, _) => star (x.indPacket (p i))
  | .inl (.inr _, _) => 0
  | .inr _ => 0

@[simp] lemma probe_zero (A : Atom I) (x : NW) : A.probe x 0 = 0 := by
  funext z
  rcases z with (⟨(i|j),_⟩|k) <;> simp [probe]

/-- Waves added between anchors and non-anchors. -/
def waves (A : Atom I) (x : NW) : Edges (A.Leaf x.n) Packet where
  toFun a b := match a, b with
    | .inl (.inr j, _), .inl (.inl i, _) => x.sprPacket (A.spr.mat i j)
    | .inl (.inl i, _), .inl (.inr j, _) => star (x.sprPacket (A.spr.mat i j))
    | .inr k, .inl (.inl i, _) => x.indPacket (((A.ind k).ask i).val x)
    | .inl (.inl i, _), .inr k => star (x.indPacket (((A.ind k).ask i).val x))
    | _, _ => 0
  diag := by rintro (⟨(i|j),_⟩|k) <;> rfl
  flip := by rintro (⟨(i|j),_⟩|k) (⟨(i|j),_⟩|k) <;> simp

/-- Packet edges on leaves. -/
def leafEdges (A : Atom I) (x : NW) : Edges (A.Leaf x.n) Packet :=
  Edges.block 0 A.bg 0 + A.waves x


variable [Fintype I]
/-- Effective widths (query or no query). -/
def leafWidths (A : Atom I) (x : NW) (p : I → Pulse) (z : A.Leaf x.n) : ℝ :=
  match z with
  | .inl (.inl _, _) => 1 - (A.waves x).fee z - (A.probe x p z).comass
  | .inl (.inr _, _) => 1
  | .inr k => A.eff k

/-- Effective width cap after possibly deleting some spread leaves. -/
def leafCap (A : Atom I) (n : ℕ) : A.Leaf n → ℝ := Sum.elim (fun _ => 1) A.eff

/-- Leaves retained when the first `m` are left in slot `q`. -/
def remain (A : Atom I) (n : ℕ) (q : A.spr.J) (m : ℕ) : Set (A.Leaf n) :=
  {z | ∀ i, z = .inl (.inr q, i) → i.val < m}

/-- Last of `i+1` remaining. -/
def lastLeaf (A : Atom I) {n : ℕ} (q : A.spr.J) (i : Fin n) :
    A.remain n q (i.val+1) :=
  ⟨.inl (.inr q, i), by rintro i' h; cases h; exact Nat.lt_succ_self _⟩

end Atom

namespace Calib

def inner (s : Signal) (n : ℕ) : ℍ := limUnder NW.f fun w => (s.val (n,w)).q

theorem wave_limit (s : Signal) (n : ℕ) :
    Tendsto (fun w => (s.val (n,w)).q) NW.f (𝓝 (inner s n)) := by
  obtain ⟨C, h⟩ := s.norm_bdd
  let g := fun w => (s.val (n,w)).q
  have hb : Metric.closedBall (0 : ℍ) C ∈ NW.f.map g :=
    show ∀ᶠ w in (NW.f : Filter ℕ), _ from
    .of_forall fun _ => Metric.mem_closedBall.mpr (by simpa using h _)
  obtain ⟨r, -, hr⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds
    (NW.f.map g) (le_principal_iff.mpr hb)
  have ht : Tendsto g NW.f (𝓝 r) := (Ultrafilter.coe_map ..) ▸ hr
  rw [show inner s n = r from ht.limUnder_eq]
  exact ht

theorem inner_limit (s : Signal) :
    Tendsto (inner s) NW.f (𝓝 s.q) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [NW.eventually_iff.mp (Metric.tendsto_nhds.mp s.tendsto_q (ε/2) (half_pos hε))]
    with n h
  exact (le_of_tendsto ((wave_limit s n).dist tendsto_const_nhds) (h.mono fun _ => le_of_lt)).trans_lt
    (half_lt_self hε)

theorem n_limit : Tendsto (· + 1) NW.f atTop :=
  (tendsto_add_atTop_nat 1).mono_left NW.f_le

variable {I J K : Type} (a : ℕ) [Fintype I] (A : Atom I)

/-- Inner-limit raw matrix. -/
def mat (n : ℕ) : HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  A.rawWith a (.ofMatrix (Matrix.of fun i k => inner ((A.ind k).ask i) n))

/-- Centered matrix at size `n+1`. -/
def expanded (n : ℕ) : HMat (((I ⊕ A.spr.J) × Fin (n+1)) ⊕ A.K) :=
  expandMat a Prod.fst (mat a A n)


theorem mat_limit :
    Tendsto (mat a A) NW.f (𝓝 (A.raw a)) := by
  refine tendsto_entries.mpr ?_
  rintro ((i|j)|k) ((i'|j')|k') <;>
    simp only [mat, Atom.raw, Atom.rawWith, Atom.asks, entry_block_ll, entry_block_lr,
      entry_block_rl, entry_block_rr, vcat_l, vcat_r, QMat.ofMatrix_apply, Matrix.of_apply,
      QMat.of_apply] <;> first | exact tendsto_const_nhds | exact inner_limit _ | exact (inner_limit _).star

def col (σ : I → Signal) (n : ℕ) : QCol I :=
  .ofMatrix (Matrix.of fun i _ => inner (σ i) n)

theorem col_limit {σ : I → Signal} {q : QCol I} (hq : ∀ i, q i () = (σ i).q) (i : I) :
    Tendsto (fun n => col σ n i ()) NW.f (𝓝 (q i ())) := by
  rw [hq]
  exact inner_limit _

def xcol (σ : I → Signal) (n : ℕ) : QCol (A.Leaf (n+1)) :=
  QMat.ofMatrix (Matrix.of fun i _ => match i with
    | .inl (.inl j, _) => (Real.sqrt (n + 1 : ℝ))⁻¹ • inner (σ j) n
    | _ => 0)

def addend (s : ℝ) (q : QCol I) : HMat ((I ⊕ A.spr.J) ⊕ A.K) :=
  hmatBlock (hmatBlock (s • q.cov) 0 0) 0 0

theorem addend_limit {σ : I → Signal} {q : QCol I} (hq : ∀ i, q i () = (σ i).q) (s : ℝ) :
    Tendsto (fun n => addend A s (col σ n)) NW.f (𝓝 (addend A s q)) := by
  refine tendsto_entries.mpr ?_
  rintro ((i|j)|k) ((i'|j')|k') <;>
    simp only [addend, entry_block_ll, entry_block_lr, entry_block_rl, entry_block_rr,
      HMat.mat_smul, QMat.smul_apply, HMat.mat_cov, col_mul_row_apply, QMat.adj_apply] <;>
    try exact tendsto_const_nhds
  exact ((col_limit hq i).mul (col_limit hq i').star).const_smul _

theorem expanded_secant (s : ℝ) (σ : I → Signal) (n : ℕ) :
    expanded a A n + s • (xcol A σ n).cov =
      expandMat a Prod.fst (mat a A n + addend A s (col σ n)) := by
  apply HMat.ext_apply
  rintro (⟨(i|j),p⟩|k) (⟨(i'|j'),p'⟩|k') <;>
    simp [expanded, expandMat_inl_inl, expandMat_inr_inl, expandMat_inl_inr,
      expandMat_inr_inr, col_mul_row_apply, xcol, addend, QMat.ofMatrix_apply,
      col, add_sub_right_comm, smul_add, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_comm, mul_assoc, mul_left_comm, add_assoc]

variable [Finite J] [Finite K]

theorem expand_ind (D : HMat (J ⊕ K)) (n : ℕ) (k : K) (s : ℝ) :
    expandMat a (Prod.fst : J × Fin n → _) D - s • HMat.diagId {Sum.inr k} =
      expandMat a Prod.fst (D - s • HMat.diagId {Sum.inr k}) := by
  apply HMat.ext_apply
  rintro (i|i) (j|j) <;>
    simp [expandMat_inl_inl, expandMat_inr_inl, expandMat_inl_inr, expandMat_inr_inr,
      QMat.diagId_apply]

end Calib
namespace Calib
theorem late_mass (C c : ℝ) (x : NW) (p : Pulse) (hb : ‖p.q‖ ≤ C)
    {t : ℝ} (ht : p ≠ 0 → t ≤ x.w + p.offset) :
    (p.packet x c).mass ≤ Real.exp (-t / 2) * (16 * (‖c‖ * C)) := by
  have : 0 ≤ C := (norm_nonneg _).trans hb
  by_cases h : p = 0
  · rw [h, Pulse.packet_zero, Packet.mass_zero]; positivity
  refine (p.packet_mass_le x c).trans ?_
  rw [norm_smul]
  gcongr
  exact ht h

theorem late_bound (C c : ℝ) :
    Tendsto (fun t => Real.exp (-t / 2) * (16 * (‖c‖ * C))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => -t / 2) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
  simpa only [zero_mul, Function.comp_def] using (Real.tendsto_exp_atBot.comp ht).mul_const (16 * (‖c‖ * C))

/-- Annotated index to avoid field ambiguity. -/
abbrev ix (n w : ℕ) : NW := (n,w)

theorem tendsto_w (n : ℕ) :
    Tendsto (fun w => (ix n w).w) NW.f atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.mono_left NW.f_le)

theorem mass_limit (s : Signal) (n : ℕ) (c : ℝ) :
    Tendsto (fun w => ((s.val (ix n w)).packet (ix n w) c).mass) NW.f (𝓝 0) := by
  obtain ⟨C, hb⟩ := s.norm_bdd
  obtain ⟨t, ht⟩ := s.offset_bdd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((late_bound C c).comp (tendsto_atTop_add_const_right _ t (tendsto_w n)))
    (fun _ => Packet.mass_nonneg _)
    (fun _ => late_mass _ _ _ _ (hb _) (fun _ => by exact add_le_add le_rfl (ht _)))

theorem delta_limit (s : Signal) (n : ℕ) (c : ℝ) :
    Tendsto (fun w => ((s.val (ix n w)).packet (ix n w) c).δ) NW.f (𝓝 0) := by
  simp only [Pulse.packet_δ]
  exact ((tendsto_const_nhds.smul (wave_limit s n)).norm.const_mul _).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_w n))

variable {I : Type} (a : ℕ) (A : Atom I) (σ : I → Signal) (n : ℕ)

/-- Pulse family at an index. -/
def signals (σ : I → Signal) (x : NW) : I → Pulse := fun i => (σ i).val x

/-- Centering order. -/
def level : A.Leaf (n+1) → ℕ
 | .inl (.inl _, _) => 0
 | _ => 1

theorem wave_comass (i j : A.Leaf (n+1)) (h : level A n i ≤ level A n j) :
    Tendsto (fun w => (A.waves (ix n w) i j).comass) NW.f (𝓝 0) := by
  rcases i with (⟨(i|i),_⟩ | i) <;> rcases j with (⟨(j|j),_⟩ | j) <;>
    simp [level] at h <;> simp [Atom.waves]
  · exact mass_limit (.const (Pulse.make (A.spr.mat i j) 0)) n (↑(n+1 : ℕ) : ℝ)⁻¹
  · exact mass_limit ((A.ind j).ask i) n (Real.sqrt (n+1 : ℕ))⁻¹

theorem wave_delta (i j : A.Leaf (n+1)) :
    Tendsto (fun w => (A.waves (ix n w) i j).δ) NW.f (𝓝 0) := by
  rcases i with (⟨(i|i),_⟩ | i) <;> rcases j with (⟨(j|j),_⟩ | j) <;>
    simp [Atom.waves]
  · exact delta_limit (.const (Pulse.make (A.spr.mat i j) 0)) n (↑(n+1 : ℕ) : ℝ)⁻¹
  · exact delta_limit ((A.ind j).ask i) n (Real.sqrt (n+1 : ℕ))⁻¹
  · exact delta_limit (.const (Pulse.make (A.spr.mat j i) 0)) n (↑(n+1 : ℕ) : ℝ)⁻¹
  · exact delta_limit ((A.ind i).ask j) n (Real.sqrt (n+1 : ℕ))⁻¹

theorem probe_delta (i : A.Leaf (n+1)) :
    Tendsto (fun w => (A.probe (ix n w) (signals σ (ix n w)) i).δ) NW.f (𝓝 0) := by
  rcases i with (⟨(i|i),_⟩ | i) <;> simp [Atom.probe]
  exact delta_limit (σ i) n (Real.sqrt (n+1 : ℕ))⁻¹

variable [Fintype I]

theorem probe_col (i : A.Leaf (n+1)) :
    Tendsto (fun w => star (A.probe (ix n w) (signals σ (ix n w)) i).q)
      NW.f (𝓝 (xcol A σ n i ())) := by
  rcases i with (⟨(i|i),_⟩ | i) <;>
    simp [Atom.probe, NW.indPacket, NW.n, ix, xcol, QMat.ofMatrix_apply]
  exact (wave_limit (σ i) n).const_smul (Real.sqrt (n + 1 : ℝ))⁻¹

theorem expanded_diag (i : A.Leaf (n+1)) :
    expanded a A n i i = ((A.leafCap (n+1) i / a : ℝ) : ℍ) := by
  classical
  rcases i with (⟨(i|i),_⟩ | i) <;>
    simp [expanded, expandMat_inl_inl, expandMat_inr_inr, mat, Atom.rawWith,
      Atom.leafCap, Atom.indD, hmatDiag, QMat.one_apply, QMat.diag_apply, ← Quaternion.coe_mul_eq_smul]

theorem wave_col (i j : A.Leaf (n+1)) (h : i ≠ j) :
    Tendsto (fun w => (A.waves (ix n w) i j).q) NW.f (𝓝 (expanded a A n j i)) := by
  classical
  have hsq : (Real.sqrt (n + 1))⁻¹ * (Real.sqrt (n + 1))⁻¹ = (n + 1 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rcases i with (⟨(i|i),_⟩ | i) <;> rcases j with (⟨(j|j),_⟩ | j) <;>
    replace h := Ne.symm h <;> simp at h <;>
    simp [expanded, expandMat_inl_inl, expandMat_inl_inr, expandMat_inr_inl, expandMat_inr_inr,
      mat, Atom.rawWith, QMat.ofMatrix_apply, Atom.indD, hmatDiag, QMat.one_apply, QMat.diag_apply, h, hsq, Atom.waves,
      NW.sprPacket, NW.indPacket, NW.n, ix]
  · exact fun e e' => (h e e').elim
  · exact (wave_limit _ _).star.const_smul (Real.sqrt (n + 1 : ℝ))⁻¹
  · exact fun e e' => (h e e').elim
  · exact (wave_limit _ _).const_smul (Real.sqrt (n + 1 : ℝ))⁻¹

theorem anchor_fee (i : A.Leaf (n+1)) (hi : level A n i = 0) :
    Tendsto (fun w => (A.waves (ix n w)).fee i) NW.f (𝓝 0) := by
  rw [show (fun w => (A.waves (ix n w)).fee i) =
      fun w => ∑ j : A.Leaf (n+1), (A.waves (ix n w) i j).comass from
    funext fun w => Edges.fee_eq_comass (A.waves (ix n w)) i]
  simpa only [Finset.sum_const_zero] using! tendsto_finsetSum Finset.univ
    (fun j _ => wave_comass A n i j (by rw [hi]; exact Nat.zero_le _))

theorem leaf_width (i : A.Leaf (n+1)) :
    Tendsto (fun w => A.leafWidths (ix n w) (signals σ (ix n w)) i)
      NW.f (𝓝 (A.leafCap (n+1) i)) := by
  rcases i with (⟨(i|j),l⟩ | k)
  · simp only [Atom.leafWidths, Atom.probe, Packet.comass_star, Atom.leafCap, Sum.elim_inl]
    nth_rw 2 [show (1 : ℝ) = 1 - 0 - 0 by simp]
    apply Tendsto.sub (tendsto_const_nhds.sub (anchor_fee A n (.inl (.inl i, l)) rfl))
    exact mass_limit (σ i) n (Real.sqrt (n+1 : ℕ))⁻¹
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

theorem centering {k : ℕ → A.Leaf (n+1) → ℝ}
    (h : ∀ i, Tendsto (fun w => k w i) NW.f (𝓝 (A.leafCap (n+1) i))) :
    Centering a NW.f (level A n) (fun w => A.waves (ix n w)) k (expanded a A n) := by
  refine .of_entries' ?_ (wave_col a A n) (wave_delta A n) (wave_comass A n)
  intro i
  rw [expanded_diag]
  exact (Quaternion.continuous_coe.tendsto _).comp ((h i).div_const _)

theorem centering_query :
    Centering a NW.f (level A n) (fun w => A.waves (ix n w))
      (fun w => A.leafWidths (ix n w) (signals σ (ix n w))) (expanded a A n) :=
  centering a A n (leaf_width A σ n)


end Calib

namespace Calib

variable {a : ℕ} {G : QGroup} (S : Raw.Sky G a) (law : S.MatrixLaw)
include law
variable {I : Type} [Fintype I] (A : Atom I) (σ : I → Signal)

/-- Center at fixed spread size. -/
def middle (n : ℕ) (D : HMat ((I ⊕ A.spr.J) ⊕ A.K)) : ℝ :=
  S.center (Edges.block 0 A.bg 0)
    (expandMat a (Prod.fst : (I ⊕ A.spr.J) × Fin (n+1) → _) D)

theorem middle_limit {D : ℕ → HMat ((I ⊕ A.spr.J) ⊕ A.K)} {D₀}
    (ht : Tendsto D NW.f (𝓝 D₀)) :
    Tendsto (fun n => middle S A n (D n)) NW.f (𝓝 (S.spreadVol A.bg D₀)) :=
  Raw.Sky.tendsto_center_expand_fst law _ ht n_limit

theorem query_limit :
    Tendsto (fun x : NW => S.v (A.leafEdges x) (A.leafWidths x (signals σ x)))
      NW.ul (𝓝 (S.spreadVol A.bg (A.raw a))) := by
  letI := law.toCenterLaw.raw_laws
  letI := S.base
  refine NW.tendsto ?_ (middle_limit S law A (mat_limit a A))
  exact .of_forall fun n => (centering_query a A σ n).vol S (Edges.block 0 A.bg 0)


omit law in
private theorem shorten {J : Type} [Finite J] {D : HMat J} {r B k}
    (h : Centering a (NW.f : Filter ℕ) r B k D) (j : J) (s : ℝ) :
    Centering a (NW.f : Filter ℕ) r B (fun n => k n - atOne j s)
      (D - (s / a) • HMat.diagId {j}) := by
  have h1 : wdiag a (atOne j s) = (s / a) • HMat.diagId {j} := by
    apply HMat.ext_apply
    intro i t
    by_cases hi : i = j
    · subst i; by_cases ht : t = j <;>
        simp [ht, Ne.symm, wdiag_apply, QMat.diagId_apply, ← Quaternion.coe_mul_eq_smul]
    · simp [hi, wdiag_apply, QMat.diagId_apply]
  rw [← h1]
  exact h.shift_sub tendsto_const_nhds

theorem ind_limit (j : A.K) (s : ℝ) :
    Tendsto (fun x : NW => S.v (A.leafEdges x) (A.leafWidths x 0 - atOne (.inr j) s))
      NW.ul (𝓝 (S.spreadVol A.bg (A.raw a - (s / a) • HMat.diagId {Sum.inr j}))) := by
  letI := law.toCenterLaw.raw_laws
  letI := S.base
  refine NW.tendsto ?_ (middle_limit S law A ((mat_limit a A).sub_const _))
  refine .of_forall fun n => ?_
  rw [middle, ← expand_ind]
  exact (shorten (centering_query a A 0 n) (.inr j) s).vol S (Edges.block 0 A.bg 0)

/-- Secant control survives both limits, retaining slack. -/
theorem probe_bound {q : QCol I} (hq : ∀ i, q i () = (σ i).q)
    {s c : ℝ} (hs : 0 < s)
    (hc : (S.spreadVol A.bg (A.raw a + addend A s q) -
      S.spreadVol A.bg (A.raw a)) / s < c) :
    ∀ᶠ x in (NW.ul : Filter NW), ∃ b, b < c ∧ ∀ u, 0 ≤ u →
      S.probeLoss (A.leafEdges x) (A.leafWidths x (signals σ x))
        (A.probe x (signals σ x)) u ≤ b := by
  have ht := ((middle_limit S law A ((mat_limit a A).add
    (addend_limit A hq s))).sub
    (middle_limit S law A (mat_limit a A))).div_const s
  apply NW.eventually_iff.mpr
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with n hn
  change (middle S A n (mat a A n + addend A s (col σ n)) - _) / s < c at hn
  unfold middle at hn
  rw [← expanded_secant] at hn
  have slack {z : ℝ} (hz : z < c) : ∃ ε, 0 < ε ∧ z + ε < c :=
    ⟨(c-z)/2, half_pos (sub_pos.mpr hz), by linarith only [hz]⟩
  obtain ⟨ε, hε, hc'⟩ := slack hn
  filter_upwards [law.toCenterLaw.eventually_probeLoss_le (Edges.block 0 A.bg 0) (xcol A σ n)
    (p := fun w => A.probe (ix n w) (signals σ (ix n w)))
    (centering_query a A σ n) (probe_col A σ n) (probe_delta A σ n) hs hε]
    with w hw using ⟨_, hc', hw⟩
theorem late_loss (x : NW) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ p : I → Pulse, (∀ i, ‖(p i).q‖ ≤ C) →
      (∀ i, p i ≠ 0 → K ≤ (p i).offset) →
      S.v (A.leafEdges x) (A.leafWidths x 0) -
        S.v (A.leafEdges x) (A.leafWidths x p) < ε := by
  letI := law.toCenterLaw.raw_laws
  letI := S.base
  by_contra! h
  choose p hb ho hp using h
  have ht : Tendsto (fun K => A.leafWidths x (p K)) atTop (𝓝 (A.leafWidths x 0)) := by
    apply tendsto_pi_nhds.mpr
    rintro (⟨(i|j),l⟩|k)
    · simp only [Atom.leafWidths, Atom.probe, Packet.comass_star,
        Pi.zero_apply, NW.indPacket_zero, Packet.mass_zero]
      refine tendsto_const_nhds.sub (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (late_bound C (Real.sqrt x.n)⁻¹) (fun _ => Packet.mass_nonneg _) ?_)
      intro K
      exact late_mass C _ x _ (hb K i) (fun he => (ho K i he).trans
        (le_add_of_nonneg_left (zero_lt_one.trans x.one_lt_w).le))
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hv : Continuous (S.v (A.leafEdges x)) := by
    simp only [show S.v (A.leafEdges x) =
          S.center (A.leafEdges x) ∘ wdiag a from funext fun k => (S.center_wdiag _ k).symm]
    exact (S.continuous_center _).comp (continuous_wdiag _)
  have := ge_of_tendsto (tendsto_const_nhds.sub ((hv.tendsto _).comp ht))
    (.of_forall hp)
  rw [sub_self] at this
  exact hε.not_ge this


end Calib


open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR


/-- Repeat each coordinate of a column n times, normalized. -/
def repMat (D : Type) [Finite D] (n : ℕ) : QMat (D × Fin n) D :=
  (Real.sqrt n)⁻¹ • QMat.select Prod.fst

def repDiag (a : ℕ) {D : Type} [Finite D] (n : ℕ) (C : HMat D) :
    HMat (D × Fin n) :=
  (a : ℝ)⁻¹ • 1 + (C - 1).push (repMat D n)


namespace Sweep

/-- An unspread centered volume (zero background). -/
abbrev Vol := ∀ {K : Type} [Fintype K], HMat K → ℝ

/-- Interpolate from 1 to c. -/
def path (c s : ℝ) : ℝ := 1 + s * (c - 1)

/-- Log-path slope. -/
def rate (c s : ℝ) : ℝ := (c - 1) / path c s

/-- Leaf length for positive r (always finite). Taken 1 for nonpositive r. -/
def length (a : ℕ) (r : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  if 0 < r then (1 + rate r (i / n : ℝ) / n) ^ a else 1

variable {K : Type}

/-- Bill's HMat evaluated at fraction `s`. -/
def test [Finite K] (r c : ℝ) (b : QCol K) (D : HMat K) (s : ℝ) : HMat (K ⊕ Unit) :=
  hmatAug (D - (s / path c s) • b.cov) ((path c s)⁻¹ • b)
    (rate c s - rate r s)

/-- Sweeping-kernel bill after eliminating all spread indices,
divided by the determinant power of the deleted minor's spread block.
Exit parameter `r`; residual after eliminating all spread except the
exiting index is `hmatAug D b c`. -/
def bill (V : Vol) (a : ℕ) [Fintype K] (r c : ℝ) (b : QCol K) (D : HMat K) : ℝ :=
  ⨆ s : Set.Icc (0 : ℝ) 1, path c s ^ a * V (test r c b D s)

/-! ## Elementary length laws -/

variable {c s r r' : ℝ} (a : ℕ) {n : ℕ}

@[simp] lemma path_zero (c : ℝ) : path c 0 = 1 := by simp [path]

@[simp] lemma path_one (c : ℝ) : path c 1 = c := by unfold path; ring

lemma path_pos (hc : 0 < c) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < path c s := by
  unfold path
  rcases hs.1.eq_or_lt with h | h
  · simp [← h]
  · linarith [hs.2, mul_pos h hc]

lemma rate_mono (hr : 0 < r) (h : r ≤ r') (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    rate r s ≤ rate r' s := by
  apply (div_le_div_iff₀ (path_pos hr hs) (path_pos (hr.trans_le h) hs)).mpr
  unfold path
  linarith

lemma rate_le (hr : 0 < r) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    rate r s ≤ r - 1 := by
  apply (div_le_iff₀ (path_pos hr hs)).mpr
  unfold path
  linarith [mul_nonneg hs.1 (sq_nonneg (r - 1))]

lemma frac_mem_nat {i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (i / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0 < (n : ℝ))).mpr; exact_mod_cast hi

lemma frac_mem (i : Fin n) :
    (i / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  frac_mem_nat (Fin.pos i) i.isLt.le

private lemma step (hr : 0 < r) (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    path r s * (1 + rate r s / u) = path r (s + 1 / u) := by
  rw [mul_add, mul_one, ← mul_div_assoc]
  rw [rate, mul_div_cancel₀ _ (path_pos hr hs).ne']
  unfold path
  ring

private lemma base_pos (hr : 0 < r) (i : Fin n) :
    0 < 1 + rate r (i / n) / n := by
  rw [← mul_pos_iff_of_pos_left (path_pos hr (frac_mem i)),
    step hr (frac_mem i), ← add_div]
  exact path_pos hr (by exact_mod_cast frac_mem_nat (Fin.pos i) (Nat.succ_le_of_lt i.isLt))

lemma length_pos (r : ℝ) (i : Fin n) : 0 < length a r i := by
  unfold length
  split
  · exact pow_pos (base_pos ‹_› _) _
  · exact zero_lt_one

lemma length_mono (hr : 0 < r) (h : r ≤ r') (i : Fin n) :
    length a r i ≤ length a r' i := by
  rw [length, length, ite_eq_left hr, ite_eq_left (hr.trans_le h)]
  exact pow_le_pow_left₀ (base_pos hr _).le
    (by gcongr; exact rate_mono hr h (frac_mem i)) _

@[simp] lemma length_one (i : Fin n) : length a 1 i = 1 := by simp [length, rate]

lemma length_le_one (hr : r ≤ 1) (i : Fin n) : length a r i ≤ 1 := by
  by_cases h : 0 < r
  · exact (length_mono a h hr i).trans_eq (length_one a i)
  · simp [length, h]

lemma one_le_length (hr : 1 ≤ r) (i : Fin n) : 1 ≤ length a r i :=
  (length_one a i).symm.trans_le (length_mono a zero_lt_one hr i)

lemma length_lower (hr : 0 < r) (i : Fin n) :
    1 + (a : ℝ) * (rate r (i / n) / n) ≤ length a r i := by
  rw [length, ite_eq_left hr]
  exact one_add_mul_le_pow (by linarith [base_pos hr i]) _

private lemma upperAux {r s : ℝ} (hr : 1 ≤ r) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    path r s ^ a ≤ path (r ^ a) s := by
  induction a with
  | zero => simp [path]
  | succ a ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (path_pos (zero_lt_one.trans_le hr) hs).le).trans ?_
    have H := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
      (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (one_le_pow₀ (n := a) hr)))
    unfold path
    linarith

/-- Uniform length excess, using any parameter upper bound ≥1. -/
lemma length_upper (hr : r ≤ r') (h : 1 ≤ r') (i : Fin n) :
    length a r i ≤ 1 + (r' ^ a - 1) / n := by
  have hfrac : (1 / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using frac_mem_nat (Fin.pos i) (i := 1) (Fin.pos i)
  have hrr' : length a r i ≤ length a r' i := by
    rcases le_or_gt r 0 with hneg|hpos
    · exact (length_le_one a (hneg.trans zero_le_one) i).trans (one_le_length a h i)
    · exact length_mono a hpos hr i
  apply hrr'.trans
  have hp := zero_lt_one.trans_le h
  rw [length, ite_eq_left hp]
  calc
    _ ≤ (1 + (r' - 1) / n) ^ a :=
      pow_le_pow_left₀ (base_pos hp _).le (by gcongr; exact rate_le hp (frac_mem i)) _
    _ ≤ _ := by simpa only [path, one_div_mul_eq_div] using upperAux a h hfrac

open Finset

lemma prod_length (hn : 0 < n) (hr : 0 < r) :
    ∏ i : Fin n, length a r i = r ^ a := by
  let f (i : ℕ) := 1 + rate r (i / n) / n
  have aux (k : ℕ) (hk : k ≤ n) : ∏ i ∈ range k, f i = path r (k / n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      rw [prod_range_succ, ih hk', Nat.cast_succ, add_div]
      exact step hr (frac_mem_nat hn hk') _
  simp only [length, hr, ite_true, prod_pow]
  change (∏ i : Fin n, f i) ^ a = _
  rw [Fin.prod_univ_eq_prod_range, aux n le_rfl, div_self (by positivity), path_one]

lemma prod_length_le (hn : 0 < n) (r : ℝ) (S : Finset (Fin n)) :
    ∏ i ∈ S, length a r i ≤ (max 1 r) ^ a := by
  rcases le_total r 1 with h|h
  · rw [max_eq_left h, one_pow]
    exact prod_le_one₀ (fun i _ => (length_pos a r i).le) (fun i _ => length_le_one a h i)
  · rw [max_eq_right h, ← prod_length a hn (zero_lt_one.trans_le h)]
    exact prod_le_prod_of_subset_of_one_le₀ (subset_univ S)
      (fun i _ => (length_pos a r i).le) (fun i _ _ => one_le_length a h i)

end Sweep
namespace Sweep
open Filter Topology

/-- Uniform-size expansion in spread slots. -/
def expand (a n : ℕ) {J K : Type} [Finite J] [Finite K] (D : HMat (J ⊕ K)) :
    HMat ((J × Fin n) ⊕ K) :=
  expandMat a Prod.fst D

/-- Fixed expansion step: shorten one leaf, deleting the larger leaves of its group.
The cost is `V` applied to the corresponding selected and reduced matrix. -/
def StepLE (V : Vol) (a n : ℕ) {J K : Type} [Finite J] [Finite K]
    (D : HMat (J ⊕ K)) (q : J) (r budget : ℝ) : Prop :=
  ∀ (i : Fin n) {L : Type} [Fintype L] (e : L ↪ (J × Fin n) ⊕ K) (l : L),
    e l = .inl (q,i) →
    (∀ x, x ∈ Set.range e ↔ ∀ j, x = .inl (q,j) → j ≤ i) →
    V ((expand a n D).select e - (length a r i / a) • HMat.diagId {l}) ≤ budget / n

/-- Sweep bounds. -/
structure Law (V : Vol) (a : ℕ) : Prop where
  /-- For shortening the leaf in a spread group:
  after eliminating all other spreads, the cost is asymptotically
  ≤ (eliminated multiplier) * (bill on residual) / n. -/
  eventually_step {J K : Type} [Fintype J] [Fintype K] {D : HMat (J ⊕ K)}
      {q : J} {r m c : ℝ} {b : QCol K} {C : HMat K}
      (hr : 0 < r) (h : Kit.sweepPeel D q m c b C)
      {ι : Type} {u : Filter ι} {n : ι → ℕ} (hn : Tendsto n u atTop)
      {D' : ι → HMat (J ⊕ K)} (hD : Tendsto D' u (𝓝 D)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in u, StepLE V a (n t) (D' t) q r (m ^ a * bill V a r c b C + ε)

  /-- Bill vanishes if r covers residual diagonal. -/
  bill_zero {K : Type} [Fintype K] {r c : ℝ}
      (hc : 0 < c) (hr : c ≤ r) (b : QCol K) (C : HMat K) :
    bill V a r c b C = 0

  /-- Bill tends to zero in the presence of groups of repeated individuals,
  if r covers tested diagonal after eliminating collapsed individuals. -/
  bill_rep {J K : Type} [Fintype J] [Fintype K]
      {A : HMat J} {G : QMat J K} {C : HMat K} (h : (hmatBlock A G C).PosDef)
      {r : ℝ} (hr : 0 < r) (q : J) (hd : (hmatSchur C G.adj A).diagonal q ≤ r) :
    Tendsto (fun n => bill V a r (A.diagonal q)
      (repMat K n * G.adj * QMat.unitCol q)
      (repDiag a n C)) atTop (𝓝 0)

  /-- Volume after repeating individuals. -/
  volume_rep {J : Type} [Fintype J] {D : HMat J} (h : D.PosDef) :
    Tendsto (fun n => V (repDiag a n D)) atTop (𝓝 (D.det ^ a))

  /-- Shortening for repeated individuals; arbitrary other leaves may be deleted. -/
  eventually_rep {J : Type} [Fintype J] {D : HMat J} (h : D.PosDef)
      {r : ℝ} (hr : 0 < r) (hd : ∀ q, D.diagonal q ≤ r)
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ (q : J) (i : Fin n) {L : Type} [Fintype L]
      (e : L ↪ J × Fin n) (l : L),
      e l = (q,i) →
      (∀ j, (q,j) ∈ Set.range e ↔ j ≤ i) →
      V ((repDiag a n D).select e - (length a r i / a) • HMat.diagId {l}) ≤ ε / n

end Sweep
local instance calKitLen (s : Kit) : s.N.Length := s.length

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}

class Rounded (r : Room W G a) : Prop where
  query_volume {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) :
    len (r.query x t A p) = r.sky.v (A.leafEdges x) (A.leafWidths x p)

  /-- Degree estimate from loss bound uniform in probe width. -/
  query_deg {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) {c : ℝ}
      (hc : ∀ u, 0 ≤ u →
        r.sky.probeLoss (A.leafEdges x) (A.leafWidths x p) (A.probe x p) u ≤ c) :
    -c ≤ W.deg ((r.kit x).board t A).1 (r.query x t A p) +
      r.due x p * len (r.query x t A p)

  /-- Exact kernel volume on an individual. -/
  ker_volume {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I)
      (k : A.K) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ (A.ind k).h) :
    len ((r.kit x).atom t A ⊓ ((r.kit x).exitInd t A k l u).ker) =
      r.sky.v (A.leafEdges x) (A.leafWidths x 0 - atOne (.inr k) (u-l))

  /-- Spread kernel bound by shortening on each remaining system. -/
  ker_sweep {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I)
      (q : A.spr.J) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    len ((r.kit x).atom t A ⊓ ((r.kit x).exitSpr t A q u).ker) ≤
      ∑ i : Fin x.n, r.sky.v ((A.leafEdges x).submatrix Subtype.val)
        (A.leafCap x.n ∘ Subtype.val - atOne (A.lastLeaf q i) (Sweep.length a u i))

export Rounded (query_volume query_deg ker_volume ker_sweep)

end Room

namespace Calib
variable {a : ℕ} {G : QGroup} (S : Raw.Sky G a)
variable {I : Type} [Fintype I] (A : Atom I)

/-- Unspread center volume with no background. -/
def bare : Sweep.Vol := fun D => S.center 0 D

variable (j : A.spr.J) (u : ℝ)

/-- Limit step volume for the sweep. -/
def step (n : ℕ) (i : Fin (n+1)) : ℝ :=
  S.center 0 ((expanded a A n).select Subtype.val -
    (Sweep.length a u i / a) • HMat.diagId {A.lastLeaf j i})

/-- Sweep bound term at the wave system. -/
def stepHere (x : NW) (i : Fin x.n) : ℝ :=
  S.v ((A.leafEdges x).submatrix Subtype.val)
    (A.leafCap x.n ∘ Subtype.val - atOne (A.lastLeaf j i) (Sweep.length a u i))

theorem step_limit [S.BaseLaw] (hbg : A.bg = 0) (n : ℕ) (i : Fin (n+1)) :
    Tendsto (fun w => stepHere S A j u (ix n w) i) NW.f (𝓝 (step S A j u n i)) := by
  have h := centering a A n (k := fun _ => A.leafCap (n+1)) (fun _ => tendsto_const_nhds)
  have h' := shorten (h.submatrix _ Subtype.val_injective)
    (A.lastLeaf j i) (Sweep.length a u i)
  simpa [stepHere, step, Atom.leafEdges, hbg] using! h'.vol S 0

theorem step_sum_le {n : ℕ} {b : ℝ}
    (h : Sweep.StepLE (bare S) a (n+1) (mat a A n) (.inr j) u b) :
    ∑ i, step S A j u n i ≤ b := by
  classical
  calc
    _ ≤ ∑ _i : Fin (n+1), b / (n+1 : ℕ) := by
      refine Finset.sum_le_sum fun i _ => h i ⟨_, Subtype.val_injective⟩ (A.lastLeaf j i) rfl ?_
      intro x
      change x ∈ Set.range Subtype.val ↔ _
      simp [Atom.remain]
    _ = b := by simp; field_simp

theorem sweep_bound [S.BaseLaw] (law : Sweep.Law (bare S) a) (hbg : A.bg = 0) (hu : 0 < u)
    {m c : ℝ} {b : QCol A.K} {C : HMat A.K}
    (h : Kit.sweepPeel (A.raw a) (.inr j) m c b C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in (NW.ul : Filter NW), (∑ i, stepHere S A j u x i) ≤
      m ^ a * Sweep.bill (bare S) a u c b C + ε := by
  apply NW.eventually_iff.mpr
  filter_upwards [law.eventually_step hu h n_limit (mat_limit a A) (half_pos hε)] with n hn
  have lt := (step_sum_le S A j u hn).trans_lt
    (add_lt_add_right (half_lt_self hε) _)
  exact (tendsto_finsetSum _ (fun i _ => step_limit S A j u hbg n i)).eventually
    (ge_mem_nhds lt)


end Calib

end Conjectures.Bsd.SpineP677.C10
end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C09/Matrix/Repeat and HMat/DetBlock, Reduce. Quaternion column elimination. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Topology Classical

namespace Conjectures.Bsd.SpineP677.C09
open Conjectures.Bsd.RadcomC14C15A (hmatInv)
open Raw
namespace Elimination

variable {I J K L : Type} [Finite I] [Finite J] [Finite K] [Finite L]

theorem isUnit_of_pd {A : HMat I} (h : A.PosDef) : IsUnit A.mat := by
  let := Fintype.ofFinite I
  have inj : Function.Injective A.mat.colMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    by_contra hx
    have hp := h hx
    change A.mat * x = 0 at e
    rw [HMat.quad, QMat.mul_assoc, e, QMat.mul_zero, QMat.tr_zero] at hp
    exact lt_irrefl _ hp
  have onto := LinearMap.injective_iff_surjective.mp inj
  choose y hy using fun i => onto (QMat.unitCol i)
  let N := QMat.ofMatrix (Matrix.of fun i j => y j i ())
  have hn : A.mat * N = 1 := by
    apply QMat.ext
    intro i j
    have e : A.mat * y j = QMat.unitCol j := hy j
    have hij := congrArg (fun v : QCol I => v i ()) e
    simpa [N, QMat.mul_apply_fintype, QMat.unitCol, QMat.single_apply,
      QMat.one_apply, eq_comm] using hij
  have hn' : N.adj * A.mat = 1 := by
    simpa [A.adj_mat] using congrArg QMat.adj hn
  have e : N.adj = N := by
    calc
      _ = N.adj * (A.mat * N) := by rw [hn, QMat.mul_one]
      _ = N := by rw [← QMat.mul_assoc, hn', QMat.one_mul]
  rw [e] at hn'
  exact ⟨⟨A.mat, N, hn, hn'⟩, rfl⟩

def shift (A : HMat I) (B : QMat I J) := (hmatInv A).mat * B

theorem shift_eq {A : HMat I} (h : A.PosDef) (B : QMat I J) :
    A.mat * shift A B = B := by
  rw [shift, ← QMat.mul_assoc]
  have h1 : A.mat * (hmatInv A).mat = 1 :=
    Ring.mul_inverse_cancel A.mat (isUnit_of_pd h)
  rw [h1, QMat.one_mul]

theorem shift_adj {A : HMat I} (h : A.PosDef) (B : QMat I J) :
    (shift A B).adj * A.mat = B.adj := by
  simpa [A.adj_mat] using congrArg QMat.adj (shift_eq h B)

theorem schur_mat (A : HMat I) (B : QMat I J) (C : HMat J) :
    (hmatSchur A B C).mat = C.mat - B.adj * shift A B := by
  simp [hmatSchur, shift, QMat.mul_assoc]

theorem block_mul (A : HMat I) (B : QMat I J) (C : HMat J) (x : QCol I) (y : QCol J) :
    (hmatBlock A B C).mat * qmatVcat x y =
      qmatVcat (A.mat * x + B * y) (B.adj * x + C.mat * y) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply QMat.ext
  rintro (i|j) ⟨⟩ <;> simp [QMat.mul_apply_fintype, Fintype.sum_sum_type]

theorem vcat_inner (x x' : QCol I) (y y' : QCol J) :
    (qmatVcat x y).adj * qmatVcat x' y' = x.adj * x' + y.adj * y' := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply QMat.ext
  intro i j
  simp [QMat.mul_apply_fintype, Fintype.sum_sum_type]

def joinColumns : (QCol I × QCol J) ≃ₗ[ℝ] QCol (I ⊕ J) where
  toFun z := qmatVcat z.1 z.2
  invFun z := (QMat.select Sum.inl * z, QMat.select Sum.inr * z)
  left_inv z := by
    apply Prod.ext <;> apply QMat.ext <;> rintro i ⟨⟩
    · exact entry_pick Sum.inl (qmatVcat z.1 z.2) i
    · exact entry_pick Sum.inr (qmatVcat z.1 z.2) i
  right_inv z := by
    apply QMat.ext; rintro (i|i) ⟨⟩
    · exact entry_pick Sum.inl z i
    · exact entry_pick Sum.inr z i
  map_add' _ _ := by apply QMat.ext; rintro (i|i) ⟨⟩ <;> rfl
  map_smul' _ _ := by apply QMat.ext; rintro (i|i) ⟨⟩ <;> rfl

theorem quad_block {A : HMat I} (h : A.PosDef) (B : QMat I J) (C : HMat J)
    (x : QCol I) (y : QCol J) :
    (hmatBlock A B C).quad (qmatVcat x y) =
      A.quad (x + shift A B * y) + (hmatSchur A B C).quad y := by
  have e : A.mat * (shift A B * y) = B * y := by rw [← QMat.mul_assoc, shift_eq h]
  have e' (v : QCol I) : (shift A B).adj * (A.mat * v) = B.adj * v := by
    rw [← QMat.mul_assoc, shift_adj h]
  have em : (shift A B).adj * B = B.adj * shift A B := by
    rw [shift, QMat.adj_mul, (hmatInv A).adj_mat, QMat.mul_assoc]
  have ey : (shift A B).adj * (B * y) = B.adj * (shift A B * y) := by
    rw [← QMat.mul_assoc, em, QMat.mul_assoc]
  rw [HMat.quad, QMat.mul_assoc, block_mul, vcat_inner]
  simp only [HMat.quad, schur_mat, QMat.adj_add, QMat.adj_mul,
    QMat.add_mul, QMat.mul_add, QMat.sub_mul, QMat.mul_sub, QMat.mul_assoc,
    e, e', ey, QMat.tr_add, QMat.tr_sub]
  ring

set_option maxHeartbeats 600000 in
theorem pd_block_iff (A : HMat I) (B : QMat I J) (C : HMat J) :
    (hmatBlock A B C).PosDef ↔ A.PosDef ∧ (hmatSchur A B C).PosDef := by
  constructor
  · intro hp
    have ha : A.PosDef := by
      rw [← recover_ul A B C]; exact pd_select hp Sum.inl_injective
    refine ⟨ha, ?_⟩
    intro y hy
    have hne : qmatVcat (-(shift A B * y)) y ≠ 0 := by
      intro e
      apply hy
      apply QMat.ext
      intro i j
      exact congrArg (fun v : QCol (I ⊕ J) => v (.inr i) j) e
    simpa [quad_block ha] using hp hne
  · rintro ⟨ha,hc⟩ z hz
    obtain ⟨⟨x,y⟩,rfl⟩ := (joinColumns (I := I) (J := J)).surjective z
    change 0 < (hmatBlock A B C).quad (qmatVcat x y)
    rw [quad_block ha]
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := by
        rintro rfl
        exact hz (map_zero (joinColumns (I := I) (J := J)))
      simpa using ha hx
    exact add_pos_of_nonneg_of_pos (HMat.quad_nonneg ha.nonneg _) (hc hy)

def reflectTop (F : QMat I J) : Module.End ℝ (QCol I × QCol J) where
  toFun v := (-(v.1 + F * v.2), v.2)
  map_add' v w := by
    apply Prod.ext <;> simp [QMat.mul_add] <;> abel
  map_smul' t v := by apply Prod.ext <;> simp [smul_add]

def reflectBottom (F : QMat I J) : Module.End ℝ (QCol I × QCol J) where
  toFun v := (-v.1, v.2 - F.adj * v.1)
  map_add' v w := by
    apply Prod.ext <;> simp [QMat.mul_add] <;> abel
  map_smul' t v := by apply Prod.ext <;> simp [smul_sub]

lemma abs_involution {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : Module.End ℝ V) (h : ∀ x, F (F x) = x) : |LinearMap.det F| = 1 := by
  have e : F.comp F = LinearMap.id := LinearMap.ext h
  have q := congrArg LinearMap.det e
  rw [LinearMap.det_comp, LinearMap.det_id] at q
  simpa [Real.sqrt_mul_self_eq_abs] using congrArg Real.sqrt q

set_option maxHeartbeats 750000 in
theorem det_block {A : HMat I} (ha : A.PosDef) (B : QMat I J) (C : HMat J) :
    (hmatBlock A B C).det = A.det * (hmatSchur A B C).det := by
  let F := shift A B
  let e : (QCol I × QCol J) ≃ₗ[ℝ] QCol (I ⊕ J) := joinColumns
  let P := A.mat.colMap.prodMap (hmatSchur A B C).mat.colMap
  have ht : |LinearMap.det (reflectTop F)| = 1 := by
    apply abs_involution
    intro v
    apply Prod.ext <;> simp [reflectTop] <;> abel
  have hb : |LinearMap.det (reflectBottom F)| = 1 := by
    apply abs_involution
    intro v
    apply Prod.ext <;> simp [reflectBottom] <;> abel
  have eq : (hmatBlock A B C).mat.colMap =
      e.toLinearMap.comp (((reflectBottom F).comp (P.comp (reflectTop F))).comp
        e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change (hmatBlock A B C).mat * qmatVcat x y =
      qmatVcat (-(A.mat * (-(x + F * y))))
        ((hmatSchur A B C).mat * y - F.adj * (A.mat * (-(x + F * y))))
    rw [block_mul, schur_mat, QMat.mul_neg, neg_neg,
      QMat.sub_mul, QMat.mul_neg, ← QMat.mul_assoc F.adj A.mat,
      show F.adj * A.mat = B.adj from shift_adj ha B,
      QMat.mul_add, ← QMat.mul_assoc A.mat F, show A.mat * F = B from shift_eq ha B,
      QMat.mul_add, QMat.mul_assoc B.adj]
    unfold F
    congr 1
    abel
  unfold HMat.det QMat.gdet
  rw [eq, LinearMap.det_conj, LinearMap.det_comp,
    LinearMap.det_comp, abs_mul, abs_mul, ht, hb, one_mul, mul_one]
  unfold P
  rw [LinearMap.det_prodMap, abs_mul, Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _)]

theorem clipped_block (A : HMat I) (B : QMat I J) (C : HMat J) :
    (hmatBlock A B C).detP = A.detP * (hmatSchur A B C).detP := by
  by_cases h : (hmatBlock A B C).PosDef
  · obtain ⟨ha,hc⟩ := (pd_block_iff ..).mp h
    rw [h.detP_eq, ha.detP_eq, hc.detP_eq, det_block ha]
  rw [HMat.detP_of_not_posDef h]
  rw [pd_block_iff] at h
  by_cases ha : A.PosDef
  · rw [HMat.detP_of_not_posDef (fun hc => h ⟨ha,hc⟩), mul_zero]
  · rw [HMat.detP_of_not_posDef ha, zero_mul]

private lemma block_parts (D : HMat (I ⊕ K)) :
    hmatBlock (hmatUl D) (hmatUr D) (hmatLr D) = D := by
  apply HMat.ext_apply
  rintro (i|i) (j|j) <;> simp [hmatUl, hmatUr, hmatLr, hmatSelect, -HMat.mat_select, HMat.star_apply]

private lemma select_columns (X : QMat I J) (f : K → J) (i : I) (k : K) :
    (X * (QMat.select f).adj) i k = X i (f k) := by
  letI := Fintype.ofFinite J
  simp [QMat.mul_apply_fintype, QMat.select_apply, apply_ite star, mul_ite]

private lemma schur_select (A : HMat I) (X : QMat I J) (D : HMat J) (f : K → J) :
    hmatSchur A (X * (QMat.select f).adj) (D.select f) =
      (hmatSchur A X D).select f := by
  apply HMat.ext
  simp only [hmatSchur, HMat.mat_sub, HMat.mat_pull, HMat.mat_select,
    QMat.adj_mul, QMat.adj_adj, QMat.mul_sub, QMat.sub_mul, QMat.mul_assoc]


def reduce (D : HMat (I ⊕ J)) : HMat J :=
  hmatSchur (hmatUl D) (hmatUr D) (hmatLr D)

lemma quad_lower (T : HMat J) (x : QCol I) (y : QCol J) :
    (hmatBlock 0 0 T).quad (qmatVcat x y) = T.quad y := by
  rw [HMat.quad, QMat.mul_assoc, block_mul, vcat_inner]
  simp [HMat.quad, QMat.mul_assoc]

lemma le_reduce_iff {D : HMat (I ⊕ J)} (h : (hmatUl D).PosDef) (T : HMat J) :
    T ≤ reduce D ↔ hmatBlock (0 : HMat I) 0 T ≤ D := by
  have eq (x : QCol I) (y : QCol J) : D.quad (qmatVcat x y) =
      (hmatUl D).quad (x + shift (hmatUl D) (hmatUr D) * y) + (reduce D).quad y := by
    exact (congrArg (fun E : HMat (I ⊕ J) => E.quad (qmatVcat x y))
      (block_parts D).symm).trans (quad_block h _ _ _ _)
  constructor
  · intro ht
    apply HMat.le_iff.mpr
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (joinColumns (I := I) (J := J)).surjective z
    change (hmatBlock 0 0 T).quad (qmatVcat x y) ≤ D.quad (qmatVcat x y)
    rw [quad_lower, eq]
    exact le_add_of_nonneg_of_le (HMat.quad_nonneg h.nonneg _) (HMat.quad_le ht y)
  · intro ht
    apply HMat.le_iff.mpr
    intro y
    have u := HMat.quad_le ht (qmatVcat (-(shift (hmatUl D) (hmatUr D) * y)) y)
    rw [quad_lower, eq, neg_add_cancel] at u
    simpa [HMat.quad] using u

lemma select_undo (f : I ≃ J) (D : HMat J) : (D.select f).select f.symm = D := by
  apply HMat.ext_apply; intro i j; simp [-HMat.mat_select]

lemma select_iff (f : I ≃ J) (D E : HMat J) : D.select f ≤ E.select f ↔ D ≤ E := by
  refine ⟨fun h => ?_, select_mono_matrix f⟩
  simpa only [select_undo] using select_mono_matrix f.symm h

lemma select_pd_iff (f : I ≃ J) (D : HMat J) : (D.select f).PosDef ↔ D.PosDef := by
  refine ⟨fun h => ?_, fun h => pd_select h f.injective⟩
  simpa only [select_undo] using pd_select h f.symm.injective

lemma detP_select (f : I ≃ J) (D : HMat J) : (D.select f).detP = D.detP := by
  by_cases h : D.PosDef
  · rw [h.detP_eq, (pd_select h f.injective).detP_eq]
    have ha : (QMat.select f).adj = QMat.select f.symm := by
      apply QMat.ext
      intro i j
      simp [QMat.select_apply, apply_ite star, Equiv.eq_symm_apply, Equiv.symm_apply_eq, eq_comm]
    have hb : (QMat.select f).adj * QMat.select f = 1 := by
      simpa only [← ha, QMat.adj_adj] using picked_inj f.symm.injective
    let e : QCol J ≃ₗ[ℝ] QCol I :=
      { (QMat.select f).colMap with
        invFun := (QMat.select f).adj.colMap
        left_inv := by
          intro x
          change (QMat.select f).adj * (QMat.select f * x) = x
          rw [← QMat.mul_assoc, hb, QMat.one_mul]
        right_inv := by
          intro x
          change QMat.select f * ((QMat.select f).adj * x) = x
          rw [← QMat.mul_assoc, picked_inj f.injective, QMat.one_mul] }
    have he : (D.select f).mat.colMap =
        e.toLinearMap.comp (D.mat.colMap.comp e.symm.toLinearMap) := by
      apply LinearMap.ext
      intro x
      change (D.select f).mat * x = QMat.select f * (D.mat * ((QMat.select f).adj * x))
      rw [HMat.mat_select, QMat.mul_assoc, QMat.mul_assoc]
    unfold HMat.det QMat.gdet
    rw [he, LinearMap.det_conj]
  rw [HMat.detP_of_not_posDef h, HMat.detP_of_not_posDef (mt (select_pd_iff f D).mp h)]

lemma detP_empty [IsEmpty I] (A : HMat I) : A.detP = 1 := by
  have e : A = 1 := HMat.ext_apply fun i => isEmptyElim i
  rw [e, (finite_one_pos I).detP_eq]
  have hi : (1 : QMat I I).colMap = LinearMap.id := by
    apply LinearMap.ext; intro x; exact QMat.one_mul x
  simp [HMat.det, QMat.gdet, hi]

lemma reduce_empty [IsEmpty I] (D : HMat (I ⊕ J)) : reduce D = hmatLr D := by
  have e : hmatUr D = 0 := QMat.ext fun i => isEmptyElim i
  apply HMat.ext
  rw [reduce, schur_mat, e]
  simp

lemma reduce_map (D : HMat (I ⊕ J)) (g : K → J) :
    reduce (D.select (Sum.map id g)) = (reduce D).select g := by
  have l : hmatUl (D.select (Sum.map id g)) = hmatUl D := by
    apply HMat.ext_apply; intros; simp [hmatUl, hmatSelect, -HMat.mat_select]
  have r : hmatLr (D.select (Sum.map id g)) = (hmatLr D).select g := by
    apply HMat.ext_apply; intros; simp [hmatLr, hmatSelect, -HMat.mat_select]
  have u : hmatUr (D.select (Sum.map id g)) = hmatUr D * (QMat.select g).adj := by
    apply QMat.ext; intros; rw [select_columns]; simp [hmatUr, -HMat.mat_select]
  rw [reduce, l, r, u, schur_select]; rfl

lemma upper_assoc (D : HMat (I ⊕ (J ⊕ K))) :
    hmatUl (D.select (Equiv.sumAssoc ..)) =
      hmatBlock (hmatUl D) (hmatUr D * (QMat.select (Sum.inl : J → J ⊕ K)).adj) (hmatUl (hmatLr D)) := by
  apply HMat.ext_apply
  rintro (i|i) (j|j) <;> simp [hmatUl, hmatSelect, hmatLr, select_columns,
    hmatUr, -HMat.mat_select, HMat.star_apply]

lemma detP_assoc (D : HMat (I ⊕ (J ⊕ K))) :
    (hmatUl (D.select (Equiv.sumAssoc ..))).detP =
      (hmatUl D).detP * (hmatUl (reduce D)).detP := by
  rw [upper_assoc, clipped_block]
  have he : hmatUl (hmatLr D) = (hmatLr D).select Sum.inl := rfl
  rw [he, schur_select] <;> rfl

lemma pd_assoc (D : HMat (I ⊕ (J ⊕ K))) :
    (hmatUl (D.select (Equiv.sumAssoc ..))).PosDef ↔
      (hmatUl D).PosDef ∧ (hmatUl (reduce D)).PosDef := by
  rw [upper_assoc, pd_block_iff]
  have he : hmatUl (hmatLr D) = (hmatLr D).select Sum.inl := rfl
  rw [he, schur_select] <;> rfl

lemma bound_assoc {D : HMat (I ⊕ (J ⊕ K))}
    (h : (hmatUl (D.select (Equiv.sumAssoc ..))).PosDef) (T : HMat K) :
    T ≤ reduce (D.select (Equiv.sumAssoc ..)) ↔ T ≤ reduce (reduce D) := by
  obtain ⟨hl,hr⟩ := (pd_assoc D).mp h
  rw [le_reduce_iff h, le_reduce_iff hr, le_reduce_iff hl,
    ← select_iff (Equiv.sumAssoc I J K) _ D]
  have e : hmatBlock (0 : HMat (I ⊕ J)) 0 T =
      (hmatBlock (0 : HMat I) 0 (hmatBlock (0 : HMat J) 0 T)).select (Equiv.sumAssoc ..) := by
    apply HMat.ext_apply
    rintro ((i|j)|k) ((i'|j')|k') <;> simp [-HMat.mat_select]
  rw [e]

lemma upper_reindex (D : HMat (J ⊕ K)) (f : I ≃ J) :
    hmatUl (D.select (Sum.map f id)) = (hmatUl D).select f := by
  apply HMat.ext_apply; intros; simp [hmatUl, hmatSelect, -HMat.mat_select]

lemma bound_reindex {D : HMat (J ⊕ K)} (h : (hmatUl D).PosDef) (f : I ≃ J) (T : HMat K) :
    T ≤ reduce (D.select (Sum.map f id)) ↔ T ≤ reduce D := by
  have hf : (hmatUl (D.select (Sum.map f id))).PosDef := by
    rw [upper_reindex]; exact pd_select h f.injective
  rw [le_reduce_iff hf, le_reduce_iff h, ← select_iff (Equiv.sumCongr f (Equiv.refl K)) _ D]
  have e : hmatBlock (0 : HMat I) 0 T =
      (hmatBlock (0 : HMat J) 0 T).select (Equiv.sumCongr f (Equiv.refl K)) := by
    apply HMat.ext_apply; rintro (i|k) (j|l) <;> simp [-HMat.mat_select]
  rw [e]; rfl

end Elimination
end Conjectures.Bsd.SpineP677.C09
end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C09/Matrix/Transport, Pivot and UniformLoss. Squared norms are covariance traces. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Topology Classical
namespace Conjectures.Bsd.SpineP677.C09

open Filter
open scoped Topology Classical

namespace Foam

open Set

/-! ## Grid telescope -/

private theorem grid {ε L C U : ℝ} (he : 0 < ε) (hL : 1 < L) (hC : 0 < C) :
    ∃ h : ℝ, 0 < h ∧ ∀ {n : ℕ} {m : ℝ} (F R : ℕ → ℝ → ℝ), 0 < m → n * m = 1 →
      (∀ j, j ≤ n → ∀ s ∈ Icc 0 L, R j s ∈ Icc 0 U) →
      (∀ j, j ≤ n → ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
        dist (F j s) (F j t) ≤ (t - s) * C) →
      (∀ j, j < n → ∀ s ∈ Icc 0 L, s + h ∈ Icc 0 L →
        dist (F j (s+m)) (F (j+1) s) ≤ m * (C * (R j s - R j (s+h)) + ε/8)) →
      dist (F 0 1) (F n 0) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (C * U / (ε/8)))
  have hN0 := (max_lt_iff.mp hN).1
  have hN1 := (div_lt_iff₀ (by positivity : 0 < ε/8)).mp (max_lt_iff.mp hN).2
  obtain ⟨h, hh, hL', he'⟩ : ∃ h : ℝ, 0 < h ∧ 1 + N*h < L ∧ N*h*C < ε/4 := by
    have h1 : ∀ᶠ h : ℝ in 𝓝[>] 0, 1 + N*h < L :=
      (show Continuous (fun h : ℝ => 1 + N*h) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa))
    have h2 : ∀ᶠ h : ℝ in 𝓝[>] 0, N*h*C < ε/4 :=
      (show Continuous (fun h : ℝ => N*h*C) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa using (show 0 < ε/4 by positivity)))
    exact (Eventually.and (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin)
      (h1.and h2)).exists
  refine ⟨h, hh, ?_⟩
  intro n m F R hm hnm hR hlip hstep
  let s (j i : ℕ) := 1 - j*m + i*h
  have hs {j i} (hj : j ≤ n) (hi : i ≤ N) : s j i ∈ Icc 0 L := by
    constructor
    · exact add_nonneg (sub_nonneg.mpr (le_trans (by gcongr) hnm.le)) (by positivity)
    unfold s
    exact le_trans (add_le_add (sub_le_self _ (by positivity)) (by gcongr)) hL'.le
  let Y (j : ℕ) := ∑ i ∈ Finset.range N, F j (s j i)
  have hY (j : ℕ) (hj : j < n) : dist (Y j) (Y (j+1)) ≤ m * (N * (ε/4)) := by
    let r (i : ℕ) := R j (s (j+1) i)
    have hb : r 0 - r N ≤ U :=
      sub_le_self _ (hR j hj.le _ (hs hj le_rfl)).1 |>.trans
        (hR j hj.le _ (hs hj (Nat.zero_le _))).2
    calc
      _ ≤ ∑ i ∈ Finset.range N, dist (F j (s j i)) (F (j+1) (s (j+1) i)) :=
        dist_sum_sum_le ..
      _ ≤ ∑ i ∈ Finset.range N, m * (C * (r i - r (i+1)) + ε/8) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        have e : s (j+1) (i+1) = s (j+1) i + h := by unfold s; push_cast; ring
        unfold r
        rw [e, show s j i = s (j+1) i + m by unfold s; push_cast; ring]
        exact hstep j hj _ (hs hj hi.le) (e ▸ hs hj hi)
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ hm.le
        linarith only [hN1, mul_le_mul_of_nonneg_left hb hC.le]
  have htotal : dist (Y 0) (Y n) ≤ N * (ε/4) := by
    apply (dist_le_range_sum_dist Y n).trans
    apply (Finset.sum_le_sum (fun j hj => hY j (Finset.mem_range.mp hj))).trans
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hnm, one_mul]
  have hend (j) (hj : j ≤ n) : dist (N * F j (s j 0)) (Y j) ≤ N * (ε/4) := by
    rw [show (N : ℝ) * F j (s j 0) = ∑ _i ∈ Finset.range N, F j (s j 0) by simp]
    apply (dist_sum_sum_le ..).trans
    rw [show (N : ℝ) * (ε/4) = ∑ _i ∈ Finset.range N, (ε/4) by simp]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := (Finset.mem_range.mp hi).le
    have hs' : s j 0 ≤ s j i := by unfold s; gcongr; exact Nat.zero_le _
    apply (hlip j hj _ (hs hj (Nat.zero_le _)) _ (hs hj hi) hs').trans
    rw [show s j i - s j 0 = i*h by simp [s]]
    exact le_trans (by gcongr) he'.le
  rw [← show s 0 0 = 1 by simp [s]]
  conv => lhs; arg 2; rw [← show s n 0 = 0 by simp [s, hnm]]
  apply (mul_lt_mul_iff_right₀ hN0).mp
  rw [Real.dist_eq, ← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0, mul_sub, ← Real.dist_eq]
  apply lt_of_le_of_lt (dist_triangle4 _ (Y 0) (Y n) _)
  rw [dist_comm (Y n)]
  linarith only [hend 0 (Nat.zero_le _), hend n le_rfl, htotal, mul_pos hN0 he]

/-! ## Transport with prefactor -/

def g (k s : ℝ) : ℝ := 1 + k * s

def z (k s : ℝ) : ℝ := s / g k s

theorem continuous_g (k : ℝ) : Continuous (g k) := by
  unfold g; fun_prop

theorem z_sub {k s t : ℝ} (hs : 0 < g k s) (ht : 0 < g k t) :
    z k t - z k s = (t-s) / (g k s * g k t) := by
  unfold z
  field_simp
  unfold g
  ring

private def coeff (a : ℕ) (k s t : ℝ) : ℝ :=
  g k t ^ a / (g k s * g k t)

private def flux (a : ℕ) (k s t v r : ℝ) : ℝ :=
  k * v * ∑ i ∈ Finset.range a, (g k t ^ i * g k s ^ (a - 1 - i))
    - coeff a k s t * r

private theorem flux_secant {a : ℕ} {k s t v w r : ℝ}
    (hs : 0 < g k s) (ht : 0 < g k t)
    (h : v - w = (z k t - z k s) * r) :
    g k t ^ a * w - g k s ^ a * v = (t-s) * flux a k s t v r := by
  have hpow := geom_sum₂_mul (g k t) (g k s) a
  rw [show g k t - g k s = k * (t-s) by unfold g; ring] at hpow
  rw [z_sub hs ht] at h
  unfold flux coeff
  linear_combination -(g k t ^ a)*h - v*hpow

private theorem flux_leaf {a : ℕ} {k m s v w r : ℝ}
    (hs : 0 < g k s)
    (h : w = (1 + a*k*m/g k s)*v - m/(g k s)^2*r) :
    g k s ^ a * w - g k s ^ a * v = m * flux a k s s v r := by
  rw [h, flux, coeff, geom_sum₂_self]
  cases a with
  | zero => simp [pow_two]; ring
  | succ a =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

private theorem flux_bounds (a : ℕ) (U : ℝ) {k L ε : ℝ}
    (hg : ∀ s ∈ Icc 0 L, 0 < g k s) (he : 0 < ε) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      ∀ v ∈ Icc 0 U, ∀ r ∈ Icc 0 U,
      |flux a k s t v r| ≤ C ∧
      (dist t s < δ → ∀ r',
        dist (flux a k s t v r) (flux a k s s v r') ≤ C * dist r r' + ε) := by
  let X := (Icc (0:ℝ) L) ×ˢ ((Icc (0:ℝ) L) ×ˢ (Icc 0 U ×ˢ Icc 0 U))
  have hx : IsCompact X :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let f (x : ℝ × ℝ × ℝ × ℝ) := flux a k x.1 x.2.1 x.2.2.1 x.2.2.2
  have hf : ContinuousOn f X := by
    have hs : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => g k x.1) :=
      (continuous_g k).comp continuous_fst
    have ht : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => g k x.2.1) :=
      (continuous_g k).comp (continuous_fst.comp continuous_snd)
    have hq : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => coeff a k x.1 x.2.1) X :=
      (ht.pow a).continuousOn.div (hs.mul ht).continuousOn
        (fun x h => (mul_pos (hg _ h.1) (hg _ h.2.1)).ne')
    refine ContinuousOn.sub (Continuous.continuousOn ?_) (hq.mul (by fun_prop))
    exact (continuous_const.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_finsetSum (Finset.range a) (fun i _ => (ht.pow i).mul (hs.pow (a-1-i))))
  have hc : ContinuousOn (fun s => coeff a k s s) (Icc 0 L) :=
    ((continuous_g k).pow a).continuousOn.div ((continuous_g k).mul (continuous_g k)).continuousOn
      (fun s h => (mul_pos (hg _ h) (hg _ h)).ne')
  obtain ⟨B, hB⟩ := hx.exists_bound_of_continuousOn hf
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hx.uniformContinuousOn_of_continuous hf) ε he
  obtain ⟨C, hC⟩ := exists_gt (max (max B D) 0)
  rw [max_lt_iff, max_lt_iff] at hC
  refine ⟨C, δ, hC.2, hδ, fun s hs t ht v hv r hr => ⟨?_, ?_⟩⟩
  · exact (hB (s,t,v,r) ⟨hs, ht, hv, hr⟩).trans hC.1.1.le
  intro hst r'
  rw [add_comm]
  apply (dist_triangle _ (flux a k s s v r) _).trans
  apply add_le_add
  · exact (h (s,t,v,r) ⟨hs, ht, hv, hr⟩ (s,s,v,r) ⟨hs, hs, hv, hr⟩
      (by simpa [Prod.dist_eq, hδ])).le
  rw [Real.dist_eq, flux, flux, sub_sub_sub_cancel_left, ← mul_sub,
    abs_mul, abs_sub_comm, Real.dist_eq]
  exact mul_le_mul_of_nonneg_right ((hD s hs).trans hC.1.2.le) (abs_nonneg _)

theorem transport (a : ℕ) (U : ℝ) {k L ε : ℝ} (he : 0 < ε) (hL : 1 < L)
    (hg : ∀ s ∈ Icc 0 L, 0 < g k s) :
    ∃ h η δ : ℝ, 0 < h ∧ 0 < η ∧ 0 < δ ∧
      ∀ (n : ℕ) (m : ℝ) (V R : ℕ → ℝ → ℝ), 0 < m → m < δ → n * m = 1 →
      (∀ j, j ≤ n → ∀ s ∈ Icc 0 L, V j s ∈ Icc 0 U ∧ R j s ∈ Icc 0 U) →
      (∀ j, j ≤ n → ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s < t →
        ∃ r ∈ Icc (R j t) (R j s), V j s - V j t = (z k t - z k s) * r) →
      (∀ j, j < n → ∀ s ∈ Icc 0 L, s + h ∈ Icc 0 L →
        ∃ r ∈ Icc (R j (s+h) - η) (R j s),
          V (j+1) s = (1 + a*k*m/g k s)*V j s - m/(g k s)^2*r) →
      dist (g k 1 ^ a * V 0 1) (V n 0) < ε := by
  obtain ⟨C, δ, hC, hδ, hbounds⟩ := flux_bounds a U hg
    (show 0 < ε/16 by positivity)
  obtain ⟨h, hh, hgrid⟩ := grid (U := U) he hL hC
  let η := (ε/16)/C
  have hη : 0 < η := by unfold η; positivity
  refine ⟨h, η, min h δ, hh, hη, by positivity, ?_⟩
  intro n m V R hm hd hnm hval hsec hleaf
  let F (j : ℕ) (s : ℝ) := g k s ^ a * V j s
  change dist (F 0 1) _ < _
  rw [← show F n 0 = V n 0 by simp [F, g]]
  apply hgrid F R hm hnm (fun j hj s hs => (hval j hj s hs).2)
  · intro j hj s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · simp
    obtain ⟨r, hr, e⟩ := hsec j hj s hs t ht hst
    unfold F
    rw [dist_comm, Real.dist_eq, flux_secant (hg s hs) (hg t ht) e, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hst.le)]
    exact mul_le_mul_of_nonneg_left
      (hbounds s hs t ht _ (hval j hj s hs).1 r
        ⟨(hval j hj t ht).2.1.trans hr.1, hr.2.trans (hval j hj s hs).2.2⟩).1
      (sub_nonneg.mpr hst.le)
  intro j hj s hs hsh
  let t := s+m
  have hst : s < t := lt_add_of_pos_right _ hm
  have hth : t < s+h := by unfold t; gcongr; exact (lt_min_iff.mp hd).1
  have ht : t ∈ Icc 0 L := ⟨hs.1.trans hst.le, hth.le.trans hsh.2⟩
  obtain ⟨r, hr, e⟩ := hsec j hj.le s hs t ht hst
  obtain ⟨r', hr', e'⟩ := hleaf j hj s hs hsh
  have hrr : dist r r' ≤ R j s - R j (s+h) + η := by
    obtain ⟨_, hr0, -⟩ := hsec j hj.le t ht _ hsh hth
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith only [hr.2, hr'.1], by linarith only [hr'.2, hr0.1.trans hr0.2, hr.1, hη]⟩
  change dist (F j t) (F (j+1) s) ≤ _
  rw [Real.dist_eq, ← sub_sub_sub_cancel_right _ _ (F j s)]
  unfold F
  have hts : t-s = m := add_sub_cancel_left ..
  rw [flux_secant (hg s hs) (hg t ht) e, flux_leaf (hg s hs) e', hts,
    ← mul_sub, abs_mul, abs_of_pos hm, ← Real.dist_eq]
  apply mul_le_mul_of_nonneg_left _ hm.le
  have hδ' : dist t s < δ := by rw [Real.dist_eq, hts, abs_of_pos hm]; exact (lt_min_iff.mp hd).2
  refine ((hbounds s hs t ht _ (hval j hj.le s hs).1 r
    ⟨(hval j hj.le t ht).2.1.trans hr.1, hr.2.trans (hval j hj.le s hs).2.2⟩).2 hδ' r').trans ?_
  have heq : C * η = ε/16 := mul_div_cancel₀ _ hC.ne'
  linarith only [mul_le_mul_of_nonneg_left hrr hC.le, heq]

/-! ## Auxiliary uniform estimates -/

theorem exists_interval {k : ℝ} (hk : 0 < 1 + k) :
    ∃ L > 1, ∀ s ∈ Icc 0 L, 0 < g k s := by
  have h : ∀ᶠ L in 𝓝[>] (1:ℝ), 0 < g k L :=
    (continuous_g k).continuousWithinAt.eventually (lt_mem_nhds (by simpa [g]))
  obtain ⟨L, hg, hL⟩ := (h.and
    (show ∀ᶠ L in 𝓝[>] (1:ℝ), 1 < L from self_mem_nhdsWithin)).exists
  refine ⟨L, hL, fun s hs => ?_⟩
  rcases le_total k 0 with h | h
  · exact hg.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_left hs.2 h))
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h hs.1)

theorem z_step {k L h : ℝ} (hg : ∀ s ∈ Icc 0 L, 0 < g k s) (hh : 0 < h) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ s ∈ Icc 0 L, s + h ∈ Icc 0 L →
      τ ≤ z k (s+h) - z k s := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn
    (continuous_g k).continuousOn
  obtain ⟨C, hC⟩ := exists_gt (max B 0)
  rw [max_lt_iff] at hC
  have hc : 0 < C := hC.2
  have hub (s) (hs : s ∈ Icc 0 L) : g k s ≤ C :=
    (le_abs_self _).trans ((hB s hs).trans hC.1.le)
  refine ⟨h / (C*C), by positivity, fun s hs ht => ?_⟩
  rw [z_sub (hg _ hs) (hg _ ht), add_sub_cancel_left]
  exact div_le_div_of_nonneg_left hh.le (mul_pos (hg _ hs) (hg _ ht))
    (mul_le_mul (hub _ hs) (hub _ ht) (hg _ ht).le hc.le)

def slot (a : ℕ) (k s m : ℝ) : ℝ := g k s ^ 2 / m + a * k * g k s

theorem slot_ge (a : ℕ) {k L : ℝ} (hg : ∀ s ∈ Icc 0 L, 0 < g k s) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 L, T ≤ slot a k s (n : ℝ)⁻¹ := by
  have hc : ContinuousOn (fun s => (T - a * k * g k s) / g k s ^ 2) (Icc 0 L) := by
    exact (continuous_const.sub (continuous_const.mul (continuous_g k))).continuousOn.div
      ((continuous_g k).pow 2).continuousOn (fun s h => pow_ne_zero _ (hg _ h).ne')
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)]
    with n hn s hs
  rw [slot, div_inv_eq_mul, ← sub_le_iff_le_add, ← div_le_iff₀' (pow_pos (hg _ hs) 2)]
  exact (le_abs_self _).trans ((hB s hs).trans hn)

end Foam

end Conjectures.Bsd.SpineP677.C09
end

/- C09/Matrix/Foam and Pivot. -/
noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Quaternion Classical Topology
namespace Conjectures.Bsd.SpineP677.C09
open Raw
variable {G : QGroup} {a : ℕ} {I J K L : Type}
namespace Foam

def leaf (J : Type) [Finite J] (m : ℝ) : QCol J := √m • onesCol J

variable [Finite J]

def foam [Finite I] (a : ℕ) (D : HMat I) (x : QCol I) (y : QCol J) (k : ℝ) : HMat (I ⊕ J) :=
  hmatBlock D (x * y.adj) ((a : ℝ)⁻¹ • (1 : HMat J) + k • y.cov)


def cap (a : ℕ) (D : HMat I) : ℝ := a * D.tr - Nat.card I
variable [Finite K] [Finite L]

def liftCol (f : L → J) (x : QCol (J ⊕ K)) : QCol (L ⊕ K) :=
  QMat.ofMatrix (Matrix.of fun l u => Sum.elim
    (fun i => amplitude f (f i) • x (.inl (f i)) u) (fun i => x (.inr i) u) l)

theorem expand_sub_cov (f : L → J) (D : HMat (J ⊕ K)) (x : QCol (J ⊕ K)) (t : ℝ) :
    expandMat a f (D - t • x.cov) = expandMat a f D - t • (liftCol f x).cov := by
  apply HMat.ext_apply
  rintro (i|i) (j|j) <;>
    simp [liftCol, expandMat_inl_inl, expandMat_inl_inr, expandMat_inr_inl,
      expandMat_inr_inr, QMat.mul_apply_fintype, smul_mul_assoc, mul_smul_comm,
      smul_smul, star_smul, star_trivial, smul_sub, mul_comm, mul_left_comm, mul_assoc] <;> abel

def pivot (D : HMat (J ⊕ K)) (j : J) : ℝ :=
  (hmatUl (D.select (oneEquiv K j))).diagonal ()

def wire (D : HMat (J ⊕ K)) (j : J) : QCol ({i // i ≠ j} ⊕ K) :=
  (hmatUr (D.select (oneEquiv K j))).adj

def tailMat (D : HMat (J ⊕ K)) (j : J) : HMat ({i // i ≠ j} ⊕ K) :=
  hmatLr (D.select (oneEquiv K j))

def rest (D : HMat (J ⊕ K)) (j : J) : HMat ({i // i ≠ j} ⊕ K) :=
  tailMat D j - (pivot D j)⁻¹ • (wire D j).cov

theorem wire_apply (D : HMat (J ⊕ K)) (j : J) (i) :
    wire D j i () = D (oneEquiv K j (.inr i)) (.inl j) := by
  simp [wire, hmatUr, HMat.star_apply, oneEquiv, -HMat.mat_select]

theorem tailMat_apply (D : HMat (J ⊕ K)) (j : J) (i i') :
    tailMat D j i i' = D (oneEquiv K j (.inr i)) (oneEquiv K j (.inr i')) := by
  simp [tailMat, hmatLr, hmatSelect, -HMat.mat_select]

theorem pivot_apply (D : HMat (J ⊕ K)) (j : J) :
    D (.inl j) (.inl j) = (pivot D j : ℍ) := by
  simp [pivot, oneEquiv, hmatUl, hmatSelect, -HMat.mat_select]

theorem pivot_idle (D : HMat (J ⊕ K)) (j : J)
    (h : ∀ i, (D-1) (.inl j) i = 0) :
    pivot D j = 1 ∧ wire D j = 0 := by
  have h' (i) : D (.inl j) i = (1 : QMat (J ⊕ K) (J ⊕ K)) (.inl j) i :=
    sub_eq_zero.mp (h i)
  constructor
  · have := h' (.inl j)
    rw [pivot_apply] at this
    simpa [QMat.one_apply] using congrArg (fun q : ℍ => q.re) this
  apply QMat.ext
  intro i u
  rw [wire_apply, ← HMat.star_apply, h', QMat.one_apply, ite_eq_right]
  · simp
  rcases i with i | i <;> simp [oneEquiv]
  exact Ne.symm i.property

theorem rest_idle (D : HMat (J ⊕ K)) (j : J) (i : {i // i ≠ j})
    (h : ∀ p, (D-1) (.inl i.val) p = 0) (q) :
    (rest D j - 1) (.inl i) q = 0 := by
  have h' (p) : D (.inl i.val) p = (1 : QMat (J ⊕ K) (J ⊕ K)) (.inl i.val) p :=
    sub_eq_zero.mp (h p)
  rcases q with q|q <;>
    simp [rest, QMat.mul_apply_fintype, wire_apply, tailMat_apply, oneEquiv, h',
      QMat.one_apply, i.property, Subtype.ext_iff]

omit [Finite J] in
theorem amp_cut (f : L → J) (j : J) (i) :
    amplitude (cutFiber f j) i = amplitude f i.val := by
  simp [amplitude]

omit [Finite J] in
theorem leaf_fiber (f : L → J) (j : J) (l) :
    leaf {l // f l = j} (fiberSize f j : ℝ)⁻¹ l () = (amplitude f j : ℍ) := by
  simp [leaf, amplitude, Real.sqrt_inv, ← Quaternion.coe_mul_eq_smul]


set_option maxHeartbeats 850000 in
theorem split (f : L → J) (D : HMat (J ⊕ K)) (j : J) :
    ((expandMat a f D).select (fiberEquiv K f j)).select (Equiv.sumComm ..) =
      foam a (expandMat a (cutFiber f j) (tailMat D j))
        (liftCol (cutFiber f j) (wire D j))
        (leaf {l // f l = j} (fiberSize f j : ℝ)⁻¹) (pivot D j - 1) := by
  have ne (x : {l // f l ≠ j}) (y : {l // f l = j}) : x.val ≠ y.val := by
    intro h
    exact x.property (h.symm ▸ y.property)
  have he (x : {l // f l = j}) := x.property
  have hd (x : {l // f l ≠ j}) := x.property
  apply HMat.ext_apply
  rintro ((i|i)|i) ((k|k)|k) <;>
    simp [foam, liftCol, -HMat.mat_select, fiberEquiv, oneEquiv, expandMat_inl_inl,
      expandMat_inl_inr, expandMat_inr_inl, expandMat_inr_inr, QMat.one_apply, ne,
      Ne.symm (ne _ _), hd, Ne.symm (hd _), he, tailMat_apply, amp_cut, Subtype.ext_iff,
      QMat.mul_apply_fintype, leaf_fiber, wire_apply, HMat.star_apply, pivot_apply,
      Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul, smul_smul, star_smul,
      star_trivial, mul_comm]
  all_goals try simp [← Quaternion.coe_mul_eq_smul, ← Quaternion.mul_coe_eq_smul, mul_comm]

  all_goals rw [mul_assoc, mul_assoc, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
  all_goals exact (mul_smul_comm ..).symm

end Foam


namespace Raw.Sky
variable (S : Sky G a) [S.BaseLaw] [Finite I] [Finite J]
theorem center_smul_zero (D : HMat J) {u : ℝ} (hu : 0 ≤ u) :
    S.center 0 (u • D) = u ^ Nat.card J * S.center 0 D := by
  let := Fintype.ofFinite J
  have e := S.center_scale 0 D (fun _ => √u) (fun _ => Real.sqrt_nonneg _)
    (fun _ _ _ => rfl)
  have h : D.push ((HMat.diag (fun _ => √u)).mat) = u • D := by

    apply HMat.ext_apply
    intro i j
    rw [push_diag, Real.mul_self_sqrt hu]; rfl
  rw [h] at e
  simpa [Real.sq_sqrt hu, Nat.card_eq_fintype_card] using e

theorem rate_cov (x : QCol J) {u : ℝ} (hu : 0 < u) :
    S.rate 0 (u • x.cov) x =
      (Nat.card J : ℝ) * u⁻¹ * S.center 0 (u • x.cov) := by
  have h := S.centerLaw_of_laws.deriv_center 0 0 x u
  simp only [zero_add] at h
  refine (uniqueDiffWithinAt_Iic _).eq_deriv _ h ?_
  rw [S.center_smul_zero _ hu.le, ← mul_assoc]
  have h' : (Nat.card J : ℝ) * u⁻¹ * u ^ Nat.card J =
      (Nat.card J : ℝ) * u ^ (Nat.card J - 1) := by
    cases Nat.card J with
    | zero => simp
    | succ n => rw [pow_succ', mul_assoc, inv_mul_cancel_left₀ hu.ne', Nat.succ_sub_one]
  rw [h']
  refine ((hasDerivAt_pow (Nat.card J) u).mul_const (S.center 0 x.cov)).hasDerivWithinAt.congr_of_eventuallyEq
    ?_ (S.center_smul_zero _ hu.le)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with v (hv : 0 < v)
    using S.center_smul_zero _ hv.le


omit [S.BaseLaw] in
theorem aug_cov_nonneg (x : QCol J) {u : ℝ} (hu : 0 < u) :
    0 ≤ hmatAug (u • x.cov) x u⁻¹ := by
  have e : hmatAug (u • x.cov) x u⁻¹ =
      u • (qmatVcat x (u⁻¹ • (1 : QMat Unit Unit))).cov := by
    apply HMat.ext_apply
    rintro (i|⟨⟩) (j|⟨⟩) <;>
      simp [hmatAug, QMat.mul_apply_fintype, QMat.one_apply, QMat.diag_apply,
        smul_mul_assoc, mul_smul_comm, star_smul, star_trivial, smul_smul,
        mul_inv_cancel₀ hu.ne', ← mul_assoc]
    all_goals try simp [← Quaternion.coe_inv, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
      smul_smul, mul_inv_cancel₀ hu.ne', inv_mul_cancel₀ hu.ne', ← mul_assoc]
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
  rw [e]
  exact smul_nonneg hu.le (col_positive _)

theorem center_aug_cov (x : QCol J) {u : ℝ} (hu : 0 < u) :
    S.center 0 (hmatAug (u • x.cov) x u⁻¹) =
      (a - (Nat.card J : ℝ)) * u⁻¹ * S.center 0 (u • x.cov) := by
  rw [S.center_aug_of_nonneg (aug_cov_nonneg x hu), S.rate_cov x hu]; ring

theorem center_onesCol (J : Type) [Finite J] (hj : Nat.card J ≤ a) :
    S.center 0 (onesCol J).cov = a.descFactorial (Nat.card J) := by
  induction hcard : Nat.card J generalizing J with
  | zero =>
    have : IsEmpty J := Finite.card_eq_zero_iff.mp hcard
    simp [S.center_isEmpty]
  | succ n ih =>
    have : Nonempty J := Finite.card_pos_iff.mp (by omega)
    obtain ⟨j⟩ := this
    let x := onesCol {k // k ≠ j}
    have he : S.center 0 (onesCol J).cov =
        S.center 0 (hmatAug ((1:ℝ) • x.cov) x 1⁻¹) := by
      apply S.center_congr (eraseEquiv j) rfl
      apply HMat.ext_apply
      rintro (_|_) (_|_) <;> simp [x, -HMat.mat_select, hmatAug, QMat.mul_apply_fintype, QMat.one_apply, QMat.diag_apply]
    have hc : Nat.card {k // k ≠ j} = n := by have := card_cut j; omega
    rw [he, S.center_aug_cov x one_pos, inv_one, mul_one, one_smul, hc,
      ih _ (by omega) hc, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09
end
